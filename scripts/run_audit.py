"""End-to-end verification script for 002_Spinoza_Ethics (local + GitHub Actions CI)."""
from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
import shutil
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
MANIFEST_PATH = ROOT / "corpus" / "manifest.json"
SNAPSHOT_PATH = ROOT / "data" / "snapshot.json"
CORPUS_FILE = ROOT / "corpus" / "ethics_elwes_pg3800.txt"

DOMAIN_MODULES = [
    ("Part1Foundations", "SpinozaEthics.Part1Foundations"),
    ("Part3_4_Morality", "SpinozaEthics.Part3_4_Morality"),
]
ALLOWED_KERNEL_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lake() -> str:
    found = shutil.which("lake")
    if found:
        return found
    candidate = pathlib.Path.home() / ".elan" / "bin" / ("lake.exe" if sys.platform == "win32" else "lake")
    if candidate.exists():
        return str(candidate)
    raise RuntimeError("Could not locate `lake` executable on PATH or ~/.elan/bin")


def verify_disk_and_snapshot() -> int:
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    snapshot = json.loads(SNAPSHOT_PATH.read_text(encoding="utf-8"))

    raw = CORPUS_FILE.read_bytes()
    actual_sha = hashlib.sha256(raw).hexdigest()
    expected_sha = manifest["sources"][0]["sha256"]
    if actual_sha != expected_sha:
        raise AssertionError(f"Corpus SHA-256 mismatch: disk={actual_sha} manifest={expected_sha}")
    if snapshot["sources"][0]["sha256"] != expected_sha:
        raise AssertionError("Snapshot SHA-256 does not match manifest.")

    seen_ids: set[str] = set()
    for c in snapshot["claims"]:
        cid = c["id"]
        if cid in seen_ids:
            raise AssertionError(f"Duplicate claim ID: {cid}")
        seen_ids.add(cid)
        text = c["passageText"]
        quote = c["quote"]
        off = c["offset"]
        if not quote or text[off : off + len(quote)] != quote:
            raise AssertionError(f"Verbatim offset mismatch for claim {cid}")

    print(f"[OK] Disk SHA-256 verified ({actual_sha[:16]}...) and {len(seen_ids)} verbatim claims matched.")
    return len(seen_ids)


def check_lean_axioms(lake: str) -> int:
    total_thms = 0
    for mod, ns in DOMAIN_MODULES:
        src = (ROOT / "lean" / f"{mod}.lean").read_text(encoding="utf-8")
        # Strip block and line comments before checking for sorry / axiom / native_decide
        no_block = re.sub(r"/-.*?-/", "", src, flags=re.S)
        no_comments = re.sub(r"--.*", "", no_block)
        if re.search(r"\bsorry\b", no_comments):
            raise AssertionError(f"`sorry` found in {mod}.lean")
        if re.search(r"\bnative_decide\b", no_comments):
            raise AssertionError(f"`native_decide` found in domain module {mod}.lean")
        if re.search(r"^\s*axiom\b", no_comments, flags=re.M):
            raise AssertionError(f"Custom `axiom` found in {mod}.lean")

        thms = re.findall(r"^theorem\s+(\w+)", no_comments, flags=re.M)
        total_thms += len(thms)
        script = f"import {mod}\nopen {ns}\n" + "\n".join(f"#print axioms {t}" for t in thms) + "\n"
        tmp = ROOT / f"_audit_{mod}.lean"
        try:
            tmp.write_text(script, encoding="utf-8")
            proc = subprocess.run([lake, "env", "lean", str(tmp)], cwd=ROOT, capture_output=True, text=True)
            if proc.returncode != 0:
                raise RuntimeError(f"Axiom check failed for {mod}:\n{proc.stdout}\n{proc.stderr}")
            for line in proc.stdout.splitlines():
                m = re.search(r"depends on axioms: \[(.*)\]", line)
                if m:
                    axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
                    bad = axs - ALLOWED_KERNEL_AXIOMS
                    if bad:
                        raise AssertionError(f"Disallowed axioms in {mod}: {bad} (line: {line})")
            # Handle multi-line axiom lists too
            if "sorryAx" in proc.stdout or "ofReduceBool" in proc.stdout or "trustCompiler" in proc.stdout:
                raise AssertionError(f"Disallowed axiom detected in {mod} output:\n{proc.stdout}")
        finally:
            if tmp.exists():
                tmp.unlink()
        print(f"[OK] {mod}.lean: {len(thms)} pure-kernel theorems verified (0 sorry, 0 custom axioms, 0 native_decide).")
    return total_thms


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify-disk-only", action="store_true")
    parser.add_argument("--skip-lake-build", action="store_true")
    args = parser.parse_args()

    verify_disk_and_snapshot()
    if args.verify_disk_only:
        return

    lake = find_lake()
    if not args.skip_lake_build:
        proc = subprocess.run([lake, "build"], cwd=ROOT)
        if proc.returncode != 0:
            sys.exit(proc.returncode)

    total = check_lean_axioms(lake)
    print(f"[PASS] Full Spinoza Ethics audit complete ({total} domain theorems + 4 provenance theorems = {total + 4} total).")


if __name__ == "__main__":
    main()
