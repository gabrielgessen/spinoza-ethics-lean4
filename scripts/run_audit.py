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
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
MANIFEST_PATH = ROOT / "corpus" / "manifest.json"
SNAPSHOT_PATH = ROOT / "data" / "snapshot.json"
CORPUS_FILE = ROOT / "corpus" / "ethics_elwes_pg3800.txt"

AUDITED_MODULES = [
    ("Provenance", "SpinozaEthics.Provenance", False),
    ("Part1Foundations", "SpinozaEthics.Part1Foundations", True),
    ("Part3_4_Morality", "SpinozaEthics.Part3_4_Morality", True),
]
ALLOWED_KERNEL_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
NATIVE_DECIDE_AX_RE = re.compile(r"^(?:Lean\.)?(?:ofReduceBool|trustCompiler)$|^.*\._native\.native_decide\.ax_\d+_\d+$")
FORBIDDEN_ALL_MODULES = ("sorry", "admit", "axiom", "unsafe", "implemented_by", "extern", "opaque")
DECL_RE = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable|scoped|local)\s+)*(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)",
    flags=re.M,
)


def normalize_ws(s: str) -> str:
    return " ".join(s.split())


def find_lake() -> str:
    found = shutil.which("lake")
    if found:
        return found
    candidate = pathlib.Path.home() / ".elan" / "bin" / ("lake.exe" if sys.platform == "win32" else "lake")
    if candidate.exists():
        return str(candidate)
    raise RuntimeError("Could not locate `lake` executable on PATH or ~/.elan/bin")


def strip_lean_comments_and_strings(src: str) -> str:
    """Strip Lean 4 nested block comments (`/- ... -/`), line comments (`-- ...`),
    and string literals while preserving newlines for line-anchored regex checks."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        else:
            if ch == "/" and nxt == "-":
                block_depth = 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    out.append(" ")
                    i += 1
            elif ch == '"':
                out.append(" ")
                i += 1
                while i < n:
                    c = src[i]
                    if c == "\\" and i + 1 < n:
                        out.append("  ")
                        i += 2
                    elif c == '"':
                        out.append(" ")
                        i += 1
                        break
                    elif c == "\n":
                        out.append("\n")
                        i += 1
                    else:
                        out.append(" ")
                        i += 1
            else:
                out.append(ch)
                i += 1
    if block_depth != 0:
        raise AssertionError("Unterminated Lean block comment encountered during audit scan.")
    return "".join(out)


def verify_disk_and_snapshot() -> int:
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    snapshot = json.loads(SNAPSHOT_PATH.read_text(encoding="utf-8"))

    raw_bytes = CORPUS_FILE.read_bytes()
    actual_sha = hashlib.sha256(raw_bytes).hexdigest()
    expected_sha = manifest["sources"][0]["sha256"]
    if actual_sha != expected_sha:
        raise AssertionError(f"Corpus SHA-256 mismatch: disk={actual_sha} manifest={expected_sha}")
    if snapshot["sources"][0]["sha256"] != expected_sha:
        raise AssertionError("Snapshot SHA-256 does not match manifest.")
    if len(raw_bytes) != manifest["sources"][0]["bytes"] or len(raw_bytes) != snapshot["sources"][0]["bytes"]:
        raise AssertionError(f"Corpus byte length mismatch: disk={len(raw_bytes)}")

    raw_corpus = raw_bytes.decode("utf-8-sig")
    norm_corpus = normalize_ws(raw_corpus)

    seen_ids: set[str] = set()
    for c in snapshot["claims"]:
        cid = c["id"]
        if not cid or cid in seen_ids:
            raise AssertionError(f"Invalid or duplicate claim ID: {cid!r}")
        seen_ids.add(cid)

        text = c["passageText"]
        quote = c["quote"]
        off = c["offset"]
        if not quote or text[off : off + len(quote)] != quote:
            raise AssertionError(f"Verbatim offset mismatch for claim {cid}")
        if text not in norm_corpus:
            raise AssertionError(f"Claim {cid} passageText not found inside normalized raw corpus!")

        raw_start = c.get("rawCharStart")
        raw_end = c.get("rawCharEnd")
        if not isinstance(raw_start, int) or not isinstance(raw_end, int):
            raise AssertionError(f"Claim {cid} missing integer rawCharStart/rawCharEnd")
        if not (0 <= raw_start < raw_end <= len(raw_corpus)):
            raise AssertionError(f"Claim {cid} out-of-bounds rawCharStart/rawCharEnd: [{raw_start}, {raw_end})")
        raw_slice_norm = normalize_ws(raw_corpus[raw_start:raw_end])
        if raw_slice_norm != quote:
            raise AssertionError(
                f"Raw corpus span mismatch for claim {cid}:\n"
                f"  expected: {quote!r}\n"
                f"  got:      {raw_slice_norm!r}"
            )

    print(
        f"[OK] Disk SHA-256 verified ({actual_sha[:16]}...) and {len(seen_ids)} verbatim claims "
        f"bound to raw corpus spans + normalized slices."
    )
    return len(seen_ids)


def parse_print_axioms_output(stdout: str, mod: str) -> dict[str, list[str]]:
    """Fail-closed parser for Lean 4 `#print axioms` output (single-line and multi-line)."""
    results: dict[str, list[str]] = {}
    lines = stdout.splitlines()
    i = 0
    while i < len(lines):
        line = lines[i].strip()
        if not line:
            i += 1
            continue

        m_none = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
        if m_none:
            results[m_none.group(1)] = []
            i += 1
            continue

        m_start = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)", line)
        if m_start:
            decl = m_start.group(1)
            buf = m_start.group(2)
            while "]" not in buf:
                i += 1
                if i >= len(lines):
                    raise AssertionError(f"Unterminated multiline axiom list in {mod} for {decl}")
                buf += " " + lines[i].strip()
            if not buf.endswith("]"):
                raise AssertionError(f"Unexpected trailing tokens after axiom list in {mod}: {buf!r}")
            inner = buf[:-1].strip()
            axs = [a.strip() for a in inner.split(",") if a.strip()]
            results[decl] = axs
            i += 1
            continue

        raise AssertionError(f"Unparsed `#print axioms` output line in {mod}: {lines[i]!r}")
    return results


def check_lean_axioms(lake: str) -> tuple[int, dict[str, dict[str, list[str]]]]:
    total_thms = 0
    all_axioms: dict[str, dict[str, list[str]]] = {}

    with tempfile.TemporaryDirectory(prefix="spinoza_audit_") as tmp_dir:
        tmp_root = pathlib.Path(tmp_dir)
        for mod, ns, is_domain in AUDITED_MODULES:
            src_path = ROOT / "lean" / f"{mod}.lean"
            src = src_path.read_text(encoding="utf-8")
            stripped = strip_lean_comments_and_strings(src)

            for kw in FORBIDDEN_ALL_MODULES:
                if re.search(rf"\b{kw}\b", stripped):
                    raise AssertionError(f"Forbidden construct `{kw}` found in {mod}.lean")
            if is_domain and re.search(r"\bnative_decide\b", stripped):
                raise AssertionError(f"`native_decide` found in domain module {mod}.lean")

            thms = DECL_RE.findall(stripped)
            if not thms:
                raise AssertionError(f"No theorem/lemma declarations found in {mod}.lean")
            if len(set(thms)) != len(thms):
                raise AssertionError(f"Duplicate theorem/lemma name found in {mod}.lean")
            total_thms += len(thms)

            script = f"import {mod}\nopen {ns}\n" + "\n".join(f"#print axioms {t}" for t in thms) + "\n"
            tmp_file = tmp_root / f"audit_{mod}.lean"
            tmp_file.write_text(script, encoding="utf-8")

            proc = subprocess.run([lake, "env", "lean", str(tmp_file)], cwd=ROOT, capture_output=True, text=True)
            if proc.returncode != 0:
                raise RuntimeError(f"Axiom check failed for {mod}:\n{proc.stdout}\n{proc.stderr}")
            if proc.stderr.strip():
                raise RuntimeError(f"Unexpected stderr during axiom check for {mod}:\n{proc.stderr}")

            parsed = parse_print_axioms_output(proc.stdout, mod)
            expected_full_names = [f"{ns}.{t}" for t in thms]
            if set(parsed.keys()) != set(expected_full_names):
                missing = set(expected_full_names) - set(parsed.keys())
                extra = set(parsed.keys()) - set(expected_full_names)
                raise AssertionError(f"Theorem mismatch in {mod}: missing={missing}, extra={extra}")

            for t, full_name in zip(thms, expected_full_names):
                axs = parsed[full_name]
                for ax in axs:
                    if ax in ALLOWED_KERNEL_AXIOMS:
                        continue
                    if mod == "Provenance" and t == "frozenSnapshotVerified" and NATIVE_DECIDE_AX_RE.match(ax):
                        continue
                    raise AssertionError(f"Disallowed axiom `{ax}` in {full_name}")

            all_axioms[mod] = {t: parsed[f"{ns}.{t}"] for t in thms}
            if is_domain:
                print(
                    f"[OK] {mod}.lean: {len(thms)} pure-kernel theorems verified "
                    f"(0 sorry, 0 custom axioms, 0 native_decide)."
                )
            else:
                print(
                    f"[OK] {mod}.lean: {len(thms)} provenance theorems verified "
                    f"(native_decide isolated strictly to frozenSnapshotVerified)."
                )

    return total_thms, all_axioms


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify-disk-only", action="store_true")
    parser.add_argument("--skip-lake-build", action="store_true")
    parser.add_argument("--print-axioms", action="store_true", help="Print full per-theorem axiom breakdown")
    args = parser.parse_args()

    verify_disk_and_snapshot()
    if args.verify_disk_only:
        return

    lake = find_lake()
    if not args.skip_lake_build:
        proc = subprocess.run([lake, "build"], cwd=ROOT)
        if proc.returncode != 0:
            sys.exit(proc.returncode)

    total, all_axioms = check_lean_axioms(lake)
    if args.print_axioms:
        print("\n=== Per-Theorem Axiom Breakdown ===")
        for mod, mapping in all_axioms.items():
            for thm, axs in mapping.items():
                print(f"{mod}.{thm}: {', '.join(axs) if axs else 'None'}")
    print(f"[PASS] Full Spinoza Ethics audit complete ({total} theorems audited across {len(AUDITED_MODULES)} modules).")


if __name__ == "__main__":
    main()
