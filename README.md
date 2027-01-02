# Spinoza's *Ethics* in Lean 4 (`spinoza-ethics-lean4`)

[![Formal Verification CI](https://github.com/gabrielgessen/spinoza-ethics-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/gabrielgessen/spinoza-ethics-lean4/actions/workflows/verify.yml)

Machine-checked formal verification, finite countermodels, and axiom-boundary analysis of Baruch Spinoza's *Ethica, ordine geometrico demonstrata* (1677) in **Lean 4** (`leanprover/lean4:v4.37.1`).

- **43 verified theorems** across 3 Lean 4 modules (`0 sorry`, `0` custom axioms, `0 native_decide` in domain modules; `native_decide` strictly isolated to `Provenance.frozenSnapshotVerified`)
- **50 verbatim-anchored textual claims** verified via two-layer provenance binding: compile-time normalized-slice checks in `Provenance.lean` + cryptographic disk binding of exact raw-corpus spans (`rawCharStart..rawCharEnd`) to the SHA-256 frozen copy of R. H. M. Elwes's 1883 translation (Project Gutenberg #3800, preserved byte-for-byte via `.gitattributes`)
- **10 concrete finite countermodels** proving exact logical gaps (not merely informal critiques)
- **Full compiled LaTeX preprint:** [`paper/spinoza_ethics_lean4.pdf`](paper/spinoza_ethics_lean4.pdf)

---

## Core Findings

### Part I — Metaphysical Foundations (`lean/Part1Foundations.lean`, 27 theorems)
*Verdict: **Incomplete as written, but consistent once 7 hidden premises are explicit.***

| Finding | Theorem(s) | Kernel Result |
|---|---|---|
| **Leibniz's 1678 Bug in E1P5** | `e1p5_leibniz_countermodel`, `e1p5_single_attr_fix_kills_god` | 2-substance, 3-attribute countermodel (`{0,1}` vs `{0,2}`) refutes E1P5; patching with single-attribute substances mathematically **makes God (Def. VI) impossible** (0 axioms). |
| **Surprise #1: E1P6 Cor. Bypasses Leibniz** | `e1p6_cor_direct_bypasses_leibniz` | Spinoza's 2-line Corollary proves causal independence directly from Def. III + Ax. IV (4 lines, 0 axioms), completely bypassing E1P1–E1P5. |
| **Ontological-Argument Gap (E1P11)** | `e1p11_no_god_countermodel`, `e1p11_repaired_via_second_proof` | 1-substance Thought-only countermodel satisfies E1P1–E1P10 with no God; unconditional existence strictly requires non-vacuous Second Proof PSR (`H6` via `PreventsExistence`, verified not to smuggle God without `StatedAxioms`). |
| **Surprise #2: Ax. V + Def. III + H1 Bans Bare Substances** | `h7_derived_from_ax5_and_h1` | "Every substance has an attribute" (`H7`) is *derived automatically*—no extra axiom needed for E1P14 Monism once `H1` holds. |
| **Monism, Pantheism & Consistency** | `e1p14_monism`, `e1p15_everything_in_god`, `full_part1_repaired_system_consistent` | Complete repaired Part I is proven non-vacuously consistent via a 2-entity, 2-attribute universe (0 axioms). |

### Parts III–IV — The Moral Engine (`lean/Part3_4_Morality.lean`, 12 theorems)
*Verdict: **Hume's is–ought bridge is by redefinition; E4P35 fails under scarcity/Prisoner's Dilemma; Act-Conatus (E4P20–22) and E4P72 are literally inconsistent (`False`).***

| Finding | Theorem(s) | Kernel Result |
|---|---|---|
| **Hume's Is–Ought Independence** | `hume_is_ought_independence` | Descriptive *conatus* (`IS`) admits opposite `Obligatory` layers (`OUGHT`) without Spinoza's E4D1/E4D8 redefinition bridge (0 axioms). |
| **Lifeboat Scarcity & Prisoner's Dilemma (E4P35–37)** | `e4p35_lifeboat_scarcity_countermodel`, `e4p35_prisoners_dilemma_countermodel` | Even with a non-rivalrous highest good, E4P21's physical survival precondition breaks universal harmony under material scarcity or Prisoner's Dilemma payoffs (with proved unique mutual-defection Nash equilibrium); repaired via structural `NonRivalrousSynergy`. |
| **Literal Contradiction: E4P20–22 vs. E4P72** | `e4p72_contradicts_act_conatus` | Act-*Conatus* + Lethal Deception Dilemma + Absolute Honesty (E4P72) prove **`False`** (0 axioms). |
| **Context-Stripping Fallacy in E4P72 Scholium** | `e4p72_conditional_rule_countermodel`, `e4p72_repair_forces_conatus_demotion` | A universalized survival-conditional rule preserves common laws AND *conatus*; proving E4P72 from the Scholium's universalization argument (mislabeled `Proof.--` in PG #3800) requires `ContextBlindRule`, which mathematically forces `¬ ActConatus` (0 axioms). |

---

## Repository Structure

```text
├── corpus/
│   ├── ethics_elwes_pg3800.txt      # SHA-256 frozen PG #3800 text (531,667 bytes)
│   └── manifest.json                # Source digest metadata
├── data/
│   └── snapshot.json                # 50 verbatim-anchored claims with normalized offsets & rawCharStart..rawCharEnd spans
├── lean/
│   ├── Provenance.lean              # Layer 1a compile-time SHA-256 + verbatim offset verifier (4 thms)
│   ├── Part1Foundations.lean        # Ethics Part I (E1D1–E1D8, E1A1–E1A7, E1P1–E1P15; 27 thms)
│   └── Part3_4_Morality.lean        # Ethics Parts III–IV (Conatus -> Cooperation -> E4P72; 12 thms)
├── paper/
│   ├── spinoza_ethics_lean4.tex     # Complete LaTeX manuscript
│   ├── spinoza_ethics_lean4.pdf     # Compiled publication-grade PDF
│   └── references.bib               # Scholarly bibliography
├── scripts/
│   ├── build_snapshot.py            # Deterministic verbatim + raw-span extractor
│   └── run_audit.py                 # Layer 1b disk SHA-256 + raw-span + Lake build + all-module #print axioms verifier
├── .gitattributes                   # Pins corpus/*.txt binary line endings (`-text`)
├── lakefile.toml
├── lean-toolchain
└── LICENSE                          # MIT
```

## Quick Start / Reproducibility

Requires [Lean 4 (`elan`)](https://github.com/leanprover/elan) and Python 3.10+.

```bash
# 1. Regenerate verbatim snapshot from frozen corpus
python scripts/build_snapshot.py

# 2. Build all Lean 4 modules and run full #print axioms audit
python scripts/run_audit.py
```

## License

MIT License — see [LICENSE](LICENSE). The frozen Project Gutenberg #3800 text of Spinoza's *Ethics* (trans. R. H. M. Elwes, 1883) is in the public domain.
