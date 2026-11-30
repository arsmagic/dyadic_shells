# Dyadic Shells, Version 11.11.04: Exact Two-Adic Counts for Fermat-Type Quadratic Sieves and the Hyperbolic Sieve

**Version 11.11.04**  ·  dyadic-shell preprint series, release 11  ·  2026-11-27

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24576427.svg)](https://doi.org/10.5281/zenodo.24576427)

Consolidated paper. It determines the exact count `C_m(N)` of residues `A mod 2^m` with `A² − N` a square, for every odd
`N` and every `m` (sharp bound `π_m(N) > 1/24`); proves `|L_{N,2^e,k}| = C_e(kN)/2` for Hittmeir's hyperbolic sieve
modulo powers of two; gives the exact pass count at an odd prime dividing the multiplier once; describes the local
structure of the two-adic filter (low-bit gates for `N ≡ 3, 5, 7 (mod 8)`, no finite gate for `N ≡ 1 (mod 8)`); and
proves a limit theorem for anchored sparse-offset families. It extends [Version 11.7.23](../v11.7.23), which is not
modified. **All mathematical statements of the paper are machine-checked in Lean 4 / Mathlib** (paper §9).

## Publication

- **Author:** Arsen A. Khachatryan (ORCID [0009-0006-7629-3833](https://orcid.org/0009-0006-7629-3833))
- **Version DOI:** [10.5281/zenodo.24576427](https://doi.org/10.5281/zenodo.24576427)
- **Zenodo record:** <https://zenodo.org/records/24576427>
- **PDF:** [Khachatryan_A_A_0009-0006-7629-3833_Dyadic_shells_v11_11_04.pdf](https://zenodo.org/records/24576427/files/Khachatryan_A_A_0009-0006-7629-3833_Dyadic_shells_v11_11_04.pdf?download=1)
- **Always-latest (concept DOI):** [10.5281/zenodo.20306132](https://doi.org/10.5281/zenodo.20306132)

## Code and verification

The Lean development is in [`formal/`](../../formal). The paper pins the verified source to commit
[`58b7953b73828101296519fd58ee66a8806e5cb4`](https://github.com/arsmagic/dyadic_shells/commit/58b7953b73828101296519fd58ee66a8806e5cb4)
(Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`).
[`formal/THEOREM_REGISTRY.md`](../../formal/THEOREM_REGISTRY.md) lists each statement of the paper with its exact Lean
counterpart, hypotheses and verification level. This folder contains no code of its own: the paper's finite-range tests
(§8) use the script `verify_v11723.py`, pinned in the paper at commit
[`c7a78b9`](https://github.com/arsmagic/dyadic_shells/blob/c7a78b95f913a04f000ce7cd1593c6b652752049/research/twoadic-exact/verify_v11723.py); it is also archived with [v11.7.23](../v11.7.23/src).

## Files archived on Zenodo

- [Khachatryan_A_A_0009-0006-7629-3833_Dyadic_shells_v11_11_04.pdf](https://zenodo.org/records/24576427/files/Khachatryan_A_A_0009-0006-7629-3833_Dyadic_shells_v11_11_04.pdf?download=1) — PDF of the preprint (no LaTeX source)

## How to cite

```bibtex
@misc{khachatryan_dyadicshell_v11_11_04,
  author       = {Khachatryan, Arsen A.},
  title        = {Dyadic Shells, Version 11.11.04: Exact Two-Adic Counts for Fermat-Type Quadratic Sieves and the Hyperbolic Sieve},
  year         = {2026},
  howpublished = {Zenodo},
  version      = {11.11.04},
  doi          = {10.5281/zenodo.24576427},
  url          = {https://doi.org/10.5281/zenodo.24576427}
}
```

The work has not undergone journal peer review.
