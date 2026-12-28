# Dyadic Shells — Lean 4 formalization

**Research author:** Arsen A. Khachatryan (SibarS Labs; ORCID 0009-0006-7629-3833).

**Status:** the scope of the verification is restated in the corrigendum [Version 11.11.05](https://doi.org/10.5281/zenodo.25410824); every mathematical statement of the paper
[Version 11.11.04](https://doi.org/10.5281/zenodo.24576427) is Lean-proved, together with
Propositions 3.1, 4.1 and 4.2 of [v11.0.3](https://doi.org/10.5281/zenodo.23135512). The paper pins the verified
source to commit [`58b7953`](https://github.com/arsmagic/dyadic_shells/commit/58b7953b73828101296519fd58ee66a8806e5cb4)
(Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`). That pin is a historical snapshot: `main` has since gained proof files in three
tracks that are **not** part of the v11.11.04 verification — corrigendum (`FidelityGaps.lean`,
`AxiomAuditExtra.lean`), Research Response IV-B (`TwoAdicCoordinate.lean`), and the abc / Target A line
(`ShellRange.lean`, `ShellCounts.lean`). See [VERIFICATION_STATUS.md](./VERIFICATION_STATUS.md) for the three
states. An external human referee review has **not** been performed.

- [Registry of formally proved statements](./THEOREM_REGISTRY.md) — one row per paper statement: exact Lean statement,
  hypotheses, verification level.
- [Detailed theorem mapping](./THEOREM_MAPPING.md) (prose: source-to-code differences).
- [Verification ledger](./VERIFICATION_STATUS.md).
- [Lean CI](https://github.com/arsmagic/dyadic_shells/actions/workflows/lean-formal.yml).

## Two levels of assurance

1. **Second-kernel comparator (statement surface).** `MainResults.lean` is a Mathlib-only, definitions-only file
   stating **21 claims**; `Challenge.lean` states them with `sorry`; `Solution.lean` proves theorems of identical type.
   The comparator (`comparator.json`: nanoda second kernel, `lean4export`, `landrun` sandbox) checks the types
   match, that only `propext`, `Classical.choice`, `Quot.sound` are used, and replays the proofs in nanoda. Its set
   is six v11.0.3 / Target 4 names — `prop31` (Proposition 3.1 of v11.0.3), `prop41` (Proposition 4.1), `prop42`
   (Proposition 4.2), `target4MilestoneA` (reduction to `N mod 8`; paper Lemma 8, Proposition 9), `target4MilestoneB`
   (closed forms; paper Theorem 1), `target4MilestoneC` (hyperbolic sieve; paper Theorem 3) — and **fifteen Target A
   names**: `shellCutoff`, `shellDefectVanishes`, `shellExclusivity`, `shellCountReflection`, `shellCountSplit`,
   `shellOffsetsCard`, `shellCountClosed`, `shellCountClosedRR`, `shellCountTotalClosed`, `shellDeficitBound`,
   `shellWindow`, `shellSawtooth`, `shellSawtoothReal`, `sawtoothBelowOne` and `sawtoothAbsLe`.
   `shellSawtoothReal` was the first `Real` / `Int.ceil` statement the second kernel accepted; `sawtoothAbsLe`
   carries the sharp bound `|f| ≤ 3/4` that the analytic arguments use as their trivial bound.
2. **Kernel build and axiom audit.** All other results are compiled by the pinned Lean kernel and covered by
   `DyadicShells/AxiomAudit.lean` in CI, which prints the axioms of every listed declaration and fails on
   `sorryAx` or `ofReduceBool`. They are not part of the comparator set. 22 declarations not printed there are covered by `AxiomAuditExtra.lean` (output `axiom-audit-extra.txt`, run by the author, not in CI).

Lean checks the proofs, not that a statement says what the paper says. For the comparator set the trusted
surface is the single short file `MainResults.lean`; for the rest, see the registry.

## Modules

| Module | Content |
|---|---|
| `DyadicShells/Soundness.lean` | Proposition 3.1 (v11.0.3): soundness and factor recovery |
| `DyadicShells/QRSieve.lean` | Proposition 4.1 (v11.0.3): exact quadratic-residue sieve count |
| `DyadicShells/TwoAdicSaturation.lean` | Proposition 4.2 (v11.0.3): uniform two-adic saturation |
| `DyadicShells/TwoAdicExact.lean` | `passCard`, unit-square invariance, `N mod 8` reduction (Lemma 8, Proposition 9) |
| `ClosedForms.lean` | Theorem 1: exact closed forms of `C_m(N)`; Corollary 2 bound `2^m < 24·C_m` |
| `HyperbolicSieve.lean` | Theorem 3: `\|L_{N,2^e,k}\| = C_e(kN)/2` |
| `SquareCount.lean` | Lemma 6 (number of squares modulo `2^n`), Lemmas 5 and 7 components |
| `DensityLimits.lean` | Corollary 2: `π_m > 1/24`, the three limits, sharpness of `1/24` |
| `MultiplierPrime.lean` | Proposition 12: odd prime dividing the multiplier exactly once |
| `SparseBias.lean` | Propositions 13–15: low-bit gates, no finite gate for `N ≡ 1 (mod 8)` |
| `SparseBiasAsymp.lean` | binomial ceiling and decay used by Proposition 16 |
| `SparseFamily.lean` | Proposition 16 and Corollary 17: sparse-offset families |
| `ShellRange.lean` | Target A: the shell range `u, L, R ∈ (0, 2H)` and the exact cut-off at `√(2H)` |
| `ShellCounts.lean` | Target A: exclusivity, reflection, split, the closed forms and the windows of the three same-form counts |
| `ShellSawtooth.lean` | Target A: the real-valued sawtooth, the bridge from the counts to it, its values below `A = 1` and the sharp bound `|f| ≤ 3/4` |
| `TwoAdicCoordinate.lean` | two-adic coordinate used by the Target A counting line |
| `FidelityGaps.lean` | statement-fidelity gaps closed after the 11.11.05 corrigendum |
| `AxiomAuditExtra.lean` | axiom audit of declarations not printed by `AxiomAudit.lean` (author-run, not in CI) |
| `MainResults.lean`, `Challenge.lean`, `Solution.lean` | statement surface and comparator pair (21 names) |
| `PaperIndex.lean` | type-checked alias map **for v11.0.3 and Target 4 only**, not an index of the Target A note |

## Scope

This verifies **the mathematics encoded in these theorems**, not algorithmic complexity, scientific novelty or
practical RSA weakness. Finite-range tests in the paper (§8) are computations, not proofs. In `SparseFamily.lean` the
identification of an offset `z < 2^b` with its set of bit positions is the binary expansion and is a definition, not a
formalised step.

## What Target 1 proves

`DyadicShells/Soundness.lean` proves the weighted square identity, conditional recovery of `p,q` by exact gcd, and the
published prime-and-multiplier-bound corollary (with derived coprimality and `t` constructed from `A`). The certificate
converse checks both signs and requires `1 < gcd(A ± t,n) < |n|` to claim a proper divisor. A regression illustrates why
an arbitrary `A²-k*n=t²` does not automatically reveal factors of `n`. The Lean corollary is more general than the
publication in some hypotheses; the published anchored and coprime-odd cases specialize it.

## What Target 2 proves

`DyadicShells/QRSieve.lean` proves the exact square-or-zero sieve pass count `#pass = (|F| + χ(N))/2` (Proposition 4.1)
for every finite field of odd characteristic and every `N ≠ 0`, via a difference-of-squares conic parametrization,
Mathlib's `quadraticChar_card_sqrts`, and the character sum `∑_A χ(A²−N) = −1`. The zero residue is counted as passing.
The finite-field form is stronger than the source's prime-field statement.

## What Target 3 proves

`DyadicShells/TwoAdicSaturation.lean` proves Proposition 4.2: for odd `N ≥ 3` the two-adic pass proportion satisfies
`π_m(N) ≥ 2^(-(2v+3))` uniformly in `m` (`v = v₂((N-1)/2)`), stated as
`2^m ≤ 2^(2v+3)·#{A<2^m : A²-N a square mod 2^m}`. The mechanism is a Hensel square-lift showing the whole congruence
class `A ≡ (N+1)/2 (mod 2^(2v+3))` is two-adically square.

## What Target 4 proves

`ClosedForms.lean` proves the exact two-adic pass count `C_m(N)` for every odd `N`, by residue class mod 8:
`N ≡ 3 (mod 4)` ⇒ `C_m = 2^(m-2)`; `N ≡ 5 (mod 8)` ⇒ `C_m = 2^(m-3)`; `N ≡ 1 (mod 8)` ⇒ `3·C_m = 2^(m-3)+16` (even `m`)
/ `+20` (odd `m`); and the sharp unconditional density `2^m < 24·C_m`. The `N mod 8` reduction (milestone A) is in
`DyadicShells/TwoAdicExact.lean`. Milestone C (Theorem 3, `|L_{N,2^e,k}| = C_e(k·N)/2`, Hittmeir's hyperbolic sieve
mod `2^e`) is in `HyperbolicSieve.lean` (`two_mul_card_hyperbolicSieve`). Milestones A, B and C are restated on the
Mathlib-only statement surface and accepted by the second-kernel comparator (nanoda).

## Paper-level results beyond the comparator set

`SquareCount.lean` (Lemma 6, `6·s(n) = 2^n + 9 − (−1)^n`), `DensityLimits.lean` (Corollary 2: bound, limits `1/4`, `1/8`,
`1/24`, sharpness), `MultiplierPrime.lean` (Proposition 12: `ℓ^e − ℓ^(e−1)` residues), `SparseBias.lean` (gates and
no-gate), and `SparseFamily.lean` (Proposition 16, Corollary 17) are kernel-built and axiom-audited; see the registry
for the exact statements.

## Reproduction

Install [elan](https://github.com/leanprover/elan) and run from `formal/`:

```sh
lake update
lake exe cache get
lake build
lake env lean DyadicShells/AxiomAudit.lean
```

The CI workflow runs on changes to `formal/**` in pull requests and on pushes to `main`; it builds, audits axioms,
runs the second-kernel comparator, and guards against LaTeX sources and proof holes. Lean is pinned to v4.33.1 and
Mathlib to commit `0df444a…`.

## Open items

**None in Lean**, in the sense that every Lean file compiles with no `sorry` outside `Challenge.lean` and every
audited declaration uses only permitted axioms. That is not completeness: **the analytic part of the Target A line
is not formalised at all.** The evaluation of the sawtooth integrals and the three asymptotics built on them —
the first-moment bias, the same-form second-moment deficit and the higher-power constant — are proved by hand
only, and the pinned Mathlib has no `ζ` on `Re s ≤ 1` in a usable form and no development of fractional-part
integrals. See section 2a of [`THEOREM_REGISTRY.md`](./THEOREM_REGISTRY.md) for what is and is not covered, and
[`STATEMENT_FIDELITY.md`](./STATEMENT_FIDELITY.md) for the statement-by-statement correspondence, which is the
one thing the axiom audit cannot certify.

No separate Zenodo DOI is assigned to the formalization files; they are cited through the paper. AI
assistance is disclosed; an independent human review of the source-to-code fidelity remains recommended.
