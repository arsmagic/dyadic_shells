# Registry of formally proved statements

Compact index of what is machine-checked in `formal/`, for a reader who wants to know exactly which statement of which
paper is covered, under which hypotheses, in which file.

- **Paper:** A. A. Khachatryan, *Dyadic Shells, Version 11.11.04*, [10.5281/zenodo.24576427](https://doi.org/10.5281/zenodo.24576427)
  (27 Nov 2026); Props 3.1, 4.1, 4.2 are from [v11.0.3](https://doi.org/10.5281/zenodo.23135512).
- **Fidelity gaps:** four of the eight differences listed in the corrigendum's item C2 are closed in [`FidelityGaps.lean`](./FidelityGaps.lean); see [`VERIFICATION_STATUS.md`](./VERIFICATION_STATUS.md).
- **Corrigendum:** the scope of the verification and the differences between Lean statements and paper text are restated in [Version 11.11.05](https://doi.org/10.5281/zenodo.25410824).
- **Verified commit:** [`58b7953`](https://github.com/arsmagic/dyadic_shells/commit/58b7953b73828101296519fd58ee66a8806e5cb4) — Lean v4.33.1, Mathlib
  `0df444a360eaa60ab8c11dca51a86af692955474`. File links below point at that commit.
- **Levels.** **C** = second-kernel comparator (nanoda) + kernel build + axiom audit: the statement is restated in the Mathlib-only file [`MainResults.lean`](https://github.com/arsmagic/dyadic_shells/blob/58b7953b73828101296519fd58ee66a8806e5cb4/formal/MainResults.lean), the comparator checks the
  proof in [`Solution.lean`](https://github.com/arsmagic/dyadic_shells/blob/58b7953b73828101296519fd58ee66a8806e5cb4/formal/Solution.lean) has an identical type and replays it in nanoda (set in [`comparator.json`](https://github.com/arsmagic/dyadic_shells/blob/58b7953b73828101296519fd58ee66a8806e5cb4/formal/comparator.json)).
  **K** = kernel build + axiom audit (no second kernel): compiled by the pinned Lean kernel, axioms printed by [`DyadicShells/AxiomAudit.lean`](https://github.com/arsmagic/dyadic_shells/blob/58b7953b73828101296519fd58ee66a8806e5cb4/formal/DyadicShells/AxiomAudit.lean) in CI
  (only `propext`, `Classical.choice`, `Quot.sound`; `sorryAx` / `ofReduceBool` fail the build).
- **Axiom coverage.** `AxiomAudit.lean` does not print every declaration listed below; 22 further declarations are covered by [`AxiomAuditExtra.lean`](./AxiomAuditExtra.lean) (output in [`axiom-audit-extra.txt`](./axiom-audit-extra.txt), run by the author, not in CI). All printed sets are `propext`, `Classical.choice`, `Quot.sound`.
- **Caveat.** Lean checks proofs, not that a Lean statement says what the paper says. Statements below are copied from the
  sources; where the Lean form is not literally the paper's, the *Remark* column says so. No independent human review of
  statement fidelity has been performed.
- Not formalised: finite-range tests (§8 of the paper), Remark 4 (typo exponent in arXiv:2205.10074v1), Remarks 10, 11, 18
  (commentary), and the binary expansion identifying an offset with its set of bit positions (definition in `SparseFamily.lean`).

Notation: `passCard N` = number of `A ∈ ZMod (2^m)` with `A² − N` a square; `C_m(N)` in the paper.

## 1. v11.0.3 propositions (also in v11.11.04's formal base)

| Paper | Lean declaration (file) | Hypotheses and conclusion | Level |
|---|---|---|---|
| Prop. 3.1 | `DyadicShells.prop31_factor_recovery` ([`DyadicShells/Soundness.lean`](https://github.com/arsmagic/dyadic_shells/blob/58b7953b73828101296519fd58ee66a8806e5cb4/formal/DyadicShells/Soundness.lean)); statement `Prop31` | `p q` prime; `a b > 0`; `a, b < min p q`; `2A = a·p + b·q`; `t = a·p − A` (in ℤ) ⇒ `gcd(A+t, pq) = p ∧ gcd(A−t, pq) = q` | C |
| Prop. 4.1 | `DyadicShells.qr_exact_pass_count` ([`DyadicShells/QRSieve.lean`](https://github.com/arsmagic/dyadic_shells/blob/58b7953b73828101296519fd58ee66a8806e5cb4/formal/DyadicShells/QRSieve.lean)); statement `Prop41` | any finite field `F`, `ringChar F ≠ 2`, `N ≠ 0` ⇒ `#{A : A² − N square or 0} = (|F| + χ(N))/2` (Lean states it in ℤ with `/ 2`) | C |
| Prop. 4.2 | `DyadicShells.twoadic_saturation` ([`DyadicShells/TwoAdicSaturation.lean`](https://github.com/arsmagic/dyadic_shells/blob/58b7953b73828101296519fd58ee66a8806e5cb4/formal/DyadicShells/TwoAdicSaturation.lean)); statement `Prop42` | `N` odd, `N ≥ 3` ⇒ `∃ v ∀ m, 2^m ≤ 2^(2v+3)·#{A < 2^m : ∃ y, A² ≡ N + y² (mod 2^m)}` | C |

## 2. v11.11.04: statements of the paper

| Paper | Lean declaration (module) | Hypotheses and conclusion | Level | Remark |
|---|---|---|---|---|
| Lemma 5 | `isSqMod_odd_iff`, `dvd_four_of_isSqMod_even`, `isSqMod_four_mul_iff` ([`SquareCount.lean`](https://github.com/arsmagic/dyadic_shells/blob/58b7953b73828101296519fd58ee66a8806e5cb4/formal/SquareCount.lean)); `isSquare_two_pow_mul`, `isSquare_two_pow_mul_rev`, `sq_of_one_mod` ([`ClosedForms.lean`](https://github.com/arsmagic/dyadic_shells/blob/58b7953b73828101296519fd58ee66a8806e5cb4/formal/ClosedForms.lean)) | odd `a`, `m ≥ 3`: `IsSqMod m a ↔ a ≡ 1 (mod 8)`; `4t` square mod `2^(k+2)` ⇔ `t` square mod `2^k`; `w ≡ 1 (8)` ⇒ `2^(2e)·w` square mod every `2^k`; `2^s·w` square mod `2^k`, `w` odd, `s<k` ⇒ `s` even ∧ `w ≡ 1 (mod 2^min(3,k−s))` | K | Paper's single iff is split across these lemmas; no one declaration is literally Lemma 5 |
| Lemma 6 | `SquareCount.sqCard_closed` ([`SquareCount.lean`](https://github.com/arsmagic/dyadic_shells/blob/58b7953b73828101296519fd58ee66a8806e5cb4/formal/SquareCount.lean)) | `n ≥ 1` ⇒ `6·s(n) = 2^n + 9 − (−1)^n`; also `sqCard_add_two`, `sqCard_eq_card_zmod` (`s(n)` = number of squares of `ZMod (2^n)`) | K | |
| Lemma 7 (halving) | `SquareCount.isSqMod_four_mul_iff` | as above | K | |
| Lemma 8 | `DyadicShells.passCard_unit_sq_mul` ([`DyadicShells/TwoAdicExact.lean`](https://github.com/arsmagic/dyadic_shells/blob/58b7953b73828101296519fd58ee66a8806e5cb4/formal/DyadicShells/TwoAdicExact.lean)) | `u` unit of `ZMod n`, any `N` ⇒ `passCard (u²·N) = passCard N` | K, and within milestone A (C) | Paper: any finite commutative ring `R`; Lean: `ZMod n` |
| Prop. 9 | `DyadicShells.passCard_eq_of_modEq_eight` (same) | `N, N'` odd, `N ≡ N' (mod 8)` ⇒ `passCard N = passCard N'` mod `2^m` for all `m` | C (`Target4MilestoneA`) | |
| Theorem 1 | `ClosedForms.passCard_three_mod_four`, `passCard_five_mod_eight`, `passCard_one_mod_eight_even`, `passCard_one_mod_eight_odd`, `passCard_base`, `passCard_three_base`, `passCard_five_base`, `passCard_one_mod_eight_base` ([`ClosedForms.lean`](https://github.com/arsmagic/dyadic_shells/blob/58b7953b73828101296519fd58ee66a8806e5cb4/formal/ClosedForms.lean)) | `N ≡ 3 (4)`, `m ≥ 3` ⇒ `C_m = 2^(m−2)`; `N ≡ 5 (8)`, `m ≥ 5` ⇒ `2^(m−3)`; `N ≡ 1 (8)`: `3C_m = 2^(m−3)+16` (`m ≥ 6` even), `+20` (`m ≥ 5` odd); `C_1 = C_2 = 2` | C (`Target4MilestoneB`: the four closed forms and the density) | Paper's `C_m = 4·s(m−4)` for `N ≡ 1 (8)` is not stated in this form in Lean; the explicit closed forms are |
| Corollary 2 | `ClosedForms.passCard_density`; `DensityLimits.passDensity_gt`, `tendsto_passDensity_three`, `_five`, `tendsto_passDensity_one`, `passDensity_sharp` ([`DensityLimits.lean`](https://github.com/arsmagic/dyadic_shells/blob/58b7953b73828101296519fd58ee66a8806e5cb4/formal/DensityLimits.lean)) | `N` odd ⇒ `2^m < 24·C_m` (every `m`); `π_m = C_m/2^m → 1/4, 1/8, 1/24` for `N ≡ 3 (4)`, `5 (8)`, `1 (8)`; if `c ≤ π_m(N)` for all odd `N`, all `m`, then `c ≤ 1/24` | K; the bound `passCard_density` is also in C (`Target4MilestoneB`) | |
| Theorem 3 | `HyperbolicSieve.two_mul_card_hyperbolicSieve`, `card_hyperbolicSieve_eq_half` ([`HyperbolicSieve.lean`](https://github.com/arsmagic/dyadic_shells/blob/58b7953b73828101296519fd58ee66a8806e5cb4/formal/HyperbolicSieve.lean)) | `N, k` odd, `e ≥ 1` ⇒ `2·|L_{N,2^e,k}| = C_e(kN)` (and `|L| = C_e(kN)/2`) | C (`Target4MilestoneC`) | Table of small `e` and the `e ≥ 5` recursion in the paper are consequences of Theorem 1 and 3, not separate Lean theorems |
| Prop. 12 | `MultiplierPrime.passCard_multiplier_prime` ([`MultiplierPrime.lean`](https://github.com/arsmagic/dyadic_shells/blob/58b7953b73828101296519fd58ee66a8806e5cb4/formal/MultiplierPrime.lean)) | `p` odd prime, `K ∈ ℤ`, `p ∣ K`, `p² ∤ K`, `e ≥ 2` ⇒ `passCard (K : ZMod (p^e)) = p^e − p^(e−1)` | K | |
| Prop. 13 | `SparseBias.gate_three_mod_eight`, `gate_seven_mod_eight` ([`SparseBias.lean`](https://github.com/arsmagic/dyadic_shells/blob/58b7953b73828101296519fd58ee66a8806e5cb4/formal/SparseBias.lean)) | `8 ∣ 2^k`, `N ≡ 3` (resp. 7) `(mod 8)` ⇒ `A² − N` square in `ZMod (2^k)` ⇔ `A mod 8 ∈ {2, 6}` (resp. `{0, 4}`) | K | Equivalent to the paper's `A ≡ 2 (4)` / `A ≡ 0 (4)` |
| Prop. 14 | `SparseBias.gate_five_mod_eight`, `gate_five_count_mod32`, `castHom_N_five_cases` (same) | `32 ∣ 2^k`, `N ≡ 5 (mod 8)` ⇒ square ⇔ `A² − N ≡ 4 (mod 32)` | K | The "two classes `±s mod 16`" description is not a separate Lean statement |
| Prop. 15 | `SparseBias.no_finite_gate_one_mod_eight`, `passCard_one_succ_ne_two_mul` (same) | `N ≡ 1 (8)`, any `j` ⇒ `∃ m ≥ j, C_(m+1) ≠ 2·C_m` | K | Lean states the `C_(m+1) ≠ 2C_m` conclusion; the "not determined by `A mod 2^j`" wording is the paper's reading of it |
| Prop. 16 | `SparseFamily.sparse_pass_limit` ([`SparseFamily.lean`](https://github.com/arsmagic/dyadic_shells/blob/58b7953b73828101296519fd58ee66a8806e5cb4/formal/SparseFamily.lean)); ingredients `card_sparseSets`, `card_bad_le`, `bad_fraction_tendsto_zero`, `SparseBias.choose_pred_ratio_tendsto_zero`, `sum_choose_sub_two_le` | `r`, predicate `P` on ℕ with `A % 2^r = A' % 2^r → (P A ↔ P A')`, anchor `A₀`, bound `t` ⇒ `PF_(b,t)(A₀) → 1` if `P A₀`, else `0` as `b → ∞` | K | Lean takes `P` determined by `A mod 2^r` (no `r ≥ 1` needed); equivalent to the paper's gate form |
| Cor. 17(1) | `SparseFamily.cor17_three`, `cor17_seven`, `cor17_three_anchorfree`, `cor17_seven_anchorfree` | `k ≥ 3`, `N ≡ 3` (resp. 7) `(8)` ⇒ limit `= 1` if `A₀ % 4 = 2` (resp. `0`), else `0`; anchor-free `A₀ = 0`: limit `0` for `N ≡ 3`, `1` for `N ≡ 7` | K | Fixed level `k`, natural-number centres |
| Cor. 17(2) | `SparseFamily.cor17_five` | `k ≥ 5`, `N ≡ 5 (8)` ⇒ limit `= 1` if `(A₀² − N) % 32 = 4`, else `0` | K | |

Family model in Lean: `sparseSets b t` = bit-position sets `S ⊆ {0..b−1}` with `|S| ≤ t`, `offset S = Σ_(i∈S) 2^i`,
`passFrac P A₀ b t = #{S : P (A₀ + offset S)} / |sparseSets b t|`.

## 3. How to re-verify

From `formal/`: `lake exe cache get && lake build && lake env lean DyadicShells/AxiomAudit.lean`; the comparator runs in CI
(job `comparator`). See [README.md](./README.md) and the [CI workflow](https://github.com/arsmagic/dyadic_shells/actions/workflows/lean-formal.yml).
