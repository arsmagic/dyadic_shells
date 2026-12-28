# Formal verification status — Dyadic Shells

**Mathematical author:** Arsen A. Khachatryan (SibarS Labs; ORCID 0009-0006-7629-3833).

**Scope note (19 Dec 2026).** The corrigendum [Version 11.11.05](https://doi.org/10.5281/zenodo.25410824) restates what the verification covers and lists differences between the Lean statements and the paper text; where it differs from the wording of v11.11.04 (abstract, Section 9) or of this file, the corrigendum prevails.

**Current state.** All results of the paper [Version 11.11.04](https://doi.org/10.5281/zenodo.24576427) (27 Nov 2026), and
Propositions 3.1, 4.1, 4.2 of v11.0.3, are Lean-proved. Verified commit named in the paper:
[`58b7953`](https://github.com/arsmagic/dyadic_shells/commit/58b7953b73828101296519fd58ee66a8806e5cb4), Lean v4.33.1,
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. **That pin is a historical snapshot and `main` has moved past it.**

**Three states, kept apart.**

1. **Verification of v11.11.04 — historical, fixed.** Commit `58b7953`, Lean v4.33.1, Mathlib
   `0df444a360eaa60ab8c11dca51a86af692955474`. Independent rebuild on 2026-12-18 at `a70454b` (fresh clone,
   `lake exe cache get && lake build`, 8736 jobs): build completed successfully; 94 `depends on axioms` lines,
   only `propext` / `Classical.choice` / `Quot.sound` subsets; in-repo audit reports 32 declarations, all axioms
   permitted; no `sorryAx`, `ofReduceBool` or `sorry` warnings.

2. **Corrigendum additions (11.11.05).** `FidelityGaps.lean` (`8607aaa`) closes four statement-fidelity gaps
   of the corrigendum; `AxiomAuditExtra.lean` prints the axioms of 22 declarations that `AxiomAudit.lean` did
   not list. These extend the corrigendum’s scope, not the v11.11.04 verification.

3. **New research lines — covered by no published verification claim.** `TwoAdicCoordinate.lean` (`2bdc22c`,
   `9a5d0bd`) — Research Response IV-B, Propositions 2 and 3 at finite level. `ShellRange.lean` and
   `ShellCounts.lean` (`1a33d3d`, `dee1826`, `264354a`, `971a1d2`, `b8dc8b0`, `7ab1d79`) — the shell range,
   exclusivity, the two counting identities and the closed forms of the abc / Target A line. In total, since
   `58b7953`, `main` has gained **+1377 / −20 lines of Lean across twelve files, six of them new**, in eleven
   non-merge commits (`AxiomAuditExtra.lean` entered through a merge commit rather than its own diff). The new
   files are `FidelityGaps.lean`, `AxiomAuditExtra.lean`, `TwoAdicCoordinate.lean`, `ShellRange.lean`,
   `ShellCounts.lean` and `ShellSawtooth.lean`. Coverage of the abc preprint v1.3.1 is audited in
   [`ABC_COVERAGE_AUDIT.md`](./ABC_COVERAGE_AUDIT.md): of 32 numbered statements, one is partially covered and
   none fully. The Target A statements, their Lean declarations and their assurance levels are listed in
   section 2a of `THEOREM_REGISTRY.md`, which now carries more rows than the note has numbered statements
   (A.8d, A.8f, A.8g, A.8h, A.8s). Of the note's own statements, those needing no real analysis are
   machine-checked; **three are proved by hand — A.9, A.10 and the first-moment bias** — A.11 was withdrawn,
   and none is open. The higher-power constant, proved by dominated convergence after this note was written,
   is hand-proved as well.

   *Verification record for state 4.* Verified at `a8fc91a` (the sharp bound on the sawtooth and the
   values below `A = 1` on the statement surface, 28 December 2026), Lean v4.33.1, Mathlib
   `0df444a360eaa60ab8c11dca51a86af692955474`. In-repo axiom audit: **101 declarations, all axioms
   permitted**; no `sorryAx`, `ofReduceBool` or `native_decide`. Second-kernel comparator: **21 theorem
   names** in `comparator.json`, matched by twenty-one `sorry` statements in `Challenge.lean` and
   twenty-one proofs in `Solution.lean`. Local full build at `a8fc91a`: all default targets built,
   **8746 jobs**, no errors; the audit printed `Audited 101 declarations; all axioms are permitted`.
   CI for state 4 ran on `227d08f`, the documentation commit pushed alongside it, whose Lean sources
   and `comparator.json` are **identical** to `a8fc91a` (`git diff a8fc91a 227d08f` over `*.lean`,
   `comparator.json` and `lakefile.toml` is empty; the two differ only in five documentation files):
   Lean formal verification run `52359134483`, second-kernel comparator run `52359134427`
   (`lean4export` + `nanoda`, run under `landrun`), No-LaTeX-sources run `52359134651` — all three
   successful. GitHub Actions attaches a push-triggered run to the head commit of the push, so the
   state-4 commit itself carries no check runs; this is the same arrangement already recorded for
   `f8d0ebc` and `f82eaec`.

   *What state 4 adds.* `SawtoothAbsLe` puts `|f| ≤ 3/4` on the comparator surface. That bound is the
   trivial bound every analytic argument over this sawtooth uses below the polylogarithmic cut, and it
   had been prose only, so the kernel did not see one of the inputs those arguments rest on.
   `SawtoothBelowOne` puts both branches of the values below `A = 1` there too, which raises the whole
   first-moment chain from level K to level C: its cut-off is at `√(2H)`, not `√H`, so the reduction
   reaches `A = 1/2` and depends on exactly those two lemmas.

   *Verification record for state 3 (superseded by state 4).* Verified at `f8d0ebc` (merge of `formal/sawtooth-statement-surface`, 28 December 2026), Lean v4.33.1,
   Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. That is the last commit which changed Lean sources
   or the comparator; documentation-only commits after it do not change state 3, and the next code merge
   requires a new record. In-repo axiom audit: **94 declarations, all axioms permitted** (`propext`,
   `Classical.choice`, `Quot.sound` subsets only); no `sorryAx`, `ofReduceBool` or `native_decide`. Second-kernel
   comparator: **19 theorem names** in `comparator.json`, matched by nineteen `sorry` statements in
   `Challenge.lean` and nineteen proofs in `Solution.lean`. CI at `f8d0ebc` itself (push to
   `main`): Lean formal verification run `52198249773`, second-kernel comparator run `52198249745`
   (`lean4export` + `nanoda`, run under `landrun`), No-LaTeX-sources run `52198249784` — all three
   successful.

   *What the nineteenth name adds.* `ShellSawtoothReal` is **the first real-valued statement to
   reach the comparator surface**: the other eighteen are statements about `ℕ` and `ZMod`, so until
   this merge the second kernel had never been handed `Real`, `Int.ceil` or the classical choice in
   `FloorRing ℝ`. A green `lake build` says nothing about this, since it exercises Lean's own
   kernel; the comparator run above is the evidence that `nanoda` accepts the construction.

   *On pull requests.* The last two merges were made locally with `--no-ff` rather than through a
   GitHub pull request, so they have push-triggered runs only; earlier rows in the trail below also
   cite pull-request builds. The code and the kernel are the same either way.

   *How `main` got here.* Every commit below was pushed to `main` and carries three successful
   push-triggered runs (Lean formal verification / second-kernel comparator / No-LaTeX-sources).
   The declaration count is `wanted.size` as reported by `DyadicShells/AxiomAudit.lean`'s own
   `logInfo` line, which is the figure used throughout this file.

   | commit | PR | audited declarations | comparator names | run ids |
   |---|---|---|---|---|
   | `2360671` | #31, 26 Dec | 82 | 15 | `51980178484` / `51980178630` / `51980178627` |
   | `58bda4c` | #32, 26 Dec | 82 | 15 | `51985450403` / `51985450476` / `51985450387` |
   | `99f18ec` | #33, 26 Dec | 83 | 16 | `51993891551` / `51993891696` / `51993891737` |
   | `1217cf9` | #34, 27 Dec | 86 | 18 | `52121302788` / `52121302919` / `52121302858` |
   | `6bff0d9` | #35, 27 Dec | 86 | 18 | `52133193927` / `52133193821` / `52133193830` |
   | `9b5e0e7` | sawtooth bridge, 27 Dec | 94 | 18 | `52162624766` / `52162624821` / `52162624799` |
   | `f8d0ebc` | statement surface, 28 Dec | 94 | 19 | `52198249773` / `52198249745` / `52198249784` |
   | `a8fc91a` | sharp bound; values below `A = 1` on the surface, 28 Dec | 101 | 21 | `52359134483` / `52359134427` / `52359134651` (on `227d08f`, identical Lean sources) |

   *Local full builds.* At `a8fc91a`: all default targets built, **8746 jobs**, no errors; the audit
   printed `Audited 101 declarations; all axioms are permitted`, and `Challenge.lean` reported its
   twenty-one expected `sorry` warnings and no others. At `f82eaec`, whose Lean sources and
   `comparator.json` were identical to `f8d0ebc`: **8746 jobs**, `Audited 94 declarations`, nineteen
   expected `sorry` warnings. The 8744-job figure recorded earlier was taken at
   `2360671` and is superseded. The pull-request builds green on the head of PR #31 were runs
   `51978980916` and `51978980964`; the two merges of 27–28 December have push-triggered runs only,
   as noted above.

   *A correction that was itself wrong, and how to avoid repeating it.* Commit `7150857` changed
   the figure at `2360671` from 82 to 86 and the current figure to 90, on the strength of a static
   recount of the `wanted` array. **Those numbers were wrong and 82 was right.** The recount
   collected every backtick-prefixed identifier inside the array, and the array contains comment
   lines that mention declarations in backticks — four such names, added with PR #28 — so every
   figure from `9caf917` onward came out four too high. The true series is 32, 57, 74, 76, 82, 82,
   83, 86, 86, 94, 94, 101 at `58b7953`, `f4402e5`, `9caf917`, `589db28`, `2360671`, `58bda4c`,
   `99f18ec`, `1217cf9`, `6bff0d9`, `9b5e0e7`, `f8d0ebc`, `a8fc91a`. **Any recount of this figure must skip comment lines**, or
   better, be read off the audit's own `logInfo` line rather than reconstructed from source: the
   local full build at `9b5e0e7` printed `Audited 94 declarations; all axioms are permitted`, and
   that line is the figure's source of truth. The `ShellSawtooth` comment added with this merge
   carries no backticked identifiers, and says why.

   Graphify is skipped on a billing cap and is not a verification check. The audited declarations are listed in `DyadicShells/AxiomAudit.lean`; the
   statement-fidelity differences for the Target A rows are held in an internal working note, available on
   request, and summarised in the *Remark* column of `THEOREM_REGISTRY.md`.

   *What this does not show.* That the Lean statements mean what the manuscript statements mean. The mapping
   is read off the two texts by hand, as is the correspondence for every earlier statement; see the Caveat in
   `THEOREM_REGISTRY.md`. A green build shows what Lean accepts, not that a Lean statement says what the paper
   says.

Per-statement
table: [THEOREM_REGISTRY.md](./THEOREM_REGISTRY.md). The Target 1–3 sections below keep their original CI
baselines (Lean 4.24.0, run numbers); the project was later moved to the v4.33.1 pin and the same files are rebuilt and
axiom-audited by every CI run. An external human referee review has not been performed.

**Additional axiom audit (2026-12-19).** The registry rows for 22 declarations (Lemma 5 helpers, Lemma 6, Theorem 1 base cases and `passCard_three_mod_four`/`passCard_five_mod_eight`, Corollary 2, Theorem 3 hyperbolic sieve, Proposition 12, and `card_sparseSets`/`card_bad_le` of Proposition 16) were not printed by `DyadicShells/AxiomAudit.lean`. They are covered by [`AxiomAuditExtra.lean`](./AxiomAuditExtra.lean), run from `formal/` as `lake env lean AxiomAuditExtra.lean 2>&1 | tee axiom-audit-extra.txt` by the author on a clean macOS build of a fresh clone at `a70454b`; the unedited output is [`axiom-audit-extra.txt`](./axiom-audit-extra.txt): all 22 depend only on `propext`, `Classical.choice`, `Quot.sound`. This file is not run in CI. It addresses axioms only, not whether a Lean statement matches the paper's statement.

## Target 1: Soundness and factor recovery

**Mathematical status: Lean-proved.** The full soundness/recovery claims of
v11.0.3 Proposition 3.1 are covered by `DyadicShells/Soundness.lean`,
including both signs in the converse; see `THEOREM_MAPPING.md`.

- [x] Weighted difference-of-squares identity and factor divisibility.
- [x] Arbitrary exact-square factorization (`k=1`).
- [x] Planted-factor recovery under explicitly derived cross-coprimality.
- [x] Corollary from published prime and multiplier bounds, with `t` constructed.
- [x] Properness of the recovered prime factors.
- [x] General weighted certificate distinguishes factorization of `k*n`
      from recovery of a proper divisor of `n`.
- [x] Both signs of the converse: `d = gcd(A ± t, n)` and
      `1 < d < |n|` imply `d` is a proper divisor of `|n|`.
- [x] Concrete counterexample `n=35,k=3,A=53,t=52` is checked.
- [x] Technical comparison with the **published PDF**, v11.0.3,
      p. 3, Proposition 3.1 and Definition 3.2 (2026-10-28).
- [x] Lean 4.24.0 and pinned Mathlib v4.24.0: successful CI and axiom audit
      (baseline: [run #16](https://github.com/arsmagic/dyadic_shells/actions/runs/40663159966)).
- [x] The formal project and proof files are present on `main`.
- [ ] External, independent human mathematical peer review (recommended
      before a new formal-verification paper; **not** a Lean proof gap).

### Source-to-code fidelity

The source assumes `n=p*q` for distinct odd primes `p,q`, and
coprime positive odd multipliers `a,b < min(p,q)`, with a planted
anchored center satisfying `a*p+b*q=2*A`. The Lean corollary proves
factor recovery for **all** primes `p,q` and positive `a,b` within
these bounds given `2*A=a*p+b*q`, a mathematically *stronger* statement:
the source's distinctness, oddness, `gcd(a,b)=1`, and anchored-center
membership are not needed for the algebraic recovery implication.
The source's `t=(a*p-b*q)/2` is encoded as `t=a*p-A`.
The converse is formalized for both `A+t` and `A-t`, including the
explicit proper-divisor bounds. This is a technical equivalence review,
**not** an independent published referee report.

### Machine proof and axiom policy

GitHub Actions runs `lake build`, the `#print axioms` report from
`DyadicShells/AxiomAudit.lean`, and rejects `sorry`/`admit`.
The baseline axiom audit (run #16) listed only `propext`,
`Classical.choice`, and `Quot.sound`, with no `sorryAx`
or `Lean.ofReduceBool`. The new both-sign corollary is included in the
same automated audit in subsequent builds.
Source and diagnostics: [Lean workflow](https://github.com/arsmagic/dyadic_shells/actions/workflows/lean-formal.yml).

## Target 2: Exact quadratic-residue sieve count

**Mathematical status: Lean-proved.** The exact square-or-zero sieve
pass count of v11.0.3 Proposition 4.1 is formalized in
`DyadicShells/QRSieve.lean`, in a form valid for **every** finite field
of odd characteristic and **every** `N ≠ 0` — strictly more general than
the source's prime-field statement; see `THEOREM_MAPPING.md`.

- [x] Difference-of-squares conic parametrization `qrPairsEquivNonzero`
      (`|F|−1` solution pairs for `N ≠ 0`, characteristic ≠ 2).
- [x] Zero-center count `qr_zero_center_count` via Mathlib
      `quadraticChar_card_sqrts`.
- [x] Exact character sum `∑_A χ(A²−N) = −1` (`qr_quadratic_character_sum`).
- [x] Pointwise inclusive square-or-zero indicator identity
      `2·1_{IsSquare z} = 1 + χ(z) + 1_{z=0}`.
- [x] Exact count `2·#pass = |F| + χ(N)` and `#pass = (|F|+χ(N))/2`
      (`qr_exact_pass_count_double`, `qr_exact_pass_count`); the zero
      residue is counted as passing, as the source requires.
- [x] Lean 4.24.0 and pinned Mathlib v4.24.0: successful CI build and
      axiom audit
      ([run #35](https://github.com/arsmagic/dyadic_shells/actions/runs/40697899551),
      commit `2e03d72`).
- [ ] External, independent human mathematical peer review (recommended;
      **not** a Lean proof gap).

### Machine proof and axiom policy (Target 2)

The axiom audit for run #35 lists all five Target 2 declarations
(`qr_zero_center_count`, `qrPairs_count_as_character_sum`,
`qr_quadratic_character_sum`, `qr_exact_pass_count_double`,
`qr_exact_pass_count`) as depending only on `propext`,
`Classical.choice`, and `Quot.sound`, with no `sorryAx` or
`Lean.ofReduceBool`; `sorry`/`admit` are rejected in the same run.
No equidistribution, independent-filter, or probabilistic hypothesis is
introduced.

## Target 3: Uniform two-adic saturation

**Mathematical status: Lean-proved.** Proposition 4.2's uniform lower
bound on the two-adic pass density is formalized in
`DyadicShells/TwoAdicSaturation.lean` as `twoadic_saturation`: for odd
`N ≥ 3` there is `v = v₂((N-1)/2)` such that for every `m`

  `2^m ≤ 2^(2v+3) · #{A < 2^m : A²-N is a square mod 2^m}`,

i.e. the pass proportion `π_m(N) ≥ 2^(-(2v+3))`, uniformly in `m`.

- [x] Hensel square-lifting `isSquare_mod_two_pow_of_one_mod_eight`
      (`c ≡ 1 mod 8 ⇒ ∀ k, ∃ y, y² ≡ c mod 2^k`) and `odd² ≡ 1 mod 8`.
- [x] The whole residue class `A ≡ 2^v·w + 1 (mod 2^(2v+3))` is
      two-adically square at every level (`class_passesZ`,
      `twoAdicPass_of_classN`), via the `2`-adic decomposition
      `(N-1)/2 = 2^v·w`, `w` odd.
- [x] Monotone descent `twoAdicPass_of_succ` (squareness mod `2^(m+1)`
      ⇒ mod `2^m`), the monotonicity ingredient of `π_m`.
- [x] The density count: injecting the arithmetic progression
      `r + j·2^(2v+3)` of passing residues gives `#pass ≥ 2^(m-(2v+3))`.
- [x] Lean 4.24.0 and pinned Mathlib v4.24.0: successful CI build and
      axiom audit
      ([run #44](https://github.com/arsmagic/dyadic_shells/actions/runs/40716469544),
      commit `768e425`).
- [ ] External, independent human mathematical peer review (recommended;
      **not** a Lean proof gap).

### Machine proof and axiom policy (Target 3)

The axiom audit for run #44 lists all Target 3 declarations
(`odd_sq_modEq_one_eight`, `isSquare_mod_two_pow_of_one_mod_eight`,
`twoAdicPass_of_succ`, `class_passesZ`, `twoAdicPass_of_intWitness`,
`twoAdicPass_of_classN`, `twoAdicPass_congr`, `twoadic_saturation`) as
depending only on `propext`, `Classical.choice`, `Quot.sound` (two of them
only on `propext`), with no `sorryAx` or `Lean.ofReduceBool`;
`sorry`/`admit` are rejected in the same run. The proof is purely
arithmetic/Hensel: no equidistribution or probabilistic hypothesis.

## Target 4: Exact two-adic pass counts (milestones A, B and C)

**Mathematical status: milestones A, B and C all Lean-proved.**
Published in v11.7.23 and carried into v11.11.04: exact `C_m(N) = #{A mod 2^m : A²-N square}`
for every odd `N` and `m`, the sharp uniform bound `π_m(N) > 1/24`, and
`|L_{N,2^e,k}| = C_e(kN)/2` for Hittmeir's hyperbolic sieve sets. Milestone A
(the `N mod 8` reduction) and milestone B (the closed forms for every odd class
and the unconditional density) and milestone C (Hittmeir's hyperbolic-sieve
identity, Theorem 3) are all machine-verified.

- [x] Unit-square invariance `passCard_unit_sq_mul` (any `ZMod n`):
`#{A : A²-u²N square} = #{A : A²-N square}` for a unit `u`.
- [x] Reduction to `N mod 8` `passCard_eq_of_modEq_eight`: odd `N ≡ N' (mod 8)`
have equal pass counts modulo every `2^m`.
- [x] Lean 4.24.0 and pinned Mathlib v4.24.0: successful CI build and axiom audit
([run #42462026945](https://github.com/arsmagic/dyadic_shells/actions/runs/42462026945),
branch `formal/target4-twoadic-exact`); axioms only `propext`, `Classical.choice`,
`Quot.sound`.
- [x] Milestone B: closed forms for every odd class (merged to `main`, PR #13):
`N ≡ 3 (mod 4)` ⇒ `C_m = 2^(m-2)` (`passCard_three_mod_four`, covers `3,7 mod 8`);
`N ≡ 5 (mod 8)` ⇒ `C_m = 2^(m-3)` (`passCard_five_mod_eight`); `N ≡ 1 (mod 8)` ⇒
`3·C_m = 2^(m-3)+16` even `m`, `+20` odd `m` (`passCard_one_mod_eight_even/odd`);
and the now-unconditional density `2^m < 24·C_m` (`passCard_density`). Lean
v4.33.1, Mathlib `0df444a…`; axioms only `propext`, `Classical.choice`,
`Quot.sound`, no `sorryAx`.
- [x] Milestone B independent re-check: restated in the Mathlib-only statement
surface as `DyadicShellsStatements.Target4MilestoneB` (`MainResults.lean`),
proved in `Solution.lean`, and accepted by the second-kernel comparator (nanoda)
listed in `comparator.json`.
- [x] Milestone C (Theorem 3): `|L_{N,2^e,k}| = C_e(k·N)/2` for odd `N, k`,
`e ≥ 1`, formalized in `HyperbolicSieve.lean` as `two_mul_card_hyperbolicSieve`
(doubled form `2·|L| = C_e(k·N)`) and `card_hyperbolicSieve_eq_half` (the `/2`
form); restated on the statement surface as `Target4MilestoneC` and accepted by
the second-kernel comparator (nanoda). Axioms only `propext`, `Classical.choice`,
`Quot.sound`, no `sorryAx`.

**Statement-fidelity gaps closed after the corrigendum (2026-12-19).** The corrigendum [Version 11.11.05](https://doi.org/10.5281/zenodo.25410824) lists eight differences between the Lean statements and the paper text (its item C2). Four of them have since been closed in [`FidelityGaps.lean`](./FidelityGaps.lean), whose 13 declarations are part of the CI axiom audit (45 declarations at the time; 101 at `a8fc91a`):

| C2 item | Closed by |
| --- | --- |
| 2. `C_m(N) = 4 s(m-4)` for `N ≡ 1 (mod 8)` is not a Lean statement | `passCard_one_mod_eight_eq_four_sqCard` (`m ≥ 4`; an arithmetic identity between the two closed forms and Stangl's count, not a bijective proof) |
| 3. the two classes `±s (mod 16)` of Proposition 14 are not formalised | `gate_five_two_classes` (odd `s` with `s² ≡ N+4 (mod 32)`, the two classes distinct, and passing at level `k ≥ 5` equivalent to `A ≡ ±s (mod 16)`) |
| 5. Proposition 16 and Corollary 17 are proved for natural-number centres; negative centres are not covered | `sparse_pass_limit_int`, `cor17_three_int`, `cor17_seven_int`, `cor17_five_int` for `A₀ : ℤ`. The rest of that item stands: the predicate is still periodic modulo `2^r` at a fixed sieve level, and the identification of an offset with its set of bit positions is still the model, not a formalised binary expansion |
| 6. Lemma 8 is formalised for `ℤ/nℤ`, not for an arbitrary finite commutative ring | `passCardRing_unit_sq_mul`, with `passCard_eq_passCardRing` tying it to the `ZMod n` count |

Items 1, 4, 7 and 8 of C2 stand. Statement fidelity is still compared with the paper by the author alone; no independent human review has been performed.

## Target 5: remaining results of v11.11.04

All kernel-built; axioms printed by `DyadicShells/AxiomAudit.lean` for part of them and by `AxiomAuditExtra.lean` (run by the author, not in CI) for 22 further declarations (axioms only `propext`, `Classical.choice`,
`Quot.sound`; CI fails on `sorryAx`/`ofReduceBool`); not in the comparator set.

- [x] Lemma 6 (squares modulo `2^n`): `SquareCount.lean`, `sqCard_closed`.
- [x] Corollary 2 (bound, limits `1/4, 1/8, 1/24`, sharpness): `DensityLimits.lean`, `ClosedForms.lean`.
- [x] Proposition 12 (prime dividing the multiplier once): `MultiplierPrime.lean`, `passCard_multiplier_prime`.
- [x] Propositions 13–15 (gates; no finite gate for `N ≡ 1 mod 8`): `SparseBias.lean`.
- [x] Proposition 16, Corollary 17 (sparse-offset families): `SparseFamily.lean`, `SparseBiasAsymp.lean`.
- Convention: the identification of an offset `z < 2^b` with its set of bit positions is a definition, not a formalised step.

## Remaining items

- None in Lean. No separate DOI is assigned to the formalization files; they are cited via the paper.
- [ ] Independent human review of source-to-code fidelity (recommended, not performed).

**All targets are Lean-proved.** Experimental performance,
FP-MITM complexity, and novelty are outside the scope of these formal
proofs; an external human referee review is still recommended.

AI assistance was used in preparing the formalization; the mathematical
author remains responsible for claims in any later scientific publication.
