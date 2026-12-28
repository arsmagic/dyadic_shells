/-
Dyadic Shells — statement-only file (six claims; built in CI and checked by the second-kernel comparator).

Mirrors the pattern of anthropics/formal-math `eth/MainResults.lean`:
this file has DEFINITIONS ONLY — no `theorem`, no proof. It imports Mathlib
and nothing else, so it can be read and compiled on its own. The point is to
make the human-equivalence-review surface ONE short, self-contained file:
whoever reads it knows exactly what the published Propositions 3.1 / 4.1 / 4.2
and the Target-4 milestone claim, with no dependence on the proof development.

The six `Prop`-valued definitions below are the claims:
  * `Prop31`  — soundness / factor recovery (published v11.0.3, Proposition 3.1).
  * `Prop41`  — exact quadratic-residue sieve count (Proposition 4.1).
  * `Prop42`  — uniform two-adic saturation lower bound (Proposition 4.2).
  * `Target4MilestoneA` — the `N mod 8` reduction of the exact two-adic count.
  * `Target4MilestoneB` — the exact closed forms for every odd residue class.
  * `Target4MilestoneC` — Hittmeir's hyperbolic-sieve identity mod `2^e`.

The inlined predicates `TwoAdicPass`, `PassingCenters`, `PassCard` are COPIES of
the definitions used in the proof files (`TwoAdicSaturation.lean`,
`QRSieve.lean`, `TwoAdicExact.lean`). They are written here against Mathlib
alone so that this file stands by itself. Each is definitionally equal to its
proof-side counterpart; `Solution.lean` discharges the claims by applying the
already-proved theorems (see the note there).
-/
import Mathlib

namespace DyadicShellsStatements

open Finset

/-! ### Inlined predicates (copies of the proof-side definitions) -/

/-- Copy of `DyadicShells.twoAdicPass`: `A` is a two-adic pass at level `m` for
`N` iff `A² ≡ N + y² (mod 2^m)` for some `y`. -/
def TwoAdicPass (N m A : ℕ) : Prop :=
  ∃ y : ℕ, Nat.ModEq (2 ^ m) (A ^ 2) (N + y ^ 2)

open Classical in
/-- Copy of `DyadicShells.passingCenters`: centers `A` with `A² − N` a square.
`Classical` matches the proof-side definition's decidability instance. -/
noncomputable def PassingCenters
    (F : Type*) [CommRing F] [Fintype F] [DecidableEq F] (N : F) : Finset F :=
  Finset.univ.filter (fun A => IsSquare (A ^ 2 - N))

open Classical in
/-- Copy of `DyadicShells.passCard`: number of residues `A mod n` with `A² − N`
a square mod `n`. -/
noncomputable def PassCard {n : ℕ} [NeZero n] (N : ZMod n) : ℕ :=
  (Finset.univ.filter fun A : ZMod n => IsSquare (A ^ 2 - N)).card

/-! ### The claims -/

/-- **Proposition 3.1 (soundness / factor recovery).** For primes `p, q`,
positive multipliers `a, b < min p q`, an anchored center `2A = a·p + b·q`, and
`t = a·p − A`, the exact gcds recover the factors:
`gcd(A + t, p·q) = p` and `gcd(A − t, p·q) = q`. -/
def Prop31 : Prop :=
  ∀ (p q a b : ℕ) (A t : ℤ),
    p.Prime → q.Prime → 0 < a → 0 < b → a < min p q → b < min p q →
    2 * A = (a : ℤ) * p + (b : ℤ) * q → t = (a : ℤ) * p - A →
    Int.gcd (A + t) ((p : ℤ) * q) = p ∧ Int.gcd (A - t) ((p : ℤ) * q) = q

/-- **Proposition 4.1 (exact QR sieve count).** In every finite field of odd
characteristic, for every nonzero `N`, the inclusive square-or-zero pass count
is exactly `(|F| + χ(N))/2`, where `χ` is the quadratic character. -/
def Prop41 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F],
    ringChar F ≠ 2 → ∀ (N : F), N ≠ 0 →
      ((PassingCenters F N).card : ℤ)
        = ((Fintype.card F : ℤ) + quadraticChar F N) / 2

open Classical in
/-- **Proposition 4.2 (uniform two-adic saturation).** For odd `N ≥ 3` there is
`v` (namely `v₂((N−1)/2)`) such that for every level `m` the number of passing
residues below `2^m` is at least `2^(m−(2v+3))`, i.e. `π_m(N) ≥ 2^(−(2v+3))`. -/
def Prop42 : Prop :=
  ∀ (N : ℕ), Odd N → 3 ≤ N →
    ∃ v : ℕ, ∀ m : ℕ,
      2 ^ m ≤ 2 ^ (2 * v + 3) *
        ((Finset.range (2 ^ m)).filter (fun A => TwoAdicPass N m A)).card

/-- **Target 4, milestone A (`N mod 8` reduction).** For odd integers
`N ≡ N' (mod 8)`, the two-adic pass counts modulo `2^m` coincide, for every
`m`. (Companion: `PassCard` is invariant under multiplication by a unit square.) -/
def Target4MilestoneA : Prop :=
  ∀ (m : ℕ) [NeZero (2 ^ m)] (N N' : ℤ),
    Odd N → Odd N' → N ≡ N' [ZMOD 8] →
      PassCard ((N : ℤ) : ZMod (2 ^ m)) = PassCard ((N' : ℤ) : ZMod (2 ^ m))

/-- **Target 4, milestone B (closed forms for the residue representatives).**
The exact two-adic pass count `C_m = PassCard` for every odd `N`, by class mod 8:
`N ≡ 3 (mod 4)` ⇒ `C_m = 2^(m-2)` (`m ≥ 3`, covers `N ≡ 3, 7 (mod 8)`);
`N ≡ 5 (mod 8)` ⇒ `C_m = 2^(m-3)` (`m ≥ 5`); `N ≡ 1 (mod 8)` ⇒
`3·C_m = 2^(m-3) + 16` for even `m ≥ 6` and `3·C_m = 2^(m-3) + 20` for odd
`m ≥ 5`; and the sharp unconditional density `2^m < 24·C_m` for every odd `N`. -/
def Target4MilestoneB : Prop :=
  (∀ (N : ℤ) (m : ℕ) [NeZero (2 ^ m)], N ≡ 3 [ZMOD 4] → 3 ≤ m →
      PassCard ((N : ℤ) : ZMod (2 ^ m)) = 2 ^ (m - 2)) ∧
  (∀ (N : ℤ) (m : ℕ) [NeZero (2 ^ m)], N ≡ 5 [ZMOD 8] → 5 ≤ m →
      PassCard ((N : ℤ) : ZMod (2 ^ m)) = 2 ^ (m - 3)) ∧
  (∀ (N : ℤ) (m : ℕ) [NeZero (2 ^ m)], N ≡ 1 [ZMOD 8] → 6 ≤ m → Even m →
      3 * PassCard ((N : ℤ) : ZMod (2 ^ m)) = 2 ^ (m - 3) + 16) ∧
  (∀ (N : ℤ) (m : ℕ) [NeZero (2 ^ m)], N ≡ 1 [ZMOD 8] → 5 ≤ m → Odd m →
      3 * PassCard ((N : ℤ) : ZMod (2 ^ m)) = 2 ^ (m - 3) + 20) ∧
  (∀ (N : ℤ) (m : ℕ) [NeZero (2 ^ m)], Odd N →
      2 ^ m < 24 * PassCard ((N : ℤ) : ZMod (2 ^ m)))

/-- Copy of `DyadicShells.HyperbolicSieve.hyperbolicSieveSet`: Hittmeir's
hyperbolic sieve set `L_{N,M,k} = { k·x + y : x·y = N }` as a finset of residues. -/
def HyperbolicSieveSet {M : ℕ} [NeZero M] (N k : ZMod M) : Finset (ZMod M) :=
  (Finset.univ.filter (fun p : ZMod M × ZMod M => p.1 * p.2 = N)).image
    (fun p => k * p.1 + p.2)

/-- **Target 4, milestone C (Theorem 3, doubled form).** For odd `N, k` and
`e ≥ 1`, twice the size of Hittmeir's hyperbolic sieve set `L_{N,2^e,k}` equals
the exact two-adic pass count `C_e(k·N) = PassCard`, i.e. `2·|L| = C_e(k·N)`
(equivalently `|L| = C_e(k·N)/2`). -/
def Target4MilestoneC : Prop :=
  ∀ (N k : ℤ) (e : ℕ) [NeZero (2 ^ e)], Odd N → Odd k → 1 ≤ e →
    2 * (HyperbolicSieveSet ((N : ℤ) : ZMod (2 ^ e)) ((k : ℤ) : ZMod (2 ^ e))).card
      = PassCard (((k * N : ℤ)) : ZMod (2 ^ e))

/-! ### Target A: the dyadic shell `(u, H-u, H+u)` -/

/-- Copy of `DyadicShells.ShellRange.defect`: the local defect `(v_p(m) - 1)⁺`.
Subtraction in `ℕ` is truncated, so this IS the positive part, with no side
condition — in `ℤ` the definition would be wrong. -/
def Defect (p m : ℕ) : ℕ := padicValNat p m - 1

/-- Copy of `DyadicShells.ShellRange.Z`: the shell's local defect at `p`, summed
over the three forms `u`, `H - u`, `H + u` in that order. -/
def ShellZ (p H u : ℕ) : ℕ := Defect p u + Defect p (H - u) + Defect p (H + u)

/-- Copy of `DyadicShells.ShellCounts.offsets`: the odd `u` with `0 < u < H`.
`range H` bounds above and `0` is even, so `0 < u < H` is captured with no extra
hypothesis. -/
def Offsets (H : ℕ) : Finset ℕ := (range H).filter (fun u => Odd u)

/-- Copy of `DyadicShells.ShellCounts.Cuu`: offsets with `M ∣ u`. -/
def CountUU (M H : ℕ) : ℕ := ((Offsets H).filter (fun u => M ∣ u)).card

/-- Copy of `DyadicShells.ShellCounts.CLL`: offsets with `M ∣ H - u`. -/
def CountLL (M H : ℕ) : ℕ := ((Offsets H).filter (fun u => M ∣ (H - u))).card

/-- Copy of `DyadicShells.ShellCounts.CRR`: offsets with `M ∣ H + u`. -/
def CountRR (M H : ℕ) : ℕ := ((Offsets H).filter (fun u => M ∣ (H + u))).card

/-- **Shell cut-off, divisibility form.** If `p² ≥ 2H` then `p²` divides none of
the three forms, because each lies in `(0, 2H)`. No primality hypothesis: this is
a property of the forms' range. -/
def ShellCutoff : Prop :=
  ∀ H u p : ℕ, 0 < u → u < H → 2 * H ≤ p ^ 2 →
    ¬ p ^ 2 ∣ u ∧ ¬ p ^ 2 ∣ (H - u) ∧ ¬ p ^ 2 ∣ (H + u)

/-- **Shell cut-off, defect form.** For `p² ≥ 2H` the shell's local defect at `p`
vanishes identically, for every offset in range. -/
def ShellDefectVanishes : Prop :=
  ∀ H u p : ℕ, 0 < u → u < H → 2 * H ≤ p ^ 2 → ShellZ p H u = 0

/-- **Shell exclusivity.** For an odd prime `p` and `H = 2^k`, at most one of the
three forms is divisible by `p`: each pair would force `p ∣ H` or `p ∣ 2H`. -/
def ShellExclusivity : Prop :=
  ∀ k u p : ℕ, Nat.Prime p → Odd p → u < 2 ^ k →
    ¬ (p ∣ u ∧ p ∣ (2 ^ k - u)) ∧
    ¬ (p ∣ u ∧ p ∣ (2 ^ k + u)) ∧
    ¬ (p ∣ (2 ^ k - u) ∧ p ∣ (2 ^ k + u))

/-- **First counting identity.** For even `H` and any modulus `M`, the reflection
`u ↦ H - u` is an involution of the odd offsets carrying `{M ∣ u}` onto
`{M ∣ H - u}`, so the two counts agree. `M` carries no hypothesis. -/
def ShellCountReflection : Prop :=
  ∀ H M : ℕ, Even H → CountUU M H = CountLL M H

/-- **Second counting identity.** For even `H` and any modulus `M`, the odd
multiples of `M` below `2H` split into those below `H` and those above, and none
equals `H` since `H` is even while the multiples counted are odd. -/
def ShellCountSplit : Prop :=
  ∀ H M : ℕ, Even H → CountUU M H + CountRR M H = CountUU M (2 * H)

/-- **Odd offsets, counted.** The odd numbers below `m` number `⌊m/2⌋`. -/
def ShellOffsetsCard : Prop :=
  ∀ m : ℕ, (Offsets m).card = m / 2

/-- **Closed form of the `u` count (A.7).** For odd `M`, the odd multiples of `M`
below `H` number `(⌊(H-1)/M⌋ + 1)/2`, computed with `ℕ` division throughout.
This is the note's `C_uu = ⌈(A-1)/2⌉` with `A = H/M`, stated without `ℝ`.
`H` carries no hypothesis; `Odd M` is needed, since an even `M` divides no odd
offset. -/
def ShellCountClosed : Prop :=
  ∀ H M : ℕ, Odd M → CountUU M H = ((H - 1) / M + 1) / 2

/-- **Closed form of the `R` count.** A consequence of the split identity
together with the closed form, not a separate count. -/
def ShellCountClosedRR : Prop :=
  ∀ H M : ℕ, Even H → Odd M →
    CountRR M H = ((2 * H - 1) / M + 1) / 2 - ((H - 1) / M + 1) / 2

/-- **Closed form of the total (A.8).** The three same-form counts add to the
count at `H` plus the count at `2H`, both in closed form. The deficit against
the limit model's `3H/(2M)` is the pair of ceiling defects of the note's
`f(A) = 1 - psi((A-1)/2) - psi(A-1/2)`; that real-valued reading is not part of
this statement. -/
def ShellCountTotalClosed : Prop :=
  ∀ H M : ℕ, Even H → Odd M →
    CountUU M H + CountLL M H + CountRR M H
      = ((H - 1) / M + 1) / 2 + ((2 * H - 1) / M + 1) / 2

/-- **Deficit bound.** The limit model expects `3H/(2M)` for the sum of the three
same-form counts. Cleared of denominators, the actual sum differs from that by at
most `2M`. This is the boundedness the analysis relies on, stated without real
numbers, ceilings, or division by `M`. -/
def ShellDeficitBound : Prop :=
  ∀ H M : ℕ, Even H → Odd M →
    2 * M * (CountUU M H + CountLL M H + CountRR M H) ≤ 3 * H + 2 * M ∧
    3 * H ≤ 2 * M * (CountUU M H + CountLL M H + CountRR M H) + 2 * M

/-- **Window, one form.** For odd `M`, the quantity `2M·C_uu + M` lies in the
window `[H, H + 2M)`. Since `2M·C_uu` is divisible by `2M`, this forces the
difference `2M·C_uu + M − H` to be the unique residue of `M − H` modulo `2M`.
`H` carries no hypothesis, and the upper bound is sharp. -/
def ShellWindow : Prop :=
  ∀ H M : ℕ, Odd M →
    H ≤ 2 * M * CountUU M H + M ∧ 2 * M * CountUU M H + M < H + 2 * M

/-- **Sawtooth, exactly.** Cleared of denominators, the three same-form counts
satisfy `2M·(C_uu + C_LL + C_RR) + 2M = 3H + r₁ + r₂`, where `r₁` and `r₂` are
the two differences bounded by `ShellWindow` at `H` and at `2H`. They are the
note's two ceiling defects, each scaled by `2M`, so the deficit against the limit
model's `3H/(2M)` is exactly `2M − r₁ − r₂`. `ShellDeficitBound` bounds that
deficit; this identifies it. -/
def ShellSawtooth : Prop :=
  ∀ H M : ℕ, Even H → Odd M →
    2 * M * (CountUU M H + CountLL M H + CountRR M H) + 2 * M
      = 3 * H + (2 * M * CountUU M H + M - H)
        + (2 * M * CountUU M (2 * H) + M - 2 * H)

/-- Copy of `DyadicShells.ShellSawtooth.psi`: the ceiling defect. -/
noncomputable def Psi (x : ℝ) : ℝ := (⌈x⌉ : ℝ) - x

/-- Copy of `DyadicShells.ShellSawtooth.sawtooth`: the sawtooth of Target A. -/
noncomputable def Sawtooth (A : ℝ) : ℝ := 1 - Psi ((A - 1) / 2) - Psi (A - 1 / 2)

/-- **The sawtooth bridge, over the reals.** For even `H` and odd `M`, the real
sawtooth at `A = H/M` is exactly the deficit of the three same-form counts
against the limit model's `3A/2`. Where `ShellSawtooth` states this in `ℕ` as an
identity between residues, this states it in `ℝ` with the ceiling defects
themselves, which is the form the analytic arguments start from. -/
def ShellSawtoothReal : Prop :=
  ∀ H M : ℕ, Even H → Odd M →
    Sawtooth ((H : ℝ) / (M : ℝ))
      = 3 * (H : ℝ) / (2 * (M : ℝ)) - ((CountUU M H + CountLL M H + CountRR M H : ℕ) : ℝ)

/-- **The sawtooth below `A = 1`.** Both branches, over the reals. The
first-moment reduction needs these because its cut-off is at `sqrt (2H)`, not
`sqrt H`, so the integral reaches `A = 1/2`; they were proved but sat off the
statement surface, where the second kernel does not see them. -/
def SawtoothBelowOne : Prop :=
  (∀ A : ℝ, 1 / 2 < A → A < 1 → Sawtooth A = 3 * A / 2 - 1)
    ∧ (∀ A : ℝ, 0 < A → A ≤ 1 / 2 → Sawtooth A = 3 * A / 2)

/-- **The sharp bound on the sawtooth**, with its witness above. Every analytic
argument over this sawtooth uses `|f| <= 3/4` as its trivial bound below the
polylogarithmic cut; until now that bound was prose only. -/
def SawtoothAbsLe : Prop :=
  (∀ A : ℝ, |Sawtooth A| ≤ 3 / 4) ∧ Sawtooth (5 / 2 : ℝ) = 3 / 4

end DyadicShellsStatements
