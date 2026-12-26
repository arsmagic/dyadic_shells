/-
  Target A §4a and §4e — the two range lemmas for the dyadic shell.

  Setting: `H = 2 ^ k`, offset `u` with `0 < u < H`, and the three forms
  `u`, `L = H - u`, `R = H + u`, all lying in the open interval `(0, 2H)`.

  Route: both results are statements about divisibility inside a bounded
  range, proved from `Nat.le_of_dvd` and from `p ∣ 2 ^ n → p = 2`. No
  analysis, no asymptotics, no probability.

  What this does NOT give: the counting identities of §4f, anything about
  the averages `E_k`, and nothing asymptotic in `k`.

  Statement-fidelity notes, for a reader checking that these say what the
  note claims:
  * `defect p m` is `padicValNat p m - 1` in `ℕ`, where subtraction is
    truncated, so it *is* `(v_p(m) - 1)⁺` of the note, with no side condition.
  * the cut-off hypothesis is written `2 * H ≤ p ^ 2`, which is `p ≥ √(2H)`
    without introducing a real square root.
  * `Z` sums the defect over the three forms in the order `u`, `L`, `R`.
  * `sq_not_dvd_forms` and `Z_eq_zero_of_two_mul_le_sq` do **not** assume `p`
    prime: the cut-off is a statement about the range alone, and holds for any
    modulus. Primality enters only in the exclusivity results below.
-/
import Mathlib

namespace DyadicShells.ShellRange

/-- The local defect of `m` at `p`: `(v_p(m) - 1)⁺`, truncated subtraction in `ℕ`. -/
def defect (p m : ℕ) : ℕ := padicValNat p m - 1

/-- The shell's local defect at `p`, summed over the three forms `u`, `H - u`, `H + u`. -/
def Z (p H u : ℕ) : ℕ := defect p u + defect p (H - u) + defect p (H + u)

section Range

/-- A positive integer below `B` has no divisor that is at least `B`. -/
lemma not_dvd_of_lt_of_le {m q B : ℕ} (hm : 0 < m) (hmB : m < B) (hBq : B ≤ q) :
    ¬ q ∣ m := by
  intro h
  have hle : q ≤ m := Nat.le_of_dvd hm h
  omega

variable {H u p : ℕ}

/-- Each of the three forms is positive. -/
lemma forms_pos (hu : 0 < u) (huH : u < H) :
    0 < u ∧ 0 < H - u ∧ 0 < H + u := by
  refine ⟨hu, ?_, ?_⟩ <;> omega

/-- Each of the three forms lies below `2H`. -/
lemma forms_lt_two_mul (hu : 0 < u) (huH : u < H) :
    u < 2 * H ∧ H - u < 2 * H ∧ H + u < 2 * H := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- **Cut-off lemma, divisibility form** (§4a). If `p ^ 2 ≥ 2H` then `p ^ 2`
divides none of the three forms, because each is positive and below `2H`. -/
theorem sq_not_dvd_forms (hu : 0 < u) (huH : u < H) (hp : 2 * H ≤ p ^ 2) :
    ¬ p ^ 2 ∣ u ∧ ¬ p ^ 2 ∣ (H - u) ∧ ¬ p ^ 2 ∣ (H + u) := by
  obtain ⟨h1, h2, h3⟩ := forms_pos hu huH
  obtain ⟨g1, g2, g3⟩ := forms_lt_two_mul hu huH
  exact ⟨not_dvd_of_lt_of_le h1 g1 hp,
         not_dvd_of_lt_of_le h2 g2 hp,
         not_dvd_of_lt_of_le h3 g3 hp⟩

/-- If `p ^ 2` does not divide `m`, the `p`-adic valuation of `m` is at most one. -/
lemma padicValNat_le_one_of_sq_not_dvd {m : ℕ} (h : ¬ p ^ 2 ∣ m) :
    padicValNat p m ≤ 1 := by
  by_contra hlt
  have h2 : 2 ≤ padicValNat p m := by omega
  exact h ((pow_dvd_pow p h2).trans (pow_padicValNat_dvd (p := p) (n := m)))

/-- **Cut-off lemma, defect form** (§4a): for `p ^ 2 ≥ 2H` the shell's local
defect at `p` vanishes identically, for every offset `u` in range. -/
theorem Z_eq_zero_of_two_mul_le_sq (hu : 0 < u) (huH : u < H) (hp : 2 * H ≤ p ^ 2) :
    Z p H u = 0 := by
  obtain ⟨d1, d2, d3⟩ := sq_not_dvd_forms hu huH hp
  have e1 : defect p u = 0 :=
    Nat.sub_eq_zero_of_le (padicValNat_le_one_of_sq_not_dvd d1)
  have e2 : defect p (H - u) = 0 :=
    Nat.sub_eq_zero_of_le (padicValNat_le_one_of_sq_not_dvd d2)
  have e3 : defect p (H + u) = 0 :=
    Nat.sub_eq_zero_of_le (padicValNat_le_one_of_sq_not_dvd d3)
  rw [Z, e1, e2, e3]

end Range

section Exclusivity

/-- A prime dividing a power of two is `2`. -/
lemma eq_two_of_dvd_two_pow {p n : ℕ} (hp : p.Prime) (h : p ∣ 2 ^ n) : p = 2 :=
  (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)

/-- An odd prime divides no power of two. -/
lemma not_dvd_two_pow_of_odd {p n : ℕ} (hp : p.Prime) (hodd : Odd p) :
    ¬ p ∣ 2 ^ n := by
  intro h
  have hp2 : p = 2 := eq_two_of_dvd_two_pow hp h
  rw [Nat.odd_iff, hp2] at hodd
  omega

variable {k u p : ℕ}

/-- **Exclusivity, pair `u`, `L`** (§4e): `p ∣ u` and `p ∣ H - u` force
`p ∣ H = 2 ^ k`, since `u + (H - u) = H`. -/
theorem not_dvd_u_and_L (hp : p.Prime) (hodd : Odd p) (huH : u < 2 ^ k) :
    ¬ (p ∣ u ∧ p ∣ (2 ^ k - u)) := by
  rintro ⟨h1, h2⟩
  have hd : p ∣ u + (2 ^ k - u) := dvd_add h1 h2
  have hsum : u + (2 ^ k - u) = 2 ^ k := by omega
  rw [hsum] at hd
  exact not_dvd_two_pow_of_odd hp hodd hd

/-- **Exclusivity, pair `u`, `R`** (§4e): `p ∣ u` and `p ∣ H + u` force
`p ∣ H`, since `(H + u) - u = H`. -/
theorem not_dvd_u_and_R (hp : p.Prime) (hodd : Odd p) :
    ¬ (p ∣ u ∧ p ∣ (2 ^ k + u)) := by
  rintro ⟨h1, h2⟩
  have hd : p ∣ (2 ^ k + u) - u := Nat.dvd_sub h2 h1
  have hsub : (2 ^ k + u) - u = 2 ^ k := by simp
  rw [hsub] at hd
  exact not_dvd_two_pow_of_odd hp hodd hd

/-- **Exclusivity, pair `L`, `R`** (§4e): `p ∣ H - u` and `p ∣ H + u` force
`p ∣ 2H = 2 ^ (k + 1)`, since `(H - u) + (H + u) = 2H`. -/
theorem not_dvd_L_and_R (hp : p.Prime) (hodd : Odd p) (huH : u < 2 ^ k) :
    ¬ (p ∣ (2 ^ k - u) ∧ p ∣ (2 ^ k + u)) := by
  rintro ⟨h1, h2⟩
  have hd : p ∣ (2 ^ k - u) + (2 ^ k + u) := dvd_add h1 h2
  have hpow : (2 : ℕ) ^ (k + 1) = 2 ^ k + 2 ^ k := by
    rw [pow_succ, Nat.mul_two]
  have hsum : (2 ^ k - u) + (2 ^ k + u) = 2 ^ (k + 1) := by omega
  rw [hsum] at hd
  exact not_dvd_two_pow_of_odd hp hodd hd

/-- **Exclusivity lemma** (§4e): for an odd prime `p`, at most one of the three
forms of the shell is divisible by `p`. Consequently the shell's defect `Z p H u`
receives a contribution from at most one form — which is why the limit law
`P(ζ_p ≥ j) = 3 p^(-(j+1))` is a disjoint-union count for the aggregate, and not
a sum of three independent per-form contributions. -/
theorem at_most_one_form_dvd (hp : p.Prime) (hodd : Odd p) (huH : u < 2 ^ k) :
    ¬ (p ∣ u ∧ p ∣ (2 ^ k - u)) ∧
    ¬ (p ∣ u ∧ p ∣ (2 ^ k + u)) ∧
    ¬ (p ∣ (2 ^ k - u) ∧ p ∣ (2 ^ k + u)) :=
  ⟨not_dvd_u_and_L hp hodd huH, not_dvd_u_and_R hp hodd, not_dvd_L_and_R hp hodd huH⟩

end Exclusivity

end DyadicShells.ShellRange
