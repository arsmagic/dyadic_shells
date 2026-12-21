/-
  IV-B §7 — finite-level formalisation of the two-adic coordinate.
  Route: the congruence and the exact valuation are facts about a truncated
  sum; no `PadicInt`, no summability argument, no 2-adic logarithm (Mathlib
  has none).  What this does NOT give: the series as an element of `ℤ_[2]`,
  isometry, or bijectivity on `ℤ_[2]^×`.
-/
import Mathlib

namespace DyadicShells.TwoAdicCoordinate

/-- Truncated coordinate series of IV-B, with explicit inverses: `v` stands for
an inverse of `u`, `w j` for an inverse of `2j+1`, modulo the working modulus. -/
def coordSum (H v : ℤ) (w : ℕ → ℤ) (J : ℕ) : ℤ :=
  ∑ j ∈ Finset.range J, H ^ (2 * j) * w j * v ^ (2 * j + 1)

variable {k J : ℕ} {v : ℤ} {w : ℕ → ℤ}

lemma pow_two_k_pow (m : ℕ) :
    ((2 : ℤ) ^ k) ^ (2 * m) = ((2 : ℤ) ^ (2 * k)) ^ m := by
  rw [pow_mul]
  congr 1
  rw [← pow_mul, mul_comm]

lemma odd_not_two_dvd {n : ℤ} (h : Odd n) : ¬ ((2 : ℤ) ∣ n) := by
  rw [Int.dvd_iff_emod_eq_zero]
  rw [Int.odd_iff] at h
  omega

/-- Each term of index `j ≥ 1` carries the factor `H ^ (2j) = 2 ^ (2kj)`. -/
theorem dvd_term (j : ℕ) :
    (2 : ℤ) ^ (2 * k) ∣ (2 ^ k : ℤ) ^ (2 * (j + 1)) * w (j + 1) * v ^ (2 * (j + 1) + 1) := by
  refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _
  rw [pow_two_k_pow]
  exact dvd_pow_self _ (Nat.succ_ne_zero j)

/-- Each term of index `j ≥ 2` carries `2 ^ (4k)`. -/
theorem dvd_tail_term (j : ℕ) :
    (2 : ℤ) ^ (4 * k) ∣ (2 ^ k : ℤ) ^ (2 * (j + 1 + 1)) * w (j + 1 + 1) * v ^ (2 * (j + 1 + 1) + 1) := by
  refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _
  have h4 : (2 : ℤ) ^ (4 * k) = ((2 : ℤ) ^ (2 * k)) ^ 2 := by
    rw [← pow_mul]; congr 1; omega
  rw [pow_two_k_pow, h4]
  exact pow_dvd_pow _ (by omega)

/-- **Congruence** (IV-B Proposition 2): the truncated series agrees with the
inverse of `u` modulo `2 ^ (2k)`, for every truncation length `J ≥ 1`. -/
theorem coordSum_congr_inv (hw0 : w 0 = 1) (hJ : 1 ≤ J) :
    coordSum (2 ^ k) v w J ≡ v [ZMOD 2 ^ (2 * k)] := by
  obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, (Nat.succ_pred_eq_of_pos hJ).symm⟩
  unfold coordSum
  rw [Finset.sum_range_succ']
  have h0 : (2 ^ k : ℤ) ^ (2 * 0) * w 0 * v ^ (2 * 0 + 1) = v := by simp [hw0]
  rw [h0]
  have hdvd : (2 : ℤ) ^ (2 * k) ∣
      ∑ j ∈ Finset.range J', (2 ^ k : ℤ) ^ (2 * (j + 1)) * w (j + 1) * v ^ (2 * (j + 1) + 1) :=
    Finset.dvd_sum fun j _ => dvd_term j
  have h : (∑ j ∈ Finset.range J', (2 ^ k : ℤ) ^ (2 * (j + 1)) * w (j + 1) * v ^ (2 * (j + 1) + 1))
      ≡ 0 [ZMOD 2 ^ (2 * k)] := (Int.modEq_zero_iff_dvd).mpr hdvd
  simpa using h.add_right v

/-- `2 ^ (2k)` divides the deviation. -/
theorem two_pow_dvd_sub (hw0 : w 0 = 1) (hJ : 1 ≤ J) :
    (2 : ℤ) ^ (2 * k) ∣ coordSum (2 ^ k) v w J - v :=
  dvd_sub_comm.mp (Int.modEq_iff_dvd.mp (coordSum_congr_inv hw0 hJ))

/-- The deviation, split at the `j = 1` term. -/
theorem coordSum_sub_eq (hw0 : w 0 = 1) (J' : ℕ) :
    coordSum (2 ^ k) v w (J' + 2) - v
      = (∑ j ∈ Finset.range J', (2 ^ k : ℤ) ^ (2 * (j + 1 + 1)) * w (j + 1 + 1) * v ^ (2 * (j + 1 + 1) + 1))
        + 2 ^ (2 * k) * (w 1 * v ^ 3) := by
  unfold coordSum
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : (2 ^ k : ℤ) ^ (2 * 0) * w 0 * v ^ (2 * 0 + 1) = v := by simp [hw0]
  have h1 : (2 ^ k : ℤ) ^ (2 * (0 + 1)) * w (0 + 1) * v ^ (2 * (0 + 1) + 1)
      = 2 ^ (2 * k) * (w 1 * v ^ 3) := by
    have : ((2 : ℤ) ^ k) ^ (2 * (0 + 1)) = (2 : ℤ) ^ (2 * k) := by
      rw [pow_two_k_pow]; simp
    rw [this]; ring_nf
  rw [h0, h1]
  ring

/-- **Exact valuation** (IV-B Proposition 3): `2 ^ (2k+1)` does not divide the
deviation, so `v₂(A − u⁻¹) = 2k` exactly, provided the truncation keeps the
`j = 1` term and `w 1`, `v` are odd. -/
theorem not_two_pow_succ_dvd_sub (hk : 1 ≤ k) (hw0 : w 0 = 1)
    (hv : Odd v) (hw1 : Odd (w 1)) (J' : ℕ) :
    ¬ ((2 : ℤ) ^ (2 * k + 1) ∣ coordSum (2 ^ k) v w (J' + 2) - v) := by
  intro hcon
  rw [coordSum_sub_eq hw0] at hcon
  have htail : (2 : ℤ) ^ (2 * k + 1) ∣
      ∑ j ∈ Finset.range J', (2 ^ k : ℤ) ^ (2 * (j + 1 + 1)) * w (j + 1 + 1) * v ^ (2 * (j + 1 + 1) + 1) := by
    refine dvd_trans (pow_dvd_pow 2 (by omega)) (Finset.dvd_sum fun j _ => dvd_tail_term j)
  have hmain : (2 : ℤ) ^ (2 * k + 1) ∣ 2 ^ (2 * k) * (w 1 * v ^ 3) := by
    simpa using dvd_sub hcon htail
  rw [pow_succ] at hmain
  have h2 : (2 : ℤ) ∣ w 1 * v ^ 3 := by
    have hne : ((2 : ℤ) ^ (2 * k)) ≠ 0 := by positivity
    exact (mul_dvd_mul_iff_left hne).mp hmain
  exact odd_not_two_dvd (hw1.mul (hv.pow)) h2


/-- **Proposition 2 at finite level.** Lengthening the truncation from `J₁` to
any `J₂ > J₁` changes the sum by something of valuation exactly `2 k J₁`.  This
is the step that controls the truncation error, and so the step that licenses
passing from a truncated sum to the series; it is stated here for the only
object available without `PadicInt`, namely the difference of two truncations. -/
theorem valuation_of_truncation_step (hk : 1 ≤ k) (hv : Odd v) {J₁ J₂ : ℕ}
    (h12 : J₁ < J₂) (hwJ : Odd (w J₁)) :
    (2 : ℤ) ^ (2 * k * J₁) ∣ coordSum (2 ^ k) v w J₂ - coordSum (2 ^ k) v w J₁ ∧
      ¬ ((2 : ℤ) ^ (2 * k * J₁ + 1) ∣
          coordSum (2 ^ k) v w J₂ - coordSum (2 ^ k) v w J₁) := by
  have hsplit : coordSum (2 ^ k) v w J₂ - coordSum (2 ^ k) v w J₁
      = (2 ^ k : ℤ) ^ (2 * J₁) * w J₁ * v ^ (2 * J₁ + 1)
        + ∑ j ∈ Finset.Ico (J₁ + 1) J₂,
            (2 ^ k : ℤ) ^ (2 * j) * w j * v ^ (2 * j + 1) := by
    unfold coordSum
    rw [← Finset.sum_Ico_eq_sub _ (le_of_lt h12),
        Finset.sum_eq_sum_Ico_succ_bot h12]
  have hpow : ((2 : ℤ) ^ (2 * k)) ^ J₁ = (2 : ℤ) ^ (2 * k * J₁) := by
    rw [← pow_mul]
  have hhead : (2 ^ k : ℤ) ^ (2 * J₁) * w J₁ * v ^ (2 * J₁ + 1)
      = 2 ^ (2 * k * J₁) * (w J₁ * v ^ (2 * J₁ + 1)) := by
    rw [pow_two_k_pow, hpow, mul_assoc]
  have htail : (2 : ℤ) ^ (2 * k * J₁ + 1) ∣
      ∑ j ∈ Finset.Ico (J₁ + 1) J₂, (2 ^ k : ℤ) ^ (2 * j) * w j * v ^ (2 * j + 1) := by
    refine Finset.dvd_sum fun j hj => ?_
    have hjj : J₁ + 1 ≤ j := (Finset.mem_Ico.mp hj).1
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _
    rw [pow_two_k_pow]
    have : (2 : ℤ) ^ (2 * k * J₁ + 1) ∣ ((2 : ℤ) ^ (2 * k)) ^ (J₁ + 1) := by
      rw [← pow_mul]
      exact pow_dvd_pow 2 (by nlinarith)
    exact dvd_trans this (pow_dvd_pow _ hjj)
  constructor
  · rw [hsplit, hhead]
    exact dvd_add (Dvd.intro _ rfl) (dvd_trans (pow_dvd_pow 2 (by omega)) htail)
  · intro hcon
    rw [hsplit, hhead] at hcon
    have hmain : (2 : ℤ) ^ (2 * k * J₁ + 1) ∣
        2 ^ (2 * k * J₁) * (w J₁ * v ^ (2 * J₁ + 1)) := by
      simpa using dvd_sub hcon htail
    rw [pow_succ] at hmain
    have hne : ((2 : ℤ) ^ (2 * k * J₁)) ≠ 0 := by positivity
    exact odd_not_two_dvd (hwJ.mul (hv.pow)) ((mul_dvd_mul_iff_left hne).mp hmain)

/-! ### Statements with `v` tied to an actual inverse

The theorems above quantify over free `v` and `w`, which makes them strong but
means that, read in isolation, neither says anything about inversion: the
witness `v = 1`, `w = (1,1,0,0,…)` satisfies every hypothesis. The two
corollaries below carry `u` and a genuine inverse hypothesis, so they cannot be
satisfied vacuously, and they are the statements the research note's
Proposition 3 actually makes. -/

/-- **The truncated series is an inverse of `u` modulo `2^(2k)`.** -/
theorem mul_coordSum_congr_one (hw0 : w 0 = 1) (hJ : 1 ≤ J) {u : ℤ}
    (huv : u * v ≡ 1 [ZMOD 2 ^ (2 * k)]) :
    u * coordSum (2 ^ k) v w J ≡ 1 [ZMOD 2 ^ (2 * k)] :=
  ((coordSum_congr_inv hw0 hJ).mul_left u).trans huv

lemma coprime_two_pow_of_odd {u : ℤ} (hu : Odd u) (m : ℕ) :
    IsCoprime ((2 : ℤ) ^ m) u :=
  (Int.prime_two.coprime_iff_not_dvd.mpr (odd_not_two_dvd hu)).pow_left

/-- **The inverse is attained to precision exactly `2k`**: `2^(2k+1)` does not
divide `u * A - 1`, so `v₂(u * A - 1) = 2k` and hence `v₂(A - u⁻¹) = 2k`. -/
theorem not_two_pow_succ_dvd_mul_coordSum_sub_one (hk : 1 ≤ k) (hw0 : w 0 = 1)
    (hv : Odd v) (hw1 : Odd (w 1)) (J' : ℕ) {u : ℤ} (hu : Odd u)
    (huv : u * v ≡ 1 [ZMOD 2 ^ (2 * k + 1)]) :
    ¬ ((2 : ℤ) ^ (2 * k + 1) ∣ u * coordSum (2 ^ k) v w (J' + 2) - 1) := by
  intro hcon
  refine not_two_pow_succ_dvd_sub hk hw0 hv hw1 J' ?_
  have huv' : (2 : ℤ) ^ (2 * k + 1) ∣ u * v - 1 :=
    dvd_sub_comm.mp (Int.modEq_iff_dvd.mp huv)
  have hmul : (2 : ℤ) ^ (2 * k + 1) ∣ u * (coordSum (2 ^ k) v w (J' + 2) - v) := by
    have := dvd_sub hcon huv'
    simpa [mul_sub] using this
  exact (coprime_two_pow_of_odd hu (2 * k + 1)).dvd_of_dvd_mul_left hmul

end DyadicShells.TwoAdicCoordinate

