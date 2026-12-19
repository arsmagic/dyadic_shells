/-
Statement-fidelity gaps of the corrigendum (Version 11.11.05), closed in Lean.

  G1 (C2.2)  C_m(N) = 4 s(m-4) for N ≡ 1 (mod 8), m ≥ 4.
  G2 (C2.3)  N ≡ 5 (mod 8): the passing centres are exactly the two classes
             A ≡ ±s (mod 16) with s² ≡ N+4 (mod 32).
  G3 (C2.5)  Proposition 16 and Corollary 17 for an arbitrary INTEGER anchor A₀
             (the existing versions take A₀ : ℕ).
  G4 (C2.6)  Lemma 8 (unit-square invariance) for an arbitrary finite commutative ring.

No statement of an existing file is changed; everything here is new.
-/
import Mathlib
import DyadicShells.TwoAdicExact
import ClosedForms
import SquareCount
import SparseBias
import SparseFamily

namespace DyadicShells.FidelityGaps

open Finset Filter Topology
open DyadicShells DyadicShells.ClosedForms DyadicShells.SparseBias DyadicShells.SparseFamily
open scoped Classical

/-! ## G1.  `C_m(N) = 4·s(m-4)` for `N ≡ 1 (mod 8)`

The paper writes the `N ≡ 1 (mod 8)` count as four times Stangl's square count,
`C_m(N) = 4 s(m-4)` for `m ≥ 4`.  Only the two closed forms were formalised.
This is the arithmetic identity between them; it is not a bijective proof. -/

theorem passCard_one_mod_eight_eq_four_sqCard (N : ℤ) (hN : N ≡ 1 [ZMOD 8]) (m : ℕ)
    (hm : 4 ≤ m) [NeZero (2 ^ m)] :
    passCard ((N : ZMod (2 ^ m))) = 4 * SquareCount.sqCard (m - 4) := by
  rcases Nat.lt_or_ge m 5 with hm4 | hm5
  · have hm4' : m = 4 := by omega
    subst hm4'
    rw [passCard_one_mod_eight_base N hN]
    norm_num [SquareCount.sqCard_zero]
  · have hs := SquareCount.sqCard_closed (m - 4) (by omega)
    have h2 : (2 : ℤ) ^ (m - 3) = 2 * 2 ^ (m - 4) := by
      rw [show m - 3 = (m - 4) + 1 by omega, pow_succ]
      ring
    rcases Nat.even_or_odd m with hpar | hpar
    · have hm6 : 6 ≤ m := by
        rcases hpar with ⟨j, hj⟩
        omega
      have hev : Even (m - 4) := by
        rcases hpar with ⟨j, hj⟩
        exact ⟨j - 2, by omega⟩
      have hC := passCard_one_mod_eight_even N hN m hm6 hpar
      rw [hev.neg_one_pow] at hs
      have hCZ : (3 : ℤ) * (passCard ((N : ZMod (2 ^ m))) : ℤ) = 2 ^ (m - 3) + 16 := by
        exact_mod_cast hC
      rw [h2] at hCZ
      have hfin : (passCard ((N : ZMod (2 ^ m))) : ℤ)
          = 4 * (SquareCount.sqCard (m - 4) : ℤ) := by linarith
      exact_mod_cast hfin
    · have hodd : Odd (m - 4) := by
        rcases hpar with ⟨j, hj⟩
        exact ⟨j - 2, by omega⟩
      have hC := passCard_one_mod_eight_odd N hN m hm5 hpar
      rw [hodd.neg_one_pow] at hs
      have hCZ : (3 : ℤ) * (passCard ((N : ZMod (2 ^ m))) : ℤ) = 2 ^ (m - 3) + 20 := by
        exact_mod_cast hC
      rw [h2] at hCZ
      have hfin : (passCard ((N : ZMod (2 ^ m))) : ℤ)
          = 4 * (SquareCount.sqCard (m - 4) : ℤ) := by linarith
      exact_mod_cast hfin

/-! ## Integer-valued centres

`PassNat` takes `A : ℕ`.  The paper's centres are integers, so we add the integer
predicate and the integer form of the three gates. -/

/-- `A : ℤ` passes at level `k` for `N`: `A² − N` is a square in `ZMod (2^k)`. -/
def PassInt (k : ℕ) (N : ℤ) (A : ℤ) : Prop :=
  IsSquare ((A : ZMod (2 ^ k)) ^ 2 - ((N : ℤ) : ZMod (2 ^ k)))

/-- On natural-number centres `PassInt` is `PassNat`. -/
theorem passInt_natCast (k : ℕ) (N : ℤ) (A : ℕ) :
    PassInt k N (A : ℤ) ↔ PassNat k N A := by
  unfold PassInt PassNat
  push_cast
  rfl

private theorem eight_dvd' {k : ℕ} (hk : 3 ≤ k) : (8 : ℕ) ∣ 2 ^ k := by
  have h := pow_dvd_pow (2 : ℕ) hk
  rwa [show (2 : ℕ) ^ 3 = 8 by norm_num] at h

private theorem thirtytwo_dvd' {k : ℕ} (hk : 5 ≤ k) : (32 : ℕ) ∣ 2 ^ k := by
  have h := pow_dvd_pow (2 : ℕ) hk
  rwa [show (2 : ℕ) ^ 5 = 32 by norm_num] at h

theorem passInt_three_iff {k : ℕ} (hk : 3 ≤ k) (N : ℤ) (hN : N ≡ 3 [ZMOD 8]) (A : ℤ) :
    PassInt k N A ↔ A % 4 = 2 := by
  have h8 := eight_dvd' hk
  unfold PassInt
  rw [gate_three_mod_eight h8 N hN ((A : ℤ) : ZMod (2 ^ k)), map_intCast,
    show (2 : ZMod 8) = ((2 : ℤ) : ZMod 8) by norm_num,
    show (6 : ZMod 8) = ((6 : ℤ) : ZMod 8) by norm_num,
    ZMod.intCast_eq_intCast_iff, ZMod.intCast_eq_intCast_iff]
  simp only [Int.ModEq]
  omega

theorem passInt_seven_iff {k : ℕ} (hk : 3 ≤ k) (N : ℤ) (hN : N ≡ 7 [ZMOD 8]) (A : ℤ) :
    PassInt k N A ↔ A % 4 = 0 := by
  have h8 := eight_dvd' hk
  unfold PassInt
  rw [gate_seven_mod_eight h8 N hN ((A : ℤ) : ZMod (2 ^ k)), map_intCast,
    show (0 : ZMod 8) = ((0 : ℤ) : ZMod 8) by norm_num,
    show (4 : ZMod 8) = ((4 : ℤ) : ZMod 8) by norm_num,
    ZMod.intCast_eq_intCast_iff, ZMod.intCast_eq_intCast_iff]
  simp only [Int.ModEq]
  omega

theorem passInt_five_iff {k : ℕ} (hk : 5 ≤ k) (N : ℤ) (hN : N ≡ 5 [ZMOD 8]) (A : ℤ) :
    PassInt k N A ↔ (A ^ 2 - N) % 32 = 4 := by
  have h32 := thirtytwo_dvd' hk
  unfold PassInt
  rw [gate_five_mod_eight h32 N hN ((A : ℤ) : ZMod (2 ^ k))]
  have hc : ZMod.castHom h32 (ZMod 32)
      (((A : ℤ) : ZMod (2 ^ k)) ^ 2 - ((N : ℤ) : ZMod (2 ^ k)))
      = ((A ^ 2 - N : ℤ) : ZMod 32) := by
    simp [map_sub, map_pow, map_intCast]
  rw [hc, show (4 : ZMod 32) = ((4 : ℤ) : ZMod 32) by norm_num,
    ZMod.intCast_eq_intCast_iff]
  simp [Int.ModEq]

/-! ## G2.  The two classes `A ≡ ±s (mod 16)` for `N ≡ 5 (mod 8)`

Proposition 14 of the paper: for `N ≡ 5 (mod 8)` and `m ≥ 5` the passing centres are
exactly the two residue classes `A ≡ ±s (mod 16)`, where `s² ≡ N+4 (mod 32)`.  Only the
value form `A² − N ≡ 4 (mod 32)` was formalised. -/

private theorem five_class_core (c s N A : ℤ)
    (hcs : (c = 5 ∧ s = 3) ∨ (c = 13 ∧ s = 7) ∨ (c = 21 ∧ s = 5) ∨ (c = 29 ∧ s = 1))
    (hN32 : N % 32 = c) :
    (A ^ 2 - N) % 32 = 4 ↔ (A ≡ s [ZMOD 16] ∨ A ≡ -s [ZMOD 16]) := by
  obtain ⟨r, hr0, hr16, hrA⟩ : ∃ r : ℤ, 0 ≤ r ∧ r < 16 ∧ A % 16 = r :=
    ⟨A % 16, Int.emod_nonneg A (by norm_num), Int.emod_lt_of_pos A (by norm_num), rfl⟩
  have h16 : A ≡ r [ZMOD 16] := by
    show A % 16 = r % 16
    omega
  have hsq : A ^ 2 % 32 = r ^ 2 % 32 := sq_modEq_of_modEq_sixteen h16
  simp only [Int.ModEq]
  generalize hX : A ^ 2 = X at hsq ⊢
  rcases hcs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    interval_cases r <;> (try norm_num at hsq) <;> (try norm_num) <;> omega

/-- **Proposition 14, class form.**  For `N ≡ 5 (mod 8)` and `k ≥ 5` there is an odd `s`
with `s² ≡ N+4 (mod 32)` whose two classes `±s (mod 16)` are distinct and are exactly the
passing centres at level `k`. -/
theorem gate_five_two_classes {k : ℕ} (hk : 5 ≤ k) (N : ℤ) (hN : N ≡ 5 [ZMOD 8]) :
    ∃ s : ℤ, Odd s ∧ s ^ 2 ≡ N + 4 [ZMOD 32] ∧ ¬ (s ≡ -s [ZMOD 16]) ∧
      ∀ A : ℤ, PassInt k N A ↔ (A ≡ s [ZMOD 16] ∨ A ≡ -s [ZMOD 16]) := by
  have hN8 : N % 8 = 5 % 8 := hN
  have hcases : N % 32 = 5 ∨ N % 32 = 13 ∨ N % 32 = 21 ∨ N % 32 = 29 := by omega
  have hpow3 : (3 : ℤ) ^ 2 = 9 := by norm_num
  have hpow7 : (7 : ℤ) ^ 2 = 49 := by norm_num
  have hpow5 : (5 : ℤ) ^ 2 = 25 := by norm_num
  have hpow1 : (1 : ℤ) ^ 2 = 1 := by norm_num
  rcases hcases with h | h | h | h
  · refine ⟨3, Int.odd_iff.mpr (by norm_num), ?_, ?_, ?_⟩
    · show (3 : ℤ) ^ 2 % 32 = (N + 4) % 32
      rw [hpow3]; omega
    · show ¬ ((3 : ℤ) % 16 = (-3) % 16)
      omega
    · intro A
      rw [passInt_five_iff hk N hN A]
      exact five_class_core 5 3 N A (Or.inl ⟨rfl, rfl⟩) h
  · refine ⟨7, Int.odd_iff.mpr (by norm_num), ?_, ?_, ?_⟩
    · show (7 : ℤ) ^ 2 % 32 = (N + 4) % 32
      rw [hpow7]; omega
    · show ¬ ((7 : ℤ) % 16 = (-7) % 16)
      omega
    · intro A
      rw [passInt_five_iff hk N hN A]
      exact five_class_core 13 7 N A (Or.inr (Or.inl ⟨rfl, rfl⟩)) h
  · refine ⟨5, Int.odd_iff.mpr (by norm_num), ?_, ?_, ?_⟩
    · show (5 : ℤ) ^ 2 % 32 = (N + 4) % 32
      rw [hpow5]; omega
    · show ¬ ((5 : ℤ) % 16 = (-5) % 16)
      omega
    · intro A
      rw [passInt_five_iff hk N hN A]
      exact five_class_core 21 5 N A (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) h
  · refine ⟨1, Int.odd_iff.mpr (by norm_num), ?_, ?_, ?_⟩
    · show (1 : ℤ) ^ 2 % 32 = (N + 4) % 32
      rw [hpow1]; omega
    · show ¬ ((1 : ℤ) % 16 = (-1) % 16)
      omega
    · intro A
      rw [passInt_five_iff hk N hN A]
      exact five_class_core 29 1 N A (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) h

/-! ## G3.  Proposition 16 and Corollary 17 for integer anchors -/

open Classical in
/-- Number of members of `F_{b,t}(A₀)` with an INTEGER anchor whose centre passes `P`. -/
noncomputable def passCountZ (P : ℤ → Prop) (A₀ : ℤ) (b t : ℕ) : ℕ :=
  ((sparseSets b t).filter fun S => P (A₀ + (offset S : ℤ))).card

/-- The pass fraction of `F_{b,t}(A₀)` for an integer anchor. -/
noncomputable def passFracZ (P : ℤ → Prop) (A₀ : ℤ) (b t : ℕ) : ℝ :=
  (passCountZ P A₀ b t : ℝ) / ((sparseSets b t).card : ℝ)

/-- **Proposition 16 for integer anchors.**  Reduces to the natural-number version by
shifting the anchor by a multiple of `2^r`, which changes no residue and no pass. -/
theorem sparse_pass_limit_int (r : ℕ) (P : ℤ → Prop)
    (hP : ∀ A A' : ℤ, A ≡ A' [ZMOD (2 ^ r : ℤ)] → (P A ↔ P A')) (A₀ : ℤ) (t : ℕ) :
    Tendsto (fun b : ℕ => passFracZ P A₀ b t) atTop (𝓝 (if P A₀ then 1 else 0)) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℕ, -A₀ ≤ (c : ℤ) := ⟨A₀.natAbs, by omega⟩
  have hpow : (1 : ℤ) ≤ 2 ^ r := by
    have h := Nat.one_le_pow r 2 (by norm_num)
    exact_mod_cast h
  have h0 : 0 ≤ (c : ℤ) * (2 ^ r - 1) :=
    mul_nonneg (Int.natCast_nonneg c) (by linarith)
  have hring : (c : ℤ) * (2 ^ r - 1) = (c : ℤ) * 2 ^ r - (c : ℤ) := by ring
  have hnn : 0 ≤ A₀ + (c : ℤ) * 2 ^ r := by
    rw [hring] at h0; linarith
  obtain ⟨A₀', hcast⟩ : ∃ n : ℕ, (n : ℤ) = A₀ + (c : ℤ) * 2 ^ r :=
    ⟨_, Int.toNat_of_nonneg hnn⟩
  have hmod : ((A₀' : ℕ) : ℤ) ≡ A₀ [ZMOD (2 ^ r : ℤ)] := by
    rw [hcast]
    exact Int.modEq_iff_dvd.mpr ⟨-(c : ℤ), by ring⟩
  have hP' : ∀ A A' : ℕ, A % 2 ^ r = A' % 2 ^ r → (P (A : ℤ) ↔ P (A' : ℤ)) := by
    intro A A' h
    apply hP
    show (A : ℤ) % (2 ^ r : ℤ) = (A' : ℤ) % (2 ^ r : ℤ)
    have h' := congrArg (fun k : ℕ => (k : ℤ)) h
    push_cast at h'
    exact h'
  have hlim := sparse_pass_limit r (fun n : ℕ => P (n : ℤ)) hP' A₀' t
  have hanchor : P A₀ ↔ P ((A₀' : ℕ) : ℤ) := (hP _ _ hmod).symm
  have hfrac : (fun b : ℕ => passFracZ P A₀ b t)
      = fun b : ℕ => passFrac (fun n : ℕ => P (n : ℤ)) A₀' b t := by
    funext b
    have hset : ((sparseSets b t).filter fun S => P (A₀ + (offset S : ℤ)))
        = ((sparseSets b t).filter fun S => P ((A₀' + offset S : ℕ) : ℤ)) := by
      refine Finset.filter_congr ?_
      intro S _
      have hS : A₀ + (offset S : ℤ) ≡ ((A₀' + offset S : ℕ) : ℤ) [ZMOD (2 ^ r : ℤ)] := by
        push_cast
        exact Int.ModEq.add_right _ hmod.symm
      exact hP _ _ hS
    unfold passFracZ passFrac passCountZ passCount
    rw [hset]
  have hval : (if P A₀ then (1 : ℝ) else 0)
      = (if P ((A₀' : ℕ) : ℤ) then (1 : ℝ) else 0) := by
    by_cases hA : P A₀
    · rw [if_pos hA, if_pos (hanchor.mp hA)]
    · rw [if_neg hA, if_neg fun h => hA (hanchor.mpr h)]
  rw [hfrac, hval]
  exact hlim

/-- **Corollary 17(1), `N ≡ 3 (mod 8)`, integer anchor.** -/
theorem cor17_three_int {k : ℕ} (hk : 3 ≤ k) (N : ℤ) (hN : N ≡ 3 [ZMOD 8]) (A₀ : ℤ) (t : ℕ) :
    Tendsto (fun b : ℕ => passFracZ (PassInt k N) A₀ b t) atTop
      (𝓝 (if A₀ % 4 = 2 then 1 else 0)) := by
  have hPfun : PassInt k N = fun A : ℤ => A % 4 = 2 :=
    funext fun A => propext (passInt_three_iff hk N hN A)
  rw [hPfun]
  have hper : ∀ A A' : ℤ, A ≡ A' [ZMOD (2 ^ 2 : ℤ)] → (A % 4 = 2 ↔ A' % 4 = 2) := by
    intro A A' h
    have h4 : A % 4 = A' % 4 := by
      have : A % (2 ^ 2 : ℤ) = A' % (2 ^ 2 : ℤ) := h
      norm_num at this
      exact this
    omega
  have hlim := sparse_pass_limit_int 2 (fun A : ℤ => A % 4 = 2) hper A₀ t
  by_cases hA : A₀ % 4 = 2 <;> simpa [hA] using hlim

/-- **Corollary 17(1), `N ≡ 7 (mod 8)`, integer anchor.** -/
theorem cor17_seven_int {k : ℕ} (hk : 3 ≤ k) (N : ℤ) (hN : N ≡ 7 [ZMOD 8]) (A₀ : ℤ) (t : ℕ) :
    Tendsto (fun b : ℕ => passFracZ (PassInt k N) A₀ b t) atTop
      (𝓝 (if A₀ % 4 = 0 then 1 else 0)) := by
  have hPfun : PassInt k N = fun A : ℤ => A % 4 = 0 :=
    funext fun A => propext (passInt_seven_iff hk N hN A)
  rw [hPfun]
  have hper : ∀ A A' : ℤ, A ≡ A' [ZMOD (2 ^ 2 : ℤ)] → (A % 4 = 0 ↔ A' % 4 = 0) := by
    intro A A' h
    have h4 : A % 4 = A' % 4 := by
      have : A % (2 ^ 2 : ℤ) = A' % (2 ^ 2 : ℤ) := h
      norm_num at this
      exact this
    omega
  have hlim := sparse_pass_limit_int 2 (fun A : ℤ => A % 4 = 0) hper A₀ t
  by_cases hA : A₀ % 4 = 0 <;> simpa [hA] using hlim

/-- **Corollary 17(2), `N ≡ 5 (mod 8)`, integer anchor.** -/
theorem cor17_five_int {k : ℕ} (hk : 5 ≤ k) (N : ℤ) (hN : N ≡ 5 [ZMOD 8]) (A₀ : ℤ) (t : ℕ) :
    Tendsto (fun b : ℕ => passFracZ (PassInt k N) A₀ b t) atTop
      (𝓝 (if (A₀ ^ 2 - N) % 32 = 4 then 1 else 0)) := by
  have hPfun : PassInt k N = fun A : ℤ => (A ^ 2 - N) % 32 = 4 :=
    funext fun A => propext (passInt_five_iff hk N hN A)
  rw [hPfun]
  have hper : ∀ A A' : ℤ, A ≡ A' [ZMOD (2 ^ 4 : ℤ)] →
      (((A ^ 2 - N) % 32 = 4) ↔ ((A' ^ 2 - N) % 32 = 4)) := by
    intro A A' h
    have h16 : A ≡ A' [ZMOD 16] := by
      show A % 16 = A' % 16
      have : A % (2 ^ 4 : ℤ) = A' % (2 ^ 4 : ℤ) := h
      norm_num at this
      exact this
    have hsq : A ^ 2 % 32 = A' ^ 2 % 32 := sq_modEq_of_modEq_sixteen h16
    generalize A ^ 2 = x at hsq ⊢
    generalize A' ^ 2 = y at hsq ⊢
    omega
  have hlim := sparse_pass_limit_int 4 (fun A : ℤ => (A ^ 2 - N) % 32 = 4) hper A₀ t
  by_cases hA : (A₀ ^ 2 - N) % 32 = 4 <;> simpa [hA] using hlim

/-- Negative anchors are covered: for `N ≡ 7 (mod 8)` the family anchored at `-4`
has pass fraction tending to `1`. -/
theorem cor17_seven_int_neg_example {k : ℕ} (hk : 3 ≤ k) (N : ℤ) (hN : N ≡ 7 [ZMOD 8])
    (t : ℕ) :
    Tendsto (fun b : ℕ => passFracZ (PassInt k N) (-4) b t) atTop (𝓝 1) := by
  simpa using cor17_seven_int hk N hN (-4) t

/-! ## G4.  Lemma 8 for an arbitrary finite commutative ring -/

open Classical in
/-- The number of `A` in a finite commutative ring `R` with `A² − N` a square in `R`. -/
noncomputable def passCardRing {R : Type*} [CommRing R] [Fintype R] (N : R) : ℕ :=
  (Finset.univ.filter fun A : R => IsSquare (A ^ 2 - N)).card

/-- **Lemma 8 in the generality of the paper.**  Unit-square invariance of the pass count
over an arbitrary finite commutative ring. -/
theorem passCardRing_unit_sq_mul {R : Type*} [CommRing R] [Fintype R] (u : Rˣ) (N : R) :
    passCardRing ((u : R) ^ 2 * N) = passCardRing N := by
  classical
  unfold passCardRing
  have h1 : (↑u⁻¹ : R) * u = 1 := Units.inv_mul u
  refine Finset.card_bij' (fun A _ => (↑u⁻¹ : R) * A) (fun A _ => (u : R) * A)
    ?_ ?_ ?_ ?_
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
    have heq : ((↑u⁻¹ : R) * A) ^ 2 - N
        = (↑u⁻¹ : R) ^ 2 * (A ^ 2 - (u : R) ^ 2 * N) := by
      linear_combination (N * ((↑u⁻¹ : R) * u + 1)) * h1
    rw [heq]
    exact (isSquare_unit_sq_mul_iff u⁻¹ _).mpr hA
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
    have heq : ((u : R) * A) ^ 2 - (u : R) ^ 2 * N = (u : R) ^ 2 * (A ^ 2 - N) := by ring
    rw [heq]
    exact (isSquare_unit_sq_mul_iff u _).mpr hA
  · intro A _
    show (u : R) * ((↑u⁻¹ : R) * A) = A
    rw [← mul_assoc, Units.mul_inv, one_mul]
  · intro A _
    show (↑u⁻¹ : R) * ((u : R) * A) = A
    rw [← mul_assoc, h1, one_mul]

/-- The ring-general count agrees with `passCard` on `ZMod n`. -/
theorem passCard_eq_passCardRing {n : ℕ} [NeZero n] (N : ZMod n) :
    passCard N = passCardRing N := by
  unfold passCard passCardRing
  refine Finset.card_bij' (fun A _ => A) (fun A _ => A) ?_ ?_ ?_ ?_
  · intro A hA
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hA
  · intro A hA
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hA
  · intro A _
    rfl
  · intro A _
    rfl

end DyadicShells.FidelityGaps
