/-
  Target A — the sawtooth in real form, and the bridge from the machine-checked
  natural-number counts of `ShellCounts` to it.

  `ShellCounts` is deliberately real-number-free: it proves the counting
  identities, the closed forms, the window and the exact sawtooth identity
  entirely in `ℕ`, in residue form.  The analytic parts of Target A (A.9, A.10
  and the first moment `B(k)`) all start from the *real* statement

      3A/2 - (C_uu + C_LL + C_RR) = 1 - psi((A-1)/2) - psi(A - 1/2),   A = H/M,

  and that equivalence was, until this module, a hand step.  It is the single
  shared input of all three analytic proofs, so formalising it raises the
  assurance level of the common core rather than of one result.

  The proof needs no new arithmetic.  Expanding `psi x = ceil x - x` turns the
  right-hand side into `3A/2 - ceil((A-1)/2) - ceil(A - 1/2)` for *every* real
  `A`, with no hypothesis at all; and the two ceilings at `A = H/M` are pinned
  by the windows already proved in `ShellCounts` (`Cuu_window` and
  `Cuu_window_two_mul`), which become exactly the two sides of
  `Int.ceil_eq_iff` after multiplying by `2M`.

  No `Int.fract`, no `zeta`, no integrals: this module is `Int.ceil` arithmetic
  over `ℝ` and nothing more.
-/
import Mathlib
import ShellCounts

namespace DyadicShells.ShellSawtooth

open DyadicShells.ShellCounts

/-- `psi x = ceil x - x`, the ceiling defect. -/
noncomputable def psi (x : ℝ) : ℝ := (⌈x⌉ : ℝ) - x

/-- The sawtooth of Target A, §4h. -/
noncomputable def sawtooth (A : ℝ) : ℝ := 1 - psi ((A - 1) / 2) - psi (A - 1 / 2)

/-- `f` with the two ceiling defects expanded.  Holds for every real `A`:
there is no range hypothesis, so this covers `A < 1` as well, which is what the
first-moment reduction needs. -/
theorem sawtooth_eq_ceils (A : ℝ) :
    sawtooth A = 3 * A / 2 - (⌈(A - 1) / 2⌉ : ℝ) - (⌈A - 1 / 2⌉ : ℝ) := by
  unfold sawtooth psi
  ring

/-- First ceiling, pinned by a window of the kind `Cuu_window` proves. -/
theorem ceil_half_sub_one {H M c : ℕ} (hM0 : 0 < M)
    (h1 : H ≤ 2 * M * c + M) (h2 : 2 * M * c + M < H + 2 * M) :
    ⌈((H : ℝ) / M - 1) / 2⌉ = (c : ℤ) := by
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM0
  have e1 : (H : ℝ) ≤ 2 * (M : ℝ) * (c : ℝ) + (M : ℝ) := by exact_mod_cast h1
  have e2 : 2 * (M : ℝ) * (c : ℝ) + (M : ℝ) < (H : ℝ) + 2 * (M : ℝ) := by exact_mod_cast h2
  have hq1 : 2 * (c : ℝ) - 1 < (H : ℝ) / (M : ℝ) := by
    rw [lt_div_iff₀ hMR]; nlinarith
  have hq2 : (H : ℝ) / (M : ℝ) ≤ 2 * (c : ℝ) + 1 := by
    rw [div_le_iff₀ hMR]; nlinarith
  rw [Int.ceil_eq_iff]
  push_cast
  constructor <;> linarith

/-- Second ceiling, pinned by `Cuu_window_two_mul`. -/
theorem ceil_sub_half {H M c : ℕ} (hM0 : 0 < M)
    (h1 : 2 * H ≤ 2 * M * c + M) (h2 : 2 * M * c + M < 2 * H + 2 * M) :
    ⌈(H : ℝ) / M - 1 / 2⌉ = (c : ℤ) := by
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM0
  have e1 : 2 * (H : ℝ) ≤ 2 * (M : ℝ) * (c : ℝ) + (M : ℝ) := by exact_mod_cast h1
  have e2 : 2 * (M : ℝ) * (c : ℝ) + (M : ℝ) < 2 * (H : ℝ) + 2 * (M : ℝ) := by exact_mod_cast h2
  have hq1 : 2 * (c : ℝ) - 1 < 2 * ((H : ℝ) / (M : ℝ)) := by
    rw [show (2 : ℝ) * ((H : ℝ) / (M : ℝ)) = (2 * (H : ℝ)) / (M : ℝ) by ring,
      lt_div_iff₀ hMR]
    nlinarith
  have hq2 : 2 * ((H : ℝ) / (M : ℝ)) ≤ 2 * (c : ℝ) + 1 := by
    rw [show (2 : ℝ) * ((H : ℝ) / (M : ℝ)) = (2 * (H : ℝ)) / (M : ℝ) by ring,
      div_le_iff₀ hMR]
    nlinarith
  rw [Int.ceil_eq_iff]
  push_cast
  constructor <;> linarith

/-- **The bridge.**  For even `H` and odd `M`, the real sawtooth at `A = H/M`
is exactly the deficit of the three same-form counts against the limit model.
This is the shared starting point of A.9, A.10 and the first moment. -/
theorem sawtooth_eq_deficit {H M : ℕ} (hH : Even H) (hM : Odd M) :
    sawtooth ((H : ℝ) / (M : ℝ))
      = 3 * (H : ℝ) / (2 * (M : ℝ)) - ((Cuu M H + CLL M H + CRR M H : ℕ) : ℝ) := by
  have hM0 : 0 < M := by rcases hM with ⟨k, rfl⟩; omega
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM0
  have w1 := Cuu_window (H := H) (M := M) hM
  have w2 := Cuu_window_two_mul (H := H) (M := M) hM
  have c1 : ⌈((H : ℝ) / M - 1) / 2⌉ = (Cuu M H : ℤ) :=
    ceil_half_sub_one hM0 w1.1 w1.2
  have c2 : ⌈(H : ℝ) / M - 1 / 2⌉ = (Cuu M (2 * H) : ℤ) :=
    ceil_sub_half hM0 w2.1 w2.2
  rw [sawtooth_eq_ceils, c1, c2, Cuu_add_CLL_add_CRR hH]
  push_cast
  field_simp
  ring

/-- The value of `f` below `A = 1`, used by the first-moment reduction: the
cut-off is at `sqrt (2H)`, not `sqrt H`, so the integral reaches `A = 1/2`. -/
theorem sawtooth_of_Ioo {A : ℝ} (h1 : 1 / 2 < A) (h2 : A < 1) :
    sawtooth A = 3 * A / 2 - 1 := by
  have e1 : ⌈(A - 1) / 2⌉ = (0 : ℤ) := by
    rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  have e2 : ⌈A - 1 / 2⌉ = (1 : ℤ) := by
    rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  rw [sawtooth_eq_ceils, e1, e2]
  push_cast
  ring

/-- And below `A = 1/2`, for completeness. -/
theorem sawtooth_of_Ioc {A : ℝ} (h1 : 0 < A) (h2 : A ≤ 1 / 2) :
    sawtooth A = 3 * A / 2 := by
  have e1 : ⌈(A - 1) / 2⌉ = (0 : ℤ) := by
    rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  have e2 : ⌈A - 1 / 2⌉ = (0 : ℤ) := by
    rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  rw [sawtooth_eq_ceils, e1, e2]
  push_cast
  ring

/-- The ceiling defect is unchanged by an integer shift. -/
theorem psi_add_int (x : ℝ) (n : ℤ) : psi (x + (n : ℝ)) = psi x := by
  unfold psi
  rw [Int.ceil_add_intCast]
  push_cast
  ring

theorem psi_nonneg (x : ℝ) : 0 ≤ psi x := by
  unfold psi; linarith [Int.le_ceil x]

theorem psi_lt_one (x : ℝ) : psi x < 1 := by
  unfold psi; linarith [Int.ceil_lt_add_one x]

/-- The reduction that makes the sharp bound a one-variable question. Writing
t for the first ceiling defect, the second argument differs from 1/2 - 2t by
the integer 2 * ceil ((A-1)/2), so the whole sawtooth is a function of t alone. -/
theorem sawtooth_shift (A : ℝ) :
    sawtooth A = 1 - psi ((A - 1) / 2) - psi (1 / 2 - 2 * psi ((A - 1) / 2)) := by
  have hshift : A - 1 / 2
      = (1 / 2 - 2 * psi ((A - 1) / 2)) + ((2 * ⌈(A - 1) / 2⌉ : ℤ) : ℝ) := by
    unfold psi
    push_cast
    ring
  unfold sawtooth
  rw [hshift, psi_add_int]

/-- The reduced form, bounded by cases on t. The three branches are the linear
pieces of slope -3: on [0,1/4) the value is 1/2 - 3t, on [1/4,3/4) it is
3/2 - 3t, and on [3/4,1) it is 5/2 - 3t. The maximum 3/4 is at t = 1/4; below,
-3/4 is approached and not attained. -/
theorem abs_one_sub_sub_psi_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    |1 - t - psi (1 / 2 - 2 * t)| ≤ 3 / 4 := by
  rw [abs_le]
  rcases le_or_gt (1 / 4 : ℝ) t with h | h
  · rcases le_or_gt (3 / 4 : ℝ) t with h2 | h2
    · have e : ⌈(1 / 2 - 2 * t : ℝ)⌉ = (-1 : ℤ) := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      have hv : psi (1 / 2 - 2 * t) = 2 * t - 3 / 2 := by
        unfold psi; rw [e]; push_cast; ring
      rw [hv]; constructor <;> linarith
    · have e : ⌈(1 / 2 - 2 * t : ℝ)⌉ = (0 : ℤ) := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      have hv : psi (1 / 2 - 2 * t) = 2 * t - 1 / 2 := by
        unfold psi; rw [e]; push_cast; ring
      rw [hv]; constructor <;> linarith
  · have e : ⌈(1 / 2 - 2 * t : ℝ)⌉ = (1 : ℤ) := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
    have hv : psi (1 / 2 - 2 * t) = 1 / 2 + 2 * t := by
      unfold psi; rw [e]; push_cast; ring
    rw [hv]; constructor <;> linarith

/-- **The sharp bound.** This is the trivial bound the analytic arguments use
below the polylogarithmic cut, and it was the last property of f that the
kernel did not see. -/
theorem sawtooth_abs_le (A : ℝ) : |sawtooth A| ≤ 3 / 4 := by
  rw [sawtooth_shift A]
  exact abs_one_sub_sub_psi_le (psi_nonneg _) (psi_lt_one _)

/-- Sharpness above: the bound is attained at the half-integers congruent to
1/2 mod 2, of which 5/2 is one. -/
theorem sawtooth_five_halves : sawtooth (5 / 2 : ℝ) = 3 / 4 := by
  have e1 : ⌈((5 : ℝ) / 2 - 1) / 2⌉ = (1 : ℤ) := by
    rw [Int.ceil_eq_iff]; push_cast; constructor <;> norm_num
  have e2 : ⌈(5 : ℝ) / 2 - 1 / 2⌉ = (2 : ℤ) := by
    rw [Int.ceil_eq_iff]; push_cast; constructor <;> norm_num
  rw [sawtooth_eq_ceils, e1, e2]
  push_cast
  norm_num

end DyadicShells.ShellSawtooth
