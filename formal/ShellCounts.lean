/-
  Target A §4f — the first counting identity for the dyadic shell.

  Setting: `H` even (in the application `H = 2 ^ k`), `M` an arbitrary modulus,
  and the odd offsets `u` with `0 < u < H`.  For a fixed `M` the three
  same-form counts of §4f are

    C_uu = #{u : M ∣ u},   C_LL = #{u : M ∣ H - u},   C_RR = #{u : M ∣ H + u}.

  This module proves `C_uu = C_LL`, which §4f asserts "holds identically
  because `u ↦ H - u` is a bijection of the odd `u ∈ (0,H)` onto itself
  carrying `{M ∣ u}` to `{M ∣ L}`".  Here that bijection is the proof.

  Route: a `Finset` bijection and parity arithmetic. No real numbers, no
  ceilings, no `A = H/M`.

  Both identities of §4f are here: `C_uu = C_LL` by the reflection `u ↦ H - u`,
  and `C_uu + C_RR = C_uu` at `2H` by splitting the odd multiples of `M` below
  `2H` at `H`.

  What this does NOT give: the ceiling closed forms themselves (they follow by
  counting odd `t` with `t·M < H`, not done here), and nothing about sums over
  `(p, q, i, j)`.

  Statement-fidelity notes:
  * `offsets H` is `(Finset.range H).filter Odd`.  `Finset.range H` is
    `{0, …, H-1}`, so `u < H` is built in, and `0` is excluded because `0` is
    even — the note's `0 < u < H` is therefore exactly captured, with no extra
    hypothesis.  `pos_of_mem_offsets` records that.
  * the hypothesis is `Even H`, not `H = 2 ^ k`.  That is deliberate and makes
    the statement stronger; evenness is all the bijection uses.  The shell's
    own case is `Cuu_eq_CLL_pow`.
  * `M` is unrestricted: not assumed odd, not assumed `< H`, not assumed
    positive.  §4f's standing hypothesis "M odd" is *not* needed here and is
    not imposed.
-/
import Mathlib

namespace DyadicShells.ShellCounts

open Finset

/-- The odd offsets `u` with `0 < u < H`. -/
def offsets (H : ℕ) : Finset ℕ := (range H).filter (fun u => Odd u)

@[simp] lemma mem_offsets {H u : ℕ} : u ∈ offsets H ↔ u < H ∧ Odd u := by
  simp [offsets]

/-- Membership forces positivity: `0` is even, so it is not an offset. -/
lemma pos_of_mem_offsets {H u : ℕ} (h : u ∈ offsets H) : 0 < u := by
  have := Nat.odd_iff.mp (mem_offsets.mp h).2
  omega

/-- Count of offsets with `M ∣ u`. -/
def Cuu (M H : ℕ) : ℕ := ((offsets H).filter (fun u => M ∣ u)).card

/-- Count of offsets with `M ∣ H - u`, i.e. `M` divides the left form. -/
def CLL (M H : ℕ) : ℕ := ((offsets H).filter (fun u => M ∣ (H - u))).card

/-- Count of offsets with `M ∣ H + u`, i.e. `M` divides the right form. -/
def CRR (M H : ℕ) : ℕ := ((offsets H).filter (fun u => M ∣ (H + u))).card

/-- For even `H`, the reflection `u ↦ H - u` sends an offset to an offset. -/
lemma reflect_mem {H : ℕ} (hH : Even H) {a : ℕ} (ha : a ∈ offsets H) :
    H - a ∈ offsets H := by
  have hH2 : H % 2 = 0 := Nat.even_iff.mp hH
  obtain ⟨h1, h2⟩ := mem_offsets.mp ha
  have ha2 : a % 2 = 1 := Nat.odd_iff.mp h2
  exact mem_offsets.mpr ⟨by omega, Nat.odd_iff.mpr (by omega)⟩

/-- **§4f, first identity.** For even `H` and any modulus `M`, `C_uu = C_LL`:
the reflection `u ↦ H - u` is an involution of the odd offsets carrying
`{M ∣ u}` onto `{M ∣ H - u}`. -/
theorem Cuu_eq_CLL {H M : ℕ} (hH : Even H) : Cuu M H = CLL M H := by
  classical
  unfold Cuu CLL
  refine Finset.card_nbij' (fun u => H - u) (fun u => H - u) ?_ ?_ ?_ ?_
  · -- forward: `M ∣ a` gives `M ∣ H - (H - a)`
    intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter] at ha ⊢
    obtain ⟨ha1, ha2⟩ := ha
    have hle : a ≤ H := le_of_lt (mem_offsets.mp ha1).1
    have hback : H - (H - a) = a := by omega
    refine ⟨reflect_mem hH ha1, ?_⟩
    rw [hback]
    exact ha2
  · -- backward: `M ∣ H - a` is literally the condition on the image
    intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter] at ha ⊢
    obtain ⟨ha1, ha2⟩ := ha
    exact ⟨reflect_mem hH ha1, ha2⟩
  · -- left inverse
    intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter] at ha
    have hle : a ≤ H := le_of_lt (mem_offsets.mp ha.1).1
    show H - (H - a) = a
    omega
  · -- right inverse
    intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter] at ha
    have hle : a ≤ H := le_of_lt (mem_offsets.mp ha.1).1
    show H - (H - a) = a
    omega

/-- The shell's own case, `H = 2 ^ k` with `k ≥ 1`. -/
theorem Cuu_eq_CLL_pow {k M : ℕ} (hk : 1 ≤ k) : Cuu M (2 ^ k) = CLL M (2 ^ k) := by
  refine Cuu_eq_CLL ?_
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact ⟨2 ^ j, by rw [pow_succ]; ring⟩

/-- **§4f, second identity.** For even `H` and any modulus `M`,
`C_uu + C_RR = C_uu` at `2H`: the odd multiples of `M` below `2H` split into
those below `H` (the `u` form) and those above (the `H + u` form), and none
equals `H`, since `H` is even while the multiples counted are odd. -/
theorem Cuu_add_CRR {H M : ℕ} (hH : Even H) :
    Cuu M H + CRR M H = Cuu M (2 * H) := by
  classical
  have hsplit :
      (((offsets (2 * H)).filter (fun v => M ∣ v)).filter (fun v => v < H)).card
      + (((offsets (2 * H)).filter (fun v => M ∣ v)).filter (fun v => ¬ v < H)).card
      = Cuu M (2 * H) := by
    unfold Cuu
    simp only [Finset.card_eq_sum_ones]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hlow :
      (((offsets (2 * H)).filter (fun v => M ∣ v)).filter (fun v => v < H)).card
      = Cuu M H := by
    unfold Cuu
    congr 1
    ext v
    simp only [Finset.mem_filter, mem_offsets]
    constructor
    · rintro ⟨⟨⟨_, ho⟩, hd⟩, hlt⟩
      exact ⟨⟨hlt, ho⟩, hd⟩
    · rintro ⟨⟨hlt, ho⟩, hd⟩
      exact ⟨⟨⟨by omega, ho⟩, hd⟩, hlt⟩
  have hhigh :
      (((offsets (2 * H)).filter (fun v => M ∣ v)).filter (fun v => ¬ v < H)).card
      = CRR M H := by
    unfold CRR
    refine Finset.card_nbij' (fun v => v - H) (fun u => H + u) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter, mem_offsets] at hv ⊢
      obtain ⟨⟨⟨hv2, hvo⟩, hvd⟩, hge⟩ := hv
      have hH2 : H % 2 = 0 := Nat.even_iff.mp hH
      have hv1 : v % 2 = 1 := Nat.odd_iff.mp hvo
      have hback : H + (v - H) = v := by omega
      refine ⟨⟨by omega, Nat.odd_iff.mpr (by omega)⟩, ?_⟩
      rw [hback]
      exact hvd
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter, mem_offsets] at hu ⊢
      obtain ⟨⟨hlt, ho⟩, hd⟩ := hu
      have hH2 : H % 2 = 0 := Nat.even_iff.mp hH
      have hu1 : u % 2 = 1 := Nat.odd_iff.mp ho
      exact ⟨⟨⟨by omega, Nat.odd_iff.mpr (by omega)⟩, hd⟩, by omega⟩
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter, mem_offsets] at hv
      have hH2 : H % 2 = 0 := Nat.even_iff.mp hH
      have hv1 : v % 2 = 1 := Nat.odd_iff.mp hv.1.1.2
      have hge : ¬ v < H := hv.2
      show H + (v - H) = v
      omega
    · intro u hu
      show H + u - H = u
      omega
  omega

/-- The shell's own case of the second identity, `H = 2 ^ k` with `k ≥ 1`. -/
theorem Cuu_add_CRR_pow {k M : ℕ} (hk : 1 ≤ k) :
    Cuu M (2 ^ k) + CRR M (2 ^ k) = Cuu M (2 * 2 ^ k) := by
  refine Cuu_add_CRR ?_
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact ⟨2 ^ j, by rw [pow_succ]; ring⟩

end DyadicShells.ShellCounts
