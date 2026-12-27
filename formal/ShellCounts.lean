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

/-! ### §4f closed forms (A.7, A.8) -/

/-- Odd numbers below `m`, counted: `⌊m/2⌋`. The bijection is `j ↦ 2j+1`. -/
lemma card_offsets (m : ℕ) : (offsets m).card = m / 2 := by
  classical
  have hcard : (offsets m).card = (Finset.range (m / 2)).card := by
    refine Finset.card_nbij' (fun u => u / 2) (fun j => 2 * j + 1) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_coe, mem_offsets, Finset.mem_range] at hu ⊢
      obtain ⟨hlt, ho⟩ := hu
      have h1 : u % 2 = 1 := Nat.odd_iff.mp ho
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_range, mem_offsets] at hj ⊢
      exact ⟨by omega, Nat.odd_iff.mpr (by omega)⟩
    · intro u hu
      simp only [Finset.mem_coe, mem_offsets] at hu
      have h1 : u % 2 = 1 := Nat.odd_iff.mp hu.2
      show 2 * (u / 2) + 1 = u
      omega
    · intro j _
      show (2 * j + 1) / 2 = j
      omega
  rw [hcard, Finset.card_range]

/-- **§4f, closed form (A.7).** For odd `M`, the odd multiples of `M` below `H`
are in bijection with the odd numbers below `(H-1)/M + 1`, via `u ↦ u / M`.
Stated entirely in `ℕ`: the note's `C_uu = ⌈(A-1)/2⌉` with `A = H/M` is this
after division, and `⌈n/2⌉ = (n+1)/2` in `ℕ`. `H` needs no hypothesis. -/
theorem Cuu_closed {H M : ℕ} (hM : Odd M) :
    Cuu M H = ((H - 1) / M + 1) / 2 := by
  classical
  have hM1 : M % 2 = 1 := Nat.odd_iff.mp hM
  have hM0 : 0 < M := by omega
  have hbij : Cuu M H = (offsets ((H - 1) / M + 1)).card := by
    unfold Cuu
    refine Finset.card_nbij' (fun u => u / M) (fun v => M * v) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter, mem_offsets] at hu ⊢
      obtain ⟨⟨hlt, ho⟩, hd⟩ := hu
      have hu1 : u % 2 = 1 := Nat.odd_iff.mp ho
      have hq : M * (u / M) = u := Nat.mul_div_cancel' hd
      have hdiv : u / M ≤ (H - 1) / M := Nat.div_le_div_right (by omega)
      refine ⟨by omega, Nat.odd_iff.mpr ?_⟩
      by_contra hcon
      have h0 : (u / M) % 2 = 0 := by omega
      have h2 : (M * (u / M)) % 2 = 0 := by rw [Nat.mul_mod, h0]; simp
      rw [hq] at h2
      omega
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter, mem_offsets] at hv ⊢
      obtain ⟨hlt, ho⟩ := hv
      have hv1 : v % 2 = 1 := Nat.odd_iff.mp ho
      have hdpos : 1 ≤ (H - 1) / M := by omega
      have hMle : M ≤ H - 1 := by
        by_contra hcon
        rw [Nat.div_eq_of_lt (by omega)] at hdpos
        omega
      have hmul : M * ((H - 1) / M) ≤ H - 1 := by
        rw [Nat.mul_comm]
        exact Nat.div_mul_le_self _ _
      have hle : M * v ≤ H - 1 :=
        le_trans (Nat.mul_le_mul (le_refl M) (by omega)) hmul
      refine ⟨⟨by omega, Nat.odd_iff.mpr ?_⟩, ⟨v, rfl⟩⟩
      rw [Nat.mul_mod, hM1, hv1]
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter] at hu
      show M * (u / M) = u
      exact Nat.mul_div_cancel' hu.2
    · intro v _
      show M * v / M = v
      exact Nat.mul_div_cancel_left _ hM0
  rw [hbij, card_offsets]

/-- Closed form for the `L` count, from A.5. -/
theorem CLL_closed {H M : ℕ} (hH : Even H) (hM : Odd M) :
    CLL M H = ((H - 1) / M + 1) / 2 := by
  rw [← Cuu_eq_CLL hH, Cuu_closed hM]

/-- Closed form for the `R` count, from A.6: the two identities make the third
count a consequence rather than a separate computation. -/
theorem CRR_closed {H M : ℕ} (hH : Even H) (hM : Odd M) :
    CRR M H = ((2 * H - 1) / M + 1) / 2 - ((H - 1) / M + 1) / 2 := by
  have h := Cuu_add_CRR (H := H) (M := M) hH
  rw [Cuu_closed (H := H) hM, Cuu_closed (H := 2 * H) hM] at h
  omega

/-- **A.8, counting form.** The three same-form counts add to the count at `H`
plus the count at `2H`. No hypothesis on `M`. -/
theorem Cuu_add_CLL_add_CRR {H M : ℕ} (hH : Even H) :
    Cuu M H + CLL M H + CRR M H = Cuu M H + Cuu M (2 * H) := by
  have h1 := Cuu_eq_CLL (H := H) (M := M) hH
  have h2 := Cuu_add_CRR (H := H) (M := M) hH
  omega

/-- **A.8, closed form.** The total of the three counts in closed form. The
deficit against the limit model's `3H/(2M)` is the two ceiling defects of the
note's `f(A) = 1 - psi((A-1)/2) - psi(A-1/2)`. -/
theorem total_closed {H M : ℕ} (hH : Even H) (hM : Odd M) :
    Cuu M H + CLL M H + CRR M H
      = ((H - 1) / M + 1) / 2 + ((2 * H - 1) / M + 1) / 2 := by
  rw [Cuu_add_CLL_add_CRR hH, Cuu_closed (H := H) hM, Cuu_closed (H := 2 * H) hM]

/-- **A.8, deficit bound.** The limit model expects `3H/(2M)` for the sum of the
three same-form counts. Cleared of denominators, the actual sum differs from
that by at most `2M`:

    3H - 2M  ≤  2M * (C_uu + C_LL + C_RR)  ≤  3H + 2M.

This is the content the analysis uses — the note's `|f(A)| ≤ 2`, which makes the
weighted sum converge — stated without real numbers, ceilings, or division by
`M`. `Even H` and `Odd M` enter only through `total_closed`. -/
theorem total_deficit_bound {H M : ℕ} (hH : Even H) (hM : Odd M) :
    2 * M * (Cuu M H + CLL M H + CRR M H) ≤ 3 * H + 2 * M ∧
    3 * H ≤ 2 * M * (Cuu M H + CLL M H + CRR M H) + 2 * M := by
  have hM0 : 0 < M := by rcases hM with ⟨j, rfl⟩; omega
  rw [total_closed hH hM]
  have h1 : M * ((H - 1) / M) + (H - 1) % M = H - 1 := Nat.div_add_mod (H - 1) M
  have h2 : M * ((2 * H - 1) / M) + (2 * H - 1) % M = 2 * H - 1 :=
    Nat.div_add_mod (2 * H - 1) M
  have hra : (H - 1) % M < M := Nat.mod_lt (H - 1) hM0
  have hrb : (2 * H - 1) % M < M := Nat.mod_lt (2 * H - 1) hM0
  set a := (H - 1) / M with hadef
  set b := (2 * H - 1) / M with hbdef
  have key : 2 * M * ((a + 1) / 2 + (b + 1) / 2)
      = M * (2 * ((a + 1) / 2)) + M * (2 * ((b + 1) / 2)) := by ring
  have ka : 2 * ((a + 1) / 2) = a + 1 ∨ 2 * ((a + 1) / 2) = a := by omega
  have kb : 2 * ((b + 1) / 2) = b + 1 ∨ 2 * ((b + 1) / 2) = b := by omega
  have ea : M * (a + 1) = M * a + M := by ring
  have eb : M * (b + 1) = M * b + M := by ring
  rcases ka with ka | ka <;> rcases kb with kb | kb <;> rw [key, ka, kb] <;> omega

/-! ### A.8r: the deficit is exactly the two ceiling defects -/

/-- **A.8r, one form.** For odd `M`, the quantity `2M·C_uu + M` lies in the window
`[H, H + 2M)`. Since `2M·C_uu` is divisible by `2M`, the difference
`2M·C_uu + M − H` is then the unique residue of `M − H` modulo `2M`, which is the
note's first ceiling defect `ψ((A−1)/2)` scaled by `2M`. `H` carries no
hypothesis; the upper bound is sharp. -/
theorem Cuu_window {H M : ℕ} (hM : Odd M) :
    H ≤ 2 * M * Cuu M H + M ∧ 2 * M * Cuu M H + M < H + 2 * M := by
  have hM1 : M % 2 = 1 := Nat.odd_iff.mp hM
  have hM0 : 0 < M := by omega
  rw [Cuu_closed hM]
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp
    omega
  obtain ⟨q, s, hs, h1, hqe⟩ :
      ∃ q s : ℕ, s < M ∧ M * q + s = H - 1 ∧ (H - 1) / M = q :=
    ⟨(H - 1) / M, (H - 1) % M, Nat.mod_lt (H - 1) hM0,
      Nat.div_add_mod (H - 1) M, rfl⟩
  rw [hqe]
  clear hqe
  have c1 : 2 * M * ((q + 1) / 2) = M * q + M ∨ 2 * M * ((q + 1) / 2) = M * q := by
    have hk : 2 * ((q + 1) / 2) = q + 1 ∨ 2 * ((q + 1) / 2) = q := by
      rcases Nat.even_or_odd q with hp | hp
      · right
        obtain ⟨j, rfl⟩ := hp
        omega
      · left
        obtain ⟨j, rfl⟩ := hp
        omega
    have hre : 2 * M * ((q + 1) / 2) = M * (2 * ((q + 1) / 2)) := by ring
    rcases hk with k | k
    · left
      rw [hre, k]
      ring
    · right
      rw [hre, k]
  obtain ⟨P, hP⟩ : ∃ P : ℕ, M * q = P := ⟨M * q, rfl⟩
  rw [hP] at h1
  rcases c1 with c1 | c1
  · rw [c1, hP]
    clear hP c1
    omega
  · rw [c1, hP]
    clear hP c1
    omega

/-- The same window at `2H`, which supplies the second ceiling defect. -/
theorem Cuu_window_two_mul {H M : ℕ} (hM : Odd M) :
    2 * H ≤ 2 * M * Cuu M (2 * H) + M ∧
      2 * M * Cuu M (2 * H) + M < 2 * H + 2 * M :=
  Cuu_window (H := 2 * H) hM

/-- **A.8r.** Cleared of denominators, the three same-form counts satisfy

    2M · (C_uu + C_LL + C_RR) + 2M = 3H + r₁ + r₂,

where `r₁ = 2M·C_uu(M,H) + M − H` and `r₂ = 2M·C_uu(M,2H) + M − 2H` lie in
`[0, 2M)` by `Cuu_window`. These are the note's two ceiling defects
`ψ((A−1)/2)` and `ψ(A−1/2)`, each scaled by `2M`, so the deficit against the
limit model's `3H/(2M)` is exactly `2M − r₁ − r₂`, i.e. `2M·f(A)`. Unlike
`total_deficit_bound`, which only bounds the deficit, this identifies it. -/
theorem total_sawtooth {H M : ℕ} (hH : Even H) (hM : Odd M) :
    2 * M * (Cuu M H + CLL M H + CRR M H) + 2 * M
      = 3 * H + (2 * M * Cuu M H + M - H) + (2 * M * Cuu M (2 * H) + M - 2 * H) := by
  have hsplit := Cuu_add_CLL_add_CRR (H := H) (M := M) hH
  have hw1 := Cuu_window (H := H) (M := M) hM
  have hw2 := Cuu_window_two_mul (H := H) (M := M) hM
  have hdist : 2 * M * (Cuu M H + Cuu M (2 * H))
      = 2 * M * Cuu M H + 2 * M * Cuu M (2 * H) := by ring
  rw [hsplit]
  omega

end DyadicShells.ShellCounts
