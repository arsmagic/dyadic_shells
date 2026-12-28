import DyadicShells.Soundness
import DyadicShells.QRSieve
import DyadicShells.TwoAdicSaturation
import DyadicShells.TwoAdicExact
-- Statement-surface files (MainResults is Mathlib-only; Solution proves the
-- four claims from the theorems above; PaperIndex is the type-checked alias map).
-- Importing them here wires them into `lake build` and the axiom audit.
import MainResults
import Solution
import PaperIndex
import ClosedForms
import HyperbolicSieve
import SparseBias
import SparseBiasAsymp
import SparseFamily
import SquareCount
import DensityLimits
import MultiplierPrime
import FidelityGaps
import TwoAdicCoordinate
import ShellRange
import ShellCounts
import ShellSawtooth

/-!
# Axiom audit (Target 1)

`#print axioms` for every named Target 1 theorem. The output is emitted during
`lake build` and therefore appears in the GitHub Actions log.

Only the standard Mathlib axioms `propext`, `Classical.choice`, and `Quot.sound`
are expected. A proof-hole axiom (`sorryAx`), a user-declared axiom, or
`Lean.ofReduceBool` (introduced by compiled-decision tactics) would each be a
red flag; none are present here.
-/

#print axioms DyadicShells.weighted_center_decomposition
#print axioms DyadicShells.weighted_center_square_identity
#print axioms DyadicShells.weighted_center_factor_witnesses
#print axioms DyadicShells.square_certificate_factorization
#print axioms DyadicShells.square_certificate_dvd
#print axioms DyadicShells.gcd_factor_recovery
#print axioms DyadicShells.prop31_factor_recovery
#print axioms DyadicShells.prop31_recovered_proper
#print axioms DyadicShells.weighted_certificate_factorization
#print axioms DyadicShells.gcd_dvd_modulus
#print axioms DyadicShells.proper_divisor_criterion
#print axioms DyadicShells.proper_divisor_criterion_either_sign

/-! ## Target 2: exact quadratic-residue sieve count -/
#print axioms DyadicShells.qr_zero_center_count
#print axioms DyadicShells.qrPairs_count_as_character_sum
#print axioms DyadicShells.qr_quadratic_character_sum
#print axioms DyadicShells.qr_exact_pass_count_double
#print axioms DyadicShells.qr_exact_pass_count

/-! ## Target 3: two-adic saturation (Proposition 4.2) -/
#print axioms DyadicShells.odd_sq_modEq_one_eight
#print axioms DyadicShells.isSquare_mod_two_pow_of_one_mod_eight
#print axioms DyadicShells.twoAdicPass_of_succ
#print axioms DyadicShells.class_passesZ
#print axioms DyadicShells.twoAdicPass_of_intWitness
#print axioms DyadicShells.twoAdicPass_of_classN
#print axioms DyadicShells.twoAdicPass_congr
#print axioms DyadicShells.twoadic_saturation

/-! ## Target 4 (milestone A): reduction of the exact two-adic count to `N mod 8` -/
#print axioms DyadicShells.isSquare_unit_sq_mul_iff
#print axioms DyadicShells.passCard_unit_sq_mul
#print axioms DyadicShells.exists_inv_of_odd
#print axioms DyadicShells.passCard_eq_of_modEq_eight

/-! ## Statement surface: the four claims proved in `Solution.lean` against the
Mathlib-only statements of `MainResults.lean`. These must depend only on the
three standard axioms. -/
#print axioms DyadicShellsStatements.prop31
#print axioms DyadicShellsStatements.prop41
#print axioms DyadicShellsStatements.prop42
#print axioms DyadicShellsStatements.target4MilestoneA
#print axioms DyadicShellsStatements.target4MilestoneB
#print axioms DyadicShellsStatements.target4MilestoneC

/-! ## Sparse-bias gates, no-finite-gate theorem, binomial lemmas, and the
sparse-offset limits (Propositions 13-16 and Corollary 17 of the paper). -/
#print axioms DyadicShells.SparseBias.gate_three_mod_eight
#print axioms DyadicShells.SparseBias.gate_seven_mod_eight
#print axioms DyadicShells.SparseBias.gate_five_mod_eight
#print axioms DyadicShells.SparseBias.gate_five_count_mod32
#print axioms DyadicShells.SparseBias.castHom_N_five_cases
#print axioms DyadicShells.SparseBias.passCard_one_succ_ne_two_mul
#print axioms DyadicShells.SparseBias.no_finite_gate_one_mod_eight
#print axioms DyadicShells.SparseBias.sum_choose_sub_two_le
#print axioms DyadicShells.SparseBias.choose_pred_ratio_eq
#print axioms DyadicShells.SparseBias.choose_pred_ratio_tendsto_zero
#print axioms DyadicShells.SparseFamily.bad_fraction_tendsto_zero
#print axioms DyadicShells.SparseFamily.sparse_pass_limit
#print axioms DyadicShells.SparseFamily.cor17_three
#print axioms DyadicShells.SparseFamily.cor17_seven
#print axioms DyadicShells.SparseFamily.cor17_five
#print axioms DyadicShells.SparseFamily.cor17_three_anchorfree
#print axioms DyadicShells.SparseFamily.cor17_seven_anchorfree

/-! ## Lemma 6, Corollary 2 and Proposition 12 of the paper: the results that
previously had only a paper proof. -/
-- Include every new declaration, including private helpers, and reject any
-- axiom outside the standard kernel assumptions.
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let wanted : Array Name := #[
    `DyadicShells.SquareCount.IsSqMod,
    `DyadicShells.SquareCount.sqCard,
    `DyadicShells.SquareCount.neZero_two_pow,
    `DyadicShells.SquareCount.isSqMod_iff_isSquare,
    `DyadicShells.SquareCount.sqCard_eq_card_zmod,
    `DyadicShells.SquareCount.isSqMod_odd_iff,
    `DyadicShells.SquareCount.dvd_four_of_isSqMod_even,
    `DyadicShells.SquareCount.isSqMod_four_mul_iff,
    `DyadicShells.SquareCount.card_one_mod_eight,
    `DyadicShells.SquareCount.sqCard_add_two,
    `DyadicShells.SquareCount.sqCard_zero,
    `DyadicShells.SquareCount.sqCard_one,
    `DyadicShells.SquareCount.sqCard_two,
    `DyadicShells.SquareCount.sqCard_odd_closed,
    `DyadicShells.SquareCount.sqCard_even_closed,
    `DyadicShells.SquareCount.sqCard_closed,
    `DyadicShells.DensityLimits.passDensity,
    `DyadicShells.DensityLimits.neZero_two_pow,
    `DyadicShells.DensityLimits.two_pow_pos_real,
    `DyadicShells.DensityLimits.passDensity_gt,
    `DyadicShells.DensityLimits.passDensity_eq_three,
    `DyadicShells.DensityLimits.tendsto_passDensity_three,
    `DyadicShells.DensityLimits.passDensity_eq_five,
    `DyadicShells.DensityLimits.tendsto_passDensity_five,
    `DyadicShells.DensityLimits.passDensity_one_sub_le,
    `DyadicShells.DensityLimits.tendsto_bound,
    `DyadicShells.DensityLimits.tendsto_passDensity_one,
    `DyadicShells.DensityLimits.passDensity_sharp,
    `DyadicShells.MultiplierPrime.exists_sq_sub_dvd_succ,
    `DyadicShells.MultiplierPrime.exists_sq_sub_dvd,
    `DyadicShells.MultiplierPrime.isSquare_zmod_pow_of_mod_p,
    `DyadicShells.MultiplierPrime.passCard_multiplier_prime,
    -- Statement-fidelity gaps closed after the corrigendum (Version 11.11.05):
    `DyadicShells.FidelityGaps.passCard_one_mod_eight_eq_four_sqCard,
    `DyadicShells.FidelityGaps.passInt_natCast,
    `DyadicShells.FidelityGaps.passInt_three_iff,
    `DyadicShells.FidelityGaps.passInt_seven_iff,
    `DyadicShells.FidelityGaps.passInt_five_iff,
    `DyadicShells.FidelityGaps.gate_five_two_classes,
    `DyadicShells.FidelityGaps.sparse_pass_limit_int,
    `DyadicShells.FidelityGaps.cor17_three_int,
    `DyadicShells.FidelityGaps.cor17_seven_int,
    `DyadicShells.FidelityGaps.cor17_five_int,
    `DyadicShells.FidelityGaps.cor17_seven_int_neg_example,
    `DyadicShells.FidelityGaps.passCardRing_unit_sq_mul,
    `DyadicShells.FidelityGaps.passCard_eq_passCardRing,
    -- IV-B Propositions 2 and 3, finite level (two-adic coordinate):
    `DyadicShells.TwoAdicCoordinate.pow_two_k_pow,
    `DyadicShells.TwoAdicCoordinate.odd_not_two_dvd,
    `DyadicShells.TwoAdicCoordinate.dvd_term,
    `DyadicShells.TwoAdicCoordinate.dvd_tail_term,
    `DyadicShells.TwoAdicCoordinate.coordSum_congr_inv,
    `DyadicShells.TwoAdicCoordinate.two_pow_dvd_sub,
    `DyadicShells.TwoAdicCoordinate.coordSum_sub_eq,
    `DyadicShells.TwoAdicCoordinate.not_two_pow_succ_dvd_sub,
    -- IV-B Proposition 2 at finite level, and the statements tied to a genuine
    -- inverse (added after adversarial review found the free-variable gap):
    `DyadicShells.TwoAdicCoordinate.valuation_of_truncation_step,
    `DyadicShells.TwoAdicCoordinate.mul_coordSum_congr_one,
    `DyadicShells.TwoAdicCoordinate.coprime_two_pow_of_odd,
    `DyadicShells.TwoAdicCoordinate.not_two_pow_succ_dvd_mul_coordSum_sub_one,
    -- Target A §4a: the cut-off lemma.  `sq_not_dvd_forms` and
    -- `Z_eq_zero_of_two_mul_le_sq` carry no primality hypothesis: the cut-off is
    -- a property of the forms' range, so the statements are stronger than the
    -- note's.
    `DyadicShells.ShellRange.not_dvd_of_lt_of_le,
    `DyadicShells.ShellRange.forms_pos,
    `DyadicShells.ShellRange.forms_lt_two_mul,
    `DyadicShells.ShellRange.sq_not_dvd_forms,
    `DyadicShells.ShellRange.padicValNat_le_one_of_sq_not_dvd,
    `DyadicShells.ShellRange.Z_eq_zero_of_two_mul_le_sq,
    -- Target A §4e: exclusivity — an odd prime divides at most one of u, H-u, H+u.
    `DyadicShells.ShellRange.eq_two_of_dvd_two_pow,
    `DyadicShells.ShellRange.not_dvd_two_pow_of_odd,
    `DyadicShells.ShellRange.not_dvd_u_and_L,
    `DyadicShells.ShellRange.not_dvd_u_and_R,
    `DyadicShells.ShellRange.not_dvd_L_and_R,
    `DyadicShells.ShellRange.at_most_one_form_dvd,
    -- Target A §4f, first counting identity: C_uu = C_LL by the reflection
    -- u ↦ H - u.  Needs only `Even H`; `M` is unrestricted.
    `DyadicShells.ShellCounts.mem_offsets,
    `DyadicShells.ShellCounts.pos_of_mem_offsets,
    `DyadicShells.ShellCounts.reflect_mem,
    `DyadicShells.ShellCounts.Cuu_eq_CLL,
    `DyadicShells.ShellCounts.Cuu_eq_CLL_pow,
    -- Target A §4f, second counting identity: the odd multiples of M below 2H
    -- split at H, none of them equal to H since H is even.
    `DyadicShells.ShellCounts.Cuu_add_CRR,
    `DyadicShells.ShellCounts.Cuu_add_CRR_pow,
    -- Target A, closed forms: the odd multiples of an odd M below H counted in
    -- closed form; the L and R counts follow from the two identities above.
    `DyadicShells.ShellCounts.card_offsets,
    `DyadicShells.ShellCounts.Cuu_closed,
    `DyadicShells.ShellCounts.CLL_closed,
    `DyadicShells.ShellCounts.CRR_closed,
    `DyadicShells.ShellCounts.Cuu_add_CLL_add_CRR,
    `DyadicShells.ShellCounts.total_closed,
    -- Target A: the deficit against the limit model, cleared of denominators,
    -- is bounded by 2M; this is the note's |f| <= 2.
    `DyadicShells.ShellCounts.total_deficit_bound,
    -- Target A: the window at H and at 2H, and the exact sawtooth identity it
    -- forces; these identify the deficit rather than only bounding it.
    `DyadicShells.ShellCounts.Cuu_window,
    `DyadicShells.ShellCounts.Cuu_window_two_mul,
    `DyadicShells.ShellCounts.total_sawtooth,
    -- Target A: the sawtooth in real form, and the bridge from the N-counts to
    -- it. sawtooth_eq_deficit is the shared starting point of A.9, A.10 and the
    -- first moment; the two ceil lemmas are the windows of A.8w read through
    -- Int.ceil_eq_iff; the two sawtooth_of lemmas evaluate f below A = 1, which
    -- the first-moment reduction needs. No backticks in this comment: the
    -- declaration count in VERIFICATION_STATUS.md is read off backtick-prefixed
    -- names, and a backticked identifier in a comment inflates it.
    `DyadicShells.ShellSawtooth.psi,
    `DyadicShells.ShellSawtooth.sawtooth,
    `DyadicShells.ShellSawtooth.sawtooth_eq_ceils,
    `DyadicShells.ShellSawtooth.ceil_half_sub_one,
    `DyadicShells.ShellSawtooth.ceil_sub_half,
    `DyadicShells.ShellSawtooth.sawtooth_eq_deficit,
    `DyadicShells.ShellSawtooth.sawtooth_of_Ioo,
    `DyadicShells.ShellSawtooth.sawtooth_of_Ioc,
    -- Target A: the sharp bound on the sawtooth and the shift reduction it
    -- rests on. This is the trivial bound the analytic arguments use below
    -- the cut, and the last property of f the kernel did not see.
    `DyadicShells.ShellSawtooth.psi_add_int,
    `DyadicShells.ShellSawtooth.psi_nonneg,
    `DyadicShells.ShellSawtooth.psi_lt_one,
    `DyadicShells.ShellSawtooth.sawtooth_shift,
    `DyadicShells.ShellSawtooth.abs_one_sub_sub_psi_le,
    `DyadicShells.ShellSawtooth.sawtooth_abs_le,
    `DyadicShells.ShellSawtooth.sawtooth_five_halves
  ]
  for desired in wanted do
    let actual ← if env.contains desired then pure desired else do
      match env.constants.toList.find? (fun entry => entry.1.toString.endsWith ("." ++ desired.toString)) with
      | some entry => pure entry.1
      | none => throwError "Missing declaration: {desired}"
    let axioms ← liftCoreM (collectAxioms actual)
    if axioms.any (fun name => !(#[`propext, `Classical.choice, `Quot.sound]).contains name) then
      throwError "Unexpected axioms for {actual}: {axioms}"
    elabCommand (← `(command| #print axioms $(mkIdent actual)))
  logInfo m!"Audited {wanted.size} declarations; all axioms are permitted."
