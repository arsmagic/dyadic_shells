-- Extra axiom audit for declarations cited in the MCS correspondence table that have no `#print axioms` in the sources.
-- Run from formal/:  lake env lean AxiomAuditExtra.lean 2>&1 | tee axiom-audit-extra.txt
import ClosedForms
import DensityLimits
import HyperbolicSieve
import MultiplierPrime
import SparseFamily
import SquareCount

#print axioms DyadicShells.SquareCount.isSqMod_odd_iff
#print axioms DyadicShells.SquareCount.dvd_four_of_isSqMod_even
#print axioms DyadicShells.SquareCount.isSqMod_four_mul_iff
#print axioms DyadicShells.ClosedForms.isSquare_two_pow_mul
#print axioms DyadicShells.ClosedForms.isSquare_two_pow_mul_rev
#print axioms DyadicShells.ClosedForms.sq_of_one_mod
#print axioms DyadicShells.SquareCount.sqCard_closed
#print axioms DyadicShells.ClosedForms.passCard_three_mod_four
#print axioms DyadicShells.ClosedForms.passCard_five_mod_eight
#print axioms DyadicShells.ClosedForms.passCard_base
#print axioms DyadicShells.ClosedForms.passCard_three_base
#print axioms DyadicShells.ClosedForms.passCard_five_base
#print axioms DyadicShells.ClosedForms.passCard_one_mod_eight_base
#print axioms DyadicShells.DensityLimits.passDensity_gt
#print axioms DyadicShells.DensityLimits.tendsto_passDensity_three
#print axioms DyadicShells.DensityLimits.tendsto_passDensity_one
#print axioms DyadicShells.DensityLimits.passDensity_sharp
#print axioms DyadicShells.HyperbolicSieve.two_mul_card_hyperbolicSieve
#print axioms DyadicShells.HyperbolicSieve.card_hyperbolicSieve_eq_half
#print axioms DyadicShells.MultiplierPrime.passCard_multiplier_prime
#print axioms DyadicShells.SparseFamily.card_sparseSets
#print axioms DyadicShells.SparseFamily.card_bad_le
