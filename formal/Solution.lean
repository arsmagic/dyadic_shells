/-
Dyadic Shells — Solution file. Proves the six theorems of `Challenge.lean`
— i.e. the six propositions of `MainResults.lean` — from the existing proof
development. The comparator checks that the theorem TYPES here are identical to
those in `Challenge.lean`.

Each proof applies an already-proved theorem from the proof files. The inlined
statement predicates of `MainResults.lean` are copies of the proof-side
definitions (for example `PassingCenters` matches `DyadicShells.passingCenters`
up to the `Classical` decidability instance); the glue below is compiled in CI
and the types are compared with `Challenge.lean` by the comparator.
-/
import MainResults
import DyadicShells.Soundness
import DyadicShells.QRSieve
import DyadicShells.TwoAdicSaturation
import DyadicShells.TwoAdicExact
import ClosedForms
import HyperbolicSieve

theorem DyadicShellsStatements.prop31 : DyadicShellsStatements.Prop31 :=
  fun p q a b A t hp hq ha hb hab hbb hA ht =>
    DyadicShells.prop31_factor_recovery p q a b A t hp hq ha hb hab hbb hA ht

theorem DyadicShellsStatements.prop41 : DyadicShellsStatements.Prop41 :=
  fun F _ _ _ h2 N hN => DyadicShells.qr_exact_pass_count h2 N hN

theorem DyadicShellsStatements.prop42 : DyadicShellsStatements.Prop42 :=
  fun N hodd h3 => DyadicShells.twoadic_saturation N hodd h3

theorem DyadicShellsStatements.target4MilestoneA :
    DyadicShellsStatements.Target4MilestoneA :=
  fun m _ N N' hN hN' h8 =>
    DyadicShells.passCard_eq_of_modEq_eight m N N' hN hN' h8

theorem DyadicShellsStatements.target4MilestoneB :
    DyadicShellsStatements.Target4MilestoneB :=
  ⟨fun N m _ hN hm => DyadicShells.ClosedForms.passCard_three_mod_four N hN m hm,
   fun N m _ hN hm => DyadicShells.ClosedForms.passCard_five_mod_eight N hN m hm,
   fun N m _ hN hm hpar =>
     DyadicShells.ClosedForms.passCard_one_mod_eight_even N hN m hm hpar,
   fun N m _ hN hm hpar =>
     DyadicShells.ClosedForms.passCard_one_mod_eight_odd N hN m hm hpar,
   fun N m _ hN => DyadicShells.ClosedForms.passCard_density N hN m⟩

theorem DyadicShellsStatements.target4MilestoneC :
    DyadicShellsStatements.Target4MilestoneC :=
  fun N k e _ hN hk he =>
    DyadicShells.HyperbolicSieve.two_mul_card_hyperbolicSieve N k hN hk e he
