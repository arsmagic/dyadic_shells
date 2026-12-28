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
import ShellRange
import ShellCounts
import ShellSawtooth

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

theorem DyadicShellsStatements.shellCutoff : DyadicShellsStatements.ShellCutoff :=
  fun _ _ _ hu huH hp => DyadicShells.ShellRange.sq_not_dvd_forms hu huH hp

theorem DyadicShellsStatements.shellDefectVanishes :
    DyadicShellsStatements.ShellDefectVanishes :=
  fun _ _ _ hu huH hp => DyadicShells.ShellRange.Z_eq_zero_of_two_mul_le_sq hu huH hp

theorem DyadicShellsStatements.shellExclusivity :
    DyadicShellsStatements.ShellExclusivity :=
  fun _ _ _ hp hodd huH => DyadicShells.ShellRange.at_most_one_form_dvd hp hodd huH

theorem DyadicShellsStatements.shellCountReflection :
    DyadicShellsStatements.ShellCountReflection :=
  fun _ _ hH => DyadicShells.ShellCounts.Cuu_eq_CLL hH

theorem DyadicShellsStatements.shellCountSplit :
    DyadicShellsStatements.ShellCountSplit :=
  fun _ _ hH => DyadicShells.ShellCounts.Cuu_add_CRR hH

theorem DyadicShellsStatements.shellOffsetsCard :
    DyadicShellsStatements.ShellOffsetsCard :=
  fun m => DyadicShells.ShellCounts.card_offsets m

theorem DyadicShellsStatements.shellCountClosed :
    DyadicShellsStatements.ShellCountClosed :=
  fun _ _ hM => DyadicShells.ShellCounts.Cuu_closed hM

theorem DyadicShellsStatements.shellCountClosedRR :
    DyadicShellsStatements.ShellCountClosedRR :=
  fun _ _ hH hM => DyadicShells.ShellCounts.CRR_closed hH hM

theorem DyadicShellsStatements.shellCountTotalClosed :
    DyadicShellsStatements.ShellCountTotalClosed :=
  fun _ _ hH hM => DyadicShells.ShellCounts.total_closed hH hM

theorem DyadicShellsStatements.shellDeficitBound :
    DyadicShellsStatements.ShellDeficitBound :=
  fun _ _ hH hM => DyadicShells.ShellCounts.total_deficit_bound hH hM

theorem DyadicShellsStatements.shellWindow :
    DyadicShellsStatements.ShellWindow :=
  fun _ _ hM => DyadicShells.ShellCounts.Cuu_window hM

theorem DyadicShellsStatements.shellSawtooth :
    DyadicShellsStatements.ShellSawtooth :=
  fun _ _ hH hM => DyadicShells.ShellCounts.total_sawtooth hH hM

theorem DyadicShellsStatements.shellSawtoothReal :
    DyadicShellsStatements.ShellSawtoothReal :=
  fun _ _ hH hM => DyadicShells.ShellSawtooth.sawtooth_eq_deficit hH hM

theorem DyadicShellsStatements.sawtoothBelowOne :
    DyadicShellsStatements.SawtoothBelowOne :=
  ⟨fun _ h1 h2 => DyadicShells.ShellSawtooth.sawtooth_of_Ioo h1 h2,
   fun _ h1 h2 => DyadicShells.ShellSawtooth.sawtooth_of_Ioc h1 h2⟩

theorem DyadicShellsStatements.sawtoothAbsLe :
    DyadicShellsStatements.SawtoothAbsLe :=
  ⟨DyadicShells.ShellSawtooth.sawtooth_abs_le,
   DyadicShells.ShellSawtooth.sawtooth_five_halves⟩
