module
public meta import Lean

open Lean

namespace Gabbro.Core.Waechter

/-- The measured hash of every pinned definition, checked by `#check_core`. -/
public meta def pinTable : Array (Name × UInt64) := #[
  (`Gabbro.Core.Assumption.DomainCoherenceUndecidableStatement, 16186600599089060185),
  (`Gabbro.Core.Katalog.Rows.FaultEnvelopeAussage, 10573586572111909873),
  (`Gabbro.Core.Katalog.Rows.FaultScheduleWithinEnvelopeAussage, 16800609547122130731),
  (`Gabbro.Core.Katalog.Rows.EccMemoryEnvelopeAussage, 8213011291557800351),
  (`Gabbro.Core.Katalog.Rows.DramMappingWellFormedAussage, 15352106439992733377),
  (`Gabbro.Core.Katalog.Rows.MemoryRowSoundAussage, 5352435832660986617),
  (`Gabbro.Core.Katalog.Rows.HammerReachAussage, 8102323660073555505),
  (`Gabbro.Core.Katalog.Rows.RowsSeparatedAussage, 824415944629355870),
  (`Gabbro.Core.Katalog.Rows.GuardRowsBetweenAussage, 3957575223615858452),
  (`Gabbro.Core.Katalog.Rows.NoCrossDomainHammerAussage, 5521555312361055092),
  (`Gabbro.Core.Assumption.Clause.ClauseSyntaxStatement, 18043043129872399146),
  (`Gabbro.Core.Assumption.Clause.ClauseSoundStatement, 405058540222407360),
  (`Gabbro.Core.Assumption.Clause.ClauseCompleteStatement, 10820005004490474002),
  (`Gabbro.Core.Assumption.Clause.ClauseDecisionStatement, 12344330447384036124),
  (`Gabbro.Core.Assumption.Clause.ClauseSatisfiableStatement, 2336714859792689380),
  (`Gabbro.Core.Katalog.RaytraceRowsGrantRayAussage, 5368676916129191802),
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 14233761635625669307),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 7419000939595950649),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 3523918801535042945),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 5963008435849833500),
  (`Gabbro.Core.Ref.ni_tiniAussage, 9283769330423871693),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 16513072537709600978),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 4650136696209556838),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 1748164122802951040),
  (`Gabbro.Core.Goal.GabbroGoal, 10467968574511937067),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 13076163085200277035),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 10018742278339036757),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 12126455840269943545),
  (`Gabbro.Core.AB.ARunsAreBExecutionsStatement, 8225565023027031789),
  (`Gabbro.Core.Lang.M0a.StageCompilesStatement, 12159041230330123520),
  (`Gabbro.Core.Lang.M0a.StagePreservesStatement, 1398352033072885751),
  (`Gabbro.Core.Waechter.waechterConfigPinRoot, 11816027327909201396),
]

end Gabbro.Core.Waechter
