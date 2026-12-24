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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 12123783484345210502),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 1206884391021055237),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 2653597270874617887),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 14952170595799455140),
  (`Gabbro.Core.Ref.ni_tiniAussage, 14036336879071766181),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 17128054559586822521),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 8410420091360416819),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 7900010102229907970),
  (`Gabbro.Core.Goal.GabbroGoal, 11158695577821871674),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 5674723199945356796),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 17287792566579311042),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 11424376129083350006),
  (`Gabbro.Core.AB.ARunsAreBExecutionsStatement, 5711589489761245122),
  (`Gabbro.Core.Lang.M0a.StageCompilesStatement, 6693592278592280199),
  (`Gabbro.Core.Lang.M0a.StagePreservesStatement, 11403778782806060095),
  (`Gabbro.Core.Waechter.waechterConfigPinRoot, 18043815102062894732),
]

end Gabbro.Core.Waechter
