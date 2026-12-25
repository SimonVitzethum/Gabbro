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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 15977366483096096115),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 586844381777640211),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 10102439935272898781),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 14378648863162737270),
  (`Gabbro.Core.Ref.ni_tiniAussage, 16046380028885286679),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 10498219606642700172),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 16165238562922177214),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 1748164122802951040),
  (`Gabbro.Core.Goal.GabbroGoal, 13242881353291623457),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 4283901421776440827),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 7176791448304714988),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 6204639008697587888),
  (`Gabbro.Core.AB.ARunsAreBExecutionsStatement, 15844661239996174129),
  (`Gabbro.Core.Lang.M0a.StageCompilesStatement, 16687256537828552436),
  (`Gabbro.Core.Lang.M0a.StagePreservesStatement, 16747714124720237580),
  (`Gabbro.Core.Waechter.waechterConfigPinRoot, 11251174187023388381),
]

end Gabbro.Core.Waechter
