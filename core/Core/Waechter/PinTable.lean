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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 13424845124012008874),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 1179519679551016158),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 11408304511378167152),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 13312567576900451361),
  (`Gabbro.Core.Ref.ni_tiniAussage, 3698860015641857612),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 4313553819820344183),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 643873909311334787),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 15606441789235414164),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 9425546139818818650),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 16583954074234999710),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 13943535351560127658),
  (`Gabbro.Core.AB.ARunsAreBExecutionsStatement, 16887615987986995096),
  (`Gabbro.Core.Lang.M0a.StageCompilesStatement, 7083562360387075781),
  (`Gabbro.Core.Lang.M0a.StagePreservesStatement, 9650730617650413425),
  (`Gabbro.Core.Waechter.waechterConfigPinRoot, 7658784472036694759),
]

end Gabbro.Core.Waechter
