/-
  File:      stage0/Stage0/Senke/Bild/Mehr/Schritt.lean
  Subject:   THE SINGLE-STEP LIFT (multi-thread image theorem, package MT1). A step of runner thread `i` that the
             memory answers alone (`MSchritt i`: the start of an instruction, or a request) and whose request lies
             in `i`'s private footprint -- in its write set if it writes (`ImFuss`): so NOT a lock step and NOT an
             atomic step, whose words lie in no private footprint -- keeps the simulation relation with the SAME
             thread machine `K`, the same positions and the same committed memory: machine G stutters
             (`mtRel_schritt`). The thread's footprint and write set are kept, its solo run is one request longer
             (`SoloLauf.priv`, `SoloLauf.ask`), and the shared memory changed inside its write set only, so the
             other threads' solo memories still agree with it (`verschmolzen_ask`). At every instruction boundary
             the thread's solo state corresponds to machine G by the single-thread chain (`mtRel_korrespondenz`).
-/
module
public import Stage0.Senke.Bild.Mehr.Relation
@[expose] public section

namespace Gabbro.Stage0.Senke.BildMehr

open Gabbro.Grammatik Gabbro.Stage0.Senke Gabbro.Stage0.Senke.BildLauf Runner.IR

set_option linter.unusedSectionVars false

variable {D : Deklaration} [Kern]

/-- The thread's entry in the configuration is its `Solo` state. -/
theorem MTRel.zustand_eq {P : Programm D} {O : Orakel D} {passes : Nat} {L : Lay D} {c : PCfg}
    {K : FadenMaschine D} {S : Nat → Option Solo} {X : Nat → MLage D} {mk : Runner.Mem}
    (hR : MTRel P O passes L c K S X mk) {i : Nat} {s : Solo} (hi : S i = some s) {r : Runner.Res T}
    (h : c.ths[i]? = some (some r)) : s.r = r :=
  Option.some.inj (Option.some.inj ((hR.zustand i s hi).symm.trans h))

/-- **The single-step lift.** A step of thread `i` answered by the memory alone, with its request inside the thread's
    private footprint, keeps the relation with the same `K`, positions and committed memory; the thread keeps its
    footprint and write set. -/
theorem mtRel_schritt {P : Programm D} {O : Orakel D} {passes : Nat} {L : Lay D} {c c' : PCfg}
    {K : FadenMaschine D} {S : Nat → Option Solo} {X : Nat → MLage D} {mk : Runner.Mem}
    (hR : MTRel P O passes L c K S X mk) {i : Nat} {s : Solo} (hi : S i = some s) (hF : ImFuss s)
    (hs : MSchritt i c c') :
    ∃ s' : Solo, s'.F = s.F ∧ s'.Wr = s.Wr ∧ MTRel P O passes L c' K (setzeS S i s') X mk := by
  cases hs with
  | @priv t ht =>
    have hr := hR.zustand_eq hi ht
    have hsolo := hR.solo i s hi
    refine ⟨{ s with r := step t }, rfl, rfl, hR.nach hi rfl (set_selbst ht) (fun j hj => set_fremd _ _ hj)
      (verschmolzen_gleich hR.mem hi rfl rfl rfl) (hsolo.priv hr) (fun y _ => GleichAt.refl _ y)⟩
  | @ask o k a m' ht hm =>
    have hr := hR.zustand_eq hi ht
    obtain ⟨m2', hm2, hV, hau⟩ := verschmolzen_ask hR.mem hi hr hF hm
    have hsolo := hR.solo i s hi
    exact ⟨{ s with r := k a, m := m2' }, rfl, rfl, hR.nach hi rfl (set_selbst ht) (fun j hj => set_fremd _ _ hj)
      hV (hsolo.ask hr hF hm2) hau⟩

/-- At an instruction boundary a registered thread either follows the
    source correspondence or has a scoped suffix delivering a value to
    its already established source position. -/
theorem mtRel_korrespondenz {P : Programm D} {O : Orakel D} {passes : Nat} {L : Lay D} {c : PCfg}
    {K : FadenMaschine D} {S : Nat → Option Solo} {X : Nat → MLage D} {mk : Runner.Mem}
    (hR : MTRel P O passes L c K S X mk) {i : Nat} {s : Solo} (hi : S i = some s) {t : T} (ht : s.r = .next t) :
    (X i).Correspondence t s.m ∨
      ∃ count, ScopedStarM (MemoryScopedControl s.F s.Wr) count t s.m (X i).start (X i).mb := by
  exact ((hR.solo i s hi).atPointer ht).imp (MLage.korrespondenz (hR.lage i s hi)) id

end Gabbro.Stage0.Senke.BildMehr
