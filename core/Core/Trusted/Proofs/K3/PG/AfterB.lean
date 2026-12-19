module

public import Core.Trusted.Proofs.K3.PG.TransferB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Suffixes of thread derivations at `p0` (assignment K3-PG): from a thread derivation, the
  control reached after consuming the events below an index `N`, with the remaining events.
  The suffix is unique, is the filter of the event list at `N`, and keeps the strengthened
  invariant, so the phase of a thread at any point is well defined.
-/

/-- The suffix of a thread derivation at index `N`: silent steps are consumed, and the first
    event at or after `N` stops the consumption. -/
inductive AfterCtl {x : Execution} {hw : Hw} (N : Nat) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M0.code p0) hw 0 t evs →
      TCtl → List (Nat × Ev) → Prop where
  | done {t : TCtl} : AfterCtl N (Thread.done t) t []
  | silent {t t' : TCtl} {ins : Instr} {evs : List (Nat × Ev)} {dm w : Nat}
      {hown : t.owed = none} {hins : (M0.code p0).instr t.pc = some ins}
      {hs : Silent x hw.hash 0 (nextIndex x evs) (t.atJoin (M0.code p0).joinAt) ins t'}
      {hdm : x.DomainAt 0 (nextIndex x evs) dm}
      {hsub : Thread x (M0.code p0) hw 0
        {t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm, w, false⟩}
        evs} {u : TCtl} {eh : List (Nat × Ev)} (h : AfterCtl N hsub u eh) :
      AfterCtl N (Thread.silent dm w hown hins hs hdm hsub) u eh
  | emitGo {t t' : TCtl} {ins : Instr} {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
      {dm w : Nat} {hown : t.owed = none} {hins : (M0.code p0).instr t.pc = some ins}
      {hem : Emits x hw (fun ins' => hw.dur ins' w (t.view ins')) 0 i
        (t.atJoin (M0.code p0).joinAt) ins e t'}
      {hdm : x.DomainAt 0 i dm}
      {hsub : Thread x (M0.code p0) hw 0
        {t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm, w, false⟩}
        evs} {u : TCtl} {eh : List (Nat × Ev)} (hi : i < N) (h : AfterCtl N hsub u eh) :
      AfterCtl N (Thread.emit dm w hown hins hem hdm hsub) u eh
  | emitStop {t t' : TCtl} {ins : Instr} {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
      {dm w : Nat} {hown : t.owed = none} {hins : (M0.code p0).instr t.pc = some ins}
      {hem : Emits x hw (fun ins' => hw.dur ins' w (t.view ins')) 0 i
        (t.atJoin (M0.code p0).joinAt) ins e t'}
      {hdm : x.DomainAt 0 i dm}
      {hsub : Thread x (M0.code p0) hw 0
        {t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm, w, false⟩}
        evs} (hi : ¬ i < N) :
      AfterCtl N (Thread.emit dm w hown hins hem hdm hsub) t ((i, e) :: evs)
  | tickGo {t : TCtl} {p : Pending} {i : Nat} {evs : List (Nat × Ev)}
      {hown : t.owed = some p} {htk : p.ticked = false}
      {hu : x.uarchAt i p.cell = p.w}
      {hsub : Thread x (M0.code p0) hw 0 {t with owed := some {p with ticked := true}} evs}
      {u : TCtl} {eh : List (Nat × Ev)} (hi : i < N) (h : AfterCtl N hsub u eh) :
      AfterCtl N (Thread.tick hown htk hu hsub) u eh
  | tickStop {t : TCtl} {p : Pending} {i : Nat} {evs : List (Nat × Ev)}
      {hown : t.owed = some p} {htk : p.ticked = false}
      {hu : x.uarchAt i p.cell = p.w}
      {hsub : Thread x (M0.code p0) hw 0 {t with owed := some {p with ticked := true}} evs}
      (hi : ¬ i < N) :
      AfterCtl N (Thread.tick hown htk hu hsub) t
        ((i, Ev.tick 0 (hw.dur p.ins p.w p.view) p.ins.readsArrival) :: evs)
  | touchGo {t : TCtl} {p : Pending} {i : Nat} {evs : List (Nat × Ev)}
      {hown : t.owed = some p} {htk : p.ticked = true}
      {hsub : Thread x (M0.code p0) hw 0 {t with owed := none} evs}
      {u : TCtl} {eh : List (Nat × Ev)} (hi : i < N) (h : AfterCtl N hsub u eh) :
      AfterCtl N (Thread.touch hown htk hsub) u eh
  | touchStop {t : TCtl} {p : Pending} {i : Nat} {evs : List (Nat × Ev)}
      {hown : t.owed = some p} {htk : p.ticked = true}
      {hsub : Thread x (M0.code p0) hw 0 {t with owed := none} evs} (hi : ¬ i < N) :
      AfterCtl N (Thread.touch hown htk hsub) t
        ((i, Ev.touch 0 p.cell (hw.touch (x.uarchAt i p.cell) p.ins p.touch)) :: evs)
  | specGo {t : TCtl} {i pc n w ds : Nat} {sc : List TChoice} {evs : List (Nat × Ev)}
      {dm : Nat} {hown : t.owed = none} {hdom : x.DomainAt 0 i dm} {hpcEq : pc = t.pc}
      {hn : n ≤ hw.specWindow}
      {htrans : TransientB x (M0.code p0) hw 0 i [] [] n {t with pc := pc}
        (x.uarchAt i (hw.timingCell dm)) w ds sc}
      {hsub : Thread x (M0.code p0) hw 0 t evs} {u : TCtl} {eh : List (Nat × Ev)}
      (hi : i < N) (h : AfterCtl N hsub u eh) :
      AfterCtl N (Thread.spec dm hown hdom hpcEq hn htrans hsub) u eh
  | specStop {t : TCtl} {i pc n w ds : Nat} {sc : List TChoice} {evs : List (Nat × Ev)}
      {dm : Nat} {hown : t.owed = none} {hdom : x.DomainAt 0 i dm} {hpcEq : pc = t.pc}
      {hn : n ≤ hw.specWindow}
      {htrans : TransientB x (M0.code p0) hw 0 i [] [] n {t with pc := pc}
        (x.uarchAt i (hw.timingCell dm)) w ds sc}
      {hsub : Thread x (M0.code p0) hw 0 t evs} (hi : ¬ i < N) :
      AfterCtl N (Thread.spec dm hown hdom hpcEq hn htrans hsub) t
        ((i, Ev.spec 0 pc n (hw.timingCell dm) w sc ds) :: evs)
  | stop {t : TCtl} {i : Nat} {evs : List (Nat × Ev)} {dm : Nat}
      {hown : t.owed = none} {hins : (M0.code p0).instr t.pc = some .stop}
      {hdom : x.DomainAt 0 i dm} {htail : StopTail x hw 0 dm t evs} :
      AfterCtl N (Thread.stop dm hown hins hdom htail) t ((i, Ev.endCtx 0 shp) :: evs)
  | stopCrashGo {t : TCtl} {i k : Nat} {evs rest : List (Nat × Ev)} {dm : Nat}
      {hown : t.owed = none} {hins : (M0.code p0).instr t.pc = some .stop}
      {hdom : x.DomainAt 0 i dm} {htail : StopTail x hw 0 dm t evs}
      {hsub : Thread x (M0.code p0) hw 0 (TCtl.init (M0.code p0) 0) rest}
      {u : TCtl} {eh : List (Nat × Ev)} (hi : i < N) (h : AfterCtl N hsub u eh) :
      AfterCtl N (Thread.stopCrash dm hown hins hdom htail hsub) u eh
  | stopCrashStop {t : TCtl} {i k : Nat} {evs rest : List (Nat × Ev)} {dm : Nat}
      {hown : t.owed = none} {hins : (M0.code p0).instr t.pc = some .stop}
      {hdom : x.DomainAt 0 i dm} {htail : StopTail x hw 0 dm t evs}
      {hsub : Thread x (M0.code p0) hw 0 (TCtl.init (M0.code p0) 0) rest}
      (hi : ¬ i < N) :
      AfterCtl N (Thread.stopCrash dm hown hins hdom htail hsub) t
        ((i, Ev.endCtx 0 shp) :: (evs ++ (k, Ev.crash) :: rest))
  | answerGo {t : TCtl} {i : Nat} {m : Message} {evs : List (Nat × Ev)}
      {hsub : Thread x (M0.code p0) hw 0 t evs} {u : TCtl} {eh : List (Nat × Ev)}
      (hi : i < N) (h : AfterCtl N hsub u eh) :
      AfterCtl N (Thread.answer hsub) u eh
  | answerStop {t : TCtl} {i : Nat} {m : Message} {evs : List (Nat × Ev)}
      {hsub : Thread x (M0.code p0) hw 0 t evs} (hi : ¬ i < N) :
      AfterCtl N (Thread.answer hsub) t ((i, Ev.recv 0 m) :: evs)
  | crashGo {t : TCtl} {i : Nat} {evs : List (Nat × Ev)}
      {hsub : Thread x (M0.code p0) hw 0 (TCtl.init (M0.code p0) 0) evs}
      {u : TCtl} {eh : List (Nat × Ev)} (hi : i < N) (h : AfterCtl N hsub u eh) :
      AfterCtl N (Thread.crash hsub) u eh
  | crashStop {t : TCtl} {i : Nat} {evs : List (Nat × Ev)}
      {hsub : Thread x (M0.code p0) hw 0 (TCtl.init (M0.code p0) 0) evs} (hi : ¬ i < N) :
      AfterCtl N (Thread.crash hsub) t ((i, Ev.crash) :: evs)
  | glitchGo {t : TCtl} {i r v : Nat} {hh : Handle} {evs : List (Nat × Ev)}
      {hg : hw.cpuFaults = true} {hown : t.owed = none}
      {hsub : Thread x (M0.code p0) hw 0
        {t.put r v (t.lab r) with cap := fun q => if q = r then hh else t.cap q} evs}
      {u : TCtl} {eh : List (Nat × Ev)} (hi : i < N) (h : AfterCtl N hsub u eh) :
      AfterCtl N (Thread.glitch hg hown hsub) u eh
  | glitchStop {t : TCtl} {i r v : Nat} {hh : Handle} {evs : List (Nat × Ev)}
      {hg : hw.cpuFaults = true} {hown : t.owed = none}
      {hsub : Thread x (M0.code p0) hw 0
        {t.put r v (t.lab r) with cap := fun q => if q = r then hh else t.cap q} evs}
      (hi : ¬ i < N) :
      AfterCtl N (Thread.glitch hg hown hsub) t ((i, Ev.glitch 0 t.pc r v hh) :: evs)

end Gabbro.Core.Goal
