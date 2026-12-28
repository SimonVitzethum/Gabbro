module

public import Core.Lang.M0a.Proofs.NonVacuous.Hard.S2
public import Core.Lang.M0a.Proofs.NonVacuous.Named
public import Core.Lang.M0a.Proofs.Goal.Assembly

/-
  Runs of machine S that faults of the processor steer: on hardware without row 7 a fault sets the address and one
  register of a running thread (`On.jump`), so every instruction of an image can run at once, whatever stands before it.
  A run in which a guarantee fails shows that its text is refused (`SRefuted.of_run`): an accepted text keeps every
  guarantee on all hardware that has its rows, and this hardware has all rows the text names.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- The state with thread `0` as `t`. -/
def putT (s : S.SState) (t : S.Thread) : S.SState :=
  { s with threads := fun j => if j = 0 then some t else s.threads j }

/-- Thread `0` runs in the state at address `a`. -/
structure On (s : S.SState) (t : S.Thread) (a : Nat) : Prop where
  first : s.threads 0 = some t
  runs : t.done = false
  awake : t.blocked = false
  place : t.rip = a
  quiet : s.stopping = []
  room : t.buf.length ≤ 7

/-- The thread after a fault set register `r` and its address. -/
def jumped (t : S.Thread) (r : S.GReg) (v a : Nat) : S.Thread := { t.set r v with rip := a, flags := flat }

section steps

variable {img : S.SImage} {os : S.Os} {s : S.SState} {t : S.Thread} {a : Nat}

theorem On.calm (U : On s t a) : 0 ∉ s.stopping.map Prod.fst := by
  rw [U.quiet]
  exact List.not_mem_nil

/-- Another state of the same thread. -/
theorem On.put {t' : S.Thread} {b : Nat} (U : On s t a) (h1 : t'.done = t.done) (h2 : t'.blocked = t.blocked)
    (h3 : t'.rip = b) (h4 : t'.buf.length ≤ 7) : On (putT s t') t' b :=
  ⟨rfl, h1.trans U.runs, h2.trans U.awake, h3, U.quiet, h4⟩

theorem on_start (os : S.Os) : On (S.SState.start os) (S.Thread.start os.startRegs os.startFlags) 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, Nat.zero_le _⟩

theorem On.leap {hw : S.SHw} (hf : hw.cpuFaults = true) (U : On s t a) (r : S.GReg) {v b : Nat} (hv : v < 2 ^ 64)
    (hb : b < 2 ^ 64) : S.SStep img.code os hw s (.glitchPc 0 r v b flat) (putT s (jumped t r v b)) :=
  .glitchPc (.inl hf) hv hb U.first U.runs U.awake U.calm

theorem On.jump {cr fa un re : Bool} (U : On s t a) (r : S.GReg) {v b : Nat} (hv : v < 2 ^ 64) (hb : b < 2 ^ 64) :
    S.SStep img.code os (someHw cr fa true un re) s (.glitchPc 0 r v b flat) (putT s (jumped t r v b)) :=
  U.leap rfl r hv hb

theorem On.jumped (U : On s t a) (r : S.GReg) (v b : Nat) : On (putT s (jumped t r v b)) (jumped t r v b) b :=
  U.put rfl rfl rfl U.room

theorem On.turn {cr fa un re : Bool} (U : On s t a) (r : S.GReg) {v : Nat} (hv : v < 2 ^ 64) :
    S.SStep img.code os (someHw cr fa true un re) s (.glitch 0 r v) (putT s (t.set r v)) :=
  .glitch (.inl rfl) hv U.first U.runs U.awake U.calm

theorem On.turned (U : On s t a) (r : S.GReg) (v : Nat) : On (putT s (t.set r v)) (t.set r v) a :=
  U.put rfl rfl U.place U.room

theorem room_fits {n k : Nat} {hw : S.SHw} (h : k ≤ 8) (hh : hw.bufLimit = some 7 := by rfl) :
    hw.bufLimit = some n → k ≤ n + 1 := fun hn => by
  rw [hh] at hn
  cases hn
  exact h

theorem On.move (U : On s t a) {d : S.GReg} {w : Nat} (hc : img.code a = some (.movRI d w))
    (he : (S.SInstr.movRI d w).encodable = true) :
    S.SStep img.code os looseHw s (.exec 0 a) (putT s (t.set d w).next) := by
  obtain rfl := U.place
  exact .exec U.first U.runs U.awake hc he (.movRI d w) (fun _ => room_fits (Nat.le_succ_of_le U.room)) nofun nofun
    U.calm

theorem On.moved (U : On s t a) (d : S.GReg) (w : Nat) : On (putT s (t.set d w).next) (t.set d w).next (a + 1) :=
  U.put rfl rfl (congrArg (· + 1) U.place) U.room

theorem On.load (U : On s t a) {d : S.GReg} {o : S.Mem} (hc : img.code a = some (.load d o))
    (he : o.encodable = true) :
    S.SStep img.code os looseHw s (.exec 0 a) (putT s (t.set d (S.read64 (t.view s.mem) (t.addr o))).next) := by
  obtain rfl := U.place
  exact .exec U.first U.runs U.awake hc he (.load d o) (fun _ => room_fits (Nat.le_succ_of_le U.room)) nofun nofun
    U.calm

/-- The thread after the store of register `r` at `o`. -/
def stored (t : S.Thread) (o : S.Mem) (r : S.GReg) : S.Thread :=
  { t.next with buf := t.buf ++ [⟨t.addr o, S.bytesOf (t.reg r)⟩] }

theorem On.store {cr fa cp un re : Bool} (U : On s t a) {r : S.GReg} {o : S.Mem} (hc : img.code a = some (.store o r))
    (he : o.encodable = true) :
    S.SStep img.code os (someHw cr fa cp un re) s (.exec 0 a) (putT s (stored t o r)) := by
  obtain rfl := U.place
  refine .exec U.first U.runs U.awake hc he (.store o r) (fun _ => room_fits ?_) nofun nofun U.calm
  show (t.buf ++ [_]).length ≤ 8
  rw [List.length_append]
  exact Nat.succ_le_succ U.room

theorem On.locked (U : On s t a) (hb : t.buf = []) {l : S.LockOp} {r : S.GReg} {o : S.Mem}
    (hc : img.code a = some (.locked l o r)) (he : (S.SInstr.locked l o r).encodable = true) :
    ∃ s', S.SStep img.code os looseHw s (.exec 0 a) s' := by
  obtain rfl := U.place
  refine ⟨_, .exec U.first U.runs U.awake hc he (.locked l o r flat hb) (fun _ => room_fits ?_) nofun
    (fun _ _ _ _ => .inl rfl) U.calm⟩
  show (((l.out r).elim t fun q => t.set q _).buf).length ≤ 8
  cases l.out r <;> exact Nat.le_succ_of_le U.room

/-- Behind the last instruction every fetch fails, and the program ends. -/
theorem On.trap (U : On s t a) (hc : img.code a = none) :
    S.SStep img.code os looseHw s (.trap 0)
      (let dm := S.drainAll 0 t.buf s.mem s.stale
       ⟨fun j => (s.threads j).map fun u => { u with
          done := true, buf := if j = 0 then [] else u.buf, reg := fun _ => 0, flags := S.cmpFlags 0 0 },
        dm.1, s.durable, dm.2, s.starts, (0, 0), s.flushing, s.mapped, [], s.hist, [], []⟩) := by
  obtain rfl := U.place
  exact .udTrap U.first U.runs U.awake (.inl hc) U.calm

end steps

section trace

variable {tr : S.STrace} {img : S.SImage}

theorem op_exec {i k a : Nat} {s : S.SState} {t : S.Thread} (h : tr[i]? = some (s, .exec k a))
    (ht : s.threads k = some t) : tr.op img i = (img.ann a).map (·.read t) := by
  unfold S.STrace.op
  rw [h]
  show (img.ann a).bind (fun o => (s.threads k).map fun t => o.read t) = _
  rw [ht]
  cases img.ann a <;> rfl

theorem op_fault {i : Nat} {s : S.SState} {k : Nat} {r : S.GReg} {v b : Nat} {f : S.Flags}
    (h : tr[i]? = some (s, .glitchPc k r v b f)) : tr.op img i = none := by
  unfold S.STrace.op
  rw [h]

theorem op_none {i : Nat} (h : tr[i]? = none) : tr.op img i = none := by
  unfold S.STrace.op
  rw [h]

end trace

section refuted

/-- Leg `j` of the list of a run on S fails in a run of a text the checker refuses. -/
def SRefuted (j : Nat) : Prop := ∃ p os hw tr s, ¬ stage.accepts p ∧ WellFormedText p ∧ stage.hwOkS p hw ∧
  S.OsOk (stage.scontract p) os ∧ S.Runs (stage.simage p) os hw tr ∧
  S.SRun (stage.simage p) os hw (S.SState.start os) tr s ∧ S.OutsideKeeps tr (stage.simage p) hw hw.confined ∧
  ¬ (sRunList tr (stage.simage p) hw s).getD j True

theorem runs_list {tr : S.STrace} {img : S.SImage} {hw : S.SHw} {s : S.SState} (G : S.Guarantees tr img hw s)
    (H : S.Guarantees2 tr img hw) (j : Nat) : (sRunList tr img hw s).getD j True := by
  match j with
  | 0 => exact G.memSafe
  | 1 => exact G.disjoint
  | 2 => exact G.raceFree
  | 3 => exact G.lockDiscipline
  | 4 => exact G.lockExclusive
  | 5 => exact G.confined
  | 6 => exact G.noLeak
  | 7 => exact G.erasure
  | 8 => exact G.memoryWithin
  | 9 => exact G.noDownFlow
  | 10 => exact G.clausesKept
  | 11 => exact G.required
  | 12 => exact G.askProvenance
  | 13 => exact H.current
  | 14 => exact H.cryptoHygiene
  | 15 => exact H.constTime
  | 16 => exact H.budgetsMet
  | 17 => exact H.holdWithin
  | 18 => exact H.crashConsistent
  | 19 => exact H.protocolsKept
  | 20 => exact H.reachKept
  | 21 => exact H.releasesDeclared
  | 22 => exact H.oncePerStart
  | 23 => exact G.ctxKnown
  | 24 => exact H.switchesDeclared
  | 25 => exact H.storesWithinLabel
  | 26 => exact H.answersCurrent
  | 27 => exact G.typed
  | 28 => exact H.sharedMarked
  | _ + 29 => trivial

/-- A text that runs on hardware with no row but the two every text has, under the generic host, and declares no faults
    of memory. -/
structure Driven (p : String) : Prop where
  well : WellFormedText p
  hw : stage.hwOkS p looseHw
  faults : (stage.simage p).decl.faults = none
  newest : ∀ q, ¬ (stage.decl p).mayKeep q

/-- The host a run of the text has. -/
def textHost (p : String) : S.Os := hostFor (stage.scontract p)

/-- A run that breaks a leg shows that its text is refused. -/
theorem SRefuted.of_run {p : String} (L : Driven p) {tr : S.STrace} {s : S.SState} {j : Nat}
    (hs : S.SRun (stage.simage p) (textHost p) looseHw (S.SState.start (textHost p)) tr s)
    (ho : S.OutsideKeeps tr (stage.simage p) looseHw looseHw.confined)
    (hn : ¬ (sRunList tr (stage.simage p) looseHw s).getD j True) : SRefuted j := by
  refine ⟨p, textHost p, looseHw, tr, s, fun ha => hn ?_, L.well, L.hw, host_ok stage p, ⟨⟨_, hs⟩, ho⟩, hs, ho, hn⟩
  have M := goal_machineS stage (fun _ => rfl) stage_srules stage_ownMemory stage_lockMemory
    (goal_system stage (fun _ => rfl) stage_srules stage_ownMemory)
  obtain ⟨G, H⟩ := (((M.1 p ha).2 looseHw L.hw).2 _ (host_ok stage p)).1 tr s hs ho fun k pt h => by
    have h1 := L.faults
    rw [show (stage.simage p).decl.faults = some (k, pt) from h] at h1
    cases h1
  exact runs_list G H j

/-- No step of a party outside. -/
theorem inner_keeps {tr : S.STrace} {img : S.SImage} {hw : S.SHw} (hi : (tr.all fun q => innerEv q.2) = true) :
    S.OutsideKeeps tr img hw hw.confined := by
  have hn : ∀ {i : Nat} {s : S.SState} {e : S.SEv}, tr[i]? = some (s, e) → innerEv e = true := fun hj =>
    List.all_eq_true.mp hi _ (List.mem_of_getElem? hj)
  exact ⟨fun _ _ _ _ _ hj => Bool.noConfusion (hn hj), fun _ _ _ _ hj => Bool.noConfusion (hn hj)⟩

theorem SRefuted.of_inner {p : String} (L : Driven p) {tr : S.STrace} {s : S.SState} {j : Nat}
    (hs : S.SRun (stage.simage p) (textHost p) looseHw (S.SState.start (textHost p)) tr s)
    (hi : (tr.all fun q => innerEv q.2) = true) (hn : ¬ (sRunList tr (stage.simage p) looseHw s).getD j True) :
    SRefuted j :=
  .of_run L hs (inner_keeps hi) hn

end refuted

end Gabbro.Core.Lang.M0a
