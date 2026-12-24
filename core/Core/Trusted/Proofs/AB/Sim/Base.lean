module

public import Core.Trusted.Proofs.AB.Sim.Upto
public import Core.Trusted.Proofs.Memory.Found

/-
  The control of a context in A and in B agree (`CtlRel`): the same address, registers and labels, the same
  handles read as B handles, and a message register holds in B the answer it holds in A together with the
  index of a receipt of it before the current point. An authorising message names in the reading a receipt
  that B accepts (`authIdx_of`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- A message register of A and of B agree: both empty, or B holds the answer A holds with the index of a
    receipt of it by `c` before `τ` with no crash since. -/
def MsgRel (evs : List Ev) (c : Ctx) (τ : Nat) (am : Option Msg) (bm : Option (Nat × Message)) : Prop :=
  (am = none ∧ bm = none) ∨
    ∃ msg j, am = some msg ∧ bm = some (j, toMessage msg) ∧ j < τ ∧ evs[j]? = some (.recv c (toMessage msg)) ∧
      ∀ k, j < k → k < τ → evs[k]? ≠ some .crash

/-- A's control `l` of context `c` and B's control `t` agree at the point `τ` of the reading `evs`:
    address, registers and labels, handle and message labels and open branches, handles read as B
    handles, and a message register holds in B the answer it holds in A with the index of a receipt. -/
structure CtlRel (evs : List Ev) (c : Ctx) (τ : Nat) (l : Ctl) (t : TCtl) : Prop where
  pc : l.pc = t.pc
  reg : l.reg = t.reg
  lab : l.lab = t.lab
  capLab : l.capLab = t.capLab
  msgLab : l.msgLab = t.msgLab
  ctl : l.ctl = t.ctl
  cap : ∀ k, toHandle (l.cap k) = t.cap k
  msg : ∀ m, MsgRel evs c τ (l.msg m) (t.msg m)
  rel : l.rel = t.rel

theorem CtlRel.mono {evs : List Ev} {c : Ctx} {τ τ' : Nat} {l : Ctl} {t : TCtl} (h : CtlRel evs c τ l t)
    (hle : τ ≤ τ') (hnc : ∀ k, τ ≤ k → k < τ' → evs[k]? ≠ some .crash) : CtlRel evs c τ' l t := by
  refine ⟨h.pc, h.reg, h.lab, h.capLab, h.msgLab, h.ctl, h.cap, fun m => ?_, h.rel⟩
  rcases h.msg m with hn | ⟨msg, j, h1, h2, h3, h4, h5⟩
  · exact Or.inl hn
  · refine Or.inr ⟨msg, j, h1, h2, by omega, h4, fun k hk1 hk2 => ?_⟩
    by_cases hkt : k < τ
    · exact h5 k hk1 hkt
    · exact hnc k (by omega) hk2

theorem CtlRel.owed_irrel {evs : List Ev} {c : Ctx} {τ : Nat} {l : Ctl} {t : TCtl} (h : CtlRel evs c τ l t)
    (o : Option Pending) : CtlRel evs c τ l { t with owed := o } :=
  ⟨h.pc, h.reg, h.lab, h.capLab, h.msgLab, h.ctl, h.cap, h.msg, h.rel⟩

/-- B's control may carry any labels when it agrees with A's in everything else. -/
theorem CtlRel.relabel {evs : List Ev} {c : Ctx} {τ : Nat} {l : Ctl} {t : TCtl} (h : CtlRel evs c τ l t)
    {t' : TCtl} (hpc : t'.pc = t.pc) (hreg : t'.reg = t.reg) (hcap : t'.cap = t.cap) (hmsg : t'.msg = t.msg)
    (hrl : t'.rel = t.rel) (hcl : t'.capLab = t.capLab) (hml : t'.msgLab = t.msgLab) (hctl : t'.ctl = t.ctl) :
    CtlRel evs c τ l { t' with lab := l.lab } :=
  ⟨h.pc.trans hpc.symm, h.reg.trans hreg.symm, rfl, h.capLab.trans hcl.symm, h.msgLab.trans hml.symm,
    h.ctl.trans hctl.symm,
    fun k => (h.cap k).trans (congrFun hcap k).symm,
    fun m => by
      show MsgRel evs c τ (l.msg m) (t'.msg m)
      rw [hmsg]
      exact h.msg m,
    h.rel.trans hrl.symm⟩

/-- A control agreeing with A's keeps agreeing with A's labels set. -/
theorem CtlRel.lab' {evs : List Ev} {c : Ctx} {τ : Nat} {l : Ctl} {t : TCtl} (h : CtlRel evs c τ l t) :
    CtlRel evs c τ l { t with lab := l.lab } :=
  h.relabel rfl rfl rfl rfl rfl rfl rfl rfl

theorem CtlRel.next {evs : List Ev} {c : Ctx} {τ : Nat} {l : Ctl} {t : TCtl} (h : CtlRel evs c τ l t) :
    CtlRel evs c τ l.next t.next :=
  ⟨by show l.pc + 1 = t.pc + 1; rw [h.pc], h.reg, h.lab, h.capLab, h.msgLab, h.ctl, h.cap, h.msg, h.rel⟩

/-- Agreement is kept by protecting a handle register: both controls copy the
    protected handle to its read-only copy. -/
theorem CtlRel.protectNext {evs : List Ev} {c : Ctx} {τ : Nat} {l : Ctl} {t : TCtl}
    (h : CtlRel evs c τ l t) (k : Reg) :
    CtlRel evs c τ (l.protectNext k) (t.protectNext k) := by
  have hinj : Function.Injective toHandle := by
    intro a b hab
    cases a <;> cases b <;> simp only [toHandle, Handle.mk.injEq, Cap.mk.injEq] at hab ⊢
    exact ⟨hab.1, hab.2.1, hab.2.2⟩
  refine ⟨by show l.pc + 1 = t.pc + 1; rw [h.pc], h.reg, h.lab, h.capLab, h.msgLab, h.ctl, ?_,
    h.msg, h.rel⟩
  intro r
  show toHandle ((l.protectNext k).cap r) = (t.protectNext k).cap r
  simp only [Ctl.protectNext, TCtl.protectNext]
  have hbl : ∀ x : Cap, (toHandle x).base = x.loc := fun _ => rfl
  have hgl : ∀ x : Cap, (toHandle x).gen = x.gen := fun _ => rfl
  by_cases hr : (l.cap r).loc = (l.cap k).loc ∧ (l.cap r).gen = (l.cap k).gen
  · have hr2 : (t.cap r).base = (t.cap k).base ∧ (t.cap r).gen = (t.cap k).gen :=
      ⟨(congrArg Handle.base (h.cap r)).symm.trans
        (hr.1.trans (congrArg Handle.base (h.cap k))),
       (congrArg Handle.gen (h.cap r)).symm.trans
        (hr.2.trans (congrArg Handle.gen (h.cap k)))⟩
    rw [if_pos hr, if_pos hr2]
    exact congrArg (fun hh => { hh with write := false }) (h.cap r)
  · have hr2 : ¬ ((t.cap r).base = (t.cap k).base ∧ (t.cap r).gen = (t.cap k).gen) := by
      intro hB
      exact hr ⟨(congrArg Handle.base (h.cap r)).trans
        (hB.1.trans (congrArg Handle.base (h.cap k)).symm),
        (congrArg Handle.gen (h.cap r)).trans
        (hB.2.trans (congrArg Handle.gen (h.cap k)).symm)⟩
    rw [if_neg hr, if_neg hr2]
    exact h.cap r

theorem CtlRel.cleared {evs : List Ev} {c : Ctx} {τ : Nat} {l : Ctl} {t : TCtl} (h : CtlRel evs c τ l t) :
    CtlRel evs c τ l.cleared t.cleared :=
  ⟨by show l.pc + 1 = t.pc + 1; rw [h.pc], rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => Or.inl ⟨rfl, rfl⟩, rfl⟩

theorem CtlRel.set {evs : List Ev} {c : Ctx} {τ : Nat} {l : Ctl} {t : TCtl} (h : CtlRel evs c τ l t)
    (r : Reg) (v lb : Nat) : CtlRel evs c τ (l.set r v lb) (t.put r v lb) := by
  refine ⟨h.pc, ?_, ?_, h.capLab, h.msgLab, h.ctl, h.cap, h.msg, ?_⟩
  · funext q
    show (if q = r then v % 2 ^ 64 else l.reg q) = (if q = r then v % 2 ^ 64 else t.reg q)
    rw [h.reg]
  · funext q
    show (if q = r then lb else l.lab q) = (if q = r then lb else t.lab q)
    rw [h.lab]
  · funext q
    show (if q = r then false else l.rel q) = (if q = r then false else t.rel q)
    rw [h.rel]

theorem CtlRel.setRel {evs : List Ev} {c : Ctx} {τ : Nat} {l : Ctl} {t : TCtl} (h : CtlRel evs c τ l t)
    (r : Reg) (v lb : Nat) (rel : Bool := true) : CtlRel evs c τ (l.setRel r v lb rel) (t.putRel r v lb rel) := by
  have hs := h.set r v lb
  refine ⟨hs.pc, hs.reg, hs.lab, hs.capLab, hs.msgLab, hs.ctl, hs.cap, hs.msg, ?_⟩
  funext q
  show (if q = r then rel else l.rel q) = (if q = r then rel else t.rel q)
  rw [h.rel]

/-- Agreement is kept by a read-modify-write. -/
theorem CtlRel.found {evs : List Ev} {c : Ctx} {τ : Nat} {l : Ctl} {t : TCtl} (h : CtlRel evs c τ l t)
    (op : RmwOp Reg) (r : Reg) (v lb : Nat) (made : Bool) :
    CtlRel evs c τ (l.found op r v lb made) (t.found op r v lb made) := by
  cases op with
  | cas e w =>
    show CtlRel evs c τ _ ((t.put r v lb).put e made.toNat (joinLabel lb (t.lab e)))
    rw [← h.lab]
    exact (h.set r v lb).set e made.toNat _
  | _ => exact h.set r v lb

/-- And, with A's labels, whatever label B gives what it found. -/
theorem CtlRel.foundLab {evs : List Ev} {c : Ctx} {τ : Nat} {l : Ctl} {t : TCtl} (h : CtlRel evs c τ l t)
    (op : RmwOp Reg) (r : Reg) (v a b : Nat) (made : Bool) :
    CtlRel evs c τ (l.found op r v a made)
      { t.found op r v b made with lab := (l.found op r v a made).lab } := by
  cases op with
  | cas e w => exact ((h.set r v a).set e made.toNat _).relabel rfl rfl rfl rfl rfl rfl rfl rfl
  | _ => exact (h.set r v a).relabel rfl rfl rfl rfl rfl rfl rfl rfl

theorem CtlRel.jump {evs : List Ev} {c : Ctx} {τ : Nat} {l : Ctl} {t : TCtl} (h : CtlRel evs c τ l t)
    (k : Nat) : CtlRel evs c τ { l with pc := k } { t with pc := k } :=
  ⟨rfl, h.reg, h.lab, h.capLab, h.msgLab, h.ctl, h.cap, h.msg, h.rel⟩

theorem CtlRel.withCap {evs : List Ev} {c : Ctx} {τ : Nat} {l : Ctl} {t : TCtl} (h : CtlRel evs c τ l t)
    (k : Reg) (cap : Cap) :
    CtlRel evs c τ (l.withCap k cap) { t with cap := fun r => if r = k then toHandle cap else t.cap r, pc := t.pc + 1 } := by
  refine ⟨by show l.pc + 1 = t.pc + 1; rw [h.pc], h.reg, h.lab, h.capLab, h.msgLab, h.ctl, fun r => ?_, h.msg, h.rel⟩
  show toHandle (if r = k then cap else l.cap r) = (if r = k then toHandle cap else t.cap r)
  split
  · rfl
  · exact h.cap r

theorem CtlRel.ctlLab {evs : List Ev} {c : Ctx} {τ : Nat} {l : Ctl} {t : TCtl} (h : CtlRel evs c τ l t) :
    l.ctlLab = t.ctlLab := by
  simp only [Ctl.ctlLab, TCtl.ctlLab, h.ctl]

theorem CtlRel.take {evs : List Ev} {c : Ctx} {τ : Nat} {l : Ctl} {t : TCtl} {n : Nat} (h : CtlRel evs c τ l t)
    (m q : Reg) (am : Option Msg) (bm : Option (Nat × Message)) (hm : MsgRel evs c τ am bm) :
    CtlRel evs c τ { l with
        msg := upd l.msg m am
        msgLab := upd l.msgLab m (joinLabel (l.lab q) l.ctlLab)
        taken := upd l.taken m n
        pc := l.pc + 1 }
      { t with
        msg := fun r => if r = m then bm else t.msg r
        msgLab := fun r => if r = m then
          joinLabel (t.lab q) t.ctlLab
          else t.msgLab r
        pc := t.pc + 1 } := by
  refine ⟨by show l.pc + 1 = t.pc + 1; rw [h.pc], h.reg, h.lab, h.capLab, ?_, h.ctl, h.cap, fun r => ?_, h.rel⟩
  · funext r
    show (if r = m then joinLabel (l.lab q) l.ctlLab else l.msgLab r) =
      (if r = m then joinLabel (t.lab q) t.ctlLab
        else t.msgLab r)
    by_cases hr : r = m
    · rw [if_pos hr, if_pos hr, h.lab, h.ctlLab]
    · rw [if_neg hr, if_neg hr, h.msgLab]
  · show MsgRel evs c τ (if r = m then am else l.msg r) (if r = m then bm else t.msg r)
    by_cases hr : r = m
    · rw [if_pos hr, if_pos hr]
      exact hm
    · rw [if_neg hr, if_neg hr]
      exact h.msg r

theorem CtlRel.withCapLab {evs : List Ev} {c : Ctx} {τ : Nat} {l : Ctl} {t : TCtl} (h : CtlRel evs c τ l t)
    (k : Reg) (cap : Cap) (cl : Nat) :
    CtlRel evs c τ ((l.withCap k cap).withCapLab k cl)
      { t with cap := fun r => if r = k then toHandle cap else t.cap r, capLab := fun r => if r = k then cl else t.capLab r, pc := t.pc + 1 } := by
  refine ⟨by show l.pc + 1 = t.pc + 1; rw [h.pc], h.reg, h.lab, ?_, h.msgLab, h.ctl, fun r => ?_, h.msg, h.rel⟩
  · funext r
    show (if r = k then cl else l.capLab r) = (if r = k then cl else t.capLab r)
    by_cases hr : r = k
    · rw [if_pos hr, if_pos hr]
    · rw [if_neg hr, if_neg hr, h.capLab]
  · show toHandle (if r = k then cap else l.cap r) = (if r = k then toHandle cap else t.cap r)
    split
    · rfl
    · exact h.cap r

theorem CtlRel.atJoin {evs : List Ev} {c : Ctx} {τ : Nat} {l : Ctl} {t : TCtl} (h : CtlRel evs c τ l t)
    (code : Code) : CtlRel evs c τ (l.atJoin code) (t.atJoin code.joinAt) := by
  refine ⟨h.pc, h.reg, h.lab, h.capLab, h.msgLab, ?_, h.cap, h.msg, h.rel⟩
  simp only [Ctl.atJoin, TCtl.atJoin, h.ctl, h.pc]

theorem CtlRel.branched {evs : List Ev} {c : Ctx} {τ : Nat} {l : Ctl} {t : TCtl} (h : CtlRel evs c τ l t)
    (r : Reg) (k : Nat) : CtlRel evs c τ (l.branched r k) (t.branched r k) := by
  refine ⟨rfl, h.reg, h.lab, h.capLab, h.msgLab, ?_, h.cap, h.msg, h.rel⟩
  simp only [Ctl.branched, TCtl.branched, h.lab, h.ctl, h.pc]

theorem toHandle_noCap : toHandle noCap = noHandle := rfl

theorem ctlRel_init (evs : List Ev) (code : Code) (c : Ctx) (τ : Nat) :
    CtlRel evs c τ (Ctl.init code c) (TCtl.init code c) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => Or.inl ⟨rfl, rfl⟩, rfl⟩

theorem ctlRel_freeInit (evs : List Ev) (code : Code) (c : Ctx) (τ : Nat) :
    CtlRel evs c τ (Ctl.freeInit code c) (TCtl.freeInit code c) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => Or.inl ⟨rfl, rfl⟩, rfl⟩

/-- A crash restart control of A (`RestartCtlOk`: per context admissible free or canonical)
    agrees with a restart control of B (`RestartTCtlOk`) carrying the same registers and handles. -/
theorem ctlRel_restart (evs : List Ev) (code : Code) (c : Ctx) (τ : Nat) (ctl : Ctx → Ctl)
    (h : RestartCtlOk code ctl) :
    ∃ t', RestartTCtlOk code c t' ∧ CtlRel evs c τ (ctl c) t' := by
  rcases h c with hadm | hinit
  · obtain ⟨hpc, hreg, hctl⟩ := hadm
    refine ⟨⟨code.entry c, (ctl c).reg, fun k => toHandle ((ctl c).cap k), fun _ => none,
      fun _ => 1 <<< 64, fun _ => 1 <<< 64, fun _ => 0, [], fun _ => false, none⟩, Or.inl ?_, ?_⟩
    · exact ⟨rfl, fun r => ⟨rfl, rfl, rfl, rfl, rfl, (hreg r).2.2.2.2.2.2.1, (hreg r).2.2.2.2.2.2.2⟩, rfl, rfl⟩
    · exact ⟨hpc, rfl, funext fun r => (hreg r).1, funext fun r => (hreg r).2.1,
        funext fun r => (hreg r).2.2.1, hctl, fun _ => rfl,
        fun m => Or.inl ⟨(hreg m).2.2.2.2.1, rfl⟩, funext fun r => (hreg r).2.2.2.1⟩
  · refine ⟨TCtl.init code c, Or.inr rfl, ?_⟩
    rw [hinit]
    exact ctlRel_init evs code c τ

theorem toCellKind_kindOf (k : Nat) (exec : Bool) :
    toCellKind (kindOf k) exec = (cellKindOf k).withExec exec := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => rfl

end Gabbro.Core.AB
