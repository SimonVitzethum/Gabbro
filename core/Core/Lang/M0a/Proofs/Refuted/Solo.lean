module

public import Core.Lang.M0a.Proofs.Refuted.Refuse
public import Core.Lang.M0a.Image.Model
public import Core.Trusted.Proofs.Satisfied.Hardware

/-
  A refused text of one context as machine A runs it: without a device, an entry and a starting domain its start is
  the empty state with every context at the first instruction, and its code the list of the
  instructions behind the header. A step of context `0` is then an instruction of the list.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {ds : List DeclLine} {ss : List Stmt}

/-- Nothing in the header changes where and how context `0` starts. -/
def soloOk (ds : List DeclLine) : Bool := ds.all fun d => match d with
  | .device .. | .entry .. | .domain .. => false
  | _ => true

/-- The control a context starts with, at the first instruction behind a header of `n` lines. -/
def ctlAt (n : Nat) : Ctl :=
  { pc := n, reg := fun _ => 0, cap := fun _ => noCap, msg := fun _ => none, lab := fun _ => 0, rel := fun _ => false }

/-- The durable region the header declares. -/
def durableIn (ds : List DeclLine) : Option (Nat × Nat) :=
  ds.foldl (fun o d => match d with | .durable b n => some (b, n) | _ => o) none

/-- The start of a text with the header `ds`. -/
def beginAt (ds : List DeclLine) : CSys :=
  ⟨State.empty (fun _ => 0) (durableIn ds), fun _ => ctlAt ds.length, fun _ => 0, []⟩

/-- What a refused text of one context is on machine A. -/
structure Solo (ds : List DeclLine) (ss : List Stmt) : Prop where
  ok : refOk ds ss = true
  lines : declLines (refText ds ss) = ds
  instr : ∀ pc, (stage.code (refText ds ss)).instr pc = refInstr ds.length ss pc
  start : stage.start (refText ds ss) = State.empty (fun _ => 0) (durableIn ds)
  init : stage.init (refText ds ss) = beginAt ds
  dom : stage.initDom (refText ds ss) = fun _ => 0
  durable : durableOfText (refText ds ss) = durableIn ds
  inside : (stage.decl (refText ds ss)).outside 0 = false
  device : ∀ c, deviceCtx (refText ds ss) c = false

theorem foldl_skip {α β : Type} (f : β → α → β) (b : β) : ∀ l : List α, (∀ a ∈ l, ∀ b, f b a = b) → l.foldl f b = b
  | [], _ => rfl
  | a :: l, h => by
    rw [List.foldl_cons, h a (.head _), foldl_skip f b l fun x hx => h x (.tail _ hx)]

theorem filterMap_none {α β : Type} (f : α → Option β) : ∀ l : List α, (∀ a ∈ l, f a = none) → l.filterMap f = []
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, h a (.head _)]
    exact filterMap_none f l fun x hx => h x (.tail _ hx)

/-- Nothing in the header lets an answer stay beside a later one. -/
def newestOk (ds : List DeclLine) : Bool := ds.all fun d => match d with
  | .items _ | .random .. => false
  | _ => true

/-- Under such a header only the newest answer of a question counts. -/
theorem newest_only {p : String} (hl : declLines p = ds) (h : newestOk ds = true) (q : Nat) :
    ¬ (Decl.ofText p).mayKeep q := by
  have hi : (Decl.ofText p).items q = false := by
    show (declLines p).any _ = false
    rw [hl]
    exact List.any_eq_false.mpr fun d hd hb => by
      have := List.all_eq_true.mp h d hd
      cases d <;> first | (cases hb; done) | (cases this; done)
  have hr : (Decl.ofText p).random q = [] := by
    show (declLines p).foldl _ _ = _
    rw [hl]
    exact foldl_skip _ _ _ fun d hd b => by
      have := List.all_eq_true.mp h d hd
      cases d <;> first | rfl | cases this
  rintro (h1 | h1)
  · rw [hi] at h1; cases h1
  · exact h1 hr

theorem solo_of (hr : refOk ds ss = true) (hs : soloOk ds = true) : Solo ds ss := by
  have R := readable_of hr
  have H := head_of (Bool.and_eq_true_iff.mp hr).1
  have hl := R.declLines
  have hd : devicesOfText (refText ds ss) = [] := by
    unfold devicesOfText
    rw [hl, filterMap_none]
    · rfl
    · intro d hd
      have := List.all_eq_true.mp hs d hd
      cases d <;> first | rfl | cases this
  have hm : domainsOfText (refText ds ss) = fun _ => 0 := by
    funext c
    unfold domainsOfText
    rw [hl]
    refine foldl_skip _ _ _ fun d hd b => ?_
    have := List.all_eq_true.mp hs d hd
    cases d <;> first | rfl | cases this
  have hu : durableOfText (refText ds ss) = durableIn ds := by
    unfold durableOfText
    rw [hl]
    rfl
  have he : entriesOfText (refText ds ss) = [] := by
    unfold entriesOfText familiesOfText
    rw [hl, filterMap_none]
    · rfl
    · intro d hd
      have := List.all_eq_true.mp hs d hd
      cases d <;> first | rfl | cases this
  have hc : stage.code (refText ds ss) = elaborateText (refText ds ss) := by
    show Gabbro.Core.LibAB.withDevices _ _ (devicesOfText _) = _
    rw [hd]
    rfl
  have hn : ∀ c, (elaborateText (refText ds ss)).entry c = ds.length := by
    intro c
    show addrOfText _ _ = _
    rw [he, R.addr, List.find?_nil]
    exact R.headerLen
  refine ⟨hr, hl, fun pc => by rw [hc]; exact R.instr pc, ?_, ?_, hm, hu, ?_, fun c => ?_⟩
  · show State.empty (domainsOfText _) (durableOfText _) = _
    rw [hm, hu]
  · show codeInit _ (domainsOfText _) (durableOfText _) = _
    rw [hm, hu, hc]
    show CSys.mk _ _ _ _ = CSys.mk _ _ _ _
    refine congrArg (fun k => CSys.mk (State.empty (fun _ => 0) (durableIn ds)) k (fun _ => 0) []) (funext fun c => ?_)
    show Ctl.init _ c = _
    unfold Ctl.init
    rw [hn]
    rfl
  · show (declLines (refText ds ss)).any _ = false
    rw [hl]
    refine List.any_eq_false.mpr fun d hd h => ?_
    have h1 := List.all_eq_true.mp hs d hd
    have h2 := H.line d hd
    cases d with
    | outside c k => exact (decide_eq_true_iff.mp h2).1 (beq_iff_eq.mp h)
    | device => cases h1
    | _ => cases h
  · show (devicesOfText _).any _ = false
    rw [hd]
    rfl

/-- Hardware on which an instruction takes one unit and leaves the timing state as it is, one timing cell for each
    domain. -/
structure PlainHw (h : Hw) : Prop where
  dur : h.dur = fun _ _ _ => 1
  cell : h.timingCell = fun d => d
  touch : h.touch = fun _ _ _ => 0
  pool : h.pool = none

/-- The state after context `0` did the instruction whose step is `r` and whose control afterwards is `l`. -/
def _root_.Gabbro.Core.Ref.CSys.did (u : CSys) (r : Option Step) (l : Ctl) (rd : Bool) : CSys :=
  ⟨Step.apply (applyOpt u.ref r) (.tick 0 1 rd), upd u.ctl 0 l, upd u.uarch (u.ref.dom 0) 0,
    u.timeline ++ [(0, (applyOpt u.ref r).dom 0, 1)]⟩

/-- What the run shows of that instruction. -/
def didEv (u : CSys) (r : Option Step) (rd : Bool) : CEv := .act 0 r (visibleTo u.ref r) 1 (u.ref.dom 0) 0 rd

/-- Context `0` does the instruction it stands at. -/
theorem Solo.act (S : Solo ds ss) {h : Hw} (hh : PlainHw h) {u : CSys} {i : Instr} {r : Option Step} {l : Ctl}
    (h1 : u.ref.started 0 = true) (h2 : u.ref.ended 0 = false) (h3 : (u.ctl 0).ctl = [])
    (h4 : refInstr ds.length ss (u.ctl 0).pc = some i)
    (h5 : Exec h u.ref 0 (u.ctl 0) 1 (u.ref.clockTicks h.isolated 0) i r l) :
    stage.step (refText ds ss) h u (some (didEv u r i.readsArrival)) (CSys.did u r l i.readsArrival) := by
  have h6 : (u.ctl 0).atJoin (stage.code (refText ds ss)) = u.ctl 0 := by
    unfold Ctl.atJoin
    rw [h3]
    exact congrArg (fun k => { u.ctl 0 with ctl := k }) h3.symm
  have h7 := CStep.act (code := stage.code (refText ds ss)) (decl := stage.decl (refText ds ss)) (hw := h) (u := u)
    (c := 0) (i := i) (r := r) (l := l) (fun hf => by rw [hf 0 h1 S.inside] at h2; cases h2) S.inside h1 h2
    ((S.instr _).trans h4)
  rw [h6, hh.dur, hh.cell, hh.touch] at h7
  exact h7 h5

end Gabbro.Core.Lang.M0a
