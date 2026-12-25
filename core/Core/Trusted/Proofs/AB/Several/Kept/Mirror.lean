module

public import Core.Trusted.Proofs.AB.Several.Goal
public import Core.Trusted.Proofs.AB.Agree.All

/-
  The run of A beside an execution of B, read as events, is an execution of B itself (`readX`). It says of every event
  what the execution says (`Same`), index by index (`Footing.twin`, `Footing.mirror`), and what it orders the execution
  orders (`Footing.hb`). So what the reading of a run keeps, the execution keeps.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

/-- The event `e'` of a reading says what the event `e` says, up to values, sources, durations, owners, the authority,
    and the label and type a relaxed access of an outside party has. A grant of an outside party may read as a share. -/
inductive Same : Ev → Ev → Prop where
  | access {h : Handle} {e e' : Event} {a a' : Option Nat} {d d' : Nat} : e.ctx = e'.ctx → e.kind = e'.kind →
      e.loc = e'.loc → e.order = e'.order → e.part = e'.part →
      (e.order = .na → e.label = e'.label ∧ e.ty = e'.ty ∧ e.width = e'.width ∧ e.exch = e'.exch) →
      Same (.access h e a d) (.access h e' a' d')
  | alloc {c b m g o o' lb pu d d' shp : Nat} {k : CellKind} {ly : Nat → Option (Nat × Nat)} :
      Same (.alloc c b m g o lb k pu d ly shp) (.alloc c b m g o' lb k pu d' ly shp)
  | allocFail {c m lb pu d d' o o' shp : Nat} {k k' : CellKind} {ly : Nat → Option (Nat × Nat)} {ex : Bool} :
      Same (.allocFail c m lb k pu d ly ex o shp) (.allocFail c m lb k' pu d' ly ex o' shp)
  | free {c d d' shp : Nat} {h : Handle} : Same (.free c h d shp) (.free c h d' shp)
  | grant {c c' shp : Nat} {h : Handle} {a a' : Option Nat} : Same (.grant c c' h a shp) (.grant c c' h a' shp)
  | share {c c' shp : Nat} {h : Handle} : Same (.share c c' h shp) (.share c c' h shp)
  | lend {c c' shp : Nat} {h : Handle} {a : Option Nat} : Same (.grant c c' h a shp) (.share c c' h shp)
  | send {c ch : Nat} {m : Message} {r r' : Bool} {a a' : Option Nat} : Same (.send c m ch r a) (.send c m ch r' a')
  | lockWait (c l : Nat) : Same (.lockWait c l) (.lockWait c l)
  | lockAcquire (c l r : Nat) : Same (.lockAcquire c l r) (.lockAcquire c l r)
  | lockRelease (c l : Nat) : Same (.lockRelease c l) (.lockRelease c l)
  | spawn (c c' d : Nat) : Same (.spawn c c' d) (.spawn c c' d)
  | spawnFail (c c' d : Nat) : Same (.spawnFail c c' d) (.spawnFail c c' d)
  | join (c c' : Nat) : Same (.join c c') (.join c c')
  | endCtx (c shp : Nat) : Same (.endCtx c shp) (.endCtx c shp)
  | ask (c q : Nat) : Same (.ask c q) (.ask c q)
  | recv (c : Nat) (m : Message) : Same (.recv c m) (.recv c m)
  | clause (c : Nat) (b : Bool) : Same (.clause c b) (.clause c b)
  | mark (c p : Nat) : Same (.mark c p) (.mark c p)
  | require (c p : Nat) : Same (.require c p) (.require c p)

theorem Same.ctx {e e' : Ev} (h : Same e e') : e.ctx = e'.ctx := by
  cases h with
  | access h => exact h
  | _ => rfl

theorem Same.ofHw {e e' : Ev} (h : Same e e') : e'.ofHw = false := by cases h <;> rfl

/-- The step beside an event reads as the event. -/
theorem Does.same {st : Step} {e : Ev} {s : State} (h : Does st e) (hf : StepFits s st e) (evs : List Ev) :
    Same e (readStep s evs st) := by
  cases h with
  | access h1 h2 h3 h4 h5 h6 h7 => exact .access (h2.trans h1.symm) h3 h4 h5 h6 h7
  | alloc =>
    obtain ⟨rfl, rfl⟩ := hf
    exact .alloc
  | _ => constructor

/-- The kinds of events the reading of a run beside an execution has. -/
def Ev.tame : Ev → Bool
  | .access .. | .lockWait .. | .lockAcquire .. | .lockRelease .. | .spawn .. | .spawnFail .. | .join .. | .endCtx ..
  | .tick .. | .touch .. | .alloc .. | .allocFail .. | .free .. | .grant .. | .share .. | .send .. | .ask ..
  | .recv .. | .clause .. | .mark .. | .require .. | .crash => true
  | _ => false

/-- The event is the tick or the touch of an instruction. -/
def Ev.Paces : Ev → Prop
  | .tick .. | .touch .. => True
  | _ => False

variable {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {x : Execution} {k₀ n : Nat} {R : Root}
  {u : CSys} {run : Run} {ix : List Nat} {L : List Ev}

/-- The run to the root and the run beside the execution, read as events. -/
abbrev mirror (dom : Ctx → Domain) (R : Root) (run : Run) : Execution := readX dom none (fun _ => 0) (R.run ++ run)

theorem Footing.read (H : Footing code decl hw dom x k₀ n R u run ix L) {j : Nat} {st : Step}
    (hj : run[j]? = some st) : ∃ evs, (mirror dom R run).event (R.run.length + j) =
      some (readStep (Before R.sys.ref run j) evs st) := by
  have h : (R.run ++ run)[R.run.length + j]? = some st := by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact hj
  have h1 : (State.empty dom none).after ((R.run ++ run).take (R.run.length + j)) = Before R.sys.ref run j := by
    rw [List.take_length_add_append, Before, H.root.ref, State.after, State.after, List.foldl_append]
  have h2 : (mirror dom R run).event (R.run.length + j) = _ := ev_of_run h
  rw [h1] at h2
  exact ⟨_, h2⟩

/-- A step of the run and its event. -/
theorem Footing.twin (H : Footing code decl hw dom x k₀ n R u run ix L) {j a : Nat} (hj : ix[j]? = some a) :
    ∃ e e', x.event a = some e ∧ (mirror dom R run).event (R.run.length + j) = some e' ∧ e.ctx = e'.ctx ∧
      e.ofHw = false ∧ e'.ofHw = false ∧ (Same e e' ∨ e'.Paces) := by
  have h : j < run.length := by rw [← H.track.length]; exact (List.getElem?_eq_some_iff.mp hj).1
  have h1 := List.getElem?_eq_getElem h
  obtain ⟨e, h2, h3, -, h5, h6⟩ := H.track.step j _ a h1 hj
  obtain ⟨evs, h7⟩ := H.read h1
  refine ⟨e, _, h2, h7, ?_⟩
  rcases h6 with h6 | h6
  · have h8 := h6.same (H.fits j _ a e h1 hj h2 h6).1 evs
    exact ⟨h8.ctx, h5, h8.ofHw, .inl h8⟩
  · revert h3 h6
    generalize run[j] = st
    intro h3 h6
    cases st <;> first | exact h6.elim | exact ⟨h3.symm, h5, rfl, .inr trivial⟩

/-- An event of the reading after the root belongs to an event of the execution. -/
theorem Footing.origin (H : Footing code decl hw dom x k₀ n R u run ix L) {p : Nat} {e' : Ev}
    (hp : R.run.length ≤ p) (he : (mirror dom R run).event p = some e') : ∃ j a, p = R.run.length + j ∧
      ix[j]? = some a := by
  have h : p < (readRun (State.empty dom none) [] (R.run ++ run)).length := (List.getElem?_eq_some_iff.mp he).1
  rw [readRun_length, List.length_append] at h
  have h1 : p - R.run.length < ix.length := by
    rw [H.track.length]
    have : p < 0 + (R.run.length + run.length) := h
    omega
  exact ⟨_, _, (Nat.add_sub_cancel' hp).symm, List.getElem?_eq_getElem h1⟩

/-- The event of the execution an event of the reading belongs to. -/
theorem Footing.back (H : Footing code decl hw dom x k₀ n R u run ix L) {j a : Nat} {e' : Ev} (hj : ix[j]? = some a)
    (he : (mirror dom R run).event (R.run.length + j) = some e') (hp : ¬ e'.Paces) :
    ∃ e, x.event a = some e ∧ Same e e' := by
  obtain ⟨e, e₁, h1, h2, -, -, -, h3⟩ := H.twin hj
  cases h2.symm.trans he
  exact ⟨e, h1, h3.resolve_right hp⟩

/-- The event of the reading that belongs to an event of the execution since its last start. -/
theorem Footing.mirrored (H : Footing code decl hw dom x k₀ n R u run ix L) {a : Nat} {e : Ev} (h1 : k₀ ≤ a)
    (h2 : a < n) (he : x.event a = some e) (hi : e.idle = false) :
    ∃ j e', ix[j]? = some a ∧ (mirror dom R run).event (R.run.length + j) = some e' ∧ Same e e' := by
  obtain ⟨j, st, h3, h4, h5⟩ := H.track.event a e h1 h2 he hi
  obtain ⟨evs, h6⟩ := H.read h3
  exact ⟨j, _, h4, h6, h5.same (H.fits j st a e h3 h4 he h5).1 evs⟩

/-- Every event of the reading is one of the program's or a crash. -/
theorem Rooted.tame (hR : Rooted code decl hw dom R) (hT : ∀ (j : Nat) (st : Step), run[j]? = some st →
    st.tracked = true) {p : Nat} {e' : Ev} (he : (mirror dom R run).event p = some e') : e'.tame = true := by
  have h : p < (R.run ++ run).length := by
    have h := (List.getElem?_eq_some_iff.mp he).1
    rw [readRun_length] at h
    have h : p < 0 + (R.run ++ run).length := h
    omega
  have h1 := List.getElem?_eq_getElem h
  cases (ev_of_run h1).symm.trans he
  have h2 : (R.run ++ run)[p].tracked = true ∨ (R.run ++ run)[p] = .crash := by
    rcases List.mem_append.mp (List.getElem_mem h) with hm | hm
    · exact hR.plain _ hm
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
      exact .inl (hT j _ hj)
  revert h2
  generalize (R.run ++ run)[p] = st
  rintro (h2 | rfl)
  · cases st <;> first | rfl | cases h2
  · rfl

/-- What stands before the root in the reading is cut off by a crash. -/
theorem Rooted.cut (hR : Rooted code decl hw dom R) {p : Nat} (hp : p < R.run.length) :
    ∃ q, p ≤ q ∧ q < R.run.length ∧ (mirror dom R run).event q = some .crash := by
  rcases hR.last with h | ⟨r, h⟩
  · rw [h] at hp; cases hp
  · have h1 : (R.run ++ run)[r.length]? = some .crash := by
      rw [h, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    rw [h, List.length_append] at hp ⊢
    exact ⟨r.length, Nat.le_of_lt_succ hp, Nat.lt_succ_self _, ev_of_run h1⟩

/-- No crash in the reading since the root. -/
theorem Footing.lasts (H : Footing code decl hw dom x k₀ n R u run ix L) {p : Nat} (hp : R.run.length ≤ p) :
    ¬ ((mirror dom R run).event p = some .crash ∨ (mirror dom R run).event p = some .crashWarm) := by
  rintro (h | h) <;>
  · obtain ⟨j, a, rfl, hj⟩ := H.origin hp h
    obtain ⟨_, _, -, h1, -, -, h2, -⟩ := H.twin hj
    cases h1.symm.trans h
    cases h2

end Gabbro.Core.Axiomatic
