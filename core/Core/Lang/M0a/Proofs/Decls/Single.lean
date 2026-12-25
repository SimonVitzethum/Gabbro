module

public import Core.Lang.M0a.Proofs.Decls.Program

/-
  An accepted program is its entry: it has no static variable and starts no context (`Prog.staged`). Each fact here
  falls away with the stage that builds more.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {p : Prog}

/-- Lines that take no lock name none. -/
theorem KCode.latched_none {k : KCode} (h : k.All fun a => (KLine.atom a).latch = none) : k.latched = [] :=
  List.filterMap_eq_nil_iff.mpr fun l hl => by
    cases l with
    | atom a => exact h.lines hl
    | _ => rfl

theorem KCode.latchEnd_none {k : KCode} (h : k.All fun a => (KLine.atom a).latch = none) : k.latchEnd = 0 := by
  rw [KCode.latchEnd, KCode.latched_none h]
  rfl

/-- No plain line starts a context. -/
theorem KCode.starts_none {k : KCode} (h : k.All Atom.Plain) : k.starts = [] :=
  List.filterMap_eq_nil_iff.mpr fun l hl => by
    cases l with
    | atom a =>
      cases a with
      | more x on => exact (h.lines hl).elim
      | _ => rfl
    | _ => rfl

/-- Plain lines are those of a program of one context. -/
theorem KCode.alone_of {k : KCode} (h : k.All Atom.Plain) : k.alone = true :=
  List.all_eq_true.mpr fun l hl => by
    cases l with
    | atom a =>
      cases a with
      | more x on => exact (h.lines hl).elim
      | _ => rfl
    | _ => rfl

/-- A program of one context starts none. -/
theorem KCode.alone_starts {k : KCode} (h : k.alone = true) : k.starts = [] :=
  List.filterMap_eq_nil_iff.mpr fun l hl => by
    have h := List.all_eq_true.mp h l hl
    cases l with
    | atom a =>
      cases a with
      | more x on => exact absurd h nofun
      | _ => rfl
    | _ => rfl

theorem Body.plain_starts : ∀ b : Body, b.plain = true → b.started = []
  | .done, _ | .ret, _ => rfl
  | .letNum _ _ _ _ k, h | .letLoad _ _ _ _ k, h | .store _ _ _ k, h | .free _ k, h | .setNum _ _ k, h
  | .setLoad _ _ _ k, h | .assert _ k, h | .send _ _ k, h | .ask _ _ _ k, h => k.plain_starts h
  | .alloc _ _ _ b k, h | .poll _ _ _ _ b k, h | .ite _ b k, h | .loop _ _ _ b k, h => by
    have h := Bool.and_eq_true_iff.mp h
    rw [Body.started, b.plain_starts h.1, k.plain_starts h.2, List.append_nil]
  | .alt _ t e k, h => by
    have h := Bool.and_eq_true_iff.mp h
    have h1 := Bool.and_eq_true_iff.mp h.1
    rw [Body.started, t.plain_starts h1.1, e.plain_starts h1.2, k.plain_starts h.2, List.append_nil, List.append_nil]
  | .more .., h => by cases h

/-- No program has a static variable while their form is off. -/
theorem Prog.no_statics (p : Prog) : p.statics = [] := by
  rw [Prog.statics]
  refine List.filterMap_eq_nil_iff.mpr fun i _ => ?_
  obtain ⟨k, on, xs, ns, b⟩ := i
  cases k <;> first | rfl | cases on

theorem Prog.main_eq (h : p.locks = []) : p.main = p.body := by rw [p.main_none h, p.no_statics]; rfl

theorem Prog.opening_eq (p : Prog) : p.opening = [] := by rw [Prog.opening, p.no_statics]; rfl

theorem Prog.code_eq (h : p.locks = []) : p.code = p.linesOf p.number p.main := by
  rw [Prog.code, p.no_statics, p.places_none h]
  rfl

theorem Prog.code_split (h : p.locks = []) : p.code = p.lowBody.1.app (.atom .stop .done) := p.code_eq h

theorem Prog.lowBody_eq (h : p.locks = []) : p.lowBody = p.body.low p.number [] 0 := by
  rw [Prog.lowBody, p.main_eq h, p.base_none h]

theorem Prog.lowBody_main (h : p.locks = []) : p.lowBody = p.main.low p.number [] 0 := by
  rw [Prog.lowBody, p.base_none h]

/-- A program without a lock runs as its body does. -/
theorem Prog.runs_iff {num : Numbers} {tr : List Exchange} {o : Outcome} (hn : p.locks = []) :
    p.Runs num tr o ↔ Run num [] p.body tr o := by
  rw [Prog.runs_none hn, p.opening_eq, p.main_eq hn]
  refine ⟨fun h => ?_, fun h => .inr ⟨tr, rfl, h⟩⟩
  rcases h with ⟨rfl, h⟩ | ⟨_, rfl, h⟩
  · rw [List.prefix_nil.mp h]
    exact .cut _ _
  · exact h

namespace Prog.Accepted

variable (hp : p.Accepted)

include hp

theorem no_items : p.items = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp hp.staged).1

theorem no_locks : p.locks = [] := by rw [Prog.locks, hp.no_items]; rfl

theorem plain : p.body.plain = true := (Bool.and_eq_true_iff.mp hp.staged).2

theorem no_starts : p.body.started = [] := p.body.plain_starts hp.plain

theorem no_crew : p.crew = [] := by rw [Prog.crew, hp.no_starts]; rfl

/-- The code has no line of a thin form. -/
theorem code_plain : p.code.All Atom.Plain := by
  rw [p.code_split hp.no_locks, p.lowBody_eq hp.no_locks]
  exact KCode.All.app (m := .atom .stop .done) ⟨trivial, trivial⟩
    (low_plain _ _ _ _ hp.plain (p.number_bare hp.no_locks))

theorem code_latchEnd : p.code.latchEnd = 0 := KCode.latchEnd_none (hp.code_plain.mono fun a h => by
  cases a with
  | more => exact h.elim
  | _ => rfl)

theorem code_starts : p.code.starts = [] := KCode.starts_none hp.code_plain

theorem whole_one : p.whole = p.code := by rw [Prog.whole, hp.no_crew]; exact KCode.app_done _

theorem text_eq : p.text = coreText p.headLines p.code := by rw [Prog.text, hp.whole_one]

theorem contexts_eq : p.contexts = [0] := by rw [Prog.contexts, hp.no_crew]; rfl

theorem decls_memory : p.decls.memory = p.memory := by
  show p.memory - p.crewRoom = p.memory
  rw [Prog.crewRoom, hp.no_crew]
  exact Nat.sub_zero _

theorem limit_eq : p.limit = p.decls.memory + p.frame := by
  rw [hp.decls_memory, Prog.limit, hp.no_crew, p.latches_none hp.no_locks]
  rfl

theorem noEntry : entriesOfText p.text = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun ⟨c, l⟩ h => ?_
  obtain ⟨_, _, hb, _⟩ := p.entry_line h
  rw [hp.no_crew] at hb
  cases hb

theorem entry (c : Ctx) : (elaborateText p.text).entry c = p.headLines.length := p.entry_other (by
  rw [hp.contexts_eq, List.mem_singleton]
  exact Decidable.em _)

theorem instrForm {pc : Nat} {i : Instr} (h : (elaborateText p.text).instr pc = some i) : InstrForm i := by
  rw [Prog.text, instr_core headLines_ne] at h
  split at h
  · cases h
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    exact instrForm_code _ _ _ (hp.whole_one ▸ hp.code_plain) _ _ x (List.mem_of_getElem? hx)

end Prog.Accepted

end Gabbro.Core.Lang.M0a
