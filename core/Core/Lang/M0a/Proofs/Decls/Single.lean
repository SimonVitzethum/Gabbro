module

public import Core.Lang.M0a.Proofs.Decls.Program

/-
  A program whose lines are all those of one context is its entry (`Prog.Lone`): it has no lock and starts no context.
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

namespace Prog.Lone

variable (hp : p.Lone)

include hp

/-- The place of a lock is made by lines of a thin form. -/
theorem no_locks : p.locks = [] := by
  cases h : p.locks with
  | nil => rfl
  | cons l ls =>
    have h1 := hp.alone
    rw [Prog.code, p.no_statics, Prog.places, Prog.latches, h] at h1
    exact absurd h1 nofun

theorem no_crew : p.crew = [] := by
  have h := hp.fixed.1.symm.trans (KCode.alone_starts hp.alone)
  cases hl : p.crew with
  | nil => rfl
  | cons b l => rw [hl, List.length_cons, List.range_succ_eq_map] at h; exact absurd h nofun

/-- The code has no line of a thin form. -/
theorem code_plain : p.code.All Atom.Plain := .of fun a ha => by
  have h := List.all_eq_true.mp hp.alone _ ha
  cases a with
  | more => cases h
  | _ => trivial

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

end Prog.Lone

end Gabbro.Core.Lang.M0a
