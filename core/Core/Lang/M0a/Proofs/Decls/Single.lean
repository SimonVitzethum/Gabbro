module

public import Core.Lang.M0a.Proofs.Decls.Program

/-
  While the stage has none of the thin forms of the header, a program is its entry: it has no static variable and starts
  no context. Each fact here falls away with the form it speaks of.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {p : Prog}

theorem Prog.no_items (p : Prog) : p.items = [] := noItems p.items

theorem Prog.no_statics (p : Prog) : p.statics = [] := by rw [Prog.statics, p.no_items]; rfl

theorem Prog.no_starts (p : Prog) : p.body.started = [] := Decidable.byContradiction fun h =>
  Thin.contexts.off (Body.started_on p.body h)

theorem Prog.no_crew (p : Prog) : p.crew = [] := by rw [Prog.crew, p.no_starts]; rfl

theorem Prog.main_eq (p : Prog) : p.main = p.body := by rw [Prog.main, p.no_statics]; rfl

theorem Prog.opening_eq (p : Prog) : p.opening = [] := by rw [Prog.opening, p.no_statics]; rfl

theorem Prog.code_eq (p : Prog) : p.code = p.linesOf p.main := by rw [Prog.code, p.no_statics]; rfl

theorem Prog.code_split (p : Prog) : p.code = p.lowBody.1.app (.atom .stop .done) := p.code_eq

theorem Prog.lowBody_eq (p : Prog) : p.lowBody = p.body.low p.number [] 0 := by rw [Prog.lowBody, p.main_eq]

theorem Prog.whole_one (p : Prog) : p.whole = p.code := by rw [Prog.whole, p.no_crew]; exact KCode.app_done _

theorem Prog.text_eq (p : Prog) : p.text = coreText p.headLines p.code := by rw [Prog.text, p.whole_one]

theorem Prog.contexts_eq (p : Prog) : p.contexts = [0] := by rw [Prog.contexts, p.no_crew]; rfl

theorem Prog.decls_memory (p : Prog) : p.decls.memory = p.memory := by
  show p.memory - p.crewRoom = p.memory
  rw [Prog.crewRoom, p.no_crew]
  exact Nat.sub_zero _

theorem Prog.limit_eq (p : Prog) : p.limit = p.decls.memory + p.frameOf p.main := by
  rw [p.decls_memory, Prog.limit, p.no_crew]
  rfl

/-- A program runs as its body does. -/
theorem Prog.runs_iff {num : Name → Nat} {tr : List Exchange} {o : Outcome} : p.Runs num tr o ↔ Run num [] p.body tr o
    := by
  rw [Prog.Runs, p.opening_eq, p.main_eq]
  refine ⟨fun h => ?_, fun h => .inr ⟨tr, rfl, h⟩⟩
  rcases h with ⟨rfl, h⟩ | ⟨_, rfl, h⟩
  · rw [List.prefix_nil.mp h]
    exact .cut _ _
  · exact h

theorem Prog.noEntry (p : Prog) : entriesOfText p.text = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun ⟨c, l⟩ h => ?_
  obtain ⟨_, _, hb, _⟩ := p.entry_line h
  rw [p.no_crew] at hb
  cases hb

theorem Prog.entry_one (p : Prog) (c : Ctx) : (elaborateText p.text).entry c = p.headLines.length := p.entry_other (by
  rw [p.contexts_eq, List.mem_singleton]
  exact Decidable.em _)

theorem Prog.Ok.entry (_ : p.Ok) (c : Ctx) : (elaborateText p.text).entry c = p.headLines.length := p.entry_one c

theorem Prog.Ok.instrForm (_ : p.Ok) {pc : Nat} {i : Instr} (h : (elaborateText p.text).instr pc = some i)
    : InstrForm i := by
  rw [Prog.text, instr_core headLines_ne] at h
  split at h
  · cases h
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    exact instrForm_code _ _ _ _ _ x (List.mem_of_getElem? hx)

end Gabbro.Core.Lang.M0a
