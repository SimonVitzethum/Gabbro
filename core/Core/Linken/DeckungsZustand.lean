module

public import Core.Linken.Abgeschottet

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- Relocating a counter map back by the concatenation offset: key `k` of the module is key
    `k + off` of the whole. Keys below the offset have no module key. This covers the loop
    counters (`zaehler`) and the loop bounds (`obergrenzen`), which are keyed by code position. -/
def karteZurueck {α : Type} (off : Nat) (m : Nat → Option α) : Nat → Option α :=
  fun k => m (k + off)

/-- A stored continuation relocated back: its resume position shifts, its stored counter maps
    relocate like the frame's. Temporaries, locals, function, measure and entry stay. -/
def fortsetzungZurueck (off : Nat) (k : Fortsetzung) : Fortsetzung :=
  { k with pc := k.pc - off, zaehler := karteZurueck off k.zaehler,
           obergrenzen := karteZurueck off k.obergrenzen }

/-- A function entry relocated back: its code address shifts by the offset. -/
def funktionZurueck (off : Nat) (f : Funktion) : Funktion :=
  { f with adresse := f.adresse - off }

/-- The acting frame relocated back by the concatenation offset: the position shifts, the counter
    maps relocate by key, the whole function table shifts by address, and every stored continuation
    relocates. Temporaries, locals, returns, stops, globals, the current function, the measure and
    the platform stay: guard operands are read from the temporaries, so they survive relocation.
    This is the frame-level content of entry relocation. -/
def frameZurueck (off : Nat) (r : Rahmen) : Rahmen :=
  { r with pc := r.pc - off, zaehler := karteZurueck off r.zaehler,
           obergrenzen := karteZurueck off r.obergrenzen,
           funktionen := r.funktionen.map (funktionZurueck off),
           fortsetzungen := r.fortsetzungen.map (fortsetzungZurueck off),
           ausgaben := r.ausgaben.map fun
             | .wert channel value => .wert channel value
             | .freigabe site label value => .freigabe (site - off) label value }

/-- A state seen by a module: the acting context's frame is relocated back by the concatenation
    offset. Guard operands are read from the temporaries, so they survive the relocation. -/
def zustandImModul (off : Nat) (c : Kontext) (s : Zustand) : Zustand :=
  { s with lokal := Function.update s.lokal c (frameZurueck off (s.lokal c)) }

/-- The relocated frame at the acting context. -/
theorem zustandImModul_frame (off : Nat) (c : Kontext) (s : Zustand) :
    (zustandImModul off c s).lokal c = frameZurueck off (s.lokal c) := by
  simp only [zustandImModul, Function.update_self]

/-- Relocation keeps the temporaries. -/
theorem frameZurueck_temp (off : Nat) (r : Rahmen) : (frameZurueck off r).temp = r.temp :=
  rfl

/-- Relocation keeps the locals. -/
theorem frameZurueck_lokale (off : Nat) (r : Rahmen) : (frameZurueck off r).lokale = r.lokale :=
  rfl

/-- Relocation keeps the return value. -/
theorem frameZurueck_rueckgabe (off : Nat) (r : Rahmen) :
    (frameZurueck off r).rueckgabe = r.rueckgabe :=
  rfl

/-- Relocation keeps the stop reason. -/
theorem frameZurueck_stopp (off : Nat) (r : Rahmen) : (frameZurueck off r).stopp = r.stopp :=
  rfl

/-- Relocation shifts the program counter. -/
theorem frameZurueck_pc (off : Nat) (r : Rahmen) : (frameZurueck off r).pc = r.pc - off :=
  rfl

/-- Relocation shifts a counter key. -/
theorem frameZurueck_zaehler (off : Nat) (r : Rahmen) (k : Nat) :
    (frameZurueck off r).zaehler k = r.zaehler (k + off) :=
  rfl

/-- Relocation shifts a bound key. -/
theorem frameZurueck_obergrenzen (off : Nat) (r : Rahmen) (k : Nat) :
    (frameZurueck off r).obergrenzen k = r.obergrenzen (k + off) :=
  rfl

/-- Moving the acting position back changes the position field of that frame. -/
theorem zustandImModul_lokal_pc (off : Nat) (c : Kontext) (s : Zustand) :
    ((zustandImModul off c s).lokal c).pc = (s.lokal c).pc - off := by
  simp only [zustandImModul_frame, frameZurueck_pc]

/-- Relocation keeps the acting frame's temporaries. -/
theorem zustandImModul_lokal_temp (off : Nat) (c : Kontext) (s : Zustand) :
    ((zustandImModul off c s).lokal c).temp = (s.lokal c).temp := by
  simp only [zustandImModul_frame, frameZurueck_temp]

/-- Relocation keeps the acting frame's return value. -/
theorem zustandImModul_lokal_rueckgabe (off : Nat) (c : Kontext) (s : Zustand) :
    ((zustandImModul off c s).lokal c).rueckgabe = (s.lokal c).rueckgabe := by
  simp only [zustandImModul_frame, frameZurueck_rueckgabe]

/-- Relocation keeps the acting frame's stop reason. -/
theorem zustandImModul_lokal_stopp (off : Nat) (c : Kontext) (s : Zustand) :
    ((zustandImModul off c s).lokal c).stopp = (s.lokal c).stopp := by
  simp only [zustandImModul_frame, frameZurueck_stopp]

/-- The guard use a unit records at a state, without a run: a context poised at an instruction
    whose guard reports the operation and operands. This is the state-level content of
    `kanonischeVerwendung`; keeping it separate makes the run-surgery premise explicit. -/
def zustandsBedarf (p : Fragment) (s : Zustand) (op : PartielleOperation)
    (args : Operanden op) : Prop :=
  ∃ c b, kopf p.code s c = some b ∧ b.guard (s.lokal c) = some ⟨op, args⟩

/-- The canonical guard use at a cut is the state-level guard use at that cut's state. -/
theorem bedarf_ist_zustandsBedarf (p : Fragment) (platform : Plattform)
    (ρ : I.Lauf (p.einheit platform)) (t : I.Schnitt _ ρ) (op : PartielleOperation)
    (args : Operanden op) :
    (kanonischeVerwendung (p.einheit platform)).bedarf ρ t op args ↔
      zustandsBedarf p (ρ.zeit.zustand t.val) op args := by
  rfl

/-- The head of a context depends on the code only at that context's current position. -/
theorem kopf_gleich_am_pc (code₁ code₂ : List Befehl) (s : Zustand) (c : Kontext)
    (h : code₁[(s.lokal c).pc]? = code₂[(s.lokal c).pc]?) : kopf code₁ s c = kopf code₂ s c := by
  simp only [kopf, h]

/-- A head in the first fragment is the head of the concatenation whenever the position is
    strictly inside the first fragment. -/
theorem kopf_anhaengen_vorne (a b : Fragment) (s : Zustand) (c : Kontext)
    (h : (s.lokal c).pc < a.code.length) :
    kopf (a.anhaengen b).code s c = kopf a.code s c := by
  apply kopf_gleich_am_pc
  change (a.code ++ b.code)[(s.lokal c).pc]? = a.code[(s.lokal c).pc]?
  exact List.getElem?_append_left h

/-- A head past the first fragment is a head of the second fragment at the relocated position.
    The projected state has the acting frame's position shifted back by the first fragment's
    length; status, temporaries and continuations are unchanged. -/
theorem kopf_anhaengen_hinten (a b : Fragment) (s : Zustand) (c : Kontext)
    (cmd : Befehl) (h : a.code.length ≤ (s.lokal c).pc)
    (head : kopf (a.anhaengen b).code s c = some cmd) :
    kopf b.code (zustandImModul a.code.length c s) c = some cmd := by
  have hstatus : (zustandImModul a.code.length c s).status c = s.status c := rfl
  have hrueck : ((zustandImModul a.code.length c s).lokal c).rueckgabe =
      (s.lokal c).rueckgabe := zustandImModul_lokal_rueckgabe _ _ _
  have hstopp : ((zustandImModul a.code.length c s).lokal c).stopp =
      (s.lokal c).stopp := zustandImModul_lokal_stopp _ _ _
  have hcode : b.code[((zustandImModul a.code.length c s).lokal c).pc]? =
      (a.anhaengen b).code[(s.lokal c).pc]? := by
    rw [zustandImModul_lokal_pc]
    change b.code[(s.lokal c).pc - a.code.length]? = (a.code ++ b.code)[(s.lokal c).pc]?
    rw [List.getElem?_append_right h]
  unfold kopf at head ⊢
  rw [hstatus, hrueck, hstopp, hcode]
  exact head

/-- Guards read the frame's temporaries, never its program counter. -/
theorem Befehl.guard_setzePc (b : Befehl) (r : Rahmen) (pc : Nat) :
    b.guard { r with pc := pc } = b.guard r := by
  cases b <;> simp only [Befehl.guard, Rahmen.zahl]

/-- Guards read only the temporaries, which relocation keeps. -/
theorem frameZurueck_guard (off : Nat) (r : Rahmen) (b : Befehl) :
    b.guard (frameZurueck off r) = b.guard r := by
  cases b <;> simp only [Befehl.guard, Rahmen.zahl, frameZurueck_temp]

/-- Shifting the acting frame back leaves the guard operands of every instruction unchanged. -/
theorem guard_zustandImModul (off : Nat) (c : Kontext) (s : Zustand)
    (b : Befehl) (op : PartielleOperation) (args : Operanden op)
    (g : b.guard (s.lokal c) = some ⟨op, args⟩) :
    b.guard ((zustandImModul off c s).lokal c) = some ⟨op, args⟩ := by
  rw [zustandImModul_frame, frameZurueck_guard]
  exact g

/-- A guard use of a concatenation belongs either to the first fragment at the same state, or to
    the second fragment at the state whose acting position is relocated back. This is the
    state-level coverage step: it produces a state of a module's unit, not yet a run reaching it. -/
theorem zustandsBedarf_anhaengen (a b : Fragment) (s : Zustand)
    (op : PartielleOperation) (args : Operanden op)
    (need : zustandsBedarf (a.anhaengen b) s op args) :
    zustandsBedarf a s op args ∨ ∃ s' : Zustand, zustandsBedarf b s' op args := by
  rcases need with ⟨c, cmd, head, g⟩
  by_cases h : (s.lokal c).pc < a.code.length
  · left
    refine ⟨c, cmd, ?_, g⟩
    rw [kopf_anhaengen_vorne a b s c h] at head
    exact head
  · right
    have hle : a.code.length ≤ (s.lokal c).pc := Nat.le_of_not_gt h
    refine ⟨zustandImModul a.code.length c s, c, cmd, ?_, ?_⟩
    · exact kopf_anhaengen_hinten a b s c cmd hle head
    · exact guard_zustandImModul a.code.length c s cmd op args g

/-- The synthesized boundary instruction has no guard, so every guarded head still belongs
    to the standalone fragment at the same position. -/
theorem zustandsBedarf_bindefragment (m : Modul) (rest : List Modul) (s : Zustand)
    (op : PartielleOperation) (args : Operanden op)
    (need : zustandsBedarf (m.bindefragment (hatFortsetzung rest)) s op args) :
    zustandsBedarf m.fragment s op args := by
  obtain ⟨c, b, head, guard⟩ := need
  have lookup : (m.bindefragment (hatFortsetzung rest)).code[(s.lokal c).pc]? = some b := by
    unfold kopf at head
    split at head <;> try contradiction
    split at head <;> try contradiction
    split at head <;> first | exact head | contradiction
  rcases bindefragment_befehl m rest (s.lokal c).pc b lookup with input | ⟨rfl, _, _⟩
  · rw [kopf_gleich_am_pc _ _ s c (lookup.trans input.symm)] at head
    exact ⟨c, b, head, guard⟩
  · cases guard

/-- At an empty code list no context has a head. -/
theorem kopf_nil (s : Zustand) (c : Kontext) : kopf [] s c = none := by
  unfold kopf
  cases hstatus : s.status c with
  | ruht => rfl
  | beendet _ => rfl
  | laeuft =>
    cases hr : (s.lokal c).rueckgabe with
    | none =>
      by_cases hs : (s.lokal c).stopp.isNone
      · simp only [hs, ↓reduceIte, List.getElem?_nil]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    | some _ => rfl

/-- The accumulator cannot carry a guard use: its code is empty. -/
theorem kopf_leer (s : Zustand) (c : Kontext) : kopf Fragment.leer.code s c = none := by
  change kopf [] s c = none
  exact kopf_nil s c

/-- Iterating the two-fragment split over a module list attributes a state-level guard use of the
    accumulated code either to the accumulator or to one of the modules, with a state local to
    that module. -/
theorem zustandsBedarf_foldl (ms : List Modul) (acc : Fragment) (s : Zustand)
    (op : PartielleOperation) (args : Operanden op)
    (need : zustandsBedarf ((bindefragmente ms).foldl Fragment.anhaengen acc) s op args) :
    zustandsBedarf acc s op args ∨
      ∃ m ∈ ms, ∃ s' : Zustand, zustandsBedarf m.fragment s' op args := by
  induction ms generalizing acc s with
  | nil => exact Or.inl need
  | cons m rest ih =>
    let bound := m.bindefragment (hatFortsetzung rest)
    change zustandsBedarf ((bindefragmente rest).foldl Fragment.anhaengen (acc.anhaengen bound))
      s op args at need
    rcases ih (acc.anhaengen bound) s need with hacc | hrest
    · rcases zustandsBedarf_anhaengen acc bound s op args hacc with hacc' | hm
      · exact Or.inl hacc'
      · rcases hm with ⟨s', needm⟩
        exact Or.inr ⟨m, List.mem_cons_self, s', zustandsBedarf_bindefragment m rest s' op args needm⟩
    · rcases hrest with ⟨m', hm', s', needm'⟩
      exact Or.inr ⟨m', List.mem_cons_of_mem _ hm', s', needm'⟩

/-- Every state-level guard use of a linked fragment is a state-level guard use of one of its
    modules. This is the whole state-level coverage: the only step left to run-level coverage is
    the construction of a maximal run of that module reaching the resulting state. -/
theorem zustandsBedarf_hat_modul (plan : Bauplan) (s : Zustand)
    (op : PartielleOperation) (args : Operanden op)
    (need : zustandsBedarf (verknuepfteFragmente plan) s op args) :
    ∃ m ∈ plan.module, ∃ s' : Zustand, zustandsBedarf m.fragment s' op args := by
  have h := zustandsBedarf_foldl plan.module Fragment.leer s op args need
  rcases h with hacc | hmods
  · rcases hacc with ⟨c, b, head, _⟩
    rw [kopf_leer s c] at head
    cases head
  · exact hmods

end Gabbro.Core.Linken
