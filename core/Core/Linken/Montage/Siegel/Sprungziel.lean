module

public import Core.Linken.Montage.Band
public import Core.Linken.Abgeschottet
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.NachfolgerPcSchnitt

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog
open Gabbro.Core.Ast.InternalState

/-- Every executable static target of a sealed instruction stays inside its own module. -/
theorem sprungZielInnen_ziele (pos len : Nat) (b : Befehl) (hpos : pos < len)
    (hcall : IstRufOderRueckkehr b = false) (h : sprungZielInnen pos len b = true) :
    ∀ t ∈ schnittSprungZiele b pos, t < len := by
  intro t ht
  cases b <;> simp only [IstRufOderRueckkehr, Bool.false_eq_true, Bool.true_eq_false] at hcall
  case waehleVariante source name labels cases branches =>
    simp only [sprungZielInnen, List.all_eq_true] at h
    simp only [schnittSprungZiele, List.mem_map] at ht
    rcases ht with ⟨⟨offset, bind⟩, hmem, rfl⟩
    exact of_decide_eq_true (h (offset, bind) hmem)
  all_goals
    simp only [sprungZielInnen, schnittSprungZiele, List.mem_singleton, List.mem_map,
      List.not_mem_nil, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      reduceCtorEq] at h ht ⊢ <;>
    omega

/-- A sealed instruction's back edges keep their source far enough from the module start. -/
theorem sprungZielInnen_rueck (pos len : Nat) (b : Befehl)
    (h : sprungZielInnen pos len b = true) :
    schnittRueckDistanz b pos := by
  cases b <;>
    simp only [sprungZielInnen, schnittRueckDistanz, decide_eq_true_eq, Bool.and_eq_true,
      List.all_eq_true, reduceCtorEq] at h ⊢ <;>
    omega

/-- A sealed module's last slot is either the final module's or an instruction that does not fall
    through. This is the fall-through half of the control-flow seal. -/
theorem istAbschluss_am_ende (m : Modul) (letzter : Bool)
    (hseal : modulAbgeschottet m letzter = true) (pos : Nat) (b : Befehl)
    (hlen : pos + 1 = m.fragment.code.length)
    (hslot : m.fragment.code[pos]? = some b) :
    letzter = true ∨ istAbschluss b = true := by
  unfold modulAbgeschottet at hseal
  rw [Bool.and_eq_true] at hseal
  by_cases hl : letzter = true
  · exact Or.inl hl
  · right
    have hlet : letzter = false := by cases letzter <;> simp_all
    simp only [hlet, Bool.false_or] at hseal
    have hidx : m.fragment.code.length - 1 = pos := by omega
    have hget : m.fragment.code.getLast? = some b := by
      rw [List.getLast?_eq_getElem?, hidx]
      exact hslot
    rw [hget] at hseal
    exact hseal.2

/-- A closed non-bridge instruction at a module's last slot cannot fall through to the next
    module: its successor is either unchanged, a back edge, or a sealed forward target. -/
theorem auswerten_nicht_fallthrough_am_ende (b : Befehl) (r : Rahmen) (live : Nat → Bool)
    (pos len : Nat) (hlen : pos + 1 = len)
    (hcall : IstRufOderRueckkehr b = false)
    (hziel : sprungZielInnen pos len b = true) (hclosed : istAbschluss b = true) :
    (b.auswerten r live).pc ≠ r.pc + 1 := by
  cases b <;> simp only [IstRufOderRueckkehr, istAbschluss, Bool.false_eq_true,
    Bool.true_eq_false] at hcall hclosed
  case ende => simp only [Befehl.auswerten]; omega
  case springe distance =>
    simp only [Befehl.auswerten, sprungZielInnen, decide_eq_true_eq] at hziel ⊢
    omega
  case zurueckSprung distance =>
    simp only [Befehl.auswerten]
    omega
  all_goals cases hclosed

/-- An instruction that advances the program counter cannot have halted: halting leaves the
    counter where it was. This is the stop premise `nachfolgerPcSchnitt` asks for. -/
theorem auswerten_stopp_bei_move (b : Befehl) (r : Rahmen) (live : Nat → Bool)
    (hcall : IstRufOderRueckkehr b = false) (hstop : r.stopp = none)
    (hmove : (b.auswerten r live).pc ≠ r.pc) :
    (b.auswerten r live).stopp = none := by
  cases b <;> simp only [IstRufOderRueckkehr, Bool.false_eq_true, Bool.true_eq_false] at hcall
  all_goals
    simp only [Befehl.auswerten, Rahmen.schreibe, Rahmen.weiter, Rahmen.halt,
      Rahmen.installSchema, Rahmen.bindeRegion, Rahmen.pass, Rahmen.setzeMass,
      Rahmen.rueckkehr, Rahmen.ruf, Rahmen.halt, Rahmen.schreibe,
      Zugriffsform.uebertrag, Fadenform.uebertrag,
      Rahmen.bindeGelesen, Id.run, pure, bind_pure_comp, reduceCtorEq] at hmove ⊢
  all_goals
    repeat' split at hmove
  all_goals
    repeat' split at ⊢
  all_goals
    first
    | exact hstop
    | contradiction
    | omega

end Gabbro.Core.Linken
