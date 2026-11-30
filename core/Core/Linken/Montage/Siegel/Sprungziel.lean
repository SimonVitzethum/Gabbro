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
