module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.ProfilLaenge
public import Core.Ast.Program.Control

set_option maxHeartbeats 400000

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- No instruction of the code is a backward edge. -/
def KeineRueckkante (code : List Befehl) : Prop :=
  ∀ (i : Nat) (b : Befehl), code[i]? = some b → Befehl.rueckweite b = 0

theorem Ausdruckscode.keineRueckkante {code : List Befehl} (h : Ausdruckscode code) :
    KeineRueckkante code := by
  unfold KeineRueckkante
  intro i b lookup
  exact (h i b lookup).1

theorem KeineRueckkante.nil : KeineRueckkante [] := by
  unfold KeineRueckkante
  intro i b lookup
  simp only [List.getElem?_nil] at lookup
  cases lookup

theorem KeineRueckkante.snoc {code : List Befehl} {b : Befehl}
    (front : KeineRueckkante code) (last : Befehl.rueckweite b = 0) :
    KeineRueckkante (code ++ [b]) := by
  unfold KeineRueckkante
  intro i instr lookup
  by_cases inside : i < code.length
  · exact front i instr ((List.getElem?_append_left inside).symm.trans lookup)
  · have atEnd : i = code.length := by
      have within := (List.getElem?_eq_some_iff.mp lookup).1
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at within
      omega
    subst i
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero] at lookup
    cases lookup
    exact last

theorem KeineRueckkante.append {a b : List Befehl}
    (left : KeineRueckkante a) (right : KeineRueckkante b) :
    KeineRueckkante (a ++ b) := by
  unfold KeineRueckkante
  intro i instr lookup
  by_cases inside : i < a.length
  · exact left i instr ((List.getElem?_append_left inside).symm.trans lookup)
  · exact right (i - a.length) instr ((List.getElem?_append_right (Nat.le_of_not_gt inside)).symm.trans lookup)

theorem KeineRueckkante.single {b : Befehl} (last : Befehl.rueckweite b = 0) : KeineRueckkante [b] :=
  KeineRueckkante.nil.snoc last

end Gabbro.Core.Beobachtung
