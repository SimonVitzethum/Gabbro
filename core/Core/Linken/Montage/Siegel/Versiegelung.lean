module

public import Core.Linken.Montage.Siegel.Sprungziel

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog
open Gabbro.Core.Ast.InternalState

/-- The control-flow seal in recursive form: each module keeps its static targets inside its own
    code, and only the last module may fall through past the end. -/
def versiegelt : List Modul → Prop
  | [] => True
  | m :: rest => modulAbgeschottet m (0 == (m :: rest).length - 1) = true ∧ versiegelt rest

/-- The declarative link check's seal implies the recursive seal. -/
theorem seal_zu_versiegelt (ms : List Modul)
    (h : (List.range ms.length).all (fun i =>
      match ms[i]? with
      | some m => modulAbgeschottet m (i == ms.length - 1)
      | none => true) = true) :
    versiegelt ms := by
  induction ms with
  | nil => trivial
  | cons m rest ih =>
    constructor
    · simpa using (List.all_eq_true.mp h) 0 (by simp)
    · apply ih
      rw [List.all_eq_true]
      intro i hi
      have hi' : i + 1 < (m :: rest).length := by simp; omega
      have hm := (List.all_eq_true.mp h) (i + 1) (List.mem_range.mpr hi')
      have hb : (i + 1 == (m :: rest).length - 1) = (i == rest.length - 1) := by
        cases rest with
        | nil => exact (List.not_mem_nil i hi).elim
        | cons r rs =>
          simp only [List.length_cons, Nat.add_sub_cancel]
          by_cases hlt : i + 1 = (r :: rs).length
          · have hieq : i = (r :: rs).length - 1 := by omega
            simp [hlt, hieq]
          · have hine : i ≠ (r :: rs).length - 1 := by omega
            simp [hlt, hine]
      simpa only [List.getElem?_cons_succ, hb] using hm

/-- A successful link seals every module of the plan. -/
theorem versiegelt_aus_link {plan : Bauplan} {frag : Fragment} (h : linke plan = some frag) :
    versiegelt plan.module := by
  apply seal_zu_versiegelt
  exact seal_aus_link h

/-- A head of a folded layout lies in a band whose module keeps all static targets of the head
    inside its own code. The generated transfer at a band's last slot is excluded. -/
theorem kopf_foldl_versiegelt (ms : List Modul) (acc : Fragment) (s : Zustand) (c : Kontext)
    (b : Befehl) (hvers : versiegelt ms)
    (hleacc : acc.code.length ≤ (s.lokal c).pc)
    (hnotbridge : b ≠ .springe 1)
    (head : kopf ((bindefragmente ms).foldl Fragment.anhaengen acc).code s c = some b) :
    ∃ o m, (o, m) ∈ modulBaender ms acc.code.length ∧
      o ≤ (s.lokal c).pc ∧ (s.lokal c).pc < o + m.fragment.code.length ∧
      sprungZielInnen ((s.lokal c).pc - o) m.fragment.code.length b = true := by
  induction ms generalizing acc with
  | nil =>
    have hcode := kopf_code head
    change acc.code[(s.lokal c).pc]? = some b at hcode
    rw [List.getElem?_eq_none hleacc] at hcode
    cases hcode
  | cons m rest ih =>
    let bound := m.bindefragment (hatFortsetzung rest)
    have hlenbound : (acc.anhaengen bound).code.length =
        acc.code.length + m.fragment.code.length := by
      simp only [bound, fragment_anhaengen_code, List.length_append, bindefragment_laenge]
    change kopf ((bindefragmente rest).foldl Fragment.anhaengen (acc.anhaengen bound)).code s c = some b at head
    by_cases hlt : (s.lokal c).pc < (acc.anhaengen bound).code.length
    · have hbound := kopf_foldl_anhaengen_vorne (bindefragmente rest) (acc.anhaengen bound)
        s c b hlt head
      have head_bound := kopf_anhaengen_hinten acc bound s c b hleacc hbound
      have lookup : bound.code[((zustandImModul acc.code.length c s).lokal c).pc]? = some b :=
        kopf_code head_bound
      have hsealm : modulAbgeschottet m (0 == (m :: rest).length - 1) = true := hvers.1
      have hz := bindefragment_sprungziel m rest (0 == (m :: rest).length - 1) hsealm
        (((zustandImModul acc.code.length c s).lokal c).pc) b lookup
      have hpos : ((zustandImModul acc.code.length c s).lokal c).pc = (s.lokal c).pc - acc.code.length := by
        rw [zustandImModul_lokal_pc]
      rcases hz with hzi | hbr
      · refine ⟨acc.code.length, m, ?_, hleacc, ?_, ?_⟩
        · simp only [modulBaender, List.mem_cons]
          exact Or.inl trivial
        · simpa only [hlenbound] using hlt
        · simpa only [hpos] using hzi
      · rcases hbr with ⟨rfl, _, _⟩
        exact (hnotbridge rfl).elim
    · have hge : (acc.anhaengen bound).code.length ≤ (s.lokal c).pc := Nat.le_of_not_gt hlt
      rcases ih (acc.anhaengen bound) hge hvers.2 head with ⟨o, m', hmem, hle', hlt', hzi⟩
      refine ⟨o, m', ?_, hle', hlt', hzi⟩
      simp only [modulBaender, List.mem_cons]
      exact Or.inr (by simpa only [hlenbound] using hmem)

end Gabbro.Core.Linken
