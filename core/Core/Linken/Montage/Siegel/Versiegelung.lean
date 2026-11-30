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
    · simpa using (List.all_eq_true.mp h) 0 (by
        rw [List.mem_range]
        simpa only [List.length_cons] using Nat.zero_lt_succ rest.length)
    · apply ih
      rw [List.all_eq_true]
      intro i hi
      have hi' : i + 1 < (m :: rest).length := by
        simpa only [List.length_cons, Nat.succ_eq_add_one] using
          Nat.succ_lt_succ (List.mem_range.mp hi)
      have hm := (List.all_eq_true.mp h) (i + 1) (List.mem_range.mpr hi')
      have hb : (i + 1 == (m :: rest).length - 1) = (i == rest.length - 1) := by
        cases rest with
        | nil => cases hi
        | cons r rs =>
          simp only [List.length_cons]
          rw [Nat.add_sub_cancel]
          by_cases hlt : i + 1 = rs.length + 1
          · have hieq : i = rs.length := by omega
            rw [hlt, hieq]
            rfl
          · have hine : i ≠ rs.length := by omega
            have h1 : (i + 1 == rs.length + 1) = false := by
              rw [Bool.eq_false_iff]
              intro ht
              exact hlt (beq_iff_eq.mp ht)
            have h2 : (i == rs.length) = false := by
              rw [Bool.eq_false_iff]
              intro ht
              exact hine (beq_iff_eq.mp ht)
            rw [h1, h2]
      simpa only [List.getElem?_cons_succ, hb] using hm

/-- A successful link seals every module of the plan. -/
theorem versiegelt_aus_link {plan : Bauplan} {frag : Fragment} (h : linke plan = some frag) :
    versiegelt plan.module := by
  obtain ⟨hok, _⟩ := linke_eq_some h
  simp only [bauplanOk] at hok
  rw [Bool.and_eq_true] at hok
  have hsealplan := hok.2
  unfold kontrollflussAbgeschottet at hsealplan
  cases hmods : plan.module with
  | nil => trivial
  | cons m rest =>
    rw [hmods] at hsealplan
    change ((List.range (m :: rest).length).all (fun i =>
      match (m :: rest)[i]? with
      | some m' => modulAbgeschottet m' (i == (m :: rest).length - 1)
      | none => true) = true) at hsealplan
    exact seal_zu_versiegelt (m :: rest) hsealplan

/-- A head of a folded layout lies in a band whose module keeps all static targets of the head
    inside its own code. The generated transfer at a band's last slot is excluded. -/
theorem kopf_foldl_versiegelt (ms : List Modul) (acc : Fragment) (s : Zustand) (c : Kontext)
    (b : Befehl) (hvers : versiegelt ms)
    (hleacc : acc.code.length ≤ (s.lokal c).pc)
    (hnotbridge : b ≠ .springe 1)
    (head : kopf ((bindefragmente ms).foldl Fragment.anhaengen acc).code s c = some b) :
    ∃ o m letzter, (o, m) ∈ modulBaender ms acc.code.length ∧
      o ≤ (s.lokal c).pc ∧ (s.lokal c).pc < o + m.fragment.code.length ∧
      sprungZielInnen ((s.lokal c).pc - o) m.fragment.code.length b = true ∧
      modulAbgeschottet m letzter = true ∧
      (letzter = true → o + m.fragment.code.length = acc.code.length + sumBreiten ms) := by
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
      · refine ⟨acc.code.length, m, 0 == (m :: rest).length - 1, ?_, hleacc, ?_, ?_, hsealm, ?_⟩
        · simp only [modulBaender, List.mem_cons]
          exact Or.inl trivial
        · simpa only [hlenbound] using hlt
        · simpa only [hpos] using hzi
        · intro hl
          cases rest with
          | nil =>
            simp only [sumBreiten, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
              List.length_cons, Nat.add_zero]
          | cons r rs =>
            simp only [List.length_cons, Nat.add_sub_cancel] at hl
            cases hl
      · rcases hbr with ⟨rfl, _, _⟩
        exact (hnotbridge rfl).elim
    · have hge : (acc.anhaengen bound).code.length ≤ (s.lokal c).pc := Nat.le_of_not_gt hlt
      rcases ih (acc.anhaengen bound) hvers.2 hge head with
        ⟨o, m', letzter, hmem, hle', hlt', hzi, hsealm, hend⟩
      refine ⟨o, m', letzter, ?_, hle', hlt', hzi, hsealm, ?_⟩
      · simp only [modulBaender, List.mem_cons]
        exact Or.inr (by simpa only [hlenbound] using hmem)
      · intro hl
        rw [hend hl]
        simp only [sumBreiten, List.map_cons, List.sum_cons]
        omega

end Gabbro.Core.Linken
