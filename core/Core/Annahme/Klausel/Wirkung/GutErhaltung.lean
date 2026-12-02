module

public import Core.Annahme.Klausel.Wirkung.Aufruf
public import Core.Annahme.Klausel.Wirkung.Formen
public import Core.Annahme.Klausel.Wirkung.FormenBeweise
public import Core.Annahme.Klausel.Wirkung.Geradlinig
public import Core.Annahme.Klausel.Wirkung.Invarianten
public import Core.Annahme.Klausel.Wirkung.Pruefer
public import Core.Annahme.Klausel.Wirkung.Struktur

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Wirkung

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine

/-- Positions past a failed load stay empty. -/
theorem none_ab {code : List Befehl} {pos : Nat} (h : code[pos]? = none) {q : Nat}
    (hle : pos ≤ q) : code[q]? = none := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hcon
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp ha
  have hlt' : pos < code.length := Nat.lt_of_le_of_lt hle hlt
  have hsome : ∃ a, code[pos]? = some a :=
    ⟨_, List.getElem?_eq_some_iff.mpr ⟨hlt', rfl⟩⟩
  obtain ⟨a', ha'⟩ := hsome
  rw [h] at ha'
  cases ha'

/-- The walker records a definition at its position or the position sits in a
    recorded body range. Only definitions jump; anything else advances by one,
    and the suffix is exactly `starte` followed by `ende`. -/
theorem def_oder_koerper (code : List Befehl) (pos fuel : Nat)
    (tab : List (Identifier × Nat × Nat))
    (h : parseStruktur code pos fuel = some tab)
    (q : Nat) (hle : pos ≤ q)
    (hdef : ∃ name params result globale skip misstAbstieg ruft effects,
      code[q]? = some (.definiere name params result globale skip misstAbstieg ruft effects)) :
    (∃ name params result globale skip misstAbstieg ruft effects,
      code[q]? = some (.definiere name params result globale skip misstAbstieg ruft effects) ∧
      (name, q + 1, skip - 1) ∈ tab) ∨
    (∃ e ∈ tab, e.2.1 ≤ q ∧ q < e.2.1 + e.2.2) := by
  induction fuel generalizing pos tab q with
  | zero =>
      simp only [parseStruktur] at h
      split at h
      · next hnone =>
          cases h
          have hq : code[q]? = none := none_ab hnone hle
          obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, hcon⟩ := hdef
          rw [hq] at hcon
          cases hcon
      · next hsome =>
          cases h
  | succ fuel ih =>
      match hpos : code[pos]? with
      | none =>
          simp only [parseStruktur, hpos] at h
          cases h
          have hq : code[q]? = none := none_ab hpos hle
          obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, hcon⟩ := hdef
          rw [hq] at hcon
          cases hcon
      | some b =>
          simp only [parseStruktur, hpos] at h
          match hdd : defDaten b with
          | some (name, skip) =>
              simp only [hdd] at h
              obtain ⟨tab', htab', rfl⟩ := Option.map_eq_some_iff.mp h
              by_cases hqpos : q = pos
              · subst hqpos
                obtain ⟨name', params', result', globale', skip', mm', ruf', eff', hq⟩ := hdef
                have hbdef : b =
                    (.definiere name' params' result' globale' skip' mm' ruf' eff') :=
                  Option.some.inj (hpos.symm.trans hq)
                rw [hbdef] at hdd
                simp only [defDaten] at hdd
                have e1 : name' = name := congrArg Prod.fst (Option.some.inj hdd)
                have e2 : skip' = skip := congrArg Prod.snd (Option.some.inj hdd)
                subst e1
                subst e2
                exact Or.inl ⟨_, _, _, _, _, _, _, _, hq, List.mem_cons_self⟩
              · have hgt : pos < q := by omega
                by_cases hbody : q < pos + skip
                · refine Or.inr ⟨(name, pos + 1, skip - 1), List.mem_cons_self, ?_, ?_⟩
                  · show pos + 1 ≤ q
                    omega
                  · show q < pos + 1 + (skip - 1)
                    omega
                · push_neg at hbody
                  have hle' : pos + skip ≤ q := by omega
                  have hrec := ih _ _ htab' q hle' hdef
                  rcases hrec with hleft | hright
                  · obtain ⟨name, params, result, globale, sk, mm, ruf, eff, hq, hmem⟩ := hleft
                    exact Or.inl ⟨name, params, result, globale, sk, mm, ruf, eff, hq, List.mem_cons_of_mem _ hmem⟩
                  · obtain ⟨e, hmem, hlo, hhi⟩ := hright
                    exact Or.inr ⟨e, List.mem_cons_of_mem _ hmem, hlo, hhi⟩
          | none =>
              simp only [hdd] at h
              by_cases hst : istStarte b = true
              · simp only [hst, ite_true] at h
                obtain ⟨n, rfl⟩ := istStarte_ist hst
                match hpos1 : code[pos + 1]? with
                | none =>
                    simp only [hpos1] at h
                    cases h
                | some b1 =>
                    simp only [hpos1] at h
                    by_cases he1 : istEnde b1 = true
                    · simp only [he1, ite_true] at h
                      obtain rfl := istEnde_ist he1
                      split at h
                      · next hend =>
                          cases h
                          by_cases hq0 : q = pos
                          · subst q
                            obtain ⟨name, params, result, globale, skip, m, ru, ef, hq⟩ := hdef
                            have : code[pos]? =
                                some (.definiere name params result globale skip m ru ef) := hq
                            rw [hpos] at this
                            exact (nomatch (Option.some.inj this))
                          · by_cases hq1 : q = pos + 1
                            · subst q
                              obtain ⟨name, params, result, globale, skip, m, ru, ef, hq⟩ := hdef
                              have : code[pos + 1]? =
                                  some (.definiere name params result globale skip m ru ef) := hq
                              rw [hpos1] at this
                              exact (nomatch (Option.some.inj this))
                            · have hge : pos + 2 ≤ q := by omega
                              have hq : code[q]? = none := none_ab hend hge
                              obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, hcon⟩ := hdef
                              rw [hq] at hcon
                              cases hcon
                      · next =>
                          cases h
                    · simp only [he1, ite_false] at h
                      cases h
              · simp only [hst, ite_false] at h
                cases h

/-- A position inside bounds holds an instruction. -/
theorem pos_belegt {code : List Befehl} {pos : Nat} (hlt : pos < code.length) :
    ∃ b, code[pos]? = some b :=
  ⟨_, (List.getElem?_eq_some_getElem_iff hlt).mpr True.intro⟩

/-- The static checker facts used by every run invariant: parsed layout with
    the entry, straight bodies ending in return, one call level, unique names. -/
structure StrukturFakten (code : List Befehl) (tab : List (Identifier × Nat × Nat))
    (haupt : Identifier) : Prop where
  parse : parseStruktur code 0 (code.length + 1) = some tab
  start : starteZiel code = some haupt
  gerade : ∀ e ∈ tab, ((koerperVon code e.1).all geradlinig) = true
  rueck : ∀ e ∈ tab, ∃ last rest, (koerperVon code e.1).reverse = last :: rest ∧
    istRueckkehr last = true
  blaetter : ∀ e ∈ tab, e.1.val = haupt.val ∨ (rufStellen (koerperVon code e.1)) = []
  keinSelbst : haupt.val ∉ ((rufStellen (koerperVon code haupt)).map fun s => s.2.val)
  eindeutig : (tab.map fun e => e.1.val).Nodup

/-- Every head position is classified: a recorded definition, a body range of
    the table, the start instruction or the end instruction. -/
theorem kopf_fall (code : List Befehl) (pos fuel : Nat)
    (tab : List (Identifier × Nat × Nat))
    (h : parseStruktur code pos fuel = some tab)
    (q : Nat) (hle : pos ≤ q) (hlt : q < code.length) :
    (∃ name params result globale skip misstAbstieg ruft effects,
      code[q]? = some (.definiere name params result globale skip misstAbstieg ruft effects) ∧
      (name, q + 1, skip - 1) ∈ tab) ∨
    (∃ e ∈ tab, e.2.1 ≤ q ∧ q < e.2.1 + e.2.2) ∨
    (∃ name, code[q]? = some (.starte name)) ∨
    (code[q]? = some .ende) := by
  induction fuel generalizing pos tab q with
  | zero =>
      simp only [parseStruktur] at h
      split at h
      · next hnone =>
          cases h
          have hq : code[q]? = none := none_ab hnone hle
          obtain ⟨b, hb⟩ := pos_belegt hlt
          rw [hq] at hb
          cases hb
      · next hsome =>
          cases h
  | succ fuel ih =>
      match hpos : code[pos]? with
      | none =>
          simp only [parseStruktur, hpos] at h
          cases h
          have hq : code[q]? = none := none_ab hpos hle
          obtain ⟨b, hb⟩ := pos_belegt hlt
          rw [hq] at hb
          cases hb
      | some b =>
          simp only [parseStruktur, hpos] at h
          match hdd : defDaten b with
          | some (name, skip) =>
              simp only [hdd] at h
              obtain ⟨tabp, htabp, rfl⟩ := Option.map_eq_some_iff.mp h
              obtain ⟨ps0, r0, g0, m0, ru0, ef0, hd0⟩ := defDaten_ist hdd
              subst hd0
              by_cases hqpos : q = pos
              · subst hqpos
                exact Or.inl ⟨name, ps0, r0, g0, skip, m0, ru0, ef0, hpos, List.mem_cons_self⟩
              · have hgt : pos < q := by omega
                by_cases hbody : q < pos + skip
                · refine Or.inr (Or.inl ⟨(name, pos + 1, skip - 1), List.mem_cons_self, ?_, ?_⟩)
                  · show pos + 1 ≤ q
                    omega
                  · show q < pos + 1 + (skip - 1)
                    omega
                · push_neg at hbody
                  have hle2 : pos + skip ≤ q := by omega
                  have hrec := ih _ _ htabp q hle2 hlt
                  rcases hrec with hleft | hright | hstar | hende
                  · obtain ⟨name, params, result, globale, sk, mm, ruf, eff, hq, hmem⟩ := hleft
                    exact Or.inl ⟨name, params, result, globale, sk, mm, ruf, eff, hq,
                      List.mem_cons_of_mem _ hmem⟩
                  · obtain ⟨e, hmem, hlo, hhi⟩ := hright
                    exact Or.inr (Or.inl ⟨e, List.mem_cons_of_mem _ hmem, hlo, hhi⟩)
                  · obtain ⟨n, hn⟩ := hstar
                    exact Or.inr (Or.inr (Or.inl ⟨n, hn⟩))
                  · exact Or.inr (Or.inr (Or.inr hende))
          | none =>
              simp only [hdd] at h
              by_cases hst : istStarte b = true
              · simp only [hst, ite_true] at h
                obtain ⟨n, rfl⟩ := istStarte_ist hst
                match hpos1 : code[pos + 1]? with
                | none =>
                    simp only [hpos1] at h
                    cases h
                | some b1 =>
                    simp only [hpos1] at h
                    by_cases he1 : istEnde b1 = true
                    · simp only [he1, ite_true] at h
                      obtain rfl := istEnde_ist he1
                      split at h
                      · next hend =>
                          cases h
                          by_cases hq0 : q = pos
                          · subst hq0
                            exact Or.inr (Or.inr (Or.inl ⟨n, hpos⟩))
                          · by_cases hq1 : q = pos + 1
                            · subst hq1
                              exact Or.inr (Or.inr (Or.inr hpos1))
                            · have hge : pos + 2 ≤ q := by omega
                              have hq : code[q]? = none := none_ab hend hge
                              obtain ⟨bb, hb⟩ := pos_belegt hlt
                              rw [hq] at hb
                              cases hb
                      · next =>
                          cases h
                    · simp only [he1, ite_false] at h
                      cases h
              · simp only [hst, ite_false] at h
                cases h


/-- The static checker facts packaged for every run invariant. -/
theorem struktur_fakten {code : List Befehl} {haupt : Identifier}
    {tab : List (Identifier × Nat × Nat)}
    (hhaupt : starteZiel code = some haupt)
    (htab : parseStruktur code 0 (code.length + 1) = some tab)
    (hstruct : strukturGeprueft code = true) : StrukturFakten code tab haupt := by
  unfold strukturGeprueft at hstruct
  cases hsz : starteZiel code with
  | none =>
      rw [hhaupt] at hsz
      exact nomatch hsz
  | some hauptS =>
      cases htab2 : parseStruktur code 0 (code.length + 1) with
      | none =>
          rw [htab] at htab2
          exact nomatch htab2
      | some tabS =>
          have e1 : hauptS = haupt := Option.some.inj (hsz.symm.trans hhaupt)
          have e2 : tabS = tab := Option.some.inj (htab2.symm.trans htab)
          rw [e1] at hsz
          rw [e2] at htab2
          rw [hsz, htab2] at hstruct
          change ((((tab.all fun e => (koerperVon code e.1).all geradlinig) &&
            endetMitRueckkehr code && blaetterRein code haupt &&
            hauptNichtSelbst code haupt && eindeutigeNamen code) : Bool) = true) at hstruct
          simp only [Bool.and_eq_true] at hstruct
          obtain ⟨hcode, hende, hblaetter, hselbst, hnamen⟩ := hstruct
          refine ⟨htab, hhaupt, ?_, ?_, ?_, ?_, ?_⟩
          · intro e he
            exact (List.all_eq_true.mp hcode) e he
          · intro e he
            have hmem := (List.all_eq_true.mp hende) e he
            match hrev : (koerperVon code e.1).reverse with
            | [] =>
                simp only [hrev] at hmem
                cases hmem
            | last :: rest =>
                simp only [hrev] at hmem
                exact ⟨last, rest, hrev, hmem⟩
          · intro e he
            have hmem := (List.all_eq_true.mp hblaetter) e he
            simp only [Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hmem
            rcases hmem with h | h
            · exact Or.inl h
            · exact Or.inr h
          · have hmem := decide_eq_true_eq.mp hselbst
            exact hmem
          · have hmem := decide_eq_true_eq.mp hnamen
            exact hmem
end Gabbro.Core.Annahme.Klausel.Wirkung
