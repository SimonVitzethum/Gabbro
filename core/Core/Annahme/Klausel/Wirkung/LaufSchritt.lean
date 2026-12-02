module

public import Core.Annahme.Klausel.Wirkung.LaufGut
public import Core.Annahme.Klausel.Wirkung.Erhaltung
public import Core.Annahme.Klausel.Wirkung.Inversion
public import Core.Annahme.Klausel.Wirkung.LaufStart

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Wirkung

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine

/-- The last body position holds the return: a body ending in return has its
    last instruction at length minus one. -/
theorem body_letztes {body : List Befehl} {last : Befehl} {rest : List Befehl}
    (hmem : body ≠ [])
    (hrev : body.reverse = last :: rest) :
    body[body.length - 1]? = some last := by
  have hpos : 0 < body.length := List.length_pos_of_ne_nil hmem
  have hlt : body.length - 1 < body.length := by omega
  have hbody : body = rest.reverse ++ [last] := by
    have h1 := congrArg List.reverse hrev
    simp only [List.reverse_reverse, List.reverse_cons] at h1
    exact h1
  have hlast : body.getLast hmem = last := by
    subst hbody
    exact List.getLast_append_singleton _
  have hget : body[body.length - 1]? = some (body[body.length - 1]'(hlt)) :=
    List.getElem?_eq_getElem hlt
  have helem : body[body.length - 1]'(hlt) = last :=
    ((List.getLast_eq_getElem hmem).symm.trans hlast)
  rw [helem] at hget
  exact hget

/-- A non-returning instruction is not at the last body position. -/
theorem nicht_letztes {body : List Befehl} {b : Befehl} {j : Nat}
    (hmem : body[j]? = some b)
    (hret : istRueckkehr b = false)
    (hrueck : ∃ last rest, body.reverse = last :: rest ∧ istRueckkehr last = true) :
    j + 1 < body.length := by
  have hlt : j < body.length := by
    by_contra hle
    have hle2 : body.length ≤ j := by omega
    have hnone : body[j]? = none := List.getElem?_eq_none_iff.mpr hle2
    rw [hnone] at hmem
    cases hmem
  obtain ⟨last, rest, hrev, hlastret⟩ := hrueck
  have hne : body ≠ [] := List.ne_nil_of_mem (List.mem_of_getElem? hmem)
  by_cases hj : j = body.length - 1
  · have hlast_idx : body[body.length - 1]? = some last := body_letztes hne hrev
    rw [hj] at hmem
    have heq : b = last := Option.some.inj (hmem.symm.trans hlast_idx)
    rw [heq] at hret
    rw [hlastret] at hret
    cases hret
  · omega

/-- A start is followed by the end: the parser checks the end right after. -/
theorem starte_ende_pos {code : List Befehl} {pc fuel : Nat}
    {rest : List (Identifier × Nat × Nat)}
    {name : Identifier}
    (hpc : code[pc]? = some (.starte name))
    (hrest : parseStruktur code pc (fuel + 1) = some rest) :
    code[pc + 1]? = some .ende := by
  simp only [parseStruktur, hpc, defDaten] at hrest
  simp only [istStarte, if_true] at hrest
  cases h1 : code[pc + 1]? with
  | none =>
      simp only [h1] at hrest
      cases hrest
  | some b1 =>
      simp only [h1] at hrest
      cases h2 : istEnde b1 with
      | true =>
          have hb1 := istEnde_ist h2
          rw [hb1]
      | false =>
          simp only [h2, if_false] at hrest
          cases hrest

/-- Top-level steps preserve full goodness: definitions extend the table on
    the parsed path, starts halt or enter a recorded target, the end halts. -/
theorem acting_none {code : List Befehl} {tab : List (Identifier × Nat × Nat)}
    {haupt : Identifier} {s s' : Zustand} {c : Kontext} {b : Befehl}
    (hg : RahmenVollGut code tab haupt (s.lokal c))
    (hfakten : StrukturFakten code tab haupt)
    (htab : parseStruktur code 0 (code.length + 1) = some tab)
    (hi : kopf code s c = some b)
    (hfn : (s.lokal c).funktion = none)
    (folge : PrivatFolge b c s s') :
    RahmenVollGut code tab haupt (s'.lokal c) := by
  have hpc : code[(s.lokal c).pc]? = some b := kopf_an_pc hi
  have hgut := hg.1
  have hfgut := hg.2.1
  have hstapel := hg.2.2.1
  have hbesucht := hg.2.2.2
  have hact : s'.lokal c = b.auswerten (s.lokal c) (s.regionLive) := folge.acting
  have hnodup : (tab.map fun x => x.1.val).Nodup := hfakten.eindeutig
  rcases topKopf_form hbesucht hfn hi with
    ⟨name, params, result, globale, skip, misstAbstieg, calls, effects, rfl⟩ |
    ⟨name, rfl⟩ | rfl
  · -- definition step
    have hneu := besucht_definiere hbesucht hfn hpc
    have hfn' : (s'.lokal c).funktion = none := by
      have e : (Befehl.auswerten
        (.definiere name params result globale skip misstAbstieg calls effects)
        (s.lokal c) (s.regionLive)).funktion = (s.lokal c).funktion := rfl
      rw [hact, e, hfn]
    have hpc' : (s'.lokal c).pc = (s.lokal c).pc + skip := by
      have e : (Befehl.auswerten
        (.definiere name params result globale skip misstAbstieg calls effects)
        (s.lokal c) (s.regionLive)).pc = (s.lokal c).pc + skip := rfl
      rw [hact, e]
    have hst' : (s'.lokal c).fortsetzungen = (s.lokal c).fortsetzungen := by
      have e : (Befehl.auswerten
        (.definiere name params result globale skip misstAbstieg calls effects)
        (s.lokal c) (s.regionLive)).fortsetzungen = (s.lokal c).fortsetzungen := rfl
      rw [hact, e]
    have hfgut_new : FunktionenGut tab (s'.lokal c).funktionen := by
      rw [hact]
      exact hneu.1
    refine ⟨?_, hfgut_new, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro _
        rw [hst']
        exact hgut.1 hfn
      · intro f hf
        rw [hfn'] at hf
        cases hf
      · rw [hst']
        exact hgut.2.2
    · simpa only [hst', hfn', hfn] using hstapel
    · intro _
      refine ⟨?_, ?_⟩
      · -- same definitions as the second conjunct
        have hfg2 : FunktionenGut tab (s'.lokal c).funktionen := by
          rw [hact]
          exact hneu.1
        exact hfg2
      · rw [hpc']
        exact Or.inl hneu.2
  · -- start step
    have hbeh := hbesucht hfn
    have hpar : ∃ fuel rest, parseStruktur code (s.lokal c).pc fuel = some rest ∧
        ∀ e ∈ rest, e ∈ tab := by
      obtain ⟨-, hdisj⟩ := hbeh
      rcases hdisj with h | h
      · exact h
      · rw [h] at hpc
        cases Option.some.inj hpc
    obtain ⟨fuel, rest, hrest, hsub⟩ := hpar
    -- the end position for the pushed continuation
    have hende : code[(s.lokal c).pc + 1]? = some .ende := by
      cases fuel with
      | zero =>
          simp only [parseStruktur] at hrest
          have hne : code[(s.lokal c).pc]? ≠ none := by
            rw [hpc]
            exact Option.some_ne_none _
          rw [if_neg hne] at hrest
          cases hrest
      | succ fuel =>
          exact starte_ende_pos hpc hrest
    -- delegate to the standalone start preservation
    have hvoll : RahmenVollGut code tab haupt
        (Befehl.auswerten (.starte name) (s.lokal c) (s.regionLive)) :=
      acting_starte hg hfakten htab hfn hende
    rw [hact]
    exact hvoll
  · -- end step halts in place
    have hpc_eq : (s'.lokal c).pc = (s.lokal c).pc := by rw [hact]; rfl
    have hfn_eq : (s'.lokal c).funktion = (s.lokal c).funktion := by rw [hact]; rfl
    have hst_eq : (s'.lokal c).fortsetzungen = (s.lokal c).fortsetzungen := by rw [hact]; rfl
    have hfg_eq : (s'.lokal c).funktionen = (s.lokal c).funktionen := by rw [hact]; rfl
    exact vollGut_gleiche hg hpc_eq hfn_eq hst_eq hfg_eq

end Gabbro.Core.Annahme.Klausel.Wirkung
