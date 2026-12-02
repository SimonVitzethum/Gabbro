module

public import Core.Annahme.Klausel.Wirkung.LaufGut
public import Core.Annahme.Klausel.Wirkung.Erhaltung
public import Core.Annahme.Klausel.Wirkung.Inversion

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

/-- Frames that keep position, function, stack and definitions stay fully
    good: halts and the end step preserve the invariant. -/
theorem vollGut_gleiche {code : List Befehl} {tab : List (Identifier × Nat × Nat)}
    {haupt : Identifier} {old new : Rahmen}
    (hg : RahmenVollGut code tab haupt old)
    (hpc : new.pc = old.pc) (hfn : new.funktion = old.funktion)
    (hst : new.fortsetzungen = old.fortsetzungen)
    (hfg : new.funktionen = old.funktionen) :
    RahmenVollGut code tab haupt new := by
  obtain ⟨hgut, hfgut, hstapel, hbesucht⟩ := hg
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro hnone
      have hnone_old : old.funktion = none := hfn.symm.trans hnone
      rw [hst]
      exact hgut.1 hnone_old
    · intro f hf
      have hf_old : old.funktion = some f := hfn.symm.trans hf
      rw [hpc]
      exact hgut.2.1 f hf_old
    · rw [hst]
      exact hgut.2.2
  · rw [hfg]
    exact hfgut
  · simpa only [hst, hfn] using hstapel
  · intro hnone
    have hnone_old : old.funktion = none := hfn.symm.trans hnone
    refine ⟨?_, ?_⟩
    · rw [hfg]
      exact hfgut
    · rw [hpc]
      exact (hbesucht hnone_old).2

/-- A start step preserves full goodness: halts preserve, a successful entry
    pushes a recorded target frame. -/
theorem acting_starte {code : List Befehl} {tab : List (Identifier × Nat × Nat)}
    {haupt : Identifier} {frame : Rahmen} {live : Nat → Bool} {name : Identifier}
    (hg : RahmenVollGut code tab haupt frame)
    (hfakten : StrukturFakten code tab haupt)
    (htab : parseStruktur code 0 (code.length + 1) = some tab)
    (hfn : frame.funktion = none)
    (hende : code[frame.pc + 1]? = some .ende) :
    RahmenVollGut code tab haupt
      (Befehl.auswerten (.starte name) frame live) := by
  have hgut := hg.1
  have hfgut := hg.2.1
  have hstapel := hg.2.2.1
  have hnodup : (tab.map fun x => x.1.val).Nodup := hfakten.eindeutig
  have halt_erhalt : ∀ (stopp : Abschluss) (new : Rahmen),
      new = (frame.halt stopp) →
      RahmenVollGut code tab haupt new := by
    intro stopp new hnew
    have hpc_eq : new.pc = frame.pc := by rw [hnew]; rfl
    have hfn_eq : new.funktion = frame.funktion := by rw [hnew]; rfl
    have hst_eq : new.fortsetzungen = frame.fortsetzungen := by rw [hnew]; rfl
    have hfg_eq : new.funktionen = frame.funktionen := by rw [hnew]; rfl
    exact vollGut_gleiche hg hpc_eq hfn_eq hst_eq hfg_eq
  simp only [Befehl.auswerten]
  by_cases hnod : (frame.funktionen.map fun f => f.name.val).Nodup
  · simp only [hnod, not_true, if_false]
    cases hrek : frame.funktionen.find? (fun f =>
        !f.misstAbstieg && Funktion.rekursiv frame.funktionen f) with
    | none =>
        dsimp only
        cases hbad : (frame.funktionen.flatMap Funktion.ruft).find? (fun call =>
            !(call.passt frame.funktionen)) with
        | none =>
            dsimp only
            cases hfind : Funktion.finde frame.funktionen name with
            | none =>
                dsimp only
                exact halt_erhalt _ _ rfl
            | some target =>
                dsimp only
                cases hentry : frame.eintrittArgumente target.parameter with
                | none =>
                    dsimp only
                    exact halt_erhalt _ _ rfl
                | some entry =>
                    dsimp only
                    have hmem_tgt : target ∈ frame.funktionen := by
                      simp only [Funktion.finde] at hfind
                      exact List.mem_of_find?_eq_some hfind
                    have hpred_tgt : (fun f => f.name.val == name.val) target = true := by
                      simp only [Funktion.finde] at hfind
                      exact List.find?_some (p := fun f => f.name.val == name.val) hfind
                    have hval_tgt : target.name.val = name.val := beq_iff_eq.mp hpred_tgt
                    have hentry_fg : entry.funktionen = frame.funktionen :=
                      eintrittArgumente_funktionen hentry
                    obtain ⟨start, len, htabmem, hadr⟩ := hfgut target hmem_tgt
                    have hkont_top : TopKont code
                        ⟨frame.pc + 1, frame.temp, frame.lokale, frame.zaehler,
                          frame.obergrenzen, frame.funktion, frame.mass, none⟩ := by
                      refine ⟨?_, ?_⟩
                      · rw [hfn]
                      · exact hende
                    by_cases hrufhalt : ((((⟨frame.pc + 1, frame.temp, frame.lokale,
                        frame.zaehler, frame.obergrenzen, frame.funktion, frame.mass,
                        none⟩ : Fortsetzung) :: frame.fortsetzungen).any
                      (fun k => (k.funktion.map Subtype.val) == some name.val) &&
                      !target.misstAbstieg) = true)
                    · rw [if_pos hrufhalt]
                      dsimp only
                      exact halt_erhalt _ _ rfl
                    · rw [if_neg hrufhalt]
                      dsimp only
                      have hnew_pc : (entry.ruf name target.parameter target.result).pc =
                          target.adresse := by rfl
                      have hnew_fn : (entry.ruf name target.parameter target.result).funktion =
                          some name := by rfl
                      have hnew_st : (entry.ruf name target.parameter target.result).fortsetzungen =
                          (⟨frame.pc + 1, frame.temp, frame.lokale, frame.zaehler,
                            frame.obergrenzen, frame.funktion, frame.mass,
                            none⟩ : Fortsetzung) :: frame.fortsetzungen := by rfl
                      have hnew_fg : (entry.ruf name target.parameter target.result).funktionen =
                          frame.funktionen := by
                        rw [rahmen_ruf_funktionen entry name target.parameter target.result,
                          hentry_fg]
                      have hbody_ne : koerperVon code target.name ≠ [] := by
                        obtain ⟨last, rest, hrev, _⟩ := hfakten.rueck _ htabmem
                        intro hempty
                        rw [hempty] at hrev
                        simp only [List.reverse_nil] at hrev
                        cases hrev
                      have hlen_pos : 0 < len := by
                        have h1 : (koerperVon code target.name).length ≥ 1 :=
                          List.length_pos_of_ne_nil hbody_ne
                        have h2 : (koerperVon code target.name).length ≤ len := by
                          simp only [koerperVon, htab, Option.bind_some]
                          exact List.length_take_le _ _
                        omega
                      have hfind_eq : tab.find? (fun e => decide (e.1.val = name.val)) =
                          some (target.name, start, len) := by
                        have hval2 : (target.name, start, len).1.val = name.val := by
                          show target.name.val = name.val
                          exact hval_tgt
                        exact tab_find_hit hnodup htabmem hval2
                      have hpc_eq : target.adresse = start := hadr
                      refine ⟨?_, ?_, ?_, ?_⟩
                      · refine ⟨?_, ?_, ?_⟩
                        · intro hnone
                          rw [hnew_fn] at hnone
                          cases hnone
                        · intro f hf
                          rw [hnew_fn] at hf
                          cases Option.some.inj hf
                          subst hf
                          refine ⟨target.name, start, len, ?_, ?_, ?_⟩
                          · exact hfind_eq
                          · rw [← hpc_eq]
                          · rw [← hpc_eq]
                            omega
                        · rw [hnew_st]
                          have hnil : frame.fortsetzungen = [] := hgut.1 hfn
                          rw [hnil]
                          simp only [List.length_cons, List.length_nil]
                      · rw [hnew_fg]
                        exact hfgut
                      · by_cases htn : name.val = haupt.val
                        · left
                          refine ⟨htn, ?_⟩
                          have hsteq : (entry.ruf name target.parameter
                              target.result).fortsetzungen =
                              [⟨frame.pc + 1, frame.temp, frame.lokale, frame.zaehler,
                                frame.obergrenzen, frame.funktion, frame.mass, none⟩] := by
                            rw [hnew_st]
                            have hnil : frame.fortsetzungen = [] := hgut.1 hfn
                            rw [hnil]
                          rw [hsteq]
                          exact ⟨_, rfl, hkont_top⟩
                        · right
                          refine ⟨htn, ?_⟩
                          left
                          have hsteq : (entry.ruf name target.parameter
                              target.result).fortsetzungen =
                              [⟨frame.pc + 1, frame.temp, frame.lokale, frame.zaehler,
                                frame.obergrenzen, frame.funktion, frame.mass, none⟩] := by
                            rw [hnew_st]
                            have hnil : frame.fortsetzungen = [] := hgut.1 hfn
                            rw [hnil]
                          rw [hsteq]
                          exact ⟨_, rfl, hkont_top⟩
                      · intro hnone
                        rw [hnew_fn] at hnone
                        cases hnone
        | some bad =>
            dsimp only
            exact halt_erhalt _ _ rfl
    | some f =>
        dsimp only
        exact halt_erhalt _ _ rfl
  · simp only [hnod, not_false, if_true]
    exact halt_erhalt _ _ rfl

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
