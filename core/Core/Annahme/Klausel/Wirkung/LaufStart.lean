module

public import Core.Annahme.Klausel.Wirkung.LaufGut
public import Core.Annahme.Klausel.Wirkung.Erhaltung

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Wirkung

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine

/-- A start step preserves full goodness: halts halt, a successful entry
    pushes a recorded target frame over a top continuation. -/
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
                    have hpred_tgt : (fun f : Funktion => f.name.val == name.val) target = true := by
                      simp only [Funktion.finde] at hfind
                      exact List.find?_some (p := fun f : Funktion => f.name.val == name.val) hfind
                    have hval_tgt : target.name.val = name.val := beq_iff_eq.mp hpred_tgt
                    have hentry_fg : entry.funktionen = frame.funktionen :=
                      eintrittArgumente_funktionen hentry
                    have hentry_comp : entry.pc = frame.pc ∧ entry.funktion = frame.funktion ∧
                        entry.fortsetzungen = frame.fortsetzungen := by
                      simp only [Rahmen.eintrittArgumente] at hentry
                      by_cases hnil : target.parameter = []
                      · simp only [hnil, if_true] at hentry
                        cases Option.some.inj hentry
                        exact ⟨rfl, rfl, rfl⟩
                      · simp only [hnil, if_false] at hentry
                        by_cases hreg : target.parameter.all (· == .ownedRegion) &&
                            target.parameter.length ≤ frame.arrivalRegions.length
                        · simp only [hreg, if_true] at hentry
                          cases Option.some.inj hentry
                          exact ⟨rfl, rfl, rfl⟩
                        · simp only [hreg, if_false] at hentry
                          cases hentry
                    obtain ⟨start, len, htabmem, hadr⟩ := hfgut target hmem_tgt
                    have hkont_top : TopKont code
                        ⟨frame.pc + 1, frame.temp, frame.lokale, frame.zaehler,
                          frame.obergrenzen, frame.funktion, frame.mass, none⟩ := by
                      refine ⟨?_, ?_⟩
                      · rw [hfn]
                      · exact hende
                    -- resolve ruf lookup through entry = frame funktionen
                    have hfind2 : Funktion.finde entry.funktionen name = some target := by
                      rw [hentry_fg]
                      exact hfind
                    -- entry is fully good (record update preserves everything)
                    have hentry_gut : RahmenVollGut code tab haupt entry := by
                      obtain ⟨epc, efn, est⟩ := hentry_comp
                      exact vollGut_gleiche hg epc efn est hentry_fg
                    -- ruf arguments (runtime values may refuse)
                    cases hargs2 : entry.rufArgumente 0 target.parameter target.parameter with
                    | none =>
                        -- refused arguments halt
                        have hruf_halt : entry.ruf name target.parameter target.result =
                            entry.halt (.ungueltigerRuf name) := by
                          simp only [Rahmen.ruf, hfind2, hargs2]
                          rfl
                        have hpc_eq : (entry.ruf name target.parameter target.result).pc =
                            entry.pc := by rw [hruf_halt]; rfl
                        have hfn_eq : (entry.ruf name target.parameter target.result).funktion =
                            entry.funktion := by rw [hruf_halt]; rfl
                        have hst_eq : (entry.ruf name target.parameter target.result).fortsetzungen =
                            entry.fortsetzungen := by rw [hruf_halt]; rfl
                        have hfg_eq : (entry.ruf name target.parameter target.result).funktionen =
                            entry.funktionen := by rw [hruf_halt]; rfl
                        exact vollGut_gleiche hentry_gut hpc_eq hfn_eq hst_eq hfg_eq
                    | some args2 =>
                        -- unfold ruf and resolve known checks, exposing the binding check
                        simp only [Rahmen.ruf, hfind2, hargs2]
                        -- result binding check
                        cases hbindres : target.result with
                    | none =>
                        -- bind none: no tyFits check; stack guard computes to false
                        -- (entry stack empty, entry function none)
                        simp only [Rahmen.ruf, hfind2, hargs2, hbindres, hentry_comp.1,
                          hentry_comp.2.1, hentry_comp.2.2, hfn, hgut.1 hfn,
                          List.any_cons, List.any_nil, Bool.or_false]
                        split
                        next hguard =>
                        -- guard true: halt via abstieg; use guard to reduce
                        have hruf_halt : entry.ruf name target.parameter target.result =
                            entry.halt (.abstieg name) := by
                          simp only [Rahmen.ruf, hfind2, hargs2, hbindres] at *
                          rw [if_pos hguard]
                          rfl
                          have hpc_eq : (entry.ruf name target.parameter target.result).pc =
                              entry.pc := by rw [hruf_halt]; rfl
                          have hfn_eq : (entry.ruf name target.parameter target.result).funktion =
                              entry.funktion := by rw [hruf_halt]; rfl
                          have hst_eq : (entry.ruf name target.parameter target.result).fortsetzungen =
                              entry.fortsetzungen := by rw [hruf_halt]; rfl
                          have hfg_eq : (entry.ruf name target.parameter target.result).funktionen =
                              entry.funktionen := by rw [hruf_halt]; rfl
                          exact vollGut_gleiche hentry_gut hpc_eq hfn_eq hst_eq hfg_eq
                        next hguard =>
                          -- push recorded target
                          -- goal is VollGut for push-record (split simplified the guard)
                          -- new frame components from the record
                          have hnew_pc : (entry.ruf name target.parameter target.result).pc =
                              target.adresse := by
                            simp only [Rahmen.ruf, hfind2, hargs2, hbindres, hguard, if_false]
                          have hnew_fn : (entry.ruf name target.parameter target.result).funktion =
                              some name := by
                            simp only [Rahmen.ruf, hfind2, hargs2, hbindres, hguard, if_false]
                          have hnew_st : (entry.ruf name target.parameter target.result).fortsetzungen =
                              (⟨entry.pc + 1, entry.temp, entry.lokale, entry.zaehler,
                                entry.obergrenzen, entry.funktion, entry.mass,
                                none⟩ : Fortsetzung) :: entry.fortsetzungen := by
                            simp only [Rahmen.ruf, hfind2, hargs2, hbindres, hguard, if_false]
                          have hnew_fg : (entry.ruf name target.parameter target.result).funktionen =
                              entry.funktionen := by
                            simp only [Rahmen.ruf, hfind2, hargs2, hbindres, hguard, if_false]
                          -- callee body bounds and shape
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
                          -- TopKont for pushed frame (entry-based)
                          have hkont_top_entry : TopKont code
                              ⟨entry.pc + 1, entry.temp, entry.lokale, entry.zaehler,
                                entry.obergrenzen, entry.funktion, entry.mass, none⟩ := by
                            refine ⟨?_, ?_⟩
                            · rw [hentry_comp.2.1, hfn]
                            · rw [hentry_comp.1]
                              exact hende
                          refine ⟨?_, ?_, ?_, ?_⟩
                          · refine ⟨?_, ?_, ?_⟩
                            · intro hnone
                              rw [hnew_fn] at hnone
                              cases hnone
                            · intro f hf
                              rw [hnew_fn] at hf
                              cases Option.some.inj hf
                              refine ⟨target.name, start, len, ?_, ?_, ?_⟩
                              · exact hfind_eq
                              · rw [hnew_pc, hadr]
                              · rw [hnew_pc, hadr]
                                omega
                            · rw [hnew_st, hentry_comp.2.2, hgut.1 hfn]
                              simp only [List.length_cons, List.length_nil]
                          · rw [hnew_fg]
                            exact hentry_gut.2.1
                          · -- stack shape by target name
                            by_cases htn : name.val = haupt.val
                            · left
                              refine ⟨htn, ?_⟩
                              have hsteq : (entry.ruf name target.parameter target.result).fortsetzungen =
                                  [⟨entry.pc + 1, entry.temp, entry.lokale, entry.zaehler,
                                    entry.obergrenzen, entry.funktion, entry.mass, none⟩] := by
                                rw [hnew_st, hentry_comp.2.2, hgut.1 hfn]
                              rw [hsteq]
                              exact ⟨_, rfl, hkont_top_entry⟩
                            · right
                              refine ⟨htn, ?_⟩
                              left
                              have hsteq : (entry.ruf name target.parameter target.result).fortsetzungen =
                                  [⟨entry.pc + 1, entry.temp, entry.lokale, entry.zaehler,
                                    entry.obergrenzen, entry.funktion, entry.mass, none⟩] := by
                                rw [hnew_st, hentry_comp.2.2, hgut.1 hfn]
                              rw [hsteq]
                              exact ⟨_, rfl, hkont_top_entry⟩
                          · intro hnone
                            rw [hnew_fn] at hnone
                            cases hnone
                        | some declared =>
                            dsimp only
                            -- tyFits check: by_cases on the check itself
                            -- (unfolded ruf exposes tyFits declared declared)
                            simp only [Rahmen.ruf, hfind2, hargs2, hbindres] at *
                            split
                            next hty =>
                              -- tyFits failed: halt
                              have hruf_halt : entry.ruf name target.parameter target.result =
                                  entry.halt (.ungueltigerRuf name) := by
                                simp only [Rahmen.ruf, hfind2, hargs2, hbindres, hty, if_true]
                                rfl
                              have hpc_eq : (entry.ruf name target.parameter target.result).pc =
                                  entry.pc := by rw [hruf_halt]; rfl
                              have hfn_eq : (entry.ruf name target.parameter target.result).funktion =
                                  entry.funktion := by rw [hruf_halt]; rfl
                              have hst_eq : (entry.ruf name target.parameter target.result).fortsetzungen =
                                  entry.fortsetzungen := by rw [hruf_halt]; rfl
                              have hfg_eq : (entry.ruf name target.parameter target.result).funktionen =
                                  entry.funktionen := by rw [hruf_halt]; rfl
                              exact vollGut_gleiche hentry_gut hpc_eq hfn_eq hst_eq hfg_eq
                            next hty =>
                              -- tyFits passed: stack guard decides
                              split
                              next hguard =>
                                -- guard true: halt
                                have hruf_halt : entry.ruf name target.parameter target.result =
                                    entry.halt (.abstieg name) := by
                                  simp only [Rahmen.ruf, hfind2, hargs2, hbindres, hty, if_false,
                                    hguard, if_true]
                                  rfl
                                have hpc_eq : (entry.ruf name target.parameter target.result).pc =
                                    entry.pc := by rw [hruf_halt]; rfl
                                have hfn_eq : (entry.ruf name target.parameter target.result).funktion =
                                    entry.funktion := by rw [hruf_halt]; rfl
                                have hst_eq : (entry.ruf name target.parameter target.result).fortsetzungen =
                                    entry.fortsetzungen := by rw [hruf_halt]; rfl
                                have hfg_eq : (entry.ruf name target.parameter target.result).funktionen =
                                    entry.funktionen := by rw [hruf_halt]; rfl
                                exact vollGut_gleiche hentry_gut hpc_eq hfn_eq hst_eq hfg_eq
                              next hguard =>
                                -- guard false: push (same record as bind-none case)
                                sorry
        | some bad =>
            dsimp only
            exact halt_erhalt _ _ rfl
    | some f =>
        dsimp only
        exact halt_erhalt _ _ rfl
  · simp only [hnod, not_false, if_true]
    exact halt_erhalt _ _ rfl

end Gabbro.Core.Annahme.Klausel.Wirkung
