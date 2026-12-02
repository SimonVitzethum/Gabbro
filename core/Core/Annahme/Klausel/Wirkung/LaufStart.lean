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
                        ⟨entry.pc + 1, entry.temp, entry.lokale, entry.zaehler,
                          entry.obergrenzen, entry.funktion, entry.mass, none⟩ := by
                      refine ⟨?_, ?_⟩
                      · rw [hentry_comp.2.1, hfn]
                      · rw [hentry_comp.1, hende]
                    have hentry_gut : RahmenVollGut code tab haupt entry :=
                      vollGut_gleiche hg hentry_comp.1 hentry_comp.2.1 hentry_comp.2.2 hentry_fg
                    have hfind2 : Funktion.finde entry.funktionen name = some target := by
                      rw [hentry_fg]
                      exact hfind
                    -- unfold ruf and resolve known finde, exposing arguments check
                    simp only [Rahmen.ruf, hfind2]
                    cases hargs2 : entry.rufArgumente 0 target.parameter target.parameter with
                    | none =>
                        -- refused arguments halt: unfold ruf, resolve, reduce to halt
                        simp only [Rahmen.ruf, hfind2, hargs2]
                        exact vollGut_gleiche hentry_gut rfl rfl rfl rfl
                    | some args2 =>
                        -- result binding check
                        cases hbindres : target.result with
                    | none =>
                        -- bind none: no tyFits check; decide stack guard explicitly
                        -- (copy ruf's guard with entry/target substituted)
                        by_cases hguard : ((⟨entry.pc + 1, entry.temp, entry.lokale,
                            entry.zaehler, entry.obergrenzen, entry.funktion, entry.mass,
                            none⟩ : Fortsetzung) :: entry.fortsetzungen).any
                            (fun k => (k.funktion.map Subtype.val) == some name.val) &&
                            !target.misstAbstieg = true
                        sorry
                        sorry
                          -- auxiliary facts for the pushed frame
                          have hfind_eq : tab.find? (fun e => decide (e.1.val = name.val)) =
                              some (target.name, start, len) := by
                            have hval2 : (target.name, start, len).1.val = name.val := by
                              show target.name.val = name.val
                              exact hval_tgt
                            exact tab_find_hit hnodup htabmem hval2
                          have hlen_pos : 0 < len := by
                            have hbody_ne : koerperVon code target.name ≠ [] := by
                              obtain ⟨last, rest, hrev, _⟩ := hfakten.rueck _ htabmem
                              intro hempty
                              rw [hempty] at hrev
                              simp only [List.reverse_nil] at hrev
                              cases hrev
                            have h1 : (koerperVon code target.name).length ≥ 1 :=
                              List.length_pos_of_ne_nil hbody_ne
                            have h2 : (koerperVon code target.name).length ≤ len := by
                              simp only [koerperVon, htab, Option.bind_some]
                              exact List.length_take_le _ _
                            omega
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
                              cases hnone
                            · intro f hf
                              cases Option.some.inj hf
                              subst hf
                              refine ⟨target.name, start, len, ?_, ?_, ?_⟩
                              · exact hfind_eq
                              · show start ≤ target.adresse
                                omega
                              · show target.adresse < start + len
                                omega
                            · have hst_len : (entry.fortsetzungen).length = 0 := by
                                have h1 : entry.fortsetzungen = frame.fortsetzungen := hentry_comp.2.2
                                have h2 : frame.fortsetzungen = [] := hgut.1 hfn
                                rw [h1, h2, List.length_nil]
                              simp only [hst_len, List.length_cons, List.length_nil]
                              omega
                          · sorry
                          · sorry
                          · sorry
                        | some declared =>
                            -- tyFits check then stack guard
                            -- unfold and resolve knowns, exposing tyFits
                            simp only [Rahmen.ruf, hfind2, hargs2, hbindres]
                            dsimp only
                            -- tyFits on identical types; case it explicitly
                            cases hfit : tyFits declared declared with
                            | false =>
                                -- tyFits failed: halt
                                dsimp only
                                exact vollGut_gleiche hentry_gut rfl rfl rfl rfl
                            | true =>
                                -- tyFits passed: stack guard decides (same as bind-none)
                                dsimp only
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
