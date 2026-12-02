module

public import Core.Annahme.Klausel.Wirkung.LaufGut
public import Core.Annahme.Klausel.Wirkung.Erhaltung

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Wirkung

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine

/-- A successful entry pushes a good frame: the new frame runs the recorded
    body of its target over a single top continuation, with unchanged
    definitions. The pushed continuation carries no function, so it is a top
    continuation; the single-element stack fits both sides of the stack
    discipline. -/
theorem push_vollGut {code : List Befehl} {tab : List (Identifier × Nat × Nat)}
    {haupt : Identifier} {entry new : Rahmen}
    {name : Identifier} {target : Funktion} {start len : Nat}
    {bind : Option (Ty .value)}
    (hg : RahmenVollGut code tab haupt entry)
    (hfn : entry.funktion = none)
    (hfind_eq : tab.find? (fun e => decide (e.1.val = name.val)) =
      some (target.name, start, len))
    (hlen : 0 < len)
    (hpc : new.pc = start)
    (hfnn : new.funktion = some name)
    (hst : new.fortsetzungen = [⟨entry.pc + 1, entry.temp, entry.lokale,
      entry.zaehler, entry.obergrenzen, entry.funktion, entry.mass, bind⟩])
    (hfg : new.funktionen = entry.funktionen)
    (hende : code[entry.pc + 1]? = some .ende) :
    RahmenVollGut code tab haupt new := by
  have htop : TopKont code ⟨entry.pc + 1, entry.temp, entry.lokale,
      entry.zaehler, entry.obergrenzen, entry.funktion, entry.mass, bind⟩ :=
    ⟨hfn, hende⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro hnone
      rw [hfnn] at hnone
      cases hnone
    · intro f hf
      have heq : name = f := Option.some.inj (hfnn.symm.trans hf)
      rw [← heq]
      exact ⟨target.name, start, len, hfind_eq, by rw [hpc], by rw [hpc]; omega⟩
    · rw [hst]
      simp only [List.length_cons, List.length_nil]
      omega
  · rw [hfg]
    exact hg.2.1
  · simp only [StapelGut, hfnn, hst]
    by_cases heq : name.val = haupt.val
    · exact Or.inl ⟨heq, _, rfl, htop⟩
    · exact Or.inr ⟨heq, Or.inl ⟨_, rfl, htop⟩⟩
  · intro hnone
    rw [hfnn] at hnone
    cases hnone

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
                    -- shared entry facts for every push: the recorded body of the
                    -- target, its positive length, and the transported frame shape
                    have hfind_eq : tab.find? (fun e => decide (e.1.val = name.val)) =
                        some (target.name, start, len) :=
                      tab_find_hit hnodup htabmem hval_tgt
                    have hpred_eq : (fun e : Identifier × Nat × Nat =>
                        decide (e.1.val = target.name.val)) =
                        (fun e => decide (e.1.val = name.val)) := by
                      funext e
                      simp only [hval_tgt]
                    have hlen_pos : 0 < len := by
                      have hbody_ne : koerperVon code target.name ≠ [] := by
                        obtain ⟨last, rest, hrev, _⟩ := hfakten.rueck _ htabmem
                        intro hempty
                        rw [hempty] at hrev
                        simp only [List.reverse_nil] at hrev
                        cases hrev
                      have h1 : 1 ≤ (koerperVon code target.name).length := by
                        cases hb : koerperVon code target.name with
                        | nil => exact (hbody_ne hb).elim
                        | cons hd tl =>
                            simp only [List.length_cons]
                            omega
                      have h2 : (koerperVon code target.name).length ≤ len := by
                        have hkoerp : koerperVon code target.name =
                            (code.drop start).take len := by
                          unfold koerperVon
                          rw [htab]
                          simp only [Option.bind_some, hpred_eq, hfind_eq]
                          dsimp only
                        rw [hkoerp]
                        exact List.length_take_le _ _
                      omega
                    have hfn_entry : entry.funktion = none :=
                      hentry_comp.2.1.trans hfn
                    have hende_entry : code[entry.pc + 1]? = some .ende := by
                      rw [hentry_comp.1]
                      exact hende
                    have hst_empty : entry.fortsetzungen = [] := by
                      rw [hentry_comp.2.2]
                      exact hgut.1 hfn
                    cases hargs2 : entry.rufArgumente 0 target.parameter target.parameter with
                    | none =>
                        -- refused arguments halt: unfold ruf, resolve, reduce to halt
                        simp only [Rahmen.ruf, hfind2, hargs2]
                        exact vollGut_gleiche hentry_gut rfl rfl rfl rfl
                    | some args2 =>
                        cases hbindres : target.result with
                        | none =>
                            by_cases hguard : (((⟨entry.pc + 1, entry.temp, entry.lokale,
                                entry.zaehler, entry.obergrenzen, entry.funktion, entry.mass,
                                none⟩ : Fortsetzung) :: entry.fortsetzungen).any
                                (fun k => (k.funktion.map Subtype.val) == some name.val) &&
                                !target.misstAbstieg) = true
                            · simp only [Rahmen.ruf, Id.run, hfind2, hargs2, hbindres, hguard]
                              dsimp only
                              simp only [Rahmen.ruf, Id.run, hfind2, hargs2, hbindres, hguard]
                              dsimp only
                              simp only [Rahmen.ruf, Id.run, hfind2, hargs2, hbindres, hguard]
                              exact vollGut_gleiche hentry_gut rfl rfl rfl rfl
                            · have hguardF : (((⟨entry.pc + 1, entry.temp, entry.lokale,
                                entry.zaehler, entry.obergrenzen, entry.funktion, entry.mass,
                                none⟩ : Fortsetzung) :: entry.fortsetzungen).any
                                (fun k => (k.funktion.map Subtype.val) == some name.val) &&
                                !target.misstAbstieg) = false :=
                                eq_false_of_ne_true hguard
                              have hpc : (entry.ruf name target.parameter target.result).pc =
                                  start := by
                                rw [hbindres]
                                simp only [Rahmen.ruf, Id.run, hfind2, hargs2, hguardF]
                                dsimp only
                                simp only [Rahmen.ruf, Id.run, hfind2, hargs2, hguardF]
                                dsimp only
                                simp only [Rahmen.ruf, Id.run, hfind2, hargs2, hguardF]
                                exact hadr
                              have hfnn : (entry.ruf name target.parameter target.result).funktion =
                                  some name := by
                                rw [hbindres]
                                simp only [Rahmen.ruf, Id.run, hfind2, hargs2, hguardF]
                                dsimp only
                                simp only [Rahmen.ruf, Id.run, hfind2, hargs2, hguardF]
                                dsimp only
                                simp only [Rahmen.ruf, Id.run, hfind2, hargs2, hguardF]
                                exact rfl
                              have hst : (entry.ruf name target.parameter target.result).fortsetzungen =
                                  [⟨entry.pc + 1, entry.temp, entry.lokale, entry.zaehler,
                                    entry.obergrenzen, entry.funktion, entry.mass, none⟩] := by
                                rw [hbindres]
                                simp only [Rahmen.ruf, Id.run, hfind2, hargs2, hguardF]
                                dsimp only
                                simp only [Rahmen.ruf, Id.run, hfind2, hargs2, hguardF]
                                dsimp only
                                simp only [Rahmen.ruf, Id.run, hfind2, hargs2, hguardF]
                                rw [hst_empty]
                              have hfg : (entry.ruf name target.parameter target.result).funktionen =
                                  entry.funktionen :=
                                rahmen_ruf_funktionen entry name target.parameter target.result
                              exact push_vollGut hentry_gut hfn_entry hfind_eq hlen_pos
                                hpc hfnn hst hfg hende_entry
                        | some declared =>
                            cases hfit : tyFits declared declared with
                            | false =>
                                simp only [Rahmen.ruf, Id.run, hfind2, hargs2, hbindres, hfit]
                                dsimp only
                                simp only [Rahmen.ruf, Id.run, hfind2, hargs2, hbindres, hfit]
                                dsimp only
                                simp only [Rahmen.ruf, Id.run, hfind2, hargs2, hbindres, hfit]
                                exact vollGut_gleiche hentry_gut rfl rfl rfl rfl
                            | true =>
                                by_cases hguard : (((⟨entry.pc + 1, entry.temp, entry.lokale,
                                    entry.zaehler, entry.obergrenzen, entry.funktion, entry.mass,
                                    some declared⟩ : Fortsetzung) :: entry.fortsetzungen).any
                                    (fun k => (k.funktion.map Subtype.val) == some name.val) &&
                                    !target.misstAbstieg) = true
                                · simp only [Rahmen.ruf, Id.run, hfind2, hargs2, hbindres, hfit, hguard]
                                  dsimp only
                                  simp only [Rahmen.ruf, Id.run, hfind2, hargs2, hbindres, hfit, hguard]
                                  dsimp only
                                  simp only [Rahmen.ruf, Id.run, hfind2, hargs2, hbindres, hfit, hguard]
                                  exact vollGut_gleiche hentry_gut rfl rfl rfl rfl
                                · have hguardF : (((⟨entry.pc + 1, entry.temp, entry.lokale,
                                    entry.zaehler, entry.obergrenzen, entry.funktion, entry.mass,
                                    some declared⟩ : Fortsetzung) :: entry.fortsetzungen).any
                                    (fun k => (k.funktion.map Subtype.val) == some name.val) &&
                                    !target.misstAbstieg) = false :=
                                    eq_false_of_ne_true hguard
                                  have hpc : (entry.ruf name target.parameter target.result).pc =
                                      start := by
                                    rw [hbindres]
                                    simp only [Rahmen.ruf, Id.run, hfind2, hargs2, hfit, hguardF]
                                    dsimp only
                                    simp only [Rahmen.ruf, Id.run, hfind2, hargs2, hfit, hguardF]
                                    dsimp only
                                    simp only [Rahmen.ruf, Id.run, hfind2, hargs2, hfit, hguardF]
                                    exact hadr
                                  have hfnn : (entry.ruf name target.parameter target.result).funktion =
                                      some name := by
                                    rw [hbindres]
                                    simp only [Rahmen.ruf, Id.run, hfind2, hargs2, hfit, hguardF]
                                    dsimp only
                                    simp only [Rahmen.ruf, Id.run, hfind2, hargs2, hfit, hguardF]
                                    dsimp only
                                    simp only [Rahmen.ruf, Id.run, hfind2, hargs2, hfit, hguardF]
                                    exact rfl
                                  have hst : (entry.ruf name target.parameter target.result).fortsetzungen =
                                      [⟨entry.pc + 1, entry.temp, entry.lokale, entry.zaehler,
                                        entry.obergrenzen, entry.funktion, entry.mass,
                                        some declared⟩] := by
                                    rw [hbindres]
                                    simp only [Rahmen.ruf, Id.run, hfind2, hargs2, hfit, hguardF]
                                    dsimp only
                                    simp only [Rahmen.ruf, Id.run, hfind2, hargs2, hfit, hguardF]
                                    dsimp only
                                    simp only [Rahmen.ruf, Id.run, hfind2, hargs2, hfit, hguardF]
                                    rw [hst_empty]
                                  have hfg : (entry.ruf name target.parameter target.result).funktionen =
                                      entry.funktionen :=
                                    rahmen_ruf_funktionen entry name target.parameter target.result
                                  exact push_vollGut hentry_gut hfn_entry hfind_eq hlen_pos
                                    hpc hfnn hst hfg hende_entry

        | some bad =>
            dsimp only
            exact halt_erhalt _ _ rfl
    | some f =>
        dsimp only
        exact halt_erhalt _ _ rfl
  · simp only [hnod, not_false, if_true]
    exact halt_erhalt _ _ rfl

end Gabbro.Core.Annahme.Klausel.Wirkung
