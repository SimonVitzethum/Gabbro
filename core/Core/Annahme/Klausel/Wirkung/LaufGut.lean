module

public import Core.Annahme.Klausel.Wirkung.Erhaltung
public import Core.Maschine.Schritte

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Wirkung

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine

/-- A saved continuation restores a good frame: a named function resumes
    inside its recorded body. Top continuations carry no function. -/
def KontGut (code : List Befehl) (tab : List (Identifier × Nat × Nat))
    (k : Fortsetzung) : Prop :=
  ∀ f, k.funktion = some f →
    ∃ start len, (f, start, len) ∈ tab ∧ start ≤ k.pc ∧ k.pc < start + len

/-- A top continuation returns to the final end behind the entry call. -/
def TopKont (code : List Befehl) (k : Fortsetzung) : Prop :=
  k.funktion = none ∧ code[k.pc]? = some .ende

/-- The stack shape of a good frame: top-level frames are empty, the entry
    frame holds one top continuation, other frames hold either one top
    continuation (entered directly) or a call continuation over a top one. -/
def StapelGut (code : List Befehl) (tab : List (Identifier × Nat × Nat))
    (haupt : Identifier) (stack : List Fortsetzung) (f : Option Identifier) : Prop :=
  match f with
  | none => stack = []
  | some g =>
      (g.val = haupt.val ∧ ∃ k, stack = [k] ∧ TopKont code k) ∨
        (g.val ≠ haupt.val ∧ ((∃ k, stack = [k] ∧ TopKont code k) ∨
          (∃ k₁ k₂, stack = [k₁, k₂] ∧ KontGut code tab k₁ ∧
            k₁.funktion = some haupt ∧ TopKont code k₂)))

/-- Fully good frames: body position, matching definitions, shaped stack and
    a parsed top-level position. Every clause proof about runs goes through
    this invariant. -/
def RahmenVollGut (code : List Befehl) (tab : List (Identifier × Nat × Nat))
    (haupt : Identifier) (frame : Rahmen) : Prop :=
  RahmenGut code tab frame ∧
    FunktionenGut tab frame.funktionen ∧
    StapelGut code tab haupt frame.fortsetzungen frame.funktion ∧
    BesuchtGut code tab frame

/-- Every frame of the state is fully good. -/
def ZustandVollGut (code : List Befehl) (tab : List (Identifier × Nat × Nat))
    (haupt : Identifier) (s : Zustand) : Prop :=
  ∀ c, RahmenVollGut code tab haupt (s.lokal c)

/-- Full goodness over an optional state: a failed load holds vacuously. -/
def ZustandVollGutOpt (code : List Befehl) (tab : List (Identifier × Nat × Nat))
    (haupt : Identifier) (s : Option Zustand) : Prop :=
  match s with
  | none => True
  | some s => ZustandVollGut code tab haupt s

/-- A call site of a body slice is recorded with its offset. -/
theorem rufStellenAux_mem {body : List Befehl} {k : Nat} {j : Nat}
    {b : Befehl} {name : Identifier}
    (hpos : body[j]? = some b) (hruf : rufName b = some name) :
    (j + k, name) ∈ rufStellenAux body k := by
  induction body generalizing k j with
  | nil =>
      simp only [List.getElem?_nil] at hpos
      cases hpos
  | cons hd tl ih =>
      cases j with
      | zero =>
          have hhd_eq : hd = b := Option.some.inj hpos
          subst hhd_eq
          simp only [rufStellenAux, hruf, List.mem_cons]
          exact Or.inl (by rw [Nat.zero_add])
      | succ j =>
          have hpos' : tl[j]? = some b := hpos
          have hmem := ih (k := k + 1) (j := j) hpos'
          have heq : j + (k + 1) = (j + 1) + k := by omega
          rw [heq] at hmem
          simp only [rufStellenAux]
          cases hhd : rufName hd with
          | some n =>
              simp only [hhd, List.mem_cons]
              exact Or.inr hmem
          | none =>
              simp only [hhd]
              exact hmem

theorem rufStellen_mem {body : List Befehl} {j : Nat}
    {b : Befehl} {name : Identifier}
    (hpos : body[j]? = some b) (hruf : rufName b = some name) :
    (j, name) ∈ rufStellen body := by
  have hmem := rufStellenAux_mem (k := 0) hpos hruf
  simpa only [rufStellen, Nat.add_zero] using hmem

/-- The ideal twin of `privatSchritt`: a context step with a local or call
    head over an ideal run is the frame transfer of that instruction. -/
theorem privatSchrittIdeal {p : Fragment} {P : Katalog.Plattform}
    {ρ : Maschine.I.Lauf (Fragment.einheit p P)}
    {t : Nat} {c : Kontext} {w : PUnit} {spur : SchrittSpur Zelle Int}
    {s s' : Zustand} {b : Befehl}
    (hkopf : kopf p.code s c = some b)
    (hkl : b.klasse = .lokal ∨ b.klasse = .ruf)
    (hs : ρ.zeit.zustand t = s)
    (hspur : ρ.zeit.spur t = some (SchrittWahl.kontext c w, spur))
    (hs' : ρ.zeit.zustand (t + 1) = s') :
    PrivatFolge b c s s' := by
  have htakt := ρ.zeit.takt t
  rw [hs, hs'] at htakt
  cases htakt with
  | wartet heq heq2 hpause =>
      rw [hspur] at heq
      exact nomatch heq
  | schritt heq hstep =>
      rw [hspur] at heq
      cases Option.some.inj heq
      cases hstep with
      | kontext hkein hbereit hregel haus =>
          obtain ⟨i, hi, himpl⟩ := hregel
          have hsys : ((Fragment.einheit p P).system.regel b) =
              (b.form.mitStapelgrenze none).regel := rfl
          have hkopf_sys : (Fragment.einheit p P).system.kopf = kopf p.code := rfl
          rw [hkopf_sys] at hi
          have hbi : b = i := Option.some.inj (hkopf.symm.trans hi)
          rw [← hbi] at himpl
          rw [hsys] at himpl
          have hbound : (b.form.mitStapelgrenze none) = b.form := rfl
          rw [hbound] at himpl
          have hpriv : b.Privat := hkl.elim Or.inl (fun h => Or.inr (Or.inl h))
          have key : ∀ (u : Zustand) (plan : Plan),
              b.ideal c s w [plan] u →
              FuehrtSchrittAus (Fragment.einheit p P).einrichtung t c s u plan spur s' →
              PrivatFolge b c s s' := by
            intro u plan himpl haus
            obtain ⟨hplan, hu⟩ := (b.ideal_privat hpriv c s w [plan] u).mp himpl
            have hplanEq := (List.cons.inj hplan).1
            have hakt0 : (b.plan (s.lokal c) 0).aktion = .intern := by
              rw [Befehl.plan_lokal_ruf b hkl]
              rfl
            obtain ⟨hrahmen, hlesen, hsperren, v, fuehrt, hfolge, hnext⟩ := haus
            rw [hplanEq, hakt0] at fuehrt
            generalize spur.aussen = evs at fuehrt
            cases fuehrt with
            | intern =>
                subst hu
                refine ⟨?_, ?_, ?_, ?_⟩
                · rw [hnext]
                  simp only [Befehl.nach, Zustand.lokal, Function.update_self]
                · intro d hd
                  rw [hnext]
                  simp only [Befehl.nach, Zustand.lokal, Function.update_of_ne hd]
                · rw [hnext]
                  rfl
                · rw [hnext]
                  rfl
          exact key _ _ himpl haus


/-- Entry arguments preserve the recorded definitions. -/
theorem eintrittArgumente_funktionen {frame : Rahmen} {types : List (Ty .value)}
    {entry : Rahmen} (h : frame.eintrittArgumente types = some entry) :
    entry.funktionen = frame.funktionen := by
  simp only [Rahmen.eintrittArgumente] at h
  by_cases hnil : types = []
  · rw [if_pos hnil] at h
    cases Option.some.inj h
    rfl
  · rw [if_neg hnil] at h
    by_cases hreg : types.all (· == .ownedRegion) && types.length ≤ frame.arrivalRegions.length
    · rw [if_pos hreg] at h
      cases Option.some.inj h
      rfl
    · rw [if_neg hreg] at h
      cases h

/-- A start preserves the recorded definitions: every exit halts or calls
    through the table-preserving call. -/
theorem auswerten_starte_funktionen {frame : Rahmen} {name : Identifier}
    {live : Nat → Bool} :
    (Befehl.auswerten (.starte name) frame live).funktionen = frame.funktionen := by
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
                rfl
            | some target =>
                dsimp only
                cases hentry : frame.eintrittArgumente target.parameter with
                | none =>
                    dsimp only
                    rfl
                | some entry =>
                    dsimp only
                    show (entry.ruf name target.parameter target.result).funktionen =
                      frame.funktionen
                    have h1 : (entry.ruf name target.parameter target.result).funktionen =
                        entry.funktionen := rahmen_ruf_funktionen entry name target.parameter target.result
                    have h2 : entry.funktionen = frame.funktionen :=
                      eintrittArgumente_funktionen hentry
                    rw [h1, h2]
        | some bad =>
            dsimp only
            rfl
    | some f =>
        dsimp only
        rfl
  · simp only [hnod, not_false, if_true]
    rfl

/-- A top-level head is a definition, a start or the end. -/
theorem topKopf_form {code : List Befehl} {tab : List (Identifier × Nat × Nat)}
    {s : Zustand} {c : Kontext} {b : Befehl}
    (hgut : BesuchtGut code tab (s.lokal c))
    (hfn : (s.lokal c).funktion = none)
    (hkopf : kopf code s c = some b) :
    (∃ name params result globale skip misstAbstieg calls effects,
      b = .definiere name params result globale skip misstAbstieg calls effects) ∨
    (∃ name, b = .starte name) ∨
      b = .ende := by
  have hpc : code[(s.lokal c).pc]? = some b := kopf_an_pc hkopf
  rcases hgut hfn with ⟨hfgut, hbesucht⟩
  rcases hbesucht with ⟨fuel, rest, hrest, hsub⟩ | hende
  · cases fuel with
    | zero =>
        simp only [parseStruktur] at hrest
        have hne : code[(s.lokal c).pc]? ≠ none := by
          rw [hpc]
          exact Option.some_ne_none _
        rw [if_neg hne] at hrest
        cases hrest
    | succ fuel =>
        simp only [parseStruktur, hpc] at hrest
        cases hd : defDaten b with
        | some p =>
            cases p with
            | mk name skip =>
                obtain ⟨params, result, globale, misstAbstieg, ruft, effects, rfl⟩ :=
                  defDaten_ist hd
                exact Or.inl ⟨name, params, result, globale, skip, misstAbstieg,
                  ruft, effects, rfl⟩
        | none =>
            cases hs : istStarte b with
            | true =>
                obtain ⟨n, rfl⟩ := istStarte_ist hs
                exact Or.inr (Or.inl ⟨n, rfl⟩)
            | false =>
                simp only [hd, hs, if_false] at hrest
                cases hrest
  · rw [hende] at hpc
    exact Or.inr (Or.inr (Option.some.inj hpc).symm)

/-- The recorded body equation for a running frame. -/
theorem koerper_find {code : List Befehl} {tab : List (Identifier × Nat × Nat)}
    {s : Zustand} {c : Kontext} {f : Identifier}
    (hgut : RahmenGut code tab (s.lokal c))
    (hnodup : (tab.map fun x => x.1.val).Nodup)
    (hfn : (s.lokal c).funktion = some f)
    (htab : parseStruktur code 0 (code.length + 1) = some tab) :
    ∃ f' start len, (parseStruktur code 0 (code.length + 1)).bind
      (fun t => t.find? fun e => decide (e.1.val = f.val)) = some (f', start, len) ∧
      start ≤ (s.lokal c).pc ∧ (s.lokal c).pc < start + len := by
  obtain ⟨f', start, len, hfind, hlo, hhi⟩ := hgut.2.1 f hfn
  have hmem : (f', start, len) ∈ tab := List.mem_of_find?_eq_some hfind
  have hpred : (fun e : Identifier × Nat × Nat => decide (e.1.val = f.val))
      (f', start, len) = true :=
    List.find?_some (p := fun e : Identifier × Nat × Nat => decide (e.1.val = f.val)) hfind
  have hval : (f', start, len).1.val = f.val := decide_eq_true_eq.mp hpred
  have hfind2 : tab.find? (fun e => decide (e.1.val = f.val)) = some (f', start, len) :=
    tab_find_hit hnodup hmem hval
  simp only [htab, Option.bind_some]
  exact ⟨f', start, len, hfind2, hlo, hhi⟩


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
  obtain ⟨hgut, hfgut, hstapel, hbesucht⟩ := hg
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
    dsimp only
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
                    by_cases hrufhalt : ((⟨frame.pc + 1, frame.temp, frame.lokale,
                        frame.zaehler, frame.obergrenzen, frame.funktion, frame.mass,
                        none⟩ : Fortsetzung) :: frame.fortsetzungen).any
                      (fun k => (k.funktion.map Subtype.val) == some name.val) &&
                      !target.misstAbstieg
                    · simp only [hrufhalt, ite_true]
                      dsimp only
                      exact halt_erhalt _ _ rfl
                    · simp only [hrufhalt, ite_false]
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
    dsimp only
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
    -- case on the start checks
    unfold Befehl.auswerten at hact
    dsimp only at hact
    -- halt leaves preserve everything; prove the component equations per leaf
    have halt_erhalt : ∀ (stopp : Abschluss),
        s'.lokal c = (s.lokal c).halt stopp →
        RahmenVollGut code tab haupt (s'.lokal c) := by
      intro stopp hhalt
      have hpc_eq : (s'.lokal c).pc = (s.lokal c).pc := by rw [hhalt]; rfl
      have hfn_eq : (s'.lokal c).funktion = (s.lokal c).funktion := by rw [hhalt]; rfl
      have hst_eq : (s'.lokal c).fortsetzungen = (s.lokal c).fortsetzungen := by rw [hhalt]; rfl
      have hfg_eq : (s'.lokal c).funktionen = (s.lokal c).funktionen := by rw [hhalt]; rfl
      exact vollGut_gleiche hg hpc_eq hfn_eq hst_eq hfg_eq
    by_cases hnod : ((s.lokal c).funktionen.map fun f => f.name.val).Nodup
    · simp only [hnod, not_true, if_false] at hact
      cases hrek : List.find? (fun f =>
          !f.misstAbstieg && Funktion.rekursiv (s.lokal c).funktionen f)
          (s.lokal c).funktionen with
      | none =>
          cases hbad : List.find? (fun call =>
              !(call.passt (s.lokal c).funktionen))
              ((s.lokal c).funktionen.flatMap Funktion.ruft) with
          | none =>
              dsimp only at hact
              cases hfind : Funktion.finde (s.lokal c).funktionen name with
              | none =>
                  dsimp only at hact
                  exact halt_erhalt _ (by rw [hact]; try dsimp only; rfl)
              | some target =>
                  dsimp only at hact
                  cases hentry : (s.lokal c).eintrittArgumente target.parameter with
                  | none =>
                      dsimp only at hact
                      exact halt_erhalt _ (by rw [hact]; try dsimp only; rfl)
                  | some entry =>
                      dsimp only at hact
                      -- successful entry: push the recorded target frame
                      have hmem_tgt : target ∈ (s.lokal c).funktionen := by
                        simp only [Funktion.finde] at hfind
                        exact List.mem_of_find?_eq_some hfind
                      have hpred_tgt : (fun f => f.name.val == name.val) target = true := by
                        simp only [Funktion.finde] at hfind
                        exact List.find?_some (p := fun f => f.name.val == name.val) hfind
                      have hval_tgt : target.name.val = name.val := beq_iff_eq.mp hpred_tgt
                      have hentry_fg : entry.funktionen = (s.lokal c).funktionen :=
                        eintrittArgumente_funktionen hentry
                      obtain ⟨start, len, htabmem, hadr⟩ := hfgut target hmem_tgt
                      -- the pushed continuation returns to the end
                      have hkont_top : TopKont code
                          ⟨(s.lokal c).pc + 1, (s.lokal c).temp, (s.lokal c).lokale,
                            (s.lokal c).zaehler, (s.lokal c).obergrenzen,
                            (s.lokal c).funktion, (s.lokal c).mass, none⟩ := by
                        refine ⟨?_, ?_⟩
                        · rw [hfn]
                        · exact hende
                      -- ruf internal check
                      by_cases hrufhalt : ((⟨(s.lokal c).pc + 1, (s.lokal c).temp,
                          (s.lokal c).lokale, (s.lokal c).zaehler, (s.lokal c).obergrenzen,
                          (s.lokal c).funktion, (s.lokal c).mass, none⟩ : Fortsetzung) ::
                          (s.lokal c).fortsetzungen).any
                        (fun k => (k.funktion.map Subtype.val) == some name.val) &&
                        !target.misstAbstieg
                      · -- recursion guard halts
                        simp only [hrufhalt, ite_true] at hact
                        dsimp only at hact
                        exact halt_erhalt _ (by rw [hact]; try dsimp only; rfl)
                      · simp only [hrufhalt, ite_false] at hact
                        dsimp only at hact
                        -- new frame components from the pushed call
                        have hnew_pc : (s'.lokal c).pc = target.adresse := by
                          rw [hact]
                          rfl
                        have hnew_fn : (s'.lokal c).funktion = some name := by
                          rw [hact]
                          rfl
                        have hnew_st : (s'.lokal c).fortsetzungen =
                            (⟨(s.lokal c).pc + 1, (s.lokal c).temp,
                              (s.lokal c).lokale, (s.lokal c).zaehler,
                              (s.lokal c).obergrenzen, (s.lokal c).funktion,
                              (s.lokal c).mass, none⟩ : Fortsetzung) ::
                            (s.lokal c).fortsetzungen := by
                          rw [hact]
                          rfl
                        have hnew_fg : (s'.lokal c).funktionen = (s.lokal c).funktionen := by
                          have h1 : (entry.ruf name target.parameter target.result).funktionen =
                              entry.funktionen :=
                            rahmen_ruf_funktionen entry name target.parameter target.result
                          have h2 : entry.funktionen = (s.lokal c).funktionen :=
                            eintrittArgumente_funktionen hentry
                          have h3 : (s'.lokal c).funktionen =
                              (entry.ruf name target.parameter target.result).funktionen := by
                            rw [hact]
                            rfl
                          rw [h3, h1, h2]
                        -- body nonempty gives positive length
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
                            simp only [koerperVon]
                            rw [htab]
                            simp only [Option.bind_some]
                            -- take len has length ≤ len
                            exact List.length_take_le _ _
                          omega
                        have hfind_eq : tab.find? (fun e => decide (e.1.val = name.val)) =
                            some (target.name, start, len) := by
                          have hval2 : (target.name, start, len).1.val = name.val := by
                            show target.name.val = name.val
                            exact hval_tgt
                          exact tab_find_hit hnodup htabmem hval2
                        refine ⟨?_, ?_, ?_, ?_⟩
                        · refine ⟨?_, ?_, ?_⟩
                          · intro hnone
                            -- new funktion is some name
                            have hfn_new : (s'.lokal c).funktion = some name := hnew_fn
                            rw [hfn_new] at hnone
                            cases hnone
                          · intro f hf
                            have hf2 : (s'.lokal c).funktion = some name := hnew_fn
                            rw [hf2] at hf
                            cases Option.some.inj hf
                            have hpc2 : (s'.lokal c).pc = start := hnew_pc.trans hadr
                            refine ⟨target.name, start, len, ?_, ?_, ?_⟩
                            · exact hfind_eq
                            · rw [hpc2]
                            · rw [hpc2]
                              omega
                          · -- stack length 1 + 1
                            have hstlen : (s'.lokal c).fortsetzungen.length = 2 := by
                              rw [hnew_eq]
                              simp only [List.length_cons]
                              have : (s.lokal c).fortsetzungen = [] := hgut.1 hfn
                              rw [this]
                              rfl
                            omega
                        · -- definitions preserved through entry and call
                          rw [hnew_fg]
                          exact hfgut
                        · -- stack shape by target name
                          by_cases htn : name.val = haupt.val
                          · left
                            refine ⟨htn, ?_⟩
                            have hsteq : (s'.lokal c).fortsetzungen =
                                [⟨(s.lokal c).pc + 1, (s.lokal c).temp, (s.lokal c).lokale,
                                  (s.lokal c).zaehler, (s.lokal c).obergrenzen,
                                  (s.lokal c).funktion, (s.lokal c).mass, none⟩] := by
                              rw [hnew_st]
                              have hnil : (s.lokal c).fortsetzungen = [] := hgut.1 hfn
                              rw [hnil]
                            rw [hsteq]
                            exact ⟨_, rfl, hkont_top⟩
                          · right
                            refine ⟨htn, ?_⟩
                            left
                            have hsteq : (s'.lokal c).fortsetzungen =
                                [⟨(s.lokal c).pc + 1, (s.lokal c).temp, (s.lokal c).lokale,
                                  (s.lokal c).zaehler, (s.lokal c).obergrenzen,
                                  (s.lokal c).funktion, (s.lokal c).mass, none⟩] := by
                              rw [hnew_st]
                              have hnil : (s.lokal c).fortsetzungen = [] := hgut.1 hfn
                              rw [hnil]
                            rw [hsteq]
                            exact ⟨_, rfl, hkont_top⟩
                        · intro hnone
                          have hfn_new : (s'.lokal c).funktion = some name := hnew_fn
                          rw [hfn_new] at hnone
                          cases hnone
          | some bad =>
              dsimp only at hact
              exact halt_erhalt _ (by rw [hact]; try dsimp only; rfl)
      | some f =>
          exact halt_erhalt _ (by rw [hact]; try dsimp only; rfl)
    · simp only [hnod, not_false, if_true] at hact
      exact halt_erhalt _ (by rw [hact]; try dsimp only; rfl)
  · -- end step halts in place
    have hpc_eq : (s'.lokal c).pc = (s.lokal c).pc := by rw [hact]; rfl
    have hfn_eq : (s'.lokal c).funktion = (s.lokal c).funktion := by rw [hact]; rfl
    have hst_eq : (s'.lokal c).fortsetzungen = (s.lokal c).fortsetzungen := by rw [hact]; rfl
    have hfg_eq : (s'.lokal c).funktionen = (s.lokal c).funktionen := by rw [hact]; rfl
    exact vollGut_gleiche hg hpc_eq hfn_eq hst_eq hfg_eq

end Gabbro.Core.Annahme.Klausel.Wirkung
