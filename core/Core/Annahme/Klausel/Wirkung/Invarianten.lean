module

public import Core.Annahme.Klausel.Wirkung.Pruefer
public import Core.Maschine.Schritte

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Wirkung

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine

/-- The effect of a private machine step: only the acting frame changes, by
    evaluation of the head instruction; authority, status and every other
    frame are preserved. -/
structure PrivatFolge (b : Befehl) (c : Kontext) (s s' : Zustand) : Prop where
  acting : s'.lokal c = b.auswerten (s.lokal c) s.regionLive
  andere : ∀ d, d ≠ c → s'.lokal d = s.lokal d
  buchung : s'.buchung = s.buchung
  status : s'.status = s.status

/-- A context step with a local or call head is the frame transfer of that
    instruction. The system rule at the empty stack bound is the plain form
    rule, the plan carries the internal action, and the protocol step keeps
    the form successor. -/
theorem privatSchritt {p : Fragment} {P : Katalog.Plattform} {ρ : Lauf (Fragment.einheit p P)}
    {t : Nat} {c : Kontext} {w : PUnit} {spur : SchrittSpur Zelle Int}
    {s s' : Zustand} {b : Befehl}
    (hkopf : kopf p.code s c = some b)
    (hkl : b.klasse = .lokal ∨ b.klasse = .ruf)
    (hs : ρ.zeit.zustand t = some s)
    (hspur : ρ.zeit.spur t = some (SchrittWahl.kontext c w, spur))
    (hs' : ρ.zeit.zustand (t + 1) = some s') :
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
      | schritt himpl =>
          cases himpl with
          | kontext _ _ regel aus =>
              obtain ⟨i, hi, himpl⟩ := regel
              have hsys : ((Fragment.einheit p P).system.regel b) =
                  (b.form.mitStapelgrenze none).regel := rfl
              have hi' : kopf p.code s c = some i := by
                have hsys' : (Fragment.einheit p P).system =
                    system p.code (Schrankendaten.leer (L := Nat) (Lok := Rahmen)).stapel := rfl
                rw [hsys'] at hi
                exact hi
              rw [hkopf] at hi'
              cases Option.some.inj hi'
              subst i
              rw [hsys] at himpl
              have hbound : (b.form.mitStapelgrenze none) = b.form := rfl
              rw [hbound] at himpl
              have himpl' : b.impl c s w [plan] u := himpl
              have hpriv : b.Privat := hkl.elim Or.inl (fun h => Or.inr (Or.inl h))
              obtain ⟨hplan, hu⟩ := (b.impl_privat hpriv c s w [plan] u).mp himpl'
              have hplanEq : plan = b.plan (s.lokal c) 0 := (List.cons.inj hplan).1
              have hakt : plan.aktion = .intern := by
                rw [hplanEq, plan_lokal_ruf hkl]
                rfl
              obtain ⟨hrahmen, hlesen, hsperren, v, fuehrt, hfolge, hnext⟩ := aus
              rw [hakt] at fuehrt
              cases fuehrt with
              | intern =>
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · have : s'.lokal c = u.lokal c := by rw [hnext]
                    rw [this, hu]
                    rfl
                  · intro d hd
                    have : s'.lokal d = u.lokal d := by rw [hnext]
                    rw [this, hu]
                    exact Function.update_of_ne hd _ _
                  · have : s'.buchung = u.buchung := by rw [hnext]
                    rw [this, hu]
                    rfl
                  · have : s'.status = u.status := by rw [hnext]
                    rw [this, hu]
                    rfl

/-- The head instruction determines the code position. -/
theorem kopf_an_pc {code : List Befehl} {s : Zustand} {c : Kontext} {b : Befehl}
    (h : kopf code s c = some b) : code[(s.lokal c).pc]? = some b := by
  simp only [kopf] at h
  cases hs : s.status c with
  | ruht => simp only [hs] at h; exact nomatch h
  | laeuft =>
      simp only [hs] at h
      cases hr : (s.lokal c).rueckgabe with
      | some val => simp only [hr] at h; exact nomatch h
      | none =>
          simp only [hr] at h
          cases hstop : (s.lokal c).stopp.isNone with
          | false => simp only [hstop, Bool.false_eq_true, if_false] at h; exact nomatch h
          | true => simp only [hstop, if_true] at h; exact h
  | beendet aus => simp only [hs] at h; exact nomatch h

/-- The head position lies inside the code. -/
theorem pc_im_code {code : List Befehl} {s : Zustand} {c : Kontext} {b : Befehl}
    (h : kopf code s c = some b) : (s.lokal c).pc < code.length := by
  obtain ⟨hlt, _⟩ := getElem?_eq_some_iff.mp (kopf_an_pc h)
  exact hlt

/-- A straight-line instruction has a local or call class. -/
theorem geradlinig_klasse {b : Befehl} (h : geradlinig b = true) :
    b.klasse = .lokal ∨ b.klasse = .ruf := by
  cases b with
  | literal v1 v2 => exact Or.inl rfl
  | binaer v1 v2 => exact Or.inl rfl
  | binden v1 v2 => exact Or.inl rfl
  | wahrheitswert v1 v2 => exact Or.inl rfl
  | lesen v1 v2 => exact Or.inl rfl
  | negativ v1 v2 => exact Or.inl rfl
  | negieren v1 => exact Or.inl rfl
  | verneinen v1 => exact Or.inl rfl
  | teilen v1 => exact Or.inl rfl
  | vergleichen v1 v2 => exact Or.inl rfl
  | springeWenn v1 v2 v3 =>
      rw [show geradlinig (Befehl.springeWenn v1 v2 v3) = false from rfl] at h; cases h
  | zuweisen v1 v2 v3 => exact Or.inl rfl
  | zurueck v1 v2 => exact Or.inl rfl
  | springe v1 =>
      rw [show geradlinig (Befehl.springe v1) = false from rfl] at h; cases h
  | blockEnde v1 => exact Or.inl rfl
  | bindeWert v1 v2 v3 => exact Or.inl rfl
  | definiere v1 v2 v3 v4 v5 v6 v7 v8 =>
      rw [show geradlinig (Befehl.definiere v1 v2 v3 v4 v5 v6 v7 v8) = false from rfl] at h; cases h
  | rufe v1 v2 v3 => exact Or.inr rfl
  | rueckVoid => exact Or.inl rfl
  | pruefeMass v1 =>
      rw [show geradlinig (Befehl.pruefeMass v1) = false from rfl] at h; cases h
  | setzePasszahl v1 v2 =>
      rw [show geradlinig (Befehl.setzePasszahl v1 v2) = false from rfl] at h; cases h
  | whileTest v1 v2 v3 =>
      rw [show geradlinig (Befehl.whileTest v1 v2 v3) = false from rfl] at h; cases h
  | forAnfang v1 v2 v3 v4 v5 v6 =>
      rw [show geradlinig (Befehl.forAnfang v1 v2 v3 v4 v5 v6) = false from rfl] at h; cases h
  | forTest v1 v2 =>
      rw [show geradlinig (Befehl.forTest v1 v2) = false from rfl] at h; cases h
  | forNaechster v1 v2 =>
      rw [show geradlinig (Befehl.forNaechster v1 v2) = false from rfl] at h; cases h
  | zurueckSprung v1 =>
      rw [show geradlinig (Befehl.zurueckSprung v1) = false from rfl] at h; cases h
  | starte v1 =>
      rw [show geradlinig (Befehl.starte v1) = false from rfl] at h; cases h
  | ende =>
      rw [show geradlinig (Befehl.ende) = false from rfl] at h; cases h
  | baueArray v1 v2 v3 =>
      rw [show geradlinig (Befehl.baueArray v1 v2 v3) = false from rfl] at h; cases h
  | liesArray v1 v2 v3 =>
      rw [show geradlinig (Befehl.liesArray v1 v2 v3) = false from rfl] at h; cases h
  | baueTupel v1 v2 =>
      rw [show geradlinig (Befehl.baueTupel v1 v2) = false from rfl] at h; cases h
  | liesTupelfeld v1 v2 v3 =>
      rw [show geradlinig (Befehl.liesTupelfeld v1 v2 v3) = false from rfl] at h; cases h
  | bindeTupel v1 v2 v3 =>
      rw [show geradlinig (Befehl.bindeTupel v1 v2 v3) = false from rfl] at h; cases h
  | definiereRecord v1 v2 v3 =>
      rw [show geradlinig (Befehl.definiereRecord v1 v2 v3) = false from rfl] at h; cases h
  | baueRecord v1 v2 v3 v4 v5 =>
      rw [show geradlinig (Befehl.baueRecord v1 v2 v3 v4 v5) = false from rfl] at h; cases h
  | liesRecordFeld v1 v2 v3 v4 v5 =>
      rw [show geradlinig (Befehl.liesRecordFeld v1 v2 v3 v4 v5) = false from rfl] at h; cases h
  | setzeRecordFeld v1 v2 v3 v4 v5 v6 =>
      rw [show geradlinig (Befehl.setzeRecordFeld v1 v2 v3 v4 v5 v6) = false from rfl] at h; cases h
  | definiereVariante v1 v2 v3 =>
      rw [show geradlinig (Befehl.definiereVariante v1 v2 v3) = false from rfl] at h; cases h
  | baueVariante v1 v2 v3 v4 v5 =>
      rw [show geradlinig (Befehl.baueVariante v1 v2 v3 v4 v5) = false from rfl] at h; cases h
  | waehleVariante v1 v2 v3 v4 v5 =>
      rw [show geradlinig (Befehl.waehleVariante v1 v2 v3 v4 v5) = false from rfl] at h; cases h
  | textLiteral v1 v2 =>
      rw [show geradlinig (Befehl.textLiteral v1 v2) = false from rfl] at h; cases h
  | textConcat v1 v2 v3 =>
      rw [show geradlinig (Befehl.textConcat v1 v2 v3) = false from rfl] at h; cases h
  | textIndex v1 v2 =>
      rw [show geradlinig (Befehl.textIndex v1 v2) = false from rfl] at h; cases h
  | substring v1 v2 =>
      rw [show geradlinig (Befehl.substring v1 v2) = false from rfl] at h; cases h
  | textLength v1 v2 =>
      rw [show geradlinig (Befehl.textLength v1 v2) = false from rfl] at h; cases h
  | definiereTraeger v1 v2 v3 v4 =>
      rw [show geradlinig (Befehl.definiereTraeger v1 v2 v3 v4) = false from rfl] at h; cases h
  | optionIstBesetzt v1 v2 =>
      rw [show geradlinig (Befehl.optionIstBesetzt v1 v2) = false from rfl] at h; cases h
  | definiereEffektgruppe v1 =>
      rw [show geradlinig (Befehl.definiereEffektgruppe v1) = false from rfl] at h; cases h
  | waehleUmgebung v1 v2 v3 =>
      rw [show geradlinig (Befehl.waehleUmgebung v1 v2 v3) = false from rfl] at h; cases h
  | bindeRegion v1 v2 =>
      rw [show geradlinig (Befehl.bindeRegion v1 v2) = false from rfl] at h; cases h
  | zugriff v1 =>
      rw [show geradlinig (Befehl.zugriff v1) = false from rfl] at h; cases h
  | faden v1 =>
      rw [show geradlinig (Befehl.faden v1) = false from rfl] at h; cases h
  | aussen v1 =>
      rw [show geradlinig (Befehl.aussen v1) = false from rfl] at h; cases h
  | maskiere v1 v2 =>
      rw [show geradlinig (Befehl.maskiere v1 v2) = false from rfl] at h; cases h
  | prioritaet v1 =>
      rw [show geradlinig (Befehl.prioritaet v1) = false from rfl] at h; cases h
  | sendeUnterbrechung v1 v2 =>
      rw [show geradlinig (Befehl.sendeUnterbrechung v1 v2) = false from rfl] at h; cases h
  | leiteLeitung v1 v2 v3 =>
      rw [show geradlinig (Befehl.leiteLeitung v1 v2 v3) = false from rfl] at h; cases h
  | emit v1 v2 =>
      rw [show geradlinig (Befehl.emit v1 v2) = false from rfl] at h; cases h
  | release v1 v2 v3 v4 v5 =>
      rw [show geradlinig (Befehl.release v1 v2 v3 v4 v5) = false from rfl] at h; cases h


theorem geradlinig_privat {b : Befehl} (h : geradlinig b = true) : b.Privat :=
  (geradlinig_klasse h).elim Or.inl (fun h => Or.inr (Or.inl h))

/-- The static table lookup finds the recorded entry: unique names identify it. -/
theorem tab_find_hit {tab : List (Identifier × Nat × Nat)}
    {e : Identifier × Nat × Nat} {f : Identifier}
    (hnodup : (tab.map (fun x => x.1.val)).Nodup)
    (hmem : e ∈ tab) (hval : e.1.val = f.val) :
    tab.find? (fun x => decide (x.1.val = f.val)) = some e := by
  induction tab with
  | nil => cases hmem
  | cons hd tl ih =>
      by_cases hhd : hd.1.val = f.val
      · have hdec : (fun x => decide (x.1.val = f.val)) hd = true :=
          decide_eq_true hhd
        have heq : hd = e := by
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · rfl
          · have hmm : e.1.val ∈ tl.map (fun x => x.1.val) :=
              List.mem_map.mpr ⟨e, hmem', rfl⟩
            rw [hval] at hmm
            rw [← hhd] at hmm
            exact ((List.nodup_cons.mp hnodup).1 hmm).elim
        subst heq
        simp only [List.find?_cons, hdec, ite_true]
      · have hdec : (fun x => decide (x.1.val = f.val)) hd = false :=
          decide_eq_false hhd
        have hmem' : e ∈ tl := by
          rcases List.mem_cons.mp hmem with rfl | h
          · exact (hhd hval).elim
          · exact h
        have hnodup' : (tl.map (fun x => x.1.val)).Nodup :=
          (List.nodup_cons.mp hnodup).2
        simp only [List.find?_cons, hdec, ite_false]
        exact ih hnodup' hmem'

/-- The head instruction inside a recorded body range lies in that body slice. -/
theorem koerper_mem {code : List Befehl} {f f' : Identifier} {start len pc : Nat}
    {b : Befehl}
    (hfind : (parseStruktur code 0 (code.length + 1)).bind
        (fun tab => tab.find? fun e => decide (e.1.val = f.val)) = some (f', start, len))
    (hpc : code[pc]? = some b) (hlo : start ≤ pc) (hhi : pc < start + len) :
    b ∈ koerperVon code f := by
  unfold koerperVon
  rw [hfind]
  have h1 : (code.drop start)[pc - start]? = some b := by
    rw [List.getElem?_drop]
    have hpc' : start + (pc - start) = pc := Nat.add_sub_cancel' hlo
    rw [hpc']
    exact hpc
  have h2 : pc - start < len := by omega
  have h3 : ((code.drop start).take len)[pc - start]? = some b := by
    rw [List.getElem?_take_of_lt h2]
    exact h1
  exact List.mem_of_getElem? h3

/-- Good frames: top-level frames keep an empty stack; running frames stay in
    their recorded body with a shallow stack. Independent of status and stop,
    so crashes, answers and deliveries preserve it. -/
def RahmenGut (code : List Befehl) (tab : List (Identifier × Nat × Nat))
    (frame : Rahmen) : Prop :=
  (frame.funktion = none → frame.fortsetzungen = []) ∧
  (∀ f, frame.funktion = some f →
    ∃ f' start len,
      tab.find? (fun e => decide (e.1.val = f.val)) = some (f', start, len) ∧
      start ≤ frame.pc ∧ frame.pc < start + len) ∧
  frame.fortsetzungen.length ≤ 2

/-- Every frame of the state is good. -/
def ZustandGut (code : List Befehl) (tab : List (Identifier × Nat × Nat))
    (s : Zustand) : Prop :=
  ∀ c, RahmenGut code tab (s.lokal c)

/-- Goodness over an optional state: a failed load holds vacuously. -/
def ZustandGutOpt (code : List Befehl) (tab : List (Identifier × Nat × Nat))
    (s : Option Zustand) : Prop :=
  match s with
  | none => True
  | some s => ZustandGut code tab s

end Gabbro.Core.Annahme.Klausel.Wirkung
