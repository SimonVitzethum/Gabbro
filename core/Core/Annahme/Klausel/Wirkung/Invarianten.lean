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
  rw [hs, hspur, hs'] at htakt
  cases htakt with
  | wartet label _ => exact nomatch label
  | schritt _ hstep =>
      cases hstep with
      | schritt himpl =>
          cases himpl with
          | kontext _ _ regel aus =>
              obtain ⟨i, hi, himpl⟩ := regel
              have hi' : kopf p.code s c = some i := hi
              rw [hkopf] at hi'
              cases Option.some.inj hi'
              subst i
              have hsys : ((Fragment.einheit p P).system.regel b) =
                  (b.form.mitStapelgrenze none).regel := rfl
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
              obtain ⟨_, _, _, _, _, fuehrt, _, hnext⟩ := aus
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
  | ruht => simp only [hs] at h
  | laeuft =>
      simp only [hs] at h
      cases hr : (s.lokal c).rueckgabe with
      | some _ => simp only [hr] at h
      | none =>
          simp only [hr] at h
          cases hstop : (s.lokal c).stopp.isNone with
          | false => simp only [hstop, Bool.false_eq_true, if_false] at h
          | true => simp only [hstop, if_true] at h; exact h
  | beendet _ => simp only [hs] at h

/-- The head position lies inside the code. -/
theorem pc_im_code {code : List Befehl} {s : Zustand} {c : Kontext} {b : Befehl}
    (h : kopf code s c = some b) : (s.lokal c).pc < code.length := by
  obtain ⟨hlt, _⟩ := getElem?_eq_some_iff.mp (kopf_an_pc h)
  exact hlt

/-- A straight-line instruction has a local or call class. -/
theorem geradlinig_klasse {b : Befehl} (h : geradlinig b = true) :
    b.klasse = .lokal ∨ b.klasse = .ruf := by
  cases b with
  | literal _ _ => exact Or.inl rfl
  | binaer _ _ => exact Or.inl rfl
  | binden _ _ => exact Or.inl rfl
  | wahrheitswert _ _ => exact Or.inl rfl
  | lesen _ _ => exact Or.inl rfl
  | negativ _ _ => exact Or.inl rfl
  | negieren _ => exact Or.inl rfl
  | verneinen _ => exact Or.inl rfl
  | teilen _ => exact Or.inl rfl
  | vergleichen _ _ => exact Or.inl rfl
  | springeWenn _ _ _ => by rw [show geradlinig (Befehl.springeWenn _ _ _) = false from rfl] at h; cases h
  | zuweisen _ _ _ => exact Or.inl rfl
  | zurueck _ _ => exact Or.inl rfl
  | springe _ => by rw [show geradlinig (Befehl.springe _) = false from rfl] at h; cases h
  | blockEnde _ => exact Or.inl rfl
  | bindeWert _ _ _ => exact Or.inl rfl
  | definiere _ _ _ _ _ _ _ _ => by rw [show geradlinig (Befehl.definiere _ _ _ _ _ _ _ _) = false from rfl] at h; cases h
  | rufe _ _ _ => exact Or.inr rfl
  | rueckVoid => exact Or.inl rfl
  | pruefeMass _ => by rw [show geradlinig (Befehl.pruefeMass _) = false from rfl] at h; cases h
  | setzePasszahl _ _ => by rw [show geradlinig (Befehl.setzePasszahl _ _) = false from rfl] at h; cases h
  | whileTest _ _ _ => by rw [show geradlinig (Befehl.whileTest _ _ _) = false from rfl] at h; cases h
  | forAnfang _ _ _ _ _ => by rw [show geradlinig (Befehl.forAnfang _ _ _ _ _) = false from rfl] at h; cases h
  | forTest _ _ => by rw [show geradlinig (Befehl.forTest _ _) = false from rfl] at h; cases h
  | forNaechster _ _ => by rw [show geradlinig (Befehl.forNaechster _ _) = false from rfl] at h; cases h
  | zurueckSprung _ => by rw [show geradlinig (Befehl.zurueckSprung _) = false from rfl] at h; cases h
  | starte _ => by rw [show geradlinig (Befehl.starte _) = false from rfl] at h; cases h
  | ende => by rw [show geradlinig (Befehl.ende) = false from rfl] at h; cases h
  | baueArray _ _ _ => by rw [show geradlinig (Befehl.baueArray _ _ _) = false from rfl] at h; cases h
  | liesArray _ _ _ => by rw [show geradlinig (Befehl.liesArray _ _ _) = false from rfl] at h; cases h
  | baueTupel _ _ => by rw [show geradlinig (Befehl.baueTupel _ _) = false from rfl] at h; cases h
  | liesTupelfeld _ _ _ => by rw [show geradlinig (Befehl.liesTupelfeld _ _ _) = false from rfl] at h; cases h
  | bindeTupel _ _ _ => by rw [show geradlinig (Befehl.bindeTupel _ _ _) = false from rfl] at h; cases h
  | definiereRecord _ _ _ => by rw [show geradlinig (Befehl.definiereRecord _ _ _) = false from rfl] at h; cases h
  | baueRecord _ _ _ _ _ => by rw [show geradlinig (Befehl.baueRecord _ _ _ _ _) = false from rfl] at h; cases h
  | liesRecordFeld _ _ _ _ _ => by rw [show geradlinig (Befehl.liesRecordFeld _ _ _ _ _) = false from rfl] at h; cases h
  | setzeRecordFeld _ _ _ _ _ _ => by rw [show geradlinig (Befehl.setzeRecordFeld _ _ _ _ _ _) = false from rfl] at h; cases h
  | definiereVariante _ _ _ => by rw [show geradlinig (Befehl.definiereVariante _ _ _) = false from rfl] at h; cases h
  | baueVariante _ _ _ _ _ => by rw [show geradlinig (Befehl.baueVariante _ _ _ _ _) = false from rfl] at h; cases h
  | waehleVariante _ _ _ _ _ => by rw [show geradlinig (Befehl.waehleVariante _ _ _ _ _) = false from rfl] at h; cases h
  | textLiteral _ _ => by rw [show geradlinig (Befehl.textLiteral _ _) = false from rfl] at h; cases h
  | textConcat _ _ _ => by rw [show geradlinig (Befehl.textConcat _ _ _) = false from rfl] at h; cases h
  | textIndex _ _ => by rw [show geradlinig (Befehl.textIndex _ _) = false from rfl] at h; cases h
  | substring _ _ => by rw [show geradlinig (Befehl.substring _ _) = false from rfl] at h; cases h
  | textLength _ _ => by rw [show geradlinig (Befehl.textLength _ _) = false from rfl] at h; cases h
  | definiereTraeger _ _ _ _ => by rw [show geradlinig (Befehl.definiereTraeger _ _ _ _) = false from rfl] at h; cases h
  | optionIstBesetzt _ _ => by rw [show geradlinig (Befehl.optionIstBesetzt _ _) = false from rfl] at h; cases h
  | definiereEffektgruppe _ => by rw [show geradlinig (Befehl.definiereEffektgruppe _) = false from rfl] at h; cases h
  | waehleUmgebung _ _ _ => by rw [show geradlinig (Befehl.waehleUmgebung _ _ _) = false from rfl] at h; cases h
  | bindeRegion _ _ => by rw [show geradlinig (Befehl.bindeRegion _ _) = false from rfl] at h; cases h
  | zugriff _ => by rw [show geradlinig (Befehl.zugriff _) = false from rfl] at h; cases h
  | faden _ => by rw [show geradlinig (Befehl.faden _) = false from rfl] at h; cases h
  | aussen _ => by rw [show geradlinig (Befehl.aussen _) = false from rfl] at h; cases h
  | maskiere _ _ => by rw [show geradlinig (Befehl.maskiere _ _) = false from rfl] at h; cases h
  | prioritaet _ => by rw [show geradlinig (Befehl.prioritaet _) = false from rfl] at h; cases h
  | sendeUnterbrechung _ _ => by rw [show geradlinig (Befehl.sendeUnterbrechung _ _) = false from rfl] at h; cases h
  | leiteLeitung _ _ _ => by rw [show geradlinig (Befehl.leiteLeitung _ _ _) = false from rfl] at h; cases h
  | emit _ _ => by rw [show geradlinig (Befehl.emit _ _) = false from rfl] at h; cases h
  | release _ _ _ _ _ => by rw [show geradlinig (Befehl.release _ _ _ _ _) = false from rfl] at h; cases h

/-- A straight-line instruction is private. -/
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
      · have hdec : (fun x => decide (x.1.val = f.val)) hd = true := by
          simp only [hhd, decide_true]
        have heq : hd = e := by
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · rfl
          · have hdup : hd.1.val ∈ tl.map (fun x => x.1.val) := by
              have := List.mem_map.mpr ⟨e, hmem', rfl⟩
              simp only [hval, hhd] at this ⊢
              exact this
            exact ((List.nodup_cons.mp hnodup).1 hdup).elim
        subst heq
        simp only [List.find?_cons, hdec, ite_true]
      · have hdec : (fun x => decide (x.1.val = f.val)) hd = false := by
          simp only [Bool.not_eq_true] at hhd ⊢
          intro hcon
          exact hhd (of_decide_eq_true hcon)
        have hmem' : e ∈ tl := by
          rcases List.mem_cons.mp hmem with rfl | h
          · simp only [hval] at hhd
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
