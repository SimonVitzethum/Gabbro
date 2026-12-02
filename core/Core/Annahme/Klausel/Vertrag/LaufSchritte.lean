module

public import Core.Annahme.Klausel.Vertrag.LaufWerte
public import Core.Annahme.Klausel.Vc.TermSound
public import Core.Ast.Semantik.Elaborierung
public import Core.Ast.Semantik.Runtime.Regeln
public import Core.Ast.Semantik.Runtime.Frame
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypRuf
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.FunktionsEintritt
public import Core.Maschine.Schritte

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Vertrag

open Gabbro.Core
open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme.Klausel
open Vc

/-- The elaborated unit runs without a stack bound: the system rule of an
    instruction is the rule of its form with the empty bound. -/
theorem programmRegelStapel (u : Ast.Unit) (P : Katalog.Plattform) (b : Befehl) :
    ((programm u).einheit P).system.regel b =
      (b.form.mitStapelgrenze none).regel := by
  rfl

/-- A `rufe` instruction is frame-only with call class. -/
theorem rufe_privat (name : Identifier) (args : List (Ty .value)) (bind : Option (Ty .value)) :
    (Befehl.rufe name args bind).Privat :=
  Or.inr (Or.inl rfl)

/-- A return instruction is frame-only with local class. -/
theorem rueck_privat (b : Befehl)
    (hb : b = .rueckVoid ∨ ∃ quelle ziel, b = .zurueck quelle ziel) : b.Privat := by
  rcases hb with rfl | ⟨_, _, rfl⟩
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- The ideal step of a call carries the internal plan and the frame transfer
    of the bounded form. -/
theorem idealBeschraenktRuf (F : Schrittform) (hklasse : F.klasse = .ruf)
    (c : Maschine.Kontext) (s : Maschine.Zustand Nat Zelle Int Nat Rahmen PUnit.{1}) (w : PUnit.{1})
    (plan : Maschine.SchrittPlan Nat Zelle Int PUnit.{1})
    (si : Maschine.Zustand Nat Zelle Int Nat Rahmen PUnit.{1})
    (h : (F.mitStapelgrenze none).ideal c s w [plan] si) :
    plan = Semantik.plan ∧ si = (F.mitStapelgrenze none).nach c s 0 := by
  have hpriv : (F.mitStapelgrenze none).klasse = .ruf := by
    simp only [Schrittform.mitStapelgrenze, hklasse]
  obtain ⟨hplan, hsi⟩ := (Schrittform.ideal_privat _ (Or.inr (Or.inl hpriv)) c s w [plan] si).mp h
  have hform : (F.mitStapelgrenze none).plan (s.lokal c) 0 = Semantik.plan := by
    simp only [Schrittform.plan, hpriv, Wirkungsklasse.plan]
  rw [hform] at hplan
  simp only [List.cons.injEq] at hplan
  obtain ⟨rfl, _⟩ := hplan
  exact ⟨rfl, hsi⟩

/-- The ideal step of a return carries the internal plan and the frame transfer
    of the bounded form. -/
theorem idealBeschraenktRueck (F : Schrittform) (hklasse : F.klasse = .lokal)
    (c : Maschine.Kontext) (s : Maschine.Zustand Nat Zelle Int Nat Rahmen PUnit.{1}) (w : PUnit.{1})
    (plan : Maschine.SchrittPlan Nat Zelle Int PUnit.{1})
    (si : Maschine.Zustand Nat Zelle Int Nat Rahmen PUnit.{1})
    (h : (F.mitStapelgrenze none).ideal c s w [plan] si) :
    plan = Semantik.plan ∧ si = (F.mitStapelgrenze none).nach c s 0 := by
  have hpriv : (F.mitStapelgrenze none).klasse = .lokal := by
    simp only [Schrittform.mitStapelgrenze, hklasse]
  obtain ⟨hplan, hsi⟩ := (Schrittform.ideal_privat _ (Or.inl hpriv) c s w [plan] si).mp h
  have hform : (F.mitStapelgrenze none).plan (s.lokal c) 0 = Semantik.plan := by
    simp only [Schrittform.plan, hpriv, Wirkungsklasse.plan]
  rw [hform] at hplan
  simp only [List.cons.injEq] at hplan
  obtain ⟨rfl, _⟩ := hplan
  exact ⟨rfl, hsi⟩

/-- The bounded transfer at the empty bound is the plain form transfer. -/
theorem uebertragOhneStapelgrenze (F : Schrittform) (r : Rahmen) (live : Nat → Bool) (v : Int) :
    (F.mitStapelgrenze none).uebertrag r live v = F.uebertrag r live v := by
  rfl

/-- From the ideal call step to the pushed frame: the acting frame of the form
    state is the call transfer. -/
theorem rufeEintritt
    (s : Maschine.Zustand Nat Zelle Int Nat Rahmen PUnit.{1})
    (c : Maschine.Kontext) (w : PUnit.{1})
    (plan : Maschine.SchrittPlan Nat Zelle Int PUnit.{1})
    (si : Maschine.Zustand Nat Zelle Int Nat Rahmen PUnit.{1})
    (name : Identifier) (args : List (Ty .value)) (bind : Option (Ty .value))
    (hideal : ((Befehl.rufe name args bind).form.mitStapelgrenze none).ideal
      c s w [plan] si) :
    (si.lokal c) = ((s.lokal c).ruf name args bind) := by
  have hklasse : (Befehl.rufe name args bind).form.klasse = .ruf := rfl
  obtain ⟨_, hsi⟩ := idealBeschraenktRuf _ hklasse c s w plan si hideal
  have hbound : Schrittform.nach ((Befehl.rufe name args bind).form.mitStapelgrenze none) c s 0 =
      (Befehl.rufe name args bind).form.nach c s 0 := by
    simp only [Schrittform.nach, uebertragOhneStapelgrenze]
  have hform : (Befehl.rufe name args bind).form.nach c s 0 =
      Befehl.nach (Befehl.rufe name args bind) c s :=
    Befehl.nach_form _ (rufe_privat name args bind) c s 0
  have hnach : (Schrittform.nach ((Befehl.rufe name args bind).form.mitStapelgrenze none) c s 0).lokal c =
      ((s.lokal c).ruf name args bind) := by
    rw [hbound, hform]
    simp only [Befehl.nach, Function.update_self, Befehl.auswerten]
  rw [hsi]
  exact hnach

/-- The machine part of a call step is the identity on frames: the internal
    plan runs the form state unchanged. -/
theorem ausfuehrungRufForm
    (e : Maschine.Einrichtung Nat Zelle Int Nat Rahmen PUnit.{1} PUnit.{1})
    (t : Nat) (c : Maschine.Kontext)
    (s si : Maschine.Zustand Nat Zelle Int Nat Rahmen PUnit.{1})
    (plan : Maschine.SchrittPlan Nat Zelle Int PUnit.{1})
    (hplan : plan = Semantik.plan)
    (spur : Maschine.SchrittSpur Zelle Int)
    (s' : Maschine.Zustand Nat Zelle Int Nat Rahmen PUnit.{1})
    (haus : Maschine.FuehrtSchrittAus e t c s si plan spur s') :
    (s'.lokal c) = (si.lokal c) := by
  obtain ⟨_, _, _, _, hakt, _, hs'⟩ := haus
  have hintern : plan.aktion = Maschine.Aktion.intern := by
    rw [hplan]
    rfl
  rw [hintern] at hakt
  generalize hev : spur.aussen = ev at hakt
  cases hakt with
  | intern =>
      rw [hs']

/-- From the ideal and the machine part of a call step to the pushed frame:
    the successor frame is the call transfer. Every step premise is used:
    the ideal step gives the form state, the machine part carries it over. -/
theorem rufeUebergang
    (e : Maschine.Einrichtung Nat Zelle Int Nat Rahmen PUnit.{1} PUnit.{1})
    (s : Maschine.Zustand Nat Zelle Int Nat Rahmen PUnit.{1})
    (c : Maschine.Kontext) (w : PUnit.{1})
    (plan : Maschine.SchrittPlan Nat Zelle Int PUnit.{1})
    (si : Maschine.Zustand Nat Zelle Int Nat Rahmen PUnit.{1})
    (t : Nat) (spur : Maschine.SchrittSpur Zelle Int)
    (s' : Maschine.Zustand Nat Zelle Int Nat Rahmen PUnit.{1})
    (name : Identifier) (args : List (Ty .value)) (bind : Option (Ty .value))
    (hideal : ((Befehl.rufe name args bind).form.mitStapelgrenze none).ideal
      c s w [plan] si)
    (haus : Maschine.FuehrtSchrittAus e t c s si plan spur s') :
    (s'.lokal c) = ((s.lokal c).ruf name args bind) := by
  have hklasse : (Befehl.rufe name args bind).form.klasse = .ruf := rfl
  obtain ⟨hplan, _⟩ := idealBeschraenktRuf _ hklasse c s w plan si hideal
  have heintritt := rufeEintritt s c w plan si name args bind hideal
  have hform := ausfuehrungRufForm e t c s si plan hplan spur s' haus
  rw [hform, heintritt]

/-- The value a return step hands over: the converted temporary for a value
    return, nothing for a void return. Named once so the run statements share
    one matcher constant. -/
def rueckGabewert (frame : Rahmen) : Befehl → Option Dynamisch
  | .zurueck quelle zieltyp => (frame.temp quelle).bind (wertIn zieltyp)
  | _ => none

/-- From the ideal return step to the popped frame: the acting frame of the
    form state is the return transfer. -/
theorem rueckEintritt
    (s : Maschine.Zustand Nat Zelle Int Nat Rahmen PUnit.{1})
    (c : Maschine.Kontext) (w : PUnit.{1})
    (plan : Maschine.SchrittPlan Nat Zelle Int PUnit.{1})
    (si : Maschine.Zustand Nat Zelle Int Nat Rahmen PUnit.{1})
    (b : Befehl)
    (hb : b = Befehl.rueckVoid ∨ ∃ quelle ziel, b = Befehl.zurueck quelle ziel)
    (hideal : (b.form.mitStapelgrenze none).ideal c s w [plan] si) :
    (si.lokal c) = (s.lokal c).rueckkehr (rueckGabewert (s.lokal c) b) := by
  have hklasse : b.form.klasse = .lokal := by
    rcases hb with rfl | ⟨_, _, rfl⟩ <;> rfl
  obtain ⟨_, hsi⟩ := idealBeschraenktRueck _ hklasse c s w plan si hideal
  have hbound : Schrittform.nach (b.form.mitStapelgrenze none) c s 0 =
      b.form.nach c s 0 := by
    simp only [Schrittform.nach, uebertragOhneStapelgrenze]
  have hform : b.form.nach c s 0 = Befehl.nach b c s :=
    Befehl.nach_form b (rueck_privat b hb) c s 0
  have hnach : (Schrittform.nach (b.form.mitStapelgrenze none) c s 0).lokal c =
      (s.lokal c).rueckkehr (rueckGabewert (s.lokal c) b) := by
    rw [hbound, hform]
    rcases hb with rfl | ⟨_, _, rfl⟩ <;>
      simp only [Befehl.nach, rueckGabewert, Function.update_self, Befehl.auswerten]
  rw [hsi]
  exact hnach

/-- From the ideal and the machine part of a return step to the popped frame:
    the successor frame is the return transfer. -/
theorem rueckUebergang
    (e : Maschine.Einrichtung Nat Zelle Int Nat Rahmen PUnit.{1} PUnit.{1})
    (s : Maschine.Zustand Nat Zelle Int Nat Rahmen PUnit.{1})
    (c : Maschine.Kontext) (w : PUnit.{1})
    (plan : Maschine.SchrittPlan Nat Zelle Int PUnit.{1})
    (si : Maschine.Zustand Nat Zelle Int Nat Rahmen PUnit.{1})
    (t : Nat) (spur : Maschine.SchrittSpur Zelle Int)
    (s' : Maschine.Zustand Nat Zelle Int Nat Rahmen PUnit.{1})
    (b : Befehl)
    (hb : b = Befehl.rueckVoid ∨ ∃ quelle ziel, b = Befehl.zurueck quelle ziel)
    (hideal : (b.form.mitStapelgrenze none).ideal c s w [plan] si)
    (haus : Maschine.FuehrtSchrittAus e t c s si plan spur s') :
    (s'.lokal c) = (s.lokal c).rueckkehr (rueckGabewert (s.lokal c) b) := by
  have hklasse : b.form.klasse = .lokal := by
    rcases hb with rfl | ⟨_, _, rfl⟩ <;> rfl
  obtain ⟨hplan, _⟩ := idealBeschraenktRueck _ hklasse c s w plan si hideal
  have heintritt := rueckEintritt s c w plan si b hb hideal
  have hform := ausfuehrungRufForm e t c s si plan hplan spur s' haus
  rw [hform, heintritt]

/-- Successful argument conversion reads the same length on both sides. -/
theorem rufArgumente_gleicheLaenge (frame : Rahmen) (slot : Nat)
    (sources targets : List (Ty .value)) (margs : List (Option Dynamisch))
    (h : frame.rufArgumente slot sources targets = some margs) :
    sources.length = targets.length := by
  induction sources generalizing slot targets margs with
  | nil =>
      cases targets with
      | nil => exact rfl
      | cons _ _ =>
          simp only [Rahmen.rufArgumente] at h
          cases h
  | cons shd stl ih =>
      cases targets with
      | nil =>
          simp only [Rahmen.rufArgumente] at h
          cases h
      | cons thd ttl =>
          simp only [Rahmen.rufArgumente] at h
          by_cases hfit : tyFits shd thd = true
          · simp only [hfit, Bool.not_true] at h
            cases hconv : (frame.temp slot).bind (wertIn thd) with
            | none =>
                simp only [hconv] at h
                cases h
            | some _ =>
                simp only [hconv] at h
                cases hrest : frame.rufArgumente (slot + 1) stl ttl with
                | none =>
                    simp only [hrest] at h
                    cases h
                | some rest =>
                    simp only [hrest] at h
                    have htail := ih (slot + 1) ttl rest hrest
                    simp only [List.length_cons, htail]
          · have hfit' : tyFits shd thd = false := Bool.eq_false_of_ne_true hfit
            simp only [hfit', Bool.not_false, ite_true] at h
            cases h

/-- A mapped option list preserves the length. -/
theorem mapM_laenge {f : α → Option β} (l : List α) (r : List β)
    (h : l.mapM f = some r) : l.length = r.length := by
  induction l generalizing r with
  | nil =>
      simp only [List.mapM_nil] at h
      obtain rfl := Option.some_inj.mp h
      exact rfl
  | cons hd tl ih =>
      simp only [List.mapM_cons] at h
      cases h1 : f hd with
      | none =>
          simp only [h1] at h
          cases h
      | some b =>
          simp only [h1] at h
          cases hrest : tl.mapM f with
          | none =>
              simp only [hrest] at h
              cases h
          | some rest =>
              simp only [hrest] at h
              obtain rfl := Option.some_inj.mp h
              have htail := ih rest hrest
              simp only [List.length_cons, htail]

/-- Successful argument conversion reads the converted temporary at each slot. -/
theorem rufArgumente_get (frame : Rahmen) (slot : Nat)
    (sources targets : List (Ty .value)) (margs : List (Option Dynamisch))
    (h : frame.rufArgumente slot sources targets = some margs)
    (i : Nat) (hsrc : i < sources.length) (htgt : i < targets.length) :
    getAt i margs = some ((frame.temp (slot + i)).bind fun d => wertIn (targets[i]'htgt) d) := by
  induction sources generalizing targets slot margs i with
  | nil =>
      simp only [List.length_nil] at hsrc
      exact (Nat.not_lt_zero _ hsrc).elim
  | cons shd stl ih =>
      cases targets with
      | nil =>
          simp only [List.length_nil] at htgt
          exact (Nat.not_lt_zero _ htgt).elim
      | cons thd ttl =>
          simp only [Rahmen.rufArgumente] at h
          by_cases hfit : tyFits shd thd = true
          · simp only [hfit, Bool.not_true] at h
            cases hconv : (frame.temp slot).bind (wertIn thd) with
            | none =>
                simp only [hconv] at h
                cases h
            | some _ =>
                simp only [hconv] at h
                cases hrest : frame.rufArgumente (slot + 1) stl ttl with
                | none =>
                    simp only [hrest] at h
                    cases h
                | some rest =>
                    simp only [hrest] at h
                    obtain rfl := Option.some_inj.mp h
                    cases i with
                    | zero =>
                        simp only [getAt]
                        have hty : (thd :: ttl)[0]'(by simp only [List.length_cons]; omega) = thd := rfl
                        have hz : slot + 0 = slot := rfl
                        rw [hz, hty, hconv]
                    | succ j =>
                        simp only [getAt]
                        have hsrc' : j < stl.length := by
                          simp only [List.length_cons] at hsrc
                          omega
                        have htgt' : j < ttl.length := by
                          simp only [List.length_cons] at htgt
                          omega
                        have hstep := ih (slot + 1) ttl rest hrest j hsrc' htgt'
                        have hty : (thd :: ttl)[j + 1]'(by simp only [List.length_cons]; omega) =
                            ttl[j]'htgt' := rfl
                        have hslot : slot + 1 + j = slot + (j + 1) := by omega
                        rw [hslot] at hstep
                        rw [hty]
                        exact hstep
          · have hfit' : tyFits shd thd = false := Bool.eq_false_of_ne_true hfit
            simp only [hfit', Bool.not_false, ite_true] at h
            cases h

/-- Substitution pairs mention the reversed argument terms in slot order. -/
theorem ersetzPaareAux_get (m : Nat) (ts : List Term) (p : Nat × Term)
    (hmem : p ∈ ersetzPaareAux m ts) :
    ∃ i, ∃ _ : i < ts.length, p.1 = m + i ∧ p.2 = ts[i] := by
  induction ts generalizing m with
  | nil =>
      simp only [ersetzPaareAux] at hmem
      exact (List.not_mem_nil hmem).elim
  | cons hd tl ih =>
      simp only [ersetzPaareAux, List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · refine ⟨0, by simp only [List.length_cons, Nat.zero_lt_succ], ?_, ?_⟩
        · simp only [Nat.add_zero]
        · rfl
      · obtain ⟨i, hi, h1, h2⟩ := ih (m + 1) hmem
        refine ⟨i + 1, by simp only [List.length_cons]; omega, ?_, ?_⟩
        · omega
        · exact h2

/-- Reading a reversed list from the front reads the original from the back. -/
theorem getAt_reverse (l : List α) (k : Nat) (hk : k < l.reverse.length) :
    getAt k l.reverse = getAt (l.length - 1 - k) l := by
  rw [getAt_eq_getElem? k l.reverse, getAt_eq_getElem? (l.length - 1 - k) l]
  have hlen : l.reverse.length = l.length := List.length_reverse
  have hk' : k < l.length := by omega
  exact List.getElem?_reverse hk'

/-- Reading clause values of a frame at one slot: the temporary reading. -/
theorem lokalWerte_get (frame : Rahmen) (slots k : Nat) (hk : k < slots) :
    getAt k (lokalWerte frame slots) =
      (((frame.lokale[k]?).join.map dynamischWert).getD (.int 0)) := by
  simp only [lokalWerte]
  have hlen : ((List.range slots).map fun s =>
      (((frame.lokale[s]?).join.map dynamischWert).getD (.int 0))).length = slots := by
    simp only [List.length_map, List.length_range]
  have hmap := getAt_map_eq k
    (fun s => ((frame.lokale[s]?.join.map dynamischWert).getD (.int 0)))
    (List.range slots) (by simp only [List.length_range]; exact hk)
  rw [hmap]
  have hrange : (List.range slots)[k]'(by simp only [List.length_range]; exact hk) = k :=
    List.getElem_range (by simp only [List.length_range]; exact hk)
  rw [hrange]

/-- Shifting a term by zero changes nothing. -/
theorem verschiebeTerm_null : ∀ (u : Term), verschiebeTerm 0 u = u := by
  intro u
  induction u with
  | intLit _ => exact rfl
  | intVar j => simp only [verschiebeTerm, Nat.add_zero]
  | oldIntVar j => simp only [verschiebeTerm, Nat.add_zero]
  | intAdd a b iha ihb => simp only [verschiebeTerm, iha, ihb]
  | intNeg a ih => simp only [verschiebeTerm, ih]
  | intMulConst _ a ih => simp only [verschiebeTerm, ih]
  | boolLit _ => exact rfl
  | boolVar j => simp only [verschiebeTerm, Nat.add_zero]
  | bitLit _ _ => exact rfl
  | bitVar j => simp only [verschiebeTerm, Nat.add_zero]
  | bitAdd a b iha ihb => simp only [verschiebeTerm, iha, ihb]
  | bitNot a ih => simp only [verschiebeTerm, ih]
  | arrVar j => simp only [verschiebeTerm, Nat.add_zero]
  | arrSelect a b iha ihb => simp only [verschiebeTerm, iha, ihb]
  | arrStore a b c iha ihb ihc => simp only [verschiebeTerm, iha, ihb, ihc]
  | ufApp f n a ih => simp only [verschiebeTerm, ih]
  | setVar j => simp only [verschiebeTerm, Nat.add_zero]
  | setEmpty => exact rfl
  | setInsert a b iha ihb => simp only [verschiebeTerm, iha, ihb]
  | setCard a ih => simp only [verschiebeTerm, ih]
  | intMul a b iha ihb => simp only [verschiebeTerm, iha, ihb]

/-- Shifting a formula by zero changes nothing. -/
theorem verschiebeForm_null : ∀ (f : Form), verschiebeForm 0 f = f := by
  intro f
  induction f with
  | truth => exact rfl
  | falsity => exact rfl
  | notF f ih => simp only [verschiebeForm, ih]
  | andF a b iha ihb => simp only [verschiebeForm, iha, ihb]
  | orF a b iha ihb => simp only [verschiebeForm, iha, ihb]
  | impF a b iha ihb => simp only [verschiebeForm, iha, ihb]
  | eqF a b => simp only [verschiebeForm, verschiebeTerm_null]
  | leF a b => simp only [verschiebeForm, verschiebeTerm_null]
  | ltF a b => simp only [verschiebeForm, verschiebeTerm_null]
  | memF a b => simp only [verschiebeForm, verschiebeTerm_null]
  | forallIntF j lo hi f ih => simp only [verschiebeForm, Nat.add_zero, ih]
  | forallIndexF j a f ih => simp only [verschiebeForm, Nat.add_zero, verschiebeTerm_null, ih]
  | forallSetF j a f ih => simp only [verschiebeForm, Nat.add_zero, verschiebeTerm_null, ih]

/-- Shifting by zero changes nothing: the entry diagonal reads the same. -/
theorem holdsVerschiebeNull (E : Env) (φ : Formula) :
    Holds E (verschiebeFormula 0 φ) → Holds E φ := by
  have heq : verschiebeFormula 0 φ = φ := by
    cases φ with
    | mk sig body =>
        simp only [verschiebeFormula, verschiebeForm_null]
  rw [heq]
  exact id

/-- A named parameter has a scope index below the parameter count. -/
theorem paramIndex_bound {scope : Scope} (parameters : List (Parameter scope))
    (name : Identifier) (j : Nat) (h : paramIndex parameters name = some j) :
    j < parameters.length := by
  simp only [paramIndex] at h
  cases hfind : parameters.findIdx? (fun p => p.name.val == name.val) with
  | none =>
      simp only [hfind] at h
      cases h
  | some k =>
      simp only [hfind] at h
      obtain rfl := Option.some_inj.mp h
      have hlt := (List.findIdx?_eq_some_iff_findIdx_eq.mp hfind).1
      omega

end Gabbro.Core.Annahme.Klausel.Vertrag
