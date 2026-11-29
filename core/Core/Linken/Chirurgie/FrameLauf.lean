module

public import Core.Linken.Chirurgie.RahmenFelder

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- A function address is one-after-define: it is the successor of a slot holding a `definiere` in
    the linked code. -/
def istFunktionsZiel (code : List Befehl) (f : Funktion) : Prop :=
  ∃ i, i < code.length ∧ ∃ name ps res glob skip measure calls eff,
    code[i]? = some (.definiere name ps res glob skip measure calls eff) ∧ f.adresse = i + 1

/-- A continuation resume position is one-after-continuation: it is the successor of a slot holding
    a call or start instruction in the linked code. -/
def istFortsetzungsZiel (code : List Befehl) (k : Fortsetzung) : Prop :=
  ∃ i b, i < code.length ∧ code[i]? = some b ∧ b.legtFortsetzungAn = true ∧ k.pc = i + 1

/-- Every function address and every continuation of a frame points just behind the instruction
    that installed it. These are the entry positions (ii) and (iv) once the position is relocated
    into the module whose band contains it. -/
def frameTargetsAreEntries (code : List Befehl) (r : Rahmen) : Prop :=
  (∀ f ∈ r.funktionen, istFunktionsZiel code f) ∧
  (∀ k ∈ r.fortsetzungen, istFortsetzungsZiel code k)

/-- Returning pops the continuation stack: every survivor was already on it. -/
theorem rueckkehr_fortsetzungen_teilmenge (r : Rahmen) (result : Option Dynamisch) :
    ∀ k, k ∈ (r.rueckkehr result).fortsetzungen → k ∈ r.fortsetzungen := by
  cases hstack : r.fortsetzungen with
  | nil => intro k hk; simpa only [Rahmen.rueckkehr, hstack] using hk
  | cons k' stack => intro k hk; simp only [Rahmen.rueckkehr, hstack] at hk; exact List.mem_cons_of_mem k' hk

/-- A frame-only evaluation preserves the entry-target property provided the head of the acting
    context at that instruction comes from the same code. -/
theorem frameTargetsAreEntries_nach_auswerten (code : List Befehl) (s : Zustand) (c : Kontext)
    (b : Befehl) (head : kopf code s c = some b)
    (hinv : frameTargetsAreEntries code (s.lokal c)) :
    frameTargetsAreEntries code (b.auswerten (s.lokal c) s.regionLive) := by
  have hfind : code[(s.lokal c).pc]? = some b := kopf_code head
  by_cases hdef : ∃ name ps res glob skip measure calls eff,
      b = .definiere name ps res glob skip measure calls eff
  · rcases hdef with ⟨name, ps, res, glob, skip, measure, calls, eff, rfl⟩
    constructor
    · intro f hf
      simp only [definiere_funktionen, List.mem_cons] at hf
      rcases hf with hf | hf
      · subst f
        refine ⟨(s.lokal c).pc, (List.getElem?_eq_some_iff.mp hfind).1, name, ps, res, glob,
          skip, measure, calls, eff, hfind, rfl⟩
      · exact hinv.1 f hf
    · simpa only [Befehl.auswerten] using hinv.2
  · have hfun : (b.auswerten (s.lokal c) s.regionLive).funktionen = (s.lokal c).funktionen :=
      auswerten_funktionen_erhaelt b (s.lokal c) s.regionLive (by
        intro name ps res glob skip measure calls eff heq
        exact hdef ⟨name, ps, res, glob, skip, measure, calls, eff, heq⟩)
    constructor
    · intro f hf
      rw [hfun] at hf
      exact hinv.1 f hf
    · by_cases hcall : ∃ name args bind, b = .rufe name args bind
      · rcases hcall with ⟨name, args, bind, rfl⟩
        rcases ruf_fortsetzungen (s.lokal c) name args bind with hkeep | ⟨k', hk', hkpc⟩
        · intro k hk
          simp only [Befehl.auswerten] at hk
          rw [hkeep] at hk
          exact hinv.2 k hk
        · intro k hk
          simp only [Befehl.auswerten] at hk
          rw [hk'] at hk
          simp only [List.mem_cons] at hk
          rcases hk with hk | hk
          · subst k
            refine ⟨(s.lokal c).pc, Befehl.rufe name args bind,
              (List.getElem?_eq_some_iff.mp hfind).1, hfind, rfl, hkpc⟩
          · exact hinv.2 k hk
      · by_cases hstart : ∃ name, b = .starte name
        · rcases hstart with ⟨name, rfl⟩
          rcases (starte_auswerten (s.lokal c) name s.regionLive).2 with hkeep | ⟨k', hk', hkpc⟩
          · intro k hk
            rw [hkeep] at hk
            exact hinv.2 k hk
          · intro k hk
            rw [hk'] at hk
            simp only [List.mem_cons] at hk
            rcases hk with hk | hk
            · subst k
              refine ⟨(s.lokal c).pc, Befehl.starte name,
                (List.getElem?_eq_some_iff.mp hfind).1, hfind, rfl, hkpc⟩
            · exact hinv.2 k hk
        · by_cases hret : ∃ src typ, b = .zurueck src typ ∨ b = .rueckVoid
          · intro k hk
            have hsub : k ∈ (s.lokal c).fortsetzungen := by
              rcases hret with ⟨src, typ, hr | hr⟩
              · subst b
                simpa only [Befehl.auswerten] using
                  rueckkehr_fortsetzungen_teilmenge (s.lokal c)
                    (((s.lokal c).temp src).bind (wertIn typ)) k hk
              · subst b
                simpa only [Befehl.auswerten] using
                  rueckkehr_fortsetzungen_teilmenge (s.lokal c) none k hk
            exact hinv.2 k hsub
          · have hkeep : (b.auswerten (s.lokal c) s.regionLive).fortsetzungen =
                (s.lokal c).fortsetzungen :=
              auswerten_fortsetzungen_erhaelt b (s.lokal c) s.regionLive ⟨?_, ?_, ?_, ?_⟩
            · simpa only [hkeep] using hinv.2
            · intro name args bind heq
              exact hcall ⟨name, args, bind, heq⟩
            · intro name heq
              exact hstart ⟨name, heq⟩
            · intro src typ heq
              exact hret ⟨src, typ, Or.inl heq⟩
            · intro heq
              exact hret ⟨0, Ty.bool, Or.inr heq⟩

/-- At the canonical start every frame is the loader frame, which carries no installed functions and
    no continuations. -/
theorem frameTargetsAreEntries_start (plan : Bauplan) (frag : Fragment)
    (ρ : I.Lauf (frag.einheit plan.plattform)) (hρ : I.Laeufe _ ρ) :
    ∀ c, frameTargetsAreEntries frag.code ((ρ.zeit.zustand 0).lokal c) := by
  intro c
  rw [hρ.2.2.2.1]
  simp only [I.startzustand, Zustand.start, Fragment.einheit, startdaten, Rahmen.start,
    frameTargetsAreEntries, List.not_mem_nil]
  constructor <;> intro x hx <;> cases hx

/-- A restart rebuilds every frame from the declared boot data, again with an empty function table
    and an empty continuation stack. -/
theorem frameTargetsAreEntries_nach_absturz (plan : Bauplan) (frag : Fragment)
    (ρ : I.Lauf (frag.einheit plan.plattform)) (j : Nat)
    (step : AbsturzSchritt (frag.einheit plan.plattform).einrichtung.persistenzRegion
      (frag.einheit plan.plattform).einrichtung.wiederanlauf
      (frag.einheit plan.plattform).katalog ρ.hw j (ρ.zeit.zustand j) absturzSpur
      (ρ.zeit.zustand (j + 1))) :
    ∀ c, frameTargetsAreEntries frag.code ((ρ.zeit.zustand (j + 1)).lokal c) := by
  rw [step.genau.2]
  intro c
  simp only [Fragment.einheit, einrichtung, Zustand.wiederanlauf, Zustand.start, startdaten,
    Rahmen.start, frameTargetsAreEntries, List.not_mem_nil]
  constructor <;> intro x hx <;> cases hx

end Gabbro.Core.Linken
