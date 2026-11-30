/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Run/LaderZaehlungTransfer.lean
  Subject:   The full run invariant at a loader frame: the taken-prefix count
             fits the installed globals both at the frame and at every unactivated
             saved continuation. Calls and starts add a non-extending continuation;
             returns remove one and use the caller's bound.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.LaderZaehlungZiel
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.GlobaleLageLauf
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Lader.LaderLageUebertragEnde
public import Core.Beobachtung.SchrankenBeweise.Kosten.KostenLauf
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung

/-- The extension bound at an unactivated frame and at every unactivated saved
    continuation, all measured against the globals that the frame owns. -/
def LaderZaehlungVoll (u : Ast.Unit) (r : Rahmen) : Prop :=
  LaderZaehlung u r ∧
    ∀ k ∈ r.fortsetzungen, k.funktion = none →
      zaehleVerlaengert ((programm u).code.take k.pc) ≤ r.globale.length

theorem LaderZaehlungVoll.halt (u : Ast.Unit) {r : Rahmen} (good : LaderZaehlungVoll u r)
    (reason : Abschluss) : LaderZaehlungVoll u (r.halt reason) := by
  constructor
  · intro f pos
    have rf : r.funktion = none := by simpa only [Rahmen.halt] using f
    have rp : LaderPcUnit u r.pc := by simpa only [Rahmen.halt] using pos
    simpa only [Rahmen.halt] using good.1 rf rp
  · intro k mem kfun
    simpa only [Rahmen.halt] using good.2 k (by simpa only [Rahmen.halt] using mem) kfun

private theorem lzvStarteGlobale (r : Rahmen) (name : Identifier) (live : Nat → Bool) :
    ((Befehl.starte name).auswerten r live).globale.length = r.globale.length := by
  rw [globale_auswerten_laenge]
  simp only [verlaengertGlobale, Bool.false_eq_true, if_false, Nat.add_zero]

private theorem lzvGlobaleNichtKleiner (b : Befehl) (r : Rahmen) (live : Nat → Bool) :
    r.globale.length ≤ (b.auswerten r live).globale.length := by
  rw [globale_auswerten_laenge]
  split <;> omega

private def lzvFortsetzung (r : Rahmen) (bind : Option (Ty .value)) : Fortsetzung :=
  ⟨r.pc + 1, r.temp, r.lokale, r.zaehler, r.obergrenzen, r.funktion, r.mass, bind⟩

private theorem lzvEintrittFelder (r : Rahmen) {types : List (Ty .value)} {entry : Rahmen}
    (h : r.eintrittArgumente types = some entry) :
    entry.pc = r.pc ∧ entry.funktion = r.funktion ∧ entry.fortsetzungen = r.fortsetzungen := by
  revert entry
  unfold Rahmen.eintrittArgumente
  split
  · intro entry h
    cases h
    exact ⟨rfl, rfl, rfl⟩
  · split
    · intro entry h
      cases h
      exact ⟨rfl, rfl, rfl⟩
    · intro entry h
      cases h

private theorem lzvRufFunktion (r : Rahmen) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value)) :
    (r.ruf name args bind).funktion = r.funktion ∨
      (r.ruf name args bind).funktion = some name := by
  unfold Rahmen.ruf
  cases bind <;> simp only [Id.run]
  all_goals
    have pureRahmen (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
    simp only [pureRahmen]
    repeat' first | exact Or.inl rfl | exact Or.inr rfl | split

private theorem lzvRufFortsetzungen (r : Rahmen) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value)) :
    (r.ruf name args bind).fortsetzungen = r.fortsetzungen ∨
      (r.ruf name args bind).fortsetzungen = lzvFortsetzung r bind :: r.fortsetzungen := by
  unfold Rahmen.ruf
  cases bind <;> simp only [Id.run]
  all_goals
    have pureRahmen (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
    simp only [pureRahmen, lzvFortsetzung]
    repeat' first | exact Or.inl rfl | exact Or.inr rfl | split

private theorem lzvStarteFunktion (name : Identifier) (r : Rahmen) :
    ((Befehl.starte name).auswerten r).funktion = r.funktion ∨
      ((Befehl.starte name).auswerten r).funktion = some name := by
  simp only [Befehl.auswerten, Id.run, pure, Pure.pure, Monad.toApplicative]
  repeat' first | exact Or.inl rfl | split
  all_goals
    first
    | exact Or.inl rfl
    | apply Or.elim (lzvRufFunktion _ name _ _)
      · intro hf
        exact Or.inl (hf.trans (lzvEintrittFelder r (by assumption)).2.1)
      · intro hf
        exact Or.inr hf

private theorem lzvStarteFortsetzungen (name : Identifier) (r : Rahmen) :
    ((Befehl.starte name).auswerten r).fortsetzungen = r.fortsetzungen ∨
      ∃ k : Fortsetzung,
        ((Befehl.starte name).auswerten r).fortsetzungen = k :: r.fortsetzungen ∧
          k.funktion = r.funktion ∧ k.pc = r.pc + 1 := by
  unfold Befehl.auswerten
  simp only [Id.run, pure, Pure.pure, Monad.toApplicative]
  repeat' first | exact Or.inl rfl | split
  all_goals
    apply Or.elim (lzvRufFortsetzungen _ name _ _)
    · intro eq
      apply Or.inl
      rw [eq]
      exact (lzvEintrittFelder r (by assumption)).2.2
    · intro eq
      apply Or.inr
      rcases lzvEintrittFelder r (by assumption) with ⟨hp, hf, hs⟩
      rw [eq, hs]
      refine ⟨_, rfl, ?_, ?_⟩
      · simp only [lzvFortsetzung, hf]
      · simp only [lzvFortsetzung, hp]

private theorem lzvBindeRegionFelder (r : Rahmen) (receiver : Nat) (init : RegionInitializer)
    (live : Nat → Bool) :
    (r.bindeRegion receiver init live).funktion = r.funktion ∧
      (r.bindeRegion receiver init live).fortsetzungen = r.fortsetzungen := by
  unfold Rahmen.bindeRegion
  simp only [Id.run, pure, Pure.pure, Monad.toApplicative]
  repeat' first | exact ⟨rfl, rfl⟩ | split

private theorem lzvFelder (b : Befehl) (r : Rahmen) (live : Nat → Bool)
    (nrufe : ∀ name args bind, b ≠ .rufe name args bind)
    (nstarte : ∀ name, b ≠ .starte name)
    (nzurueck : ∀ src target, b ≠ .zurueck src target)
    (nrueckVoid : b ≠ .rueckVoid)
    (nregion : ∀ receiver init, b ≠ .bindeRegion receiver init) :
    (b.auswerten r live).funktion = r.funktion ∧
      (b.auswerten r live).fortsetzungen = r.fortsetzungen := by
  cases b with
  | rufe name args bind => exact (nrufe name args bind rfl).elim
  | starte name => exact (nstarte name rfl).elim
  | zurueck src target => exact (nzurueck src target rfl).elim
  | rueckVoid => exact (nrueckVoid rfl).elim
  | bindeRegion receiver init => exact (nregion receiver init rfl).elim
  | _ =>
      simp only [Befehl.auswerten, Rahmen.halt, Rahmen.installSchema,
        Rahmen.schreibe, Rahmen.setzeMass, Rahmen.pass, Rahmen.bindeGelesen,
        Rahmen.weiter, Rahmen.rueckkehr, Zugriffsform.uebertrag, Fadenform.uebertrag, Id.run]
      repeat' first | exact ⟨rfl, rfl⟩ | exact ⟨trivial, trivial⟩ | split

private theorem lzvFrame (u : Ast.Unit) {r out : Rahmen} {b : Befehl} {live : Nat → Bool}
    (here : LaderLage u r) (head : (programm u).code[r.pc]? = some b)
    (good : LaderZaehlungVoll u r) (hout : out = b.auswerten r live)
    (nregion : ∀ receiver init, b ≠ .bindeRegion receiver init)
    (rfun : r.funktion = none) (outfun : out.funktion = none) :
    zaehleVerlaengert ((programm u).code.take out.pc) ≤ out.globale.length := by
  have hout0 : out = b.auswerten r := by
    rw [hout]
    cases b with
    | bindeRegion receiver init => exact (nregion receiver init rfl).elim
    | _ => rfl
  have bound := zaehleVerlaengert_ziel u (here.1 rfun) head rfl hout0 outfun
  have gbound := good.1 rfun (here.1 rfun)
  have glen := globale_auswerten_laenge b r live
  rw [← hout] at glen
  omega

private theorem lzvFortsetzungenErhalten (u : Ast.Unit) {r out : Rahmen} {b : Befehl}
    {live : Nat → Bool} (good : LaderZaehlungVoll u r)
    (hout : out = b.auswerten r live)
    (hfs : (b.auswerten r live).fortsetzungen = r.fortsetzungen) :
    ∀ k ∈ out.fortsetzungen, k.funktion = none →
      zaehleVerlaengert ((programm u).code.take k.pc) ≤ out.globale.length := by
  intro k mem kfun
  rw [hout, hfs] at mem
  have glen := lzvGlobaleNichtKleiner b r live
  rw [← hout] at glen
  exact (good.2 k mem kfun).trans glen

/-- The full invariant transports through one evaluated command. -/
theorem LaderZaehlungVoll.auswerten (u : Ast.Unit) {r : Rahmen} {b : Befehl} {live : Nat → Bool}
    (here : LaderLage u r) (head : (programm u).code[r.pc]? = some b)
    (good : LaderZaehlungVoll u r) :
    LaderZaehlungVoll u (b.auswerten r live) := by
  constructor
  · intro outfun pos
    by_cases hz : ∃ src target, b = .zurueck src target
    · rcases hz with ⟨src, target, rfl⟩
      cases hstack : r.fortsetzungen with
      | nil =>
          have rfun : r.funktion = none := by
            simpa only [Befehl.auswerten, Rahmen.rueckkehr, hstack] using outfun
          exact lzvFrame u here head good rfl (by
            intro receiver init eq
            cases eq) rfun outfun
      | cons k stack =>
          have kfun : k.funktion = none := by
            simpa only [Befehl.auswerten, Rahmen.rueckkehr, hstack] using outfun
          have pcEq : ((Befehl.zurueck src target).auswerten r live).pc = k.pc := by
            simp only [Befehl.auswerten, Rahmen.rueckkehr, hstack]
          have globEq : ((Befehl.zurueck src target).auswerten r live).globale.length =
              r.globale.length := by
            simp only [Befehl.auswerten, Rahmen.rueckkehr, hstack]
          rw [globEq]
          rw [pcEq]
          exact good.2 k (by rw [hstack]; exact List.mem_cons_self) kfun
    · by_cases hrvoid : b = .rueckVoid
      · subst b
        cases hstack : r.fortsetzungen with
        | nil =>
            have rfun : r.funktion = none := by
              simpa only [Befehl.auswerten, Rahmen.rueckkehr, hstack] using outfun
            exact lzvFrame u here head good rfl (by
              intro receiver init eq
              cases eq) rfun outfun
        | cons k stack =>
            have kfun : k.funktion = none := by
              simpa only [Befehl.auswerten, Rahmen.rueckkehr, hstack] using outfun
            have pcEq : (Befehl.rueckVoid.auswerten r live).pc = k.pc := by
              simp only [Befehl.auswerten, Rahmen.rueckkehr, hstack]
            have globEq : (Befehl.rueckVoid.auswerten r live).globale.length =
                r.globale.length := by
              simp only [Befehl.auswerten, Rahmen.rueckkehr, hstack]
            rw [globEq, pcEq]
            exact good.2 k (by rw [hstack]; exact List.mem_cons_self) kfun
      · by_cases hrufe : ∃ name args bind, b = .rufe name args bind
        · rcases hrufe with ⟨name, args, bind, rfl⟩
          have rfun : r.funktion = none := by
            rcases lzvRufFunktion r name args bind with hf | hf
            · exact hf.symm.trans outfun
            · cases hf.symm.trans outfun
          exact lzvFrame u here head good rfl (by
            intro receiver init eq
            cases eq) rfun outfun
        · by_cases hstarte : ∃ name, b = .starte name
          · rcases hstarte with ⟨name, rfl⟩
            have rfun : r.funktion = none := by
              rcases lzvStarteFunktion name r with hf | hf
              · exact hf.symm.trans outfun
              · cases hf.symm.trans outfun
            exact lzvFrame u here head good rfl (by
              intro receiver init eq
              cases eq) rfun outfun
          · by_cases hregion : ∃ receiver init, b = .bindeRegion receiver init
            · rcases hregion with ⟨receiver, init, rfl⟩
              have fields := lzvBindeRegionFelder r receiver init live
              have rfun : r.funktion = none := fields.1.symm.trans outfun
              have pcStep : (r.bindeRegion receiver init live).pc = r.pc ∨
                  (r.bindeRegion receiver init live).pc = r.pc + 1 := by
                unfold Rahmen.bindeRegion
                simp only [Id.run, pure, Pure.pure, Monad.toApplicative]
                repeat' first | exact Or.inl rfl | exact Or.inr rfl | split
              have glen : ((Befehl.bindeRegion receiver init).auswerten r live).globale.length =
                  r.globale.length := by
                change (r.bindeRegion receiver init live).globale.length = r.globale.length
                unfold Rahmen.bindeRegion
                simp only [Id.run, pure, Pure.pure, Monad.toApplicative]
                repeat' first | rfl | split
              rw [glen]
              change zaehleVerlaengert ((programm u).code.take
                (r.bindeRegion receiver init live).pc) ≤ r.globale.length
              rcases pcStep with hp | hp
              · rw [hp]
                exact good.1 rfun (here.1 rfun)
              · rw [hp]
                rw [zaehleVerlaengert_take_succ _ head]
                simp only [verlaengertGlobale, Bool.false_eq_true, if_false, Nat.add_zero]
                exact good.1 rfun (here.1 rfun)
            · have fields := lzvFelder b r live (by
                intro name args bind eq
                exact hrufe ⟨name, args, bind, eq⟩) (by
                intro name eq
                exact hstarte ⟨name, eq⟩) (by
                intro src target eq
                exact hz ⟨src, target, eq⟩) hrvoid (by
                intro receiver init eq
                exact hregion ⟨receiver, init, eq⟩)
              exact lzvFrame u here head good rfl (by
                intro receiver init eq
                exact hregion ⟨receiver, init, eq⟩) (fields.1.symm.trans outfun) outfun
  · intro k mem kfun
    by_cases hz : ∃ src target, b = .zurueck src target
    · rcases hz with ⟨src, target, rfl⟩
      cases hstack : r.fortsetzungen with
      | nil =>
          simp only [Befehl.auswerten, Rahmen.rueckkehr, hstack] at mem
          cases mem
      | cons k0 stack =>
          have fs : ((Befehl.zurueck src target).auswerten r live).fortsetzungen = stack := by
            simp only [Befehl.auswerten, Rahmen.rueckkehr, hstack]
          rw [fs] at mem
          have glen : ((Befehl.zurueck src target).auswerten r live).globale.length =
              r.globale.length := by
            simp only [Befehl.auswerten, Rahmen.rueckkehr, hstack]
          rw [glen]
          exact good.2 k (by rw [hstack]; exact List.mem_cons_of_mem k0 mem) kfun
    · by_cases hrvoid : b = .rueckVoid
      · subst b
        cases hstack : r.fortsetzungen with
        | nil =>
            simp only [Befehl.auswerten, Rahmen.rueckkehr, hstack] at mem
            cases mem
        | cons k0 stack =>
            have fs : (Befehl.rueckVoid.auswerten r live).fortsetzungen = stack := by
              simp only [Befehl.auswerten, Rahmen.rueckkehr, hstack]
            rw [fs] at mem
            have glen : (Befehl.rueckVoid.auswerten r live).globale.length =
                r.globale.length := by
              simp only [Befehl.auswerten, Rahmen.rueckkehr, hstack]
            rw [glen]
            exact good.2 k (by rw [hstack]; exact List.mem_cons_of_mem k0 mem) kfun
      · by_cases hr : ∃ name args bind, b = .rufe name args bind
        · rcases hr with ⟨name, args, bind, rfl⟩
          change k ∈ (r.ruf name args bind).fortsetzungen at mem
          change zaehleVerlaengert ((programm u).code.take k.pc) ≤
            (r.ruf name args bind).globale.length
          rcases lzvRufFortsetzungen r name args bind with hs | hs
          · rw [hs] at mem
            have glen : (r.ruf name args bind).globale.length = r.globale.length :=
              congrArg List.length (ruf_globale r name args bind)
            rw [glen]
            exact good.2 k mem kfun
          · rw [hs] at mem
            rcases List.mem_cons.mp mem with hk | memRest
            · subst k
              change zaehleVerlaengert ((programm u).code.take (r.pc + 1)) ≤
                (r.ruf name args bind).globale.length
              have rfun : r.funktion = none := by
                simpa only [lzvFortsetzung] using kfun
              have countEq : zaehleVerlaengert ((programm u).code.take (r.pc + 1)) =
                  zaehleVerlaengert ((programm u).code.take r.pc) := by
                rw [zaehleVerlaengert_take_succ _ head]
                simp only [verlaengertGlobale, Bool.false_eq_true, if_false, Nat.add_zero]
              rw [countEq]
              have glen : (r.ruf name args bind).globale.length = r.globale.length :=
              congrArg List.length (ruf_globale r name args bind)
              rw [glen]
              exact good.1 rfun (here.1 rfun)
            · have glen : (r.ruf name args bind).globale.length = r.globale.length :=
              congrArg List.length (ruf_globale r name args bind)
              rw [glen]
              exact good.2 k memRest kfun
        · by_cases hs' : ∃ name, b = .starte name
          · rcases hs' with ⟨name, rfl⟩
            change k ∈ ((Befehl.starte name).auswerten r).fortsetzungen at mem
            rcases lzvStarteFortsetzungen name r with hs | ⟨k0, hs, hkf, hkp⟩
            · rw [hs] at mem
              have glen : ((Befehl.starte name).auswerten r live).globale.length =
                  r.globale.length := by
                simp only [Befehl.auswerten]
                exact lzvStarteGlobale r name live
              rw [glen]
              exact good.2 k mem kfun
            · rw [hs] at mem
              rcases List.mem_cons.mp mem with hk | memRest
              · subst k
                rw [hkp]
                have rfun : r.funktion = none := hkf.symm.trans kfun
                have countEq : zaehleVerlaengert ((programm u).code.take (r.pc + 1)) =
                    zaehleVerlaengert ((programm u).code.take r.pc) := by
                  rw [zaehleVerlaengert_take_succ _ head]
                  simp only [verlaengertGlobale, Bool.false_eq_true, if_false, Nat.add_zero]
                rw [countEq]
                have glen : ((Befehl.starte name).auswerten r live).globale.length =
                    r.globale.length := by
                  simp only [Befehl.auswerten]
                  exact lzvStarteGlobale r name live
                rw [glen]
                exact good.1 rfun (here.1 rfun)
              · have glen : ((Befehl.starte name).auswerten r live).globale.length =
                    r.globale.length := by
                  simp only [Befehl.auswerten]
                  exact lzvStarteGlobale r name live
                rw [glen]
                exact good.2 k memRest kfun
          · by_cases hregion : ∃ receiver init, b = .bindeRegion receiver init
            · rcases hregion with ⟨receiver, init, rfl⟩
              have fields := lzvBindeRegionFelder r receiver init live
              change k ∈ (r.bindeRegion receiver init live).fortsetzungen at mem
              rw [fields.2] at mem
              have glen : ((Befehl.bindeRegion receiver init).auswerten r live).globale.length =
                  r.globale.length := by
                change (r.bindeRegion receiver init live).globale.length = r.globale.length
                unfold Rahmen.bindeRegion
                simp only [Id.run, pure, Pure.pure, Monad.toApplicative]
                repeat' first | rfl | split
              rw [glen]
              exact good.2 k mem kfun
            · have fields := lzvFelder b r live (by
                intro name args bind eq
                exact hr ⟨name, args, bind, eq⟩) (by
                intro name eq
                exact hs' ⟨name, eq⟩) (by
                intro src target eq
                exact hz ⟨src, target, eq⟩) hrvoid (by
                intro receiver init eq
                exact hregion ⟨receiver, init, eq⟩)
              exact lzvFortsetzungenErhalten u good rfl fields.2 k mem kfun

end Gabbro.Core.Ast.InternalState
