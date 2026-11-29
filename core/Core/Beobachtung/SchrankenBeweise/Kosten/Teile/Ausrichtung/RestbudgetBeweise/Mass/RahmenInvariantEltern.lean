/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/RahmenInvariantEltern.lean
  Subject:   Run invariant whose child-frame premise may use the acting frame,
             so that a frame invariant with a provenance obligation transports.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.KostenLauf

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

variable {Gut : Rahmen → Prop} {s u : Zustand} {b : Befehl} {c : Kontext} {stapel : Option Nat}

private theorem update_rahmen_eltern {frames : Kontext → Rahmen} {r : Rahmen}
    (ok : ∀ d, Gut (frames d)) (new : Gut r) :
    ∀ d, Gut (Function.update frames c r d) := by
  intro d
  by_cases h : d = c
  · subst d
    simpa only [Function.update_self] using new
  · simpa only [Function.update_of_ne h] using ok d

private theorem transfer_gut_eltern (ok : Gut (s.lokal c))
    (halt : ∀ r, Gut r → ∀ reason, Gut (r.halt reason))
    (transfer : ∀ v, Gut (b.uebertrag (s.lokal c) s.regionLive v)) (v : Int) :
    Gut ((b.form.mitStapelgrenze stapel).uebertrag (s.lokal c) s.regionLive v) := by
  cases stapel with
  | none => exact transfer v
  | some n =>
    change Gut ((s.lokal c).begrenzeStapel _ n)
    unfold Rahmen.begrenzeStapel
    split
    · exact transfer v
    · exact halt _ ok _

private theorem nach_gut_eltern (ok : ∀ d, Gut (s.lokal d))
    (transfer : ∀ v, Gut ((b.form.mitStapelgrenze stapel).uebertrag (s.lokal c) s.regionLive v))
    (v : Int) : ∀ d, Gut (((b.form.mitStapelgrenze stapel).nach c s v).lokal d) :=
  update_rahmen_eltern ok (transfer v)

private theorem verbrauche_gut_eltern (ok : ∀ d, Gut (s.lokal d))
    (transfer : ∀ v, Gut ((b.form.mitStapelgrenze stapel).uebertrag (s.lokal c) s.regionLive v))
    (reply : ∀ dst q a, Gut (verbraucheSchreibe dst q (s.lokal c) a))
    (halt : ∀ r, Gut r → ∀ reason, Gut (r.halt reason))
    (springe : ∀ (r : Rahmen) pc, Gut r → Gut { r with pc := pc }) :
    ∀ d, Gut (((b.form.mitStapelgrenze stapel).verbraucheNach c s).lokal d) := by
  unfold Schrittform.verbraucheNach
  split
  · exact nach_gut_eltern ok transfer 0
  · split
    · split
      · exact update_rahmen_eltern ok (reply _ _ _)
      · exact update_rahmen_eltern ok (springe _ _ (ok c))
    · exact update_rahmen_eltern ok (halt _ (ok c) _)

private theorem faeden_gut_eltern (ok : ∀ d, Gut (s.lokal d))
    (transfer : ∀ v, Gut ((b.form.mitStapelgrenze stapel).uebertrag (s.lokal c) s.regionLive v))
    (halt : ∀ r, Gut r → ∀ reason, Gut (r.halt reason))
    (kind : ∀ (r : Rahmen) pc, Gut r → Gut (r.kindRahmen pc))
    (start : Gut (Rahmen.start [])) :
    ∀ d, Gut (((b.form.mitStapelgrenze stapel).faedenNach c s).lokal d) := by
  have child : Gut { (b.form.operand (s.lokal c)).faden.anfang with fortsetzungen := [] } := by
    cases b <;> try exact start
    case zugriff z =>
      cases z <;> simp only [Befehl.form, Befehl.operand, Zugriffsform.operand]
      all_goals repeat' first | exact start | split | unfold Rahmen.zugriffOperand
    case aussen z => cases z <;> exact start
    case faden z => cases z <;> first | exact start | exact kind (s.lokal c) _ (ok c)
  unfold Schrittform.faedenNach
  dsimp only
  split
  all_goals try exact nach_gut_eltern ok transfer 0
  · apply update_rahmen_eltern (update_rahmen_eltern ok (transfer _)) child
  · split
    · exact update_rahmen_eltern ok (transfer _)
    · exact update_rahmen_eltern ok (halt _ (ok c) _)
    all_goals exact ok

private theorem ideal_gut_eltern (ok : ∀ d, Gut (s.lokal d))
    (transfer : ∀ v, Gut (b.uebertrag (s.lokal c) s.regionLive v))
    (reply : ∀ dst q a, Gut (verbraucheSchreibe dst q (s.lokal c) a))
    (halt : ∀ r, Gut r → ∀ reason, Gut (r.halt reason))
    (springe : ∀ (r : Rahmen) pc, Gut r → Gut { r with pc := pc })
    (kind : ∀ (r : Rahmen) pc, Gut r → Gut (r.kindRahmen pc))
    (start : Gut (Rahmen.start []))
    (step : (b.form.mitStapelgrenze stapel).ideal c s w plans u) : ∀ d, Gut (u.lokal d) := by
  have next := transfer_gut_eltern (stapel := stapel) (ok c) halt transfer
  unfold Schrittform.ideal at step
  split at step
  all_goals first
  | (obtain ⟨_, rfl⟩ := step; exact nach_gut_eltern ok next 0)
  | (obtain ⟨_, rfl⟩ := step; exact verbrauche_gut_eltern ok next reply halt springe)
  | (rcases step with ⟨_, _, rfl⟩ | ⟨_, v, _, _, rfl⟩
     · exact update_rahmen_eltern ok (halt _ (ok c) _)
     · exact nach_gut_eltern ok next v)
  | (rcases step with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
     · exact update_rahmen_eltern ok (halt _ (ok c) _)
     · exact faeden_gut_eltern ok next halt kind start)

/-- A frame invariant transports through every admitted step, saved frame,
    loader start and crash reset. The child-frame premise may consult the
    acting frame's invariant; at a thread start that frame is the parent and
    its function list is inherited by the child. -/
theorem rahmenInvariant_lauf_eltern (p : Fragment) (P : Plattform)
    (bounds : Beobachtung.Schrankendaten Nat Rahmen)
    {ρ : Lauf (p.einheit P bounds)} {h : Katalog.Umgebung}
    (run : Laeufe (p.einheit P bounds) h ρ)
    (start : ∀ (scope : Scope) (pc : Nat) (platform : Plattform) (regions : List Strecke)
      (kanaele : Endpunkt → Nat → Option Handle),
      Gut { Rahmen.start scope with pc := pc, platform := platform, arrivalRegions := regions, kanaele := kanaele })
    (transfer : ∀ t (s : Zustand) c b, ρ.zeit.zustand t = some s → (∀ d, Gut (s.lokal d)) →
      kopf p.code s c = some b → (∃ spurv, ρ.zeit.spur t = some (.kontext c (), spurv)) →
      ∀ v, Gut (b.uebertrag (s.lokal c) s.regionLive v))
    (reply : ∀ r, Gut r → ∀ dst q a, Gut (verbraucheSchreibe dst q r a))
    (halt : ∀ r, Gut r → ∀ reason, Gut (r.halt reason))
    (springe : ∀ (r : Rahmen) pc, Gut r → Gut { r with pc := pc })
    (kind : ∀ (r : Rahmen) pc, Gut r → Gut (r.kindRahmen pc))
    (t : Nat) (cut : ρ.zeit.zustand t = some s) : ∀ c, Gut (s.lokal c) := by
  induction t generalizing s with
  | zero =>
    rw [(p.laden_start P bounds (run.anfang.symm.trans cut)).1]
    intro c
    by_cases hc : c = eintritt
    · subst c
      simpa only [I.startzustand, Fragment.einheit, Zustand.start, startdaten, if_pos rfl, if_true] using
        start p.eingang 0 P ρ.start.regions (p.oeffentlicheKanaele ρ.start)
    · simpa only [I.startzustand, Fragment.einheit, Zustand.start, startdaten, if_neg hc] using
        start p.eingang (Option.getD (p.eintritte c) 0) P [] (fun _ _ => none)
  | succ t ih =>
    have tick := ρ.zeit.takt t
    rw [cut] at tick
    cases before : ρ.zeit.zustand t with
    | none =>
      rw [before] at tick
      cases tick with
      | wartet _ same _ => cases same
      | schritt _ step => cases step
    | some prev =>
      rw [before] at tick
      have ok := ih before
      cases tick with
      | wartet _ same _ => cases same; exact ok
      | schritt label step =>
        cases step with
        | schritt step =>
          cases step with
          | kontext _ _ rule effect =>
            obtain ⟨b, head, instruction⟩ := rule
            have good := ideal_gut_eltern (stapel := bounds.stapel) (w := PUnit.unit) ok
              (transfer t _ _ _ before ok head ⟨_, label⟩) (reply _ (ok _)) halt springe kind
              (start [] 0 .x86_64 [] (fun _ _ => none)) instruction
            obtain ⟨_, _, _, v, protocol, _, after⟩ := effect
            rw [after]
            intro d
            change Gut (v.lokal d)
            rw [protokoll_lokal protocol]
            exact good d
          | antwort _ answer =>
            obtain ⟨_, _, _, after⟩ := answer
            rw [after]
            exact ok
          | interrupt _ interrupt =>
            obtain ⟨_, _, _, _, _, _, _, _, _, _, after⟩ := interrupt
            rw [after]
            exact ok
          | absturz crash =>
            obtain ⟨_, _, _, _, rfl⟩ := crash
            exact fun _ => start p.eingang _ _ _ _
          | iommu dma => rw [dma.lokal]; exact ok

end Gabbro.Core.Beobachtung
