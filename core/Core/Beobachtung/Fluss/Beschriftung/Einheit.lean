module

public import Core.Ast.Semantik.Runtime.Atom.Sicht
public import Core.Beobachtung.Fluss.Quellfragment

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine Katalog Beobachtung

/-- Compare the local state of each context through the declaration's public view. -/
def Fragment.beschriftet (p : Fragment) (platform : Plattform) (β : Beschriftung) : Einheit :=
  { p.einheit platform with
    fluss := { p.flussdaten with
      lokal := fun _ => ⟨1, fun _ => ∅, fun r _ => r.sicht β⟩ } }

/-- The per-form duty of the labelled flow rule: at program counter `pc`, two frames with
    equal public views are taken to frames with equal public views. -/
def Befehl.SichtErhaltendBei (β : Beschriftung) (pc : Nat) (f : Befehl) : Prop :=
  ∀ (r₁ r₂ : Rahmen) (live : Nat → Bool), r₁.pc = pc → r₁.sicht β = r₂.sicht β →
    (f.auswerten r₁ live).sicht β = (f.auswerten r₂ live).sicht β

theorem kopf_code {code : List Befehl} {s : Zustand} {c : Kontext} {f : Befehl}
    (h : kopf code s c = some f) : code[(s.lokal c).pc]? = some f := by
  unfold kopf at h
  repeat' split at h
  all_goals first | exact h | cases h

/-- Frame-only instructions that preserve public views satisfy the local flow rule.
    The entry frame starts with an empty journal. -/
theorem Fragment.beschriftet_fluss_lokal (p : Fragment) (platform : Plattform) (β : Beschriftung)
    (rein : ∀ f ∈ p.code, f.Privat)
    (form : ∀ (pc : Nat) (f : Befehl), p.code[pc]? = some f → f.SichtErhaltendBei β pc) :
    FlussLokal (p.beschriftet platform β) := by
  constructor
  · intro s₁ s₂ gleich
    have regionen : s₁.regions = s₂.regions := congrArg (fun proj => proj.2.2.1) gleich
    have kanaele : p.oeffentlicheKanaele s₁ = p.oeffentlicheKanaele s₂ :=
      congrArg (fun view => view.2.1) (congrArg (fun proj => proj.2.2.2.2) gleich)
    refine ⟨?_, fun _ => rfl, fun _ => rfl, ?_, rfl, fun _ => rfl⟩
    · intro c _ _
      simp only [I.startzustand, Fragment.beschriftet, Fragment.einheit, startdaten, Zustand.start,
        regionen, kanaele]
    · simp only [I.startzustand, Fragment.beschriftet, Fragment.einheit, startdaten, Zustand.start, regionen]
  · intro f
    constructor
    · intro c v w plan u step
      have frameOnly := rein f (kopf_mem (code := p.code) step.1)
      have transfer := ((f.ideal_privat frameOnly c v w [plan] u).mp step.2).2
      subst u
      refine ⟨ausgabeLokal_rahmen p _ rfl rfl f rfl (fun _ => oeffentlich_leer) c v frameOnly, fun privat => ?_⟩
      exact (Bool.false_ne_true privat.symm).elim
    · intro _ c v₁ w₁ p₁ u₁ v₂ w₂ p₂ u₂ gleich links rechts
      have transfer₁ : [p₁] = [f.plan (v₁.lokal c) 0] ∧ u₁ = f.nach c v₁ := (f.ideal_privat (rein f (kopf_mem (code := p.code) links.1)) c v₁ w₁ [p₁] u₁).1 links.2
      have transfer₂ : [p₂] = [f.plan (v₂.lokal c) 0] ∧ u₂ = f.nach c v₂ :=
        (f.ideal_privat (rein f (kopf_mem (code := p.code) rechts.1)) c v₂ w₂ [p₂] u₂).1 rechts.2
      rw [(List.cons.inj transfer₁.1).1, (List.cons.inj transfer₂.1).1, transfer₁.2, transfer₂.2]
      obtain ⟨lokale, ende, initial, rechte, leihen, antwort⟩ := gleich
      have hplan : f.plan (v₁.lokal c) 0 = f.plan (v₂.lokal c) 0 :=
        f.plan_privat_unabhaengig (rein f (kopf_mem (code := p.code) links.1)) _ _ _
      have region : Zustand.regionLive v₁ = Zustand.regionLive v₂ := by
        funext slot
        simp only [Zustand.regionLive, rechte, leihen]
      have kopf₁ : p.code[(v₁.lokal c).pc]? = some f := kopf_code (code := p.code) links.1
      have before : (v₁.lokal c).sicht β = (v₂.lokal c).sicht β :=
        lokale c ⟨0, Nat.zero_lt_succ _⟩ rfl
      have after : (f.auswerten (v₁.lokal c) (Zustand.regionLive v₁)).sicht β =
          (f.auswerten (v₂.lokal c) (Zustand.regionLive v₂)).sicht β := by
        rw [region]
        exact form _ f kopf₁ _ _ _ rfl before
      refine ⟨⟨?_, ende, initial, rechte, leihen, antwort⟩, by rw [hplan], ?_⟩
      · intro d _ _
        change ((Function.update v₁.lokal c (f.auswerten (v₁.lokal c) (Zustand.regionLive v₁))) d).sicht β =
          ((Function.update v₂.lokal c (f.auswerten (v₂.lokal c) (Zustand.regionLive v₂))) d).sicht β
        by_cases hd : d = c
        · subst hd
          simpa only [Function.update_self] using after
        · rw [Function.update_of_ne hd, Function.update_of_ne hd]
          exact lokale d ⟨0, Nat.zero_lt_succ _⟩ rfl
      · have oldJournal := congrArg Rahmen.ausgaben before
        change (v₁.lokal c).ausgaben = (v₂.lokal c).ausgaben at oldJournal
        have newJournal := congrArg Rahmen.ausgaben after
        change (f.auswerten (v₁.lokal c) (Zustand.regionLive v₁)).ausgaben =
          (f.auswerten (v₂.lokal c) (Zustand.regionLive v₂)).ausgaben at newJournal
        simp only [AusgabeSicht, AusgabeZuwachs, Flussdaten.ausgabeZuwachs, Fragment.beschriftet,
          Fragment.flussdaten, Befehl.nach, Function.update_self, oldJournal, newJournal]

end Gabbro.Core.Ast.Semantik
