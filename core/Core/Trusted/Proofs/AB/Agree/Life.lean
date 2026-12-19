module

public import Core.Trusted.Proofs.AB.Agree.StepHb
public import Core.Trusted.Proofs.AB.Run.Spec
public import Core.Trusted.Proofs.AB.Run.Theorem

/-
  A and B agree on the life of cells. A step that uses a handle uses one its context holds, of a live cell:
  B finds the handle held, the cell created before the step in happens-before (the handle reached the
  context from the creation through grants, shares and protections, each of which the giver could make
  only holding the handle), and every end of the cell after the step in happens-before (A's race freedom
  orders every end of a cell after every earlier use of it, and a memory-safe run ends no cell before a
  use of it).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- The context of a step that uses a handle has not ended. -/
theorem notEnded_of_use {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {k : Nat} {r : Step} {cap : Cap} (h : run[k]? = some r) (hu : r.capUsed = some cap) :
    ((State.empty dom dR).after (run.take k)).ended r.ctx = false := by
  obtain ⟨hk, hr⟩ := List.getElem?_eq_some_iff.mp h
  have ho := allSteps_at hR.origin hk
  rw [hr] at ho
  rcases ho with ⟨c0, _, hend, _, hc, _⟩ | ho | ⟨hT, _⟩
  · rw [hc]
    exact hend
  · cases r with
    | access c v ev a d => exact outside_not_ended hR ho.1 k (Nat.le_of_lt hk)
    | grant c d cap' a => exact outside_not_ended hR ho.1 k (Nat.le_of_lt hk)
    | share c d cap' => exact outside_not_ended hR ho.1 k (Nat.le_of_lt hk)
    | _ => first | exact (ho : False).elim | (simp only [Step.capUsed, reduceCtorEq] at hu; done)
  · cases r <;> first | (simp only [Step.capUsed, reduceCtorEq] at hu; done) | cases hT

/-- A step that uses a handle uses a usable one of its context. -/
theorem usable_of_use {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {k : Nat} {r : Step} {cap : Cap} (h : run[k]? = some r) (hu : r.capUsed = some cap) :
    Usable ((State.empty dom dR).after (run.take k)) r.ctx cap := by
  obtain ⟨hk, hr⟩ := List.getElem?_eq_some_iff.mp h
  have hs := allSteps_at hR.guar.memorySafe hk
  have hc := allSteps_at hR.guar.confinement hk
  rw [hr] at hs hc
  cases r with
  | access c v ev a d => cases hu; exact hs.1
  | free c v d shp => cases hu; exact hs.1
  | quarantine c v => cases hu; exact hs
  | protect c v => cases hu; exact hs
  | crypto c key n p al d => cases hu; exact hs.1
  | wrap c key dest => cases hu; exact hs.1
  | erase c v => cases hu; exact hs.1
  | persist c v => cases hu; exact hs
  | revoke c v => cases hu; exact hs
  | grant c d cap' a => cases hu; exact hc
  | share c d cap' => cases hu; exact hc
  | _ => cases hu

/-- B finds the handle a step of A uses held by the step's context. -/
theorem holds_of_use {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {k : Nat} {r : Step} {cap : Cap} (h : run[k]? = some r) (hu : r.capUsed = some cap) :
    (readX dom dR run).Holds r.ctx (toHandle cap) k := by
  have hk : k < run.length := (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨g, hg, hgive, hnone⟩ := held_inv dom run dom k (Nat.le_of_lt hk) r.ctx cap (usable_of_use hR h hu).1
    (notEnded_of_use hR h hu)
  have hhw : (readStep ((State.empty dom dR).after (run.take k)) (readRun (State.empty dom dR) [] (run.take k)) r).ofHw =
      false := by
    rw [readStep_ofHw]
    cases r <;> first | rfl | cases hu
  exact holds_of_given hR.sw (Nat.le_refl k) (ev_of_run h) (Or.inl ⟨ctx_of_run hR h, hhw⟩)
    (fun l _ h1 h2 _ => absurd h2 (by omega)) hg hgive hnone

theorem run_grant_of {dom : Ctx → Domain} {run : Run} {k : Nat} {d c : Ctx} {h : Handle} {a : Option Nat}
    {shp : Nat} (he : (readX dom dR run).event k = some (.grant d c h a shp)) :
    ∃ cap a' shp', run[k]? = some (.grant d c cap a' shp') ∧ toHandle cap = h := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | grant d' c' cap' a' shp' =>
    injection hs with h1 h2 h3 _ _
    subst h1 h2
    exact ⟨cap', a', shp', rfl, h3.symm⟩
  | _ => cases hs

theorem run_share_of {dom : Ctx → Domain} {run : Run} {k : Nat} {d c : Ctx} {h : Handle} {shp : Nat}
    (he : (readX dom dR run).event k = some (.share d c h shp)) :
    ∃ cap shp', run[k]? = some (.share d c cap shp') ∧ toHandle cap = h := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | share d' c' cap' shp' =>
    injection hs with h1 h2 h3 _
    subst h1 h2
    exact ⟨cap', shp', rfl, h3.symm⟩
  | _ => cases hs

theorem run_protect_of {dom : Ctx → Domain} {run : Run} {k : Nat} {c : Ctx} {h : Handle}
    (he : (readX dom dR run).event k = some (.protect c h)) :
    ∃ via, run[k]? = some (.protect c via) ∧ toHandle via = h := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | protect c' via =>
    injection hs with h1 h2
    subst h1
    exact ⟨via, rfl, h2.symm⟩
  | _ => cases hs

/-- The cell of a handle a context holds when another context forces it out was created before the forced exit
    in B's happens-before, when this holds for every use of a handle before `n`: the handle was given to the
    context by an event that synchronises with the exit. -/
theorem created_preempt {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    (n : Nat) (ihU : ∀ k, k < n → ∀ r cap, run[k]? = some r → r.capUsed = some cap →
      ∃ a size o lb kd p, (readX dom dR run).Created a cap.loc size cap.gen o lb kd p ∧ Hb (readX dom dR run) a k) :
    ∀ s, s ≤ n → ∀ c₀ c'' cap shp, run[s]? = some (.preempt c₀ c'' shp) →
      cap ∈ ((State.empty dom dR).after (run.take s)).held c'' →
      ∃ a size o lb kd p, (readX dom dR run).Created a cap.loc size cap.gen o lb kd p ∧ Hb (readX dom dR run) a s := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
  intro hsn c₀ c'' cap _shp hrs hcap
  have hsl : s < run.length := (List.getElem?_eq_some_iff.mp hrs).1
  obtain ⟨g, hgs, hgive, hnone⟩ := held_inv' dom run dom s (Nat.le_of_lt hsl) c'' cap hcap
  have hes := reading_at_step (s₀ := State.empty dom dR) hrs
  have hsw : ∀ e, (readX dom dR run).event g = some e → (e.ctx = c'' ∧ e.ofHw = false) →
      Hb (readX dom dR run) g s := fun e he hc =>
    Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hgs, Or.inl ⟨c₀, c'', _, e, _, hes, he, Or.inl hc⟩⟩)))))
  -- a grant or share to the context synchronises with its forced exit
  have hord : ∀ r, run[g]? = some r → ((∃ d h a shp, r = .grant d c'' h a shp) ∨ (∃ d h shp, r = .share d c'' h shp)) →
      Hb (readX dom dR run) g s := by
    intro r hr hw
    have hw : (∃ c₁ h a shp, r = .grant c₁ c'' h a shp) ∨ ∃ c₁ h shp, r = .share c₁ c'' h shp := hw
    refine stepHb_read hR (StepHb.sync ⟨hgs, ?_⟩)
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨c₀, c'', _, _, hrs, hr, Or.inr hw, fun k h1 h2 hk => ?_⟩)))))))))
    exact hnone k h1 h2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ((crash_reading (dR := dR) (dom := dom)).mp hk))))))))
  rcases hgive with ⟨size, o, lb, kd, p, du, ly, shp, hge, _⟩ | ⟨d, a, shp2, hge⟩ | ⟨d, shp2, hge⟩ | ⟨h0, hge, hb0, hg0, _⟩ |
    ⟨c3, hs3, _shp, hge, _, hm3⟩
  · exact ⟨g, size, o, lb, kd, p, ⟨c'', du, ly, shp, hge⟩, hsw _ hge ⟨rfl, rfl⟩⟩
  · obtain ⟨cap', a', _, hrg, hcap'⟩ := run_grant_of hge
    have hc' := toHandle_inj hcap'
    subst hc'
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := ihU g (by omega) _ cap' hrg rfl
    exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb (hord _ hrg (Or.inl ⟨d, _, a', _, rfl⟩))⟩
  · obtain ⟨cap', _, hrg, hcap'⟩ := run_share_of hge
    have hc' := toHandle_inj hcap'
    subst hc'
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := ihU g (by omega) _ cap' hrg rfl
    exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb (hord _ hrg (Or.inr ⟨d, _, _, rfl⟩))⟩
  · obtain ⟨via, hrg, hvia⟩ := run_protect_of hge
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := ihU g (by omega) _ via hrg rfl
    have hl : via.loc = cap.loc := (congrArg Handle.base hvia).trans hb0
    have hg : via.gen = cap.gen := (congrArg Handle.gen hvia).trans hg0
    rw [hl, hg] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb (hsw _ hge ⟨rfl, rfl⟩)⟩
  · obtain ⟨hgl, hst⟩ := reading_at (hge : (readRun (State.empty dom dR) [] run)[g]? = _)
    obtain ⟨hrr, hhs⟩ := readStep_preempt_inv hst.symm
    rw [hhs] at hm3
    obtain ⟨cap0, hcap0, hch⟩ := List.mem_map.mp hm3
    have hc0 := toHandle_inj hch
    subst hc0
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := ih g hgs (by omega) c'' c3 cap0 _
      (by rw [List.getElem?_eq_getElem hgl, hrr]) hcap0
    exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb (hsw _ hge ⟨rfl, rfl⟩)⟩

/-- The cell of a handle a step of A uses was created before the step in B's happens-before. -/
theorem created_hb {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    ∀ n k, k < n → ∀ r cap, run[k]? = some r → r.capUsed = some cap →
      ∃ a size o lb kd p, (readX dom dR run).Created a cap.loc size cap.gen o lb kd p ∧ Hb (readX dom dR run) a k := by
  intro n
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk r cap hr hu
    obtain ⟨s, hsk, hgives, _⟩ := holds_of_use hR hr hu
    have hsk' := hR.hb s k hsk
    rcases hgives with ⟨size, o, lb, kd, p, du, ly, shp, hes, _⟩ | ⟨d, a, shp2, hes⟩ | ⟨d, shp2, hes⟩ | ⟨h0, hes, hb0, hg0, _⟩ |
      ⟨c3, hs3, _shp, hes, _, hm3⟩
    · exact ⟨s, size, o, lb, kd, p, ⟨r.ctx, du, ly, shp, hes⟩, hsk⟩
    · obtain ⟨cap', a', _, hrs, hcap⟩ := run_grant_of hes
      obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := ih s (by omega) _ cap' hrs rfl
      have hl : cap'.loc = cap.loc := congrArg Handle.base hcap
      have hg : cap'.gen = cap.gen := congrArg Handle.gen hcap
      rw [hl, hg] at hcr
      exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb hsk⟩
    · obtain ⟨cap', _, hrs, hcap⟩ := run_share_of hes
      obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := ih s (by omega) _ cap' hrs rfl
      have hl : cap'.loc = cap.loc := congrArg Handle.base hcap
      have hg : cap'.gen = cap.gen := congrArg Handle.gen hcap
      rw [hl, hg] at hcr
      exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb hsk⟩
    · obtain ⟨via, hrs, hvia⟩ := run_protect_of hes
      obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := ih s (by omega) _ via hrs rfl
      have hl : via.loc = cap.loc := (congrArg Handle.base hvia).trans hb0
      have hg : via.gen = cap.gen := (congrArg Handle.gen hvia).trans hg0
      rw [hl, hg] at hcr
      exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb hsk⟩
    · obtain ⟨hsl, hst⟩ := reading_at (hes : (readRun (State.empty dom dR) [] run)[s]? = _)
      obtain ⟨hrr, hhs⟩ := readStep_preempt_inv hst.symm
      rw [hhs] at hm3
      obtain ⟨cap0, hcap0, hch⟩ := List.mem_map.mp hm3
      have hc0 := toHandle_inj hch
      subst hc0
      obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_preempt hR n ih s (by omega) _ c3 cap0 _
        (by rw [List.getElem?_eq_getElem hsl, hrr]) hcap0