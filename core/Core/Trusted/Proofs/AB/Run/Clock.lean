module

public import Core.Trusted.Proofs.AB.Run.Time
public import Core.Trusted.Proofs.AB.Run.DomainDet

/-
  What a clock goes by is the same on both sides: at every point of a run of A the reading is in A's start, and the
  ticks B's clock of a context counts there are the steps A's clock of it counts.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- The domain of context `c` at an event of it is A's. -/
theorem domainAt_run {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {c : Ctx} {τ : Nat} {e : Ev} {u : CSys} (hu : u.ref = (State.empty dom dR).after (run.take τ))
    (he : (readX dom dR ua run).event τ = some e) (hctx : e.ctx = c) (hhw : e.ofHw = false)
    (hst : u.ref.started c = true) : (readX dom dR ua run).DomainAt c τ (u.ref.dom c) := by
  rw [hu] at hst ⊢
  exact domainAt_of hR.origin hR.guar.confinement hR.guar.outsideCleared (hR.guar.faithful hR.coh)
      (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) he hctx hhw hst

/-- Every tick of the reading lies in the domain A charges it to. -/
theorem tickDom_domainAt {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    (k : Nat) (c' : Ctx) (d : Nat) (rd : Bool) (he : (readX dom dR ua run).event k = some (.tick c' d rd)) :
    (readX dom dR ua run).DomainAt c' k (tickDom dom dR run k) := by
  obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  have hget : run[k]? = some run[k] := List.getElem?_eq_getElem hk
  have ho := allSteps_at hR.origin hk
  cases hr : run[k] with
  | tick a b _rd =>
    rw [hr] at hstep ho
    cases hstep
    have hst : ((State.empty dom dR).after (run.take k)).started c' = true := by
      rcases ho with ⟨c0, hs, _, _, hc, _⟩ | ho | ⟨_, hTb, _⟩
      · have : c' = c0 := hc
        rw [this]
        exact hs
      · exact ho.elim
      · exact (hTb c' rfl).1
    have htd : tickDom dom dR run k = ((State.empty dom dR).after (run.take k)).dom c' := by
      unfold tickDom
      rw [hget, hr]
    rw [htd]
    exact domainAt_of hR.origin hR.guar.confinement hR.guar.outsideCleared (hR.guar.faithful hR.coh)
        (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) he rfl rfl hst
  | _ => rw [hr] at hstep; cases hstep

/-- Every tick and every transient run of the reading lies in the domain its context has in A there. -/
theorem charged_domainAt {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {k : Nat} {p : Ctx × Nat} (hp : (readX dom dR ua run).tickAt k = some p) :
    (readX dom dR ua run).DomainAt p.1 k (((State.empty dom dR).after (run.take k)).dom p.1) := by
  obtain ⟨e, he, het⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  have ho := allSteps_at hR.origin hk
  cases hr : run[k] with
  | tick a b _rd =>
    rw [hr] at hstep ho
    cases hstep
    cases het
    refine domainAt_of hR.origin hR.guar.confinement hR.guar.outsideCleared (hR.guar.faithful hR.coh)
      (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) he rfl rfl ?_
    rcases ho with ⟨c0, hs, _, _, hc, _⟩ | ho | ⟨_, hTb, _⟩
    · exact (show a = c0 from hc) ▸ hs
    · exact ho.elim
    · exact (hTb a rfl).1
  | spec a _ _ _ _ _ _ =>
    rw [hr] at hstep ho
    cases hstep
    cases het
    refine domainAt_of hR.origin hR.guar.confinement hR.guar.outsideCleared (hR.guar.faithful hR.coh)
      (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) he rfl rfl ?_
    rcases ho with ⟨c0, hs, _, _, hc, _⟩ | ho | ⟨_, hTb, _⟩
    · exact (show a = c0 from hc) ▸ hs
    · exact ho.elim
    · exact (hTb a rfl).1
  | _ =>
    rw [hr] at hstep
    cases hstep
    cases het

/-- At every point of the run the reading is in A's start. -/
theorem startNo_read {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (_ : RunOk decl hw dom dR run)
    {τ : Nat} (hτ : τ ≤ run.length) :
    (readX dom dR ua run).startNo τ = ((State.empty dom dR).after (run.take τ)).starts :=
  (ticks_read dom run (fun _ => true) τ hτ).1

/-- The ticks B's clock of `c` goes by at a point where `c` is in A's domain are the steps A's clock goes by there. -/
theorem clockTicks_read {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {c : Ctx} {τ : Nat} (hτ : τ ≤ run.length)
    (hdet : (readX dom dR ua run).domainAtDet c τ = ((State.empty dom dR).after (run.take τ)).dom c)
    (isolated : Domain → Bool) : (readX dom dR ua run).clockTicks isolated c τ =
      ((State.empty dom dR).after (run.take τ)).clockTicks isolated c := by
  rw [clockTicks_eq, hdet]
  refine (ticksBy_congr (fun _ _ => rfl) (fun _ _ => rfl) fun k p _ hp => ?_).trans
    (ticks_read dom run (fun d => !isolated (((State.empty dom dR).after (run.take τ)).dom c) ||
      d == ((State.empty dom dR).after (run.take τ)).dom c) τ hτ).2
  rw [show (readX dom dR ua run).domainAtDet p.1 k = _ from domainAtDet_readX_eq hR (charged_domainAt hR hp)]

end Gabbro.Core.AB
