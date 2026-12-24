module

public import Core.Trusted.Proofs.Code.AskRuns

/-
  Every finite run of machine A goes on as an infinite one on fair hardware (`fairRun_after`).
-/

@[expose] public section

namespace Gabbro.Core.Ref

variable {code : Code} {decl : Decl} {hw : Hw}

/-- One step more at the start leaves a run fair, unless it takes over a controller the hardware promises to deliver
    from. -/
theorem fairRun_cons {u₀ : CSys} {e : Option CEv} {state : Nat → CSys} {label : Nat → Option CEv}
    (h : FairRun code decl hw state label) (hk : hw.lineDelivered = true → ∀ c shp, decl.delivers c = true →
      e ≠ some (.env (.preempt (busSide c) c shp))) :
    FairRun code decl hw (fun n => n.casesOn u₀ state) (fun n => n.casesOn e label) := by
  refine ⟨fun h54 n c shp hc => ?_, fun c ho hc n => ?_, fun l n hd hp => ?_⟩
  · cases n with
    | zero => exact hk h54 c shp hc
    | succ n => exact h.1 h54 n c shp hc
  · obtain ⟨m, hm, h1⟩ := h.2.1 c ho (fun k => by
      obtain ⟨m, hm, h1⟩ := hc (k + 1)
      cases m with
      | zero => exact absurd hm (Nat.not_succ_le_zero k)
      | succ m => exact ⟨m, Nat.le_of_succ_le_succ hm, h1⟩) n
    exact ⟨m + 1, Nat.le_succ_of_le hm, h1⟩
  · obtain ⟨m, hm, h1⟩ := h.2.2 l n hd fun m hm => hp (m + 1) (Nat.le_succ_of_le hm)
    exact ⟨m + 1, Nat.le_succ_of_le hm, h1⟩

/-- A finite run is the start of an infinite one on fair hardware, where it keeps what the hardware promises of its
    interrupt controllers. -/
theorem fairRun_after {u₀ u : CSys} {es : List (Option CEv)} (h : ReachesBy (CStep code decl hw) u₀ es u)
    (hk : hw.lineDelivered = true → ∀ c shp, decl.delivers c = true →
      some (.env (.preempt (busSide c) c shp)) ∉ es) :
    ∃ state label, IsInfRun code decl hw u₀ state label ∧ FairRun code decl hw state label ∧ state es.length = u ∧
      ∀ i e, es[i]? = some e → label i = e := by
  induction h with
  | refl u =>
    obtain ⟨state, label, h1, h2, _⟩ := fairRun_exists code decl hw u
    exact ⟨state, label, h1, h2, h1.1, fun _ _ h => (by cases h)⟩
  | @cons u v w e es hs _ ih =>
    obtain ⟨state, label, h1, h2, h3, h4⟩ := ih fun h54 c shp hc hm => hk h54 c shp hc (List.mem_cons_of_mem _ hm)
    cases e with
    | none => exact (cstep_none_false hs).elim
    | some e =>
      refine ⟨_, _, Goal.infRun_cons hs h1, fairRun_cons h2 fun h54 c shp hc he => hk h54 c shp hc (he ▸
          List.mem_cons_self), h3, fun i x hx => ?_⟩
      cases i with
      | zero => exact Option.some.inj hx
      | succ i => exact h4 i x hx

end Gabbro.Core.Ref
