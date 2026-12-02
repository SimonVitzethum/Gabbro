module

public import Core.Trusted.Proofs.AB.Run.Facts

/-
  At every point of a crash-free code run of A that keeps A's guarantees, the facts the simulation of a
  context's step needs hold: what B's `take` and `pick` need at the context's next event, and the facts of an
  event-producing step (`EmitCtx`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- A crash-free run of A from the empty state whose steps have their origin and keep A's guarantees. -/
structure RunOk (decl : Decl) (hw : Hw) (dom : Ctx → Domain) (run : Run) : Prop where
  origin : AllSteps (State.empty dom) run (Origin decl hw)
  noCrash : ∀ r ∈ run, r ≠ .crash
  guar : RunGuarantees decl (State.empty dom) run

theorem RunOk.sw {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (h : RunOk decl hw dom run) :
    ∀ i j, Sw (Execution.ofList (readRun (State.empty dom) [] run) dom) i j → i < j :=
  reading_sw_forward dom h.origin h.noCrash h.guar.confinement h.guar.outsideCleared h.guar.faithful

theorem RunOk.hb {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (h : RunOk decl hw dom run) :
    ∀ i j, Hb (Execution.ofList (readRun (State.empty dom) [] run) dom) i j → i < j :=
  fun _ _ hb => hb_forward_of (ofList_po_forward _ dom) h.sw hb

theorem RunOk.wf {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (h : RunOk decl hw dom run) :
    (Execution.ofList (readRun (State.empty dom) [] run) dom).WellFormed :=
  reading_wf dom h.origin h.noCrash h.guar.confinement h.guar.outsideCleared h.guar.faithful

/-- What B's `take` needs at the next event of `c` from `τ` on holds for the newest answers A finds at `τ`. -/
theorem takeFacts_of {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (h : RunOk decl hw dom run)
    {τ : Nat} (hτ : τ ≤ run.length) {c : Ctx} {p : Nat × Ev} {rest : List (Nat × Ev)}
    (hhead : evsFrom (Execution.ofList (readRun (State.empty dom) [] run) dom) c τ = p :: rest) :
    TakeFacts (readRun (State.empty dom) [] run) dom c τ p.1
      (newestReceived ((State.empty dom).after (run.take τ)) c) := by
  obtain ⟨hτn, hn0, hc0, hfirst⟩ := evsFrom_head h.wf.domain _ τ rfl p rest hhead
  intro q
  have hrf := recv_facts dom run τ hτ c q
  constructor
  · intro m hm
    rw [hm] at hrf
    obtain ⟨hq, j, hj, hrj, hmax⟩ := hrf
    have hevj := reading_at_step (s₀ := State.empty dom) hrj
    refine ⟨j, hj, hevj, hq, Hb.po ⟨by omega, _, _, hevj, hn0, hc0.symm⟩, fun j' msg' hej' hq' hb' => ?_⟩
    have hj'n := h.hb _ _ hb'
    have hj'τ : j' < τ := by
      apply Nat.lt_of_not_le
      intro hge
      exact hfirst j' _ hge hj'n hej' rfl
    obtain ⟨hj'l, he'⟩ := reading_at hej'
    obtain ⟨m'', hr'', hmsg⟩ := readStep_recv_inv he'.symm
    have hle := hmax j' m'' hj'τ (by rw [List.getElem?_eq_getElem hj'l, hr''])
      (by rw [← hq', hmsg]; rfl)
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · exact Or.inl heq
    · exact Or.inr (Hb.po ⟨hlt, _, _, hej', hevj, rfl⟩)
  · intro hm j msg hej hq hb
    rw [hm] at hrf
    have hjn := h.hb _ _ hb
    have hjτ : j < τ := by
      apply Nat.lt_of_not_le
      intro hge
      exact hfirst j _ hge hjn hej rfl
    obtain ⟨hjl, he'⟩ := reading_at hej
    obtain ⟨m'', hr'', hmsg⟩ := readStep_recv_inv he'.symm
    exact hrf j m'' hjτ (by rw [List.getElem?_eq_getElem hjl, hr'']) (by rw [← hq, hmsg]; rfl)

/-- Every handle a running context holds at `τ` is held in B at its next event. -/
theorem pick_holds {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (h : RunOk decl hw dom run)
    {τ : Nat} (hτ : τ ≤ run.length) {c : Ctx} {p : Nat × Ev} {rest : List (Nat × Ev)}
    (hhead : evsFrom (Execution.ofList (readRun (State.empty dom) [] run) dom) c τ = p :: rest)
    (hend : ((State.empty dom).after (run.take τ)).ended c = false) :
    ∀ cap ∈ ((State.empty dom).after (run.take τ)).held c,
      (Execution.ofList (readRun (State.empty dom) [] run) dom).Holds c (toHandle cap) p.1 := by
  intro cap hcap
  obtain ⟨hτn, hn0, hc0, hfirst⟩ := evsFrom_head h.wf.domain _ τ rfl p rest hhead
  obtain ⟨g, hg, hgive, hnone⟩ := held_inv dom run dom τ hτ c cap hcap hend
  exact holds_of_given h.sw hτn hn0 hc0 (fun l e' h1 h2 he => hfirst l e' h1 h2 he) hg hgive hnone

/-- The facts of an event-producing step of a started context `c` at `τ`. -/
theorem emitCtx_of {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (h : RunOk decl hw dom run)
    {τ : Nat} (hτ : τ < run.length) {c : Ctx} {e : Ev}
    (he : (readRun (State.empty dom) [] run)[τ]? = some e) (hctx : e.ctx = c)
    (hst : ((State.empty dom).after (run.take τ)).started c = true) :
    EmitCtx ((State.empty dom).after (run.take τ)) c (readRun (State.empty dom) [] run)
      (readRun (State.empty dom) [] (run.take τ)) dom τ where
  hpre := fun k hk => (reading_get_prefix (State.empty dom) run hk (Nat.le_of_lt hτ)).symm
  hlen := readRun_take_length (State.empty dom) run (Nat.le_of_lt hτ)
  word := wordInv_run dom run h.noCrash τ (Nat.le_of_lt hτ)
  acc := accInv_readRun (State.empty dom) [] (run.take τ) (accInv_empty dom)
  cl := fun _ _ hc hg => cellLabel_agrees (Nat.le_of_lt hτ) dom hc hg
  dom := domainAt_of h.origin h.guar.confinement h.noCrash h.guar.outsideCleared h.guar.faithful he hctx hst
  hb := h.hb

end Gabbro.Core.AB
