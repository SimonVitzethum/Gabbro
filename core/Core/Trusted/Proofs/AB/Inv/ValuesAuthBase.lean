module
public import Core.Trusted.Proofs.AB.Sim.Silent
public import Core.Trusted.Proofs.AB.Runtime.Seen
public import Core.Trusted.Proofs.AB.Runtime.Seen.ShownIn
/-
  The shown-update characterisation of the visible invariant, split out of `ValuesAuth`
  for size.
-/
@[expose] public section
namespace Gabbro.Core.AB
open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}
/-- The facts at point `τ` of an A run, in state `s` with the reading `pre` so far and the whole reading `evs`. -/
structure EmitCtx (s : State) (c : Ctx) (evs pre : List Ev) (domB : Ctx → Nat) (dR : Option (Nat × Nat)) (ua : Nat → Nat) (τ : Nat) :
    Prop where
  durEq : s.durRegion = dR
  hpre : ∀ k, k < τ → pre[k]? = evs[k]?
  hlen : pre.length = τ
  vis : VisInv s pre
  cl : ∀ cap cell, s.cells cap.loc = some cell → cap.gen = cell.gen →
    cell.state ≠ CellState.freed →
    (Execution.ofList evs domB dR (ua0 := ua)).CellLabel τ (toHandle cap) (cellLabel s cap)
  dom : (Execution.ofList evs domB dR (ua0 := ua)).DomainAt c τ (s.dom c)
  hb : ∀ i j, Hb (Execution.ofList evs domB dR (ua0 := ua)) i j → i < j
  fresh : FreshGen (Execution.ofList evs domB dR (ua0 := ua))
  cov : CovInv pre
  here : (evs[τ]?).isSome = true
  take : TakeFacts evs domB dR ua c τ τ (newestReceived s c)
  held : ∀ c', (Execution.ofList evs domB dR (ua0 := ua)).heldList c' τ = (s.held c').map toHandle
  locksAt : (Execution.ofList evs domB dR (ua0 := ua)).locksAt τ = s.locks
  ticketsAt : (Execution.ofList evs domB dR (ua0 := ua)).ticketsAt τ = (s.ticket, s.nextTicket)
  cells : ∀ b, (Execution.ofList evs domB dR (ua0 := ua)).cellsAt τ b =
    (s.cells b).map fun c => (c.size, c.gen, c.state)
  startedB : ∀ c', s.started c' = true → c' = 0 ∨ ∃ k c0 d, evs[k]? = some (.spawn c0 c' d) ∧ k < τ ∧
      ∀ m, k < m → m < τ → evs[m]? ≠ some .crash ∧ evs[m]? ≠ some .crashWarm
  endedB : ∀ c', s.ended c' = false → ∀ e shp, e < τ →
      (evs[e]? = some (.endCtx c' shp) ∨ ∃ c0 hs shp, evs[e]? = some (.preempt c0 c' hs shp)) →
        ∃ k, e ≤ k ∧ k < τ ∧ (evs[k]? = some .crash ∨ evs[k]? = some .crashWarm)
  shapeEq : s.shapeLab = (Execution.ofList evs domB dR (ua0 := ua)).shapeAt τ
  poolEq : s.poolLab = (Execution.ofList evs domB dR (ua0 := ua)).poolAt τ
  createdLab : ∀ cap, (Execution.ofList evs domB dR (ua0 := ua)).createdLabelAt (toHandle cap) τ =
      cellLabel s cap
  noUnd : ∀ (l v i : Nat), pre[i]? ≠ some (Ev.undWrite l v)
  /-- Fresh words of A at the point are exactly the words fresh in the reading at `τ`. -/
  freshIn : ∀ l, l ∈ s.freshFree ↔ (Execution.ofList evs domB dR (ua0 := ua)).FreshIn τ l
  /-- Every access of the reading touches bytes hardware accesses at once. -/
  partOk : ∀ (u : Nat) h e a d, evs[u]? = some (Ev.access h e a d) → e.part.Ok

/-- An `alloc` finds the same room on both machines. -/
theorem EmitCtx.roomEq {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {dR : Option (Nat × Nat)}
    {ua : Nat → Nat} {τ : Nat} (E : EmitCtx s c evs pre domB dR ua τ) (hw : Hw) :
    s.room hw = (Execution.ofList evs domB dR (ua0 := ua)).roomAt hw τ := by
  rw [State.room, Execution.roomAt, E.shapeEq, E.poolEq]

/-- The cells take the same words on both machines. -/
theorem EmitCtx.sizesEq {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {dR : Option (Nat × Nat)}
    {ua : Nat → Nat} {τ : Nat} (E : EmitCtx s c evs pre domB dR ua τ) :
    (Execution.ofList evs domB dR (ua0 := ua)).sizesAt τ = s.sizes := by
  funext b
  rw [Execution.sizesAt, State.sizes, E.cells b]
  cases s.cells b <;> rfl

/-- The update a word shows after `pre` is an update among them, and A's word holds its value. -/
theorem shownUpdate_vis {s : State} {evs pre : List Ev} {τ : Nat} (hvis : VisInv s pre)
    (hpre : ∀ k, k < τ → pre[k]? = evs[k]?) (hlen : pre.length = τ)
    (huw : ∀ (l v i : Nat), pre[i]? ≠ some (Ev.undWrite l v)) {addr : Loc} {i : Nat}
    (hv : visibleUpdate s.durRegion pre addr = some i) :
    i < τ ∧ ((∃ h e a d, evs[i]? = some (.access h e a d) ∧ e.kind.writes = true ∧ e.loc = addr ∧
        e.value = s.word addr) ∨
      (((∃ c base size gen owner label kind purpose dur ly shp,
          evs[i]? = some (.alloc c base size gen owner label kind purpose dur ly shp)) ∨
        (∃ c h, evs[i]? = some (.erase c h))) ∧ s.word addr = 0) ∨
      (∃ l' w h e, evs[i]? = some (.drainDev l') ∧ l' = addr ∧ evs[w]? = some (.devWrite h e) ∧
        e.kind.writes = true ∧ e.loc = addr ∧ e.value = s.word addr ∧ w < i ∧
        (∀ w' h' e', w < w' → w' < i → evs[w']? = some (.devWrite h' e') →
          e'.kind.writes = true → e'.loc ≠ addr ∨
            ∃ k, w' < k ∧ k < i ∧ (evs[k]? = some (.drainDev addr) ∨ evs[k]? = some .crash ∨
              (∃ d, evs[k]? = some (.resetDev d)) ∨
              (∃ v, evs[k]? = some (.drainDevTo h' e' v) ∧
                identAlive (fun j => evs[j]?) addr h' e' w' (k + 1) = false))) ∧
        (∀ k, w < k → k < i → evs[k]? ≠ some (.drainDev addr)) ∧
        (∀ k, w < k → k < i → evs[k]? ≠ some .crash) ∧
        (∀ k, w < k → k < i → ∀ d, evs[k]? ≠ some (.resetDev d)) ∧
        (∀ k, w < k → k < i → ∀ h' e' v, evs[k]? ≠ some (.drainDevTo h' e' v) ∨ ¬(h' = h ∧ e' = e) ∨
          identAlive (fun j => evs[j]?) addr h e w (k + 1) = true)) ∨
      (∃ h' e' v w, evs[i]? = some (.drainDevTo h' e' v) ∧ e'.loc = addr ∧
        evs[w]? = some (.devWrite h' e') ∧ e'.kind.writes = true ∧ e'.loc = addr ∧
        v = s.word addr ∧ w < i ∧
        (∀ k, w < k → k < i → evs[k]? ≠ some (.drainDev addr) ∧ evs[k]? ≠ some .crash ∧
          (∀ d, evs[k]? ≠ some (.resetDev d)) ∧
          ∀ h'' e'' v'', evs[k]? = some (.drainDevTo h'' e'' v'') → ¬(h'' = h' ∧ e'' = e') ∨
            identAlive (fun j => evs[j]?) e'.loc h' e' w (k + 1) = true)) ∨
      (∃ c base size gen owner label kind purpose dur ly shp content,
          evs[i]? = some (.allocFresh c base size gen owner label kind purpose dur ly shp content) ∧
            base ≤ addr ∧ addr < base + size ∧ content addr = s.word addr) ∨
      (∃ l, (Execution.ofList evs domB dR (ua0 := ua)).ResetsAt i l ∧ s.word addr = 0) ∨
      evs[i]? = some (.fault addr (s.word addr))) := by
  rw [hvis.word addr, hv]
  exact shownUpdate_in hpre hlen huw hv

end Gabbro.Core.AB
