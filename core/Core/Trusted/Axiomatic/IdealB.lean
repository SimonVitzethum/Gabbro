module

public import Core.Trusted.Ideal
public import Core.Trusted.Axiomatic.Behaviour

/- Machine B as the ideal construction reads it. -/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- A share, grant or forced exit among `evs` passed on the cell at `loc`, as A's `sharedCells`. -/
def sharedIn (evs : List Ev) (loc : Nat) : Bool :=
  evs.any fun e => match e with
    | .share _ _ h => h.base == loc
    | .grant _ _ h _ => h.base == loc
    | .preempt _ _ hs => hs.any fun h => h.base == loc
    | _ => false

/-- Since `c`'s last tick an answer, grant, share or forced-out handles reached `c` (what take/pick reads). -/
def arrivedSince (evs : List Ev) (c : Ctx) : Bool :=
  (evs.reverse.takeWhile fun e => match e with
    | .tick c' _ => c' != c
    | _ => true).any fun e => match e with
    | .recv c' _ => c' == c
    | .grant _ d _ _ => d == c
    | .share _ d _ => d == c
    | .preempt c₀ _ _ => c₀ == c
    | _ => false

/-- The word `l` lies in the durable region `dur`, as A's `State.inDurable`. -/
def inDurableB (dur : Option (Nat × Nat)) (l : Nat) : Bool :=
  match dur with
  | some (b, n) => decide (b ≤ l ∧ l < b + n)
  | none => false

/-- Another context or the outside can see the event after `evs`, as A's `visibleTo` (a durable store counts, as A's `readsOthers`); the tick of `c` is visible when. -/
def visibleAfter (dur : Option (Nat × Nat)) (evs : List Ev) : Ev → Bool
  | .access h e _ _ => e.order.atomic || sharedIn evs h.base || (e.kind.writes && inDurableB dur e.loc)
  | .clause .. => false
  | .glitch .. => false
  | .tick c _ => arrivedSince evs c
  | .touch .. => false
  | .spec .. => false
  | _ => true

/-- The event is the environment's: answer, fault, crash, transient run, outside touch, write-back, or an
    outside party's event. -/
def Ev.ofEnv (outside : Ctx → Bool) : Ev → Bool
  | .recv .. => true
  | .fault .. => true
  | .crash => true
  | .spec .. => true
  | .noise .. => true
  | .writeBack .. => true
  | .glitch .. => true
  | e => outside e.ctx

/-- The step adding the event after `evs` is shown, as in A (transient runs and faults hidden here;
    `implB` shows transient runs as probes). -/
def Ev.shown (outside : Ctx → Bool) (dur : Option (Nat × Nat)) (evs : List Ev) : Ev → Bool
  | .spec .. => false
  | e => e.ofEnv outside || visibleAfter dur evs e

/-- The first events of `x`, in the order of their indices, are `evs`. -/
def Execution.StartsWith (x : Execution) (evs : List Ev) : Prop :=
  evs.length ≤ x.size ∧ ∀ i, i < evs.length → x.event i = evs[i]?

/-- An event creates, ends or accesses the cell or word at `a`. A whole-cell event names only its base
    (`Handle` carries no extent): it touches every `a` from its base up. -/
def Ev.touchesAt (e : Ev) (a : Nat) : Bool :=
  match e with
  | .alloc _ base size .. => decide (base ≤ a ∧ a < base + size)
  | .free _ h _ | .erase _ h | .persist _ h | .quarantine _ h | .revoke _ h | .protect _ h
    | .grant _ _ h _ | .share _ _ h => h.base ≤ a
  | .access _ ev _ _ => ev.loc == a
  | .crypto _ key nonce .. => key.base ≤ a ||
      (match nonce with | some (l, _) => l == a | none => false)
  | .wrap _ key dest => key.base ≤ a || dest == a
  | .ctEq _ x y .. => x.base == a || y.base == a
  | .fault l _ => l == a
  | .writeBack l => l == a
  | .endCtx _ | .preempt .. | .spec .. => true
  | _ => false

/-- An event `x` changes the state machine B's transient run `e` reads. -/
def Ev.probeTouchesEv (p x : Ev) : Bool :=
  match p with
  | .spec c .. => match x with
    | .recv d _ | .glitch d .. | .protect d _ | .switchDomain d _ | .endCtx d => d == c
    | .grant _ d _ _ | .share _ d _ | .spawn _ d _ => d == c
    | .access _ e .. => e.kind.writes
    | .alloc .. | .free .. | .erase .. | .persist .. | .quarantine .. | .revoke .. | .crypto ..
      | .wrap .. | .fault .. | .writeBack .. | .preempt .. | .tick .. | .touch .. | .noise ..
      | .spec .. | .crash => true
    | _ => false
  | _ => false

/-- Executions `E` as an implementation machine: a step adds the next event of an execution starting with the events so far; faults are error steps, transient runs probes;. -/
def implB (E : Execution → Prop) (outside : Ctx → Bool) (dur : Option (Nat × Nat)) : IdealRun.Impl where
  State := List Ev
  Label := Ev × Bool
  step evs l evs' := ∃ e x, E x ∧ x.StartsWith (evs ++ [e]) ∧ evs' = evs ++ [e] ∧
    l = some (e.untimed, e.shown outside dur evs)
  actor _ l := match l with
    | some (e, _) => if e.ofEnv outside then none else some e.ctx
    | none => none
  visible l := match l with
    | some (.fault .., _) => false
    | some (.glitch .., _) => false
    | some (.preempt .., _) => true
    | some (.crash, _) => true
    | some (_, v) => v
    | none => false
  error l := match l with
    | some (.fault .., _) => true
    | some (.glitch .., _) => true
    | _ => false
  probe l := match l with
    | some (.spec c .., _) => some c
    | _ => none
  equiv a b := a.Perm b ∧
    (∀ e, (∃ x, E x ∧ x.StartsWith (a ++ [e])) →
      (∃ x, E x ∧ x.StartsWith (b ++ [e])) ∧ e.shown outside dur a = e.shown outside dur b) ∧
    (∀ e, (∃ x, E x ∧ x.StartsWith (b ++ [e])) →
      (∃ x, E x ∧ x.StartsWith (a ++ [e])) ∧ e.shown outside dur b = e.shown outside dur a)
  equiv_refl _ := ⟨List.Perm.refl _, fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩
  equiv_symm {a b} h := ⟨h.1.symm, h.2.2, h.2.1⟩
  equiv_trans {a b c} h₁ h₂ := ⟨h₁.1.trans h₂.1,
    fun e he => by
      obtain ⟨hb, hs1⟩ := h₁.2.1 e he
      obtain ⟨hc, hs2⟩ := h₂.2.1 e hb
      exact ⟨hc, hs1.trans hs2⟩,
    fun e he => by
      obtain ⟨hb, hs1⟩ := h₂.2.2 e he
      obtain ⟨ha, hs2⟩ := h₁.2.2 e hb
      exact ⟨ha, hs1.trans hs2⟩⟩
  equiv_done {a b} c h hd l u hs ha := by
    obtain ⟨e, _x, _hx, hst, rfl, rfl⟩ := hs
    obtain ⟨hx2, hs2⟩ := h.2.2 e ⟨_x, _hx, hst⟩
    obtain ⟨x2, hx3, hst3⟩ := hx2
    exact hd _ _ ⟨e, x2, hx3, hst3, rfl, by rw [hs2]⟩ ha
  equiv_next {a b} l h hs := by
    obtain ⟨u, e, _x, _hx, hst, rfl, rfl⟩ := hs
    obtain ⟨hx2, hs2⟩ := h.2.1 e ⟨_x, _hx, hst⟩
    obtain ⟨x2, hx3, hst3⟩ := hx2
    exact ⟨b ++ [e], ⟨e, x2, hx3, hst3, rfl, by rw [hs2]⟩, rfl⟩
  faultLoc l := match l with
    | some (.fault a _, _) => some a
    | _ => none
  touches l a := match l with
    | some (e, _) => e.touchesAt a
    | none => false
  probeTouches e x := match e, x with
    | some (pe, _), some (xe, _) => pe.probeTouchesEv xe
    | _, _ => true
  strikes l := match l with
    | some (.glitch c .., _) => some c
    | _ => none
  forces l := match l with
    | some (.preempt _ c' _, _) => some c'
    | _ => none
  endsAll l := match l with
    | some (.crash, _) => true
    | _ => false
  forces_visible := by
    intro l c h; cases l with
    | none => cases h
    | some p => obtain ⟨e, v⟩ := p; cases e <;> first | rfl | cases h
  endsAll_visible := by
    intro l h; cases l with
    | none => cases h
    | some p => obtain ⟨e, v⟩ := p; cases e <;> first | rfl | cases h

end Gabbro.Core.Axiomatic
