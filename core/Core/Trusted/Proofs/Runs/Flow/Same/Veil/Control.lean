module

public import Core.Trusted.Proofs.Runs.Flow.Same.Veil.Beside
public import Core.Trusted.Proofs.Memory.Bytes
public import Core.Trusted.Proofs.Memory.Found

/-
  Two controls of a context that an observer at `ℓ` cannot tell apart: the same address, handles and labels, and the
  same numbers and messages but for what the bounds of the address let depend on an answer above `ℓ`.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The control holds what the bounds know. -/
structure Ctl.Known (L : Bound) (l : Ctl) : Prop where
  val : ∀ r v, L.val r = some v → l.reg r = v
  msg : ∀ k b m, L.msg k = some b → l.msg k = some m → Flows m.label b

/-- Two controls that differ in what may depend on an answer above `ℓ` alone. -/
structure Ctl.Beside (ℓ : Nat) (L : Bound) (l m : Ctl) : Prop where
  same : m = { l with reg := m.reg, msg := m.msg }
  reg : ∀ r, ¬ Above ℓ (L.num r) → m.reg r = l.reg r
  msg : ∀ k, (m.msg k).map (Msg.hide ℓ) = (l.msg k).map (Msg.hide ℓ)
  known : l.Known L
  known' : m.Known L

variable {ℓ : Nat} {L L' : Bound} {l m : Ctl}

theorem Ctl.Beside.refl (h : l.Known L) : l.Beside ℓ L l := ⟨by cases l; rfl, fun _ _ => rfl, fun _ => rfl, h, h⟩

theorem Ctl.Beside.symm (h : l.Beside ℓ L m) : m.Beside ℓ L l :=
  ⟨by rw [h.same], fun r hr => (h.reg r hr).symm, fun k => (h.msg k).symm, h.known', h.known⟩

theorem Ctl.Beside.pub (h : l.Beside ℓ L m) {r : Reg} (hr : L.Pub r) : m.reg r = l.reg r := h.reg r hr.not_above

theorem Ctl.Known.mono (h : l.Known L) (hL : L.Le L') : l.Known L' := by
  refine ⟨fun r v h1 => h.val r v (hL.val r v h1), fun k b m h1 h2 => ?_⟩
  have h3 := hL.msg k
  rw [h1] at h3
  cases h4 : L.msg k with
  | none => rw [h4] at h3; exact h3.elim
  | some a => rw [h4] at h3; exact Flows.through (h.msg k a m h4 h2) h3

theorem Ctl.Beside.mono (h : l.Beside ℓ L m) (hL : L.Le L') : l.Beside ℓ L' m :=
  ⟨h.same, fun r hr => h.reg r fun h1 => hr (h1.mono (hL.num r)), h.msg, h.known.mono hL, h.known'.mono hL⟩

/-- What only the number registers `ws` tell apart from a control that keeps to the bounds, keeps to them behind a
    write of `ws`. -/
theorem Ctl.Known.wrote (h : l.Known L) (ws : List Reg) {l' : Ctl} (hr : ∀ r, r ∉ ws → l'.reg r = l.reg r)
    (hm : l'.msg = l.msg) : l'.Known (L.wrote ws) := by
  refine ⟨fun r v h1 => ?_, fun k b m h1 h2 => h.msg k b m h1 (hm ▸ h2)⟩
  change (if r ∈ ws then none else L.val r) = some v at h1
  split at h1
  · cases h1
  · next h2 => exact (hr r h2).trans (h.val r v h1)

/-- Both controls write the registers `ws`, with the same numbers. -/
theorem Ctl.Beside.wrote (h : l.Beside ℓ L m) (ws : List Reg) {l' m' : Ctl}
    (hs : m' = { l' with reg := m'.reg, msg := m'.msg })
    (hl : ∀ r, r ∉ ws → l'.reg r = l.reg r) (hm : ∀ r, r ∉ ws → m'.reg r = m.reg r) (hw : ∀ r ∈ ws, m'.reg r =
    l'.reg r) (gl : l'.msg = l.msg) (gm : m'.msg = m.msg) : l'.Beside ℓ (L.wrote ws) m' := by
  refine ⟨hs, fun r hr => ?_, fun k => by rw [gl, gm]; exact h.msg k, h.known.wrote ws hl gl, h.known'.wrote ws hm gm⟩
  by_cases h1 : r ∈ ws
  · exact hw r h1
  · rw [hl r h1, hm r h1]
    refine h.reg r fun h2 => hr ?_
    show Above ℓ (if r ∈ ws then some 0 else L.num r)
    rw [if_neg h1]
    exact h2

/-- Nothing written, on at the same address. -/
theorem Ctl.Beside.goto (h : l.Beside ℓ L m) {l' m' : Ctl} (hs : m' = { l' with reg := m'.reg, msg := m'.msg })
    (hl : l'.reg = l.reg) (hm : m'.reg = m.reg) (gl : l'.msg = l.msg) (gm : m'.msg = m.msg) :
    l'.Beside ℓ (L.wrote []) m' :=
  h.wrote [] hs (fun _ _ => by rw [hl]) (fun _ _ => by rw [hm]) (fun _ h1 => nomatch h1) gl gm

/-- Both write the register `r`, with numbers that differ in secrets alone. -/
theorem Ctl.Beside.set (h : l.Beside ℓ L m) (r : Reg) (b : Option Nat) (x : Option Nat) {l' m' : Ctl}
    (hs : m' = { l' with reg := m'.reg, msg := m'.msg }) {v v' : Nat} (hl : l'.reg = upd l.reg r v)
        (hm : m'.reg = upd m.reg r v')
    (hv : ¬ Above ℓ b → v' = v) (hx : ∀ n, x = some n → v = n ∧ v' = n) (gl : l'.msg = l.msg) (gm : m'.msg = m.msg) :
    l'.Beside ℓ (L.set r b x) m' := by
  have hk : ∀ {l l' : Ctl} {v : Nat}, l.Known L → l'.reg = upd l.reg r v → (∀ n, x = some n → v = n) → l'.msg = l.msg →
      l'.Known (L.set r b x) := by
    intro l l' v h hl hx gl
    refine ⟨fun q n h1 => ?_, fun k b m h1 h2 => h.msg k b m h1 (gl ▸ h2)⟩
    change upd L.val r x q = some n at h1
    rw [hl]
    unfold upd at h1 ⊢
    split at h1
    · next h2 => rw [if_pos h2]; exact hx n h1
    · next h2 => rw [if_neg h2]; exact h.val q n h1
  refine ⟨hs, fun q hq => ?_, fun k => by rw [gl, gm]; exact h.msg k, hk h.known hl (fun n h => (hx n h).1) gl,
    hk h.known' hm (fun n h => (hx n h).2) gm⟩
  change ¬ Above ℓ (upd L.num r b q) at hq
  rw [hl, hm]
  unfold upd at hq ⊢
  by_cases h1 : q = r
  · rw [if_pos h1] at hq
    rw [if_pos h1, if_pos h1]
    exact hv hq
  · rw [if_neg h1] at hq
    rw [if_neg h1, if_neg h1]
    exact h.reg q hq

/-- Both take a message, with images that show the observer the same. -/
theorem Ctl.Beside.took (h : l.Beside ℓ L m) (k : Reg) (b : Option Nat) {l' m' : Ctl}
    (hs : m' = { l' with reg := m'.reg, msg := m'.msg }) {x x' : Option Msg} (hl : l'.msg = upd l.msg k x)
        (hm : m'.msg = upd m.msg k x') (hv : x'.map
    (Msg.hide ℓ) = x.map (Msg.hide ℓ)) (hx : ∀ c y, b = some c → x = some y → Flows y.label c) (gl : l'.reg = l.reg)
    (gm : m'.reg = m.reg) : l'.Beside ℓ { L with msg := upd L.msg k b } m' := by
  have hx' : ∀ c y, b = some c → x' = some y → Flows y.label c := by
    rintro c y h1 rfl
    cases x with
    | none => cases hv
    | some z => rw [(Msg.of_hide (Option.some.inj hv)).2.1]; exact hx c z h1 rfl
  have hk : ∀ {l l' : Ctl} {x : Option Msg}, l.Known L → l'.msg = upd l.msg k x →
      (∀ c y, b = some c → x = some y → Flows y.label c) → l'.reg = l.reg → l'.Known
          { L with msg := upd L.msg k b } := by
    intro l l' x h hl hx gl
    refine ⟨fun q n h1 => gl ▸ h.val q n h1, fun q c y h1 h2 => ?_⟩
    change upd L.msg k b q = some c at h1
    rw [hl] at h2
    unfold upd at h1 h2
    split at h1
    · next h3 => rw [if_pos h3] at h2; exact hx c y h1 h2
    · next h3 => rw [if_neg h3] at h2; exact h.msg q c y h1 h2
  refine ⟨hs, fun q hq => by rw [gl, gm]; exact h.reg q hq, fun q => ?_, hk h.known hl hx gl, hk h.known' hm hx' gm⟩
  rw [hl, hm]
  unfold upd
  split
  · exact hv
  · exact h.msg q

/-- Both are cleared. -/
theorem Ctl.Beside.cleared (h : l.Beside ℓ L m) : l.cleared.Beside ℓ { L with val := fun _ => none } m.cleared := by
  have hp : m.pc = l.pc := by rw [h.same]
  have hk : ∀ l : Ctl, l.cleared.Known { L with val := fun _ => none } := fun l =>
    ⟨fun _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
  have hc : m.cleared = l.cleared := by
    unfold Ctl.cleared
    rw [hp]
  rw [hc]
  exact .refl (hk l)

end Gabbro.Core.Ref
