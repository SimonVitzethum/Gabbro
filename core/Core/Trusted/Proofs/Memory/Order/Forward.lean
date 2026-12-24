module

public import Core.Trusted.Axiomatic.OfEvents
public import Core.Trusted.Proofs.Memory.Bytes

/- Synchronisation goes forward in the index, the order through device memory included, and depends only on the events
   up to its end; and a run whose events synchronise nothing has no synchronisation. -/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

theorem canonical_lt {ev : Nat → Option Ev} {i j : Nat} (h : canonicalHandoff ev i j) : i < j := h.1

theorem canonical_ev {ev : Nat → Option Ev} {i j : Nat} (h : canonicalHandoff ev i j) : ∃ e, ev j = some e := by
  rcases h.2 with ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, h | h⟩ | ⟨_, _, _, _, _, _, h, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h | ⟨_, h⟩, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h⟩ |
    ⟨_, _, _, _, h⟩ <;> exact ⟨_, h⟩

/-- The order through a device goes from what stands ahead of the write over the read to what stands behind it. -/
theorem ThroughDevice.span {x : Execution} {i j : Nat} (hpo : ∀ a b, x.po a b → a < b) (h : x.ThroughDevice i j) :
    ∃ w r, i ≤ w ∧ w < r ∧ r ≤ j ∧ ∃ e, x.event j = some e := by
  obtain ⟨w, r, _, _, _, _, _, _, _, _, -, hr, -, -, -, -, hwr, -, ha, hb⟩ := h
  refine ⟨w, r, ?_, hwr, ?_, ?_⟩
  · rcases ha with ⟨h, -⟩ | ⟨h, -⟩
    · exact Nat.le_of_eq h
    · exact Nat.le_of_lt (hpo _ _ h)
  · rcases hb with ⟨h, -⟩ | ⟨h, -⟩
    · exact Nat.le_of_eq h.symm
    · exact Nat.le_of_lt (hpo _ _ h)
  · rcases hb with ⟨h, -⟩ | ⟨-, h⟩
    · exact ⟨_, h ▸ hr⟩
    · exact ⟨_, h⟩

theorem ThroughDevice.lt {x : Execution} {i j : Nat} (hpo : ∀ a b, x.po a b → a < b) (h : x.ThroughDevice i j) :
    i < j := by
  obtain ⟨w, r, h1, h2, h3, -⟩ := ThroughDevice.span hpo h
  omega

/-- What a handle names is settled by the events before. -/
theorem DeviceAt.carry {f g : Nat → Option Ev} {n i : Nat} {h : Handle} (hfg : ∀ k, k < n → g k = f k) (hi : i ≤ n)
    (H : DeviceAt f i h) : DeviceAt g i h := by
  obtain ⟨a, c, s, o, l, p, d, ly, shp, ha, H⟩ := H
  refine ⟨a, c, s, o, l, p, d, ly, shp, ha, ?_⟩
  rw [hfg a (Nat.lt_of_lt_of_le ha hi)]
  exact H

theorem deviceAt_congr {f g : Nat → Option Ev} {n i : Nat} {h : Handle} (hfg : ∀ k, k < n → g k = f k) (hi : i ≤ n) :
    DeviceAt g i h ↔ DeviceAt f i h :=
  ⟨DeviceAt.carry (fun k hk => (hfg k hk).symm) hi, DeviceAt.carry hfg hi⟩

/-- The order through a device holds in every execution with the same events and the same program order up to its
    end. -/
theorem ThroughDevice.carry {x y : Execution} {n i j : Nat} (hpo : ∀ a b, x.po a b → a < b)
    (he : ∀ k, k < n → y.event k = x.event k) (hp : ∀ a b, b < n → x.po a b → y.po a b) (hj : j < n)
    (h : x.ThroughDevice i j) : y.ThroughDevice i j := by
  obtain ⟨w', r', -, -, -, -⟩ := ThroughDevice.span hpo h
  obtain ⟨w, r, h1, e1, a1, d1, h2, e2, a2, d2, hw, hr, k1, k2, k3, k4, hwr, hd, ha, hb⟩ := h
  have hrj : r ≤ j := by
    rcases hb with ⟨h, -⟩ | ⟨h, -⟩
    · exact Nat.le_of_eq h.symm
    · exact Nat.le_of_lt (hpo _ _ h)
  have hrn := Nat.lt_of_le_of_lt hrj hj
  have hwn := Nat.lt_trans hwr hrn
  refine ⟨w, r, h1, e1, a1, d1, h2, e2, a2, d2, (he w hwn).trans hw, (he r hrn).trans hr, k1, k2, k3, k4, hwr,
    DeviceAt.carry he (Nat.le_of_lt hwn) hd, ha.imp_right fun ⟨h, h'⟩ => ⟨hp _ _ hwn h, ?_⟩,
    hb.imp_right fun ⟨h, h'⟩ => ⟨hp _ _ hj h, (he j hj).trans h'⟩⟩
  exact (he i (Nat.lt_trans (hpo _ _ h) hwn)).trans h'

/-- Synchronisation goes forward, to an event. -/
theorem Sw.forth {x : Execution} (hpo : ∀ a b, x.po a b → a < b) (hh : x.handoff = canonicalHandoff x.event) {i j : Nat}
    (h : Sw x i j) : i < j ∧ ∃ e, x.event j = some e := by
  rw [Sw, hh] at h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, h, _, _, _, _, _, h', _⟩ | h | ⟨_, _, _, _, h', _, h, _⟩ |
    ⟨_, _, _, _, h, h'⟩ | ⟨h', ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, h⟩⟩ |
    ⟨_, _, _, _, _, _, _, _, h, _, _, h', _⟩ | ⟨_, _, _, _, _, _, h, _, _, h', _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, h, _, _, h', _⟩ | ⟨_, _, _, _, _, _, _, _, h, _, _, h', _⟩ | ⟨_, _, _, h', h⟩ |
    ⟨_, _, _, _, h, h'⟩ | ⟨_, _, _, _, _, _, _, h, h', _⟩ | h
  · exact ⟨h', _, h⟩
  · exact ⟨h.1, canonical_ev h⟩
  · exact ⟨h', _, h⟩
  · exact ⟨h', _, h⟩
  · exact ⟨h', _, h⟩
  · exact ⟨h', _, h⟩
  · exact ⟨h', _, h⟩
  · exact ⟨h', _, h⟩
  · exact ⟨h', _, h⟩
  · exact ⟨h', _, h⟩
  · exact ⟨h'.2.2.2.1, _, h⟩
  · exact ⟨h'.2.2.2.1, _, h⟩
  · exact ⟨h', _, h⟩
  · obtain ⟨w, r, h1, h2, h3, h4⟩ := ThroughDevice.span hpo h
    exact ⟨by omega, h4⟩

/-- In the execution of a list of events synchronisation goes forward. -/
theorem sw_forward (evs : List Ev) (dom : Ctx → Nat) (dur : Option (Nat × Nat)) (img ua : Nat → Nat) :
    ∀ i j, Sw (Execution.ofList evs dom dur img ua) i j → i < j :=
  fun _ _ h => (Sw.forth (x := Execution.ofList evs dom dur img ua) (fun _ _ h => And.left h) rfl h).1

/-- In the execution of a list of events happens-before goes forward. -/
theorem hb_forward (evs : List Ev) (dom : Ctx → Nat) (dur : Option (Nat × Nat)) (img ua : Nat → Nat) {i j : Nat}
    (h : Hb (Execution.ofList evs dom dur img ua) i j) : i < j := by
  induction h with
  | po h => exact h.1
  | sw h => exact sw_forward _ _ _ _ _ _ _ h
  | trans _ _ h1 h2 => exact Nat.lt_trans h1 h2

/-- An event that puts what its context did before ahead of a device write. -/
def heads : Ev → Bool
  | .access _ e _ _ => e.order.releases
  | .fence _ o => o.releases
  | _ => false

/-- Without such an event nothing is ordered through a device. -/
theorem noThrough {x : Execution} (hq : ∀ i e, x.event i = some e → heads e = false) (i j : Nat) :
    ¬ x.ThroughDevice i j := by
  rintro ⟨w, r, _, e1, _, _, _, _, _, _, hw, -, -, -, -, -, -, -, h | h, -⟩
  · have := hq _ _ hw
    simp only [heads, h.2, Order.releases, Bool.true_eq_false] at this
  · have := hq _ _ h.2
    simp only [heads, Order.releases, Bool.true_eq_false] at this

/-- An event that no synchronisation starts at, whatever comes later: it hands nothing over, starts, ends and stops no
    context, asks nothing and releases nothing. -/
def lone : Ev → Bool
  | .lockRelease .. | .lockWait .. | .grant .. | .share .. | .free .. | .ask .. | .crash | .crashWarm | .spawn .. =>
      false
  | .endCtx .. | .preempt .. | .revoke .. | .devWrite .. => false
  | .access _ e _ _ => !e.order.releases
  | .fence _ o => !o.releases
  | _ => true

/-- An execution of such events has no synchronisation. -/
theorem noSw_lone {x : Execution} (hh : ∀ i j, x.handoff i j → canonicalHandoff x.event i j)
    (hq : ∀ (i : Nat) e, x.event i = some e → lone e = true) : ∀ i j, ¬ Sw x i j := by
  intro i j h
  have no : ∀ {k : Nat} {e : Ev}, x.event k = some e → lone e = false → False :=
    fun hk hs => by
      rw [hq _ _ hk] at hs
      cases hs
  rcases h with ⟨_, e1, _, _, _, _, _, _, h, -, -, ho, -⟩ | h | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ |
    ⟨-, ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩⟩ | ⟨_, _, _, _, _, _, _, -, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ |
    ⟨_, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ |
    ⟨_, _, _, _, _, _, h, -⟩ | h
  · exact no h (by simp only [lone, ho, Bool.not_true])
  · obtain ⟨-, h⟩ := hh i j h
    rcases h with ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, h, -⟩ | ⟨-, h | h⟩ | ⟨_, _, _, _, _, h, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨h | h, -⟩ | ⟨_, _, _, h, -⟩ <;>
      exact no h rfl
  · exact no h rfl
  · exact no h rfl
  · exact no h rfl
  · exact no h rfl
  · exact no h rfl
  · exact no h rfl
  · exact no h rfl
  · exact no h rfl
  · exact no h.1 rfl
  · exact no h rfl
  · exact no h rfl
  · refine noThrough (fun k e hk => ?_) i j h
    have := hq k e hk
    cases e <;> first | rfl | simpa only [lone, heads, Bool.not_eq_true'] using this

/-- A run of such events has no synchronisation. -/
theorem noSw_of_lone {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)} {img ua : Nat → Nat}
    (hq : ∀ (i : Nat) e, (Execution.ofList evs dom dur img ua).event i = some e → lone e = true) :
    ∀ i j, ¬ Sw (Execution.ofList evs dom dur img ua) i j := noSw_lone (fun _ _ h => h) hq

end Gabbro.Core.Axiomatic
