module

public import Core.Trusted.Proofs.AB.Several.Next.Stale
public import Core.Trusted.Proofs.AB.Several.Next.Goes
public import Core.Trusted.Proofs.AB.Several.Next.Runs

/-
  An execution of B in which the last load of context `0` finds an older word (`ExecutionOfFrom.late`): where an
  execution goes on with a plain load, it also goes on with that load of any write no later write of the word is ordered
  behind.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x z : Execution} {hw : Hw} {code : Code} {outside device : Ctx → Bool}
  {clearance dom0 : Ctx → Nat} {t0 : Ctx → TCtl} {img ua0 : Nat → Nat}

/-- No lock is taken or waited for. -/
def Ev.lockless : Ev → Bool
  | .lockWait .. | .lockAcquire .. | .lockRelease .. => false
  | _ => true

/-- Where no event is one of a lock, every lock is free. -/
theorem Locks.free (h : ∀ i e, x.event i = some e → e.lockless = true) (k n : Nat) :
    Locks x k n (fun _ => none) (fun _ _ => none) (fun _ => 0) fun _ => 0 where
  held _ _ _ h := by cases h
  ticket _ _ _ h := by cases h
  waits _ _ _ h' := by cases h _ _ h'.2.1
  order _ _ _ _ _ _ _ h := by cases h
  full _ _ _ h := absurd h (Nat.not_lt_zero _)
  served _ := Nat.le_refl _
  taken _ _ _ _ _ _ h' := by cases h _ _ h'

theorem ExecutionOfFrom.handoff (h : ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 x) :
    x.handoff = canonicalHandoff x.event := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := h
  exact h

theorem ExecutionOfFrom.threads (h : ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 x) (c : Ctx) :
    ∃ evs, x.EventsOf c evs ∧ (outside c = false → Thread x code hw c (t0 c) evs) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := h
  obtain ⟨evs, h1, h2, -⟩ := h c
  exact ⟨evs, h1, fun h3 => (h2 h3).1⟩

/-- The execution `x` goes on in `z` with a plain load of the word `ev.loc` by context `0`. Then it also goes on with
    the same load of the write `w`, if no write of that word is ordered behind `w`. -/
theorem ExecutionOfFrom.late (h : ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 x)
    (h' : ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 z) (hE : x.Extends z)
    (hR : z.durRegion = x.durRegion)
    (hs : ∀ i e, x.event i = some e → e.Shared) (hs' : ∀ i e, z.event i = some e → e.Shared)
    (hd : ∀ s c₁ c' d, x.event s = some (.spawn c₁ c' d) → d = x.domain0 c')
    (hd' : ∀ s c₁ c' d, z.event s = some (.spawn c₁ c' d) → d = z.domain0 c')
    (ho : outside 0 = false) (hr : ∀ pc op r k off v o ty w, code.instr pc ≠ some (.rmw op r k off v o ty w))
    {k : Handle} {ev : Event} {d v w : Nat} (hl : z.event x.size = some (.access k ev none d)) (hc : ev.ctx = 0)
    (hk : ev.kind = .read) (hp : ev.part = {}) (hb : ev.base = none) (hna : ev.order = .na)
    (hN : ∀ k b s g o l kd p, z.Created k b s g o l kd p → k < x.size)
    (hup : x.Up 0 x.size) (hlk : ∀ i e, x.event i = some e → e.lockless = true)
    (hgo : ∀ i e, x.event i = some e → e.ctx = 0 → e.goesOn = true)
    (hlt' : w < x.size) (hv : ∃ h' e' a' d', x.event w = some (.access h' e' a' d') ∧ e'.kind.writes = true ∧
      e'.loc = ev.loc ∧ v = e'.value)
    (hn : ∀ u, u < x.size → x.Updates u ev.loc → ¬ Hb x w u) :
    ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0
      (x.snoc 0 (.access k { ev with value := v, rf := some w } none d)) := by
  have hW := h.2.2.1
  have hW' := h'.2.2.1
  have hhx := h.handoff
  have hhz := h'.handoff
  have ha : (Ev.access k { ev with value := v, rf := some w } none d).AddsOf 0 := ⟨hc, rfl⟩
  have ht : x.Takes (.access k { ev with value := v, rf := some w } none d) := by
    intro _ _ _ _ e
    cases e
    obtain ⟨a, b, c', d', h1, h2, h3, h4⟩ := hv
    exact ⟨⟨hna, hp, hb⟩, .inr ⟨hk, w, rfl, hlt', fun j _ h => hup j (Nat.zero_le _) h, hn, .inl ⟨a, b, c', d', h1, h2,
      h3, h4⟩⟩⟩
  have hu0 : z.ua0 = x.ua0 := h'.2.1.trans h.2.1.symm
  have hi0 : z.img0 = x.img0 := h'.1.trans h.1.symm
  have F : Forks x z x := ⟨hE, ⟨Nat.le_refl _, rfl, fun _ _ => rfl, fun _ _ _ _ => ⟨.rfl, .rfl⟩⟩, hW', hW, hhz, hhx,
    hi0.symm, hu0.symm, hR.symm⟩
  have G : Forks x z (x.snoc 0 (.access k { ev with value := v, rf := some w } none d)) :=
    ⟨hE, snoc_extends hhx, hW', snoc_wellFormed hW hhx ha.ctx_eq.1 ha.ctx_eq.2, hhz, rfl, hi0.symm, hu0.symm, hR.symm⟩
  have P := snoc_peers hW hhx ha hs ht hd
  have hzl : x.size < z.size := hW'.lt hl
  have T : Peers z (x.snoc 0 (.access k { ev with value := v, rf := some w } none d)) x.size :=
    { toBelow := G.below
      wx := hW'
      wy := P.wy
      cx := hN
      cy := P.cy
      px := hs'
      py := P.py
      hx := hd'
      hy := P.hy }
  obtain ⟨evs, h1, h2⟩ := h'.threads 0
  have hm : (x.size, Ev.access k ev none d) ∈ evs := h1.1 _ _ hl (.inl ⟨hc, rfl⟩)
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hm
  have hpw := List.pairwise_append.mp h1.2.2
  have hlt : ∀ p ∈ pre, p.1 < x.size := fun p hp => hW'.hbForward _ _ (hpw.2.2 p hp _ (.head _))
  have he : x.EventsOf 0 pre := by
    refine ⟨fun i e h3 h4 => ?_, fun p hp => ?_, ?_⟩
    · have h5 := hW.lt h3
      rcases List.mem_append.mp (h1.1 i e ((hE.2.2.1 i h5).trans h3) h4) with h6 | h6
      · exact h6
      · rcases List.mem_cons.mp h6 with h6 | h6
        · cases h6; exact absurd h5 (Nat.lt_irrefl _)
        · exact absurd (hW'.hbForward _ _ ((List.pairwise_cons.mp hpw.2.1).1 _ h6)) (Nat.not_lt.mpr (Nat.le_of_lt h5))
    · have h3 := h1.2.1 p (List.mem_append_left _ hp)
      exact ⟨(hE.2.2.1 _ (hlt p hp)).symm.trans h3.1, h3.2⟩
    · exact hpw.1.imp_of_mem fun {p q} _ hq h3 => (F.below.hb _ _ (hlt q hq)).mpr h3
  refine h.addsOf hs hd ho ha ht ?_ (fun h => absurd rfl h) ?_ he ?_
  · exact runtime_snoc hW hhx h.2.2.2.2.1 hs (.inl rfl) (Nat.zero_le _) hup (Locks.free hlk 0 x.size)
      (fun i c l _ h => by cases hlk _ _ h) ha ht (fun _ h => by cases h) (fun _ _ h => by cases h)
      fun _ h => by cases h
  · intro _ _ _ _ _ _ h3
    rcases h3 with ⟨_, _, _, _, h3, _⟩ | ⟨_, _, _, h3, _⟩ | ⟨_, _, _, h3, _⟩ <;>
      cases snoc_last.symm.trans h3
  · refine Thread.other_word T (fun _ => rfl) hr hk hp ?_ (fun _ h => by cases h; exact hlt')
      (fun p hp => ⟨hlt p hp, ?_⟩)
      (h2 ho)
    · obtain ⟨a, b, c', d', h3, -, -, h4⟩ := hv
      exact .inl ⟨a, b, c', d', (snoc_event hlt').trans h3, h4.symm⟩
    · have h3 := he.2.1 p hp
      rcases h3.2 with h4 | h4 | h4
      · exact hgo _ _ h3.1 h4.1
      · exact absurd (.inl (h3.1.trans (congrArg some h4))) (hup _ (Nat.zero_le _) (hlt p hp))
      · exact absurd (.inr (h3.1.trans (congrArg some h4))) (hup _ (Nat.zero_le _) (hlt p hp))

end Gabbro.Core.Axiomatic
