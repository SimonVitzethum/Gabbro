module

public import Core.Lang.M0a.Proofs.Image.Cast.Text.Crowd
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Safety.Unwritten
public import Core.Lang.M0a.Proofs.Image.Compare.Twin
public import Core.Trusted.Proofs.Platform.S.Whole.Left

/-
  In a run without races no other thread has a store under way where a thread loads or stores (`Crowded.apart`): the
  store and the access would touch one byte, so the store happens before the access; and then it has left its buffer.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (bufOf bufOf_some access_at)

variable {img : S.SImage} {os : S.Os} {hw : S.SHw} {tr : S.STrace} {s z : S.SState} {t : S.Thread} {i : S.SInstr}
  {o : S.Mem} {p : S.Pending} {j k n q x : Nat}

/-- Every call of a run brings nothing under way but what the contract tells. -/
theorem Crowded.drained (C : Crowded img tr) (h1 : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (h2 : ∀ n args, os.unmaps n args = img.io.unmaps n args) : S.Drained tr img os :=
  ⟨fun _ _ h => (C.quiet_at h).elim nofun id, fun _ _ _ h => (C.quiet_at h).elim nofun id, fun n args r => by
    rw [S.Os.drains, h1, h2, S.SysIO.drains]⟩

/-- An access of an image of several contexts that is no locked one is not atomic. -/
theorem Crowded.plain (C : Crowded img tr) (a : Nat) : S.isAtomicMark (img.ann a) = false := by
  have h := C.ann a
  cases h1 : img.ann a with
  | none => rfl
  | some o =>
    rw [h1] at h
    cases o <;> first | rfl | cases h

/-- What a step of a thread touches at an access. -/
theorem touch_at (hq : tr[n]? = some (s, .exec k t.rip)) {a : S.SAccess} (ha : tr.access img n = some a) :
    (⟨a.thread, false, a.addr, 8, a.writes && !tr.failed img n, a.atomic⟩ : S.STouch) ∈ tr.touches img n := by
  rw [S.STrace.touches, hq]
  show _ ∈ (tr.access img n).toList.map _
  rw [ha]
  exact .head _

/-- **Where a thread loads or stores no other has a store under way.** -/
theorem Crowded.apart (C : Crowded img tr) (hr : S.SRun img os hw (S.SState.start os) tr z)
    (hf : S.RaceFree tr img) (hd : S.Drained tr img os) (hc : tr.Cold) (hn : n + 1 < tr.length)
    (hq : tr[n]? = some (s, .exec k t.rip)) (hk : s.threads k = some t) (hi : img.code t.rip = some i)
    (ho : operandOf i = some o) (hj : j ≠ k) (hp : p ∈ bufOf s j) (h1 : t.addr o ≤ x) (h2 : x < t.addr o + 8) :
    ¬ Covers p x := fun h3 => by
  obtain ⟨⟨s₁, e₁⟩, hq₁⟩ : ∃ q, tr[n + 1]? = some q := ⟨_, List.getElem?_eq_getElem hn⟩
  obtain ⟨u, e, h4, hs⟩ := hr.before hq₁
  cases hq.symm.trans h4
  obtain ⟨th, h5, h6⟩ : ∃ th, s.threads j = some th ∧ p ∈ th.buf := by
    cases h5 : s.threads j with
    | none => rw [bufOf, h5] at hp; cases hp
    | some th => rw [bufOf_some h5] at hp; exact ⟨th, rfl, hp⟩
  have h7 : s₁.threads j = some th := by
    generalize he : S.SEv.exec k t.rip = e at hs
    cases hs with
    | exec =>
      injection he with h8
      subst h8
      exact (if_neg hj).trans h5
    | _ => cases he
  obtain ⟨q, u, e', g1, g2, g3, _, g4⟩ := hr.left hd hc hq₁ h7 h6
  have hkn : tr.thread n = some k := by rw [S.STrace.thread, hq]; rfl
  have g3 : q < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ g3) fun h => by
    subst h
    exact hj (Option.some.inj ((g2.thread g1).1.symm.trans hkn))
  rcases g2 with ⟨t', o', r, rfl, b1, b2, rfl⟩ | ⟨n', args, r, ps, rfl, b1⟩
  swap
  · rw [show ps = [] from (C.quiet_at g1).elim nofun id] at b1
    cases b1
  have hlen : (S.bytesOf (t'.reg r)).length = 8 := by rw [S.bytesOf, List.length_map, List.length_range]
  have ha := (access_at (img := img) g1 b1 b2)
  dsimp only at ha
  have hb := touch_at g1 ha
  obtain ⟨a, c1, c2, c3⟩ : ∃ a, tr.access img n = some a ∧ a.thread = k ∧ a.addr = t.addr o := by
    have h8 := access_at (img := img) hq hk hi
    cases i <;> cases ho <;> exact ⟨_, h8, rfl, rfl⟩
  have hw' : tr.failed img q = false := by
    rw [S.STrace.failed, g1]
    show (u.threads j).any _ = false
    rw [b1]
    show (match img.code t'.rip with | some (.locked .cmpxchg o _) => _ | _ => false) = false
    rw [b2]
  rcases hf q n _ _ x hb (touch_at hq c1) (fun h => hj ((congrArg Prod.fst h).trans c2)) ⟨h3.1, by
      have := h3.2
      rwa [hlen] at this⟩ ⟨c3.le.trans h1, c3.symm ▸ h2⟩ (.inl (by rw [hw']; rfl)) (fun h => by
        have h9 := h.1
        rw [C.plain] at h9
        cases h9) with h | h
  · exact hj (Option.some.inj ((g4 n h (Nat.lt_succ_self n) (by rw [S.STrace.arrives, hq]; rfl)).symm.trans hkn))
  · exact Nat.lt_asymm g3 h.lt

end Gabbro.Core.Lang.M0a.OnS
