module

public import Core.Lang.M0a.Proofs.Bounds.Crew
public import Core.Lang.M0a.Proofs.Bounds.Expect
public import Core.Lang.M0a.Proofs.Image.Compare.Draw
public import Core.Lang.M0a.Proofs.Image.Live.Crew.Fair
public import Core.Lang.M0a.Proofs.Image.Legs.Program
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Nat.Cast.Order.Ring

/-
  The bounds a program declares over S: an image whose context 0 takes few steps before a crash, is never forced out
  and can always go on (`Paces`) ends within them (`Paces.bounds`). An image of several contexts is one (`paces_crew`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.Ref (ReachedG)

variable {img : S.SImage} {os : S.Os} {hw : S.SHw} {s s' : S.SState} {tr : S.STrace} {V : Nat}

/-- Context 0 is there in every run, takes at most `V` steps before a crash, is forced out by nothing, and goes on. -/
structure Paces (img : S.SImage) (os : S.Os) (hw : S.SHw) (V : Nat) : Prop where
  most : ∀ {tr s}, S.SRun img os hw (S.SState.start os) tr s → S.OutsideKeeps tr img hw hw.confined →
    (∀ q ∈ tr, q.2 ≠ .crash) → acts img tr ≤ V
  there : ∀ {tr s}, S.SRun img os hw (S.SState.start os) tr s → S.OutsideKeeps tr img hw hw.confined →
    (∀ q ∈ tr, q.2 ≠ .crash) → ∃ t, s.threads 0 = some t ∧ img.decl.ctxOf t.entry = some 0
  free : ∀ {tr s}, S.SRun img os hw (S.SState.start os) tr s → S.OutsideKeeps tr img hw hw.confined →
    ∀ q ∈ tr, (∀ j k, q.2 ≠ .stopNow j k) ∧ ∀ k, q.2 ≠ .trap k
  goes : ∀ {tr s k t}, S.SRun img os hw (S.SState.start os) tr s → S.OutsideKeeps tr img hw hw.confined →
    s.threads k = some t → t.done = false → img.decl.ctxOf t.entry = some 0 →
    ∃ tr' s' m, S.SRun img os hw s tr' s' ∧
      (∀ e ∈ tr', e.2 ≠ .crash ∧ e.2 ≠ .crashWarm ∧ (∀ a v, e.2 ≠ .fault a v) ∧
        ∀ k' r v, e.2 ≠ .glitch k' r v ∧ ∀ k' r v npc fl, e.2 ≠ .glitchPc k' r v npc fl) ∧
      tr.length ≤ m ∧ m < tr.length + tr'.length ∧ S.STrace.ctx (tr ++ tr') img m k = some 0 ∧
      S.Advances img os hw (fun i => ((tr ++ tr')[i]?).elim s' Prod.fst)
        (fun i => ((tr ++ tr')[i]?).elim .crash Prod.snd) m k

theorem steps_last (img : S.SImage) (os : S.Os) (c : Nat) (h : List S.SChoice) (x : S.SChoice) {b : Bool}
    (hb : (match x.1.bind S.SEv.thread with
      | some k => ((S.lastS os h).threads k).bind (fun t => img.decl.ctxOf t.entry) == some c
      | none => false) = b) : S.stepsOfS img os c (h ++ [x]) = S.stepsOfS img os c h + b.toNat := by
  rw [S.stepsOfS, List.length_append, List.length_singleton, List.range_succ, List.filter_append, List.length_append]
  congr 1
  · rw [S.stepsOfS]
    congr 1
    refine List.filter_congr fun j hj => ?_
    have hj := List.mem_range.mp hj
    rw [List.getElem?_append_left hj, List.take_append_of_le_length (Nat.le_of_lt hj)]
  · subst hb
    rw [List.filter_singleton, List.getElem?_concat_length, List.take_left' rfl, Option.bind_some]
    cases x.1.bind S.SEv.thread with
    | none => rfl
    | some k =>
      dsimp only
      generalize ((((S.lastS os h).threads k).bind fun t => img.decl.ctxOf t.entry) == some c) = b
      cases b <;> rfl

/-- The steps of a history are those of its trace. -/
theorem steps_acts (img : S.SImage) (os : S.Os) (h : List S.SChoice) :
    S.stepsOfS img os 0 h = acts img (S.traceOf os h) := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h x ih =>
    rw [steps_last img os 0 h x rfl, S.traceOf_snoc, ih]
    obtain ⟨e, s⟩ := x
    cases e with
    | none => exact congrArg (acts img) (List.append_nil _).symm
    | some e => exact (acts_snoc _ _ _).symm

theorem before_whole : ∀ {h : List S.SChoice}, ∀ x ∈ S.beforeHwS h, x.1 ≠ some .crash := fun {h} x hx he => by
  have h1 := List.all_eq_true.mp (List.all_takeWhile (l := h)) x hx
  rw [he] at h1
  cases h1

/-- **The bounds of such an image**: context 0 ends, and takes at most as many steps as it says. -/
theorem Paces.bounds (P : Paces img os hw V) (hb : ∀ q, img.decl.random q = []) {A : S.SAdversary}
    (hA : S.ValidSF img os hw A) {N : Nat} (hN : V ≤ N) :
    (∀ m, S.probSF img os hw A (fun h => S.WithoutEndS img os hw 0 (N + 1) (S.beforeHwS h)) m = 0) ∧
    ∀ m, S.expSF img os hw A (fun h => (S.stepsOfS img os 0 (S.beforeHwS h) : ℚ)) m ≤ N := by
  have cold : ∀ {h : List S.SChoice}, ∀ q ∈ S.traceOf os (S.beforeHwS h), q.2 ≠ .crash := fun q hq he => by
    obtain ⟨j, _, h2⟩ := List.mem_filterMap.mp hq
    obtain ⟨x, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
    obtain ⟨e, h5, rfl⟩ := Option.map_eq_some_iff.mp h4
    exact before_whole x (List.mem_of_getElem? h3) (by rw [h5]; exact congrArg some he)
  have few : ∀ {h : List S.SChoice}, S.ReachedSF img os hw A h → S.stepsOfS img os 0 (S.beforeHwS h) ≤ N :=
      fun {h} hx => by
    have hx' : S.ReachedSF img os hw A (S.beforeHwS h) := reached_takeWhile hx _
    rw [steps_acts]
    exact Nat.le_trans (P.most (S.ReachedSF.run hA hx') (hA.1 _ hx') cold) hN
  constructor
  · intro k
    obtain ⟨h, h1, h2⟩ := expects_reached (fun _ => undrawnS (img := img) hb os) (A := A) (fill := S.fillSF os hw) _ k
      .nil
    refine h2.trans (ite_eq_right ?_)
    have hx' : S.ReachedSF img os hw A (S.beforeHwS h) := reached_takeWhile h1 _
    have run := S.ReachedSF.run hA hx'
    have keeps := hA.1 _ hx'
    have stopped : ¬ S.StoppedS img os 0 (S.beforeHwS h) := by
      rintro ⟨j, _, _, _, i, x, hi, hs, _⟩
      have hx := List.mem_iff_getElem?.mpr ⟨i, hi⟩
      have hi' := (List.getElem?_eq_some_iff.mp hi).1
      have mem : ∀ e, x.1 = some e → ∃ s, (s, e) ∈ S.traceOf os (S.beforeHwS h) := fun e he =>
        ⟨_, List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi', by rw [hi, Option.bind_some, he]; rfl⟩⟩
      rcases hs with ⟨k, hs⟩ | ⟨k, hs⟩ <;> obtain ⟨s, hs⟩ := mem _ hs
      · exact (P.free run keeps _ hs).1 _ _ rfl
      · exact (P.free run keeps _ hs).2 _ rfl
    rintro ⟨g1, g2⟩
    obtain ⟨k, t, g3, g4, g5⟩ : S.RunningS img os 0 (S.beforeHwS h) := by
      rcases g2 with g2 | g2 | ⟨g2, _⟩
      · exact g2
      · exact absurd g2 stopped
      · obtain ⟨t, g3, g4⟩ := P.there run keeps cold
        exact absurd g4 (g2 0 t g3)
    rcases g1 with g1 | g1 | g1
    · exact Nat.not_succ_le_self _ (Nat.le_trans g1 (few h1))
    · exact stopped g1
    · obtain ⟨tr', s', m, h3, h4, h5, h6, h7, h8⟩ := P.goes run keeps g3 g4 g5
      exact g1 ⟨tr', s', k, m, h3, h4, h5, h6, h7, h8⟩
  · intro k
    obtain ⟨h, h1, h2⟩ := expects_reached (fun _ => undrawnS (img := img) hb os) (A := A)
      (fill := S.fillSF os hw) (fun h => (S.stepsOfS img os 0 (S.beforeHwS h) : ℚ)) k .nil
    exact le_trans (le_of_eq h2) (Nat.cast_le.mpr (few h1))

open Gabbro.Core.S.Ledger in
/-- An image of several contexts whose context 0 is a closed road and has lines that cost `K`. -/
theorem paces_crew {Z : Cast} {W : Sites} {code : Nat → Option (S.SInstr × Option S.SOp)} {T : Nat → Bool} {N K : Nat}
    (H : S.Ledger.Going img os hw W (Z.trail img os W) Tale.ctx (Z.start 0)) (hN : 0 < N)
    (hc : ∀ a < N, ∃ x, code a = some x ∧ img.code a = some x.1 ∧ img.ann a = x.2) (P : Paved code T N)
    (hK : (Z.tree 0).Costs fun _ => K) (hR : (Z.regs 0).Nums) : Paces img os hw ((K + K) * (N + 1) + N) where
  most h1 h2 h3 := let ⟨_, _, _, _, _, h⟩ := within_run H hN hc P hK hR h1 h2 h3; h.counted
  there h1 h2 h3 := let ⟨_, _, _, _, _, h⟩ := within_run H hN hc P hK hR h1 h2 h3; h.there
  free h1 h2 q hq := by
    obtain ⟨_, _, _, _, h⟩ := H.reached h1 h2
    rcases h.quiet q hq with h3 | h3
    · exact ⟨fun _ _ h => (by cases h3.symm.trans h), fun _ h => (by cases h3.symm.trans h)⟩
    · exact ⟨fun _ _ h => by rw [h] at h3; exact h3, fun _ h => by rw [h] at h3; exact h3⟩
  goes {tr s k t} h1 h2 h3 h4 h5 := by
    obtain ⟨R, Y, D, B, h⟩ := H.reached h1 h2
    obtain ⟨tr', s', h6, h7, h8⟩ := H.ends h ⟨t, h3, h4⟩
    obtain ⟨i, u, n, args, r, h9, h10⟩ := last_call_run h6 h7 ⟨t, h3, h4⟩ h8
    have hi : i < tr'.length := (List.getElem?_eq_some_iff.mp h9).1
    have at_ : (tr ++ tr')[tr.length + i]? = some (u, .call k n args r []) := by
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, h9]
    refine ⟨tr', s', tr.length + i, h6, fun q hq => ?_, Nat.le_add_right _ _, Nat.add_lt_add_left hi _, ?_,
      .inl ⟨n, args, r, [], ?_, .inr (.inr (.inr h10))⟩⟩
    · have h11 := h7 q hq
      refine ⟨fun h => ?_, fun h => ?_, fun _ _ h => ?_, fun _ _ _ => ⟨fun h => ?_, fun _ _ _ _ _ h => ?_⟩⟩ <;>
        rw [h] at h11 <;> exact h11
    · obtain ⟨t', h11, h12⟩ := same_entry h6 h7 h3 h9
      rw [S.STrace.ctx, S.STrace.threadAt, at_, Option.bind_some, h11, Option.bind_some, h12]
      exact h5
    · show Option.elim _ _ _ = _
      rw [at_]
      rfl

end Gabbro.Core.Lang.M0a.OnS
