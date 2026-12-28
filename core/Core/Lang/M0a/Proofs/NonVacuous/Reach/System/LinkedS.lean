module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Secret
public import Core.Lang.M0a.Proofs.NonVacuous.Reach.System.Linked

/-
  The two linked programs on S: one sends on the link though its session allows no message.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

theorem breach_named : namedOk linkHead sendTree = true := rfl

theorem breach_rows : rowsOk linkHead = true := rfl

theorem breach_modest : modestOk linkHead sendTree 0 = true := rfl

theorem breach_keyless : (sendTree.whole.fullImage.all fun x => keylessI x.1) = true := rfl

/-- The step is no call that takes an answer. -/
def takesNone : S.SEv → Bool
  | .call _ n .. => !(n == 0 || n == 9)
  | _ => true

theorem breach_walk : Sees sendTree 22 (fun _ ms => (ms[21]?, ms.all fun f => takesNone f.1))
    (some (.call 0 1 [0, 0, 0, 0, 0, 0] 0 [], none), true) := rfl

/-- A run without such a call receives nothing. -/
theorem takes_nothing {p : String} {tr : S.STrace} (hp : ∀ q ∈ tr, plainEv q.2 = true)
    (ht : ∀ q ∈ tr, takesNone q.2 = true) (j k q l v : Nat) : ¬ tr.input (stage.simage p) j k q l v := by
  rintro (⟨s, n, args, r, ps, h1, -, h2, -⟩ | ⟨s, t, h1, -⟩)
  · have h3 : (!(n == 0 || n == 9)) = true := ht _ (List.mem_of_getElem? h1)
    rw [image_takes] at h2
    have h2 : (if n = 0 then some (args.getD 0 0) else if n = 9 ∧ args.getD 2 0 ≠ 0 then some (args.getD 0 0) else
        none) =
      some q := h2
    split at h2
    · rename_i h
      rw [h] at h3
      cases h3
    · split at h2
      · rename_i h
        rw [h.1] at h3
        cases h3
      · cases h2
  · cases hp _ (List.mem_of_getElem? h1)

/-- No step of such a run is a crash. -/
theorem plain_stands {tr : S.STrace} (hp : ∀ q ∈ tr, plainEv q.2 = true) (i : Nat) : S.crashAt tr i = false := by
  unfold S.crashAt
  split
  · rename_i h
    cases hp _ (List.mem_of_getElem? h)
  · rename_i h
    cases hp _ (List.mem_of_getElem? h)
  · rfl

/-- The link of the two images. -/
def oneSLink : List S.SLink := [⟨0, 0, 1, 1, 0, 0⟩]

section breach

variable {p : String} (T : Speaks linkHead sendTree p)

include T

theorem breach_near : (stage.simage p).decl.session 0 = some (7, false, []) := by
  show (Decl.ofText p).session 0 = _
  unfold Decl.ofText
  dsimp only
  rw [T.lines]
  rfl

theorem breach_far : (stage.simage p).decl.session 1 = some (8, true, []) := by
  show (Decl.ofText p).session 1 = _
  unfold Decl.ofText
  dsimp only
  rw [T.lines]
  rfl

theorem breach_public (ch : Nat) : (stage.simage p).decl.channelLevel ch = 0 := by
  show ((channelOfText p ch).elim 0 Prod.snd) = 0
  unfold channelOfText
  rw [T.lines]
  rfl

/-- The checker accepts no text with a session. -/
theorem breach_refused : ¬ stage.accepts p := fun ha => by
  have h := simage_session stage (fun _ => rfl) (ps := [p]) (fun q hq => List.mem_singleton.mp hq ▸ ha) 0 0
  exact Option.some_ne_none _ ((breach_near T).symm.trans h)

theorem breach_dual : (∀ l ∈ oneSLink, S.DualLink (fun k => stage.simage ((pairOf p).getD k "")) l) ∧
    S.SourceUnique oneSLink := by
  refine ⟨fun l hl => ?_, fun l hl l' hl' e he e' he' h1 _ => ?_⟩
  · cases List.mem_singleton.mp hl
    refine ⟨7, 8, false, [], breach_near T, breach_far T, ?_, ?_⟩
    · show (stage.simage p).decl.channelLevel 0 &&& _ = (stage.simage p).decl.channelLevel 0
      rw [breach_public T, Nat.zero_and]
    · show (stage.simage p).decl.channelLevel 1 &&& _ = (stage.simage p).decl.channelLevel 1
      rw [breach_public T, Nat.zero_and]
  · cases List.mem_singleton.mp hl
    cases List.mem_singleton.mp hl'
    rcases List.mem_cons.mp he with rfl | he
    · rcases List.mem_cons.mp he' with rfl | he'
      · rfl
      · cases List.mem_singleton.mp he'
        cases h1
    · cases List.mem_singleton.mp he
      rcases List.mem_cons.mp he' with rfl | he'
      · cases h1
      · exact (List.mem_singleton.mp he').symm

/-- A run of the image in which its message leaves at step `21`. -/
theorem breach_sends : ∃ tr, S.Runs (stage.simage p) (textHost p) (calmHw p false) tr ∧
    (∀ q ∈ tr, plainEv q.2 = true) ∧ (∀ q ∈ tr, takesNone q.2 = true) ∧ S.sentAt (stage.simage p) tr 0 21 = some 0 := by
  obtain ⟨tr, s, u, m, ms, M, H, h2⟩ := T.sees breach_walk
  obtain ⟨h2, h3⟩ := Prod.mk.inj h2
  obtain ⟨s₁, _, h4, -⟩ := M.at h2
  refine ⟨tr, H.calm M.plain (T.keyless (T.modest breach_modest (Nat.zero_le _) (absurd rfl)).alone breach_keyless)
      false,
    M.plain, fun q hq => ?_, ?_⟩
  · have h5 := List.all_eq_true.mp h3 (q.2, S.STrace.op [q] (stage.simage p) 0)
      (M.marks ▸ List.mem_map_of_mem hq)
    exact h5
  · unfold S.sentAt
    rw [h4]
    dsimp only
    rw [image_output]
    rfl

/-- The system run of the two images, one of which does not start, breaks the session. -/
theorem breach_system : ¬ S.SystemKept (fun k => stage.simage ((pairOf p).getD k "")) (fun _ => textHost p)
    (fun _ => calmHw p false) 2 oneSLink := by
  intro h
  obtain ⟨tr, h1, h2, h3, h4⟩ := breach_sends T
  have hr : ∀ k, S.Runs (stage.simage p) (textHost p) (calmHw p false) (if k = 0 then tr else []) := fun k => by
    split
    · exact h1
    · exact ⟨⟨_, .nil _⟩, fun _ _ _ _ _ h => absurd h nofun, fun _ _ _ _ h => absurd h nofun⟩
  have hn : ∀ k : Nat, (∀ q ∈ (if k = 0 then tr else []), plainEv q.2 = true) ∧
      ∀ q ∈ (if k = 0 then tr else []), takesNone q.2 = true := fun k => by
    split
    · exact ⟨h2, h3⟩
    · exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  have h5 := (h.1 (breach_dual T) (fun k => if k = 0 then tr else []) (fun _ _ => none) ⟨fun k hk => ?_,
    fun k hk => ⟨if_neg (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.two_pos hk)), fun _ => rfl⟩,
    fun l hl e he => ⟨fun _ _ _ h => absurd h nofun, fun _ _ _ _ _ _ _ _ h => absurd h nofun, fun j v _ _ k ps hj _ =>
        ?_,
      fun _ _ _ _ _ _ _ _ _ _ h => absurd h nofun⟩, fun _ i => i, fun _ _ _ _ hi _ => hi,
    fun _ _ _ _ _ _ _ h => absurd h nofun⟩).1 _ (.head _) rfl rfl (0, 0, 1, 1) (.head _) 7 false [] (breach_near T) 0 0
        22
    (.fresh (.inl rfl) (.inl rfl) fun i j h => ?_) fun m _ => ⟨fun _ => plain_stands h2 m, fun i c _ ha => ?_⟩
  · obtain ⟨z, h5⟩ := h5
    have h6 : (false, 0) ∈ S.endStretch (fun k => stage.simage ((pairOf p).getD k "")) (fun k => if k = 0 then tr else
        [])
        (fun _ _ => none) (0, 0, 1, 1) false 0 22 := by
      refine List.mem_filterMap.mpr ⟨21, List.mem_range.mpr (Nat.lt_succ_self 21), ?_⟩
      show (match S.sentAt (stage.simage p) tr 0 21 with | some q => some (false, q) | none => _) = _
      rw [h4]
    generalize S.endStretch _ _ _ _ _ _ _ = l at h5 h6
    cases h5 with
    | nil => exact absurd h6 List.not_mem_nil
    | step h _ => exact absurd h List.not_mem_nil
  · show S.Runs (stage.simage ((pairOf p).getD k "")) _ _ _
    rw [pair_get hk]
    exact hr k
  · cases List.mem_singleton.mp hl
    rcases List.mem_cons.mp he with rfl | he
    · exact absurd hj (takes_nothing (p := p) (hn 1).1 (hn 1).2 _ _ _ _ _)
    · cases List.mem_singleton.mp he
      exact absurd hj (takes_nothing (p := p) (hn 0).1 (hn 0).2 _ _ _ _ _)
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  · have ha := List.find?_some ha
    cases ha

end breach

/-- **Two linked programs whose session breaks on S.** -/
theorem open_linkS : ∃ (ps : List String) (oss : Nat → S.Os) (hws : Nat → S.SHw) (w : List S.SLink),
    (∃ p ∈ ps, ¬ stage.accepts p) ∧ (∀ p ∈ ps, WellFormedText p ∧ Selects stage p) ∧ w ≠ [] ∧
    (∀ k, k < ps.length → stage.hwOkS (ps.getD k "") (hws k) ∧ S.OsOk (stage.scontract (ps.getD k "")) (oss k)) ∧
    (∀ k, k < ps.length → (hws k).faults = false) ∧
    ¬ S.SystemKept (fun k => stage.simage (ps.getD k "")) oss hws ps.length w := by
  have T := named_speaks breach_named
  have H := T.head rfl
  refine ⟨pairOf (namedText linkHead sendTree breach_named), fun _ => textHost _, fun _ => calmHw _ false, oneSLink,
    ⟨_, .head _, breach_refused T⟩, pair_all ⟨T.well, H.selects breach_rows⟩, List.cons_ne_nil _ _, fun k hk => ?_,
    fun _ _ => rfl, breach_system T⟩
  rw [pair_get hk]
  refine ⟨calm_ok H breach_rows ?_ false nofun, host_ok stage _⟩
  rw [show stage.srules.code _ = _ from T.code]
  exact Nat.le_of_ble_eq_true rfl

end Gabbro.Core.Lang.M0a
