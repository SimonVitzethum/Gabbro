module

public import Core.Lang.M0a.Proofs.Image.Compare.Veil.Parts

/-
  The observer sees the same of the run beside, but for the operands of arithmetic and the words memory moves.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {hid : Nat → Bool} {img : SImage} {Γ : Nat → Level} {os : Os} {hw : SHw} {c : OsContract} {ℓ : Nat}
  {tr tr' : STrace} {Z : Prop}

/-- An instruction of a run, with the two threads that take it. -/
theorem Both.line (h : Both img os hw ℓ Z hid Γ tr tr') {i : Nat} {s s' : SState} {k rip : Nat}
    (h1 : tr[i]? = some (s, .exec k rip)) (h2 : Mirror img ℓ hid Γ s s') :
    ∃ t t' ins, s.threads k = some t ∧ s'.threads k = some t' ∧ img.code rip = some ins ∧ (Γ rip).Fit hid ins ∧
      Alike hid (Γ rip) t t' := by
  obtain ⟨u, f, hr⟩ := h.steps
  obtain ⟨v, h3, -⟩ := hr.at_ h1
  cases h3 with
  | exec g1 g2 g3 g4 =>
    obtain ⟨t', g5, g6, g7, g8⟩ := h2.runs g1 g2
    exact ⟨_, t', _, g1, g5, g4, h.veil.levels.fit _ _ g4, g8⟩

/-- Every byte of a window of a party the observer sees is open. -/
theorem Both.open_window (h : Both img os hw ℓ Z hid Γ tr tr') (i : Nat) :
    ∀ p ∈ sharedView img ℓ tr i, ∀ x, p.1 ≤ x → x < p.1 + p.2 ∨ x = p.1 → hid x = false := by
  have go : ∀ (l : List Nat) (acc : List (Nat × Nat × Nat)),
      (∀ p ∈ acc, ∀ x, p.2.1 ≤ x → x < p.2.1 + p.2.2 ∨ x = p.2.1 → hid x = false) →
      ∀ p ∈ l.foldl (fun (acc : List (Nat × Nat × Nat)) j => match tr[j]? with
        | some (_, SEv.crash) => []
        | some (_, SEv.call _ n args _ _) => match img.io.grants n args, img.io.revokes n args with
          | some (to', b, sz, _), _ => if partyWithin img ℓ to' then (to', b, sz) :: acc else acc
          | none, some (to', b) => acc.filter fun p => !(p.1 == to' && p.2.1 == b)
          | none, none => acc
        | _ => acc) acc, ∀ x, p.2.1 ≤ x → x < p.2.1 + p.2.2 ∨ x = p.2.1 → hid x = false := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons j l ih =>
      intro acc ha
      refine ih _ ?_
      dsimp only
      split
      · exact nofun
      · rename_i s k n args r ps h1
        split
        · rename_i p' b sz w h2
          split
          · rename_i h3
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact h.veiled.windows _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3
            · exact ha p hp
          · exact ha
        · exact fun p hp => ha p (List.mem_filter.mp hp).1
        · exact ha
      · exact ha
  intro p hp
  obtain ⟨q, h1, rfl⟩ := List.mem_map.mp hp
  exact go _ [] nofun q h1

/-- What reaches a window of a party the observer sees is the same beside. -/
theorem Both.reaches (h : Both img os hw ℓ Z hid Γ tr tr') {i a len : Nat} (hl : 0 < len)
    (hw' : ((sharedView img ℓ tr i).any fun q => decide (q.1 < a + len ∧ a < q.1 + q.2)) = true)
    (hh : ∀ x, a ≤ x → x < a + len → hid x = true) : False := by
  obtain ⟨q, h1, h2⟩ := List.any_eq_true.mp hw'
  obtain ⟨h3, h4⟩ := decide_eq_true_iff.mp h2
  have h5 := h.open_window i q h1 (max q.1 a) (Nat.le_max_left _ _)
  have h6 := hh (max q.1 a) (Nat.le_max_right _ _)
  by_cases h7 : q.1 ≤ a
  · rw [Nat.max_eq_right h7] at h5 h6
    exact Bool.false_ne_true ((h5 (.inl h4)).symm.trans (h6 (Nat.lt_add_of_pos_right hl)))
  · rw [Nat.max_eq_left (by omega)] at h5 h6
    exact Bool.false_ne_true ((h5 (.inr rfl)).symm.trans (h6 h3))

/-- What a send within `ℓ` hands over is the same beside. -/
theorem Both.sent (h : Both img os hw ℓ Z hid Γ tr tr') {i : Nat} {s s' : SState} {k n r r' : Nat}
    {args args' : List Nat} (h1 : tr[i]? = some (s, .call k n args r []))
    (h2 : Mirror img ℓ hid Γ s s') (h3 : Calls img ℓ Z n args r args' r') :
    sentBytes img s' k n args' = sentBytes img s k n args := by
  unfold sentBytes
  rw [(h3.io h.io).2.2.1]
  have h4 := h2.threads k
  revert h4
  cases s.threads k <;> cases s'.threads k <;> intro h4
  · rfl
  · cases h4
  · cases h4
  · cases h4 with
    | some h4 =>
      cases h5 : img.io.reads n args with
      | none => rfl
      | some p =>
        refine List.map_congr_left fun o ho => ?_
        refine (SameMem.fold h4.buf h2.mem _ (h.veiled.reads _ _ _ _ _ _ _ _ _ h1 h5 _ (Nat.le_add_right _ _) ?_)).symm
        exact Nat.add_lt_add_left (List.mem_range.mp ho) _

theorem Both.seen (h : Both img os hw ℓ Z hid Γ tr tr') (i time : Nat) :
    seenAt img ℓ tr' i time = seenAt img ℓ tr i time := by
  unfold seenAt
  rcases h.pair.at_ i with ⟨h1, h2⟩ | ⟨s, e, s', e', h1, h2, h3, h4⟩ <;> rw [h1, h2]
  cases h4 with
  | same e a =>
    cases e with
    | call => exact a.elim
    | miss k =>
      dsimp only
      rw [h.question h1 h3 (.inr rfl)]
    | exec k rip =>
      obtain ⟨t, t', ins, g1, g2, g3, g4, g5⟩ := h.line h1 h3
      dsimp only
      rw [g1, g2, g3, h.pair.domain k i]
      cases ins with
      | load d o =>
        dsimp only
        split
        · rename_i d' hd
          split
          · rename_i hl
            have g6 := h.veiled.loads _ _ _ _ _ _ _ h1 g1 g3 (.inr ⟨d', hd, hl⟩)
            rw [← g5.addr g4.1, (g5.view h3.mem).read g6]
          · rfl
        · rfl
      | locked => exact g4.elim
      | _ => rfl
    | _ => rfl
  | @call k n r r' args args' a =>
    dsimp only
    rw [(a.io h.io).2.2.2, h.sent h1 h3 a, h.pair.ctx i k]
    by_cases hn : n = 1
    · have o1 : ∀ x : List Nat, img.io.output n x = some (x.getD 0 0, x.getD 1 0, x.getD 2 0) := fun x => by
        rw [h.io, hn]; rfl
      rw [o1, o1]
      dsimp only
      rcases a with ⟨a, -⟩ | ⟨a, -⟩ | ⟨-, -, a2, a3, a4⟩
      · rw [a]
        simp only [h.pair.released i]
      · rw [a]
        simp only [h.pair.released i]
      · have h5 : args'.getD 0 0 = args.getD 0 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, a3 0 nofun]
        rw [h5]
        have h6 : ¬ (img.decl.channelLevel (args.getD 0 0) &&& ℓ = img.decl.channelLevel (args.getD 0 0)) := a4
        rw [if_neg h6, if_neg h6]
    · have o1 : ∀ x : List Nat, img.io.output n x = none := fun x => by
        rw [h.io]; exact if_neg hn
      rw [o1, o1]
      cases img.io.input n args <;> rfl
  | _ => rfl

theorem Both.stored (h : Both img os hw ℓ Z hid Γ tr tr') (i time : Nat) :
    storedAt img ℓ tr' i time = storedAt img ℓ tr i time := by
  unfold storedAt STrace.access
  rw [h.pair.shared h.io i]
  rcases h.pair.at_ i with ⟨h1, h2⟩ | ⟨s, e, s', e', h1, h2, h3, h4⟩ <;> rw [h1, h2]
  cases h4 with
  | same e a =>
    cases e with
    | exec k rip =>
      obtain ⟨t, t', ins, g1, g2, g3, g4, g5⟩ := h.line h1 h3
      dsimp only
      rw [g1, g2, Option.bind_some, Option.bind_some, g3]
      cases ins with
      | store o r =>
        dsimp only
        rw [← g5.addr g4.1]
        split
        · rename_i hw'
          rcases g4.2 with g6 | ⟨b, g6, g7⟩
          · rw [g5.reg r g6]
          · refine (h.reaches (Nat.succ_pos 7) (Bool.and_eq_true_iff.mp hw').2 ?_).elim
            rw [(g5.place g6).1]
            exact g7
        · rfl
      | locked => exact g4.elim
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem Both.given (h : Both img os hw ℓ Z hid Γ tr tr') (i time : Nat) :
    givenAt img ℓ tr' i time = givenAt img ℓ tr i time := by
  unfold givenAt
  rcases h.pair.at_ i with ⟨h1, h2⟩ | ⟨s, e, s', e', h1, h2, h3, h4⟩ <;> rw [h1, h2]
  cases h4 with
  | same e a => cases e <;> first | rfl | exact a.elim
  | call _ a =>
    dsimp only
    rw [(a.io h.io).1]
    split
    · rename_i hg
      split
      · rename_i hp
        refine congrArg (_ :: ·) (List.map_congr_left fun o ho => ?_)
        rw [h3.mem _ (h.veiled.windows _ _ _ _ _ _ _ _ _ _ _ h1 hg hp _ (Nat.le_add_right _ _)
          (.inl (Nat.add_lt_add_left (List.mem_range.mp ho) _)))]
      · rfl
    · rfl
  | _ => rfl

theorem Both.drained (h : Both img os hw ℓ Z hid Γ tr tr') (i time : Nat) :
    hostStoredAt img ℓ tr' i time = hostStoredAt img ℓ tr i time ∧
      drainedAt img ℓ tr' i time = drainedAt img ℓ tr i time := by
  unfold hostStoredAt drainedAt
  rw [h.pair.shared h.io i]
  rcases h.pair.at_ i with ⟨h1, h2⟩ | ⟨s, e, s', e', h1, h2, h3, h4⟩ <;> rw [h1, h2]
  · exact ⟨rfl, rfl⟩
  cases h4 with
  | same e a => cases e <;> first | exact ⟨rfl, rfl⟩ | exact a.elim
  | @drain k p p' a =>
    refine ⟨rfl, ?_⟩
    dsimp only
    rw [← a.addr, ← a.length]
    split
    · rename_i hw'
      rcases a.bytes with b | b
      · rw [b]
      · by_cases hl : 0 < p.bytes.length
        · exact (h.reaches hl hw' b).elim
        · have b1 : p.bytes = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hl)
          have b2 : p'.bytes = [] := List.length_eq_zero_iff.mp (a.length ▸ Nat.eq_zero_of_not_pos hl)
          rw [b1, b2]
    · rfl
  | _ => exact ⟨rfl, rfl⟩

theorem Both.outRead (h : Both img os hw ℓ Z hid Γ tr tr') (i time : Nat) :
    outReadAt img ℓ tr' i time = outReadAt img ℓ tr i time := by
  unfold outReadAt
  rcases h.pair.at_ i with ⟨h1, h2⟩ | ⟨s, e, s', e', h1, h2, h3, h4⟩ <;> rw [h1, h2]
  cases h4 with
  | same e a =>
    cases e with
    | outsideRead p a =>
      dsimp only
      split
      · rename_i hp
        rw [h3.mem _ (h.veiled.looks _ _ _ _ h1 hp)]
      · rfl
    | _ => rfl
  | _ => rfl

end Gabbro.Core.S
