module

public import Core.Trusted.Proofs.Answers.Mentions

/-
  What the shadows of a run of A name after a crash: an answer an effect depends on was received after the crash, or it
  went into durable memory before it.
-/

@[expose] public section

namespace Gabbro.Core.Ref

variable {code : Code} {u₀ : CSys} {tr : List (Option CEv × CSys)} {P : Ans → Prop}

theorem crashEpoch_succ (tr : List (Option CEv × CSys)) (k : Nat) : crashEpoch tr (k + 1) =
    crashEpoch tr k + (([k].filter fun i => match (tr[i]?).map Prod.fst with
      | some (some (.env .crash)) | some (some (.env .crashWarm)) => true
      | _ => false).length) := by
  rw [crashEpoch, crashEpoch, List.range_succ, List.filter_append, List.length_append]
  rfl

theorem crashEpoch_mono {k n : Nat} (h : k ≤ n) : crashEpoch tr k ≤ crashEpoch tr n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [crashEpoch_succ]; exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- Every restart, cold or warm, begins a new epoch, so no receipt after it has the name of one before it. -/
theorem crashEpoch_crash {k : Nat} (h : (tr[k]?).map Prod.fst = some (some (.env .crash)) ∨
    (tr[k]?).map Prod.fst = some (some (.env .crashWarm))) : crashEpoch tr (k + 1) = crashEpoch tr k + 1 := by
  rw [crashEpoch_succ, List.filter_cons]
  rcases h with h | h
  · rw [h, if_pos rfl]
    rfl
  · rw [h, if_pos rfl]
    rfl

/-- Fresh memory that shows what stood there keeps the answers its words depended on. -/
theorem shadowOf_allocFresh {k : Nat} {c : Ctx} {b n lb pu d : Nat} {kd : Kind} {ly : Nat → Option (Nat × Nat)}
    {ex v rd : Bool} {sh cell w du : Nat} {content : Loc → Nat} {ins : Instr}
    (h : (tr[k]?).map Prod.fst =
      some (some (.act c (some (.allocFresh c b n lb kd pu d ly ex sh content)) v du cell w rd)))
    (hi : code.instr ((preState u₀ tr k).ctl c).pc = some ins)
    (ha : (∃ a s l kn p y e, ins = .alloc a s l kn p y e) ∨ (∃ a st s l kn p y e, ins = .allocS a st s l kn p y e) ∨
      ∃ a st s l p, ins = .allocP a st s l p) :
    (shadowOf code u₀ tr (k + 1) c).memAns = (shadowOf code u₀ tr k c).memAns := by
  rw [shadowOf, h]
  dsimp only
  rw [if_pos rfl, hi]
  rcases ha with ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> rfl

/-- A message register names a receipt of the running epoch, or the phantom. -/
theorem msgAnsOf_all {s : State} {ep : Nat} {c : Ctx} {l : Ctl} (hr : ∀ i m, P (.receipt c ep i m)) (hp : P .phantom) :
    ∀ m, ∀ a ∈ msgAnsOf s ep c l m, P a := by
  intro m a ha
  unfold msgAnsOf at ha
  split at ha
  · cases ha
  · split at ha
    · rw [List.mem_singleton.mp ha]
      exact hr _ _
    · rw [List.mem_singleton.mp ha]
      exact hp

/-- The newest receipts of a context are receipts of the running epoch. -/
theorem lastTaken_all {s : State} {ep : Nat} {c : Ctx} (hr : ∀ i m, P (.receipt c ep i m)) :
    ∀ a ∈ lastTakenTagged s ep c, P a := by
  have fold : ∀ xs : List Ans, (∀ a ∈ xs, P a) → ∀ a ∈ xs.foldr (fun a acc =>
      if acc.any (fun a' => a'.qid == a.qid) then acc else a :: acc) [], P a := by
    intro xs h
    induction xs with
    | nil => exact fun _ h => by cases h
    | cons x xs ih =>
      have ih := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
      intro a ha
      rw [List.foldr_cons] at ha
      split at ha
      · exact ih a ha
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact h _ List.mem_cons_self
        · exact ih a ha
  refine fold _ fun a ha => ?_
  obtain ⟨i, _, h⟩ := List.mem_filterMap.mp ha
  split at h
  · split at h
    · cases h
      exact hr _ _
    · cases h
  · cases h

theorem Mentions.taintReg {sh : Shadow Ans} (h : Mentions P sh) (hp : P .phantom) (r : Reg) :
    Mentions P (sh.taintReg .phantom r) := by
  have cons : ∀ {xs : List Ans} {q : Reg}, (∀ a ∈ xs, P a) → ∀ a ∈ if q = r then .phantom :: xs else xs, P a := by
    intro xs q h a ha
    split at ha
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hp
      · exact h a ha
    · exact h a ha
  exact ⟨fun q => cons (h.ans q), fun q => cons (h.cap q), h.ctl, h.mem, h.shape⟩

/-- From step `n` on the shadows name only answers they named there, receipts of the epochs since and phantoms. -/
theorem shadowOf_mentions {n : Nat} (hr : ∀ k c i m, n ≤ k → P (.receipt c (crashEpoch tr k) i m)) (hc : P .clock)
    (hp : P .phantom) (h : ∀ c, Mentions P (shadowOf code u₀ tr n c)) {k : Nat} (hk : n ≤ k) :
    ∀ c, Mentions P (shadowOf code u₀ tr k c) := by
  induction hk with
  | refl => exact h
  | @step k hk ih =>
    intro c
    have hm : ∀ c' l, ∀ m, ∀ a ∈ msgAnsOf (preState u₀ tr k).ref (crashEpoch tr k) c' l m, P a :=
      fun c' l => msgAnsOf_all (fun i m => hr k c' i m hk) hp
    have more : ∀ {zs : List Ans} {z : Nat}, (∀ a ∈ zs, P a) → Mentions P { shadowOf code u₀ tr k c with
        shape := (shadowOf code u₀ tr k c).shape ||| z, shapeAns := (shadowOf code u₀ tr k c).shapeAns ++ zs } :=
      fun hz => ⟨(ih c).ans, (ih c).cap, (ih c).ctl, (ih c).mem,
        fun a ha => (List.mem_append.mp ha).elim ((ih c).shape a) (hz a)⟩
    unfold shadowOf
    split
    · split
      · dsimp only
        split
        · have hs := fun {pc ins join post postCap took words freeLab} => (ih c).step (pc := pc) (i := ins)
            (join := join) (post := post) (postCap := postCap) (took := took) (words := words) (freeLab := freeLab)
            (phQ := 2 ^ 64) (hm c ((preState u₀ tr k).ctl c)) fun _ _ => hc
          repeat' split
          all_goals first
            | exact hs
            | exact hs.clearMem _ _
        · exact ih c
      · dsimp only
        split
        · exact more ((ih _).shapeAnsOf (hm _ _))
        · exact ⟨(ih c).ans, (ih c).cap, (ih c).ctl, (ih c).mem, (ih c).shape⟩
        · exact ih c
    · exact (ih c).keepDur _ _ _
    · exact (ih c).keepDur _ _ _
    · split
      · exact (ih c).taintReg hp _
      · exact ih c
    · split
      · have ht := (ih c).taintReg hp ‹Reg›
        refine ⟨((ih c).taintReg hp _).ans, ((ih c).taintReg hp _).cap, fun e he => ?_, (ih c).mem, (ih c).shape⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact fun a ha => by rw [List.mem_singleton.mp ha]; exact hp
        · exact (ih c).ctl e he
      · exact ih c
    · refine ⟨(ih c).ans, (ih c).cap, (ih c).ctl, fun x a ha => ?_, (ih c).shape⟩
      dsimp only at ha
      split at ha
      · rw [List.mem_singleton.mp ha]
        exact hp
      · exact (ih c).mem x a ha
    · dsimp only
      refine ⟨(ih c).ans, (ih c).cap, (ih c).ctl, (ih c).mem, ?_⟩
      split
      · exact (ih c).shape
      · exact fun a ha => (List.mem_append.mp ha).elim ((ih c).shape a) (lastTaken_all (fun i m => hr k _ i m hk) a)
    · exact ih c

/-- An answer an effect depends on after a crash or a warm restart was received after it, or a word of durable
    memory held it: the memory shape, the registers and the control name no answer from before. -/
theorem answer_after_crash {n k : Nat} {c : Ctx} {ins : Instr} {pc : Nat} {l : Ctl} {a : Ans}
    (hc : (tr[n]?).map Prod.fst = some (some (.env .crash)) ∨
      (tr[n]?).map Prod.fst = some (some (.env .crashWarm))) (hk : n < k)
    (ha : a ∈ ((shadowOf code u₀ tr k c).at pc).deps ins
      (msgAnsOf (preState u₀ tr k).ref (crashEpoch tr k) c l)) :
    (∀ c' ep i m, a = .receipt c' ep i m → crashEpoch tr n < ep) ∨
      ∃ c' x, (preState u₀ tr n).ref.inDurable x = true ∧ a ∈ (shadowOf code u₀ tr n c').memAns x := by
  have hr : ∀ j c i m, n + 1 ≤ j → ((∀ c' ep i' m', Ans.receipt c (crashEpoch tr j) i m = .receipt c' ep i' m' →
      crashEpoch tr n < ep) ∨ ∃ c' x, (preState u₀ tr n).ref.inDurable x = true ∧
        Ans.receipt c (crashEpoch tr j) i m ∈ (shadowOf code u₀ tr n c').memAns x) := by
    refine fun j c i m hj => .inl fun c' ep i' m' he => ?_
    injection he with _ he
    subst he
    exact Nat.lt_of_lt_of_le (by rw [crashEpoch_crash hc]; exact Nat.lt_succ_self _) (crashEpoch_mono hj)
  have h := shadowOf_mentions (code := code) (u₀ := u₀) (tr := tr) (n := n + 1)
    (P := fun a => (∀ c' ep i m, a = .receipt c' ep i m → crashEpoch tr n < ep) ∨
      ∃ c' x, (preState u₀ tr n).ref.inDurable x = true ∧ a ∈ (shadowOf code u₀ tr n c').memAns x)
    hr (.inl nofun) (.inl nofun) (fun c => ?_) hk c
  · exact (h.at pc).deps (msgAnsOf_all (fun i m => hr k c i m hk) (.inl nofun)) a ha
  · have he : shadowOf code u₀ tr (n + 1) c = (shadowOf code u₀ tr n c).keepDur (preState u₀ tr n).ref.inDurable
        ((preState u₀ tr (n + 1)).ctl c).lab ((preState u₀ tr (n + 1)).ctl c).capLab := by
      conv_lhs => unfold shadowOf
      rcases hc with hc | hc <;> rw [hc]
    rw [he]
    refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h), fun x a ha => ?_,
      fun _ h => (by cases h)⟩
    replace ha : a ∈ if (preState u₀ tr n).ref.inDurable x then (shadowOf code u₀ tr n c).memAns x else [] := ha
    split at ha
    · exact .inr ⟨c, x, by assumption, ha⟩
    · cases ha

end Gabbro.Core.Ref
