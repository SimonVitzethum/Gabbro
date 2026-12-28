module

public import Core.Lang.M0a.Proofs.Bounds.OnS
public import Core.Lang.M0a.Proofs.Image.OnA.Ends

/-
  The steps of the thread of an image of one context: every one takes down what is left to it (`Takes.pays`), so there
  are few before a crash (`paces_alone`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {I : Img} {T' : Mid → Due → Pt → Prop} {o u v : Mid} {d d' d₀ : Due} {t : S.Thread} {s s' : S.SState}
  {img : S.SImage} {os : S.Os} {hw : S.SHw} {e : S.SEv} {p q : Pt} {T : Nat → Bool} {N V c n K : Nat} {tr : S.STrace}

/-- A thread on its way is at no jump to itself. -/
theorem no_spin (h : Leads I Nowhere u d p) : ∀ x, I.code p.rip ≠ some (.jmp p.rip, x) := by
  induction h with
  | here h => exact h.elim
  | quiet _ _ _ ih => exact ih
  | move T' ht _ ih =>
    intro x he
    cases ht with
    | go h1 _ _ h2 | lent _ h1 _ _ h2 =>
      rw [he] at h1
      cases h1
      exact ih _ _ _ (h2 p.flags) _ he
    | held h1 | drop h1 | given h1 | enter h1 | leave h1 | map h1 | unmap h1 | send h1 | look h1 | wait h1 | exit h1
    | noted _ h1 | asked _ h1 =>
      rw [he] at h1
      cases h1

theorem after_rip {i : S.SInstr} (hi : simple i = true) (fr : S.Flags) :
    (p.after fr i).rip ∈ i.succsClosed p.rip := by
  cases i with
  | jcc cc a =>
    show (if cc.holds p.flags then { p with rip := a } else p.next : Pt).rip ∈ [a, p.rip + 1]
    split
    · exact .head _
    · exact .tail _ (.head _)
  | jmp => exact .head _
  | _ => first | exact .head _ | cases hi

/-- The thread is on its way, and what is left to it and `c` steps are together at most `V`. -/
def Spent (I : Img) (T : Nat → Bool) (N V c : Nat) (u : Mid) (d : Due) (p : Pt) : Prop :=
  Leads I Nowhere u d p ∧ p.rip < N ∧ ∃ n, Far n u ∧ left T N n d p.rip + c ≤ V

/-- **An instruction along the way takes down what is left.** -/
theorem Takes.pays (P : Paved I.code T N) (hy : I.yard = none) (ht : Takes I T' u d p)
    (hT : ∀ u d p, T' u d p → Leads I Nowhere u d p) (hl : Leads I Nowhere u d p) (hn : Far n u)
    (hv : left T N n d p.rip + c ≤ V) : Takes I (Spent I T N V (c + 1)) u d p := by
  have pay : ∀ {x : S.SInstr × Option S.SOp} {v : Mid} {d' : Due} {q : Pt} {m : Nat}, T' v d' q →
      I.code p.rip = some x → q.rip ∈ x.1.succsClosed p.rip → Far m v → d'.pays m ≤ d.pays n →
      (tolls x = true → d'.pays m < d.pays n) → Spent I T N V (c + 1) v d' q := by
    intro x v d' q m h1 h2 h3 h4 h5 h6
    have h7 : x.1 ≠ .jmp p.rip := fun h => no_spin hl x.2 (by rw [h2, ← h])
    refine ⟨hT _ _ _ h1, ?_, m, h4, ?_⟩
    · obtain ⟨h8, h9⟩ := P.edge _ _ h2
      rcases h9 _ h3 with ⟨_, h10⟩ | ⟨_, h10, _⟩
      · exact absurd h10 h7
      · omega
    · have := P.less h2 h3 h7 h5 h6
      omega
  -- a step of the lines pays for a mark or a call
  have step : ∀ {x : S.SInstr × Option S.SOp} {e : Option Deed} {v : Mid} {q : Pt}, u.Step e v → T' v .no q →
      I.code p.rip = some x → q.rip ∈ x.1.succsClosed p.rip → d = .no → Spent I T N V (c + 1) v .no q :=
    fun h1 h2 h3 h4 h5 => by
      subst h5
      obtain ⟨m, rfl, h6⟩ := hn.down (.step h1)
      exact pay h2 h3 h4 h6 (by simp only [Due.pays]; omega) fun _ => by simp only [Due.pays]; omega
  cases ht with
  | lent h | noted h | asked h => exact absurd hy h
  | go h1 h2 h3 h4 =>
    refine .go h1 h2 h3 fun fr => pay (h4 fr) h1 (after_rip h2 fr) hn (Nat.le_refl _) fun h => ?_
    rename_i i
    cases i <;> first | (cases h2; done) | (cases h; done)
  | held h1 h2 h3 h4 => exact .held h1 h2 h3 (step h3 h4 h1 (.head _) rfl)
  | drop h1 h2 h3 h4 h5 h6 h7 h8 =>
    obtain ⟨m, rfl, h9⟩ := hn.down (.step h3)
    exact .drop h1 h2 h3 h4 h5 h6 (pay h7 h1 (.head _) h9 (by simp only [Due.pays]; omega) nofun) h8
  | given h1 h2 h3 h4 => exact .given h1 h2 h3 (pay h4 h1 (.head _) hn (Nat.le_refl _) nofun)
  | enter h1 h2 h3 h4 h5 => exact .enter h1 h2 h3 h4 (pay h5 h1 (.head _) hn (Nat.le_refl _) nofun)
  | leave h1 h2 h3 h4 => exact .leave h1 h2 h3 (pay h4 h1 (.head _) hn (Nat.le_refl _) nofun)
  | map h1 h2 h3 h4 h5 h6 h7 =>
    refine .map h1 h2 h3 h4 h5 (fun b c e hm hq => ?_) ?_
    · obtain ⟨v, h8, h9⟩ := h6 b c e hm hq
      obtain ⟨m, rfl, h10⟩ := hn.down (.step h8)
      exact ⟨v, h8, pay h9 h1 (.head _) h10 (by simp only [Due.pays]; omega) fun _ => by simp only [Due.pays]; omega⟩
    · obtain ⟨v, h8, h9⟩ := h7
      exact ⟨v, h8, fun r c e hr hb => step h8 (h9 r c e hr hb) h1 (.head _) rfl⟩
  | unmap h1 h2 h3 h4 h5 h6 =>
    exact .unmap h1 h2 h3 h4
      (fun r c e hr => pay (h5 r c e hr) h1 (.head _) hn (Nat.le_succ _) fun _ => Nat.lt_succ_self _)
      fun c e => pay (h6 c e) h1 (.head _) hn (Nat.le_succ _) fun _ => Nat.lt_succ_self _
  | send h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    exact .send h1 h2 h3 h4 h5 h6 h7 h8 fun r c e hr => step h8 (h9 r c e hr) h1 (.head _) rfl
  | look h1 h2 h3 h4 h5 h6 =>
    exact .look h1 h2 h3 h4
      (fun w hw => let ⟨v, h7, h8⟩ := h5 w hw; ⟨v, h7, fun c e => step h7 (h8 c e) h1 (.head _) rfl⟩)
      (let ⟨v, h7, h8⟩ := h6; ⟨v, h7, fun c e => step h7 (h8 c e) h1 (.head _) rfl⟩)
  | wait h1 h2 h3 h4 h5 h6 =>
    exact .wait h1 h2 h3 h4
      (fun w hw => let ⟨v, h7, h8⟩ := h5 w hw; ⟨v, h7, fun c e => step h7 (h8 c e) h1 (.head _) rfl⟩)
      (let ⟨v, h7, h8⟩ := h6; ⟨v, h7, fun c e => step h7 (h8 c e) h1 (.head _) rfl⟩)
  | exit h1 h2 h3 h4 h5 h6 h7 => exact .exit h1 h2 h3 h4 h5 h6 h7

/-- A thread that has not ended comes to an instruction with its lines. -/
theorem Spent.takes (P : Paved I.code T N) (hy : I.yard = none) (h : Leads I Nowhere u d p) : p.rip < N →
    ∀ {n}, Far n u → left T N n d p.rip + c ≤ V → Bound I u d t s → t.done = false → p = ptOf t s →
      ∃ v, Bound I v d t s ∧ Takes I (Spent I T N V (c + 1)) v d p := by
  induction h with
  | here h => exact h.elim
  | @quiet u v _ d p hs hq hl ih =>
    intro h1 n h2 h3 h4 h5 h6
    obtain ⟨m, rfl, h7⟩ := h2.down (.step hs)
    refine ih h1 h7 (Nat.le_trans (Nat.add_le_add_right ?_ _) h3) (h4.lines hs hq (h6 ▸ hl) h5) h5 h6
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Due.pays_mono (Nat.le_succ m) d) _)) _
  | move T' ht hT _ =>
    intro _ n h2 h3 h4 _ _
    exact ⟨_, h4, ht.pays P hy hT (.move T' ht hT) h2 h3⟩

/-- An event of a run of one thread that has ended is none of it, and it stays so. -/
theorem Ended.next (hs : S.SStep img.code os hw s e s') (ho : Own e) (hc : e ≠ .crash) (h : Ended s) :
    e.thread = none ∧ Ended s' := by
  obtain ⟨t, h1, h2⟩ := h
  cases hs with
  | exec hk hd | call hk hd | miss hk hd | wait hk hd | intr hk hd =>
    obtain rfl : _ = 0 := ho
    cases h1.symm.trans hk
    cases h2.symm.trans hd
  | @drain _ _ _ rest hk =>
    obtain rfl : _ = 0 := ho
    cases h1.symm.trans hk
    exact ⟨rfl, { t with buf := rest }, rfl, h2⟩
  | _ => first | exact ho.elim | exact absurd rfl hc | exact ⟨rfl, t, h1, h2⟩

/-- Every step of the thread is paid. -/
theorem spent_next (R : Quits I o d₀) (H : Host I img os hw) (P : Paved I.code T N)
    (h : acts img tr ≤ V ∧ (Ended s ∨ At I (Spent I T N V (acts img tr)) s)) (ha : Alone s)
    (hs : S.SStep img.code os hw s e s') (ho : Own e) (hc : e ≠ .crash) :
    acts img (tr ++ [(s, e)]) ≤ V ∧ (Ended s' ∨ At I (Spent I T N V (acts img (tr ++ [(s, e)]))) s') := by
  obtain ⟨h1, h2 | ⟨u, d, t, h2, h3, h4, h5, n, h6, h7⟩⟩ := h
  · obtain ⟨h3, h4⟩ := h2.next hs ho hc
    rw [acts_snoc, h3]
    exact ⟨h1, .inl h4⟩
  · by_cases hth : e.thread = some 0
    · obtain ⟨v, h8, h9⟩ := Spent.takes P H.alone.yard h4 h5 h6 h7 h2 h3 rfl
      have h10 : acts img (tr ++ [(s, e)]) = acts img tr + 1 := by
        rw [acts_snoc, hth]
        dsimp only
        rw [h2.zero, Option.bind_some, h2.entry, H.ctx]
        rfl
      rw [h10]
      refine ⟨?_, h8.strides R H h3 h9 (fun _ _ _ h => h.1) hs ho hth⟩
      have h11 : (ptOf t s).rip < N := h5
      rw [left] at h7
      omega
    · obtain ⟨⟨t', h8, h9, h10, _⟩, _⟩ := h2.rests R.never hs ho hth hc
      have h11 : e.thread = none := by
        cases e <;> first | rfl | exact absurd (congrArg some ho) hth | exact ho.elim
      rw [acts_snoc, h11]
      exact ⟨h1, .inr ⟨u, d, t', h8, h9.trans h3, h10 ▸ ⟨h4, h5, n, h6, h7⟩⟩⟩

/-- **The image of a program of one context** whose code is a closed road and whose lines cost `K`. -/
theorem paces_alone (R : Quits I o d₀) (H : Host I img os hw) (P : Paved I.code T N) (hN : 0 < N) (hf : Far K o)
    (hd : d₀.pays K ≤ K + K)
    (hS : ∀ {tr s}, S.SRun img os hw (S.SState.start os) tr s → S.OutsideKeeps tr img hw hw.confined → Seen img tr s) :
    Paces img os hw ((K + K) * (N + 1) + N) where
  most {tr s} hr hk hq := by
    have seen := hS hr hk
    have key : ∀ (rest pre : S.STrace) (u : S.SState), tr = pre ++ rest → S.SRun img os hw u rest s →
        (acts img pre ≤ (K + K) * (N + 1) + N ∧
          (Ended u ∨ At I (Spent I T N ((K + K) * (N + 1) + N) (acts img pre)) u)) →
        acts img tr ≤ (K + K) * (N + 1) + N := by
      intro rest
      induction rest with
      | nil => exact fun pre u h1 _ h3 => by rw [h1, List.append_nil]; exact h3.1
      | cons q rest ih =>
        intro pre u h1 h2 h3
        have hm : q ∈ tr := h1 ▸ List.mem_append_right _ (.head _)
        cases h2 with
        | @cons _ v _ e _ h4 h5 =>
          exact ih (pre ++ [(u, e)]) v (h1.trans (List.append_assoc pre [(u, e)] rest).symm) h5
            (spent_next R H P h3 (seen.alone _ hm) h4 (seen.own _ hm) (hq _ hm))
    refine key tr [] _ rfl hr ⟨Nat.zero_le _, .inr ⟨o, d₀, _, alive_start R.toRuns H, rfl, ?_, hN, K, hf, P.start hd⟩⟩
    exact (alive_start R.toRuns H).on rfl
  there hr hk _ := by
    obtain ⟨t, h1, h2, _⟩ := (hS hr hk).last
    exact ⟨t, by rw [h1]; rfl, by rw [h2]; exact H.ctx⟩
  free hr hk q hq := by
    have h := (hS hr hk).own q hq
    exact ⟨fun _ _ h1 => by rw [h1] at h; exact h, fun _ h1 => by rw [h1] at h; exact h⟩
  goes {tr s k t} hr hk h1 h2 _ := by
    have seen := hS hr hk
    obtain ⟨u, d, t', hb, _⟩ := (tells_run R.toRuns H hr (tells_start R.toRuns H) hk).1.on
    obtain ⟨rfl, rfl⟩ := hb.unique h1
    obtain ⟨tr', s', m, h3, h4, h5, _, h6, h7, h8⟩ := hb.continues R H h2 hr seen.own
    refine ⟨tr', s', m, h3, h5, h6, h7, ?_, h8⟩
    obtain ⟨x, hx⟩ : ∃ x, (tr ++ tr')[m]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by rw [List.length_append]; exact h7)⟩
    obtain ⟨t', h10, h11, _⟩ := (hS h4.1.choose_spec h4.2).alone x (List.mem_of_getElem? hx)
    rw [S.STrace.ctx, S.STrace.threadAt, hx, Option.bind_some, h10]
    show img.decl.ctxOf t'.entry = some 0
    rw [h11]
    exact H.ctx

end Gabbro.Core.Lang.M0a.OnS
