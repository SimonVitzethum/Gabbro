module
public import Core.Trusted.Proofs.Solo.Next.Runs
public import Core.Trusted.Proofs.Ideal.Later.Threads
public import Core.Trusted.Proofs.Ideal.Later.Extend

/-
  A solo execution of B goes on with one event of the program context (`ExecutionOfFrom.snoc`): what the other contexts
  did before it stays as it was allowed.
-/
@[expose] public section
namespace Gabbro.Core.Axiomatic
open Gabbro.Core.Ref

namespace Twin
variable {x y : Execution} {n : Nat} (T : Twin x y n)
include T

theorem ends {f b g : Nat} (hf : f < n) (h : x.Ends f b g) : y.Ends f b g := by
  rcases h with ⟨c, h, d, shp, h1, h2, h3, h4⟩ | ⟨c, h, shp, h1, h2⟩ | ⟨c, h, shp, h1, h2⟩
  · exact .inl ⟨c, h, d, shp, T.old hf h1, h2, h3, fun ⟨r, c, h, s, h5, h6, h7⟩ =>
      h4 ⟨r, c, h, s, h5, T.symm.old (Nat.lt_trans h5 hf) h6, h7⟩⟩
  · exact .inr (.inl ⟨c, h, shp, T.old hf h1, h2⟩)
  · exact .inr (.inr ⟨c, h, shp, T.old hf h1, h2⟩)

theorem endedBefore {b g i : Nat} (hi : i ≤ n) (h : x.EndedBefore b g i) : y.EndedBefore b g i := by
  obtain ⟨r, h1, h2⟩ := h
  exact ⟨r, h1, T.ends (Nat.lt_of_lt_of_le h1 hi) h2⟩

theorem gives {c : Ctx} {h : Handle} {s : Nat} (hs : s < n) : y.Gives c h s ↔ x.Gives c h s := by
  unfold Execution.Gives; rw [T.event s hs]

theorem loses {c : Ctx} {h : Handle} {s : Nat} (hs : s < n) : y.Loses c h s ↔ x.Loses c h s := by
  unfold Execution.Loses; rw [T.event s hs]

theorem losesSelf {c : Ctx} {h : Handle} {s : Nat} (hs : s < n) : y.LosesSelf c h s ↔ x.LosesSelf c h s := by
  unfold Execution.LosesSelf; rw [T.event s hs]

theorem holds {c : Ctx} {h : Handle} {i : Nat} (hi : i < n) (H : x.Holds c h i) : y.Holds c h i := by
  obtain ⟨s, h1, h2, h3⟩ := H
  refine ⟨s, (T.hb _ _ hi).mpr h1, (T.gives (T.ltl h1 hi)).mpr h2, fun l h4 h5 h6 => ?_⟩
  have hl := T.symm.ltl h5 hi
  exact h3 l ((T.hb _ _ hl).mp h4) ((T.hb _ _ hi).mp h5) ((T.loses hl).mp h6)

theorem staleBefore {hw : Hw} {c : Ctx} {h : Handle} {i : Nat} (hi : i < n) (H : x.StaleBefore hw c h i) :
    y.StaleBefore hw c h i := by
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := H
  have hr := Nat.lt_trans h1 hi
  refine ⟨r, h1, h2.imp (T.ends hr) (T.losesSelf hr).mpr, fun f h6 h7 h8 => h3 f h6 h7 (T.symm.old (Nat.lt_trans h7 hi)
    h8), fun f h6 h7 h8 => h4 f h6 h7 (T.symm.old (Nat.lt_trans h7 hi) h8), h5.imp_right ?_⟩
  rintro ⟨h6, h7, h', h8, h9, h10⟩
  exact ⟨T.ends hr h6, fun q c' h' s h11 h12 => h7 q c' h' s h11 (T.symm.old (Nat.lt_trans h11 hi) h12), h', h8, h9,
    T.holds hi h10⟩

theorem liveAt {i b g : Nat} (hi : i < n) (he : ∀ f, n ≤ f → ¬ y.Ends f b g) (H : x.LiveAt i b g) :
    y.LiveAt i b g := by
  obtain ⟨a, s, o, l, k, p, h1, h2, h3, h4⟩ := H
  refine ⟨a, s, o, l, k, p, T.created (T.ltl h2 hi) h1, (T.hb _ _ hi).mpr h2, fun h => h3 (T.symm.crashBetween hi h),
    fun f h5 => ?_⟩
  rcases Nat.lt_or_ge f n with hf | hf
  · exact (h4 f (T.symm.ends hf h5)).imp_right (T.hb _ _ hf).mpr
  · exact (he f hf h5).elim

theorem count {i : Nat} (hi : i < n) (c : Ctx) (m : Nat) :
    y.recvCount i c m = x.recvCount i c m ∧ y.askCount i c m = x.askCount i c m := by
  have crash : ∀ k, y.CrashBetween k i ↔ x.CrashBetween k i := fun k =>
    ⟨T.symm.crashBetween hi, T.crashBetween hi⟩
  constructor
  · rw [Execution.recvCount, Execution.recvCount]
    refine List.countP_congr fun k hk => ?_
    rw [T.event k (Nat.lt_trans (List.mem_range.mp hk) hi)]
    cases x.event k with
    | none => rfl
    | some e =>
        cases e <;> first
          | exact Iff.rfl
          | exact iff_of_eq (congrArg (fun b => (_ && !b) = true) (decide_eq_decide.mpr (crash k)))
  · rw [Execution.askCount, Execution.askCount]
    refine List.countP_congr fun k hk => ?_
    rw [T.event k (Nat.lt_trans (List.mem_range.mp hk) hi)]
    cases x.event k with
    | none => rfl
    | some e =>
        cases e <;> first
          | exact Iff.rfl
          | exact iff_of_eq (congrArg (fun b => (_ && !b) = true) (decide_eq_decide.mpr (crash k)))

end Twin

section
variable {x : Execution} {hw : Hw} {e : Ev} {code : Code} {outside device : Ctx → Bool} {clearance dom0 : Ctx → Nat}
  {t0 : Ctx → TCtl} {img ua0 : Nat → Nat}

/-- An execution of B with one program context goes on with one more event of that context, if the context follows its
    code there, reads the last update of a word and frees a cell of its own. -/
theorem ExecutionOfFrom.snoc (h : ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 x) (S : Solo x hw)
    (ho : outside 0 = false) (hs : ∀ c, outside c = true → c ≠ 0) (ha : e.Adds) (ht : x.Takes e)
    (hf : ∀ hd d s, e = .free 0 hd d s → ∃ a n, x.Mine a hd.base n hd.gen) {evs : List (Nat × Ev)}
    (he : x.EventsOf 0 evs) (hr : Thread (x.snoc 0 e) code hw 0 (t0 0) (evs ++ [(x.size, e)])) :
    ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 (x.snoc 0 e) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23,
    h24, h25, h26, h27, h28, hh⟩ := h
  have T := S.twin hh ha
  have old : ∀ {i d}, (x.snoc 0 e).event i = some d → d.Adds ∨ (i < x.size ∧ x.event i = some d) := fun h =>
    (snoc_cases S.wf h).elim .inr fun h => .inl (h.2 ▸ ha)
  have ends : ∀ {a b n g f : Nat}, x.Theirs hw a b n g → x.size ≤ f → ¬ (x.snoc 0 e).Ends f b g := by
    intro a b n g f h30 h31 h32
    rcases h32 with ⟨c, h, d, s, h32, h33, h34, -⟩ | ⟨c, h, s, h32, -⟩ | ⟨c, h, s, h32, -⟩ <;>
      rcases snoc_cases S.wf h32 with ⟨h35, -⟩ | ⟨-, rfl⟩
    · exact Nat.not_lt.mpr h31 h35
    · obtain rfl : c = 0 := ha
      obtain ⟨a', n', h36⟩ := hf _ _ _ rfl
      rw [h33, h34] at h36
      exact S.mine_theirs h36 h30
    · exact Nat.not_lt.mpr h31 h35
    · exact ha
    · exact Nat.not_lt.mpr h31 h35
    · exact ha
  have simple : ∀ {i d}, x.event i = some d → d.Solitary := fun h => S.solitary _ _ h
  have nopre : ∀ {i c c' hs s}, x.event i ≠ some (.preempt c c' hs s) := fun h => by
    rcases S.ev _ _ h with h | h | h <;> cases h
  have nopre' : ∀ {i c c' hs s}, (x.snoc 0 e).event i ≠ some (.preempt c c' hs s) := fun h =>
    (old h).elim id fun h => nopre h.2
  refine ⟨h1, h2, T.wy, h4, S.runtime hh ha ht,
    fun i l v h => (old h).elim False.elim fun h => h6 i l v h.2,
    fun i l v h => (old h).elim False.elim fun h => h7 i l v h.2,
    fun i l v h => (old h).elim False.elim fun h => h8 i l v h.2,
    fun i c pc r v h' npc h => (old h).elim False.elim fun h => h9 i c pc r v h' npc h.2,
    fun i c r v h => (old h).elim False.elim fun h => h10 i c r v h.2,
    fun i a b c h => (old h).elim False.elim fun h => h11 i a b c h.2,
    fun i l v h => (old h).elim False.elim fun h => h12 i l v h.2,
    fun i l v h => (old h).elim False.elim fun h => h13 i l v h.2,
    fun i a b c h => (old h).elim False.elim fun h => h14 i a b c h.2,
    fun i h => (old h).elim False.elim fun h => h15 i h.2,
    fun i h => (old h).elim False.elim fun h => h16 i h.2,
    fun i a b h => (old h).elim False.elim fun h => h17 i a b h.2,
    fun i h => (old h).elim False.elim fun h => h18 i h.2,
    fun i h => (old h).elim False.elim fun h => h19 i h.2,
    fun h => S.multiCopy hh ha ht ho (h20 h),
    fun i a b h => (old h).elim False.elim fun h => h21 i a b h.2,
    fun i l h => (old h).elim False.elim fun h => h22 i l h.2,
    fun i c d h => (old h).elim False.elim fun h => ?_,
    fun i d h => (old h).elim False.elim fun h => h24 i d h.2,
    fun i l h => (old h).elim False.elim fun h => (simple h.2).elim,
    fun i a b c h => (old h).elim False.elim fun h => (simple h.2).elim,
    fun i a b h => (old h).elim False.elim fun h => (simple h.2).elim, fun d => ?_, rfl⟩
  · rw [T.timelineBefore (Nat.le_of_lt h.1)]
    exact h23 i c d h.2
  · by_cases hd : d = 0
    · subst hd
      refine ⟨evs ++ [(x.size, e)], ⟨fun i d h h' => ?_, fun p hp => ?_, List.pairwise_append.mpr
        ⟨he.2.2.imp_of_mem fun {a b} _ hb h => (T.hb _ _ (S.wf.lt (he.2.1 b hb).1)).mpr h, .cons (fun _ h => by cases h)
          .nil, fun p hp q hq => ?_⟩⟩, fun _ => ⟨hr, fun h => absurd rfl h, fun j c₀ hs s h => absurd h nopre',
          fun j c₀ hs s h => absurd h nopre'⟩, fun h => absurd (ho.symm.trans h) Bool.false_ne_true⟩
      · rcases snoc_cases S.wf h with ⟨-, h⟩ | ⟨rfl, rfl⟩
        · exact List.mem_append_left _ (he.1 _ _ h h')
        · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      · rcases List.mem_append.mp hp with hp | hp
        · have h := he.2.1 p hp
          exact ⟨T.old (S.wf.lt h.1) h.1, h.2⟩
        · cases List.mem_singleton.mp hp
          exact ⟨snoc_last (c := 0), .inl ha.ctx_eq⟩
      · cases List.mem_singleton.mp hq
        have h := he.2.1 p hp
        have hp' := S.wf.lt h.1
        rcases h.2 with h2 | h2 | h2
        · exact .po (.inr ⟨rfl, _, h.1, h2⟩)
        · exact T.wy.crashOut _ _ (.inl (T.old hp' (h.1.trans (congrArg some h2)))) ⟨_, snoc_last (c := 0)⟩ hp'
        · exact T.wy.crashOut _ _ (.inr (T.old hp' (h.1.trans (congrArg some h2)))) ⟨_, snoc_last (c := 0)⟩ hp'
    · obtain ⟨evs', h30, h31, h32⟩ := h28 d
      have lt : ∀ {p}, p ∈ evs' → p.1 < x.size := fun hp => S.wf.lt (h30.2.1 _ hp).1
      refine ⟨evs', ⟨fun i d' h h' => ?_, fun p hp => ⟨T.old (lt hp) (h30.2.1 p hp).1, (h30.2.1 p hp).2⟩,
        h30.2.2.imp_of_mem fun {a b} _ hb h => (T.hb _ _ (lt hb)).mpr h⟩, fun h => ?_, fun h p hp => ?_⟩
      · rcases snoc_cases S.wf h with ⟨-, h⟩ | ⟨rfl, rfl⟩
        · exact h30.1 _ _ h h'
        · rcases h' with h' | h' | h'
          · exact absurd (h'.1.symm.trans ha.ctx_eq.1) hd
          · rw [h'] at ha; exact ha.elim
          · rw [h'] at ha; exact ha.elim
      · obtain ⟨h33, h34, -⟩ := h31 h
        refine ⟨(h33.pays fun p hp => lt hp).1 (S.carries hh ha), fun h2 p hp h35 => ?_,
          fun j c₀ hs s h => absurd h nopre', fun j c₀ hs s h => absurd h nopre'⟩
        obtain ⟨s, c₀, d', h36, h37, h38⟩ := h34 h2 p hp h35
        exact ⟨s, c₀, d', T.old (T.ltl h37 (lt hp)) h36, (T.hb _ _ (lt hp)).mpr h37,
          fun h => h38 (T.symm.crashBetween (lt hp) h)⟩
      · have hp' := lt hp
        have hpe := (h30.2.1 p hp).1
        have live : ∀ {h' : Handle}, x.Holds d h' p.1 → x.LiveAt p.1 h'.base h'.gen →
            (x.snoc 0 e).LiveAt p.1 h'.base h'.gen := fun h1 h2 => by
          obtain ⟨a, n, h3, -⟩ := S.born hpe h1 hd
          exact T.liveAt hp' (fun f hf => ends h3 hf) h2
        rcases h32 h p hp with h35 | ⟨h', ev, h35, h36, h37, h38, h39, h40, h41⟩ | ⟨_, _, h35, -⟩ | h35 | h35 |
          ⟨b, s, g, o, l, pu, h35, h36, h37, h38, h39, h40, h41, h42⟩ | ⟨_, _, _, _, _, _, _, h35, -⟩ |
          ⟨d', h', s, h35, h36, h37, h38, h39, h40⟩ | ⟨d', h', s, h35, h36, h37, h38, h39, h40⟩ |
          ⟨_, _, _, h35, -⟩ | h35 | ⟨_, h35⟩
        · exact .inl h35
        · refine .inr (.inl ⟨h', ev, h35, h36, h37, h38, fun h => ?_, h40, fun h => ?_⟩)
          · have h42 := h39 h
            refine T.readValue (fun w hw => ?_) h42
            exact Nat.lt_trans (S.source (hpe.trans (congrArg some h35)) hw).1.1 hp'
          · obtain ⟨h42, h43, h44, n, c', size, o, lb, k, pu, du, ly, shp, h45, h46, h47, h48⟩ := h41 h
            have up : ∀ {i}, i < p.1 → i < x.size := fun h => Nat.lt_trans h hp'
            refine ⟨h42.imp (T.holds hp') (T.staleBefore hp'), h43, ?_, n, c', size, o, lb, k, pu, du, ly, shp, ?_,
              fun h => T.staleBefore hp' (h46 h), h47, fun h => h48 fun h' => h (T.endedBefore (Nat.le_of_lt hp') h')⟩
            · rcases h44 with h44 | h44 | ⟨h44, r, c', h'', s, h49, h50, h51, h52, h53⟩
              · exact .inl fun r c' h'' s h1 h2 => h44 r c' h'' s h1 (T.symm.old (up h1) h2)
              · exact .inr (.inl (T.staleBefore hp' h44))
              · exact .inr (.inr ⟨h44, r, c', h'', s, h49, T.old (up h49) h50, h51, h52, fun f h1 h2 h3 =>
                  h53 f h1 h2 (T.symm.old (up h2) h3)⟩)
            · rcases h45 with h45 | ⟨ct, h45⟩
              · exact .inl (T.old (S.wf.lt h45) h45)
              · exact (simple h45).elim
        · exact (simple (hpe.trans (congrArg some h35))).elim
        · exact .inr (.inr (.inr (.inl h35)))
        · exact .inr (.inr (.inr (.inr (.inl h35))))
        · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨b, s, g, o, l, pu, h35, h36, h37, h38, h39, h40,
            by rw [T.cellsAt (Nat.le_of_lt hp')]; exact h41, h42⟩)))))
        · exact (simple (hpe.trans (congrArg some h35))).elim
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d', h', s, h35, h36, h37, T.holds hp' h38,
            live h38 h39, h40⟩)))))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d', h', s, h35, h36, h37, T.holds hp' h38,
            live h38 h39, h40⟩))))))))
        · exact (nopre (hpe.trans (congrArg some h35))).elim
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h35))))))))))
        · exact (simple (hpe.trans (congrArg some h35))).elim

end
end Gabbro.Core.Axiomatic
