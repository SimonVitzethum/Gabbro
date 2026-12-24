module

public import Core.Lang.M0a.Proofs.Image.Several.Act

/-
  The books and the state go on with each step a text describes (`Act.goes`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {B B' : Book} {g : Ring}
  {a b i j k l m n nn r rip w v : Nat} {args : List Nat} {s s' : SState} {t t' : Thread} {p : Pending} {e e' : SEv}
  {o : Mem} {d : GReg} {x : Nat → Option Nat}

theorem step_call (hs : SStep img.code os hw s (.call k nn args r []) s') :
    ∃ t, s.threads k = some t ∧ t.done = false ∧ nn = t.reg .rax ∧ args = t.args ∧ s' = callState os hw s k t r [] ∧
      ((os.spawn s.hist nn args).isSome = true → t.buf = []) := by
  cases hs with
  | call h1 h2 _ _ h5 => exact ⟨_, h1, h2, rfl, rfl, rfl, fun h => (h5 h).1⟩

/-- The thread a call starts runs, and has the first free number. -/
theorem step_new (hs : SStep img.code os hw s (.call k nn args r []) s') (h : s.threads j = none)
    (h' : s'.threads j ≠ none) :
    (∃ u, s'.threads j = some u ∧ u.done = false) ∧ ∀ j' < j, s.threads j' ≠ none := by
  obtain ⟨t, h1, _, rfl, rfl, rfl, _⟩ := step_call hs
  have hj : j ≠ k := fun hj => by
    subst hj
    cases h1.symm.trans h
  have h2 : (callState os hw s k t r []).threads j = (match os.spawn s.hist (t.reg .rax) t.args with
      | some (entry, sp) => if (s.threads j).isNone ∧ (∀ j', j' < j → (s.threads j').isSome) then
          some ⟨entry, fun q => if q = .rsp then word sp else word (os.spawnRegs (t.reg .rax) t.args t.reg t.flags q),
            os.spawnFlags (t.reg .rax) t.args t.reg t.flags, [], false, entry, false⟩
        else s.threads j
      | none => s.threads j) := if_neg hj
  rw [h2] at h' ⊢
  split at h'
  · rename_i entry sp h3
    split at h'
    · rename_i h4
      refine ⟨⟨_, if_pos h4, rfl⟩, fun j' h5 h6 => ?_⟩
      have h7 := h4.2 j' h5
      rw [h6] at h7
      cases h7
    · exact absurd h h'
  · exact absurd h h'

/-- A call that brings no stores of its own changes no word of a queue, if what it maps holds none. -/
theorem World.words_call (h : World tr img W n B s) (ho : Ordered tr img W n B x)
    (hs : SStep img.code os hw s (.call k nn args r []) s') (hl : (B.ring l).shared = true)
    (h1 : ∀ a len, os.maps nn args r = some (a, len) →
      ∀ b, (∃ w ∈ (B.ring l).nodes, InWord w b) ∨ InWord (W.tail l) b ∨ W.keeps l b → ¬ (a ≤ b ∧ b < a + len)) :
    Words W l (B.ring l) s'.mem := by
  obtain ⟨t, h2, _, rfl, rfl, rfl, _⟩ := step_call hs
  refine (h.words l hl).stay fun w b hw' hb => call_mem h2 (fun a len h3 => h1 a len h3 b ?_)
    (h.apart ho (ho.queue_free hl hw' hb) k)
  rcases hw' with rfl | hw'
  · exact .inr (.inl hb)
  · exact .inl ⟨w, hw', hb⟩

theorem no_maps {P : Nat → Nat → Prop} (h : os.maps nn args r = none) :
    ∀ a len, os.maps nn args r = some (a, len) → P a len :=
  fun _ _ h1 => by cases h.symm.trans h1

/-- The words of all queues, where one of them changed. -/
theorem turn_words {own : Nat → Option Nat} {pend : Nat → List Nat} {mem : Bytes} (h1 : Words W l g mem)
    (h2 : ∀ l', l' ≠ l → (B.ring l').shared = true → Words W l' (B.ring l') mem) (l' : Nat)
    (hl : ((B.turn l g own pend).ring l').shared = true) : Words W l' ((B.turn l g own pend).ring l') mem := by
  by_cases hll : l' = l
  · subst hll
    rw [turn_same]
    exact h1
  · rw [turn_other hll] at hl ⊢
    exact h2 l' hll hl

/-- A thread with an empty buffer has no store in the books. -/
theorem World.empty (h : World tr img W n B s) (hb : bufOf s k = []) : B.pend k = [] := by
  obtain ⟨_, _, _, _, h1⟩ := h.held
  have h2 := (h1 k).len
  rw [hb] at h2
  exact List.eq_nil_of_length_eq_zero h2

theorem World.emptied (h : World tr img W n B s) (hb : B.pend k = []) : bufOf s k = [] := by
  obtain ⟨_, _, _, _, h1⟩ := h.held
  have h2 := (h1 k).len
  rw [hb] at h2
  exact List.eq_nil_of_length_eq_zero h2.symm

theorem held_call (hn : tr[n]? = some (s, .call k nn args r [])) : held tr img n j [] = [] := by
  rw [held, hn]
  exact ite_self []

theorem thread_call (hn : tr[n]? = some (s, .call k nn args r [])) : tr.thread n = some k := by
  rw [STrace.thread, hn]
  rfl

/-- A call that gives memory back leaves the buffer of its thread empty. -/
theorem pend_back (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args)
    (hn : tr[n]? = some (s, .call k nn args 0 [])) {q : Nat × Nat} (h : os.unmaps nn args = some q) :
    pendAfter tr img n B k = [] := by
  show held tr img n k (B.pend k) = []
  rw [held, hn]
  refine if_pos ⟨rfl, ?_⟩
  rw [SysIO.drains, ← hun, h]
  exact Bool.or_true _

theorem exec_stays : Stays os s (.exec k rip) := nofun

/-- Each step a text describes goes on with the books and the state. -/
theorem Act.goes (h : Act tr img os W n B s e s' B') (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args) (ho : Ordered tr img W n B fun _ => none)
    (hw' : World tr img W n B s) (hn : tr[n]? = some (s, e)) (hn1 : tr[n + 1]? = some (s', e'))
    (hs : SStep img.code os hw s e s') :
    Does tr img W B n B' ∧ Buffers tr img B B' n ∧ World tr img W (n + 1) B' s' := by
  have plain : Plain tr img B n → (∃ k rip o d, e = .exec k rip ∧ img.code rip = some (.store o d)) →
      ∀ y ∈ tr.touches img n, y.atomic = false := fun h1 _ y hy => (h1 y hy).2.1
  have thr : ∀ {k}, tr.thread n = some k → Calm e → ∃ t', s'.threads k = some t' := fun hk hc => by
    obtain ⟨t, h1, _⟩ := (hw'.runs _).mp (hw'.acting hn hs hc hk)
    obtain ⟨t', h2, _⟩ := calm_thread hs hc h1
    exact ⟨t', h2⟩
  cases h with
  | run h1 h2 h3 h4 h5 =>
    exact ⟨.rest _ h5 (calm_crash h1 hn), buffers_after hn (plain h4),
      hw'.next hmap hun hn hs h1 h3.stays (plain h4) fun l => hw'.words_free ho hs h1 h3⟩
  | @drain k p he =>
    subst he
    have hop := op_drain (img := img) hn
    refine ⟨.rest _ (fun l => ⟨fun r h1 => ?_, fun h1 => ?_⟩) (calm_crash (e := .drain k p) trivial hn),
      buffers_after hn nofun, hw'.next hmap hun hn hs trivial nofun nofun fun l => hw'.words_free ho hs trivial trivial⟩
    · cases hop.symm.trans h1
    · cases hop.symm.trans h1
  | @look l k p rip o d t he h1 h2 h3 h4 h5 h6 h7 h8 =>
    subst he
    have hp : (∃ k' rip' o' d', SEv.exec k rip = .exec k' rip' ∧ img.code rip' = some (.store o' d')) →
        ∀ y ∈ tr.touches img n, y.atomic = false := fun ⟨_, _, _, _, a1, a2⟩ => by
      cases a1
      cases h1.symm.trans a2
    exact ⟨.rest _ h8 (calm_crash (e := .exec k rip) trivial hn), buffers_after hn hp,
      hw'.next hmap hun hn hs trivial exec_stays hp fun l hl => (hw'.words l hl).same (step_look hs h1 h2 h3 h4 h5).2.2⟩
  | @enter l k m rip o d t he h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    subst he
    have hp : (∃ k' rip' o' d', SEv.exec k rip = .exec k' rip' ∧ img.code rip' = some (.store o' d')) →
        ∀ y ∈ tr.touches img n, y.atomic = false := fun ⟨_, _, _, _, a1, a2⟩ => by
      cases a1
      cases h1.symm.trans a2
    obtain ⟨_, c1, c2⟩ := step_xchg hs h1 h2
    rw [h3, h4, write_word] at c2
    have hl := step_locks hn (.inl h1) h2 h3
    have hw2 := hw'.next (B := B) hmap hun hn hs trivial exec_stays hp (own := handed B.own (InWord m) none)
      (ring := (B.turn l { B.ring l with line := (B.ring l).line ++ [(k, m)] } (handed B.own (InWord m) none)
        (pendAfter tr img n B)).ring) (by
        refine turn_words ?_ fun l' hll hl' => ?_
        · rw [c2]
          exact (hw'.words l h6).enter (fun w hw => ((ho.ring l h6).node w hw).1) h7 h5 h10
        · rw [c2]
          refine (hw'.words l' hl').other (fun h => hll (W.tail_one _ _ h.symm)) fun h => ?_
          exact W.node_tail l' l ((ho.ring l' hl').node _ h).1)
    obtain ⟨t', c3⟩ := thr (locks_thread hl) trivial
    exact ⟨.enter _ h11 (quits_of hn1 (locks_thread hl) c3 c1) hl h6 h7 h8 h9 (hw2.empty c1), buffers_after hn hp, hw2⟩
  | @take l k m h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    have h10 := hw'.words_free ho hs h1 h3 h9
    have hw2 := hw'.next (B := B) hmap hun hn hs h1 h3.stays (plain h4)
      (own := handed B.own (W.keeps l) (some k))
      (ring := (B.turn l { B.ring l with held := true } (handed B.own (W.keeps l) (some k))
        (pendAfter tr img n B)).ring)
      (turn_words ⟨h10.tail, h10.front, h10.line⟩ fun l' _ hl => hw'.words_free ho hs h1 h3 hl)
    exact ⟨.take _ h6 h5 h7, buffers_after hn (plain h4), hw2⟩
  | @leave l k m rip o d t he h1 h2 h3 h4 h5 h6 h7 h8 h0 =>
    subst he
    have hp : (∃ k' rip' o' d', SEv.exec k rip = .exec k' rip' ∧ img.code rip' = some (.store o' d')) →
        ∀ y ∈ tr.touches img n, y.atomic = false := fun ⟨_, _, _, _, a1, a2⟩ => by
      cases a1
      cases h1.symm.trans a2
    obtain ⟨_, c1, c2⟩ := step_xchg hs h1 h2
    rw [h3, h4, write_word] at c2
    have hl := step_locks hn (.inl h1) h2 h3
    have q := ho.ring l h8
    have hw2 := hw'.next (B := B) hmap hun hn hs trivial exec_stays hp
      (own := handed (handed B.own (W.keeps l) none) (InWord (B.ring l).front) (some k))
      (ring := (B.turn l ⟨true, m, (B.ring l).line.tail, false, some n⟩
        (handed (handed B.own (W.keeps l) none) (InWord (B.ring l).front) (some k)) (pendAfter tr img n B)).ring) (by
        refine turn_words ?_ fun l' hll hl' => ?_
        · rw [c2]
          exact (hw'.words l h8).leave (fun w hw => (q.node w hw).1) h6 q.once
        · rw [c2]
          have hm := (q.node m (First_node h6)).1
          refine (hw'.words l' hl').other (fun h => W.node_tail l l' (h ▸ hm)) fun h => ?_
          exact hll (W.node_one _ _ _ ((ho.ring l' hl').node _ h).1 hm))
    obtain ⟨t', c3⟩ := thr (locks_thread hl) trivial
    exact ⟨.leave _ h5 (quits_of hn1 (locks_thread hl) c3 c1) hl h6 h0 (hw2.empty c1), buffers_after hn hp, hw2⟩
  | @share l k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 =>
    have hw2 := hw'.next (B := B) hmap hun hn hs h1 h3.stays (plain h4)
      (own := handed B.own (fun b => InWord (W.tail l) b ∨ InWord (B.ring l).front b ∨ W.keeps l b) none)
      (ring := (B.turn l { B.ring l with shared := true }
        (handed B.own (fun b => InWord (W.tail l) b ∨ InWord (B.ring l).front b ∨ W.keeps l b) none)
        (pendAfter tr img n B)).ring)
      (turn_words ⟨h15.tail, h15.front, h15.line⟩ fun l' _ hl => hw'.words_free ho hs h1 h3 hl)
    obtain ⟨t', c3⟩ := thr h6 h1
    exact ⟨.share _ h5 (quits_of hn1 h6 c3 h7) h8 h9 h10 h11 h12 h13 h14 (hw2.empty h7),
      buffers_after hn (plain h4), hw2⟩
  | @start k t nn r args P he h1 h2 h4 h5 h6 h7 h8 _ =>
    subst he
    have hc : Calm (.call k nn args r []) := rfl
    have hk : tr.thread n = some k := by rw [STrace.thread, hn]; rfl
    obtain ⟨_, _, _, _, _, c1, c2⟩ := calm_none hs hc h6 h7
    cases c1
    obtain ⟨th, d1, _, _, _, _, d2⟩ := step_call hs
    have hp : pendAfter tr img n B k = [] := by
      show held tr img n k (B.pend k) = []
      rw [hw'.empty ((bufOf_some d1).trans (d2 c2))]
      exact held_call hn
    have ht : bufOf s t = [] := by rw [bufOf, h6]; rfl
    have hpt : pendAfter tr img n B t = [] := by
      show held tr img n t (B.pend t) = []
      rw [hw'.empty ht]
      exact held_call hn
    obtain ⟨⟨u, d3, d4⟩, d5⟩ := step_new hs h6 h7
    have hw2 : World tr img W (n + 1)
        ⟨handed B.own P (some t), B.ring, pendAfter tr img n B, fun j => B.live j ∨ j = t, B.done⟩ s' := by
      refine ⟨hw'.held_next hmap hun hn hs hc, hw'.plain_next hn (plain h4), fun j => ?_,
        fun j i hj => (hw'.ended j i hj).next hn hs hc, fun l hl => hw'.words_call ho hs hl (no_maps h2)⟩
      constructor
      · rintro (hj | rfl)
        · obtain ⟨v, f1, f2⟩ := (hw'.runs j).mp hj
          obtain ⟨v', f3, _, f4 | ⟨_, _, _, _, f4, f5, _⟩⟩ := calm_thread hs hc f1
          · exact ⟨v', f3, f4.trans f2⟩
          · cases f4
            cases h1.symm.trans f5
        · exact ⟨u, d3, d4⟩
      · rintro ⟨v', f1, f2⟩
        cases f3 : s.threads j with
        | none =>
          obtain ⟨_, f5⟩ := step_new hs f3 (by rw [f1]; exact nofun)
          rcases Nat.lt_trichotomy j t with f6 | f6 | f6
          · exact absurd f3 (d5 j f6)
          · exact .inr f6
          · exact absurd h6 (f5 t f6)
        | some v =>
          obtain ⟨v'', g1, _, g2 | ⟨_, _, _, _, g2, g3, _⟩⟩ := calm_thread hs hc f3
          · cases g1.symm.trans f1
            exact .inl ((hw'.runs j).mpr ⟨v, f3, g2.symm.trans f2⟩)
          · cases g2
            cases h1.symm.trans g3
    obtain ⟨t', c3⟩ := thr hk hc
    refine ⟨.start P _ h5 (quits_of hn1 hk c3 (hw2.emptied hp)) ⟨s, k, nn, args, r, [], hn, ?_, ?_⟩ (fun h => ?_) h8
      (fun b h => ?_) hp hpt, buffers_after hn (plain h4), hw2⟩
    · rw [h6]
      rfl
    · rw [hn1]
      show (s'.threads t).isSome = true
      rw [d3]
      rfl
    · obtain ⟨_, f1, _⟩ := (hw'.runs t).mp h
      cases h6.symm.trans f1
    · rcases ho.owner b t h with h | ⟨i, h⟩
      · obtain ⟨_, f1, _⟩ := (hw'.runs t).mp h
        cases h6.symm.trans f1
      · obtain ⟨_, _, _, _, _, _, _, _, _, f1, _⟩ := hw'.ended t i h
        cases h6.symm.trans f1
  | @finish k nn r args he h1 h2 h3 h4 h5 h6 h7 _ =>
    subst he
    have hc : Calm (.call k nn args r []) := rfl
    have hk : tr.thread n = some k := by rw [STrace.thread, hn]; rfl
    have hp : pendAfter tr img n B k = [] := by
      show held tr img n k (B.pend k) = []
      rw [hw'.empty h6]
      exact held_call hn
    obtain ⟨th, d1, d2⟩ := (hw'.runs k).mp (hw'.acting hn hs hc hk)
    obtain ⟨a, a1, a2, a3, a4⟩ := hw'.held_next hmap hun hn hs hc
    have hb : bufOf s' k = [] := by
      have h8 := (a4 k).len
      rw [hp] at h8
      exact List.eq_nil_of_length_eq_zero h8.symm
    obtain ⟨th', d3, d4, _⟩ := calm_thread hs hc d1
    have d5 : th'.done = true := by
      obtain ⟨t, f1, _, rfl, rfl, rfl, _⟩ := step_call hs
      have f2 : (callState os hw s k t r []).threads k = _ := if_pos rfl
      cases d3.symm.trans f2
      exact h1
    have hw2 : World tr img W (n + 1) ⟨B.own, B.ring, pendAfter tr img n B, fun j => B.live j ∧ j ≠ k,
        fun j => if j = k then some n else B.done j⟩ s' := by
      refine ⟨⟨a, a1, a2, a3, a4⟩, hw'.plain_next hn (plain h4), fun j => ?_, fun j i hj => ?_,
        fun l hl => hw'.words_call ho hs hl (no_maps h3)⟩
      · constructor
        · rintro ⟨hj, hjk⟩
          obtain ⟨v, f1, f2⟩ := (hw'.runs j).mp hj
          obtain ⟨v', f3, _, f4 | ⟨_, _, _, _, f4, _⟩⟩ := calm_thread hs hc f1
          · exact ⟨v', f3, f4.trans f2⟩
          · cases f4
            exact absurd rfl hjk
        · rintro ⟨v', f1, f2⟩
          have hjk : j ≠ k := by
            rintro rfl
            cases d3.symm.trans f1
            cases d5.symm.trans f2
          refine ⟨(hw'.runs j).mpr ?_, hjk⟩
          cases f3 : s.threads j with
          | none =>
            obtain ⟨_, _, _, _, _, g1, g2⟩ := calm_none hs hc f3 (by rw [f1]; exact nofun)
            cases g1
            rw [h2] at g2
            cases g2
          | some v =>
            obtain ⟨v'', g1, _, g2 | ⟨_, _, _, _, g2, _⟩⟩ := calm_thread hs hc f3
            · cases g1.symm.trans f1
              exact ⟨v, rfl, g2.symm.trans f2⟩
            · cases g2
              exact absurd rfl hjk
      · by_cases hjk : j = k
        · subst hjk
          cases (if_pos rfl).symm.trans hj
          refine ⟨.inl ⟨s, j, nn, args, r, [], hn, ?_, ?_⟩, Nat.lt_succ_self n, ?_, th, th', th', ?_, ?_,
            (bufOf_some d3).symm.trans hb, d3, d5, d4⟩
          · rw [d1]
            exact congrArg some d2
          · rw [hn1]
            show (s'.threads j).map _ = _
            rw [d3]
            exact congrArg some d5
          · rintro ⟨c, _, f1, f2, _⟩
            exact absurd f1 (Nat.not_lt.mpr (Nat.le_of_lt_succ f2))
          · rw [STrace.threadAt, hn]
            exact d1
          · rw [STrace.threadAt, hn1]
            exact d3
        · exact (hw'.ended j i ((if_neg hjk).symm.trans hj)).next hn hs hc
    exact ⟨.finish _ h5 (quits_of hn1 hk d3 hb) h7 hp, buffers_after hn (plain h4), hw2⟩
  | @join k t c i u h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    obtain ⟨f1, f2, f3, th, th', v, f4, f5, f6, f7, f8, f9⟩ := hw'.ended t i h7
    cases h8.symm.trans f7
    refine ⟨.join _ (fun l => ⟨fun r h => ?_, fun h => ?_⟩) h5 h7 (fun h => ?_) (.sync ⟨f2, ?_⟩),
      buffers_after hn (plain h4),
      hw'.next hmap hun hn hs h1 h3.stays (plain h4) fun l => hw'.words_free ho hs h1 h3⟩
    · cases h6.symm.trans h
    · cases h6.symm.trans h
    · obtain ⟨v, g1, g2⟩ := (hw'.runs t).mp h
      cases h8.symm.trans g1
      cases f8.symm.trans g2
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨t, th, th', c, f1, f4, f5, f6, f9 ▸ h9, h6, f3⟩)))))
  | @gain k nn r a len args he h1 h2 h3 h4 h5 h6 h7 _ =>
    subst he
    have hc : Calm (.call k nn args r []) := rfl
    have hk : tr.thread n = some k := by rw [STrace.thread, hn]; rfl
    refine ⟨.gain _ _ h5 hk h6 h7, buffers_after hn (plain h4), hw'.next hmap hun hn hs hc ?_ (plain h4) fun l hl =>
      hw'.words_call ho hs hl fun a' len' h8 b hb => ?_⟩
    · intro _ _ _ _ _ h8
      cases h8
      exact ⟨h1, h2⟩
    · cases h3.symm.trans h8
      exact h7 l b hl hb
  | @lose k nn a len args he h1 h2 h3 h4 _ h5 h6 h7 _ =>
    subst he
    have hc : Calm (.call k nn args 0 []) := rfl
    refine ⟨.lose _ _ h6 (calm_crash hc hn) fun j x hx b hb h8 => ?_, buffers_after hn (plain h5),
      hw'.next hmap hun hn hs hc ?_ (plain h5) fun l hl => hw'.words_call ho hs hl (no_maps h3)⟩
    · rcases buffers_after (own := B.own) (ring := B.ring) (live := B.live) (done := B.done) hn (plain h5) j x hx with
        h9 | ⟨rfl, h9, _⟩
      · cases ((h7 b hb).symm.trans ((ho.pend j x h9).2.2.2 b h8))
        rw [pend_back hun hn h4] at hx
        cases hx
      · cases (thread_call hn).symm.trans h9
        rw [pend_back hun hn h4] at hx
        cases hx
    · intro _ _ _ _ _ h8
      cases h8
      exact ⟨h1, h2⟩
  | crash he h1 h2 h3 h4 h5 =>
    subst he
    refine ⟨.crash _ hn h1 h2 h3 h4, fun k x hx => ?_,
      ⟨n + 1, Nat.le_refl _, .inr ⟨s, hn⟩, ?_, fun k => ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [h2 k] at hx
      cases hx
    · rintro ⟨c, _, f1, f2, _⟩
      exact absurd f1 (Nat.not_lt.mpr (Nat.le_of_lt_succ f2))
    · have h6 : bufOf s' k = [] := by
        cases hs with
        | crash =>
          show (if k = 0 then some _ else none : Option Thread).elim [] _ = _
          split <;> rfl
      rw [h2 k, h6]
      exact .nil
    · intro k m hm
      rw [h2 k] at hm
      cases hm
    · intro k
      refine (h5 k).trans ?_
      cases hs with
      | crash =>
        constructor
        · rintro rfl
          exact ⟨Thread.start (os.restartRegs (s.starts + 1)) (os.restartFlags (s.starts + 1)), rfl, rfl⟩
        · rintro ⟨t, h6, _⟩
          by_contra h7
          cases (if_neg h7).symm.trans h6
    · intro k i h6
      cases (h3 k).symm.trans h6
    · intro l h6
      cases (h1 l).symm.trans h6

end Gabbro.Core.S.Ledger
