module

public import Core.Lang.M0a.Proofs.Image.Several.Script

/-
  Each instruction a text describes for one thread is a step the books allow, and the thread sees after it what the text
  says (`Went`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

/-- The step `n` of thread `k` is one the books allow, and after it the thread is again at a place of the text. -/
def Went (tr : STrace) (img : SImage) (os : Os) (W : Sites) (P : Nat → Sight → Prop) (n : Nat) (B : Book) (s : SState)
    (e : SEv) (s' : SState) (k : Nat) : Prop :=
  ∃ B', Act tr img os W n B s e s' B' ∧ ∀ t', s'.threads k = some t' → t'.done = false →
    ∃ σ, Sees tr img W (n + 1) B' s' k t' σ ∧ P k σ

variable {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {B B' : Book} {g : Ring}
  {a b i j k l m n nn r rip w v f : Nat} {args : List Nat} {s s' : SState} {t t' : Thread} {p : Nat} {e e' : SEv}
  {P : Nat → Sight → Prop} {Q : Nat → Prop} {σ : Sight} {ι : SInstr} {o : Mem} {d : GReg}

theorem Went.mono {P' : Nat → Sight → Prop} (h : Went tr img os W P n B s e s' k) (hP : ∀ τ, P k τ → P' k τ) :
    Went tr img os W P' n B s e s' k :=
  let ⟨B', h1, h2⟩ := h
  ⟨B', h1, fun t' h3 h4 => let ⟨σ, h5, h6⟩ := h2 t' h3 h4; ⟨σ, h5, hP σ h6⟩⟩

theorem step_exec (hs : SStep img.code os hw s (.exec k rip) s') : ∃ t i t', s.threads k = some t ∧ t.done = false ∧
    rip = t.rip ∧ img.code rip = some i ∧ Exec hw s.starts s.mem t i t' s'.mem ∧ s'.threads k = some t' := by
  cases hs with
  | exec h1 h2 _ h4 _ h6 => exact ⟨_, _, _, h1, h2, rfl, h4, h6, if_pos rfl⟩

theorem view_empty {mem : Bytes} (h : t.buf = []) : t.view mem = mem := by rw [Thread.view, h]; rfl

theorem exec_clean {start : Nat} {mem mem' : Bytes} {c : Prop} (h : Exec hw start mem t ι t' mem') (hl : Local ι)
    (h1 : c → t.buf = []) (h2 : cleaned ι c) : t'.buf = [] := by
  cases h with
  | store => exact h2.elim
  | mfence h3 => exact h3
  | locked l o r => exact absurd rfl (hl.1 l o r)
  | _ => exact h1 h2

/-- Bytes a thread owns lie in no word of a queue. -/
theorem own_apart (ho : Ordered tr img W n B) (hw' : W.Word l w) (hb : B.own b = some k) : ¬ InWord w b := fun h => by
  cases (ho.queue_free hw' h).symm.trans hb

theorem write_out {mem : Bytes} (h : ¬ InWord w b) : storeWord mem w v b = mem b := by
  rw [← write_word]
  exact if_neg h

theorem went_step (hs' : Sees tr img W n B s k t σ) (ht : s.threads k = some t) (hn : tr[n]? = some (s, .exec k rip))
    (hs : SStep img.code os hw s (.exec k rip) s') {i : SInstr} (h1 : img.code σ.t.rip = some i) (h2 : Local i)
    (h3 : ∀ a, reach σ.t i = some a → ∀ b, a ≤ b → b < a + 8 → σ.own b) (h4 : Quiet (img.ann σ.t.rip))
    (h5 : ∀ start t' m', Exec hw start σ.val σ.t i t' m' →
      P k ⟨norm t', σ.own, mask σ.own (t'.view m'), σ.stand, cleaned i σ.clean, σ.alone, σ.deal⟩) :
    Went tr img os W P n B s (.exec k rip) s' k := by
  obtain ⟨t₀, i₀, t₁, a1, _, rfl, a3, a4, a5⟩ := step_exec hs
  cases ht.symm.trans a1
  obtain ⟨u, own, val, st, cl, al, de⟩ := σ
  cases hs'.self
  have hown : ∀ b, own b ↔ B.own b = some k := hs'.own
  have hval : val = mask own (t.view s.mem) := hs'.val
  have hclean : cl → t.buf = [] := hs'.clean
  have hstand : ∀ l, Stands tr img n (W.turn l) (B.ring l) k (st l) := hs'.stand
  cases a3.symm.trans h1
  obtain ⟨b1, t₂, m₂, b2, b3, b4⟩ := exec_alone (P := own) a4 h2 fun a h => h3 a h
  refine ⟨_, .run trivial nofun (fun l o r h => ?_)
    (plain_local hn ht a3 h2 (fun a h b c1 c2 => (hown b).mp (h3 a h b c1 c2)) fun h => (h4 _ h).1 rfl)
    (quiet_exec hn ht h4), fun t' ht' _ => ?_⟩
  · cases a3.symm.trans h
    exact h2.1 l o r rfl
  · cases a5.symm.trans ht'
    have h6 := h5 _ _ _ (by rw [hval]; exact b2)
    rw [b3, b4, ← b1] at h6
    refine ⟨_, ?_, h6⟩
    exact ⟨rfl, hown, rfl, fun l => (hstand l).mono, exec_clean a4 h2 hclean, hs'.alone⟩

/-- The thread after a look that found its number: nothing but its place and its flags has changed. -/
theorem look_free {fr : Flags} (h : t.reg .rax = v) (hv : v < 2 ^ 64) :
    t.locked .cmpxchg d v fr = { t.next with flags := cmpFlags v v } := by
  have h1 : (t.set .rax v).reg = t.reg := funext fun q => by
    show (if q = .rax then word v else t.reg q) = t.reg q
    split
    · next h2 => subst h2; exact (Nat.mod_eq_of_lt hv).trans h.symm
    · rfl
  show ({ t with reg := (t.set .rax v).reg, rip := t.rip + 1, flags := cmpFlags (t.reg .rax) v } : Thread) = _
  rw [h1, h]
  rfl

theorem look_found {u : Nat} {fr : Flags} (h : t.reg .rax = v) :
    t.locked .cmpxchg d u fr = { (t.set .rax u).next with flags := cmpFlags v u } := by
  show ({ (t.set .rax u).next with flags := cmpFlags (t.reg .rax) u } : Thread) = _
  rw [h]

theorem went_look (hw' : World tr img W n B s) (ho : Ordered tr img W n B)
    (hs' : Sees tr img W n B s k t σ) (ht : s.threads k = some t) (hn : tr[n]? = some (s, .exec k rip))
    (hs : SStep img.code os hw s (.exec k rip) s') (h1 : img.code σ.t.rip = some (.locked .cmpxchg o d))
    (h2 : σ.t.addr o = 8 * W.turn l) (h3 : σ.t.reg .rax = v) (h4 : σ.t.reg d = v) (h0 : v < 2 ^ 64)
    (h5 : σ.stand l = .waits v) (h6 : img.ann σ.t.rip = none)
    (h7 : P k ⟨{ σ.t.next with flags := cmpFlags v v }, σ.own, σ.val, Function.update σ.stand l .turn, True, σ.alone,
      σ.deal⟩)
    (h8 : ∀ u, u ≠ v → u < 2 ^ 64 →
      P k ⟨{ (σ.t.set .rax u).next with flags := cmpFlags v u }, σ.own, σ.val, σ.stand, True, σ.alone, σ.deal⟩) :
    Went tr img os W P n B s (.exec k rip) s' k := by
  obtain ⟨t₀, i₀, t₁, a1, _, rfl, a3, a4, a5⟩ := step_exec hs
  cases ht.symm.trans a1
  obtain ⟨u, own, val, st, cl, al, de⟩ := σ
  cases hs'.self
  have hown : ∀ b, own b ↔ B.own b = some k := hs'.own
  have hval : val = mask own (t.view s.mem) := hs'.val
  have hstand : ∀ l, Stands tr img n (W.turn l) (B.ring l) k (st l) := hs'.stand
  cases a3.symm.trans h1
  obtain ⟨hheld, l₁, l₂, c1, c2⟩ : Stands tr img n (W.turn l) (B.ring l) k (.waits v) :=
    (show st l = _ from h5) ▸ hstand l
  have hrax : t.reg .rax = v := h3
  have hd : t.reg d = v := h4
  obtain ⟨d1, _, _⟩ := step_look hs a3 ht h2 (hrax.trans hd.symm) (hd ▸ h0)
  have hview : ∀ {t' : Thread}, t'.buf = [] → val = mask own (t'.view s'.mem) := by
    intro t' h
    rw [view_empty h, hval, view_empty d1]
    refine mask_congr fun b hb' => ?_
    generalize s'.mem = mm at a4
    cases a4 with
    | locked =>
      show _ = write64 s.mem (t.addr o) _ b
      rw [show t.addr o = 8 * W.turn l from h2]
      exact (if_neg (own_apart ho (.inr rfl) ((hown b).mp hb'))).symm
  refine ⟨_, .look rfl a3 ht h2 h3 h4 h0 (bare_exec hn ht h6) ⟨c1 ▸ List.mem_append_right _ List.mem_cons_self,
    fun h => hheld h.1 h.2⟩, fun t' ht' _ => ?_⟩
  cases a5.symm.trans ht'
  have hread : read64 s.mem (t.addr o) = wordOf s.mem (W.turn l) := by rw [show t.addr o = _ from h2]; rfl
  generalize s'.mem = mm at a4
  cases a4 with | locked =>
  by_cases e2 : wordOf s.mem (W.turn l) = v
  · have f1 := (hw'.words l).first (ho.ring l).short c1 (e2.trans c2)
    have f2 : (B.ring l).held = false := by
      cases h9 : (B.ring l).held with
      | false => rfl
      | true => exact absurd f1 (hheld h9)
    refine ⟨_, ?_, h7⟩
    refine ⟨?_, hown, by exact hview (Thread.locked_buf.trans d1), fun l' => ?_, fun _ => Thread.locked_buf.trans d1,
      hs'.alone⟩
    · rw [hread, e2, look_free hrax h0]
      rfl
    · show Stands tr img (n + 1) (W.turn l') (B.ring l') k (Function.update st l _ l')
      by_cases hll : l' = l
      · subst hll
        rw [Function.update_self]
        exact ⟨f1, f2, n, Nat.lt_succ_self n, step_locks hn a3 ht h2, fun e he => ((ho.ring l').left e he).1⟩
      · rw [Function.update_of_ne hll]
        exact (hstand l').mono
  · refine ⟨_, ?_, h8 _ e2 (wordOf_lt _ _)⟩
    refine ⟨?_, hown, by exact hview (Thread.locked_buf.trans d1), fun l' => (hstand l').mono,
      fun _ => Thread.locked_buf.trans d1, hs'.alone⟩
    rw [hread, look_found hrax]
    rfl

/-- Threads have numbers below the last word: a call that starts one answers with its number. -/
def Few (s : SState) : Prop := ∀ j, 2 ^ 64 - 1 ≤ j → s.threads j = none

/-- A queue in which thread `k` does not stand is shorter than the words count. -/
theorem Few.short (h : Few s) (hw' : World tr img W n B s) (ho : Ordered tr img W n B) (ht : s.threads k = some t)
    (hk : k ∉ (B.ring l).line) : (B.ring l).line.length + 1 < 2 ^ 64 := by
  have lt : ∀ {j u}, s.threads j = some u → j < 2 ^ 64 - 1 := fun h1 => Nat.lt_of_not_le fun h2 => by
    cases (h _ h2).symm.trans h1
  have h1 : (k :: (B.ring l).line).Nodup := List.nodup_cons.mpr ⟨hk, (ho.ring l).one⟩
  have h2 : k :: (B.ring l).line ⊆ List.range (2 ^ 64 - 1) := fun j hj => by
    refine List.mem_range.mpr ?_
    rcases List.mem_cons.mp hj with rfl | hj
    · exact lt ht
    · obtain ⟨_, h3, _⟩ := (hw'.runs j).mp ((ho.ring l).live j hj)
      exact lt h3
  have h3 := (h1.subperm h2).length_le
  rw [List.length_range] at h3
  exact Nat.lt_of_le_of_lt h3 (Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos)

theorem went_enter (hw' : World tr img W n B s) (ho : Ordered tr img W n B) (hf : Few s)
    (hs' : Sees tr img W n B s k t σ) (ht : s.threads k = some t) (hn : tr[n]? = some (s, .exec k rip))
    (hs : SStep img.code os hw s (.exec k rip) s') (h1 : img.code σ.t.rip = some (.locked .xadd o d))
    (h2 : σ.t.addr o = 8 * W.next l) (h3 : σ.t.reg d = 1) (h5 : σ.stand l = .out) (h9 : img.ann σ.t.rip = none)
    (h10 : ∀ v fl, v < 2 ^ 64 → P k ⟨{ (σ.t.set d v).next with flags := fl }, σ.own, σ.val,
      Function.update σ.stand l (.waits v), True, σ.alone, σ.deal⟩) :
    Went tr img os W P n B s (.exec k rip) s' k := by
  obtain ⟨t₀, i₀, t₁, a1, _, rfl, a3, a4, a5⟩ := step_exec hs
  cases ht.symm.trans a1
  obtain ⟨u, own, val, st, cl, al, de⟩ := σ
  cases hs'.self
  have hown : ∀ b, own b ↔ B.own b = some k := hs'.own
  have hval : val = mask own (t.view s.mem) := hs'.val
  have hstand : ∀ l, Stands tr img n (W.turn l) (B.ring l) k (st l) := hs'.stand
  cases a3.symm.trans h1
  have hout : Stands tr img n (W.turn l) (B.ring l) k .out := (show st l = _ from h5) ▸ hstand l
  obtain ⟨d1, _, d2⟩ := step_xadd hs a3 ht
  rw [show t.addr o = _ from h2, show t.reg d = _ from h3, write_word] at d2
  refine ⟨_, .enter rfl a3 ht h2 h3 hout (hf.short hw' ho ht hout) (bare_exec hn ht h9), fun t' ht' _ => ?_⟩
  cases a5.symm.trans ht'
  have hread : read64 s.mem (t.addr o) = ((B.ring l).front + (B.ring l).line.length) % 2 ^ 64 := by
    rw [show t.addr o = _ from h2]
    exact (hw'.words l).next
  generalize hm : s'.mem = mm at a4
  cases a4 with
  | locked _ _ _ fr =>
    refine ⟨_, ?_, h10 (read64 s.mem (t.addr o)) (t.locked .xadd d (read64 s.mem (t.addr o)) fr).flags
      (read64_lt _ _)⟩
    refine ⟨rfl, hown, ?_, stands_update hstand ?_, fun _ => Thread.locked_buf.trans d1, hs'.alone⟩
    · show val = _
      rw [view_empty (t := t.locked .xadd d _ _) (Thread.locked_buf.trans d1), d2, hval, view_empty d1]
      exact mask_congr fun b hb => (write_out (own_apart ho (.inl rfl) ((hown b).mp hb))).symm
    · refine ⟨fun hh => ?_, (B.ring l).line, [], rfl, hread⟩
      rintro ⟨r', c1⟩
      change (B.ring l).line ++ _ = _ at c1
      cases c2 : (B.ring l).line with
      | nil => exact (ho.ring l).used hh c2
      | cons c r =>
        rw [c2] at c1
        cases c1
        exact hout (c2 ▸ List.mem_cons_self)

theorem went_leave (ho : Ordered tr img W n B)
    (hs' : Sees tr img W n B s k t σ) (ht : s.threads k = some t) (hn : tr[n]? = some (s, .exec k rip))
    (hs : SStep img.code os hw s (.exec k rip) s') (h1 : img.code σ.t.rip = some (.locked .xadd o d))
    (h2 : σ.t.addr o = 8 * W.turn l) (h3 : σ.t.reg d = 1) (h4 : img.ann σ.t.rip = some (.release l))
    (h5 : σ.stand l = .holds) (h0 : ∀ b, W.keeps l b → σ.own b)
    (h6 : ∀ v fl, v < 2 ^ 64 → P k ⟨{ (σ.t.set d v).next with flags := fl }, fun b => ¬ W.keeps l b ∧ σ.own b,
      mask (fun b => ¬ W.keeps l b ∧ σ.own b) σ.val, Function.update σ.stand l .out, True, σ.alone, σ.deal⟩) :
    Went tr img os W P n B s (.exec k rip) s' k := by
  obtain ⟨t₀, i₀, t₁, a1, _, rfl, a3, a4, a5⟩ := step_exec hs
  cases ht.symm.trans a1
  obtain ⟨u, own, val, st, cl, al, de⟩ := σ
  cases hs'.self
  have hown : ∀ b, own b ↔ B.own b = some k := hs'.own
  have hval : val = mask own (t.view s.mem) := hs'.val
  have hstand : ∀ l, Stands tr img n (W.turn l) (B.ring l) k (st l) := hs'.stand
  cases a3.symm.trans h1
  obtain ⟨hf, hh⟩ : Stands tr img n (W.turn l) (B.ring l) k .holds := (show st l = _ from h5) ▸ hstand l
  obtain ⟨d1, _, d2⟩ := step_xadd hs a3 ht
  rw [show t.addr o = _ from h2, show t.reg d = _ from h3, write_word] at d2
  have hop : tr.op img n = some (.release l) := by
    rw [op_exec hn ht, show img.ann t.rip = _ from h4]
    rfl
  refine ⟨_, .leave rfl a3 ht h2 h3 hop hf hh fun b hb => (hown b).mp (h0 b hb), fun t' ht' _ => ?_⟩
  cases a5.symm.trans ht'
  generalize hm : s'.mem = mm at a4
  cases a4 with
  | locked _ _ _ fr =>
    refine ⟨_, ?_, h6 (read64 s.mem (t.addr o)) (t.locked .xadd d (read64 s.mem (t.addr o)) fr).flags
      (read64_lt _ _)⟩
    refine ⟨rfl, fun b => (and_congr_right fun _ => hown b).trans handed_none.symm, ?_, stands_update hstand ?_,
      fun _ => Thread.locked_buf.trans d1, hs'.alone⟩
    · show mask _ val = _
      rw [view_empty (t := t.locked .xadd d _ _) (Thread.locked_buf.trans d1), d2, hval, view_empty d1,
        mask_mask fun _ h => h.2]
      exact mask_congr fun b hb => (write_out (own_apart ho (.inr rfl) ((hown b).mp hb.2))).symm
    · obtain ⟨r', c1⟩ := hf
      have c2 := (ho.ring l).one
      show k ∉ (B.ring l).line.tail
      rw [c1] at c2 ⊢
      exact (List.nodup_cons.mp c2).1

theorem went_take (ho : Ordered tr img W n B)
    (hs' : Sees tr img W n B s k t σ) (ht : s.threads k = some t) (hn : tr[n]? = some (s, .exec k rip))
    (hs : SStep img.code os hw s (.exec k rip) s') {i : SInstr} (h1 : img.code σ.t.rip = some i) (h2 : Local i)
    (h3 : reach σ.t i = none) (h4 : img.ann σ.t.rip = some (.acquire l (W.rank l))) (h5 : σ.stand l = .turn)
    (h6 : ∀ l', σ.stand l' = .holds → W.rank l' < W.rank l)
    (h7 : ∀ start t' m' val, Exec hw start σ.val σ.t i t' m' → (∀ b, σ.own b → val b = σ.val b) →
      P k ⟨norm t', fun b => W.keeps l b ∨ σ.own b, mask (fun b => W.keeps l b ∨ σ.own b) val,
        Function.update σ.stand l (.holds), cleaned i σ.clean, σ.alone, σ.deal⟩) :
    Went tr img os W P n B s (.exec k rip) s' k := by
  obtain ⟨t₀, i₀, t₁, a1, _, rfl, a3, a4, a5⟩ := step_exec hs
  cases ht.symm.trans a1
  obtain ⟨u, own, val, st, cl, al, de⟩ := σ
  cases hs'.self
  have hown : ∀ b, own b ↔ B.own b = some k := hs'.own
  have hval : val = mask own (t.view s.mem) := hs'.val
  have hclean : cl → t.buf = [] := hs'.clean
  have hstand : ∀ l, Stands tr img n (W.turn l) (B.ring l) k (st l) := hs'.stand
  cases a3.symm.trans h1
  obtain ⟨hf, hh, hseen⟩ : Stands tr img n (W.turn l) (B.ring l) k .turn := (show st l = _ from h5) ▸ hstand l
  have hop : tr.op img n = some (.acquire l (W.rank l)) := by
    rw [op_exec hn ht, show img.ann t.rip = _ from h4]
    rfl
  have hthr : tr.thread n = some k := by rw [STrace.thread, hn]; rfl
  have hr : ∀ a, reach (norm t) i = some a → False := fun a h => by cases h3.symm.trans h
  obtain ⟨b1, t₂, m₂, b2, b3, b4⟩ := exec_alone (P := own) a4 h2 fun a h => (hr a h).elim
  refine ⟨_, .take trivial nofun (fun l o r h => ?_)
    (plain_local hn ht a3 h2 (fun a h => (hr a h).elim) fun h => by cases h4.symm.trans h) hthr hop hf hh hseen
    fun l' c1 c2 => ?_, fun t' ht' _ => ?_⟩
  · cases a3.symm.trans h
    exact h2.1 l o r rfl
  · have c3 := hstand l'
    cases c4 : st l' with
    | holds => exact h6 l' c4
    | out =>
      rw [c4] at c3
      exact absurd c1.mem c3
    | waits v' =>
      rw [c4] at c3
      exact absurd c1 (c3.1 c2)
    | turn =>
      rw [c4] at c3
      cases c3.2.1.symm.trans c2
  · cases a5.symm.trans ht'
    have hbuf : ∀ b, t₁.view s'.mem b = t.view s.mem b := by
      intro b
      rcases exec_buf a4 with ⟨o, r, rfl, _⟩ | ⟨_, c1⟩
      · cases h3
      · rw [Thread.view, Thread.view, c1, b1]
    have h8 := h7 _ _ _ (t₁.view s'.mem) (by rw [hval]; exact b2) fun b hb => by
      show _ = val b
      rw [hbuf b, hval, mask_in (P := own) hb]
    rw [b3] at h8
    refine ⟨_, ?_, h8⟩
    refine ⟨rfl, fun b => ?_, rfl, stands_update hstand ⟨hf, rfl⟩, exec_clean a4 h2 hclean, hs'.alone⟩
    exact (or_congr_right (hown b)).trans handed_some.symm

end Gabbro.Core.S.Ledger
