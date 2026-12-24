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
    ∃ σ, Sees tr img (n + 1) B' s' k t' σ ∧ P k σ

variable {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {B B' : Book} {g : Ring}
  {a b i j k l m n nn r rip w v f : Nat} {args : List Nat} {s s' : SState} {t t' : Thread} {p : Nat} {e e' : SEv}
  {x : Nat → Option Nat} {P : Nat → Sight → Prop} {Q : Nat → Prop} {σ : Sight} {ι : SInstr} {o : Mem} {d : GReg}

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
theorem own_apart (ho : Ordered tr img W n B x) (hl : (B.ring l).shared = true)
    (hw' : w = W.tail l ∨ w ∈ (B.ring l).nodes) (hb : B.own b = some k) : ¬ InWord w b := fun h => by
  cases (ho.queue_free hl hw' h).symm.trans hb

theorem write_out {mem : Bytes} (h : ¬ InWord w b) : storeWord mem w v b = mem b := by
  rw [← write_word]
  exact if_neg h

theorem went_step (hs' : Sees tr img n B s k t σ) (ht : s.threads k = some t) (hn : tr[n]? = some (s, .exec k rip))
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
  have hstand : ∀ l, Stands tr img n (B.ring l) k (st l) := hs'.stand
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

/-- The thread after a look that found zero: nothing but its place and its flags has changed. -/
theorem look_free {fr : Flags} (h : t.reg .rax = 0) :
    t.locked .cmpxchg d 0 fr = { t.next with flags := cmpFlags 0 0 } := by
  have h1 : (t.set .rax 0).reg = t.reg := funext fun q => by
    show (if q = .rax then word 0 else t.reg q) = t.reg q
    split
    · next h2 => subst h2; exact (Nat.zero_mod _).trans h.symm
    · rfl
  show ({ t with reg := (t.set .rax 0).reg, rip := t.rip + 1, flags := cmpFlags (t.reg .rax) 0 } : Thread) = _
  rw [h1, h]
  rfl

theorem look_found {fr : Flags} (h : t.reg .rax = 0) :
    t.locked .cmpxchg d v fr = { (t.set .rax v).next with flags := cmpFlags 0 v } := by
  show ({ (t.set .rax v).next with flags := cmpFlags (t.reg .rax) v } : Thread) = _
  rw [h]

/-- A thread behind a node that holds zero stands behind the front. -/
theorem look_front (hw' : World tr img W n B s) (ho : Ordered tr img W n B x)
    (h : Stands tr img n (B.ring l) k (.waits m p)) (h1 : wordOf s.mem p = 0) :
    p = (B.ring l).front ∧ (B.ring l).First k m ∧ (B.ring l).held = false := by
  obtain ⟨h2, h3, l₁, l₂, h4, h5⟩ := h
  have q := ho.ring l h2
  have hb : (B.ring l).Behind k p := ⟨l₁, m, l₂, h4, h5⟩
  have hp : p = (B.ring l).front := by
    rcases List.mem_cons.mp hb.node with h6 | h6
    · exact h6
    · obtain ⟨e, h7, rfl⟩ := List.mem_map.mp h6
      exact absurd h1 ((hw'.words l h2).line e h7)
  subst hp
  have hl : l₁ = [] := by
    rcases List.eq_nil_or_concat l₁ with h6 | ⟨r, c, rfl⟩
    · exact h6
    · have h7 := q.once
      rw [List.concat_eq_append, List.map_append, ← List.cons_append, List.map_singleton, List.getLast?_append,
        List.getLast?_singleton, Option.some_or] at h5
      rw [Ring.nodes, h4, List.concat_eq_append, List.map_append, List.map_append] at h7
      refine absurd ?_ (List.nodup_cons.mp h7).1
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr (Option.some.inj h5).symm))
  subst hl
  refine ⟨rfl, ⟨l₂, h4⟩, ?_⟩
  cases h6 : (B.ring l).held with
  | false => rfl
  | true => exact absurd ⟨m, l₂, h4⟩ (h3 h6)

theorem went_look (hw' : World tr img W n B s) (ho : Ordered tr img W n B fun _ => none)
    (hs' : Sees tr img n B s k t σ) (ht : s.threads k = some t) (hn : tr[n]? = some (s, .exec k rip))
    (hs : SStep img.code os hw s (.exec k rip) s') (h1 : img.code σ.t.rip = some (.locked .cmpxchg o d))
    (h2 : σ.t.addr o = 8 * p) (h3 : σ.t.reg .rax = 0) (h4 : σ.t.reg d = 0) (h5 : σ.stand l = .waits m p)
    (h6 : Quiet (img.ann σ.t.rip))
    (h7 : P k ⟨{ σ.t.next with flags := cmpFlags 0 0 }, σ.own, σ.val, Function.update σ.stand l (.turn m p), True,
      σ.alone, σ.deal⟩)
    (h8 : ∀ v, v ≠ 0 → v < 2 ^ 64 →
      P k ⟨{ (σ.t.set .rax v).next with flags := cmpFlags 0 v }, σ.own, σ.val, σ.stand, True, σ.alone, σ.deal⟩) :
    Went tr img os W P n B s (.exec k rip) s' k := by
  obtain ⟨t₀, i₀, t₁, a1, _, rfl, a3, a4, a5⟩ := step_exec hs
  cases ht.symm.trans a1
  obtain ⟨u, own, val, st, cl, al, de⟩ := σ
  cases hs'.self
  have hown : ∀ b, own b ↔ B.own b = some k := hs'.own
  have hval : val = mask own (t.view s.mem) := hs'.val
  have hclean : cl → t.buf = [] := hs'.clean
  have hstand : ∀ l, Stands tr img n (B.ring l) k (st l) := hs'.stand
  cases a3.symm.trans h1
  have hst : Stands tr img n (B.ring l) k (.waits m p) := (show st l = _ from h5) ▸ hstand l
  obtain ⟨hsh, hheld, l₁, l₂, c1, c2⟩ := hst
  have hb : (B.ring l).Behind k p := ⟨l₁, m, l₂, c1, c2⟩
  obtain ⟨d1, _, d2⟩ := step_look hs a3 ht h2 h3 h4
  have hview : ∀ {t' : Thread}, t'.buf = [] → val = mask own (t'.view s'.mem) := by
    intro t' h
    rw [view_empty h, hval, view_empty d1]
    refine mask_congr fun b hb' => ?_
    generalize s'.mem = mm at a4
    cases a4 with
    | locked =>
      show _ = write64 s.mem (t.addr o) _ b
      rw [show t.addr o = 8 * p from h2]
      exact (if_neg (own_apart ho hsh (.inr hb.node) ((hown b).mp hb'))).symm
  refine ⟨_, .look rfl a3 ht h2 h3 h4 hsh hb (quiet_exec hn ht h6), fun t' ht' _ => ?_⟩
  cases a5.symm.trans ht'
  have hrax : t.reg .rax = 0 := h3
  have hread : read64 s.mem (t.addr o) = wordOf s.mem p := by rw [show t.addr o = 8 * p from h2]; rfl
  generalize s'.mem = mm at a4
  cases a4 with | locked =>
  by_cases e2 : wordOf s.mem p = 0
  · obtain ⟨rfl, f1, f2⟩ := look_front hw' ho (l := l) ⟨hsh, hheld, l₁, l₂, c1, c2⟩ e2
    refine ⟨_, ?_, h7⟩
    refine ⟨?_, hown, by exact hview (Thread.locked_buf.trans d1), fun l' => ?_, fun _ => Thread.locked_buf.trans d1,
      hs'.alone⟩
    · rw [hread, e2, look_free hrax]
      rfl
    · show Stands tr img (n + 1) (B.ring l') k (Function.update st l _ l')
      by_cases hll : l' = l
      · subst hll
        rw [Function.update_self]
        refine ⟨hsh, f1, f2, rfl, n, Nat.lt_succ_self n, step_locks hn a3 ht h2, fun e he => ?_⟩
        exact ((ho.ring l' hsh).left e he).1
      · rw [Function.update_of_ne hll]
        exact (hstand l').mono
  · refine ⟨_, ?_, h8 _ e2 (wordOf_lt _ _)⟩
    refine ⟨?_, hown, by exact hview (Thread.locked_buf.trans d1), fun l' => (hstand l').mono,
      fun _ => Thread.locked_buf.trans d1, hs'.alone⟩
    rw [hread, look_found hrax]
    rfl

theorem went_enter (hw' : World tr img W n B s) (ho : Ordered tr img W n B fun _ => none)
    (hs' : Sees tr img n B s k t σ) (ht : s.threads k = some t) (hn : tr[n]? = some (s, .exec k rip))
    (hs : SStep img.code os hw s (.exec k rip) s') (h1 : img.code σ.t.rip = some (.locked .xchg o d))
    (h2 : σ.t.addr o = 8 * W.tail l) (h3 : σ.t.reg d = 8 * m) (h4 : 8 * m < 2 ^ 64) (h5 : σ.stand l = .out)
    (h6 : W.node l m) (h7 : ∀ b, InWord m b → σ.own b) (h8 : wordOf σ.val m ≠ 0) (h9 : Quiet (img.ann σ.t.rip))
    (h10 : ∀ p, W.node l p → 8 * p < 2 ^ 64 →
      P k ⟨(σ.t.set d (8 * p)).next, fun b => ¬ InWord m b ∧ σ.own b, mask (fun b => ¬ InWord m b ∧ σ.own b) σ.val,
        Function.update σ.stand l (.waits m p), True, σ.alone, σ.deal⟩) :
    Went tr img os W P n B s (.exec k rip) s' k := by
  obtain ⟨t₀, i₀, t₁, a1, _, rfl, a3, a4, a5⟩ := step_exec hs
  cases ht.symm.trans a1
  obtain ⟨u, own, val, st, cl, al, de⟩ := σ
  cases hs'.self
  have hown : ∀ b, own b ↔ B.own b = some k := hs'.own
  have hval : val = mask own (t.view s.mem) := hs'.val
  have hclean : cl → t.buf = [] := hs'.clean
  have hstand : ∀ l, Stands tr img n (B.ring l) k (st l) := hs'.stand
  cases a3.symm.trans h1
  obtain ⟨hsh, hout⟩ : Stands tr img n (B.ring l) k .out := (show st l = _ from h5) ▸ hstand l
  obtain ⟨d1, _, d2⟩ := step_xchg hs a3 ht
  rw [show t.addr o = _ from h2, show t.reg d = _ from h3, write_word] at d2
  have q := ho.ring l hsh
  have hword : wordOf s.mem m ≠ 0 := by
    rw [hval, view_empty d1] at h8
    rwa [show wordOf (mask own s.mem) m = wordOf s.mem m from
      read64_congr fun b c1 c2 => mask_in (h7 b ⟨c1, c2⟩)] at h8
  refine ⟨_, .enter rfl a3 ht h2 h3 h4 hsh h6 (fun b hb => (hown b).mp (h7 b hb)) hout hword (quiet_exec hn ht h9),
    fun t' ht' _ => ?_⟩
  cases a5.symm.trans ht'
  obtain ⟨p, hp⟩ : ∃ p, (B.ring l).nodes.getLast? = some p := ⟨_, List.getLast?_cons⟩
  have hread : read64 s.mem (t.addr o) = 8 * p := by
    rw [show t.addr o = _ from h2]
    exact (hw'.words l hsh).tail p hp
  have hpn := (q.node p (List.mem_of_getLast? hp)).1
  have hlt : 8 * p < 2 ^ 64 := hread ▸ read64_lt _ _
  generalize hm : s'.mem = mm at a4
  cases a4 with
  | locked =>
    refine ⟨_, ?_, h10 p hpn hlt⟩
    refine ⟨?_, fun b => ?_, ?_, stands_update hstand ?_, fun _ => Thread.locked_buf.trans d1, hs'.alone⟩
    · rw [hread]
      rfl
    · exact (and_congr_right fun _ => hown b).trans handed_none.symm
    · show mask _ val = _
      rw [view_empty (t := t.locked .xchg d _ _) (Thread.locked_buf.trans d1), d2, hval, view_empty d1,
        mask_mask fun _ h => h.2]
      exact mask_congr fun b hb => (write_out (own_apart ho hsh (.inl rfl) ((hown b).mp hb.2))).symm
    · refine ⟨hsh, fun hh => ?_, (B.ring l).line, [], rfl, hp⟩
      rintro ⟨m', r', c1⟩
      change (B.ring l).line ++ _ = _ at c1
      cases c2 : (B.ring l).line with
      | nil => exact q.used hh c2
      | cons c r =>
        rw [c2] at c1
        cases c1
        exact hout (k, m') (c2 ▸ List.mem_cons_self) rfl

theorem went_leave (ho : Ordered tr img W n B fun _ => none)
    (hs' : Sees tr img n B s k t σ) (ht : s.threads k = some t) (hn : tr[n]? = some (s, .exec k rip))
    (hs : SStep img.code os hw s (.exec k rip) s') (h1 : img.code σ.t.rip = some (.locked .xchg o d))
    (h2 : σ.t.addr o = 8 * m) (h3 : σ.t.reg d = 0) (h4 : img.ann σ.t.rip = some (.release l))
    (h5 : σ.stand l = .holds m p) (h0 : ∀ b, W.keeps l b → σ.own b)
    (h6 : ∀ v val, v < 2 ^ 64 → (∀ b, InWord p b → ¬ σ.own b) → (∀ b, σ.own b → ¬ W.keeps l b → val b = σ.val b) →
      P k ⟨(σ.t.set d v).next, fun b => InWord p b ∨ ¬ W.keeps l b ∧ σ.own b,
        mask (fun b => InWord p b ∨ ¬ W.keeps l b ∧ σ.own b) val, Function.update σ.stand l .out, True, σ.alone,
        σ.deal⟩) :
    Went tr img os W P n B s (.exec k rip) s' k := by
  obtain ⟨t₀, i₀, t₁, a1, _, rfl, a3, a4, a5⟩ := step_exec hs
  cases ht.symm.trans a1
  obtain ⟨u, own, val, st, cl, al, de⟩ := σ
  cases hs'.self
  have hown : ∀ b, own b ↔ B.own b = some k := hs'.own
  have hval : val = mask own (t.view s.mem) := hs'.val
  have hclean : cl → t.buf = [] := hs'.clean
  have hstand : ∀ l, Stands tr img n (B.ring l) k (st l) := hs'.stand
  cases a3.symm.trans h1
  obtain ⟨hsh, hf, hh, hp⟩ : Stands tr img n (B.ring l) k (.holds m p) := (show st l = _ from h5) ▸ hstand l
  obtain ⟨d1, _, d2⟩ := step_xchg hs a3 ht
  rw [show t.addr o = _ from h2, show t.reg d = _ from h3, write_word] at d2
  have hop : tr.op img n = some (.release l) := by
    rw [op_exec hn ht, show img.ann t.rip = _ from h4]
    rfl
  refine ⟨_, .leave rfl a3 ht h2 h3 hop hf hh hsh fun b hb => (hown b).mp (h0 b hb), fun t' ht' _ => ?_⟩
  cases a5.symm.trans ht'
  generalize hm : s'.mem = mm at a4
  cases a4 with
  | locked =>
    refine ⟨_, ?_, h6 (read64 s.mem (t.addr o)) s'.mem (read64_lt _ _) (fun b c1 c2 => ?_) fun b c1 c2 => ?_⟩
    refine ⟨rfl, fun b => ?_, ?_, stands_update hstand ⟨rfl, fun e he => ?_⟩, fun _ => Thread.locked_buf.trans d1,
      hs'.alone⟩
    · subst hp
      exact (or_congr_right (and_congr_right fun _ => hown b)).trans
        ((or_congr_right handed_none.symm).trans handed_some.symm)
    · show mask _ _ = mask _ (Thread.view _ _)
      rw [view_empty (t := t.locked .xchg d _ _) (Thread.locked_buf.trans d1)]
    · obtain ⟨r', c1⟩ := hf
      have c2 := (ho.ring l hsh).one
      rw [c1] at c2 he
      exact fun c3 => (List.nodup_cons.mp c2).1 (c3 ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
    · have c3 := ((ho.ring l hsh).node p (by rw [← hp]; exact .head _)).2 b c1
      cases c3.symm.trans ((hown b).mp c2)
    · show _ = val b
      rw [d2, write_out (own_apart ho hsh (.inr (First_node hf)) ((hown b).mp c1)), hval,
        mask_in (P := own) c1, view_empty d1]

theorem went_take (ho : Ordered tr img W n B fun _ => none)
    (hs' : Sees tr img n B s k t σ) (ht : s.threads k = some t) (hn : tr[n]? = some (s, .exec k rip))
    (hs : SStep img.code os hw s (.exec k rip) s') {i : SInstr} (h1 : img.code σ.t.rip = some i) (h2 : Local i)
    (h3 : reach σ.t i = none) (h4 : img.ann σ.t.rip = some (.acquire l (W.rank l))) (h5 : σ.stand l = .turn m p)
    (h6 : ∀ l' m' p', σ.stand l' = .holds m' p' → W.rank l' < W.rank l)
    (h7 : ∀ start t' m' val, Exec hw start σ.val σ.t i t' m' → (∀ b, σ.own b → val b = σ.val b) →
      P k ⟨norm t', fun b => W.keeps l b ∨ σ.own b, mask (fun b => W.keeps l b ∨ σ.own b) val,
        Function.update σ.stand l (.holds m p), cleaned i σ.clean, σ.alone, σ.deal⟩) :
    Went tr img os W P n B s (.exec k rip) s' k := by
  obtain ⟨t₀, i₀, t₁, a1, _, rfl, a3, a4, a5⟩ := step_exec hs
  cases ht.symm.trans a1
  obtain ⟨u, own, val, st, cl, al, de⟩ := σ
  cases hs'.self
  have hown : ∀ b, own b ↔ B.own b = some k := hs'.own
  have hval : val = mask own (t.view s.mem) := hs'.val
  have hclean : cl → t.buf = [] := hs'.clean
  have hstand : ∀ l, Stands tr img n (B.ring l) k (st l) := hs'.stand
  cases a3.symm.trans h1
  obtain ⟨hsh, hf, hh, hp, hseen⟩ : Stands tr img n (B.ring l) k (.turn m p) := (show st l = _ from h5) ▸ hstand l
  have hop : tr.op img n = some (.acquire l (W.rank l)) := by
    rw [op_exec hn ht, show img.ann t.rip = _ from h4]
    rfl
  have hthr : tr.thread n = some k := by rw [STrace.thread, hn]; rfl
  have hr : ∀ a, reach (norm t) i = some a → False := fun a h => by cases h3.symm.trans h
  obtain ⟨b1, t₂, m₂, b2, b3, b4⟩ := exec_alone (P := own) a4 h2 fun a h => (hr a h).elim
  refine ⟨_, .take trivial nofun (fun l o r h => ?_)
    (plain_local hn ht a3 h2 (fun a h => (hr a h).elim) fun h => by cases h4.symm.trans h) hthr hop hf hh hsh hseen
    fun l' m' c1 c2 => ?_, fun t' ht' _ => ?_⟩
  · cases a3.symm.trans h
    exact h2.1 l o r rfl
  · have c3 := hstand l'
    cases c4 : st l' with
    | holds m'' p' => exact h6 l' m'' p' c4
    | fresh f' =>
      rw [c4] at c3
      cases c3.2.2.1.symm.trans c2
    | out =>
      rw [c4] at c3
      exact absurd rfl (c3.2 _ c1.mem)
    | waits m'' p' =>
      rw [c4] at c3
      exact absurd ⟨m', c1⟩ (c3.2.1 c2)
    | turn m'' p' =>
      rw [c4] at c3
      cases c3.2.2.1.symm.trans c2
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
    refine ⟨rfl, fun b => ?_, rfl, stands_update hstand ⟨hsh, hf, rfl, hp⟩, exec_clean a4 h2 hclean, hs'.alone⟩
    exact (or_congr_right (hown b)).trans handed_some.symm

theorem went_share {Q : Nat → Prop} {f : Nat → Nat} (hs' : Sees tr img n B s k t σ) (ht : s.threads k = some t)
    (hn : tr[n]? = some (s, .exec k rip)) (hs : SStep img.code os hw s (.exec k rip) s')
    (h1 : img.code σ.t.rip = some .mfence) (h2 : Quiet (img.ann σ.t.rip)) (h3 : σ.alone)
    (h4 : ∀ l, Q l → σ.stand l = .fresh (f l) ∧ W.node l (f l) ∧ wordOf σ.val (W.tail l) = 8 * f l ∧
      wordOf σ.val (f l) = 0) (h6 : ∀ b, OfLocks W Q f b → σ.own b)
    (h9 : P k ⟨σ.t.next, fun b => ¬ OfLocks W Q f b ∧ σ.own b, mask (fun b => ¬ OfLocks W Q f b ∧ σ.own b) σ.val,
        opened Q σ.stand, True, σ.alone, σ.deal⟩) :
    Went tr img os W P n B s (.exec k rip) s' k := by
  obtain ⟨t₀, i₀, t₁, a1, _, rfl, a3, a4, a5⟩ := step_exec hs
  cases ht.symm.trans a1
  obtain ⟨u, own, val, st, cl, al, de⟩ := σ
  cases hs'.self
  have hown : ∀ b, own b ↔ B.own b = some k := hs'.own
  have hval : val = mask own (t.view s.mem) := hs'.val
  have hstand : ∀ l, Stands tr img n (B.ring l) k (st l) := hs'.stand
  cases a3.symm.trans h1
  have hfresh : ∀ l, Q l → (B.ring l).Unused ∧ (B.ring l).front = f l := fun l hq => by
    obtain ⟨c1, c2, c3, c4, c5⟩ : Stands tr img n (B.ring l) k (.fresh (f l)) :=
      (show st l = _ from (h4 l hq).1) ▸ hstand l
    exact ⟨⟨c1, c2, c3, c4⟩, c5⟩
  have hbytes : ∀ b, OfLocks W Q (fun l => (B.ring l).front) b ↔ OfLocks W Q f b := fun b =>
    exists_congr fun l => and_congr_right fun hq => by
      dsimp only
      rw [(hfresh l hq).2]
  have hthr : tr.thread n = some k := by rw [STrace.thread, hn]; rfl
  have hl : Local .mfence := ⟨nofun, nofun, nofun⟩
  generalize hm : s'.mem = m' at a4
  cases a4 with
  | mfence d1 =>
    have hword : ∀ w, (∀ b, InWord w b → own b) → wordOf s'.mem w = wordOf val w := by
      intro w h
      refine read64_congr fun b e1 e2 => ?_
      rw [hm, hval, mask_in (P := own) (h b ⟨e1, e2⟩), view_empty d1]
    refine ⟨_, .share Q trivial nofun (fun l o r h => ?_)
      (plain_local hn ht a3 hl nofun fun h => (h2 _ h).1 rfl) (quiet_exec hn ht h2) hthr
      ((bufOf_some a5).trans d1) (hs'.alone h3) (fun l hq => ⟨(hfresh l hq).1, (hfresh l hq).2 ▸ (h4 l hq).2.1⟩)
      (fun b hb => (hown b).mp (h6 b ((hbytes b).mp hb))) fun l hq => ?_, fun t' ht' _ => ?_⟩
    · cases a3.symm.trans h
    · obtain ⟨⟨_, c2, _, _⟩, c5⟩ := hfresh l hq
      obtain ⟨_, _, h7, h8⟩ := h4 l hq
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        rw [Ring.nodes, c2] at hp
        cases hp
        rw [c5]
        exact (hword _ fun b hb => h6 b ⟨l, hq, .inl hb⟩).trans h7
      · rw [c5]
        exact (hword _ fun b hb => h6 b ⟨l, hq, .inr (.inl hb)⟩).trans h8
      · intro e he
        rw [c2] at he
        cases he
    · cases a5.symm.trans ht'
      refine ⟨_, ?_, h9⟩
      refine ⟨rfl, fun b => ?_, ?_, fun l => ?_, fun _ => d1, hs'.alone⟩
      · exact (and_congr (not_congr (hbytes b).symm) (hown b)).trans
          (handed_none (Q := OfLocks W Q fun l => (B.ring l).front)).symm
      · show mask _ val = _
        rw [hval, mask_mask fun _ h => h.2, hm]
        rfl
      · by_cases hq : Q l
        · rw [opened_ring hq]
          show Stands tr img (n + 1) _ k (opened Q st l)
          rw [opened_at hq]
          refine ⟨rfl, fun e he => ?_⟩
          change e ∈ (B.ring l).line at he
          rw [(hfresh l hq).1.2.1] at he
          cases he
        · rw [opened_other hq]
          show Stands tr img (n + 1) _ k (opened Q st l)
          rw [opened_not hq]
          exact (hstand l).mono

end Gabbro.Core.S.Ledger
