module

public import Core.Lang.M0a.Proofs.Image.Run.Program
public import Core.Trusted.Goal.LegsS

/-
  The story of a trace of S, step by step: the deeds before a step are the first of those after it, and wherever the
  thread asks for an answer, the lines have come to a look for it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {I : Img} {T : Mid → Due → Pt → Prop} {o u v : Mid} {d d₀ : Due} {t : S.Thread} {s s' : S.SState}
  {img : S.SImage} {os : S.Os} {hw : S.SHw} {e : S.SEv} {tr : S.STrace} {l l' : List (Option Deed)}

/-- A thread that asks for an answer is at a look of the lines. -/
theorem Alive.asks (R : Runs I T o d₀) (H : Host I img os hw) (h : Alive I T u d t s) (hd : t.done = false)
    (hi : img.code t.rip = some .syscall) {q : Nat} (hq : img.io.input (t.reg .rax) t.args = some q) :
    d = .no ∧ ∃ v v', Quiets u v ∧ Alive I T v d t s ∧ v.Step (some (.look q none)) v' := by
  obtain ⟨v, h1, ht⟩ := R.on _ _ _ (h.on hd)
  have hv : Alive I T v d t s := ⟨h.only, h.entry, h.awake, h.still, h.small, h.kept.same (quiets_rooms h1),
    fun _ => .take ht, fun h => absurd (hd.symm.trans h) nofun, fun h => absurd (hd.symm.trans h) nofun⟩
  rw [H.io] at hq
  have hcode : ∀ {i m}, I.code (ptOf t s).rip = some (i, m) → i = .syscall := fun {i m} hc => by
    rw [H.code, show I.code t.rip = some (i, m) from hc] at hi
    exact Option.some.inj hi
  have move : ∀ {g n m}, I.code (ptOf t s).rip = some (.movRI g n, m) → False := fun hc => by cases hcode hc
  cases ht with
  | lent hy | noted hy | asked hy => exact absurd H.alone.yard hy
  | go hc hs => rw [hcode hc] at hs; cases hs
  | held hc | drop hc | given hc | enter hc | leave hc => exact (move hc).elim
  | send _ hx | map _ hx | exit _ hx | unmap _ hx =>
    rw [show t.reg .rax = _ from hx] at hq
    cases hq
  | look _ hx h3 h4 _ h5 =>
    rw [show t.reg .rax = _ from hx] at hq
    have h6 : S.genericContract.io.input 9 t.args = some (t.reg .rdi) :=
      if_pos ⟨rfl, by show t.reg .rdx ≠ 0; rw [show t.reg .rdx = 1 from h4]; exact nofun⟩
    rw [h6, show t.reg .rdi = _ from h3] at hq
    cases hq
    obtain ⟨v', h7, _⟩ := h5
    exact ⟨rfl, v, v', h1, hv, h7⟩
  | wait _ _ hx h3 _ h5 =>
    rw [show t.reg .rax = _ from hx] at hq
    rw [show S.genericContract.io.input 0 t.args = some (t.reg .rdi) from rfl, show t.reg .rdi = _ from h3] at hq
    cases hq
    obtain ⟨v', h7, _⟩ := h5
    exact ⟨rfl, v, v', h1, hv, h7⟩

/-- What a thread that asks in a step does. -/
theorem asks_step {i c q : Nat} (h : sAsks img tr i c q) (hi : tr[i]? = some (s, e))
    (hs : S.SStep img.code os hw s e s') : ∃ k t, s.threads k = some t ∧ img.decl.ctxOf t.entry = some c ∧
      t.done = false ∧ img.code t.rip = some .syscall ∧ img.io.input (t.reg .rax) t.args = some q := by
  obtain ⟨s₁, e₁, k, t, h1, h2, h3, h4⟩ := h
  rw [hi] at h1
  cases h1
  refine ⟨k, t, h2, h3, ?_⟩
  rcases h4 with ⟨n, args, r, ps, rfl, h5⟩ | ⟨rfl | rfl | rfl, h5⟩
  · cases hs with
    | call hk hd hc =>
      rw [h2] at hk
      cases hk
      exact ⟨hd, hc, h5⟩
  · cases hs with
    | miss hk hd hc =>
      rw [h2] at hk
      cases hk
      exact ⟨hd, hc, h5⟩
  · cases hs with
    | wait hk hd hc =>
      rw [h2] at hk
      cases hk
      exact ⟨hd, hc, h5⟩
  · cases hs with
    | intr hk hd _ hc =>
      rw [h2] at hk
      cases hk
      exact ⟨hd, hc, h5⟩

theorem one_map {α β : Type} (f : α → Option β) (a : α) : [a].filterMap f = (f a).toList := by
  rw [List.filterMap_cons]
  cases f a <;> rfl

theorem exchanges_snoc (q : S.SState × S.SEv) :
    S.exchangesAll img (tr ++ [q]) = S.exchangesAll img tr ++ (shownBy img q).toList := by
  rw [exchangesAll_eq, exchangesAll_eq, List.filterMap_append, one_map]

theorem marks_snoc (c : Nat) (q : S.SState × S.SEv) :
    sMarksOf img (tr ++ [q]) c = sMarksOf img tr c ++ (markBy img c q).toList := by
  rw [sMarksOf_eq, sMarksOf_eq, List.filterMap_append, one_map]

theorem crash_shown (h : none ∈ l) : crashExchange ∈ l.filterMap Deed.shown := List.mem_filterMap.mpr ⟨none, h, rfl⟩

/-- Only a crash shows as one. -/
theorem shown_crash (hs : S.SStep img.code os hw s e s') (h : crashExchange ∈ (shownBy img (s, e)).toList)
    (hr : hw.noPartialReset = true) : hw.crashes = true := by
  have h := Option.mem_toList.mp h
  cases hs with
  | crash hc => exact hc
  | crashWarm hc => rw [hr] at hc; cases hc.2
  | call =>
    rw [shownBy] at h
    split at h
    · split at h
      · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
        cases h
      · split at h <;> cases h
    · cases h
  | _ => cases h

/-- The deeds `l` are the story of the trace `tr`, which has come to `s`. -/
structure Tracks (I : Img) (T : Mid → Due → Pt → Prop) (o : Mid) (img : S.SImage) (hw : S.SHw) (tr : S.STrace)
    (s : S.SState) (l : List (Option Deed)) : Prop where
  on : ∃ u d t, Alive I T u d t s ∧ ∃ w, Story o l w ∧ Behind d w u
  shown : l.filterMap Deed.shown = S.exchangesAll img tr
  marks : l.filterMap Deed.mark = sMarksOf img tr 0
  crashes : none ∈ l → hw.crashes = true
  asks : ∀ i c q, sAsks img tr i c q → c = 0 ∧ ∃ l₁ v v', l₁ <+: l ∧ Story o l₁ v ∧
    v.Step (some (.look q none)) v' ∧ l₁.filterMap Deed.shown = S.exchangesAll img (tr.take i)

theorem sAsks_at {i c q : Nat} (h : sAsks img tr i c q) : ∃ x, tr[i]? = some x :=
  let ⟨_, _, _, _, h, _⟩ := h; ⟨_, h⟩

theorem sAsks_before {i c q : Nat} {rest : S.STrace} (hi : i < tr.length) :
    sAsks img (tr ++ rest) i c q ↔ sAsks img tr i c q := by
  rw [sAsks, sAsks, List.getElem?_append_left hi]

/-- The story before a step, seen from where the thread asks if it does. -/
theorem Tracks.aim (R : Runs I T o d₀) (H : Host I img os hw) (h : Tracks I T o img hw tr s l)
    (hs : S.SStep img.code os hw s e s') : ∃ l₁ u d t, l <+: l₁ ∧ Alive I T u d t s ∧ PastFrom l₁ o d u [] [] ∧
      l₁.filterMap Deed.shown = l.filterMap Deed.shown ∧ l₁.filterMap Deed.mark = l.filterMap Deed.mark ∧
      (none ∈ l₁ → none ∈ l) ∧ ∀ c q, sAsks img (tr ++ [(s, e)]) tr.length c q → c = 0 ∧ ∃ v', Story o l₁ u ∧
        u.Step (some (.look q none)) v' := by
  obtain ⟨u, d, t, h1, w, h2, h3⟩ := h.on
  have hi : (tr ++ [(s, e)])[tr.length]? = some (s, e) := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have hp : PastFrom l o d u [] [] := ⟨w, .start h2, h3⟩
  have key : ∀ c q, sAsks img (tr ++ [(s, e)]) tr.length c q → c = 0 ∧ t.done = false ∧
      img.code t.rip = some .syscall ∧ img.io.input (t.reg .rax) t.args = some q := fun c q ha => by
    obtain ⟨k, t', h4, h5, h6⟩ := asks_step ha hi hs
    obtain ⟨rfl, rfl⟩ := h1.unique h4
    refine ⟨?_, h6⟩
    rw [h1.entry, H.ctx] at h5
    exact (Option.some.inj h5).symm
  by_cases ha : ∃ c q, sAsks img (tr ++ [(s, e)]) tr.length c q
  · obtain ⟨c, q, ha⟩ := ha
    obtain ⟨_, h4, h5, h6⟩ := key c q ha
    obtain ⟨rfl, v, v', h7, h8, h9⟩ := h1.asks R H h4 h5 h6
    obtain ⟨w', ⟨l₂, h10, h11, h12⟩, rfl⟩ := hp.quiets h7
    refine ⟨l ++ l₂, w', .no, t, List.prefix_append _ _, h8, ⟨w', .start h10, rfl⟩, ?_, ?_,
      fun hn => ?_, fun c' q' hc => ?_⟩
    · rw [List.filterMap_append, h11, List.append_nil]
    · rw [List.filterMap_append, h12, List.append_nil]
    · rcases List.mem_append.mp hn with hn | hn
      · exact hn
      · have := crash_shown hn
        rw [h11] at this
        cases this
    · obtain ⟨h13, _, _, h14⟩ := key c' q' hc
      rw [h6] at h14
      cases h14
      exact ⟨h13, v', h10, h9⟩
  · exact ⟨l, u, d, t, List.prefix_refl _, h1, hp, rfl, rfl, id, fun c q h => absurd ⟨c, q, h⟩ ha⟩

theorem Tracks.next (R : Runs I T o d₀) (H : Host I img os hw) (h : Tracks I T o img hw tr s l)
    (hs : S.SStep img.code os hw s e s') (hq : ∀ c a v, e ≠ .outside c a v) :
    ∃ l', Tracks I T o img hw (tr ++ [(s, e)]) s' l' := by
  obtain ⟨l₁, u, d, t, h1, h2, h3, h4, h5, h6, h7⟩ := h.aim R H hs
  obtain ⟨u', d', t', h8, w, ⟨l₂, h9, h10, h11⟩, h12⟩ := (h2.step R H h3 hs hq).on
  rw [List.nil_append] at h10 h11
  refine ⟨l₁ ++ l₂, ⟨u', d', t', h8, w, h9, h12⟩, ?_, ?_, fun hn => ?_, fun i c q ha => ?_⟩
  · rw [List.filterMap_append, h4, h.shown, h10, exchanges_snoc]
  · rw [List.filterMap_append, h5, h.marks, h11, marks_snoc]
  · rcases List.mem_append.mp hn with hn | hn
    · exact h.crashes (h6 hn)
    · have := crash_shown hn
      rw [h10] at this
      exact shown_crash hs this H.noPartialReset
  · obtain ⟨_, hi⟩ := sAsks_at ha
    have hi := (List.getElem?_eq_some_iff.mp hi).1
    rw [List.length_append] at hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · obtain ⟨h13, l₃, v, v', h14, h15, h16, h17⟩ := h.asks i c q ((sAsks_before hi).mp ha)
      refine ⟨h13, l₃, v, v', (h14.trans h1).trans (List.prefix_append _ _), h15, h16, ?_⟩
      rw [h17, List.take_append_of_le_length (Nat.le_of_lt hi)]
    · obtain ⟨h13, v', h14, h15⟩ := h7 c q ha
      refine ⟨h13, l₁, u, v', List.prefix_append _ _, h14, h15, ?_⟩
      rw [h4, h.shown, List.take_left' rfl]

/-- Every run of the image has a story. -/
theorem tracks_run (R : Runs I T o d₀) (H : Host I img os hw) {rest : S.STrace} (hr : S.SRun img os hw s rest s') :
    ∀ {tr : S.STrace} {l : List (Option Deed)}, Tracks I T o img hw tr s l →
      (∀ q ∈ rest, ∀ c a v, q.2 ≠ .outside c a v) → ∃ l', Tracks I T o img hw (tr ++ rest) s' l' := by
  induction hr with
  | nil s =>
    intro tr l h _
    rw [List.append_nil]
    exact ⟨l, h⟩
  | @cons s s₁ s₂ e rest hs _ ih =>
    intro tr l h ho
    obtain ⟨l', h1⟩ := h.next R H hs (ho _ List.mem_cons_self)
    rw [show tr ++ (s, e) :: rest = (tr ++ [(s, e)]) ++ rest by rw [List.append_assoc]; rfl]
    exact ih h1 fun q hq => ho q (List.mem_cons_of_mem _ hq)

theorem tracks_start (R : Runs I T o d₀) (H : Host I img os hw) (h : Alive I T o d₀ t s) :
    Tracks I T o img hw [] s [] :=
  ⟨⟨o, d₀, t, h, o, .nil, behind_self fun b n => (R.plain b n).1⟩, rfl, rfl, nofun, fun _ _ _ h => by
    obtain ⟨_, h⟩ := sAsks_at h
    cases h⟩

end Gabbro.Core.Lang.M0a.OnS
