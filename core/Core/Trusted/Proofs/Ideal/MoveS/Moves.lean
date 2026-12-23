module

public import Core.Trusted.Proofs.Ideal.MoveS.Past

/-
  A hidden step of S moves back past a step of the hardware, the outside or another thread that touches no word it
  touches (`implS_movable`).
-/

@[expose] public section

namespace Gabbro.Core.S

open IdealRun

variable {img : SImage} {os : Os} {hw : SHw}

/-- A step of S as the refinement reads it, with the state it is taken in. -/
abbrev Placed := SState × Option (SEv × List (Nat × Nat × Nat))

/-- The same step: the same event but for transient runs and samples, of a thread with the same registers, flags and
    buffer, touching the same words. -/
def SameS (img : SImage) (os : Os) (hw : SHw) (x y : Placed) : Prop :=
  x = y ∨ ∃ s e ws s' e' ws', x = (s, some (e, ws)) ∧ y = (s', some (e', ws')) ∧ SameEv (img := img) e e' ∧
    (∀ k, e.owner = some k → s'.threads k = s.threads k) ∧
    ∀ a, (implS img os hw).touches s (some (e, ws)) a = (implS img os hw).touches s' (some (e', ws')) a

/-- The step is none the refinement leaves out, and its thread runs. -/
def OkS (x : Placed) : Prop :=
  ∀ e ws, x.2 = some (e, ws) → e.Ruled ∧ ∀ k, e.owner = some k → (x.1.threads k).isSome = true

theorem LikeS.symm {s s' : SState} (h : LikeS s s') : LikeS s' s :=
  ⟨h.threads.symm, h.mem.symm, h.durable.symm, h.starts.symm, h.flushing.symm, h.mapped.symm, h.offer.symm,
    h.hist.symm, h.stopping.symm, h.aliases.symm⟩

theorem SameEv.owner {e e' : SEv} (h : SameEv (img := img) e e') : e'.owner = e.owner := by
  rcases h with rfl | ⟨k, a, b, a', b', rfl, rfl⟩ | ⟨a, b, a', b', rfl, rfl, -⟩ <;> rfl

theorem SameEv.ruled {e e' : SEv} (h : SameEv (img := img) e e') (hr : e.Ruled) : e'.Ruled := by
  rcases h with rfl | ⟨k, a, b, a', b', rfl, rfl⟩ | ⟨a, b, a', b', rfl, rfl, -⟩
  · exact hr
  · exact True.intro
  · exact True.intro

theorem SameS.trans {x y z : Placed} (h : SameS img os hw x y) (h' : SameS img os hw y z) : SameS img os hw x z := by
  rcases h with rfl | ⟨s, e, ws, s', e', ws', rfl, rfl, h1, h2, h3⟩
  · exact h'
  · rcases h' with rfl | ⟨r, f, vs, r', f', vs', h4, rfl, h5, h6, h7⟩
    · exact Or.inr ⟨s, e, ws, s', e', ws', rfl, rfl, h1, h2, h3⟩
    · cases h4
      exact Or.inr ⟨s, e, ws, r', f', vs', rfl, rfl, h1.trans h5,
        fun k h => (h6 k (h1.owner.trans h)).trans (h2 k h), fun a => (h3 a).trans (h7 a)⟩

/-- Whatever the refinement reads off an event it reads off the same event. -/
theorem SameS.reads {x y : Placed} (h : SameS img os hw x y) :
    (implS img os hw).actor x.2 = (implS img os hw).actor y.2 ∧
    (implS img os hw).visible x.2 = (implS img os hw).visible y.2 ∧
    (implS img os hw).completes x.2 = (implS img os hw).completes y.2 ∧
    ∀ c, (implS img os hw).ends x.2 c = (implS img os hw).ends y.2 c := by
  rcases h with rfl | ⟨s, e, ws, s', e', ws', rfl, rfl, h1, -, -⟩
  · exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  · rcases h1 with rfl | ⟨k, a, b, a', b', rfl, rfl⟩ | ⟨a, b, a', b', rfl, rfl, h1⟩
    · cases e' <;> exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
    · exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
    · exact ⟨rfl, h1.symm, rfl, fun _ => rfl⟩

theorem mine_owner {s : SState} {e : SEv} {ws : List (Nat × Nat × Nat)} {c : Nat}
    (h : Mine (implS img os hw) c (s, some (e, ws))) : e.owner = some c := by
  rcases h with h | h
  · cases e <;> first | exact h | (cases h; done)
  · cases e <;> first | exact h | (cases h; done)

theorem owner_mine {s : SState} {e : SEv} {ws : List (Nat × Nat × Nat)} {c : Nat} (h : e.owner = some c) :
    Mine (implS img os hw) c (s, some (e, ws)) := by
  cases e <;> first | exact Or.inl h | exact Or.inr h | (cases h; done)

/-- The same event of the same thread over the same memory touches the same words. -/
theorem touches_same {s s' : SState} {e e' : SEv} (h : SameEv (img := img) e e')
    (ht : ∀ k, e.owner = some k → s'.threads k = s.threads k) (hm : s'.mem = s.mem) (a : Nat) :
    (implS img os hw).touches s (some (e, touchedWords img os s e)) a =
      (implS img os hw).touches s' (some (e', touchedWords img os s' e')) a := by
  rcases h with rfl | ⟨k, a, b, a', b', rfl, rfl⟩ | ⟨a, b, a', b', rfl, rfl, -⟩
  · cases e' with
    | exec k rip =>
        have h1 : touchedWords img os s' (.exec k rip) = touchedWords img os s (.exec k rip) := by
          show ((s'.threads k).bind fun t => (img.code rip).map fun i => i.micro t s'.mem).getD [] = _
          rw [ht k rfl, hm]; rfl
        rw [h1]; rfl
    | call k n args r ps =>
        have h1 : touchedWords img os s' (.call k n args r ps) = touchedWords img os s (.call k n args r ps) := by
          show ps.flatMap Pending.toWords ++ ((if os.drains n args r then
              ((s'.threads k).map fun t => t.buf.flatMap Pending.toWords).getD [] else []) ++
            (match os.maps n args r with
            | some (aa, len) => (List.range len).map fun i => (0, aa + i, 0)
            | none => [])) = _
          rw [ht k rfl]; rfl
        rw [h1]; rfl
    | trap k =>
        have h1 : touchedWords img os s' (.trap k) = touchedWords img os s (.trap k) := by
          show ((s'.threads k).map fun t => t.buf.flatMap Pending.toWords).getD [] = _
          rw [ht k rfl]; rfl
        rw [h1]; rfl
    | _ => rfl
  · rfl
  · rfl

/-- The first record of a memory access is the only one that names a word it touches. -/
theorem first_any {x y a : Nat} {m : Bytes} {l : List (Nat × Nat × Nat)} (h : ∀ w ∈ l, (w.1 == 0) = false) :
    (((0, x, 0) :: l) ++ lineWords m y).any (fun w => w.1 == 0 && decide (w.2.1 ≤ a ∧ a < w.2.1 + 8)) =
      decide (x ≤ a ∧ a < x + 8) := by
  have none_ : ∀ {l' : List (Nat × Nat × Nat)}, (∀ w ∈ l', (w.1 == 0) = false) →
      l'.any (fun w => w.1 == 0 && decide (w.2.1 ≤ a ∧ a < w.2.1 + 8)) = false := fun h =>
    List.any_eq_false.mpr fun w hw h' => by rw [h w hw] at h'; cases h'
  rw [List.any_append, none_ (l' := lineWords m y) (fun w h => by rw [line_kind h]; rfl), Bool.or_false,
      List.any_cons, none_ h,
    Bool.or_false]
  exact Bool.true_and _

theorem one_kind {p : Nat × Nat × Nat} (h : (p.1 == 0) = false) : ∀ w ∈ [p], (w.1 == 0) = false :=
  fun w hw => by rw [List.mem_singleton.mp hw]; exact h

theorem two_kind {p q : Nat × Nat × Nat} (h : (p.1 == 0) = false) (h' : (q.1 == 0) = false) :
    ∀ w ∈ [p, q], (w.1 == 0) = false := fun w hw => by
  rcases List.mem_cons.mp hw with rfl | hw
  · exact h
  · exact one_kind h' w hw

/-- The words an instruction touches are its operands' alone, whatever memory holds. -/
theorem micro_any {i : SInstr} {t : Thread} {m m' : Bytes} {a : Nat} :
    (i.micro t m).any (fun w => w.1 == 0 && decide (w.2.1 ≤ a ∧ a < w.2.1 + 8)) =
      (i.micro t m').any fun w => w.1 == 0 && decide (w.2.1 ≤ a ∧ a < w.2.1 + 8) := by
  cases i with
  | load d o => exact (first_any (one_kind rfl)).trans (first_any (one_kind rfl)).symm
  | store o r => exact (first_any (two_kind rfl rfl)).trans (first_any (two_kind rfl rfl)).symm
  | xchg o r => exact (first_any (one_kind rfl)).trans (first_any (one_kind rfl)).symm
  | cmpxchg o r => exact (first_any (two_kind rfl rfl)).trans (first_any (two_kind rfl rfl)).symm
  | _ => rfl

/-- The instruction touches no word whatever its records say. -/
def SInstr.quiet : SInstr → Bool
  | .mac .. | .lfence => true
  | _ => false

theorem exec_touches {s : SState} {c : Nat} {t : Thread} {i : SInstr} (hs : s.threads c = some t)
    (h : img.code t.rip = some i) (a : Nat) :
    (implS img os hw).touches s (some (.exec c t.rip, touchedWords img os s (.exec c t.rip))) a =
      (!i.quiet && (i.micro t s.mem).any fun w => w.1 == 0 && decide (w.2.1 ≤ a ∧ a < w.2.1 + 8)) := by
  rw [touched_exec hs h]
  show (match img.code t.rip with
    | some (.mac ..) | some .lfence => false
    | _ => (i.micro t s.mem).any fun w => w.1 == 0 && decide (w.2.1 ≤ a ∧ a < w.2.1 + 8)) = _
  rw [h]
  cases i <;> rfl

/-- A thread stays where it ran, but across a crash or a restored snapshot. -/
theorem SStep.persist {u v : SState} {e : SEv} (h : SStep img.code os hw u e v) {c : Nat}
    (hc : (∃ a, (c, a) ∈ v.flushing) ∨ (e ≠ .crash ∧ e ≠ .crashWarm)) (hr : e ≠ .restore)
    (hl : (u.threads c).isSome = true) : (v.threads c).isSome = true := by
  have upd : ∀ {k : Nat} {t : Thread}, (if c = k then some t else u.threads c).isSome = true := by
    intro k t; split
    · rfl
    · exact hl
  have dead : ∀ {f : Thread → Thread}, ((u.threads c).map f).isSome = true := by
    intro f; rw [Option.isSome_map]; exact hl
  cases h with
  | exec => exact upd
  | drain => exact upd
  | @call k r t ps =>
      show (if c = k then _ else _ : Option Thread).isSome = true
      split
      · rfl
      · split
        · split
          · rfl
          · exact hl
        · exact hl
  | flush => exact upd
  | crash =>
      rcases hc with ⟨a, h⟩ | h
      · cases h
      · exact absurd rfl h.1
  | crashWarm =>
      rcases hc with ⟨a, h⟩ | h
      · cases h
      · exact absurd rfl h.2
  | glitch => exact upd
  | glitchPc => exact upd
  | wait => exact upd
  | stopNow => exact upd
  | resetDev => exact upd
  | undSet => exact upd
  | undRip => exact upd
  | undFlagsSet => exact upd
  | intr => exact upd
  | miss => exact upd
  | trap => exact dead
  | splitTrap => exact dead
  | udTrap => exact dead
  | memTrap => exact dead
  | restore => exact absurd rfl hr
  | _ => exact hl

theorem view_congr {m m' : Bytes} {x : Nat} (h : m x = m' x) (t : Thread) : t.view m x = t.view m' x := by
  have go : ∀ (bs : List Pending) (m m' : Bytes), m x = m' x → applyAll bs m x = applyAll bs m' x := by
    intro bs
    induction bs with
    | nil => exact fun _ _ h => h
    | cons p bs ih =>
        intro m m' h
        refine ih (p.apply m) (p.apply m') ?_
        show (if _ then _ else m x) = if _ then _ else m' x
        rw [h]
  exact go t.buf m m' h

theorem read64_congr {m m' : Bytes} {a : Nat} (h : ∀ x, a ≤ x → x < a + 8 → m x = m' x) : read64 m a = read64 m' a := by
  refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
  rw [h (a + k) (Nat.le_add_right _ _) (Nat.add_lt_add_left (List.mem_range.mp hk) _)]

/-- **The hidden step before its neighbour.** The hidden step of thread `c` after the neighbour is one before it. -/
theorem SStep.before {u v w : SState} {c rip : Nat} {t : Thread} (h : SStep img.code os hw v (.exec c rip) w)
    (hv : SEv.visibleB img (.exec c rip) = false) (K : Kept u v c t) (hc : u.threads c = some t)
    (hm : ∀ a, (implS img os hw).touches v (some (.exec c rip, touchedWords img os v (.exec c rip))) a = true →
      v.mem a = u.mem a) :
    ∃ i t' u', rip = t.rip ∧ img.code t.rip = some i ∧ i ≠ .syscall ∧ t.done = false ∧ t'.done = false ∧
      t'.blocked = false ∧ LikeS (v.put c t') w ∧ SStep img.code os hw u (.exec c rip) u' ∧ LikeS (u.put c t') u' ∧
      ∀ a, (implS img os hw).touches v (some (.exec c rip, touchedWords img os v (.exec c rip))) a =
        (implS img os hw).touches u (some (.exec c rip, touchedWords img os u (.exec c rip))) a := by
  cases h with
  | @exec _ t₀ t' i m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      cases K.thread.symm.trans h1
      have same : ∀ a, (implS img os hw).touches v (some (.exec c t.rip, touchedWords img os v (.exec c t.rip))) a =
          (implS img os hw).touches u (some (.exec c t.rip, touchedWords img os u (.exec c t.rip))) a := by
        intro a
        rw [exec_touches h1 h4, exec_touches hc h4, micro_any (m := v.mem) (m' := u.mem)]
      have hid : (match img.code t.rip with
          | some (.xchg ..) => true
          | some (.cmpxchg ..) => true
          | some (.load ..) => isAtomicMark (img.ann t.rip) || isSharedMark (img.ann t.rip) ||
              isRegionMark (img.ann t.rip)
          | some (.store ..) => isAtomicMark (img.ann t.rip) || isSharedMark (img.ann t.rip) ||
              isRegionMark (img.ann t.rip)
          | _ => isRegionMark (img.ann t.rip)) = false := hv
      rw [h4] at hid
      have h6' : Exec hw u.starts u.mem t i t' u.mem := by
        rw [← K.starts]
        cases h6 with
        | load d o =>
            have hr : read64 (t.view v.mem) (t.addr o) = read64 (t.view u.mem) (t.addr o) :=
              read64_congr fun x hx hx' => view_congr (hm x (by
                rw [exec_touches h1 h4]
                exact (Bool.true_and _).trans ((first_any (one_kind rfl)).trans
                  ((@decide_eq_true_iff _ (_)).mpr ⟨hx, hx'⟩)))) t
            rw [hr]; exact .load d o
        | xchg => cases hid
        | cmpxchgEq => cases hid
        | cmpxchgNe => cases hid
        | movRI d imm => exact .movRI d imm
        | movRR d s => exact .movRR d s
        | store o s => exact .store o s
        | alu o d s free => exact .alu o d s free
        | div s free a b => exact .div s free a b
        | cmp a b => exact .cmp a b
        | jmp k => exact .jmp k
        | jccTaken cc k a => exact .jccTaken cc k a
        | jccNext cc k a => exact .jccNext cc k a
        | mfence a => exact .mfence a
        | hash d a b u => exact .hash d a b u
        | setcc d cc v a b => exact .setcc d cc v a b
        | mac d k a u => exact .mac d k a u
        | lfence => exact .lfence
      obtain ⟨rfl, n1, n2, n3⟩ : m' = v.mem ∧ t'.done = false ∧ t'.blocked = false ∧ i ≠ .syscall := by
        cases h6 <;> first | (cases hid; done) | exact ⟨rfl, h2, h3, fun h => by cases h⟩
      exact ⟨i, t', _, rfl, h4, n3, h2, n1, n2, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        .exec hc h2 h3 h4 h5 h6' h7 (fun h a ha => h8 h a (K.flushing a ha)) h9 (fun h => h10 (K.stopping h)),
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, same⟩

/-- **S can be rearranged.** On hardware that keeps its rows, hidden steps of S move back past steps of anybody else
    that touch no common word. -/
theorem implS_movable (h29 : hw.stableHw = true) :
    Movable (implS img os hw) LikeS (SameS img os hw) OkS fun s c => (s.threads c).isSome = true where
  likeRefl := .refl
  likeTrans := .trans
  sameRefl _ := Or.inl rfl
  sameTrans := .trans
  sameOk {x y} h ho := by
    rcases h with rfl | ⟨s, e, ws, s', e', ws', rfl, rfl, h1, h2, -⟩
    · exact ho
    · intro f vs h
      cases h
      obtain ⟨h3, h4⟩ := ho e ws rfl
      refine ⟨h1.ruled h3, fun k h => ?_⟩
      have h5 := h1.owner.symm.trans h
      show (s'.threads k).isSome = true
      rw [h2 k h5]; exact h4 k h5
  actor h := h.reads.1
  visible h := h.reads.2.1
  completes h := h.reads.2.2.1
  ends h := h.reads.2.2.2
  touches {x y} h := by
    rcases h with rfl | ⟨s, e, ws, s', e', ws', rfl, rfl, -, -, h3⟩
    · exact fun _ => rfl
    · exact h3
  lives {s l t c} h ho he hm := by
    obtain ⟨e, rfl, hs⟩ := h
    obtain ⟨h1, h2⟩ := ho e _ rfl
    refine hs.persist (Or.inr ⟨?_, ?_⟩) ?_ (hm.elim (fun h => h2 c (mine_owner h)) id)
    · rintro rfl; cases he
    · rintro rfl; cases he
    · rintro rfl; cases h1
  follow {s s' l t} hl _ h := by
    obtain ⟨e, rfl, hs⟩ := h
    obtain ⟨e', t', h1, h2, h3⟩ := hs.follow h29 hl
    exact ⟨_, t', ⟨e', rfl, h1⟩, h2, Or.inr ⟨s, e, _, s', e', _, rfl, rfl, h3, fun k _ => by rw [hl.threads],
      touches_same h3 (fun k _ => by rw [hl.threads]) hl.mem⟩⟩
  back {u x v e w c} hx he ho _ ha hv hn hend hap hl := by
    obtain ⟨y, rfl, hy⟩ := hx
    obtain ⟨e, rfl, hs⟩ := he
    obtain ⟨hr, -⟩ := ho y _ rfl
    obtain ⟨rip, rfl⟩ : ∃ rip, e = .exec c rip := by
      cases e with
      | exec k rip => exact ⟨rip, by rw [show k = c from Option.some.inj ha]⟩
      | _ => first | (cases ha; done) | (cases hv; done)
    obtain ⟨t, hc⟩ := Option.isSome_iff_exists.mp hl
    have hown : y.owner ≠ some c := fun h => hn (owner_mine h)
    have hend' : (implS img os hw).ends (some (y, [])) c = false := by
      cases y <;> exact hend
    have K := hy.kept hr hc hown hend'
    obtain ⟨i, t', u', rfl, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := hs.before hv K hc fun a h =>
      hy.mem_kept hr (c := c) hend' (Bool.eq_false_iff.mpr (hap a h))
    obtain ⟨y₁, w₁, l1, l2, l3⟩ := hy.past h29 hr hc hown hend' k1 k2 k3 k4 k5
    obtain ⟨y₂, w₂, l4, l5, l6⟩ := l1.follow h29 k8
    have own : ∀ k, y.owner = some k → u'.threads k = u.threads k := fun k h =>
      (congrFun k8.threads k).trans (put_ne fun h' => hown (h.trans (congrArg some h')))
    exact ⟨_, u', _, w₂, ⟨_, rfl, k7⟩, ⟨_, rfl, l4⟩, k6.symm.trans (l2.trans l5),
      Or.inr ⟨v, _, _, u, _, _, rfl, rfl, Or.inl rfl, fun k h => by
        rw [show k = c from (Option.some.inj h).symm, hc, K.thread], k9⟩,
      Or.inr ⟨u, y, _, u', y₂, _, rfl, rfl, l3.trans l6, own, touches_same (l3.trans l6) own k8.mem⟩⟩

end Gabbro.Core.S
