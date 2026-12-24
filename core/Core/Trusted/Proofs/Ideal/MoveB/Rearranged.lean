module

public import Core.Trusted.Proofs.Ideal.MoveB.Placed

/-
  The rearranged ideal run over B: an execution whose units are whole, its units taken in one piece, is an execution
  again, but for time (`ExecutionOfFrom.rearranged`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.IdealRun

section places

variable {x : Execution} {out : Ctx → Bool} {dur : Option (Nat × Nat)}

theorem ofEnv_hw {e : Ev} (h : e.ofEnv out = false) : e.ofHw = false := by
  cases e <;> first | (cases h; done) | rfl

theorem hidden_still {evs : List Ev} {e : Ev} (h : e.ofEnv out = false) (hv : visibleAfter dur evs e = false) :
    e.still = true := by
  cases e with
  | access hd ev au d =>
      have h1 := or_false (or_false (or_false hv).1).1
      cases au with
      | none => show (!ev.order.atomic && true) = true; rw [h1.2]; rfl
      | some a => cases h1.1
  | crypto c k n p au d nf =>
      cases au with
      | none => rfl
      | some a => cases (show true = false from hv)
  | tick c d rd => show (!rd) = true; rw [show rd = false from hv]; rfl
  | _ => first | rfl | (cases hv; done) | cases h

theorem actor_at {i : Nat} {e : Ev} (he : x.event i = some e) :
    (placesB x out dur).actor (some i) = if e.ofEnv out then none else some e.ctx := by
  show (implB (fun _ => True) out dur).actor (x.labelAt out dur i) = _
  unfold Execution.labelAt
  rw [he]; rfl

theorem visible_at {i : Nat} {e : Ev} (he : x.event i = some e) : (placesB x out dur).visible (some i) =
    (implB (fun _ => True) out dur).visible (some (e, e.shown out dur (x.upTo i))) := by
  show (implB (fun _ => True) out dur).visible (x.labelAt out dur i) = _
  unfold Execution.labelAt
  rw [he]; rfl

theorem ends_at {i : Nat} {e : Ev} {c : Ctx} (he : x.event i = some e) : (placesB x out dur).ends (some i) c =
    (implB (fun _ => True) out dur).ends (some (e, e.shown out dur (x.upTo i))) c := by
  show (implB (fun _ => True) out dur).ends (x.labelAt out dur i) c = _
  unfold Execution.labelAt
  rw [he]; rfl

/-- What belongs to a unit of `c` is an event of `c`. -/
theorem mine_ctx {i : Nat} {e : Ev} {c : Ctx} (he : x.event i = some e)
    (h : Mine (placesB x out dur) c ((), some i)) : e.ctx = c ∧ e.ofHw = false := by
  rcases h with h | h
  · have h1 : (placesB x out dur).actor (some i) = some c := h
    rw [actor_at he] at h1
    split at h1
    · cases h1
    · rename_i h2
      exact ⟨Option.some.inj h1, ofEnv_hw (Bool.eq_false_iff.mpr h2)⟩
  · change (match x.event i with
      | some (.recv c _) | some (.spec c ..) | some (.glitch c ..) | some (.glitchPc c ..) | some (.undSet c ..) =>
          some c
      | _ => none) = some c at h
    rw [he] at h
    cases e <;> first | (cases h; done) | exact ⟨Option.some.inj h, rfl⟩

/-- An event of a program context belongs to one of its units, or ends the context. -/
theorem mine_of {i : Nat} {e : Ev} {c : Ctx} (he : x.event i = some e) (hc : out c = false) (h1 : e.ctx = c)
    (h2 : e.ofHw = false) (h3 : (placesB x out dur).ends (some i) c = false) :
    Mine (placesB x out dur) c ((), some i) := by
  have env : e.ofEnv out = false → Mine (placesB x out dur) c ((), some i) := fun h => Or.inl (by
    show (placesB x out dur).actor (some i) = some c
    rw [actor_at he, h, h1]; rfl)
  have done_ : (match x.event i with
      | some (.recv c _) | some (.spec c ..) | some (.glitch c ..) | some (.glitchPc c ..) | some (.undSet c ..) =>
          some c
      | _ => none) = some c → Mine (placesB x out dur) c ((), some i) := fun h => Or.inr h
  rw [he] at done_
  rw [ends_at he] at h3
  subst h1
  cases e with
  | recv c m => exact done_ rfl
  | spec c pc n cell w sc ds => exact done_ rfl
  | glitch c pc r v h => exact done_ rfl
  | glitchPc c pc r v h npc => exact done_ rfl
  | undSet c pc r v h npc => exact done_ rfl
  | resetDev d =>
      have h4 : (d == d) = false := h3
      rw [beq_self_eq_true] at h4; cases h4
  | _ => first | (cases h2; done) | exact env hc

/-- A context that made a step since it last ended has one with no end of it after. -/
theorem not_fresh {M : Impl} {c : Nat} : ∀ {q : List (M.State × Option M.Label)}, ¬ Fresh M c q →
    ∃ (k : Nat) (p : M.State × Option M.Label), q.reverse[k]? = some p ∧ Mine M c p ∧
      ∀ (k' : Nat) (p' : M.State × Option M.Label), k ≤ k' → q.reverse[k']? = some p' →
      M.ends p'.2 c = false := by
  intro q
  induction q with
  | nil => exact fun h => absurd True.intro h
  | cons a r ih =>
      intro h
      have h1 : M.ends a.2 c = false := Bool.eq_false_iff.mpr fun h1 => h (Or.inl h1)
      rw [List.reverse_cons]
      by_cases h2 : Mine M c a
      · refine ⟨r.reverse.length, a, List.getElem?_concat_length, h2, fun k' p' h3 h4 => ?_⟩
        rcases Nat.lt_or_eq_of_le h3 with h3 | rfl
        · rw [List.getElem?_eq_none (by rw [List.length_append]; exact h3)] at h4; cases h4
        · rw [List.getElem?_concat_length] at h4; cases h4; exact h1
      · obtain ⟨k, p, h3, h4, h5⟩ := ih fun h3 => h (Or.inr ⟨h2, h3⟩)
        have hk := (List.getElem?_eq_some_iff.mp h3).1
        refine ⟨k, p, by rw [List.getElem?_append_left hk]; exact h3, h4, fun k' p' h6 h7 => ?_⟩
        rcases Nat.lt_trichotomy k' r.reverse.length with h8 | rfl | h8
        · rw [List.getElem?_append_left h8] at h7; exact h5 k' p' h6 h7
        · rw [List.getElem?_concat_length] at h7; cases h7; exact h1
        · rw [List.getElem?_eq_none (by rw [List.length_append]; exact h8)] at h7; cases h7

end places

section

variable {code : Code} {hw : Hw} {out device : Ctx → Bool} {clearance dom0 : Ctx → Nat} {t0 : Ctx → TCtl}
  {img : Nat → Nat} {x : Execution} {dur : Option (Nat × Nat)}

theorem Placed.covers {z : Execution} {L : List (Unit × Option Nat)} (P : Placed x z L) (hz : z.WellFormed) (h : Handle)
    (l : Nat) (hc : z.Covers h l) : x.Covers h l := by
  obtain ⟨n, s, ow, lb, k, p, h1, h2⟩ := hc
  have h3 : ∃ e, z.event n = some e := by rcases h1 with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> exact ⟨_, h⟩
  have h4 : n < L.length := by
    rw [P.perm.length_eq, Execution.places, List.length_map, List.length_range, ← P.size]
    obtain ⟨e, h3⟩ := h3
    exact (hz.domain n).mp (by rw [h3]; rfl)
  obtain ⟨i, e, g, -, h5, h6, -⟩ := P.at_ n _ (List.getElem?_eq_getElem h4)
  rcases h1 with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩
  · have h7 := Ev.recite_eq (Option.some.inj (h6.symm.trans h)) rfl
    exact ⟨i, s, ow, lb, k, p, Or.inl ⟨_, _, _, _, h7 ▸ h5⟩, h2⟩
  · have h7 := Ev.recite_eq (Option.some.inj (h6.symm.trans h)) rfl
    exact ⟨i, s, ow, lb, k, p, Or.inr ⟨_, _, _, _, _, h7 ▸ h5⟩, h2⟩

theorem back {α : Type} {p : α → Bool} {a r : List α} (h : r.filter p = a.reverse.filter p) :
    r.reverse.filter p = a.filter p := by
  rw [List.filter_reverse, h, ← List.filter_reverse, List.reverse_reverse]

/-- **One exchange.** -/
theorem Placed.step (Ex : ExecutionButTime code hw out device clearance dom0 t0 img x)
    (h0 : ∀ i d d', x.event i ≠ some (.spawn d 0 d')) (ht : ∀ d r, (t0 d).msg r = none)
    (hrow : hw.dmaCoherent = true ∨ hw.persistAtomic8 = true) {z : Execution} {l r : List (Unit × Option Nat)}
    {q : List (Unit × Option Nat)} (hl : l = q.reverse) {w y : Unit × Option Nat} (P : Placed x z (l ++ y :: w :: r))
    (E : ExecutionButTime code hw out device clearance dom0 t0 img z) (hs : StartsOnce z)
    (hm : ∀ c, Mine (placesB x out dur) c w → ¬ Mine (placesB x out dur) c y) (ha : Apart (placesB x out dur) w y)
    (hc : ∃ c, (placesB x out dur).actor w.2 = some c ∧ (placesB x out dur).visible w.2 = false ∧
      (placesB x out dur).ends y.2 c = false ∧ ¬ Fresh (placesB x out dur) c q) :
    ∃ z', Placed x z' (l ++ w :: y :: r) ∧ ExecutionButTime code hw out device clearance dom0 t0 img z' ∧
      StartsOnce z' := by
  obtain ⟨c, h1, h2, h3, h4⟩ := hc
  have hy : (l ++ y :: w :: r)[l.length]? = some y := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have hw' : (l ++ y :: w :: r)[l.length + 1]? = some w := by
    rw [List.getElem?_append_right (Nat.le_succ _), show l.length.succ - l.length = 1 by omega]; rfl
  obtain ⟨i, e, g, rfl, he, hz, hg⟩ := P.at_ _ _ hw'
  obtain ⟨i', e', g', rfl, he', hz', -⟩ := P.at_ _ _ hy
  -- the event that moves is a quiet one of a context of the program
  have hown : (placesB x out dur).actor (some i) = some c := h1
  have h5 := mine_ctx he (Or.inl hown)
  rw [actor_at he] at hown
  have henv : e.ofEnv out = false := by
    cases h : e.ofEnv out with
    | false => rfl
    | true => rw [h] at hown; cases hown
  have hout : out c = false := by rw [← h5.1]; exact own_inside henv
  have hvis : (placesB x out dur).visible (some i) = false := h2
  rw [visible_at he] at hvis
  have hstill := hidden_still henv (own_hidden henv hvis)
  have hends : (placesB x out dur).ends (some i') c = false := h3
  have hends' := hends
  rw [ends_at he'] at hends'
  -- the event it passes ends nobody
  have calm : ¬ Fell z l.length := fun h => by
    rcases h with h | h <;> have h6 := Ev.recite_eq (Option.some.inj (hz'.symm.trans h)) rfl <;> subst h6 <;> cases
        hends'
  have away : ∀ e₁, z.event l.length = some e₁ → e₁.ctx = c → e₁.ofHw = true := fun e₁ h6 h7 => by
    have h8 : e'.recite g' = e₁ := Option.some.inj (hz'.symm.trans h6)
    rw [← h8, Ev.recite_ctx] at h7
    rw [← h8, Ev.recite_ofHw]
    cases h9 : e'.ofHw with
    | true => rfl
    | false => exact (hm c (Or.inl h1) (mine_of he' hout h7 h9 hends)).elim
  have goes : ∀ d hs shp, z.event l.length ≠ some (.preempt d c hs shp) := fun d hs shp h => by
    have h6 := Ev.recite_eq (Option.some.inj (hz'.symm.trans h)) rfl
    subst h6
    have h7 : (c == c) = false := hends'
    rw [beq_self_eq_true] at h7; cases h7
  -- the starts of the context
  obtain ⟨evs, ev1, ev2, -⟩ := E.contexts c
  have begun : ∀ {k e₁}, z.event k = some e₁ → e₁.ctx = c → e₁.ofHw = false → c ≠ 0 → ∃ s c₀ d,
      z.event s = some (.spawn c₀ c d) ∧ Hb z s k ∧ ¬ z.CrashBetween s k := fun {k e₁} h6 h7 h8 h9 =>
    (ev2 hout).begun h9 (k, e₁) (ev1.1 _ _ h6 (Or.inl ⟨h7, h8⟩))
      ⟨fun h => (by rw [show e₁ = .crash from h] at h8; cases h8),
        fun h => (by rw [show e₁ = .crashWarm from h] at h8; cases h8)⟩
  have hzc : (e.recite g).ctx = c ∧ (e.recite g).ofHw = false := by
    rw [Ev.recite_ctx, Ev.recite_ofHw]; exact h5
  have starts : ∀ d d', z.event l.length ≠ some (.spawn d c d') := fun d d' h => by
    have h6 := Ev.recite_eq (Option.some.inj (hz'.symm.trans h)) rfl
    have hc0 : c ≠ 0 := fun h7 => h0 i' d d' (by rw [he', h6, h7])
    obtain ⟨k, p, k1', k2, k3'⟩ := not_fresh h4
    have k1 : l[k]? = some p := by rw [hl]; exact k1'
    have k3 : ∀ (k' : Nat) (p' : Unit × Option Nat), k ≤ k' → l[k']? = some p' →
        (placesB x out dur).ends p'.2 c = false := by rw [hl]; exact k3'
    have hk := (List.getElem?_eq_some_iff.mp k1).1
    obtain ⟨j, e₁, g₁, rfl, j1, j2, -⟩ := P.at_ k p (by rw [List.getElem?_append_left hk]; exact k1)
    have j3 := mine_ctx j1 k2
    obtain ⟨s, c₀, d₀, s1, s2, s3⟩ := begun j2 (by rw [Ev.recite_ctx]; exact j3.1) (by rw [Ev.recite_ofHw]; exact j3.2)
      hc0
    have s4 := E.wf.hbForward _ _ s2
    rcases hs _ _ _ _ _ _ _ s1 h (by omega) with ⟨kc, c1, c2, c3⟩ | ⟨kc, c1, c2, c3⟩
    · have c4 := E.wf.hbForward _ _ c2
      have c5 := E.wf.hbForward _ _ c3
      rcases Nat.lt_or_ge kc k with c6 | c6
      · exact s3 ⟨kc, c1, c2, E.wf.crashOut _ _ c1 ⟨_, j2⟩ c6⟩
      · obtain ⟨p', hp'⟩ : ∃ p', l[kc]? = some p' := ⟨_, List.getElem?_eq_getElem c5⟩
        have c7 := k3 kc p' c6 hp'
        obtain ⟨j', e₂, g₂, rfl, j4, j5, -⟩ := P.at_ kc p' (by rw [List.getElem?_append_left c5]; exact hp')
        have c8 : (placesB x out dur).ends (some j') c = false := c7
        rw [ends_at j4] at c8
        rcases c1 with c1 | c1 <;> have c9 := Ev.recite_eq (Option.some.inj (j5.symm.trans c1)) rfl <;> subst c9 <;>
          cases c8
    · have c4 := E.wf.hbForward _ _ c2
      have c5 := E.wf.hbForward _ _ c3
      omega
  have known : c = 0 ∨ ∃ s c₀ d, s < l.length + 1 ∧ z.event s = some (.spawn c₀ c d) := by
    by_cases hc0 : c = 0
    · exact Or.inl hc0
    · obtain ⟨s, c₀, d, s1, s2, -⟩ := begun hz hzc.1 hzc.2 hc0
      exact Or.inr ⟨s, c₀, d, E.wf.hbForward _ _ s2, s1⟩
  -- the two meet no common word
  have apart : ∀ t, e.Meets x t → ¬ e'.Meets x t := fun t h6 h7 =>
    ha t ((@decide_eq_true_iff _ (_)).mpr ⟨e, he, h6⟩) ((@decide_eq_true_iff _ (_)).mpr ⟨e', he', h7⟩)
  have cov := P.covers E.wf
  have pass : Passing z (l.length + 1) l.length := passing_of hz hz'
    (fun t h6 h7 => apart t (Ev.meets_recite cov h6) (Ev.meets_recite cov h7)) calm
  have unread : ∀ e₁, z.event (l.length + 1) = some e₁ → ¬ e₁.Refers l.length := fun e₁ h6 h7 => by
    cases hz.symm.trans h6
    obtain ⟨j, j1, j2⟩ := Ev.recite_named h7
    rcases hg j j1 with ⟨-, j3⟩ | ⟨-, j3⟩
    · rw [j2, hy] at j3
      have j4 : i' = j := Option.some.inj (congrArg Prod.snd (Option.some.inj j3))
      subst j4
      obtain ⟨t, e₂, m1, m2, m3⟩ := (Ex.sourced he).meet Ex.runtime.readsFrom Ex.runtime.partsInLine he hstill j1
      cases he'.symm.trans m2
      exact apart t m1 m3
    · omega
  have kept : ∀ h e₁ a d, z.event (l.length + 1) = some (.access h e₁ a d) → allocAt h.base (z.event l.length) = false
      :=
    fun h e₁ a d h6 => by
      rw [hz']
      have h7 : e.Meets x h.base := by
        have h8 := Option.some.inj (hz.symm.trans h6)
        cases e <;> first | (cases h8; done) | (cases h8; exact Or.inr rfl)
      cases h8 : allocAt h.base (some (e'.recite g')) with
      | false => rfl
      | true =>
        refine (apart _ h7 ?_).elim
        cases e' <;> first | (cases h8; done) | exact Or.inl (decide_eq_true_iff.mp h8)
  have S := Execution.exchange_swapped (c := c) E.handoff (fun k e₁ j h6 h7 => (E.sourced h6).named h7)
    (fun _ _ _ _ _ w h6 h7 => ((E.sourced h6).2.1 w h7).1) unread
    ⟨_, hz, by rw [Ev.recite_still]; exact hstill, hzc.1⟩ calm kept
  have K : Exchanged z (z.exchange l.length) (swapAt l.length) (l.length + 1) l.length c :=
    { toSwapped := S, loose := ⟨rfl, away, goes, starts, known⟩, wf := E.wf }
  exact ⟨z.exchange l.length, P.exchange unread, K.butTime pass hs hout ht hrow E, K.startsOnce hs⟩

/-- Every rearrangement by exchanges is an execution but for time. -/
theorem Placed.swaps (Ex : ExecutionButTime code hw out device clearance dom0 t0 img x)
    (h0 : ∀ i d d', x.event i ≠ some (.spawn d 0 d')) (ht : ∀ d r, (t0 d).msg r = none)
    (hrow : hw.dmaCoherent = true ∨ hw.persistAtomic8 = true) 
    {a b : List ((placesB x out dur).State × Option (placesB x out dur).Label)}
    (h : Swaps (placesB x out dur) a b) : ∀ z, Placed x z a.reverse →
      ExecutionButTime code hw out device clearance dom0 t0 img z → StartsOnce z →
      ∃ z', Placed x z' b.reverse ∧ ExecutionButTime code hw out device clearance dom0 t0 img z' ∧ StartsOnce z' := by
  induction h with
  | refl a => exact fun z h1 h2 h3 => ⟨z, h1, h2, h3⟩
  | trans _ _ ih₁ ih₂ =>
      intro z h1 h2 h3
      obtain ⟨z', h4, h5, h6⟩ := ih₁ z h1 h2 h3
      exact ih₂ z' h4 h5 h6
  | swap p w y q hm ha hc =>
      intro z h1 h2 h3
      have two : ∀ w y, (p ++ w :: y :: q).reverse = q.reverse ++ y :: w :: p.reverse :=
        fun w y => by
          rw [List.reverse_append, List.reverse_cons, List.reverse_cons, List.append_assoc, List.append_assoc]; rfl
      have h1' : Placed x z (q.reverse ++ y :: w :: p.reverse) :=
        (congrArg (fun L => Placed x z L) (two w y)).mp h1
      obtain ⟨z', h4, h5, h6⟩ := h1'.step Ex h0 ht hrow rfl h2 h3 hm ha hc
      exact ⟨z', (congrArg (fun L => Placed x z' L) (two y w)).mpr h4, h5, h6⟩

/-- **The rearranged ideal run over B.** An execution with the memory guarantees, where a context is started once in a
    start and context 0 never, without a memory fault, has a rearrangement in which every unit stands in one piece and
    which is an execution again, but for time: the same events, each reading from the update it read from and citing
    the answer it cited, the visible ones in the same order, and the events of every context in the same order. -/
theorem ExecutionOfFrom.rearranged {ua0 : Nat → Nat}
    (hE : ExecutionOfFrom code hw out device clearance dom0 t0 img ua0 x) (R : Ruled out x)
    (hs : SpawnsConfined x device) (hf : ∀ i l v, x.event i ≠ some (.fault l v)) (ht : ∀ d r, (t0 d).msg r = none)
    (hrow : hw.dmaCoherent = true ∨ hw.persistAtomic8 = true) (dur : Option (Nat × Nat)) :
    ∃ (z : Execution) (L : List ((placesB x out dur).State × Option (placesB x out dur).Label)), Placed x z L ∧
      ExecutionButTime code hw out device clearance dom0 t0 img z ∧ Contiguous (placesB x out dur) L.reverse ∧
      L.filter (fun p => (placesB x out dur).visible p.2) =
        x.places.filter (fun p => (placesB x out dur).visible p.2) ∧
      ∀ c, L.filter (fun p => (placesB x out dur).actor p.2 == some c) =
        x.places.filter fun p => (placesB x out dur).actor p.2 == some c := by
  have Ex := hE.butTime
  obtain ⟨r, h1, h2⟩ := whole_contiguous placesB_tame (whole_places (dur := dur) R hf)
  obtain ⟨z, h3, h4, -⟩ := Placed.swaps Ex (fun i d d' h => hs.1 i d d' h) ht hrow h1 x
    ((congrArg (fun L => Placed x x L) (List.reverse_reverse x.places)).mpr
      (.start Ex.wf fun k e j h h' => (Ex.sourced h).named h')) Ex hs.2.1
  refine ⟨z, r.reverse, h3, h4, (congrArg (Contiguous (placesB x out dur)) (List.reverse_reverse r)).mpr h2, ?_, fun c
      => ?_⟩
  · exact back h1.shown.symm
  · exact back (h1.course c).symm

end

end Gabbro.Core.Axiomatic
