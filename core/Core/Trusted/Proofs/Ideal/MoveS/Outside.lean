module

public import Core.Trusted.Proofs.Ideal.MoveS.Moves

/-
  The outside keeps along the rearranged run of S what it was given (`Aligned.outsideKeeps`): whether a window is
  open is read off visible steps alone (grants, revocations, windows handed on, crashes), and those stand in the same
  order.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {img : SImage} {os : Os} {hw : SHw} {tr tr' : STrace}

/-- The places of the members a filter keeps. -/
theorem filter_select {α : Type} (V : α → Bool) : ∀ L : List α, ∃ f : Nat → Nat, (∀ m n, m < n → f m < f n) ∧
    (∀ n, (L.filter V)[n]? = L[f n]?) ∧ ∀ i x, L[i]? = some x → V x = true → ∃ n, f n = i
  | [] => ⟨id, fun _ _ h => h, fun n => by simp only [List.filter_nil, id_eq], fun i x h => by cases h⟩
  | x :: L => by
      obtain ⟨f, h1, h2, h3⟩ := filter_select V L
      cases hx : V x with
      | false =>
          refine ⟨fun n => f n + 1, fun m n h => Nat.succ_lt_succ (h1 m n h), fun n => ?_, fun i y h hy => ?_⟩
          · rw [List.filter_cons_of_neg (by rw [hx]; exact Bool.false_ne_true), h2 n]
            exact List.getElem?_cons_succ.symm
          · cases i with
            | zero => cases h; rw [hx] at hy; cases hy
            | succ i =>
                obtain ⟨n, hn⟩ := h3 i y (List.getElem?_cons_succ.symm.trans h) hy
                exact ⟨n, congrArg (· + 1) hn⟩
      | true =>
          refine ⟨fun n => match n with | 0 => 0 | n + 1 => f n + 1, fun m n h => ?_, fun n => ?_, fun i y h hy => ?_⟩
          · cases n with
            | zero => exact absurd h (Nat.not_lt_zero _)
            | succ n =>
                cases m with
                | zero => exact Nat.succ_pos _
                | succ m => exact Nat.succ_lt_succ (h1 m n (Nat.lt_of_succ_lt_succ h))
          · rw [List.filter_cons_of_pos hx]
            cases n with
            | zero => rfl
            | succ n => exact (List.getElem?_cons_succ.trans (h2 n)).trans List.getElem?_cons_succ.symm
          · cases i with
            | zero => exact ⟨0, rfl⟩
            | succ i =>
                obtain ⟨n, hn⟩ := h3 i y (List.getElem?_cons_succ.symm.trans h) hy
                exact ⟨n + 1, congrArg (· + 1) hn⟩

/-- The visible steps of the two traces stand at `f` and `f'`, in one order, with the same events. -/
structure Aligned (img : SImage) (tr tr' : STrace) (f f' : Nat → Nat) : Prop where
  mono : ∀ m n, m < n → f m < f n
  mono' : ∀ m n, m < n → f' m < f' n
  all : ∀ (i : Nat) (s : SState) (e : SEv), tr[i]? = some (s, e) → SEv.visibleB img e = true → ∃ n, f n = i
  all' : ∀ (i : Nat) (s : SState) (e : SEv), tr'[i]? = some (s, e) → SEv.visibleB img e = true → ∃ n, f' n = i
  same : ∀ (n : Nat) (s : SState) (e : SEv), tr[f n]? = some (s, e) → ∃ s' e', tr'[f' n]? = some (s', e') ∧
    SameEv (img := img) e e'
  same' : ∀ (n : Nat) (s : SState) (e : SEv), tr'[f' n]? = some (s, e) → ∃ s' e', tr[f n]? = some (s', e') ∧
    SameEv (img := img) e' e

/-- An event that is no transient run and no sample is the same one. -/
def SEv.plain : SEv → Bool
  | .spec .. | .sampled .. => false
  | _ => true

theorem SameEv.eq_of_plain {e e' : SEv} (h : SameEv (img := img) e e') (hp : e.plain = true ∨ e'.plain = true) :
    e' = e := by
  rcases h with h | ⟨_, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl, -⟩
  · exact h
  · rcases hp with h | h <;> cases h
  · rcases hp with h | h <;> cases h

variable {f f' : Nat → Nat}

theorem Aligned.lt (A : Aligned img tr tr' f f') {m n : Nat} (h : f m < f n) : m < n := by
  refine Nat.lt_of_not_le fun h' => ?_
  rcases Nat.lt_or_eq_of_le h' with h' | rfl
  · exact Nat.lt_asymm h (A.mono _ _ h')
  · exact Nat.lt_irrefl _ h

theorem Aligned.lt' (A : Aligned img tr tr' f f') {m n : Nat} (h : f' m < f' n) : m < n := by
  refine Nat.lt_of_not_le fun h' => ?_
  rcases Nat.lt_or_eq_of_le h' with h' | rfl
  · exact Nat.lt_asymm h (A.mono' _ _ h')
  · exact Nat.lt_irrefl _ h

theorem Aligned.le_mono (A : Aligned img tr tr' f f') {m n : Nat} (h : m ≤ n) : f m ≤ f n := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · exact Nat.le_of_lt (A.mono _ _ h)
  · exact Nat.le_refl _

theorem Aligned.le' (A : Aligned img tr tr' f f') {m n : Nat} (h : f' m ≤ f' n) : m ≤ n :=
  Nat.le_of_not_lt fun h' => Nat.not_lt_of_le h (A.mono' _ _ h')

/-- A visible event of the second trace that is no sample stands in the first at the same place of the visible ones. -/
theorem Aligned.back (A : Aligned img tr tr' f f') {i : Nat} {s : SState} {e : SEv} (h : tr'[i]? = some (s, e))
    (hv : SEv.visibleB img e = true) (hp : e.plain = true) : ∃ n s', f' n = i ∧ tr[f n]? = some (s', e) := by
  obtain ⟨n, rfl⟩ := A.all' i s e h hv
  obtain ⟨s', e', h1, h2⟩ := A.same' n s e h
  exact ⟨n, s', rfl, by rw [h1, h2.eq_of_plain (Or.inr hp)]⟩

theorem Aligned.forth (A : Aligned img tr tr' f f') {i : Nat} {s : SState} {e : SEv} (h : tr[i]? = some (s, e))
    (hv : SEv.visibleB img e = true) (hp : e.plain = true) : ∃ n s', f n = i ∧ tr'[f' n]? = some (s', e) := by
  obtain ⟨n, rfl⟩ := A.all i s e h hv
  obtain ⟨s', e', h1, h2⟩ := A.same n s e h
  exact ⟨n, s', rfl, by rw [h1, h2.eq_of_plain (Or.inl hp)]⟩

/-- A window stays open over steps that are no crash and no call. -/
theorem WindowOpen.later {party a i : Nat} {w : Bool} (h : WindowOpen tr img hw party a i w) :
    ∀ j, i ≤ j → (∀ (k : Nat) (s : SState), i ≤ k → k < j → tr[k]? ≠ some (s, SEv.crash)) →
      (∀ (k : Nat) (s : SState) k' n args r ps, i < k → k ≤ j → tr[k]? ≠ some (s, SEv.call k' n args r ps)) →
      WindowOpen tr img hw party a j w := by
  induction h with
  | @program w party a i g s k n args r ps base size w' h1 h2 h3 h4 h5 h6 h7 h8 =>
      intro j hj hc hs
      refine .program (h1.trans_le hj) h2 h3 h4 h5 h6 (fun ⟨d, sd, d1, d2, d3⟩ => ?_)
        fun m s' k' n' args' r' ps' m1 m2 m3 => ?_
      · rcases Nat.lt_or_ge d i with h | h
        · exact h7 ⟨d, sd, d1, h, d3⟩
        · exact hc d sd h d2 d3
      · rcases Nat.lt_or_ge i m with h | h
        · exact (hs m s' k' n' args' r' ps' h m2 m3).elim
        · exact h8 m s' k' n' args' r' ps' m1 h m3
  | @transfer w party a i g s src base size w' h0 h1 h2 h4 h5 h6 h9 h7 h8 ih =>
      intro j hj hc hs
      refine .transfer h0 (h1.trans_le hj) h2 h4 h5 h6 (fun m m1 m2 => ?_) (fun ⟨d, sd, d1, d2, d3⟩ => ?_)
        fun m s' k' n' args' r' ps' m1 m2 m3 => ?_
      · rcases Nat.lt_or_ge i m with h | h
        · exact ih i (Nat.le_of_lt h1) (Nat.le_refl _) m (Nat.le_of_lt h)
            (fun k s k1 k2 => hc k s k1 (k2.trans_le m2)) fun k s k' n args r ps k1 k2 =>
              hs k s k' n args r ps k1 (k2.trans m2)
        · exact h9 m m1 h
      · rcases Nat.lt_or_ge d i with h | h
        · exact h7 ⟨d, sd, d1, h, d3⟩
        · exact hc d sd h d2 d3
      · rcases Nat.lt_or_ge i m with h | h
        · exact (hs m s' k' n' args' r' ps' h m2 m3).elim
        · exact h8 m s' k' n' args' r' ps' m1 h m3

/-- The last visible step at or before a place. -/
theorem last_before {g : Nat → Nat} {m j : Nat} (hg : ∀ m n, m < n → g m < g n) (hm : g m ≤ j) :
    ∃ p, m ≤ p ∧ g p ≤ j ∧ j < g (p + 1) := by
  have grow : ∀ n, n ≤ g n := fun n => by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (hg n (n + 1) (Nat.lt_succ_self n)))
  have go : ∀ d p, m ≤ p → g p ≤ j → j < p + d → ∃ p, m ≤ p ∧ g p ≤ j ∧ j < g (p + 1) := by
    intro d
    induction d with
    | zero => intro p _ h1 h2; exact absurd ((grow p).trans h1) (Nat.not_le_of_lt h2)
    | succ d ih =>
        intro p h0 h1 h2
        rcases Nat.lt_or_ge j (g (p + 1)) with h | h
        · exact ⟨p, h0, h1, h⟩
        · exact ih (p + 1) (h0.trans (Nat.le_succ _)) h (by omega)
  exact go (j + 1) m (Nat.le_refl _) hm (by omega)

/-- A window that is open at a visible step is open at the same step of the other trace. -/
theorem Aligned.window (A : Aligned img tr tr' f f') {party a i : Nat} {w : Bool}
    (h : WindowOpen tr img hw party a i w) : ∀ n, f n = i → WindowOpen tr' img hw party a (f' n) w := by
  have calm : ∀ {m n}, ¬ CrashBetween tr (f m) (f n) → ¬ CrashBetween tr' (f' m) (f' n) :=
    fun {m n} hc ⟨d, sd, d1, d2, d3⟩ => by
      obtain ⟨p, s', rfl, h1⟩ := A.back d3 rfl rfl
      exact hc ⟨f p, s', A.mono _ _ (A.lt' d1), A.mono _ _ (A.lt' d2), h1⟩
  have kept : ∀ {m n party base},
      (∀ (j : Nat) (s' : SState) k' n' args' r' ps', f m < j → j ≤ f n →
        tr[j]? = some (s', SEv.call k' n' args' r' ps') → img.io.revokes n' args' ≠ some (party, base)) →
      ∀ (j : Nat) (s' : SState) k' n' args' r' ps', f' m < j → j ≤ f' n →
        tr'[j]? = some (s', SEv.call k' n' args' r' ps') → img.io.revokes n' args' ≠ some (party, base) :=
    fun {m n party base} hk j s' k' n' args' r' ps' j1 j2 j3 => by
      obtain ⟨p, s₂, rfl, h1⟩ := A.back j3 rfl rfl
      exact hk (f p) s₂ k' n' args' r' ps' (A.mono _ _ (A.lt' j1)) (A.le_mono (A.le' j2)) h1
  induction h with
  | @program w party a i g s k n args r ps base size w' h1 h2 h3 h4 h5 h6 h7 h8 =>
      rintro q rfl
      obtain ⟨m, s', rfl, h9⟩ := A.forth h2 rfl rfl
      exact .program (A.mono' _ _ (A.lt h1)) h9 h3 h4 h5 h6 (calm h7) (kept h8)
  | @transfer w party a i g s src base size w' h0 h1 h2 h4 h5 h6 h9 h7 h8 ih =>
      rintro q rfl
      obtain ⟨m, s', rfl, h10⟩ := A.forth h2 rfl rfl
      have hmq := A.lt h1
      refine .transfer h0 (A.mono' _ _ hmq) h10 h4 h5 h6 (fun j j1 j2 => ?_) (calm h7) (kept h8)
      obtain ⟨p, p1, p2, p3⟩ := last_before A.mono' j1
      have p4 : p ≤ q := A.le' (p2.trans j2)
      have open_ := ih (f p) (A.le_mono p1) (A.le_mono p4) p rfl
      rcases Nat.lt_or_eq_of_le p2 with p5 | rfl
      · -- between two visible steps nothing opens, closes or crashes
        have p6 : p < q := A.lt' (p5.trans_le j2)
        have between : ∀ {k : Nat} {s : SState} {e : SEv}, f' p < k → k ≤ j → tr'[k]? = some (s, e) →
            SEv.visibleB img e = true → False := fun {k s e} k1 k2 k3 k4 => by
          obtain ⟨r, rfl⟩ := A.all' k s e k3 k4
          exact Nat.lt_irrefl _ ((Nat.lt_of_succ_le (Nat.succ_le_of_lt (A.lt' k1))).trans_le
            (Nat.le_of_lt_succ (A.lt' (k2.trans_lt p3))))
        refine open_.later j p2 (fun k s k1 k2 k3 => ?_) fun k s k' n args r ps k1 k2 k3 => between k1 k2 k3 rfl
        rcases Nat.lt_or_eq_of_le k1 with k1 | rfl
        · exact between k1 (Nat.le_of_lt k2) k3 rfl
        · rcases Nat.lt_or_eq_of_le p1 with p7 | rfl
          · exact calm h7 ⟨f' p, s, A.mono' _ _ p7, A.mono' _ _ p6, k3⟩
          · cases h10.symm.trans k3
      · exact open_

/-- **The outside keeps what it was given along the other trace.** -/
theorem Aligned.outsideKeeps (A : Aligned img tr tr' f f') {conf : Nat → Bool} (h : OutsideKeeps tr img hw conf) :
    OutsideKeeps tr' img hw conf := by
  refine ⟨fun i s party a v hi => ?_, fun i s party a hi => ?_⟩
  · obtain ⟨n, s', rfl, h1⟩ := A.back hi rfl rfl
    obtain ⟨h2, h3⟩ := h.1 _ s' party a v h1
    exact ⟨h2, fun hc => A.window (h3 hc) n rfl⟩
  · obtain ⟨n, s', rfl, h1⟩ := A.back hi rfl rfl
    obtain ⟨h2, h3⟩ := h.2 _ s' party a h1
    exact ⟨h2, fun hc => A.window (h3 hc) n rfl⟩

/-- Two traces whose visible steps are the same, one by one, are aligned. -/
theorem aligned_of_same {tr tr' : STrace}
    (h : List.Forall₂ (SameS img os hw)
      ((tr.map fun p => (p.1, some (p.2, touchedWords img os p.1 p.2))).filter fun x => (implS img os hw).visible x.2)
      ((tr'.map fun p => (p.1, some (p.2, touchedWords img os p.1 p.2))).filter fun x =>
        (implS img os hw).visible x.2)) : ∃ f f', Aligned img tr tr' f f' := by
  obtain ⟨f, f1, f2, f3⟩ := filter_select (fun x : Placed => (implS img os hw).visible x.2)
    (tr.map fun p => (p.1, some (p.2, touchedWords img os p.1 p.2)))
  obtain ⟨g, g1, g2, g3⟩ := filter_select (fun x : Placed => (implS img os hw).visible x.2)
    (tr'.map fun p => (p.1, some (p.2, touchedWords img os p.1 p.2)))
  obtain ⟨hl, hs⟩ := List.forall₂_iff_get.mp h
  have ev : ∀ {x y : Placed}, SameS img os hw x y → ∀ {s s' : SState} {e e' : SEv} {ws ws'}, x = (s, some (e, ws)) →
      y = (s', some (e', ws')) → SameEv (img := img) e e' := by
    rintro x y (rfl | ⟨s₁, e₁, w₁, s₂, e₂, w₂, rfl, rfl, h1, -⟩) s s' e e' ws ws' h2 h3
    · cases h2.symm.trans h3; exact Or.inl rfl
    · cases h2; cases h3; exact h1
  refine ⟨f, g, f1, g1, fun i s e h1 h2 => f3 i (s, some (e, touchedWords img os s e))
      (by rw [List.getElem?_map, h1]; rfl) h2,
    fun i s e h1 h2 => g3 i (s, some (e, touchedWords img os s e)) (by rw [List.getElem?_map, h1]; rfl) h2, fun n s e
        h1 => ?_, fun n s e h1 => ?_⟩
  · have h2 := (f2 n).trans (show _ = some (s, some (e, touchedWords img os s e)) by rw [List.getElem?_map, h1]; rfl)
    obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.mp h2
    have h5 := (g2 n).symm.trans (List.getElem?_eq_getElem (hl ▸ h3))
    rw [List.getElem?_map] at h5
    obtain ⟨⟨s', e'⟩, h6, h7⟩ := Option.map_eq_some_iff.mp h5
    exact ⟨s', e', h6, ev (hs n h3 (hl ▸ h3)) h4 h7.symm⟩
  · have h2 := (g2 n).trans (show _ = some (s, some (e, touchedWords img os s e)) by rw [List.getElem?_map, h1]; rfl)
    obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.mp h2
    have h5 := (f2 n).symm.trans (List.getElem?_eq_getElem (hl.symm ▸ h3))
    rw [List.getElem?_map] at h5
    obtain ⟨⟨s', e'⟩, h6, h7⟩ := Option.map_eq_some_iff.mp h5
    exact ⟨s', e', h6, ev (hs n (hl.symm ▸ h3) h3) h7.symm h4⟩

end Gabbro.Core.S
