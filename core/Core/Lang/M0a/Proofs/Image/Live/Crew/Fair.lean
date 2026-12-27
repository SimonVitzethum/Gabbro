module

public import Core.Lang.M0a.Proofs.Image.Compare.Follow
public import Core.Lang.M0a.Proofs.Image.Live.Crew.Reached
public import Core.Trusted.Proofs.Platform.Unwired

/-
  The legs on S that follow runs without end, for a text whose threads come to their end (`Going`): from every state the
  run can go on until a given thread ends (`Going.continues`), and under a fair scheduler it does (`Going.progresses`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {Γ : Type} {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {G : Trail Γ} {tag : Γ → Nat}
  {R : Rates Γ} {S : Nat → Sight} {D : Nat → Deal} {B : Book} {s s' : SState} {e : SEv} {k j : Nat} {g : Γ}
  {st : Nat → SState} {lb : Nat → SEv}

/-- A thread that runs before a tame step and not behind it makes the call that ends it. -/
theorem last_call (hs : SStep img.code os hw s e s') (he : Tame e) (h : Up s k) (h1 : ¬ Up s' k) :
    ∃ n args r, e = .call k n args r [] ∧ os.exits n = true := by
  obtain ⟨t, h2, h3⟩ := h
  obtain ⟨t', h4, _, h5 | ⟨n, args, r, ps, rfl, h5, _⟩⟩ := calm_thread hs he.calm h2
  · exact absurd ⟨t', h4, h5.trans h3⟩ h1
  · obtain rfl : ps = [] := he
    exact ⟨n, args, r, rfl, h5⟩

/-- And so does one that runs before a tame run and not behind it. -/
theorem last_call_run (hr : SRun img os hw s tr s') (he : ∀ q ∈ tr, Tame q.2) (h : Up s k) (h1 : ¬ Up s' k) :
    ∃ (i : Nat) (u : SState) (n : Nat) (args : List Nat) (r : Nat), tr[i]? = some (u, .call k n args r []) ∧
      os.exits n = true := by
  induction hr with
  | nil => exact absurd h h1
  | @cons s v _ e rest h2 _ ih =>
    by_cases h3 : Up v k
    · obtain ⟨i, u, n, args, r, h4, h5⟩ := ih (fun q hq => he q (List.mem_cons_of_mem _ hq)) h3 h1
      exact ⟨i + 1, u, n, args, r, h4, h5⟩
    · obtain ⟨n, args, r, rfl, h4⟩ := last_call h2 (he _ List.mem_cons_self) h h3
      exact ⟨0, s, n, args, r, rfl, h4⟩

/-- **From every state a thread that runs can go on to its end.** -/
theorem Going.continues (H : Going img os hw W G tag g) : Continues img os hw := by
  intro tr s k t h1 h2 h3 h4 _
  obtain ⟨R, S, D, B, h5⟩ := H.reached h1 h2.1.2
  obtain ⟨tr', s', h6, h7, h8⟩ := H.ends h5 ⟨t, h3, h4⟩
  obtain ⟨i, u, n, args, r, h9, h10⟩ := last_call_run h6 h7 ⟨t, h3, h4⟩ h8
  have hq : ∀ q ∈ tr ++ tr', q.2 = .crash ∨ Tame q.2 := fun q hq =>
    (List.mem_append.mp hq).elim (h5.quiet q) fun h => .inr (h7 q h)
  have hi : i < tr'.length := (List.getElem?_eq_some_iff.mp h9).1
  refine .inr ⟨tr', s', tr.length + i, h6, ⟨⟨s', h1.append h6⟩, quiet_keeps hq⟩, fun q hq => ?_,
    fun jj s₀ party a v h11 => ?_, Nat.le_add_right _ _, Nat.add_lt_add_left hi _, .inl ⟨n, args, r, [], ?_,
      .inr (.inr (.inr h10))⟩⟩
  · have h11 := h7 q hq
    refine ⟨fun h => ?_, fun h => ?_, fun _ _ h => ?_, fun _ _ _ => ⟨fun h => ?_, fun _ _ _ _ _ h => ?_⟩⟩ <;>
      rw [h] at h11 <;> exact h11
  · exact (h7 _ (List.mem_of_getElem? h11)).elim
  · show Option.elim _ _ _ = _
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, h9]
    rfl

/-- The same after every run, also one behind the envelope: a run that goes on brings the thread to its last call. -/
theorem Going.goesOn (H : Going img os hw W G tag g) : GoesOn img os hw := by
  intro tr s k t h0 h1 h3 h4 _
  obtain ⟨R, S, D, B, h5⟩ := H.reached h1 h0.2
  obtain ⟨tr', s', h6, h7, h8⟩ := H.ends h5 ⟨t, h3, h4⟩
  obtain ⟨i, u, n, args, r, h9, h10⟩ := last_call_run h6 h7 ⟨t, h3, h4⟩ h8
  have hq : ∀ q ∈ tr ++ tr', q.2 = .crash ∨ Tame q.2 := fun q hq =>
    (List.mem_append.mp hq).elim (h5.quiet q) fun h => .inr (h7 q h)
  refine ⟨tr', ⟨⟨s', h1.append h6⟩, quiet_keeps hq⟩, fun q hq => ?_, tr.length + i, Nat.le_add_right _ _,
    .inl ⟨u, n, args, r, [], ?_, .inr (.inr (.inr h10))⟩⟩
  · have h11 := h7 q hq
    refine ⟨fun h => ?_, fun h => ?_, fun _ _ h => ?_, fun _ _ _ => ⟨fun h => ?_, fun _ _ _ _ _ h => ?_⟩⟩ <;>
      rw [h] at h11 <;> exact h11
  · rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, h9]

/-- The step that makes a thread act is one of the text. -/
theorem Rated.own (T : Tagged img os hw W G tag) (h : Rated tr img os hw W G tag R S D B s)
    (hs : SStep img.code os hw s e s') (he : Tame e) (h1 : e.thread = some k) : ∃ w, howOf os e = some (k, w) := by
  obtain ⟨tr', hon⟩ := Onward.some_ (s := s) (s' := s) (e := .crash) h.kept.cold nofun
  have self : ∀ {k t}, s.threads k = some t → t.done = false → (S k).t = norm t := fun h1 h2 =>
    (h.kept.sees _ hon.back.1 _ _ h1 h2).self
  cases hs with
  | flush a1 a2 _ a4 =>
    refine absurd a4 ?_
    have h2 := (h.fates T ⟨_, a1, a2⟩).1.calm.1
    rw [self a1 a2] at h2
    exact h2 _
  | wait a1 a2 a3 a4 =>
    have h2 := (h.fates T ⟨_, a1, a2⟩).2
    rw [self a1 a2] at h2
    cases (h2 a3).symm.trans a4
  | exec | call | miss => cases h1; exact ⟨_, rfl⟩
  | _ => first | exact he.elim | cases h1

/-- **Under a fair scheduler every thread comes to its end**, unless the machine crashes. -/
theorem Going.finishes (H : Going img os hw W G tag g) {st : Nat → SState} {lb : Nat → SEv}
    (hrun : InfRun img os hw st lb) (hfair : Fair img os hw st lb) {n k : Nat} {t : Thread}
    (hk : (st n).threads k = some t) (hd : t.done = false) :
    ∃ m, n ≤ m ∧ (lb m = .crash ∨ ∃ t', (st m).threads k = some t' ∧ t'.done = true) := by
  classical
  by_contra hno
  have hall : ∀ m, n ≤ m → lb m ≠ .crash ∧ ∀ t', (st m).threads k = some t' → t'.done = false := fun m hm =>
    ⟨fun h => hno ⟨m, hm, .inl h⟩, fun t' h1 => Bool.eq_false_iff.mpr fun h2 => hno ⟨m, hm, .inr ⟨t', h1, h2⟩⟩⟩
  have run : ∀ m, SRun img os hw (SState.start os) (prefixOf st lb m) (st m) := fun m => by
    induction m with
    | zero => rw [hrun.1]; exact .nil _
    | succ m ih => rw [prefixOf_succ]; exact run_snoc ih (hrun.2.1 m)
  have cold := fun m => run_cold H.home.firm (run m)
  have tame : ∀ {m R S D B}, n ≤ m → Reached (prefixOf st lb m) img os hw W G tag R S D B (st m) → Tame (lb m) :=
    fun {m R S D B} hm h => (h.tame H (tr' := []) (prefixOf_succ st lb m ▸ hrun.2.2 (m + 1))
      (prefixOf_succ st lb m ▸ cold (m + 1)) (hrun.2.1 m)).resolve_right (hall m hm).1
  have up : ∀ m, n ≤ m → Up (st m) k := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => exact ⟨t, hk, hd⟩
    | succ m hm ih =>
      obtain ⟨R, S, D, B, h⟩ := H.reached (run m) (hrun.2.2 m)
      obtain ⟨u, h1, _⟩ := ih
      obtain ⟨u', h2, _⟩ := calm_thread (hrun.2.1 m) (tame hm h).calm h1
      exact ⟨u', h2, (hall _ (Nat.le_succ_of_le hm)).2 u' h2⟩
  -- From some step on no rank changes any more.
  let A : Set (Nat → Option Ordinal.{0}) := fun f => ∃ m, n ≤ m ∧ ∃ R S D B,
    Reached (prefixOf st lb m) img os hw W G tag R S D B (st m) ∧ R.of (st m) = f
  have hA : A.Nonempty := by
    obtain ⟨R, S, D, B, h⟩ := H.reached (run n) (hrun.2.2 n)
    exact ⟨_, n, Nat.le_refl n, R, S, D, B, h, rfl⟩
  obtain ⟨_, ⟨m₀, hm₀, R₀, S₀, D₀, B₀, h₀, rfl⟩, hmin⟩ :=
    (Drops.wf (α := Ordinal.{0}) (2 ^ 64 - 1)).has_min A hA
  have same : ∀ {m} {R : Rates Γ} {S' S}, R.of (st m) = R₀.of (st m₀) → Rests R os (st m) (lb m) (st (m + 1)) S S' →
      R.of (st (m + 1)) = R₀.of (st m₀) := fun {m R S' S} h1 h2 => by
    rw [← h1]
    funext i
    by_cases h3 : Up (st m) i
    · rw [Rates.of_up h3, Rates.of_up ((h2.up i).mpr h3)]
    · rw [Rates.of_down h3, Rates.of_down fun h4 => h3 ((h2.up i).mp h4)]
  have rests : ∀ {m} {R : Rates Γ} {S D B}, m₀ ≤ m → Reached (prefixOf st lb m) img os hw W G tag R S D B (st m) →
      R.of (st m) = R₀.of (st m₀) → ∃ S' D' B',
        Reached (prefixOf st lb (m + 1)) img os hw W G tag R S' D' B' (st (m + 1)) ∧
        R.of (st (m + 1)) = R₀.of (st m₀) ∧ Rests R os (st m) (lb m) (st (m + 1)) S S' := fun {m R S D B} hm h h1 => by
    have hm' := Nat.le_trans hm₀ hm
    obtain ⟨R', S', D', B', h2, h3 | ⟨rfl, h3⟩, _⟩ := h.next H (hrun.2.1 m) (tame hm' h) <;>
      rw [← prefixOf_succ] at h2
    · exact absurd (h1 ▸ h3) (hmin _ ⟨m + 1, Nat.le_succ_of_le hm', R', S', D', B', h2, rfl⟩)
    · exact ⟨S', D', B', h2, same h1 h3, h3⟩
  obtain ⟨j, hj⟩ := h₀.rated.someone H.tagged (up m₀ hm₀)
  -- And from some step on the ripe thread comes no nearer to its next step.
  let V : Nat → Prop := fun v => ∃ m, m₀ ≤ m ∧ ∃ S D B, Reached (prefixOf st lb m) img os hw W G tag R₀ S D B (st m) ∧
    R₀.of (st m) = R₀.of (st m₀) ∧ Ripe img os W R₀ (st m) S j ∧ far R₀ (st m) S j = v
  have hV : ∃ v, V v := ⟨_, m₀, Nat.le_refl _, S₀, D₀, B₀, h₀, rfl, hj, rfl⟩
  obtain ⟨m₁, hm₁, S₁, D₁, B₁, h₁, hf₁, hj₁, hv₁⟩ := Nat.find_spec hV
  have least : ∀ {v}, V v → Nat.find hV ≤ v := fun h => Nat.find_min' hV h
  generalize Nat.find hV = v at hv₁ least
  have stands : ∀ m, m₁ ≤ m → ∃ S D B, Reached (prefixOf st lb m) img os hw W G tag R₀ S D B (st m) ∧
      R₀.of (st m) = R₀.of (st m₀) ∧ Ripe img os W R₀ (st m) S j ∧ far R₀ (st m) S j = v ∧
      (bufOf (st m) j).length = (bufOf (st m₁) j).length := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => exact ⟨S₁, D₁, B₁, h₁, hf₁, hj₁, hv₁, rfl⟩
    | succ m hm ih =>
      obtain ⟨S, D, B, h, h1, h2, h3, h4⟩ := ih
      have hm' := Nat.le_trans hm₁ hm
      obtain ⟨S', D', B', h5, h6, h7⟩ := rests hm' h h1
      obtain ⟨g1, g2, g3, _⟩ := h.rated.stays (hrun.2.1 m) (tame (Nat.le_trans hm₀ hm') h)
        (prefixOf_succ st lb m ▸ h5.rated) h7 h2
      have g4 : v ≤ far R₀ (st (m + 1)) S' j :=
        least ⟨m + 1, Nat.le_succ_of_le hm', S', D', B', h5, h6, g1, rfl⟩
      rw [← h3] at g4
      have g5 : (bufOf (st m) j).length ≤ (bufOf (st (m + 1)) j).length :=
        Nat.le_of_add_le_add_right (Nat.le_trans g4 (Nat.add_le_add_left g3 _))
      exact ⟨S', D', B', h5, h6, g1, Nat.le_antisymm (h3 ▸ Nat.add_le_add g2 g3) (h3 ▸ g4),
        (Nat.le_antisymm g2 g5).trans h4⟩
  have never : ∀ m, m₁ ≤ m → (∀ p, lb m ≠ .drain j p) ∧ (lb m).thread ≠ some j := fun m hm => by
    obtain ⟨S, D, B, h, h1, h2, h3, _⟩ := stands m hm
    have hm' := Nat.le_trans hm₁ hm
    have ht := tame (Nat.le_trans hm₀ hm') h
    obtain ⟨S', D', B', h5, h6, h7⟩ := rests hm' h h1
    obtain ⟨g1, g2, g3, g4, g5⟩ := h.rated.stays (hrun.2.1 m) ht (prefixOf_succ st lb m ▸ h5.rated) h7 h2
    have g6 : ¬ far R₀ (st (m + 1)) S' j < v := Nat.not_lt_of_le
      (least ⟨m + 1, Nat.le_succ_of_le hm', S', D', B', h5, h6, g1, rfl⟩)
    rw [← h3] at g6
    exact ⟨fun p h8 => g6 (Nat.add_lt_add_of_lt_of_le (g4 ⟨p, h8⟩) g3), fun h8 =>
      g6 (Nat.add_lt_add_of_le_of_lt g2 (g5 (h.rated.own H.tagged (hrun.2.1 m) ht h8)))⟩
  have alive : ∀ m, m₁ ≤ m → lb m ≠ .crash ∧ lb m ≠ .crashWarm := fun m hm => by
    have hm' := Nat.le_trans hm₁ hm
    obtain ⟨S, D, B, h, _⟩ := stands m hm
    have ht := tame (Nat.le_trans hm₀ hm') h
    exact ⟨(hall m (Nat.le_trans hm₀ hm')).1, fun h1 => by rw [h1] at ht; exact ht⟩
  by_cases hb : bufOf (st m₁) j = []
  · obtain ⟨m, h1, h2⟩ := hfair.1 j (fun i => by
      have h1 : m₁ ≤ max i m₁ := Nat.le_max_right _ _
      obtain ⟨S, D, B, h, _, h3, _, h4⟩ := stands _ h1
      rw [hb] at h4
      obtain ⟨e, s', h5, h6, _⟩ := h.rated.able H.home H.tagged H.host (H.room _ _ h.run h.quiet) h3
        (List.eq_nil_of_length_eq_zero h4)
      exact ⟨_, Nat.le_max_left _ _, e, s', h5, h6⟩) m₁
    rcases h2 with h2 | h2 | h2
    · exact (never m h1).2 h2
    · exact (alive m h1).1 h2
    · exact (alive m h1).2 h2
  · obtain ⟨u, h1, _⟩ := id hj₁.1
    rw [bufOf_some h1] at hb
    obtain ⟨m, p, h2, h3⟩ := hfair.2.1 m₁ j u h1 hb
    rcases h3 with h3 | h3 | h3 | h3
    · exact (never m h2).1 p h3
    · exact (alive m h2).1 h3
    · exact (alive m h2).2 h3
    · obtain ⟨_, _, _, _, _, ⟨⟨u', h4, _⟩, _⟩, _, h5⟩ := stands (m + 1) (Nat.le_succ_of_le h2)
      rw [bufOf_some h4, h3 u' h4, bufOf_some h1] at h5
      exact hb (List.eq_nil_of_length_eq_zero h5.symm)

theorem Going.progresses (H : Going img os hw W G tag g) : Progresses img os hw :=
  fun _ _ hrun _ hfair _ _ _ _ hk hd =>
    let ⟨m, h1, h2⟩ := H.finishes hrun hfair hk hd
    ⟨m, h1, h2.elim (fun h => .inr (.inr (.inr (.inl h)))) fun h => .inr (.inr (.inr (.inr (.inr h))))⟩

end Gabbro.Core.S.Ledger
