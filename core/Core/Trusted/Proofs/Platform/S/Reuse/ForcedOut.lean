module

public import Core.Trusted.Proofs.Platform.S.Reuse.Standstill

/-
  Runs in which a thread is forced out: its stores reach memory before it stands still, every stop takes effect, and
  what the stopper does once it has waited for the end comes after everything the thread did.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {img : SImage} {os : Os} {hw : SHw} {tr : STrace}

/-- What every step that is none of `R` keeps holds along the run as long as no step of `R` is taken. -/
theorem SRun.carry {s₀ t : SState} (h : SRun img os hw s₀ tr t) {P : SState → Prop} {R : SEv → Prop}
    (hP : ∀ {u v e}, P u → SStep img.code os hw u e v → ¬ R e → P v) {i : Nat} {u₀ : SState} {e₀ : SEv}
    (h0 : tr[i]? = some (u₀, e₀)) (h1 : P u₀) : ∀ {l : Nat}, i ≤ l →
      (∀ x u e, i ≤ x → x < l → tr[x]? = some (u, e) → ¬ R e) → ∀ {u e}, tr[l]? = some (u, e) → P u := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => intro _ u e h2; cases h0.symm.trans h2; exact h1
  | succ l hl ih =>
      intro h2 u e h3
      cases h4 : tr[l]? with
      | none =>
          have h5 := List.getElem?_eq_none_iff.mp h4
          rw [List.getElem?_eq_none_iff.mpr (h5.trans (Nat.le_succ l))] at h3
          cases h3
      | some q =>
          obtain ⟨v, h5, h6⟩ := h.at_ h4
          rw [h6 u e h3]
          exact hP (ih (fun x u e a b => h2 x u e a (b.trans (Nat.lt_succ_self l))) h4) h5
            (h2 l _ _ hl (Nat.lt_succ_self l) h4)

/-- **No store after the standstill.** Once a stop has taken effect on thread `j`, no buffered store of it reaches
    memory, unless the machine starts again or `j` alone is reset. -/
theorem no_store_after_standstill {t s s' : SState} {j k m d : Nat} {p : Pending}
    (h : SRun img os hw (SState.start os) tr t) (hm : tr[m]? = some (s, SEv.stopNow j k)) (hmd : m < d)
    (hd : tr[d]? = some (s', SEv.drain j p)) :
    ∃ x u e, m < x ∧ x < d ∧ tr[x]? = some (u, e) ∧ Restarts e j := by
  by_contra hn
  obtain ⟨v, h1, h2⟩ := h.at_ hm
  have h3 : Still v j True := by
    cases h1 with
    | stopNow _ _ _ _ h5 => exact ⟨_, if_pos rfl, rfl, fun _ => h5⟩
  have h4 : ∃ q, tr[m + 1]? = some q := by
    cases h4 : tr[m + 1]? with
    | some q => exact ⟨q, rfl⟩
    | none => rw [List.getElem?_eq_none_iff.mpr ((List.getElem?_eq_none_iff.mp h4).trans hmd)] at hd; cases hd
  obtain ⟨⟨u, e⟩, h4⟩ := h4
  have h5 := h.carry (R := fun e => Restarts e j) (fun a b c => b.still a c) h4 (h2 u e h4 ▸ h3) hmd
    (fun x u e a b c r => hn ⟨x, u, e, a, b, c, r⟩) hd
  obtain ⟨w, -, h6⟩ := h.at_ hd
  obtain ⟨v', h7, -⟩ := h.at_ hd
  obtain ⟨w', h8, -, h9⟩ := h5
  cases h7 with
  | drain a b =>
      cases h8.symm.trans a
      rw [h9 trivial] at b
      cases b

/-- Every stop can take effect: from every state in which it is pending the stores of the signalled thread drain and it
    stands still, whatever else the machine could do. -/
theorem stop_reachable {j k : Nat} (hjk : j ≠ k) : ∀ (n : Nat) {s : SState}, Signalled s j k n →
    ∃ tr v w, SRun img os hw s tr v ∧ (∀ q ∈ tr, ∃ p, q.2 = .drain j p) ∧ SStep img.code os hw v (.stopNow j k) w := by
  intro n
  induction n with
  | zero =>
      rintro s ⟨⟨u, h1, h2, h3⟩, h4, -⟩
      exact ⟨[], s, _, .nil s, fun q h => (by cases h), .stopNow h1 h2 h4 hjk
        (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h3))⟩
  | succ n ih =>
      rintro s ⟨⟨u, h1, h2, h3⟩, h4, h5⟩
      cases h6 : u.buf with
      | nil => exact ⟨[], s, _, .nil s, fun q h => (by cases h), .stopNow h1 h2 h4 hjk h6⟩
      | cons p rest =>
          obtain ⟨s', h7, a, b⟩ : ∃ s', SStep img.code os hw s (.drain j p) s' ∧
              s'.threads j = some { u with buf := rest } ∧ s'.stopping = s.stopping :=
            ⟨_, .drain h1 h6, if_pos rfl, rfl⟩
          have h8 : Signalled s' j k n := ⟨⟨_, a, h2, by
            rw [h6] at h3; exact Nat.le_of_succ_le_succ h3⟩, by rw [b]; exact h4, by rw [b]; exact h5⟩
          obtain ⟨tr, v, w, h9, h10, h11⟩ := ih h8
          exact ⟨_ :: tr, v, w, .cons h7 h9, fun q h => (List.mem_cons.mp h).elim (fun h => ⟨p, by rw [h]⟩) (h10 q),
            h11⟩

/-- **Every stop takes effect** under a fair scheduler, unless the machine traps or starts again first. -/
theorem stop_comes {st : Nat → SState} {lb : Nat → SEv} {j k : Nat} (h : InfRun img os hw st lb)
    (hf : Fair img os hw st lb) (hjk : j ≠ k) : ∀ (b n : Nat), Signalled (st n) j k b →
    ∃ m, n ≤ m ∧ (Restarts (lb m) j ∨ lb m = .stopNow j k ∨ ∃ k', lb m = .trap k') := by
  intro b
  induction b with
  | zero =>
      intro n hn
      by_contra hc
      have h1 : ∀ m, n ≤ m → Signalled (st m) j k 0 := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => exact hn
        | succ m hm ih =>
            rcases (h.2.1 m).signalled ih fun h => hc ⟨m, hm, Or.inl h⟩ with h2 | ⟨h2, -⟩ | h2
            · exact h2.1
            · exact absurd ⟨m, hm, Or.inr (Or.inl h2)⟩ hc
            · exact absurd ⟨m, hm, Or.inr (Or.inr h2)⟩ hc
      obtain ⟨m, h2, h3⟩ := hf.1 j (fun x => ⟨x + n, Nat.le_add_right _ _, by
        obtain ⟨⟨u, a1, a2, a3⟩, a4, -⟩ := h1 (x + n) (Nat.le_add_left _ _)
        exact ⟨_, _, .stopNow a1 a2 a4 hjk (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp a3)), rfl⟩⟩) n
      rcases h3 with h3 | h3 | h3
      · rcases (h.2.1 m).signalled (h1 m h2) fun h => hc ⟨m, h2, Or.inl h⟩ with h4 | ⟨h4, -⟩ | h4
        · exact h4.2.2 h3
        · exact hc ⟨m, h2, Or.inr (Or.inl h4)⟩
        · exact hc ⟨m, h2, Or.inr (Or.inr h4)⟩
      · exact hc ⟨m, h2, Or.inl (Or.inl h3)⟩
      · exact hc ⟨m, h2, Or.inl (Or.inr (Or.inl h3))⟩
  | succ b ih =>
      intro n hn
      by_contra hc
      have h1 : ∀ m, n ≤ m → Signalled (st m) j k (b + 1) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => exact hn
        | succ m hm ih =>
            rcases (h.2.1 m).signalled ih fun h => hc ⟨m, hm, Or.inl h⟩ with h2 | ⟨h2, -⟩ | h2
            · exact h2.1
            · exact absurd ⟨m, hm, Or.inr (Or.inl h2)⟩ hc
            · exact absurd ⟨m, hm, Or.inr (Or.inr h2)⟩ hc
      have less : ∀ m, n ≤ m → ¬ Signalled (st m) j k b := fun m hm h2 => by
        obtain ⟨x, h3, h4⟩ := ih m h2
        exact hc ⟨x, hm.trans h3, h4⟩
      obtain ⟨⟨u, a1, a2, a3⟩, a4, a5⟩ := hn
      have full : u.buf ≠ [] := fun h2 => less n (Nat.le_refl n) ⟨⟨u, a1, a2, by rw [h2]; exact Nat.zero_le _⟩, a4, a5⟩
      obtain ⟨m, p, h2, h3⟩ := hf.2.1 n j u a1 full
      rcases h3 with h3 | h3 | h3 | h3
      · rcases (h.2.1 m).signalled (h1 m h2) fun h => hc ⟨m, h2, Or.inl h⟩ with h4 | ⟨h4, -⟩ | h4
        · exact less (m + 1) (h2.trans (Nat.le_succ m)) (h4.2.1 ⟨p, h3⟩).2
        · exact hc ⟨m, h2, Or.inr (Or.inl h4)⟩
        · exact hc ⟨m, h2, Or.inr (Or.inr h4)⟩
      · exact hc ⟨m, h2, Or.inl (Or.inl h3)⟩
      · exact hc ⟨m, h2, Or.inl (Or.inr (Or.inl h3))⟩
      · obtain ⟨⟨w, b1, b2, b3⟩, b4, b5⟩ := h1 (m + 1) (h2.trans (Nat.le_succ m))
        exact less (m + 1) (h2.trans (Nat.le_succ m)) ⟨⟨w, b1, b2, by rw [h3 w b1]; exact Nat.zero_le _⟩, b4, b5⟩

/-- A call that waits for the end of a thread returns only once that thread has ended. -/
theorem awaited_ended {u v : SState} {k n r j : Nat} {args : List Nat} {ps : List Pending}
    (h : SStep img.code os hw u (.call k n args r ps) v) (ha : os.awaits n args = some j) {w : Thread}
    (hw' : u.threads j = some w) : w.done = true := by
  cases h with
  | call _ _ _ _ _ _ _ _ _ _ _ h1 =>
      have h2 := h1 j ha
      rw [hw'] at h2
      exact h2

/-- **What a program takes over from a thread it forced out it uses in happens-before.** Thread `k` signalled `j` before
    the step `i`; then it waited for the end of `j` at `w`, a join of the context `c` that `j` carries, and the machine
    neither trapped nor started again between, nor was `j` reset. Then `j` stood still between, and everything `j` did
    before that, every store of it that reached memory included, happens before every step of `k` from `w` on. -/
theorem forced_out_ordered {t s : SState} {e : SEv} {i j k w b n r c : Nat} {args : List Nat} {ps : List Pending}
    {sw : SState} (h : SRun img os hw (SState.start os) tr t) (hi : tr[i]? = some (s, e)) (hs : Signalled s j k b)
    (hw' : tr[w]? = some (sw, SEv.call k n args r ps)) (hiw : i < w) (ha : os.awaits n args = some j)
    (hr : ∀ x u e, i ≤ x → x < w → tr[x]? = some (u, e) → ¬ Restarts e j ∧ ∀ k', e ≠ .trap k')
    (hj : tr.op img w = some (.join c))
    (hc : ∀ x y, i ≤ x → x < w → tr.threadAt x j = some y → img.decl.ctxOf y.entry = some c) :
    ∃ m, i ≤ m ∧ m < w ∧ (∃ u, tr[m]? = some (u, SEv.stopNow j k)) ∧
      ∀ x l, x < m → (tr.thread x = some j ∨ ∃ u p, tr[x]? = some (u, SEv.drain j p)) → w ≤ l → tr.thread l = some k →
        ¬ CrashBetween tr x l → SHb tr img x l := by
  obtain ⟨v, h1, -⟩ := h.at_ hw'
  -- the stop took effect before the wait returned
  obtain ⟨m, u, h2, h3, h4⟩ : ∃ m u, i ≤ m ∧ m < w ∧ tr[m]? = some (u, SEv.stopNow j k) := by
    by_contra hn
    have h5 := h.carry (P := fun s => Signalled s j k b)
      (R := fun e => Restarts e j ∨ e = .stopNow j k ∨ ∃ k', e = .trap k')
      (fun a c d => by
        rcases c.signalled a fun h => d (Or.inl h) with h6 | ⟨h6, -⟩ | h6
        · exact h6.1
        · exact absurd (Or.inr (Or.inl h6)) d
        · exact absurd (Or.inr (Or.inr h6)) d) hi hs hiw.le
      (fun x u e a c d r => by
        rcases r with r | r | ⟨k', r⟩
        · exact (hr x u e a c d).1 r
        · exact hn ⟨x, u, a, c, by rw [d, r]⟩
        · exact (hr x u e a c d).2 k' r) hw'
    obtain ⟨⟨y, a1, a2, -⟩, -⟩ := h5
    exact Bool.false_ne_true (a2.symm.trans (awaited_ended h1 ha a1))
  refine ⟨m, h2, h3, ⟨u, h4⟩, fun x l h5 h6 h7 h8 h9 => ?_⟩
  obtain ⟨v', h10, -⟩ := h.at_ h4
  obtain ⟨y, h11, h12⟩ : ∃ y, u.threads j = some y ∧ j ≠ k := by
    cases h10 with
    | stopNow a _ _ b _ => exact ⟨_, a, b⟩
  have h13 : tr[m + 1]? = some (tr[m + 1]'(Nat.lt_of_le_of_lt h3 (List.getElem?_eq_some_iff.mp hw').1)) :=
    List.getElem?_eq_getElem _
  generalize tr[m + 1]'(Nat.lt_of_le_of_lt h3 (List.getElem?_eq_some_iff.mp hw').1) = z at h13
  have h14 : z.1.threads j = some (Thread.stopped y) := by
    obtain ⟨_, a1, a2⟩ := h.at_ h4
    rw [a2 _ _ h13]
    cases a1 with
    | stopNow a => cases h11.symm.trans a; exact if_pos rfl
  have h15 : y.done = false ∧ y.buf = [] := by
    cases h10 with
    | stopNow a a' _ _ b => cases h11.symm.trans a; exact ⟨a', b⟩
  have h16 : tr.threadAt m j = some y := by rw [STrace.threadAt, h4]; exact h11
  have h17 : tr.threadAt (m + 1) j = some (Thread.stopped y) := by rw [STrace.threadAt, h13]; exact h14
  have h18 : SHb tr img m w := by
    refine .sync ⟨h3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, y, Thread.stopped y, c, Or.inr (Or.inr
      ⟨u, k, h4, ?_, ?_⟩), h16, h17, h15.2, hc m y h2 h3 h16, hj, ?_⟩)))))⟩
    · rw [h11]; exact congrArg some h15.1
    · rw [h13]; exact congrArg (Option.map Thread.done) h14
    · exact fun ⟨q, sq, a, b, c⟩ => (hr q sq _ (h2.trans (Nat.le_of_lt a)) b c).1 (Or.inl rfl)
  have h19 : SHb tr img x m → SHb tr img x l := fun h20 => by
    rcases Nat.eq_or_lt_of_le h7 with rfl | h7
    · exact h20.trans h18
    · refine (h20.trans h18).trans (.po h7 ?_ h8 fun ⟨q, sq, a, b, c⟩ => h9 ⟨q, sq, (h5.trans h3).trans a, b, c⟩)
      rw [STrace.thread, hw']; rfl
  refine h19 (.sync ⟨h5, ?_⟩)
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, k, y, ⟨u, h4, h12, h11⟩, ?_, ?_⟩))))))
  · exact h6.imp id Or.inl
  · exact fun ⟨q, sq, a, b, c⟩ => h9 ⟨q, sq, a, b.trans (h3.trans_le h7), c⟩

end Gabbro.Core.S
