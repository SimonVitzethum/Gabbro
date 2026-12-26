module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Steps

/-
  Every point of the order a context requires was marked before (`Cast.required`): by the context itself, or by context
  0 before it started this one. So the mark happens before what requires it, also across threads.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S (CrashBetween SHb)
open Gabbro.Core.S.Ledger (How Sites Sight Book Annals howOf Quits)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {i j k n : Nat} {o : How} {μ ν : Sight} {t t' : S.Thread} {tr : S.STrace} {T : Tale} {x : List Exchange}
  {γ γ' : Nat → Tale} {L M : List Nat} {needs : Nat → List Nat}

/-- The lines keep the order of the points: context `c` relies on the points `needs c`. -/
structure Cast.Orders (Z : Cast) (needs : Nat → List Nat) : Prop where
  main : needs 0 = []
  require : ∀ {c t p on S}, Z.mem c → Spot (Z.regs c) (Z.tree c) t (.more (.require p) on) S → p ∈ marksOf t ++ needs c
  spawn : ∀ {t s x d on S}, Spot (Z.regs 0) (Z.tree 0) t (.more (.spawn s x d) on) S → needs (S.num x) ⊆ marksOf t

/-- Thread `k` marked the points `L` before step `n`, since the last crash. -/
def Marked (tr : S.STrace) (img : S.SImage) (k n : Nat) (L : List Nat) : Prop :=
  ∀ p ∈ L, ∃ j < n, tr.thread j = some k ∧ tr.op img j = some (.mark p) ∧ ¬ CrashBetween tr j n

theorem Marked.next (h : Marked tr img k n L) (h1 : ∀ s, tr[n]? ≠ some (s, .crash)) : Marked tr img k (n + 1) L :=
  fun p hp => let ⟨j, h2, h3, h4, h5⟩ := h p hp
    ⟨j, Nat.lt_succ_of_lt h2, h3, h4, S.Ledger.no_crash h5 h1⟩

/-- Another thread, which marked the points `L` before, started thread `k` before step `n`, since the last crash. -/
def Stems (tr : S.STrace) (img : S.SImage) (k n : Nat) (L : List Nat) : Prop :=
  ∃ g < n, ¬ CrashBetween tr g n ∧ (g + 1 < tr.length → tr.starts g k ∧ ∃ j, Quits tr g j ∧ Marked tr img j g L)

theorem nothing_between : ¬ CrashBetween tr n (n + 1) := fun ⟨_, _, h1, h2, _⟩ =>
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 (Nat.le_of_lt_succ h2))

theorem thread_how (hq : tr[n]? = some (s, e)) (h : howOf os e = some (k, o)) : tr.thread n = some k := by
  rw [S.STrace.thread, hq]
  cases e <;> first | (cases h; rfl) | cases h

/-- What the threads that are there marked, and relied on when they began. -/
def Cast.Pointed (Z : Cast) (needs : Nat → List Nat) (tr : S.STrace) (img : S.SImage) (n : Nat) (γ : Nat → Tale)
    (s : S.SState) : Prop :=
  ∀ k u, s.threads k = some u → Z.mem (γ k).ctx ∧ ((γ k).ctx = 0 ∨ Stems tr img k n (needs (γ k).ctx)) ∧
    ∃ x, Z.Tells (γ k) x ∧ Marked tr img k n (marksOf x)

/-- A thread is new where the lines of context 0 start its context. -/
theorem Cast.Turn.starts (O : Z.Ok img os hw Q) (h : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') {u : S.Thread}
    (h1 : s.threads j = none) (h2 : s'.threads j = some u) (ht : Z.Tells (γ k) x) :
    ∃ y a c d on S, (γ k).ctx = 0 ∧ marksOf y = [] ∧ Spot (Z.regs 0) (Z.tree 0) (x ++ y) (.more (.spawn a c d) on) S ∧
      Z.mem (S.num c) ∧ γ' j = Z.start (S.num c) := by
  obtain ⟨_, b, h3, h4, h5, _, h6⟩ := h.born j u h1 h2
  rcases h.tale with ⟨v, hv, ha⟩ | ⟨h7, _⟩
  · obtain ⟨y, h7, h8⟩ := ht.hush hv
    generalize hg : ({ γ k with line := v } : Tale) = g at ha h8
    have hc : (γ k).ctx = g.ctx := by rw [← hg]
    generalize γ' k = g' at ha
    cases ha with
    | held h1 | drop h1 | given h1 | enter h1 | leave h1 | lent h1 | noted h1 | lock _ h1 | unlock _ h1 =>
      exact (h5.not_bears h1).elim
    | map h1 | noRoom h1 | asked h1 | denied h1 | unmap h1 | send h1 | look h1 | miss h1 | wait h1 | intr h1
      | exit h1 | joined _ _ _ h1 =>
      exact absurd (h5.number h1) (by decide)
    | started m1 m2 _ h1 | refused m1 m2 _ h1 =>
      cases O.entry_one h3 m1 h4 m2 (h5.arg.symm.trans h1.arg)
      exact ⟨y, _, _, _, _, _, hc, h7, (h8 rfl).here, m1, h6⟩
  · exact absurd h5.code h7.1.2

/-- A thread stays with its context. -/
theorem Cast.Turn.ctx (h : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') : (γ' k).ctx = (γ k).ctx := by
  rcases h.tale with ⟨v, _, ha⟩ | ⟨_, _, h1⟩
  · generalize hg : ({ γ k with line := v } : Tale) = g at ha
    rw [show (γ k).ctx = g.ctx by rw [← hg]]
    generalize γ' k = g' at ha
    cases ha <;> rfl
  · rw [h1]

/-- A thread that requires a point is at that line. -/
theorem Cast.Turn.requires {p : Nat} (h : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') (hq : tr[i]? = some (s, e))
    (hop : tr.op img i = some (.require p)) (ht : Z.Tells (γ k) x) : ∃ y on S, marksOf y = [] ∧
      Spot (Z.regs (γ k).ctx) (Z.tree (γ k).ctx) (x ++ y) (.more (.require p) on) S := by
  have h1 : img.ann μ.t.rip = some (.require p) := by
    rw [S.Ledger.op_read hq h.stepped.step h.stepped.before h.stepped.how] at hop
    rw [show μ.t.rip = t.rip by rw [h.sees]; rfl]
    obtain ⟨o, h2, h3⟩ := Option.map_eq_some_iff.mp hop
    rw [h2]
    cases o <;> cases h3
    rfl
  rcases h.tale with ⟨v, hv, ha⟩ | ⟨h7, _⟩
  · obtain ⟨y, h7, h8⟩ := ht.hush hv
    generalize hg : ({ γ k with line := v } : Tale) = g at ha h8
    rw [show (γ k).ctx = g.ctx by rw [← hg]]
    generalize γ' k = g' at ha
    cases ha with
    | held h2 | drop h2 | given h2 | enter h2 | leave h2 | lent h2 | lock _ h2 | unlock _ h2 =>
      cases h1.symm.trans h2.ann
    | map h2 | noRoom h2 | asked h2 | denied h2 | unmap h2 | send h2 | look h2 | miss h2 | wait h2 | intr h2
      | exit h2 | joined _ _ _ h2
      | started _ _ _ h2 | refused _ _ _ h2 => cases h1.symm.trans h2.ann
    | noted h2 _ h3 =>
      cases h1.symm.trans h2.ann
      cases h3 with
      | more _ hx =>
        cases hx
        exact ⟨y, _, _, h7, (h8 rfl).here⟩
  · cases h1.symm.trans h7.1.1

/-- The step that starts a thread leaves its own buffer empty. -/
theorem Stepped.quits (hs : Stepped img os hw s e s' k o t t') (hq : tr[i]? = some (s, e)) {q : S.SState × S.SEv}
    (hq' : tr[i + 1]? = some q) (hs' : q.1 = s') {u : S.Thread} (h1 : s.threads j = none) (h2 : s'.threads j = some u) :
    tr.starts i j ∧ Quits tr i k := by
  obtain ⟨m, n, args, r, ps, rfl, h3⟩ := S.Ledger.calm_none hs.step hs.tame.calm h1 (by rw [h2]; exact nofun)
  cases (show ps = [] from hs.tame)
  cases congrArg Prod.fst (Option.some.inj hs.how)
  obtain ⟨u', h4, _, _, _, h5, h6⟩ := S.Ledger.step_call hs.step
  cases h4.symm.trans hs.before
  refine ⟨⟨s, k, n, args, r, [], hq, by rw [h1]; rfl, ?_⟩, by rw [S.STrace.thread, hq]; rfl, t', ?_, ?_⟩
  · rw [hq']
    show (q.1.threads j).isSome = true
    rw [hs', h2]
    rfl
  · rw [S.STrace.threadAt, hq']
    show q.1.threads k = _
    rw [hs', hs.behind]
  · have h7 := hs.behind
    rw [h5] at h7
    cases (if_pos rfl).symm.trans h7
    show (if _ then _ else t.buf ++ S.wordPendings []) = []
    rw [h6 h3]
    split <;> rfl

/-- **What the threads marked goes on along a run.** -/
theorem Cast.pointed {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState} (O : Z.Ok img os hw Q)
    (R : Z.Orders needs) (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V) :
    ∀ n ≤ tr.length, Z.Pointed needs tr img n (γ n) (V n) := by
  have first : ∀ {n γ' s'}, (∀ k u, s'.threads k = some u → k = 0) → (γ' = fun _ => Z.start 0) →
      Z.Pointed needs tr img n γ' s' := fun h1 h2 k u h3 => by
    subst h2
    exact ⟨O.main, .inl rfl, [], Z.tells_start 0, nofun⟩
  intro n
  induction n with
  | zero =>
    refine fun _ => first (fun k u hu => ?_) h.tale
    rw [h.state] at hu
    change (if k = 0 then some _ else none) = _ at hu
    split at hu
    · assumption
    · cases hu
  | succ n ih =>
    intro hn
    have ih := ih (Nat.le_of_succ_le hn)
    obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[n]? = some q := ⟨_, List.getElem?_eq_getElem hn⟩
    obtain ⟨rfl, hs, ⟨rfl, h2⟩ | ⟨he, h2⟩⟩ := Cast.went h hn hq
    · exact first (fun k u hu => crash_only hs hu) h2
    have hc : ∀ s, tr[n]? ≠ some (s, .crash) := fun s h3 => by
      cases hq.symm.trans h3
      exact he
    have stay : ∀ {k u}, (V n).threads k = some u → Z.mem (γ n k).ctx ∧
        ((γ n k).ctx = 0 ∨ Stems tr img k (n + 1) (needs (γ n k).ctx)) ∧
          ∃ x, Z.Tells (γ n k) x ∧ Marked tr img k (n + 1) (marksOf x) := fun hu => by
      obtain ⟨h3, h4, x, h5, h6⟩ := ih _ _ hu
      exact ⟨h3, h4.imp_right fun ⟨g, a1, a2, a3⟩ => ⟨g, Nat.lt_succ_of_lt a1, S.Ledger.no_crash a2 hc, a3⟩, x, h5,
        h6.next hc⟩
    rcases h2 with ⟨h2, h3⟩ | ⟨k, o, μ, ν, t, t', h2⟩
    · rw [h3]
      intro j u hu
      cases h4 : (V n).threads j with
      | some u' => exact stay h4
      | none =>
        obtain ⟨_, _, _, _, _, rfl, _⟩ := S.Ledger.calm_none hs he.calm h4 (by rw [hu]; exact nofun)
        cases h2
    · intro j u hu
      by_cases hj : j = k
      · subst hj
        obtain ⟨h3, h4, x, h5, h6⟩ := stay h2.stepped.before
        obtain ⟨y, h7, h8⟩ := h2.tells hq h5
        rw [h2.ctx]
        refine ⟨h3, h4, x ++ y, h7, fun p hp => ?_⟩
        rw [marksOf_append] at hp
        rcases List.mem_append.mp hp with hp | hp
        · exact h6 p hp
        · exact ⟨n, Nat.lt_succ_self n, thread_how hq h2.stepped.how, h8 p (mem_marksOf hp), nothing_between⟩
      · cases h4 : (V n).threads j with
        | some u' =>
          rw [(h2.others j hj u' h4).2]
          exact stay h4
        | none =>
          obtain ⟨_, _, x, h5, h6⟩ := ih _ _ h2.stepped.before
          obtain ⟨y, a, c, d, on, V, a1, a2, a3, a4, a5⟩ := h2.starts O h4 hu h5
          rw [a5]
          refine ⟨a4, .inr ⟨n, Nat.lt_succ_self n, nothing_between, fun hl => ?_⟩, [], Z.tells_start _, nofun⟩
          have hq' := List.getElem?_eq_getElem hl
          obtain ⟨b1, b2⟩ := h2.stepped.quits hq hq' (Cast.went h hl hq').1 h4 hu
          refine ⟨b1, k, b2, fun p hp => h6 p ?_⟩
          have := R.spawn a3 hp
          rwa [marksOf_append, a2, List.append_nil] at this

/-- **What a context requires happened before**, since the last crash, whichever thread marked it. -/
theorem Cast.required {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState} (O : Z.Ok img os hw Q)
    (R : Z.Orders needs) (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V) :
    S.Required tr img := fun i p hop => by
  have hi := S.Ledger.op_lt hop
  obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[i]? = some q := ⟨_, List.getElem?_eq_getElem hi⟩
  obtain ⟨rfl, hs, h1⟩ := Cast.went h hi hq
  have none : howOf os e = none → False := fun h2 => by cases (S.Ledger.op_idle hq h2).symm.trans hop
  rcases h1 with ⟨rfl, _⟩ | ⟨_, ⟨h2, _⟩ | ⟨k, o, μ, ν, t, t', h2⟩⟩
  · exact (none rfl).elim
  · exact (none h2).elim
  obtain ⟨h3, h4, x, h5, h6⟩ := Cast.pointed O R h i (Nat.le_of_lt hi) k t h2.stepped.before
  have hk := thread_how hq h2.stepped.how
  have h7 := h2.requires hq hop h5
  obtain ⟨y, on, V, h8, h9⟩ := h7
  have h10 := R.require h3 h9
  rw [marksOf_append, h8, List.append_nil] at h10
  rcases List.mem_append.mp h10 with h10 | h10
  · obtain ⟨j, a1, a2, a3, a4⟩ := h6 p h10
    exact ⟨j, a3, .po a1 a2 hk a4, a4⟩
  · rcases h4 with h4 | ⟨g, a1, a2, a3⟩
    · rw [h4, R.main] at h10
      cases h10
    · obtain ⟨b1, m, b2, b3⟩ := a3 (Nat.lt_of_le_of_lt a1 hi)
      obtain ⟨j, c1, c2, c3, c4⟩ := b3 p h10
      obtain ⟨u, b4, b5⟩ := b2.2
      refine ⟨j, c3, .trans (.po c1 c2 b2.1 c4) (.sync ⟨a1, .inr (.inr (.inr (.inr (.inl
        ⟨m, k, u, b2.1, b4, b5, b1, hk, a2⟩))))⟩), fun ⟨c, v, d1, d2, d3⟩ => ?_⟩
      rcases Nat.lt_trichotomy c g with d4 | rfl | d4
      · exact c4 ⟨c, v, d1, d4, d3⟩
      · obtain ⟨_, _, _, _, _, _, b1, _⟩ := b1
        cases d3.symm.trans b1
      · exact a2 ⟨c, v, d4, d2, d3⟩

end Gabbro.Core.Lang.M0a.OnS
