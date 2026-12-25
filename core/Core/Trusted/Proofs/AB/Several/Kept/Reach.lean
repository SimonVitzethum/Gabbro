module

public import Core.Trusted.Proofs.AB.Several.Kept.Abreast
public import Core.Trusted.Proofs.AB.Several.Next.Walks
public import Core.Trusted.Axiomatic.FlowB

/-
  An answer a context of B found stays the last one to its question (`Thread.stay`), for the context asks no question
  twice since its last start; and what a way through its code from one start found, the thread of the context finds too,
  whatever it started with (`Thread.reach`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {t t₁ s s' v : TCtl} {tk : Nat → Option Nat}
  {evs l : List (Nat × Ev)} {q j n : Nat} {e : Ev} {st : ThreadStage} {m z : Reg}

/-- The context can go on to the index `n`, and there `j` is the last answer it took to the question `q`. -/
def KeepsAnswer (x : Execution) (code : Code) (hw : Hw) (c : Ctx) (q j n : Nat) (s : TCtl) (tk : Nat → Option Nat)
    (evs : List (Nat × Ev)) : Prop :=
  ∃ v tk' r, TakenVisitsB x code hw c s tk evs v tk' r ∧ (∀ p ∈ r, n ≤ p.1) ∧ (∀ p ∈ evs, p ∉ r → p.1 < n) ∧
    tk' q = some j

/-- Where the context looks for an answer it knows none. -/
def Unasked (x : Execution) (code : Code) (hw : Hw) (c : Ctx) (s : TCtl) (tk : Nat → Option Nat)
    (evs : List (Nat × Ev)) : Prop :=
  ∀ v tk' r m z, TakenVisitsB x code hw c s tk evs v tk' r → v.owed = none → code.instr v.pc = some (.take m z) →
    tk' (v.reg z) = none

/-- One event first. -/
theorem KeepsAnswer.cons {i : Nat} (hi : i < n) {tk₁ : Nat → Option Nat}
    (h : ∀ v tk' r, TakenVisitsB x code hw c s' tk₁ evs v tk' r → TakenVisitsB x code hw c s tk ((i, e) :: evs) v tk' r)
    (hk : KeepsAnswer x code hw c q j n s' tk₁ evs) : KeepsAnswer x code hw c q j n s tk ((i, e) :: evs) := by
  obtain ⟨v, tk', r, h1, h2, h3, h4⟩ := hk
  refine ⟨v, tk', r, h _ _ _ h1, h2, fun p hp hn => ?_, h4⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hi
  · exact h3 p hp hn

/-- No event before `n` is left. -/
theorem KeepsAnswer.far {i : Nat} (ht : Thread x code hw c s ((i, e) :: evs)) (hi : ¬ i < n)
    (hs : ((i, e) :: evs).Pairwise fun p q => p.1 < q.1) (hq : tk q = some j) :
    KeepsAnswer x code hw c q j n s tk ((i, e) :: evs) := by
  refine ⟨s, tk, _, .here ht, fun p hp => ?_, fun p hp hn => absurd hp hn, hq⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact Nat.not_lt.mp hi
  · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.not_lt.mp hi) ((List.pairwise_cons.mp hs).1 p hp))

/-- A list in the order of the indices falls into what is before an index and the rest. -/
theorem sorted_cut (n : Nat) (h : l.Pairwise fun p q => p.1 < q.1) :
    ∃ a b, l = a ++ b ∧ (∀ p ∈ a, p.1 < n) ∧ ∀ p ∈ b, n ≤ p.1 := by
  induction l with
  | nil => exact ⟨[], [], rfl, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | cons p l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    by_cases hp : p.1 < n
    · obtain ⟨a, b, rfl, h3, h4⟩ := ih h2
      refine ⟨p :: a, b, rfl, fun q hq => ?_, h4⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hp
      · exact h3 q hq
    · refine ⟨[], p :: l, rfl, fun _ h => absurd h List.not_mem_nil, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Nat.not_lt.mp hp
      · exact Nat.le_trans (Nat.not_lt.mp hp) (Nat.le_of_lt (h1 q hq))

/-- A context that ended before `n` stays ended up to there. -/
theorem KeepsAnswer.ended {i dm : Nat} {E : List (Nat × Ev)} (hi : i < n) (h1 : s.owed = none)
    (h2 : code.instr s.pc = some .stop) (h3 : x.DomainAt c i dm) (h4 : Ended x hw c dm i s E)
    (hs : evs.Pairwise fun p q => p.1 < q.1) (h5 : ∀ p ∈ evs, p.1 < n → p ∈ E) (hq : tk q = some j) :
    KeepsAnswer x code hw c q j n s tk ((i, .endCtx c (s.atJoin code.joinAt).ctlLab) :: evs) := by
  obtain ⟨a, b, rfl, h6, h7⟩ := sorted_cut n hs
  have h8 : ∀ p ∈ a, p ∈ E := fun p hp => h5 p (List.mem_append_left _ hp) (h6 p hp)
  refine ⟨s, tk, b, .ended dm h1 h2 h3 ⟨fun p hp => h4.1 p (h8 p hp), fun p hp r hr => h4.2.1 p (h8 p hp) r (h8 r hr),
    fun p hp r hr => h4.2.2 p (h8 p hp) r (h8 r hr)⟩, h7, fun p hp hn => ?_, hq⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hi
  · exact h6 p ((List.mem_append.mp hp).resolve_right hn)

/-- Only a look changes what the context knows, where the text reads no clock. -/
theorem taken_keeps (hth : ∀ pc i, code.instr pc = some i → i.Threaded) {ins : Instr}
    (h1 : s.owed = none) (h2 : code.instr s.pc = some ins)
    (h3 : Silent x hw.hash c (nextIndex x evs) (s.atJoin code.joinAt) ins s')
    (h4 : Thread x code hw c s evs) (hU : Unasked x code hw c s tk evs) (hq : tk q = some j) :
    takenStepB x tk ins s s' q = some j := by
  have h5 := hth _ _ h2
  cases ins <;> first | exact hq | exact h5.elim | skip
  rename_i m z
  refine (ite_eq_right fun h => ?_).trans hq
  have := hU _ _ _ _ _ (.here h4) h1 h2
  rw [← h, hq] at this
  cases this

/-- **An answer found stays the last one to its question**, up to the next crash. -/
theorem Thread.stay (hth : ∀ pc i, code.instr pc = some i → i.Threaded) (hst : hw.stableHw = true)
    (h : Thread x code hw c s evs) : ∀ {tk : Nat → Option Nat}, Unasked x code hw c s tk evs → tk q = some j →
      evs.Pairwise (fun p q => p.1 < q.1) → (∀ p ∈ evs, p.2.Shared) → (∀ p ∈ evs, p.1 < n → p.2 ≠ .crash) →
        KeepsAnswer x code hw c q j n s tk evs := by
  induction h with
  | done s =>
    intro tk _ hq _ _ _
    exact ⟨s, tk, [], .here (.done s), fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil, hq⟩
  | silent dm w h1 h2 h3 h4 h5 h6 h7 ih =>
    intro tk hU hq hs hS hn
    obtain ⟨v, tk', r, g1, g⟩ := ih (fun v tk' r m z g => hU v tk' r m z (.silent dm w h1 h2 h3 h4 h5 rfl g))
      (taken_keeps hth h1 h2 h3 (.silent dm w h1 h2 h3 h4 h5 h6 h7) hU hq) hs hS hn
    exact ⟨v, tk', r, .silent dm w h1 h2 h3 h4 h5 rfl g1, g⟩
  | @emit t t' ins i e evs dm w h1 h2 h3 h4 h5 h6 ih =>
    intro tk hU hq hs hS hn
    by_cases hi : i < n
    · have h7 : takenStepB x tk ins t t' = tk := by
        have h9 := hth _ _ h2
        cases h3 <;> first | rfl | exact h9.elim
      have h8 := ih (tk := takenStepB x tk ins t t') (fun v tk' r m z g => hU v tk' r m z
        (.emit dm w h1 h2 h3 h4 h5 rfl g)) (by rw [h7]; exact hq) (List.pairwise_cons.mp hs).2
        (fun p hp => hS p (List.mem_cons_of_mem _ hp)) fun p hp => hn p (List.mem_cons_of_mem _ hp)
      exact h8.cons hi fun _ _ _ g => .emit dm w h1 h2 h3 h4 h5 rfl g
    · exact .far (.emit dm w h1 h2 h3 h4 h5 h6) hi hs hq
  | tick h1 h2 h3 ih =>
    intro tk hU hq hs hS hn
    rename_i i evs
    by_cases hi : i < n
    · exact (ih (fun v tk' r m z g => hU v tk' r m z (.tick h1 h2 g)) hq (List.pairwise_cons.mp hs).2
        (fun p hp => hS p (List.mem_cons_of_mem _ hp)) fun p hp => hn p (List.mem_cons_of_mem _ hp)).cons hi
          fun _ _ _ g => .tick h1 h2 g
    · exact .far (.tick h1 h2 h3) hi hs hq
  | touch h1 h2 h3 ih =>
    intro tk hU hq hs hS hn
    rename_i i evs
    by_cases hi : i < n
    · exact (ih (fun v tk' r m z g => hU v tk' r m z (.touch h1 h2 g)) hq (List.pairwise_cons.mp hs).2
        (fun p hp => hS p (List.mem_cons_of_mem _ hp)) fun p hp => hn p (List.mem_cons_of_mem _ hp)).cons hi
          fun _ _ _ g => .touch h1 h2 g
    · exact .far (.touch h1 h2 h3) hi hs hq
  | @spec s i pc k w ds sc evs dm h1 h2 h3 h4 h5 h6 ih =>
    intro tk hU hq hs hS hn
    by_cases hi : i < n
    · have h7 := h5.resolve_right fun h => by rw [hst] at h; cases h.1
      exact (ih (fun v tk' r m z g => hU v tk' r m z (.spec dm h1 h2 h3 h7 g)) hq (List.pairwise_cons.mp hs).2
        (fun p hp => hS p (List.mem_cons_of_mem _ hp)) fun p hp => hn p (List.mem_cons_of_mem _ hp)).cons hi
          fun _ _ _ g => .spec dm h1 h2 h3 h7 g
    · exact .far (.spec dm h1 h2 h3 h4 h5 h6) hi hs hq
  | answer h1 ih =>
    intro tk hU hq hs hS hn
    rename_i i _ evs
    by_cases hi : i < n
    · exact (ih (fun v tk' r m z g => hU v tk' r m z (.answer g)) hq (List.pairwise_cons.mp hs).2
        (fun p hp => hS p (List.mem_cons_of_mem _ hp)) fun p hp => hn p (List.mem_cons_of_mem _ hp)).cons hi
          fun _ _ _ g => .answer g
    · exact .far (.answer h1) hi hs hq
  | stop dm h1 h2 h3 h4 =>
    intro tk hU hq hs hS hn
    rename_i i evs
    by_cases hi : i < n
    · exact .ended hi h1 h2 h3 h4 (List.pairwise_cons.mp hs).2 (fun p hp _ => hp) hq
    · exact .far (.stop dm h1 h2 h3 h4) hi hs hq
  | @stopCrash t t' i k evs rest dm h1 h2 h3 h4 h5 h6 =>
    intro tk hU hq hs hS hn
    by_cases hi : i < n
    · refine .ended hi h1 h2 h3 h4 (List.pairwise_cons.mp hs).2 (fun p hp hp' => ?_) hq
      have h7 : ¬ k < n := fun h => hn (k, .crash) (List.mem_cons_of_mem _ (List.mem_append_right _
        List.mem_cons_self)) h rfl
      refine (List.mem_append.mp hp).resolve_right fun h => ?_
      rcases List.mem_cons.mp h with rfl | h
      · exact h7 hp'
      · exact h7 (Nat.lt_trans ((List.pairwise_cons.mp (List.pairwise_append.mp (List.pairwise_cons.mp hs).2).2.1).1
          p h) hp')
    · exact .far (.stopCrash dm h1 h2 h3 h4 h5 h6) hi hs hq
  | crash h1 h2 =>
    intro tk hU hq hs hS hn
    rename_i i evs _
    exact .far (.crash h1 h2) (fun hi => hn _ List.mem_cons_self hi rfl) hs hq
  | glitch | glitchPc | undSet | crashWarm | resetDev => exact fun _ _ _ hS _ => (hS _ List.mem_cons_self).elim
  | stopResetDev | stopCrashWarm => exact fun _ _ _ hS _ => (hS _ (List.mem_cons_of_mem _ (List.mem_append_right _
      List.mem_cons_self))).elim

/-! What an event says of the stage of the context. -/

theorem ThreadGo.ticks {i d : Nat} {a : Bool} (h : ThreadGo x code hw c i (.run t) e st) (he : e = .tick c d a) :
    ∃ p, t.owed = some p ∧ p.ticked = false ∧ st = .run { t with owed := some { p with ticked := true } } := by
  cases h with
  | tick _ p h1 h2 => exact ⟨p, h1, h2, rfl⟩
  | emit _ _ _ _ _ _ _ h => subst he; cases h
  | _ => cases he

theorem ThreadGo.touches {i a b : Nat} (h : ThreadGo x code hw c i (.run t) e st) (he : e = .touch c a b) :
    ∃ p, t.owed = some p ∧ p.ticked = true ∧ st = .run { t with owed := none } := by
  cases h with
  | touch _ p h1 h2 => exact ⟨p, h1, h2, rfl⟩
  | emit _ _ _ _ _ _ _ h => subst he; cases h
  | _ => cases he

theorem ThreadGo.specs {i pc k a b d : Nat} {sc : List TChoice} (h : ThreadGo x code hw c i (.run t) e st)
    (he : e = .spec c pc k a b sc d) : t.owed = none ∧ st = .run t := by
  cases h with
  | spec _ _ _ _ _ _ _ h1 => exact ⟨h1, rfl⟩
  | emit _ _ _ _ _ _ _ h => subst he; cases h
  | _ => cases he

theorem ThreadGo.ends {i a : Nat} (h : ThreadGo x code hw c i (.run t) e st) (he : e = .endCtx c a) :
    t.owed = none ∧ ∃ a b d, st = .over a b d := by
  cases h with
  | stop _ _ h1 => exact ⟨h1, _, _, _, rfl⟩
  | emit _ _ _ _ _ _ _ h => subst he; cases h
  | _ => cases he

theorem ThreadGo.emits {i : Nat} {dur : Instr → Nat} {ins : Instr} {r r' : TCtl}
    (h : ThreadGo x code hw c i (.run t) e st) (he : Emits x hw dur c i r ins e r') : t.owed = none ∧
      ∃ ins' t' dur' p, code.instr t.pc = some ins' ∧ Emits x hw dur' c i (t.atJoin code.joinAt) ins' e t' ∧
        st = .run { t' with owed := some p } ∧ p.ticked = false := by
  cases h with
  | emit _ _ _ _ _ h1 h2 h3 => exact ⟨h1, _, _, _, _, h2, h3, rfl, rfl⟩
  | _ => cases he

end Gabbro.Core.Axiomatic
