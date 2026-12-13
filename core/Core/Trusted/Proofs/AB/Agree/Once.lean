module

public import Core.Trusted.Proofs.AB.Agree.Simple

/-
  A and B agree on asking a question and spawning a context: in a run of A a started context stays started
  until a crash, and A spawns only a context not started, so between two spawns of one context of the
  reading lies a crash; A asks a question only when no question of the same context to the same question
  is still unanswered, so between two asks of one context to one question of the reading lies an answer
  to it or a crash. Context `0` is started at every point, so it is never spawned.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

theorem apply_asked_mono (s : State) (r : Step) (hr : r ≠ .crash) {q : Nat} (h : q ∈ s.asked) :
    q ∈ (Step.apply s r).asked := by
  cases r <;> first | exact h | exact List.mem_append_left _ h | exact absurd rfl hr

/-- A property that every step but a crash keeps holds from `a` on while no crash comes. -/
theorem keeps_until_crash (s₀ : State) (run : Run) (P : State → Prop)
    (hP : ∀ s r, r ≠ .crash → P s → P (Step.apply s r)) {a : Nat} (h : P (s₀.after (run.take a))) :
    ∀ k, a + k ≤ run.length → (∀ m, a ≤ m → m < a + k → run[m]? ≠ some .crash) →
      P (s₀.after (run.take (a + k))) := by
  intro k
  induction k with
  | zero => exact fun _ _ => h
  | succ k ih =>
    intro hk hnc
    rw [← Nat.add_assoc, after_succ _ run (by omega)]
    refine hP _ _ (fun hc => hnc (a + k) (by omega) (by omega) ?_) (ih (by omega) fun m h1 h2 => hnc m h1 (by omega))
    rw [List.getElem?_eq_getElem (by omega), hc]

/-- Two events of the reading that some steps of A between them cannot reach without a crash have a crash
    between them. -/
theorem crash_between_of {dom : Ctx → Domain} {run : Run} {i j : Nat} (hij : i < j)
    (hi : ((readRun (State.empty dom dR) [] run)[i]?).isSome = true)
    (hj : ((readRun (State.empty dom dR) [] run)[j]?).isSome = true)
    (hc : ∃ k, i < k ∧ k < j ∧ run[k]? = some .crash) : (readX dom dR run).CrashBetween i j := by
  obtain ⟨k, h1, h2, h3⟩ := hc
  obtain ⟨hk, hrk⟩ := List.getElem?_eq_some_iff.mp h3
  have hk3 : (readRun (State.empty dom dR) [] run)[k]? = some .crash := by
    rw [readRun_get _ run k hk, hrk]
    rfl
  exact ⟨k, hk3, hb_to_crash h1 hi hk3, hb_from_crash h2 hk3 hj⟩

/-- The step is an ask of context `c` to question `q`. -/
def askPred (c : Ctx) (q : Nat) : Step → Bool
  | .ask c' q' => c' == c && q' == q
  | _ => false

/-- The step is a receipt of context `c` to question `q`. -/
def recvPred (c : Ctx) (q : Nat) : Step → Bool
  | .recv c' m => c' == c && m.qid == q
  | _ => false

theorem askedBy_count_apply {s : State} {r : Step} (hr : r ≠ .crash) (c : Ctx) (q : Nat) :
    ((Step.apply s r).askedBy).count (c, q) =
      s.askedBy.count (c, q) + (if askPred c q r then 1 else 0) := by
  cases r <;> first | exact absurd rfl hr | simp [Step.apply, askPred, List.count_append, Prod.mk.injEq]

theorem received_countP_apply {s : State} {r : Step} (hr : r ≠ .crash) (c : Ctx) (q : Nat) :
    ((Step.apply s r).received).countP (fun p => p.1 == c && p.2.qid == q) =
      s.received.countP (fun p => p.1 == c && p.2.qid == q) + (if recvPred c q r then 1 else 0) := by
  cases r <;> first | exact absurd rfl hr | simp [Step.apply, recvPred, List.countP_append]

/-- The counts of asks and receipts of one context and question over a crash-free stretch of a run. -/
theorem counts_segment {s₀ : State} {run : Run} {a : Nat} (c : Ctx) (q : Nat) :
    ∀ k, a + k ≤ run.length → (∀ m, a ≤ m → m < a + k → run[m]? ≠ some .crash) →
      (((s₀.after (run.take (a + k))).askedBy).count (c, q) =
        ((s₀.after (run.take a)).askedBy).count (c, q) +
          ((List.range k).filterMap (fun t => run[a + t]?)).countP (askPred c q)) ∧
      (((s₀.after (run.take (a + k))).received).countP (fun p => p.1 == c && p.2.qid == q) =
        ((s₀.after (run.take a)).received).countP (fun p => p.1 == c && p.2.qid == q) +
          ((List.range k).filterMap (fun t => run[a + t]?)).countP (recvPred c q)) := by
  intro k
  induction k with
  | zero => intro _ _; simp
  | succ k ih =>
    intro hk hnc
    obtain ⟨hA, hR⟩ := ih (by omega) (fun m h1 h2 => hnc m h1 (by omega))
    have hne : run[a + k] ≠ .crash := by
      have h1 := hnc (a + k) (by omega) (by omega)
      rw [List.getElem?_eq_getElem (by omega)] at h1
      exact fun hc => h1 (by rw [hc])
    have hsucc : a + (k + 1) = a + k + 1 := by omega
    rw [hsucc, after_succ _ run (by omega)]
    have hseg : (List.range (k + 1)).filterMap (fun t => run[a + t]?) =
        (List.range k).filterMap (fun t => run[a + t]?) ++ [run[a + k]] := by
      rw [List.range_succ, List.filterMap_append, List.getElem?_eq_getElem (by omega)]
      simp
    rw [hseg, List.countP_append, List.countP_append]
    constructor
    · rw [askedBy_count_apply hne c q, hA]
      simp only [List.countP_cons, List.countP_nil]
      omega
    · rw [received_countP_apply hne c q, hR]
      simp only [List.countP_cons, List.countP_nil]
      omega

theorem hb_lt_readX {dom : Ctx → Domain} {run : Run} {a b : Nat} (h : Hb (readX dom dR run) a b) :
    a < b := by
  induction h with
  | po hp => exact hp.1
  | sw hs =>
    rcases hs with h | hs | h | h | h
    · exact h.2.2.2.2.2.2.2.2
    · exact hs.1
    · obtain ⟨_, _, _, _, h, _⟩ := h
      exact h
    · obtain ⟨_, _, _, h⟩ := h
      exact h
    · exact h.1
  | trans _ _ h1 h2 => omega

/-- Between two asks of one context to one question of the reading of a run with answer provenance
    lies an answer to the question with no crash between the first ask and the answer, or a crash. -/
theorem ask_recv_or_crash {dom : Ctx → Domain} {run : Run} (h : AskProvenance (State.empty dom dR) run)
    {i j : Nat} {c : Ctx} {q : Nat} (hi : (readX dom dR run).event i = some (.ask c q))
    (hj : (readX dom dR run).event j = some (.ask c q)) (hij : i < j) :
    (∃ r m, (readX dom dR run).event r = some (.recv c m) ∧ m.qid = q ∧
      Hb (readX dom dR run) i r ∧ Hb (readX dom dR run) r j ∧
        ¬ (readX dom dR run).CrashBetween i r) ∨
    (readX dom dR run).CrashBetween i j := by
  obtain ⟨hki, hsi⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
  obtain ⟨hkj, hsj⟩ := reading_at (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
  have hri : run[i] = .ask c q := by
    revert hsi
    generalize run[i] = r
    intro hsi
    cases r <;> cases hsi
    rfl
  have hrj : run[j] = .ask c q := by
    revert hsj
    generalize run[j] = r
    intro hsj
    cases r <;> cases hsj
    rfl
  have hiS : ((readRun (State.empty dom dR) [] run)[i]?).isSome = true := by
    rw [show (readRun (State.empty dom dR) [] run)[i]? = _ from hi]
    rfl
  have hjS : ((readRun (State.empty dom dR) [] run)[j]?).isSome = true := by
    rw [show (readRun (State.empty dom dR) [] run)[j]? = _ from hj]
    rfl
  by_cases hc : ∃ k, i < k ∧ k < j ∧ run[k]? = some .crash
  · exact Or.inr (crash_between_of hij hiS hjS hc)
  · left
    have hnc : ∀ m, i ≤ m → m < j → run[m]? ≠ some .crash := by
      intro m hm1 hm2 hm3
      rcases Nat.eq_or_gt_of_le hm1 with hmm | hmm
      · subst hmm
        rw [List.getElem?_eq_getElem (by omega), hri] at hm3
        cases hm3
      · exact hc ⟨m, hmm, hm2, hm3⟩
    obtain ⟨hA, hR⟩ := counts_segment (s₀ := State.empty dom dR) (run := run) (a := i) c q (j - i)
      (by omega) (fun m h1 h2 => hnc m h1 (by omega))
    rw [show i + (j - i) = j by omega] at hA hR
    have hapi := allSteps_at h hki
    rw [hri] at hapi
    change (((State.empty dom dR).after (run.take i)).askedBy).count (c, q) ≤
      (((State.empty dom dR).after (run.take i)).received).countP
        (fun p => p.1 == c && p.2.qid == q) at hapi
    have hapj := allSteps_at h hkj
    rw [hrj] at hapj
    change (((State.empty dom dR).after (run.take j)).askedBy).count (c, q) ≤
      (((State.empty dom dR).after (run.take j)).received).countP
        (fun p => p.1 == c && p.2.qid == q) at hapj
    set seg := (List.range (j - i)).filterMap (fun t => run[i + t]?) with hsegdef
    have hmem : Step.ask c q ∈ seg := by
      rw [hsegdef, List.mem_filterMap]
      exact ⟨0, by simp [hij], by rw [List.getElem?_eq_getElem (by omega), hri]⟩
    have asksPos : 1 ≤ seg.countP (askPred c q) := by
      rw [List.countP_eq_length_filter]
      have h1 : Step.ask c q ∈ seg.filter (askPred c q) := List.mem_filter.mpr ⟨hmem, by simp [askPred]⟩
      exact List.length_pos_of_mem h1
    have recvsPos : 1 ≤ seg.countP (recvPred c q) := by
      by_contra hcon
      push_neg at hcon
      omega
    obtain ⟨st, hstmem, hstpred⟩ : ∃ st ∈ seg, recvPred c q st = true := by
      by_contra hcon
      push_neg at hcon
      have hz : seg.countP (recvPred c q) = 0 := by
        rw [List.countP_eq_zero_iff]
        exact hcon
      omega
    obtain ⟨t, htmem, htrun⟩ := List.mem_filterMap.mp hstmem
    have htlt : t < j - i := List.mem_range.mp htmem
    have htne : t ≠ 0 := by
      rintro rfl
      rw [Nat.add_zero, List.getElem?_eq_getElem (by omega), hri] at htrun
      cases htrun
      simp [recvPred] at hstpred
    set r := i + t with hrdef
    have hstform : ∃ c' m, st = Step.recv c' m ∧ c' = c ∧ m.qid = q := by
      cases st with
      | recv c' m =>
        refine ⟨c', m, rfl, ?_, ?_⟩ <;> simpa [recvPred] using hstpred
      | _ => simp [recvPred] at hstpred
    obtain ⟨c', m, rfl, rfl, rfl⟩ := hstform
    have hrev : (readX dom dR run).event r = some (.recv c (toMessage m)) := by
      have h1 := reading_at_step (s₀ := State.empty dom dR) (run := run) (k := r)
        (r := Step.recv c m) htrun
      rw [show (readX dom dR run).event r =
          (readRun (State.empty dom dR) [] run)[r]? from rfl, h1]
      rfl
    have hir : i < r := by omega
    have hrj' : r < j := by omega
    refine ⟨r, toMessage m, hrev, rfl, ?_, ?_, ?_⟩
    · exact Hb.po ⟨hir, .ask c q, .recv c (toMessage m), hi, hrev, rfl, rfl, rfl⟩
    · exact Hb.po ⟨hrj', .recv c (toMessage m), .ask c q, hrev, hj, rfl, rfl, rfl⟩
    · rintro ⟨k, hk, hik, hkr⟩
      have hk1 : i < k := hb_lt_readX hik
      have hk2 : k < r := hb_lt_readX hkr
      have hkm : run[k]? = some .crash := (crash_reading (dom := dom) (run := run)).mpr hk
      exact hnc k (by omega) (by omega) hkm

/-- Between two asks of one context to one question of the reading of a run with answer provenance
    lies an answer to the question or a crash. -/
theorem agree_askOnce {dom : Ctx → Domain} {run : Run} (h : AskProvenance (State.empty dom dR) run) :
    AskOnce (readX dom dR run) := by
  intro i j c q hi hj hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · rcases ask_recv_or_crash h hi hj hlt with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl h2))
  · rcases ask_recv_or_crash h hj hi hlt with h1 | h2
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inr h2))

theorem started_zero (dom : Ctx → Domain) (run : Run) :
    ∀ n, n ≤ run.length → ((State.empty dom dR).after (run.take n)).started 0 = true := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [after_succ _ run (by omega)]
    by_cases hc : run[n] = .crash
    · rw [hc]
      rfl
    · exact apply_started _ hc (ih (by omega))

theorem spawn_crash {dom : Ctx → Domain} {run : Run} (h : Confinement (State.empty dom dR) run) {i j : Nat}
    {c₁ c₂ c' : Ctx} {d₁ d₂ : Nat} (hi : (readX dom dR run).event i = some (.spawn c₁ c' d₁))
    (hj : (readX dom dR run).event j = some (.spawn c₂ c' d₂)) (hij : i < j) : (readX dom dR run).CrashBetween i j := by
  obtain ⟨hki, hsi⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
  obtain ⟨hkj, hsj⟩ := reading_at (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
  have hri : run[i] = .spawn c₁ c' d₁ := by
    revert hsi
    generalize run[i] = r
    intro hsi
    cases r <;> cases hsi
    rfl
  have hrj : run[j] = .spawn c₂ c' d₂ := by
    revert hsj
    generalize run[j] = r
    intro hsj
    cases r <;> cases hsj
    rfl
  have hiS : ((readRun (State.empty dom dR) [] run)[i]?).isSome = true := by
    rw [show (readRun (State.empty dom dR) [] run)[i]? = _ from hi]
    rfl
  have hjS : ((readRun (State.empty dom dR) [] run)[j]?).isSome = true := by
    rw [show (readRun (State.empty dom dR) [] run)[j]? = _ from hj]
    rfl
  by_cases hc : ∃ k, i < k ∧ k < j ∧ run[k]? = some .crash
  · exact crash_between_of hij hiS hjS hc
  · exfalso
    have hin : ((State.empty dom dR).after (run.take (i + 1))).started c' = true := by
      rw [after_succ _ run hki, hri]
      show (upd _ c' true) c' = true
      unfold upd
      rw [if_pos rfl]
    have hst := keeps_until_crash _ run (fun s => s.started c' = true) (fun s r hr h => apply_started r hr h) hin
      (j - (i + 1)) (by omega) (fun m h1 h2 h3 => hc ⟨m, by omega, by omega, h3⟩)
    rw [show i + 1 + (j - (i + 1)) = j by omega] at hst
    have hcf := allSteps_at h hkj
    rw [hrj] at hcf
    change ((State.empty dom dR).after (run.take j)).started c' = false at hcf
    rw [hst] at hcf
    cases hcf

/-- No context of the reading of a confined run is spawned twice in one start, and context `0` never. -/
theorem agree_spawnOnce {dom : Ctx → Domain} {run : Run} (h : Confinement (State.empty dom dR) run) :
    SpawnsConfined (readX dom dR run) (fun _ => false) := by
  refine ⟨fun i c d he => ?_, fun i j c₁ c₂ c' d₁ d₂ hi hj hne => ?_, fun j c c' hs he => ?_⟩
  · obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
    have hr : run[i] = .spawn c 0 d := by
      revert hs
      generalize run[i] = r
      intro hs
      cases r <;> cases hs
      rfl
    have hcf := allSteps_at h hk
    rw [hr] at hcf
    change ((State.empty dom dR).after (run.take i)).started 0 = false at hcf
    rw [started_zero dom run i (Nat.le_of_lt hk)] at hcf
    cases hcf
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact Or.inl (spawn_crash h hi hj hlt)
    · exact Or.inr (spawn_crash h hj hi hlt)
  · obtain ⟨hk, hst⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[j]? = _)
    have hr : run[j] = .preempt c c' := by
      revert hst
      generalize run[j] = r
      intro hst
      cases r <;> cases hst
      rfl
    have hcf := allSteps_at h hk
    rw [hr] at hcf
    change ((State.empty dom dR).after (run.take j)).spawner c' = some c at hcf
    obtain ⟨k, d, hkj, hrk, hnk⟩ := spawner_origin dom run c c' j (Nat.le_of_lt hk) hcf
    refine ⟨rfl, k, d, reading_at_step hrk, hkj, fun m h1 h2 hm => ?_⟩
    obtain ⟨hml, hme⟩ := reading_at hm
    exact hnk m h1 h2 (by rw [List.getElem?_eq_getElem hml, readStep_crash_inv hme.symm])

/-- The reading of a confined run that keeps outside clearance forces out no context of a declared device. -/
theorem agree_spawnsConfined {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (h : Confinement (State.empty dom dR) run)
    (hoc : Gabbro.Core.Ref.OutsideCleared decl hw (State.empty dom dR) run) :
    SpawnsConfined (readX dom dR run) decl.device := by
  obtain ⟨h1, h2, h3⟩ := agree_spawnOnce h
  refine ⟨h1, h2, fun j c c' hs he => ⟨?_, (h3 j c c' hs he).2⟩⟩
  obtain ⟨hk, hst⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[j]? = _)
  have hr : run[j] = .preempt c c' := by
    revert hst
    generalize run[j] = r
    intro hst
    cases r <;> cases hst
    rfl
  have ho := allSteps_at hoc hk
  rw [hr] at ho
  exact ho

end Gabbro.Core.AB
