module

public import Core.Lang.M0a.Proofs.Bounds.OnA
public import Core.Lang.M0a.Proofs.Live.OnB
public import Core.Lang.M0a.Proofs.B.Kept
public import Core.Lang.M0a.Proofs.NonVacuous.Prob.Played
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.List.Perm.Subperm

/-
  The entry of a program whose lines take no lock executes at most four times as many instructions on B as its lines
  cost, and one more, and ends by itself: the bounds its text declares over B.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

/-- The event is the tick of an instruction. -/
def isTick : Ev → Bool
  | .tick .. => true
  | _ => false

/-- The ticks among the events of a context. -/
def ticksIn (evs : List (Nat × Ev)) : Nat := evs.countP fun p => isTick p.2

variable {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {N : Nat} {t : TCtl} {evs : List (Nat × Ev)}

/-- After its end a context has one tick at most. -/
theorem tail_ticks {dm i : Nat} (h : StopTail x hw c dm i t evs) (hd : (evs.map Prod.fst).Nodup) :
    ticksIn evs ≤ 1 := by
  have key : ∀ {l : List (Nat × Ev)}, (∀ p ∈ l, ∀ q ∈ l, isTick p.2 = true → isTick q.2 = true → p.1 = q.1) →
      (l.map Prod.fst).Nodup → ticksIn l ≤ 1 := by
    intro l
    induction l with
    | nil => exact fun _ _ => Nat.zero_le _
    | cons q l ih =>
      intro h1 h2
      obtain ⟨h3, h4⟩ := List.nodup_cons.mp h2
      cases hq : isTick q.2 with
      | false =>
        rw [ticksIn, List.countP_cons_of_neg (by rw [hq]; exact Bool.false_ne_true)]
        exact ih (fun p hp q hq => h1 p (.tail _ hp) q (.tail _ hq)) h4
      | true =>
        rw [ticksIn, List.countP_cons_of_pos (p := fun p : Nat × Ev => isTick p.2) hq]
        refine Nat.succ_le_succ (Nat.le_of_eq (List.countP_eq_zero.mpr fun p hp ht => h3 ?_))
        rw [h1 q (.head _) p (.tail _ hp) hq ht]
        exact List.mem_map_of_mem hp
  have tick : ∀ p ∈ evs, isTick p.2 = true → ∃ d r, p.2 = .tick c d r := fun p hp ht => by
    rcases h.1 p hp with ⟨_, h1⟩ | h1 | h1
    · rw [h1] at ht; cases ht
    · exact ⟨_, _, h1⟩
    · rw [h1] at ht; cases ht
  exact key (fun p hp q hq h1 h2 => h.2.1 p hp q hq (tick p hp h1) (tick q hq h2)) hd

/-- After its end a context has one tick at most. -/
theorem thread_end {i shp : Nat} (h : Thread x code hw c t evs) : (evs.map Prod.fst).Nodup →
    (∀ p ∈ evs, p.2 ≠ .crash ∧ p.2 ≠ .crashWarm ∧ ∀ d, p.2 ≠ .resetDev d) → (i, .endCtx c shp) ∈ evs →
      ∃ pre post, evs = pre ++ (i, .endCtx c shp) :: post ∧ ticksIn post ≤ 1 := by
  have cons {p : Nat × Ev} {evs : List (Nat × Ev)} (h : ∃ pre post, evs = pre ++ (i, .endCtx c shp) :: post ∧
      ticksIn post ≤ 1) : ∃ pre post, p :: evs = pre ++ (i, .endCtx c shp) :: post ∧ ticksIn post ≤ 1 :=
    have ⟨pre, post, h1, h2⟩ := h
    ⟨p :: pre, post, congrArg (p :: ·) h1, h2⟩
  induction h with
  | done => exact fun _ _ h => nomatch h
  | @silent t t' ins evs dm w ho hi hs _ _ _ _ ih => exact ih
  | @emit t t' ins i e evs dm w ho hi hs _ _ _ ih =>
    intro hn hq hm
    rcases List.mem_cons.mp hm with h | h
    · cases h; cases hs
    · exact cons (ih (List.nodup_cons.mp hn).2 (fun p hp => hq p (.tail _ hp)) h)
  | tick _ _ _ ih | touch _ _ _ ih | spec _ _ _ _ _ _ _ ih | answer _ ih =>
    intro hn hq hm
    rcases List.mem_cons.mp hm with h | h
    · cases h
    · exact cons (ih (List.nodup_cons.mp hn).2 (fun p hp => hq p (.tail _ hp)) h)
  | glitch | glitchPc | undSet =>
    rename_i ih
    intro hn hq hm
    rcases List.mem_cons.mp hm with h | h
    · cases h
    · exact cons (ih (List.nodup_cons.mp hn).2 (fun p hp => hq p (.tail _ hp)) h)
  | stop dm ho hi _ he =>
    intro hn _ hm
    rcases List.mem_cons.mp hm with h | h
    · cases h
      exact ⟨[], _, rfl, tail_ticks he (List.nodup_cons.mp hn).2⟩
    · rcases he.1 _ h with ⟨_, h⟩ | h | h <;> cases h
  | crash => exact fun _ hq => absurd rfl (hq _ (.head _)).1
  | crashWarm => exact fun _ hq => absurd rfl (hq _ (.head _)).2.1
  | resetDev => exact fun _ hq => absurd rfl ((hq _ (.head _)).2.2 _)
  | stopCrash => exact fun _ hq => absurd rfl (hq _ (.tail _ (List.mem_append_right _ (.head _)))).1
  | stopCrashWarm => exact fun _ hq => absurd rfl (hq _ (.tail _ (List.mem_append_right _ (.head _)))).2.1
  | stopResetDev => exact fun _ hq => absurd rfl ((hq _ (.tail _ (List.mem_append_right _ (.head _)))).2.2 _)

open Classical in
/-- The ticks of a context below an event are no more than what it worked till then. -/
theorem ticks_toil (x : Execution) (c : Ctx) (n : Nat) :
    ((List.range n).filter fun i => decide (∃ d rd, x.event i = some (.tick c d rd))).length ≤ x.toil c 0 n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases h : ∃ d rd, x.event n = some (.tick c d rd)
    · obtain ⟨d, rd, h1⟩ := h
      rw [toil_succ (c := c) (Nat.zero_le n) ⟨_, h1, rfl, .inl rfl⟩]
      exact Nat.add_le_add ih (List.length_filter_le _ _)
    · rw [List.filter_cons_of_neg (by rw [decide_eq_true_iff]; exact h)]
      exact Nat.le_trans ih (toil_grows 1)

/-- The instructions of a context that has ended are those before its end, and one more at most. -/
theorem acts_end {i shp : Nat} (hx : x.EventsOf c evs) (hs : evs.Pairwise fun p q => p.1 < q.1)
    (h : Thread x code hw c t evs)
    (hq : ∀ p ∈ evs, p.2 ≠ .crash ∧ p.2 ≠ .crashWarm ∧ ∀ d, p.2 ≠ .resetDev d)
    (he : x.event i = some (.endCtx c shp)) : x.actsOf c ≤ x.toil c 0 i + 1 := by
  classical
  obtain ⟨pre, post, rfl, h1⟩ := thread_end h (List.pairwise_map.mpr (hs.imp Nat.ne_of_lt)) hq
    (hx.1 i _ he (.inl ⟨rfl, rfl⟩))
  have h2 : ((List.range x.size).filter fun i => decide (∃ d rd, x.event i = some (.tick c d rd))) ⊆
      ((List.range i).filter fun i => decide (∃ d rd, x.event i = some (.tick c d rd))) ++
        (post.filter fun p => isTick p.2).map Prod.fst := by
    intro j hj
    have h3 := decide_eq_true_iff.mp (List.mem_filter.mp hj).2
    by_cases h4 : j < i
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_range.mpr h4, decide_eq_true h3⟩)
    · obtain ⟨d, rd, h3⟩ := h3
      refine List.mem_append_right _ (List.mem_map.mpr ⟨(j, .tick c d rd), List.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩)
      rcases List.mem_append.mp (hx.1 j _ h3 (.inl ⟨rfl, rfl⟩)) with h5 | h5
      · exact absurd ((List.pairwise_append.mp hs).2.2 _ h5 _ (.head _)) h4
      · rcases List.mem_cons.mp h5 with h5 | h5
        · cases h5
        · exact h5
  have h3 := (List.subperm_of_subset (List.nodup_range.filter _) h2).length_le
  rw [List.length_append, List.length_map] at h3
  rw [ticksIn, List.countP_eq_length_filter] at h1
  exact Nat.le_trans h3 (Nat.add_le_add (ticks_toil x c i) h1)

/-- What an instruction does is no tick and no touch: those follow it. -/
theorem exec_unpaced {s : State} {c d : Ctx} {l l' : Ctl} {dur : Nat} {ticks : List (Ctx × Nat)} {i : Instr}
    {r : Option Step}
    (h : Exec hw s c l dur ticks i r l') : r.toList.countP (·.paceOf d) = 0 := by
  cases h <;> rfl

/-- The ticks and touches of a context come from its own instructions, two from each. -/
theorem paces_own {decl : Decl} (c : Ctx) {u v : CSys} {es : List (Option CEv)}
    (h : ReachesBy (CStep code decl hw) u es v) : (∀ o ∈ es, CEv.Acts o) →
    (emitted CEv.emit es).countP (·.paceOf c) ≤ 2 * actsOfBy c es := by
  classical
  induction h with
  | refl => exact fun _ => Nat.zero_le _
  | @cons _ _ _ o es hs _ ih =>
    intro h
    have h1 := ih fun o ho => h o (List.mem_cons_of_mem _ ho)
    have h2 := h _ List.mem_cons_self
    have h3 : (CEv.emit o).countP (·.paceOf c) ≤ 2 * if ActOf o c then 1 else 0 := by
      cases hs with
      | @act c' _ r _ _ _ _ _ _ he =>
        rw [CEv.emit, List.countP_append, exec_unpaced he, Nat.zero_add]
        by_cases hc : c' = c
        · subst hc
          rw [if_pos ⟨_, _, _, _, _, _, rfl⟩]
          exact List.countP_le_length
        · refine Nat.le_trans (Nat.le_of_eq (List.countP_eq_zero.mpr fun st hst hp => ?_)) (Nat.zero_le _)
          rcases List.mem_cons.mp hst with rfl | hst
          · exact hc (beq_iff_eq.mp hp)
          · obtain rfl := List.mem_singleton.mp hst
            exact hc (beq_iff_eq.mp hp)
      | @env st => cases st <;> first | exact h2.elim | exact Nat.zero_le _
      | _ => exact h2.elim
    rw [show emitted CEv.emit (o :: es) = CEv.emit o ++ emitted CEv.emit es from List.flatMap_cons,
      List.countP_append, actsOfBy, List.countP_cons, Nat.add_comm, Nat.mul_add]
    refine Nat.add_le_add h1 (Nat.le_trans h3 (Nat.le_of_eq ?_))
    by_cases ha : ActOf o c
    · rw [if_pos ha, if_pos (decide_eq_true ha)]
    · rw [if_neg ha, if_neg fun h => ha (decide_eq_true_iff.mp h)]

section Goal

variable {q : Prog} {K : Nat} {t0 : Ctx → TCtl} {img ua : Nat → Nat} {E : Execution → Prop} {A : AdversaryB}
  {h : List Execution}

/-- The execution after a chain that is not empty is one of the program. -/
theorem reached_last {decl : Decl} {dom0 : Ctx → Nat} {fresh : Bool}
    (hd : ∀ q, decl.random q = []) (hA : A.ValidF fresh E decl dom0) (hr : ReachedBF fresh decl dom0 A h) :
    h = [] ∨ E (lastExec dom0 h) := by
  cases hr with
  | nil => exact .inl rfl
  | @step h d _ hr =>
    have hn := undrawnB hd fresh dom0 h (A h)
    have h1 := (hA h 0 hr fun ws hw => by rw [hn] at hw; cases hw).2.2.1
    rw [pickBF, hn] at h1
    refine .inr ?_
    rw [lastExec, List.getLast?_append, List.getLast?_singleton]
    show E (match rndBF fresh decl dom0 h (A h) with
      | some _ => fillBF fresh dom0 h (A h) d
      | none => A h)
    rw [hn]
    exact h1

/-- A run of the program beside one of B does as much in its entry as its lines cost. -/
theorem paced_main (hp : q.Ok) (hs : Selected q.text hw) (hl : q.locks = []) (hK : q.code.Costs fun _ => K) {R : Root}
    {u : CSys} {run : Ref.Run} {L : List Ev}
    (hR : Rooted (elaborateText q.text) (Decl.ofText q.text) hw (domainsOfText q.text) R)
    (hr : Reached (elaborateText q.text) (Decl.ofText q.text) hw (domainsOfText q.text) R u run L) :
    2 * run.countP (·.paceOf 0) ≤ 4 * K := by
  have hG := hp.rig hs
  obtain ⟨_, ha⟩ := hG.rooted (q.rig_dom ▸ hR)
  obtain ⟨es, h1, h2, rfl⟩ := hr.by_
  obtain ⟨w, tr, hc, _⟩ := ha.seg
  have hg : ∀ tr, ¬ q.rig.AtGate tr 0 := fun _ h => h.1 q.giftsTo_zero
  have hK' : (q.rig.tree 0).Costs fun _ => K := show (q.codeOf 0).Costs _ from q.codeOf_zero.symm ▸ hK
  obtain ⟨n, h4, h5⟩ := hG.halts q.zero_context hK' (x := (R.sys, tr)) ⟨_, hc⟩ ⟨ha.tidy.main, hg _⟩
  have h6 := hG.counts (hp.lockfree hl) hg h1 ⟨_, hc⟩ ha.tidy.main h5 fun e he hx => by
    rcases hx with rfl | rfl <;> exact h2 _ he
  have h7 := paces_own 0 h1 h2
  exact (Nat.mul_le_mul_left 2 (h7.trans (Nat.mul_le_mul_left 2 (by omega)))).trans
    (Nat.le_of_eq (Nat.mul_assoc 2 2 K).symm)

/-- The acts of the entry in an execution without a crash. -/
theorem acts_mainB (hp : q.Ok) (hs : Selected q.text hw) (hl : q.locks = []) (hK : q.code.Costs fun _ => K)
    (C : OpenEnded q hw t0 img ua E) (hx : E x) (hc : ∀ i, x.event i ≠ some .crash) :
    x.actsOf 0 ≤ 4 * K + 1 := by
  classical
  have M := (hp.calm hs).main
  obtain ⟨R, R'⟩ := C.ran x hx
  have W := R.watchFrom hp hs R'
  have S := W.several
  have hc' : ∀ i, 0 ≤ i → x.event i ≠ some .crash ∧ x.event i ≠ some .crashWarm := fun i _ =>
    ⟨hc i, fun h => S.plain _ _ h⟩
  have short := fun R u run L hR hr => paced_main hp hs hl hK (R := R) (u := u) (run := run) (L := L) hR hr
  obtain ⟨evs, h1, h2, _⟩ := R.thread M
  by_cases hn : x.NotEnded 0
  · exact Nat.le_succ_of_le (Nat.le_trans (ticks_toil x 0 x.size) (W.toiled M hn hc' short))
  · obtain ⟨i, shp, h3⟩ : ∃ i shp, x.event i = some (.endCtx 0 shp) := by
      refine Classical.byContradiction fun h => hn fun i shp h1 => ?_
      rcases h1 with h1 | ⟨_, _, _, h1⟩
      · exact absurd ⟨_, _, h1⟩ h
      · exact (S.plain _ _ h1).elim
    refine Nat.le_trans (acts_end h1 (h1.sorted S.wf) h2 (fun p hp' => ?_) h3) (Nat.succ_le_succ
      (W.toiledTo M h3 hc' short))
    have h4 := (h1.2.1 p hp').1
    exact ⟨fun h => hc _ (h ▸ h4), fun h => S.plain _ .crashWarm (h ▸ h4), fun d h => S.plain _ (.resetDev d) (h ▸ h4)⟩

/-- The execution without an event. -/
def stillness (q : Prog) (img ua : Nat → Nat) : Execution :=
  played (domainsOfText q.text) none (fun _ => .touch 0 0 0) 0 img ua

/-- After more acts than it can have the entry has ended by itself. -/
theorem ends_mainB (hp : q.Ok) (hs : Selected q.text hw) (hl : q.locks = []) (hK : q.code.Costs fun _ => K)
    (hN : 4 * K + 1 ≤ N) (C : OpenEnded q hw t0 img ua E) (hE : E (stillness q img ua)) {fresh : Bool}
    (hA : A.ValidF fresh E (Decl.ofText q.text) (domainsOfText q.text))
    (hx : ReachedBF fresh (Decl.ofText q.text) (domainsOfText q.text) A h) :
    (lastExec (domainsOfText q.text) (beforeHwB h)).actsOf 0 ≤ N ∧
    ¬ StepsWithoutEndB E (Decl.ofText q.text).outside (domainsOfText q.text) 0 (N + 1) (beforeHwB h) := by
  have calm := hp.calm hs
  have hx' : ReachedBF fresh (Decl.ofText q.text) (domainsOfText q.text) A (beforeHwB h) := reached_takeWhile hx _
  obtain ⟨h1, h2, h3, B, h4⟩ := C.lively hp hs
  -- an execution of the program that is, for what counts, the last one
  obtain ⟨y, hy, hyx, hc, hz', hact⟩ : ∃ y, E y ∧
      (∀ z, y.Extends z → (lastExec (domainsOfText q.text) (beforeHwB h)).Extends z) ∧
      (∀ i, y.event i ≠ some .crash) ∧ y.size = (lastExec (domainsOfText q.text) (beforeHwB h)).size ∧
      y.event = (lastExec (domainsOfText q.text) (beforeHwB h)).event := by
    have still (h6 : beforeHwB h = []) : ∃ y, E y ∧
        (∀ z, y.Extends z → (lastExec (domainsOfText q.text) (beforeHwB h)).Extends z) ∧
        (∀ i, y.event i ≠ some .crash) ∧ y.size = (lastExec (domainsOfText q.text) (beforeHwB h)).size ∧
        y.event = (lastExec (domainsOfText q.text) (beforeHwB h)).event := by
      rw [h6]
      exact ⟨_, hE, fun z hz => ⟨Nat.zero_le _, hz.2.1, fun i hi => absurd hi (Nat.not_lt_zero _),
        fun i _ hi => absurd hi (Nat.not_lt_zero _)⟩, fun i h => (by cases h), rfl, funext fun i => rfl⟩
    rcases reached_last calm.random hA hx' with h5 | h5
    · exact still h5
    · by_cases h6 : beforeHwB h = []
      · exact still h6
      · refine ⟨_, h5, fun z hz => hz, fun i => ?_, rfl, rfl⟩
        have h7 := List.all_eq_true.mp List.all_takeWhile _ (List.getLast_mem h6)
        rw [lastExec, List.getLast?_eq_some_getLast h6]
        exact ((@decide_eq_true_iff _ (Classical.propDecidable _)).mp h7 i).1
  have g1 := Nat.le_trans (acts_mainB hp hs hl hK C hy hc) hN
  have g2 : ∀ i c₀ hs' shp, y.event i ≠ some (.preempt c₀ 0 hs' shp) := fun _ _ _ _ h =>
    ((C.ran y hy).1.watchFrom hp hs (C.ran y hy).2).several.plain _ _ h
  have g3 : (lastExec (domainsOfText q.text) (beforeHwB h)).actsOf 0 ≤ N := by
    rw [Execution.actsOf, ← hz', ← hact]
    exact g1
  refine ⟨g3, fun g => ?_⟩
  rcases g.2.1 with g4 | ⟨i, c₀, hs, shp, g4⟩ | g4
  · exact absurd (Nat.le_trans g4 g3) (Nat.not_succ_le_self _)
  · rw [← hact] at g4
    exact g2 _ _ _ _ g4
  · have g5 : y.NotEnded 0 := fun i shp g5 => by
      rcases g5 with g5 | ⟨c₀, hs, shp, g5⟩
      · rw [hact] at g5
        exact absurd g5 (g.2.2 _ _)
      · exact absurd g5 (g2 _ _ _ _)
    obtain ⟨z, k1, k2, k3, i, k4, k5⟩ := goes_crew (o := (Decl.ofText q.text).outside) h1 h2 h3 h4 hy calm.main
      (.inl rfl) g5
    rw [hz'] at k3 k4
    exact g4 ⟨z, k1, hyx z k2, k3, .inl ⟨i, k4, k5⟩⟩

/-- **The bounds of the entry over B**: more acts than `N` never happen without its end, and as many are expected at
    most. -/
theorem bounds_mainB (hp : q.Ok) (hs : Selected q.text hw) (hl : q.locks = []) (hK : q.code.Costs fun _ => K)
    (hN : 4 * K + 1 ≤ N) (C : OpenEnded q hw t0 img ua E) (hE : E (stillness q img ua)) {fresh : Bool}
    (hA : A.ValidF fresh E (Decl.ofText q.text) (domainsOfText q.text)) :
    (∀ k, probBF fresh (Decl.ofText q.text) (domainsOfText q.text) A (fun h => StepsWithoutEndB E
      (Decl.ofText q.text).outside (domainsOfText q.text) 0 (N + 1) (beforeHwB h)) k = 0) ∧
    ∀ k, expBF fresh (Decl.ofText q.text) (domainsOfText q.text) A
      (fun h => ((lastExec (domainsOfText q.text) (beforeHwB h)).actsOf 0 : ℚ)) k ≤ N := by
  have calm := hp.calm hs
  constructor
  · intro k
    obtain ⟨h, h1, h2⟩ := expects_reached (undrawnB calm.random fresh (domainsOfText q.text)) (A := A)
      (fill := fillBF fresh (domainsOfText q.text)) _ k .nil
    exact h2.trans (ite_eq_right (ends_mainB hp hs hl hK hN C hE hA h1).2)
  · intro k
    obtain ⟨h, h1, h2⟩ := expects_reached (undrawnB calm.random fresh (domainsOfText q.text)) (A := A)
      (fill := fillBF fresh (domainsOfText q.text))
      (fun h => ((lastExec (domainsOfText q.text) (beforeHwB h)).actsOf 0 : ℚ)) k .nil
    exact le_trans (le_of_eq h2) (Nat.cast_le.mpr (ends_mainB hp hs hl hK hN C hE hA h1).1)

section model

variable (M : CodeModel) (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none)
include he

/-- The execution without an event is one of the program. -/
theorem still_exec (hp : q.Ok) (hr : M.rowsHold q.text hw) :
    InEnvelopeB (M.decl q.text) (M.execsB q.text hw) (stillness q (fun _ => 0) fun _ => 0) := by
  have calm := hp.calm (hw := hw) ⟨hr.1, hr.2.1, hr.2.2.2.2.2.2.trans (he _).2⟩
  have no : ∀ {P : Prop} {i : Nat} {e : Ev}, (stillness q (fun _ => 0) fun _ => 0).event i = some e → P :=
    fun h => by cases h
  refine ⟨⟨played_execution (fun _ => rfl) calm.main (.done _), hp.headed.durable.symm, fun _ _ _ h => no h,
    fun _ _ _ _ h => no h,
    fun _ _ _ _ _ h => no h, fun _ _ _ h => no h, fun _ _ _ _ _ _ _ _ _ _ _ _ h => no h,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => no h, fun _ _ _ _ _ _ h => no h, fun _ _ _ _ _ h => no h⟩, ?_⟩
  intro k pt hf
  exact ⟨[], Nat.zero_le _, fun _ _ _ h => no h⟩

theorem still_execFrom (hp : q.Ok) (hr : M.rowsHold q.text hw) (h0 : AdmissibleTCtl (M.code q.text) t0) :
    InEnvelopeB (M.decl q.text) (M.execsBFrom q.text hw t0 img ua) (stillness q img ua) := by
  have calm := hp.calm (hw := hw) ⟨hr.1, hr.2.1, hr.2.2.2.2.2.2.trans (he _).2⟩
  have no : ∀ {P : Prop} {i : Nat} {e : Ev}, (stillness q img ua).event i = some e → P := fun h => by cases h
  refine ⟨⟨played_execution (fun _ => rfl) calm.main (.done _), hp.headed.durable.symm, h0, fun _ _ _ h => no h,
    fun _ _ _ _ h => no h,
    fun _ _ _ _ _ h => no h, fun _ _ _ h => no h, fun _ _ _ _ _ _ _ _ _ _ _ _ h => no h,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => no h, fun _ _ _ _ _ _ h => no h, fun _ _ _ _ _ h => no h⟩, ?_⟩
  intro k pt hf
  exact ⟨[], Nat.zero_le _, fun _ _ _ h => no h⟩

end model

end Goal

end Gabbro.Core.Lang.M0a
