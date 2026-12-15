module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.ListsB26
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  One emitting instruction of context `1` followed by its tick and
  touch; happens-before pairwise order over a segment of a longer
  execution and over a crash-separated pair of segments; and the
  `EventsOf` readings of the crash-scoped execution for contexts `0`,
  `1` and every other context.
-/

/-- The tick and touch owed after an instruction of context `1`, at
    the timing-cell state `0` the reference hardware keeps. -/
theorem thread_tick_touch1 {x : Execution} {code : Code} {hw : Hw} {t1 : TCtl}
    {ins : Instr} {v : View} {tch : Touch} {rd : Bool} {i j : Nat} {evs : List (Nat × Ev)}
    (hu : x.uarchAt i (hw.timingCell 0) = 0)
    (hdur : hw.dur ins 0 v = 1) (hads : ins.readsArrival = rd)
    (htouch : hw.touch (x.uarchAt j (hw.timingCell 0)) ins tch = 0)
    (htc : hw.timingCell 0 = 0)
    (ht : Thread x code hw 1 { t1 with owed := none } evs) :
    Thread x code hw 1
      { t1 with owed := some ⟨ins, v, tch, hw.timingCell 0, 0, false⟩ }
      ((i, .tick 1 1 rd) :: (j, .touch 1 0 0) :: evs) := by
  have ht2 : Thread x code hw 1
      { t1 with owed := some ⟨ins, v, tch, hw.timingCell 0, 0, true⟩ }
      ((j, .touch 1 0 0) :: evs) := by
    rw [show (.touch 1 0 0 : Ev) =
        .touch 1 (hw.timingCell 0) (hw.touch (x.uarchAt j (hw.timingCell 0)) ins tch) from by
      rw [htouch, htc]]
    exact @Thread.touch x code hw 1
      { t1 with owed := some ⟨ins, v, tch, hw.timingCell 0, 0, true⟩ }
      ⟨ins, v, tch, hw.timingCell 0, 0, true⟩ j evs rfl rfl ht
  rw [show (.tick 1 1 rd : Ev) = .tick 1 (hw.dur ins 0 v) ins.readsArrival from by
    simp only [hdur, hads]]
  exact @Thread.tick x code hw 1
    { t1 with owed := some ⟨ins, v, tch, hw.timingCell 0, 0, false⟩ }
    ⟨ins, v, tch, hw.timingCell 0, 0, false⟩ i ((j, .touch 1 0 0) :: evs) rfl rfl hu ht2

/-- One emitting instruction of context `1` followed by its tick and
    touch. -/
theorem thread_emit_tick_touch1 {x : Execution} {code : Code} {hw : Hw} {t t1 : TCtl}
    {ins : Instr} {ev : Ev} {rd : Bool} {i j k : Nat} {evs : List (Nat × Ev)}
    (howed : t.owed = none) (hinstr : code.instr t.pc = some ins)
    (hemits : Emits x hw (fun ins' => hw.dur ins' 0 (t.view ins')) 1 i
      (t.atJoin code.joinAt) ins ev t1)
    (hdom : x.DomainAt 1 i 0)
    (hu : x.uarchAt j (hw.timingCell 0) = 0)
    (hdur : hw.dur ins 0 (t.view ins) = 1) (hads : ins.readsArrival = rd)
    (htouch : hw.touch (x.uarchAt k (hw.timingCell 0)) ins (t.touchOf t1 ins) = 0)
    (htc : hw.timingCell 0 = 0)
    (ht : Thread x code hw 1 { t1 with owed := none } evs) :
    Thread x code hw 1 t ((i, ev) :: (j, .tick 1 1 rd) :: (k, .touch 1 0 0) :: evs) :=
  Thread.emit 0 0 howed hinstr hemits hdom
    (thread_tick_touch1 hu hdur hads htouch htc ht)

/-- The indexed events of a context-`0` segment of a longer execution
    are pairwise in happens-before in the whole execution. -/
theorem pairwise_idxFrom_hb_append {pre es post : List Ev} {dom : Ctx → Nat}
    {dur : Option (Nat × Nat)}
    (hctx : ∀ e ∈ es, e.ctx = 0) (hf : ∀ e ∈ es, e.ofHw = false) :
    (idxFrom pre.length es).Pairwise
      (fun p q => Hb (Execution.ofList (pre ++ es ++ post) dom dur) p.1 q.1) := by
  induction es generalizing pre with
  | nil =>
    simp only [idxFrom]
    exact List.Pairwise.nil
  | cons e es ih =>
    have hctx' : ∀ e' ∈ es, e'.ctx = 0 :=
      fun e' he' => hctx e' (List.mem_cons_of_mem e he')
    have hf' : ∀ e' ∈ es, e'.ofHw = false :=
      fun e' he' => hf e' (List.mem_cons_of_mem e he')
    have htail := ih (pre := pre ++ [e]) hctx' hf'
    rw [show (pre ++ [e]).length = pre.length + 1 from by
      simp only [List.length_append, List.length_cons, List.length_nil]] at htail
    rw [show ((pre ++ [e]) ++ es) ++ post = (pre ++ (e :: es)) ++ post from by
      simp only [List.append_assoc, List.cons_append, List.nil_append]] at htail
    refine List.Pairwise.cons ?_ htail
    intro q hq
    obtain ⟨k, e', hk, rfl⟩ := mem_idxFrom.mp hq
    have hmem1 : e ∈ e :: es := List.mem_cons_self
    have hmem2 : e' ∈ e :: es := List.mem_cons_of_mem e (List.mem_of_getElem? hk)
    have hhead : ((pre ++ (e :: es)) ++ post)[pre.length]? = some e := by
      rw [List.getElem?_append_left (by
        simp only [List.length_append, List.length_cons]
        omega),
        List.getElem?_append_right (by omega)]
      simp only [Nat.sub_self, List.getElem?_cons_zero]
    have htailEv : ((pre ++ (e :: es)) ++ post)[pre.length + 1 + k]? = some e' := by
      rw [List.getElem?_append_left (by
        have hklen : k < es.length := (List.getElem_of_getElem? hk).1
        simp only [List.length_append, List.length_cons]
        omega),
        List.getElem?_append_right (by omega),
        show pre.length + 1 + k - pre.length = k + 1 from by omega]
      simp only [List.getElem?_cons_succ, hk]
    exact Hb.po ⟨by omega, e, e', hhead, htailEv,
      (hctx e hmem1).trans (hctx e' hmem2).symm, hf e hmem1, hf e' hmem2⟩

/-- Pairwise happens-before over a context-`0` execution split by one
    crash: within each side by program order, across the crash by
    the crash edges, and across the sides by program order. -/
theorem pairwise_hb_crash_append {es1 es2 : List Ev} {k : Nat} (hk : k = es1.length)
    (hctx1 : ∀ e ∈ es1, e.ctx = 0 ∧ e.ofHw = false)
    (hctx2 : ∀ e ∈ es2, e.ctx = 0 ∧ e.ofHw = false) :
    ((idxFrom 0 es1) ++ [(k, Ev.crash)] ++ (idxFrom (k + 1) es2)).Pairwise
      (fun p q => Hb (Execution.ofList (es1 ++ [Ev.crash] ++ es2) (fun _ => 0) none) p.1 q.1) := by
  have hwf := ofList_wellFormed_any (evs := es1 ++ [Ev.crash] ++ es2)
    (dom := fun _ => 0) (dur := none)
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · have h := pairwise_idxFrom_hb_append (pre := []) (es := es1)
      (post := [Ev.crash] ++ es2) (dom := fun _ => 0) (dur := none)
      (fun e he => (hctx1 e he).1) (fun e he => (hctx1 e he).2)
    rw [show (([] ++ es1) ++ ([Ev.crash] ++ es2)) = es1 ++ [Ev.crash] ++ es2 from by
      simp only [List.append_assoc, List.nil_append]] at h
    exact h
  · apply List.Pairwise.cons
    · intro p hp
      exact absurd hp List.not_mem_nil
    · exact List.Pairwise.nil
  · intro p hp q hq
    obtain ⟨j, ep, hjp, rfl⟩ := mem_idxFrom.mp hp
    have hjlen : j < es1.length := (List.getElem_of_getElem? hjp).1
    have hqeq : q = (k, Ev.crash) := List.mem_singleton.mp hq
    subst hqeq
    refine hwf.crashIn k (0 + j) ?_ (by omega)
    show (es1 ++ [Ev.crash] ++ es2)[k]? = some Ev.crash
    have hbound1 : k < (es1 ++ [Ev.crash]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    have hbound2 : es1.length ≤ k := by omega
    rw [List.getElem?_append_left hbound1, List.getElem?_append_right hbound2]
    simp only [show k - es1.length = 0 from by omega, List.getElem?_cons_zero]
  · have h := pairwise_idxFrom_hb_append (pre := es1 ++ [Ev.crash]) (es := es2) (post := [])
      (dom := fun _ => 0) (dur := none)
      (fun e he => (hctx2 e he).1) (fun e he => (hctx2 e he).2)
    rw [show (es1 ++ [Ev.crash]).length = k + 1 from by
      simp only [List.length_append, List.length_cons, List.length_nil, hk]] at h
    rw [List.append_nil] at h
    exact h
  · intro p hp q hq
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨j, ep, hjp, rfl⟩ := mem_idxFrom.mp hp
      have hjlen : j < es1.length := (List.getElem_of_getElem? hjp).1
      have hemm : ep ∈ es1 := List.mem_of_getElem? hjp
      obtain ⟨j2, eq, hjq, rfl⟩ := mem_idxFrom.mp hq
      have hemm2 : eq ∈ es2 := List.mem_of_getElem? hjq
      have hevp : (es1 ++ [Ev.crash] ++ es2)[0 + j]? = some ep := by
        have hbound : 0 + j < (es1 ++ [Ev.crash]).length := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        rw [List.getElem?_append_left hbound, List.getElem?_append_left (by omega)]
        simpa only [Nat.zero_add] using hjp
      have hevq : (es1 ++ [Ev.crash] ++ es2)[k + 1 + j2]? = some eq := by
        have hbound : (es1 ++ [Ev.crash]).length ≤ k + 1 + j2 := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        rw [List.getElem?_append_right hbound]
        simp only [List.length_append, List.length_cons, List.length_nil]
        rw [show k + 1 + j2 - (es1.length + 1) = j2 from by omega]
        exact hjq
      exact Hb.po ⟨by omega, ep, eq, hevp, hevq,
        (hctx1 ep hemm).1.trans (hctx2 eq hemm2).1.symm,
        (hctx1 ep hemm).2, (hctx2 eq hemm2).2⟩
    · have hpeq : p = (k, Ev.crash) := List.mem_singleton.mp hp
      subst hpeq
      obtain ⟨j2, eq, hjq, rfl⟩ := mem_idxFrom.mp hq
      have hevq : (es1 ++ [Ev.crash] ++ es2)[k + 1 + j2]? = some eq := by
        have hbound : (es1 ++ [Ev.crash]).length ≤ k + 1 + j2 := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        rw [List.getElem?_append_right hbound]
        simp only [List.length_append, List.length_cons, List.length_nil]
        rw [show k + 1 + j2 - (es1.length + 1) = j2 from by omega]
        exact hjq
      refine hwf.crashOut k (k + 1 + j2) ?_ ⟨eq, hevq⟩ (by omega)
      show (es1 ++ [Ev.crash] ++ es2)[k]? = some Ev.crash
      have hbound1 : k < (es1 ++ [Ev.crash]).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      have hbound2 : es1.length ≤ k := by omega
      rw [List.getElem?_append_left hbound1, List.getElem?_append_right hbound2]
      simp only [show k - es1.length = 0 from by omega, List.getElem?_cons_zero]

/-- The events of context `0` before the crash in `xCrashB11`. -/
theorem heventsCrash0 : xCrashB11.EventsOf 0
    ((idxFrom 0 [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN,
        spawnEvB11, tickEvN, touchEvN]) ++ [(10, Ev.crash)] ++
      (idxFrom 11 [tickEvN, touchEvN, allocEvB11, tickEvN, touchEvN, tickEvN, touchEvN,
        spawnEvB11, tickEvN, touchEvN])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hc := evsCrashB11_cases hi
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · exact List.mem_append_left _ (List.mem_append_left _
        (mem_idxFrom.mpr ⟨_, _, hi, rfl⟩))
    · exact List.mem_append_left _ (List.mem_append_left _
        (mem_idxFrom.mpr ⟨_, _, hi, rfl⟩))
    · exact List.mem_append_left _ (List.mem_append_left _
        (mem_idxFrom.mpr ⟨_, _, hi, rfl⟩))
    · exact List.mem_append_left _ (List.mem_append_left _
        (mem_idxFrom.mpr ⟨_, _, hi, rfl⟩))
    · exact List.mem_append_left _ (List.mem_append_left _
        (mem_idxFrom.mpr ⟨_, _, hi, rfl⟩))
    · exact List.mem_append_left _ (List.mem_append_left _
        (mem_idxFrom.mpr ⟨_, _, hi, rfl⟩))
    · exact List.mem_append_left _ (List.mem_append_left _
        (mem_idxFrom.mpr ⟨_, _, hi, rfl⟩))
    · exact List.mem_append_left _ (List.mem_append_left _
        (mem_idxFrom.mpr ⟨_, _, hi, rfl⟩))
    · exact List.mem_append_left _ (List.mem_append_left _
        (mem_idxFrom.mpr ⟨_, _, hi, rfl⟩))
    · exact List.mem_append_left _ (List.mem_append_left _
        (mem_idxFrom.mpr ⟨_, _, hi, rfl⟩))
    · exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    · exact List.mem_append_right _ (mem_idxFrom.mpr ⟨_, _, hi, rfl⟩)
    · exact List.mem_append_right _ (mem_idxFrom.mpr ⟨_, _, hi, rfl⟩)
    · exact List.mem_append_right _ (mem_idxFrom.mpr ⟨_, _, hi, rfl⟩)
    · exact List.mem_append_right _ (mem_idxFrom.mpr ⟨_, _, hi, rfl⟩)
    · exact List.mem_append_right _ (mem_idxFrom.mpr ⟨_, _, hi, rfl⟩)
    · exact List.mem_append_right _ (mem_idxFrom.mpr ⟨_, _, hi, rfl⟩)
    · exact List.mem_append_right _ (mem_idxFrom.mpr ⟨_, _, hi, rfl⟩)
    · exact List.mem_append_right _ (mem_idxFrom.mpr ⟨_, _, hi, rfl⟩)
    · exact List.mem_append_right _ (mem_idxFrom.mpr ⟨_, _, hi, rfl⟩)
    · exact List.mem_append_right _ (mem_idxFrom.mpr ⟨_, _, hi, rfl⟩)
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [freeEvB11, Ev.ctx] at hctx
        exact absurd hctx (by omega)
      · simp only [freeEvB11, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvB11, Ev.ctx] at hctx
        exact absurd hctx (by omega)
      · simp only [tickEvB11, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvB11, Ev.ctx] at hctx
        exact absurd hctx (by omega)
      · simp only [touchEvB11, reduceCtorEq] at hcrash
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨j, e, hj, rfl⟩ := mem_idxFrom.mp hp
      have hjlen : j < 10 := (List.getElem_of_getElem? hj).1
      have hevm : e ∈ [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN,
          spawnEvB11, tickEvN, touchEvN] := List.mem_of_getElem? hj
      refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩
      · show evsCrashB11[0 + j]? = some e
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
        exact hj
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hevm
        rcases hevm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hevm
        rcases hevm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rcases List.mem_append.mp hp with hp | hp
      · have hpeq : p = (10, Ev.crash) := List.mem_singleton.mp hp
        subst hpeq
        exact ⟨rfl, Or.inr rfl⟩
      · obtain ⟨j, e, hj, rfl⟩ := mem_idxFrom.mp hp
        have hevm : e ∈ [tickEvN, touchEvN, allocEvB11, tickEvN, touchEvN, tickEvN,
            touchEvN, spawnEvB11, tickEvN, touchEvN] := List.mem_of_getElem? hj
        refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩
        · show evsCrashB11[11 + j]? = some e
          rw [List.getElem?_append_right (by omega)]
          exact hj
        · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hevm
          rcases hevm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hevm
          rcases hevm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · exact pairwise_hb_crash_append (k := 10) rfl
      (fun e he => by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨rfl, rfl⟩)
      (fun e he => by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨rfl, rfl⟩)

/-- The events of context `1` in `xCrashB11`: the crash and its free
    segment. -/
theorem heventsCrash1 : xCrashB11.EventsOf 1
    ([(10, Ev.crash)] ++ (idxFrom 11 [freeEvB11, tickEvB11, touchEvB11])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hc := evsCrashB11_cases hi
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx (by omega)
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx (by omega)
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [allocEv16, Ev.ctx] at hctx
        exact absurd hctx (by omega)
      · simp only [allocEv16, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx (by omega)
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx (by omega)
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx (by omega)
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx (by omega)
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [spawnEvB11, Ev.ctx] at hctx
        exact absurd hctx (by omega)
      · simp only [spawnEvB11, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx (by omega)
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx (by omega)
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · exact List.mem_append_left _ List.mem_cons_self
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx (by omega)
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx (by omega)
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [allocEvB11, Ev.ctx] at hctx
        exact absurd hctx (by omega)
      · simp only [allocEvB11, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx (by omega)
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx (by omega)
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx (by omega)
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx (by omega)
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [spawnEvB11, Ev.ctx] at hctx
        exact absurd hctx (by omega)
      · simp only [spawnEvB11, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx (by omega)
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx (by omega)
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · exact List.mem_append_right _ (mem_idxFrom.mpr ⟨_, _, hi, rfl⟩)
    · exact List.mem_append_right _ (mem_idxFrom.mpr ⟨_, _, hi, rfl⟩)
    · exact List.mem_append_right _ (mem_idxFrom.mpr ⟨_, _, hi, rfl⟩)
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · have hpeq : p = (10, Ev.crash) := List.mem_singleton.mp hp
      subst hpeq
      exact ⟨rfl, Or.inr rfl⟩
    · obtain ⟨j, e, hj, rfl⟩ := mem_idxFrom.mp hp
      have hevm : e ∈ [freeEvB11, tickEvB11, touchEvB11] := List.mem_of_getElem? hj
      refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩
      · show evsCrashB11[11 + j]? = some e
        rw [List.getElem?_append_right (by omega)]
        exact hj
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hevm
        rcases hevm with rfl | rfl | rfl <;> rfl
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hevm
        rcases hevm with rfl | rfl | rfl <;> rfl
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · apply List.Pairwise.cons
      · intro p hp
        exact absurd hp List.not_mem_nil
      · exact List.Pairwise.nil
    · apply List.Pairwise.cons
      · intro p hp
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact Hb.po ⟨by omega, freeEvB11, tickEvB11, rfl, rfl, rfl, rfl, rfl⟩
        · exact Hb.po ⟨by omega, freeEvB11, touchEvB11, rfl, rfl, rfl, rfl, rfl⟩
      · apply List.Pairwise.cons
        · intro p hp
          simp only [List.mem_singleton] at hp
          subst hp
          exact Hb.po ⟨by omega, tickEvB11, touchEvB11, rfl, rfl, rfl, rfl, rfl⟩
        · exact List.Pairwise.nil
    · intro p hp q hq
      have hpeq : p = (10, Ev.crash) := List.mem_singleton.mp hp
      subst hpeq
      obtain ⟨j, e, hj, rfl⟩ := mem_idxFrom.mp hq
      have hevq : evsCrashB11[11 + j]? = some e := by
        rw [List.getElem?_append_right (by omega)]
        exact hj
      exact ofList_wellFormed_any.crashOut 10 (11 + j) rfl ⟨e, hevq⟩ (by omega)

/-- The events of any other context in `xCrashB11`: only the crash. -/
theorem heventsCrashOther {c : Nat} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    xCrashB11.EventsOf c [(10, Ev.crash)] := by
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hc := evsCrashB11_cases hi
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [allocEv16, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [allocEv16, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [spawnEvB11, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [spawnEvB11, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · exact List.mem_cons_self
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [allocEvB11, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [allocEvB11, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [spawnEvB11, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [spawnEvB11, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [freeEvB11, Ev.ctx] at hctx
        exact absurd hctx.symm hc1
      · simp only [freeEvB11, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvB11, Ev.ctx] at hctx
        exact absurd hctx.symm hc1
      · simp only [tickEvB11, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvB11, Ev.ctx] at hctx
        exact absurd hctx.symm hc1
      · simp only [touchEvB11, reduceCtorEq] at hcrash
  · intro p hp
    have hpeq : p = (10, Ev.crash) := List.mem_singleton.mp hp
    subst hpeq
    exact ⟨rfl, Or.inr rfl⟩
  · apply List.Pairwise.cons
    · intro p hp
      exact absurd hp List.not_mem_nil
    · exact List.Pairwise.nil

end Gabbro.Core.Goal.M1.RefAB3
