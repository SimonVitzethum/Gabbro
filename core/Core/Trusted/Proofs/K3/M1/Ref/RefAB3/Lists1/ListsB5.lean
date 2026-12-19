module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists1.ListsB4

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  Generic infrastructure for the B-side refuters (NV:230): the indexed event
  list of a suffix from an offset and its `EventsOf` reading for context `0`,
  domain constancy on switch- and spawn-free lists, and one-instruction thread
  steps (an emitting or silent instruction followed by its tick and touch).
-/

/-- The events of a list from offset `n`, with their indices. -/
def idxFrom (n : Nat) : List Ev → List (Nat × Ev)
  | [] => []
  | e :: es => (n, e) :: idxFrom (n + 1) es

/-- Membership in the indexed suffix: the index is the offset plus the position. -/
theorem mem_idxFrom {n : Nat} {es : List Ev} {p : Nat × Ev} :
    p ∈ idxFrom n es ↔ ∃ k e, es[k]? = some e ∧ p = (n + k, e) := by
  induction es generalizing n with
  | nil =>
    constructor
    · intro h
      exact absurd h List.not_mem_nil
    · rintro ⟨k, e, hk, -⟩
      simp only [List.getElem?_nil, reduceCtorEq] at hk
  | cons e es ih =>
    simp only [idxFrom, List.mem_cons]
    constructor
    · rintro (rfl | h)
      · exact ⟨0, e, rfl, by rw [Nat.add_zero]⟩
      · obtain ⟨k, e', hk, rfl⟩ := (ih (n := n + 1)).mp h
        refine ⟨k + 1, e', by rw [List.getElem?_cons_succ]; exact hk, ?_⟩
        show (n + 1 + k, e') = (n + (k + 1), e')
        rw [Nat.add_assoc, Nat.add_comm 1 k]
    · rintro ⟨k, e', hk, rfl⟩
      cases k with
      | zero =>
        left
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        simp only [Nat.add_zero]
      | succ k =>
        right
        apply (ih (n := n + 1)).mpr
        refine ⟨k, e', by rwa [List.getElem?_cons_succ] at hk, ?_⟩
        show (n + (k + 1), e') = (n + 1 + k, e')
        rw [Nat.add_assoc, Nat.add_comm 1 k]

/-- The indexed suffix events are happens-before ordered in the execution of
    the whole list: each pair is in program order of context `0`. -/
theorem pairwise_idxFrom_hb {pre es : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    (hctx : ∀ e ∈ es, e.ctx = 0) (hf : ∀ e ∈ es, e.ofHw = false) :
    List.Pairwise (fun p q => Hb (Execution.ofList (pre ++ es) dom dur) p.1 q.1)
      (idxFrom pre.length es) := by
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
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]] at htail
    rw [show (pre ++ [e]) ++ es = pre ++ e :: es from by rw [List.append_assoc]; rfl] at htail
    refine List.Pairwise.cons ?_ htail
    intro q hq
    obtain ⟨k, e', hk, rfl⟩ := mem_idxFrom.mp hq
    have hlt : pre.length < pre.length + 1 + k := by omega
    have hhead : (pre ++ e :: es)[pre.length]? = some e := by
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem?_cons_zero]
    have hmem1 : e ∈ e :: es := List.mem_cons_self
    have hmem2 : e' ∈ e :: es :=
      List.mem_cons_of_mem e (List.mem_of_getElem? hk)
    apply Hb.po
    exact ⟨hlt, e, e', hhead,
      by
        rw [List.getElem?_append_right (by omega),
          show pre.length + 1 + k - pre.length = k + 1 from by omega]
        rw [List.getElem?_cons_succ]; exact hk,
      (hctx e hmem1).trans (hctx e' hmem2).symm, hf e hmem1, hf e' hmem2⟩

/-- The indexed list of a whole execution is its `EventsOf` list for context
    `0` when every event is context `0`, no event is hardware's and none crashes. -/
theorem eventsOf_idxFrom_zero {es : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    (hctx : ∀ e ∈ es, e.ctx = 0) (hf : ∀ e ∈ es, e.ofHw = false) :
    (Execution.ofList es dom dur).EventsOf 0 (idxFrom 0 es) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi _
    exact mem_idxFrom.mpr ⟨i, e, hi, by rw [Nat.zero_add]⟩
  · intro p hp
    obtain ⟨k, e, hk, rfl⟩ := mem_idxFrom.mp hp
    have hem : e ∈ es := List.mem_of_getElem? hk
    refine ⟨by simp only [Nat.zero_add]; exact hk, Or.inl ⟨by simp only [hctx e hem], hf e hem⟩⟩
  · have h := pairwise_idxFrom_hb (pre := []) (dom := dom) (dur := dur) hctx hf
    simpa only [List.length_nil, List.nil_append] using h

/-- Context `0` is in its starting domain at every index of a list without
    switches and spawns. -/
theorem domainAt_zero_ofList {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    (hsw : ∀ (i c d : Nat) shp, evs[i]? ≠ some (Ev.switchDomain c d shp))
    (hsp : ∀ (i c₀ c d : Nat), evs[i]? ≠ some (Ev.spawn c₀ c d)) (i : Nat) :
    (Execution.ofList evs dom dur).DomainAt 0 i (dom 0) := by
  refine Or.inr ⟨?_, Or.inr ⟨?_, rfl⟩⟩
  · intro s d' _ hs
    exact (hsw s 0 d' hs).elim
  · intro s c₀ d' hs _
    exact (hsp s c₀ 0 d' hs).elim

/-- The tick and touch owed after an instruction of context `0`, at the
    timing-cell state `0` the reference hardware keeps. -/
theorem thread_tick_touch0 {x : Execution} {code : Code} {hw : Hw} {t1 : TCtl}
    {ins : Instr} {v : View} {tch : Touch} {rd : Bool} {i j : Nat} {evs : List (Nat × Ev)}
    (hu : x.uarchAt i (hw.timingCell 0) = 0)
    (hdur : hw.dur ins 0 v = 1) (hads : ins.readsArrival = rd)
    (htouch : hw.touch (x.uarchAt j (hw.timingCell 0)) ins tch = 0)
    (htc : hw.timingCell 0 = 0)
    (ht : Thread x code hw 0 { t1 with owed := none } evs) :
    Thread x code hw 0
      { t1 with owed := some ⟨ins, v, tch, hw.timingCell 0, 0, false⟩ }
      ((i, .tick 0 1 rd) :: (j, .touch 0 0 0) :: evs) := by
  have ht2 : Thread x code hw 0
      { t1 with owed := some ⟨ins, v, tch, hw.timingCell 0, 0, true⟩ }
      ((j, .touch 0 0 0) :: evs) := by
    rw [show (.touch 0 0 0 : Ev) =
        .touch 0 (hw.timingCell 0) (hw.touch (x.uarchAt j (hw.timingCell 0)) ins tch) from by
      rw [htouch, htc]]
    exact @Thread.touch x code hw 0
      { t1 with owed := some ⟨ins, v, tch, hw.timingCell 0, 0, true⟩ }
      ⟨ins, v, tch, hw.timingCell 0, 0, true⟩ j evs rfl rfl ht
  rw [show (.tick 0 1 rd : Ev) = .tick 0 (hw.dur ins 0 v) ins.readsArrival from by
    simp only [hdur, hads]]
  exact @Thread.tick x code hw 0
    { t1 with owed := some ⟨ins, v, tch, hw.timingCell 0, 0, false⟩ }
    ⟨ins, v, tch, hw.timingCell 0, 0, false⟩ i ((j, .touch 0 0 0) :: evs) rfl rfl hu ht2

/-- One emitting instruction of context `0` followed by its tick and touch. -/
theorem thread_emit_tick_touch0 {x : Execution} {code : Code} {hw : Hw} {t t1 : TCtl}
    {ins : Instr} {ev : Ev} {rd : Bool} {i j k : Nat} {evs : List (Nat × Ev)}
    (howed : t.owed = none) (hinstr : code.instr t.pc = some ins)
    (hemits : Emits x hw (fun ins' => hw.dur ins' 0 (t.view ins')) 0 i
      (t.atJoin code.joinAt) ins ev t1)
    (hdom : x.DomainAt 0 i 0)
    (hu : x.uarchAt j (hw.timingCell 0) = 0)
    (hdur : hw.dur ins 0 (t.view ins) = 1) (hads : ins.readsArrival = rd)
    (htouch : hw.touch (x.uarchAt k (hw.timingCell 0)) ins (t.touchOf t1 ins) = 0)
    (htc : hw.timingCell 0 = 0)
    (ht : Thread x code hw 0 { t1 with owed := none } evs) :
    Thread x code hw 0 t ((i, ev) :: (j, .tick 0 1 rd) :: (k, .touch 0 0 0) :: evs) :=
  Thread.emit 0 0 howed hinstr hemits hdom
    (thread_tick_touch0 hu hdur hads htouch htc ht)

/-- One silent instruction of context `0` followed by its tick and touch. -/
theorem thread_silent_tick_touch0 {x : Execution} {code : Code} {hw : Hw} {t t1 : TCtl}
    {ins : Instr} {rd : Bool} {i j : Nat} {evs : List (Nat × Ev)}
    (howed : t.owed = none) (hinstr : code.instr t.pc = some ins)
    (hsilent : Silent x hw.hash 0 i (t.atJoin code.joinAt) ins t1)
    (hdom : x.DomainAt 0 i 0)
    (hu : x.uarchAt i (hw.timingCell 0) = 0)
    (hdur : hw.dur ins 0 (t.view ins) = 1) (hads : ins.readsArrival = rd)
    (htouch : hw.touch (x.uarchAt j (hw.timingCell 0)) ins (t.touchOf t1 ins) = 0)
    (htc : hw.timingCell 0 = 0)
    (ht : Thread x code hw 0 { t1 with owed := none } evs) :
    Thread x code hw 0 t ((i, .tick 0 1 rd) :: (j, .touch 0 0 0) :: evs) :=
  Thread.silent 0 0 howed hinstr hsilent hdom
    (thread_tick_touch0 hu hdur hads htouch htc ht)

end Gabbro.Core.Goal.M1.RefAB3
