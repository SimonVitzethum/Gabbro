module

public import Core.Trusted.Proofs.Runs.SecureAEndTail

/- Reading answers after the end as B events: the read run of an extended ending run is the prefix's
read run with the answers appended, and the timed inputs, timed outputs and secrets at level `0` of
the extended run are the prefix's (the answers are above `0`; with payload `0` they are secret-free). -/

@[expose] public section

namespace Gabbro.Core.Ref

open Gabbro.Core.Axiomatic

/-- Two functions agreeing on a list agree in `filterMap` over it. -/
theorem filterMap_congr_mem_local {α β : Type} {f g : α → Option β} :
    ∀ l : List α, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a t ih =>
      intro h
      rw [List.filterMap_cons, List.filterMap_cons, h a (List.mem_cons.mpr (Or.inl rfl)),
        ih fun x hx => h x (List.mem_cons.mpr (Or.inr hx))]

/-- Two functions agreeing on a list agree in `flatMap` over it. -/
theorem flatMap_congr_mem_local {α β : Type} {f g : α → List β} :
    ∀ l : List α, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a t ih =>
      intro h
      rw [List.flatMap_cons, List.flatMap_cons, h a (List.mem_cons.mpr (Or.inl rfl)),
        ih fun x hx => h x (List.mem_cons.mpr (Or.inr hx))]

/-- `flatMap` over an append is the append of the `flatMap`s. -/
theorem flatMap_append_local {α β : Type} (f : α → List β) (l₁ l₂ : List α) :
    (l₁ ++ l₂).flatMap f = l₁.flatMap f ++ l₂.flatMap f := by
  induction l₁ with
  | nil => rfl
  | cons a l₁ ih => simp only [List.cons_append, List.flatMap_cons, ih, List.append_assoc]

/-- A range over a sum splits at the first summand. -/
theorem range_add_local (m n : Nat) :
    List.range (m + n) = List.range m ++ (List.range n).map (m + ·) := by
  induction n with
  | zero => simp only [Nat.add_zero, List.range_zero, List.map_nil, List.append_nil]
  | succ n ih =>
      rw [show m + (n + 1) = (m + n) + 1 by omega, List.range_succ, ih, List.range_succ]
      simp only [List.map_append, List.map_singleton, List.append_assoc]

/-- Reading a run appends: the reading over the first part, then over the second. -/
theorem readRun_append (rs₁ rs₂ : List Step) (s : State) (evs : List Ev) :
    AB.readRun s evs (rs₁ ++ rs₂) =
      AB.readRun (rs₁.foldl Step.apply s) (AB.readRun s evs rs₁) rs₂ := by
  induction rs₁ generalizing s evs with
  | nil => rfl
  | cons r rs₁ ih =>
      show AB.readRun (r.apply s) (evs ++ [AB.readStep s evs r]) (rs₁ ++ rs₂) =
        AB.readRun (rs₁.foldl Step.apply (r.apply s))
          (AB.readRun (r.apply s) (evs ++ [AB.readStep s evs r]) rs₁) rs₂
      exact ih _ _

/-- Reading answers appends them as answer events. -/
theorem readRun_recv_suffix (P : Msg → Prop) : ∀ (s : State) (evs : List Ev)
    (suf : List (Option CEv × CSys)),
    (∀ p ∈ suf, ∃ c m, p.1 = some (.env (.recv c m)) ∧ P m) →
    ∃ evs', AB.readRun s evs (emitted CEv.emit (suf.map Prod.fst)) = evs ++ evs' ∧
      ∀ e ∈ evs', ∃ c m, e = .recv c (AB.toMessage m) ∧ P m := by
  intro s evs suf
  induction suf generalizing s evs with
  | nil =>
      intro _
      exact ⟨[], by simp only [List.map_nil, emitted, List.flatMap_nil, AB.readRun,
        List.append_nil], fun e he => absurd he List.not_mem_nil⟩
  | cons p suf ih =>
      intro h
      obtain ⟨c, m, hp1, hPm⟩ := h p (List.mem_cons_self)
      obtain ⟨evs', hevs', hmem⟩ := ih (Step.apply s (.recv c m))
        (evs ++ [AB.readStep s evs (.recv c m)])
        (fun q hq => h q (List.mem_cons_of_mem p hq))
      refine ⟨AB.readStep s evs (.recv c m) :: evs', ?_, ?_⟩
      · have hem : emitted CEv.emit ((p :: suf).map Prod.fst) =
            Step.recv c m :: emitted CEv.emit (suf.map Prod.fst) := by
          simp only [List.map_cons, emitted, List.flatMap_cons, hp1, CEv.emit,
            List.singleton_append]
        rw [hem]
        show AB.readRun (Step.apply s (.recv c m)) (evs ++ [AB.readStep s evs (.recv c m)]) _ = _
        rw [hevs']
        simp only [List.append_assoc, List.singleton_append]
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨c, m, rfl, hPm⟩
        · exact hmem e he

/-- The reading of an extended run is the prefix's reading with the answers appended. -/
theorem aReadOf_append {tr suf : List (Option CEv × CSys)} {P : Msg → Prop}
    (h : ∀ p ∈ suf, ∃ c m, p.1 = some (.env (.recv c m)) ∧ P m) :
    ∃ E', aReadOf (tr ++ suf) = Execution.ofList
        (AB.readRun (State.empty (fun _ => 0) none) [] (emitted CEv.emit (tr.map Prod.fst)) ++ E')
        (fun _ => 0) none ∧
      ∀ e ∈ E', ∃ c m, e = .recv c (AB.toMessage m) ∧ P m := by
  obtain ⟨E', hE', hmem⟩ := readRun_recv_suffix P
    ((emitted CEv.emit (tr.map Prod.fst)).foldl Step.apply (State.empty (fun _ => 0) none))
    (AB.readRun (State.empty (fun _ => 0) none) [] (emitted CEv.emit (tr.map Prod.fst))) suf h
  refine ⟨E', ?_, hmem⟩
  unfold aReadOf
  congr 1
  rw [List.map_append]
  simp only [emitted, List.flatMap_append]
  rw [readRun_append]
  exact hE'

/-- The timeline before an index in the prefix is the prefix's timeline. -/
theorem timelineBefore_ofList_append_left {E E' : List Ev} {dom : Ctx → Nat}
    {dur : Option (Nat × Nat)} {m : Nat} (hm : m ≤ E.length) :
    (Execution.ofList (E ++ E') dom dur).timelineBefore m =
      (Execution.ofList E dom dur).timelineBefore m := by
  unfold Execution.timelineBefore
  apply filterMap_congr_mem_local
  intro j hj
  rw [List.mem_range] at hj
  show (((E ++ E')[j]?).bind Ev.tickOf) = ((E[j]?).bind Ev.tickOf)
  rw [List.getElem?_append_left (by omega)]

/-- The wall time of a prefix index is the prefix's wall time: appended answers have no tick. -/
theorem wallAt_ofList_append_recv {E E' : List Ev} {dom : Ctx → Nat}
    {dur : Option (Nat × Nat)} (hE' : ∀ e ∈ E', ∃ c m, e = .recv c m)
    {i : Nat} (hi : i < E.length) (w : List (Ctx × Nat) → Nat) :
    (Execution.ofList (E ++ E') dom dur).wallAt w i =
      (Execution.ofList E dom dur).wallAt w i := by
  have hev : ∀ j, j < E.length → (E ++ E')[j]? = E[j]? :=
    fun j hj => List.getElem?_append_left hj
  have hfilter : (List.range (E ++ E').length).filter (fun j => i ≤ j ∧
        (((E ++ E')[j]?).bind Ev.tickOf).any fun p => p.1 = ((E ++ E')[i]?).elim 0 Ev.ctx) =
      (List.range E.length).filter (fun j => i ≤ j ∧
        ((E[j]?).bind Ev.tickOf).any fun p => p.1 = (E[i]?).elim 0 Ev.ctx) := by
    rw [List.length_append, range_add_local, List.filter_append]
    have hnil : ((List.range E'.length).map (fun j => E.length + j)).filter (fun j => i ≤ j ∧
          (((E ++ E')[j]?).bind Ev.tickOf).any fun p =>
            p.1 = ((E ++ E')[i]?).elim 0 Ev.ctx) = [] := by
      rw [List.filter_eq_nil_iff]
      intro j hj
      rw [List.mem_map] at hj
      obtain ⟨k, hk, rfl⟩ := hj
      rw [List.getElem?_append_right (show E.length ≤ E.length + k by omega),
        Nat.add_sub_cancel_left]
      cases hEv : E'[k]? with
      | none =>
          intro hcon
          simp only [Option.bind_none, Option.any_none, Bool.false_eq_true, decide_eq_true_eq] at hcon
          exact hcon.2
      | some e' =>
          have he'mem : e' ∈ E' := List.mem_of_getElem? hEv
          obtain ⟨c, m, rfl⟩ := hE' e' he'mem
          intro hcon
          simp only [Ev.tickOf, Option.bind_some, Option.any_none, Bool.false_eq_true,
            decide_eq_true_eq] at hcon
          exact hcon.2
    rw [hnil, List.append_nil]
    apply List.filter_congr
    intro j hj
    rw [List.mem_range] at hj
    rw [hev j hj, hev i hi]
  have hFle : (if (E[i]?).any Ev.hasTick then
        (((List.range E.length).filter (fun j => i ≤ j ∧
          ((E[j]?).bind Ev.tickOf).any fun p => p.1 = (E[i]?).elim 0 Ev.ctx)).head?.map
            (· + 1)).getD i else i) ≤ E.length := by
    by_cases ht : (E[i]?).any Ev.hasTick = true
    · rw [if_pos ht]
      cases hhead : ((List.range E.length).filter (fun j => i ≤ j ∧
          ((E[j]?).bind Ev.tickOf).any fun p => p.1 = (E[i]?).elim 0 Ev.ctx)).head? with
      | none =>
          simp only [hhead, Option.map_none, Option.getD_none]
          omega
      | some j0 =>
          have hj0 : j0 ∈ (List.range E.length).filter (fun j => i ≤ j ∧
              ((E[j]?).bind Ev.tickOf).any fun p => p.1 = (E[i]?).elim 0 Ev.ctx) :=
            List.mem_of_head? hhead
          rw [List.mem_filter, List.mem_range] at hj0
          simp only [hhead, Option.map_some, Option.getD_some]
          omega
    · rw [if_neg ht]
      omega
  unfold Execution.wallAt
  show w ((Execution.ofList (E ++ E') dom dur).timelineBefore
      (if (E ++ E')[i]?.any Ev.hasTick then
        (((List.range (E ++ E').length).filter (fun j => i ≤ j ∧
          (((E ++ E')[j]?).bind Ev.tickOf).any fun p =>
            p.1 = ((E ++ E')[i]?).elim 0 Ev.ctx)).head?.map (· + 1)).getD i else i)) =
    w ((Execution.ofList E dom dur).timelineBefore
      (if E[i]?.any Ev.hasTick then
        (((List.range E.length).filter (fun j => i ≤ j ∧
          ((E[j]?).bind Ev.tickOf).any fun p => p.1 = (E[i]?).elim 0 Ev.ctx)).head?.map
            (· + 1)).getD i else i))
  rw [hfilter, hev i hi]
  exact congrArg w (timelineBefore_ofList_append_left hFle)

/-- Reading an answer above level `0` is no timed input at level `0`. -/
theorem inputOf_recv_label1 {x : Execution} {c : Ctx} {m : Message} (hm : m.label = 1) (i : Nat) :
    x.inputOf declIso.outside declIso.clearance 0 i (some (.recv c m)) = none := by
  show (if Flows m.label 0 then some (Input.answer c m.qid m.label m.payload) else none) = none
  rw [hm, if_neg (show ¬Flows (1 : Nat) 0 from by decide)]

/-- No timed input at level `0` in an extended run whose prefix has none and whose answers are
above `0`. -/
theorem lowInputs_ofList_append_recv {E E' : List Ev}
    (hE : ∀ e ∈ E, match e with
      | .access .. | .crash | .fault .. => False
      | .recv _ m => m.label = 1
      | _ => True)
    (hE' : ∀ e ∈ E', ∃ c m, e = .recv c m ∧ m.label = 1) :
    (Execution.ofList (E ++ E') (fun _ => 0) none).lowInputs declIso.outside declIso.clearance hwEnd.wall
      hwEnd.isolated 0 = [] := by
  unfold Execution.lowInputs
  rw [List.filterMap_eq_nil_iff]
  intro i hi
  rw [List.mem_range] at hi
  have hsize : (Execution.ofList (E ++ E') (fun _ => 0) none).size = (E ++ E').length := rfl
  rw [hsize, List.length_append] at hi
  have hnone : (Execution.ofList (E ++ E') (fun _ => 0) none).inputOf declIso.outside declIso.clearance 0 i
      ((Execution.ofList (E ++ E') (fun _ => 0) none).event i) = none := by
    by_cases hiE : i < E.length
    · have hev : (E ++ E')[i]? = E[i]? := List.getElem?_append_left hiE
      cases hEv : E[i]? with
      | none =>
          rw [List.getElem?_eq_none_iff] at hEv
          omega
      | some e =>
          have heE : e ∈ E := List.mem_of_getElem? hEv
          have hm := hE e heE
          have hevi : (Execution.ofList (E ++ E') (fun _ => 0) none).event i = some e := by
            show (E ++ E')[i]? = some e
            rw [hev, hEv]
          rw [hevi]
          cases e <;> first
            | exact inputOf_recv_label1 hm i
            | exact False.elim hm
            | rfl
    · have hev : (E ++ E')[i]? = E'[i - E.length]? :=
        List.getElem?_append_right (by omega)
      cases hEv : E'[i - E.length]? with
      | none =>
          rw [List.getElem?_eq_none_iff] at hEv
          omega
      | some e' =>
          have he'E' : e' ∈ E' := List.mem_of_getElem? hEv
          obtain ⟨c, m, rfl, hm⟩ := hE' e' he'E'
          have hevi : (Execution.ofList (E ++ E') (fun _ => 0) none).event i =
              some (.recv c m) := by
            show (E ++ E')[i]? = some (.recv c m)
            rw [hev, hEv]
          rw [hevi]
          exact inputOf_recv_label1 hm i
  rw [hnone]
  rfl

/-- A `flatMap` whose values all vanish vanishes. -/
theorem flatMap_eq_nil_of_forall {α β : Type} {f : α → List β} {l : List α}
    (h : ∀ x ∈ l, f x = []) : l.flatMap f = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.flatMap_cons, h a (List.mem_cons_self),
        ih (fun x hx => h x (List.mem_cons_of_mem a hx)), List.append_nil]

/-- Appended answers above level `0` contribute no timed output at level `0`, and the prefix's
observations keep their times. -/
theorem lowOutputs_ofList_append_recv {E E' : List Ev}
    (hE : ∀ e ∈ E, match e with
      | .access .. | .alloc .. | .erase .. | .free .. | .quarantine .. | .revoke .. |
          .protect .. | .wrap .. | .clockRead .. => False
      | _ => True)
    (hE' : ∀ e ∈ E', ∃ c m, e = .recv c m ∧ m.label = 1) :
    (Execution.ofList (E ++ E') (fun _ => 0) none).lowOutputs hwEnd declIso.outside
        hwEnd.confined declIso.clearance declIso.release declIso.level hwEnd.isolated 0 =
      (Execution.ofList E (fun _ => 0) none).lowOutputs hwEnd declIso.outside hwEnd.confined
        declIso.clearance declIso.release declIso.level hwEnd.isolated 0 := by
  have hE'wall : ∀ e ∈ E', ∃ c m, e = .recv c m := fun e he => by
    obtain ⟨c, m, h1, -⟩ := hE' e he
    exact ⟨c, m, h1⟩
  unfold Execution.lowOutputs
  have hsize : (Execution.ofList (E ++ E') (fun _ => 0) none).size = E.length + E'.length := by
    show (E ++ E').length = _
    rw [List.length_append]
  rw [hsize, range_add_local, flatMap_append_local]
  have hnil : ((List.range E'.length).map (fun j => E.length + j)).flatMap (fun i =>
      (((Execution.ofList (E ++ E') (fun _ => 0) none).obsOf hwEnd declIso.outside
          hwEnd.confined declIso.clearance declIso.release 0 i
          ((Execution.ofList (E ++ E') (fun _ => 0) none).event i)).toList.map
            (fun o => (o, (Execution.ofList (E ++ E') (fun _ => 0) none).wallAt hwEnd.wall i)) ++
        ((Execution.ofList (E ++ E') (fun _ => 0) none).viewOf declIso.outside
          declIso.level 0 i).toList.map
            (fun o => (o, (Execution.ofList (E ++ E') (fun _ => 0) none).timeAt hwEnd.wall
              hwEnd.isolated i)))) = [] := by
    apply flatMap_eq_nil_of_forall
    intro j hj
    rw [List.mem_map] at hj
    obtain ⟨k, hk, rfl⟩ := hj
    have hev : (Execution.ofList (E ++ E') (fun _ => 0) none).event (E.length + k) =
        E'[k]? := by
      show (E ++ E')[E.length + k]? = E'[k]?
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    cases hEv : E'[k]? with
    | none =>
        have hview : (Execution.ofList (E ++ E') (fun _ => 0) none).viewOf declIso.outside
            declIso.level 0 (E.length + k) = none := by
          unfold Execution.viewOf
          rw [hev, hEv]
        rw [hev, hEv, hview]
        rfl
    | some e' =>
        obtain ⟨c, m, rfl, -⟩ := hE' e' (List.mem_of_getElem? hEv)
        have hview : (Execution.ofList (E ++ E') (fun _ => 0) none).viewOf declIso.outside
            declIso.level 0 (E.length + k) = none := by
          unfold Execution.viewOf
          rw [hev, hEv]
        rw [hev, hEv, hview]
        rfl
  rw [hnil, List.append_nil]
  apply flatMap_congr_mem_local
  intro i hi
  rw [List.mem_range] at hi
  have hevi : (Execution.ofList (E ++ E') (fun _ => 0) none).event i =
      (Execution.ofList E (fun _ => 0) none).event i := by
    show (E ++ E')[i]? = E[i]?
    rw [List.getElem?_append_left hi]
  have hwall : (Execution.ofList (E ++ E') (fun _ => 0) none).wallAt hwEnd.wall i =
      (Execution.ofList E (fun _ => 0) none).wallAt hwEnd.wall i :=
    wallAt_ofList_append_recv hE'wall hi hwEnd.wall
  cases hEv : (Execution.ofList E (fun _ => 0) none).event i with
  | none =>
      have hv1 : (Execution.ofList (E ++ E') (fun _ => 0) none).viewOf declIso.outside
          declIso.level 0 i = none := by
        unfold Execution.viewOf
        rw [hevi, hEv]
      have hv2 : (Execution.ofList E (fun _ => 0) none).viewOf declIso.outside
          declIso.level 0 i = none := by
        unfold Execution.viewOf
        rw [hEv]
      rw [hevi, hEv, hv1, hv2]
      rfl
  | some e =>
      have heE : e ∈ E := List.mem_of_getElem? hEv
      have hm := hE e heE
      have hobs : (Execution.ofList (E ++ E') (fun _ => 0) none).obsOf hwEnd declIso.outside
            hwEnd.confined declIso.clearance declIso.release 0 i (some e) =
          (Execution.ofList E (fun _ => 0) none).obsOf hwEnd declIso.outside hwEnd.confined
            declIso.clearance declIso.release 0 i (some e) := by
        cases e <;> first | exact False.elim hm | rfl
      have hv1 : (Execution.ofList (E ++ E') (fun _ => 0) none).viewOf declIso.outside
            declIso.level 0 i = none := by
        unfold Execution.viewOf
        rw [hevi, hEv]
        cases e <;> first | exact False.elim hm | rfl
      have hv2 : (Execution.ofList E (fun _ => 0) none).viewOf declIso.outside
            declIso.level 0 i = none := by
        unfold Execution.viewOf
        rw [hEv]
        cases e <;> first | exact False.elim hm | rfl
      rw [hevi, hEv, hobs, hv1, hv2, hwall]
      simp only [Option.toList_none, List.map_nil, List.append_nil]

/-- An extended run whose prefix is secret-free at level `0` and whose answers are above `0` with
payload `0` is secret-free at level `0`. -/
theorem secretsZero_ofList_append_recv {E E' : List Ev}
    (hE : ∀ e ∈ E, match e with
      | .access .. => False
      | .recv _ m => m.label = 1 ∧ m.payload = 0
      | _ => True)
    (hE' : ∀ e ∈ E', ∃ c m, e = .recv c m ∧ m.label = 1 ∧ m.payload = 0) :
    (Execution.ofList (E ++ E') (fun _ => 0) none).SecretsZero declIso.outside declIso.clearance 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c m hi _
    by_cases hiE : i < E.length
    · have hEv : E[i]? = some (.recv c m) := by
        have h1' : (E ++ E')[i]? = some (.recv c m) := hi
        rw [List.getElem?_append_left hiE] at h1'
        exact h1'
      exact (hE _ (List.mem_of_getElem? hEv)).2
    · have hEv : E'[i - E.length]? = some (.recv c m) := by
        have h1' : (E ++ E')[i]? = some (.recv c m) := hi
        rw [List.getElem?_append_right (by omega)] at h1'
        exact h1'
      obtain ⟨c', m', heq, -, hpayload⟩ := hE' _ (List.mem_of_getElem? hEv)
      cases heq
      exact hpayload
  · intro i h e a d hi hout _ _
    by_cases hiE : i < E.length
    · have hEv : E[i]? = some (.access h e a d) := by
        have h1' : (E ++ E')[i]? = some (.access h e a d) := hi
        rw [List.getElem?_append_left hiE] at h1'
        exact h1'
      exact False.elim (hE _ (List.mem_of_getElem? hEv))
    · have hEv : E'[i - E.length]? = some (.access h e a d) := by
        have h1' : (E ++ E')[i]? = some (.access h e a d) := hi
        rw [List.getElem?_append_right (by omega)] at h1'
        exact h1'
      obtain ⟨c, m, heq, -, -⟩ := hE' _ (List.mem_of_getElem? hEv)
      cases heq
  · intro i c b sz g o l k pu du ly shp hi hout _
    by_cases hiE : i < E.length
    · have hEv : E[i]? = some (.access h e a d) := by
        have h1' : (E ++ E')[i]? = some (.access h e a d) := hi
        rw [List.getElem?_append_left hiE] at h1'
        exact h1'
      exact False.elim (hE _ (List.mem_of_getElem? hEv))
    · have hEv : E'[i - E.length]? = some (.access h e a d) := by
        have h1' : (E ++ E')[i]? = some (.access h e a d) := hi
        rw [List.getElem?_append_right (by omega)] at h1'
        exact h1'
      obtain ⟨c, m, heq, -, -⟩ := hE' _ (List.mem_of_getElem? hEv)
      cases heq
  · intro i c d hh a hi hout _ _
    by_cases hiE : i < E.length
    · have hEv : E[i]? = some (.access h e a d) := by
        have h1' : (E ++ E')[i]? = some (.access h e a d) := hi
        rw [List.getElem?_append_left hiE] at h1'
        exact h1'
      exact False.elim (hE _ (List.mem_of_getElem? hEv))
    · have hEv : E'[i - E.length]? = some (.access h e a d) := by
        have h1' : (E ++ E')[i]? = some (.access h e a d) := hi
        rw [List.getElem?_append_right (by omega)] at h1'
        exact h1'
      obtain ⟨c, m, heq, -, -⟩ := hE' _ (List.mem_of_getElem? hEv)
      cases heq
  · intro i c d hh hi hout _
    by_cases hiE : i < E.length
    · have hEv : E[i]? = some (.access h e a d) := by
        have h1' : (E ++ E')[i]? = some (.access h e a d) := hi
        rw [List.getElem?_append_left hiE] at h1'
        exact h1'
      exact False.elim (hE _ (List.mem_of_getElem? hEv))
    · have hEv : E'[i - E.length]? = some (.access h e a d) := by
        have h1' : (E ++ E')[i]? = some (.access h e a d) := hi
        rw [List.getElem?_append_right (by omega)] at h1'
        exact h1'
      obtain ⟨c, m, heq, -, -⟩ := hE' _ (List.mem_of_getElem? hEv)
      cases heq

end Gabbro.Core.Ref
