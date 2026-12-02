module

public import Core.Trusted.Proofs.AB.Read.Access
public import Core.Trusted.Proofs.Code.Faithful

/-
  Three runtime axioms of B hold for the reading of a crash-free code run that keeps A's guarantees: a read
  names an earlier write of its address and returns its value (`ReadsFromReal`), no write of the address lies
  between the write a read names and the read (`coherent`), and every answer answers a question asked before
  it (`AskProvenance`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

theorem readStep_access_inv {s : State} {evs : List Ev} {r : Step} {h : Handle} {e : Event} {a : Option Nat}
    {d : Nat} (hr : readStep s evs r = .access h e a d) :
    ∃ c via ev authBy, r = .access c via ev authBy d ∧ e = { ev with rf := ev.rf.bind (accessIndex evs) } := by
  cases r with
  | access c via ev authBy dur =>
    cases hr
    exact ⟨c, via, ev, authBy, rfl, rfl⟩
  | _ => cases hr

theorem readStep_recv_inv {s : State} {evs : List Ev} {r : Step} {c : Ctx} {m : Message}
    (hr : readStep s evs r = .recv c m) : ∃ m', r = .recv c m' ∧ m = toMessage m' := by
  cases r with
  | recv c' m' =>
    cases hr
    exact ⟨m', rfl, rfl⟩
  | _ => cases hr

/-- The reading of a run starts with the reading of each of its prefixes. -/
theorem reading_prefix (s₀ : State) (run : Run) (j : Nat) :
    ∃ l, readRun s₀ [] run = readRun s₀ [] (run.take j) ++ l := by
  obtain ⟨l, hl⟩ := readRun_prefix (s₀.after (run.take j)) (readRun s₀ [] (run.take j)) (run.drop j)
  exact ⟨l, by rw [← hl, ← readRun_append, List.take_append_drop]⟩

theorem reading_get_prefix (s₀ : State) (run : Run) {i j : Nat} (hij : i < j) (hj : j ≤ run.length) :
    (readRun s₀ [] run)[i]? = (readRun s₀ [] (run.take j))[i]? := by
  obtain ⟨l, hl⟩ := reading_prefix s₀ run j
  rw [hl, List.getElem?_append_left]
  rw [readRun_take_length s₀ run hj]
  exact hij

/-- No write of the address follows the last write `lastWriteAt` names. -/
theorem lastWriteAt_max {es : List Event} {l k k' : Nat} (h : lastWriteAt es l = some k) (hlt : k < k')
    {w : Event} (hw : es[k']? = some w) (hwr : w.kind.writes = true) (hloc : w.loc = l) : False := by
  unfold lastWriteAt at h
  obtain ⟨_, i, hi, hik, hbefore⟩ := List.find?_eq_some_iff_getElem.mp h
  have hk' : k' < es.length := (List.getElem?_eq_some_iff.mp hw).1
  simp only [List.getElem_reverse, List.getElem_range, List.length_range] at hik
  simp only [List.length_reverse, List.length_range] at hi
  have hb := hbefore (es.length - 1 - k') (by omega)
  simp only [List.getElem_reverse, List.getElem_range, List.length_range] at hb
  rw [show es.length - 1 - (es.length - 1 - k') = k' by omega, hw] at hb
  simp only [hwr, hloc, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true] at hb

/-- The questions a step asks. -/
def stepAsked : Step → List Nat
  | .ask _ q => [q]
  | _ => []

theorem apply_asked_eq (s : State) (r : Step) : (Step.apply s r).asked = s.asked ++ stepAsked r := by
  cases r <;> first | rfl | exact (List.append_nil _).symm

theorem take_succ_get {run : Run} {i : Nat} (hi : i < run.length) : run.take (i + 1) = run.take i ++ [run[i]] := by
  rw [List.take_succ, List.getElem?_eq_getElem hi]
  rfl

theorem after_snoc (s : State) (xs : Run) (r : Step) : s.after (xs ++ [r]) = Step.apply (s.after xs) r := by
  unfold State.after
  rw [List.foldl_append]
  rfl

/-- A question asked before a point of the run was asked by a step before it. -/
theorem asked_origin (dom : Ctx → Domain) (run : Run) :
    ∀ i, i ≤ run.length → ∀ q, q ∈ ((State.empty dom).after (run.take i)).asked →
      ∃ k c, k < i ∧ run[k]? = some (.ask c q) := by
  intro i
  induction i with
  | zero =>
    intro _ q hq
    exact absurd (hq : q ∈ ([] : List Nat)) List.not_mem_nil
  | succ i ih =>
    intro hi q hq
    have hil : i < run.length := by omega
    rw [take_succ_get hil, after_snoc, apply_asked_eq, List.mem_append] at hq
    rcases hq with hq | hq
    · obtain ⟨k, c, hk, hr⟩ := ih (by omega) q hq
      exact ⟨k, c, by omega, hr⟩
    · cases hr : run[i] with
      | ask c q' =>
        rw [hr] at hq
        have hqq : q = q' := List.mem_singleton.mp hq
        refine ⟨i, c, by omega, ?_⟩
        rw [List.getElem?_eq_getElem hil, hr, hqq]
      | _ =>
        rw [hr] at hq
        exact absurd hq List.not_mem_nil

/-- Reads of the reading name earlier writes of their address and return their values. -/
theorem reading_readsFrom {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom) run (Origin decl hw)) (hnc : ∀ r ∈ run, r ≠ .crash)
    (hconf : Confinement (State.empty dom) run) (hout : OutsideCleared decl (State.empty dom) run)
    (hf : Faithful (State.empty dom) run) :
    ReadsFromReal (Execution.ofList (readRun (State.empty dom) [] run) dom) := by
  intro j h e a d i hj hrf
  have hsw := reading_sw_forward dom horig hnc hconf hout hf
  have hj' : (readRun (State.empty dom) [] run)[j]? = some (.access h e a d) := hj
  obtain ⟨hk, he⟩ := reading_at hj'
  obtain ⟨c, via, ev, authBy, hr, rfl⟩ := readStep_access_inv he.symm
  have hfj := allSteps_at hf hk
  rw [hr] at hfj
  have hrf' : ev.rf.bind (accessIndex (readRun (State.empty dom) [] (run.take j))) = some i := hrf
  obtain ⟨kk, hkk, hidx⟩ := Option.bind_eq_some_iff.mp hrf'
  obtain ⟨w, hw, hwr, hwloc, hwval⟩ := hfj.2.1 kk hkk
  have hinv := accInv_readRun (State.empty dom) [] (run.take j) (accInv_empty dom)
  obtain ⟨h', e', a', d', he', hnr⟩ := hinv.2 kk i w hidx hw
  have hil : i < j := by
    have := accessIndices_lt (List.mem_of_getElem? hidx)
    rwa [readRun_take_length (State.empty dom) run (Nat.le_of_lt hk)] at this
  have hkind : e'.kind = w.kind := (congrArg Event.kind hnr : (noRf e').kind = (noRf w).kind)
  refine ⟨h', e', a', d', ?_, ?_, ?_, ?_, ?_⟩
  · show (readRun (State.empty dom) [] run)[i]? = _
    rw [reading_get_prefix (State.empty dom) run hil (Nat.le_of_lt hk)]
    exact he'
  · rw [hkind]
    exact hwr
  · exact (congrArg Event.loc hnr : (noRf e').loc = (noRf w).loc).trans hwloc
  · intro hb
    have := hb_forward_of (ofList_po_forward _ dom) hsw hb
    omega
  · intro hread
    exact (hwval hread).trans (congrArg Event.value hnr : (noRf e').value = (noRf w).value).symm

/-- No write of the address lies between the write a read of the reading names and the read. -/
theorem reading_coherent {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom) run (Origin decl hw)) (hnc : ∀ r ∈ run, r ≠ .crash)
    (hconf : Confinement (State.empty dom) run) (hout : OutsideCleared decl (State.empty dom) run)
    (hf : Faithful (State.empty dom) run) :
    ∀ j h e a d w, (Execution.ofList (readRun (State.empty dom) [] run) dom).event j = some (.access h e a d) →
      e.rf = some w → ∀ w', (Execution.ofList (readRun (State.empty dom) [] run) dom).WritesAt w' e.loc →
      Hb (Execution.ofList (readRun (State.empty dom) [] run) dom) w w' →
      ¬ Hb (Execution.ofList (readRun (State.empty dom) [] run) dom) w' j := by
  intro j h e a d w hj hrf w' hw' hb1 hb2
  have hsw := reading_sw_forward dom horig hnc hconf hout hf
  have hlt1 := hb_forward_of (ofList_po_forward _ dom) hsw hb1
  have hlt2 := hb_forward_of (ofList_po_forward _ dom) hsw hb2
  have hj' : (readRun (State.empty dom) [] run)[j]? = some (.access h e a d) := hj
  obtain ⟨hk, he⟩ := reading_at hj'
  obtain ⟨c, via, ev, authBy, hr, rfl⟩ := readStep_access_inv he.symm
  have hrf' : ev.rf.bind (accessIndex (readRun (State.empty dom) [] (run.take j))) = some w := hrf
  obtain ⟨kk, hkk, hidx⟩ := Option.bind_eq_some_iff.mp hrf'
  have ho := allSteps_at horig hk
  rw [hr] at ho
  have hlast : readsFrom ((State.empty dom).after (run.take j)) ev.loc = some kk := by
    rcases ho with ⟨_, _, _, _, _, hp⟩ | ho
    · exact hp kk hkk
    · obtain ⟨_, _, _, _, _, hnone, _⟩ := ho
      rw [hnone] at hkk
      cases hkk
  have hlw : lastWriteAt ((State.empty dom).after (run.take j)).events ev.loc = some kk := by
    unfold readsFrom at hlast
    cases hl : lastWriteAt ((State.empty dom).after (run.take j)).events ev.loc with
    | none =>
      rw [hl] at hlast
      cases hlast
    | some i0 =>
      rw [hl] at hlast
      dsimp only at hlast
      split at hlast
      · cases hlast
        rfl
      · cases hlast
  obtain ⟨h2, e2, a2, d2, hw2, hwr2, hloc2⟩ := hw'
  have hw2' : (readRun (State.empty dom) [] (run.take j))[w']? = some (.access h2 e2 a2 d2) := by
    rw [← reading_get_prefix (State.empty dom) run hlt2 (Nat.le_of_lt hk)]
    exact hw2
  have hinv := accInv_readRun (State.empty dom) [] (run.take j) (accInv_empty dom)
  obtain ⟨k2, v2, hk2, hv2, hnr2⟩ := accInv_of_access hinv hw2'
  have hord := accessIndices_order hidx hk2 hlt1
  have hkind : e2.kind = v2.kind := (congrArg Event.kind hnr2 : (noRf e2).kind = (noRf v2).kind)
  have hloc : e2.loc = v2.loc := (congrArg Event.loc hnr2 : (noRf e2).loc = (noRf v2).loc)
  exact lastWriteAt_max hlw hord hv2 (hkind ▸ hwr2) (hloc ▸ hloc2)

/-- Every answer of the reading answers a question asked before it. -/
theorem reading_asked {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom) run (Origin decl hw)) :
    AskProvenance (Execution.ofList (readRun (State.empty dom) [] run) dom) := by
  intro i c m hi
  have hi' : (readRun (State.empty dom) [] run)[i]? = some (.recv c m) := hi
  obtain ⟨hk, he⟩ := reading_at hi'
  obtain ⟨m', hr, rfl⟩ := readStep_recv_inv he.symm
  have ho := allSteps_at horig hk
  rw [hr] at ho
  have hq : m'.qid ∈ ((State.empty dom).after (run.take i)).asked := by
    rcases ho with ⟨_, _, _, _, _, hp⟩ | ho
    · exact (hp : False).elim
    · exact ho.2
  obtain ⟨k, c', hki, hask⟩ := asked_origin dom run i (Nat.le_of_lt hk) m'.qid hq
  have hkl : k < run.length := by omega
  have hevk : (readRun (State.empty dom) [] run)[k]? = some (.ask c' m'.qid) := by
    rw [readRun_get (State.empty dom) run k hkl]
    rw [List.getElem?_eq_getElem hkl] at hask
    rw [Option.some.inj hask]
    rfl
  exact ⟨k, c', hevk, Hb.sw (Or.inr (Or.inl ⟨hki, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨c', m'.qid, c, toMessage m', hevk, hi', rfl⟩)))))⟩))⟩

end Gabbro.Core.AB
