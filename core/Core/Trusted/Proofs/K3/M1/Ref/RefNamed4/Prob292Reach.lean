module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Prob292Exec
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Prob292Acts
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed2.Prob290
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed2.Prob290Adv
public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.Draws
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Prob292Loop
public import Core.Trusted.Proofs.K3.M1.Prob.FreshDraw
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.ProbB

theorem prefixExec_event_cases {N i : Nat} {e : Ev}
    (hi : (prefixExec N).event i = some e) :
    e = .tick 0 1 false ∨ e = .touch 0 0 0 :=
  loopEvs_cases hi

theorem prefixExec_po {N i j : Nat} (hi : i < N) (hj : j < N) :
    (prefixExec N).po i j ↔ i < j := by
  show (Execution.ofList (loopEvs N) (fun _ => 0) none).po i j ↔ i < j
  rw [ofList_po]
  constructor
  · intro h
    exact h.1
  · intro hlt
    refine ⟨hlt, loopEv i, loopEv j, ?_, ?_, ?_, loopEv_ofHw i, loopEv_ofHw j⟩
    · exact prefixExec_event hi
    · exact prefixExec_event hj
    · simp only [loopEv_ctx]

theorem prefixExec_handoff_false {N i j : Nat} : ¬ (prefixExec N).handoff i j := by
  intro h
  obtain ⟨-, hdisj⟩ := h
  rcases hdisj with h | h | h | h | h | h | h | h | h
  · obtain ⟨c, c', l, rank, hi, hj, -⟩ := h
    exact noLoop_lockAcquire (show (loopEvs N)[j]? = some (.lockAcquire c' l rank) from hj)
  · obtain ⟨c, c', p, hi, hj⟩ := h
    exact noLoop_require (show (loopEvs N)[j]? = some (.require c' p) from hj)
  · obtain ⟨c, d, hh, a, shp, e, hi, hj, hctx⟩ := h
    rcases prefixExec_event_cases hi with h1 | h1 <;>
      simp only [reduceCtorEq] at h1
  · obtain ⟨⟨e, hi⟩, hj⟩ := h
    exact noLoop_crash (show (loopEvs N)[j]? = some .crash from hj)
  · obtain ⟨c, d, hh, shp, e, hi, hj, hctx⟩ := h
    rcases prefixExec_event_cases hi with h1 | h1 <;>
      simp only [reduceCtorEq] at h1
  · obtain ⟨c, hh, d, sz, a, shf, c2, b, s, g, o, l, k, p, du, ly, hfree, -, -,
      shp, halloc, -, -⟩ := h
    exact noLoop_alloc (show (loopEvs N)[j]? =
      some (.alloc c2 b s g o l k p du ly shp) from halloc)
  · obtain ⟨c, q, m, hi, hj, hqid⟩ := h
    exact noLoop_recv (show (loopEvs N)[j]? = some (.recv c m) from hj)
  · obtain ⟨hi, e, hj⟩ := h
    exact noLoop_crash (show (loopEvs N)[i]? = some .crash from hi)
  · obtain ⟨c, c', l, hi, hj⟩ := h
    exact noLoop_lockWait (show (loopEvs N)[j]? = some (.lockWait c' l) from hj)

theorem prefixExec_extends_succ (m : Nat) :
    (prefixExec m).Extends (prefixExec (m + 1)) := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · simp only [prefixExec_size]
    exact Nat.le_add_right m 1
  · intro i hi
    have him : i < m := by
      simpa only [prefixExec_size] using hi
    rw [prefixExec_event (Nat.lt_succ_of_lt him), prefixExec_event him]
  · intro i j hi hj
    have him : i < m := by
      simpa only [prefixExec_size] using hi
    have hjm : j < m := by
      simpa only [prefixExec_size] using hj
    refine ⟨(prefixExec_po (Nat.lt_succ_of_lt him) (Nat.lt_succ_of_lt hjm)).trans
      (prefixExec_po him hjm).symm, ?_⟩
    constructor <;> intro hh <;> exact absurd hh prefixExec_handoff_false

/-- The loop adversary is valid for executions of a loop text. -/
theorem loopAdvB_valid {M : CodeModel} {h : Hw} {t : String} {fresh : Bool}
    (hexecs : ∀ n, M.execsB t h (prefixExec n)) :
    AdversaryB.ValidF fresh (M.execsB t h) (M.decl t) (fun _ => 0) loopAdvB := by
  intro hh d hr _
  obtain ⟨-, hlast⟩ := loopAdvB_reachedBF hr
  have hfill : fillBF fresh (fun _ => 0) hh (loopAdvB hh) d = loopAdvB hh := by
    cases fresh with
    | false => rfl
    | true =>
      simp only [Gabbro.Core.Goal.M1.ProbFresh.fillBF_true]
      exact loopAdvB_fillB hlast d
  show (lastExec (fun _ => 0) hh).Extends (fillBF fresh (fun _ => 0) hh (loopAdvB hh) d) ∧
    (fillBF fresh (fun _ => 0) hh (loopAdvB hh) d).size = (lastExec (fun _ => 0) hh).size + 1 ∧
    M.execsB t h (fillBF fresh (fun _ => 0) hh (loopAdvB hh) d)
  rw [hfill, hlast, loopAdvB_eq hlast]
  exact ⟨prefixExec_extends_succ _, by simp only [prefixExec_size], hexecs _⟩

/-- The loop adversary lets no answer arrive, so it is once per ask. -/
theorem loopAdvB_once {decl : Decl} {fresh : Bool} :
    AdversaryB.OncePerAskF fresh decl (fun _ => 0) loopAdvB := by
  intro h c m hr hne _
  rw [loopAdvB_newEvent (loopAdvB_reachedBF hr).2] at hne
  rcases loopEv_cases h.length with h1 | h1 <;> rw [h1] at hne <;>
    simp only [Option.some.injEq, reduceCtorEq] at hne

theorem beforeHwB_eq_of_crashfree {hh : List Execution}
    (hcf : ∀ x ∈ hh, ∀ i, x.event i ≠ some .crash ∧
      ∀ l v, x.event i ≠ some (.fault l v)) :
    beforeHwB hh = hh := by
  induction hh with
  | nil => rfl
  | cons a hh ih =>
    classical
    have ha := hcf a List.mem_cons_self
    have hdec : decide (∀ i, a.event i ≠ some .crash ∧
        ∀ l v, a.event i ≠ some (.fault l v)) = true := by
      simp only [decide_eq_true_eq]
      exact ha
    simp only [beforeHwB, List.takeWhile_cons, hdec, ↓reduceIte]
    show a :: beforeHwB hh = a :: hh
    rw [ih (fun x hx => hcf x (List.mem_cons_of_mem a hx))]

theorem stepsB_prefix {E : Execution → Prop} {outside : Ctx → Bool}
    {chain : List Execution} {m n : Nat} (hnm : n ≤ m)
    (hlast : lastExec (fun _ => 0) chain = prefixExec (2 * m)) :
    StepsWithoutEndB E outside (fun _ => 0) 0 n chain := by
  refine ⟨Or.inl ?_, ?_⟩
  · rw [hlast, actsOf_prefixExec_even]
    exact hnm
  · intro i hi
    rw [hlast] at hi
    rcases prefixExec_event_cases hi with h1 | h1 <;>
      simp only [reduceCtorEq] at h1

theorem stepsB_of_reached {decl : Decl} {E : Execution → Prop} {outside : Ctx → Bool}
    {h' : List Execution} (hr : ReachedBF true decl (fun _ => 0) loopAdvB h')
    {m n : Nat} (hlen : h'.length = 2 * m) (hnm : n ≤ m) :
    StepsWithoutEndB E outside (fun _ => 0) 0 n (beforeHwB h') := by
  have hcf : ∀ x ∈ h', ∀ i, x.event i ≠ some .crash ∧
      ∀ l v, x.event i ≠ some (.fault l v) := by
    intro x hx i
    obtain ⟨mm, rfl⟩ := (loopAdvB_reached hr).1 x hx
    exact ⟨fun hh => (noLoop_crash hh).elim, fun l v hh => (noLoop_fault hh).elim⟩
  rw [beforeHwB_eq_of_crashfree hcf]
  apply stepsB_prefix hnm
  rw [(loopAdvB_reached hr).2, hlen]

theorem probB_loop_eq_one {decl : Decl} {k : Nat} {P : List Execution → Prop}
    (hP : ∀ h', ReachedBF true decl (fun _ => 0) loopAdvB h' → h'.length = k → P h') :
    probB decl (fun _ => 0) loopAdvB P k = 1 := by
  classical
  obtain ⟨h', hr', hlen, hval⟩ := expOfG_none_chain
    (rnd := rndB decl (fun _ => 0)) (fill := fillB (fun _ => 0)) (A := loopAdvB)
    (f := fun hh => if P hh then (1 : ℚ) else 0)
    (fun h hr => loopAdvB_rndB_none_of_reached hr) k [] ReachedG.nil
  have hlenk : h'.length = k := by
    rw [hlen]
    simp only [List.length_nil, Nat.zero_add]
  show expOfG (rndB decl (fun _ => 0)) (fillB (fun _ => 0)) loopAdvB
    (fun hh => if P hh then (1 : ℚ) else 0) k [] = 1
  rw [hval, if_pos (hP h' hr' hlenk)]

theorem expB_loop_eq {decl : Decl} {f : List Execution → ℚ} {k : Nat} {v : ℚ}
    (hf : ∀ h', ReachedBF true decl (fun _ => 0) loopAdvB h' → h'.length = k → f h' = v) :
    expB decl (fun _ => 0) loopAdvB f k = v := by
  classical
  obtain ⟨h', hr', hlen, hval⟩ := expOfG_none_chain
    (rnd := rndB decl (fun _ => 0)) (fill := fillB (fun _ => 0)) (A := loopAdvB)
    (f := f) (fun h hr => loopAdvB_rndB_none_of_reached hr) k [] ReachedG.nil
  have hlenk : h'.length = k := by
    rw [hlen]
    simp only [List.length_nil, Nat.zero_add]
  show expOfG (rndB decl (fun _ => 0)) (fillB (fun _ => 0)) loopAdvB f k [] = v
  rw [hval]
  exact hf h' hr' hlenk

theorem stepsB_of_reachedBF {fresh : Bool} {decl : Decl} {E : Execution → Prop} {outside : Ctx → Bool}
    {h' : List Execution}
    (hr : ReachedG (rndBF fresh decl (fun _ => 0)) (fillBF fresh (fun _ => 0)) loopAdvB h')
    {m n : Nat} (hlen : h'.length = 2 * m) (hnm : n ≤ m) :
    StepsWithoutEndB E outside (fun _ => 0) 0 n (beforeHwB h') := by
  have hcf : ∀ x ∈ h', ∀ i, x.event i ≠ some .crash ∧
      ∀ l v, x.event i ≠ some (.fault l v) := by
    intro x hx i
    obtain ⟨mm, rfl⟩ := (loopAdvB_reachedBF hr).1 x hx
    exact ⟨fun hh => (noLoop_crash hh).elim, fun l v hh => (noLoop_fault hh).elim⟩
  rw [beforeHwB_eq_of_crashfree hcf]
  apply stepsB_prefix hnm
  rw [(loopAdvB_reachedBF hr).2, hlen]

theorem probBF_loop_eq_one {fresh : Bool} {decl : Decl} {k : Nat} {P : List Execution → Prop}
    (hP : ∀ h', ReachedG (rndBF fresh decl (fun _ => 0)) (fillBF fresh (fun _ => 0)) loopAdvB h' →
      h'.length = k → P h') :
    probBF fresh decl (fun _ => 0) loopAdvB P k = 1 := by
  classical
  obtain ⟨h', hr', hlen, hval⟩ := expOfG_none_chain
    (rnd := rndBF fresh decl (fun _ => 0)) (fill := fillBF fresh (fun _ => 0)) (A := loopAdvB)
    (f := fun hh => if P hh then (1 : ℚ) else 0)
    (fun h hr => loopAdvB_rndBF_none_of_reached hr) k [] ReachedG.nil
  have hlenk : h'.length = k := by
    rw [hlen]
    simp only [List.length_nil, Nat.zero_add]
  show expOfG (rndBF fresh decl (fun _ => 0)) (fillBF fresh (fun _ => 0)) loopAdvB
    (fun hh => if P hh then (1 : ℚ) else 0) k [] = 1
  rw [hval, if_pos (hP h' hr' hlenk)]

theorem expBF_loop_eq {fresh : Bool} {decl : Decl} {f : List Execution → ℚ} {k : Nat} {v : ℚ}
    (hf : ∀ h', ReachedG (rndBF fresh decl (fun _ => 0)) (fillBF fresh (fun _ => 0)) loopAdvB h' →
      h'.length = k → f h' = v) :
    expBF fresh decl (fun _ => 0) loopAdvB f k = v := by
  classical
  obtain ⟨h', hr', hlen, hval⟩ := expOfG_none_chain
    (rnd := rndBF fresh decl (fun _ => 0)) (fill := fillBF fresh (fun _ => 0)) (A := loopAdvB)
    (f := f) (fun h hr => loopAdvB_rndBF_none_of_reached hr) k [] ReachedG.nil
  have hlenk : h'.length = k := by
    rw [hlen]
    simp only [List.length_nil, Nat.zero_add]
  show expOfG (rndBF fresh decl (fun _ => 0)) (fillBF fresh (fun _ => 0)) loopAdvB f k [] = v
  rw [hval]
  exact hf h' hr' hlenk

end Gabbro.Core.Goal.M1.RefNamed
