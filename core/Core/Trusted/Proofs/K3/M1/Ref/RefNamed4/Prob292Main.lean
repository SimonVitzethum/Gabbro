module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Prob292Exec
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Prob292Acts
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed2.Prob290
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed2.Prob290Adv
public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.Draws
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.ProbB

/-!
  Against the probabilistic guarantees over B (NV:292, kinds `0` to `2`): the
  loop adversary over B extends the execution by one loop event at a time,
  never reaching a synchronising step and never ending, so after `2 * n`
  events context `0` has taken `n` acts without ending. The ending bound of
  kind `0`, the termination claim of kind `1` and the expected-steps bound
  of kind `2` all fail against it.
-/

/-- A deterministic adversary (no draw at any reached chain) reaches a chain
    of length `h.length + k` whose value is the expectation at depth `k`. -/
theorem expOfG_none_chain {X : Type} {rnd : List X → X → Option (List Nat)}
    {fill : List X → X → Nat → X} {A : List X → X} {f : List X → ℚ}
    (hrnd : ∀ h, ReachedG rnd fill A h → rnd h (A h) = none) :
    ∀ (k : Nat) (h : List X), ReachedG rnd fill A h →
      ∃ h', ReachedG rnd fill A h' ∧ h'.length = h.length + k ∧
        expOfG rnd fill A f k h = f h' := by
  intro k
  induction k with
  | zero =>
    intro h hr
    exact ⟨h, hr, by simp only [Nat.add_zero], by simp only [expOfG]⟩
  | succ k ih =>
    intro h hr
    have hstep : expOfG rnd fill A f (k + 1) h = expOfG rnd fill A f k (h ++ [A h]) := by
      simp only [expOfG, hrnd h hr]
    have hrstep : ReachedG rnd fill A (h ++ [A h]) := by
      have hstep' := ReachedG.step (rnd := rnd) (fill := fill) (A := A) 0
        (by rw [hrnd h hr]; exact drawable_none 0) hr
      rwa [hrnd h hr] at hstep'
    obtain ⟨h', hr', hlen, hval⟩ := ih (h ++ [A h]) hrstep
    refine ⟨h', hr', ?_, by rw [hstep, hval]⟩
    rw [hlen]
    simp only [List.length_append, List.length_singleton]
    exact Nat.add_right_comm _ _ _

/-- The loop adversary over B: extend the last execution by the next loop event. -/
def loopAdvB : AdversaryB :=
  fun h => prefixExec ((lastExec (fun _ => 0) h).size + 1)

theorem loopAdvB_eq {h : List Execution}
    (hlast : lastExec (fun _ => 0) h = prefixExec h.length) :
    loopAdvB h = prefixExec (h.length + 1) := by
  simp only [loopAdvB, hlast, prefixExec_size]

theorem loopAdvB_newEvent {h : List Execution}
    (hlast : lastExec (fun _ => 0) h = prefixExec h.length) :
    newEvent (fun _ => 0) h (loopAdvB h) = some (loopEv h.length) := by
  have hlt : (lastExec (fun _ => 0) h).size < (loopAdvB h).size := by
    simp only [hlast, loopAdvB_eq hlast, prefixExec_size]
    exact Nat.lt_succ_self _
  simp only [newEvent, hlt, ↓reduceIte]
  rw [loopAdvB_eq hlast, prefixExec_size]
  exact prefixExec_event (Nat.lt_succ_self _)

theorem loopAdvB_rndB_none {decl : Decl} {h : List Execution}
    (hlast : lastExec (fun _ => 0) h = prefixExec h.length) :
    rndB decl (fun _ => 0) h (loopAdvB h) = none := by
  simp only [rndB, loopAdvB_newEvent hlast]
  rcases loopEv_cases h.length with h1 | h1 <;> simp only [h1]

theorem loopAdvB_fillB {h : List Execution}
    (hlast : lastExec (fun _ => 0) h = prefixExec h.length) (d : Nat) :
    fillB (fun _ => 0) h (loopAdvB h) d = loopAdvB h := by
  simp only [fillB, loopAdvB_newEvent hlast]
  rcases loopEv_cases h.length with h1 | h1 <;> simp only [h1]

theorem loopAdvB_reached {decl : Decl} {h : List Execution}
    (hr : ReachedB decl (fun _ => 0) loopAdvB h) :
    (∀ x ∈ h, ∃ m, x = prefixExec m) ∧
      lastExec (fun _ => 0) h = prefixExec h.length := by
  have hrG : ReachedG (rndB decl (fun _ => 0)) (fillB (fun _ => 0)) loopAdvB h := hr
  clear hr
  induction hrG with
  | nil =>
    refine ⟨fun x hx => absurd hx List.not_mem_nil, rfl⟩
  | @step h0 d hd hpre ih =>
    obtain ⟨hmem, hlast⟩ := ih
    have hrnd := loopAdvB_rndB_none (decl := decl) hlast
    simp only [hrnd]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hmem x hx
      · simp only [List.mem_singleton] at hx
        exact ⟨h0.length + 1, by rw [hx]; exact loopAdvB_eq hlast⟩
    · simp only [lastExec, List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.getD_some]
      rw [loopAdvB_eq hlast]
      congr 1
      simp only [List.length_append, List.length_singleton]

theorem loopAdvB_rndB_none_of_reached {decl : Decl} {h : List Execution}
    (hr : ReachedB decl (fun _ => 0) loopAdvB h) :
    rndB decl (fun _ => 0) h (loopAdvB h) = none :=
  loopAdvB_rndB_none (loopAdvB_reached hr).2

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
  · obtain ⟨c, d, hh, a, e, hi, hj, hctx⟩ := h
    rcases prefixExec_event_cases hi with h1 | h1 <;>
      simp only [reduceCtorEq] at h1
  · obtain ⟨⟨e, hi⟩, hj⟩ := h
    exact noLoop_crash (show (loopEvs N)[j]? = some .crash from hj)
  · obtain ⟨c, d, hh, e, hi, hj, hctx⟩ := h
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
theorem loopAdvB_valid {M : CodeModel} {h : Hw} {t : String}
    (hexecs : ∀ n, M.execsB t h (prefixExec n)) :
    AdversaryB.Valid (M.execsB t h) (M.decl t) (fun _ => 0) loopAdvB := by
  intro hh d hr _
  obtain ⟨-, hlast⟩ := loopAdvB_reached hr
  have hfill := loopAdvB_fillB hlast d
  show (lastExec (fun _ => 0) hh).Extends (fillB (fun _ => 0) hh (loopAdvB hh) d) ∧
    (fillB (fun _ => 0) hh (loopAdvB hh) d).size = (lastExec (fun _ => 0) hh).size + 1 ∧
    M.execsB t h (fillB (fun _ => 0) hh (loopAdvB hh) d)
  rw [hfill, hlast, loopAdvB_eq hlast]
  exact ⟨prefixExec_extends_succ _, by simp only [prefixExec_size], hexecs _⟩

/-- The loop adversary lets no answer arrive, so it is once per ask. -/
theorem loopAdvB_once {decl : Decl} :
    AdversaryB.OncePerAsk decl (fun _ => 0) loopAdvB := by
  intro h c m hr hne _
  rw [loopAdvB_newEvent (loopAdvB_reached hr).2] at hne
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
    {h' : List Execution} (hr : ReachedB decl (fun _ => 0) loopAdvB h')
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
    (hP : ∀ h', ReachedB decl (fun _ => 0) loopAdvB h' → h'.length = k → P h') :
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
    (hf : ∀ h', ReachedB decl (fun _ => 0) loopAdvB h' → h'.length = k → f h' = v) :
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

open Classical in
/-- NV:292, kind `0`: a refused well-formed text with an `ends` bound only,
    breaking the probabilistic guarantees over B. -/
theorem k3m1_nv292_k0 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r290e = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ProbOnly (M.decl p) 0 ∧
      h.cpuFaults = false ∧ h.freshRandom = false ∧ (M.decl p).random 0 = [1, 1] ∧
      ¬ ProbGuaranteesB (M.execsB p h) (M.decl p) h.outsideTouches h.wall h.isolated h.freshRandom 0
        (M.initDom p) := by
  obtain ⟨h0, hplat, -, hcpuF, -, hblindH, -, -, -, -, -, -, hdur, htouch, -, htc, hholds⟩ :=
    refHwExists
  set h0' : Hw := { h0 with freshRandom := false } with hh0'def
  have hholds' : ∀ i ∈ ([3, 5, 7, 10, 12, 15, 18] : List Nat), (catalogue i).holds h0' := by
    intro i hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hholds 3 List.mem_cons_self
    · exact hholds 5 (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact hholds 10 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact hholds 12 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    · exact hholds 15 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))
    · exact hholds 18 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  have hrows : M.rowsHold r290e h0' :=
    rowsHold_r290 (r290e_rowsOf hE) (r290e_os (M := M)) hplat hholds' hblindH
  have ht : ∀ c, (M.decl r290e).terminates c = false := by
    intro c
    show (Decl.ofText (printTextOf r290eD r290S)).terminates c = false
    rw [decl_terminates_printTextOf r290e_declPrintable r290_textOk r290e_ne]
    rfl
  have hx : ∀ c, (M.decl r290e).expected c = none := by
    intro c
    show (Decl.ofText (printTextOf r290eD r290S)).expected c = none
    rw [decl_expected_printTextOf r290e_declPrintable r290_textOk r290e_ne]
    rfl
  have hpv : ∀ q, (M.decl r290e).privacy q = none := by
    intro q
    show (Decl.ofText (printTextOf r290eD r290S)).privacy q = none
    rw [decl_privacy_printTextOf r290e_declPrintable r290_textOk r290e_ne]
    rfl
  have hg : ∀ q, (M.decl r290e).guess q = none := by
    intro q
    show (Decl.ofText (printTextOf r290eD r290S)).guess q = none
    rw [decl_guess_printTextOf r290e_declPrintable r290_textOk r290e_ne]
    rfl
  have hends : (M.decl r290e).ends = [(0, 10, 1, 2)] := by
    show (Decl.ofText (printTextOf r290eD r290S)).ends = [(0, 10, 1, 2)]
    rw [decl_ends_printTextOf r290e_declPrintable r290_textOk r290e_ne]
    rfl
  have honly : ProbOnly (M.decl r290e) 0 :=
    ⟨fun hk => (hk rfl).elim, fun _ => ht, fun _ => hx, fun _ => hpv, fun _ => hg⟩
  have hexecs : ∀ n, M.execsB r290e h0' (prefixExec n) :=
    fun n => execsB_loop_prefix (r290e_code hE) r290e_outside (r290e_entry hE)
      r290e_domains r290e_durable_none (show h0'.dur = (fun _ _ _ => 1) from hdur) (show h0'.touch = (fun _ _ _ => 0) from htouch) (show h0'.timingCell = (fun _ => 0) from htc) n
  have hdom0 : M.initDom r290e = fun _ => 0 := funext r290e_domains
  have hrand : (M.decl r290e).random 0 = [1, 1] := by
    show (Decl.ofText (printTextOf r290eD r290S)).random 0 = [1, 1]
    rw [decl_random_printTextOf r290e_declPrintable r290_textOk r290e_ne]
    simp only [r290eD, List.foldl_cons, List.foldl_nil]
    rfl
  refine ⟨r290e, h0', by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r290e_wellFormed, hrows, honly, hcpuF, rfl, hrand, ?_⟩
  intro hPG
  rw [hdom0] at hPG
  obtain ⟨-, hpos⟩ := hPG
  obtain ⟨hendsB, -, -, -, -⟩ := hpos loopAdvB
    (loopAdvB_valid hexecs) (fun _ => loopAdvB_once)
  have hb := hendsB 0 10 1 2 (by rw [hends]; exact List.mem_singleton_self _) 20
  have hp : probB (M.decl r290e) (fun _ => 0) loopAdvB
      (fun hh => StepsWithoutEndB (M.execsB r290e h0') (M.decl r290e).outside
        (fun _ => 0) 0 10 (beforeHwB hh)) 20 = 1 :=
    probB_loop_eq_one (fun h' hr' hlen =>
      stepsB_of_reached hr' hlen (Nat.le_refl 10))
  rw [hp] at hb
  norm_num at hb

open Classical in
/-- NV:292, kind `1`: a refused well-formed text with a `terminates` bound only,
    breaking the probabilistic guarantees over B. -/
theorem k3m1_nv292_k1 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r290t = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ProbOnly (M.decl p) 1 ∧
      h.cpuFaults = false ∧
      ¬ ProbGuaranteesB (M.execsB p h) (M.decl p) h.outsideTouches h.wall h.isolated h.freshRandom 0
        (M.initDom p) := by
  obtain ⟨h0, hplat, -, hcpuF, -, hblindH, -, -, -, -, -, -, hdur, htouch, -, htc, hholds⟩ :=
    refHwExists
  set h0' : Hw := { h0 with freshRandom := false } with hh0'def
  have hholds' : ∀ i ∈ ([3, 5, 7, 10, 12, 15, 18] : List Nat), (catalogue i).holds h0' := by
    intro i hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hholds 3 List.mem_cons_self
    · exact hholds 5 (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact hholds 10 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact hholds 12 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    · exact hholds 15 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))
    · exact hholds 18 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  have hrows : M.rowsHold r290t h0' :=
    rowsHold_r290 (r290t_rowsOf hE) (r290t_os (M := M)) hplat hholds' hblindH
  have hends : (M.decl r290t).ends = [] := by
    show (Decl.ofText (printTextOf r290tD r290S)).ends = []
    rw [decl_ends_printTextOf r290t_declPrintable r290_textOk r290t_ne]
    rfl
  have ht : (M.decl r290t).terminates 0 = true := by
    show (Decl.ofText (printTextOf r290tD r290S)).terminates 0 = true
    rw [decl_terminates_printTextOf r290t_declPrintable r290_textOk r290t_ne]
    rfl
  have hx : ∀ c, (M.decl r290t).expected c = none := by
    intro c
    show (Decl.ofText (printTextOf r290tD r290S)).expected c = none
    rw [decl_expected_printTextOf r290t_declPrintable r290_textOk r290t_ne]
    rfl
  have hpv : ∀ q, (M.decl r290t).privacy q = none := by
    intro q
    show (Decl.ofText (printTextOf r290tD r290S)).privacy q = none
    rw [decl_privacy_printTextOf r290t_declPrintable r290_textOk r290t_ne]
    rfl
  have hg : ∀ q, (M.decl r290t).guess q = none := by
    intro q
    show (Decl.ofText (printTextOf r290tD r290S)).guess q = none
    rw [decl_guess_printTextOf r290t_declPrintable r290_textOk r290t_ne]
    rfl
  have honly : ProbOnly (M.decl r290t) 1 :=
    ⟨fun _ => hends, fun hk => (hk rfl).elim, fun _ => hx, fun _ => hpv, fun _ => hg⟩
  have hexecs : ∀ n, M.execsB r290t h0' (prefixExec n) :=
    fun n => execsB_loop_prefix (r290t_code hE) r290t_outside (r290t_entry hE)
      r290t_domains r290t_durable_none (show h0'.dur = (fun _ _ _ => 1) from hdur) (show h0'.touch = (fun _ _ _ => 0) from htouch) (show h0'.timingCell = (fun _ => 0) from htc) n
  have hdom0 : M.initDom r290t = fun _ => 0 := funext r290t_domains
  refine ⟨r290t, h0', by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r290t_wellFormed, hrows, honly, hcpuF, ?_⟩
  intro hPG
  rw [hdom0] at hPG
  obtain ⟨-, hpos⟩ := hPG
  obtain ⟨-, htermB, -, -, -⟩ := hpos loopAdvB
    (loopAdvB_valid hexecs) (fun _ => loopAdvB_once)
  obtain ⟨n, hn⟩ := htermB 0 ht (1 / 2) (by norm_num)
  have hb := hn (2 * n)
  have hp : probB (M.decl r290t) (fun _ => 0) loopAdvB
      (fun hh => StepsWithoutEndB (M.execsB r290t h0') (M.decl r290t).outside
        (fun _ => 0) 0 n (beforeHwB hh)) (2 * n) = 1 :=
    probB_loop_eq_one (fun h' hr' hlen =>
      stepsB_of_reached hr' hlen (Nat.le_refl n))
  rw [hp] at hb
  norm_num at hb

open Classical in
/-- NV:292, kind `2`: a refused well-formed text with an `expected` bound only,
    breaking the probabilistic guarantees over B. -/
theorem k3m1_nv292_k2 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r290x = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ProbOnly (M.decl p) 2 ∧
      h.cpuFaults = false ∧
      ¬ ProbGuaranteesB (M.execsB p h) (M.decl p) h.outsideTouches h.wall h.isolated h.freshRandom 0
        (M.initDom p) := by
  obtain ⟨h0, hplat, -, hcpuF, -, hblindH, -, -, -, -, -, -, hdur, htouch, -, htc, hholds⟩ :=
    refHwExists
  set h0' : Hw := { h0 with freshRandom := false } with hh0'def
  have hholds' : ∀ i ∈ ([3, 5, 7, 10, 12, 15, 18] : List Nat), (catalogue i).holds h0' := by
    intro i hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hholds 3 List.mem_cons_self
    · exact hholds 5 (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact hholds 10 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact hholds 12 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    · exact hholds 15 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))
    · exact hholds 18 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  have hrows : M.rowsHold r290x h0' :=
    rowsHold_r290 (r290x_rowsOf hE) (r290x_os (M := M)) hplat hholds' hblindH
  have hends : (M.decl r290x).ends = [] := by
    show (Decl.ofText (printTextOf r290xD r290S)).ends = []
    rw [decl_ends_printTextOf r290x_declPrintable r290_textOk r290x_ne]
    rfl
  have ht : ∀ c, (M.decl r290x).terminates c = false := by
    intro c
    show (Decl.ofText (printTextOf r290xD r290S)).terminates c = false
    rw [decl_terminates_printTextOf r290x_declPrintable r290_textOk r290x_ne]
    rfl
  have hx : (M.decl r290x).expected 0 = some 1 := by
    show (Decl.ofText (printTextOf r290xD r290S)).expected 0 = some 1
    rw [decl_expected_printTextOf r290x_declPrintable r290_textOk r290x_ne]
    rfl
  have hpv : ∀ q, (M.decl r290x).privacy q = none := by
    intro q
    show (Decl.ofText (printTextOf r290xD r290S)).privacy q = none
    rw [decl_privacy_printTextOf r290x_declPrintable r290_textOk r290x_ne]
    rfl
  have hg : ∀ q, (M.decl r290x).guess q = none := by
    intro q
    show (Decl.ofText (printTextOf r290xD r290S)).guess q = none
    rw [decl_guess_printTextOf r290x_declPrintable r290_textOk r290x_ne]
    rfl
  have honly : ProbOnly (M.decl r290x) 2 :=
    ⟨fun _ => hends, fun _ => ht, fun hk => (hk rfl).elim, fun _ => hpv, fun _ => hg⟩
  have hexecs : ∀ n, M.execsB r290x h0' (prefixExec n) :=
    fun n => execsB_loop_prefix (r290x_code hE) r290x_outside (r290x_entry hE)
      r290x_domains r290x_durable_none (show h0'.dur = (fun _ _ _ => 1) from hdur) (show h0'.touch = (fun _ _ _ => 0) from htouch) (show h0'.timingCell = (fun _ => 0) from htc) n
  have hdom0 : M.initDom r290x = fun _ => 0 := funext r290x_domains
  refine ⟨r290x, h0', by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r290x_wellFormed, hrows, honly, hcpuF, ?_⟩
  intro hPG
  rw [hdom0] at hPG
  obtain ⟨-, hpos⟩ := hPG
  obtain ⟨-, -, hexpB, -, -⟩ := hpos loopAdvB
    (loopAdvB_valid hexecs) (fun _ => loopAdvB_once)
  have hb := hexpB 0 1 hx 4
  have he : expB (M.decl r290x) (fun _ => 0) loopAdvB
      (fun hh => ((lastExec (fun _ => 0) (beforeHwB hh)).actsOf 0 : ℚ)) 4 = 2 :=
    expB_loop_eq (fun h' hr' hlen => by
      have hcf : ∀ x ∈ h', ∀ i, x.event i ≠ some .crash ∧
          ∀ l v, x.event i ≠ some (.fault l v) := by
        intro x hx i
        obtain ⟨mm, rfl⟩ := (loopAdvB_reached hr').1 x hx
        exact ⟨fun hh => (noLoop_crash hh).elim, fun l v hh => (noLoop_fault hh).elim⟩
      rw [beforeHwB_eq_of_crashfree hcf, (loopAdvB_reached hr').2, hlen]
      show ((prefixExec (2 * 2)).actsOf 0 : ℚ) = 2
      rw [actsOf_prefixExec_even]
      norm_num)
  rw [he] at hb
  norm_num at hb

end Gabbro.Core.Goal.M1.RefNamed
