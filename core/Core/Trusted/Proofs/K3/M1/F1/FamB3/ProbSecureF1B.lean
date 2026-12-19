module

public import Core.Trusted.Proofs.K3.M1.F1.FamB3.CanonF1B
public import Core.Trusted.Proofs.K3.M1.Prob.FreshDraw
public import Core.Trusted.Proofs.K3.M1.F1.FamB.PartnerSecureB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB3

open Gabbro.Core.Ref
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Axiomatic

/-!
  Probabilistic noninterference over machine B for a family program (assignment K3-W1d,
  part 2; the `p0` coupling of `BP/ProbSecureB.lean` generalized over head, send label
  and channel, and run on the zeroed partners: two valid adversaries deciding from the
  same observation add executions whose zeroed partners are observationally equivalent,
  because the coupling and the determinacy of the head event are statements about the
  zeroed threads, whose events agree below the coupling bound exactly when the zeroed
  events agree. The zeroed partners share every low observation with the originals by
  the partner lemmas, hence the observation probabilities agree at every depth.
-/

/-- The partner execution with secret answers zeroed at level `ℓ`. -/
def zeroMap (ℓ : Nat) (x : Execution) : Execution :=
  recvMap (fun _ e => zeroEv ℓ e) x

/-- Pairwise-ness passes to sublists. -/
theorem pairwise_of_sublist {α : Type} {R : α → α → Prop} {l l' : List α}
    (hsub : List.Sublist l' l) (h : l.Pairwise R) : l'.Pairwise R := by
  revert h
  induction hsub with
  | slnil =>
      intro _
      exact List.Pairwise.nil
  | cons a hsub ih =>
      intro h
      rw [List.pairwise_cons] at h
      exact ih h.2
  | cons_cons a hsub ih =>
      intro h
      rw [List.pairwise_cons] at h ⊢
      exact ⟨fun x hx => h.1 x (hsub.subset hx), ih h.2⟩

/-- Some fill of a pick is the pick itself. -/
theorem fillB_self (dom0 : Ctx → Nat) (hh : List Execution) (x : Execution) :
    ∃ d, fillB dom0 hh x d = x := by
  cases hne : newEvent dom0 hh x with
  | none => exact ⟨0, by simp only [fillB, hne]⟩
  | some e =>
      cases e with
      | recv c m =>
          have hlt : (lastExec dom0 hh).size < x.size := by
            by_contra hc
            have hne2 := hne
            simp only [newEvent, hc, ↓reduceIte, ↓reduceCtorEq] at hne2
          have hlast : x.event (x.size - 1) = some (Ev.recv c m) := by
            have hne2 := hne
            simp only [newEvent, hlt, ↓reduceIte] at hne2
            exact hne2
          refine ⟨m.payload, ?_⟩
          have hfun : (fun i => if i = x.size - 1 then
              some (Ev.recv c { m with payload := m.payload }) else x.event i) = x.event := by
            funext i
            by_cases hi2 : i = x.size - 1
            · subst hi2
              rw [if_pos rfl, hlast]
            · simp only [hi2, ↓reduceIte]
          simp only [fillB, hne]
          cases x
          simp only [hfun]
      | _ => exact ⟨0, by simp only [fillB, hne]⟩

/-- A valid adversary's pick at a reached chain extends the last execution by one event and
    is itself an execution. -/
theorem valid_pick_execsB_f1 {M : CodeModel} {p : String} {h : Hw} {A : AdversaryB} {fresh : Bool}
    (hrandom : ∀ q, (M.decl p).random q = [])
    (hvalid : A.ValidF fresh (M.execsB p h) (M.decl p) (M.initDom p))
    {hs : List Execution} (hr : ReachedBF fresh (M.decl p) (M.initDom p) A hs) :
    (lastExec (M.initDom p) hs).Extends (A hs) ∧
      (A hs).size = (lastExec (M.initDom p) hs).size + 1 ∧ M.execsB p h (A hs) := by
  obtain ⟨d, hd⟩ := fillB_self (M.initDom p) hs (A hs)
  have hdraw : Drawable (rndBF fresh (M.decl p) (M.initDom p) hs (A hs)) d := by
    intro ws hw2
    cases fresh with
    | false =>
      simp only [rndBF] at hw2
      cases hw2
    | true =>
      simp only [Gabbro.Core.Goal.M1.ProbFresh.rndBF_true, rndB_none_f1 hrandom] at hw2
      cases hw2
  obtain ⟨h1, h2, h3⟩ := hvalid hs d hr hdraw
  have hfill : fillBF fresh (M.initDom p) hs (A hs) d = A hs := by
    cases fresh with
    | false => rfl
    | true =>
      simp only [Gabbro.Core.Goal.M1.ProbFresh.fillBF_true]
      exact hd
  rw [hfill] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Below the size every index carries an event. -/
theorem exists_event_some_of_lt_size {x : Execution} (hx : x.WellFormed) {i : Nat}
    (hi : i < x.size) : ∃ e, x.event i = some e := by
  have hd := (hx.domain i).mpr hi
  cases h : x.event i with
  | none => simp only [h, Option.isSome_none, ↓reduceCtorEq] at hd
  | some e => exact ⟨e, rfl⟩

/-- At or above the size no index carries an event. -/
theorem event_none_of_le_size {x : Execution} (hx : x.WellFormed) {i : Nat}
    (hi : x.size ≤ i) : x.event i = none := by
  cases h : x.event i with
  | none => rfl
  | some e =>
      have hd := (hx.domain i).mp (by simp only [h, Option.isSome_some])
      exact absurd hd (by omega)

/-- No classified event of a family program is a register glitch. -/
theorem glitchOfB_none_of_f1form {head lbl ch : Nat} {qlab : Nat → Nat} {e : Ev}
    (h : f1BEventForm head lbl ch qlab e) : glitchOfB e = none := by
  rcases h with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
    ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ <;> rfl

/-- The thread of context `0` of an execution of a family program, with its facts. -/
theorem thread_of_execsB_f1 {M : CodeModel} {p : String} {h : Hw} {x : Execution}
    (hout0 : (M.decl p).outside 0 = false) (hx : M.execsB p h x) :
    ∃ evs, x.EventsOf 0 evs ∧ Thread x (M.code p) h 0 (TCtl.init (M.code p) 0) evs ∧
      x.WellFormed ∧ x.handoff = canonicalHandoff x.event ∧
      x.domain0 = M.initDom p ∧ x.durRegion = durableOfText p ∧
      evs.Pairwise (fun p q => p.1 < q.1) := by
  obtain ⟨hEx, hdur, -, -, -, -⟩ := hx
  obtain ⟨hwf, hdom, -, -, -, -, -, -, -, -, hctxs, hho⟩ := hEx
  obtain ⟨evs, hevOf, hinfo⟩ := hctxs 0
  obtain ⟨hth, -, -, -⟩ := hinfo.1 hout0
  exact ⟨evs, hevOf, hth, hwf, hho, hdom, hdur, eventsOf_pairwise_lt hwf hevOf⟩

/-- Program order below the size of two executions with the same events agrees. -/
theorem execsB_po_agree_f1 {M : CodeModel} {p : String} {h : Hw} {x x' : Execution}
    (hx : M.execsB p h x) (hx' : M.execsB p h x') (hev : ∀ i, x.event i = x'.event i)
    {i j : Nat} (hi : i < x.size) (hj : j < x.size) (hsize : x.size = x'.size) :
    x.po i j ↔ x'.po i j := by
  obtain ⟨e, he⟩ := exists_event_some_of_lt_size hx.1.1 hi
  obtain ⟨f, hf⟩ := exists_event_some_of_lt_size hx.1.1 hj
  have he' : x'.event i = some e := by
    rw [← hev i]
    exact he
  have hf' : x'.event j = some f := by
    rw [← hev j]
    exact hf
  have key : ∀ {y : Execution}, y.WellFormed → y.event i = some e → y.event j = some f →
      (y.po i j ↔ i < j ∧ e.ctx = f.ctx ∧ e.ofHw = false ∧ f.ofHw = false) := by
    intro y hyw hey hfy
    constructor
    · intro hpo
      exact ⟨hyw.hbForward i j (Hb.po hpo), hyw.poSameCtx i j e f hpo hey hfy,
        (hyw.poProgram i j e f hpo hey hfy).1, (hyw.poProgram i j e f hpo hey hfy).2⟩
    · rintro ⟨hlt, hctx, hof1, hof2⟩
      rcases hyw.poTotal i j e f (by omega) hey hfy hctx hof1 hof2 with h | h
      · exact h
      · have hback := hyw.hbForward j i (Hb.po h)
        omega
  exact (key hx.1.1 he hf).trans (key hx'.1.1 he' hf').symm

/-- Two chains are coupled when their last executions up to every prefix have
    observationally equivalent zeroed partners. -/
def ChainEqvZ (dom0 : Ctx → Nat) (ℓ : Nat) (hs hs' : List Execution) : Prop :=
  hs.length = hs'.length ∧ ∀ j,
    ExecEqv (zeroMap ℓ (lastExec dom0 (hs.take j))) (zeroMap ℓ (lastExec dom0 (hs'.take j)))

/-- Coupled chains end in observationally equivalent zeroed partners. -/
theorem ChainEqvZ.lastExec {dom0 : Ctx → Nat} {ℓ : Nat} {hs hs' : List Execution}
    (h : ChainEqvZ dom0 ℓ hs hs') :
    ExecEqv (zeroMap ℓ (lastExec dom0 hs)) (zeroMap ℓ (lastExec dom0 hs')) := by
  have h2 := h.2 hs.length
  rwa [List.take_of_length_le (le_refl _), List.take_of_length_le (le_of_eq h.1.symm)] at h2

/-- The last execution of a nonempty reached chain is an execution. -/
theorem execsB_lastExec_of_reached_f1 {M : CodeModel} {p : String} {h : Hw}
    {A : AdversaryB} {fresh : Bool} (hrandom : ∀ q, (M.decl p).random q = [])
    (hvalid : A.ValidF fresh (M.execsB p h) (M.decl p) (M.initDom p))
    {hs : List Execution} (hr : ReachedBF fresh (M.decl p) (M.initDom p) A hs) (hne : hs ≠ []) :
    M.execsB p h (lastExec (M.initDom p) hs) := by
  have hrG : ReachedG (rndBF fresh (M.decl p) (M.initDom p)) (fillBF fresh (M.initDom p)) A hs := hr
  cases hrG with
  | nil => exact (hne rfl).elim
  | step d hd hpre =>
      simp only [Gabbro.Core.Goal.M1.ProbFresh.rndBF_none_of hrandom, lastExec,
        List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.getD_some]
      exact (valid_pick_execsB_f1 hrandom hvalid hpre).2.2

/-- A reached chain stays reached under taking a prefix. -/
theorem reachedB_take {decl : Decl} {dom0 : Ctx → Nat} {A : AdversaryB} {fresh : Bool}
    {hs : List Execution} (hr : ReachedBF fresh decl dom0 A hs) :
    ∀ j, ReachedBF fresh decl dom0 A (hs.take j) := by
  have hrG : ReachedG (rndBF fresh decl dom0) (fillBF fresh dom0) A hs := hr
  clear hr
  induction hrG with
  | nil =>
      intro j
      cases j <;> exact ReachedG.nil
  | @step hs d hd hpre ih =>
      intro j
      by_cases hj : j ≤ hs.length
      · rw [List.take_append_of_le_length hj]
        exact ih j
      · rw [List.take_append, List.take_of_length_le (by omega),
          List.take_of_length_le (by simp only [List.length_singleton]; omega)]
        exact ReachedG.step d hd hpre

/-- Truncating at the own size is the identity. -/
theorem truncate_self {x : Execution} : x.truncate x.size = x := by
  cases x
  rfl

/-- The program-event reading is unchanged by zeroing. -/
theorem progCtx_zeroEv {decl : Decl} {ℓ : Nat} {e : Ev} :
    progCtx decl (zeroEv ℓ e) = progCtx decl e := by
  unfold progCtx programEv
  rw [recvOnly_ctx (zeroEv_recvOnly ℓ) 0 e, recvOnly_acts (zeroEv_recvOnly ℓ) 0 e]

/-- The pick of a classified event is unchanged by zeroing the execution and the event. -/
theorem pickB_zeroMap_of_f1form {head lbl ch : Nat} {qlab : Nat → Nat} {decl : Decl}
    {ℓ : Nat} {x : Execution} {i : Nat} {e : Ev}
    (hform : f1BEventForm head lbl ch qlab e) (hi : x.event i = some e) :
    pickB decl ℓ (zeroMap ℓ x) (zeroEv ℓ e) = pickB decl ℓ x e := by
  rcases hform with rfl | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
    ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
  · rfl
  · rfl
  · rfl
  · by_cases hfl : Flows m.label ℓ
    · simp only [zeroEv_recv_of_flows hfl, pickB_recv_of_flows hfl]
    · have hfl0 : ¬ Flows ({ m with payload := 0 } : Message).label ℓ := hfl
      simp only [zeroEv_recv_of_not_flows hfl, pickB_recv_of_not_flows hfl0,
        pickB_recv_of_not_flows hfl]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- Coupled reached chains have the same low observation at every level: the zeroed
    partners have observationally equivalent last executions, and every low component is
    unchanged by zeroing. -/
theorem lowObsB_eq_of_chainEqvZ_f1 {M : CodeModel} {p : String} {head lbl ch : Nat}
    {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} {fresh : Bool} (hcpu : h.cpuFaults = false)
    (hrandom : ∀ q, (M.decl p).random q = []) {ℓ : Nat} {A A' : AdversaryB}
    (hvalid : A.ValidF fresh (M.execsB p h) (M.decl p) (M.initDom p))
    (hvalid' : A'.ValidF fresh (M.execsB p h) (M.decl p) (M.initDom p))
    {hs hs' : List Execution} (hr : ReachedBF fresh (M.decl p) (M.initDom p) A hs)
    (hr' : ReachedBF fresh (M.decl p) (M.initDom p) A' hs')
    (hchain : ChainEqvZ (M.initDom p) ℓ hs hs') :
    M.lowObsB p h ℓ hs = M.lowObsB p h ℓ hs' := by
  by_cases hne : hs = []
  · subst hne
    have h2 : hs' = [] := by
      have hlen0 : hs'.length = 0 := by
        have h1 := hchain.1
        simp only [List.length_nil] at h1
        omega
      exact List.length_eq_zero_iff.mp hlen0
    subst h2
    rfl
  have hne' : hs' ≠ [] := by
    intro hh
    apply hne
    have hlen0 : hs.length = 0 := by
      have h1 := hchain.1
      rw [hh] at h1
      simp only [List.length_nil] at h1
      omega
    exact List.length_eq_zero_iff.mp hlen0
  have hxE := execsB_lastExec_of_reached_f1 hrandom hvalid hr hne
  have hxE' := execsB_lastExec_of_reached_f1 hrandom hvalid' hr' hne'
  have hlastz := hchain.lastExec
  have hxzE : M.execsB p h (zeroMap ℓ (lastExec (M.initDom p) hs)) :=
    execsB_recvMap (zeroEv_recvOnly ℓ) hInstr hentry hout hlabel hcpu hxE
  have hxzE' : M.execsB p h (zeroMap ℓ (lastExec (M.initDom p) hs')) :=
    execsB_recvMap (zeroEv_recvOnly ℓ) hInstr hentry hout hlabel hcpu hxE'
  have hformz : ∀ i e, (zeroMap ℓ (lastExec (M.initDom p) hs)).event i = some e →
      f1BEventForm head lbl ch qlab e :=
    f1_b_class hInstr hentry hout hlabel hcpu hxzE
  have h1 : (lastExec (M.initDom p) hs).lowOutputs h (M.decl p).outside h.confined
        (M.decl p).clearance (M.decl p).release (M.decl p).level h.isolated ℓ =
      (lastExec (M.initDom p) hs').lowOutputs h (M.decl p).outside h.confined
        (M.decl p).clearance (M.decl p).release (M.decl p).level h.isolated ℓ :=
    (lowOutputs_recvMap hInstr hentry hout hlabel hcpu hxE (zeroEv_recvOnly ℓ)).symm.trans
      ((lowOutputs_agree_f1 hlastz hformz).trans
        (lowOutputs_recvMap hInstr hentry hout hlabel hcpu hxE' (zeroEv_recvOnly ℓ)))
  have h4 : (lastExec (M.initDom p) hs).lowInputs (M.decl p).outside (M.decl p).clearance h.wall h.isolated ℓ =
      (lastExec (M.initDom p) hs').lowInputs (M.decl p).outside (M.decl p).clearance h.wall h.isolated ℓ :=
    (lowInputs_recvMap hInstr hentry hout hlabel hcpu hxE (zeroEv_recvOnly ℓ)
      (fun i c m _ hf => zeroEv_recv_of_flows hf)).symm.trans
      ((lowInputs_agree_f1 hlastz hformz).trans
        (lowInputs_recvMap hInstr hentry hout hlabel hcpu hxE' (zeroEv_recvOnly ℓ)
          (fun i c m _ hf => zeroEv_recv_of_flows hf)))
  have h2 : (lastExec (M.initDom p) hs).sharedSeen h.outsideTouches h.wall =
      (lastExec (M.initDom p) hs').sharedSeen h.outsideTouches h.wall :=
    (sharedSeen_recvMap (zeroEv_recvOnly ℓ) _ h.outsideTouches h.wall).symm.trans
      ((sharedSeen_agree hlastz h.outsideTouches h.wall).trans
        (sharedSeen_recvMap (zeroEv_recvOnly ℓ) _ h.outsideTouches h.wall))
  have henabled : ∀ {y : Execution}, M.execsB p h y → ∀ c,
      EnabledB (M.execsB p h) (zeroMap ℓ y) c ↔ EnabledB (M.execsB p h) y c := by
    intro y hy c
    have h1 := enabledB_recvMap_truncate hInstr hentry hout hlabel hcpu hy
      (zeroEv_recvOnly ℓ) y.size c
    have e1 : (recvMap (fun _ e => zeroEv ℓ e) y).truncate y.size = zeroMap ℓ y := by
      cases y
      rfl
    have e2 : y.truncate y.size = y := truncate_self
    rw [e1, e2] at h1
    exact h1
  have hseen : enabledSeenB (M.execsB p h) (M.decl p) h.wall h.isolated ℓ (M.initDom p) hs =
      enabledSeenB (M.execsB p h) (M.decl p) h.wall h.isolated ℓ (M.initDom p) hs' := by
    simp only [enabledSeenB, hchain.1]
    apply List.map_congr_left
    intro j _
    refine Prod.ext_iff.mpr ⟨?_, ?_⟩
    · funext c
      apply propext
      by_cases htake : hs.take j = []
      · have htake' : hs'.take j = [] := by
          have hlen2 : (hs'.take j).length = 0 := by
            have h1 : (hs.take j).length = (hs'.take j).length := by
              simp only [List.length_take, hchain.1]
            rw [htake] at h1
            simp only [List.length_nil] at h1
            omega
          exact List.length_eq_zero_iff.mp hlen2
        rw [htake, htake']
      · have htake' : hs'.take j ≠ [] := by
          intro hh
          apply htake
          have hlen2 : (hs.take j).length = 0 := by
            have h1 : (hs.take j).length = (hs'.take j).length := by
              simp only [List.length_take, hchain.1]
            rw [hh] at h1
            simp only [List.length_nil] at h1
            omega
          exact List.length_eq_zero_iff.mp hlen2
        have hxj := execsB_lastExec_of_reached_f1 hrandom hvalid (reachedB_take hr j) htake
        have hxj' := execsB_lastExec_of_reached_f1 hrandom hvalid' (reachedB_take hr' j) htake'
        exact (henabled hxj c).symm.trans ((enabledB_agree (hchain.2 j)).trans (henabled hxj' c))
    · have hot : ∀ y : Execution, y.obsTime h.wall h.isolated (M.decl p).level ℓ y.size =
          (zeroMap ℓ y).obsTime h.wall h.isolated (M.decl p).level ℓ (zeroMap ℓ y).size := by
        intro y
        simp only [zeroMap, Execution.obsTime, timelineBefore_recvMap (zeroEv_recvOnly ℓ),
          show (recvMap (fun _ e => zeroEv ℓ e) y).size = y.size from rfl]
      calc (lastExec (M.initDom p) (hs.take j)).obsTime h.wall h.isolated (M.decl p).level ℓ
            (lastExec (M.initDom p) (hs.take j)).size
          = (zeroMap ℓ (lastExec (M.initDom p) (hs.take j))).obsTime h.wall h.isolated
              (M.decl p).level ℓ (zeroMap ℓ (lastExec (M.initDom p) (hs.take j))).size := hot _
        _ = (zeroMap ℓ (lastExec (M.initDom p) (hs'.take j))).obsTime h.wall h.isolated
              (M.decl p).level ℓ (zeroMap ℓ (lastExec (M.initDom p) (hs'.take j))).size := by
            simp only [Execution.obsTime, timelineBefore_agree (hchain.2 j).2.1, (hchain.2 j).1]
        _ = (lastExec (M.initDom p) (hs'.take j)).obsTime h.wall h.isolated (M.decl p).level ℓ
              (lastExec (M.initDom p) (hs'.take j)).size := (hot _).symm
  have h3 : enabledChangesB (M.execsB p h) (M.decl p) h.wall h.isolated ℓ (M.initDom p) hs =
      enabledChangesB (M.execsB p h) (M.decl p) h.wall h.isolated ℓ (M.initDom p) hs' := by
    simp only [enabledChangesB, hseen]
  simp only [CodeModel.lowObsB, h1, h2, h3, h4]

/-- A classified event at the coupling bound survives in the coupled remainder, unless it
    is a hardware event. -/
theorem mem_coupled_of_f1form {head lbl ch : Nat} {qlab : Nat → Nat} {x : Execution}
    {evs eh : List (Nat × Ev)} {N : Nat}
    (hevOf : x.EventsOf 0 evs) (hpres : ∀ p ∈ evs, N ≤ p.1 → p ∈ eh) {e : Ev}
    (he : x.event N = some e) (hform : f1BEventForm head lbl ch qlab e) :
    (N, e) ∈ eh ∨ e.ofHw = true := by
  by_cases hof : e.ofHw = true
  · exact Or.inr hof
  · have hofF : e.ofHw = false := by
      cases h2 : e.ofHw with
      | false => rfl
      | true => exact absurd h2 hof
    refine Or.inl (hpres (N, e) ?_ (le_refl N))
    refine hevOf.1 N e he (Or.inl ⟨?_, hofF⟩)
    rcases hform with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
      ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp only [Ev.ofHw, ↓reduceCtorEq] at hofF
    · simp only [Ev.ofHw, ↓reduceCtorEq] at hofF
    · simp only [Ev.ofHw, ↓reduceCtorEq] at hofF


end Gabbro.Core.Goal.M1.FamB3
