module

public import Core.Trusted.Proofs.K3.M1.Conc.Session4.GenClassB
public import Core.Trusted.Proofs.K3.M1.F1.FamB3.ProbSecureF1B

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session4

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.Session2
open Gabbro.Core.Goal.M1.Session
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Goal.M1.FamB3

/-!
  Zeroing partners over B for the generalised session body (assignment K3-W5 r6,
  the `F1/FamB3` pattern): every answer of a session execution carries label `0`,
  which flows to every level, so zeroing fixes every classified event and the
  zeroed partner of a session execution is the execution itself. Hence coupled
  chains (the `ChainEqvZ` of `FamB3`, here) have equal low observations, and the
  zeroed picks are executions. The remaining coupling (thread advance and the
  deterministic head step) is in the following modules of this folder.
-/

/-- Zeroing fixes every classified event of the session body: an answer at label
    `0` flows to every level. -/
theorem zeroEv_sessGen_of_form {ℓ : Nat} {e : Ev} (h : SessBEventForm e) :
    zeroEv ℓ e = e := by
  rcases h with rfl | ⟨v, rfl, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, hl, -⟩ |
    rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · have hfl : Flows m.label ℓ := by rw [hl]; simp only [Flows, Nat.zero_and]
    exact zeroEv_recv_of_flows hfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- The classified form is preserved by zeroing (it is the identity there). -/
theorem sessBEventForm_recvMap_zero {ℓ : Nat} {x : Execution}
    (hform : ∀ i e, x.event i = some e → SessBEventForm e) {i : Nat} {e : Ev}
    (hi : (zeroMap ℓ x).event i = some e) : SessBEventForm e := by
  obtain ⟨e0, hi0, rfl⟩ := recvMap_event_preimage hi
  rw [zeroEv_sessGen_of_form (hform i e0 hi0)]
  exact hform i e0 hi0

/-- The zeroed partner of an execution of the generalised session body is the
    execution itself. -/
theorem zeroMap_sessGen_eq {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt) {h : Hw} (hc : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB txt h x) (ℓ : Nat) : zeroMap ℓ x = x := by
  have hform : ∀ i e, x.event i = some e → SessBEventForm e := sessGen_b_class F hc hx
  have hev : ∀ i, (x.event i).map (zeroEv ℓ) = x.event i := by
    intro i
    cases hxi : x.event i with
    | none => simp only [Option.map_none]
    | some e => rw [Option.map_some, zeroEv_sessGen_of_form (hform i e hxi)]
  cases x
  simp only [zeroMap, recvMap]
  congr 1
  funext i
  exact hev i

/-- A zeroed partner of a session execution is again an execution (it is the
    execution itself). -/
theorem execsB_zeroMap_sessGen {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt) {h : Hw} (hc : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB txt h x) (ℓ : Nat) :
    M.execsB txt h (zeroMap ℓ x) := by
  rw [zeroMap_sessGen_eq F hc hx]
  exact hx

/-- Context `0` is in domain `0` at every index of every execution of the
    generalised session body: no switch and no spawn occurs. -/
theorem domainAt_zero_sessGen {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt) {h : Hw} (hc : h.cpuFaults = false)
    (hdom0init : ∀ c, M.initDom txt c = 0) {z : Execution}
    (hz : M.execsB txt h z) : ∀ i d, z.DomainAt 0 i d → d = 0 := by
  have hdom0 : z.domain0 = M.initDom txt := hz.1.2.1
  have hform : ∀ i e, z.event i = some e → SessBEventForm e := sessGen_b_class F hc hz
  intro i d hd
  rcases hd with ⟨s, -, hs, -⟩ | ⟨-, hstart⟩
  · rcases hform s _ hs with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · rcases hstart with ⟨s, c0, hs, -⟩ | ⟨-, hdom⟩
    · rcases hform s _ hs with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
        ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
        ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
    · rw [hdom0] at hdom
      show d = 0
      rw [← hdom]
      exact hdom0init 0

/-- The pick of a classified event is unchanged by zeroing the execution and
    the event. -/
theorem pickB_zeroMap_sessGen {ℓ : Nat} {decl : Decl} {x : Execution} {i : Nat} {e : Ev}
    (hform : SessBEventForm e) (hi : x.event i = some e) :
    pickB decl ℓ (zeroMap ℓ x) (zeroEv ℓ e) = pickB decl ℓ x e := by
  have hz : zeroEv ℓ e = e := zeroEv_sessGen_of_form hform
  rw [hz]
  rcases hform with rfl | ⟨v, rfl, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, hl, -⟩ |
    rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ <;> rfl

/-- No classified event of the session body is a register glitch. -/
theorem glitchOfB_none_sessGen {e : Ev} (h : SessBEventForm e) : glitchOfB e = none := by
  rcases h with rfl | ⟨v, rfl, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ <;> rfl

/-- An ask of the session body is a program event of context `0`. -/
theorem progCtx_sessGen_ask {decl : Decl} (hout : decl.outside 0 = false) :
    progCtx decl (.ask 0 0) = some 0 := by
  simp only [progCtx, programEv, Ev.ctx, hout] <;> rfl

/-- A send of the session body is a program event of context `0`. -/
theorem progCtx_sessGen_send {decl : Decl} {v : Nat} (hout : decl.outside 0 = false) :
    progCtx decl (.send 0 ⟨0, 0, v⟩ 0 false none) = some 0 := by
  simp only [progCtx, programEv, Ev.ctx, hout] <;> rfl

/-- A tick of the session body is a program event of context `0`. -/
theorem progCtx_sessGen_tick {decl : Decl} (hout : decl.outside 0 = false)
    (d : Nat) (rd : Bool) : progCtx decl (.tick 0 d rd) = some 0 := by
  simp only [progCtx, programEv, Ev.ctx, hout] <;> rfl

/-- A touch is no program event. -/
theorem progCtx_sessGen_touch {decl : Decl} (hout : decl.outside 0 = false)
    (cell w : Nat) : progCtx decl (.touch 0 cell w) = none := by
  simp only [progCtx, programEv, Ev.ctx, hout] <;> rfl

/-- A transient run is no program event. -/
theorem progCtx_sessGen_spec {decl : Decl} (hout : decl.outside 0 = false)
    (pc n cell w : Nat) (sc : List TChoice) (ds : Nat) :
    progCtx decl (.spec 0 pc n cell w sc ds) = none := by
  simp only [progCtx, programEv, Ev.ctx, hout] <;> rfl

/-- An answer is no program event. -/
theorem progCtx_sessGen_recv {decl : Decl} (hout : decl.outside 0 = false) (m : Message) :
    progCtx decl (.recv 0 m) = none := by
  simp only [progCtx, programEv, Ev.ctx, hout] <;> rfl

/-- A crash is no program event. -/
theorem progCtx_sessGen_crash {decl : Decl} (hout : decl.outside 0 = false) :
    progCtx decl .crash = none := by
  simp only [progCtx, programEv, Ev.ctx, hout] <;> rfl

/-- A fault is no program event. -/
theorem progCtx_sessGen_fault {decl : Decl} (hout : decl.outside 0 = false)
    (l v : Nat) : progCtx decl (.fault l v) = none := by
  simp only [progCtx, programEv, Ev.ctx, hout] <;> rfl

/-- Noise of the hardware is no program event. -/
theorem progCtx_sessGen_noise {decl : Decl} (hout : decl.outside 0 = false)
    (cell w : Nat) : progCtx decl (.noise cell w) = none := by
  simp only [progCtx, programEv, Ev.ctx, hout] <;> rfl

/-- A write-back of the hardware is no program event. -/
theorem progCtx_sessGen_writeBack {decl : Decl} (hout : decl.outside 0 = false)
    (l : Nat) : progCtx decl (.writeBack l) = none := by
  simp only [progCtx, programEv, Ev.ctx, hout] <;> rfl

/-- A drain of the hardware is no program event. -/
theorem progCtx_sessGen_drainDev {decl : Decl} (hout : decl.outside 0 = false)
    (l : Nat) : progCtx decl (.drainDev l) = none := by
  simp only [progCtx, programEv, Ev.ctx, hout, Ev.acts, Ev.timing, Bool.not_false,
    Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]

/-- A touch shows in its pick only as a mark of its context. -/
theorem pickB_touch_sessGen {decl : Decl} {ℓ : Nat} {z : Execution} {cell w : Nat}
    (hout : decl.outside 0 = false) :
    pickB decl ℓ z (.touch 0 cell w) = .mark 0 ((Ev.touch 0 cell w).ctorIdx + 1) := by
  show (if decl.outside 0 = true then Ev.touch 0 cell w
    else Ev.mark 0 ((Ev.touch 0 cell w).ctorIdx + 1)) = _
  rw [hout]
  rfl

/-- The thread of context `0` of an execution of the generalised session body,
    with its facts. -/
theorem thread_of_execsB_sessGen {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt) {h : Hw} {x : Execution}
    (hx : M.execsB txt h x) :
    ∃ evs, x.EventsOf 0 evs ∧ Thread x (M.code txt) h 0 (TCtl.init (M.code txt) 0) evs ∧
      x.WellFormed ∧ x.handoff = canonicalHandoff x.event ∧
      x.domain0 = M.initDom txt ∧ x.durRegion = durableOfText txt ∧
      evs.Pairwise (fun p q => p.1 < q.1) := by
  obtain ⟨hEx, hdur, -, -, -, -⟩ := hx
  obtain ⟨hwf, hdom, -, -, -, -, -, -, -, -, hctxs, hho⟩ := hEx
  obtain ⟨evs, hevOf, hinfo⟩ := hctxs 0
  obtain ⟨hth, -, -, -⟩ := hinfo.1 (F.outsideF 0)
  exact ⟨evs, hevOf, hth, hwf, hho, hdom, hdur, eventsOf_pairwise_lt hwf hevOf⟩

/-- Program order below the size of two executions with the same events agrees. -/
theorem execsB_po_agree_sessGen {M : CodeModel} {txt : String} {h : Hw}
    {x x' : Execution} (hx : M.execsB txt h x) (hx' : M.execsB txt h x')
    (hev : ∀ i, x.event i = x'.event i) {i j : Nat}
    (hi : i < x.size) (hj : j < x.size) (hsize : x.size = x'.size) :
    x.po i j ↔ x'.po i j :=
  execsB_po_agree_f1 hx hx' hev hi hj hsize

/-- A classified event at the coupling bound survives in the coupled remainder,
    unless it is a hardware event. -/
theorem mem_coupled_of_sessForm {x : Execution} {evs eh : List (Nat × Ev)} {N : Nat}
    (hevOf : x.EventsOf 0 evs) (hpres : ∀ p ∈ evs, N ≤ p.1 → p ∈ eh) {e : Ev}
    (he : x.event N = some e) (hform : SessBEventForm e) :
    (N, e) ∈ eh ∨ e.ofHw = true := by
  by_cases hof : e.ofHw = true
  · exact Or.inr hof
  · have hofF : e.ofHw = false := by
      cases h2 : e.ofHw with
      | false => rfl
      | true => exact absurd h2 hof
    refine Or.inl (hpres (N, e) ?_ (le_refl N))
    refine hevOf.1 N e he (Or.inl ⟨?_, hofF⟩)
    rcases hform with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
      ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ |
      ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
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
    · simp only [Ev.ofHw, ↓reduceCtorEq] at hofF

/-- The timed outputs of two observationally equivalent session executions,
    agreeing on the classified form of the first, agree. -/
theorem lowOutputs_agree_sessGen {x x' : Execution}
    (heqv : ExecEqv x x')
    (hform : ∀ i e, x.event i = some e → SessBEventForm e)
    {hw : Hw} {outside conf : Ctx → Bool} {clearance : Ctx → Nat}
    {release : Ctx → Nat → Bool} {level : Nat → Nat} {isolated : Nat → Bool} {ℓ : Nat} :
    x.lowOutputs hw outside conf clearance release level isolated ℓ =
      x'.lowOutputs hw outside conf clearance release level isolated ℓ := by
  have hsize := heqv.1
  have hev := heqv.2.1
  simp only [Execution.lowOutputs, hsize]
  apply flatMap_congr_mem
  intro i hi
  rw [hev i]
  cases hxi : x'.event i with
  | none =>
      simp only [Execution.obsOf, Execution.viewOf, hev, hxi, ↓reduceCtorEq,
          Option.toList_none, List.map_nil, List.nil_append]
  | some e =>
      have hfe : SessBEventForm e := hform i e (by rw [hev i]; exact hxi)
      rcases hfe with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ |
        ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ <;>
        simp only [Execution.obsOf, Execution.viewOf, hev, hxi, ↓reduceCtorEq,
          Option.toList_none, List.map_nil, List.nil_append, wallAt_agree heqv]

/-- The timed inputs of two observationally equivalent session executions,
    agreeing on the classified form of the first, agree. -/
theorem lowInputs_agree_sessGen {x x' : Execution}
    (heqv : ExecEqv x x')
    (hform : ∀ i e, x.event i = some e → SessBEventForm e)
    {outside : Ctx → Bool} {wall : List (Ctx × Nat) → Nat} {isolated : Nat → Bool}
    {ℓ : Nat} :
    x.lowInputs outside clearance wall isolated ℓ = x'.lowInputs outside clearance wall isolated ℓ := by
  have hsize := heqv.1
  have hev := heqv.2.1
  simp only [Execution.lowInputs, hsize]
  apply filterMap_congr_mem
  intro i hi
  rw [hev i]
  cases hxi : x'.event i with
  | none => simp only [Execution.inputOf, hev, hxi, ↓reduceCtorEq, Option.map_none, Option.map_some]
  | some e =>
      have hfe : SessBEventForm e := hform i e (by rw [hev i]; exact hxi)
      rcases hfe with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, hl, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ |
        ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
      · simp only [Execution.inputOf, hev, hxi, ↓reduceCtorEq, Option.map_none, Option.map_some]
      · simp only [Execution.inputOf, hev, hxi, ↓reduceCtorEq, Option.map_none, Option.map_some]
      · simp only [Execution.inputOf, hev, hxi, ↓reduceCtorEq, Option.map_none, Option.map_some]
      · simp only [Execution.inputOf, hev, hxi, ↓reduceCtorEq, Option.map_none, Option.map_some]
      · by_cases hfl : Flows m.label ℓ <;>
          simp only [Execution.inputOf, hfl, ↓reduceIte, Option.map_none, Option.map_some,
            wallAt_agree heqv]
      · simp only [Execution.inputOf, wallAt_agree heqv, Option.map_none, Option.map_some]
      all_goals simp only [Execution.inputOf, hev, hxi, ↓reduceCtorEq, Option.map_none,
          Option.map_some, wallAt_agree heqv]

/-- Coupled reached chains have the same low observation at every level: the
    zeroed partners are the executions themselves, and every low component is
    unchanged by zeroing. -/
theorem lowObsB_eq_of_chainEqvZ_sessGen {M : CodeModel} {txt : String}
    {outFirst : Bool} (F : SessGenFacts outFirst M txt) {h : Hw}
    (hc : h.cpuFaults = false)
    (hrandom : ∀ q, (M.decl txt).random q = []) {ℓ : Nat} {A A' : AdversaryB}
    (hvalid : A.ValidF true (M.execsB txt h) (M.decl txt) (M.initDom txt))
    (hvalid' : A'.ValidF true (M.execsB txt h) (M.decl txt) (M.initDom txt))
    {hs hs' : List Execution} (hr : ReachedBF true (M.decl txt) (M.initDom txt) A hs)
    (hr' : ReachedBF true (M.decl txt) (M.initDom txt) A' hs')
    (hchain : ChainEqvZ (M.initDom txt) ℓ hs hs') :
    M.lowObsB txt h ℓ hs = M.lowObsB txt h ℓ hs' := by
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
  have hlastz0 := hchain.lastExec
  rw [zeroMap_sessGen_eq F hc hxE, zeroMap_sessGen_eq F hc hxE'] at hlastz0
  have hformz : ∀ i e, (lastExec (M.initDom txt) hs).event i = some e →
      SessBEventForm e := sessGen_b_class F hc hxE
  have h1 : (lastExec (M.initDom txt) hs).lowOutputs h (M.decl txt).outside h.confined
        (M.decl txt).clearance (M.decl txt).release (M.decl txt).level h.isolated ℓ =
      (lastExec (M.initDom txt) hs').lowOutputs h (M.decl txt).outside h.confined
        (M.decl txt).clearance (M.decl txt).release (M.decl txt).level h.isolated ℓ :=
    lowOutputs_agree_sessGen hlastz0 hformz
  have h4 : (lastExec (M.initDom txt) hs).lowInputs (M.decl txt).outside (M.decl txt).clearance h.wall h.isolated ℓ =
      (lastExec (M.initDom txt) hs').lowInputs (M.decl txt).outside (M.decl txt).clearance h.wall h.isolated ℓ :=
    lowInputs_agree_sessGen hlastz0 hformz
  have h2 : (lastExec (M.initDom txt) hs).sharedSeen h.outsideTouches h.wall =
      (lastExec (M.initDom txt) hs').sharedSeen h.outsideTouches h.wall :=
    sharedSeen_agree hlastz0 h.outsideTouches h.wall
  have hseen : enabledSeenB (M.execsB txt h) (M.decl txt) h.wall h.isolated ℓ
        (M.initDom txt) hs =
      enabledSeenB (M.execsB txt h) (M.decl txt) h.wall h.isolated ℓ (M.initDom txt) hs' := by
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
        have htakeEqv := hchain.2 j
        rw [zeroMap_sessGen_eq F hc hxj, zeroMap_sessGen_eq F hc hxj'] at htakeEqv
        exact enabledB_agree htakeEqv
    · have htakeEqv := hchain.2 j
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
        rw [zeroMap_sessGen_eq F hc hxj, zeroMap_sessGen_eq F hc hxj'] at htakeEqv
        simp only [Execution.obsTime, timelineBefore_agree htakeEqv.2.1, htakeEqv.1]
  have h3 : enabledChangesB (M.execsB txt h) (M.decl txt) h.wall h.isolated ℓ
        (M.initDom txt) hs =
      enabledChangesB (M.execsB txt h) (M.decl txt) h.wall h.isolated ℓ (M.initDom txt) hs' := by
    simp only [enabledChangesB, hseen]
  simp only [CodeModel.lowObsB, h1, h2, h3, h4]

end Gabbro.Core.Goal.M1.Session4
