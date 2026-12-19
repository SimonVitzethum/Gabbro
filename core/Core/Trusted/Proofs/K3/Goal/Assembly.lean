module

public import Core.Trusted.Proofs.K3.Goal.LegsGoal
public import Core.Trusted.Proofs.Goal.Lengths
public import Core.Trusted.Proofs.K3.Model
public import Core.Trusted.Proofs.K3.RunsA
public import Core.Trusted.Proofs.K3.GuaranteesA
public import Core.Trusted.Proofs.K3.B.GuaranteesB
public import Core.Trusted.Proofs.K3.B.BridgeB
public import Core.Trusted.Proofs.K3.A.SecureA
public import Core.Trusted.Proofs.K3.A.ProbSecureA
public import Core.Trusted.Proofs.K3.BP.SecureB
public import Core.Trusted.Proofs.K3.BP.ProbSecureB
public import Core.Trusted.Proofs.K3.RefinesAPos
public import Core.Trusted.Proofs.K3.BR.RefinesBPos
public import Core.Trusted.Proofs.K3.SR.RefinesS
public import Core.Trusted.Proofs.K3.A.ProgressA
public import Core.Trusted.Proofs.K3.A.ReplayA
public import Core.Trusted.Proofs.K3.B.PortableB
public import Core.Trusted.Proofs.K3.A.ProbA
public import Core.Trusted.Proofs.K3.BP.ProbB
public import Core.Trusted.Proofs.K3.A.EffectsA
public import Core.Trusted.Proofs.K3.B.EffectsB
public import Core.Trusted.Proofs.K3.B.FlowB
public import Core.Trusted.Proofs.K3.B.SiteB
public import Core.Trusted.Proofs.K3.B.SystemB
public import Core.Trusted.Proofs.K3.Goal.FreeGuaranteesA

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The assembly of the legs of `GabbroGoal` for the test model `M0` (assignment K3-A9): every conjunct
  of `GabbroGoalLegs M0` is one of the proved `k3_*` legs at `p0` (the only accepted program), except
  the three conjuncts taken as hypotheses: sequential consistency (`hsc`, in the form `Statement.lean`
  states it, over the name `SameThreadsComm`), progress over B (`hpb`), and `SRealises` (`hsr`, for which
  no theorem exists yet; `Model.lean` excepts it from `p0_accepted_bundle` as assignment A9). The site
  conjunct needs one hardware choice for both machines; `k3_siteReached_of_rowsHold` gives the A side
  under every rows-holding hardware choice, so the witness of `k3_siteReachedB` serves both.
-/

/-- The one site of `p0` over A is reached under every hardware choice whose rows hold: the one-step
    send trace from the start, as in `k3_siteReached`, with the hardware choice given. -/
theorem k3_siteReached_of_rowsHold {h : Hw} (hrows : M0.rowsHold p0 h) :
    ∀ s, s < (sitesOf p0).length →
      SiteReached (M0.step p0 h) (M0.init p0) (M0.siteOf p0) (deviceCtx p0) s := by
  intro s hs
  have hlen : (sitesOf p0).length = 1 := by
    rw [p0_sitesOf]
    rfl
  have hs0 : s = 0 := by omega
  subst hs0
  obtain ⟨hf, hc⟩ := p0_rowsHold_faultfree hrows
  have hpcinit : ((M0.init p0).ctl 0).pc = 4 := by
    show (Ctl.init (M0.code p0) 0).pc = 4
    simp only [Ctl.init, p0_code_entry]
  obtain ⟨d, cell, w, v, hstep, -, -⟩ := send_step_p0 hf hc p0Inv_init hpcinit
  refine ⟨[(some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d cell w false), v)],
    0, 0, some (.send 0 ⟨0, 0, 0⟩ 0 false none), true, d, cell, w, false,
    Trace.cons hstep (Trace.nil v), rfl, p0_not_device 0, ?_⟩
  show M0.siteOf p0 ((M0.init p0).ctl 0).pc = some 0
  rw [p0_siteOf, hpcinit]
  simp only [↓reduceIte]

/-- The legs of `GabbroGoal` for `M0`, assembled from the `k3_*` legs at `p0`, assuming the SC conjunct
    (`hsc`), the `ProgressesB` conjunct (`hpb`) and `SRealises` at `M0` (`hsr`). -/
theorem k3_goal_legs_of
    (hsc : ∀ p h, M0.accepts p → M0.rowsHold p h → Code.ScOnly (M0.code p) →
      Code.ClockFree (M0.code p) → ∀ x, M0.execsB p h x →
      (x.NoOutsideWrites (M0.decl p).outside ∨ h.mca = true) →
      ∃ y, M0.execsA p h y ∧ SameThreadsComm x y)
    (hpb : ∀ p h, M0.accepts p → M0.rowsHold p h → h.cpuFaults = false →
      ProgressesB (M0.execsB p h) (M0.code p) h
        (fun c => (M0.decl p).outside c || deviceCtx p c) (deviceCtx p))
    (hsr : ∀ p, M0.accepts p → M0.SRealises p) :
    GabbroGoalLegs M0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, 
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hp0 : p = p0 := (m0_accepts_iff p).mp hp
    subst hp0
    exact p0_wellformed.1
  · intro p hp
    have hp0 : p = p0 := (m0_accepts_iff p).mp hp
    subst hp0
    exact p0_wellformed.2.1
  · intro p hp
    have hp0 : p = p0 := (m0_accepts_iff p).mp hp
    subst hp0
    exact p0_wellformed.2.2
  · exact fun p _ => admissibleStart_codeModel_start M0 p
  · exact fun _ _ _ => rfl
  · exact m0_elaborate_pin
  · intro p hp
    have hp0 : p = p0 := (m0_accepts_iff p).mp hp
    subst hp0
    rw [p0_rowsOf]
    exact List.mem_cons_self
  · intro p hp
    have hp0 : p = p0 := (m0_accepts_iff p).mp hp
    subst hp0
    rw [p0_rowsOf]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · intro p hp
    have hp0 : p = p0 := (m0_accepts_iff p).mp hp
    subst hp0
    rw [p0_rowsOf]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))
  · intro p hp hsession
    have hp0 : p = p0 := (m0_accepts_iff p).mp hp
    subst hp0
    obtain ⟨ch, q, side, ts, hch⟩ := hsession
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hsess, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      p0_decl
    change (Decl.ofText p0).session ch = some (q, side, ts) at hch
    rw [hsess ch] at hch
    cases hch
  · intro p hp hf
    have hp0 : p = p0 := (m0_accepts_iff p).mp hp
    subst hp0
    rw [p0_rowsOf]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · intro p hp hr
    have hp0 : p = p0 := (m0_accepts_iff p).mp hp
    subst hp0
    obtain ⟨q, hq⟩ := hr
    have hr0 : (M0.decl p0).random q = [] := p0_decl_prob.2.2.1 q
    rw [hr0] at hq
    exact (hq rfl).elim
  · intro p hp hg
    have hp0 : p = p0 := (m0_accepts_iff p).mp hp
    subst hp0
    obtain ⟨q, a, b, k, hq⟩ := hg
    have hg0 : (M0.decl p0).guess q = none := p0_decl_prob.2.2.2.2.2.2.2.1 q
    rw [hg0] at hq
    cases hq
  · intro p hp hkey
    have hp0 : p = p0 := (m0_accepts_iff p).mp hp
    subst hp0
    rcases hkey with ⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩ <;>
      (obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩) := p0_code_instr_cases pc _ hpc <;> cases hcontra)
  · intro p hp hsecret
    have hp0 : p = p0 := (m0_accepts_iff p).mp hp
    subst hp0
    obtain ⟨-, hclear, -, hqlab, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdevice, -, -, -⟩ :=
      p0_decl
    have hlab : ∀ q, labelOfText p0 q = 0 := fun q => hqlab q
    have hclear0 : ∀ c, (M0.decl p0).clearance c = 0 := hclear
    have hdevice0 : ∀ c, (M0.decl p0).device c = false := hdevice
    have hrand : ∀ q, (M0.decl p0).random q = [] := p0_decl_prob.2.2.1
    have hpriv : ∀ q, (M0.decl p0).privacy q = none := p0_decl_prob.2.2.2.2.2.2.1
    have hguess : ∀ q, (M0.decl p0).guess q = none := p0_decl_prob.2.2.2.2.2.2.2.1
    rcases hsecret with ⟨q, hq⟩ | ⟨c, hc⟩ | ⟨c, hdev, -⟩ | ⟨q, hq⟩ | ⟨q, a, b, hq⟩ |
      ⟨q, a, b, k, hq⟩ |
      ⟨pc, k, sz, lb, kd, pu, ly, ex, hpc, -⟩ | ⟨pc, k, st, sz, lb, kd, pu, ly, ex, hpc, -⟩ |
      ⟨pc, k, st, pg, lb, pu, hpc, -⟩ | ⟨pc, q, pl, lb, ch, rel, au, hpc, hlb⟩ |
      ⟨pc, r, a, b, hpc⟩
    · rw [hlab q] at hq
      exact (hq rfl).elim
    · rw [hclear0 c] at hc
      exact (hc rfl).elim
    · rw [hdevice0 c] at hdev
      cases hdev
    · rw [hrand q] at hq
      exact (hq rfl).elim
    · rw [hpriv q] at hq
      cases hq
    · rw [hguess q] at hq
      cases hq
    · obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩) := p0_code_instr_cases pc _ hpc <;> cases hcontra
    · obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩) := p0_code_instr_cases pc _ hpc <;> cases hcontra
    · obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩) := p0_code_instr_cases pc _ hpc <;> cases hcontra
    · obtain (⟨-, hi⟩ | ⟨-, hi⟩) := p0_code_instr_cases pc _ hpc
      · simp only [Instr.send.injEq] at hi
        exact (hlb hi.2.2.1).elim
      · cases hi
    · obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩) := p0_code_instr_cases pc _ hpc <;> cases hcontra
  · intro p c hp hc
    have hp0 : p = p0 := (m0_accepts_iff p).mp hp
    subst hp0
    have hout : (M0.decl p0).outside c = false := p0_declAt.1 c
    rw [hout] at hc
    cases hc
  · intro p hp htrig
    have hp0 : p = p0 := (m0_accepts_iff p).mp hp
    subst hp0
    rcases htrig with hdev | ⟨c, hc⟩
    · exact absurd p0_selections.2.2.2.1 hdev
    · have hout : (M0.decl p0).outside c = false := p0_declAt.1 c
      rw [hout] at hc
      cases hc
  · exact k3_aGuarantees
  · exact k3_aGuaranteesFree
  · exact k3_bGuarantees
  · exact k3_execsAB
  · intro p h hp hr hf hc ℓ
    have hp0 : p = p0 := (m0_accepts_iff p).mp hp
    subst hp0
    exact ⟨k3_secureA hf hc ℓ, k3_secureB hr ℓ, k3_probNoninterferent hf hc ℓ,
      k3_probNoninterferentB hr ℓ⟩
  · intro p h hp hr
    refine ⟨k3_refinesIdealA p h hp hr, implB_refines_p0 p h hp hr,
      fun os hw h1 h2 => k3_s_lawful_goal p h hp hr os hw h1 h2⟩
  · intro p h hp hr hcpu state label hinf hfair
    have hp0 : p = p0 := (m0_accepts_iff p).mp hp
    subst hp0
    exact k3_progresses hr hcpu state label hinf hfair
  · intro p h hp hr hcpu
    have hp0 : p = p0 := (m0_accepts_iff p).mp hp
    subst hp0
    exact k3_continues hr hcpu
  · exact hpb
  · exact hsc
  · intro p h h' hp hr hr' hconf hhash hmac hkey hfaults hcpu hcrashes hpage hclock
    have hp0 : p = p0 := (m0_accepts_iff p).mp hp
    subst hp0
    exact ⟨k3_portableA hr hr' hconf hhash hmac hkey hfaults hcpu hcrashes hpage hclock,
      k3_portableB p0 h h' hp hr hr' hconf hhash hmac hkey hfaults hcpu hcrashes hpage hclock⟩
  · intro p h hp hr hdet _
    have hp0 : p = p0 := (m0_accepts_iff p).mp hp
    subst hp0
    exact ⟨k3_deterministic hdet, k3_deterministicB hdet⟩
  · intro p h hp _ _ ℓ
    have hp0 : p = p0 := (m0_accepts_iff p).mp hp
    subst hp0
    exact ⟨k3_probGuarantees ℓ, k3_probGuaranteesB ℓ⟩
  · intro p h hp _ _
    have hp0 : p = p0 := (m0_accepts_iff p).mp hp
    subst hp0
    exact ⟨k3_shares, k3_sharesB⟩
  · intro ps hs w hacc hrows hdual
    exact ⟨k3_systemKept ps hs w hacc hrows hdual, k3_systemKeptB ps hs w hacc hrows hdual⟩
  · intro p h hp hr hf hc
    have hp0 : p = p0 := (m0_accepts_iff p).mp hp
    subst hp0
    exact ⟨k3_effectsA hf hc, k3_effectsB p0 h hp hr hf hc, k3_flowsA hf hc,
      k3_flowsB p0 h hp hr hf hc, k3_answersA hf hc, k3_answersB p0 h hp hr hf hc⟩
  · intro p hp s hs
    have hp0 : p = p0 := (m0_accepts_iff p).mp hp
    subst hp0
    obtain ⟨h, hrows, hsiteB⟩ := k3_siteReachedB p0 hp s hs
    exact ⟨h, hrows, k3_siteReached_of_rowsHold hrows s hs, hsiteB⟩
  · intro p h k pt hp _ hf
    have hp0 : p = p0 := (m0_accepts_iff p).mp hp
    subst hp0
    exact ⟨k3_faultsMasked k pt hf, k3_faultsMaskedB k pt hf⟩
  · exact m0_splits
  · exact k3_sgoal
  · intro p hp
    have hp0 : p = p0 := (m0_accepts_iff p).mp hp
    subst hp0
    obtain ⟨hcat, hdur, hlen, hentry, hbdd, hcl, htail, hjump, hbranch, hlast⟩ :=
      p0_accepted_bundle
    have hnoalloc : ∀ pc k size label kind purpose layout exec,
        (M0.code p0).instr pc ≠ some (.alloc k size label kind purpose layout exec) := by
      intro pc k size label kind purpose layout exec hi
      obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩) := p0_code_instr_cases pc _ hi <;>
        cases hcontra
    exact ⟨hcat, hdur, hlen, hsr p0 hp, hentry, hbdd, hcl, hnoalloc, htail, hjump, hbranch, hlast,
      m0_site_pin⟩

end Gabbro.Core.Goal
