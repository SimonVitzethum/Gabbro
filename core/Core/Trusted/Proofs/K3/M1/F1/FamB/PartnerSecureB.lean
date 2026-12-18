module

public import Core.Trusted.Proofs.K3.M1.F1.FamB.PartnerZeroB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Secrecy over machine B by partner executions (assignment K3-W1c, parts 3 and 4):
  a `recvOnly` partner changes neither enabledness after any prefix nor the enabled
  changes, because an extension by one event of the partner prefix restores to an
  extension of the original prefix (and conversely partners forward), with the same
  acting event. Hence every family execution is matched by its zeroed partner at every
  level, and every extension is matched both ways: `Secure` over B for the family,
  including `p_secret` at level `0`, whose answers to question `0` carry label `1`.
-/

/-- A `recvOnly` map preserves whether an event acts. -/
theorem recvOnly_acts {φ : Nat → Ev → Ev} (hφ : recvOnly φ) (i : Nat) (e : Ev) :
    (φ i e).acts = e.acts := by
  rcases hφ i e with h1 | ⟨c, m, m', he, h2, -, -, -⟩
  · rw [h1]
  · subst he
    rw [h2]
    rfl

/-- Enabledness after a prefix is the same for a partner execution: an extension by one
    acting event of the partner prefix restores to an extension of the original prefix,
    and an extension of the original prefix partners forward. -/
theorem enabledB_recvMap_truncate {M : CodeModel} {p : String} {head lbl ch : Nat}
    {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB p h x) {φ : Nat → Ev → Ev} (hφ : recvOnly φ) (j c : Ctx) :
    EnabledB (M.execsB p h) ((recvMap φ x).truncate j) c ↔
      EnabledB (M.execsB p h) (x.truncate j) c := by
  have hform : ∀ i e, x.event i = some e → f1BEventForm head lbl ch qlab e :=
    f1_b_class hInstr hentry hout hlabel hcpu hx
  constructor
  · rintro ⟨y, e, hy, hext, hsz, hev, hctx, hacts⟩
    have hexti : ∀ i, i < j → y.event i = (x.event i).map (φ i) :=
      fun i hi => hext.2.2.1 i hi
    refine ⟨recvMap (restoreEv x j) y, e,
      execsB_recvMap (restoreEv_recvOnly hx j) hInstr hentry hout hlabel hcpu hy, ?_, hsz, ?_,
      hctx, hacts⟩
    · refine ⟨hext.1, hext.2.1, ?_, ?_⟩
      · intro i hi
        show (y.event i).map (restoreEv x j i) = x.event i
        rw [hexti i hi]
        cases hxi : x.event i with
        | none => simp only [Option.map_none]
        | some e0 =>
          rcases hform i e0 hxi with rfl | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
            ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
          · simp only [Option.map_some]
            rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
            simp only [restoreEv, hi, ↓reduceIte, hxi]
          · simp only [Option.map_some]
            rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
            simp only [restoreEv, hi, ↓reduceIte, hxi]
          · simp only [Option.map_some]
            rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
            simp only [restoreEv, hi, ↓reduceIte, hxi]
          · rcases hφ i (.recv 0 m) with h1 | ⟨c0, m0, m2, he, h2, hqid, hlab, -⟩
            · simp only [Option.map_some, h1, restoreEv, hxi]
              split
              · split <;> rfl
              · contradiction
            · cases he
              simp only [Option.map_some, h2, restoreEv, hxi]
              split
              · rw [if_pos ⟨trivial, hqid.symm, hlab.symm⟩]
              · contradiction
          · simp only [Option.map_some]
            rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
            simp only [restoreEv, hi, ↓reduceIte, hxi]
          · simp only [Option.map_some]
            rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
            simp only [restoreEv, hi, ↓reduceIte, hxi]
          · simp only [Option.map_some]
            rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
            simp only [restoreEv, hi, ↓reduceIte, hxi]
          · simp only [Option.map_some]
            rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
            simp only [restoreEv, hi, ↓reduceIte, hxi]
          · simp only [Option.map_some]
            rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
            simp only [restoreEv, hi, ↓reduceIte, hxi]
      · intro i1 j1 hi1 hj1
          · simp only [Option.map_some]
            rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
            simp only [restoreEv, hi, ↓reduceIte, hxi]
        exact ⟨(hext.2.2.2 i1 j1 hi1 hj1).1, (hext.2.2.2 i1 j1 hi1 hj1).2⟩
    · show (y.event j).map (restoreEv x j j) = some e
      have hev' : y.event j = some e := hev
      rw [hev', Option.map_some, restoreEv_of_ge (Nat.le_refl j) e]
  · rintro ⟨y, e, hy, hext, hsz, hev, hctx, hacts⟩
    have hexti : ∀ i, i < j → y.event i = x.event i :=
      fun i hi => hext.2.2.1 i hi
    refine ⟨recvMap φ y, φ j e,
      execsB_recvMap hφ hInstr hentry hout hlabel hcpu hy, ?_, hsz, ?_, ?_, ?_⟩
    · refine ⟨hext.1, hext.2.1, ?_, ?_⟩
      · intro i hi
        show (y.event i).map (φ i) = (x.event i).map (φ i)
        rw [hexti i hi]
      · intro i1 j1 hi1 hj1
        exact ⟨(hext.2.2.2 i1 j1 hi1 hj1).1, (hext.2.2.2 i1 j1 hi1 hj1).2⟩
    · show (y.event j).map (φ j) = some (φ j e)
      have hev' : y.event j = some e := hev
      rw [hev', Option.map_some]
    · rw [recvOnly_ctx hφ]
      exact hctx
    · rcases hacts with ha | ⟨cell, w, ha⟩
      · exact Or.inl (by rw [recvOnly_acts hφ]; exact ha)
      · refine Or.inr ⟨cell, w, ?_⟩
        rw [ha]
        exact recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)

/-- The enabled changes along a partner execution agree with the original. -/
theorem enabledChangesB_recvMap {M : CodeModel} {p : String} {head lbl ch : Nat}
    {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB p h x) {φ : Nat → Ev → Ev} (hφ : recvOnly φ) {ℓ : Nat} :
    (recvMap φ x).enabledChangesB (M.execsB p h) (M.decl p).outside h.wall h.isolated
        (M.decl p).level ℓ =
      x.enabledChangesB (M.execsB p h) (M.decl p).outside h.wall h.isolated (M.decl p).level ℓ := by
  simp only [Execution.enabledChangesB]
  congr 1
  apply List.map_congr_left
  intro j _
  congr 1
  · funext c
    exact propext ⟨fun h1 => ⟨h1.1, (enabledB_recvMap_truncate hInstr hentry hout hlabel hcpu hx
      hφ j c).mp h1.2⟩, fun h1 => ⟨h1.1, (enabledB_recvMap_truncate hInstr hentry hout hlabel
      hcpu hx hφ j c).mpr h1.2⟩⟩
  · simp only [Execution.obsTime, timelineBefore_recvMap hφ x]

/-- Secrecy over machine B for a family program, by the zeroed partner: every execution
    is matched by its partner with secret answers zeroed, at every level and with no
    hypothesis on the answer labels, and every extension is matched both ways. -/
theorem f1_secureB_zero {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false) (ℓ : Nat) :
    M.Secure p h ℓ (M.execsB p h) := by
  intro x hx
  have hform : ∀ i e, x.event i = some e → f1BEventForm head lbl ch qlab e :=
    f1_b_class hInstr hentry hout hlabel hcpu hx
  refine ⟨recvMap (fun _ e => zeroEv ℓ e) x,
    execsB_recvMap (zeroEv_recvOnly ℓ) hInstr hentry hout hlabel hcpu hx,
    secretsZero_zeroRecvMap hInstr hentry hout hlabel hcpu hx ℓ, (by intro i a b ha hb _; rw [allocRequests_recvMap (zeroEv_recvOnly ℓ) x] at hb; exact congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))),
    lowInputs_recvMap hInstr hentry hout hlabel hcpu hx (zeroEv_recvOnly ℓ)
      (fun i c m _ hf => zeroEv_recv_of_flows hf),
    noiseList_recvMap hInstr hentry hout hlabel hcpu hx (zeroEv_recvOnly ℓ),
    lowOutputs_recvMap hInstr hentry hout hlabel hcpu hx (zeroEv_recvOnly ℓ),
    sharedSeen_recvMap (zeroEv_recvOnly ℓ) x h.outsideTouches h.wall,
    enabledChangesB_recvMap hInstr hentry hout hlabel hcpu hx (zeroEv_recvOnly ℓ), ?_, ?_⟩
  · intro z0 hz0 hext0
    refine ⟨recvMap (fun _ e => zeroEv ℓ e) z0,
      execsB_recvMap (zeroEv_recvOnly ℓ) hInstr hentry hout hlabel hcpu hz0, ?_,
      secretsZero_zeroRecvMap hInstr hentry hout hlabel hcpu hz0 ℓ, (by intro i a b ha hb _; rw [allocRequests_recvMap (zeroEv_recvOnly ℓ) z0] at hb; exact congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))),
      lowInputs_recvMap hInstr hentry hout hlabel hcpu hz0 (zeroEv_recvOnly ℓ)
        (fun i c m _ hf => zeroEv_recv_of_flows hf),
      noiseList_recvMap hInstr hentry hout hlabel hcpu hz0 (zeroEv_recvOnly ℓ),
      lowOutputs_recvMap hInstr hentry hout hlabel hcpu hz0 (zeroEv_recvOnly ℓ),
      sharedSeen_recvMap (zeroEv_recvOnly ℓ) z0 h.outsideTouches h.wall,
      enabledChangesB_recvMap hInstr hentry hout hlabel hcpu hz0 (zeroEv_recvOnly ℓ)⟩
    refine ⟨hext0.1, hext0.2.1, ?_, ?_⟩
    · intro i hi
      show (z0.event i).map (fun e => zeroEv ℓ e) = (x.event i).map (fun e => zeroEv ℓ e)
      rw [hext0.2.2.1 i hi]
    · intro i1 j1 hi1 hj1
      exact ⟨(hext0.2.2.2 i1 j1 hi1 hj1).1, (hext0.2.2.2 i1 j1 hi1 hj1).2⟩
  · intro z' hz' hext'
    have hformz' : ∀ i e, z'.event i = some e → f1BEventForm head lbl ch qlab e :=
      f1_b_class hInstr hentry hout hlabel hcpu hz'
    have hflows : ∀ i c m, z'.event i = some (.recv c m) → Flows m.label ℓ →
        restoreEv x x.size i (.recv c m) = .recv c m := by
      intro i c m hi hf
      by_cases hi2 : i < x.size
      · have hzi : z'.event i = (x.event i).map (fun e => zeroEv ℓ e) := hext'.2.2.1 i hi2
        cases hxi : x.event i with
        | none =>
          rw [hxi] at hzi
          simp only [Option.map_none] at hzi
          rw [hzi] at hi
          cases hi
        | some e0 =>
          rcases hform i e0 hxi with rfl | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m0, rfl, -, -⟩ | rfl |
            ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
          · rw [hxi, Option.map_some, zeroEv_of_not_recv (fun c0 m hc => by cases hc)] at hzi
            rw [hzi] at hi
            cases hi
          · rw [hxi, Option.map_some, zeroEv_of_not_recv (fun c0 m hc => by cases hc)] at hzi
            rw [hzi] at hi
            cases hi
          · rw [hxi, Option.map_some, zeroEv_of_not_recv (fun c0 m hc => by cases hc)] at hzi
            rw [hzi] at hi
            cases hi
          · by_cases hf0 : Flows m0.label ℓ
            · rw [hxi, Option.map_some, zeroEv_recv_of_flows hf0] at hzi
              rw [hzi] at hi
              cases hi
              simp only [restoreEv, hi2, ↓reduceIte, hxi]
              split <;> rfl
            · rw [hxi, Option.map_some, zeroEv_recv_of_not_flows hf0] at hzi
              rw [hzi] at hi
              cases hi
              exact (hf0 hf).elim
          · rw [hxi, Option.map_some, zeroEv_of_not_recv (fun c0 m hc => by cases hc)] at hzi
            rw [hzi] at hi
            cases hi
          · rw [hxi, Option.map_some, zeroEv_of_not_recv (fun c0 m hc => by cases hc)] at hzi
            rw [hzi] at hi
            cases hi
          · rw [hxi, Option.map_some, zeroEv_of_not_recv (fun c0 m hc => by cases hc)] at hzi
            rw [hzi] at hi
            cases hi
          · rw [hxi, Option.map_some, zeroEv_of_not_recv (fun c0 m hc => by cases hc)] at hzi
            rw [hzi] at hi
            cases hi
          · rw [hxi, Option.map_some, zeroEv_of_not_recv (fun c0 m hc => by cases hc)] at hzi
            rw [hzi] at hi
            cases hi
      · exact restoreEv_of_ge (Nat.le_of_not_lt hi2) _
          · rw [hxi, Option.map_some, zeroEv_of_not_recv (fun c0 m hc => by cases hc)] at hzi
            rw [hzi] at hi
            cases hi
    refine ⟨recvMap (restoreEv x x.size) z',
      execsB_recvMap (restoreEv_recvOnly hx x.size) hInstr hentry hout hlabel hcpu hz', ?_, (by intro i a b ha hb _; rw [allocRequests_recvMap (restoreEv_recvOnly hx x.size) z'] at ha; exact congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))),
      (lowInputs_recvMap hInstr hentry hout hlabel hcpu hz' (restoreEv_recvOnly hx x.size)
        hflows).symm,
      (noiseList_recvMap hInstr hentry hout hlabel hcpu hz' (restoreEv_recvOnly hx x.size)).symm,
      (lowOutputs_recvMap hInstr hentry hout hlabel hcpu hz' (restoreEv_recvOnly hx x.size)).symm,
      (sharedSeen_recvMap (restoreEv_recvOnly hx x.size) z' h.outsideTouches h.wall).symm,
      (enabledChangesB_recvMap hInstr hentry hout hlabel hcpu hz'
        (restoreEv_recvOnly hx x.size)).symm⟩
    refine ⟨hext'.1, hext'.2.1, ?_, ?_⟩
    · intro i hi
      show (z'.event i).map (restoreEv x x.size i) = x.event i
      have hzi : z'.event i = (x.event i).map (fun e => zeroEv ℓ e) := hext'.2.2.1 i hi
      cases hxi : x.event i with
      | none =>
        rw [hxi] at hzi
        simp only [hzi, Option.map_none]
      | some e0 =>
        rcases hform i e0 hxi with rfl | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
          ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
        · rw [hzi, hxi, Option.map_some, zeroEv_of_not_recv (fun c0 m hc => by cases hc)]
          · rw [hzi, hxi, Option.map_some, zeroEv_of_not_recv (fun c0 m hc => by cases hc)]
        simp only [Option.map_some, restoreEv, hi, ↓reduceIte, hxi]
          simp only [Option.map_some, restoreEv, hi, ↓reduceIte, hxi]
        · rw [hzi, hxi, Option.map_some, zeroEv_of_not_recv (fun c0 m hc => by cases hc)]
          simp only [Option.map_some, restoreEv, hi, ↓reduceIte, hxi]
        · rw [hzi, hxi, Option.map_some, zeroEv_of_not_recv (fun c0 m hc => by cases hc)]
          simp only [Option.map_some, restoreEv, hi, ↓reduceIte, hxi]
        · by_cases hf : Flows m.label ℓ
          · rw [hzi, hxi, Option.map_some, zeroEv_recv_of_flows hf]
            simp only [Option.map_some, restoreEv, hi, ↓reduceIte, hxi]
            split <;> rfl
          · rw [hzi, hxi, Option.map_some, zeroEv_recv_of_not_flows hf]
            simp only [Option.map_some, restoreEv, hi, ↓reduceIte, hxi]
            rw [if_pos ⟨trivial, trivial, trivial⟩]
        · rw [hzi, hxi, Option.map_some, zeroEv_of_not_recv (fun c0 m hc => by cases hc)]
          simp only [Option.map_some, restoreEv, hi, ↓reduceIte, hxi]
        · rw [hzi, hxi, Option.map_some, zeroEv_of_not_recv (fun c0 m hc => by cases hc)]
          simp only [Option.map_some, restoreEv, hi, ↓reduceIte, hxi]
        · rw [hzi, hxi, Option.map_some, zeroEv_of_not_recv (fun c0 m hc => by cases hc)]
          simp only [Option.map_some, restoreEv, hi, ↓reduceIte, hxi]
        · rw [hzi, hxi, Option.map_some, zeroEv_of_not_recv (fun c0 m hc => by cases hc)]
          simp only [Option.map_some, restoreEv, hi, ↓reduceIte, hxi]
        · rw [hzi, hxi, Option.map_some, zeroEv_of_not_recv (fun c0 m hc => by cases hc)]
          simp only [Option.map_some, restoreEv, hi, ↓reduceIte, hxi]
    · intro i1 j1 hi1 hj1
      exact ⟨(hext'.2.2.2 i1 j1 hi1 hj1).1, (hext'.2.2.2 i1 j1 hi1 hj1).2⟩

end Gabbro.Core.Goal.M1.FamB
