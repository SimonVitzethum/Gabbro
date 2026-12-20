module

public import Core.Trusted.Proofs.K3.M1.Conc.Session.ClassA
public import Core.Trusted.Proofs.K3.M1.Conc.Session.Pair

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The session pair as a system over machine A (assignment K3-W5, part of the
  `SystemKept` pair lemma): every component of every system state of the pair
  keeps the session invariant, because each system step is a solo, send or drop
  step of the stepping programs (or a wait), and the single-program
  classification (`cstep_sess_class`) keeps the invariant over each. From the
  invariant, the flows clause of `SystemKept` (every delivered label flows into
  the receiver's declared label: both are `0`) is proved here. The
  session-walks, stuck-group and group-extension clauses of `SystemKept` over
  A remain open (see the report); over B and S the pair lemmas are open as well.
-/

/-- The per-program facts of the pair at index `0` resp. `1`, as the pair's code,
    declaration and hardware functions read them. -/
theorem sessPair_facts {M : CodeModel} (hE : M.elaborate = elaborateText) :
    SessFacts M (sessPair.getD 0 "") pSessAD.length ∧
    SessFacts M (sessPair.getD 1 "") pSessAD.length := by
  refine ⟨sessFacts_p_sessA hE, ?_⟩
  have hB := sessFacts_p_sessB hE
  rwa [pSessBD_length_eq] at hB

/-- Fault-freeness of the pair's hardware choices from their rows. -/
theorem sessPair_faultfree {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hs : Nat → Hw} (hrows : ∀ k, k < 2 → M.rowsHold (sessPair.getD k "") (hs k))
    {k : Nat} (hk : k < 2) : (hs k).faults = false ∧ (hs k).cpuFaults = false := by
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact pSessA_rowsHold_faultfree hE (hrows 0 (by omega))
  · exact pSessB_rowsHold_faultfree hE (hrows 1 (by omega))

/-- The invariant classification of one component step of the pair. -/
theorem sessStep_inv {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hs : Nat → Hw} (hrows : ∀ k, k < 2 → M.rowsHold (sessPair.getD k "") (hs k))
    {k : Nat} (hk : k < 2) {u : CSys} (hu : SessInv pSessAD.length u) {e : Option CEv} {v : CSys}
    (hC : CStep (M.code (sessPair.getD k "")) (M.decl (sessPair.getD k "")) (hs k) u e v) :
    SessInv pSessAD.length v ∧ SessEvForm pSessAD.length u e := by
  obtain ⟨FA, FB⟩ := sessPair_facts hE
  have hf := sessPair_faultfree hE hrows hk
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact ⟨(cstep_sess_class FA hf.1 hf.2 hu hC).1, (cstep_sess_class FA hf.1 hf.2 hu hC).2.1⟩
  · exact ⟨(cstep_sess_class FB hf.1 hf.2 hu hC).1, (cstep_sess_class FB hf.1 hf.2 hu hC).2.1⟩

/-- One system step of the pair keeps every component's invariant, and labels
    every component either with nothing or with a classified session event. -/
theorem sessSysStep_inv {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hs : Nat → Hw} (hrows : ∀ k, k < 2 → M.rowsHold (sessPair.getD k "") (hs k))
    {u : (Nat → CSys) × Buffer} {e : Nat → Option CEv} {v : (Nat → CSys) × Buffer}
    (hu : ∀ k, k < 2 → SessInv pSessAD.length (u.1 k))
    (hstep : SysStep (fun k => M.code (sessPair.getD k ""))
      (fun k => M.decl (sessPair.getD k "")) hs 2 sessWiring u e v) :
    (∀ k, k < 2 → SessInv pSessAD.length (v.1 k)) ∧
    (∀ k, k < 2 → e k = none ∨ SessEvForm pSessAD.length (u.1 k) (e k)) := by
  cases hstep
  case solo kk e0 v0 hk hC _ _ =>
    refine ⟨fun k hk2 => ?_, fun k hk2 => ?_⟩
    · by_cases hkk : k = kk
      · simp only [upd, hkk, ↓reduceIte]
        exact (sessStep_inv hE hrows hk (hu kk hk) hC).1
      · simp only [upd, hkk, ↓reduceIte]
        exact hu k hk2
    · by_cases hkk : k = kk
      · right
        simp only [only, hkk, ↓reduceIte]
        exact (sessStep_inv hE hrows hk (hu kk hk) hC).2
      · left
        simp only [only, hkk, ↓reduceIte]
  case sendIns kk jj e0 v0 c m hk _hj hC hdel =>
    refine ⟨fun k hk2 => ?_, fun k hk2 => ?_⟩
    · by_cases hkk : k = kk
      · simp only [upd, hkk, ↓reduceIte]
        exact (sessStep_inv hE hrows hk (hu kk hk) hC).1
      · simp only [upd, hkk, ↓reduceIte]
        exact hu k hk2
    · by_cases hkk : k = kk
      · right
        simp only [only, hkk, ↓reduceIte]
        exact (sessStep_inv hE hrows hk (hu kk hk) hC).2
      · left
        simp only [only, hkk, ↓reduceIte]
  case deliverBuf _ jj c m v0 hj _ _ _ hended hC =>
    refine ⟨fun k hk2 => ?_, fun k hk2 => ?_⟩
    · by_cases hkk : k = jj
      · simp only [upd, hkk, ↓reduceIte]
        exact (sessStep_inv hE hrows hj (hu jj hj) hC).1
      · simp only [upd, hkk, ↓reduceIte]
        exact hu k hk2
    · by_cases hkk : k = jj
      · right
        simp only [only, hkk, ↓reduceIte]
        exact (sessStep_inv hE hrows hj (hu jj hj) hC).2
      · left
        simp only [only, hkk, ↓reduceIte]
  case dup x hx _ =>
    exact ⟨hu, fun k _ => Or.inl rfl⟩
  case dropBuf x hx _ _ =>
    exact ⟨hu, fun k _ => Or.inl rfl⟩
  case corrupt kk j c m m' idx _ _ _ _ _ =>
    exact ⟨hu, fun k _ => Or.inl rfl⟩
  case wait =>
    exact ⟨hu, fun k _ => Or.inl rfl⟩

/-- Every component of every state of a system run of the pair keeps the session
    invariant, and every label is nothing or a classified session event. -/
theorem sessSysRun_inv {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hs : Nat → Hw} (hrows : ∀ k, k < 2 → M.rowsHold (sessPair.getD k "") (hs k))
    {state : Nat → (Nat → CSys) × Buffer} {label : Nat → Nat → Option CEv}
    (h0 : state 0 = ((fun k => M.init (sessPair.getD k "")), []))
    (hstep : ∀ t, SysStep (fun k => M.code (sessPair.getD k ""))
      (fun k => M.decl (sessPair.getD k "")) hs 2 sessWiring (state t) (label t)
      (state (t + 1))) :
    (∀ t k, k < 2 → SessInv pSessAD.length ((state t).1 k)) ∧
    (∀ t k, k < 2 → label t k = none ∨ SessEvForm pSessAD.length ((state t).1 k) (label t k)) := by
  have hinit : ∀ k, k < 2 → SessInv pSessAD.length ((state 0).1 k) := by
    intro k hk
    rw [h0]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact sessInv_init (sessFacts_p_sessA hE)
    · have hB := sessFacts_p_sessB hE
      rw [pSessBD_length_eq] at hB
      exact sessInv_init hB
  have hinv : ∀ t k, k < 2 → SessInv pSessAD.length ((state t).1 k) := by
    intro t
    induction t with
    | zero => exact hinit
    | succ t ih => exact (sessSysStep_inv hE hrows ih (hstep t)).1
  refine ⟨hinv, fun t k hk => ?_⟩
  exact (sessSysStep_inv hE hrows (hinv t) (hstep t)).2 k hk

/-- The flows clause of `SystemKept` for the session pair over A: every delivered
    message carries label `0` into the receiver's declared label `0`. -/
theorem k3m1_sess_sysFlows {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hs : Nat → Hw} (hrows : ∀ k, k < 2 → M.rowsHold (sessPair.getD k "") (hs k))
    {state : Nat → (Nat → CSys) × Buffer} {label : Nat → Nat → Option CEv}
    (h0 : state 0 = ((fun k => M.init (sessPair.getD k "")), []))
    (hstep : ∀ t, SysStep (fun k => M.code (sessPair.getD k ""))
      (fun k => M.decl (sessPair.getD k "")) hs 2 sessWiring (state t) (label t)
      (state (t + 1))) :
    ∀ t k j c m, k < 2 → deliver (sessWiring.out k) (label t k) = some (j, c, m) →
      Flows m.label ((M.decl (sessPair.getD j "")).qlabel m.qid) := by
  obtain ⟨hinv, hforms⟩ := sessSysRun_inv hE hrows h0 hstep
  obtain ⟨FA, FB⟩ := sessPair_facts hE
  intro t k j c m hk hdel
  have hk2 : k < 2 := hk
  have hmlab : m.label = 0 ∧ j < 2 := by
    rcases hforms t k hk with hnone | hform
    · rw [hnone] at hdel
      simp only [deliver] at hdel
      cases hdel
    · rcases hform with (⟨d, cell, w, hev, -⟩ | ⟨d, cell, w, hev, -⟩ |
        ⟨d, cell, w, hev, -⟩ | ⟨v, d, cell, w, hev, -, -⟩ | ⟨d, cell, w, hev, -⟩ |
        ⟨m', hev, -, -⟩ | hev | ⟨l, hev⟩ | ⟨pc, n, cell, w, sc, ds, hev, -⟩ |
        ⟨cell, w, hev⟩)
      · rw [hev] at hdel
        simp only [deliver] at hdel
        cases hdel
      · rw [hev] at hdel
        simp only [deliver] at hdel
        cases hdel
      · rw [hev] at hdel
        simp only [deliver] at hdel
        cases hdel
      · rw [hev] at hdel
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · have hdel2 : (some (1, 0, ({ qid := 0, label := 0, payload := v } : Msg)) :
              Option (Nat × Ctx × Msg)) = some (j, c, m) := hdel
          simp only [Option.some.injEq, Prod.mk.injEq] at hdel2
          obtain ⟨hj, hc0, hm⟩ := hdel2
          exact ⟨by rw [← hm], by omega⟩
        · have hdel2 : (some (0, 0, ({ qid := 0, label := 0, payload := v } : Msg)) :
              Option (Nat × Ctx × Msg)) = some (j, c, m) := hdel
          simp only [Option.some.injEq, Prod.mk.injEq] at hdel2
          obtain ⟨hj, hc0, hm⟩ := hdel2
          exact ⟨by rw [← hm], by omega⟩
      · rw [hev] at hdel
        simp only [deliver] at hdel
        cases hdel
      · rw [hev] at hdel
        simp only [deliver] at hdel
        cases hdel
      · rw [hev] at hdel
        simp only [deliver] at hdel
        cases hdel
      · rw [hev] at hdel
        simp only [deliver] at hdel
        cases hdel
      · rw [hev] at hdel
        simp only [deliver] at hdel
        cases hdel
      · rw [hev] at hdel
        simp only [deliver] at hdel
        cases hdel
  have hj2 : j < 2 := hmlab.2
  have hqlab : (M.decl (sessPair.getD j "")).qlabel m.qid = 0 := by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact FA.qlabelF m.qid
    · exact FB.qlabelF m.qid
  rw [hmlab.1, hqlab]
  rfl

end Gabbro.Core.Goal.M1.Session
