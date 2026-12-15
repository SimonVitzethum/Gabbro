module

public import Core.Trusted.Proofs.K3.M1.Session.ClassA
public import Core.Trusted.Proofs.K3.M1.Session.Pair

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
    SessFacts M (sessPair.getD 0 "") ∧ SessFacts M (sessPair.getD 1 "") :=
  ⟨sessFacts_p_sessA hE, sessFacts_p_sessB hE⟩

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
    {k : Nat} (hk : k < 2) {u : CSys} (hu : SessInv u) {e : Option CEv} {v : CSys}
    (hC : CStep (M.code (sessPair.getD k "")) (M.decl (sessPair.getD k "")) (hs k) u e v) :
    SessInv v ∧ SessEvForm u e := by
  obtain ⟨FA, FB⟩ := sessPair_facts hE
  have hf := sessPair_faultfree hE hrows hk
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact ⟨(cstep_sess_class FA hf.1 hf.2 hu hC).1, (cstep_sess_class FA hf.1 hf.2 hu hC).2.1⟩
  · exact ⟨(cstep_sess_class FB hf.1 hf.2 hu hC).1, (cstep_sess_class FB hf.1 hf.2 hu hC).2.1⟩

/-- One system step of the pair keeps every component's invariant, and labels
    every component either with nothing or with a classified session event. -/
theorem sessSysStep_inv {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hs : Nat → Hw} (hrows : ∀ k, k < 2 → M.rowsHold (sessPair.getD k "") (hs k))
    {u : Nat → CSys} {e : Nat → Option CEv} {v : Nat → CSys}
    (hu : ∀ k, k < 2 → SessInv (u k))
    (hstep : SysStep (fun k => M.code (sessPair.getD k ""))
      (fun k => M.decl (sessPair.getD k "")) hs 2 sessWiring u e v) :
    (∀ k, k < 2 → SessInv (v k)) ∧
    (∀ k, k < 2 → e k = none ∨ SessEvForm (u k) (e k)) := by
  cases hstep with
  | solo hk hC _ _ =>
    rename_i kk e0 v0
    refine ⟨fun k hk2 => ?_, fun k hk2 => ?_⟩
    · by_cases hkk : k = kk
      · subst hkk
        show SessInv (upd u kk v0 kk)
        simp only [upd, ↓reduceIte]
        exact (sessStep_inv hE hrows hk (hu kk hk) hC).1
      · show SessInv (upd u kk v0 k)
        simp only [upd, hkk, ↓reduceIte]
        exact hu k hk2
    · by_cases hkk : k = kk
      · subst hkk
        right
        show SessEvForm (u kk) (only kk e0 kk)
        simp only [only, ↓reduceIte]
        exact (sessStep_inv hE hrows hk (hu kk hk) hC).2
      · left
        show only kk e0 k = none
        simp only [only, hkk, ↓reduceIte]
  | send hk hj hne hC _ _ hC2 =>
    rename_i kk jj e0 v0 v1 c m
    refine ⟨fun k hk2 => ?_, fun k hk2 => ?_⟩
    · by_cases hkk : k = kk
      · subst hkk
        show SessInv (upd (upd u kk v0) jj v1 kk)
        have h1 : kk ≠ jj := fun hh => hne hh.symm
        simp only [upd, h1, ↓reduceIte]
        exact (sessStep_inv hE hrows hk (hu kk hk) hC).1
      · by_cases hkj : k = jj
        · subst hkj
          show SessInv (upd (upd u kk v0) jj v1 jj)
          simp only [upd, ↓reduceIte]
          exact (sessStep_inv hE hrows hj (hu jj hj) hC2).1
        · show SessInv (upd (upd u kk v0) jj v1 k)
          simp only [upd, hkk, hkj, ↓reduceIte]
          exact hu k hk2
    · by_cases hkk : k = kk
      · subst hkk
        right
        show SessEvForm (u kk)
          ((fun k' => if k' = kk then e0 else if k' = jj then
            some (.env (.recv c { m with label := (M.decl (sessPair.getD jj "")).qlabel m.qid }))
            else none) kk)
        simp only [↓reduceIte]
        exact (sessStep_inv hE hrows hk (hu kk hk) hC).2
      · by_cases hkj : k = jj
        · subst hkj
          right
          show SessEvForm (u jj)
            ((fun k' => if k' = kk then e0 else if k' = jj then
              some (.env (.recv c { m with label := (M.decl (sessPair.getD jj "")).qlabel m.qid }))
              else none) jj)
          have h1 : jj ≠ kk := fun hh => hne hh.symm
          simp only [h1, ↓reduceIte]
          exact (sessStep_inv hE hrows hj (hu jj hj) hC2).2
        · left
          show (fun k' => if k' = kk then e0 else if k' = jj then
              some (.env (.recv c { m with label := (M.decl (sessPair.getD jj "")).qlabel m.qid }))
              else none) k = none
          simp only [hkk, hkj, ↓reduceIte]
  | drop hk hC _ _ =>
    rename_i kk jj e0 v0 c m
    refine ⟨fun k hk2 => ?_, fun k hk2 => ?_⟩
    · by_cases hkk : k = kk
      · subst hkk
        show SessInv (upd u kk v0 kk)
        simp only [upd, ↓reduceIte]
        exact (sessStep_inv hE hrows hk (hu kk hk) hC).1
      · show SessInv (upd u kk v0 k)
        simp only [upd, hkk, ↓reduceIte]
        exact hu k hk2
    · by_cases hkk : k = kk
      · subst hkk
        right
        show SessEvForm (u kk) (only kk e0 kk)
        simp only [only, ↓reduceIte]
        exact (sessStep_inv hE hrows hk (hu kk hk) hC).2
      · left
        show only kk e0 k = none
        simp only [only, hkk, ↓reduceIte]
  | wait =>
    exact ⟨hu, fun k _ => Or.inl rfl⟩

/-- Every component of every state of a system run of the pair keeps the session
    invariant, and every label is nothing or a classified session event. -/
theorem sessSysRun_inv {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hs : Nat → Hw} (hrows : ∀ k, k < 2 → M.rowsHold (sessPair.getD k "") (hs k))
    {state : Nat → Nat → CSys} {label : Nat → Nat → Option CEv}
    (h0 : state 0 = fun k => M.init (sessPair.getD k ""))
    (hstep : ∀ t, SysStep (fun k => M.code (sessPair.getD k ""))
      (fun k => M.decl (sessPair.getD k "")) hs 2 sessWiring (state t) (label t)
      (state (t + 1))) :
    (∀ t k, k < 2 → SessInv (state t k)) ∧
    (∀ t k, k < 2 → label t k = none ∨ SessEvForm (state t k) (label t k)) := by
  have hinit : ∀ k, k < 2 → SessInv (state 0 k) := by
    intro k hk
    rw [h0]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact sessInv_init (sessFacts_p_sessA hE)
    · exact sessInv_init (sessFacts_p_sessB hE)
  have hinv : ∀ t k, k < 2 → SessInv (state t k) := by
    intro t
    induction t with
    | zero => exact hinit
    | succ t ih => exact (sessSysStep_inv hE hrows ih (hstep t)).1
  refine ⟨hinv, fun t k hk => ?_⟩
  exact (sessSysStep_inv hE hrows hinv (hstep t)).2 k hk

/-- The flows clause of `SystemKept` for the session pair over A: every delivered
    message carries label `0` into the receiver's declared label `0`. -/
theorem k3m1_sess_sysFlows {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hs : Nat → Hw} (hrows : ∀ k, k < 2 → M.rowsHold (sessPair.getD k "") (hs k))
    {state : Nat → Nat → CSys} {label : Nat → Nat → Option CEv}
    (h0 : state 0 = fun k => M.init (sessPair.getD k ""))
    (hstep : ∀ t, SysStep (fun k => M.code (sessPair.getD k ""))
      (fun k => M.decl (sessPair.getD k "")) hs 2 sessWiring (state t) (label t)
      (state (t + 1))) :
    ∀ t k j c m, k < 2 → deliver (sessWiring.out k) (label t k) = some (j, c, m) →
      Flows m.label ((M.decl (sessPair.getD j "")).qlabel m.qid) := by
  obtain ⟨hinv, hforms⟩ := sessSysRun_inv hE hrows h0 hstep
  obtain ⟨FA, FB⟩ := sessPair_facts hE
  intro t k j c m hk hdel
  have hk2 : k < 2 := hk
  have hj2 : j < 2 := by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · have ho : sessWiring.out 0 = [⟨0, 1, 0, 0⟩] := rfl
      rw [ho] at hdel
      simp only [deliver, List.find?_cons, List.find?_nil] at hdel
      rcases hdel with hdel | hdel
      · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdel
        omega
      · cases hdel
    · have ho : sessWiring.out 1 = [⟨0, 0, 0, 0⟩] := rfl
      rw [ho] at hdel
      simp only [deliver, List.find?_cons, List.find?_nil] at hdel
      rcases hdel with hdel | hdel
      · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdel
        omega
      · cases hdel
  have hmlab : m.label = 0 := by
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
        simp only [deliver, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdel
        obtain ⟨h1, h2, h3⟩ := hdel
        rw [← h2]
        rfl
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
  have hqlab : (M.decl (sessPair.getD j "")).qlabel m.qid = 0 := by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact FA.qlabelF m.qid
    · exact FB.qlabelF m.qid
  rw [hmlab, hqlab]
  rfl

end Gabbro.Core.Goal.M1.Session
