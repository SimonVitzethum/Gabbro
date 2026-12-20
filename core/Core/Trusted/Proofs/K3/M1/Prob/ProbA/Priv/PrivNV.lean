module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivStep
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Ends.BlindSched

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The privacy adversary at `p_priv`: the schedule adversary that acts
  everywhere except that at the takes it lets the due answer arrive — the
  private answer to question `0` with the template payload `a`, the fair
  answers to questions `1` and `2` with template payload `0` (their payload
  is the draw). Its receiving steps are steps of A keeping the invariant,
  and it is valid.
-/

/-- The template answer to question `q` the privacy adversary lets arrive:
    the payload is `p` and the label is `0`. -/
def privMsg (q p : Nat) : Msg := ⟨q, 0, p⟩

/-- Responses are due exactly at the three takes, while the newest answer
    to the asked question has not arrived yet. -/
def recvAtPriv (a : Nat) (u : CSys) : Option Msg :=
  if (u.ctl 0).pc = pPrivD.length + 4 ∧ newestReceived u.ref 0 0 = none then some (privMsg 0 a)
  else if (u.ctl 0).pc = pPrivD.length + 7 ∧ newestReceived u.ref 0 1 = none then some (privMsg 1 0)
  else if (u.ctl 0).pc = pPrivD.length + 10 ∧ newestReceived u.ref 0 2 = none then some (privMsg 2 0)
  else none

/-- The privacy adversary at `p_priv` under hardware `hw`, letting the
    private answer arrive with payload `a`. -/
noncomputable def privAdv (hw : Hw) (u0 : CSys) (a : Nat) : Adversary :=
  schedAdv (elaborateText p_priv) hw u0 0 (recvAtPriv a)

/-- A due response at `p_priv` is one of the three templates at its take. -/
theorem recvAtPriv_eq_some {a : Nat} {u : CSys} {m : Msg} (h : recvAtPriv a u = some m) :
    ((u.ctl 0).pc = pPrivD.length + 4 ∧ newestReceived u.ref 0 0 = none ∧ m = privMsg 0 a) ∨
      ((u.ctl 0).pc = pPrivD.length + 7 ∧ newestReceived u.ref 0 1 = none ∧ m = privMsg 1 0) ∨
      ((u.ctl 0).pc = pPrivD.length + 10 ∧ newestReceived u.ref 0 2 = none ∧ m = privMsg 2 0) := by
  by_cases h1 : (u.ctl 0).pc = pPrivD.length + 4 ∧ newestReceived u.ref 0 0 = none
  · have h2 : recvAtPriv a u = some (privMsg 0 a) := by
      show (if (u.ctl 0).pc = pPrivD.length + 4 ∧ newestReceived u.ref 0 0 = none then some (privMsg 0 a)
        else if (u.ctl 0).pc = pPrivD.length + 7 ∧ newestReceived u.ref 0 1 = none then some (privMsg 1 0)
        else if (u.ctl 0).pc = pPrivD.length + 10 ∧ newestReceived u.ref 0 2 = none then some (privMsg 2 0)
        else none) = some (privMsg 0 a)
      rw [if_pos h1]
    rw [h2] at h
    exact Or.inl ⟨h1.1, h1.2, (Option.some.inj h).symm⟩
  · by_cases h2 : (u.ctl 0).pc = pPrivD.length + 7 ∧ newestReceived u.ref 0 1 = none
    · have h2' : recvAtPriv a u = some (privMsg 1 0) := by
        show (if (u.ctl 0).pc = pPrivD.length + 4 ∧ newestReceived u.ref 0 0 = none then some (privMsg 0 a)
          else if (u.ctl 0).pc = pPrivD.length + 7 ∧ newestReceived u.ref 0 1 = none then some (privMsg 1 0)
          else if (u.ctl 0).pc = pPrivD.length + 10 ∧ newestReceived u.ref 0 2 = none then some (privMsg 2 0)
          else none) = some (privMsg 1 0)
        rw [if_neg h1, if_pos h2]
      rw [h2'] at h
      exact Or.inr (Or.inl ⟨h2.1, h2.2, (Option.some.inj h).symm⟩)
    · by_cases h3 : (u.ctl 0).pc = pPrivD.length + 10 ∧ newestReceived u.ref 0 2 = none
      · have h3' : recvAtPriv a u = some (privMsg 2 0) := by
          show (if (u.ctl 0).pc = pPrivD.length + 4 ∧ newestReceived u.ref 0 0 = none then some (privMsg 0 a)
            else if (u.ctl 0).pc = pPrivD.length + 7 ∧ newestReceived u.ref 0 1 = none then some (privMsg 1 0)
            else if (u.ctl 0).pc = pPrivD.length + 10 ∧ newestReceived u.ref 0 2 = none then some (privMsg 2 0)
            else none) = some (privMsg 2 0)
          rw [if_neg h1, if_neg h2, if_pos h3]
        rw [h3'] at h
        exact Or.inr (Or.inr ⟨h3.1, h3.2, (Option.some.inj h).symm⟩)
      · have h4 : recvAtPriv a u = none := by
          show (if (u.ctl 0).pc = pPrivD.length + 4 ∧ newestReceived u.ref 0 0 = none then some (privMsg 0 a)
            else if (u.ctl 0).pc = pPrivD.length + 7 ∧ newestReceived u.ref 0 1 = none then some (privMsg 1 0)
            else if (u.ctl 0).pc = pPrivD.length + 10 ∧ newestReceived u.ref 0 2 = none then some (privMsg 2 0)
            else none) = none
          rw [if_neg h1, if_neg h2, if_neg h3]
        rw [h4] at h
        cases h

/-- No response is due away from the three takes. -/
theorem recvAtPriv_none_of_pc {a : Nat} {u : CSys}
    (hpc : (u.ctl 0).pc ≠ pPrivD.length + 4 ∧ (u.ctl 0).pc ≠ pPrivD.length + 7 ∧ (u.ctl 0).pc ≠ pPrivD.length + 10) :
    recvAtPriv a u = none := by
  show (if (u.ctl 0).pc = pPrivD.length + 4 ∧ newestReceived u.ref 0 0 = none then some (privMsg 0 a)
    else if (u.ctl 0).pc = pPrivD.length + 7 ∧ newestReceived u.ref 0 1 = none then some (privMsg 1 0)
    else if (u.ctl 0).pc = pPrivD.length + 10 ∧ newestReceived u.ref 0 2 = none then some (privMsg 2 0)
    else none) = none
  rw [if_neg (fun h => hpc.1 h.1), if_neg (fun h => hpc.2.1 h.1),
    if_neg (fun h => hpc.2.2 h.1)]

/-- A response is due at the first take while nothing is newest there. -/
theorem recvAtPriv_some_first {a : Nat} {u : CSys} (hpc : (u.ctl 0).pc = pPrivD.length + 4)
    (hnew : newestReceived u.ref 0 0 = none) : recvAtPriv a u = some (privMsg 0 a) := by
  show (if (u.ctl 0).pc = pPrivD.length + 4 ∧ newestReceived u.ref 0 0 = none then some (privMsg 0 a)
    else if (u.ctl 0).pc = pPrivD.length + 7 ∧ newestReceived u.ref 0 1 = none then some (privMsg 1 0)
    else if (u.ctl 0).pc = pPrivD.length + 10 ∧ newestReceived u.ref 0 2 = none then some (privMsg 2 0)
    else none) = some (privMsg 0 a)
  rw [if_pos ⟨hpc, hnew⟩]

/-- The filled due receive at `p_priv` is a step of A keeping the invariant,
    with the control and the ended flag unchanged, the filled answer newest
    for its question and the other newest answers unchanged. -/
theorem priv_recv_facts {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {a : Nat} (ha : a < 2 ^ 64) {u : CSys} (hu : InvPriv u)
    (hst : u.ref.started 0 = true) {m : Msg} (hm : recvAtPriv a u = some m) {d : Nat}
    (hd : Drawable ((randomDraw (Decl.ofText p_priv) (recvChoice u 0 m).1).map
      (fun r => r.2.2)) d) :
    CStep (elaborateText p_priv) (Decl.ofText p_priv) hw u
        (withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d).1
        (withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d).2 ∧
      InvPriv (withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d).2 ∧
      (∃ m', (withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d).1 =
          some (.env (.recv 0 m')) ∧ m'.qid = m.qid ∧
        newestReceived (withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d).2.ref 0 m.qid =
          some m') ∧
      (∀ q, q ≠ m.qid → newestReceived (withDraw (Decl.ofText p_priv) u
          (recvChoice u 0 m) d).2.ref 0 q = newestReceived u.ref 0 q) ∧
      (withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d).2.ref.ended 0 =
        u.ref.ended 0 ∧
      ((withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d).2.ctl 0).pc =
        (u.ctl 0).pc := by
  obtain (⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩) := recvAtPriv_eq_some hm
  · have hr0 : (Decl.ofText p_priv).random (privMsg 0 a).qid = [] := pPriv_decl.2.2.2
    have hrnd : randomDraw (Decl.ofText p_priv) (recvChoice u 0 (privMsg 0 a)).1 =
        none := by
      rw [randomDraw_recvChoice, hr0]
      simp only [↓reduceIte]
    have hwd : withDraw (Decl.ofText p_priv) u (recvChoice u 0 (privMsg 0 a)) d =
        recvChoice u 0 (privMsg 0 a) := withDraw_of_none hrnd
    have hlab : (privMsg 0 a).label =
        (Decl.ofText p_priv).qlabel (privMsg 0 a).qid := by
      rw [priv_decl_qlabel]
      rfl
    have hstepOr := recvChoice_cstep (code := elaborateText p_priv)
      (decl := Decl.ofText p_priv) (hw := hw)
      (m := privMsg 0 a) hst hlab ha
    rcases hstepOr with hstep | hwait
    · have hclass := priv_class hf hc hu hstep
      have heq : (recvChoice u 0 (privMsg 0 a)).1 =
          some (.env (.recv 0 (privMsg 0 a))) := rfl
      have hrecvClause := hclass.2.2.1 (privMsg 0 a) heq
      rw [hwd]
      exact ⟨hstep, hclass.1,
        ⟨privMsg 0 a, rfl, rfl, hrecvClause.2.2.1 (privMsg 0 a).qid rfl⟩,
        fun q hq => hrecvClause.2.2.2 q hq, hrecvClause.2.1,
        by rw [hrecvClause.1]⟩
    · have hne : (recvChoice u 0 (privMsg 0 a)).1 ≠ none := by
        show (some (CEv.env (Step.recv 0 (privMsg 0 a))) : Option CEv) ≠ none
        exact Option.some_ne_none _
      exact absurd hwait.1 hne
  · have hr1 : (Decl.ofText p_priv).random (privMsg 1 0).qid = [1, 1] := pPriv_decl.2.1
    have hrne : (Decl.ofText p_priv).random (privMsg 1 0).qid ≠ [] := by
      rw [hr1]
      exact List.cons_ne_nil _ _
    have hd2 : d < 2 := by
      have hmap : ((randomDraw (Decl.ofText p_priv)
          (recvChoice u 0 (privMsg 1 0)).1).map (fun r => r.2.2)) = some [1, 1] := by
        rw [randomDraw_recvChoice, hr1]
        simp only [show ¬((1 : Nat) :: [1] = []) from List.cons_ne_nil _ _, ↓reduceIte]
        rfl
      exact (hd [1, 1] hmap).1
    have hwd : withDraw (Decl.ofText p_priv) u (recvChoice u 0 (privMsg 1 0)) d =
        recvChoice u 0 (privMsg 1 d) :=
      withDraw_recvChoice (Decl.ofText p_priv) u 0 (privMsg 1 0) d hrne
    have hlab : (privMsg 1 d).label =
        (Decl.ofText p_priv).qlabel (privMsg 1 d).qid := by
      rw [priv_decl_qlabel]
      rfl
    have hpay : (privMsg 1 d).payload < 2 ^ 64 := by
      have hle : 2 ≤ 2 ^ 64 := Nat.le_self_pow (by omega) 2
      show d < 2 ^ 64
      omega
    have hstepOr := recvChoice_cstep (code := elaborateText p_priv)
      (decl := Decl.ofText p_priv) (hw := hw)
      (m := privMsg 1 d) hst hlab hpay
    rcases hstepOr with hstep | hwait
    · have hclass := priv_class hf hc hu hstep
      have heq : (recvChoice u 0 (privMsg 1 d)).1 =
          some (.env (.recv 0 (privMsg 1 d))) := rfl
      have hrecvClause := hclass.2.2.1 (privMsg 1 d) heq
      rw [hwd]
      exact ⟨hstep, hclass.1,
        ⟨⟨1, 0, d⟩, rfl, rfl, hrecvClause.2.2.1 (privMsg 1 d).qid rfl⟩,
        fun q hq => hrecvClause.2.2.2 q hq, hrecvClause.2.1,
        by rw [hrecvClause.1]⟩
    · have hne : (recvChoice u 0 (privMsg 1 d)).1 ≠ none := by
        show (some (CEv.env (Step.recv 0 (privMsg 1 d))) : Option CEv) ≠ none
        exact Option.some_ne_none _
      exact absurd hwait.1 hne
  · have hr2 : (Decl.ofText p_priv).random (privMsg 2 0).qid = [1, 1] := pPriv_decl.2.2.1
    have hrne : (Decl.ofText p_priv).random (privMsg 2 0).qid ≠ [] := by
      rw [hr2]
      exact List.cons_ne_nil _ _
    have hd2 : d < 2 := by
      have hmap : ((randomDraw (Decl.ofText p_priv)
          (recvChoice u 0 (privMsg 2 0)).1).map (fun r => r.2.2)) = some [1, 1] := by
        rw [randomDraw_recvChoice, hr2]
        simp only [show ¬((1 : Nat) :: [1] = []) from List.cons_ne_nil _ _, ↓reduceIte]
        rfl
      exact (hd [1, 1] hmap).1
    have hwd : withDraw (Decl.ofText p_priv) u (recvChoice u 0 (privMsg 2 0)) d =
        recvChoice u 0 (privMsg 2 d) :=
      withDraw_recvChoice (Decl.ofText p_priv) u 0 (privMsg 2 0) d hrne
    have hlab : (privMsg 2 d).label =
        (Decl.ofText p_priv).qlabel (privMsg 2 d).qid := by
      rw [priv_decl_qlabel]
      rfl
    have hpay : (privMsg 2 d).payload < 2 ^ 64 := by
      have hle : 2 ≤ 2 ^ 64 := Nat.le_self_pow (by omega) 2
      show d < 2 ^ 64
      omega
    have hstepOr := recvChoice_cstep (code := elaborateText p_priv)
      (decl := Decl.ofText p_priv) (hw := hw)
      (m := privMsg 2 d) hst hlab hpay
    rcases hstepOr with hstep | hwait
    · have hclass := priv_class hf hc hu hstep
      have heq : (recvChoice u 0 (privMsg 2 d)).1 =
          some (.env (.recv 0 (privMsg 2 d))) := rfl
      have hrecvClause := hclass.2.2.1 (privMsg 2 d) heq
      rw [hwd]
      exact ⟨hstep, hclass.1,
        ⟨⟨2, 0, d⟩, rfl, rfl, hrecvClause.2.2.1 (privMsg 2 d).qid rfl⟩,
        fun q hq => hrecvClause.2.2.2 q hq, hrecvClause.2.1,
        by rw [hrecvClause.1]⟩
    · have hne : (recvChoice u 0 (privMsg 2 d)).1 ≠ none := by
        show (some (CEv.env (Step.recv 0 (privMsg 2 d))) : Option CEv) ≠ none
        exact Option.some_ne_none _
      exact absurd hwait.1 hne

/-- The privacy adversary at `p_priv` is valid. -/
theorem privAdv_valid {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {a : Nat} (ha : a < 2 ^ 64) :
    Adversary.Valid (M.code p_priv) (M.decl p_priv) hw (M.init p_priv)
      (privAdv hw (M.init p_priv) a) := by
  rw [priv_code_eq hE]
  show Adversary.Valid (elaborateText p_priv) (Decl.ofText p_priv) hw (M.init p_priv)
    (schedAdv (elaborateText p_priv) hw (M.init p_priv) 0 (recvAtPriv a))
  apply schedAdv_valid_gen (Inv := InvPriv)
  · exact invPriv_init hE
  · intro u hu _ hend _
    exact priv_actChoice_step hf hc hu hend
  · intro u m d hu hst hm hd
    obtain ⟨hstep, hinv, -, -, -, -⟩ := priv_recv_facts hf hc ha hu hst hm hd
    exact ⟨Or.inl hstep, hinv⟩

end Gabbro.Core.Goal.M1
