module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.System.SystemStuckA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The group-extension clause of `SystemKept` over machine A for the session
  pair (assignment K3-W5b, task 1), and the whole `SystemKept` for the pair:
  a context waiting at `take` takes (possibly nothing new), reads the payload
  and sends — all its own steps, the send delivered to the peer — reaching a
  synchronising step within three steps, with no loss, crash, fault or glitch.
-/

/-- The extension state: the run up to `m`, then the waiting program's take,
    payload read and coupled send, then standing. -/
def sessExtState (state : Nat → Nat → CSys) (m k j : Nat) (v1 v2 v3 w1 : CSys)
    (t : Nat) : Nat → CSys :=
  if t ≤ m then state t
  else if t = m + 1 then upd (state m) k v1
  else if t = m + 2 then upd (upd (state m) k v1) k v2
  else upd (upd (upd (upd (state m) k v1) k v2) k v3) j w1

/-- The extension label: the run before `m`, then take, payload read and the
    coupled send, then nothing. -/
def sessExtLabel (label : Nat → Nat → Option CEv) (m k j : Nat)
    (eTake ePay eSend eRecv : Option CEv) (t : Nat) : Nat → Option CEv :=
  if t < m then label t
  else if t = m then only k eTake
  else if t = m + 1 then only k ePay
  else if t = m + 2 then fun k' => if k' = k then eSend else if k' = j then eRecv else none
  else fun _ => none

/-- The extension state up to `m` is the run. -/
theorem sessExtState_le {state : Nat → Nat → CSys} {m k j : Nat} {v1 v2 v3 w1 : CSys}
    {t : Nat} (ht : t ≤ m) :
    sessExtState state m k j v1 v2 v3 w1 t = state t := by
  simp only [sessExtState, ht, ↓reduceIte]

/-- The extension state at `m + 1`. -/
theorem sessExtState_m1 {state : Nat → Nat → CSys} {m k j : Nat}
    {v1 v2 v3 w1 : CSys} :
    sessExtState state m k j v1 v2 v3 w1 (m + 1) = upd (state m) k v1 := by
  simp only [sessExtState, show ¬ (m + 1 ≤ m) by omega, ↓reduceIte]

/-- The extension state at `m + 2`. -/
theorem sessExtState_m2 {state : Nat → Nat → CSys} {m k j : Nat}
    {v1 v2 v3 w1 : CSys} :
    sessExtState state m k j v1 v2 v3 w1 (m + 2) = upd (upd (state m) k v1) k v2 := by
  simp only [sessExtState, show ¬ (m + 2 ≤ m) by omega,
    show ¬ (m + 2 = m + 1) by omega, ↓reduceIte]

/-- The extension state from `m + 3` on. -/
theorem sessExtState_m3 {state : Nat → Nat → CSys} {m k j : Nat}
    {v1 v2 v3 w1 : CSys} {t : Nat} (ht : m + 3 ≤ t) :
    sessExtState state m k j v1 v2 v3 w1 t =
      upd (upd (upd (upd (state m) k v1) k v2) k v3) j w1 := by
  simp only [sessExtState, show ¬ (t ≤ m) by omega, show ¬ (t = m + 1) by omega,
    show ¬ (t = m + 2) by omega, ↓reduceIte]

/-- The extension label before `m` is the run. -/
theorem sessExtLabel_lt {label : Nat → Nat → Option CEv} {m k j : Nat}
    {eTake ePay eSend eRecv : Option CEv} {t : Nat} (ht : t < m) :
    sessExtLabel label m k j eTake ePay eSend eRecv t = label t := by
  simp only [sessExtLabel, ht, ↓reduceIte]

/-- The extension label at `m`. -/
theorem sessExtLabel_m {label : Nat → Nat → Option CEv} {m k j : Nat}
    {eTake ePay eSend eRecv : Option CEv} :
    sessExtLabel label m k j eTake ePay eSend eRecv m = only k eTake := by
  simp only [sessExtLabel, show ¬ (m < m) by omega, ↓reduceIte]

/-- The extension label at `m + 1`. -/
theorem sessExtLabel_m1 {label : Nat → Nat → Option CEv} {m k j : Nat}
    {eTake ePay eSend eRecv : Option CEv} :
    sessExtLabel label m k j eTake ePay eSend eRecv (m + 1) = only k ePay := by
  simp only [sessExtLabel, show ¬ (m + 1 < m) by omega,
    show ¬ (m + 1 = m) by omega, ↓reduceIte]

/-- The extension label at `m + 2`. -/
theorem sessExtLabel_m2 {label : Nat → Nat → Option CEv} {m k j : Nat}
    {eTake ePay eSend eRecv : Option CEv} :
    sessExtLabel label m k j eTake ePay eSend eRecv (m + 2) =
      fun k' => if k' = k then eSend else if k' = j then eRecv else none := by
  simp only [sessExtLabel, show ¬ (m + 2 < m) by omega,
    show ¬ (m + 2 = m) by omega, show ¬ (m + 2 = m + 1) by omega, ↓reduceIte]

/-- A take or payload act delivers nothing. -/
theorem deliver_act_none_sess {ws : List Wire} {d cell w : Nat} {rd : Bool} :
    deliver ws (some (.act 0 none false d cell w rd)) = none := rfl

/-- No event delivers nothing. -/
theorem deliver_none_sess {ws : List Wire} : deliver ws none = none := rfl

/-- An environment receive delivers nothing. -/
theorem deliver_env_sess {ws : List Wire} {c : Ctx} {m : Msg} :
    deliver ws (some (.env (.recv c m))) = none := rfl

/-- The delivery of the coupled send of the extension, out of program `0`. -/
theorem deliver_ext_send0 {vv d cell w : Nat} :
    deliver (sessWiring.out 0)
        (some (.act 0 (some (.send 0 ⟨0, 0, vv⟩ 0 false none)) true d cell w false)) =
      some (1, 0, ⟨0, 0, vv⟩) := rfl

/-- The delivery of the coupled send of the extension, out of program `1`. -/
theorem deliver_ext_send1 {vv d cell w : Nat} :
    deliver (sessWiring.out 1)
        (some (.act 0 (some (.send 0 ⟨0, 0, vv⟩ 0 false none)) true d cell w false)) =
      some (0, 0, ⟨0, 0, vv⟩) := rfl

/-- The group-extension clause of `SystemKept` for the session pair over A. -/
theorem k3m1_sess_sysExtends {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hs : Nat → Hw} (hrows : ∀ k, k < 2 → M.rowsHold (sessPair.getD k "") (hs k))
    {state : Nat → Nat → CSys} {label : Nat → Nat → Option CEv}
    (h0 : state 0 = fun k => M.init (sessPair.getD k ""))
    (hstep : ∀ t, SysStep (fun k => M.code (sessPair.getD k ""))
      (fun k => M.decl (sessPair.getD k "")) hs 2 sessWiring (state t) (label t)
      (state (t + 1))) :
    sessWiring.Ranked → ∀ m t0, t0 ≤ m → (∀ s, t0 ≤ s → s < m →
      ¬ Broken sessWiring 2 label s) →
      (∀ s, s < m → Broken sessWiring 2 label s → s < t0) →
      (t0 = 0 ∨ Broken sessWiring 2 label (t0 - 1)) → ∀ g : List (Nat × Ctx), g ≠ [] →
      (∀ p ∈ g, p.1 < 2 ∧ ∃ p' ∈ g, WaitsOn sessWiring
        ((fun k => M.code (sessPair.getD k "")) p.1) p.1 p'.1 (state m p.1) p.2) →
      ∃ (state' : Nat → Nat → CSys) (label' : Nat → Nat → Option CEv) (m' : Nat),
        m ≤ m' ∧ (∀ t, t ≤ m → state' t = state t) ∧
        (∀ t, t < m → label' t = label t) ∧
        (∀ t, t < m' → SysStep (fun k => M.code (sessPair.getD k ""))
          (fun k => M.decl (sessPair.getD k "")) hs 2 sessWiring (state' t)
          (label' t) (state' (t + 1))) ∧
        (∀ s, m ≤ s → s < m' → ¬ Broken sessWiring 2 label' s) ∧
        (∀ t k, m ≤ t → t < m' → (∀ l v, label' t k ≠ some (.env (.fault l v))) ∧
          ∀ c pc r v cap, label' t k ≠ some (.glitch c pc r v cap)) ∧
        ∃ p ∈ g, ∃ t st v d cell w' rd, m ≤ t ∧ t < m' ∧
          label' t p.1 = some (.act p.2 (some st) v d cell w' rd) ∧
          st.synchronizes (fun d => ((fun k => M.decl (sessPair.getD k "")) p.1).outside d &&
            !((fun k => M.decl (sessPair.getD k "")) p.1).device d) = true ∧
          st.givesFresh (state' t p.1).ref := by
  intro _ m t0 _ _ _ _ g hgne hg
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil g hgne
  obtain ⟨hp1lt, p', hp', hwait⟩ := hg p hp
  obtain ⟨hinv, -⟩ := sessSysRun_inv hE hrows h0 hstep
  have hchar := sess_waitsOn_char hE (hinv m p.1 hp1lt) hwait
  obtain ⟨-, hp2, hpc2, hpne, -, hp'lt⟩ := hchar
  obtain ⟨FA, FB⟩ := sessPair_facts hE
  have hFk : SessFacts M (sessPair.getD p.1 "") := by
    rcases (by omega : p.1 = 0 ∨ p.1 = 1) with hh | hh
    · rw [hh]; exact FA
    · rw [hh]; exact FB
  have hFj : SessFacts M (sessPair.getD p'.1 "") := by
    rcases (by omega : p'.1 = 0 ∨ p'.1 = 1) with hh | hh
    · rw [hh]; exact FA
    · rw [hh]; exact FB
  obtain ⟨hfk, hck⟩ := sessPair_faultfree hE hrows hp1lt
  obtain ⟨hfj, -⟩ := sessPair_faultfree hE hrows hp'lt
  obtain ⟨d1, c1, w1, v1, hC1, hinv1, hpcv1⟩ :=
    take_step_sess hFk hfk hck (hinv m p.1 hp1lt) hpc2
  obtain ⟨d2, c2, w2, v2, hC2, hinv2, hpcv2⟩ :=
    msgPayload_step_sess hFk hfk hck hinv1 hpcv1
  obtain ⟨vv, d3, c3, w3, v3, hC3, -, -, hvlt⟩ :=
    send_step_sess hFk hfk hck hinv2 hpcv2
  obtain ⟨w1s, hC4, -, -⟩ := recv_step_sess hFj hfj (hinv m p'.1 hp'lt)
    (m := ⟨0, 0, vv⟩) rfl hvlt
  have hC4' : CStep (M.code (sessPair.getD p'.1 "")) (M.decl (sessPair.getD p'.1 ""))
      (hs p'.1) (state m p'.1)
      (some (.env (.recv 0
          { qid := 0, label := ((fun k => M.decl (sessPair.getD k "")) p'.1).qlabel 0,
            payload := vv }))) w1s := by
    have hq0 : ((fun k => M.decl (sessPair.getD k "")) p'.1).qlabel 0 = 0 :=
      hFj.qlabelF 0
    rw [hq0]
    exact hC4
  have hdel_ext : deliver (sessWiring.out p.1)
      (some (.act 0 (some (.send 0 ⟨0, 0, vv⟩ 0 false none)) true d3 c3 w3 false)) =
      some (p'.1, 0, ⟨0, 0, vv⟩) := by
    rcases (by omega : p.1 = 0 ∨ p.1 = 1) with hh | hh
    · have hp'1 : p'.1 = 1 := by omega
      rw [hh, hp'1]
      exact deliver_ext_send0
    · have hp'0 : p'.1 = 0 := by omega
      rw [hh, hp'0]
      exact deliver_ext_send1
  refine ⟨sessExtState state m p.1 p'.1 v1 v2 v3 w1s,
    sessExtLabel label m p.1 p'.1
      (some (.act 0 none false d1 c1 w1 true))
      (some (.act 0 none false d2 c2 w2 false))
      (some (.act 0 (some (.send 0 ⟨0, 0, vv⟩ 0 false none)) true d3 c3 w3 false))
      (some (.env (.recv 0
          { qid := 0, label := ((fun k => M.decl (sessPair.getD k "")) p'.1).qlabel 0,
            payload := vv }))),
    m + 3, by omega, fun t ht => sessExtState_le ht, fun t ht => sessExtLabel_lt ht,
    ?_, ?_, ?_, ?_⟩
  · -- The three extension steps, and the run before `m`.
    intro t ht
    rcases (by omega : t < m ∨ t = m ∨ t = m + 1 ∨ t = m + 2) with
      htlt | htm | htm1 | htm2
    · rw [sessExtState_le (by omega : t ≤ m), sessExtLabel_lt htlt,
        sessExtState_le (by omega : t + 1 ≤ m)]
      exact hstep t
    · rw [htm, sessExtState_le (Nat.le_refl m), sessExtLabel_m, sessExtState_m1]
      refine SysStep.solo hp1lt ?_ ?_ ?_
      · exact hC1
      · intro c mm heq _ _ _ _
        simp only [Option.some.injEq, reduceCtorEq] at heq
      · exact deliver_act_none_sess
    · rw [htm1, sessExtState_m1, sessExtLabel_m1, sessExtState_m2]
      refine SysStep.solo hp1lt ?_ ?_ ?_
      · simp only [upd, ↓reduceIte]
        exact hC2
      · intro c mm heq _ _ _ _
        simp only [Option.some.injEq, reduceCtorEq] at heq
      · exact deliver_act_none_sess
    · rw [htm2, sessExtState_m2, sessExtLabel_m2, sessExtState_m3 (by omega : m + 3 ≤ m + 3)]
      refine SysStep.send hp1lt hp'lt hpne ?_ hdel_ext ?_ ?_
      · simp only [upd, ↓reduceIte]
        exact hC3
      · simp only [upd, hpne, ↓reduceIte]
        exact (hinv m p'.1 hp'lt).1.2.1 0
      · simp only [upd, hpne, ↓reduceIte]
        exact hC4'
  · -- No extension step is broken.
    intro s hs1 hs2 hb
    obtain ⟨kk, hk2, hor⟩ := hb
    rcases (by omega : s = m ∨ s = m + 1 ∨ s = m + 2) with rfl | rfl | rfl
    · rw [sessExtLabel_m] at hor
      rcases hor with hcrash | ⟨j, c, mm, hdel, hnone⟩
      · by_cases hkk : kk = p.1
        · simp only [only, hkk, ↓reduceIte] at hcrash
          simp only [Option.some.injEq, reduceCtorEq] at hcrash
        · simp only [only, hkk, ↓reduceIte] at hcrash
          cases hcrash
      · by_cases hkk : kk = p.1
        · subst hkk
          simp only [only, ↓reduceIte] at hdel
          rw [deliver_act_none_sess] at hdel
          cases hdel
        · simp only [only, hkk, ↓reduceIte] at hdel
          rw [deliver_none_sess] at hdel
          cases hdel
    · rw [sessExtLabel_m1] at hor
      rcases hor with hcrash | ⟨j, c, mm, hdel, hnone⟩
      · by_cases hkk : kk = p.1
        · simp only [only, hkk, ↓reduceIte] at hcrash
          simp only [Option.some.injEq, reduceCtorEq] at hcrash
        · simp only [only, hkk, ↓reduceIte] at hcrash
          cases hcrash
      · by_cases hkk : kk = p.1
        · subst hkk
          simp only [only, ↓reduceIte] at hdel
          rw [deliver_act_none_sess] at hdel
          cases hdel
        · simp only [only, hkk, ↓reduceIte] at hdel
          rw [deliver_none_sess] at hdel
          cases hdel
    · rw [sessExtLabel_m2] at hor
      rcases hor with hcrash | ⟨j, c, mm, hdel, hnone⟩
      · by_cases hkk : kk = p.1
        · simp only [hkk, ↓reduceIte, Option.some.injEq, reduceCtorEq] at hcrash
        · by_cases hkj : kk = p'.1
          · simp only [hkk, hkj, hpne, ↓reduceIte, Option.some.injEq, CEv.env.injEq,
              reduceCtorEq] at hcrash
          · simp only [hkk, hkj, ↓reduceIte] at hcrash
            cases hcrash
      · by_cases hkk : kk = p.1
        · subst hkk
          have hjp : j = p'.1 := by
            simp only [↓reduceIte] at hdel
            rw [hdel_ext] at hdel
            simp only [Option.some.injEq, Prod.mk.injEq] at hdel
            exact hdel.1.symm
          subst hjp
          simp only [hpne, ↓reduceIte] at hnone
          cases hnone
        · by_cases hkj : kk = p'.1
          · subst hkj
            simp only [hpne, ↓reduceIte] at hdel
            rw [deliver_env_sess] at hdel
            cases hdel
          · simp only [hkk, hkj, ↓reduceIte] at hdel
            rw [deliver_none_sess] at hdel
            cases hdel
  · -- No extension step is a fault or a glitch.
    intro t kk ht1 ht2
    rcases (by omega : t = m ∨ t = m + 1 ∨ t = m + 2) with rfl | rfl | rfl
    · rw [sessExtLabel_m]
      by_cases hkk : kk = p.1
      · refine ⟨fun l v h => ?_, fun c pc r v cap h => ?_⟩ <;>
          simp only [only, hkk, ↓reduceIte, Option.some.injEq, CEv.env.injEq,
            reduceCtorEq] at h
      · refine ⟨fun l v h => ?_, fun c pc r v cap h => ?_⟩ <;>
          simp only [only, hkk, ↓reduceIte] at h <;> cases h
    · rw [sessExtLabel_m1]
      by_cases hkk : kk = p.1
      · refine ⟨fun l v h => ?_, fun c pc r v cap h => ?_⟩ <;>
          simp only [only, hkk, ↓reduceIte, Option.some.injEq, CEv.env.injEq,
            reduceCtorEq] at h
      · refine ⟨fun l v h => ?_, fun c pc r v cap h => ?_⟩ <;>
          simp only [only, hkk, ↓reduceIte] at h <;> cases h
    · rw [sessExtLabel_m2]
      by_cases hkk : kk = p.1
      · refine ⟨fun l v h => ?_, fun c pc r v cap h => ?_⟩ <;>
          simp only [hkk, ↓reduceIte, Option.some.injEq, CEv.env.injEq,
            reduceCtorEq] at h
      · by_cases hkj : kk = p'.1
        · refine ⟨fun l v h => ?_, fun c pc r v cap h => ?_⟩ <;>
            simp only [hkk, hkj, hpne, ↓reduceIte, Option.some.injEq, CEv.env.injEq,
              reduceCtorEq] at h
        · refine ⟨fun l v h => ?_, fun c pc r v cap h => ?_⟩ <;>
            simp only [hkk, hkj, ↓reduceIte] at h <;> cases h
  · -- The send at `m + 2` synchronises.
    refine ⟨p, hp, m + 2, .send 0 ⟨0, 0, vv⟩ 0 false none, true, d3, c3, w3, false,
      by omega, by omega, ?_, rfl, True.intro⟩
    rw [hp2, sessExtLabel_m2]
    simp only [↓reduceIte]

/-- The whole `SystemKept` for the session pair over A. -/
theorem k3m1_sess_systemKept {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hs : Nat → Hw} (hrows : ∀ k, k < 2 → M.rowsHold (sessPair.getD k "") (hs k)) :
    SystemKept (fun k => M.code (sessPair.getD k ""))
      (fun k => M.decl (sessPair.getD k "")) hs 2 sessWiring
      (fun k => M.init (sessPair.getD k "")) := by
  intro state label h0 hstep
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact k3m1_sess_sysFlows hE hrows h0 hstep
  · exact k3m1_sess_sysWalks hE hrows h0 hstep
  · exact k3m1_sess_sysStuck hE hrows h0 hstep
  · exact k3m1_sess_sysExtends hE hrows h0 hstep

end Gabbro.Core.Goal.M1.Session
