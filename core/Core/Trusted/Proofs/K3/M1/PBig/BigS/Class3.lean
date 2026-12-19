module

public import Core.Trusted.Proofs.K3.M1.PBig.BigS.Class2

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Preservation and classification of a system call of the image of `p_big`, the dispatch over
  all step forms, and the classification of whole runs (assignment K3-W4). A call of the image
  is at a call site with its number staged in `.rax`; it neither spawns nor stops a thread
  (its number is never `3` or `8`), and it exits exactly at the exit call `448`.
-/

/-- One system call of the image preserves the invariant and is classified. -/
theorem big_step_call {M : CodeModel} (hS : M.srules.forms p_big = [p_big])
    (hT : M.srules.template p_big = bigTemplate)
    {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M.scontract p_big) os)
    (hhw : M.hwOkS p_big hw)
    {s s' : S.SState} {k r : Nat} {t : S.Thread} {ps : List S.Pending}
    (hinv : bigInv s) (hk : s.threads k = some t) (hdone : t.done = false)
    (hcode : (M.simage p_big).code t.rip = some S.SInstr.syscall)
    (hst' : s' = S.callState os hw s k t r ps) :
    bigInv s' ∧ bigClass (.call k (t.reg .rax) t.args r ps) := by
  obtain ⟨hio_eq, hspawnCall, hexitCall⟩ := big_scontract_facts (M := M)
  obtain ⟨hinv_threads, hinv0, hinv_flushing, hinv_stopping⟩ := hinv
  have hk0 : k = 0 := by
    by_cases hk0 : k = 0
    · exact hk0
    · rw [hinv_threads k hk0] at hk
      cases hk
  subst hk0
  obtain ⟨hentry, hrip_le, hrip8, hraxtab, hblockedrip, hdoneclause⟩ := hinv0 t hk
  have hrip_lt : t.rip < 449 := by
    by_contra hc
    have hnone : bigTemplate[t.rip]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [bigTemplate_length]; omega)
    have hcode' := hcode
    rw [k3m1_big_image_code hS hT, hnone] at hcode'
    simp only [Option.map_none] at hcode'
    cases hcode'
  have hcode' := hcode
  rw [k3m1_big_image_code hS hT] at hcode'
  obtain ⟨n, hn⟩ := big_syscall_at hcode'
  have hn_eq : t.reg .rax = n := hraxtab hdone (t.rip, n) hn rfl
  have hnum := bigCallTable_num_cases hn
  have hstop : s.stopped os 0 t = none := by
    show (match os.stops (t.reg .rax) t.args with
      | some j => if j = 0 then none else (s.threads j).bind fun u => if u.done then none else some (j, u)
      | none => none) = none
    rw [hn_eq]
    cases hst : os.stops n t.args with
    | none => rfl
    | some kk =>
        exfalso
        have hio2 := (hos.stops n t.args kk).mp hst
        rw [hio_eq] at hio2
        simp only [S.genericContract, decide_eq_true_eq] at hio2
        omega
  have hspawn : os.spawn (t.reg .rax) t.args = none := by
    rw [hn_eq]
    cases hsp : os.spawn n t.args with
    | none => rfl
    | some e =>
        exfalso
        obtain ⟨e1, e2⟩ := e
        have h3 := hos.spawns n t.args e1 e2 hsp
        rw [hspawnCall] at h3
        omega
  rw [hst']
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨rfl, (t.rip, n), hn, hn_eq⟩⟩
  · intro j hj
    simp only [S.callState, hstop, hspawn, hj, Option.map_none, ↓reduceIte]
    exact hinv_threads j hj
  · intro t'' ht''
    simp only [S.callState, hstop, hspawn, ↓reduceIte, Option.some.injEq] at ht''
    subst ht''
    refine ⟨hentry, ?_, ?_, ?_, ?_, ?_⟩
    · show t.rip + 1 ≤ 449
      omega
    · show t.rip + 1 ≠ 8
      intro hc
      have h7 : t.rip = 7 := by omega
      rw [h7, big_code7 hS hT] at hcode
      injection hcode with hcode'; cases hcode'
    · intro _ p hp hrip'
      have hpp : (p.1, p.2) ∈ bigCallTable := by
        rw [Prod.eta]
        exact hp
      have hsucc : p.1 ≠ t.rip + 1 := bigCallTable_succ_not_mem hn hpp
      change t.rip + 1 = p.1 at hrip'
      exact absurd hrip'.symm hsucc
    · intro hb
      change (false : Bool) = true at hb
      cases hb
    · intro hd
      change os.exits (t.reg .rax) = true at hd
      rw [hn_eq] at hd
      have hn4 : n = 4 := by
        have h := (hos.exits n).mp hd
        rw [hexitCall] at h
        exact h
      have h448 : t.rip = 448 := bigCallTable_num4 hn hn4
      refine Or.inl ?_
      show t.rip + 1 = 449
      omega
  · simp only [S.callState]
    exact hinv_flushing
  · show (match s.stopped os 0 t with
      | some (j, _) => (j, 0) :: s.stopping.erase (j, 0) | none => s.stopping) = []
    rw [hstop, hinv_stopping]

/-- One step of a run of the image of `p_big` preserves the invariant and is classified. -/
theorem big_step_class {M : CodeModel} (hS : M.srules.forms p_big = [p_big])
    (hT : M.srules.template p_big = bigTemplate)
    {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M.scontract p_big) os)
    (hhw : M.hwOkS p_big hw)
    {s : S.SState} {e : S.SEv} {s' : S.SState} (hinv : bigInv s)
    (hstep : S.SStep (M.simage p_big).code os hw s e s') :
    bigInv s' ∧ bigClass e := by
  obtain ⟨hcpuF, -⟩ := big_hwOkS_facts hhw
  obtain ⟨hio_eq, hspawnCall, hexitCall⟩ := big_scontract_facts (M := M)
  have hinv_all := hinv
  obtain ⟨hinv_threads, hinv0, hinv_flushing, hinv_stopping⟩ := hinv
  have hk_of_thread : ∀ {k : Nat} {t : S.Thread}, s.threads k = some t → k = 0 :=
    fun {k t} hk => match Nat.decEq k 0 with
      | isTrue h => h
      | isFalse h => absurd hk (fun hh => by rw [hinv_threads k h] at hh; cases hh)
  cases hstep with
  | exec hk hdone hblocked hcode henc hexec _ _ _ _ =>
      exact big_step_exec hS hT hinv_all hk hdone hblocked hcode hexec rfl rfl rfl
  | drain hk hbuf =>
      rename_i k t p rest
      have hk0 : k = 0 := hk_of_thread hk
      subst hk0
      obtain ⟨hentry, hrip_le, hrip8, hraxtab, hblockedrip, hdoneclause⟩ := hinv0 t hk
      refine ⟨⟨?_, ?_, hinv_flushing, hinv_stopping⟩, rfl⟩
      · intro j hj
        change (if j = 0 then some { t with buf := rest } else s.threads j) = none
        rw [if_neg hj]
        exact hinv_threads j hj
      · intro t'' ht''
        change (if (0 : Nat) = 0 then some { t with buf := rest } else s.threads 0) =
          some t'' at ht''
        simp only [↓reduceIte, Option.some.injEq] at ht''
        subst ht''
        refine ⟨hentry, hrip_le, hrip8,
          fun hdF p hp hrip' => hraxtab hdF p hp hrip',
          fun hb => hblockedrip hb, ?_⟩
        intro hd
        rcases hdoneclause hd with h | ⟨-, hbuf0⟩
        · exact Or.inl h
        · rw [hbuf] at hbuf0
          cases hbuf0
  | call hk hdone hcode _ _ _ _ _ _ _ _ =>
      exact big_step_call hS hT hos hhw hinv_all hk hdone hcode rfl
  | flush hk hdone hblocked hcode henc _ =>
      rename_i k t o _
      have hk0 : k = 0 := hk_of_thread hk
      subst hk0
      obtain ⟨hentry, hrip_le, hrip8, hraxtab, hblockedrip, hdoneclause⟩ := hinv0 t hk
      have hrip_lt : t.rip < 449 :=
        (Nat.lt_or_ge t.rip 449).elim id (fun hge => absurd hcode (fun hc => by
          have hnone : bigTemplate[t.rip]? = none :=
            List.getElem?_eq_none_iff.mpr (bigTemplate_length.le.trans hge)
          rw [k3m1_big_image_code hS hT, hnone] at hc
          simp only [Option.map_none] at hc
          cases hc))
      refine ⟨⟨?_, ?_, ?_, hinv_stopping⟩, rfl⟩
      · intro j hj
        change (if j = 0 then some t.next else s.threads j) = none
        rw [if_neg hj]
        exact hinv_threads j hj
      · intro t'' ht''
        change (if (0 : Nat) = 0 then some t.next else s.threads 0) = some t'' at ht''
        simp only [↓reduceIte, Option.some.injEq] at ht''
        subst ht''
        refine ⟨hentry, ?_, ?_, ?_, ?_, ?_⟩
        · exact Nat.succ_le_of_lt hrip_lt
        · show t.rip + 1 ≠ 8
          by_cases h7 : t.rip = 7
          · rw [h7, big_code7 hS hT] at hcode
            injection hcode with hcode'; cases hcode'
          · intro hc
            exact h7 (Nat.succ.inj hc)
        · intro _ p hp hrip'
          have h1 : t.next.rip = t.rip + 1 := rfl
          have hrip'' : t.rip = p.1 - 1 := by omega
          have hfact := big_code_pred hS hT hp
          rw [← hrip''] at hfact
          rw [hfact] at hcode
          injection hcode with hcode'; cases hcode'
        · intro hb
          change t.blocked = true at hb
          rw [hblocked] at hb
          cases hb
        · intro hd
          change t.done = true at hd
          rw [hdone] at hd
          cases hd
      · intro x hx
        change x ∈ s.flushing ++ (List.range 8).map
          (fun w => (0, t.addr o / 64 * 64 + 8 * w)) at hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · exact hinv_flushing x hx
        · obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
          refine ⟨rfl, Nat.mod_eq_zero_of_dvd ⟨8 * (t.addr o / 64) + w, ?_⟩⟩
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (t.addr o / 64) 64]
  | evict =>
      exact ⟨hinv_all, True.intro⟩
  | crash _ =>
      refine ⟨⟨?_, ?_, ?_, rfl⟩, True.intro⟩
      · intro j hj
        show (if j = 0 then some (S.Thread.start (os.restartRegs (s.starts + 1))
          (os.restartFlags (s.starts + 1))) else none) = none
        rw [if_neg hj]
      · intro t'' ht''
        have ht''2 : (if (0 : Nat) = 0 then some (S.Thread.start (os.restartRegs (s.starts + 1))
            (os.restartFlags (s.starts + 1))) else none) = some t'' := ht''
        simp only [↓reduceIte, Option.some.injEq] at ht''2
        subst ht''2
        have hrip0 : (S.Thread.start (os.restartRegs (s.starts + 1))
            (os.restartFlags (s.starts + 1))).rip = 0 := rfl
        refine ⟨rfl, Nat.zero_le 449,
          fun h => absurd (hrip0.symm.trans h) (fun h0 => Nat.noConfusion h0),
          ?_, ?_, ?_⟩
        · intro _ p hp hrip'
          have hpos : 0 < p.1 := bigCallTable_fst_pos (a := p.1) (n := p.2) (by
            rw [Prod.eta]
            exact hp)
          omega
        · intro hb
          change (false : Bool) = true at hb
          cases hb
        · intro hd
          change (false : Bool) = true at hd
          cases hd
      · intro x hx
        change x ∈ ([] : List (Nat × Nat)) at hx
        cases hx
  | fault _ _ =>
      exact ⟨hinv_all, True.intro⟩
  | glitch hcpu1 _ _ _ _ _ =>
      rw [hcpuF] at hcpu1
      cases hcpu1
  | spec hk _ _ _ _ =>
      exact ⟨hinv_all, hk_of_thread hk⟩
  | outside _ =>
      exact ⟨hinv_all, True.intro⟩
  | outsideRead =>
      exact ⟨hinv_all, True.intro⟩
  | sampled _ _ _ _ =>
      exact ⟨hinv_all, True.intro⟩
  | trap hk hdone hblocked _ _ _ =>
      rename_i k t r _ _ _
      have hk0 : k = 0 := hk_of_thread hk
      subst hk0
      obtain ⟨hentry, hrip_le, hrip8, hraxtab, hblockedrip, hdoneclause⟩ := hinv0 t hk
      refine ⟨⟨?_, ?_, ?_, hinv_stopping⟩, rfl⟩
      · intro j hj
        change (s.threads j).map _ = none
        rw [hinv_threads j hj]
        rfl
      · intro t'' ht''
        change (s.threads 0).map _ = some t'' at ht''
        rw [hk] at ht''
        simp only [Option.map_some, Option.some.injEq] at ht''
        subst ht''
        refine ⟨hentry, hrip_le, hrip8, ?_, ?_, ?_⟩
        · intro hdF
          change (true : Bool) = false at hdF
          cases hdF
        · intro hb
          change t.blocked = true at hb
          rw [hblocked] at hb
          cases hb
        · intro _
          refine Or.inr ⟨?_, ?_⟩
          · intro r hr
            show (if r = .rsp then t.reg r else 0) = 0
            rw [if_neg hr]
          · rfl
      · exact hinv_flushing
  | flushDone hmem =>
      rename_i k a
      refine ⟨⟨hinv_threads, hinv0, ?_, hinv_stopping⟩, True.intro⟩
      intro x hx
      change x ∈ s.flushing.erase (k, a) at hx
      exact hinv_flushing x (List.mem_of_mem_erase hx)
  | wait hk hdone hcode hblocks _ _ =>
      rename_i k t _ _
      have hk0 : k = 0 := hk_of_thread hk
      subst hk0
      obtain ⟨hentry, hrip_le, hrip8, hraxtab, hblockedrip, hdoneclause⟩ := hinv0 t hk
      have hn0 : t.reg .rax = 0 := by
        have h1 := hblocks
        rw [hos.blocksAgree, hio_eq] at h1
        exact Nat.eq_of_beq_eq_true h1
      have hcode' := hcode
      rw [k3m1_big_image_code hS hT] at hcode'
      obtain ⟨m, hm⟩ := big_syscall_at hcode'
      have hraxm : t.reg .rax = m := hraxtab hdone (t.rip, m) hm rfl
      have h437 : t.rip = 437 := bigCallTable_num0 hm (hraxm.symm.trans hn0)
      refine ⟨⟨?_, ?_, hinv_flushing, hinv_stopping⟩, rfl⟩
      · intro j hj
        change (if j = 0 then some { t with blocked := true } else s.threads j) = none
        rw [if_neg hj]
        exact hinv_threads j hj
      · intro t'' ht''
        change (if (0 : Nat) = 0 then some { t with blocked := true } else s.threads 0) =
          some t'' at ht''
        simp only [↓reduceIte, Option.some.injEq] at ht''
        subst ht''
        refine ⟨hentry, hrip_le, hrip8,
          fun hdF p hp hrip' => hraxtab hdF p hp hrip', fun _ => h437, ?_⟩
        intro hd
        change t.done = true at hd
        rw [hdone] at hd
        cases hd
  | splitTrap hk hdone hblocked _ _ _ _ _ =>
      rename_i k t o r _ _ _ _ _
      have hk0 : k = 0 := hk_of_thread hk
      subst hk0
      obtain ⟨hentry, hrip_le, hrip8, hraxtab, hblockedrip, hdoneclause⟩ := hinv0 t hk
      refine ⟨⟨?_, ?_, ?_, hinv_stopping⟩, rfl⟩
      · intro j hj
        change (s.threads j).map _ = none
        rw [hinv_threads j hj]
        rfl
      · intro t'' ht''
        change (s.threads 0).map _ = some t'' at ht''
        rw [hk] at ht''
        simp only [Option.map_some, Option.some.injEq] at ht''
        subst ht''
        refine ⟨hentry, hrip_le, hrip8, ?_, ?_, ?_⟩
        · intro hdF
          change (true : Bool) = false at hdF
          cases hdF
        · intro hb
          change t.blocked = true at hb
          rw [hblocked] at hb
          cases hb
        · intro _
          refine Or.inr ⟨?_, ?_⟩
          · intro r hr
            show (if r = .rsp then t.reg r else 0) = 0
            rw [if_neg hr]
          · rfl
      · exact hinv_flushing
  | outsideOffer hk _ _ _ _ =>
      rename_i k t _ _ _
      have hk0 : k = 0 := hk_of_thread hk
      subst hk0
      exact ⟨hinv_all, rfl⟩
  | udTrap hk hdone hblocked _ _ =>
      rename_i k t _ _
      have hk0 : k = 0 := hk_of_thread hk
      subst hk0
      obtain ⟨hentry, hrip_le, hrip8, hraxtab, hblockedrip, hdoneclause⟩ := hinv0 t hk
      refine ⟨⟨?_, ?_, ?_, hinv_stopping⟩, rfl⟩
      · intro j hj
        change (s.threads j).map _ = none
        rw [hinv_threads j hj]
        rfl
      · intro t'' ht''
        change (s.threads 0).map _ = some t'' at ht''
        rw [hk] at ht''
        simp only [Option.map_some, Option.some.injEq] at ht''
        subst ht''
        refine ⟨hentry, hrip_le, hrip8, ?_, ?_, ?_⟩
        · intro hdF
          change (true : Bool) = false at hdF
          cases hdF
        · intro hb
          change t.blocked = true at hb
          rw [hblocked] at hb
          cases hb
        · intro _
          refine Or.inr ⟨?_, ?_⟩
          · intro r hr
            show (if r = .rsp then t.reg r else 0) = 0
            rw [if_neg hr]
          · rfl
      · exact hinv_flushing
  | stopNow _ _ hstopin _ =>
      rw [hinv_stopping] at hstopin
      exact absurd hstopin List.not_mem_nil

/-- The classification of whole runs of the image of `p_big`: every state satisfies the
    invariant and every step is classified. -/
theorem big_run_class_aux {M : CodeModel} (hS : M.srules.forms p_big = [p_big])
    (hT : M.srules.template p_big = bigTemplate)
    {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M.scontract p_big) os)
    (hhw : M.hwOkS p_big hw) :
    ∀ {s0 : S.SState} (hinv0 : bigInv s0) {tr : S.STrace} {s : S.SState},
      S.SRun (M.simage p_big) os hw s0 tr s →
      bigInv s ∧ ∀ (i : Nat) (st : S.SState) (e : S.SEv),
        tr[i]? = some (st, e) → bigInv st ∧ bigClass e := by
  intro s0 hinv0 tr s hrun
  induction hrun with
  | nil s =>
      refine ⟨hinv0, fun i st e hi => ?_⟩
      simp only [List.getElem?_nil] at hi
      cases hi
  | cons hstep htail ih =>
      obtain ⟨hsinv1, hclass⟩ := big_step_class hS hT hos hhw hinv0 hstep
      obtain ⟨hsinv2, hrest⟩ := ih hsinv1
      refine ⟨hsinv2, fun i st ev hi => ?_⟩
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          exact ⟨hinv0, hclass⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hi
          exact hrest i st ev hi

/-- The classification of runs of the image of `p_big` from the start state. -/
theorem big_run_class {M : CodeModel} (hS : M.srules.forms p_big = [p_big])
    (hT : M.srules.template p_big = bigTemplate)
    {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M.scontract p_big) os)
    (hhw : M.hwOkS p_big hw) (tr : S.STrace) (s : S.SState)
    (hrun : S.SRun (M.simage p_big) os hw (S.SState.start os) tr s) :
    bigInv s ∧ ∀ (i : Nat) (st : S.SState) (e : S.SEv),
      tr[i]? = some (st, e) → bigInv st ∧ bigClass e :=
  big_run_class_aux hS hT hos hhw (big_inv_start os) hrun

end Gabbro.Core.Goal.M1
