module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.DeclFacts
public import Core.Trusted.Proofs.Platform.S.Contract
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.StepClassB

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The classification of one step from a state with only thread `0` at a template
    instruction: a thread step of thread `0` (execute, call or wait), a crash, or no change to
    any thread. -/
theorem step_class {img : S.SImage} {tcode : List (S.SInstr × Option S.SOp)}
    (hcode : ∀ a, img.code a = (tcode[a]?).map Prod.fst)
    (hkind : ∀ i ∈ tcode.map Prod.fst, RegInstr i)
    {os : S.Os} {hw : S.SHw} (hos : S.OsOk S.genericContract os) (hio : img.io = S.genericContract.io)
    (hcpu : hw.cpuFaults = false)
    {s s' : S.SState} {e : S.SEv} {t : S.Thread}
    (honly : ∀ j, j ≠ 0 → s.threads j = none) (ht0 : s.threads 0 = some t)
    (hstop0 : s.stopping = []) (hbuf : t.buf = []) (hcoderip : ∃ i, img.code t.rip = some i)
    (hsys : img.code t.rip = some .syscall → t.reg .rax = 0 ∨ t.reg .rax = 1 ∨ t.reg .rax = 4)
    (hstep : S.SStep img.code os hw s e s') :
    ∃ t', s'.threads 0 = some t' ∧ (∀ j, j ≠ 0 → s'.threads j = none) ∧ t'.buf = [] ∧
      (t'.entry = t.entry ∨ e = .crash) ∧
      ((∃ i t'', e = .exec 0 t.rip ∧ img.code t.rip = some i ∧
          S.Exec hw s.starts s.mem t i t'' s.mem ∧ t' = t'' ∧ t.done = false ∧
          t.blocked = false) ∨
        (∃ r, e = .call 0 (t.reg .rax) t.args r [] ∧ img.code t.rip = some .syscall ∧
          t'.rip = t.rip + 1 ∧
          t'.done = decide (t.reg .rax = 4) ∧ t'.blocked = false ∧ t'.reg .rax = S.word r ∧
          (∀ q, q ≠ .rax → q ≠ .rcx → q ≠ .r11 → t'.reg q = S.word (t.reg q)) ∧
          t'.flags = t.flags ∧ r < 2 ^ 64) ∨
        (e = .wait 0 ∧ img.code t.rip = some .syscall ∧ t.reg .rax = 0 ∧
          t'.blocked = true ∧ t'.rip = t.rip ∧ t'.reg = t.reg ∧
          t'.flags = t.flags ∧ t'.done = t.done) ∨
        (e = .crash ∧ t' = S.Thread.start (os.restartRegs (s.starts + 1))
          (os.restartFlags (s.starts + 1))) ∨
        (t' = t ∧ s'.threads = s.threads)) ∧ s'.stopping = [] := by
  have hreg : ∀ {a i}, img.code a = some i → RegInstr i := by
    intro a i hi
    rw [hcode] at hi
    cases h : tcode[a]? with
    | none =>
        simp only [h, Option.map_none] at hi
        cases hi
    | some x =>
        simp only [h, Option.map_some, Option.some.injEq] at hi
        apply hkind
        rw [← hi]
        exact List.mem_map.mpr ⟨x, List.mem_iff_getElem?.2 ⟨a, h⟩, rfl⟩
  have hk_of_thread : ∀ {k : Nat} {tt : S.Thread}, s.threads k = some tt → k = 0 ∧ tt = t := by
    intro k tt hk
    by_cases hk0 : k = 0
    · subst hk0
      rw [ht0] at hk
      cases hk
      exact ⟨rfl, rfl⟩
    · rw [honly k hk0] at hk
      cases hk
  have hblocks0 : ∀ n args, os.blocks n args = true → n = 0 := by
    intro n args hb
    have hba := hos.blocksAgree n args
    rw [hb] at hba
    exact beq_iff_eq.mp hba.symm
  obtain ⟨icode, hicode⟩ := hcoderip
  cases hstep with
  | exec hk hdonex hblockedx hcodei _ hexec _ _ _ _ =>
      obtain ⟨hk0, htt⟩ := hk_of_thread hk
      subst hk0
      subst htt
      have hregi := hreg hcodei
      obtain ⟨hentry', hbuf', -, -, hm'⟩ := exec_props hregi hexec
      subst hm'
      refine ⟨_, rfl, fun j hj => ?_, ?_, Or.inl hentry', Or.inl ⟨_, _, rfl, hcodei, hexec, rfl,
        hdonex, hblockedx⟩, hstop0⟩
      · simp only [hj, honly j hj, ↓reduceIte]
      · rw [hbuf', hbuf]
  | drain hk hbufk =>
      obtain ⟨-, htt⟩ := hk_of_thread hk
      subst htt
      rw [hbuf] at hbufk
      cases hbufk
  | call hk hdone hcodei hstops hspawn hbuflim hblocks hrbound hbytes hans hstopn =>
      rename_i _ _ tth _
      obtain ⟨hk0, htt⟩ := hk_of_thread hk
      subst hk0
      subst htt
      have hps := os_ps_nil hos _ _ _ _ _ _ _ hans
      subst hps
      obtain ⟨t', ht'0, hentry, hrip, hdone', hblocked, hbuf', hflags, hrax, hregq, honly'⟩ :=
        call_props hos hio honly ht0 (hsys hcodei)
          (S.SStep.call hk hdone hcodei hstops hspawn hbuflim hblocks hrbound hbytes hans
            hstopn)
      have hstoppednone : s.stopped os 0 tth = none := by
        show (match os.stops (tth.reg .rax) tth.args with
          | some j => if j = 0 then none else if decide (j ∈ List.map Prod.fst s.stopping) then none else (s.threads j).bind fun u => if u.done then none else some (j, u)
          | none => none) = none
        cases hst : os.stops (tth.reg .rax) tth.args with
        | none => rfl
        | some j =>
            obtain ⟨h1, -⟩ := (hos.stops (tth.reg .rax) tth.args j).mp (by rw [hst])
            change decide (tth.reg .rax = 8) = true at h1
            simp only [decide_eq_true_eq] at h1
            have hn := hsys hcodei
            rcases hn with h | h | h <;> rw [h] at h1 <;> cases h1
      refine ⟨t', ht'0, honly', ?_, Or.inl hentry, Or.inr (Or.inl ⟨_, rfl, hcodei, hrip, hdone',
        hblocked, hrax, hregq, hflags, hrbound⟩), ?_⟩
      · rw [hbuf', hbuf]
        rfl
      · show (match s.stopped os 0 tth with
          | some (j, _) => (j, 0) :: s.stopping | none => s.stopping) = []
        rw [hstoppednone, hstop0]
  | flush hk _ _ hcodef _ _ =>
      obtain ⟨hk0, htt⟩ := hk_of_thread hk
      subst hk0
      subst htt
      rw [hicode] at hcodef
      simp only [Option.some.injEq] at hcodef
      exact absurd hcodef ((regInstr_not_mem (hreg hicode)).1 _)
  | evict =>
      exact ⟨t, ht0, honly, hbuf, Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), hstop0⟩
  | crash _ =>
      refine ⟨S.Thread.start (os.restartRegs (s.starts + 1)) (os.restartFlags (s.starts + 1)),
        rfl, fun j hj => ?_, rfl, Or.inr rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), rfl⟩
      show (if j = 0 then some (S.Thread.start (os.restartRegs (s.starts + 1))
        (os.restartFlags (s.starts + 1))) else none) = none
      rw [if_neg hj]
  | fault _ _ =>
      exact ⟨t, ht0, honly, hbuf, Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), hstop0⟩
  | glitch hgl _ _ _ _ _ =>
      rw [hcpu] at hgl
      cases hgl
  | spec _ _ _ _ _ =>
      exact ⟨t, ht0, honly, hbuf, Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), hstop0⟩
  | outside _ =>
      exact ⟨t, ht0, honly, hbuf, Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), hstop0⟩
  | outsideRead =>
      exact ⟨t, ht0, honly, hbuf, Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), hstop0⟩
  | sampled _ _ _ _ =>
      exact ⟨t, ht0, honly, hbuf, Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), hstop0⟩
  | trap hk _ _ hcodef _ _ =>
      obtain ⟨hk0, htt⟩ := hk_of_thread hk
      subst hk0
      subst htt
      rw [hicode] at hcodef
      simp only [Option.some.injEq] at hcodef
      exact absurd hcodef ((regInstr_not_mem (hreg hicode)).2.1 _)
  | flushDone _ =>
      exact ⟨t, ht0, honly, hbuf, Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), hstop0⟩
  | wait hk _ hcodei hblocks _ _ =>
      obtain ⟨hk0, htt⟩ := hk_of_thread hk
      subst hk0
      subst htt
      refine ⟨_, rfl, fun j hj => ?_, ?_, Or.inl rfl,
        Or.inr (Or.inr (Or.inl ⟨rfl, hcodei, hblocks0 _ _ hblocks, rfl, rfl, rfl, rfl, rfl⟩)),
        hstop0⟩
      · simp only [hj, honly j hj, ↓reduceIte]
      · exact hbuf
  | splitTrap hk _ _ _ _ hcodef _ _ =>
      obtain ⟨hk0, htt⟩ := hk_of_thread hk
      subst hk0
      subst htt
      rw [hicode] at hcodef
      simp only [Option.some.injEq] at hcodef
      rcases hcodef with h | h
      · exact absurd h ((regInstr_not_mem (hreg hicode)).2.2.1 _ _)
      · exact absurd h ((regInstr_not_mem (hreg hicode)).2.2.2 _ _)
  | outsideOffer hk _ _ _ _ =>
      exact ⟨t, ht0, honly, hbuf, Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), hstop0⟩
  | udTrap hk _ _ hbad _ =>
      obtain ⟨hk0, htt⟩ := hk_of_thread hk
      subst hk0
      subst htt
      rcases hbad with hnone | ⟨i, hi, henc⟩
      · rw [hicode] at hnone
        cases hnone
      · rw [hicode] at hi
        simp only [Option.some.injEq] at hi
        subst hi
        rw [regInstr_encodable (hreg hicode)] at henc
        cases henc
  | stopNow _ _ hstopin _ =>
      rw [hstop0] at hstopin
      exact absurd hstopin List.not_mem_nil

end Gabbro.Core.Goal.M1
