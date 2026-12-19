module

public import Core.Trusted.Proofs.K3.S.ImageS

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-- One step from a state satisfying `p0Inv` preserves it, and the step is classified. -/
theorem s_step_class {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {s : S.SState} {e : S.SEv} {s' : S.SState} (hinv : p0Inv s)
    (hstep : S.SStep (M0.simage p0).code os hw s e s') : p0Inv s' ∧ sClassP0 e := by
  obtain ⟨hcpuF, hfaultF, -, -, -⟩ := p0_hwOkS_facts hhw
  obtain ⟨hspawn1, hstops1, hexits1, hblocks1, hmaps1⟩ := p0_os_call1 hos
  have hinv_all : p0Inv s := hinv
  obtain ⟨hinv_threads, hinv0, hinv_flushing, hinv_mapped, hinv_stopping⟩ := hinv
  have hk_of_thread : ∀ {k : Nat} {t : S.Thread}, s.threads k = some t → k = 0 := by
    intro k t hk
    by_cases hk0 : k = 0
    · exact hk0
    · rw [hinv_threads k hk0] at hk
      cases hk
  cases hstep with
  | exec hk hdone hblocked hcode henc hexec hbuflim hflcond hsplitcond hstopn =>
      rename_i k t t' i m'
      have hk0 : k = 0 := hk_of_thread hk
      subst hk0
      obtain ⟨hentry, hdone0, hblocked0, hbuf0, hrip7, hrdx, hrdi, hrsi, hrcx, hr8, hrax⟩ :=
        hinv0 t hk
      obtain (⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ |
        ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩) := p0_simage_code_cases t.rip i hcode
      · cases hexec
        have hreg : ∀ q, ((t.set .rdx 0).next).reg q = (if q = .rdx then S.word 0 else t.reg q) :=
          fun q => rfl
        have hrip' : ((t.set .rdx 0).next).rip = t.rip + 1 := rfl
        refine ⟨⟨?_, ?_, hinv_flushing, hinv_mapped, hinv_stopping⟩, ?_⟩
        · intro j hj
          change (if j = 0 then some ((t.set .rdx 0).next) else s.threads j) = none
          rw [if_neg hj]
          exact hinv_threads j hj
        · intro t'' ht''
          change (if (0 : Nat) = 0 then some ((t.set .rdx 0).next) else s.threads 0) = some t'' at ht''
          simp only [↓reduceIte, Option.some.injEq] at ht''
          subst ht''
          refine ⟨hentry, hdone0, hblocked0, hbuf0, by rw [hrip']; omega, fun _ => ?_,
            fun h => by rw [hrip'] at h; exact absurd h (by omega),
            fun h => by rw [hrip'] at h; exact absurd h (by omega),
            fun h _ => by rw [hrip'] at h; exact absurd h (by omega),
            fun h => by rw [hrip'] at h; exact absurd h (by omega),
            fun h => by rw [hrip'] at h; omega⟩
          rw [hreg, if_pos rfl]
          exact word_zero
        · exact ⟨rfl, Or.inl ⟨.rdx, 0, hcode⟩⟩
      · cases hexec
        have hreg : ∀ q, ((t.set .rdi 0).next).reg q = (if q = .rdi then S.word 0 else t.reg q) :=
          fun q => rfl
        have hrip' : ((t.set .rdi 0).next).rip = t.rip + 1 := rfl
        refine ⟨⟨?_, ?_, hinv_flushing, hinv_mapped, hinv_stopping⟩, ?_⟩
        · intro j hj
          change (if j = 0 then some ((t.set .rdi 0).next) else s.threads j) = none
          rw [if_neg hj]
          exact hinv_threads j hj
        · intro t'' ht''
          change (if (0 : Nat) = 0 then some ((t.set .rdi 0).next) else s.threads 0) = some t'' at ht''
          simp only [↓reduceIte, Option.some.injEq] at ht''
          subst ht''
          refine ⟨hentry, hdone0, hblocked0, hbuf0, by rw [hrip']; omega, fun _ => ?_,
            fun _ => ?_, fun h => by rw [hrip'] at h; exact absurd h (by omega),
            fun h _ => by rw [hrip'] at h; exact absurd h (by omega),
            fun h => by rw [hrip'] at h; exact absurd h (by omega),
            fun h => by rw [hrip'] at h; omega⟩
          · rw [hreg, if_neg (by decide : ¬ (GReg.rdx = GReg.rdi))]
            exact hrdx (by omega)
          · rw [hreg, if_pos rfl]
            exact word_zero
        · exact ⟨rfl, Or.inl ⟨.rdi, 0, hcode⟩⟩
      · cases hexec
        have hreg : ∀ q, ((t.set .rsi 0).next).reg q = (if q = .rsi then S.word 0 else t.reg q) :=
          fun q => rfl
        have hrip' : ((t.set .rsi 0).next).rip = t.rip + 1 := rfl
        refine ⟨⟨?_, ?_, hinv_flushing, hinv_mapped, hinv_stopping⟩, ?_⟩
        · intro j hj
          change (if j = 0 then some ((t.set .rsi 0).next) else s.threads j) = none
          rw [if_neg hj]
          exact hinv_threads j hj
        · intro t'' ht''
          change (if (0 : Nat) = 0 then some ((t.set .rsi 0).next) else s.threads 0) = some t'' at ht''
          simp only [↓reduceIte, Option.some.injEq] at ht''
          subst ht''
          refine ⟨hentry, hdone0, hblocked0, hbuf0, by rw [hrip']; omega, fun _ => ?_,
            fun _ => ?_, fun _ => ?_,
            fun h _ => by rw [hrip'] at h; exact absurd h (by omega),
            fun h => by rw [hrip'] at h; exact absurd h (by omega),
            fun h => by rw [hrip'] at h; omega⟩
          · rw [hreg, if_neg (by decide : ¬ (GReg.rdx = GReg.rsi))]
            exact hrdx (by omega)
          · rw [hreg, if_neg (by decide : ¬ (GReg.rdi = GReg.rsi))]
            exact hrdi (by omega)
          · rw [hreg, if_pos rfl]
            exact word_zero
        · exact ⟨rfl, Or.inl ⟨.rsi, 0, hcode⟩⟩
      · cases hexec
        have hreg : ∀ q, ((t.set .rcx 0).next).reg q = (if q = .rcx then S.word 0 else t.reg q) :=
          fun q => rfl
        have hrip' : ((t.set .rcx 0).next).rip = t.rip + 1 := rfl
        refine ⟨⟨?_, ?_, hinv_flushing, hinv_mapped, hinv_stopping⟩, ?_⟩
        · intro j hj
          change (if j = 0 then some ((t.set .rcx 0).next) else s.threads j) = none
          rw [if_neg hj]
          exact hinv_threads j hj
        · intro t'' ht''
          change (if (0 : Nat) = 0 then some ((t.set .rcx 0).next) else s.threads 0) = some t'' at ht''
          simp only [↓reduceIte, Option.some.injEq] at ht''
          subst ht''
          refine ⟨hentry, hdone0, hblocked0, hbuf0, by rw [hrip']; omega, fun _ => ?_,
            fun _ => ?_, fun _ => ?_, fun _ _ => ?_,
            fun h => by rw [hrip'] at h; exact absurd h (by omega),
            fun h => by rw [hrip'] at h; omega⟩
          · rw [hreg, if_neg (by decide : ¬ (GReg.rdx = GReg.rcx))]
            exact hrdx (by omega)
          · rw [hreg, if_neg (by decide : ¬ (GReg.rdi = GReg.rcx))]
            exact hrdi (by omega)
          · rw [hreg, if_neg (by decide : ¬ (GReg.rsi = GReg.rcx))]
            exact hrsi (by omega)
          · rw [hreg, if_pos rfl]
            exact word_zero
        · exact ⟨rfl, Or.inl ⟨.rcx, 0, hcode⟩⟩
      · cases hexec
        have hreg : ∀ q, ((t.set .r8 0).next).reg q = (if q = .r8 then S.word 0 else t.reg q) :=
          fun q => rfl
        have hrip' : ((t.set .r8 0).next).rip = t.rip + 1 := rfl
        refine ⟨⟨?_, ?_, hinv_flushing, hinv_mapped, hinv_stopping⟩, ?_⟩
        · intro j hj
          change (if j = 0 then some ((t.set .r8 0).next) else s.threads j) = none
          rw [if_neg hj]
          exact hinv_threads j hj
        · intro t'' ht''
          change (if (0 : Nat) = 0 then some ((t.set .r8 0).next) else s.threads 0) = some t'' at ht''
          simp only [↓reduceIte, Option.some.injEq] at ht''
          subst ht''
          refine ⟨hentry, hdone0, hblocked0, hbuf0, by rw [hrip']; omega, fun _ => ?_,
            fun _ => ?_, fun _ => ?_, fun _ _ => ?_, fun _ => ?_,
            fun h => by rw [hrip'] at h; omega⟩
          · rw [hreg, if_neg (by decide : ¬ (GReg.rdx = GReg.r8))]
            exact hrdx (by omega)
          · rw [hreg, if_neg (by decide : ¬ (GReg.rdi = GReg.r8))]
            exact hrdi (by omega)
          · rw [hreg, if_neg (by decide : ¬ (GReg.rsi = GReg.r8))]
            exact hrsi (by omega)
          · rw [hreg, if_neg (by decide : ¬ (GReg.rcx = GReg.r8))]
            exact hrcx (by omega) (by omega)
          · rw [hreg, if_pos rfl]
            exact word_zero
        · exact ⟨rfl, Or.inl ⟨.r8, 0, hcode⟩⟩
      · cases hexec
        have hreg : ∀ q, ((t.set .rax 1).next).reg q = (if q = .rax then S.word 1 else t.reg q) :=
          fun q => rfl
        have hrip' : ((t.set .rax 1).next).rip = t.rip + 1 := rfl
        refine ⟨⟨?_, ?_, hinv_flushing, hinv_mapped, hinv_stopping⟩, ?_⟩
        · intro j hj
          change (if j = 0 then some ((t.set .rax 1).next) else s.threads j) = none
          rw [if_neg hj]
          exact hinv_threads j hj
        · intro t'' ht''
          change (if (0 : Nat) = 0 then some ((t.set .rax 1).next) else s.threads 0) = some t'' at ht''
          simp only [↓reduceIte, Option.some.injEq] at ht''
          subst ht''
          refine ⟨hentry, hdone0, hblocked0, hbuf0, by rw [hrip']; omega, fun _ => ?_,
            fun _ => ?_, fun _ => ?_, fun _ _ => ?_, fun _ => ?_, fun _ => ?_⟩
          · rw [hreg, if_neg (by decide : ¬ (GReg.rdx = GReg.rax))]
            exact hrdx (by omega)
          · rw [hreg, if_neg (by decide : ¬ (GReg.rdi = GReg.rax))]
            exact hrdi (by omega)
          · rw [hreg, if_neg (by decide : ¬ (GReg.rsi = GReg.rax))]
            exact hrsi (by omega)
          · rw [hreg, if_neg (by decide : ¬ (GReg.rcx = GReg.rax))]
            exact hrcx (by omega) (by omega)
          · rw [hreg, if_neg (by decide : ¬ (GReg.r8 = GReg.rax))]
            exact hr8 (by omega)
          · rw [hreg, if_pos rfl]
            exact word_one
        · exact ⟨rfl, Or.inl ⟨.rax, 1, hcode⟩⟩
      · cases hexec
      · cases hexec
        have hreg : ∀ q, ({ t with rip := 0 } : S.Thread).reg q = t.reg q := fun q => rfl
        have hrip' : ({ t with rip := 0 } : S.Thread).rip = 0 := rfl
        refine ⟨⟨?_, ?_, hinv_flushing, hinv_mapped, hinv_stopping⟩, ?_⟩
        · intro j hj
          change (if j = 0 then some ({ t with rip := 0 } : S.Thread) else s.threads j) = none
          rw [if_neg hj]
          exact hinv_threads j hj
        · intro t'' ht''
          change (if (0 : Nat) = 0 then some ({ t with rip := 0 } : S.Thread) else s.threads 0) =
            some t'' at ht''
          simp only [↓reduceIte, Option.some.injEq] at ht''
          subst ht''
          have hvac : ∀ m : Nat, 1 ≤ m → ¬ (m ≤ ({ t with rip := 0 } : S.Thread).rip) := by
            intro m hm1 hle
            rw [hrip'] at hle
            omega
          exact ⟨hentry, hdone0, hblocked0, hbuf0, Nat.zero_le 7,
            fun h => absurd h (hvac 1 (by omega)), fun h => absurd h (hvac 2 (by omega)),
            fun h => absurd h (hvac 3 (by omega)), fun h _ => absurd h (hvac 4 (by omega)),
            fun h => absurd h (hvac 5 (by omega)),
            fun h => by rw [hrip'] at h; omega⟩
        · exact ⟨rfl, Or.inr ⟨hrip, hcode⟩⟩
  | drain hk hbuf =>
      rename_i k t p rest
      have hk0 : k = 0 := hk_of_thread hk
      subst hk0
      obtain ⟨-, -, -, hbuf0, -, -, -, -, -, -, -⟩ := hinv0 t hk
      rw [hbuf0] at hbuf
      cases hbuf
  | call hk hdone hcode hstops hspawncond hbuflim hblockscond hrword hbytes hans hstopn =>
      rename_i k r t ps
      have hk0 : k = 0 := hk_of_thread hk
      subst hk0
      obtain ⟨hentry, hdone0, hblocked0, hbuf0, hrip7, hrdx, hrdi, hrsi, hrcx, hr8, hrax⟩ :=
        hinv0 t hk
      have hrip6 : t.rip = 6 := by
        rcases p0_simage_code_cases t.rip .syscall hcode with
          (⟨h, hcontra⟩ | ⟨h, hcontra⟩ | ⟨h, hcontra⟩ | ⟨h, hcontra⟩ | ⟨h, hcontra⟩ |
          ⟨h, hcontra⟩ | ⟨h, -⟩ | ⟨h, hcontra⟩) <;> first | exact h | cases hcontra
      have hrax1 : t.reg .rax = 1 := hrax hrip6
      rw [hrax1] at hans
      have hps : ps = [] := p0_os_call1_ps_nil hos s.hist t.args (t.view s.mem) s.mapped r ps hans
      have hst1 : os.stops 1 t.args = none := by
        cases hst : os.stops 1 t.args with
        | none => rfl
        | some kk => exact absurd hst (hstops1 t.args kk)
      have hstop : s.stopped os 0 t = none := by
        show (match os.stops (t.reg .rax) t.args with
          | some j => if j = 0 then none else if decide (j ∈ List.map Prod.fst s.stopping) then none else (s.threads j).bind fun u => if u.done then none else some (j, u)
          | none => none) = none
        rw [hrax1, hst1]
      have hrng : os.maps (t.reg .rax) t.args r = none := by
        rw [hrax1]
        exact hmaps1 t.args r
      have hspawn : os.spawn (t.reg .rax) t.args = none := by
        rw [hrax1]
        exact hspawn1 t.args
      have hexits : os.exits (t.reg .rax) = false := by
        rw [hrax1]
        exact hexits1
      have hkeep : ∀ q, os.callRegs (t.reg .rax) t.args t.reg t.flags q =
          t.reg q := by
        intro q
        have h1 : (M0.scontract p0).io.keeps q = true := by
          rw [p0_scontract.1]
          rfl
        exact hos.keepsRegs (t.reg .rax) t.args t.reg t.flags q h1
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro j hj
        simp only [S.callState, hstop, hrng, hspawn, hj, Option.map_none, ↓reduceIte]
        exact hinv_threads j hj
      · intro t'' ht''
        simp only [S.callState, hstop, hrng, hspawn, ↓reduceIte, Option.some.injEq] at ht''
        subst ht''
        refine ⟨hentry, ?_, rfl, ?_, ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_,
          fun _ hle => ?_, fun _ => ?_, fun h => ?_⟩
        · show os.exits (t.reg .rax) = false
          exact hexits
        · show t.buf ++ ps = []
          simp only [hbuf0, hps, List.nil_append]
        · show t.rip + 1 ≤ 7
          omega
        · show S.word (os.callRegs (t.reg .rax) t.args t.reg t.flags .rdx) = 0
          rw [hkeep, hrdx (by omega), word_zero]
        · show S.word (os.callRegs (t.reg .rax) t.args t.reg t.flags .rdi) = 0
          rw [hkeep, hrdi (by omega), word_zero]
        · show S.word (os.callRegs (t.reg .rax) t.args t.reg t.flags .rsi) = 0
          rw [hkeep, hrsi (by omega), word_zero]
        · have hle7 : t.rip + 1 ≤ 6 := hle
          omega
        · show S.word (os.callRegs (t.reg .rax) t.args t.reg t.flags .r8) = 0
          rw [hkeep, hr8 (by omega), word_zero]
        · have h6 : t.rip + 1 = 6 := h
          omega
      · simp only [S.callState]
        exact hinv_flushing
      · simp only [S.callState, hrng]
        exact hinv_mapped
      · simp only [S.callState, hstop]
        exact hinv_stopping
      · refine ⟨rfl, hrax1, hps, ?_, ?_, ?_, ?_⟩
        · show t.reg .rdi = 0
          exact hrdi (by omega)
        · show t.reg .rsi = 0
          exact hrsi (by omega)
        · show t.reg .rdx = 0
          exact hrdx (by omega)
        · show t.reg .r8 = 0
          exact hr8 (by omega)
  | flush hk hdone hblocked hcode henc hstopn =>
      rename_i k t o
      rcases p0_simage_code_cases t.rip (.clflush o) hcode with
        (⟨h, hcontra⟩ | ⟨h, hcontra⟩ | ⟨h, hcontra⟩ | ⟨h, hcontra⟩ | ⟨h, hcontra⟩ |
        ⟨h, hcontra⟩ | ⟨h, hcontra⟩ | ⟨h, hcontra⟩) <;> cases hcontra
  | evict =>
      exact ⟨hinv_all, True.intro⟩
  | crash _ =>
      refine ⟨⟨?_, ?_, rfl, rfl, rfl⟩, True.intro⟩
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
        have hvac : ∀ m : Nat, 1 ≤ m → ¬ (m ≤ (S.Thread.start (os.restartRegs (s.starts + 1))
            (os.restartFlags (s.starts + 1))).rip) := by
          intro m hm1 hle
          rw [hrip0] at hle
          omega
        have hvac6 : ¬ ((S.Thread.start (os.restartRegs (s.starts + 1))
            (os.restartFlags (s.starts + 1))).rip = 6) := by
          rw [hrip0]
          omega
        exact ⟨rfl, rfl, rfl, rfl, Nat.zero_le 7, fun h => absurd h (hvac 1 (by omega)),
          fun h => absurd h (hvac 2 (by omega)), fun h => absurd h (hvac 3 (by omega)),
          fun h _ => absurd h (hvac 4 (by omega)), fun h => absurd h (hvac 5 (by omega)),
          fun h => absurd h hvac6⟩
  | fault hfaults _ =>
      rw [hfaultF] at hfaults
      change (false = true) at hfaults
      cases hfaults
  | glitch hgl _ _ _ _ _ =>
      rw [hcpuF] at hgl
      change (false = true) at hgl
      cases hgl
  | spec hk hdone hblocked htrans hstopn =>
      rename_i k t sc obs
      exact ⟨hinv_all, hk_of_thread hk⟩
  | outside _ =>
      exact ⟨hinv_all, True.intro⟩
  | outsideRead =>
      exact ⟨hinv_all, True.intro⟩
  | sampled _ _ _ _ =>
      exact ⟨hinv_all, True.intro⟩
  | trap hk hdone hblocked hcode hnotdiv hstopn =>
      rename_i k t r
      rcases p0_simage_code_cases t.rip (.div r) hcode with
        (⟨h, hcontra⟩ | ⟨h, hcontra⟩ | ⟨h, hcontra⟩ | ⟨h, hcontra⟩ | ⟨h, hcontra⟩ |
        ⟨h, hcontra⟩ | ⟨h, hcontra⟩ | ⟨h, hcontra⟩) <;> cases hcontra
  | flushDone hmem =>
      rename_i k a
      rw [hinv_flushing] at hmem
      exact (List.not_mem_nil hmem).elim
  | wait hk hdone hcode hblocks hblocked hstopn =>
      rename_i k t
      have hk0 : k = 0 := hk_of_thread hk
      subst hk0
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hrax⟩ := hinv0 t hk
      have hrip6 : t.rip = 6 := by
        rcases p0_simage_code_cases t.rip .syscall hcode with
          (⟨h, hcontra⟩ | ⟨h, hcontra⟩ | ⟨h, hcontra⟩ | ⟨h, hcontra⟩ | ⟨h, hcontra⟩ |
          ⟨h, hcontra⟩ | ⟨h, -⟩ | ⟨h, hcontra⟩) <;> first | exact h | cases hcontra
      rw [hrax hrip6, hblocks1 t.args] at hblocks
      change (false = true) at hblocks
      cases hblocks
  | splitTrap hk hdone hblocked hencOd hsplitDet hcode hcross hstopn =>
      rename_i k t o r
      rcases hcode with hcode | hcode <;>
        rcases p0_simage_code_cases t.rip _ hcode with
          (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
          ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩) <;> cases hcontra
  | @outsideOffer k t hk hdone hcode hblocks _ =>
      have hk0 : k = 0 := hk_of_thread hk
      subst hk0
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hrax⟩ := hinv0 t hk
      have hrip6 : t.rip = 6 := by
        rcases p0_simage_code_cases t.rip .syscall hcode with
          (⟨h, hcontra⟩ | ⟨h, hcontra⟩ | ⟨h, hcontra⟩ | ⟨h, hcontra⟩ | ⟨h, hcontra⟩ |
          ⟨h, hcontra⟩ | ⟨h, -⟩ | ⟨h, hcontra⟩) <;> first | exact h | cases hcontra
      rw [hrax hrip6, hblocks1 t.args] at hblocks
      change (false = true) at hblocks
      cases hblocks
  | udTrap hk hdone hblocked hfetch hstopn =>
      rename_i k t
      have hk0 : k = 0 := hk_of_thread hk
      subst hk0
      obtain ⟨-, -, -, -, hrip7, -, -, -, -, -, -⟩ := hinv0 t hk
      obtain ⟨i, hi⟩ := p0_simage_code_some hrip7
      rcases hfetch with hfetch | ⟨j, hj, hencfalse⟩
      · rw [hi] at hfetch
        cases hfetch
      · have henc := p0_simage_encodable t.rip j hj
        rw [henc] at hencfalse
        cases hencfalse
  | stopNow _ _ hstopin _ =>
      rw [hinv_stopping] at hstopin
      cases hstopin

/-- Every state of a run of the image of `p0` from its start satisfies `p0Inv`, the end state does,
    and every step of the run is classified. -/
theorem s_run_class {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) : ∀ {s0 : S.SState} {tr : S.STrace} {s1 : S.SState},
    S.SRun (M0.simage p0) os hw s0 tr s1 → p0Inv s0 →
    p0Inv s1 ∧ ∀ p ∈ tr, p0Inv p.1 ∧ sClassP0 p.2 := by
  intro s0 tr s1 hrun
  induction hrun with
  | nil s =>
      intro hinv
      exact ⟨hinv, fun p hp => by cases hp⟩
  | cons hstep _ ih =>
      intro hinv
      obtain ⟨hinv1, hclass⟩ := s_step_class hos hhw hinv hstep
      obtain ⟨hinv2, hall⟩ := ih hinv1
      refine ⟨hinv2, fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨hinv, hclass⟩
      · exact hall p hp

/-- Every step of a run of the image of `p0` from its start, at its index, is classified, and the
    state before it satisfies `p0Inv`. -/
theorem s_trace_class {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) :
    p0Inv s ∧ ∀ (i : Nat) (st : S.SState) (e : S.SEv), tr[i]? = some (st, e) →
      p0Inv st ∧ sClassP0 e := by
  obtain ⟨hinv1, hall⟩ := s_run_class hos hhw hrun (p0_inv_start os)
  refine ⟨hinv1, fun i st e hi => ?_⟩
  have hmem : (st, e) ∈ tr := List.mem_iff_getElem?.2 ⟨i, hi⟩
  exact hall (st, e) hmem

/-- No run of the image of `p0` along which the outside keeps its windows contains a write or a read
    of the outside: the image declares no outside party and no device. -/
theorem s_no_outside {os : S.Os} {hw : S.SHw} {tr : S.STrace}
    (hkeep : S.OutsideKeeps tr (M0.simage p0) hw hw.confined) :
    (∀ (i : Nat) (st : S.SState) (party a v : Nat), tr[i]? ≠ some (st, S.SEv.outside party a v)) ∧
    ∀ (i : Nat) (st : S.SState) (party a : Nat), tr[i]? ≠ some (st, S.SEv.outsideRead party a) := by
  obtain ⟨-, ho, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdevice⟩ :=
    p0_sdeclOf
  obtain ⟨hkeep1, hkeep2⟩ := hkeep
  constructor
  · intro i st party a v hi
    obtain ⟨h1, -⟩ := hkeep1 i st party a v hi
    rw [p0_simage_decl, ho party, hdevice party] at h1
    rcases h1 with h1 | h1 <;> cases h1
  · intro i st party a hi
    obtain ⟨h1, -⟩ := hkeep2 i st party a hi
    rw [p0_simage_decl, ho party, hdevice party] at h1
    rcases h1 with h1 | h1 <;> cases h1

end Gabbro.Core.Goal
