module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Tag
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.DeclWF

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `sImageList` refuters for the `Secure` indices (NV:235, indices `0` and `1`):
  the gadget takes an input answer into `rax`, copies it to the output payload
  register and outputs it; with the answer labelled `1` the observer at level
  `0` sees the payload, so no run with the answer zeroed can stand for the run
  that received `1`.
-/

/-- The phase of the single thread of the input-to-output gadget, with the input
    answer seen on the way (`seen`). -/
def InOutPhase (t : S.Thread) (seen : Option Nat) : Prop :=
  (t.rip = 0 ∧ t.reg .rax = 0 ∧ t.reg .rdx = 0 ∧ t.reg .rdi = 0 ∧
    t.blocked = false ∧ t.buf = [] ∧ seen = none) ∨
  (t.rip = 1 ∧ t.reg .rax = 0 ∧ t.reg .rdx = 0 ∧ t.reg .rdi = 0 ∧
    t.blocked = false ∧ t.buf = [] ∧ seen = none) ∨
  (t.rip = 1 ∧ t.reg .rax = 0 ∧ t.reg .rdx = 0 ∧ t.reg .rdi = 0 ∧
    t.blocked = true ∧ t.buf = [] ∧ seen = none) ∨
  (∃ r', r' < 2 ^ 64 ∧ t.rip = 2 ∧ t.reg .rax = S.word r' ∧ t.reg .rdx = 0 ∧ t.reg .rdi = 0 ∧
    t.blocked = false ∧ t.buf = [] ∧ seen = some r') ∨
  (∃ r', r' < 2 ^ 64 ∧ t.rip = 3 ∧ t.reg .rax = S.word r' ∧ t.reg .rdx = S.word r' ∧ t.reg .rdi = 0 ∧
    t.blocked = false ∧ t.buf = [] ∧ seen = some r') ∨
  (∃ r', r' < 2 ^ 64 ∧ t.rip = 4 ∧ t.reg .rax = 1 ∧ t.reg .rdx = S.word r' ∧ t.reg .rdi = 0 ∧
    t.blocked = false ∧ t.buf = [] ∧ seen = some r') ∨
  (∃ r', r' < 2 ^ 64 ∧ t.rip = 5 ∧ seen = some r')

/-- The single-thread state of the input-to-output gadget in a given phase. -/
def InOutState (s : S.SState) (seen : Option Nat) : Prop :=
  ∃ t, (∀ j, s.threads j = if j = 0 then some t else none) ∧ InOutPhase t seen

/-- The calling thread after a system call: the host's registers on the caller's
    registers, the answer in `rax`, return address and flags in `rcx`/`r11`. -/
theorem callState_thread {os : S.Os} {hw : S.SHw} {s : S.SState} {k : Nat} {t : S.Thread}
    {r : Nat} {ps : List S.Pending} (hk : s.threads k = some t) :
    (S.callState os hw s k t r ps).threads k =
      some { ((({ t with
            reg := fun q => S.word (os.callRegs (t.reg .rax) t.args t.reg t.flags q),
            flags := os.callFlags (t.reg .rax) t.args t.reg t.flags }.set .rax r).set .rcx
          (hw.retAddr (t.rip + 1))).set .r11 (hw.rflags t.flags)).next with
        buf := (match os.maps (t.reg .rax) t.args r with
          | some _ => [] | none => t.buf ++ ps),
        done := os.exits (t.reg .rax), blocked := false } := by
  unfold S.callState
  simp only [↓reduceIte]
  rfl

/-- One step of the input-to-output gadget preserves the phase, records an input
    call's answer as the new seen value and an output call's payload as the seen
    answer. -/
theorem inOut_step {img : S.SImage} {hw : S.SHw}
    (hcode0 : img.code 0 = some (.movRI .rax 0))
    (hcode1 : img.code 1 = some .syscall)
    (hcode2 : img.code 2 = some (.movRR .rdx .rax))
    (hcode3 : img.code 3 = some (.movRI .rax 1))
    (hcode4 : img.code 4 = some .syscall)
    (hcode5 : ∀ a, 5 ≤ a → img.code a = none)
    (hcrashes : hw.crashes = false) (hfaults : hw.faults = false)
    (hcpu : hw.cpuFaults = false) (hsamp : hw.sampling = false)
    (hspec : hw.specFollowsCode = true) :
    ∀ {s : S.SState} {e : S.SEv} {s' : S.SState} {seen : Option Nat},
      S.SStep img.code S.genericOs hw s e s' → InOutState s seen →
      ∃ seen', InOutState s' seen' ∧
        (∀ r args ps, e = S.SEv.call 0 0 args r ps →
          seen' = some r ∧ seen = none ∧ ps = [] ∧ args.getD 0 0 = 0) ∧
        (∀ args r ps, e = S.SEv.call 0 1 args r ps →
          ∃ r', seen = some r' ∧ args.getD 2 0 = S.word r') ∧
        (∀ k args r ps, e = S.SEv.call k 1 args r ps → k = 0) ∧
        (∀ r', seen' = some r' → seen = some r' ∨
          (seen = none ∧ ∃ args ps, e = S.SEv.call 0 0 args r' ps ∧ ps = [] ∧
            args.getD 0 0 = 0)) := by
  intro s e s' seen hstep hstate
  obtain ⟨thr, hthreads, hphase⟩ := hstate
  have hk0t : ∀ {k t'}, s.threads k = some t' → k = 0 ∧ thr = t' := by
    intro k t' hk
    rw [hthreads k] at hk
    by_cases hk0 : k = 0
    · subst hk0
      rw [if_pos rfl] at hk
      exact ⟨rfl, Option.some.inj hk⟩
    · simp only [if_neg hk0] at hk
      cases hk
  have hword0 : S.word 0 = 0 := rfl
  have hword1 : S.word 1 = 1 := rfl
  cases hstep with
  | exec hk hdone hblocked hcode henc hexec hbuf _ _ =>
      obtain ⟨rfl, rfl⟩ := hk0t hk
      rcases hphase with ⟨hrip, hraxe, hrdx, hrdi, hblocked_t, hbuf_t, hseen⟩ |
        ⟨hrip, hraxe, hrdx, hrdi, hblocked_t, hbuf_t, hseen⟩ |
        ⟨hrip, hraxe, hrdx, hrdi, hblocked_t, hbuf_t, hseen⟩ |
        ⟨r', hrb, hrip, hraxe, hrdx, hrdi, hblocked_t, hbuf_t, hseen⟩ |
        ⟨r', hrb, hrip, hraxe, hrdx, hrdi, hblocked_t, hbuf_t, hseen⟩ |
        ⟨r', hrb, hrip, hraxe, hrdx, hrdi, hblocked_t, hbuf_t, hseen⟩ |
        ⟨r', hrb, hrip, hseen⟩
      · rw [hrip, hcode0] at hcode
        cases hcode
        cases hexec
        refine ⟨none, ⟨(thr.set .rax 0).next, ?_, Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)⟩, ?_, ?_, ?_, ?_⟩
        · intro j
          by_cases hj : j = 0
          · subst hj
            simp only [eq_self_iff_true, if_true]
          · simp only [hj, if_false]
            have hj0 := hthreads j
            simp only [if_neg hj] at hj0
            exact hj0
        · show (thr.set .rax 0).next.rip = 1
          show thr.rip + 1 = 1
          rw [hrip]
        · show (thr.set .rax 0).reg .rax = 0
          rw [set_reg, if_pos rfl, hword0]
        · show (thr.set .rax 0).reg .rdx = 0
          rw [set_reg_ne (show (S.GReg.rdx) ≠ .rax by intro h; cases h)]
          exact hrdx
        · show (thr.set .rax 0).reg .rdi = 0
          rw [set_reg_ne (show (S.GReg.rdi) ≠ .rax by intro h; cases h)]
          exact hrdi
        · show (thr.set .rax 0).next.blocked = false
          show thr.blocked = false
          exact hblocked_t
        · show (thr.set .rax 0).next.buf = []
          show thr.buf = []
          exact hbuf_t
        · rfl
        · intro r args ps heq
          cases heq
        · intro args r ps heq
          cases heq
        · intro k' args r ps heq
          cases heq
        · intro r'' h
          cases h
      · rw [hrip, hcode1] at hcode
        cases hcode
        cases hexec
      · rw [hrip, hcode1] at hcode
        cases hcode
        cases hexec
      · rw [hrip, hcode2] at hcode
        cases hcode
        cases hexec
        refine ⟨some r', ⟨(thr.set .rdx (thr.reg .rax)).next, ?_,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))))⟩, ?_, ?_, ?_, ?_⟩
        · intro j
          by_cases hj : j = 0
          · subst hj
            simp only [eq_self_iff_true, if_true]
          · simp only [hj, if_false]
            have hj0 := hthreads j
            simp only [if_neg hj] at hj0
            exact hj0
        · exact hrb
        · show (thr.set .rdx (thr.reg .rax)).next.rip = 3
          show thr.rip + 1 = 3
          rw [hrip]
        · show (thr.set .rdx (thr.reg .rax)).reg .rax = S.word r'
          rw [set_reg_ne (show (S.GReg.rax) ≠ .rdx by intro h; cases h)]
          exact hraxe
        · show (thr.set .rdx (thr.reg .rax)).reg .rdx = S.word r'
          rw [set_reg, if_pos rfl, hraxe]
          simp only [S.word, Nat.mod_mod]
        · show (thr.set .rdx (thr.reg .rax)).reg .rdi = 0
          rw [set_reg_ne (show (S.GReg.rdi) ≠ .rdx by intro h; cases h)]
          exact hrdi
        · show (thr.set .rdx (thr.reg .rax)).next.blocked = false
          show thr.blocked = false
          exact hblocked_t
        · show (thr.set .rdx (thr.reg .rax)).next.buf = []
          show thr.buf = []
          exact hbuf_t
        · rfl
        · intro r args ps heq
          cases heq
        · intro args r ps heq
          cases heq
        · intro k' args r ps heq
          cases heq
        · intro r'' h
          cases h
          exact Or.inl hseen
      · rw [hrip, hcode3] at hcode
        cases hcode
        cases hexec
        refine ⟨some r', ⟨(thr.set .rax 1).next, ?_,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)))))⟩, ?_, ?_, ?_, ?_⟩
        · intro j
          by_cases hj : j = 0
          · subst hj
            simp only [eq_self_iff_true, if_true]
          · simp only [hj, if_false]
            have hj0 := hthreads j
            simp only [if_neg hj] at hj0
            exact hj0
        · exact hrb
        · show (thr.set .rax 1).next.rip = 4
          show thr.rip + 1 = 4
          rw [hrip]
        · show (thr.set .rax 1).reg .rax = 1
          rw [set_reg, if_pos rfl, hword1]
        · show (thr.set .rax 1).reg .rdx = S.word r'
          rw [set_reg_ne (show (S.GReg.rdx) ≠ .rax by intro h; cases h)]
          exact hrdx
        · show (thr.set .rax 1).reg .rdi = 0
          rw [set_reg_ne (show (S.GReg.rdi) ≠ .rax by intro h; cases h)]
          exact hrdi
        · show (thr.set .rax 1).next.blocked = false
          show thr.blocked = false
          exact hblocked_t
        · show (thr.set .rax 1).next.buf = []
          show thr.buf = []
          exact hbuf_t
        · rfl
        · intro r args ps heq
          cases heq
        · intro args r ps heq
          cases heq
        · intro k' args r ps heq
          cases heq
        · intro r'' h
          cases h
          exact Or.inl hseen
      · rw [hrip, hcode4] at hcode
        cases hcode
        cases hexec
      · have h5 := hcode5 5 (Nat.le_refl 5)
        rw [hrip] at hcode
        rw [h5] at hcode
        cases hcode
  | drain hk hbuf =>
      obtain ⟨rfl, rfl⟩ := hk0t hk
      rcases hphase with ⟨hrip, -, -, -, -, hbuf_t, hseen⟩ |
        ⟨hrip, -, -, -, -, hbuf_t, hseen⟩ | ⟨hrip, -, -, -, -, hbuf_t, hseen⟩ |
        ⟨r', hrb, hrip, -, -, -, -, hbuf_t, hseen⟩ | ⟨r', hrb, hrip, -, -, -, -, hbuf_t, hseen⟩ |
        ⟨r', hrb, hrip, -, -, -, -, hbuf_t, hseen⟩ | ⟨r', hrb, hrip, hseen⟩
      · rw [hbuf_t] at hbuf
        cases hbuf
      · rw [hbuf_t] at hbuf
        cases hbuf
      · rw [hbuf_t] at hbuf
        cases hbuf
      · rw [hbuf_t] at hbuf
        cases hbuf
      · rw [hbuf_t] at hbuf
        cases hbuf
      · rw [hbuf_t] at hbuf
        cases hbuf
      · refine ⟨some r', ⟨{ thr with buf := thr.buf.tail }, ?_,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r', hrb, ?_, rfl⟩)))))⟩, ?_, ?_, ?_, ?_⟩
        · intro j
          by_cases hj : j = 0
          · subst hj
            simp only [eq_self_iff_true, if_true, hbuf]
            rfl
          · simp only [hj, if_false]
            have hj0 := hthreads j
            simp only [if_neg hj] at hj0
            exact hj0
        · show ({ thr with buf := thr.buf.tail } : S.Thread).rip = 5
          show thr.rip = 5
          exact hrip
        · intro r args ps heq
          cases heq
        · intro args r ps heq
          cases heq
        · intro k' args r ps heq
          cases heq
        · intro r'' h
          cases h
          exact Or.inl hseen
  | call hk hdone hcode hstop hspawn hbuf hblocks hr hbytes hans =>
      obtain ⟨rfl, rfl⟩ := hk0t hk
      rename_i r ps
      rcases hphase with ⟨hrip, hraxe, hrdx, hrdi, hblocked_t, hbuf_t, hseen⟩ |
        ⟨hrip, hraxe, hrdx, hrdi, hblocked_t, hbuf_t, hseen⟩ |
        ⟨hrip, hraxe, hrdx, hrdi, hblocked_t, hbuf_t, hseen⟩ |
        ⟨r', hrb, hrip, hraxe, hrdx, hrdi, hblocked_t, hbuf_t, hseen⟩ |
        ⟨r', hrb, hrip, hraxe, hrdx, hrdi, hblocked_t, hbuf_t, hseen⟩ |
        ⟨r', hrb, hrip, hraxe, hrdx, hrdi, hblocked_t, hbuf_t, hseen⟩ |
        ⟨r', hrb, hrip, hseen⟩
      · rw [hrip, hcode0] at hcode
        cases hcode
      · have hbl : S.genericOs.blocks (thr.reg .rax) thr.args = true := by
          rw [hraxe]
          rfl
        obtain ⟨hb1, -⟩ := hblocks hbl
        rw [hblocked_t] at hb1
        cases hb1
      · obtain ⟨hps, -⟩ := hans
        subst hps
        have hmaps : S.genericOs.maps (thr.reg .rax) thr.args r = none := by
          rw [hraxe]
          show (if ((0 : Nat) = 2 ∨ (0 : Nat) = 5 ∧ r = thr.args.getD 0 0) ∧ 2 ^ 32 ≤ r ∧
              r % 4096 = 0 ∧ r + thr.args.getD (if (0 : Nat) = 2 then 0 else 1) 0 ≤ 2 ^ 47 then
              some (r, thr.args.getD (if (0 : Nat) = 2 then 0 else 1) 0) else none) = none
          have hcondfalse : ¬ (((0 : Nat) = 2 ∨ (0 : Nat) = 5 ∧ r = thr.args.getD 0 0) ∧
              2 ^ 32 ≤ r ∧ r % 4096 = 0 ∧
              r + thr.args.getD (if (0 : Nat) = 2 then 0 else 1) 0 ≤ 2 ^ 47) := by
            intro hcond
            rcases hcond.1 with h1 | ⟨h1, -⟩ <;> omega
          rw [if_neg hcondfalse]
        have hspawn : S.genericOs.spawn (thr.reg .rax) thr.args = none := by
          rw [hraxe]
          show (if (0 : Nat) = 3 then some (thr.args.getD 0 0, thr.args.getD 1 0) else none) = none
          rw [if_neg (by omega : ¬ ((0 : Nat) = 3))]
        refine ⟨some r, ⟨{ ((({ thr with
              reg := fun q => S.word (S.genericOs.callRegs (thr.reg .rax) thr.args thr.reg thr.flags q),
              flags := S.genericOs.callFlags (thr.reg .rax) thr.args thr.reg thr.flags }.set .rax r).set .rcx
            (hw.retAddr (thr.rip + 1))).set .r11 (hw.rflags thr.flags)).next with
            buf := (match S.genericOs.maps (thr.reg .rax) thr.args r with
              | some _ => [] | none => thr.buf ++ []),
            done := S.genericOs.exits (thr.reg .rax), blocked := false }, ?_,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)))⟩, ?_, ?_, ?_, ?_⟩
        · intro j
          by_cases hj : j = 0
          · subst hj
            exact callState_thread hk
          · have hj0 := hthreads j
            simp only [if_neg hj] at hj0
            by_cases hstop : (s.stopped S.genericOs 0 thr).map Prod.fst = some j
            · simp only [S.callState, hj, hstop, hj0, Option.map_none, if_true, if_false]
            · simp only [S.callState, hj, hstop, hspawn, hj0, if_true, if_false]
        · exact hr
        · show ({ ((({ thr with
              reg := fun q => S.word (S.genericOs.callRegs (thr.reg .rax) thr.args thr.reg thr.flags q),
              flags := S.genericOs.callFlags (thr.reg .rax) thr.args thr.reg thr.flags }.set .rax r).set .rcx
            (hw.retAddr (thr.rip + 1))).set .r11 (hw.rflags thr.flags)).next with
            buf := (match S.genericOs.maps (thr.reg .rax) thr.args r with
              | some _ => [] | none => thr.buf ++ []),
            done := S.genericOs.exits (thr.reg .rax), blocked := false } : S.Thread).rip = 2
          show thr.rip + 1 = 2
          rw [hrip]
        · show ({ ((({ thr with
              reg := fun q => S.word (S.genericOs.callRegs (thr.reg .rax) thr.args thr.reg thr.flags q),
              flags := S.genericOs.callFlags (thr.reg .rax) thr.args thr.reg thr.flags }.set .rax r).set .rcx
            (hw.retAddr (thr.rip + 1))).set .r11 (hw.rflags thr.flags)).next with
            buf := (match S.genericOs.maps (thr.reg .rax) thr.args r with
              | some _ => [] | none => thr.buf ++ []),
            done := S.genericOs.exits (thr.reg .rax), blocked := false } : S.Thread).reg .rax =
            S.word r
          simp only [S.Thread.next]
          rw [set_reg_ne (show (S.GReg.rax) ≠ .r11 by intro h; cases h),
            set_reg_ne (show (S.GReg.rax) ≠ .rcx by intro h; cases h)]
          rw [set_reg, if_pos rfl]
        · show ({ ((({ thr with
              reg := fun q => S.word (S.genericOs.callRegs (thr.reg .rax) thr.args thr.reg thr.flags q),
              flags := S.genericOs.callFlags (thr.reg .rax) thr.args thr.reg thr.flags }.set .rax r).set .rcx
            (hw.retAddr (thr.rip + 1))).set .r11 (hw.rflags thr.flags)).next with
            buf := (match S.genericOs.maps (thr.reg .rax) thr.args r with
              | some _ => [] | none => thr.buf ++ []),
            done := S.genericOs.exits (thr.reg .rax), blocked := false } : S.Thread).reg .rdx = 0
          simp only [S.Thread.next]
          rw [set_reg_ne (show (S.GReg.rdx) ≠ .r11 by intro h; cases h),
            set_reg_ne (show (S.GReg.rdx) ≠ .rcx by intro h; cases h),
            set_reg_ne (show (S.GReg.rdx) ≠ .rax by intro h; cases h)]
          show S.word (thr.reg .rdx) = 0
          rw [hrdx, hword0]
        · show ({ ((({ thr with
              reg := fun q => S.word (S.genericOs.callRegs (thr.reg .rax) thr.args thr.reg thr.flags q),
              flags := S.genericOs.callFlags (thr.reg .rax) thr.args thr.reg thr.flags }.set .rax r).set .rcx
            (hw.retAddr (thr.rip + 1))).set .r11 (hw.rflags thr.flags)).next with
            buf := (match S.genericOs.maps (thr.reg .rax) thr.args r with
              | some _ => [] | none => thr.buf ++ []),
            done := S.genericOs.exits (thr.reg .rax), blocked := false } : S.Thread).reg .rdi = 0
          simp only [S.Thread.next]
          rw [set_reg_ne (show (S.GReg.rdi) ≠ .r11 by intro h; cases h),
            set_reg_ne (show (S.GReg.rdi) ≠ .rcx by intro h; cases h),
            set_reg_ne (show (S.GReg.rdi) ≠ .rax by intro h; cases h)]
          show S.word (thr.reg .rdi) = 0
          rw [hrdi, hword0]
        · rfl
        · show ({ ((({ thr with
              reg := fun q => S.word (S.genericOs.callRegs (thr.reg .rax) thr.args thr.reg thr.flags q),
              flags := S.genericOs.callFlags (thr.reg .rax) thr.args thr.reg thr.flags }.set .rax r).set .rcx
            (hw.retAddr (thr.rip + 1))).set .r11 (hw.rflags thr.flags)).next with
            buf := (match S.genericOs.maps (thr.reg .rax) thr.args r with
              | some _ => [] | none => thr.buf ++ []),
            done := S.genericOs.exits (thr.reg .rax), blocked := false } : S.Thread).buf = []
          show (match S.genericOs.maps (thr.reg .rax) thr.args r with
            | some _ => [] | none => thr.buf ++ []) = []
          rw [hmaps, hbuf_t]
          simp only [List.append_nil]
        · rfl
        · intro r2 args ps2 heq
          rw [hraxe] at heq
          cases heq
          refine ⟨rfl, hseen, rfl, ?_⟩
          show thr.args.getD 0 0 = 0
          show thr.reg .rdi = 0
          exact hrdi
        · intro args r ps heq
          rw [hraxe] at heq
          cases heq
        · intro k' args r ps heq
          rw [hraxe] at heq
          cases heq
        · intro r'' h
          cases h
          refine Or.inr ⟨hseen, thr.args, [], ?_, rfl, ?_⟩
          · rw [hraxe]
          · show thr.args.getD 0 0 = 0
            show thr.reg .rdi = 0
            exact hrdi
      · rw [hrip, hcode2] at hcode
        cases hcode
      · rw [hrip, hcode3] at hcode
        cases hcode
      · obtain ⟨hps, -⟩ := hans
        subst hps
        have hmaps : S.genericOs.maps (thr.reg .rax) thr.args r = none := by
          rw [hraxe]
          show (if ((1 : Nat) = 2 ∨ (1 : Nat) = 5 ∧ r = thr.args.getD 0 0) ∧ 2 ^ 32 ≤ r ∧
              r % 4096 = 0 ∧ r + thr.args.getD (if (1 : Nat) = 2 then 0 else 1) 0 ≤ 2 ^ 47 then
              some (r, thr.args.getD (if (1 : Nat) = 2 then 0 else 1) 0) else none) = none
          have hcondfalse : ¬ (((1 : Nat) = 2 ∨ (1 : Nat) = 5 ∧ r = thr.args.getD 0 0) ∧
              2 ^ 32 ≤ r ∧ r % 4096 = 0 ∧
              r + thr.args.getD (if (1 : Nat) = 2 then 0 else 1) 0 ≤ 2 ^ 47) := by
            intro hcond
            rcases hcond.1 with h1 | ⟨h1, -⟩ <;> omega
          rw [if_neg hcondfalse]
        have hspawn : S.genericOs.spawn (thr.reg .rax) thr.args = none := by
          rw [hraxe]
          show (if (1 : Nat) = 3 then some (thr.args.getD 0 0, thr.args.getD 1 0) else none) = none
          rw [if_neg (by omega : ¬ ((1 : Nat) = 3))]
        refine ⟨some r', ⟨{ ((({ thr with
              reg := fun q => S.word (S.genericOs.callRegs (thr.reg .rax) thr.args thr.reg thr.flags q),
              flags := S.genericOs.callFlags (thr.reg .rax) thr.args thr.reg thr.flags }.set .rax r).set .rcx
            (hw.retAddr (thr.rip + 1))).set .r11 (hw.rflags thr.flags)).next with
            buf := (match S.genericOs.maps (thr.reg .rax) thr.args r with
              | some _ => [] | none => thr.buf ++ []),
            done := S.genericOs.exits (thr.reg .rax), blocked := false }, ?_,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r', hrb, ?_, rfl⟩)))))⟩, ?_, ?_, ?_, ?_⟩
        · intro j
          by_cases hj : j = 0
          · subst hj
            exact callState_thread hk
          · have hj0 := hthreads j
            simp only [if_neg hj] at hj0
            by_cases hstop : (s.stopped S.genericOs 0 thr).map Prod.fst = some j
            · simp only [S.callState, hj, hstop, hj0, Option.map_none, if_true, if_false]
            · simp only [S.callState, hj, hstop, hspawn, hj0, if_true, if_false]
        · show ({ ((({ thr with
              reg := fun q => S.word (S.genericOs.callRegs (thr.reg .rax) thr.args thr.reg thr.flags q),
              flags := S.genericOs.callFlags (thr.reg .rax) thr.args thr.reg thr.flags }.set .rax r).set .rcx
            (hw.retAddr (thr.rip + 1))).set .r11 (hw.rflags thr.flags)).next with
            buf := (match S.genericOs.maps (thr.reg .rax) thr.args r with
              | some _ => [] | none => thr.buf ++ []),
            done := S.genericOs.exits (thr.reg .rax), blocked := false } : S.Thread).rip = 5
          show thr.rip + 1 = 5
          rw [hrip]
        · intro r args ps heq
          rw [hraxe] at heq
          cases heq
        · intro args r3 ps2 heq
          rw [hraxe] at heq
          cases heq
          refine ⟨r', hseen, ?_⟩
          show thr.args.getD 2 0 = S.word r'
          show thr.reg .rdx = S.word r'
          exact hrdx
        · intro k' args r ps heq
          rw [hraxe] at heq
          cases heq
          rfl
        · intro r'' h
          cases h
          exact Or.inl hseen
      · have h5 := hcode5 5 (Nat.le_refl 5)
        rw [hrip, h5] at hcode
        cases hcode
  | flush hk hdone hblocked hcode henc =>
      obtain ⟨rfl, rfl⟩ := hk0t hk
      rcases hphase with ⟨hrip, -, -, -, -, -, -⟩ | ⟨hrip, -, -, -, -, -, -⟩ |
        ⟨hrip, -, -, -, -, -, -⟩ | ⟨r', hrb, hrip, -, -, -, -, -, -⟩ |
        ⟨r', hrb, hrip, -, -, -, -, -, -⟩ | ⟨r', hrb, hrip, -, -, -, -, -, -⟩ | ⟨r', hrb, hrip, -⟩
      · rw [hrip, hcode0] at hcode
        cases hcode
      · rw [hrip, hcode1] at hcode
        cases hcode
      · rw [hrip, hcode1] at hcode
        cases hcode
      · rw [hrip, hcode2] at hcode
        cases hcode
      · rw [hrip, hcode3] at hcode
        cases hcode
      · rw [hrip, hcode4] at hcode
        cases hcode
      · have h5 := hcode5 5 (Nat.le_refl 5)
        rw [hrip, h5] at hcode
        cases hcode
  | evict =>
      refine ⟨seen, ⟨thr, hthreads, hphase⟩, ?_, ?_, ?_, ?_⟩
      · intro r args ps heq
        cases heq
      · intro args r ps heq
        cases heq
      · intro k' args r ps heq
        cases heq
      · intro r'' h
        exact Or.inl h
  | crash hcr =>
      rw [hcrashes] at hcr
      cases hcr
  | fault hf hv =>
      rw [hfaults] at hf
      cases hf
  | glitch hcpu' hv hk hdone hblocked =>
      rw [hcpu] at hcpu'
      cases hcpu'
  | spec hk hdone hblocked htrans =>
      refine ⟨seen, ⟨thr, hthreads, hphase⟩, ?_, ?_, ?_, ?_⟩
      · intro r args ps heq
        cases heq
      · intro args r ps heq
        cases heq
      · intro k' args r ps heq
        cases heq
      · intro r'' h
        exact Or.inl h
  | outside hv =>
      refine ⟨seen, ⟨thr, hthreads, hphase⟩, ?_, ?_, ?_, ?_⟩
      · intro r args ps heq
        cases heq
      · intro args r ps heq
        cases heq
      · intro k' args r ps heq
        cases heq
      · intro r'' h
        exact Or.inl h
  | outsideRead =>
      refine ⟨seen, ⟨thr, hthreads, hphase⟩, ?_, ?_, ?_, ?_⟩
      · intro r args ps heq
        cases heq
      · intro args r ps heq
        cases heq
      · intro k' args r ps heq
        cases heq
      · intro r'' h
        exact Or.inl h
  | sampled hcond hrun' hv hcast =>
      exfalso
      rw [hsamp, hspec] at hcond
      rcases hcond with h | h
      · cases h
      · cases h.1
  | trap hk hdone hblocked hcode hnot =>
      obtain ⟨rfl, rfl⟩ := hk0t hk
      rcases hphase with ⟨hrip, -, -, -, -, -, -⟩ | ⟨hrip, -, -, -, -, -, -⟩ |
        ⟨hrip, -, -, -, -, -, -⟩ | ⟨r', hrb, hrip, -, -, -, -, -, -⟩ |
        ⟨r', hrb, hrip, -, -, -, -, -, -⟩ | ⟨r', hrb, hrip, -, -, -, -, -, -⟩ | ⟨r', hrb, hrip, hseen⟩
      · rw [hrip, hcode0] at hcode
        cases hcode
      · rw [hrip, hcode1] at hcode
        cases hcode
      · rw [hrip, hcode1] at hcode
        cases hcode
      · rw [hrip, hcode2] at hcode
        cases hcode
      · rw [hrip, hcode3] at hcode
        cases hcode
      · rw [hrip, hcode4] at hcode
        cases hcode
      · have h5 := hcode5 5 (Nat.le_refl 5)
        rw [hrip, h5] at hcode
        cases hcode
  | flushDone hf =>
      refine ⟨seen, ⟨thr, hthreads, hphase⟩, ?_, ?_, ?_, ?_⟩
      · intro r args ps heq
        cases heq
      · intro args r ps heq
        cases heq
      · intro k' args r ps heq
        cases heq
      · intro r'' h
        exact Or.inl h
  | wait hk hdone hcode hblocks hblocked =>
      obtain ⟨rfl, rfl⟩ := hk0t hk
      rcases hphase with ⟨hrip, hraxe, hrdx, hrdi, hblocked_t, hbuf_t, hseen⟩ |
        ⟨hrip, hraxe, hrdx, hrdi, hblocked_t, hbuf_t, hseen⟩ |
        ⟨hrip, -, -, -, hblocked_t, -, -⟩ |
        ⟨r', hrb, hrip, -, -, -, -, -, -⟩ | ⟨r', hrb, hrip, -, -, -, -, -, -⟩ |
        ⟨r', hrb, hrip, hraxe, -, -, -, -, hseen⟩ | ⟨r', hrb, hrip, hseen⟩
      · rw [hrip, hcode0] at hcode
        cases hcode
      · rw [hrip, hcode1] at hcode
        cases hcode
        refine ⟨none, ⟨{ thr with blocked := true }, ?_,
          Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))⟩, ?_, ?_, ?_, ?_⟩
        · intro j
          by_cases hj : j = 0
          · subst hj
            simp only [eq_self_iff_true, if_true]
          · simp only [hj, if_false]
            have hj0 := hthreads j
            simp only [if_neg hj] at hj0
            exact hj0
        · show ({ thr with blocked := true } : S.Thread).rip = 1
          exact hrip
        · show ({ thr with blocked := true } : S.Thread).reg .rax = 0
          exact hraxe
        · show ({ thr with blocked := true } : S.Thread).reg .rdx = 0
          exact hrdx
        · show ({ thr with blocked := true } : S.Thread).reg .rdi = 0
          exact hrdi
        · rfl
        · show ({ thr with blocked := true } : S.Thread).buf = []
          exact hbuf_t
        · rfl
        · intro r args ps heq
          cases heq
        · intro args r ps heq
          cases heq
        · intro k' args r ps heq
          cases heq
        · intro r'' h
          cases h
      · rw [hblocked_t] at hblocked
        cases hblocked
      · rw [hrip, hcode2] at hcode
        cases hcode
      · rw [hrip, hcode3] at hcode
        cases hcode
      · have hbl : S.genericOs.blocks (thr.reg .rax) thr.args = false := by
          rw [hraxe]
          rfl
        rw [hbl] at hblocks
        cases hblocks
      · have h5 := hcode5 5 (Nat.le_refl 5)
        rw [hrip, h5] at hcode
        cases hcode
  | splitTrap hk hdone hblocked henc hsplit hcode haddr =>
      obtain ⟨rfl, rfl⟩ := hk0t hk
      rcases hphase with ⟨hrip, -, -, -, -, -, -⟩ | ⟨hrip, -, -, -, -, -, -⟩ |
        ⟨hrip, -, -, -, -, -, -⟩ | ⟨r', hrb, hrip, -, -, -, -, -, -⟩ |
        ⟨r', hrb, hrip, -, -, -, -, -, -⟩ | ⟨r', hrb, hrip, -, -, -, -, -, -⟩ | ⟨r', hrb, hrip, hseen⟩
      · rw [hrip, hcode0] at hcode
        rcases hcode with h | h <;> cases h
      · rw [hrip, hcode1] at hcode
        rcases hcode with h | h <;> cases h
      · rw [hrip, hcode1] at hcode
        rcases hcode with h | h <;> cases h
      · rw [hrip, hcode2] at hcode
        rcases hcode with h | h <;> cases h
      · rw [hrip, hcode3] at hcode
        rcases hcode with h | h <;> cases h
      · rw [hrip, hcode4] at hcode
        rcases hcode with h | h <;> cases h
      · have h5 := hcode5 5 (Nat.le_refl 5)
        rw [hrip, h5] at hcode
        rcases hcode with h | h <;> cases h
  | outsideOffer hk hdone hcode hblocks =>
      obtain ⟨rfl, rfl⟩ := hk0t hk
      rcases hphase with ⟨hrip, hraxe, hrdx, hrdi, hblocked_t, hbuf_t, hseen⟩ |
        ⟨hrip, hraxe, hrdx, hrdi, hblocked_t, hbuf_t, hseen⟩ |
        ⟨hrip, hraxe, hrdx, hrdi, hblocked_t, hbuf_t, hseen⟩ |
        ⟨r', hrb, hrip, -, -, -, -, -, -⟩ | ⟨r', hrb, hrip, -, -, -, -, -, -⟩ |
        ⟨r', hrb, hrip, hraxe, -, -, -, -, hseen⟩ | ⟨r', hrb, hrip, hseen⟩
      · rw [hrip, hcode0] at hcode
        cases hcode
      · refine ⟨none, ⟨thr, hthreads, Or.inr (Or.inl ⟨hrip, hraxe, hrdx, hrdi, hblocked_t, hbuf_t, rfl⟩)⟩, ?_, ?_,
        ?_, ?_⟩
        · intro r args ps heq
          cases heq
        · intro args r ps heq
          cases heq
        · intro k' args r ps heq
          cases heq
        · intro r'' h
          cases h
      · refine ⟨none, ⟨thr, hthreads, Or.inr (Or.inr (Or.inl ⟨hrip, hraxe, hrdx, hrdi, hblocked_t, hbuf_t,
        rfl⟩))⟩, ?_, ?_, ?_, ?_⟩
        · intro r args ps heq
          cases heq
        · intro args r ps heq
          cases heq
        · intro k' args r ps heq
          cases heq
        · intro r'' h
          cases h
      · rw [hrip, hcode2] at hcode
        cases hcode
      · rw [hrip, hcode3] at hcode
        cases hcode
      · have hbl : S.genericOs.blocks (thr.reg .rax) thr.args = false := by
          rw [hraxe]
          rfl
        rw [hbl] at hblocks
        cases hblocks
      · have h5 := hcode5 5 (Nat.le_refl 5)
        rw [hrip, h5] at hcode
        cases hcode
  | udTrap hk hdone hblocked hcode =>
      obtain ⟨rfl, rfl⟩ := hk0t hk
      rcases hphase with ⟨hrip, -, -, -, -, -, -⟩ | ⟨hrip, -, -, -, -, -, -⟩ |
        ⟨hrip, -, -, -, -, -, -⟩ | ⟨r', hrb, hrip, -, -, -, -, -, -⟩ |
        ⟨r', hrb, hrip, -, -, -, -, -, -⟩ | ⟨r', hrb, hrip, -, -, -, -, -, -⟩ | ⟨r', hrb, hrip, hseen⟩
      · rcases hcode with h | ⟨i, hi, henc⟩
        · rw [hrip, hcode0] at h
          cases h
        · rw [hrip, hcode0] at hi
          cases hi
          rw [show (S.SInstr.movRI .rax 0).encodable = true from rfl] at henc
          cases henc
      · rcases hcode with h | ⟨i, hi, henc⟩
        · rw [hrip, hcode1] at h
          cases h
        · rw [hrip, hcode1] at hi
          cases hi
          rw [show (S.SInstr.syscall).encodable = true from rfl] at henc
          cases henc
      · rcases hcode with h | ⟨i, hi, henc⟩
        · rw [hrip, hcode1] at h
          cases h
        · rw [hrip, hcode1] at hi
          cases hi
          rw [show (S.SInstr.syscall).encodable = true from rfl] at henc
          cases henc
      · rcases hcode with h | ⟨i, hi, henc⟩
        · rw [hrip, hcode2] at h
          cases h
        · rw [hrip, hcode2] at hi
          cases hi
          rw [show (S.SInstr.movRR .rdx .rax).encodable = true from rfl] at henc
          cases henc
      · rcases hcode with h | ⟨i, hi, henc⟩
        · rw [hrip, hcode3] at h
          cases h
        · rw [hrip, hcode3] at hi
          cases hi
          rw [show (S.SInstr.movRI .rax 1).encodable = true from rfl] at henc
          cases henc
      · rcases hcode with h | ⟨i, hi, henc⟩
        · rw [hrip, hcode4] at h
          cases h
        · rw [hrip, hcode4] at hi
          cases hi
          rw [show (S.SInstr.syscall).encodable = true from rfl] at henc
          cases henc
      · have h5 := hcode5 5 (Nat.le_refl 5)
        refine ⟨some r', ⟨(⟨thr.rip, (fun q => if q = .rsp then thr.reg q else 0),
            S.cmpFlags 0 0, [], true, thr.entry, thr.blocked⟩ : S.Thread), ?_,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r', hrb, ?_, rfl⟩)))))⟩, ?_, ?_, ?_, ?_⟩
        · intro j
          by_cases hj : j = 0
          · subst hj
            simp only [hthreads, Option.map_some, if_true]
          · simp only [hj, if_false]
            have hj0 := hthreads j
            simp only [if_neg hj] at hj0
            simp only [hj0, Option.map_none]
        · show (⟨thr.rip, (fun q => if q = .rsp then thr.reg q else 0),
            S.cmpFlags 0 0, [], true, thr.entry, thr.blocked⟩ : S.Thread).rip = 5
          show thr.rip = 5
          exact hrip
        · intro r args ps heq
          cases heq
        · intro args r ps heq
          cases heq
        · intro k' args r ps heq
          cases heq
        · intro r'' h
          cases h
          exact Or.inl hseen

end Gabbro.Core.Goal.M1.RefS
