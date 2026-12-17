module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Tag
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.DeclWF

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  The input-to-output gadget (`ImagesG`): the `exec`, `drain` and `call` cases
  of its one-step invariant, factored out of `inOut_step` (which lives in
  `ImagesG` because its statement quantifies over every step). The gadget takes
  an input answer into `rax`, copies it to the output payload register and
  outputs it.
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

/-- The conclusion of one gadget step from state `s` (seen `seen`) by event `e`
    to state `s'`: the phase is kept with a new seen value, an input call's
    answer becomes the new seen value, and an output call's payload is the seen
    answer. -/
def InOutStepResult (e : S.SEv) (s' : S.SState) (seen : Option Nat) : Prop :=
  ∃ seen', InOutState s' seen' ∧
    (∀ r args ps, e = S.SEv.call 0 0 args r ps →
      seen' = some r ∧ seen = none ∧ ps = [] ∧ args.getD 0 0 = 0) ∧
    (∀ args r ps, e = S.SEv.call 0 1 args r ps →
      ∃ r', seen = some r' ∧ args.getD 2 0 = S.word r') ∧
    (∀ k args r ps, e = S.SEv.call k 1 args r ps → k = 0) ∧
    (∀ r', seen' = some r' → seen = some r' ∨
      (seen = none ∧ ∃ args ps, e = S.SEv.call 0 0 args r' ps ∧ ps = [] ∧
        args.getD 0 0 = 0))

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

/-- The thread the gadget state names is the thread at index `0`, and no other
    index holds a thread. -/
theorem inOut_thread_eq {s : S.SState} {thr : S.Thread}
    (hthreads : ∀ j, s.threads j = if j = 0 then some thr else none) {k : Nat} {t : S.Thread}
    (hk : s.threads k = some t) : k = 0 ∧ thr = t := by
  rw [hthreads k] at hk
  by_cases hk0 : k = 0
  · subst hk0
    rw [if_pos rfl] at hk
    exact ⟨rfl, Option.some.inj hk⟩
  · rw [if_neg hk0] at hk
    cases hk

/-- Replacing the thread at index `0` of a gadget state keeps the single-thread
    form. -/
theorem inOut_threads_succ {s s' : S.SState} {thr t' : S.Thread}
    (hs' : ∀ j, s'.threads j = if j = 0 then some t' else s.threads j)
    (hthreads : ∀ j, s.threads j = if j = 0 then some thr else none) :
    ∀ j, s'.threads j = if j = 0 then some t' else none := by
  intro j
  by_cases hj : j = 0
  · subst hj
    rw [hs' 0]
    simp only [↓reduceIte]
  · rw [hs' j, if_neg hj, hthreads j, if_neg hj, if_neg hj]

/-- The generic host maps memory for neither the input call `0` nor the output
    call `1`. -/
theorem genericMaps_none_of_ne {n : Nat} (h2 : n ≠ 2) (h5 : n ≠ 5) {args : List Nat} {r : Nat} :
    S.genericOs.maps n args r = none := by
  show (if (n = 2 ∨ n = 5 ∧ r = args.getD 0 0) ∧ 2 ^ 32 ≤ r ∧ r % 4096 = 0 ∧
      r + args.getD (if n = 2 then 0 else 1) 0 ≤ 2 ^ 47 then
      some (r, args.getD (if n = 2 then 0 else 1) 0) else none) = none
  have hcondfalse : ¬ ((n = 2 ∨ n = 5 ∧ r = args.getD 0 0) ∧ 2 ^ 32 ≤ r ∧ r % 4096 = 0 ∧
      r + args.getD (if n = 2 then 0 else 1) 0 ≤ 2 ^ 47) := by
    intro hcond
    rcases hcond.1 with h1 | ⟨h1, -⟩ <;> omega
  rw [if_neg hcondfalse]

/-- The generic host spawns a thread for the start call `3` only. -/
theorem genericSpawn_none_of_ne {n : Nat} (h3 : n ≠ 3) {args : List Nat} :
    S.genericOs.spawn n args = none := by
  show (if n = 3 then some (args.getD 0 0, args.getD 1 0) else none) = none
  rw [if_neg h3]

/-- The `exec` case of the gadget step: executing the phase's instruction keeps
    the phase, advancing `rip` and writing the destination register. -/
theorem inOut_step_exec {img : S.SImage} {hw : S.SHw}
    (hcode0 : img.code 0 = some (.movRI .rax 0))
    (hcode1 : img.code 1 = some .syscall)
    (hcode2 : img.code 2 = some (.movRR .rdx .rax))
    (hcode3 : img.code 3 = some (.movRI .rax 1))
    (hcode4 : img.code 4 = some .syscall)
    (hcode5 : ∀ a, 5 ≤ a → img.code a = none)
    {s s' : S.SState} {k : Nat} {t t' : S.Thread} {i : S.SInstr} {m' : S.Bytes}
    {seen : Option Nat}
    (hk : s.threads k = some t) (hcode : img.code t.rip = some i)
    (hexec : S.Exec hw s.starts s.mem t i t' m')
    (hs' : ∀ j, s'.threads j = if j = k then some t' else s.threads j)
    (hstate : InOutState s seen) :
    InOutStepResult (.exec k t.rip) s' seen := by
  obtain ⟨thr, hthreads, hphase⟩ := hstate
  obtain ⟨rfl, rfl⟩ := inOut_thread_eq hthreads hk
  have hword0 : S.word 0 = 0 := rfl
  have hword1 : S.word 1 = 1 := rfl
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
    refine ⟨none, ⟨(thr.set .rax 0).next, inOut_threads_succ hs' hthreads,
      Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)⟩, ?_, ?_, ?_, ?_⟩
    · show thr.rip + 1 = 1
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
    refine ⟨some r', ⟨(thr.set .rdx (thr.reg .rax)).next, inOut_threads_succ hs' hthreads,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))))⟩, ?_, ?_, ?_, ?_⟩
    · exact hrb
    · show thr.rip + 1 = 3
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
    refine ⟨some r', ⟨(thr.set .rax 1).next, inOut_threads_succ hs' hthreads,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)))))⟩,
      ?_, ?_, ?_, ?_⟩
    · exact hrb
    · show thr.rip + 1 = 4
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

/-- The `drain` case of the gadget step: only the final phase (at `rip` `5`) can
    drain, and draining keeps that phase. -/
theorem inOut_step_drain {s s' : S.SState} {k : Nat} {t : S.Thread} {p : S.Pending}
    {rest : List S.Pending} {seen : Option Nat}
    (hk : s.threads k = some t) (hbuf : t.buf = p :: rest)
    (hs' : ∀ j, s'.threads j = if j = k then some { t with buf := rest } else s.threads j)
    (hstate : InOutState s seen) :
    InOutStepResult (.drain k p) s' seen := by
  obtain ⟨thr, hthreads, hphase⟩ := hstate
  obtain ⟨rfl, rfl⟩ := inOut_thread_eq hthreads hk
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
  · refine ⟨some r', ⟨{ thr with buf := rest }, inOut_threads_succ hs' hthreads,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r', hrb, ?_, rfl⟩)))))⟩, ?_, ?_, ?_, ?_⟩
    · show thr.rip = 5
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

/-- The `call` case of the gadget step: the input call at `rip` `1` (blocked) is
    answered with `r`, which becomes the seen value at `rip` `2`; the output
    call at `rip` `4` keeps the seen value at `rip` `5` and outputs it. -/
theorem inOut_step_call {img : S.SImage} {hw : S.SHw}
    (hcode0 : img.code 0 = some (.movRI .rax 0))
    (hcode2 : img.code 2 = some (.movRR .rdx .rax))
    (hcode3 : img.code 3 = some (.movRI .rax 1))
    (hcode5 : ∀ a, 5 ≤ a → img.code a = none)
    {s : S.SState} {k r : Nat} {t : S.Thread} {ps : List S.Pending} {seen : Option Nat}
    (hk : s.threads k = some t) (hcode : img.code t.rip = some .syscall)
    (hblocks : S.genericOs.blocks (t.reg .rax) t.args = true →
      t.blocked = true ∧ (k, t.reg .rax) ∈ s.offer)
    (hr : r < 2 ^ 64)
    (hans : S.genericOs.answer s.hist (t.reg .rax) t.args (t.view s.mem) s.mapped r ps)
    (hstate : InOutState s seen) :
    InOutStepResult (.call k (t.reg .rax) t.args r ps)
      (S.callState S.genericOs hw s k t r ps) seen := by
  obtain ⟨thr, hthreads, hphase⟩ := hstate
  obtain ⟨rfl, rfl⟩ := inOut_thread_eq hthreads hk
  have hword0 : S.word 0 = 0 := rfl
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
    have hmaps : S.genericOs.maps (thr.reg .rax) thr.args r = none :=
      genericMaps_none_of_ne (by omega) (by omega)
    have hspawn : S.genericOs.spawn (thr.reg .rax) thr.args = none :=
      genericSpawn_none_of_ne (by omega)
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
        · simp only [S.callState, hj, hstop, hj0, hspawn, Option.map_none, if_true, if_false]
        · simp only [S.callState, hj, hstop, hspawn, hj0, if_true, if_false]
    · exact hr
    · show thr.rip + 1 = 2
      rw [hrip]
    · simp only [S.Thread.next]
      rw [set_reg_ne (show (S.GReg.rax) ≠ .r11 by intro h; cases h),
        set_reg_ne (show (S.GReg.rax) ≠ .rcx by intro h; cases h)]
      rw [set_reg, if_pos rfl]
    · simp only [S.Thread.next]
      rw [set_reg_ne (show (S.GReg.rdx) ≠ .r11 by intro h; cases h),
        set_reg_ne (show (S.GReg.rdx) ≠ .rcx by intro h; cases h),
        set_reg_ne (show (S.GReg.rdx) ≠ .rax by intro h; cases h)]
      show S.word (thr.reg .rdx) = 0
      rw [hrdx, hword0]
    · simp only [S.Thread.next]
      rw [set_reg_ne (show (S.GReg.rdi) ≠ .r11 by intro h; cases h),
        set_reg_ne (show (S.GReg.rdi) ≠ .rcx by intro h; cases h),
        set_reg_ne (show (S.GReg.rdi) ≠ .rax by intro h; cases h)]
      show S.word (thr.reg .rdi) = 0
      rw [hrdi, hword0]
    · rfl
    · show (match S.genericOs.maps (thr.reg .rax) thr.args r with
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
    have hmaps : S.genericOs.maps (thr.reg .rax) thr.args r = none :=
      genericMaps_none_of_ne (by omega) (by omega)
    have hspawn : S.genericOs.spawn (thr.reg .rax) thr.args = none :=
      genericSpawn_none_of_ne (by omega)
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
        · simp only [S.callState, hj, hstop, hj0, hspawn, Option.map_none, if_true, if_false]
        · simp only [S.callState, hj, hstop, hspawn, hj0, if_true, if_false]
    · show thr.rip + 1 = 5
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

end Gabbro.Core.Goal.M1.RefS
