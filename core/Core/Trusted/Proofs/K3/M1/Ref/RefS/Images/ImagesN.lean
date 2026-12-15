module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Images.ImagesI

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `Portable` refuter (NV:235, index `6`): the locked exchange at a
  cache-line-crossing address. On hardware without split-lock detection the
  `xchg` executes and the following load reads the exchanged word `7`; on
  hardware with detection the exchange cannot execute (it traps instead), so
  no run there shows the load record with value `7`. This file is the
  single-thread invariant of the gadget on detecting hardware: the word at
  `60` always reads `0` there, and the thread never passes the exchange.
-/

/-- The gadget template of the `Portable` refuter: set the address, set the
    value `7`, exchange it into memory at `60`, load it back, loop. -/
def port6Template : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .rbx 60, none), (S.SInstr.movRI .rax 7, none),
    (S.SInstr.xchg ⟨.rbx, 0⟩ .rax, none), (S.SInstr.load .rdx ⟨.rbx, 0⟩, none),
    (S.SInstr.jmp 4, none)]

/-- The phase of the single thread of the exchange gadget on detecting
    hardware: before the exchange (at `rip` `0`, `1` or `2`), or trapped at
    the exchange (`done` at `rip` `2`). -/
def Port6Phase (t : S.Thread) : Prop :=
  (t.rip = 0 ∧ t.reg .rbx = 0 ∧ t.reg .rax = 0 ∧ t.reg .rdx = 0 ∧ t.buf = [] ∧
    t.done = false) ∨
  (t.rip = 1 ∧ t.reg .rbx = 60 ∧ t.reg .rax = 0 ∧ t.reg .rdx = 0 ∧ t.buf = [] ∧
    t.done = false) ∨
  (t.rip = 2 ∧ t.reg .rbx = 60 ∧ t.reg .rax = 7 ∧ t.reg .rdx = 0 ∧ t.buf = [] ∧
    t.done = false) ∨
  (t.done = true ∧ t.rip = 2 ∧ t.buf = [])

/-- The single-thread state of the exchange gadget: still before (or trapped
    at) the exchange, and the word at `60` still reads `0`. -/
def Port6State (s : S.SState) : Prop :=
  ∃ t, (∀ j, s.threads j = if j = 0 then some t else none) ∧ Port6Phase t ∧
    S.read64 s.mem 60 = 0

/-- One step without environment events preserves the exchange-gadget
    invariant on detecting hardware. -/
theorem port6_preserve {img : S.SImage} {hw : S.SHw}
    (hcode0 : img.code 0 = some (.movRI .rbx 60))
    (hcode1 : img.code 1 = some (.movRI .rax 7))
    (hcode2 : img.code 2 = some (.xchg ⟨.rbx, 0⟩ .rax))
    (hcode3 : img.code 3 = some (.load .rdx ⟨.rbx, 0⟩))
    (hcode4 : img.code 4 = some (.jmp 4))
    (hcode5 : ∀ a, 5 ≤ a → img.code a = none)
    (hspd : hw.splitDetect = true) :
    ∀ {s0 : S.SState} {tr : S.STrace} {s1 : S.SState},
      S.SRun img S.genericOs hw s0 tr s1 → S.envSeq tr = [] → Port6State s0 →
      Port6State s1 := by
  intro s0 tr s1 hrun
  induction hrun with
  | nil s =>
      intro _ hstate
      exact hstate
  | cons hstep hrest ih =>
      rename_i s s' s'' e rest
      intro henv hstate
      have henv_rest : S.envSeq rest = [] := by
        have h := henv
        simp only [S.envSeq, List.filterMap_cons] at h
        cases e with
        | exec k rip => exact h
        | call k n args r ps => exact h
        | drain k p => exact h
        | flush k a => exact h
        | evict w => exact h
        | crash => cases h
        | fault a v => cases h
        | glitch k r v => cases h
        | spec k sc obs => exact h
        | outside party a v => cases h
        | outsideRead party a => exact h
        | sampled src v => exact h
        | trap k => exact h
        | flushDone k a => exact h
        | wait k => exact h
        | offer k n => exact h
      have hstate' : Port6State s' := by
        obtain ⟨thr, hthreads, hphase, hmem⟩ := hstate
        have hword60 : S.word 60 = 60 := rfl
        have hword7 : S.word 7 = 7 := rfl
        cases hstep with
        | exec hk hdone hblocked hcode henc hexec hbuf _ hsplit =>
            obtain ⟨rfl, rfl⟩ := inOut_thread_eq hthreads hk
            rcases hphase with ⟨hrip, hrbx, hraxe, hrdx, hbuf_t, hdone_t⟩ |
              ⟨hrip, hrbx, hraxe, hrdx, hbuf_t, hdone_t⟩ |
              ⟨hrip, hrbx, hraxe, hrdx, hbuf_t, hdone_t⟩ | ⟨hdone_t, hrip, hbuf_t⟩
            · rw [hrip, hcode0] at hcode
              cases hcode
              cases hexec
              refine ⟨(thr.set .rbx 60).next, inOut_threads_succ (fun j => rfl) hthreads,
                Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hmem⟩
              · show thr.rip + 1 = 1
                rw [hrip]
              · show (thr.set .rbx 60).reg .rbx = 60
                rw [set_reg, if_pos rfl, hword60]
              · show (thr.set .rbx 60).reg .rax = 0
                rw [set_reg_ne (show (S.GReg.rax) ≠ .rbx by intro h; cases h)]
                exact hraxe
              · show (thr.set .rbx 60).reg .rdx = 0
                rw [set_reg_ne (show (S.GReg.rdx) ≠ .rbx by intro h; cases h)]
                exact hrdx
              · show (thr.set .rbx 60).next.buf = []
                show thr.buf = []
                exact hbuf_t
              · show (thr.set .rbx 60).next.done = false
                show thr.done = false
                exact hdone_t
            · rw [hrip, hcode1] at hcode
              cases hcode
              cases hexec
              refine ⟨(thr.set .rax 7).next, inOut_threads_succ (fun j => rfl) hthreads,
                Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩), hmem⟩
              · show thr.rip + 1 = 2
                rw [hrip]
              · show (thr.set .rax 7).reg .rbx = 60
                rw [set_reg_ne (show (S.GReg.rbx) ≠ .rax by intro h; cases h)]
                exact hrbx
              · show (thr.set .rax 7).reg .rax = 7
                rw [set_reg, if_pos rfl, hword7]
              · show (thr.set .rax 7).reg .rdx = 0
                rw [set_reg_ne (show (S.GReg.rdx) ≠ .rax by intro h; cases h)]
                exact hrdx
              · show (thr.set .rax 7).next.buf = []
                show thr.buf = []
                exact hbuf_t
              · show (thr.set .rax 7).next.done = false
                show thr.done = false
                exact hdone_t
            · rw [hrip, hcode2] at hcode
              cases hcode
              have haddr : thr.addr ⟨.rbx, 0⟩ = 60 := by
                show S.word (thr.reg .rbx + 0) = 60
                rw [hrbx]
                rfl
              have hsc := hsplit ⟨.rbx, 0⟩ .rax (Or.inl rfl)
              rw [hspd, haddr] at hsc
              rcases hsc with h | h
              · cases h
              · omega
            · rw [hdone_t] at hdone
              cases hdone
        | drain hk hbuf =>
            obtain ⟨rfl, rfl⟩ := inOut_thread_eq hthreads hk
            rcases hphase with ⟨hrip, -, -, -, hbuf_t, -⟩ | ⟨hrip, -, -, -, hbuf_t, -⟩ |
              ⟨hrip, -, -, -, hbuf_t, -⟩ | ⟨-, hrip, hbuf_t⟩
            · rw [hbuf_t] at hbuf
              cases hbuf
            · rw [hbuf_t] at hbuf
              cases hbuf
            · rw [hbuf_t] at hbuf
              cases hbuf
            · rw [hbuf_t] at hbuf
              cases hbuf
        | call hk hdone hcode hstop hspawn hbuf hblocks hr hbytes hans =>
            obtain ⟨rfl, rfl⟩ := inOut_thread_eq hthreads hk
            rcases hphase with ⟨hrip, -, -, -, -, -⟩ | ⟨hrip, -, -, -, -, -⟩ |
              ⟨hrip, -, -, -, -, -⟩ | ⟨-, hrip, -⟩
            · rw [hrip, hcode0] at hcode
              cases hcode
            · rw [hrip, hcode1] at hcode
              cases hcode
            · rw [hrip, hcode2] at hcode
              cases hcode
            · rw [hrip, hcode2] at hcode
              cases hcode
        | flush hk hdone hblocked hcode henc =>
            obtain ⟨rfl, rfl⟩ := inOut_thread_eq hthreads hk
            rcases hphase with ⟨hrip, -, -, -, -, -⟩ | ⟨hrip, -, -, -, -, -⟩ |
              ⟨hrip, -, -, -, -, -⟩ | ⟨-, hrip, -⟩
            · rw [hrip, hcode0] at hcode
              cases hcode
            · rw [hrip, hcode1] at hcode
              cases hcode
            · rw [hrip, hcode2] at hcode
              cases hcode
            · rw [hrip, hcode2] at hcode
              cases hcode
        | evict =>
            exact ⟨thr, hthreads, hphase, hmem⟩
        | crash hcr =>
            exfalso
            have hmem : S.SEv.crash ∈ S.envSeq ((s, S.SEv.crash) :: rest) := by
              simp only [S.envSeq, List.mem_filterMap, List.mem_cons]
              exact ⟨(s, S.SEv.crash), Or.inl rfl, rfl⟩
            rw [henv] at hmem
            cases hmem
        | fault hf hv =>
            rename_i a v
            exfalso
            have hmem : S.SEv.fault a v ∈ S.envSeq ((s, S.SEv.fault a v) :: rest) := by
              simp only [S.envSeq, List.mem_filterMap, List.mem_cons]
              exact ⟨(s, S.SEv.fault a v), Or.inl rfl, rfl⟩
            rw [henv] at hmem
            cases hmem
        | glitch hcpu' hv hk hdone hblocked =>
            rename_i v r t k
            exfalso
            have hmem : S.SEv.glitch k r v ∈ S.envSeq ((s, S.SEv.glitch k r v) :: rest) := by
              simp only [S.envSeq, List.mem_filterMap, List.mem_cons]
              exact ⟨(s, S.SEv.glitch k r v), Or.inl rfl, rfl⟩
            rw [henv] at hmem
            cases hmem
        | spec hk hdone hblocked htrans =>
            exact ⟨thr, hthreads, hphase, hmem⟩
        | outside hv =>
            rename_i party a v
            exfalso
            have hmem : S.SEv.outside party a v ∈
                S.envSeq ((s, S.SEv.outside party a v) :: rest) := by
              simp only [S.envSeq, List.mem_filterMap, List.mem_cons]
              exact ⟨(s, S.SEv.outside party a v), Or.inl rfl, rfl⟩
            rw [henv] at hmem
            cases hmem
        | outsideRead =>
            exact ⟨thr, hthreads, hphase, hmem⟩
        | sampled hcond hrun' hv hcast =>
            exact ⟨thr, hthreads, hphase, hmem⟩
        | trap hk hdone hblocked hcode hnot =>
            obtain ⟨rfl, rfl⟩ := inOut_thread_eq hthreads hk
            rcases hphase with ⟨hrip, -, -, -, -, -⟩ | ⟨hrip, -, -, -, -, -⟩ |
              ⟨hrip, -, -, -, -, -⟩ | ⟨-, hrip, -⟩
            · rw [hrip, hcode0] at hcode
              cases hcode
            · rw [hrip, hcode1] at hcode
              cases hcode
            · rw [hrip, hcode2] at hcode
              cases hcode
            · rw [hrip, hcode2] at hcode
              cases hcode
        | flushDone hf =>
            exact ⟨thr, hthreads, hphase, hmem⟩
        | wait hk hdone hcode hblocks hblocked =>
            obtain ⟨rfl, rfl⟩ := inOut_thread_eq hthreads hk
            rcases hphase with ⟨hrip, -, -, -, -, -⟩ | ⟨hrip, -, -, -, -, -⟩ |
              ⟨hrip, -, -, -, -, -⟩ | ⟨-, hrip, -⟩
            · rw [hrip, hcode0] at hcode
              cases hcode
            · rw [hrip, hcode1] at hcode
              cases hcode
            · rw [hrip, hcode2] at hcode
              cases hcode
            · rw [hrip, hcode2] at hcode
              cases hcode
        | splitTrap hk hdone hblocked henc hsplitd hcode haddr =>
            obtain ⟨rfl, rfl⟩ := inOut_thread_eq hthreads hk
            rcases hphase with ⟨hrip, -, -, -, -, -⟩ | ⟨hrip, -, -, -, -, -⟩ |
              ⟨hrip, hrbx, hraxe, hrdx, hbuf_t, hdone_t⟩ | ⟨hdone_t, hrip, hbuf_t⟩
            · rw [hrip, hcode0] at hcode
              rcases hcode with h | h <;> cases h
            · rw [hrip, hcode1] at hcode
              rcases hcode with h | h <;> cases h
            · refine ⟨(⟨thr.rip, (fun q => if q = .rsp then thr.reg q else 0),
                  S.cmpFlags 0 0, [], true, thr.entry, thr.blocked⟩ : S.Thread),
                ?_, Or.inr (Or.inr (Or.inr ⟨rfl, ?_, rfl⟩)), ?_⟩
              · intro j
                by_cases hj : j = 0
                · subst hj
                  simp only [hthreads, Option.map_some, if_true]
                · simp only [hj, if_false]
                  have hj0 := hthreads j
                  simp only [if_neg hj] at hj0
                  simp only [hj0, Option.map_none]
              · show thr.rip = 2
                exact hrip
              · show S.read64 (S.drainAll 0 thr.buf s.mem s.stale).1 60 = 0
                rw [hbuf_t]
                exact hmem
            · rw [hdone_t] at hdone
              cases hdone
        | outsideOffer hk hdone hcode hblocks =>
            obtain ⟨rfl, rfl⟩ := inOut_thread_eq hthreads hk
            rcases hphase with ⟨hrip, -, -, -, -, -⟩ | ⟨hrip, -, -, -, -, -⟩ |
              ⟨hrip, -, -, -, -, -⟩ | ⟨-, hrip, -⟩
            · rw [hrip, hcode0] at hcode
              cases hcode
            · rw [hrip, hcode1] at hcode
              cases hcode
            · rw [hrip, hcode2] at hcode
              cases hcode
            · rw [hrip, hcode2] at hcode
              cases hcode
        | udTrap hk hdone hblocked hcode =>
            obtain ⟨rfl, rfl⟩ := inOut_thread_eq hthreads hk
            rcases hphase with ⟨hrip, -, -, -, -, -⟩ | ⟨hrip, -, -, -, -, -⟩ |
              ⟨hrip, -, -, -, -, -⟩ | ⟨hdone_t, hrip, hbuf_t⟩
            · rcases hcode with h | ⟨i, hi, henc⟩
              · rw [hrip, hcode0] at h
                cases h
              · rw [hrip, hcode0] at hi
                cases hi
                rw [show (S.SInstr.movRI .rbx 60).encodable = true from rfl] at henc
                cases henc
            · rcases hcode with h | ⟨i, hi, henc⟩
              · rw [hrip, hcode1] at h
                cases h
              · rw [hrip, hcode1] at hi
                cases hi
                rw [show (S.SInstr.movRI .rax 7).encodable = true from rfl] at henc
                cases henc
            · rcases hcode with h | ⟨i, hi, henc⟩
              · rw [hrip, hcode2] at h
                cases h
              · rw [hrip, hcode2] at hi
                cases hi
                rw [show (S.SInstr.xchg ⟨.rbx, 0⟩ .rax).encodable = true from rfl] at henc
                cases henc
            · rw [hdone_t] at hdone
              cases hdone
      exact ih henv_rest hstate'

/-- The start state satisfies the exchange-gadget invariant. -/
theorem port6_start : Port6State (S.SState.start S.genericOs) :=
  ⟨S.Thread.start S.genericOs.startRegs S.genericOs.startFlags,
    fun j => start_thread j,
    Or.inl ⟨thread_start_facts.1, start_reg .rbx, start_reg .rax, start_reg .rdx,
      thread_start_facts.2.2.2.1, thread_start_facts.2.1⟩, rfl⟩

/-- Every environment-free run of the exchange gadget on detecting hardware
    stays before (or trapped at) the exchange, with the word at `60` reading
    `0`. -/
theorem port6_inv {img : S.SImage} {hw : S.SHw}
    (hcode0 : img.code 0 = some (.movRI .rbx 60))
    (hcode1 : img.code 1 = some (.movRI .rax 7))
    (hcode2 : img.code 2 = some (.xchg ⟨.rbx, 0⟩ .rax))
    (hcode3 : img.code 3 = some (.load .rdx ⟨.rbx, 0⟩))
    (hcode4 : img.code 4 = some (.jmp 4))
    (hcode5 : ∀ a, 5 ≤ a → img.code a = none)
    (hspd : hw.splitDetect = true)
    {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun img S.genericOs hw (S.SState.start S.genericOs) tr s)
    (henv : S.envSeq tr = []) :
    Port6State s :=
  port6_preserve hcode0 hcode1 hcode2 hcode3 hcode4 hcode5 hspd hrun henv port6_start

end Gabbro.Core.Goal.M1.RefS
