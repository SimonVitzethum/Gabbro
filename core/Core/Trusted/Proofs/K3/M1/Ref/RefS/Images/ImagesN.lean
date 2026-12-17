module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Images.ImagesI

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `Portable` refuter (NV:235, index `6`): the locked exchange at a crossing
  address. Undetecting hardware executes it and the load reads `7`; detecting
  hardware traps instead, so no run there shows that load. This file holds
  the detecting-hardware invariant: the word at `60` always reads `0`.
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
      s0.stopping = [] → Port6State s1 ∧ s1.stopping = [] := by
  intro s0 tr s1 hrun
  induction hrun with
  | nil s =>
      intro _ hstate hstop
      exact ⟨hstate, hstop⟩
  | cons hstep hrest ih =>
      rename_i s s' s'' e rest
      intro henv hstate hstop0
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
        | stopNow j k => exact h
      have hstate' : Port6State s' ∧ s'.stopping = [] := by
        obtain ⟨thr, hthreads, hphase, hmem⟩ := hstate
        have hword60 : S.word 60 = 60 := rfl
        have hword7 : S.word 7 = 7 := rfl
        cases hstep with
        | exec hk hdone hblocked hcode henc hexec hbuf _ hsplit _ =>
            obtain ⟨rfl, rfl⟩ := inOut_thread_eq hthreads hk
            rcases hphase with ⟨hrip, hrbx, hraxe, hrdx, hbuf_t, hdone_t⟩ |
              ⟨hrip, hrbx, hraxe, hrdx, hbuf_t, hdone_t⟩ |
              ⟨hrip, hrbx, hraxe, hrdx, hbuf_t, hdone_t⟩ | ⟨hdone_t, hrip, hbuf_t⟩
            · rw [hrip, hcode0] at hcode
              cases hcode
              cases hexec
              refine ⟨⟨(thr.set .rbx 60).next, inOut_threads_succ (fun j => rfl) hthreads,
                Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩), hmem⟩, hstop0⟩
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
              refine ⟨⟨(thr.set .rax 7).next, inOut_threads_succ (fun j => rfl) hthreads,
                Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩)), hmem⟩, hstop0⟩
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
        | call hk hdone hcode hstop hspawn hbuf hblocks hr hbytes hans _ =>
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
        | flush hk hdone hblocked hcode henc _ =>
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
            exact ⟨⟨thr, hthreads, hphase, hmem⟩, hstop0⟩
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
        | glitch hcpu' hv hk hdone hblocked _ =>
            exfalso
            simp only [S.envSeq, List.filterMap_cons] at henv
            cases henv
        | spec hk hdone hblocked htrans _ =>
            exact ⟨⟨thr, hthreads, hphase, hmem⟩, hstop0⟩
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
            exact ⟨⟨thr, hthreads, hphase, hmem⟩, hstop0⟩
        | sampled hcond hrun' hv hcast =>
            exact ⟨⟨thr, hthreads, hphase, hmem⟩, hstop0⟩
        | trap hk hdone hblocked hcode hnot _ =>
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
            exact ⟨⟨thr, hthreads, hphase, hmem⟩, hstop0⟩
        | wait hk hdone hcode hblocks hblocked _ =>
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
        | splitTrap hk hdone hblocked henc hsplitd hcode haddr _ =>
            obtain ⟨rfl, rfl⟩ := inOut_thread_eq hthreads hk
            rcases hphase with ⟨hrip, -, -, -, -, -⟩ | ⟨hrip, -, -, -, -, -⟩ |
              ⟨hrip, hrbx, hraxe, hrdx, hbuf_t, hdone_t⟩ | ⟨hdone_t, hrip, hbuf_t⟩
            · rw [hrip, hcode0] at hcode
              rcases hcode with h | h <;> cases h
            · rw [hrip, hcode1] at hcode
              rcases hcode with h | h <;> cases h
            · refine ⟨⟨(⟨thr.rip, (fun q => if q = .rsp then thr.reg q else 0),
                  S.cmpFlags 0 0, [], true, thr.entry, thr.blocked⟩ : S.Thread),
                ?_, Or.inr (Or.inr (Or.inr ⟨rfl, ?_, rfl⟩)), ?_⟩, hstop0⟩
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
        | udTrap hk hdone hblocked hcode _ =>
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
        | stopNow _ _ hstopin _ =>
            rw [hstop0] at hstopin
            exact absurd hstopin List.not_mem_nil
      exact ih henv_rest hstate'.1 hstate'.2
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
  (port6_preserve hcode0 hcode1 hcode2 hcode3 hcode4 hcode5 hspd hrun henv port6_start
    rfl).1
/-- The concrete run on undetecting hardware: the exchange executes, and the
    load reads the exchanged word `7` at `60`, recorded at context `0`. -/
theorem port6_concrete {img : S.SImage}
    (hcode0 : img.code 0 = some (.movRI .rbx 60))
    (hcode1 : img.code 1 = some (.movRI .rax 7))
    (hcode2 : img.code 2 = some (.xchg ⟨.rbx, 0⟩ .rax))
    (hcode3 : img.code 3 = some (.load .rdx ⟨.rbx, 0⟩))
    (hann : ∀ a, img.ann a = none)
    (hctx0 : img.decl.ctxOf 0 = some 0)
    {hw : S.SHw} (hspd : hw.splitDetect = false) :
    ∃ tr, S.Runs img S.genericOs hw tr ∧ S.envSeq tr = [] ∧
      (none, 60, [], 7, []) ∈ S.behaviour img tr 0 := by
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have hstep0 : S.SStep img.code S.genericOs hw (S.SState.start S.genericOs) (.exec 0 0)
      (execSucc (S.SState.start S.genericOs) 0 (t0.set .rbx 60).next
        (S.SState.start S.genericOs).mem) :=
    step_movRI ht0 thread_start_facts.2.1 thread_start_facts.2.2.1 (by
      show img.code t0.rip = some (.movRI .rbx 60)
      rw [show t0.rip = 0 from rfl]
      exact hcode0) (by omega)
      (fun m hm => by
        have hb : ((t0.set .rbx 60).next).buf = [] := rfl
        rw [hb]
        simp only [List.length_nil]
        omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t1 : S.Thread := (t0.set .rbx 60).next with ht1def
  set s1 := execSucc (S.SState.start S.genericOs) 0 t1 (S.SState.start S.genericOs).mem
    with hs1def
  have ht1 : s1.threads 0 = some t1 := by
    rw [hs1def, execSucc_threads]
    simp only [↓reduceIte]
  have ht1rip : t1.rip = 1 := rfl
  have ht1rbx : t1.reg .rbx = 60 := rfl
  have ht1done : t1.done = false := thread_start_facts.2.1
  have ht1blocked : t1.blocked = false := thread_start_facts.2.2.1
  have ht1buf : t1.buf = [] := rfl
  have hstep1 : S.SStep img.code S.genericOs hw s1 (.exec 0 1)
      (execSucc s1 0 (t1.set .rax 7).next s1.mem) :=
    step_movRI ht1 ht1done ht1blocked (by rw [ht1rip]; exact hcode1) (by omega)
      (fun m hm => by
        have hb : ((t1.set .rax 7).next).buf = [] := rfl
        rw [hb]
        simp only [List.length_nil]
        omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t2 : S.Thread := (t1.set .rax 7).next with ht2def
  set s2 := execSucc s1 0 t2 s1.mem with hs2def
  have ht2 : s2.threads 0 = some t2 := by
    rw [hs2def, execSucc_threads]
    simp only [↓reduceIte]
  have ht2rip : t2.rip = 2 := rfl
  have ht2rbx : t2.reg .rbx = 60 := rfl
  have ht2rax : t2.reg .rax = 7 := rfl
  have ht2done : t2.done = false := ht1done
  have ht2blocked : t2.blocked = false := ht1blocked
  have ht2buf : t2.buf = [] := rfl
  have ht2addr : t2.addr ⟨.rbx, 0⟩ = 60 := rfl
  set t3 : S.Thread := (t2.set .rax (S.read64 s2.mem (t2.addr ⟨.rbx, 0⟩))).next with ht3def
  set s3 : S.SState := ⟨fun j => if j = 0 then some t3 else s2.threads j,
    S.write64 s2.mem (t2.addr ⟨.rbx, 0⟩) (t2.reg .rax), s2.durable,
    (match S.SInstr.xchg ⟨.rbx, 0⟩ .rax with
    | .xchg o _ | .cmpxchg o _ =>
      (S.wordsOf (t2.addr o) 8).map (fun w => (some 0, w, S.read64 s2.mem w, [])) ++ s2.stale
    | .lfence => s2.stale.map fun e => (e.1, e.2.1, e.2.2.1, 0 :: e.2.2.2)
    | _ => s2.stale), s2.starts, s2.quot, s2.flushing, s2.mapped, s2.offer, s2.hist, s2.stopping⟩ with hs3def
  have ht3 : s3.threads 0 = some t3 := by
    rw [hs3def]
    simp only [↓reduceIte]
  have ht3rip : t3.rip = 3 := rfl
  have ht3rbx : t3.reg .rbx = 60 := rfl
  have ht3addr : t3.addr ⟨.rbx, 0⟩ = 60 := rfl
  have ht3done : t3.done = false := ht2done
  have ht3blocked : t3.blocked = false := ht2blocked
  have ht3buf : t3.buf = [] := rfl
  have ht3entry : t3.entry = 0 := thread_start_facts.2.2.2.2
  have hstep2 : S.SStep img.code S.genericOs hw s2 (.exec 0 2) s3 :=
    S.SStep.exec ht2 ht2done ht2blocked (by rw [ht2rip]; exact hcode2) rfl
      (S.Exec.xchg ⟨.rbx, 0⟩ .rax ht2buf)
      (fun m hm => by
        have hb : ((t2.set .rax (S.read64 s2.mem (t2.addr ⟨.rbx, 0⟩))).next).buf = [] := rfl
        rw [hb]
        simp only [List.length_nil]
        omega)
      (fun h => by cases h)
      (fun o r _ => Or.inl hspd) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  have hmem7 : S.read64 s3.mem 60 = 7 := by
    show S.read64 (S.write64 s2.mem (t2.addr ⟨.rbx, 0⟩) (t2.reg .rax)) 60 = 7
    rw [ht2addr, ht2rax]
    have e0 : (7 / 256 ^ 0 % 256 % 256 * 256 ^ 0) = 7 := rfl; have e1 : (7 / 256 ^ 1 % 256 % 256 * 256 ^ 1) = 0 := rfl
    have e2 : (7 / 256 ^ 2 % 256 % 256 * 256 ^ 2) = 0 := rfl; have e3 : (7 / 256 ^ 3 % 256 % 256 * 256 ^ 3) = 0 := rfl
    have e4 : (7 / 256 ^ 4 % 256 % 256 * 256 ^ 4) = 0 := rfl; have e5 : (7 / 256 ^ 5 % 256 % 256 * 256 ^ 5) = 0 := rfl
    have e6 : (7 / 256 ^ 6 % 256 % 256 * 256 ^ 6) = 0 := rfl; have e7 : (7 / 256 ^ 7 % 256 % 256 * 256 ^ 7) = 0 := rfl
    simp only [S.read64, S.write64, List.range_succ, List.range_zero, List.map_append,
      List.sum_append, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.add_sub_cancel,
      if_pos (show (60 ≤ 60 ∧ 60 < 68) by omega),
      if_pos (show (60 ≤ 61 ∧ 61 < 68) by omega),
      if_pos (show (60 ≤ 62 ∧ 62 < 68) by omega),
      if_pos (show (60 ≤ 63 ∧ 63 < 68) by omega),
      if_pos (show (60 ≤ 64 ∧ 64 < 68) by omega),
      if_pos (show (60 ≤ 65 ∧ 65 < 68) by omega),
      if_pos (show (60 ≤ 66 ∧ 66 < 68) by omega),
      if_pos (show (60 ≤ 67 ∧ 67 < 68) by omega), e0, e1, e2, e3, e4, e5, e6, e7]
    try rfl
  have hval3 : S.read64 (t3.view s3.mem) (t3.addr ⟨.rbx, 0⟩) = 7 := by
    have hview : t3.view s3.mem = s3.mem := by
      simp only [S.Thread.view, ht3buf, List.foldl_nil]
    rw [hview, ht3addr]
    exact hmem7
  have hstep3 : S.SStep img.code S.genericOs hw s3 (.exec 0 3)
      (execSucc s3 0 (t3.set .rdx (S.read64 (t3.view s3.mem) (t3.addr ⟨.rbx, 0⟩))).next
        s3.mem) :=
    step_load ht3 ht3done ht3blocked (by rw [ht3rip]; exact hcode3) rfl
      (fun m hm => by
        have hb : ((t3.set .rdx (S.read64 (t3.view s3.mem) (t3.addr ⟨.rbx, 0⟩))).next).buf =
            [] := rfl
        rw [hb]
        simp only [List.length_nil]
        omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t4 : S.Thread :=
    (t3.set .rdx (S.read64 (t3.view s3.mem) (t3.addr ⟨.rbx, 0⟩))).next with ht4def
  set s4 := execSucc s3 0 t4 s3.mem with hs4def
  set tr : S.STrace := [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, S.SEv.exec 0 1),
    (s2, S.SEv.exec 0 2), (s3, S.SEv.exec 0 3)] with htrdef
  have hrun : S.SRun img S.genericOs hw (S.SState.start S.genericOs) tr s4 :=
    S.SRun.cons hstep0 (S.SRun.cons hstep1 (S.SRun.cons hstep2
      (S.SRun.cons hstep3 (S.SRun.nil _))))
  have hruns : S.Runs img S.genericOs hw tr :=
    ⟨⟨s4, hrun⟩, outsideKeeps_none (fun p hp => by
      rw [htrdef] at hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        exact ⟨fun party a v hv => S.SEv.noConfusion hv,
          fun party a hv => S.SEv.noConfusion hv⟩)⟩
  have henv : S.envSeq tr = [] := by
    rw [htrdef]
    rfl
  have htr3 : tr[3]? = some (s3, S.SEv.exec 0 3) := rfl
  have hop3 : tr.op img 3 = none := by
    have hann3 : img.ann 3 = none := hann 3
    simp only [S.STrace.op, htr3, ht3, ht3rip, hann3, Option.bind_some, Option.bind_none,
      Option.map_none]
  have hthread3 : tr.thread 3 = some 0 := by
    simp only [S.STrace.thread, htr3, Option.bind_some]
  have hctx3 : tr.ctx img 3 0 = some 0 := by
    have hta : tr.threadAt 3 0 = some t3 := by
      show (tr[3]?).bind (fun p => p.1.threads 0) = some t3
      rw [htr3]
      exact ht3
    show (tr.threadAt 3 0).bind (fun t => img.decl.ctxOf t.entry) = some 0
    rw [hta]
    simp only [Option.bind_some, ht3entry, hctx0]
  have hrec : (none, 60, [], 7, []) ∈ S.behaviour img tr 0 := by
    have hlen3 : 3 < tr.length := by
      rw [htrdef]
      simp only [List.length_cons, List.length_nil]
      omega
    have hval3' : S.read64 (t3.view s3.mem) 60 = 7 := by
      rw [← ht3addr]
      exact hval3
    simp only [S.behaviour, List.mem_filterMap, List.mem_range]
    refine ⟨3, hlen3, ?_⟩
    simp only [hthread3, hctx3, ↓reduceIte]
    simp only [S.stepRecord, htr3, ht3, hcode3, hop3, ht3addr, hval3']
  exact ⟨tr, hruns, henv, hrec⟩
end Gabbro.Core.Goal.M1.RefS
