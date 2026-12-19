module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Images.ImagesG2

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
  that received `1`. The `exec`, `drain` and `call` cases of the step invariant
  are factored into `ImagesG2`; this file dispatches over every step kind.
-/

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
      S.SStep img.code S.genericOs hw s e s' → InOutState s seen → s.stopping = [] →
      (∃ seen', InOutState s' seen' ∧
        (∀ r args ps, e = S.SEv.call 0 0 args r ps →
          seen' = some r ∧ seen = none ∧ ps = [] ∧ args.getD 0 0 = 0) ∧
        (∀ args r ps, e = S.SEv.call 0 1 args r ps →
          ∃ r', seen = some r' ∧ args.getD 2 0 = S.word r') ∧
        (∀ k args r ps, e = S.SEv.call k 1 args r ps → k = 0) ∧
        (∀ r', seen' = some r' → seen = some r' ∨
          (seen = none ∧ ∃ args ps, e = S.SEv.call 0 0 args r' ps ∧ ps = [] ∧
            args.getD 0 0 = 0))) ∧ s'.stopping = [] := by
  intro s e s' seen hstep hstate hstop0
  obtain ⟨thr, hthreads, hphase⟩ := hstate
  cases hstep with
  | exec hk hdone hblocked hcode henc hexec hbuf _ _ _ =>
      exact ⟨inOut_step_exec hcode0 hcode1 hcode2 hcode3 hcode4 hcode5 hk hcode hexec
        (fun j => rfl) ⟨thr, hthreads, hphase⟩, hstop0⟩
  | drain hk hbuf =>
      exact ⟨inOut_step_drain hk hbuf (fun j => rfl) ⟨thr, hthreads, hphase⟩, hstop0⟩
  | call hk hdone hcode hstop hspawn hbuf hblocks hr hbytes hans _ =>
      obtain ⟨rfl, rfl⟩ := inOut_thread_eq hthreads hk
      have hstoppednone : s.stopped S.genericOs 0 thr = none := by
        show (match S.genericOs.stops (thr.reg .rax) thr.args with
          | some j => if j = 0 then none else if decide (j ∈ List.map Prod.fst s.stopping) then none else (s.threads j).bind fun u => if u.done then none else some (j, u)
          | none => none) = none
        by_cases h8 : thr.reg .rax = 8
        · have hst8 : S.genericOs.stops (thr.reg .rax) thr.args =
            some (thr.args.getD 0 0) := by
            show (if thr.reg .rax = 8 then some (thr.args.getD 0 0) else none) =
              some (thr.args.getD 0 0)
            rw [if_pos h8]
          rw [hst8]
          by_cases hj : thr.args.getD 0 0 = 0
          · simp only [hj, ↓reduceIte]
          · simp only [hj, ↓reduceIte, hthreads (thr.args.getD 0 0), if_neg hj, hstop0, List.map_nil, show decide (thr.args.getD 0 0 ∈ ([] : List Nat)) = false from rfl, Bool.false_eq_true, if_false, Option.bind_none]
        · have hst8 : S.genericOs.stops (thr.reg .rax) thr.args = none := by
            show (if thr.reg .rax = 8 then some (thr.args.getD 0 0) else none) = none
            rw [if_neg h8]
          rw [hst8]
      refine ⟨?_, ?_⟩
      · exact inOut_step_call hcode0 hcode2 hcode3 hcode5 hk hcode hblocks hr hans
          ⟨thr, hthreads, hphase⟩
      · show (match s.stopped S.genericOs 0 thr with
          | some (j, _) => (j, 0) :: s.stopping | none => s.stopping) = []
        rw [hstoppednone, hstop0]
  | flush hk hdone hblocked hcode henc _ =>
      obtain ⟨rfl, rfl⟩ := inOut_thread_eq hthreads hk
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
      refine ⟨⟨seen, ⟨thr, hthreads, hphase⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro r args ps heq
        cases heq
      · intro args r ps heq
        cases heq
      · intro k' args r ps heq
        cases heq
      · intro r'' h
        exact Or.inl h
      · exact hstop0
  | crash hcr =>
      rw [hcrashes] at hcr
      cases hcr
  | fault hf hv =>
      rw [hfaults] at hf
      cases hf
  | glitch hcpu' hv hk hdone hblocked _ =>
      rw [hcpu] at hcpu'
      cases hcpu'
  | spec hk hdone hblocked htrans _ =>
      refine ⟨⟨seen, ⟨thr, hthreads, hphase⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro r args ps heq
        cases heq
      · intro args r ps heq
        cases heq
      · intro k' args r ps heq
        cases heq
      · intro r'' h
        exact Or.inl h
      · exact hstop0
  | outside hv =>
      refine ⟨⟨seen, ⟨thr, hthreads, hphase⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro r args ps heq
        cases heq
      · intro args r ps heq
        cases heq
      · intro k' args r ps heq
        cases heq
      · intro r'' h
        exact Or.inl h
      · exact hstop0
  | outsideRead =>
      refine ⟨⟨seen, ⟨thr, hthreads, hphase⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro r args ps heq
        cases heq
      · intro args r ps heq
        cases heq
      · intro k' args r ps heq
        cases heq
      · intro r'' h
        exact Or.inl h
      · exact hstop0
  | sampled hcond hrun' hv hcast =>
      exfalso
      rw [hsamp, hspec] at hcond
      rcases hcond with h | h
      · cases h
      · cases h.1
  | trap hk hdone hblocked hcode hnot _ =>
      obtain ⟨rfl, rfl⟩ := inOut_thread_eq hthreads hk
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
      refine ⟨⟨seen, ⟨thr, hthreads, hphase⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro r args ps heq
        cases heq
      · intro args r ps heq
        cases heq
      · intro k' args r ps heq
        cases heq
      · intro r'' h
        exact Or.inl h
      · exact hstop0
  | wait hk hdone hcode hblocks hblocked _ =>
      obtain ⟨rfl, rfl⟩ := inOut_thread_eq hthreads hk
      rcases hphase with ⟨hrip, hraxe, hrdx, hrdi, hblocked_t, hbuf_t, hseen⟩ |
        ⟨hrip, hraxe, hrdx, hrdi, hblocked_t, hbuf_t, hseen⟩ |
        ⟨hrip, -, -, -, hblocked_t, -, -⟩ |
        ⟨r', hrb, hrip, -, -, -, -, -, -⟩ | ⟨r', hrb, hrip, -, -, -, -, -, -⟩ |
        ⟨r', hrb, hrip, hraxe, -, -, -, -, hseen⟩ | ⟨r', hrb, hrip, hseen⟩
      · rw [hrip, hcode0] at hcode
        cases hcode
      · rw [hrip, hcode1] at hcode
        cases hcode
        refine ⟨⟨none, ⟨{ thr with blocked := true }, ?_,
          Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
        · exact inOut_threads_succ (fun j => rfl) hthreads
        · exact hrip
        · exact hraxe
        · exact hrdx
        · exact hrdi
        · rfl
        · exact hbuf_t
        · rfl
        · intro r args ps heq
          cases heq
        · intro args r ps heq
          cases heq
        · intro k' args r ps heq
          cases heq
        · intro r'' h
          cases h
        · exact hstop0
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
  | splitTrap hk hdone hblocked henc hsplit hcode haddr _ =>
      obtain ⟨rfl, rfl⟩ := inOut_thread_eq hthreads hk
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
  | outsideOffer hk hdone hcode hblocks _ =>
      obtain ⟨rfl, rfl⟩ := inOut_thread_eq hthreads hk
      rcases hphase with ⟨hrip, hraxe, hrdx, hrdi, hblocked_t, hbuf_t, hseen⟩ |
        ⟨hrip, hraxe, hrdx, hrdi, hblocked_t, hbuf_t, hseen⟩ |
        ⟨hrip, hraxe, hrdx, hrdi, hblocked_t, hbuf_t, hseen⟩ |
        ⟨r', hrb, hrip, -, -, -, -, -, -⟩ | ⟨r', hrb, hrip, -, -, -, -, -, -⟩ |
        ⟨r', hrb, hrip, hraxe, -, -, -, -, hseen⟩ | ⟨r', hrb, hrip, hseen⟩
      · rw [hrip, hcode0] at hcode
        cases hcode
      · refine ⟨⟨none, ⟨thr, hthreads,
          Or.inr (Or.inl ⟨hrip, hraxe, hrdx, hrdi, hblocked_t, hbuf_t, rfl⟩)⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
        · intro r args ps heq
          cases heq
        · intro args r ps heq
          cases heq
        · intro k' args r ps heq
          cases heq
        · intro r'' h
          cases h
        · exact hstop0
      · refine ⟨⟨none, ⟨thr, hthreads, Or.inr (Or.inr (Or.inl ⟨hrip, hraxe, hrdx, hrdi, hblocked_t, hbuf_t,
        rfl⟩))⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
        · intro r args ps heq
          cases heq
        · intro args r ps heq
          cases heq
        · intro k' args r ps heq
          cases heq
        · intro r'' h
          cases h
        · exact hstop0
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
  | udTrap hk hdone hblocked hcode _ =>
      obtain ⟨rfl, rfl⟩ := inOut_thread_eq hthreads hk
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
        refine ⟨⟨some r', ⟨(⟨thr.rip, (fun q => if q = .rsp then thr.reg q else 0),
            S.cmpFlags 0 0, [], true, thr.entry, thr.blocked⟩ : S.Thread), ?_,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r', hrb, ?_, rfl⟩)))))⟩, ?_, ?_, ?_, ?_⟩,
          ?_⟩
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
        · exact rfl
  | stopNow _ _ hstopin _ =>
      rw [hstop0] at hstopin
      exact absurd hstopin List.not_mem_nil

end Gabbro.Core.Goal.M1.RefS
