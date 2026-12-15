module

public import Core.Trusted.Proofs.K3.M1.RefS.Images.ImagesG

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  The input-to-output gadget invariant over arbitrary runs, its concrete run, and
  the `Secure` refuters (NV:235, indices `0` and `1`).
-/

/-- The gadget invariant over a whole run: the phase at the end, the payload of
    every output call is the seen input answer, and a seen answer was either seen
    before the run or received at an input call inside it. -/
theorem inOut_inv {img : S.SImage} {hw : S.SHw}
    (hcode0 : img.code 0 = some (.movRI .rax 0))
    (hcode1 : img.code 1 = some .syscall)
    (hcode2 : img.code 2 = some (.movRR .rdx .rax))
    (hcode3 : img.code 3 = some (.movRI .rax 1))
    (hcode4 : img.code 4 = some .syscall)
    (hcode5 : ∀ a, 5 ≤ a → img.code a = none)
    (hcrashes : hw.crashes = false) (hfaults : hw.faults = false)
    (hcpu : hw.cpuFaults = false) (hsamp : hw.sampling = false)
    (hspec : hw.specFollowsCode = true) :
    ∀ {s0 : S.SState} {tr : S.STrace} {s : S.SState} {seen : Option Nat},
      S.SRun img S.genericOs hw s0 tr s → InOutState s0 seen →
      ∃ seen', InOutState s seen' ∧
        (∀ (i : Nat) st k args r ps, tr[i]? = some (st, S.SEv.call k 1 args r ps) →
          k = 0 ∧ ∃ r', args.getD 2 0 = S.word r' ∧
            (seen = some r' ∨ ∃ (i' : Nat) (st' : S.SState) (args' : List Nat), i' < i ∧
              tr[i']? = some (st', S.SEv.call 0 0 args' r' []) ∧ args'.getD 0 0 = 0)) ∧
        (∀ r', seen' = some r' →
          seen = some r' ∨ ∃ (i' : Nat) (st' : S.SState) (args' : List Nat),
            tr[i']? = some (st', S.SEv.call 0 0 args' r' []) ∧ args'.getD 0 0 = 0) := by
  intro s0 tr s seen hrun
  induction hrun generalizing seen with
  | nil s =>
      intro hstate
      refine ⟨seen, hstate, ?_, fun r' h => Or.inl h⟩
      intro i st k args r ps hi
      simp only [List.getElem?_nil] at hi
      cases hi
  | cons hstep hrest ih =>
      rename_i s s' s'' e rest
      intro hstate
      obtain ⟨thr0, hthreads0, hphase0⟩ := hstate
      have hres := inOut_step hcode0 hcode1 hcode2 hcode3 hcode4 hcode5 hcrashes hfaults hcpu
        hsamp hspec hstep ⟨thr0, hthreads0, hphase0⟩
      obtain ⟨seen1, hstate1⟩ := hres
      have hfact1 : ∀ r args ps, e = S.SEv.call 0 0 args r ps →
          seen1 = some r ∧ seen = none ∧ ps = [] ∧ args.getD 0 0 = 0 := hstate1.2.1
      have hfact2 : ∀ args r ps, e = S.SEv.call 0 1 args r ps →
          ∃ r', seen = some r' ∧ args.getD 2 0 = S.word r' := hstate1.2.2.1
      have hlink : ∀ r', seen1 = some r' → seen = some r' ∨
          (seen = none ∧ ∃ args ps, e = S.SEv.call 0 0 args r' ps ∧ ps = [] ∧
            args.getD 0 0 = 0) := hstate1.2.2.2
      have hstate1' : InOutState s' seen1 := hstate1.1
      have hres' := ih hstate1'
      obtain ⟨seen', hstate'⟩ := hres'
      have hfactout := hstate'.2.1
      have hlink' := hstate'.2.2
      have hstate'' : InOutState s'' seen' := hstate'.1
      refine ⟨seen', hstate'', ?_, ?_⟩
      · intro i st k args r ps hi
        cases i with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
            obtain ⟨rfl, rfl⟩ := hi
            have hk0 : k = 0 := by
              generalize hstep_ev : S.SEv.call k 1 args r ps = ev
              cases hstep with
              | call hk hdone hcode hstop hspawn hbuf hblocks hr hbytes hans =>
                  simp only [S.SEv.call.injEq] at hstep_ev
                  obtain ⟨rfl, -, -, -, -⟩ := hstep_ev
                  rw [hthreads0 k] at hk
                  by_cases hk0 : k = 0
                  · exact hk0
                  · simp only [if_neg hk0] at hk
                    cases hk
              | exec hk hdone hblocked hcode henc hexec hbuf _ _ => cases hstep_ev
              | drain hk hbuf => cases hstep_ev
              | flush hk hdone hblocked hcode henc => cases hstep_ev
              | evict => cases hstep_ev
              | crash hcr => cases hstep_ev
              | fault hf hv => cases hstep_ev
              | glitch hcpu' hv hk hdone hblocked => cases hstep_ev
              | spec hk hdone hblocked htrans => cases hstep_ev
              | outside hv => cases hstep_ev
              | outsideRead => cases hstep_ev
              | sampled hcond hrun' hv hcast => cases hstep_ev
              | trap hk hdone hblocked hcode hnot => cases hstep_ev
              | flushDone hf => cases hstep_ev
              | wait hk hdone hcode hblocks hblocked => cases hstep_ev
              | splitTrap hk hdone hblocked henc hsplit hcode haddr => cases hstep_ev
              | outsideOffer hk hdone hcode hblocks => cases hstep_ev
              | udTrap hk hdone hblocked hcode => cases hstep_ev
            subst hk0
            obtain ⟨r', hseenr', hget⟩ := hfact2 args r ps rfl
            exact ⟨rfl, r', hget, Or.inl hseenr'⟩
        | succ i =>
            simp only [List.getElem?_cons_succ] at hi
            obtain ⟨hk0, r', hget, hdisj⟩ := hfactout i st k args r ps hi
            refine ⟨hk0, r', hget, ?_⟩
            rcases hdisj with hseen1 | ⟨i', st', args', hi'lt, hi'eq, hget0⟩
            · rcases hlink r' hseen1 with hseen | ⟨-, args', ps', heq, hps, hget0⟩
              · exact Or.inl hseen
              · refine Or.inr ⟨0, s, args', Nat.zero_lt_succ i, ?_, hget0⟩
                subst hps
                simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq]
                exact ⟨trivial, heq⟩
            · refine Or.inr ⟨i' + 1, st', args', by omega, ?_, hget0⟩
              simp only [List.getElem?_cons_succ]
              exact hi'eq
      · intro r'' hseen'
        rcases hlink' r'' hseen' with hseen1 | ⟨i', st', args', hi'eq, hget0⟩
        · rcases hlink r'' hseen1 with hseen | ⟨-, args', ps', heq, hps, hget0⟩
          · exact Or.inl hseen
          · refine Or.inr ⟨0, s, args', ?_, hget0⟩
            subst hps
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq]
            exact ⟨trivial, heq⟩
        · refine Or.inr ⟨i' + 1, st', args', ?_, hget0⟩
          simp only [List.getElem?_cons_succ]
          exact hi'eq

/-- An input call step whose question is `0` at level `0` contributes its answer
    to the low inputs. -/
theorem inputs_mem_of_call {img : S.SImage} (hio : img.io = S.genericContract.io)
    (hqlabel : img.decl.qlabel 0 = 1) {tr : S.STrace} {i : Nat} {st : S.SState}
    {args : List Nat} {r : Nat} {ps : List S.Pending}
    (hi : tr[i]? = some (st, S.SEv.call 0 0 args r ps)) (hargs0 : args.getD 0 0 = 0) :
    (0, r, ps) ∈ S.inputs img false 0 tr := by
  have hlen : i < tr.length := (List.getElem?_eq_some_iff.mp hi).1
  apply List.mem_filterMap.mpr
  refine ⟨i, List.mem_range.mpr hlen, ?_⟩
  show (match tr[i]? with
    | some (_, S.SEv.call _ n args r ps) => match img.io.input n args with
      | some q => if decide (img.decl.qlabel q &&& 0 = img.decl.qlabel q) = false then
          some (q, r, ps) else none
      | none => none
    | _ => none) = some (0, r, ps)
  rw [hi, hio]
  simp only [S.genericContract, hargs0, hqlabel, if_true]
  rw [if_pos (show decide (1 &&& 0 = 1) = false from rfl)]

/-- A microarchitectural observation is never an output observation. -/
theorem ofMicro_ne_out {t a b c ch q v tt : Nat} {bs' : List Nat} :
    S.SObs.ofMicro t (a, b, c) ≠ S.SObs.out ch q v bs' tt := by
  intro h
  simp only [S.SObs.ofMicro] at h
  split at h <;> cases h

/-- An output observation in a run comes from an output call step whose payload
    argument is the observed value (the released branch, which writes `0`, is
    excluded by hypothesis). -/
theorem observations_out {img : S.SImage} {hw : S.SHw}
    (hio : img.io = S.genericContract.io) {tr : S.STrace} {v : Nat} {b : List Nat}
    {t : Nat} (hrel : ∀ i, tr.op img i ≠ some S.SOpV.released)
    (h : S.SObs.out 0 0 v b t ∈ S.observations img hw 0 tr) :
    ∃ (i : Nat) (st : S.SState) (k : Nat) (args : List Nat) (r : Nat)
      (ps : List S.Pending), tr[i]? = some (st, S.SEv.call k 1 args r ps) ∧
      args.getD 2 0 = v := by
  simp only [S.observations, List.mem_flatMap, List.mem_range, List.mem_append] at h
  obtain ⟨i, -, hobs⟩ := h
  rcases hobs with h | h | h | h | h | h | h
  · cases htr : tr[i]? with
    | none =>
        simp only [htr] at h
        cases h
    | some x =>
        obtain ⟨st, e⟩ := x
        cases e with
        | call k n args r ps =>
            rw [htr, hio] at h
            by_cases hn : n = 1
            · subst hn
              simp only [S.genericContract] at h
              by_cases hch : args.getD 0 0 &&& 0 = args.getD 0 0
              · by_cases hop : tr.op img i = some S.SOpV.released ∧
                    ∃ c, tr.ctx img i k = some c ∧
                      img.decl.release c (args.getD 0 0) = true
                · exact absurd hop.1 (hrel i)
                · simp only [hch, hop, if_true, if_false, List.mem_singleton,
                    S.SObs.out.injEq] at h
                  exact ⟨i, st, k, args, r, ps, htr, h.2.2.1.symm⟩
              · simp only [hch, if_false, List.mem_nil_iff] at h
                cases h
            · have hout : img.io.output n args = none := by
                rw [hio]
                simp only [S.genericContract]
                rw [if_neg hn]
              rw [hout] at h
              rcases hinput : img.io.input n args with _ | q
              · simp only [hinput] at h
                cases h
              · simp only [hinput, List.mem_singleton] at h
                cases h
        | exec k rip =>
            rcases hthreads : st.threads k with _ | t' <;>
              rcases hcode : img.code rip with _ | ins <;>
              cases ins <;>
              rcases hdom : tr.domainAt img k i with _ | d <;>
              simp only [htr, hthreads, hcode, hdom] at h
            all_goals
              (try split at h) <;> simp only [List.mem_singleton, List.mem_nil_iff] at h <;>
                cases h
        | drain k p => simp only [htr] at h; cases h
        | flush k a => simp only [htr] at h; cases h
        | evict w => simp only [htr] at h; cases h
        | crash => simp only [htr] at h; cases h
        | fault a v => simp only [htr] at h; cases h
        | glitch k r v => simp only [htr] at h; cases h
        | spec k sc obs => simp only [htr] at h; cases h
        | outside party a v => simp only [htr] at h; cases h
        | outsideRead party a => simp only [htr] at h; cases h
        | sampled src v => simp only [htr] at h; cases h
        | trap k => simp only [htr] at h; cases h
        | flushDone k a => simp only [htr] at h; cases h
        | wait k => simp only [htr] at h; cases h
        | offer k n => simp only [htr] at h; cases h
  · rcases hacc : tr.access img i with _ | a <;> simp only [hacc] at h
    · cases h
    · split at h <;> simp only [List.mem_singleton, List.mem_nil_iff] at h <;> cases h
  · cases htr : tr[i]? with
    | none =>
        simp only [htr] at h
        cases h
    | some x =>
        obtain ⟨st, e⟩ := x
        cases e with
        | call k n args r ps =>
            simp only [htr, List.mem_filterMap] at h
            obtain ⟨p, -, hp⟩ := h
            by_cases hc : (S.sharedView img 0 tr i).any
                (fun q => decide (q.1 < p.addr + p.bytes.length ∧ p.addr < q.1 + q.2)) = true
            · rw [if_pos hc] at hp
              cases hp
            · rw [if_neg hc] at hp
              cases hp
        | exec k rip => simp only [htr] at h; cases h
        | drain k p => simp only [htr] at h; cases h
        | flush k a => simp only [htr] at h; cases h
        | evict w => simp only [htr] at h; cases h
        | crash => simp only [htr] at h; cases h
        | fault a v => simp only [htr] at h; cases h
        | glitch k r v => simp only [htr] at h; cases h
        | spec k sc obs => simp only [htr] at h; cases h
        | outside party a v => simp only [htr] at h; cases h
        | outsideRead party a => simp only [htr] at h; cases h
        | sampled src v => simp only [htr] at h; cases h
        | trap k => simp only [htr] at h; cases h
        | flushDone k a => simp only [htr] at h; cases h
        | wait k => simp only [htr] at h; cases h
        | offer k n => simp only [htr] at h; cases h
  · cases htr : tr[i]? with
    | none =>
        simp only [htr] at h
        cases h
    | some x =>
        obtain ⟨st, e⟩ := x
        cases e with
        | call k n args r ps =>
            rcases hgrants : img.io.grants n args with _ | ⟨party, base, size, w⟩
            · simp only [htr, hgrants] at h
              cases h
            · simp only [htr, hgrants] at h
              by_cases hc : S.partyWithin img 0 party = true
              · rw [if_pos hc] at h
                simp only [List.mem_cons, List.mem_map] at h
                rcases h with h | ⟨o, -, h⟩
                · cases h
                · cases h
              · rw [if_neg hc] at h
                cases h
        | exec k rip => simp only [htr] at h; cases h
        | drain k p => simp only [htr] at h; cases h
        | flush k a => simp only [htr] at h; cases h
        | evict w => simp only [htr] at h; cases h
        | crash => simp only [htr] at h; cases h
        | fault a v => simp only [htr] at h; cases h
        | glitch k r v => simp only [htr] at h; cases h
        | spec k sc obs => simp only [htr] at h; cases h
        | outside party a v => simp only [htr] at h; cases h
        | outsideRead party a => simp only [htr] at h; cases h
        | sampled src v => simp only [htr] at h; cases h
        | trap k => simp only [htr] at h; cases h
        | flushDone k a => simp only [htr] at h; cases h
        | wait k => simp only [htr] at h; cases h
        | offer k n => simp only [htr] at h; cases h
  · cases htr : tr[i]? with
    | none =>
        simp only [htr] at h
        cases h
    | some x =>
        obtain ⟨st, e⟩ := x
        cases e with
        | drain k p =>
            simp only [htr] at h
            by_cases hc : (S.sharedView img 0 tr i).any
                (fun q => decide (q.1 < p.addr + p.bytes.length ∧ p.addr < q.1 + q.2)) = true
            · rw [if_pos hc] at h
              simp only [List.mem_singleton] at h
              cases h
            · rw [if_neg hc] at h
              cases h
        | exec k rip => simp only [htr] at h; cases h
        | call k n args r ps => simp only [htr] at h; cases h
        | flush k a => simp only [htr] at h; cases h
        | evict w => simp only [htr] at h; cases h
        | crash => simp only [htr] at h; cases h
        | fault a v => simp only [htr] at h; cases h
        | glitch k r v => simp only [htr] at h; cases h
        | spec k sc obs => simp only [htr] at h; cases h
        | outside party a v => simp only [htr] at h; cases h
        | outsideRead party a => simp only [htr] at h; cases h
        | sampled src v => simp only [htr] at h; cases h
        | trap k => simp only [htr] at h; cases h
        | flushDone k a => simp only [htr] at h; cases h
        | wait k => simp only [htr] at h; cases h
        | offer k n => simp only [htr] at h; cases h
  · cases htr : tr[i]? with
    | none =>
        simp only [htr] at h
        cases h
    | some x =>
        obtain ⟨st, e⟩ := x
        cases e with
        | exec k rip =>
            simp only [htr, List.mem_map] at h
            obtain ⟨rec, -, hrec⟩ := h
            obtain ⟨a, b, c⟩ := rec
            exact absurd hrec (ofMicro_ne_out)
        | call k n args r ps =>
            simp only [htr, List.mem_append, List.mem_cons, List.mem_singleton] at h
            rcases h with h | h | h | h | h | h
            · cases h
            · cases h
            · simp only [List.mem_map] at h
              obtain ⟨o, -, ho⟩ := h
              cases ho
            · simp only [List.mem_map] at h
              obtain ⟨o, -, ho⟩ := h
              cases ho
            · simp only [List.mem_map] at h
              obtain ⟨o, -, ho⟩ := h
              cases ho
            · simp only [List.mem_map] at h
              obtain ⟨o, -, ho⟩ := h
              cases ho
        | spec k sc obs =>
            simp only [htr, List.mem_map] at h
            obtain ⟨rec, -, hrec⟩ := h
            obtain ⟨a, b, c⟩ := rec
            exact absurd hrec (ofMicro_ne_out)
        | sampled src v =>
            simp only [htr, List.mem_singleton] at h
            cases h
        | flush k a =>
            simp only [htr, List.mem_singleton] at h
            cases h
        | drain k p => simp only [htr] at h; cases h
        | evict w => simp only [htr] at h; cases h
        | crash => simp only [htr] at h; cases h
        | fault a v => simp only [htr] at h; cases h
        | glitch k r v => simp only [htr] at h; cases h
        | outside party a v => simp only [htr] at h; cases h
        | outsideRead party a => simp only [htr] at h; cases h
        | trap k => simp only [htr] at h; cases h
        | flushDone k a => simp only [htr] at h; cases h
        | wait k => simp only [htr] at h; cases h
        | offer k n => simp only [htr] at h; cases h
  · cases htr : tr[i]? with
    | none =>
        simp only [htr] at h
        cases h
    | some x =>
        obtain ⟨st, e⟩ := x
        cases e with
        | outsideRead party a =>
            simp only [htr] at h
            simp only [List.mem_cons, List.mem_singleton] at h
            rcases h with h | h
            · cases h
            · split at h <;> simp only [List.mem_singleton, List.mem_nil_iff] at h <;> cases h
        | outside party a v =>
            simp only [htr, List.mem_singleton] at h
            cases h
        | trap k =>
            simp only [htr, List.mem_singleton] at h
            cases h
        | exec k rip => simp only [htr] at h; cases h
        | drain k p => simp only [htr] at h; cases h
        | call k n args r ps => simp only [htr] at h; cases h
        | flush k a => simp only [htr] at h; cases h
        | evict w => simp only [htr] at h; cases h
        | crash => simp only [htr] at h; cases h
        | fault a v => simp only [htr] at h; cases h
        | glitch k r v => simp only [htr] at h; cases h
        | spec k sc obs => simp only [htr] at h; cases h
        | sampled src v => simp only [htr] at h; cases h
        | flushDone k a => simp only [htr] at h; cases h
        | wait k => simp only [htr] at h; cases h
        | offer k n => simp only [htr] at h; cases h

end Gabbro.Core.Goal.M1.RefS
