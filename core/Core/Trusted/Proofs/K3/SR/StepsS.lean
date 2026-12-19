module

public import Core.Trusted.Proofs.K3.S.RunsS
public import Core.Trusted.Proofs.K3.S.MidS
public import Core.Trusted.Proofs.Ideal.IdealSound

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S
open Gabbro.Core.IdealRun

/-!
  Step facts for the S refinement leg (`RefinesIdealS` for the image of `p0`): the classification of
  a step from a `p0Inv` state in the forms the grouping needs, the successor program counters of the
  moves, the jump and the output call, open units away from the call address, `Done` at the call
  address, no outside steps along a `Runs` trace, and the translation of an S run into an impl path.
-/

/-- A label of the impl machine of the image of `p0`. -/
abbrev labS (os : S.Os) (hw : S.SHw) : Type := (implS (M0.simage p0) os hw).Label

/-- Appending one step to a unit path. -/
theorem unitPath_append_stepS {M : IdealRun.Impl} {c : Nat}
    {P : M.State → Option M.Label → Prop} {s t : M.State}
    {ls : List (Option M.Label)} {n : Nat} (hup : UnitPath M c P s ls t n)
    {t' : M.State} {l : Option M.Label} (hstep : M.step t l t') (hp : P t l) :
    UnitPath M c P s (ls ++ [l]) t'
      (n + (if M.visible l && !M.midCan t l c then 1 else 0)) := by
  revert hstep hp
  induction hup with
  | nil s =>
      intro hstep hp
      exact UnitPath.cons hstep hp (.nil _)
  | cons hs hp' hrest ih =>
      rename_i s₀ u₀ t₀ l₀ ls₀ n₀
      intro hstep hp
      have e : n₀ + (if M.visible l && !M.midCan t₀ l c then 1 else 0) +
            (if M.visible l₀ && !M.midCan s₀ l₀ c then 1 else 0) =
          n₀ + (if M.visible l₀ && !M.midCan s₀ l₀ c then 1 else 0) +
            (if M.visible l && !M.midCan t₀ l c then 1 else 0) := by omega
      exact e ▸ UnitPath.cons hs hp' (ih hstep hp)

/-- A shown-false label contributes nothing to a filtered list. -/
theorem filter_cons_shownS_false {M : IdealRun.Impl} {l : Option M.Label}
    {ls : List (Option M.Label)} (h : M.shown l = false) :
    (l :: ls).filter M.shown = ls.filter M.shown := by
  apply List.filter_cons_of_neg
  intro hh
  rw [h] at hh
  cases hh

/-- A shown label is kept by filtering. -/
theorem filter_cons_shownS_true {M : IdealRun.Impl} {l : Option M.Label}
    {ls : List (Option M.Label)} (h : M.shown l = true) :
    (l :: ls).filter M.shown = l :: ls.filter M.shown :=
  List.filter_cons_of_pos h

/-- A label that is not shown is shown-false when neither visible, erroneous, a probe nor a peek. -/
theorem shownS_false {M : IdealRun.Impl} {l : Option M.Label}
    (hv : M.visible l = false) (he : M.error l = false) (hp : M.probe l = none)
    (hpk : M.peek l = false) : M.shown l = false := by
  show (M.visible l || M.error l || (M.probe l).isSome || M.peek l) = false
  rw [hv, he, hp, hpk]
  rfl

/-- A visible label is shown. -/
theorem shownS_true_of_visible {M : IdealRun.Impl} {l : Option M.Label}
    (hv : M.visible l = true) : M.shown l = true := by
  show (M.visible l || M.error l || (M.probe l).isSome || M.peek l) = true
  rw [hv]
  rfl

/-- A probe label is shown. -/
theorem shownS_true_of_probe {M : IdealRun.Impl} {l : Option M.Label} {c : Nat}
    (hp : M.probe l = some c) : M.shown l = true := by
  show (M.visible l || M.error l || (M.probe l).isSome || M.peek l) = true
  rw [hp]
  simp only [Option.isSome_some, Bool.or_true, Bool.true_or]

/-- The visibility of an execution of a register move is false. -/
theorem visibleB_exec_movS {img : SImage} {k r : Nat} {d : GReg} {imm : Nat}
    (h : img.code r = some (.movRI d imm)) : SEv.visibleB img (.exec k r) = false := by
  simp only [SEv.visibleB, h]

/-- The visibility of an execution of the jump back is false. -/
theorem visibleB_exec_jmpS {img : SImage} {k r : Nat}
    (h : img.code r = some (.jmp 0)) : SEv.visibleB img (.exec k r) = false := by
  simp only [SEv.visibleB, h]

/-- The classification of a step of the image of `p0` from a `p0Inv` state, in the forms the
    grouping into ideal units needs. -/
theorem s_step_cases_s {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {s : S.SState} {e : S.SEv} {u : S.SState} (hinv : p0Inv s)
    (hstep : S.SStep (M0.simage p0).code os hw s e u) :
    p0Inv u ∧ ((∃ d imm r, e = .exec 0 r ∧ (M0.simage p0).code r = some (.movRI d imm)) ∨
      (e = .exec 0 7 ∧ (M0.simage p0).code 7 = some (.jmp 0)) ∨
      (∃ n args rr ps, e = .call 0 n args rr ps ∧ n = 1 ∧ ps = [] ∧
        args.getD 0 0 = 0 ∧ args.getD 1 0 = 0 ∧ args.getD 2 0 = 0 ∧ args.getD 4 0 = 0) ∨
      (∃ sc obs, e = .spec 0 sc obs) ∨ (∃ src v, e = .sampled src v) ∨ e = .crash ∨
      (∃ w, e = .evict w) ∨ (∃ party a v, e = .outside party a v) ∨
      (∃ party a, e = .outsideRead party a)) := by
  obtain ⟨hinv', hclass⟩ := s_step_class hos hhw hinv hstep
  refine ⟨hinv', ?_⟩
  cases e with
  | exec k rip =>
      obtain ⟨rfl, h⟩ := hclass
      rcases h with ⟨d, imm, hc⟩ | ⟨rfl, hc⟩
      · exact Or.inl ⟨d, imm, rip, rfl, hc⟩
      · exact Or.inr (Or.inl ⟨rfl, hc⟩)
  | drain k p => cases hclass
  | call k n args rr ps =>
      obtain ⟨rfl, rfl, rfl, ha0, ha1, ha2, ha4⟩ := hclass
      exact Or.inr (Or.inr (Or.inl ⟨1, args, rr, [], rfl, rfl, rfl, ha0, ha1, ha2, ha4⟩))
  | flush k addr => cases hclass
  | evict w => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, rfl⟩))))))
  | crash => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | fault a v => cases hclass
  | glitch k r v => cases hclass
  | spec k sc obs =>
      obtain rfl := hclass
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨sc, obs, rfl⟩)))
  | outside party a v =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨party, a, v, rfl⟩)))))))
  | outsideRead party a =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨party, a, rfl⟩)))))))
  | sampled src v => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨src, v, rfl⟩))))
  | trap k => cases hclass
  | flushDone k a => cases hclass
  | wait k => cases hclass
  | offer k n => cases hclass
  | stopNow j k => cases hclass

/-- The sources a sample step from a `p0Inv` state can read: stale and memory words (peeks),
    registers and flags of thread `0` (probes), and the quot, rem, key, env and zero sources
    (middle steps while a unit is open). A buffer sample is impossible: every buffer is empty
    and no other thread exists. The step leaves the state unchanged. -/
theorem sampled_cases_s {os : S.Os} {hw : S.SHw} {s : S.SState} {src : S.Src} {v : Nat}
    {u : S.SState} (hinv : p0Inv s)
    (hstep : S.SStep (M0.simage p0).code os hw s (.sampled src v) u) :
    u = s ∧ ((∃ i, src = .stale i) ∨ (∃ a, src = .mem a) ∨
      (∃ j r, src = .reg j r ∧ j = 0) ∨ (∃ a st, src = .key a st) ∨
      (∃ v0, src = .env v0) ∨ src = .zero ∨ src = .quot ∨ src = .rem ∨
      (∃ j, src = .flags j ∧ j = 0)) := by
  cases hstep with
  | sampled htop hcond hlt hsamp =>
      refine ⟨rfl, ?_⟩
      obtain ⟨hinv_threads, hinv0, -, -⟩ := hinv
      cases src with
      | stale i => exact Or.inl ⟨i, rfl⟩
      | buf j p o =>
          exfalso
          have hinner : ((s.threads j).bind fun t => t.buf.reverse[p]?).bind
              (fun q => ((wordsOf q.addr q.bytes.length)[o]?).bind
                fun w => if hw.sampling = true ∨ hw.doit = false ∨
                  S.touchesWord none (w / 8) = true then some (read64 (q.apply s.mem) w)
                  else none) = none := by
            cases hth : s.threads j with
            | none => rfl
            | some t =>
                have hj0 : j = 0 := by
                  by_cases hj : j = 0
                  · exact hj
                  · exfalso
                    rw [hinv_threads j hj] at hth
                    cases hth
                subst hj0
                obtain ⟨-, -, -, hbuf, -, -, -, -, -, -, -⟩ := hinv0 t hth
                show ((t.buf.reverse[p]?).bind
                  (fun q => ((wordsOf q.addr q.bytes.length)[o]?).bind
                    fun w => if hw.sampling = true ∨ hw.doit = false ∨
                      S.touchesWord none (w / 8) = true then some (read64 (q.apply s.mem) w)
                      else none)) = none
                rw [hbuf]
                cases p <;> rfl
          have hnone : s.sampleOf hw 0 none (.buf j p o) = none := by
            show (if hw.sampling = true ∨ j = 0 then
                ((s.threads j).bind fun t => t.buf.reverse[p]?).bind
                  (fun q => ((wordsOf q.addr q.bytes.length)[o]?).bind
                    fun w => if hw.sampling = true ∨ hw.doit = false ∨
                      S.touchesWord none (w / 8) = true then some (read64 (q.apply s.mem) w)
                      else none)
                else none) = none
            by_cases hc : hw.sampling = true ∨ j = 0
            · rw [if_pos hc, hinner]
            · rw [if_neg hc]
          rw [hnone] at hsamp
          cases hsamp
      | reg j r =>
          obtain ⟨t, hth, -⟩ := hcond.1 j r rfl
          have hj0 : j = 0 := by
            by_cases hj : j = 0
            · exact hj
            · exfalso
              rw [hinv_threads j hj] at hth
              cases hth
          exact Or.inr (Or.inr (Or.inl ⟨j, r, rfl, hj0⟩))
      | key a st => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, st, rfl⟩)))
      | zero => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      | env v0 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v0, rfl⟩))))
      | quot => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      | rem => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      | mem a => exact Or.inr (Or.inl ⟨a, rfl⟩)
      | flags j =>
          obtain ⟨t, hth, -⟩ := hcond.2 j rfl
          have hj0 : j = 0 := by
            by_cases hj : j = 0
            · exact hj
            · exfalso
              rw [hinv_threads j hj] at hth
              cases hth
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, rfl, hj0⟩)))))))

/-- After a move of thread `0`, thread `0` stands at the next address. -/
theorem mov_succ_ripS {os : S.Os} {hw : S.SHw} {s u : S.SState} {r : Nat} {d : GReg}
    {imm : Nat} (hstep : S.SStep (M0.simage p0).code os hw s (.exec 0 r) u)
    (hcode : (M0.simage p0).code r = some (.movRI d imm)) :
    ∃ t', u.threads 0 = some t' ∧ t'.rip = r + 1 := by
  cases hstep with
  | exec hk hdone hblocked hcodeStep henc hexec hbuflim hmf hsplit hstopn =>
      rename_i t t' i m'
      have hi : i = .movRI d imm := Option.some.inj (hcodeStep.symm.trans hcode)
      subst hi
      cases hexec with
      | movRI d imm => exact ⟨_, rfl, rfl⟩

/-- After the jump back of thread `0`, thread `0` stands at address `0`. -/
theorem jmp_succ_ripS {os : S.Os} {hw : S.SHw} {s u : S.SState} {r : Nat}
    (hstep : S.SStep (M0.simage p0).code os hw s (.exec 0 r) u)
    (hcode : (M0.simage p0).code r = some (.jmp 0)) :
    ∃ t', u.threads 0 = some t' ∧ t'.rip = 0 := by
  cases hstep with
  | exec hk hdone hblocked hcodeStep henc hexec hbuflim hmf hsplit hstopn =>
      rename_i t t' i m'
      have hi : i = .jmp 0 := Option.some.inj (hcodeStep.symm.trans hcode)
      subst hi
      cases hexec with
      | jmp k => exact ⟨_, rfl, rfl⟩

/-- A call of thread `0` is made at address `6`: thread `0` stands there before the call. -/
theorem call_rip6S {os : S.Os} {hw : S.SHw} {s u : S.SState} {n rr : Nat}
    {args : List Nat} {ps : List S.Pending}
    (hstep : S.SStep (M0.simage p0).code os hw s (.call 0 n args rr ps) u) :
    ∃ t', s.threads 0 = some t' ∧ t'.rip = 6 := by
  cases hstep with
  | call hk hdone hcode hstops hspawn hbuflim hblocks hrword hbytes hans hstopn =>
      rename_i t
      have htrip : t.rip = 6 := by
        rcases p0_simage_code_cases t.rip .syscall hcode with
          (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
          ⟨-, hcontra⟩ | ⟨h, -⟩ | ⟨-, hcontra⟩) <;> first | exact h | cases hcontra
      exact ⟨t, hk, htrip⟩

/-- The caller thread after a call, with its program counter one past the call address. -/
theorem callState_threadS {os : S.Os} {hw : S.SHw} {s : S.SState} {k rr : Nat}
    {t : S.Thread} {ps : List S.Pending} :
    ∃ x, (S.callState os hw s k t rr ps).threads k = some x ∧ x.rip = t.rip + 1 := by
  simp only [S.callState]
  rw [if_pos True.intro]
  exact ⟨_, rfl, rfl⟩

/-- The thread of a caller after its call stands one past the call address. -/
theorem callState_ripS {os : S.Os} {hw : S.SHw} {s : S.SState} {k rr : Nat}
    {t t' : S.Thread} {ps : List S.Pending}
    (h : (S.callState os hw s k t rr ps).threads k = some t') : t'.rip = t.rip + 1 := by
  obtain ⟨x, hx, hxrip⟩ := callState_threadS (os := os) (hw := hw) (s := s) (k := k)
    (rr := rr) (t := t) (ps := ps)
  rw [hx] at h
  have hxt : x = t' := Option.some.inj h
  subst hxt
  exact hxrip

/-- After the output call of thread `0`, thread `0` stands at address `7`. -/
theorem call_succ_ripS {os : S.Os} {hw : S.SHw} {s u : S.SState} {n rr : Nat}
    {args : List Nat} {ps : List S.Pending} (hinv : p0Inv s)
    (hstep : S.SStep (M0.simage p0).code os hw s (.call 0 n args rr ps) u) :
    ∃ t', u.threads 0 = some t' ∧ t'.rip = 7 := by
  obtain ⟨t0, ht0, htrip0⟩ := call_rip6S hstep
  cases hstep with
  | call hk hdone hcode hstops hspawn hbuflim hblocks hrword hbytes hans hstopn =>
      rename_i t
      have htt : t = t0 := Option.some.inj (hk.symm.trans ht0)
      subst htt
      obtain ⟨x, hx, hxrip⟩ := callState_threadS (os := os) (hw := hw) (s := s) (k := 0)
        (rr := rr) (t := t) (ps := ps)
      exact ⟨x, hx, by omega⟩

/-- A transient run leaves the threads unchanged. -/
theorem spec_threadsS {os : S.Os} {hw : S.SHw} {s u : S.SState} {sc : List S.SpecStep}
    {obs : List (Nat × Nat × Nat)}
    (hstep : S.SStep (M0.simage p0).code os hw s (.spec 0 sc obs) u) :
    u.threads = s.threads := by
  cases hstep with
  | spec hk hdone hblocked htrans hstopn => rfl

/-- An eviction leaves the threads unchanged. -/
theorem evict_threadsS {os : S.Os} {hw : S.SHw} {s u : S.SState} {w : Nat}
    (hstep : S.SStep (M0.simage p0).code os hw s (.evict w) u) :
    u.threads = s.threads := by
  cases hstep with
  | evict => rfl

/-- Thread `0` has an open unit in a state with a silent execution step of thread `0` there. -/
theorem openUnitS_of_execS {os : S.Os} {hw : S.SHw} {s : S.SState} {t t' : S.Thread}
    {i : S.SInstr} {m' : S.Bytes} (ht : s.threads 0 = some t) (hdone : t.done = false)
    (hblocked : t.blocked = false) (hbuf : t'.buf = [])
    (hcode : (M0.simage p0).code t.rip = some i)
    (henc : i.encodable = true)
    (hexec : S.Exec hw s.starts s.mem t i t' m') (hmf : i ≠ .mfence)
    (hsplit1 : ∀ o r, i ≠ .xchg o r) (hsplit2 : ∀ o r, i ≠ .cmpxchg o r)
    (hvis : SEv.visibleB (M0.simage p0) (.exec 0 t.rip) = false)
    (hstopn : (0 : Nat) ∉ s.stopping.map Prod.fst) :
    openUnitS (M0.simage p0) os hw s 0 := by
  refine ⟨t.rip, _, @SStep.exec (M0.simage p0).code os hw s 0 t t' i m' ht hdone hblocked
    hcode henc hexec ?_ ?_ ?_ hstopn, hvis⟩
  · intro n _
    rw [hbuf]
    exact Nat.zero_le _
  · intro h
    exact absurd h hmf
  · intro o r h
    rcases h with h | h
    · exact absurd h (hsplit1 o r)
    · exact absurd h (hsplit2 o r)

/-- Thread `0` has an open unit in every `p0Inv` state away from the call address: the move or
    jump there is silent. -/
theorem openUnitS_of_ne6S {os : S.Os} {hw : S.SHw} {s : S.SState} (hinv : p0Inv s)
    (h6 : ∃ t, s.threads 0 = some t ∧ t.rip ≠ 6) :
    openUnitS (M0.simage p0) os hw s 0 := by
  obtain ⟨t, ht, hripne⟩ := h6
  obtain ⟨-, hinv0, -, -, hinvstop⟩ := hinv
  obtain ⟨hentry, hdone, hblocked, hbuf0, hrip7, -, -, -, -, -, -⟩ := hinv0 t ht
  obtain ⟨i, hi⟩ := p0_simage_code_some hrip7
  have henc : i.encodable = true := p0_simage_encodable t.rip i hi
  rcases p0_simage_code_cases t.rip i hi with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
    ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨hrip6, -⟩ | ⟨-, rfl⟩
  · exact openUnitS_of_execS (t' := (t.set .rdx 0).next) ht hdone hblocked hbuf0 hi henc
      (S.Exec.movRI .rdx 0) (by intro h; cases h)
      (fun o r h => by cases h) (fun o r h => by cases h) (visibleB_exec_movS hi) (by rw [hinvstop]; exact List.not_mem_nil)
  · exact openUnitS_of_execS (t' := (t.set .rdi 0).next) ht hdone hblocked hbuf0 hi henc
      (S.Exec.movRI .rdi 0) (by intro h; cases h)
      (fun o r h => by cases h) (fun o r h => by cases h) (visibleB_exec_movS hi) (by rw [hinvstop]; exact List.not_mem_nil)
  · exact openUnitS_of_execS (t' := (t.set .rsi 0).next) ht hdone hblocked hbuf0 hi henc
      (S.Exec.movRI .rsi 0) (by intro h; cases h)
      (fun o r h => by cases h) (fun o r h => by cases h) (visibleB_exec_movS hi) (by rw [hinvstop]; exact List.not_mem_nil)
  · exact openUnitS_of_execS (t' := (t.set .rcx 0).next) ht hdone hblocked hbuf0 hi henc
      (S.Exec.movRI .rcx 0) (by intro h; cases h)
      (fun o r h => by cases h) (fun o r h => by cases h) (visibleB_exec_movS hi) (by rw [hinvstop]; exact List.not_mem_nil)
  · exact openUnitS_of_execS (t' := (t.set .r8 0).next) ht hdone hblocked hbuf0 hi henc
      (S.Exec.movRI .r8 0) (by intro h; cases h)
      (fun o r h => by cases h) (fun o r h => by cases h) (visibleB_exec_movS hi) (by rw [hinvstop]; exact List.not_mem_nil)
  · exact openUnitS_of_execS (t' := (t.set .rax 1).next) ht hdone hblocked hbuf0 hi henc
      (S.Exec.movRI .rax 1) (by intro h; cases h)
      (fun o r h => by cases h) (fun o r h => by cases h) (visibleB_exec_movS hi) (by rw [hinvstop]; exact List.not_mem_nil)
  · exact absurd hrip6 hripne
  · exact openUnitS_of_execS (t' := { t with rip := 0 }) ht hdone hblocked hbuf0 hi henc
      (S.Exec.jmp 0) (by intro h; cases h)
      (fun o r h => by cases h) (fun o r h => by cases h) (visibleB_exec_jmpS hi) (by rw [hinvstop]; exact List.not_mem_nil)

/-- At the call address, thread `0` is at a unit end in a `p0Inv` state: its only step there is
    the visible output call. -/
theorem doneS_rip6 {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {s : S.SState} (hinv : p0Inv s) {t : S.Thread}
    (ht : s.threads 0 = some t) (hrip : t.rip = 6) :
    IdealRun.Done (implS (M0.simage p0) os hw) 0 s := by
  intro l u hstep hactor
  obtain ⟨e, rfl, hS⟩ := hstep
  obtain ⟨-, hclass⟩ := s_step_class hos hhw hinv hS
  cases e with
  | exec k r =>
      have hk : k = 0 := Option.some.inj hactor
      subst hk
      cases hS with
      | exec hk2 hdone hblocked hcode henc hexec hbuflim hmf hsplit hstopn =>
          rename_i t2 t2' i m'
          have htt : t2 = t := Option.some.inj (hk2.symm.trans ht)
          subst htt
          rcases hclass.2 with ⟨d, imm, hc⟩ | ⟨hr7, hc⟩
          · rw [hrip] at hc
            rcases p0_simage_code_cases 6 (.movRI d imm) hc with
              (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, h2⟩ |
                ⟨h, -⟩) <;>
              first | omega | cases h2
          · exact absurd hr7 (by omega)
  | drain k p => cases hclass
  | call k n args rr ps => rfl
  | flush k addr => cases hclass
  | evict w =>
      have hnone : (none : Option Nat) = some 0 := hactor
      cases hnone
  | crash =>
      have hnone : (none : Option Nat) = some 0 := hactor
      cases hnone
  | fault a v => cases hclass
  | glitch k r v => cases hclass
  | spec k sc obs =>
      have hnone : (none : Option Nat) = some 0 := hactor
      cases hnone
  | outside party a v =>
      have hnone : (none : Option Nat) = some 0 := hactor
      cases hnone
  | outsideRead party a =>
      have hnone : (none : Option Nat) = some 0 := hactor
      cases hnone
  | sampled src v =>
      have hnone : (none : Option Nat) = some 0 := hactor
      cases hnone
  | trap k => cases hclass
  | flushDone k a => cases hclass
  | wait k => cases hclass
  | offer k n => cases hclass
  | stopNow j k => cases hclass

/-- A state with an open unit of thread `0` is not at a unit end for thread `0`. -/
theorem not_doneS_of_open {os : S.Os} {hw : S.SHw} {s : S.SState}
    (hopen : openUnitS (M0.simage p0) os hw s 0) :
    ¬ IdealRun.Done (implS (M0.simage p0) os hw) 0 s := by
  obtain ⟨rip, v, hS, hvis⟩ := hopen
  intro hdone
  have hstep : (implS (M0.simage p0) os hw).step s
      (some (.exec 0 rip, S.touchedWords (M0.simage p0) os s (.exec 0 rip))) v :=
    ⟨.exec 0 rip, rfl, hS⟩
  have hvis2 := hdone _ v hstep rfl
  have h2 : SEv.visibleB (M0.simage p0) (.exec 0 rip) = true := hvis2
  rw [hvis] at h2
  cases h2

/-- A label list of machine S contains no step of the outside. -/
def sNoOutsideS (ls : List (Option (S.SEv × List (Nat × Nat × Nat)))) : Prop :=
  ∀ (e : S.SEv) (ws : List (Nat × Nat × Nat)),
    some (e, ws) ∈ ls → (∀ party a v, e ≠ SEv.outside party a v) ∧
      ∀ party a, e ≠ SEv.outsideRead party a

/-- The labels of a run of machine S contain no outside step, along a trace on which the outside
    keeps its windows. -/
theorem sNoOutsideS_of_run {os : S.Os} {hw : S.SHw} {tr : S.STrace}
    (hkeep : S.OutsideKeeps tr (M0.simage p0) hw hw.confined) :
    sNoOutsideS (tr.map fun p => some (p.2, S.touchedWords (M0.simage p0) os p.1 p.2)) := by
  obtain ⟨hno1, hno2⟩ := s_no_outside (os := os) hkeep
  intro e ws hmem
  rw [List.mem_map] at hmem
  obtain ⟨⟨st, e'⟩, hmemtr, hlabel⟩ := hmem
  have hee : e' = e := congrArg Prod.fst (Option.some.inj hlabel)
  subst hee
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmemtr
  exact ⟨fun party a v hcontra => hno1 i st party a v (by rw [← hcontra]; exact hi),
    fun party a hcontra => hno2 i st party a (by rw [← hcontra]; exact hi)⟩

/-- An S run is a path of the impl machine showing its steps. -/
theorem srun_pathS {img : SImage} {os : S.Os} {hw : S.SHw} :
    ∀ {s0 : S.SState} {tr : S.STrace} {s1 : S.SState},
      S.SRun img os hw s0 tr s1 →
      IdealRun.Path (implS img os hw) (fun _ _ => True) s0
        (tr.map fun p => some (p.2, S.touchedWords img os p.1 p.2)) s1 := by
  intro s0 tr s1 hrun
  induction hrun with
  | nil s => exact IdealRun.Path.nil (M := implS img os hw) s
  | cons hstep hrun ih =>
      rename_i s1 s2 e rest
      exact IdealRun.Path.cons ⟨e, rfl, hstep⟩ True.intro ih

end Gabbro.Core.Goal
