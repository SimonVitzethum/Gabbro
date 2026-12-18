module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Images.ImagesQ

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Counted paths for the `RefinesIdealS` refuter (NV:235, index `10`): a
  nonempty counted path of any context but `0` is impossible from a gadget
  state (only thread `0` exists, and the hardware excludes fault, glitch,
  crash and sampling steps), and a counted path of context `0` from address
  `3` or `4` only exchanges, jumps, speculates and evicts.
-/

/-- An error label is a fault or a glitch. -/
theorem error10_cases {img : S.SImage} {os : S.Os} {hw : S.SHw}
    {s : (S.implS img os hw).State} {e : S.SEv} {ws : List (Nat × Nat × Nat)}
    (h : (S.implS img os hw).error (some (e, ws)) = true) :
    (∃ a v, e = S.SEv.fault a v) ∨ (∃ k r v, e = S.SEv.glitch k r v) := by
  cases e with
  | fault a v => exact Or.inl ⟨a, v, rfl⟩
  | glitch k r v => exact Or.inr ⟨k, r, v, rfl⟩
  | exec k rip => simp only [S.implS, reduceCtorEq] at h
  | call k n args r ps => simp only [S.implS, reduceCtorEq] at h
  | drain k p => simp only [S.implS, reduceCtorEq] at h
  | flush k a => simp only [S.implS, reduceCtorEq] at h
  | evict w => simp only [S.implS, reduceCtorEq] at h
  | crash => simp only [S.implS, reduceCtorEq] at h
  | spec k sc obs => simp only [S.implS, reduceCtorEq] at h
  | outside party a v => simp only [S.implS, reduceCtorEq] at h
  | outsideRead party a => simp only [S.implS, reduceCtorEq] at h
  | sampled src v => simp only [S.implS, reduceCtorEq] at h
  | trap k => simp only [S.implS, reduceCtorEq] at h
  | flushDone k a => simp only [S.implS, reduceCtorEq] at h
  | wait k => simp only [S.implS, reduceCtorEq] at h
  | offer k n => simp only [S.implS, reduceCtorEq] at h
  | stopNow j k => simp only [S.implS, reduceCtorEq] at h

/-- A probe label is a transient run of its thread or a buffer, register or
    flags sample of its thread. -/
theorem probe10_cases {img : S.SImage} {os : S.Os} {hw : S.SHw}
    {s : (S.implS img os hw).State} {e : S.SEv} {ws : List (Nat × Nat × Nat)} {c : Nat}
    (h : (S.implS img os hw).probe (some (e, ws)) = some c) :
    (∃ k sc obs, e = S.SEv.spec k sc obs ∧ k = c) ∨
      (∃ j r v, e = S.SEv.sampled (S.Src.reg j r) v) ∨
      (∃ j p o v, e = S.SEv.sampled (S.Src.buf j p o) v) ∨
      (∃ j v, e = S.SEv.sampled (S.Src.flags j) v) := by
  cases e with
  | spec k sc obs =>
      simp only [S.implS] at h
      simp only [Option.some.injEq] at h
      exact Or.inl ⟨k, sc, obs, rfl, h⟩
  | sampled src v =>
      cases src with
      | reg j r => exact Or.inr (Or.inl ⟨j, r, v, rfl⟩)
      | buf j p o => exact Or.inr (Or.inr (Or.inl ⟨j, p, o, v, rfl⟩))
      | flags j => exact Or.inr (Or.inr (Or.inr ⟨j, v, rfl⟩))
      | stale i => simp only [S.implS, reduceCtorEq] at h
      | key a st => simp only [S.implS, reduceCtorEq] at h
      | zero => simp only [S.implS, reduceCtorEq] at h
      | env v => simp only [S.implS, reduceCtorEq] at h
      | quot => simp only [S.implS, reduceCtorEq] at h
      | rem => simp only [S.implS, reduceCtorEq] at h
      | mem a => simp only [S.implS, reduceCtorEq] at h
  | exec k rip => simp only [S.implS, reduceCtorEq] at h
  | call k n args r ps => simp only [S.implS, reduceCtorEq] at h
  | drain k p => simp only [S.implS, reduceCtorEq] at h
  | flush k a => simp only [S.implS, reduceCtorEq] at h
  | evict w => simp only [S.implS, reduceCtorEq] at h
  | crash => simp only [S.implS, reduceCtorEq] at h
  | fault a v => simp only [S.implS, reduceCtorEq] at h
  | glitch k r v => simp only [S.implS, reduceCtorEq] at h
  | outside party a v => simp only [S.implS, reduceCtorEq] at h
  | outsideRead party a => simp only [S.implS, reduceCtorEq] at h
  | trap k => simp only [S.implS, reduceCtorEq] at h
  | flushDone k a => simp only [S.implS, reduceCtorEq] at h
  | wait k => simp only [S.implS, reduceCtorEq] at h
  | offer k n => simp only [S.implS, reduceCtorEq] at h
  | stopNow j k => simp only [S.implS, reduceCtorEq] at h

/-- A peek label is a memory or stale sample. -/
theorem peek10_cases {img : S.SImage} {os : S.Os} {hw : S.SHw}
    {s : (S.implS img os hw).State} {e : S.SEv} {ws : List (Nat × Nat × Nat)}
    (h : (S.implS img os hw).peek (some (e, ws)) = true) :
    (∃ a v, e = S.SEv.sampled (S.Src.mem a) v) ∨
      (∃ i v, e = S.SEv.sampled (S.Src.stale i) v) := by
  cases e with
  | sampled src v =>
      cases src with
      | mem a => exact Or.inl ⟨a, v, rfl⟩
      | stale i => exact Or.inr ⟨i, v, rfl⟩
      | buf j p o => simp only [S.implS, reduceCtorEq] at h
      | reg j r => simp only [S.implS, reduceCtorEq] at h
      | key a st => simp only [S.implS, reduceCtorEq] at h
      | zero => simp only [S.implS, reduceCtorEq] at h
      | env v => simp only [S.implS, reduceCtorEq] at h
      | quot => simp only [S.implS, reduceCtorEq] at h
      | rem => simp only [S.implS, reduceCtorEq] at h
      | flags j => simp only [S.implS, reduceCtorEq] at h
  | exec k rip => simp only [S.implS, reduceCtorEq] at h
  | call k n args r ps => simp only [S.implS, reduceCtorEq] at h
  | drain k p => simp only [S.implS, reduceCtorEq] at h
  | flush k a => simp only [S.implS, reduceCtorEq] at h
  | evict w => simp only [S.implS, reduceCtorEq] at h
  | crash => simp only [S.implS, reduceCtorEq] at h
  | fault a v => simp only [S.implS, reduceCtorEq] at h
  | glitch k r v => simp only [S.implS, reduceCtorEq] at h
  | spec k sc obs => simp only [S.implS, reduceCtorEq] at h
  | outside party a v => simp only [S.implS, reduceCtorEq] at h
  | outsideRead party a => simp only [S.implS, reduceCtorEq] at h
  | trap k => simp only [S.implS, reduceCtorEq] at h
  | flushDone k a => simp only [S.implS, reduceCtorEq] at h
  | wait k => simp only [S.implS, reduceCtorEq] at h
  | offer k n => simp only [S.implS, reduceCtorEq] at h
  | stopNow j k => simp only [S.implS, reduceCtorEq] at h

open Classical in
/-- A mid label is a drain of the context with its unit open, a sample, or an
    eviction with its unit open. -/
theorem midCan10_cases {img : S.SImage} {os : S.Os} {hw : S.SHw} {s : S.SState}
    {e : S.SEv} {ws : List (Nat × Nat × Nat)} {c : Nat}
    (h : S.midSCan img os hw s (some (e, ws)) c = true) :
    (∃ k p, e = S.SEv.drain k p ∧ k = c ∧ S.openUnitS img os hw s c) ∨
      (∃ src v, e = S.SEv.sampled src v) ∨
      (∃ w, e = S.SEv.evict w ∧ S.openUnitS img os hw s c) := by
  cases e with
  | drain k p =>
      simp only [S.midSCan] at h
      exact Or.inl ⟨k, p, rfl, (decide_eq_true_eq.mp h).1, (decide_eq_true_eq.mp h).2⟩
  | sampled src v => exact Or.inr (Or.inl ⟨src, v, rfl⟩)
  | evict w =>
      simp only [S.midSCan] at h
      exact Or.inr (Or.inr ⟨w, rfl, decide_eq_true_eq.mp h⟩)
  | exec k rip => simp only [S.midSCan, reduceCtorEq] at h
  | call k n args r ps => simp only [S.midSCan, reduceCtorEq] at h
  | flush k a => simp only [S.midSCan, reduceCtorEq] at h
  | crash => simp only [S.midSCan, reduceCtorEq] at h
  | fault a v => simp only [S.midSCan, reduceCtorEq] at h
  | glitch k r v => simp only [S.midSCan, reduceCtorEq] at h
  | spec k sc obs => simp only [S.midSCan, reduceCtorEq] at h
  | outside party a v => simp only [S.midSCan, reduceCtorEq] at h
  | outsideRead party a => simp only [S.midSCan, reduceCtorEq] at h
  | trap k => simp only [S.midSCan, reduceCtorEq] at h
  | flushDone k a => simp only [S.midSCan, reduceCtorEq] at h
  | wait k => simp only [S.midSCan, reduceCtorEq] at h
  | offer k n => simp only [S.midSCan, reduceCtorEq] at h
  | stopNow j k => simp only [S.midSCan, reduceCtorEq] at h

open Classical in
/-- No nonempty counted path of a context other than `0` starts in a weak
    gadget state. -/
theorem upath10_ne {img : S.SImage} {os : S.Os} {hw : S.SHw}
    (hcrash : hw.crashes = false) (hfault : hw.faults = false) (hcpu : hw.cpuFaults = false)
    (hsamp : hw.sampling = false) (hspecf : hw.specFollowsCode = true)
    {c : Nat} {s : S.SState} {ls : List (Option (S.implS img os hw).Label)}
    {t : S.SState} {n : Nat} (hc : c ≠ 0) (hs : Weak10 s) (hne : ls ≠ [])
    (h : IdealRun.UnitPath (S.implS img os hw) c
      (fun s l => (S.implS img os hw).actor s l = some c ∧
          (S.implS img os hw).error l = false ∨
        (S.implS img os hw).actor s l = none ∧
          ((S.implS img os hw).error l = true ∨ (S.implS img os hw).probe l = some c ∨
            (S.implS img os hw).peek l = true ∨ (S.implS img os hw).midCan s l c = true))
      s ls t n) : False := by
  obtain ⟨t0, hthreads, -, -, -, -, -, -, -⟩ := hs
  have hnone : s.threads c = none := by
    rw [hthreads c, if_neg hc]
  have hp := h.path
  rcases IdealRun.Path.inv hp with ⟨hlen, -⟩ | ⟨l, u1, ms, rfl, hstep, hP, -⟩
  · exact hne hlen
  obtain ⟨e, rfl, hss⟩ := hstep
  rcases hP with ⟨hactor, -⟩ | ⟨-, h2⟩
  · have hax : (S.implS img os hw).actor s (some (e, S.touchedWords img os s e)) =
        e.thread := actor_thread10
    have h2 : e.thread = some c := hax.symm.trans hactor
    cases hss with
    | exec hk _ _ _ _ _ _ _ _ =>
        simp only [S.SEv.thread, Option.some.injEq] at h2
        rw [h2, hnone] at hk
        cases hk
    | call hk _ _ _ _ _ _ _ _ _ =>
        simp only [S.SEv.thread, Option.some.injEq] at h2
        rw [h2, hnone] at hk
        cases hk
    | flush hk _ _ _ _ =>
        simp only [S.SEv.thread, Option.some.injEq] at h2
        rw [h2, hnone] at hk
        cases hk
    | trap hk _ _ _ _ =>
        simp only [S.SEv.thread, Option.some.injEq] at h2
        rw [h2, hnone] at hk
        cases hk
    | wait hk _ _ _ _ =>
        simp only [S.SEv.thread, Option.some.injEq] at h2
        rw [h2, hnone] at hk
        cases hk
    | splitTrap hk _ _ _ _ _ _ =>
        simp only [S.SEv.thread, Option.some.injEq] at h2
        rw [h2, hnone] at hk
        cases hk
    | udTrap hk _ _ _ =>
        simp only [S.SEv.thread, Option.some.injEq] at h2
        rw [h2, hnone] at hk
        cases hk
    | drain _ _ =>
        simp only [S.SEv.thread] at h2
        cases h2
    | evict =>
        simp only [S.SEv.thread] at h2
        cases h2
    | crash _ =>
        simp only [S.SEv.thread] at h2
        cases h2
    | fault _ _ =>
        simp only [S.SEv.thread] at h2
        cases h2
    | glitch _ _ _ _ _ =>
        simp only [S.SEv.thread] at h2
        cases h2
    | spec _ _ _ _ =>
        simp only [S.SEv.thread] at h2
        cases h2
    | outside _ =>
        simp only [S.SEv.thread] at h2
        cases h2
    | outsideRead =>
        simp only [S.SEv.thread] at h2
        cases h2
    | sampled _ _ _ _ =>
        simp only [S.SEv.thread] at h2
        cases h2
    | flushDone _ =>
        simp only [S.SEv.thread] at h2
        cases h2
    | outsideOffer _ _ _ _ _ =>
        simp only [S.SEv.thread] at h2
        cases h2
    | stopNow hk _ _ _ =>
        simp only [S.SEv.thread, Option.some.injEq] at h2
        rw [h2, hnone] at hk
        cases hk
  · rcases h2 with herr | hprobe | hpeek | hmid
    · rcases error10_cases (s := s) herr with ⟨a, v, rfl⟩ | ⟨k, r, v, rfl⟩
      · cases hss with
        | fault hf _ =>
            rw [hf] at hfault
            cases hfault
      · cases hss with
        | glitch hg _ _ _ _ =>
            rw [hg] at hcpu
            cases hcpu
    · rcases probe10_cases (s := s) hprobe with ⟨k, sc, obs, rfl, rfl⟩ | ⟨j, r, v, rfl⟩ |
        ⟨j, p, o, v, rfl⟩ | ⟨j, v, rfl⟩
      · cases hss with
        | spec hk _ _ _ =>
            rw [hnone] at hk
            cases hk
      · cases hss with
        | sampled h1 _ _ _ =>
            rw [hsamp, hspecf] at h1
            rcases h1 with hh | hh
            · cases hh
            · cases hh.1
      · cases hss with
        | sampled h1 _ _ _ =>
            rw [hsamp, hspecf] at h1
            rcases h1 with hh | hh
            · cases hh
            · cases hh.1
      · cases hss with
        | sampled h1 _ _ _ =>
            rw [hsamp, hspecf] at h1
            rcases h1 with hh | hh
            · cases hh
            · cases hh.1
    · rcases peek10_cases (s := s) hpeek with ⟨a, v, rfl⟩ | ⟨i, v, rfl⟩ <;>
        cases hss with
        | sampled h1 _ _ _ =>
            rw [hsamp, hspecf] at h1
            rcases h1 with hh | hh
            · cases hh
            · cases hh.1
    · have hmid2 : S.midSCan img os hw s (some (e, S.touchedWords img os s e)) c = true := hmid
      rcases midCan10_cases hmid2 with ⟨k, p, rfl, rfl, -⟩ | ⟨src, v, rfl⟩ | ⟨w, rfl, hopen⟩
      · cases hss with
        | drain hk _ =>
            rw [hnone] at hk
            cases hk
      · cases hss with
        | sampled h1 _ _ _ =>
            rw [hsamp, hspecf] at h1
            rcases h1 with hh | hh
            · cases hh
            · cases hh.1
      · obtain ⟨rip, v, hex, -⟩ := hopen
        cases hex with
        | exec hk _ _ _ _ _ _ _ _ =>
            rw [hnone] at hk
            cases hk

/-- `Done` for the gadget thread characterizes address `3`: at every other
    gadget address its next step is silent. -/
theorem done10_rip {img : S.SImage} {os : S.Os} {hw : S.SHw}
    (hcode0 : img.code 0 = some (.movRI .rbx 60))
    (hcode1 : img.code 1 = some (.load .rdx ⟨.rbx, 0⟩))
    (hcode2 : img.code 2 = some (.load .rcx ⟨.rbx, 0⟩))
    (hcode4 : img.code 4 = some (.jmp 4))
    (hann : ∀ a, img.ann a = none)
    {s : S.SState} (hs : Weak10 s)
    (hdone : IdealRun.Done (S.implS img os hw) 0 s) :
    ∃ t, s.threads 0 = some t ∧ t.rip = 3 := by
  obtain ⟨t, hthreads, hbuf, hdone_t, hblocked, hentry, hrip4, -, hstopping⟩ := hs
  have ht0 : s.threads 0 = some t := by
    have h := hthreads 0
    simp only [↓reduceIte] at h
    exact h
  rcases (show t.rip = 0 ∨ t.rip = 1 ∨ t.rip = 2 ∨ t.rip = 3 ∨ t.rip = 4 by omega) with
    hrip | hrip | hrip | hrip | hrip
  · exfalso
    have hstep := step_movRI (img := img) (os := os) (hw := hw) ht0 hdone_t hblocked
      (by rw [hrip]; exact hcode0) (by omega)
      (fun m hm => by
        have hb : ((t.set .rbx 60).next).buf = [] := hbuf
        rw [hb]
        simp only [List.length_nil]
        omega) (by rw [hstopping]; exact List.not_mem_nil)
    have hvis := hdone (some (S.SEv.exec 0 t.rip, S.touchedWords img os s (S.SEv.exec 0 t.rip)))
      (execSucc s 0 (t.set .rbx 60).next s.mem) ⟨S.SEv.exec 0 t.rip, rfl, hstep⟩ actor_exec10
    rw [hrip] at hvis
    have hvf : (S.implS img os hw).visible
        (some (S.SEv.exec 0 0, S.touchedWords img os s (S.SEv.exec 0 0))) = false := by
      show S.SEv.visibleB img (S.SEv.exec 0 0) = false
      simp only [S.SEv.visibleB, hcode0]
    rw [hvf] at hvis
    cases hvis
  · exfalso
    have hstep := step_load (img := img) (os := os) (hw := hw) ht0 hdone_t hblocked
      (by rw [hrip]; exact hcode1)
      (by simp only [S.Mem.encodable, decide_eq_true_eq]; exact Or.inl (by omega))
      (fun m hm => by
        have hb : ((t.set .rdx (S.read64 (t.view s.mem) (t.addr ⟨.rbx, 0⟩))).next).buf =
            [] := hbuf
        rw [hb]
        simp only [List.length_nil]
        omega) (by rw [hstopping]; exact List.not_mem_nil)
    have hvis := hdone (some (S.SEv.exec 0 t.rip, S.touchedWords img os s (S.SEv.exec 0 t.rip)))
      (execSucc s 0 (t.set .rdx (S.read64 (t.view s.mem) (t.addr ⟨.rbx, 0⟩))).next s.mem)
      ⟨S.SEv.exec 0 t.rip, rfl, hstep⟩ actor_exec10
    rw [hrip] at hvis
    have hvf : (S.implS img os hw).visible
        (some (S.SEv.exec 0 1, S.touchedWords img os s (S.SEv.exec 0 1))) = false := by
      show S.SEv.visibleB img (S.SEv.exec 0 1) = false
      simp only [S.SEv.visibleB, hcode1, hann]
      rfl
    rw [hvf] at hvis
    cases hvis
  · exfalso
    have hstep := step_load (img := img) (os := os) (hw := hw) ht0 hdone_t hblocked
      (by rw [hrip]; exact hcode2)
      (by simp only [S.Mem.encodable, decide_eq_true_eq]; exact Or.inl (by omega))
      (fun m hm => by
        have hb : ((t.set .rcx (S.read64 (t.view s.mem) (t.addr ⟨.rbx, 0⟩))).next).buf =
            [] := hbuf
        rw [hb]
        simp only [List.length_nil]
        omega) (by rw [hstopping]; exact List.not_mem_nil)
    have hvis := hdone (some (S.SEv.exec 0 t.rip, S.touchedWords img os s (S.SEv.exec 0 t.rip)))
      (execSucc s 0 (t.set .rcx (S.read64 (t.view s.mem) (t.addr ⟨.rbx, 0⟩))).next s.mem)
      ⟨S.SEv.exec 0 t.rip, rfl, hstep⟩ actor_exec10
    rw [hrip] at hvis
    have hvf : (S.implS img os hw).visible
        (some (S.SEv.exec 0 2, S.touchedWords img os s (S.SEv.exec 0 2))) = false := by
      show S.SEv.visibleB img (S.SEv.exec 0 2) = false
      simp only [S.SEv.visibleB, hcode2, hann]
      rfl
    rw [hvf] at hvis
    cases hvis
  · exact ⟨t, ht0, hrip⟩
  · exfalso
    have hstep := step_jmp (img := img) (os := os) (hw := hw) ht0 hdone_t hblocked
      (by rw [hrip]; exact hcode4)
      (fun m hm => by
        have hb : ({ t with rip := 4 } : S.Thread).buf = [] := hbuf
        rw [hb]
        simp only [List.length_nil]
        omega) (by rw [hstopping]; exact List.not_mem_nil)
    have hvis := hdone (some (S.SEv.exec 0 t.rip, S.touchedWords img os s (S.SEv.exec 0 t.rip)))
      (execSucc s 0 { t with rip := 4 } s.mem) ⟨S.SEv.exec 0 t.rip, rfl, hstep⟩ actor_exec10
    rw [hrip] at hvis
    have hvf : (S.implS img os hw).visible
        (some (S.SEv.exec 0 4, S.touchedWords img os s (S.SEv.exec 0 4))) = false := by
      show S.SEv.visibleB img (S.SEv.exec 0 4) = false
      simp only [S.SEv.visibleB, hcode4]
    rw [hvf] at hvis
    cases hvis

end Gabbro.Core.Goal.M1.RefS
