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
  crash and sampling steps).
-/

/-- The probe of a transient label is its thread. -/
theorem probe_spec10 {img : S.SImage} {os : S.Os} {hw : S.SHw} {s : S.SState}
    {k : Nat} {sc : List S.SpecStep} {obs : List (Nat × Nat × Nat)}
    {ws : List (Nat × Nat × Nat)} :
    (S.implS img os hw).probe (some (S.SEv.spec k sc obs, ws)) = some k := rfl

/-- The mid-run test at a drain label. -/
open Classical in
theorem midCan_drain10 {img : S.SImage} {os : S.Os} {hw : S.SHw} {s : S.SState}
    {k : Nat} {p : S.Pending} {ws : List (Nat × Nat × Nat)} {c : Nat} :
    S.midSCan img os hw s (some (S.SEv.drain k p, ws)) c =
      decide (k = c ∧ S.openUnitS img os hw s c) := rfl

/-- The mid-run test at an eviction label. -/
open Classical in
theorem midCan_evict10 {img : S.SImage} {os : S.Os} {hw : S.SHw} {s : S.SState}
    {w : Nat} {ws : List (Nat × Nat × Nat)} {c : Nat} :
    S.midSCan img os hw s (some (S.SEv.evict w, ws)) c =
      decide (S.openUnitS img os hw s c) := rfl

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
  obtain ⟨t0, hthreads, -, -, -, -, -, -⟩ := hs
  have hnone : s.threads c = none := by
    rw [hthreads c, if_neg hc]
  have hp := h.path
  rcases IdealRun.Path.inv hp with ⟨hlen, -⟩ | ⟨l, u1, ms, rfl, hstep, hP, -⟩
  · exact hne hlen
  obtain ⟨e, rfl, hss⟩ := hstep
  rcases hP with ⟨hactor, -⟩ | ⟨-, h2⟩
  · rw [actor_thread10] at hactor
    cases hss with
    | exec hk _ _ _ _ _ _ _ _ =>
        simp only [S.SEv.thread, Option.some.injEq] at hactor
        rw [hactor, hnone] at hk
        cases hk
    | call hk _ _ _ _ _ _ _ _ _ =>
        simp only [S.SEv.thread, Option.some.injEq] at hactor
        rw [hactor, hnone] at hk
        cases hk
    | flush hk _ _ _ _ =>
        simp only [S.SEv.thread, Option.some.injEq] at hactor
        rw [hactor, hnone] at hk
        cases hk
    | trap hk _ _ _ _ =>
        simp only [S.SEv.thread, Option.some.injEq] at hactor
        rw [hactor, hnone] at hk
        cases hk
    | wait hk _ _ _ _ =>
        simp only [S.SEv.thread, Option.some.injEq] at hactor
        rw [hactor, hnone] at hk
        cases hk
    | splitTrap hk _ _ _ _ _ _ =>
        simp only [S.SEv.thread, Option.some.injEq] at hactor
        rw [hactor, hnone] at hk
        cases hk
    | udTrap hk _ _ _ =>
        simp only [S.SEv.thread, Option.some.injEq] at hactor
        rw [hactor, hnone] at hk
        cases hk
    | drain _ _ =>
        simp only [S.SEv.thread] at hactor
        cases hactor
    | evict =>
        simp only [S.SEv.thread] at hactor
        cases hactor
    | crash _ =>
        simp only [S.SEv.thread] at hactor
        cases hactor
    | fault _ _ =>
        simp only [S.SEv.thread] at hactor
        cases hactor
    | glitch _ _ _ _ _ =>
        simp only [S.SEv.thread] at hactor
        cases hactor
    | spec _ _ _ _ =>
        simp only [S.SEv.thread] at hactor
        cases hactor
    | outside _ =>
        simp only [S.SEv.thread] at hactor
        cases hactor
    | outsideRead =>
        simp only [S.SEv.thread] at hactor
        cases hactor
    | sampled _ _ _ _ =>
        simp only [S.SEv.thread] at hactor
        cases hactor
    | flushDone _ =>
        simp only [S.SEv.thread] at hactor
        cases hactor
    | outsideOffer _ _ _ _ =>
        simp only [S.SEv.thread] at hactor
        cases hactor
  · rcases h2 with herr | hprobe | hpeek | hmid
    · cases hss with
      | fault hf _ =>
          rw [hf] at hfault
          cases hfault
      | glitch hg _ _ _ _ =>
          rw [hg] at hcpu
          cases hcpu
      | exec _ _ _ _ _ _ _ _ _ =>
          rw [error10 (fun a v hh => S.SEv.noConfusion hh)
            (fun k r v hh => S.SEv.noConfusion hh)] at herr
          cases herr
      | call _ _ _ _ _ _ _ _ _ _ =>
          rw [error10 (fun a v hh => S.SEv.noConfusion hh)
            (fun k r v hh => S.SEv.noConfusion hh)] at herr
          cases herr
      | drain _ _ =>
          rw [error10 (fun a v hh => S.SEv.noConfusion hh)
            (fun k r v hh => S.SEv.noConfusion hh)] at herr
          cases herr
      | flush _ _ _ _ _ =>
          rw [error10 (fun a v hh => S.SEv.noConfusion hh)
            (fun k r v hh => S.SEv.noConfusion hh)] at herr
          cases herr
      | evict =>
          rw [error10 (fun a v hh => S.SEv.noConfusion hh)
            (fun k r v hh => S.SEv.noConfusion hh)] at herr
          cases herr
      | crash _ =>
          rw [error10 (fun a v hh => S.SEv.noConfusion hh)
            (fun k r v hh => S.SEv.noConfusion hh)] at herr
          cases herr
      | spec _ _ _ _ =>
          rw [error10 (fun a v hh => S.SEv.noConfusion hh)
            (fun k r v hh => S.SEv.noConfusion hh)] at herr
          cases herr
      | outside _ =>
          rw [error10 (fun a v hh => S.SEv.noConfusion hh)
            (fun k r v hh => S.SEv.noConfusion hh)] at herr
          cases herr
      | outsideRead =>
          rw [error10 (fun a v hh => S.SEv.noConfusion hh)
            (fun k r v hh => S.SEv.noConfusion hh)] at herr
          cases herr
      | sampled _ _ _ _ =>
          rw [error10 (fun a v hh => S.SEv.noConfusion hh)
            (fun k r v hh => S.SEv.noConfusion hh)] at herr
          cases herr
      | trap _ _ _ _ _ =>
          rw [error10 (fun a v hh => S.SEv.noConfusion hh)
            (fun k r v hh => S.SEv.noConfusion hh)] at herr
          cases herr
      | flushDone _ =>
          rw [error10 (fun a v hh => S.SEv.noConfusion hh)
            (fun k r v hh => S.SEv.noConfusion hh)] at herr
          cases herr
      | wait _ _ _ _ _ =>
          rw [error10 (fun a v hh => S.SEv.noConfusion hh)
            (fun k r v hh => S.SEv.noConfusion hh)] at herr
          cases herr
      | splitTrap _ _ _ _ _ _ _ =>
          rw [error10 (fun a v hh => S.SEv.noConfusion hh)
            (fun k r v hh => S.SEv.noConfusion hh)] at herr
          cases herr
      | outsideOffer _ _ _ _ =>
          rw [error10 (fun a v hh => S.SEv.noConfusion hh)
            (fun k r v hh => S.SEv.noConfusion hh)] at herr
          cases herr
      | udTrap _ _ _ _ =>
          rw [error10 (fun a v hh => S.SEv.noConfusion hh)
            (fun k r v hh => S.SEv.noConfusion hh)] at herr
          cases herr
    · cases hss with
      | spec hk _ _ _ =>
          rw [probe_spec10] at hprobe
          simp only [Option.some.injEq] at hprobe
          rw [hprobe, hnone] at hk
          cases hk
      | sampled h1 _ _ _ =>
          rw [hsamp, hspecf] at h1
          rcases h1 with hh | hh
          · cases hh
          · cases hh.1
      | exec _ _ _ _ _ _ _ _ _ =>
          rw [probe10 (fun k sc obs hh => S.SEv.noConfusion hh)
            (fun j r v hh => S.SEv.noConfusion hh) (fun j p o v hh => S.SEv.noConfusion hh)
            (fun j v hh => S.SEv.noConfusion hh)] at hprobe
          cases hprobe
      | call _ _ _ _ _ _ _ _ _ _ =>
          rw [probe10 (fun k sc obs hh => S.SEv.noConfusion hh)
            (fun j r v hh => S.SEv.noConfusion hh) (fun j p o v hh => S.SEv.noConfusion hh)
            (fun j v hh => S.SEv.noConfusion hh)] at hprobe
          cases hprobe
      | drain _ _ =>
          rw [probe10 (fun k sc obs hh => S.SEv.noConfusion hh)
            (fun j r v hh => S.SEv.noConfusion hh) (fun j p o v hh => S.SEv.noConfusion hh)
            (fun j v hh => S.SEv.noConfusion hh)] at hprobe
          cases hprobe
      | flush _ _ _ _ _ =>
          rw [probe10 (fun k sc obs hh => S.SEv.noConfusion hh)
            (fun j r v hh => S.SEv.noConfusion hh) (fun j p o v hh => S.SEv.noConfusion hh)
            (fun j v hh => S.SEv.noConfusion hh)] at hprobe
          cases hprobe
      | evict =>
          rw [probe10 (fun k sc obs hh => S.SEv.noConfusion hh)
            (fun j r v hh => S.SEv.noConfusion hh) (fun j p o v hh => S.SEv.noConfusion hh)
            (fun j v hh => S.SEv.noConfusion hh)] at hprobe
          cases hprobe
      | crash _ =>
          rw [probe10 (fun k sc obs hh => S.SEv.noConfusion hh)
            (fun j r v hh => S.SEv.noConfusion hh) (fun j p o v hh => S.SEv.noConfusion hh)
            (fun j v hh => S.SEv.noConfusion hh)] at hprobe
          cases hprobe
      | fault _ _ =>
          rw [probe10 (fun k sc obs hh => S.SEv.noConfusion hh)
            (fun j r v hh => S.SEv.noConfusion hh) (fun j p o v hh => S.SEv.noConfusion hh)
            (fun j v hh => S.SEv.noConfusion hh)] at hprobe
          cases hprobe
      | glitch _ _ _ _ _ =>
          rw [probe10 (fun k sc obs hh => S.SEv.noConfusion hh)
            (fun j r v hh => S.SEv.noConfusion hh) (fun j p o v hh => S.SEv.noConfusion hh)
            (fun j v hh => S.SEv.noConfusion hh)] at hprobe
          cases hprobe
      | outside _ =>
          rw [probe10 (fun k sc obs hh => S.SEv.noConfusion hh)
            (fun j r v hh => S.SEv.noConfusion hh) (fun j p o v hh => S.SEv.noConfusion hh)
            (fun j v hh => S.SEv.noConfusion hh)] at hprobe
          cases hprobe
      | outsideRead =>
          rw [probe10 (fun k sc obs hh => S.SEv.noConfusion hh)
            (fun j r v hh => S.SEv.noConfusion hh) (fun j p o v hh => S.SEv.noConfusion hh)
            (fun j v hh => S.SEv.noConfusion hh)] at hprobe
          cases hprobe
      | trap _ _ _ _ _ =>
          rw [probe10 (fun k sc obs hh => S.SEv.noConfusion hh)
            (fun j r v hh => S.SEv.noConfusion hh) (fun j p o v hh => S.SEv.noConfusion hh)
            (fun j v hh => S.SEv.noConfusion hh)] at hprobe
          cases hprobe
      | flushDone _ =>
          rw [probe10 (fun k sc obs hh => S.SEv.noConfusion hh)
            (fun j r v hh => S.SEv.noConfusion hh) (fun j p o v hh => S.SEv.noConfusion hh)
            (fun j v hh => S.SEv.noConfusion hh)] at hprobe
          cases hprobe
      | wait _ _ _ _ _ =>
          rw [probe10 (fun k sc obs hh => S.SEv.noConfusion hh)
            (fun j r v hh => S.SEv.noConfusion hh) (fun j p o v hh => S.SEv.noConfusion hh)
            (fun j v hh => S.SEv.noConfusion hh)] at hprobe
          cases hprobe
      | splitTrap _ _ _ _ _ _ _ =>
          rw [probe10 (fun k sc obs hh => S.SEv.noConfusion hh)
            (fun j r v hh => S.SEv.noConfusion hh) (fun j p o v hh => S.SEv.noConfusion hh)
            (fun j v hh => S.SEv.noConfusion hh)] at hprobe
          cases hprobe
      | outsideOffer _ _ _ _ =>
          rw [probe10 (fun k sc obs hh => S.SEv.noConfusion hh)
            (fun j r v hh => S.SEv.noConfusion hh) (fun j p o v hh => S.SEv.noConfusion hh)
            (fun j v hh => S.SEv.noConfusion hh)] at hprobe
          cases hprobe
      | udTrap _ _ _ _ =>
          rw [probe10 (fun k sc obs hh => S.SEv.noConfusion hh)
            (fun j r v hh => S.SEv.noConfusion hh) (fun j p o v hh => S.SEv.noConfusion hh)
            (fun j v hh => S.SEv.noConfusion hh)] at hprobe
          cases hprobe
    · cases hss with
      | sampled h1 _ _ _ =>
          rw [hsamp, hspecf] at h1
          rcases h1 with hh | hh
          · cases hh
          · cases hh.1
      | exec _ _ _ _ _ _ _ _ _ =>
          rw [peek10 (fun a v hh => S.SEv.noConfusion hh)
            (fun i v hh => S.SEv.noConfusion hh)] at hpeek
          cases hpeek
      | call _ _ _ _ _ _ _ _ _ _ =>
          rw [peek10 (fun a v hh => S.SEv.noConfusion hh)
            (fun i v hh => S.SEv.noConfusion hh)] at hpeek
          cases hpeek
      | drain _ _ =>
          rw [peek10 (fun a v hh => S.SEv.noConfusion hh)
            (fun i v hh => S.SEv.noConfusion hh)] at hpeek
          cases hpeek
      | flush _ _ _ _ _ =>
          rw [peek10 (fun a v hh => S.SEv.noConfusion hh)
            (fun i v hh => S.SEv.noConfusion hh)] at hpeek
          cases hpeek
      | evict =>
          rw [peek10 (fun a v hh => S.SEv.noConfusion hh)
            (fun i v hh => S.SEv.noConfusion hh)] at hpeek
          cases hpeek
      | crash _ =>
          rw [peek10 (fun a v hh => S.SEv.noConfusion hh)
            (fun i v hh => S.SEv.noConfusion hh)] at hpeek
          cases hpeek
      | fault _ _ =>
          rw [peek10 (fun a v hh => S.SEv.noConfusion hh)
            (fun i v hh => S.SEv.noConfusion hh)] at hpeek
          cases hpeek
      | glitch _ _ _ _ _ =>
          rw [peek10 (fun a v hh => S.SEv.noConfusion hh)
            (fun i v hh => S.SEv.noConfusion hh)] at hpeek
          cases hpeek
      | spec _ _ _ _ =>
          rw [peek10 (fun a v hh => S.SEv.noConfusion hh)
            (fun i v hh => S.SEv.noConfusion hh)] at hpeek
          cases hpeek
      | outside _ =>
          rw [peek10 (fun a v hh => S.SEv.noConfusion hh)
            (fun i v hh => S.SEv.noConfusion hh)] at hpeek
          cases hpeek
      | outsideRead =>
          rw [peek10 (fun a v hh => S.SEv.noConfusion hh)
            (fun i v hh => S.SEv.noConfusion hh)] at hpeek
          cases hpeek
      | trap _ _ _ _ _ =>
          rw [peek10 (fun a v hh => S.SEv.noConfusion hh)
            (fun i v hh => S.SEv.noConfusion hh)] at hpeek
          cases hpeek
      | flushDone _ =>
          rw [peek10 (fun a v hh => S.SEv.noConfusion hh)
            (fun i v hh => S.SEv.noConfusion hh)] at hpeek
          cases hpeek
      | wait _ _ _ _ _ =>
          rw [peek10 (fun a v hh => S.SEv.noConfusion hh)
            (fun i v hh => S.SEv.noConfusion hh)] at hpeek
          cases hpeek
      | splitTrap _ _ _ _ _ _ _ =>
          rw [peek10 (fun a v hh => S.SEv.noConfusion hh)
            (fun i v hh => S.SEv.noConfusion hh)] at hpeek
          cases hpeek
      | outsideOffer _ _ _ _ =>
          rw [peek10 (fun a v hh => S.SEv.noConfusion hh)
            (fun i v hh => S.SEv.noConfusion hh)] at hpeek
          cases hpeek
      | udTrap _ _ _ _ =>
          rw [peek10 (fun a v hh => S.SEv.noConfusion hh)
            (fun i v hh => S.SEv.noConfusion hh)] at hpeek
          cases hpeek
    · have hmid2 : S.midSCan img os hw s (some (e, S.touchedWords img os s e)) c = true := hmid
      cases hss with
      | drain hk _ =>
          rw [midCan_drain10] at hmid2
          have hkc : _ = c := (decide_eq_true_eq.mp hmid2).1
          rw [hkc, hnone] at hk
          cases hk
      | sampled h1 _ _ _ =>
          rw [hsamp, hspecf] at h1
          rcases h1 with hh | hh
          · cases hh
          · cases hh.1
      | evict =>
          rw [midCan_evict10] at hmid2
          obtain ⟨rip, v, hex, -⟩ := decide_eq_true_eq.mp hmid2
          cases hex with
          | exec hk _ _ _ _ _ _ _ _ _ =>
              rw [hnone] at hk
              cases hk
      | exec _ _ _ _ _ _ _ _ _ =>
          rw [midCan10 (fun k p hh => S.SEv.noConfusion hh)
            (fun src v hh => S.SEv.noConfusion hh) (fun w hh => S.SEv.noConfusion hh)] at hmid2
          cases hmid2
      | call _ _ _ _ _ _ _ _ _ _ =>
          rw [midCan10 (fun k p hh => S.SEv.noConfusion hh)
            (fun src v hh => S.SEv.noConfusion hh) (fun w hh => S.SEv.noConfusion hh)] at hmid2
          cases hmid2
      | flush _ _ _ _ _ =>
          rw [midCan10 (fun k p hh => S.SEv.noConfusion hh)
            (fun src v hh => S.SEv.noConfusion hh) (fun w hh => S.SEv.noConfusion hh)] at hmid2
          cases hmid2
      | crash _ =>
          rw [midCan10 (fun k p hh => S.SEv.noConfusion hh)
            (fun src v hh => S.SEv.noConfusion hh) (fun w hh => S.SEv.noConfusion hh)] at hmid2
          cases hmid2
      | fault _ _ =>
          rw [midCan10 (fun k p hh => S.SEv.noConfusion hh)
            (fun src v hh => S.SEv.noConfusion hh) (fun w hh => S.SEv.noConfusion hh)] at hmid2
          cases hmid2
      | glitch _ _ _ _ _ =>
          rw [midCan10 (fun k p hh => S.SEv.noConfusion hh)
            (fun src v hh => S.SEv.noConfusion hh) (fun w hh => S.SEv.noConfusion hh)] at hmid2
          cases hmid2
      | spec _ _ _ _ =>
          rw [midCan10 (fun k p hh => S.SEv.noConfusion hh)
            (fun src v hh => S.SEv.noConfusion hh) (fun w hh => S.SEv.noConfusion hh)] at hmid2
          cases hmid2
      | outside _ =>
          rw [midCan10 (fun k p hh => S.SEv.noConfusion hh)
            (fun src v hh => S.SEv.noConfusion hh) (fun w hh => S.SEv.noConfusion hh)] at hmid2
          cases hmid2
      | outsideRead =>
          rw [midCan10 (fun k p hh => S.SEv.noConfusion hh)
            (fun src v hh => S.SEv.noConfusion hh) (fun w hh => S.SEv.noConfusion hh)] at hmid2
          cases hmid2
      | trap _ _ _ _ _ =>
          rw [midCan10 (fun k p hh => S.SEv.noConfusion hh)
            (fun src v hh => S.SEv.noConfusion hh) (fun w hh => S.SEv.noConfusion hh)] at hmid2
          cases hmid2
      | flushDone _ =>
          rw [midCan10 (fun k p hh => S.SEv.noConfusion hh)
            (fun src v hh => S.SEv.noConfusion hh) (fun w hh => S.SEv.noConfusion hh)] at hmid2
          cases hmid2
      | wait _ _ _ _ _ =>
          rw [midCan10 (fun k p hh => S.SEv.noConfusion hh)
            (fun src v hh => S.SEv.noConfusion hh) (fun w hh => S.SEv.noConfusion hh)] at hmid2
          cases hmid2
      | splitTrap _ _ _ _ _ _ _ =>
          rw [midCan10 (fun k p hh => S.SEv.noConfusion hh)
            (fun src v hh => S.SEv.noConfusion hh) (fun w hh => S.SEv.noConfusion hh)] at hmid2
          cases hmid2
      | outsideOffer _ _ _ _ =>
          rw [midCan10 (fun k p hh => S.SEv.noConfusion hh)
            (fun src v hh => S.SEv.noConfusion hh) (fun w hh => S.SEv.noConfusion hh)] at hmid2
          cases hmid2
      | udTrap _ _ _ _ =>
          rw [midCan10 (fun k p hh => S.SEv.noConfusion hh)
            (fun src v hh => S.SEv.noConfusion hh) (fun w hh => S.SEv.noConfusion hh)] at hmid2
          cases hmid2

end Gabbro.Core.Goal.M1.RefS
