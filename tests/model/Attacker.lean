import Core.Trusted.Platform.S.Machine
import Core.Trusted.Runs.CodeTransient
import Core.Trusted.Axiomatic.Vocabulary
import Machine

/-
  The attacker of the model. `explain` turns what an attack changed into steps of S and checks them; `gate`
  names the catalogue row that takes a step of the environment away; `image` gives its counterpart on the
  machines A and B. All matches name every constructor: a new step without a row or an image does not compile.
-/

namespace Gabbro.Tests
open Gabbro.Core.S

/-- A step the environment takes with no act of the program, as the tests replay it. -/
inductive Attack where
  | undWrite (a v : Nat)
  | undSet (k : Nat) (r : GReg) (v : Nat)
  | undRip (k npc : Nat)
  | undFlagsSet (k v : Nat)
  | undRead (a : Nat)
  | evictTorn (w mask : Nat)
  | crash
  | aliasPage (virt phys size : Nat)
  | evict (w : Nat)

def Attack.event (s : SState) : Attack → SEv
  | .undWrite a v => .undWrite 0 a v
  | .undSet k r v => .undSet k r v
  | .undRip k npc => .undRip k npc
  | .undFlagsSet k v => .undFlagsSet k v
  | .undRead a => .undRead 0 a
  | .evictTorn w mask => .evictTorn w mask
  | .crash => let _ := s; .crash
  | .aliasPage v p n => .aliasPage v p n
  | .evict w => .evict w

/-- One attack step on S, where the model has it. -/
def attack (os : Os) (hw : SHw) (s : SState) : Attack → Option SState
  | .undWrite a v => if hw.noUndeclaredAccess = false ∧ v < 256 then
      some ⟨s.threads, setByte s.mem a v, s.durable,
        (none, a / 8 * 8, read64 s.mem (a / 8 * 8), []) :: s.stale, s.starts, s.quot, s.flushing,
        s.mapped, s.offer, s.hist, s.stopping, s.aliases⟩ else none
  | .undSet k r v => match s.threads k with
    | none => none
    | some t => if hw.noUndeclaredAccess = false ∧ v < 2 ^ 64 ∧ t.done = false ∧ s.stopping = [] then
        some ⟨fun j => if j = k then some (t.set r v) else s.threads j, s.mem, s.durable,
          s.stale, s.starts, s.quot, s.flushing, s.mapped, s.offer, s.hist, s.stopping, s.aliases⟩ else none
  | .undRip k npc => match s.threads k with
    | none => none
    | some t => if hw.noUndeclaredAccess = false ∧ t.done = false ∧ s.stopping = [] then
        some ⟨fun j => if j = k then some { t with rip := npc } else s.threads j, s.mem, s.durable,
          s.stale, s.starts, s.quot, s.flushing, s.mapped, s.offer, s.hist, s.stopping, s.aliases⟩ else none
  | .undFlagsSet k v => match s.threads k with
    | none => none
    | some t => if hw.noUndeclaredAccess = false ∧ v < 2 ^ 64 then
        some { s with threads := fun j => if j = k then some { t with flags := flagsOfNat v } else s.threads j }
        else none
  | .undRead _ => if hw.noUndeclaredAccess = false then some s else none
  | .evictTorn w mask => if hw.persistAtomic8 = false then
      some ⟨s.threads, s.mem, fun x => if w * 8 ≤ x ∧ x < w * 8 + 8 ∧ os.persistent x = true ∧
          (mask / 2 ^ (x - w * 8)) % 2 = 1 then s.mem x else s.durable x, s.stale, s.starts,
        s.quot, s.flushing, s.mapped, s.offer, s.hist, s.stopping, s.aliases⟩ else none
  | .crash => if hw.crashes = true then some
      ⟨fun j => if j = 0 then some (Thread.start (os.restartRegs (s.starts + 1)) (os.restartFlags (s.starts + 1)))
          else none, fun x => if os.persistent x then s.durable x else 0,
        s.durable, s.stale.map (fun e => (e.1, e.2.1, e.2.2.1, [])), s.starts + 1, s.quot, [], os.loaded, [], s.hist,
        [], []⟩ else none
  | .aliasPage virt phys size => if hw.residentPrivate = false ∧ virt ≠ phys ∧ 0 < size ∧ virt + size ≤ 2 ^ 64 ∧
      phys + size ≤ 2 ^ 64 then some { s with aliases := (virt, phys, size) :: s.aliases } else none
  | .evict w => some ⟨s.threads, s.mem, fun x => if w * 8 ≤ x ∧ x < w * 8 + 8 ∧ os.persistent x = true then s.mem x
      else s.durable x, s.stale, s.starts, s.quot, s.flushing, s.mapped, s.offer, s.hist, s.stopping, s.aliases⟩

theorem attack_sound {code : Nat → Option SInstr} {os : Os} {hw : SHw} {s s' : SState} {x : Attack}
    (h : attack os hw s x = some s') : SStep code os hw s (x.event s) s' := by
  cases x with
  | undWrite a v =>
    simp only [attack] at h; split at h
    · rename_i c; cases h; exact .undWrite c.1 c.2
    · cases h
  | undSet k r v =>
    simp only [attack] at h; split at h
    · cases h
    · rename_i t ht; split at h
      · rename_i c; cases h
        exact .undSet c.1 c.2.1 ht c.2.2.1 (by rw [c.2.2.2]; intro ha; cases ha)
      · cases h
  | undRip k npc =>
    simp only [attack] at h; split at h
    · cases h
    · rename_i t ht; split at h
      · rename_i c; cases h
        exact .undRip c.1 ht c.2.1 (by rw [c.2.2]; intro ha; cases ha)
      · cases h
  | undFlagsSet k v =>
    simp only [attack] at h; split at h
    · cases h
    · rename_i t ht; split at h
      · rename_i c; cases h; exact .undFlagsSet c.1 c.2 ht
      · cases h
  | undRead a =>
    simp only [attack] at h; split at h
    · rename_i c; cases h; exact .undRead c
    · cases h
  | evictTorn w mask =>
    simp only [attack] at h; split at h
    · rename_i c; cases h; exact .evictTorn c
    · cases h
  | crash =>
    simp only [attack] at h; split at h
    · rename_i c; cases h; exact .crash c
    · cases h
  | aliasPage v p n =>
    simp only [attack] at h; split at h
    · rename_i c; cases h; exact .aliasPage c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2
    · cases h
  | evict w => cases h; exact .evict

/-- The rows that take a step of the environment away once all of them are selected; none where the step stays
    possible for every accepted program and the guarantees hold against it. -/
def gate : SEv → List Nat
  | .exec .. | .drain .. | .call .. | .miss .. | .flush .. | .evict .. | .trap .. | .flushDone .. | .wait .. | .offer ..
  | .stopNow .. | .outside .. | .outsideRead .. | .giveWin .. | .spec .. => []
  | .intr .. => [22]
  | .crash => [8]
  | .fault .. => [3]
  | .glitch .. | .glitchPc .. => [7]
  | .sampled .. => [12, 15]
  | .undWrite .. | .undRead .. | .undSet .. | .undRip .. | .undRegRead .. | .undFlagsRead .. | .undFlagsSet .. => [24]
  | .copyOut .. | .aliasPage .. => [25]
  | .physObs .. | .physObsCF .. => [26]
  | .restore | .fork => [27]
  | .evictTorn .. | .flushTorn .. => [11]
  | .clockJump .. => [28]
  | .hwFlip .. => [29]
  | .resetDev .. | .crashWarm => [30]

/-- Row 24 takes every undeclared access away, so an accepted program is not promised anything against it. -/
theorem gate_undeclared {code : Nat → Option SInstr} {os : Os} {hw : SHw} {s s' : SState} {e : SEv}
    (hg : gate e = [24]) (on : hw.noUndeclaredAccess = true) : ¬ SStep code os hw s e s' := by
  intro h
  cases h <;> first
    | (rename hw.noUndeclaredAccess = false => c; rw [on] at c; cases c)
    | (dsimp only [gate] at hg; cases hg)

/-- A step of the environment on machine A or B that stands for a step on S: its constructor there. -/
structure Image where
  a : Option (Lean.Name)
  b : Option (Lean.Name)

open Gabbro.Core.Ref Gabbro.Core.Axiomatic in
/-- The counterpart of a step of the environment of S on A and on B; `none` where the machine has no such thing. -/
def image : SEv → Image
  | .exec .. | .drain .. | .call .. | .miss .. | .flush .. | .trap .. | .wait .. | .stopNow .. => ⟨none, none⟩
  | .evict .. | .flushDone .. | .evictTorn .. | .flushTorn .. => ⟨some ``Step.writeBack, some ``Ev.writeBack⟩
  | .crash => ⟨some ``Step.crash, some ``Ev.crash⟩
  | .crashWarm => ⟨some ``Step.crashWarm, some ``Ev.crashWarm⟩
  | .fault .. => ⟨some ``Step.fault, some ``Ev.fault⟩
  | .glitch .. => ⟨some ``CEv.glitch, some ``Ev.glitch⟩
  | .glitchPc .. => ⟨some ``CEv.glitchPc, some ``Ev.glitchPc⟩
  | .spec .. | .sampled .. => ⟨some ``CEv.spec, some ``Ev.spec⟩
  | .outside .. | .outsideRead .. => ⟨some ``Step.access, some ``Ev.access⟩
  | .offer .. | .intr .. => ⟨some ``Step.recv, some ``Ev.recv⟩
  | .giveWin .. => ⟨some ``Step.grant, some ``Ev.grant⟩
  | .undWrite .. => ⟨some ``Step.undWrite, some ``Ev.undWrite⟩
  | .undRead .. => ⟨some ``Step.undRead, some ``Ev.undRead⟩
  | .undSet .. | .undRip .. | .undFlagsSet .. => ⟨some ``CEv.undSet, some ``Ev.undSet⟩
  | .undRegRead .. | .undFlagsRead .. => ⟨some ``CEv.undRegRead, some ``Ev.undRegRead⟩
  | .copyOut .. => ⟨some ``Step.copyOut, some ``Ev.copyOut⟩
  | .aliasPage .. => ⟨some ``Step.aliasPage, some ``Ev.aliasPage⟩
  | .physObs .. => ⟨some ``Step.physObs, some ``Ev.physObs⟩
  | .physObsCF .. => ⟨some ``CEv.physObsCF, some ``Ev.physObsCF⟩
  | .restore => ⟨some ``CEv.restore, some ``Ev.restore⟩
  | .fork => ⟨some ``Step.fork, some ``Ev.fork⟩
  | .clockJump .. => ⟨some ``CEv.clockJump, some ``Ev.clockJump⟩
  | .hwFlip .. => ⟨some ``Step.hwFlip, some ``Ev.hwFlip⟩
  | .resetDev .. => ⟨some ``Step.resetDev, some ``Ev.resetDev⟩

end Gabbro.Tests
