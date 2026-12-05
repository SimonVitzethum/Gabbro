module

public import Core.Trusted.Platform.S.Prob

/-
  The statements about S that concern devices, faults and systems of programs. Devices are emulated behind
  system calls: every device site of a program is a marked system call, and the code makes no system call
  that is not marked. Faults the program declares masked are masked: a run with at most the declared number
  of faults has a fault-free run in which every thread received and sent at least the same, up to the point
  at which it detected a fault. Programs linked by channels, each on its own S under the operating system
  that carries the links, keep progress: when the links go up from lower to higher programs, a thread that
  has not exited advances again in an extension of the system run.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- Device effects follow the sites of the program: every site is a marked system call, and every system
    call the code makes is marked, as a device site of the program or another operation of the language. -/
def EffectsFaithful (img : SImage) (os : Os) (hw : SHw) : Prop :=
  (∀ site, site < img.decl.sites → ∃ rip, img.code rip = some .syscall ∧ img.ann rip = some (.effect site)) ∧
  ∀ tr, Runs img os hw tr → ∀ (i : Nat) (s : SState) k n args r ps, tr[i]? = some (s, SEv.call k n args r ps) →
    ∃ t o, s.threads k = some t ∧ img.ann t.rip = some o ∧ ∀ site, o = .effect site → site < img.decl.sites

/-- The fault events of a trace. -/
def faultsIn (tr : STrace) : Nat :=
  (tr.filter fun p => match p.2 with
    | .fault .. => true
    | _ => false).length

/-- The operations of a thread before it first marks the point `p`; all of them when `p` is none. -/
def beforeMarkS (p : Option Nat) (ops : List SOpV) : List SOpV :=
  match p with
  | none => ops
  | some p => ops.takeWhile fun o => match o with
    | .mark p' => p' != p
    | _ => true

/-- A send or a receipt. -/
def SOpV.isSend : SOpV → Bool
  | .send .. => true
  | _ => false

def SOpV.isRecv : SOpV → Bool
  | .recv .. => true
  | _ => false

/-- Faults are masked on S: with the declared bound `k` and detection point `p`, every run with at most `k`
    faults has a fault-free run in which every thread received and sent at least what it did, in order, up
    to the point at which it detected a fault. -/
def FaultsMasked (img : SImage) (os : Os) (hw : SHw) : Prop :=
  ∀ k p, img.decl.faults = some (k, p) → ∀ tr, Runs img os hw tr → faultsIn tr ≤ k →
    ∃ tr', Runs img os hw tr' ∧ faultsIn tr' = 0 ∧ ∀ t,
      (beforeMarkS p (threadOps img tr t)).filter SOpV.isSend <+: (threadOps img tr' t).filter SOpV.isSend ∧
      (beforeMarkS p (threadOps img tr t)).filter SOpV.isRecv <+: (threadOps img tr' t).filter SOpV.isRecv

/-- A link: channel `ch₁` of program `a` joined to channel `ch₂` of program `b`. -/
structure SLink where
  a : Nat
  ch₁ : Nat
  b : Nat
  ch₂ : Nat

/-- The two ends of a link, each with its program, channel, peer program and peer channel. -/
def SLink.ends (l : SLink) : List (Nat × Nat × Nat × Nat) := [(l.a, l.ch₁, l.b, l.ch₂), (l.b, l.ch₂, l.a, l.ch₁)]

/-- The step at `i` of a trace sends the value `v` on channel `ch`. -/
def SendsOn (img : SImage) (tr : STrace) (i ch v : Nat) : Prop := ∃ l q r, tr.op img i = some (.send ch l q r v)

/-- The step at `j` of a trace receives the value `v` on the linked channel `ch` (its question). -/
def RecvsOn (img : SImage) (tr : STrace) (j ch v : Nat) : Prop := ∃ l, tr.op img j = some (.recv ch l v)

/-- A system run: a run of each program, and a delivery of linked sends: every delivered send arrives as a
    receipt of the same value on the peer channel, and every receipt on a linked channel is a delivered
    send. -/
def SysRun (imgs : Nat → SImage) (oss : Nat → Os) (hws : Nat → SHw) (n : Nat) (w : List SLink)
    (trs : Nat → STrace) (dlv : Nat → Nat → Option Nat) : Prop :=
  (∀ k, k < n → Runs (imgs k) (oss k) (hws k) (trs k)) ∧
  ∀ l ∈ w, ∀ e ∈ l.ends,
    (∀ i j v, dlv e.1 i = some j → SendsOn (imgs e.1) (trs e.1) i e.2.1 v → RecvsOn (imgs e.2.2.1) (trs e.2.2.1) j e.2.2.2 v) ∧
    ∀ j v, RecvsOn (imgs e.2.2.1) (trs e.2.2.1) j e.2.2.2 v → ∃ i, dlv e.1 i = some j ∧ SendsOn (imgs e.1) (trs e.1) i e.2.1 v

/-- The system kept on S: when the links go up from lower to higher programs, in every system run without
    a crash, a thread of a program that has not exited advances again (a step that is not waiting for a lock)
    in an extension of the system run without a crash that keeps every delivery. -/
def SystemKept (imgs : Nat → SImage) (oss : Nat → Os) (hws : Nat → SHw) (n : Nat) (w : List SLink) : Prop :=
  (∀ l ∈ w, l.a < l.b) → ∀ trs dlv, SysRun imgs oss hws n w trs dlv →
    (∀ k (i : Nat) (s : SState), k < n → (trs k)[i]? ≠ some (s, SEv.crash)) →
    ∀ k t th, k < n → ((trs k).getLast?.map fun p => p.1.threads t) = some (some th) → th.done = false →
      ∃ trs' dlv', SysRun imgs oss hws n w trs' dlv' ∧ (∀ k', k' < n → trs k' <+: trs' k') ∧
        (∀ k' i j, dlv k' i = some j → dlv' k' i = some j) ∧ (∀ k' (i : Nat) (s : SState), k' < n → (trs' k')[i]? ≠ some (s, SEv.crash)) ∧
        ∃ i, (trs k).length ≤ i ∧ (trs' k).thread i = some t ∧ ∀ lk, (trs' k).op (imgs k) i ≠ some (.spin lk)

end Gabbro.Core.S
