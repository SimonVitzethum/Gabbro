module

public import Core.Lang.M0a.Proofs.Image.Compare.Transient
public import Core.Trusted.Platform.S.Relational

/-
  What an image keeps so that an observer at the level `ℓ` learns no answer above it: levels for its code (`Γ`), the
  bytes that may hold a secret (`hid`), and what its runs keep at calls, windows and loads.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- What the rows every text with a secret selects, and row 10, say of the hardware. -/
structure Quiet (hw : SHw) : Prop extends Tame hw where
  fixed : hw.freeTold = fun _ _ => false
  unsampled : hw.sampling = false
  division : hw.divStaleSafe = true
  stable : hw.stableHw = true
  processor : hw.cpuFaults = false
  declared : hw.noUndeclaredAccess = true
  resident : hw.residentPrivate = true
  unseen : hw.noPhysicalObservation = true
  onward : hw.noRestore = true
  whole : hw.noPartialReset = true

/-- The time of the processor tells nothing of the operands, or the text names that channel open: what `observe` asks to
    leave the operands out. -/
def Even (img : SImage) (hw : SHw) : Prop :=
  (img.decl.openTiming || hw.doit && (hw.fixedFreq || img.decl.openFrequency) && !hw.valPrefetch) = true

/-- The levels of the code of an image, with what they ask at its system calls: the call and its arguments are public
    but the word a send passes on; it leaves the flags in a register. -/
structure Veil (img : SImage) (hid : Nat → Bool) (Γ : Nat → Level) : Prop where
  levels : Levelled hid img.code Γ
  loaded : ∀ a i, img.code a = some i → (Γ a).wild i = true → ((Γ a).after hid i).Le (Γ (a + 1))
  start : ∀ r, (Γ 0).val r = none
  told : ∀ a e, img.reveals a e = false
  saved : ∀ a, img.code a = some .syscall → (Γ (a + 1)).pub .r11 = true → (Γ a).flags = true
  args : ∀ a, img.code a = some .syscall → ∀ r ∈ [GReg.rax, .rdi, .rsi, .r10, .r8, .r9], (Γ a).pub r = true
  payload : ∀ a, img.code a = some .syscall → (Γ a).pub .rdx = true ∨ (Γ a).val .rax = some 1
  back : ∀ a, img.code a = some .syscall → ∀ r ∈ [GReg.rax, .rdx, .rcx, .r11], (Γ (a + 1)).val r = none

/-- The label `l` flows into `ℓ`. -/
def Into (l ℓ : Nat) : Prop := l &&& ℓ = l

/-- What a run keeps of the levels: a word that is loaded from a place the text does not know, or in a domain the
    observer sees, is open, and so is every byte the host reads and every byte of a window onto a party the observer
    sees; a register that takes the answer to a question above `ℓ` is not public, a word sent to a channel within `ℓ`
    is; a started thread relies on its stack pointer alone; and a party above `ℓ` writes hidden bytes only. -/
structure Veiled (img : SImage) (ℓ : Nat) (hid : Nat → Bool) (Γ : Nat → Level) (tr : STrace) : Prop where
  loads : ∀ (i : Nat) (s : SState) (k rip : Nat) (t : Thread) (d : GReg) (o : Mem), tr[i]? = some (s, .exec k rip) →
    s.threads k = some t → img.code rip = some (.load d o) →
    ((Γ rip).place o = none ∨ ∃ d', tr.domainAt img k i = some d' ∧ Into (img.decl.level d') ℓ) → Open8 hid (t.addr o)
  answers : ∀ (i : Nat) (s : SState) (k n r q : Nat) (args : List Nat) (ps : List Pending) (t : Thread),
    tr[i]? = some (s, .call k n args r ps) → s.threads k = some t → img.io.input n args = some q →
    (Γ (t.rip + 1)).pub .rax = true → Into (img.decl.qlabel q) ℓ
  sends : ∀ (i : Nat) (s : SState) (k n r ch q v : Nat) (args : List Nat) (ps : List Pending) (t : Thread),
    tr[i]? = some (s, .call k n args r ps) → s.threads k = some t → img.io.output n args = some (ch, q, v) →
    Into (img.decl.channelLevel ch) ℓ → (Γ t.rip).pub .rdx = true
  reads : ∀ (i : Nat) (s : SState) (k n r a len : Nat) (args : List Nat) (ps : List Pending),
    tr[i]? = some (s, .call k n args r ps) → img.io.reads n args = some (a, len) →
    ∀ x, a ≤ x → x < a + len → hid x = false
  windows : ∀ (i : Nat) (s : SState) (k n r p b size : Nat) (w : Bool) (args : List Nat) (ps : List Pending),
    tr[i]? = some (s, .call k n args r ps) → img.io.grants n args = some (p, b, size, w) →
    partyWithin img ℓ p = true → ∀ x, b ≤ x → x < b + size ∨ x = b → hid x = false
  starts : ∀ (i : Nat) (s : SState) (k n r : Nat) (args : List Nat) (ps : List Pending),
    tr[i]? = some (s, .call k n args r ps) → img.io.spawns n = true →
    (Γ (args.getD 0 0)).flags = false ∧ ∀ q, (Γ (args.getD 0 0)).val q = none ∧
      ((Γ (args.getD 0 0)).pub q = true → q = .rsp)
  writes : ∀ (i : Nat) (s : SState) (p a v : Nat), tr[i]? = some (s, .outside p a v) →
    ¬ Into (img.decl.partyLabel p) ℓ → hid a = true
  looks : ∀ (i : Nat) (s : SState) (p a : Nat), tr[i]? = some (s, .outsideRead p a) →
    partyWithin img ℓ p = true → hid a = false

/-- **An image with levels tells an observer at `ℓ` nothing above it**, without time and, where the time of the
    processor is even, with it. -/
def VeiledSecure (ℓ : Nat) : Prop :=
  ∀ (img : SImage) (c : OsContract) (os : Os) (hw : SHw) (hid : Nat → Bool) (Γ : Nat → Level) (timed : Bool),
    img.io = blindContract.io → c.io = img.io → c.spawnCall = 3 → OsOk c os → Quiet hw →
    (timed = true → Even img hw) → Veil img hid Γ → (∀ tr, Runs img os hw tr → Veiled img ℓ hid Γ tr) →
    Secure img os hw ℓ timed

end Gabbro.Core.S
