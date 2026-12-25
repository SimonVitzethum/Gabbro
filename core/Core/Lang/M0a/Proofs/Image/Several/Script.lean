module

public import Core.Lang.M0a.Proofs.Image.Several.Sight

/-
  What a text has to show for one thread alone (`Case`): at each place its next instruction works on bytes the thread
  owns, or is a step at a lock that fits where the thread stands, and the place after it is again one of the text,
  whatever the others wrote into what the thread learns.
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

/-- The mark of an instruction that does nothing at a lock, names no atomic access and waits for no thread. -/
def Quiet (a : Option SOp) : Prop :=
  ∀ o, a = some o → o ≠ .atomic ∧ (∀ l r, o ≠ .acquire l r) ∧ (∀ l, o ≠ .release l) ∧ ∀ c, o ≠ .join c

/-- Whether the buffer is known to be empty after an instruction. -/
def cleaned (i : SInstr) (c : Prop) : Prop :=
  match i with
  | .mfence => True
  | .store .. => False
  | _ => c

/-- The call the thread stands at touches only bytes `P`, gives the outside no window, and stops no thread. -/
structure CallsIn (img : SImage) (n : Nat) (args : List Nat) (P : Nat → Prop) : Prop where
  within : ∀ a len, img.io.reads n args = some (a, len) ∨ img.io.fills n args = some (a, len) →
    ∀ b, a ≤ b → b < a + len → P b
  grants : img.io.grants n args = none
  stops : img.io.stops n = false

/-- A local instruction that cannot trap where the thread may touch what it reaches: its quotient fits a word, and what
    it reaches is a word of memory. -/
def Sure (t : Thread) (i : SInstr) : Prop :=
  (∀ r, i = .div r → t.reg r ≠ 0 ∧ (t.reg .rdx * wordMod + t.reg .rax) / t.reg r < wordMod) ∧
    ∀ a, reach t i = some a → 8 ∣ a

theorem word_lt (v : Nat) : word v < 2 ^ 64 := Nat.mod_lt _ (Nat.two_pow_pos 64)

theorem all_words : 8 * 2 ^ 61 = 2 ^ 64 := (Nat.pow_add 2 3 61).symm

/-- A range of whole words that keeps the end of the addresses. -/
def Whole (q : Nat × Nat) : Prop := 8 ∣ q.1 ∧ 8 ∣ q.2 ∧ q.1 + q.2 ≤ 2 ^ 47

/-- The call gives no memory back, looks for no answer, and does not wait where a signal may end it. -/
structure Mute (os : Os) (n : Nat) (args : List Nat) : Prop where
  back : os.unmaps n args = none
  looks : os.looks n args = false
  blocks : os.blocks n args = false ∨ os.signals = false

/-- The thread `t` after a look that found no answer. -/
def missed (hw : SHw) (t : Thread) : Thread :=
  (((((t.set .rax 0).set .rdx 0).set .rcx (hw.retAddr (t.rip + 1))).set .r11 (hw.rflags t.flags)).next)

/-- The thread `t` after a wait that a signal ended. -/
def woken (hw : SHw) (t : Thread) : Thread :=
  ((((t.set .rax (wordMod - 4)).set .rcx (hw.retAddr (t.rip + 1))).set .r11 (hw.rflags t.flags)).next)

/-- The thread `t` after a call answered with `r`. -/
def called (os : Os) (hw : SHw) (t : Thread) (r : Nat) : Thread :=
  let tc : Thread := { t with
    reg := fun q => word (os.callRegs (t.reg .rax) t.args t.reg t.flags q),
    flags := os.callFlags (t.reg .rax) t.args t.reg t.flags }
  (((tc.set .rax r).set .rcx (hw.retAddr (t.rip + 1))).set .r11 (hw.rflags t.flags)).next

/-- How a thread comes from one place to the next: an instruction or an answered call, a look that found no answer, a
    wait a signal ended, or the call that ends the thread. -/
inductive How where
  | on
  | miss
  | intr
  | gone

/-- The next instruction of thread `k`, which sees `σ`, and what holds after it; `P` are the places of the text it may
    come to, by how it comes there. The call that ends a thread is asked for at its own place. -/
inductive Case (img : SImage) (os : Os) (hw : SHw) (W : Sites) (P : How → Nat → Sight → Prop) (k : Nat)
    (σ : Sight) : Prop where
  | step {i : SInstr} : img.code σ.t.rip = some i → Local i → Sure σ.t i →
      (∀ a, reach σ.t i = some a → ∀ b, a ≤ b → b < a + 8 → σ.own b) → Quiet (img.ann σ.t.rip) →
      (∀ start t' m', Exec hw start σ.val σ.t i t' m' →
        P .on k ⟨norm t', σ.own, mask σ.own (t'.view m'), σ.stand, cleaned i σ.clean, σ.alone, σ.deal⟩) →
      Case img os hw W P k σ
  /-- A look at the number the lock serves: the thread learns whether it is its own. -/
  | look {l v : Nat} {o : Mem} {d : GReg} : img.code σ.t.rip = some (.locked .cmpxchg o d) → σ.t.addr o = 8 * W.turn l →
      σ.t.reg .rax = v → σ.t.reg d = v → v < 2 ^ 64 → σ.stand l = .waits v → img.ann σ.t.rip = none →
      P .on k ⟨{ σ.t.next with flags := cmpFlags v v }, σ.own, σ.val, Function.update σ.stand l .turn, True, σ.alone,
        σ.deal⟩ →
      (∀ u, u ≠ v → u < 2 ^ 64 →
        P .on k ⟨{ (σ.t.set .rax u).next with flags := cmpFlags v u }, σ.own, σ.val, σ.stand, True, σ.alone, σ.deal⟩) →
      Case img os hw W P k σ
  /-- The thread enters the queue and learns its number. -/
  | enter {l : Nat} {o : Mem} {d : GReg} : img.code σ.t.rip = some (.locked .xadd o d) → σ.t.addr o = 8 * W.next l →
      σ.t.reg d = 1 → σ.stand l = .out → img.ann σ.t.rip = none →
      (∀ v fl, v < 2 ^ 64 → P .on k ⟨{ (σ.t.set d v).next with flags := fl }, σ.own, σ.val,
        Function.update σ.stand l (.waits v), True, σ.alone, σ.deal⟩) →
      Case img os hw W P k σ
  /-- The thread takes the lock, and with it the bytes the lock keeps, whatever they hold. -/
  | take {l : Nat} {i : SInstr} : img.code σ.t.rip = some i → Local i → Sure σ.t i → reach σ.t i = none →
      img.ann σ.t.rip = some (.acquire l (W.rank l)) → σ.stand l = .turn →
      (∀ l', σ.stand l' = .holds → W.rank l' < W.rank l) →
      (∀ start t' m' val, Exec hw start σ.val σ.t i t' m' → (∀ b, σ.own b → val b = σ.val b) →
        P .on k ⟨norm t', fun b => W.keeps l b ∨ σ.own b, mask (fun b => W.keeps l b ∨ σ.own b) val,
          Function.update σ.stand l .holds, cleaned i σ.clean, σ.alone, σ.deal⟩) →
      Case img os hw W P k σ
  /-- The thread leaves the lock and what it keeps. -/
  | leave {l : Nat} {o : Mem} {d : GReg} : img.code σ.t.rip = some (.locked .xadd o d) → σ.t.addr o = 8 * W.turn l →
      σ.t.reg d = 1 → img.ann σ.t.rip = some (.release l) → σ.stand l = .holds → (∀ b, W.keeps l b → σ.own b) →
      (∀ v fl, v < 2 ^ 64 → P .on k ⟨{ (σ.t.set d v).next with flags := fl }, fun b => ¬ W.keeps l b ∧ σ.own b,
        mask (fun b => ¬ W.keeps l b ∧ σ.own b) σ.val, Function.update σ.stand l .out, True, σ.alone, σ.deal⟩) →
      Case img os hw W P k σ
  | call : img.code σ.t.rip = some .syscall → os.exits (σ.t.reg .rax) = false →
      (∀ h, os.spawn h (σ.t.reg .rax) σ.t.args = none) → (∀ r, os.maps (σ.t.reg .rax) σ.t.args r = none) →
      os.unmaps (σ.t.reg .rax) σ.t.args = none →
      CallsIn img (σ.t.reg .rax) σ.t.args σ.own → Quiet (img.ann σ.t.rip) →
      (∀ r, r < 2 ^ 64 → P .on k ⟨called os hw σ.t r, σ.own, σ.val, σ.stand, σ.clean, σ.alone, σ.deal⟩) →
      (os.looks (σ.t.reg .rax) σ.t.args = true → P .miss k { σ with t := missed hw σ.t }) →
      (os.blocks (σ.t.reg .rax) σ.t.args = true → os.signals = true → P .intr k { σ with t := woken hw σ.t }) →
      Case img os hw W P k σ
  /-- The thread ends, outside every queue. -/
  | exit : img.code σ.t.rip = some .syscall → os.exits (σ.t.reg .rax) = true →
      (∀ h, os.spawn h (σ.t.reg .rax) σ.t.args = none) → (∀ r, os.maps (σ.t.reg .rax) σ.t.args r = none) →
      Mute os (σ.t.reg .rax) σ.t.args →
      CallsIn img (σ.t.reg .rax) σ.t.args σ.own → Quiet (img.ann σ.t.rip) → σ.clean →
      (∀ l, σ.stand l = .out) → σ.deal.due σ.own σ.val → P .gone k σ → Case img os hw W P k σ
  /-- The thread starts another, gives it the bytes `Q`, and agrees with it that it leaves `R`; or the host refuses. -/
  | spawn (Q : Nat → Prop) (R : (Nat → Prop) → Bytes → Prop) : img.code σ.t.rip = some .syscall →
      os.exits (σ.t.reg .rax) = false →
      (∀ r, os.maps (σ.t.reg .rax) σ.t.args r = none) → Mute os (σ.t.reg .rax) σ.t.args →
      CallsIn img (σ.t.reg .rax) σ.t.args σ.own → Quiet (img.ann σ.t.rip) → (∀ b, Q b → σ.own b) →
      (∀ r h v m, os.answer h (σ.t.reg .rax) σ.t.args v m r [] → os.spawn h (σ.t.reg .rax) σ.t.args = none →
        P .on k ⟨called os hw σ.t r, σ.own, σ.val, σ.stand, σ.clean, σ.alone, σ.deal⟩) →
      (∀ r h entry sp, r < 2 ^ 64 - 1 → σ.deal.kids r = none → os.spawn h (σ.t.reg .rax) σ.t.args = some (entry, sp) →
        P .on k ⟨called os hw σ.t r, fun b => ¬ Q b ∧ σ.own b, mask (fun b => ¬ Q b ∧ σ.own b) σ.val,
          σ.stand, True, False, σ.deal.started r ⟨(entry, σ.t.args.getD 2 0), R⟩⟩) →
      (∀ j h entry sp, j ≠ k → os.spawn h (σ.t.reg .rax) σ.t.args = some (entry, sp) →
        P .on j ⟨⟨entry, fun q => if q = .rsp then word sp
            else word (os.spawnRegs (σ.t.reg .rax) σ.t.args σ.t.reg σ.t.flags q),
          os.spawnFlags (σ.t.reg .rax) σ.t.args σ.t.reg σ.t.flags, [], false,
            (entry, σ.t.args.getD 2 0), false⟩,
          Q, mask Q σ.val, fun _ => .out, True, False, ⟨R, fun _ => none⟩⟩) →
      img.io.input (σ.t.reg .rax) σ.t.args = none →
      Case img os hw W P k σ
  /-- The thread waits for the end of thread `j`, which it started, and owns what that one left. -/
  | join {c j : Nat} {g : GReg} {K : Kid} : img.code σ.t.rip = some .syscall → os.exits (σ.t.reg .rax) = false →
      (∀ h, os.spawn h (σ.t.reg .rax) σ.t.args = none) → (∀ r, os.maps (σ.t.reg .rax) σ.t.args r = none) →
      Mute os (σ.t.reg .rax) σ.t.args →
      CallsIn img (σ.t.reg .rax) σ.t.args σ.own → img.ann σ.t.rip = some (.join g) ∧ σ.t.reg g = c →
      os.awaits (σ.t.reg .rax) σ.t.args = some j → σ.deal.kids j = some K → img.decl.ctxOf K.entry = some c →
      (∀ r own val, r < 2 ^ 64 → (∀ b, σ.own b → val b = σ.val b) → (∀ b, own b → ¬ σ.own b) →
        K.brings own (mask own val) →
        P .on k ⟨called os hw σ.t r, fun b => own b ∨ σ.own b, mask (fun b => own b ∨ σ.own b) val, σ.stand, σ.clean,
          σ.alone, σ.deal.joined j⟩) →
      Case img os hw W P k σ
  /-- The thread asks for memory: what it gets is nobody's, and apart from what the image was loaded with. -/
  | map : img.code σ.t.rip = some .syscall → os.exits (σ.t.reg .rax) = false →
      (∀ h, os.spawn h (σ.t.reg .rax) σ.t.args = none) → os.fixed (σ.t.reg .rax) = false →
      Mute os (σ.t.reg .rax) σ.t.args → CallsIn img (σ.t.reg .rax) σ.t.args σ.own → Quiet (img.ann σ.t.rip) →
      (∀ r q, os.maps (σ.t.reg .rax) σ.t.args r = some q → Whole q) →
      (∀ r a len val, r < 2 ^ 64 → os.maps (σ.t.reg .rax) σ.t.args r = some (a, len) →
        (∀ b, a ≤ b ∧ b < a + len → ¬ σ.own b) → (∀ q ∈ os.loaded, a + len ≤ q.1 ∨ q.1 + q.2 ≤ a) →
        (∀ b, σ.own b → val b = σ.val b) →
        (∀ b, a ≤ b ∧ b < a + len → os.persistent b = false → os.zeroesMaps = true → val b = 0) →
        P .on k ⟨called os hw σ.t r, fun b => (a ≤ b ∧ b < a + len) ∨ σ.own b,
          mask (fun b => (a ≤ b ∧ b < a + len) ∨ σ.own b) val, σ.stand, σ.clean, σ.alone, σ.deal⟩) →
      (∀ r, r < 2 ^ 64 → os.maps (σ.t.reg .rax) σ.t.args r = none →
        P .on k ⟨called os hw σ.t r, σ.own, σ.val, σ.stand, σ.clean, σ.alone, σ.deal⟩) →
      Case img os hw W P k σ
  /-- The thread gives memory back that it owns; the host may refuse. -/
  | unmap {a len : Nat} : img.code σ.t.rip = some .syscall → os.exits (σ.t.reg .rax) = false →
      (∀ h, os.spawn h (σ.t.reg .rax) σ.t.args = none) → (∀ r, os.maps (σ.t.reg .rax) σ.t.args r = none) →
      os.unmaps (σ.t.reg .rax) σ.t.args = some (a, len) → (a, len) ∉ os.loaded →
      os.looks (σ.t.reg .rax) σ.t.args = false →
      os.blocks (σ.t.reg .rax) σ.t.args = false ∨ os.signals = false →
      CallsIn img (σ.t.reg .rax) σ.t.args σ.own → Quiet (img.ann σ.t.rip) →
      (∀ b, a ≤ b ∧ b < a + len → σ.own b ∧ ∀ l, ¬ W.keeps l b) →
      (∀ r, r < 2 ^ 64 → P .on k ⟨called os hw σ.t r, σ.own, σ.val, σ.stand, σ.clean, σ.alone, σ.deal⟩) →
      P .on k ⟨called os hw σ.t 0, fun b => ¬ (a ≤ b ∧ b < a + len) ∧ σ.own b,
        mask (fun b => ¬ (a ≤ b ∧ b < a + len) ∧ σ.own b) σ.val, σ.stand, σ.clean, σ.alone, σ.deal⟩ →
      Case img os hw W P k σ

variable {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {B B' : Book} {g : Ring}
  {a b i j k l m n nn r rip w v : Nat} {args : List Nat} {s s' : SState} {t t' : Thread} {p : Pending} {e e' : SEv}
  {P : Nat → Sight → Prop} {Q : Nat → Prop} {σ : Sight} {ι : SInstr} {o : Option Nat}

theorem read_acquire {q : SOp} (h : q.read t = .acquire l r) : q = .acquire l r := by
  cases q <;> first | (cases h; rfl) | cases h

theorem read_release {q : SOp} (h : q.read t = .release l) : q = .release l := by
  cases q <;> first | (cases h; rfl) | cases h

theorem Quiet.no {q : SOpV} (h : Quiet (img.ann rip))
    (h1 : (img.ann rip).bind (fun q => (some t).map fun t => q.read t) = some q) :
    (∀ l r, q ≠ .acquire l r) ∧ ∀ l, q ≠ .release l := by
  cases h2 : img.ann rip with
  | none =>
    rw [h2] at h1
    cases h1
  | some c =>
    rw [h2] at h1
    cases h1
    obtain ⟨_, h3, h4, _⟩ := h c h2
    exact ⟨fun l r h5 => h3 l r (read_acquire h5), fun l h5 => h4 l (read_release h5)⟩

theorem op_exec (hn : tr[n]? = some (s, .exec k rip)) (ht : s.threads k = some t) :
    tr.op img n = (img.ann rip).bind fun q => (some t).map fun t => q.read t := by
  rw [STrace.op, hn]
  show (img.ann rip).bind (fun q => (s.threads k).map _) = _
  rw [ht]

theorem quiet_exec (hn : tr[n]? = some (s, .exec k rip)) (ht : s.threads k = some t) (h : Quiet (img.ann rip)) :
    NoLock tr img n :=
  fun l => ⟨fun r h1 => (h.no ((op_exec hn ht).symm.trans h1)).1 l r rfl,
    fun h1 => (h.no ((op_exec hn ht).symm.trans h1)).2 l rfl⟩

theorem bare_exec (hn : tr[n]? = some (s, .exec k rip)) (ht : s.threads k = some t) (h : img.ann rip = none) :
    tr.op img n = none := by rw [op_exec hn ht, h]; rfl

/-- A local instruction touches the bytes it reaches, and nothing atomically. -/
theorem plain_local (hn : tr[n]? = some (s, .exec k rip)) (ht : s.threads k = some t) (hi : img.code rip = some ι)
    (hl : Local ι) (h1 : ∀ a, reach t ι = some a → ∀ b, a ≤ b → b < a + 8 → B.own b = some k)
    (h2 : img.ann rip ≠ some .atomic) : Plain tr img B n := by
  have ha : isAtomicMark (img.ann rip) = false := by
    cases h3 : img.ann rip with
    | none => rfl
    | some q => cases q <;> first | rfl | exact absurd h3 h2
  have hacc : ∀ c, tr.access img n = some c → c.thread = k ∧ c.atomic = false ∧ reach t ι = some c.addr := by
    intro c hc
    rw [STrace.access, hn] at hc
    change (s.threads k).bind _ = _ at hc
    rw [ht, Option.bind_some, hi] at hc
    cases ι <;> first
      | exact absurd rfl (hl.1 _ _ _)
      | (cases hc; exact ⟨rfl, by rw [ha]; rfl, rfl⟩)
      | cases hc
  intro y hy
  rw [STrace.touches, hn] at hy
  change y ∈ (tr.access img n).toList.map _ at hy
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
  obtain ⟨h3, h4, h5⟩ := hacc c (Option.mem_toList.mp hc)
  exact ⟨rfl, h4, fun b h6 h7 => (h1 _ h5 b h6 h7).trans (congrArg some h3.symm)⟩

theorem handed_none {own : Nat → Option Nat} : handed own Q none b = some k ↔ ¬ Q b ∧ own b = some k := by
  by_cases h : Q b
  · rw [handed_in h]
    exact ⟨nofun, fun h1 => absurd h h1.1⟩
  · rw [handed_out h]
    exact ⟨fun h1 => ⟨h, h1⟩, And.right⟩

theorem handed_some {own : Nat → Option Nat} : handed own Q (some k) b = some k ↔ Q b ∨ own b = some k := by
  by_cases h : Q b
  · rw [handed_in h]
    exact ⟨fun _ => .inl h, fun _ => rfl⟩
  · rw [handed_out h]
    exact ⟨.inr, fun h1 => h1.resolve_left h⟩

theorem live_of (h : World tr img W n B s) (ht : s.threads k = some t) (hd : t.done = false) : B.live k :=
  (h.runs k).mpr ⟨t, ht, hd⟩

/-- Where a thread stands at the other locks when it moves at one. -/
theorem stands_update {st : Nat → Stand} {st' : Stand} {own : Nat → Option Nat} {pend : Nat → List Nat} {g : Ring}
    (h : ∀ l, Stands tr img n (W.turn l) (B.ring l) k (st l))
    (h1 : Stands tr img (n + 1) (W.turn l) g k st') (l' : Nat) :
    Stands tr img (n + 1) (W.turn l') ((B.turn l g own pend).ring l') k (Function.update st l st' l') := by
  by_cases hll : l' = l
  · subst hll
    rw [turn_same, Function.update_self]
    exact h1
  · rw [turn_other hll, Function.update_of_ne hll]
    exact (h l').mono

end Gabbro.Core.S.Ledger
