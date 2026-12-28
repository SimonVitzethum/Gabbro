module

public import Mathlib.Data.List.Forall2
public import Core.Trusted.Platform.S.Steps

/-
  Levels for the code of an image on machine S: what each register, the flags and each byte of memory may tell at each
  instruction. A thread that reads secrets and one that reads others in their place do the same steps and show the same,
  but for the operands of arithmetic and the words that memory moves; a transient run too, where a barrier stands
  behind each load whose address the text does not know.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- What is known before an instruction: which registers are public, whether the flags are, and the value of the
    registers the text itself has just set. -/
structure Level where
  pub : GReg → Bool
  flags : Bool
  val : GReg → Option Nat

namespace Level

/-- Register `d` gets a word that is public (`b`), and `v` where the text knows it. -/
def put (A : Level) (d : GReg) (b : Bool) (v : Option Nat) : Level :=
  { A with pub := fun q => if q = d then b else A.pub q, val := fun q => if q = d then v else A.val q }

/-- What `B` relies on is known in `A`. -/
structure Le (A B : Level) : Prop where
  pub : ∀ r, B.pub r = true → A.pub r = true
  flags : B.flags = true → A.flags = true
  val : ∀ r v, B.val r = some v → A.val r = some v

/-- The address of an operand, where the text knows it. -/
def place (A : Level) (o : Mem) : Option Nat := (A.val o.base).map fun b => word (b + o.disp)

end Level

/-- The eight bytes at `a` are open. -/
def Open8 (hid : Nat → Bool) (a : Nat) : Prop := ∀ x, a ≤ x → x < a + 8 → hid x = false

/-- The eight bytes at `a` are hidden. -/
def Hid8 (hid : Nat → Bool) (a : Nat) : Prop := ∀ x, a ≤ x → x < a + 8 → hid x = true

/-- Two memories that differ in hidden bytes only. -/
def SameMem (hid : Nat → Bool) (m m' : Bytes) : Prop := ∀ x, hid x = false → m x = m' x

/-- Two waiting stores to the same bytes: the same word, or a word of which every byte is hidden. -/
structure SamePending (hid : Nat → Bool) (p p' : Pending) : Prop where
  addr : p.addr = p'.addr
  length : p.bytes.length = p'.bytes.length
  bytes : p.bytes = p'.bytes ∨ ∀ x, p.addr ≤ x → x < p.addr + p.bytes.length → hid x = true

/-- Two threads that differ only in what the level `A` does not call public. -/
structure Alike (hid : Nat → Bool) (A : Level) (t t' : Thread) : Prop where
  rip : t.rip = t'.rip
  reg : ∀ r, A.pub r = true → t.reg r = t'.reg r
  flags : A.flags = true → t.flags = t'.flags
  val : ∀ r v, A.val r = some v → t.reg r = v ∧ t'.reg r = v
  buf : List.Forall₂ (SamePending hid) t.buf t'.buf

variable {hid : Nat → Bool} {A B : Level} {t t' : Thread} {m m' : Bytes}

theorem SamePending.symm {p p' : Pending} (h : SamePending hid p p') : SamePending hid p' p :=
  ⟨h.addr.symm, h.length.symm, h.bytes.imp Eq.symm fun h1 => h.addr ▸ h.length ▸ h1⟩

theorem Alike.symm (h : Alike hid A t t') : Alike hid A t' t :=
  ⟨h.rip.symm, fun r hr => (h.reg r hr).symm, fun hf => (h.flags hf).symm, fun r v hv => (h.val r v hv).symm,
    h.buf.flip.imp fun _ _ h => h.symm⟩

theorem SameMem.symm (h : SameMem hid m m') : SameMem hid m' m := fun x hx => (h x hx).symm

theorem Alike.weaken (h : Alike hid A t t') (hl : A.Le B) : Alike hid B t t' :=
  ⟨h.rip, fun r hr => h.reg r (hl.pub r hr), fun hf => h.flags (hl.flags hf), fun r v hv => h.val r v (hl.val r v hv),
    h.buf⟩

theorem SamePending.apply {p p' : Pending} (h : SamePending hid p p') (hm : SameMem hid m m') :
    SameMem hid (p.apply m) (p'.apply m') := by
  intro x hx
  unfold Pending.apply
  rw [← h.addr, ← h.length]
  split
  · rename_i h1
    rcases h.bytes with h2 | h2
    · rw [h2]
    · exact (Bool.false_ne_true (hx.symm.trans (h2 x h1.1 h1.2))).elim
  · exact hm x hx

theorem SameMem.fold {l l' : List Pending} (h : List.Forall₂ (SamePending hid) l l') :
    ∀ {m m' : Bytes}, SameMem hid m m' →
      SameMem hid (l.foldl (fun m p => p.apply m) m) (l'.foldl (fun m p => p.apply m) m') := by
  induction h with
  | nil => exact fun h => h
  | cons h1 _ ih => exact fun h => ih (h1.apply h)

theorem Alike.view (h : Alike hid A t t') (hm : SameMem hid m m') : SameMem hid (t.view m) (t'.view m') :=
  SameMem.fold h.buf hm

theorem SameMem.read {a : Nat} (h : SameMem hid m m') (ho : Open8 hid a) : read64 m a = read64 m' a := by
  unfold read64
  congr 1
  refine List.map_congr_left fun k hk => ?_
  rw [h _ (ho _ (Nat.le_add_right a k) (Nat.add_lt_add_left (List.mem_range.mp hk) a))]

theorem Alike.addr (h : Alike hid A t t') {o : Mem} (ho : A.pub o.base = true) : t.addr o = t'.addr o := by
  unfold Thread.addr
  rw [h.reg _ ho]

theorem Alike.place (h : Alike hid A t t') {o : Mem} {a : Nat} (ho : A.place o = some a) :
    t.addr o = a ∧ t'.addr o = a := by
  obtain ⟨b, h1, h2⟩ := Option.map_eq_some_iff.mp ho
  have h3 := h.val _ _ h1
  unfold Thread.addr
  rw [h3.1, h3.2]
  exact ⟨h2, h2⟩

/-- Both threads get a word into the same register. -/
theorem Alike.put (h : Alike hid A t t') {d : GReg} {b : Bool} {v : Option Nat} {x x' : Nat} (hx : b = true → x = x')
    (hv : ∀ w, v = some w → word x = w ∧ word x' = w) : Alike hid (A.put d b v) (t.set d x) (t'.set d x') := by
  refine ⟨h.rip, fun r hr => ?_, h.flags, fun r w hw => ?_, h.buf⟩
  · change (if r = d then b else A.pub r) = true at hr
    show (if r = d then word x else t.reg r) = if r = d then word x' else t'.reg r
    split at hr
    · rename_i h1
      rw [if_pos h1, if_pos h1, hx hr]
    · rename_i h1
      rw [if_neg h1, if_neg h1, h.reg r hr]
  · change (if r = d then v else A.val r) = some w at hw
    show (if r = d then word x else t.reg r) = w ∧ (if r = d then word x' else t'.reg r) = w
    split at hw
    · rename_i h1
      rw [if_pos h1, if_pos h1]
      exact hv w hw
    · rename_i h1
      rw [if_neg h1, if_neg h1]
      exact h.val r w hw

/-- Both get flags. -/
theorem Alike.flagged (h : Alike hid A t t') {b : Bool} {f f' : Flags} (hf : b = true → f = f') :
    Alike hid { A with flags := b } { t with flags := f } { t' with flags := f' } :=
  ⟨h.rip, h.reg, hf, h.val, h.buf⟩

theorem Alike.goto (h : Alike hid A t t') (k : Nat) : Alike hid A { t with rip := k } { t' with rip := k } :=
  ⟨rfl, h.reg, h.flags, h.val, h.buf⟩

theorem Alike.next (h : Alike hid A t t') : Alike hid A t.next t'.next :=
  ⟨congrArg (· + 1) h.rip, h.reg, h.flags, h.val, h.buf⟩

/-- What is known after an instruction, if it goes to the next line. Arithmetic leaves some of the flags open, so after
    it none is relied on. -/
def Level.after (hid : Nat → Bool) (A : Level) : SInstr → Level
  | .movRI d imm => A.put d true (some (word imm))
  | .movRR d s => A.put d (A.pub s) none
  | .load d o => A.put d ((A.place o).all fun a => (List.range 8).all fun k => !hid (a + k)) none
  | .alu _ d s => { A.put d (A.pub d && A.pub s) none with flags := false }
  | .setcc d _ => A.put d (A.pub d && A.flags) none
  | .cmp a b => { A with flags := A.pub a && A.pub b }
  | .div _ => { (A.put .rax true none).put .rdx true none with flags := false }
  | _ => A

/-- What an instruction needs before it. -/
def Level.Fit (hid : Nat → Bool) (A : Level) : SInstr → Prop
  | .movRI .. | .movRR .. | .alu .. | .cmp .. | .setcc .. | .jmp _ | .mfence | .lfence | .syscall => True
  | .load _ o => A.pub o.base = true ∧ ∀ a, A.place o = some a → a % 8 = 0
  | .store o s => A.pub o.base = true ∧ (A.pub s = true ∨ ∃ a, A.place o = some a ∧ Hid8 hid a)
  | .jcc .. => A.flags = true
  | .div s => A.pub .rax = true ∧ A.pub .rdx = true ∧ A.pub s = true
  | .locked .. | .clflush _ | .hash .. | .mac .. => False

/-- An observation that is not hidden with the operands (`observe`). -/
def told2 (o : Nat × Nat × Nat) : Bool := !(o.1 == 2 || o.1 == 3)

theorem Open8.of_all {a : Nat} (h : ((List.range 8).all fun k => !hid (a + k)) = true) : Open8 hid a := by
  intro x h1 h2
  have h3 := List.all_eq_true.mp h (x - a) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_cancel' h1] at h3
  exact Bool.not_eq_true' _ |>.mp h3

theorem told2_lines (m : Bytes) (a : Nat) : (lineWords m a).filter told2 = [] := by
  refine List.filter_eq_nil_iff.mpr fun o ho => ?_
  unfold lineWords at ho
  rcases List.mem_append.mp ho with ho | ho
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp ho
    exact Bool.false_ne_true
  · split at ho
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp ho
      exact Bool.false_ne_true
    · cases ho

theorem told2_address (a b : Nat) : told2 (0, a, b) = true := rfl
theorem told2_word (a b : Nat) : told2 (3, a, b) = false := rfl
theorem told2_result (a b : Nat) : told2 (2, a, b) = false := rfl

/-- **An instruction shows the same to both.** -/
theorem Alike.micro (h : Alike hid A t t') {i : SInstr} (hf : A.Fit hid i) :
    (i.micro t m).filter told2 = (i.micro t' m').filter told2 := by
  cases i with
  | load d o =>
    simp only [SInstr.micro, List.filter_append, told2_lines, h.addr hf.1, List.filter_cons, told2_address,
      told2_word, Bool.false_eq_true, if_false]
  | store o s =>
    simp only [SInstr.micro, List.filter_append, told2_lines, h.addr hf.1, List.filter_cons, told2_address,
      told2_word, Bool.false_eq_true, if_false]
  | jcc cc k =>
    simp only [SInstr.micro, h.flags hf, h.rip]
  | div s =>
    simp only [SInstr.micro, h.reg _ hf.1, h.reg _ hf.2.1, h.reg _ hf.2.2]
  | locked | clflush | hash | mac => exact hf.elim
  | _ => simp only [SInstr.micro, List.filter_cons, told2_result, Bool.false_eq_true, if_false]

/-- The load reads a word the text does not know the place of. -/
def Level.wild (A : Level) : SInstr → Bool
  | .load _ o => (A.place o).isNone
  | _ => false

/-- **What one thread does the other does too**, and they stay alike, where a load from a place the text does not know
    finds an open word, whatever it is to find in the bits an instruction leaves undefined (`w`). -/
theorem Alike.exec (h : Alike hid A t t') (hm : SameMem hid m m') {hw : SHw} {start : Nat} {i : SInstr} {u : Thread}
    {n : Bytes} (w : Nat × Nat × Flags) (hf : A.Fit hid i)
    (hw' : A.wild i = true → ∀ d o, i = .load d o → Open8 hid (t.addr o)) (ht : hw.freeTold = fun _ _ => false)
    (hx : Exec hw start m t i u n) :
    ∃ u' n', Exec hw start m' t' i u' n' ∧ Alike hid (A.after hid i) u u' ∧ SameMem hid n n' ∧
      i.undef u'.free = i.undef w := by
  cases hx with
  | movRI d imm =>
    exact ⟨_, _, .movRI d imm, (h.put (fun _ => rfl) fun w hw => ⟨Option.some.inj hw, Option.some.inj hw⟩).next, hm,
      by simp only [SInstr.undef]⟩
  | movRR d s => exact ⟨_, _, .movRR d s, (h.put (v := none) (h.reg s) nofun).next, hm, by simp only [SInstr.undef]⟩
  | load d o =>
    refine ⟨_, _, .load d o, (h.put (v := none) (fun hb => ?_) nofun).next, hm, by simp only [SInstr.undef]⟩
    match h1 : A.place o with
    | none =>
      have h2 := hw' (congrArg Option.isNone h1) d o rfl
      rw [← h.addr hf.1]
      exact (h.view hm).read h2
    | some a =>
      rw [h1] at hb
      obtain ⟨h2, h3⟩ := h.place h1
      rw [h2, h3]
      exact (h.view hm).read (.of_all hb)
  | store o s =>
    refine ⟨_, _, .store o s, ⟨congrArg (· + 1) h.rip, h.reg, h.flags, h.val, List.rel_append h.buf (.cons ?_ .nil)⟩,
      hm, by simp only [SInstr.undef]⟩
    refine ⟨h.addr hf.1, rfl, ?_⟩
    rcases hf.2 with h3 | ⟨a, h3, h4⟩
    · exact .inl (congrArg bytesOf (h.reg s h3))
    · refine .inr fun x h1 h2 => h4 x (h.place h3 |>.1 ▸ h1) ?_
      have h7 : x < t.addr o + (bytesOf (t.reg s)).length := h2
      rw [bytesOf, List.length_map, List.length_range, (h.place h3).1] at h7
      exact h7
  | alu o d s f =>
    refine ⟨_, _, .alu o d s w.2.2, (h.put (b := A.pub d && A.pub s) (v := none) (fun hb => ?_) nofun).next.flagged
      (b := false) nofun, hm, ?_⟩
    · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hb
      rw [h.reg d h1, h.reg s h2]
    · cases o <;> simp only [SInstr.undef, Thread.free, aluFlags, logicFlags]
  | div s f h0 h9 =>
    obtain ⟨h1, h2, h3⟩ := hf
    rw [h.reg _ h3] at h0
    rw [h.reg _ h1, h.reg _ h2, h.reg _ h3] at h9
    refine ⟨_, _, .div s w.2.2 h0 h9, ?_, hm, by simp only [SInstr.undef, Thread.free]⟩
    rw [h.reg _ h1, h.reg _ h2, h.reg _ h3]
    exact ((h.put (b := true) (v := none) (fun _ => rfl) nofun).put (b := true) (v := none) (fun _ => rfl)
      nofun).next.flagged (b := false) nofun
  | cmp a b =>
    refine ⟨_, _, .cmp a b, h.next.flagged fun hb => ?_, hm, by simp only [SInstr.undef]⟩
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hb
    rw [h.reg a h1, h.reg b h2]
  | jmp k => exact ⟨_, _, .jmp k, h.goto k, hm, by simp only [SInstr.undef]⟩
  | jccTaken cc k h1 => exact ⟨_, _, .jccTaken cc k (h.flags hf ▸ h1), h.goto k, hm, by simp only [SInstr.undef]⟩
  | jccNext cc k h1 => exact ⟨_, _, .jccNext cc k (h.flags hf ▸ h1), h.next, hm, by simp only [SInstr.undef]⟩
  | mfence h1 =>
    refine ⟨_, _, .mfence ?_, h.next, hm, by simp only [SInstr.undef]⟩
    have h2 := h.buf
    rw [h1] at h2
    exact List.forall₂_nil_left_iff.mp h2
  | setcc d cc v h1 h2 =>
    have h3 := h2 (by rw [ht])
    refine ⟨_, _, .setcc d cc (if cc.holds t'.flags then 1 else 0) (by split <;> omega) fun _ => rfl,
      (h.put (b := A.pub d && A.flags) (v := none) (fun hb => ?_) nofun).next, hm, by simp only [SInstr.undef]⟩
    obtain ⟨h4, h5⟩ := Bool.and_eq_true_iff.mp hb
    rw [h3, h.reg d h4, h.flags h5]
  | lfence => exact ⟨_, _, .lfence, h.next, hm, by simp only [SInstr.undef]⟩
  | locked | hash | mac => exact hf.elim

end Gabbro.Core.S
