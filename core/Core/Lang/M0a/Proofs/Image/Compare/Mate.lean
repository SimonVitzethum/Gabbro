module

public import Core.Lang.M0a.Proofs.Image.Compare.Scan
public import Core.Lang.M0a.Proofs.Image.Legs.Marks
public import Core.Lang.M0a.Proofs.Image.Run.Thread

/-
  Two threads that differ only in what a call leaves in `rcx` and `r11` and in what they still buffer. An instruction
  the scan admits runs alike on both, on any two processors.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

/-- The threads agree on everything but `r11`, `rcx` where `b` is false, and their store buffers. -/
structure Mate (b : Bool) (t t' : S.Thread) : Prop where
  rip : t'.rip = t.rip
  flags : t'.flags = t.flags
  done : t'.done = t.done
  blocked : t'.blocked = t.blocked
  entry : t'.entry = t.entry
  regs : ∀ g, g ≠ .r11 → (g = .rcx → b = true) → t'.reg g = t.reg g

variable {b : Bool} {t t' t₁ : S.Thread} {hw hw' : S.SHw} {n : Nat} {i : S.SInstr} {m m₁ : S.Bytes}

theorem Mate.reads (h : Mate b t t') {u : List S.GReg} (hu : readable b u = true) {g : S.GReg} (hg : g ∈ u) :
    t'.reg g = t.reg g := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hu
  refine h.regs g (fun h3 => ?_) fun h3 => ?_
  · subst h3
    rw [List.contains_iff_mem.mpr hg] at h1
    cases h1
  · subst h3
    rw [List.contains_iff_mem.mpr hg] at h2
    exact h2

theorem Mate.set (h : Mate b t t') (d : S.GReg) (v : Nat) : Mate ((d == .rcx) || b) (t.set d v) (t'.set d v) := by
  refine ⟨h.rip, h.flags, h.done, h.blocked, h.entry, fun g h1 h2 => ?_⟩
  show (if g = d then S.word v else t'.reg g) = if g = d then S.word v else t.reg g
  by_cases h3 : g = d
  · rw [if_pos h3, if_pos h3]
  · rw [if_neg h3, if_neg h3]
    refine h.regs g h1 fun h4 => ?_
    have h5 := h2 h4
    rw [beq_eq_false_iff_ne.mpr fun h6 => h3 (h4.trans h6.symm)] at h5
    exact h5

theorem Mate.lose (h : Mate b t t') {b' : Bool} (hb : b' = true → b = true) : Mate b' t t' :=
  ⟨h.rip, h.flags, h.done, h.blocked, h.entry, fun g h1 h2 => h.regs g h1 fun h3 => hb (h2 h3)⟩

theorem Mate.put (h : Mate b t t') (d : S.GReg) (v : Nat) : Mate b (t.set d v) (t'.set d v) :=
  (h.set d v).lose fun h => by rw [h]; exact Bool.or_true _

theorem Mate.next (h : Mate b t t') : Mate b t.next t'.next :=
  ⟨congrArg (· + 1) h.rip, h.flags, h.done, h.blocked, h.entry, h.regs⟩

theorem Mate.flag (h : Mate b t t') (f : S.Flags) : Mate b { t with flags := f } { t' with flags := f } :=
  ⟨h.rip, rfl, h.done, h.blocked, h.entry, h.regs⟩

theorem Mate.goto (h : Mate b t t') (k : Nat) : Mate b { t with rip := k } { t' with rip := k } :=
  ⟨rfl, h.flags, h.done, h.blocked, h.entry, h.regs⟩

theorem Mate.buffer (h : Mate b t t') (x y : List S.Pending) : Mate b { t with buf := x } { t' with buf := y } :=
  ⟨h.rip, h.flags, h.done, h.blocked, h.entry, h.regs⟩

/-- What an instruction does on one processor, a mate does on the other in the memory the thread reads. -/
theorem Mate.exec (h : Mate b t t') (hb : t'.buf = []) (hf : hw.freeTold = fun _ _ => false) (hi : tame i = true)
    (hr : readable b (uses i) = true) (he : S.Exec hw n m t i t₁ m₁) (o : Option S.SOp) :
    ∃ t₁', S.Exec hw' n (t.view m) t' i t₁' (t.view m) ∧ Mate (known b i) t₁ t₁' ∧
      (t₁.rip = t.rip + 1 ∨ goes (i, o) = some t₁.rip) ∧ t₁.view m₁ = t₁'.view (t.view m) ∧
      ((∀ o g, i ≠ .store o g) ∧ t₁'.buf = [] ∨ ∃ o g p, i = .store o g ∧ t₁'.buf = [p]) := by
  have hv : ∀ m, t'.view m = m := fun m => by rw [S.Thread.view, hb]; rfl
  have hd : ∀ {g}, g ∈ uses i → t'.reg g = t.reg g := h.reads hr
  cases he with
  | movRI d v => exact ⟨_, .movRI d v, (h.set d v).next, .inl rfl, (hv _).symm, .inl ⟨nofun, hb⟩⟩
  | movRR d g =>
    refine ⟨_, .movRR d g, ?_, .inl rfl, (hv _).symm, .inl ⟨nofun, hb⟩⟩
    rw [hd (List.mem_singleton.mpr rfl)]
    exact (h.set d _).next
  | load d a =>
    refine ⟨_, .load d a, ?_, .inl rfl, (hv _).symm, .inl ⟨nofun, hb⟩⟩
    have ha : t'.addr a = t.addr a := by rw [S.Thread.addr, S.Thread.addr, hd (List.mem_singleton.mpr rfl)]
    rw [hv, ha]
    exact (h.set d _).next
  | store a g =>
    refine ⟨_, .store a g, h.next.buffer _ _, .inl rfl, ?_, .inr ⟨a, g, _, rfl, by rw [hb]; rfl⟩⟩
    show List.foldl _ _ (_ ++ [_]) = List.foldl _ _ (_ ++ [_])
    rw [hb, List.foldl_append, S.Thread.addr, S.Thread.addr, hd List.mem_cons_self,
      hd (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))]
    rfl
  | alu a d g fr =>
    refine ⟨_, .alu a d g fr, ?_, .inl rfl, (hv _).symm, .inl ⟨nofun, hb⟩⟩
    rw [hd List.mem_cons_self, hd (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))]
    exact (h.set d _).next.flag _
  | div g fr h1 h2 =>
    have e1 : t'.reg g = t.reg g := hd List.mem_cons_self
    have e2 : t'.reg .rax = t.reg .rax := hd (List.mem_cons_of_mem _ List.mem_cons_self)
    have e3 : t'.reg .rdx = t.reg .rdx :=
      hd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
    refine ⟨_, .div g fr (by rw [e1]; exact h1) (by rw [e1, e2, e3]; exact h2), ?_, .inl rfl, (hv _).symm,
      .inl ⟨nofun, hb⟩⟩
    rw [e1, e2, e3]
    exact ((h.put _ _).put _ _).next.flag _
  | cmp a g =>
    refine ⟨_, .cmp a g, ?_, .inl rfl, (hv _).symm, .inl ⟨nofun, hb⟩⟩
    rw [hd List.mem_cons_self, hd (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))]
    exact h.next.flag _
  | jmp k => exact ⟨_, .jmp k, h.goto k, .inr rfl, (hv _).symm, .inl ⟨nofun, hb⟩⟩
  | jccTaken cc k h1 =>
    exact ⟨_, .jccTaken cc k (by rw [h.flags]; exact h1), h.goto k, .inr rfl, (hv _).symm, .inl ⟨nofun, hb⟩⟩
  | jccNext cc k h1 =>
    exact ⟨_, .jccNext cc k (by rw [h.flags]; exact h1), h.next, .inl rfl, (hv _).symm, .inl ⟨nofun, hb⟩⟩
  | setcc d cc v h1 h2 =>
    refine ⟨_, .setcc d cc v h1 fun _ => by rw [h.flags]; exact h2 (by rw [hf]), ?_, .inl rfl, (hv _).symm,
      .inl ⟨nofun, hb⟩⟩
    rw [hd (List.mem_singleton.mpr rfl)]
    exact (h.put d _).next
  | mfence => exact ⟨_, .mfence hb, h.next, .inl rfl, (hv _).symm, .inl ⟨nofun, hb⟩⟩
  | lfence => exact ⟨_, .lfence, h.next, .inl rfl, (hv _).symm, .inl ⟨nofun, hb⟩⟩
  | xchg | cmpxchgEq | cmpxchgNe | hash | mac => cases hi

/-- Mates read the same operands of a mark. -/
theorem Mate.mark (h : Mate b t t') {o : S.SOp} (hm : Marking (some o)) (hr : readable b (markUses (some o)) = true) :
    o.read t' = o.read t := by
  rcases hm with h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1
  · rw [S.SOp.read, S.SOp.read, h.reads hr List.mem_cons_self,
      h.reads hr (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))]
  · rw [S.SOp.read, S.SOp.read, h.reads hr List.mem_cons_self,
      h.reads hr (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))]
  · rw [S.SOp.read, S.SOp.read, h.reads hr List.mem_cons_self]
  · rw [S.SOp.read, S.SOp.read, h.reads hr List.mem_cons_self]
  · rw [S.SOp.read, S.SOp.read, h.reads hr List.mem_cons_self]

theorem Mate.args (h : Mate b t t') : t'.args = t.args := by
  rw [S.Thread.args, S.Thread.args, h.regs .rdi nofun nofun, h.regs .rsi nofun nofun, h.regs .rdx nofun nofun,
    h.regs .r10 nofun nofun, h.regs .r8 nofun nofun, h.regs .r9 nofun nofun]

theorem Mate.rax (h : Mate b t t') : t'.reg .rax = t.reg .rax := h.regs .rax nofun nofun

/-- The registers of an instruction that runs are words. -/
theorem exec_small (h : ∀ g, t.reg g < 2 ^ 64) (hi : tame i = true) (he : S.Exec hw n m t i t₁ m₁) :
    ∀ g, t₁.reg g < 2 ^ 64 := by
  have one : ∀ {t : S.Thread} (d : S.GReg) (v : Nat), (∀ g, t.reg g < 2 ^ 64) → ∀ g, (t.set d v).reg g < 2 ^ 64 := by
    intro t d v h g
    show (if g = d then S.word v else t.reg g) < 2 ^ 64
    split
    · exact word_lt v
    · exact h g
  cases he with
  | movRI | movRR | load | alu | setcc => exact one _ _ h
  | div => exact one _ _ (one _ _ h)
  | store | cmp | jmp | jccTaken | jccNext | mfence | lfence => exact h
  | xchg | cmpxchgEq | cmpxchgNe | hash | mac => cases hi

end Gabbro.Core.Lang.M0a.OnS
