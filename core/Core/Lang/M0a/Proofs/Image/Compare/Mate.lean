module

public import Core.Lang.M0a.Proofs.Image.Compare.Know
public import Core.Lang.M0a.Proofs.Image.Run.Thread

/-
  Two threads that are alike in what is known of them (`Mate`), and may differ in every other register and in what they
  still buffer. An instruction that reads what is known runs alike on both, on any two processors.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

/-- The threads agree on what `K` knows. -/
structure Mate (K : Know) (t t' : S.Thread) : Prop where
  rip : t'.rip = t.rip
  done : t'.done = t.done
  blocked : t'.blocked = t.blocked
  entry : t'.entry = t.entry
  flags : K.flags = true → t'.flags = t.flags
  regs : ∀ g, K.reg g = true → t'.reg g = t.reg g

/-- The address an instruction loads from or stores to. -/
def operandOf : S.SInstr → Option S.Mem
  | .load _ o | .store o _ | .locked _ o _ => some o
  | _ => none

variable {K : Know} {t t' t₁ : S.Thread} {hw hw' : S.SHw} {n : Nat} {i : S.SInstr} {m m₁ m' : S.Bytes}

theorem Mate.set (h : Mate K t t') (d : S.GReg) (v : Nat) : Mate (K.with d) (t.set d v) (t'.set d v) := by
  refine ⟨h.rip, h.done, h.blocked, h.entry, h.flags, fun g h1 => ?_⟩
  show (if g = d then S.word v else t'.reg g) = if g = d then S.word v else t.reg g
  by_cases h3 : g = d
  · rw [if_pos h3, if_pos h3]
  · rw [if_neg h3, if_neg h3]
    exact h.regs g ((Bool.or_eq_true_iff.mp h1).resolve_left fun h4 => h3 (beq_iff_eq.mp h4))

theorem Mate.lose {L : Know} (h : Mate L t t') (hK : K.Le L) : Mate K t t' :=
  ⟨h.rip, h.done, h.blocked, h.entry, fun h1 => h.flags (hK.2 h1), fun g h1 => h.regs g (hK.1 g h1)⟩

theorem Mate.put (h : Mate K t t') (d : S.GReg) (v : Nat) : Mate K (t.set d v) (t'.set d v) :=
  (h.set d v).lose ⟨fun _ h => Bool.or_eq_true_iff.mpr (.inr h), id⟩

theorem Mate.next (h : Mate K t t') : Mate K t.next t'.next :=
  ⟨congrArg (· + 1) h.rip, h.done, h.blocked, h.entry, h.flags, h.regs⟩

theorem Mate.flag (h : Mate K t t') (f : S.Flags) :
    Mate ⟨K.reg, true⟩ { t with flags := f } { t' with flags := f } :=
  ⟨h.rip, h.done, h.blocked, h.entry, fun _ => rfl, h.regs⟩

theorem Mate.goto (h : Mate K t t') (k : Nat) : Mate K { t with rip := k } { t' with rip := k } :=
  ⟨rfl, h.done, h.blocked, h.entry, h.flags, h.regs⟩

theorem Mate.buffer (h : Mate K t t') (x y : List S.Pending) : Mate K { t with buf := x } { t' with buf := y } :=
  ⟨h.rip, h.done, h.blocked, h.entry, h.flags, h.regs⟩

/-- What an instruction `i` of `t` does to its buffer and to memory, and what it does where nothing is buffered. -/
inductive Did (i : S.SInstr) (t : S.Thread) (m : S.Bytes) (t₁ : S.Thread) (m₁ m' : S.Bytes) (t₁' : S.Thread) :
    S.Bytes → Prop
  | calm : (∀ o g, i ≠ .store o g) → t₁.buf = t.buf → t₁'.buf = [] → m₁ = m → Did i t m t₁ m₁ m' t₁' m'
  | store (o : S.Mem) (g : S.GReg) (p : S.Pending) : i = .store o g → p = ⟨t.addr o, S.bytesOf (t.reg g)⟩ →
      t₁.buf = t.buf ++ [p] → t₁'.buf = [p] → m₁ = m → Did i t m t₁ m₁ m' t₁' m'
  | write (l : S.LockOp) (o : S.Mem) (g : S.GReg) (v : Nat) : i = .locked l o g → t.buf = [] → t₁.buf = [] →
      t₁'.buf = [] → m₁ = S.write64 m (t.addr o) v → Did i t m t₁ m₁ m' t₁' (S.write64 m' (t.addr o) v)

/-- A locked instruction that finds the same word. -/
theorem Mate.locked (h : Mate K t t') {l : S.LockOp} {r : S.GReg} (hr : t'.reg r = t.reg r)
    (hx : t'.reg .rax = t.reg .rax) (hf : t'.flags = t.flags) (v : Nat) (fr : S.Flags) :
    Mate K (t.locked l r v fr) (t'.locked l r v fr) := by
  refine ⟨?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩ <;> cases l
  case refine_5.xchg => exact hf
  case refine_5.cmpxchg => exact congrArg (S.cmpFlags · v) hx
  case refine_5.bts | refine_5.btr => simp only [S.Thread.locked, hf]
  case refine_5.xadd | refine_5.and | refine_5.or | refine_5.xor => simp only [S.Thread.locked, hr]
  case refine_6.xchg | refine_6.xadd => exact (h.put r v).regs
  case refine_6.cmpxchg => exact (h.put .rax v).regs
  case refine_6.and | refine_6.or | refine_6.xor | refine_6.bts | refine_6.btr => exact h.regs
  all_goals first | exact congrArg (· + 1) h.rip | exact h.done | exact h.blocked | exact h.entry

/-- What an instruction does on one processor, a mate does on the other, in a memory that shows it what it loads. -/
theorem Mate.exec (h : Mate K t t') (hb : t'.buf = []) (hf : hw.freeTold = fun _ _ => false) {o : Option S.SOp}
    (hr : K.Has i o) (he : S.Exec hw n m t i t₁ m₁)
    (hm : ∀ o, operandOf i = some o → ∀ x, t.addr o ≤ x → x < t.addr o + 8 → m' x = t.view m x) :
    ∃ t₁' m₁', S.Exec hw' n m' t' i t₁' m₁' ∧ Mate (K.after i) t₁ t₁' ∧
      (t₁.rip = t.rip + 1 ∨ goes (i, o) = some t₁.rip) ∧ Did i t m t₁ m₁ m' t₁' m₁' := by
  have hv : ∀ m, t'.view m = m := fun m => by rw [S.Thread.view, hb]; rfl
  have hd : ∀ {g}, g ∈ uses i → t'.reg g = t.reg g := fun hg => h.regs _ (hr.uses _ hg)
  have hF : flagUse i = true → t'.flags = t.flags := fun h1 => h.flags (hr.flags h1)
  have dry := hr.dry
  cases he with
  | movRI d v => exact ⟨_, _, .movRI d v, (h.set d v).next, .inl rfl, .calm nofun rfl hb rfl⟩
  | movRR d g =>
    refine ⟨_, _, .movRR d g, ?_, .inl rfl, .calm nofun rfl hb rfl⟩
    rw [hd (List.mem_singleton.mpr rfl)]
    exact (h.set d _).next
  | load d a =>
    refine ⟨_, _, .load d a, ?_, .inl rfl, .calm nofun rfl hb rfl⟩
    have ha : t'.addr a = t.addr a := by rw [S.Thread.addr, S.Thread.addr, hd (List.mem_singleton.mpr rfl)]
    rw [hv, ha, S.read64_congr (hm a rfl)]
    exact (h.set d _).next
  | store a g =>
    refine ⟨_, _, .store a g, h.next.buffer _ _, .inl rfl, .store a g _ rfl rfl rfl ?_ rfl⟩
    show t'.buf ++ [_] = _
    rw [hb, S.Thread.addr, S.Thread.addr, hd List.mem_cons_self,
      hd (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))]
    rfl
  | alu a d g fr =>
    refine ⟨_, _, .alu a d g fr, ?_, .inl rfl, .calm nofun rfl hb rfl⟩
    rw [hd List.mem_cons_self, hd (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))]
    exact (h.put d _).next.flag _
  | div g fr h1 h2 =>
    have e1 : t'.reg g = t.reg g := hd List.mem_cons_self
    have e2 : t'.reg .rax = t.reg .rax := hd (List.mem_cons_of_mem _ List.mem_cons_self)
    have e3 : t'.reg .rdx = t.reg .rdx :=
      hd (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
    refine ⟨_, _, .div g fr (by rw [e1]; exact h1) (by rw [e1, e2, e3]; exact h2), ?_, .inl rfl,
      .calm nofun rfl hb rfl⟩
    rw [e1, e2, e3]
    exact ((h.put _ _).put _ _).next.flag _
  | cmp a g =>
    refine ⟨_, _, .cmp a g, ?_, .inl rfl, .calm nofun rfl hb rfl⟩
    rw [hd List.mem_cons_self, hd (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))]
    exact h.next.flag _
  | jmp k => exact ⟨_, _, .jmp k, h.goto k, .inr rfl, .calm nofun rfl hb rfl⟩
  | jccTaken cc k h1 =>
    exact ⟨_, _, .jccTaken cc k (by rw [hF rfl]; exact h1), h.goto k, .inr rfl, .calm nofun rfl hb rfl⟩
  | jccNext cc k h1 =>
    exact ⟨_, _, .jccNext cc k (by rw [hF rfl]; exact h1), h.next, .inl rfl, .calm nofun rfl hb rfl⟩
  | setcc d cc v h1 h2 =>
    refine ⟨_, _, .setcc d cc v h1 fun _ => by rw [hF rfl]; exact h2 (by rw [hf]), ?_, .inl rfl,
      .calm nofun rfl hb rfl⟩
    rw [hd (List.mem_singleton.mpr rfl)]
    exact (h.put d _).next
  | locked l a g fr h1 =>
    have ha : t'.addr a = t.addr a := by rw [S.Thread.addr, S.Thread.addr, hd List.mem_cons_self]
    have hg : t'.reg g = t.reg g := hd (List.mem_cons_of_mem _ List.mem_cons_self)
    have hx : t'.reg .rax = t.reg .rax := hd (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
    have hw₁ : S.read64 m' (t'.addr a) = S.read64 m (t.addr a) := by
      rw [ha]
      refine S.read64_congr fun x h2 h3 => (hm a rfl x h2 h3).trans ?_
      rw [S.Thread.view, h1]
      rfl
    have buf : ∀ {t : S.Thread} v, t.buf = [] → (t.locked l g v fr).buf = [] := fun v h => by cases l <;> exact h
    refine ⟨_, _, .locked l a g fr hb, ?_, .inl (by cases l <;> rfl), ?_⟩
    · rw [hw₁]
      exact h.locked hg hx (hF rfl) _ fr
    · rw [hw₁, ha, hg, hx]
      exact .write l a g _ rfl h1 (buf _ h1) (buf _ hb) rfl
  | mfence => exact ⟨_, _, .mfence hb, h.next, .inl rfl, .calm nofun rfl hb rfl⟩
  | lfence => exact ⟨_, _, .lfence, h.next, .inl rfl, .calm nofun rfl hb rfl⟩
  | hash | mac => cases dry

/-- Mates read the same operands of a mark. -/
theorem Mate.mark (h : Mate K t t') {o : S.SOp} (hr : ∀ g ∈ markUses (some o), K.reg g = true) :
    o.read t' = o.read t := by
  have hd : ∀ {g}, g ∈ markUses (some o) → t'.reg g = t.reg g := fun hg => h.regs _ (hr _ hg)
  cases o with
  | alloc | give | wrap =>
    rw [S.SOp.read, S.SOp.read, hd List.mem_cons_self, hd (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))]
  | finishRegion | clause | finishPrivate | join | use | protect | revoke =>
    rw [S.SOp.read, S.SOp.read, hd (List.mem_singleton.mpr rfl)]
  | crypto k n p =>
    rw [S.SOp.read, S.SOp.read, hd List.mem_cons_self]
    cases n with
    | none => rfl
    | some g => rw [Option.map_some, Option.map_some, hd (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))]
  | _ => rfl

theorem Mate.call_args (h : Mate K t t') (hr : ∀ g ∈ uses .syscall, K.reg g = true) :
    t'.reg .rax = t.reg .rax ∧ t'.args = t.args := by
  have hd : ∀ {g}, g ∈ uses .syscall → t'.reg g = t.reg g := fun hg => h.regs _ (hr _ hg)
  refine ⟨hd (.head _), ?_⟩
  rw [S.Thread.args, S.Thread.args, hd (.tail _ (.head _)), hd (.tail _ (.tail _ (.head _))),
    hd (.tail _ (.tail _ (.tail _ (.head _)))), hd (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
    hd (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
    hd (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))]

end Gabbro.Core.Lang.M0a.OnS
