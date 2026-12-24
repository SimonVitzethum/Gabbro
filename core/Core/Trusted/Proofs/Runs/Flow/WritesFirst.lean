module

public import Core.Trusted.Runs.Registers
public import Core.Trusted.Platform.Devices
public import Core.Trusted.Proofs.Memory.Found

/-
  A text that writes every register before it reads it (`Code.WritesFirst`): what the rule refuses right after a start,
  where an instruction goes on, and a table that shows the rule of a listed program.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- What a start left reaches no instruction: the first instruction of a context reads no register. -/
theorem Code.WritesFirst.at_entry {code : Code} (h : code.WritesFirst) {c : Ctx} {i : Instr}
    (hi : code.instr (code.entry c) = some i) : i.flow.2.1 = [] ∧ i.flow.2.2.2 = [] := by
  obtain ⟨h1, h2⟩ := h _ _ _ i (.entry c) hi
  exact ⟨List.eq_nil_iff_forall_not_mem.mpr fun r hr => h1 r hr trivial,
    List.eq_nil_iff_forall_not_mem.mpr fun k hk => h2 k hk trivial⟩

/-- The second instruction reads only what the first wrote, also where the first is a jump and a transient run goes
    straight on past it. -/
theorem Code.WritesFirst.after_entry {code : Code} (h : code.WritesFirst) {c : Ctx} {i j : Instr} {q : Nat}
    (hi : code.instr (code.entry c) = some i) (hq : q ∈ i.succs (code.entry c) ∨ q = code.entry c + 1)
    (hj : code.instr q = some j) : (∀ r ∈ j.flow.2.1, r ∈ i.flow.1) ∧ ∀ k ∈ j.flow.2.2.2, k ∈ i.flow.2.2.1 := by
  obtain ⟨h1, h2⟩ := h _ _ _ j (.next (.entry c) hi hq) hj
  exact ⟨fun r hr => Classical.byContradiction fun hn => h1 r hr ⟨trivial, hn⟩,
    fun k hk => Classical.byContradiction fun hn => h2 k hk ⟨trivial, hn⟩⟩

/-- An instruction goes on to one of its next addresses, straight on where it ends the context, or waits. -/
theorem Exec.goes_on {hw : Hw} {s : State} {c : Ctx} {l l' : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr}
    {r : Option Step} (h : Exec hw s c l d tl i r l') : (l'.pc ∈ i.succs l.pc ∨ l'.pc = l.pc + 1) ∨ l'.pc = l.pc := by
  cases h <;> first
    | exact Or.inl (Or.inr rfl)
    | exact Or.inl (Or.inr (congrArg (· + 1) Ctl.found_pc))
    | exact Or.inl (Or.inl List.mem_cons_self)
    | exact Or.inr rfl

/-- An entry of a table: from which address to before which a register is written. -/
def coversAt (pc : Nat) (e : Reg × Nat × Nat) : Bool := Nat.ble e.2.1 pc && Nat.ble (pc + 1) e.2.2

/-- A table of the ranges of addresses in which each register is written fits a listed program from address `lo` for `n`
    addresses: what an instruction reads is written there, and a range is entered only where its register was
    written before or by writing it. -/
def rangesFit (is : List Instr) (W K : List (Reg × Nat × Nat)) (lo n : Nat) : Bool :=
  (List.range' lo n).all fun pc => match is[pc]? with
    | none => true
    | some i => i.flow.2.1.all (fun r => W.any fun e => coversAt pc e && Nat.beq e.1 r) &&
        (i.flow.2.2.2.all (fun k => K.any fun e => coversAt pc e && Nat.beq e.1 k) &&
        ((pc + 1) :: i.succs pc).all fun t =>
          W.all (fun e => coversAt pc e || (!coversAt t e || (i.flow.1.contains e.1 ||
            W.any fun e' => coversAt pc e' && Nat.beq e'.1 e.1))) &&
          K.all fun e => coversAt pc e || (!coversAt t e || (i.flow.2.2.1.contains e.1 ||
            K.any fun e' => coversAt pc e' && Nat.beq e'.1 e.1)))

/-- Two pieces of a table that fit make one. -/
theorem rangesFit.append {is : List Instr} {W K : List (Reg × Nat × Nat)} {lo a b : Nat}
    (h1 : rangesFit is W K lo a = true) (h2 : rangesFit is W K (lo + a) b = true) :
    rangesFit is W K lo (a + b) = true := by
  refine List.all_eq_true.mpr fun pc hpc => ?_
  obtain ⟨h3, h4⟩ := List.mem_range'_1.mp hpc
  by_cases h : pc < lo + a
  · exact List.all_eq_true.mp h1 pc (List.mem_range'_1.mpr ⟨h3, h⟩)
  · exact List.all_eq_true.mp h2 pc (List.mem_range'_1.mpr ⟨Nat.le_of_not_lt h, by omega⟩)

/-- A register is written at an address, where the table says so. -/
def WrittenIn (T : List (Reg × Nat × Nat)) (pc : Nat) (r : Reg) : Prop := ∃ e ∈ T, coversAt pc e = true ∧ e.1 = r

theorem writtenIn_of_any {T : List (Reg × Nat × Nat)} {pc : Nat} {r : Reg}
    (h : (T.any fun e => coversAt pc e && Nat.beq e.1 r) = true) : WrittenIn T pc r := by
  obtain ⟨e, he, h1⟩ := List.any_eq_true.mp h
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h1
  exact ⟨e, he, h1, Nat.eq_of_beq_eq_true h2⟩

/-- A listed program whose table of ranges fits writes every register before it reads it. -/
theorem writesFirst_of_ranges {is : List Instr} {W K : List (Reg × Nat × Nat)} 
    (h0 : (W ++ K).all (fun e => Nat.ble 1 e.2.1) = true) (h : rangesFit is W K 0 is.length = true) :
    (LibAB.Code.ofList is fun _ => 0).WritesFirst := by
  unfold rangesFit at h
  have hpos : ∀ e ∈ W ++ K, coversAt 0 e ≠ true := fun e he hc => by
    have h1 := Nat.le_of_ble_eq_true (List.all_eq_true.mp h0 e he)
    exact absurd (Nat.le_of_ble_eq_true ((Bool.and_eq_true _ _).mp hc).1) (Nat.not_le_of_lt h1)
  have hat : ∀ pc i, is[pc]? = some i → (∀ r ∈ i.flow.2.1, WrittenIn W pc r) ∧
      (∀ k ∈ i.flow.2.2.2, WrittenIn K pc k) ∧ ∀ t, t ∈ i.succs pc ∨ t = pc + 1 →
        (∀ r, WrittenIn W t r → r ∈ i.flow.1 ∨ WrittenIn W pc r) ∧
        ∀ k, WrittenIn K t k → k ∈ i.flow.2.2.1 ∨ WrittenIn K pc k := by
    intro pc i hi
    have h1 := List.all_eq_true.mp h pc (List.mem_range'_1.mpr
      ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact (List.getElem?_eq_some_iff.mp hi).1⟩)
    rw [hi] at h1
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h1
    obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h2
    refine ⟨fun r hr => writtenIn_of_any (List.all_eq_true.mp h1 r hr),
      fun k hk => writtenIn_of_any (List.all_eq_true.mp h2 k hk), fun t ht => ?_⟩
    have h4 := List.all_eq_true.mp h3 t (List.mem_cons.mpr ht.symm)
    obtain ⟨h4, h5⟩ := (Bool.and_eq_true _ _).mp h4
    have key : ∀ {T : List (Reg × Nat × Nat)} {ws : List Reg},
        (T.all fun e => coversAt pc e || (!coversAt t e || (ws.contains e.1 ||
          T.any fun e' => coversAt pc e' && Nat.beq e'.1 e.1))) = true →
        ∀ r, WrittenIn T t r → r ∈ ws ∨ WrittenIn T pc r := by
      rintro T ws hT r ⟨e, he, ht, rfl⟩
      rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp hT e he) with h6 | h6
      · exact Or.inr ⟨e, he, h6, rfl⟩
      · rw [ht, Bool.not_true, Bool.false_or] at h6
        exact ((Bool.or_eq_true _ _).mp h6).imp List.contains_iff_mem.mp writtenIn_of_any
    exact ⟨key h4, key h5⟩
  have hinv : ∀ D N pc, (LibAB.Code.ofList is fun _ => 0).Unwritten D N pc →
      (∀ r, WrittenIn W pc r → ¬ D r) ∧ ∀ k, WrittenIn K pc k → ¬ N k := by
    intro D N pc hu
    induction hu with
    | entry c =>
      refine ⟨fun r hr => ?_, fun k hk => ?_⟩
      · obtain ⟨e, he, h1, -⟩ := hr
        exact (hpos e (List.mem_append_left _ he) h1).elim
      · obtain ⟨e, he, h1, -⟩ := hk
        exact (hpos e (List.mem_append_right _ he) h1).elim
    | next _ hi hq ih =>
      obtain ⟨h1, h2⟩ := (hat _ _ hi).2.2 _ hq
      exact ⟨fun r hr hd => (h1 r hr).elim hd.2 fun h => ih.1 r h hd.1,
        fun k hk hd => (h2 k hk).elim hd.2 fun h => ih.2 k h hd.1⟩
  intro D N pc i hu hi
  obtain ⟨h1, h2, -⟩ := hat pc i hi
  exact ⟨fun r hr => (hinv D N pc hu).1 r (h1 r hr), fun k hk => (hinv D N pc hu).2 k (h2 k hk)⟩

end Gabbro.Core.Ref
