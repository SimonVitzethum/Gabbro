module

public import Core.Trusted.Proofs.Platform.S.StartTaint

/-
  A fault of memory changes a value, not where it comes from: every byte keeps its label and its answers. So a program
  that keeps copies of a public word and votes on them after a fault acts on public data and on current answers only,
  and a secret read through a byte a fault hit is still one.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {img : SImage} {τ : Taint} {s s' : SState} {k rip : Nat} {t : Thread}

/-- After a fault of memory every label and every answer is the one before it. -/
theorem taint_fault (img : SImage) (τ : Taint) (s : SState) (a v : Nat) :
    Taint.step img τ (s, .fault a v) = { τ with now := τ.now + 1 } := rfl

/-- What a load puts into its register: the labels of the word and of the address, outside every open branch. -/
theorem taint_load {d : GReg} {o : Mem} (ht : s.threads k = some t) (hi : img.code rip = some (.load d o))
    (hc : τ.pcs k = []) :
    (Taint.step img τ (s, .exec k rip)).reg k d = (τ.word t k (t.addr o) ||| τ.reg k o.base) ||| 0 := by
  unfold Taint.step Taint.step0
  simp only [ht, hi, if_true, and_self, Taint.pc, hc, List.filter_nil, List.foldl_nil]
  rfl

/-- What an operation on two registers puts into the first, outside every open branch. -/
theorem taint_alu {op : AluOp} {d r : GReg} (ht : s.threads k = some t) (hi : img.code rip = some (.alu op d r))
    (hc : τ.pcs k = []) :
    (Taint.step img τ (s, .exec k rip)).reg k d = (τ.reg k d ||| τ.reg k r) ||| 0 := by
  unfold Taint.step Taint.step0
  simp only [ht, hi, if_true, and_self, Taint.pc, hc, List.filter_nil, List.foldl_nil]

/-- A copy of a public word a fault hit is loaded without a label, so the vote on the copies is public. -/
theorem vote_public {d : GReg} {o : Mem} {a v : Nat} (ht : s.threads k = some t)
    (hi : img.code rip = some (.load d o)) (hc : τ.pcs k = []) (hw : τ.word t k (t.addr o) = 0)
    (hb : τ.reg k o.base = 0) :
    (Taint.step img (Taint.step img τ (s', .fault a v)) (s, .exec k rip)).reg k d = 0 :=
  (taint_load (τ := Taint.step img τ (s', .fault a v)) ht hi hc).trans (by
    show τ.word t k (t.addr o) ||| τ.reg k o.base ||| 0 = 0
    rw [hw, hb]
    rfl)

/-- An operation on two registers without a label has none. -/
theorem vote_step {op : AluOp} {d r : GReg} (ht : s.threads k = some t) (hi : img.code rip = some (.alu op d r))
    (hc : τ.pcs k = []) (hd : τ.reg k d = 0) (hr : τ.reg k r = 0) :
    (Taint.step img τ (s, .exec k rip)).reg k d = 0 := by
  rw [taint_alu ht hi hc, hd, hr]
  rfl

/-- And it depends on the answers the copy depended on before the fault, and on no other. -/
theorem vote_answers (a v x : Nat) : (Taint.step img τ (s', .fault a v)).wordAns t k x = τ.wordAns t k x := rfl

theorem foldl_or_testBit {α : Type} (f : α → Nat) (j : Nat) :
    ∀ (ls : List α) (b : Nat), b.testBit j = true ∨ (∃ x ∈ ls, (f x).testBit j = true) →
      (ls.foldl (fun l q => l ||| f q) b).testBit j = true
  | [], _, h => h.elim id fun ⟨_, hm, _⟩ => (List.not_mem_nil hm).elim
  | y :: ls, b, h => by
    refine foldl_or_testBit f j ls _ ?_
    rcases h with h | ⟨x, hm, hx⟩
    · exact Or.inl (by rw [Nat.testBit_or, h, Bool.true_or])
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact Or.inl (by rw [Nat.testBit_or, hx, Bool.or_true])
      · exact Or.inr ⟨x, hm, hx⟩

/-- A secret stays one in a byte a fault hit: every bit of the label of a byte in memory is in the register a load of
    its word fills after the fault. -/
theorem secret_through_fault {d : GReg} {o : Mem} {a v i j : Nat} (ht : s.threads k = some t)
    (hi : img.code rip = some (.load d o)) (hc : τ.pcs k = []) (h8 : i < 8)
    (hl : (τ.mem (t.addr o + i)).testBit j = true) :
    ((Taint.step img (Taint.step img τ (s', .fault a v)) (s, .exec k rip)).reg k d).testBit j = true := by
  rw [taint_load (τ := Taint.step img τ (s', .fault a v)) ht hi hc, Nat.testBit_or, Nat.testBit_or]
  have hw : (τ.word t k (t.addr o)).testBit j = true :=
    foldl_or_testBit (fun i => τ.byte t k (t.addr o + i)) j (List.range 8) 0
      (Or.inr ⟨i, List.mem_range.mpr h8, foldl_or_testBit (fun q : Pending × Nat => q.2) j _ _ (Or.inl hl)⟩)
  rw [show (Taint.step img τ (s', .fault a v)).word t k (t.addr o) = τ.word t k (t.addr o) from rfl, hw]
  rfl

end Gabbro.Core.S
