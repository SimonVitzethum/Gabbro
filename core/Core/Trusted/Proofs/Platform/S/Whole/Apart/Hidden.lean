module

public import Core.Trusted.Proofs.Platform.S.Whole.Told
public import Core.Trusted.Goal.LegsS

/-
  A cell of the program is no word of the image's own: a load of it is always shown, and an image that hides that it
  made the cell does not run as its text says.
-/

@[expose] public section

namespace Gabbro.Core.S.Apart

/-- A load of a live cell of the program shows its address and what it reads, marked or not: the exemption of private
    memory asks what the creation of the cell is marked as, never whether the load is marked. -/
theorem cell_load_recorded {img : SImage} {tr tr' : STrace} {c n i a k rip : Nat} {s : SState} {t : Thread}
    {r : GReg} {o : Mem} {base size l kind p : Nat} {ly : List (Nat × Nat)} (hd : Disjoint tr img)
    (h1 : tr[i]? = some (s, .exec k rip)) (h2 : s.threads k = some t) (h3 : img.code rip = some (.load r o))
    (h4 : img.decl.ctxOf t.entry = some c) (h5 : tr.startOf i = n)
    (h6 : tr.op img a = some (.alloc base size l kind p ly)) (h7 : kind ≠ privateKind) (h8 : LiveAt tr img a i)
    (h9 : base ≤ t.addr o) (h10 : t.addr o < base + size) :
    recordIn img tr tr' c n i =
      some (opIn img tr tr' n i, placed img tr tr' n i (t.addr o), [], read64 (t.view s.mem) (t.addr o), []) := by
  have hp : ¬ OwnWord img tr i (t.addr o) := by
    rintro (⟨a', b', s', l', p', ly', g1, g2, g3, g4⟩ | ⟨q, hq, g3, g4⟩)
    swap
    · rcases (hd.1 _ _ _ _ ⟨_, _, _, h6⟩).2 q hq with g | g
      · exact absurd (Nat.lt_of_lt_of_le h10 g) (Nat.not_lt.mpr g3)
      · exact absurd (Nat.lt_of_lt_of_le g4 g) (Nat.not_lt.mpr h9)
    have e : a = a' := hd.2.2.1 i a a' base size l b' s' l' h8 g2 ⟨_, _, _, h6⟩ ⟨_, _, _, g1⟩
      (Nat.lt_of_le_of_lt h9 g4) (Nat.lt_of_le_of_lt g3 h10)
    subst e
    rw [h6] at g1
    cases g1
    exact h7 rfl
  have ht : tr.thread i = some k := by
    unfold STrace.thread
    rw [h1]
    rfl
  have hc : tr.ctx img i k = some c := (ctx_at h1 h2).trans h4
  unfold recordIn
  rw [if_pos h5, ht]
  dsimp only
  rw [if_pos hc, h1]
  dsimp only
  rw [h2, h3]
  dsimp only
  rw [if_neg hp]

/-- An image that hides the creation of a cell of the program, as memory of its own or unmarked, does not run as meant:
    where every run of A that ends as this run of S creates a cell in context `c` and the run of S shows no creation
    there, `SRealises` is false. -/
theorem hidden_cell_refused {M : Goal.CodeModel} {p : String} {os : Os} {hw : SHw} {tr : STrace} {s : SState}
    {c : Nat} (h1 : OsOk (M.scontract p) os) (h2 : M.hwOkS p hw)
    (h3 : SRun (M.simage p) os hw (SState.start os) tr s) (h4 : OutsideKeeps tr (M.simage p) hw hw.confined)
    (h5 : InEnvelope (M.simage p) tr) (h6 : (M.decl p).outside c = false) (h7 : (M.sdeclOf p).device c = false)
    (h8 : ∀ m ∈ Goal.sMarksOf (M.simage p) tr c, m.1 ≠ 0)
    (hA : ∀ h es u, M.rowsHold p h → Ref.ReachesBy (M.step p h) (M.initOn p (SState.start os)) es u →
      M.EndRel p tr s u → ∃ m ∈ Goal.aMarksOf (Ref.emitted Ref.CEv.emit es) c, m.1 = 0) : ¬ M.SRealises p := by
  intro hS
  obtain ⟨_, h, es, u, g1, _, _, _, _, _, _, _, g2, _, _, _, g3, g4, _⟩ := hS.1 os hw tr s h1 h2 h3 h4 h5
  obtain ⟨m, hm, h0⟩ := hA h es u g1 g2 g4
  rw [← g3 c h6 h7] at hm
  exact h8 m hm h0

end Gabbro.Core.S.Apart
