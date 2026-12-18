module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.EmitBCases
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.EmitB1
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.LiveB4

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- A handle allocated by an emitting step differs in base from another
    handle live at the next index: if the bases were equal, the other
    handle's creation and the allocation would share base and generation
    (the recorded cells at the next index agree), so freshness makes them
    one event, against the cap history — or, for the empty handle, against
    the generation the runtime gives the allocation over the recorded cell
    at `i`, which the other handle's generation fact at `i` fixes. -/
theorem basesDistB_alloc {x : Execution} {i : Nat} {t t' : TCtl} {K J b g : Nat}
    (hfresh : ∀ a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂, a ≠ b →
      x.event a = some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁) →
      x.event b = some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂) → False)
    (hcapB : CapHistB x i t) (hgenB : GenB x i t.pc t)
    (hcapK : t'.cap K = ⟨b, g, true⟩) (hcapJ : t'.cap J = t.cap J)
    {c1 sz1 ow1 l1 pu1 du1 shp1 : Nat} {kd1 : CellKind}
    {ly1 : Nat → Option (Nat × Nat)}
    (hevI : x.event i = some (.alloc c1 b sz1 g ow1 l1 kd1 pu1 du1 ly1 shp1))
    (hgenf : g = ((x.cellsAt i b).elim 0 fun c => c.2.1 + 1))
    (hactJ : ActB t.pc J t)
    (hlK : LiveB x (i + 1) (t'.cap K)) (hlJ : LiveB x (i + 1) (t'.cap J)) :
    (t'.cap K).base ≠ (t'.cap J).base := by
  intro hEqB
  obtain ⟨aJ, szJ, ownJ, lJ, kdJ, puJ, stJ, hcrJ, hcellJ, hneJ⟩ := hlJ
  obtain ⟨aK, szK, ownK, lK, kdK, puK, stK, hcrK, hcellK, hneK⟩ := hlK
  have hnew : x.cellsAt (i + 1) b = some (_, g, CellState.live) :=
    cellsAt_alloc_succ (kind := 0) (ly := 0) hevI
  simp only [hcapK] at hcellK hEqB
  rw [← hEqB] at hcellJ
  have he2 := Option.some.inj (hcellK.symm.trans hcellJ)
  simp only [Prod.mk.injEq] at he2
  obtain ⟨-, hgenJ, -⟩ := he2
  obtain ⟨cJ, duJ, lyJ, shpJ, hevJ⟩ := hcrJ
  have hevI' := hevI
  rw [hEqB, hgenJ] at hevI'
  have haaJ : aJ = i := alloc_eq_of_sameGen hfresh hevJ hevI'
  by_cases hcapJ0 : t.cap J = noHandle
  · obtain ⟨aJ2, szJ2, ownJ2, lJ2, kdJ2, puJ2, stJ2, hcrJ2, hcellJ2, hneJ2⟩ :=
      genB_alive hgenB hactJ
    rw [← hcapJ, ← hEqB] at hcellJ2
    have hstep : g = (t'.cap J).gen + 1 := by
      simp only [hgenf, hcellJ2, Option.elim]
    have hgen0 : (t'.cap J).gen = 0 := by
      simp only [hcapJ, hcapJ0, noHandle]
    omega
  · obtain ⟨aJ', szJ', ownJ', lJ', kdJ', puJ', hcrJ', haJ'i⟩ := hcapB.1 J hcapJ0
    rw [← hcapJ] at hcrJ'
    obtain ⟨cJ', duJ', lyJ', shpJ', hevJ'⟩ := hcrJ'
    have haaJJ : aJ' = aJ := alloc_eq_of_sameGen hfresh hevJ' hevJ
    omega

/-- The successor address of a silent step: one more, or a jump or branch
    target named by the instruction. -/
theorem silent_pc_cases {x : Execution} {hashf : Nat → Nat → Nat} {c n : Nat}
    {t t' : TCtl} {ins : Instr} (hs : Silent x hashf c n t ins t') :
    t'.pc = t.pc + 1 ∨ ∃ k, t'.pc = k ∧ (ins = .jump k ∨ ∃ r, ins = .branch r k) := by
  cases hs with
  | const r v => exact Or.inl rfl
  | arith o r a b => exact Or.inl rfl
  | jump k => exact Or.inr ⟨k, rfl, Or.inl rfl⟩
  | branchTaken r k _ => exact Or.inr ⟨k, rfl, Or.inr ⟨r, rfl⟩⟩
  | branchNext r k _ => exact Or.inl rfl
  | take m q j msg _ _ _ _ _ => exact Or.inl rfl
  | takeNone m q _ => exact Or.inl rfl
  | hash r a b => exact Or.inl rfl
  | msgPresent r m => exact Or.inl rfl
  | msgPayload r m => exact Or.inl rfl
  | pick k i => exact Or.inl rfl
  | flushTiming => exact Or.inl rfl

/-- No instruction of `p_big` picks a held handle. -/
theorem no_pick_of_p_big {M : CodeModel} (F : PBigFacts M)
    {pc : Nat} {ins : Instr} {k i : Nat}
    (hins : (M.code p_big).instr pc = some ins) (h : ins = .pick k i) :
    False := by
  rcases F.instrCases pc ins hins with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
  all_goals cases h

/-- A silent step of `p_big` keeps the cap history at the same index: every
    silent constructor but `pick` leaves the handles unchanged, and `p_big`
    has no `pick` instruction. -/
theorem capHistB_silent {M : CodeModel} (F : PBigFacts M) {x : Execution}
    {hashf : Nat → Nat → Nat} {c n : Nat} {t t' : TCtl} {ins : Instr}
    (hcapB : CapHistB x n t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hs : Silent x hashf c n (t.atJoin (M.code p_big).joinAt) ins t') :
    CapHistB x n t' := by
  cases hs with
  | pick k i => exact (no_pick_of_p_big F hins rfl).elim
  | _ => exact ⟨fun K hK => hcapB.1 K hK, hcapB.2⟩
/-- An allowed event of context `0` has the classified form of an execution,
    with the answer condition discharged by the caller. -/
theorem bevent_of_allowed {pw : Nat} {e : Ev} (hform : AllowedBEvBig pw 0 e)
    (hrecv : ∀ m, e = .recv 0 m → m.label = 0 ∧ m.payload < 2 ^ 64) :
    BEventFormBig pw e := by
  unfold AllowedBEvBig at hform
  unfold BEventFormBig
  rcases hform with ⟨b, gen, owner, d, ki, pu, shp, hh, hshp, hb, hd⟩ | ⟨b, gen, owner, d, shp, hh, hshp, hb⟩ 
    | ⟨sz, ki, pu, d, hh, hd⟩ |
    ⟨d, hh⟩ | ⟨b, g, w, d, hh, hb⟩ | ⟨b, g, w, rf, v, d, hh, hb⟩ | ⟨b, g, w, rf, d, hh, hb⟩ | ⟨h, d, shp, hh, hshp⟩ 
      | ⟨h, hh⟩ |
    ⟨h, hh⟩ | ⟨h, hh⟩ | ⟨h, hh⟩ | ⟨h, hh⟩ | ⟨k, l, v, d, nf, hh⟩ | ⟨k, d, hh⟩ | ⟨k, dest, hh⟩ | ⟨a, b, d, fa, fb, hh⟩
    | hh | hh | hh | hh | hh | hh | hh | ⟨d, hh, hd⟩ | hh | ⟨v, hh, hb⟩ | ⟨v, hh⟩ | ⟨d, rd, hh⟩ | ⟨cell, w, hh⟩ | ⟨m,
    hh⟩ | hh | ⟨pc, n, cell, w, sc, ds, hh, hr⟩ | hh | ⟨v, hh, hb⟩
  · exact Or.inl ⟨b, gen, owner, d, ki, pu, shp, hh, hshp, hb, hd⟩
  · exact Or.inr (Or.inl ⟨b, gen, owner, d, shp, hh, hshp, hb⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨sz, ki, pu, d, hh, hd⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, hh⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, g, w, d, hh, hb⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, g, w, rf, v, d, hh, hb⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, g, w, rf, d, hh, hb⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, d, shp, hh, hshp⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hh⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hh⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hh⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h,
    hh⟩)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨h, hh⟩))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨k, l, v, d, nf, hh⟩)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl ⟨k, d, hh⟩))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl ⟨k, dest, hh⟩)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, d, fa, fb, hh⟩))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh)))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh)))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh)))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh)))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, hh,
    hd⟩))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    hh)))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨v, hh, hb⟩))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨v, hh⟩)))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl ⟨d, rd, hh⟩))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl ⟨cell, w, hh⟩)))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hh, (hrecv m hh).1, (hrecv m hh).2⟩))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh)))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, n, cell, w, sc, ds, hh, hr⟩))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh)))))))))))))))))))))))))))))))))

  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
      Or.inr (Or.inl ⟨v, hh, hb⟩))))))))))))))))))))))))))))))))))

/-- An emitting step in address range `pBigBase + 19..pBigBase + 37` keeps the distinctness of active
    live bases at the next index: unchanged active handles were distinct
    before the step, an allocated handle differs by `basesDistB_alloc`. -/
theorem basesDistB_succ_2 {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    (hdisj : Disjoint x) (hwf : x.WellFormed)
    (hfresh : ∀ a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂, a ≠ b →
      x.event a = some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁) →
      x.event b = some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂) → False)
    {c : Ctx} (hc0 : c = 0)
    {dur : Instr → Nat} {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    (hhist : CapHistEnds x i)
    {t t' : TCtl} {ins : Instr}
    (hcapB : CapHistB x i t) (hgenB : GenB x i t.pc t) (hE : BasesDistB x i t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t')
    (hev : x.event i = some e)
    (hlo : pBigBase + 19 ≤ t.pc) (hhi : t.pc < pBigBase + 37) :
    BasesDistB x (i + 1) t' := by
  subst hc0
  rcases instrCases_19_37 F hins hlo hhi with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
  · cases hem
  · cases hem
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 21) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          rw [tctl_next_pc, tctl_atJoin_pc, hpc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          rw [tctl_next_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_false_at_21 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 21) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          rw [tctl_next_pc, tctl_atJoin_pc, hpc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          rw [tctl_next_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_false_at_21 hL).elim)
    exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 22) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          rw [tctl_next_pc, tctl_atJoin_pc, hpc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          rw [tctl_next_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_false_at_22 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 22) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          rw [tctl_next_pc, tctl_atJoin_pc, hpc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          rw [tctl_next_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_false_at_22 hL).elim)
    exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
  · cases hem
    · intro K J hKJ hK' hJ' hlK hlJ
      by_cases hKk : K = 1
      · subst hKk
        exact basesDistB_alloc hfresh hcapB hgenB emitAlloc_cap_self
          (by rw [emitAlloc_cap_ne (show J ≠ 1 from fun hJ => hKJ hJ.symm), tctl_atJoin_cap])
          hev (by assumption)
          (actB_of_alloc_ne hJ' (show J ≠ 1 from fun hJ => hKJ hJ.symm)
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_24 hL).1))
          hlK hlJ
      · by_cases hJk : J = 1
        · subst hJk
          exact Ne.symm (basesDistB_alloc hfresh hcapB hgenB emitAlloc_cap_self
            (by rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap])
            hev (by assumption)
            (actB_of_alloc_ne hK' hKk
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                  refine genCapRangeB_pred hR ?_
                  intro n hn
                  refine genStarts_ne hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_24 hL).1))
            hlJ hlK)
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_24 hL).1)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_24 hL).1)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · intro K J hKJ hK' hJ' hlK hlJ
      by_cases hKk : K = 1
      · subst hKk
        exact (actB_false_of_allocFail_k
          (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
          (by intro hR
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
              exact genCapRangeB_false_at_24 hR)
          (by intro st hL
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
              exact (linkPairB_at_24 hL).2)
          hK').elim
      · by_cases hJk : J = 1
        · subst hJk
          exact (actB_false_of_allocFail_k
            (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                exact genCapRangeB_false_at_24 hR)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_24 hL).2)
            hJ').elim
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_24 hL).1)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_24 hL).1)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  subst hc0
  rcases F.instrCases t.pc ins hins with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
    | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
  all_goals first
    | exact absurd hpc (by omega)
    | skip
  all_goals have hpc' : t'.pc = t.pc + 1 ∨ t'.pc = t.pc := emit_pc_big F hins hem
  all_goals cases hem
  all_goals intro K J hKJ hK' hJ' hlK hlJ
  all_goals rcases hK' with hK' | ⟨stK, hlinkK, hrK⟩
  all_goals rcases hJ' with hJ' | ⟨stJ, hlinkJ, hrJ⟩
  all_goals first
    | (unfold GenCapRange GenCapRangeB at hK'
       rcases hK' with ⟨rfl, hrK⟩ | ⟨rfl, hrK⟩ | ⟨rfl, hrK⟩ | ⟨rfl, hrK⟩)
    | skip
  all_goals first
    | (unfold GenCapRange GenCapRangeB at hJ'
       rcases hJ' with ⟨rfl, hrJ⟩ | ⟨rfl, hrJ⟩ | ⟨rfl, hrJ⟩ | ⟨rfl, hrJ⟩)
    | skip
  all_goals first
    | (unfold LinkPair LinkPairB at hlinkK
       rcases hlinkK with ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩
         | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩
         | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩
         | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩
         | ⟨h1K, rfl, rfl⟩ | ⟨h1K, rfl, rfl⟩)
    | skip
  all_goals first
    | (unfold LinkPair LinkPairB at hlinkJ
       rcases hlinkJ with ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩
         | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩
         | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩
         | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩
         | ⟨h1J, rfl, rfl⟩ | ⟨h1J, rfl, rfl⟩)
    | skip
  all_goals first
    | (refine hE K J hKJ ?_ ?_ ?_ ?_ <;> first
        | exact Or.inl (by unfold GenCapRange GenCapRangeB; omega)
        | exact Or.inr ⟨_, by unfold LinkPair LinkPairB; omega, by assumption⟩
        | exact genB_alive hgenB (Or.inl (by unfold GenCapRange GenCapRangeB; omega))
        | exact genB_alive hgenB
            (Or.inr ⟨_, by unfold LinkPair LinkPairB; omega, by assumption⟩))
    | exact basesDistB_alloc hfresh hcapB hgenB
        (by simp only [TCtl.put, TCtl.atJoin, ↓reduceIte])
        (by simp only [TCtl.put, TCtl.atJoin, ↓reduceIte]) hev
        (by assumption)
        (Or.inl (by unfold GenCapRange GenCapRangeB; omega)) hlK hlJ
    | exact Ne.symm (basesDistB_alloc hfresh hcapB hgenB
        (by simp only [TCtl.put, TCtl.atJoin, ↓reduceIte])
        (by simp only [TCtl.put, TCtl.atJoin, ↓reduceIte]) hev
        (by assumption)
        (Or.inl (by unfold GenCapRange GenCapRangeB; omega)) hlJ hlK)
    | (exfalso
       omega)
    | (exfalso
       simp only [TCtl.put, ↓reduceIte] at hrK
       omega)
    | (exfalso
       simp only [TCtl.put, ↓reduceIte] at hrJ
       omega)

  · cases hem
  · cases hem
  · cases hem
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 27) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          rw [tctl_next_pc, tctl_atJoin_pc, hpc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          rw [tctl_next_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_false_at_27 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 27) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          rw [tctl_next_pc, tctl_atJoin_pc, hpc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          rw [tctl_next_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_false_at_27 hL).elim)
    exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
  · cases hem
    · intro K J hKJ hK' hJ' hlK hlJ
      by_cases hKk : K = 1
      · subst hKk
        exact basesDistB_alloc hfresh hcapB hgenB emitAlloc_cap_self
          (by rw [emitAlloc_cap_ne (show J ≠ 1 from fun hJ => hKJ hJ.symm), tctl_atJoin_cap])
          hev (by assumption)
          (actB_of_alloc_ne hJ' (show J ≠ 1 from fun hJ => hKJ hJ.symm)
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_false_at_29 hL).elim))
          hlK hlJ
      · by_cases hJk : J = 1
        · subst hJk
          exact Ne.symm (basesDistB_alloc hfresh hcapB hgenB emitAlloc_cap_self
            (by rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap])
            hev (by assumption)
            (actB_of_alloc_ne hK' hKk
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                  refine genCapRangeB_pred hR ?_
                  intro n hn
                  refine genStarts_ne hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_false_at_29 hL).elim))
            hlJ hlK)
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_false_at_29 hL).elim)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_false_at_29 hL).elim)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · intro K J hKJ hK' hJ' hlK hlJ
      by_cases hKk : K = 1
      · subst hKk
        exact (actB_false_of_allocFail_k
          (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
          (by intro hR
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
              exact genCapRangeB_false_at_29 hR)
          (by intro st hL
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
              exact (linkPairB_false_at_29 hL).elim)
          hK').elim
      · by_cases hJk : J = 1
        · subst hJk
          exact (actB_false_of_allocFail_k
            (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                exact genCapRangeB_false_at_29 hR)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_false_at_29 hL).elim)
            hJ').elim
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_false_at_29 hL).elim)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_false_at_29 hL).elim)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
  · cases hem
    · intro K J hKJ hK' hJ' hlK hlJ
      by_cases hKk : K = 1
      · subst hKk
        exact basesDistB_alloc hfresh hcapB hgenB emitAlloc_cap_self
          (by rw [emitAlloc_cap_ne (show J ≠ 1 from fun hJ => hKJ hJ.symm), tctl_atJoin_cap])
          hev (by assumption)
          (actB_of_alloc_ne hJ' (show J ≠ 1 from fun hJ => hKJ hJ.symm)
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_31 hL).1))
          hlK hlJ
      · by_cases hJk : J = 1
        · subst hJk
          exact Ne.symm (basesDistB_alloc hfresh hcapB hgenB emitAlloc_cap_self
            (by rw [emitAlloc_cap_ne hKk, tctl_atJoin_cap])
            hev (by assumption)
            (actB_of_alloc_ne hK' hKk
              (by intro hR
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                  refine genCapRangeB_pred hR ?_
                  intro n hn
                  refine genStarts_ne hn ?_
                  decide)
              (by intro st hL
                  rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                  exact (linkPairB_at_31 hL).1))
            hlJ hlK)
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_31 hL).1)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_31 hL).1)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
    · intro K J hKJ hK' hJ' hlK hlJ
      by_cases hKk : K = 1
      · subst hKk
        exact (actB_false_of_allocFail_k
          (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
          (by intro hR
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
              exact genCapRangeB_false_at_31 hR)
          (by intro st hL
              rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
              exact (linkPairB_at_31 hL).2)
          hK').elim
      · by_cases hJk : J = 1
        · subst hJk
          exact (actB_false_of_allocFail_k
            (by rw [tctl_put_reg_self]; simp only [Nat.zero_mod])
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                exact genCapRangeB_false_at_31 hR)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_31 hL).2)
            hJ').elim
        · have hactK : ActB t.pc K t := actB_of_alloc_ne hK' hKk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_31 hL).1)
          have hactJ : ActB t.pc J t := actB_of_alloc_ne hJ' hJk
            (by intro hR
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hR
                refine genCapRangeB_pred hR ?_
                intro n hn
                refine genStarts_ne hn ?_
                decide)
            (by intro st hL
                rw [tctl_put_pc, tctl_upd_pc, tctl_atJoin_pc, hpc] at hL
                exact (linkPairB_at_31 hL).1)
          rw [emitAlloc_cap_ne hKk, emitAlloc_cap_ne hJk, tctl_atJoin_cap, tctl_atJoin_cap]
          exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
  · cases hem
  · cases hem
  · cases hem
  · cases hem
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 36) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          rw [tctl_next_pc, tctl_atJoin_pc, hpc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          rw [tctl_next_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_false_at_36 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 36) hpc
      (by rw [tctl_next_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          rw [tctl_next_pc, tctl_atJoin_pc, hpc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          rw [tctl_next_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_false_at_36 hL).elim)
    exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)
  · cases hem
    intro K J hKJ hK' hJ' hlK hlJ
    have hactK : ActB t.pc K t := actB_transfer_gen (pc' := 37) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hK'
      (by intro hR
          rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_false_at_37 hL).elim)
    have hactJ : ActB t.pc J t := actB_transfer_gen (pc' := 37) hpc
      (by rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc]) hJ'
      (by intro hR
          rw [tctl_next_pc, tctl_put_pc, tctl_atJoin_pc, hpc] at hR
          refine genCapRangeB_pred hR ?_
          intro n hn
          refine genStarts_ne hn ?_
          decide)
      (by intro st hL
          rw [tctl_next_pc, tctl_atJoin_pc, hpc] at hL
          exact (linkPairB_false_at_37 hL).elim)
    exact hE K J hKJ hactK hactJ (genB_alive hgenB hactK) (genB_alive hgenB hactJ)

end Gabbro.Core.Goal.M1.BigB
