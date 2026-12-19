module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.Live.LiveB1
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.Live.LiveB2
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.Live.LiveB3
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.Live.LiveB4
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB1
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB2
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB3
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB4
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB5
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB6
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB7b
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB8c
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB9b
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB10c
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB11c
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB12c
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB13b
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Bases.EmitB14b
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB15
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB16b
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB17
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB18
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB19
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.Gen.EmitB20

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- An unchanged handle of a register active before and after the step keeps
    label `0` at the next index, dispatched by address segment. -/
theorem liveB_succ_of_unchanged {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    (hdisj : Disjoint x) (hwf : x.WellFormed)
    (hfresh : ∀ a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂, a ≠ b →
      x.event a = some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁) →
      x.event b = some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂) → False)
    {c : Ctx} (hc0 : c = 0)
    {dur : Instr → Nat} {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    (hhist : CapHistEnds x i)
    {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x i t.pc t) (hE : BasesDistB x i t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t')
    (hev : x.event i = some e)
    (hall0 : ∀ a base size gen owner l kind purpose,
      x.Created a base size gen owner l kind purpose → l = 0)
    {K : Nat} (hact : ActB t.pc K t) (hKsucc : ActB t'.pc K t')
    (hcapEq : t'.cap K = t.cap K) :
    ∀ lb, x.CellLabel (i + 1) (t'.cap K) lb → lb = 0 := by
  by_cases h1 : t.pc < pBigBase + 19
  · exact liveB_succ_1 (evs := evs) F hdisj hwf hfresh hc0 hhist hgenB hE hins hem hev hall0 hact
      hKsucc hcapEq h1
  · by_cases h2 : t.pc < pBigBase + 37
    · exact liveB_succ_2 (evs := evs) F hdisj hwf hfresh hc0 hhist hgenB hE hins hem hev hall0 hact
        hKsucc hcapEq (by omega) h2
    · by_cases h3 : t.pc < pBigBase + 56
      · exact liveB_succ_3 (evs := evs) F hdisj hwf hfresh hc0 hhist hgenB hE hins hem hev hall0 hact
          hKsucc hcapEq (by omega) h3
      · by_cases h4 : t.pc < pBigBase + 74
        · exact liveB_succ_4 (evs := evs) F hdisj hwf hfresh hc0 hhist hgenB hE hins hem hev hall0 hact
            hKsucc hcapEq (by omega) h4
        · by_cases h5 : t.pc < pBigBase + 93
          · exact liveB_succ_5 (evs := evs) F hdisj hwf hfresh hc0 hhist hgenB hE hins hem hev hall0 hact
              hKsucc hcapEq (by omega) h5
          · by_cases h6 : t.pc < pBigBase + 111
            · exact liveB_succ_6 (evs := evs) F hdisj hwf hfresh hc0 hhist hgenB hE hins hem hev hall0
                hact hKsucc hcapEq (by omega) h6
            · by_cases h7 : t.pc < pBigBase + 130
              · exact liveB_succ_7 (evs := evs) F hdisj hwf hfresh hc0 hhist hgenB hE hins hem hev hall0
                  hact hKsucc hcapEq (by omega) h7
              · exact liveB_succ_8 (evs := evs) F hdisj hwf hfresh hc0 hhist hgenB hE hins hem hev hall0
                  hact hKsucc hcapEq (by omega)

/-- The remaining cases of `genB_emit_at`, dispatched by address segment. -/
theorem genB_emit_at_else {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    (hdisj : Disjoint x) (hwf : x.WellFormed)
    (hfresh : ∀ a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂, a ≠ b →
      x.event a = some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁) →
      x.event b = some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂) → False)
    {c : Ctx} (hc0 : c = 0)
    {dur : Instr → Nat} {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    (hhist : CapHistEnds x i)
    {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x i t.pc t) (hE : BasesDistB x i t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t')
    (hev : x.event i = some e)
    (hall0 : ∀ a base size gen owner l kind purpose,
      x.Created a base size gen owner l kind purpose → l = 0)
    {K : Nat} (hK : ActB t'.pc K t')
    (hdisjK : ¬ActB t.pc K t ∨ ¬t'.cap K = t.cap K) :
    ∀ lb, x.CellLabel (i + 1) (t'.cap K) lb → lb = 0 := by
  by_cases h0 : t.pc < pBigBase + 9
  · exact genB_emit_at_else_1a (evs := evs) F hdisj hwf hc0 hgenB hE hins hem hev hall0 hK hdisjK h0
  · by_cases h1 : t.pc < pBigBase + 19
    · exact genB_emit_at_else_1b (evs := evs) F hdisj hwf hc0 hgenB hE hins hem hev
        hall0 hK hdisjK (by omega) h1
    · by_cases h2 : t.pc < pBigBase + 28
      · exact genB_emit_at_else_2a (evs := evs) F hdisj hwf hc0 hgenB hE hins hem hev
          hall0 hK hdisjK (by omega) h2
      · by_cases h3 : t.pc < pBigBase + 37
        · exact genB_emit_at_else_2b (evs := evs) F hdisj hwf hc0 hgenB hE hins hem hev
            hall0 hK hdisjK (by omega) h3
        · by_cases h4 : t.pc < pBigBase + 46
          · exact genB_emit_at_else_3a (evs := evs) F hdisj hwf hc0 hgenB hE hins hem hev
              hall0 hK hdisjK (by omega) h4
          · by_cases h5 : t.pc < pBigBase + 56
            · exact genB_emit_at_else_3b (evs := evs) F hdisj hwf hc0 hgenB hE hins hem hev
                hall0 hK hdisjK (by omega) h5
            · by_cases h6 : t.pc < pBigBase + 65
              · exact genB_emit_at_else_4a (evs := evs) F hdisj hwf hc0 hgenB hE hins hem hev
                  hall0 hK hdisjK (by omega) h6
              · by_cases h7 : t.pc < pBigBase + 74
                · exact genB_emit_at_else_4b (evs := evs) F hdisj hwf hc0 hgenB hE hins hem hev
                    hall0 hK hdisjK (by omega) h7
                · by_cases h8 : t.pc < pBigBase + 84
                  · exact genB_emit_at_else_5a (evs := evs) F hdisj hwf hc0 hgenB hE hins hem hev
                      hall0 hK hdisjK (by omega) h8
                  · by_cases h9 : t.pc < pBigBase + 93
                    · by_cases h89 : t.pc < pBigBase + 89
                      · by_cases h87 : t.pc < pBigBase + 87
                        · exact genB_emit_at_else_5b (evs := evs) F hdisj hwf hc0 hgenB hE hins hem hev
                            hall0 hK hdisjK (by omega) h87
                        · exact genB_emit_at_else_5b2x (evs := evs) F hdisj hwf hc0 hgenB hE hins hem hev
                            hall0 hK hdisjK (by omega) (by omega)
                      · exact genB_emit_at_else_5b2 (evs := evs) F hdisj hwf hc0 hgenB hE hins hem hev
                          hall0 hK hdisjK (by omega) (by omega)
                    · by_cases h10 : t.pc < pBigBase + 102
                      · by_cases h98 : t.pc < pBigBase + 98
                        · exact genB_emit_at_else_6a (evs := evs) F hdisj hwf hc0 hgenB hE hins hem hev
                            hall0 hK hdisjK (by omega) h98
                        · exact genB_emit_at_else_6a2 (evs := evs) F hdisj hwf hc0 hgenB hE hins hem hev
                            hall0 hK hdisjK (by omega) (by omega)
                      · by_cases h11 : t.pc < pBigBase + 111
                        · exact genB_emit_at_else_6b (evs := evs) F hdisj hwf hc0 hgenB hE hins hem hev
                            hall0 hK hdisjK (by omega) h11
                        · by_cases h12 : t.pc < pBigBase + 120
                          · exact genB_emit_at_else_7a (evs := evs) F hdisj hwf hc0 hgenB hE hins hem hev
                              hall0 hK hdisjK (by omega) h12
                          · by_cases h13 : t.pc < pBigBase + 130
                            · exact genB_emit_at_else_7b (evs := evs) F hdisj hwf hc0 hgenB hE hins hem hev
                                hall0 hK hdisjK (by omega) h13
                            · by_cases h14 : t.pc < pBigBase + 140
                              · by_cases h135 : t.pc < pBigBase + 135
                                · by_cases h132 : t.pc < pBigBase + 132
                                  · exact genB_emit_at_else_8a (evs := evs) F hdisj hwf hc0 hgenB hE hins hem hev
                                      hall0 hK hdisjK (by omega) h14
                                  · exact genB_emit_at_else_8a3 (evs := evs) F hdisj hwf hc0 hgenB hE hins hem hev
                                      hall0 hK hdisjK (by omega) (by omega)
                                · by_cases h138 : t.pc < pBigBase + 138
                                  · by_cases h136 : t.pc < pBigBase + 136
                                    · exact genB_emit_at_else_8a2 (evs := evs) F hdisj hwf hc0 hgenB hE hins hem hev
                                        hall0 hK hdisjK (by omega) h136
                                    · exact genB_emit_at_else_8a2x (evs := evs) F hdisj hwf hc0 hgenB hE hins hem hev
                                        hall0 hK hdisjK (by omega) (by omega)
                                  · exact genB_emit_at_else_8a2b (evs := evs) F hdisj hwf hc0 hgenB hE hins hem hev
                                      hall0 hK hdisjK (by omega) (by omega)
                              · by_cases h143 : t.pc < pBigBase + 143
                                · exact genB_emit_at_else_8b (evs := evs) F hdisj hwf hc0 hgenB hE hins hem hev
                                    hall0 hK hdisjK (by omega) h143
                                · exact genB_emit_at_else_8b2 (evs := evs) F hdisj hwf hc0 hgenB hE hins hem hev
                                    hall0 hK hdisjK (by omega)

/-- An emitting step of `p_big` keeps the generation facts at the next index. -/
theorem genB_emit_at {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    (hdisj : Disjoint x) (hwf : x.WellFormed)
    (hfresh : ∀ a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂, a ≠ b →
      x.event a = some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁) →
      x.event b = some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂) → False)
    {c : Ctx} (hc0 : c = 0)
    {dur : Instr → Nat} {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    (hhist : CapHistEnds x i)
    {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x i t.pc t) (hE : BasesDistB x i t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t')
    (hev : x.event i = some e)
    (hall0 : ∀ a base size gen owner l kind purpose,
      x.Created a base size gen owner l kind purpose → l = 0) :
    GenB x (i + 1) t'.pc t' := by
  subst hc0
  intro K hK lb hl
  by_cases hact : ActB t.pc K t
  · by_cases hcapEq : t'.cap K = t.cap K
    · have h0 := liveB_succ_of_unchanged (evs := evs) F hdisj hwf hfresh rfl hhist hgenB hE hins hem hev
        hall0 hact hK hcapEq lb hl
      omega
    · exact genB_emit_at_else (evs := evs) F hdisj hwf hfresh rfl hhist hgenB hE hins hem hev
        hall0 hK (Or.inr hcapEq) lb hl
  · exact genB_emit_at_else (evs := evs) F hdisj hwf hfresh rfl hhist hgenB hE hins hem hev
      hall0 hK (Or.inl hact) lb hl

/-- An emitting step of `p_big` keeps the generation facts at the next thread
    index: at `i + 1` by `genB_emit_at`, then over the quiet interval up to the
    next event of the thread by `genB_transfer`, whose quietness comes from
    `noEndsAll_between` for the tail (its event membership from the head's, its
    minimum from `nextIndex_le_of_mem`). -/
theorem genB_emit {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    (hdisj : Disjoint x) (hwf : x.WellFormed)
    (hfresh : ∀ a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂, a ≠ b →
      x.event a = some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁) →
      x.event b = some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂) → False)
    {c : Ctx} (hc0 : c = 0)
    {dur : Instr → Nat} {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    (hhist : CapHistEnds x i)
    {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x i t.pc t) (hE : BasesDistB x i t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t')
    (hev : x.event i = some e)
    (hev2 : ∀ f e0, x.event f = some e0 →
      ((e0.ctx = c ∧ e0.ofHw = false) ∨ e0 = .crash) → i < f → (f, e0) ∈ evs)
    (hincr : ((i, e) :: evs).Pairwise (fun p q => p.1 < q.1))
    (hbform : ∀ f e0, f < nextIndex x evs → x.event f = some e0 →
      BEventFormBig hw.pageWords e0)
    (hall0 : ∀ a base size gen owner l kind purpose,
      x.Created a base size gen owner l kind purpose → l = 0) :
    GenB x (nextIndex x evs) t'.pc t' := by
  subst hc0
  have hi_next : i < nextIndex x evs := by
    cases evs with
    | nil => exact (hwf.domain i).mp (by simp only [hev, Option.isSome_some])
    | cons p rest => exact (List.pairwise_cons.mp hincr).1 p List.mem_cons_self
  have hbform_le : ∀ f e0, f ≤ i → x.event f = some e0 →
      BEventFormBig hw.pageWords e0 :=
    fun f e0 hf hf0 => hbform f e0 (lt_of_le_of_lt hf hi_next) hf0
  have hgen1 : GenB x (i + 1) t'.pc t' := genB_emit_at (evs := evs) F hdisj hwf hfresh rfl hhist hgenB hE hins
    hem hev hall0
  have hmin : ∀ p ∈ evs, nextIndex x evs ≤ p.1 :=
    nextIndex_le_of_mem (List.pairwise_cons.mp hincr).2
  exact genB_transfer hall0 hi_next hgen1 (fun K => rfl) rfl (fun r => rfl)
    (fun base f e0 hf hf1 hf2 =>
      let hq := noEndsAll_between hev2 hmin hbform base f e0 hf (by omega) hf2
      ⟨hq.1, hq.2.2.2.1, hq.2.2.2.2⟩)

/-- At an address whose instruction ends a cell (a free, a quarantine or a
    revoke of register `k`), register `k` is in its generation range: those
    are exactly the addresses the generation fact `GenB` speaks about for the
    ended register. -/
theorem ends_pc_genCapRange {M : CodeModel} (F : PBigFacts M)
    {pc : Nat} {ins : Instr} {k : Nat}
    (hins : (M.code p_big).instr pc = some ins)
    (hends : ins = .free k ∨ ins = .quarantine k ∨ ins = .revoke k) :
    GenCapRange pc k := by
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
  all_goals rcases hends with h1 | h1 | h1
  all_goals cases h1
  all_goals unfold GenCapRange GenCapRangeB
  all_goals omega

/-- An emitting step of `p_big` keeps the cap history at the next index: a
    freshly allocated handle was created at the emitting index, an unchanged
    handle was created before it, a failed allocation leaves the empty handle,
    and the event itself, if it ends a cell, ends a handle created before it
    and recorded not freed at it (its generation fact at its address). -/
theorem capHistB_emit_at {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    (hfresh : ∀ a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂, a ≠ b →
      x.event a = some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁) →
      x.event b = some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂) → False)
    {c : Ctx} (hc0 : c = 0)
    {dur : Instr → Nat} {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    {t t' : TCtl} {ins : Instr}
    (hcapB : CapHistB x i t) (hgenB : GenB x i t.pc t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t')
    (hev : x.event i = some e) :
    CapHistB x (i + 1) t' := by
  subst hc0
  have hold : ∀ K, t.cap K ≠ noHandle → t'.cap K = t.cap K →
      (∃ a sz own l kd pu, x.Created a (t'.cap K).base sz (t'.cap K).gen own l kd pu ∧
        a < i + 1) := by
    intro K hK hcap
    obtain ⟨a, sz, own, l, kd, pu, hcr, hai⟩ := hcapB.1 K hK
    exact ⟨a, sz, own, l, kd, pu, by rw [hcap]; exact hcr, by omega⟩
  refine ⟨?_, ?_⟩
  · intro K hK
    cases hem with
    | alloc k size label kind purpose layout exec base gen owner _ _ _ _ _ hgen =>
      by_cases hk : K = k
      · subst hk
        simp only [TCtl.put, ↓reduceIte]
        exact ⟨i, _, _, _, _, _, ⟨_, _, _, _, hev⟩, by omega⟩
      · exact hold K (by simp only [TCtl.put, hk, ↓reduceIte] at hK; exact hK) (by simp only [TCtl.put, hk, ↓reduceIte]; rfl)
    | allocS k st size label kind purpose layout exec base gen owner _ _ _ _ _ _ =>
      by_cases hk : K = k
      · subst hk
        simp only [TCtl.put, ↓reduceIte]
        exact ⟨i, _, _, _, _, _, ⟨_, _, _, _, hev⟩, by omega⟩
      · exact hold K (by simp only [TCtl.put, hk, ↓reduceIte] at hK; exact hK) (by simp only [TCtl.put, hk, ↓reduceIte]; rfl)
    | allocP k st pages label purpose base gen owner _ _ _ _ _ _ =>
      by_cases hk : K = k
      · subst hk
        simp only [TCtl.put, ↓reduceIte]
        exact ⟨i, _, _, _, _, _, ⟨_, _, _, _, hev⟩, by omega⟩
      · exact hold K (by simp only [TCtl.put, hk, ↓reduceIte] at hK; exact hK) (by simp only [TCtl.put, hk, ↓reduceIte]; rfl)
    | allocFail k size label kind purpose layout exec =>
      by_cases hk : K = k
      · subst hk
        exfalso
        apply hK
        exact if_pos rfl
      · exact hold K (by simp only [TCtl.put, hk, ↓reduceIte] at hK; exact hK) (by simp only [TCtl.put, hk, ↓reduceIte]; rfl)
    | allocSFail k st size label kind purpose layout exec =>
      by_cases hk : K = k
      · subst hk
        exfalso
        apply hK
        exact if_pos rfl
      · exact hold K (by simp only [TCtl.put, hk, ↓reduceIte] at hK; exact hK) (by simp only [TCtl.put, hk, ↓reduceIte]; rfl)
    | allocPFail k st pages label purpose =>
      by_cases hk : K = k
      · subst hk
        exfalso
        apply hK
        exact if_pos rfl
      · exact hold K (by simp only [TCtl.put, hk, ↓reduceIte] at hK; exact hK) (by simp only [TCtl.put, hk, ↓reduceIte]; rfl)
    | _ =>
      first
        | exact hold K hK rfl
        | (exfalso
           apply hK
           rfl)
  · intro f e0 h hf hev0 hends
    rcases (show f < i ∨ f = i by omega) with hfi | hfi
    · exact hcapB.2 f e0 h hfi hev0 hends
    · subst hfi
      have hee : e0 = e := Option.some.inj (hev0.symm.trans hev)
      subst hee
      cases hem with
      | free k lb hcell =>
        rcases hends with ⟨cf, d, shp, hcon⟩ | ⟨cf, hcon⟩ | ⟨cf, hcon⟩
        · cases hcon
          have hKr : GenCapRange t.pc k :=
            ends_pc_genCapRange F hins (Or.inl rfl)
          obtain ⟨a1, sz1, own1, l1, kd1, pu1, st1, ⟨c1, du1, ly1, shp1, he1⟩, hcell1, hne1⟩ :=
            genB_alive hgenB (Or.inl hKr)
          obtain ⟨a2, own2, l2, kd2, pu2, ⟨c2, du2, ly2, shp2, he2⟩, ha2i⟩ :=
            cellsAt_some_created f (t.cap k).base sz1 (t.cap k).gen st1 hcell1
          have haa : a1 = a2 := alloc_eq_of_sameGen hfresh he1 he2
          exact ⟨⟨a1, sz1, own1, l1, kd1, pu1, ⟨c1, du1, ly1, shp1, he1⟩, by omega⟩,
            ⟨sz1, st1, hcell1, hne1⟩⟩
        · cases hcon
        · cases hcon
      | quarantine k =>
        rcases hends with ⟨cf, d, shp, hcon⟩ | ⟨cf, hcon⟩ | ⟨cf, hcon⟩
        · cases hcon
        · cases hcon
          have hKr : GenCapRange t.pc k :=
            ends_pc_genCapRange F hins (Or.inr (Or.inl rfl))
          obtain ⟨a1, sz1, own1, l1, kd1, pu1, st1, ⟨c1, du1, ly1, shp1, he1⟩, hcell1, hne1⟩ :=
            genB_alive hgenB (Or.inl hKr)
          obtain ⟨a2, own2, l2, kd2, pu2, ⟨c2, du2, ly2, shp2, he2⟩, ha2i⟩ :=
            cellsAt_some_created f (t.cap k).base sz1 (t.cap k).gen st1 hcell1
          have haa : a1 = a2 := alloc_eq_of_sameGen hfresh he1 he2
          exact ⟨⟨a1, sz1, own1, l1, kd1, pu1, ⟨c1, du1, ly1, shp1, he1⟩, by omega⟩,
            ⟨sz1, st1, hcell1, hne1⟩⟩
        · cases hcon
      | revoke k =>
        rcases hends with ⟨cf, d, shp, hcon⟩ | ⟨cf, hcon⟩ | ⟨cf, hcon⟩
        · cases hcon
        · cases hcon
        · cases hcon
          have hKr : GenCapRange t.pc k :=
            ends_pc_genCapRange F hins (Or.inr (Or.inr rfl))
          obtain ⟨a1, sz1, own1, l1, kd1, pu1, st1, ⟨c1, du1, ly1, shp1, he1⟩, hcell1, hne1⟩ :=
            genB_alive hgenB (Or.inl hKr)
          obtain ⟨a2, own2, l2, kd2, pu2, ⟨c2, du2, ly2, shp2, he2⟩, ha2i⟩ :=
            cellsAt_some_created f (t.cap k).base sz1 (t.cap k).gen st1 hcell1
          have haa : a1 = a2 := alloc_eq_of_sameGen hfresh he1 he2
          exact ⟨⟨a1, sz1, own1, l1, kd1, pu1, ⟨c1, du1, ly1, shp1, he1⟩, by omega⟩,
            ⟨sz1, st1, hcell1, hne1⟩⟩
      | _ =>
        rcases hends with ⟨cf, d, shp, hcon⟩ | ⟨cf, hcon⟩ | ⟨cf, hcon⟩ <;> cases hcon

/-- An emitting step of `p_big` keeps the cap history at the next thread
    index: at `i + 1` by `capHistB_emit_at`, then over the quiet interval to
    the next event of the thread, on which no ending event stands. -/
theorem capHistB_emit {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    (hdisj : Disjoint x) (hwf : x.WellFormed)
    (hfresh : ∀ a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂, a ≠ b →
      x.event a = some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁) →
      x.event b = some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂) → False)
    {c : Ctx} (hc0 : c = 0)
    {dur : Instr → Nat} {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    {t t' : TCtl} {ins : Instr}
    (hcapB : CapHistB x i t) (hgenB : GenB x i t.pc t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t')
    (hev : x.event i = some e)
    (hev2 : ∀ f e0, x.event f = some e0 →
      ((e0.ctx = c ∧ e0.ofHw = false) ∨ e0 = .crash) → i < f → (f, e0) ∈ evs)
    (hincr : ((i, e) :: evs).Pairwise (fun p q => p.1 < q.1))
    (hbform : ∀ f e0, f < nextIndex x evs → x.event f = some e0 →
      BEventFormBig hw.pageWords e0) :
    CapHistB x (nextIndex x evs) t' := by
  subst hc0
  have hi_next : i < nextIndex x evs := by
    cases evs with
    | nil => exact (hwf.domain i).mp (by simp only [hev, Option.isSome_some])
    | cons p rest => exact (List.pairwise_cons.mp hincr).1 p List.mem_cons_self
  have hcap1 : CapHistB x (i + 1) t' :=
    capHistB_emit_at (evs := evs) F hfresh rfl hcapB hgenB hins hem hev
  have hmin : ∀ p ∈ evs, nextIndex x evs ≤ p.1 :=
    nextIndex_le_of_mem (List.pairwise_cons.mp hincr).2
  refine capHistB_transfer (by omega) hcap1 (fun K => rfl) ?_
  intro f e0 hf hf1 hf2 h hends
  have hq := noEndsAll_between hev2 hmin hbform h.base f e0 hf (by omega) hf2
  rcases hends with ⟨cf, d, shp, hcon⟩ | ⟨cf, hcon⟩ | ⟨cf, hcon⟩
  · exact hq.1 cf h d shp hcon rfl
  · exact hq.2.1 cf h hcon rfl
  · exact hq.2.2.1 cf h hcon rfl

end Gabbro.Core.Goal.M1.BigB
