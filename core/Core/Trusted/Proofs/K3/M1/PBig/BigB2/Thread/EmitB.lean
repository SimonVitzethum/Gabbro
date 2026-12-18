module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.LiveB1
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.LiveB2
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.LiveB3
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.LiveB4
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.EmitB1
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.EmitB2
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.EmitB3
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.EmitB4
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.EmitB5
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB.EmitB6

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- An unchanged handle of a register active before and after the step keeps
    label `0` at the next index, dispatched by address segment. -/
theorem liveB_succ_of_unchanged {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    (hdisj : Disjoint x) (hwf : x.WellFormed) {c : Ctx} (hc0 : c = 0)
    {dur : Instr → Nat} {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x i t.pc t) (hE : BasesDistB x i t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t')
    (hev : x.event i = some e)
    (hev2 : ∀ f e0, x.event f = some e0 →
      ((e0.ctx = c ∧ e0.ofHw = false) ∨ e0 = .crash) → (f, e0) ∈ (i, e) :: evs)
    (hincr : ((i, e) :: evs).Pairwise (fun p q => p.1 < q.1))
    (hbform : ∀ f e0, f ≤ i → x.event f = some e0 → BEventFormBig hw.pageWords e0)
    (hall0 : ∀ a base size gen owner l kind purpose,
      x.Created a base size gen owner l kind purpose → l = 0)
    {K : Nat} (hact : ActB t.pc K t) (hKsucc : ActB t'.pc K t')
    (hcapEq : t'.cap K = t.cap K) :
    ∀ lb, x.CellLabel (i + 1) (t'.cap K) lb → lb = 0 := by
  by_cases h1 : t.pc < pBigBase + 19
  · exact liveB_succ_1 F hdisj hwf hc0 hgenB hE hins hem hev hev2 hincr hbform hall0 hact
      hKsucc hcapEq h1
  · by_cases h2 : t.pc < pBigBase + 37
    · exact liveB_succ_2 F hdisj hwf hc0 hgenB hE hins hem hev hev2 hincr hbform hall0 hact
        hKsucc hcapEq (by omega) h2
    · by_cases h3 : t.pc < pBigBase + 56
      · exact liveB_succ_3 F hdisj hwf hc0 hgenB hE hins hem hev hev2 hincr hbform hall0 hact
          hKsucc hcapEq (by omega) h3
      · by_cases h4 : t.pc < pBigBase + 74
        · exact liveB_succ_4 F hdisj hwf hc0 hgenB hE hins hem hev hev2 hincr hbform hall0 hact
            hKsucc hcapEq (by omega) h4
        · by_cases h5 : t.pc < pBigBase + 93
          · exact liveB_succ_5 F hdisj hwf hc0 hgenB hE hins hem hev hev2 hincr hbform hall0 hact
              hKsucc hcapEq (by omega) h5
          · by_cases h6 : t.pc < pBigBase + 111
            · exact liveB_succ_6 F hdisj hwf hc0 hgenB hE hins hem hev hev2 hincr hbform hall0
                hact hKsucc hcapEq (by omega) h6
            · by_cases h7 : t.pc < pBigBase + 130
              · exact liveB_succ_7 F hdisj hwf hc0 hgenB hE hins hem hev hev2 hincr hbform hall0
                  hact hKsucc hcapEq (by omega) h7
              · exact liveB_succ_8 F hdisj hwf hc0 hgenB hE hins hem hev hev2 hincr hbform hall0
                  hact hKsucc hcapEq (by omega)

/-- The remaining cases of `genB_emit_at`, dispatched by address segment. -/
theorem genB_emit_at_else {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    (hdisj : Disjoint x) (hwf : x.WellFormed) {c : Ctx} (hc0 : c = 0)
    {dur : Instr → Nat} {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x i t.pc t) (hE : BasesDistB x i t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t')
    (hev : x.event i = some e)
    (hev2 : ∀ f e0, x.event f = some e0 →
      ((e0.ctx = c ∧ e0.ofHw = false) ∨ e0 = .crash) → (f, e0) ∈ (i, e) :: evs)
    (hincr : ((i, e) :: evs).Pairwise (fun p q => p.1 < q.1))
    (hbform : ∀ f e0, f ≤ i → x.event f = some e0 → BEventFormBig hw.pageWords e0)
    (hall0 : ∀ a base size gen owner l kind purpose,
      x.Created a base size gen owner l kind purpose → l = 0)
    {K : Nat} (hK : ActB t'.pc K t')
    (hdisjK : ¬ActB t.pc K t ∨ ¬t'.cap K = t.cap K) :
    ∀ lb, x.CellLabel (i + 1) (t'.cap K) lb → lb = 0 := by
  by_cases h0 : t.pc < pBigBase + 9
  · exact genB_emit_at_else_1a F hdisj hwf hc0 hgenB hE hins hem hev hev2 hincr hbform
      hall0 hK hdisjK h0
    by_cases h1 : t.pc < pBigBase + 19
    · exact genB_emit_at_else_1b F hdisj hwf hc0 hgenB hE hins hem hev hev2 hincr hbform
        hall0 hK hdisjK (by omega) h1
      by_cases h2 : t.pc < pBigBase + 28
      · exact genB_emit_at_else_2a F hdisj hwf hc0 hgenB hE hins hem hev hev2 hincr hbform
          hall0 hK hdisjK (by omega) h2
        by_cases h3 : t.pc < pBigBase + 37
        · exact genB_emit_at_else_2b F hdisj hwf hc0 hgenB hE hins hem hev hev2 hincr hbform
            hall0 hK hdisjK (by omega) h3
          by_cases h4 : t.pc < pBigBase + 46
          · exact genB_emit_at_else_3a F hdisj hwf hc0 hgenB hE hins hem hev hev2 hincr hbform
              hall0 hK hdisjK (by omega) h4
            by_cases h5 : t.pc < pBigBase + 56
            · exact genB_emit_at_else_3b F hdisj hwf hc0 hgenB hE hins hem hev hev2 hincr hbform
                hall0 hK hdisjK (by omega) h5
              by_cases h6 : t.pc < pBigBase + 65
              · exact genB_emit_at_else_4a F hdisj hwf hc0 hgenB hE hins hem hev hev2 hincr hbform
                  hall0 hK hdisjK (by omega) h6
                by_cases h7 : t.pc < pBigBase + 74
                · exact genB_emit_at_else_4b F hdisj hwf hc0 hgenB hE hins hem hev hev2 hincr hbform
                    hall0 hK hdisjK (by omega) h7
                  by_cases h8 : t.pc < pBigBase + 84
                  · exact genB_emit_at_else_5a F hdisj hwf hc0 hgenB hE hins hem hev hev2 hincr hbform
                      hall0 hK hdisjK (by omega) h8
                    by_cases h9 : t.pc < pBigBase + 93
                    · exact genB_emit_at_else_5b F hdisj hwf hc0 hgenB hE hins hem hev hev2 hincr hbform
                        hall0 hK hdisjK (by omega) h9
                      by_cases h10 : t.pc < pBigBase + 102
                      · exact genB_emit_at_else_6a F hdisj hwf hc0 hgenB hE hins hem hev hev2 hincr hbform
                          hall0 hK hdisjK (by omega) h10
                        by_cases h11 : t.pc < pBigBase + 111
                        · exact genB_emit_at_else_6b F hdisj hwf hc0 hgenB hE hins hem hev hev2 hincr hbform
                            hall0 hK hdisjK (by omega) h11
                          by_cases h12 : t.pc < pBigBase + 120
                          · exact genB_emit_at_else_7a F hdisj hwf hc0 hgenB hE hins hem hev hev2 hincr hbform
                              hall0 hK hdisjK (by omega) h12
                            by_cases h13 : t.pc < pBigBase + 130
                            · exact genB_emit_at_else_7b F hdisj hwf hc0 hgenB hE hins hem hev hev2 hincr hbform
                                hall0 hK hdisjK (by omega) h13
                              by_cases h14 : t.pc < pBigBase + 140
                              · exact genB_emit_at_else_8a F hdisj hwf hc0 hgenB hE hins hem hev hev2 hincr hbform
                                  hall0 hK hdisjK (by omega) h14
                                exact genB_emit_at_else_8b F hdisj hwf hc0 hgenB hE hins hem hev hev2 hincr hbform
                                  hall0 hK hdisjK (by omega)

/-- An emitting step of `p_big` keeps the generation facts at the next index. -/
theorem genB_emit_at {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    (hdisj : Disjoint x) (hwf : x.WellFormed) {c : Ctx} (hc0 : c = 0)
    {dur : Instr → Nat} {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x i t.pc t) (hE : BasesDistB x i t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t')
    (hev : x.event i = some e)
    (hev2 : ∀ f e0, x.event f = some e0 →
      ((e0.ctx = c ∧ e0.ofHw = false) ∨ e0 = .crash) → (f, e0) ∈ (i, e) :: evs)
    (hincr : ((i, e) :: evs).Pairwise (fun p q => p.1 < q.1))
    (hbform : ∀ f e0, f ≤ i → x.event f = some e0 → BEventFormBig hw.pageWords e0)
    (hall0 : ∀ a base size gen owner l kind purpose,
      x.Created a base size gen owner l kind purpose → l = 0) :
    GenB x (i + 1) t'.pc t' := by
  subst hc0
  intro K hK lb hl
  by_cases hact : ActB t.pc K t
  · by_cases hcapEq : t'.cap K = t.cap K
    · have h0 := liveB_succ_of_unchanged F hdisj hwf rfl hgenB hE hins hem hev hev2
        hincr hbform hall0 hact hK hcapEq lb hl
      omega
    · exact genB_emit_at_else F hdisj hwf rfl hgenB hE hins hem hev hev2 hincr hbform
        hall0 hK (Or.inr hcapEq) lb hl
  · exact genB_emit_at_else F hdisj hwf rfl hgenB hE hins hem hev hev2 hincr hbform
      hall0 hK (Or.inl hact) lb hl

/-- An emitting step of `p_big` keeps the generation facts at the next thread
    index: at `i + 1` by `genB_emit_at`, then over the quiet interval up to the
    next event of the thread by `genB_transfer`, whose quietness comes from
    `noEndsAll_between` for the tail (its event membership from the head's, its
    minimum from `nextIndex_le_of_mem`). -/
theorem genB_emit {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    (hdisj : Disjoint x) (hwf : x.WellFormed) {c : Ctx} (hc0 : c = 0)
    {dur : Instr → Nat} {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    {t t' : TCtl} {ins : Instr}
    (hgenB : GenB x i t.pc t) (hE : BasesDistB x i t)
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t')
    (hev : x.event i = some e)
    (hev2 : ∀ f e0, x.event f = some e0 →
      ((e0.ctx = c ∧ e0.ofHw = false) ∨ e0 = .crash) → (f, e0) ∈ (i, e) :: evs)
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
  have hgen1 : GenB x (i + 1) t'.pc t' := genB_emit_at F hdisj hwf rfl hgenB hE hins
    hem hev hev2 hincr hbform_le hall0
  have hev2_tail : ∀ f e0, x.event f = some e0 →
      ((e0.ctx = 0 ∧ e0.ofHw = false) ∨ e0 = .crash) → i < f → (f, e0) ∈ evs :=
    fun f e0 hf hc hif => mem_tail_of_index_gt (hev2 f e0 hf hc) hif
  have hmin : ∀ p ∈ evs, nextIndex x evs ≤ p.1 :=
    nextIndex_le_of_mem (List.pairwise_cons.mp hincr).2
  exact genB_transfer hall0 hi_next hgen1 (fun K => rfl) rfl (fun r => rfl)
    (fun base f e0 hf hf1 hf2 =>
      let hq := noEndsAll_between hev2_tail hmin hbform base f e0 hf (by omega) hf2
      ⟨hq.1, hq.2.2.2.1, hq.2.2.2.2⟩)

end Gabbro.Core.Goal.M1.BigB