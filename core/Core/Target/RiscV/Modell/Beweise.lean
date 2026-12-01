/-
  File:      core/Core/Target/RiscV/Modell/Beweise.lean
  Subject:   The forbidden outcomes of RVWMO as generic statements over every consistent candidate
             execution. Each is a cycle in `co | rfe | fr | ppo` (the model relation) or in
             `co | rf | fr | po-loc` (coherence). The witnesses are the source's own orderings:
             preserved program order, external reads-from, from-read and per-location program order.
-/
module

public import Core.Target.RiscV.Modell.Modell

@[expose] public section

namespace Gabbro.Core.Katalog.Rows.RiscV

open Gabbro.Core.Speicher
open Gabbro.Core.Speicher.Graph

variable {E Ort Wert : Type} {G : Graph E Ort Wert} {W : Welt E}

/-- A four-edge cycle in the model relation is impossible. -/
theorem kreis4 {a b c d : E} (hk : RvwmoKonsistent G W)
    (ab : modellSchritt G W a b) (bc : modellSchritt G W b c)
    (cd : modellSchritt G W c d) (da : modellSchritt G W d a) : False :=
  hk.2.2.1 a (Relation.TransGen.tail (Relation.TransGen.tail (Relation.TransGen.tail (Relation.TransGen.single ab) bc) cd) da)

/-- A five-edge cycle in the model relation is impossible. -/
theorem kreis5 {a b c d e : E} (hk : RvwmoKonsistent G W)
    (ab : modellSchritt G W a b) (bc : modellSchritt G W b c)
    (cd : modellSchritt G W c d) (de : modellSchritt G W d e)
    (ea : modellSchritt G W e a) : False :=
  hk.2.2.1 a (Relation.TransGen.tail (Relation.TransGen.tail (Relation.TransGen.tail (Relation.TransGen.tail (Relation.TransGen.single ab) bc) cd) de) ea)

/-- A six-edge cycle in the model relation is impossible. -/
theorem kreis6 {a b c d e f : E} (hk : RvwmoKonsistent G W)
    (ab : modellSchritt G W a b) (bc : modellSchritt G W b c)
    (cd : modellSchritt G W c d) (de : modellSchritt G W d e)
    (ef : modellSchritt G W e f) (fa : modellSchritt G W f a) : False :=
  hk.2.2.1 a (Relation.TransGen.tail (Relation.TransGen.tail (Relation.TransGen.tail (Relation.TransGen.tail (Relation.TransGen.tail (Relation.TransGen.single ab) bc) cd) de) ef) fa)

/-- The injections of the four components of `modellSchritt`. -/
theorem schritt_mo {a b : E} (h : G.mo a b) : modellSchritt G W a b := Or.inl h
theorem schritt_rfe {a b : E} (h : rfe G W a b) : modellSchritt G W a b :=
  Or.inr (Or.inl h)
theorem schritt_rb {a b : E} (h : G.rb a b) : modellSchritt G W a b :=
  Or.inr (Or.inr (Or.inl h))
theorem schritt_ppo {a b : E} (h : ppo G W a b) : modellSchritt G W a b :=
  Or.inr (Or.inr (Or.inr h))

/-- The injections of the four components of `kohaerenzSchritt`. -/
theorem koh_mo {a b : E} (h : G.mo a b) : kohaerenzSchritt G W a b := Or.inl h
theorem koh_rf {a b : E} (h : G.rf a b) : kohaerenzSchritt G W a b := Or.inr (Or.inl h)
theorem koh_rb {a b : E} (h : G.rb a b) : kohaerenzSchritt G W a b :=
  Or.inr (Or.inr (Or.inl h))
theorem koh_poL {a b : E} (h : poLoc G W a b) : kohaerenzSchritt G W a b :=
  Or.inr (Or.inr (Or.inr h))

/-! ## Building preserved program order from the source's annotations -/

/-- RCsc annotations keep two accesses in preserved program order (rule 7). -/
theorem ppoVonRcsc {a b : E} (ha : rcsc G W a) (h : G.po a b) (hb : rcsc G W b) :
    ppo G W a b := by
  simp only [ppo]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, h, hb⟩))))))

/-- An acquire annotation orders the access before a later memory access (rule 5). -/
theorem ppoVonErwerb {a b : E} (ha : erwerb G W a) (h : G.po a b) (hb : mem G W b) :
    ppo G W a b := by
  simp only [ppo]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, h, hb⟩))))

/-- A release annotation orders an earlier memory access before it (rule 6). -/
theorem ppoVonFreigabe {a b : E} (ha : mem G W a) (h : G.po a b) (hb : freigabe G W b) :
    ppo G W a b := by
  simp only [ppo]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, h, hb⟩)))))

/-- A data dependency into a store is preserved program order (rule 10). -/
theorem ppoVonDaten {a b : E} (ha : mem G W a) (hd : W.dataDep a b) (hb : schreibe G W b) :
    ppo G W a b := by
  simp only [ppo]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hd, hb⟩)))))))))

/-- An address dependency between memory accesses is preserved program order (rule 9). -/
theorem ppoVonAdresse {a b : E} (ha : mem G W a) (hd : W.addrDep a b) (hb : mem G W b) :
    ppo G W a b := by
  simp only [ppo]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hd, hb⟩))))))))

/-- A `fence rw,rw` between two memory accesses is preserved program order (rule 4). -/
theorem ppoVonZaunRwrw {a b f : E} (hf : W.fence f = .rwrw) (p₁ : G.po a f) (p₂ : G.po f b)
    (ha : mem G W a) (hb : mem G W b) : ppo G W a b := by
  have hz : zaunSchritt G W .rwrw a b := ⟨f, p₁, hf, p₂⟩
  have h4 : ppo4 G W a b := by
    simp only [ppo4]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hz, ha, hb⟩))))))))
  simp only [ppo]
  exact Or.inr (Or.inr (Or.inr (Or.inl h4)))

/-- A `fence r,r` between two loads is preserved program order (rule 4). -/
theorem ppoVonZaunRr {a b f : E} (hf : W.fence f = .rr) (p₁ : G.po a f) (p₂ : G.po f b)
    (ha : lese G W a) (hb : lese G W b) : ppo G W a b := by
  have hz : zaunSchritt G W .rr a b := ⟨f, p₁, hf, p₂⟩
  have h4 : ppo4 G W a b := by
    simp only [ppo4]
    exact Or.inl ⟨hz, ha, hb⟩
  simp only [ppo]
  exact Or.inr (Or.inr (Or.inr (Or.inl h4)))

/-- A `fence.tso` orders a load before a later memory access, or a store before a later store
    (rule 4): the source gives W→W and R→M, not W→R. -/
theorem ppoVonTso {a b f : E} (hf : W.fence f = .tso) (p₁ : G.po a f) (p₂ : G.po f b)
    (ha : lese G W a) (hb : mem G W b) : ppo G W a b := by
  have hz : zaunSchritt G W .tso a b := ⟨f, p₁, hf, p₂⟩
  have h4 : ppo4 G W a b := by
    simp only [ppo4]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hz, Or.inr ⟨ha, hb⟩⟩)))))))))
  simp only [ppo]
  exact Or.inr (Or.inr (Or.inr (Or.inl h4)))

/-- An external reads-from edge is a step of the model relation. -/
theorem rfeVonRf {a b : E} (h : G.rf a b) (hh : W.hart a ≠ W.hart b) : rfe G W a b :=
  ⟨h, hh⟩

/-! ## Rule 4 from compiler fence data: `fenceBetween` is the datum; rule 4 turns it into
    preserved program order. One lemma per blessed fence art, with exactly the predecessor/
    successor sets that art orders. -/

/-- `fence r,r` orders a read before a later read. -/
theorem fence_ppo_rr {a b : E} (hf : fenceBetween G W .rr a b)
    (ha : lese G W a) (hb : lese G W b) : ppo G W a b := by
  rcases hf with ⟨f, h₁, hf', h₂⟩
  have h4 : ppo4 G W a b := by
    simp only [ppo4]
    exact Or.inl ⟨⟨f, h₁, hf', h₂⟩, ha, hb⟩
  simp only [ppo]
  exact Or.inr (Or.inr (Or.inr (Or.inl h4)))

/-- `fence r,w` orders a read before a later write. -/
theorem fence_ppo_rw {a b : E} (hf : fenceBetween G W .rw a b)
    (ha : lese G W a) (hb : schreibe G W b) : ppo G W a b := by
  rcases hf with ⟨f, h₁, hf', h₂⟩
  have h4 : ppo4 G W a b := by
    simp only [ppo4]
    exact Or.inr (Or.inl ⟨⟨f, h₁, hf', h₂⟩, ha, hb⟩)
  simp only [ppo]
  exact Or.inr (Or.inr (Or.inr (Or.inl h4)))

/-- `fence r,rw` orders a read before any later access. -/
theorem fence_ppo_rrw {a b : E} (hf : fenceBetween G W .rrw a b)
    (ha : lese G W a) (hb : mem G W b) : ppo G W a b := by
  rcases hf with ⟨f, h₁, hf', h₂⟩
  have h4 : ppo4 G W a b := by
    simp only [ppo4]
    exact Or.inr (Or.inr (Or.inl ⟨⟨f, h₁, hf', h₂⟩, ha, hb⟩))
  simp only [ppo]
  exact Or.inr (Or.inr (Or.inr (Or.inl h4)))

/-- `fence w,r` orders a write before a later read. -/
theorem fence_ppo_wr {a b : E} (hf : fenceBetween G W .wr a b)
    (ha : schreibe G W a) (hb : lese G W b) : ppo G W a b := by
  rcases hf with ⟨f, h₁, hf', h₂⟩
  have h4 : ppo4 G W a b := by
    simp only [ppo4]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨f, h₁, hf', h₂⟩, ha, hb⟩)))
  simp only [ppo]
  exact Or.inr (Or.inr (Or.inr (Or.inl h4)))

/-- `fence w,w` orders a write before a later write. -/
theorem fence_ppo_ww {a b : E} (hf : fenceBetween G W .ww a b)
    (ha : schreibe G W a) (hb : schreibe G W b) : ppo G W a b := by
  rcases hf with ⟨f, h₁, hf', h₂⟩
  have h4 : ppo4 G W a b := by
    simp only [ppo4]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨f, h₁, hf', h₂⟩, ha, hb⟩))))
  simp only [ppo]
  exact Or.inr (Or.inr (Or.inr (Or.inl h4)))

/-- `fence w,rw` orders a write before any later access. -/
theorem fence_ppo_wrw {a b : E} (hf : fenceBetween G W .wrw a b)
    (ha : schreibe G W a) (hb : mem G W b) : ppo G W a b := by
  rcases hf with ⟨f, h₁, hf', h₂⟩
  have h4 : ppo4 G W a b := by
    simp only [ppo4]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨f, h₁, hf', h₂⟩, ha, hb⟩)))))
  simp only [ppo]
  exact Or.inr (Or.inr (Or.inr (Or.inl h4)))

/-- `fence rw,r` orders any access before a later read. -/
theorem fence_ppo_rwr {a b : E} (hf : fenceBetween G W .rwr a b)
    (ha : mem G W a) (hb : lese G W b) : ppo G W a b := by
  rcases hf with ⟨f, h₁, hf', h₂⟩
  have h4 : ppo4 G W a b := by
    simp only [ppo4]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨f, h₁, hf', h₂⟩, ha, hb⟩))))))
  simp only [ppo]
  exact Or.inr (Or.inr (Or.inr (Or.inl h4)))

/-- `fence rw,w` orders any access before a later write. -/
theorem fence_ppo_rww {a b : E} (hf : fenceBetween G W .rww a b)
    (ha : mem G W a) (hb : schreibe G W b) : ppo G W a b := by
  rcases hf with ⟨f, h₁, hf', h₂⟩
  have h4 : ppo4 G W a b := by
    simp only [ppo4]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨f, h₁, hf', h₂⟩, ha, hb⟩)))))))
  simp only [ppo]
  exact Or.inr (Or.inr (Or.inr (Or.inl h4)))

/-- `fence rw,rw` orders any access before any later access. -/
theorem fence_ppo_rwrw {a b : E} (hf : fenceBetween G W .rwrw a b)
    (ha : mem G W a) (hb : mem G W b) : ppo G W a b := by
  rcases hf with ⟨f, h₁, hf', h₂⟩
  have h4 : ppo4 G W a b := by
    simp only [ppo4]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨f, h₁, hf', h₂⟩, ha, hb⟩))))))))
  simp only [ppo]
  exact Or.inr (Or.inr (Or.inr (Or.inl h4)))

/-- `fence.tso` orders W→W and R→M only, never W→R. -/
theorem fence_ppo_tso {a b : E} (hf : fenceBetween G W .tso a b)
    (h : (schreibe G W a ∧ schreibe G W b) ∨ (lese G W a ∧ mem G W b)) : ppo G W a b := by
  rcases hf with ⟨f, h₁, hf', h₂⟩
  have h4 : ppo4 G W a b := by
    simp only [ppo4]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨⟨f, h₁, hf', h₂⟩, h⟩))))))))
  simp only [ppo]
  exact Or.inr (Or.inr (Or.inr (Or.inl h4)))

/-! ## The forbidden outcomes -/

/-- **Store buffering is forbidden when preserved program order orders store before load.**
    With `RCsc` annotations or a `rw,rw` / TSO fence the two stores precede their loads, so the two
    from-read edges close a cycle. Relaxed or plain acquire/release accesses leave the order out of
    `ppo`, and the same outcome is then allowed. -/
def SbVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (W : Welt E), RvwmoKonsistent G W ∧
    ∃ a₁ b₁ a₂ b₂ : E, ppo G W a₁ b₁ ∧ G.rb b₁ a₂ ∧ ppo G W a₂ b₂ ∧ G.rb b₂ a₁

theorem sb_verboten : SbVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, W, hk, a₁, b₁, a₂, b₂, p₁, r₁, p₂, r₂⟩
  exact kreis4 hk (schritt_ppo p₁) (schritt_rb r₁) (schritt_ppo p₂) (schritt_rb r₂)

/-- **Message passing is forbidden with a release flag and an acquire flag.** The data write
    precedes the flag write in `ppo` (rule 6), the flag read precedes the data read (rule 5), and
    the flag is read from another hart. A stale data read closes the cycle. -/
def MpVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (W : Welt E), RvwmoKonsistent G W ∧
    ∃ wd wf rf' rd : E, ppo G W wd wf ∧ rfe G W wf rf' ∧ ppo G W rf' rd ∧ G.rb rd wd

theorem mp_verboten : MpVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, W, hk, wd, wf, rf', rd, p₁, f, p₂, r⟩
  exact kreis4 hk (schritt_ppo p₁) (schritt_rfe f) (schritt_ppo p₂) (schritt_rb r)

/-- **Load buffering is forbidden when a dependency or fence preserves the load-store order.**
    Without such an order the outcome is allowed; RVWMO has no separate no-thin-air axiom. -/
def LbVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (W : Welt E), RvwmoKonsistent G W ∧
    ∃ r₁ w₁ r₂ w₂ : E, ppo G W r₁ w₁ ∧ rfe G W w₁ r₂ ∧ ppo G W r₂ w₂ ∧ rfe G W w₂ r₁

theorem lb_verboten : LbVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, W, hk, r₁, w₁, r₂, w₂, p₁, f₁, p₂, f₂⟩
  exact kreis4 hk (schritt_ppo p₁) (schritt_rfe f₁) (schritt_ppo p₂) (schritt_rfe f₂)

/-- **IRIW is forbidden when each reader's two loads are ordered** (RCsc or `fence r,r`). The two
    external reads and the two from-read edges close a six-edge cycle. Without that order the two
    readers may disagree, as the source allows. -/
def IriwVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (W : Welt E), RvwmoKonsistent G W ∧
    ∃ wx wy r1x r1y r2y r2x : E,
      rfe G W wx r1x ∧ ppo G W r1x r1y ∧ G.rb r1y wy ∧
      rfe G W wy r2y ∧ ppo G W r2y r2x ∧ G.rb r2x wx

theorem iriw_verboten : IriwVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, W, hk, wx, wy, r1x, r1y, r2y, r2x,
    f₁, p₁, r₁, f₂, p₂, r₂⟩
  exact kreis6 hk (schritt_rfe f₁) (schritt_ppo p₁) (schritt_rb r₁)
    (schritt_rfe f₂) (schritt_ppo p₂) (schritt_rb r₂)

/-- **Write-read causality is forbidden with an acquire annotation on both forwarding reads.**
    A value forwarded through two harts cannot be missed by the last read. -/
def WrcVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (W : Welt E), RvwmoKonsistent G W ∧
    ∃ wx r1 wy r2 r3 : E,
      rfe G W wx r1 ∧ ppo G W r1 wy ∧ rfe G W wy r2 ∧ ppo G W r2 r3 ∧ G.rb r3 wx

theorem wrc_verboten : WrcVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, W, hk, wx, r1, wy, r2, r3, f₁, p₁, f₂, p₂, r⟩
  exact kreis5 hk (schritt_rfe f₁) (schritt_ppo p₁) (schritt_rfe f₂) (schritt_ppo p₂) (schritt_rb r)

/-- **2+2W is forbidden in every mode:** writes to one location keep program order at that
    location, so the two stores closing the test contradict coherence already. -/
def ZweiPlusZweiWVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (W : Welt E), RvwmoKonsistent G W ∧
    ∃ wx₁ wx₂ : E, poLoc G W wx₁ wx₂ ∧ G.mo wx₂ wx₁

theorem zwei_plus_zwei_w_verboten : ZweiPlusZweiWVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, W, hk, wx₁, wx₂, p, m⟩
  exact hk.2.1 wx₁ (Relation.TransGen.tail (Relation.TransGen.single (koh_poL p)) (koh_mo m))

/-- **Write-write coherence** is forbidden in every mode. -/
def CoWWVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (W : Welt E), RvwmoKonsistent G W ∧
    ∃ w₁ w₂ : E, poLoc G W w₁ w₂ ∧ G.mo w₂ w₁

theorem coWW_verboten : CoWWVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, W, hk, w₁, w₂, p, m⟩
  exact hk.2.1 w₁ (Relation.TransGen.tail (Relation.TransGen.single (koh_poL p)) (koh_mo m))

/-- **Read-read coherence** is forbidden in every mode: a later read never takes an older write. -/
def CoRRVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (W : Welt E), RvwmoKonsistent G W ∧
    ∃ r₁ r₂ w₁ w₂ : E, poLoc G W r₁ r₂ ∧ G.rf w₂ r₁ ∧ G.rf w₁ r₂ ∧ G.rb r₂ w₂

theorem coRR_verboten : CoRRVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, W, hk, r₁, r₂, w₁, w₂, p, f₁, f₂, r⟩
  exact hk.2.1 r₁ (Relation.TransGen.tail (Relation.TransGen.tail (Relation.TransGen.single (koh_poL p)) (koh_rb r)) (koh_rf f₁))

end Gabbro.Core.Katalog.Rows.RiscV
