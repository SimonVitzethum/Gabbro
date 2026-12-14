module

public import Core.Trusted.Proofs.K3.M1.RefAB.Common
public import Core.Trusted.Proofs.K3.M1.RefNamed.Common

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Well-formedness of a printed header/body text, from conditions over its header list
  and body list: the declarations are well formed, jump and branch targets land on body
  lines or at the end, entries land on body lines, and no body line reads as a
  declaration.
-/

/-- No printed body line reads as a declaration line. -/
theorem declareLine_printStmt {s : Stmt} (hs : StmtTextOk s) :
    declareLine (joinWords (printStmt s)) = false := by
  cases s <;> simp only [declareLine, wordsOf_printStmt hs, printStmt] <;> rfl

/-- The declarations of a printed header/body text are well formed, given the
    declaration conditions over the header list itself and the body lines not declaring. -/
theorem declsWellFormed_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0)
    (h2 : ∀ dv c ps, DeclLine.device dv c ps ∈ ds → c ≠ 0 ∧
      (deviceAsks dv = true → ps ≠ []) ∧ (∀ k, DeclLine.outside c k ∉ ds) ∧
      ∀ l, DeclLine.entry c l ∉ ds)
    (h3 : ∀ dv₁ c₁ ps₁ dv₂ c₂ ps₂, DeclLine.device dv₁ c₁ ps₁ ∈ ds →
      DeclLine.device dv₂ c₂ ps₂ ∈ ds → (dv₁ ≠ dv₂ ∨ c₁ ≠ c₂) →
      deviceAsks dv₁ = true → deviceAsks dv₂ = true →
      deviceQuestionsDisjoint ps₁ ps₂)
    (h4 : ∀ dv c ps, DeclLine.device dv c ps ∈ ds →
      (dv = .monitor ∨ dv = .rme ∨ dv = .worldGuard ∨ dv = .tdx) →
      (paramsOf ps).secureDom ≠ (paramsOf ps).normalDom)
    (h5 : ∀ dv c ps, DeclLine.device dv c ps ∈ ds →
      ps[1]? ≠ some 0 ∧ ps[6]? ≠ some 0 ∧ ps[7]? ≠ some 0 ∧ ps[10]? ≠ some 0)
    (h6 : ∀ b, DeclLine.deviceBase b ∈ ds → b ≠ 0)
    (h7 : ∀ c₁ l c₂, DeclLine.entry c₁ l ∈ ds → DeclLine.entry c₂ l ∈ ds → c₁ = c₂)
    (h8 : ∀ k, DeclLine.outside 0 k ∉ ds)
    (h9 : ∀ c n p r, DeclLine.ends c n p r ∈ ds → 0 < n ∧ 0 < r ∧ 0 < p ∧ p ≤ r)
    (h10 : ∀ q p r, DeclLine.privacy q p r ∈ ds → 0 < r ∧ r ≤ p)
    (h11 : ∀ q p r k, DeclLine.guess q p r k ∈ ds → 0 < r ∧ p < r ∧ 0 < k)
    (h12 : ∀ d n, DeclLine.share d n ∈ ds → 0 < n)
    (h13 : ∀ as, DeclLine.recover as ∈ ds →
      ∃ b n, DeclLine.durable b n ∈ ds ∧ 0 < n ∧ ∀ a ∈ as, a.inRegion b n)
    (h14 : ∀ q ws, DeclLine.random q ws ∈ ds → 0 < ws.sum ∧ ws.length ≤ 2 ^ 64)
    (h15 : ∀ q p r g, DeclLine.guess q p r g ∈ ds →
      ∃ ws, DeclLine.random q ws ∈ ds)
    (h16 : ∀ q p r ws, DeclLine.privacy q p r ∈ ds → DeclLine.random q ws ∉ ds)
    (h17 : ∀ c l k, DeclLine.entry c l ∈ ds → DeclLine.outside c k ∉ ds)
    (h18 : ∀ c l, DeclLine.entry c l ∈ ds →
      ds.length ≤ l ∧ l < ds.length + ss.length)
    (h19 : ∀ n, DeclLine.constTime n ∈ ds → 0 < n ∧ n < 2 ^ 64)
    (h20 : ∀ i, DeclLine.row i ∈ ds → i < 2 ^ 64 ∧
      ((i % 16 = 4 ∨ i % 16 = 6) → 0 < i / 16))
    (h21 : ∀ n i, DeclLine.constTime n ∈ ds → DeclLine.row i ∈ ds →
      (i % 16 = 6 → i / 16 = n) ∧ (i % 16 = 4 → n ≤ i / 16))
    (h22 : ∀ i j, DeclLine.row i ∈ ds → DeclLine.row j ∈ ds →
      (i % 16 = 6 → j % 16 = 6 → i / 16 = j / 16) ∧
      (i % 16 = 6 → j % 16 = 4 → i / 16 ≤ j / 16))
    (h23 : ∀ c n, DeclLine.budget c n ∈ ds → c < 2 ^ 64 ∧ n < 2 ^ 64)
    (h24 : ∀ d n, DeclLine.memLimit d n ∈ ds → d < 2 ^ 64 ∧ n < 2 ^ 64)
    (h25 : ∀ l n, DeclLine.holdLimit l n ∈ ds → l < 2 ^ 64 ∧ n < 2 ^ 64)
    (h26 : ∀ c n, DeclLine.outside c n ∈ ds → c < 2 ^ 64 ∧ n < 2 ^ 64)
    (h27 : ∀ c d, DeclLine.domain c d ∈ ds → c < 2 ^ 64 ∧ d < 2 ^ 64)
    (h28 : ∀ c ch, DeclLine.release c ch ∈ ds → c < 2 ^ 64 ∧ ch < 2 ^ 64)
    (h29 : ∀ d n, DeclLine.level d n ∈ ds → d < 2 ^ 64 ∧ n < 2 ^ 64)
    (h30 : ∀ q ws, DeclLine.random q ws ∈ ds → q < 2 ^ 64 ∧ ∀ w ∈ ws, w < 2 ^ 64)
    (h31 : ∀ c n p r, DeclLine.ends c n p r ∈ ds → c < 2 ^ 64 ∧ n < 2 ^ 64 ∧ r < 2 ^ 64)
    (h32 : ∀ c, DeclLine.terminates c ∈ ds → c < 2 ^ 64)
    (h33 : ∀ c b, DeclLine.expected c b ∈ ds → c < 2 ^ 64 ∧ b < 2 ^ 64)
    (h34 : ∀ q p r, DeclLine.privacy q p r ∈ ds → q < 2 ^ 64 ∧ p < 2 ^ 64 ∧ r < 2 ^ 64)
    (h35 : ∀ q p r k, DeclLine.guess q p r k ∈ ds →
      q < 2 ^ 64 ∧ r < 2 ^ 64 ∧ k < 2 ^ 64)
    (h36 : ∀ ch ts, DeclLine.protocol ch ts ∈ ds → ch < 2 ^ 64 ∧
      ∀ t ∈ ts, t.1 < 2 ^ 64 ∧ t.2.1 < 2 ^ 64 ∧ t.2.2 < 2 ^ 64)
    (h37 : ∀ d n, DeclLine.share d n ∈ ds → d < 2 ^ 64 ∧ n < 2 ^ 64)
    (h38 : ∀ dv c ps, DeclLine.device dv c ps ∈ ds →
      c < 2 ^ 64 ∧ ∀ x ∈ ps, x < 2 ^ 64)
    (h39 : ∀ b, DeclLine.deviceBase b ∈ ds → b < 2 ^ 64)
    (h40 : ∀ ch q side ts, DeclLine.session ch q side ts ∈ ds → ch < 2 ^ 64 ∧ q < 2 ^ 64 ∧
      ∀ t ∈ ts, t.1 < 2 ^ 64 ∧ t.2.2.1 < 2 ^ 64 ∧ t.2.2.2 < 2 ^ 64)
    (h41 : ∀ c cs, DeclLine.sends c cs ∈ ds → c < 2 ^ 64 ∧ ∀ ch ∈ cs, ch < 2 ^ 64)
    (h42 : ∀ c qs, DeclLine.asks c qs ∈ ds → c < 2 ^ 64 ∧ ∀ q ∈ qs, q < 2 ^ 64)
    (h43 : ∀ k pt, DeclLine.faults k pt ∈ ds →
      k < 2 ^ 64 ∧ ∀ o, pt = some o → o < 2 ^ 64)
    (h44 : ∀ n, DeclLine.os n ∈ ds → n < 2 ^ 64)
    (h45 : ∀ q n, DeclLine.label q n ∈ ds → q < 2 ^ 64 ∧ n < 2 ^ 64)
    (h46 : ∀ b n, DeclLine.durable b n ∈ ds → b < 2 ^ 64 ∧ n < 2 ^ 64 ∧ b + n ≤ 2 ^ 64)
    (h47 : ∀ as, DeclLine.recover as ∈ ds → ∀ a ∈ as, match a with
      | .eq l n => l < 2 ^ 64 ∧ n < 2 ^ 64
      | .ne l n => l < 2 ^ 64 ∧ n < 2 ^ 64
      | .le l l' => l < 2 ^ 64 ∧ l' < 2 ^ 64)
    (h48 : ∀ c l, DeclLine.entry c l ∈ ds → c < 2 ^ 64 ∧ l < 2 ^ 64)
    (h49 : ∀ d e, DeclLine.switch d e ∈ ds → d < 2 ^ 64 ∧ e < 2 ^ 64)
    (h50 : (ds.filterMap DeclLine.key).Nodup)
    (h51 : ∀ q p r c k, (DeclLine.privacy q p r ∈ ds ∨
        ∃ g, DeclLine.guess q p r g ∈ ds) → DeclLine.outside c k ∈ ds →
      ¬ Flows (labelOfText (printTextOf ds ss) q) k)
    (h52 : ∀ q p r, (DeclLine.privacy q p r ∈ ds ∨
        ∃ g, DeclLine.guess q p r g ∈ ds) →
      ¬ Flows (labelOfText (printTextOf ds ss) q) 0)
    (h53 : ∀ c, (∃ cs, DeclLine.sends c cs ∈ ds) ↔ ∃ qs, DeclLine.asks c qs ∈ ds)
    (h54 : ∀ s ∈ ss, declareLine (joinWords (printStmt s)) = false) :
    DeclsWellFormed (printTextOf ds ss) := _root_.Gabbro.Core.Goal.M1.RefNamed.declsWellFormed_printTextOf
    hds hss hne h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54

/-- A printed header/body text is well formed when its declarations are, its jump and
    branch targets land on body lines or at its end, and its entries land on body lines. -/
theorem wellFormedText_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0)
    (hdecls : DeclsWellFormed (printTextOf ds ss))
    (htargets : ∀ t, (∃ s ∈ ss, s = .jump t ∨ ∃ r, s = .branch r t) →
      (ds.length ≤ t ∧ t < ds.length + ss.length) ∨ t = ds.length + ss.length)
    (hentries : ∀ c l, DeclLine.entry c l ∈ ds →
      ds.length ≤ l ∧ l < ds.length + ss.length) :
    WellFormedText (printTextOf ds ss) := _root_.Gabbro.Core.Goal.M1.RefNamed.wellFormedText_printTextOf
    hds hss hne hdecls htargets hentries

end Gabbro.Core.Goal.M1.RefAB
