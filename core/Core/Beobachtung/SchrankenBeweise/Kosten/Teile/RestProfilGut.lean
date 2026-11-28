module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestProfilBasis

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A straight reservation of `code.length` consecutive rows drops one tick at
    every instruction, provided the charged cost covers the code. -/
theorem vor_gut (code : List Befehl) (tail : KostenRestZeile) (kosten : Nat)
    (hle : code.length ≤ kosten) :
    RestProfilGut code tail kosten
      ((tail.zahle (kosten - code.length)).vor code.length) := by
  refine ⟨KostenRestZeile.vor_laenge _ _, ?_, ?_, ?_⟩
  · intro nonempty counts
    have h0 : 0 < code.length := List.length_pos_iff.mpr nonempty
    rw [vor_zeile (tail.zahle (kosten - code.length)) code.length 0 counts h0,
      KostenRestZeile.zahle_wert]
    omega
  · intro nonempty counts
    have h0 : 0 < code.length := List.length_pos_iff.mpr nonempty
    have hlast : code.length - 1 < code.length := by omega
    rw [vor_zeile (tail.zahle (kosten - code.length)) code.length (code.length - 1)
      counts hlast, KostenRestZeile.zahle_wert]
    omega
  · intro counts i hi assign
    have hi0 : i < code.length := by omega
    rw [vor_drop (tail.zahle (kosten - code.length)) code.length i counts hi]
    exact le_rfl

/-- Blocks compose their statements' profiles and keep the same three legs. -/
theorem blockRestProfil_gut {oracle : Identifier → Nat → Option Nat} (hgut : oracleGut oracle)
    (stmtGut : ∀ {result : Option (Ty .value)} {before after : Scope}
      (pc : Nat) (tail : KostenRestZeile) (s : Stmt result before after), ∀ rows,
      stmtRestProfil oracle pc tail s = some rows →
        RestProfilGut (stmt s).code tail (schaetzeStmt oracle s).getD 0 rows) :
    ∀ {result : Option (Ty .value)} {before after : Scope}
      (pc : Nat) (tail : KostenRestZeile) (blk : Block result before after), ∀ rows,
      blockRestProfil oracle pc tail blk = some rows →
        RestProfilGut (block blk).code tail (schaetzeBlock oracle blk).getD 0 rows := by
  intro result before after pc tail blk
  induction blk with
  | done =>
    intro rows hrows
    simp only [blockRestProfil, block, schaetzeBlock, Option.getD_none] at hrows ⊢
    subst rows
    exact ⟨rfl, by simp only [List.not_mem_nil, false_implies, forall_const],
      by simp only [List.not_mem_nil, false_implies, forall_const],
      by simp only [List.getElem?_nil, false_and, exists_false, false_implies, forall_const]⟩
  | step first rest ih =>
    intro rows hrows
    simp only [blockRestProfil] at hrows
    cases hcost : schaetzeBlock oracle rest with
    | none => simp only [hcost, Option.bind_none] at hrows
    | some costRest =>
      cases hleft : stmtRestProfil oracle pc (tail.zahle costRest) first with
      | none => simp only [hleft, Option.bind_none] at hrows
      | some left =>
        cases hright : blockRestProfil oracle (pc + left.length) tail rest with
        | none => simp only [hright, Option.bind_none] at hrows
        | some right =>
          simp only [hleft, hright, Option.bind_some, Option.some.injEq] at hrows
          subst rows
          have gLeft := stmtGut pc (tail.zahle costRest) first left hleft
          have gRight := ih (pc + left.length) tail right hright
          have costFirst : (schaetzeStmt oracle first).getD 0 =
              (schaetzeStmt oracle first).getD 0 := rfl
          have stmtCost : (schaetzeStmt oracle first).isSome = true := by
            cases hsc : schaetzeStmt oracle first with
            | none => simp only [hsc, Option.bind_none] at hleft
            | some _ => simp only [hsc, Option.isSome_some]
          have costOfBlock : (schaetzeBlock oracle (Block.step first rest)).getD 0 =
              (schaetzeStmt oracle first).getD 0 + costRest := by
            simp only [schaetzeBlock]
            cases hs : schaetzeStmt oracle first with
            | none => simp only [hs, Option.bind_none] at hleft
            | some a => simp only [hs, hcost, Option.bind_some, Option.getD_some]
          rw [costOfBlock]
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [block, List.length_append, gLeft.1, gRight.1]
          · intro hne counts
            simp only [block] at hne
            have hcases : (stmt first).code ≠ [] ∨ (block rest).code ≠ [] := by
              simpa only [List.append_eq_nil, not_and_or] using hne
            rcases hcases with hn | hn
            · have h0 := gLeft.2.1 hn counts
              rw [zeileWert, List.getElem?_append_left hn] at h0 ⊢
              rw [zeileWert] at h0
              rw [KostenRestZeile.zahle_wert] at h0
              omega
            · have h0 := gRight.2.1 hn counts
              have hlt : (stmt first).code.length <
                  ((stmt first).code ++ (block rest).code).length := by
                simp only [List.length_append]
                have : 0 < (block rest).code.length := List.length_pos_iff.mpr hn
                omega
              rw [zeileWert, List.getElem?_append_left hlt] at h0 ⊢
              omega
          · intro hne counts
            simp only [block] at hne
            have hcases : (stmt first).code ≠ [] ∨ (block rest).code ≠ [] := by
              simpa only [List.append_eq_nil, not_and_or] using hne
            rcases hcases with hn | hn
            · have hlast := gLeft.2.2.1 hn counts
              have hdrop : (tail.wert counts + costRest) + 1 = (tail.zahle costRest).wert counts + 1 := by
                rw [KostenRestZeile.zahle_wert]
              rw [hdrop] at hlast
              have hidx : ((stmt first).code ++ (block rest).code).length - 1 =
                  (stmt first).code.length - 1 := by
                simp only [List.length_append]
                have : (block rest).code.length = 0 := by
                  by_contra diff
                  have pos : 0 < (block rest).code.length := Nat.pos_of_ne_zero diff
                  exact hn (List.eq_nil_of_length_eq_zero (by omega : (block rest).code.length = 0))
                omega
              rw [zeileWert, List.getElem?_append_left (by omega : (stmt first).code.length - 1 < (stmt first).code.length)]
              rw [hidx]
              rw [zeileWert] at hlast
              omega
            · have hlast := gRight.2.2.1 hn counts
              have hlen : (stmt first).code.length <
                  ((stmt first).code ++ (block rest).code).length := by
                simp only [List.length_append]
                have : 0 < (block rest).code.length := List.length_pos_iff.mpr hn
                omega
              rw [zeileWert, List.getElem?_append_right hlen]
              have hsub : ((stmt first).code ++ (block rest).code).length - 1 - (stmt first).code.length =
                  (block rest).code.length - 1 := by omega
              rw [hsub]
              rw [zeileWert] at hlast
              omega
          · intro counts i hi assign
            simp only [block] at hi assign ⊢
            by_cases hleftIdx : i < (stmt first).code.length
            · obtain ⟨b, head, isasg⟩ := assign
              have headL : (stmt first).code[i]? = some b := by
                simpa only [List.getElem?_append_left hleftIdx] using head
              have hiSuccL : i + 1 < (stmt first).code.length := by
                have hnext : i + 1 < ((stmt first).code ++ (block rest).code).length := hi
                simpa only [List.length_append] using hnext
              have dropL := gLeft.2.2.2 counts i hiSuccL ⟨b, headL, isasg⟩
              rw [zeileWert, List.getElem?_append_left hleftIdx]
              rw [zeileWert, List.getElem?_append_left hiSuccL]
              rw [zeileWert] at dropL
              rw [zeileWert] at dropL
              exact dropL
            · have hge : (stmt first).code.length ≤ i := Nat.le_of_not_gt hleftIdx
              have j := i - (stmt first).code.length
              obtain ⟨b, head, isasg⟩ := assign
              have headR : (block rest).code[j]? = some b := by
                have hsame : ((stmt first).code ++ (block rest).code)[i]? =
                    (block rest).code[j]? := by
                  rw [List.getElem?_append_right hge]
                simpa only [hsame] using head
              have hiSuccR : j + 1 < (block rest).code.length := by
                unfold j
                omega
              have dropR := gRight.2.2.2 counts j hiSuccR ⟨b, headR, isasg⟩
              rw [zeileWert, List.getElem?_append_right hge]
              rw [zeileWert, List.getElem?_append_right (by omega : (stmt first).code.length ≤ i + 1)]
              have hsidx : i + 1 - (stmt first).code.length = j + 1 := by unfold j; omega
              rw [hsidx]
              rw [zeileWert] at dropR
              rw [zeileWert] at dropR
              exact dropR

end Gabbro.Core.Beobachtung
