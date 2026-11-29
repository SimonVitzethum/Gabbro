module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.VorZielInnen

@[expose] public section

namespace Gabbro.Core.Beobachtung.Vorziel

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

mutual

theorem variantArmsZielInnen (tree : VariantArms result scope allowed labels payloads) :
    ∀ offset payload, (offset, payload) ∈ (variantArms tree).branches →
      1 ≤ offset ∧ offset ≤ (variantArms tree).body.code.length + 1 :=
  match tree with
  | .done => by
      intro offset payload h
      simp only [variantArms] at h
      cases h
  | .nullary _ _ body rest => by
      intro offset payload h
      simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
        Fragment.mitScope_code, List.length_append, List.length_cons,
        List.length_nil] at h ⊢
      simp only [List.mem_cons] at h
      rcases h with hnew | hshift
      · rcases hnew with ⟨rfl, rfl⟩
        omega
      · simp only [List.mem_map] at hshift
        obtain ⟨⟨o, p⟩, hp, heq⟩ := hshift
        have ih := variantArmsZielInnen rest o p hp
        rcases heq with ⟨rfl, rfl⟩
        omega
  | .payload _ _ _ body rest => by
      intro offset payload h
      simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
        Fragment.mitScope_code, List.length_append, List.length_cons,
        List.length_nil] at h ⊢
      simp only [List.mem_cons] at h
      rcases h with hnew | hshift
      · rcases hnew with ⟨rfl, rfl⟩
        omega
      · simp only [List.mem_map] at hshift
        obtain ⟨⟨o, p⟩, hp, heq⟩ := hshift
        have ih := variantArmsZielInnen rest o p hp
        rcases heq with ⟨rfl, rfl⟩
        omega
  | .wildcard body _ _ => by
      intro offset payload h
      simp only [variantArms, List.mem_replicate] at h ⊢
      rcases h with ⟨_, hEq⟩
      cases hEq
      omega

theorem stmtVorZielInnen (tree : Stmt result before after) :
    VorZielInnen (stmt tree).code :=
  match tree with
  | .letValue _ _ value => by
      simpa only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.append_assoc] using
        (VorZielInnen.append_nichtVor (exprVorZielInnen 0 value)
          (by simp only [kostenTaktart]; decide))
  | .assignVar ref _ _ value _ => by
      simpa only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.append_assoc] using
        (VorZielInnen.append_nichtVor (exprVorZielInnen 0 value)
          (by simp only [kostenTaktart]; decide))
  | .ret _ value _ => by
      simpa only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.append_assoc] using
        (VorZielInnen.append_nichtVor (exprVorZielInnen 0 value)
          (by simp only [kostenTaktart]; decide))
  | .retVoid _ => by
      simpa only [stmt, Fragment.mitScope_code, Fragment.einzel] using
        (VorZielInnen.einzel_nichtVor .rueckVoid (by simp only [kostenTaktart]; decide))
  | .letMutable _ _ _ _ value _ => by
      simpa only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.append_assoc] using
        (VorZielInnen.append_nichtVor (exprVorZielInnen 0 value)
          (by simp only [kostenTaktart]; decide))
  | .letMutableValue _ _ value => by
      simpa only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.append_assoc] using
        (VorZielInnen.append_nichtVor (exprVorZielInnen 0 value)
          (by simp only [kostenTaktart]; decide))
  | .tupleBind pattern _ _ value => by
      simpa only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.append_assoc] using
        (VorZielInnen.append_nichtVor (exprVorZielInnen 0 value)
          (by simp only [kostenTaktart]; decide))
  | .assignField ref _ _ _ index _ value _ => by
      simpa only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.append_assoc] using
        (VorZielInnen.append_nichtVor (exprVorZielInnen 0 value)
          (by simp only [kostenTaktart]; decide))
  | .directCall call => by
      simpa only [stmt, Fragment.mitScope_code, callCode, callInstruction,
        Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        (VorZielInnen.append_nichtVor (argsCodeVorZielInnen 0 call.args)
          (by simp only [kostenTaktart]; decide))
  | .bindDirect _ _ _ _ call => by
      simpa only [stmt, Fragment.mitScope_code, callCode, callInstruction,
        Fragment.anhaengen, Fragment.einzel, List.append_assoc] using
        (VorZielInnen.append_nichtVor (argsCodeVorZielInnen 0 call.args)
          (by simp only [kostenTaktart]; decide))
  | .letOption _ _ _ _ _ value => by
      simpa only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.append_assoc] using
        (VorZielInnen.append_nichtVor (optionCodeVorZielInnen 0 value)
          (by simp only [kostenTaktart]; decide))
  | .retOption _ value => by
      simpa only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.append_assoc] using
        (VorZielInnen.append_nichtVor (optionCodeVorZielInnen 0 value)
          (by simp only [kostenTaktart]; decide))
  | .letRegion _ _ region _ _ init => by
      simpa only [stmt, Fragment.mitScope_code, Fragment.einzel] using
        (VorZielInnen.einzel_nichtVor (.bindeRegion region.index init)
          (by simp only [kostenTaktart]; decide))
  | .emit channel value _ => by
      simpa only [stmt, Fragment.mitScope_code, Fragment.einzel] using
        (VorZielInnen.einzel_nichtVor (.emit channel value.index) (by simp only [kostenTaktart]; decide))
  | .release channel value _ projection _ => by
      simpa only [stmt, Fragment.mitScope_code, releaseFragment, Fragment.einzel] using
        (VorZielInnen.einzel_nichtVor
          (.release channel value.index value.binding.secret
            projection.eingang.1 projection.eingang.2) (by simp only [kostenTaktart]; decide))
  | .access form => by
      simpa only [stmt, Fragment.mitScope_code] using (accessCodeVorZielInnen form)
  | .narrowElse source _ _ lower upper _ failure => by
      simpa only [stmt, Fragment.mitScope_code] using
        (narrowCodeVorZielInnen source lower upper failure)
  | .ite condition yes no => by
      have hC := exprVorZielInnen 0 condition
      have hY := bracedBlockVorZielInnen yes
      have hN := bracedBlockVorZielInnen no
      let yesLen := (bracedBlock yes).code.length
      let noLen := (bracedBlock no).code.length
      have hSp : ∀ z ∈ vorZiele (bracedBlock yes).code.length (.springe (noLen + 1)),
          (bracedBlock yes).code.length + 1 ≤ z ∧
            z ≤ (bracedBlock yes).code.length + 1 + noLen := by
        intro z hz
        simp only [vorZiele, List.mem_cons, List.mem_nil_iff, or_false] at hz
        subst z
        omega
      have hYN0 := VorZielInnen.drei (bracedBlock yes).code (.springe (noLen + 1))
        (bracedBlock no).code hY hN hSp
      have hYN : VorZielInnen
          ((bracedBlock yes).code ++ [Befehl.springe (noLen + 1)] ++ (bracedBlock no).code) := by
        change VorZielInnen ((bracedBlock yes).code ++
          Befehl.springe (noLen + 1) :: (bracedBlock no).code)
        exact hYN0
      have hSw : ∀ z ∈ vorZiele (expr 0 condition).code.length
          (.springeWenn 0 false (yesLen + 2)),
          (expr 0 condition).code.length + 1 ≤ z ∧
            z ≤ (expr 0 condition).code.length + 1 +
              ((bracedBlock yes).code ++ [Befehl.springe (noLen + 1)] ++
                (bracedBlock no).code).length := by
        intro z hz
        simp only [vorZiele, List.mem_cons, List.mem_nil_iff, or_false] at hz
        rcases hz with rfl | rfl <;>
          simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
      have hAll := VorZielInnen.drei (expr 0 condition).code
        (.springeWenn 0 false (yesLen + 2))
        ((bracedBlock yes).code ++ [Befehl.springe (noLen + 1)] ++ (bracedBlock no).code) hC hYN hSw
      simpa only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.append_assoc, List.singleton_append, List.cons_append, List.nil_append,
        yesLen, noLen] using hAll
  | .variantMatch (name := name) (labels := labels) (payloads := payloads) value arms => by
      have hE := exprVorZielInnen 0 value
      have hBody := variantArmsVorZielInnen arms
      have hBr : ∀ z ∈ vorZiele (expr 0 value).code.length
          (.waehleVariante 0 name labels payloads (variantArms arms).branches),
          (expr 0 value).code.length + 1 ≤ z ∧
            z ≤ (expr 0 value).code.length + 1 + (variantArms arms).body.code.length := by
        intro z hz
        simp only [vorZiele, List.mem_map] at hz
        obtain ⟨⟨o, p⟩, hp, heq⟩ := hz
        have bo := variantArmsZielInnen arms o p hp
        subst z
        omega
      have hAll := VorZielInnen.drei (expr 0 value).code
        (.waehleVariante 0 name labels payloads (variantArms arms).branches) (variantArms arms).body.code
        hE hBody hBr
      simpa only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hAll
  | .whileBounded condition bound _ _ handler body => by
      have hBound := exprVorZielInnen 0 bound
      have hSetze := VorZielInnen.append hBound
        (setzePasszahlVorZielInnen 0 ((expr 0 condition).code.length + 1))
      have hTest := exprVorZielInnen 0 condition
      have hHead := VorZielInnen.append hSetze hTest
      have hWhile := VorZielInnen.append hHead
        (whileTestVorZielInnen 0 ((bracedBlock body).code.length + 2) handler)
      have hBody := bracedBlockVorZielInnen body
      have hSeq := VorZielInnen.append hWhile hBody
      have hBack := VorZielInnen.append hSeq
        (zurueckSprungVorZielInnen
          ((expr 0 condition).code.length + (bracedBlock body).code.length + 1))
      simpa only [stmt, whileInstruction, Fragment.mitScope_code, Fragment.anhaengen,
        Fragment.einzel, List.append_assoc, List.singleton_append, List.cons_append,
        List.nil_append] using hBack
  | @Stmt.forRange _ _ low lowHi highLo high name _ loExpr hiExpr _ overflow body => by
      have hLow := exprVorZielInnen 0 loExpr
      have hHigh := exprVorZielInnen 1 hiExpr
      have hEnd := VorZielInnen.append hLow hHigh
      have hStart := VorZielInnen.append hEnd
        (forAnfangVorZielInnen 0 1 (rangeBinding name low high).type
          ((bracedBlock body).code.length + 4) (BracedBlock.rangeUses name body).1
          ((BracedBlock.rangeUses name body).2 && overflow.isNone))
      have hTest := VorZielInnen.append hStart
        (forTestVorZielInnen ((bracedBlock body).code.length + 2) overflow)
      have hBody := bracedBlockVorZielInnen body
      have hSeq := VorZielInnen.append hTest hBody
      have hNext := VorZielInnen.append hSeq
        (forNaechsterVorZielInnen ((bracedBlock body).code.length + 1)
          (rangeBinding name low high).type)
      have hEnde := VorZielInnen.append hNext (blockEndeVorZielInnen 1)
      simpa only [stmt, forInstruction, Fragment.mitScope_code, Fragment.anhaengen,
        Fragment.einzel, List.append_assoc, List.singleton_append, List.cons_append,
        List.nil_append] using hEnde
  | .forever _ body => by
      have hBody := bracedBlockVorZielInnen body
      have hBack := VorZielInnen.append hBody
        (zurueckSprungVorZielInnen (bracedBlock body).code.length)
      simpa only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hBack

theorem blockVorZielInnen (tree : Block result before after) :
    VorZielInnen (block tree).code :=
  match tree with
  | .done => by
      simpa only [block, Fragment.leer] using VorZielInnen.leer
  | .step first rest => by
      simpa only [block, Fragment.anhaengen, List.append_assoc] using
        (VorZielInnen.append (stmtVorZielInnen first) (blockVorZielInnen rest))

theorem bracedBlockVorZielInnen (tree : BracedBlock result before) :
    VorZielInnen (bracedBlock tree).code :=
  match tree with
  | @BracedBlock.braces _ before after body => by
      have hBody := blockVorZielInnen body
      have hEnde := VorZielInnen.append hBody
        (blockEndeVorZielInnen (after.length - before.length))
      simpa only [bracedBlock, Fragment.anhaengen, Fragment.einzel,
        Fragment.mitScope_code, List.append_assoc] using hEnde

theorem variantArmsVorZielInnen (tree : VariantArms result scope allowed labels payloads) :
    VorZielInnen (variantArms tree).body.code :=
  match tree with
  | .done => by
      simpa only [variantArms, Fragment.leer] using VorZielInnen.leer
  | .nullary _ _ body rest => by
      have hA := bracedBlockVorZielInnen body
      have hR := variantArmsVorZielInnen rest
      have hB : ∀ z ∈ vorZiele (bracedBlock body).code.length
          (.springe ((variantArms rest).body.code.length + 1)),
          (bracedBlock body).code.length + 1 ≤ z ∧
            z ≤ (bracedBlock body).code.length + 1 + (variantArms rest).body.code.length := by
        intro z hz
        simp only [vorZiele, List.mem_cons, List.mem_nil_iff, or_false] at hz
        subst z
        omega
      have hAll := VorZielInnen.drei (bracedBlock body).code
        (.springe ((variantArms rest).body.code.length + 1)) (variantArms rest).body.code hA hR hB
      simpa only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
        Fragment.mitScope_code, List.append_assoc, List.singleton_append,
        List.cons_append, List.nil_append] using hAll
  | .payload _ _ _ body rest => by
      have hA := VorZielInnen.append (bracedBlockVorZielInnen body)
        (blockEndeVorZielInnen 1)
      have hR := variantArmsVorZielInnen rest
      have hB : ∀ z ∈ vorZiele ((bracedBlock body).code ++ [Befehl.blockEnde 1]).length
          (.springe ((variantArms rest).body.code.length + 1)),
          ((bracedBlock body).code ++ [Befehl.blockEnde 1]).length + 1 ≤ z ∧
            z ≤ ((bracedBlock body).code ++ [Befehl.blockEnde 1]).length + 1 +
              (variantArms rest).body.code.length := by
        intro z hz
        simp only [vorZiele, List.mem_cons, List.mem_nil_iff, or_false] at hz
        subst z
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      have hAll := VorZielInnen.drei ((bracedBlock body).code ++ [Befehl.blockEnde 1])
        (.springe ((variantArms rest).body.code.length + 1)) (variantArms rest).body.code hA hR hB
      simpa only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
        Fragment.mitScope_code, List.append_assoc, List.singleton_append,
        List.cons_append, List.nil_append] using hAll
  | .wildcard body _ _ => by
      simpa only [variantArms] using (bracedBlockVorZielInnen body)
termination_by structural tree
end

end Vorziel
