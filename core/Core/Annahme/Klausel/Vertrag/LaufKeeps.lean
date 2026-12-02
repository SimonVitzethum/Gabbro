module

public import Core.Annahme.Klausel.Vertrag.Pruefung
public import Core.Ast.Program.Progress

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Vertrag

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme.Klausel
open Vc

/-- The written names and kept names of the named function. -/
def suchtKeeps : UnitBody before after → Identifier → Option (List (List Char) × List Identifier)
  | .done, _ => none
  | .step (.function name _ _ _ _ _ body _ _ _ vertrag) rest, target =>
      if name.val == target.val then
        some (schreibtNamenRumpf body, vertrag.haelt.map (fun n => n.val))
      else suchtKeeps rest target
  | .step (.asyncFunction args) rest, target =>
      if args.1.name.val == target.val then
        some (schreibtNamenRumpf args.1.body, args.1.vertrag.haelt.map (fun n => n.val))
      else suchtKeeps rest target
  | .step (.constant ..) rest, target | .step (.record ..) rest, target
  | .step (.tagged ..) rest, target | .step (.table ..) rest, target
  | .step (.effectGroup ..) rest, target | .step (.environment ..) rest, target =>
      suchtKeeps rest target

/-- Boolean frame check at the value level. -/
def haeltGeprueftVal (geschrieben : List (List Char)) (k : List Char) : Bool :=
  !geschrieben.contains k

/-- The value-level check is the name-level check. -/
theorem haeltGeprueft_val (geschrieben : List (List Char)) (n : Identifier) :
    haeltGeprueft geschrieben n = haeltGeprueftVal geschrieben n.val := by
  rfl

/-- A found keeps entry passes the frame check of an accepted unit. -/
theorem suchtKeeps_mem {before after : Scope} (u : UnitBody before after)
    (target : Identifier) (geschr : List (List Char)) (geh : List Identifier)
    (hsucht : suchtKeeps u target = some (geschr, geh))
    (hkeeps : keepsGehen u = true) (k : Identifier) (hmem : k ∈ geh) :
    haeltGeprueftVal geschr k.val = true := by
  revert hsucht hkeeps hmem
  induction u with
  | done =>
      intro hsucht _ _
      simp only [suchtKeeps] at hsucht
      cases hsucht
  | step d rest' ih =>
      intro hsucht hkeeps hmem
      cases d with
      | function name _ _ _ _ _ body _ _ _ vertrag =>
          by_cases hmatch : (name.val == target.val) = true
          · simp only [suchtKeeps] at hsucht
            rw [if_pos hmatch] at hsucht
            have hgeschr : schreibtNamenRumpf body = geschr :=
              congrArg Prod.fst (Option.some_inj.mp hsucht)
            have hgeh : vertrag.haelt.map (fun n => n.val) = geh :=
              congrArg Prod.snd (Option.some_inj.mp hsucht)
            simp only [keepsGehen, Bool.and_eq_true] at hkeeps
            obtain ⟨hhead, _⟩ := hkeeps
            rw [hgeschr] at hhead
            rw [← hgeh] at hmem
            obtain ⟨n, hmemN, heq⟩ := List.mem_map.mp hmem
            have h1 := (List.all_eq_true.mp hhead) n hmemN
            have h2 : haeltGeprueftVal geschr (n.val).val = true := by
              rw [← haeltGeprueft_val geschr (n.val)]
              exact h1
            rw [← heq]
            exact h2
          · simp only [suchtKeeps] at hsucht
            rw [if_neg hmatch] at hsucht
            simp only [keepsGehen, Bool.and_eq_true] at hkeeps
            exact ih hsucht hkeeps.2 hmem
      | asyncFunction args =>
          by_cases hmatch : (args.1.name.val == target.val) = true
          · simp only [suchtKeeps] at hsucht
            rw [if_pos hmatch] at hsucht
            have hgeschr : schreibtNamenRumpf args.1.body = geschr :=
              congrArg Prod.fst (Option.some_inj.mp hsucht)
            have hgeh : args.1.vertrag.haelt.map (fun n => n.val) = geh :=
              congrArg Prod.snd (Option.some_inj.mp hsucht)
            simp only [keepsGehen, Bool.and_eq_true] at hkeeps
            obtain ⟨hhead, _⟩ := hkeeps
            rw [hgeschr] at hhead
            rw [← hgeh] at hmem
            obtain ⟨n, hmemN, heq⟩ := List.mem_map.mp hmem
            have h1 := (List.all_eq_true.mp hhead) n hmemN
            have h2 : haeltGeprueftVal geschr (n.val).val = true := by
              rw [← haeltGeprueft_val geschr (n.val)]
              exact h1
            rw [← heq]
            exact h2
          · simp only [suchtKeeps] at hsucht
            rw [if_neg hmatch] at hsucht
            simp only [keepsGehen, Bool.and_eq_true] at hkeeps
            exact ih hsucht hkeeps.2 hmem
      | constant | record | tagged | table | effectGroup | environment =>
          simp only [suchtKeeps] at hsucht
          simp only [keepsGehen] at hkeeps
          exact ih hsucht hkeeps hmem

/-- An accepted unit passes every frame check. -/
theorem vertragKeeps (u : Ast.Unit) (h : pruefeVertrag u = true) :
    keepsGehen u.2 = true := by
  unfold pruefeVertrag at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨_, hmatch⟩ := h
  cases hn : brauchtVCs u with
  | none =>
      try rw [hn] at h
      try dsimp only [] at h
      have hs : sammleVCs u = none := by
        unfold sammleVCs
        rw [hn]
      rw [hs] at hmatch
      have hfalse : (false : Bool) = true := hmatch
      exact (Bool.false_ne_true hfalse).elim
  | some ns =>
      cases hg : gibtVCs u with
      | none =>
          try rw [hg] at h
          try dsimp only [] at h
          have hs : sammleVCs u = none := by
            unfold sammleVCs
            rw [hn, hg]
          rw [hs] at hmatch
          have hfalse : (false : Bool) = true := hmatch
          exact (Bool.false_ne_true hfalse).elim
      | some gs =>
          try rw [hg] at h
          try dsimp only [] at h
          have hs : sammleVCs u = some (ns ++ gs) := by
            unfold sammleVCs
            rw [hn, hg]
          rw [hs] at hmatch
          have htrue : ((ns ++ gs).all (fun vc => entscheidetGueltig vc.formula) &&
              keepsGehen u.2 && pruefeDrops u) = true := hmatch
          have h1 := Bool.and_eq_true_iff.mp htrue
          have h2 := Bool.and_eq_true_iff.mp h1.1
          exact h2.2

end Gabbro.Core.Annahme.Klausel.Vertrag
