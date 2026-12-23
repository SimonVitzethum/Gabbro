module

public import Core.Trusted.Proofs.AB.Sim.Values
public import Core.Trusted.Proofs.AB.Sim.FreshFree

/-
  A step of a context of A that records a step, other than a stop, is a step of B that emits the reading of
  that step, with agreeing controls after it.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- Removing repeated elements commutes with an injective map. -/
theorem distinct_map_inj {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (hf : ∀ a b, f a = f b → a = b) :
    ∀ l : List α, distinct (l.map f) = (distinct l).map f := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hm : (f a ∈ l.map f) ↔ a ∈ l := by
      constructor
      · intro h
        obtain ⟨b, hb, hab⟩ := List.mem_map.mp h
        rw [← hf b a hab]
        exact hb
      · intro h
        exact List.mem_map.mpr ⟨a, h, rfl⟩
    show (if f a ∈ l.map f then _ else _) = List.map f (if a ∈ l then _ else _)
    by_cases ha : a ∈ l
    · rw [if_pos (hm.mpr ha), if_pos ha, ih]
    · rw [if_neg (fun h => ha (hm.mp h)), if_neg ha, ih]
      rfl

/-- Removing repeated handles commutes with reading caps as handles. -/
theorem distinct_map_toHandle (l : List Cap) : distinct (l.map toHandle) = (distinct l).map toHandle :=
  distinct_map_inj toHandle (fun a b h => by
    cases a
    cases b
    simp only [toHandle, Handle.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h1 h2 h3
    rfl) l


/-- A fresh creation that does not keep its contents (`State.keeps` false in A) is not a keeping
    creation over B either: the previous cell at its base, if the durable region is recreated exactly,
    does not flow into it. -/
theorem not_keeps_premise {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat}
    (E : EmitCtx s c evs pre domB dR ua τ) {base size label kind : Nat} {exec : Bool}
    (hkeep : s.keeps c base size label (kindOf kind) exec = false)
    (hτfresh : ∃ c₁ o₁ l₁ k₁ p₁ du ly shp cv, evs[τ]? =
      some (.allocFresh c₁ base size (((s.cells base).elim 0 (fun cell => cell.gen + 1))) o₁ l₁ k₁ p₁ du ly shp cv)) :
    ∀ b n, (Execution.ofList evs domB dR (ua0 := ua)).durRegion = some (b, n) → base = b → size = n →
      ∀ a' o' l' k' p', a' ≠ τ →
        (Execution.ofList evs domB dR (ua0 := ua)).Created a' base size
          (((s.cells base).elim 0 (fun cell => cell.gen + 1)) - 1) o' l' k' p' →
        ¬ (Flows l' label ∧ o' = s.dom c ∧ k' = (cellKindOf kind).withExec exec) := by
  intro b n hdur hb hn a' o' l' k' p' hne hcr ⟨hfl, how, hkind⟩
  have hdurS : s.durRegion = some (b, n) := by rw [E.durEq]; exact hdur
  cases hc : s.cells base with
  | none =>
    have hlk : lastKeyAt pre base τ = none := by
      have h := E.vis.labels base
      rw [hc, E.hlen] at h
      exact h.symm
    have hgen : (((s.cells base).elim 0 (fun cell => cell.gen + 1)) - 1) = 0 := by rw [hc]; rfl
    rcases Nat.lt_or_ge a' τ with hlt | hge
    · have hfind : ((List.range τ).reverse.find? (fun a => allocAt base pre[a]?)) = none := by
        by_contra hne
        obtain ⟨a0, hf⟩ := Option.ne_none_iff_exists.mp hne
        have hmem := List.mem_of_find?_eq_some hf.symm
        have ha0τ : a0 < τ := by
          rwa [List.mem_reverse, List.mem_range] at hmem
        have hpa : allocAt base pre[a0]? = true := List.find?_some (p := fun a => allocAt base pre[a]?) hf.symm
        unfold lastKeyAt at hlk
        rw [hf.symm] at hlk
        simp only [Option.bind_some] at hlk
        cases hev : pre[a0]? with
        | none => simp only [allocAt, hev, ↓reduceCtorEq] at hpa
        | some e =>
          cases e <;> simp only [allocAt, allocKey, hev, ↓reduceCtorEq] at hpa hlk
      rw [List.find?_eq_none] at hfind
      have hcontra := hfind a' (by simp only [List.mem_reverse, List.mem_range]; exact hlt)
      rcases hcr with ⟨c₂, du₂, ly₂, shp₂, hev⟩ | ⟨c₂, du₂, ly₂, shp₂, cv₂, hev⟩ <;>
        rw [hgen] at hev
      · have hev' : evs[a']? = some (.alloc c₂ base size 0 o' l' k' p' du₂ ly₂ shp₂) := hev
        exact hcontra (by rw [E.hpre a' hlt, hev']; simp only [allocAt, decide_eq_true_eq])
      · have hev' : evs[a']? = some (.allocFresh c₂ base size 0 o' l' k' p' du₂ ly₂ shp₂ cv₂) := hev
        exact hcontra (by rw [E.hpre a' hlt, hev']; simp only [allocAt, decide_eq_true_eq])
    · obtain ⟨c₁, o₁, l₁, k₁, p₁, du₁, ly₁, shp₁, cv₁, hτev⟩ := hτfresh
      have hgen0 : (((s.cells base).elim 0 (fun cell => cell.gen + 1)) - 1) = 0 := by rw [hc]; rfl
      have hevτ : (Execution.ofList evs domB dR (ua0 := ua)).event τ =
          some (.allocFresh c₁ base size 0 o₁ l₁ k₁ p₁ du₁ ly₁ shp₁ cv₁) := by
        rw [hc] at hτev
        exact hτev
      rcases hcr with ⟨c₂, du₂, ly₂, shp₂, hev⟩ | ⟨c₂, du₂, ly₂, shp₂, cv₂, hev⟩
      · rw [hgen0] at hev
        exact E.fresh a' τ c₂ c₁ base size size 0 o' o₁ l' l₁ k' k₁ p' p₁ du₂ du₁ ly₂ ly₁ shp₂ shp₁ (fun _ => 0) cv₁
          hne (Or.inl hev) (Or.inr hevτ)
      · rw [hgen0] at hev
        exact E.fresh a' τ c₂ c₁ base size size 0 o' o₁ l' l₁ k' k₁ p' p₁ du₂ du₁ ly₂ ly₁ shp₂ shp₁ cv₂ cv₁
          hne (Or.inr hev) (Or.inr hevτ)
  | some cell =>
    have hlk : lastKeyAt pre base τ = some (cell.label, cell.owner, toCellKind cell.kind cell.exec) := by
      have h := E.vis.labels base
      rw [hc, E.hlen] at h
      simpa only [cellKey, Option.map_some] using h.symm
    have hcells : (Execution.ofList evs domB dR (ua0 := ua)).cellsAt τ base = some (cell.size, cell.gen, cell.state) := by
      rw [E.cells base, hc]
      rfl
    obtain ⟨a0, c₁, o₁, l₁, k₁, p₁, du₁, ly₁, shp₁, ha0, hlk0, hev0⟩ :=
      cellsAt_some_creation τ base cell.size cell.gen cell.state hcells
    have hlkEq : lastKeyAt evs base τ = lastKeyAt pre base τ := by
      show (lastWhere τ (fun a => allocAt base evs[a]?)).bind (fun a => allocKey evs[a]?) =
        (lastWhere τ (fun a => allocAt base pre[a]?)).bind (fun a => allocKey pre[a]?)
      rw [lastWhere_congr (fun a ha => by rw [← E.hpre a ha])]
      cases hw : lastWhere τ (fun a => allocAt base pre[a]?) with
      | none => rfl
      | some a1 =>
        have ha1 : a1 < τ := (lastWhere_some hw).1
        show allocKey evs[a1]? = allocKey pre[a1]?
        rw [← E.hpre a1 ha1]
    have htriple : (l₁, o₁, k₁) = (cell.label, cell.owner, toCellKind cell.kind cell.exec) := by
      have h1 : lastKeyAt evs base τ = some (l₁, o₁, k₁) := hlk0
      rw [hlkEq] at h1
      rw [hlk] at h1
      exact (Option.some.inj h1).symm
    have haa : a' = a0 := by
      by_contra hne2
      have hgen : (((s.cells base).elim 0 (fun cell => cell.gen + 1)) - 1) = cell.gen := by
        rw [hc]; simp only [Option.elim_some, Nat.add_sub_cancel]
      rcases hcr with ⟨c₂, du₂, ly₂, shp₂, hev⟩ | ⟨c₂, du₂, ly₂, shp₂, cv₂, hev⟩
      · rw [hgen] at hev
        rcases hev0 with hev0 | ⟨cv0, hev0⟩
        · exact E.fresh a' a0 c₂ c₁ base size cell.size cell.gen o' o₁ l' l₁ k' k₁ p' p₁ du₂ du₁ ly₂ ly₁ shp₂ shp₁
            (fun _ => 0) (fun _ => 0) hne2 (Or.inl hev) (Or.inl hev0)
        · exact E.fresh a' a0 c₂ c₁ base size cell.size cell.gen o' o₁ l' l₁ k' k₁ p' p₁ du₂ du₁ ly₂ ly₁ shp₂ shp₁
            (fun _ => 0) cv0 hne2 (Or.inl hev) (Or.inr hev0)
      · rw [hgen] at hev
        rcases hev0 with hev0 | ⟨cv0, hev0⟩
        · exact E.fresh a' a0 c₂ c₁ base size cell.size cell.gen o' o₁ l' l₁ k' k₁ p' p₁ du₂ du₁ ly₂ ly₁ shp₂ shp₁
            cv₂ (fun _ => 0) hne2 (Or.inr hev) (Or.inl hev0)
        · exact E.fresh a' a0 c₂ c₁ base size cell.size cell.gen o' o₁ l' l₁ k' k₁ p' p₁ du₂ du₁ ly₂ ly₁ shp₂ shp₁
            cv₂ cv0 hne2 (Or.inr hev) (Or.inr hev0)
    subst haa
    have hcell : cell.label = l' ∧ cell.owner = o' ∧ toCellKind cell.kind cell.exec = k' := by
      have hcomp : l₁ = l' ∧ o₁ = o' ∧ k₁ = k' := by
        have hkey : allocKey evs[a']? = some (l', o', k') := by
          show allocKey ((Execution.ofList evs domB dR (ua0 := ua)).event a') = _
          rcases hcr with ⟨c₂, du₂, ly₂, shp₂, hev⟩ | ⟨c₂, du₂, ly₂, shp₂, cv₂, hev⟩ <;>
            simp only [allocKey, hev]
        have hkey0 : allocKey evs[a']? = some (l₁, o₁, k₁) := by
          rcases hev0 with hev0 | ⟨cv0, hev0⟩ <;> simp only [allocKey, hev0]
        rw [hkey] at hkey0
        simp only [Option.some.injEq, Prod.mk.injEq] at hkey0
        obtain ⟨h1, h2, h3⟩ := hkey0
        exact ⟨h1.symm, h2.symm, h3.symm⟩
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. |>.mp htriple
      exact ⟨hcomp.1, hcomp.2.1, hcomp.2.2⟩

    have hkeeps : s.keeps c base size label (kindOf kind) exec = true := by
      unfold State.keeps
      rw [hdurS, hc]
      simp only [hb, hn]
      unfold Cell.keepsFor
      rw [hcell.1, hcell.2.1]
      simp only [decide_eq_true hfl, decide_eq_true how, Bool.true_and]
      have hkindParts : cell.kind = kindOf kind ∧ (kindOf kind = .data → cell.exec = exec) := by
        have hk2 : toCellKind cell.kind cell.exec = (cellKindOf kind).withExec exec := hcell.2.2.trans hkind
        obtain ⟨szc, ownc, genc, labc, kindc, purpc, stc, layc, execc⟩ := cell
        rcases (show kind = 0 ∨ kind = 1 ∨ 2 ≤ kind by omega) with rfl | rfl | hk2bound
        · cases kindc <;> cases execc <;> cases exec <;>
            simp only [cellKindOf, toCellKind, CellKind.withExec, kindOf, ↓reduceCtorEq] at hk2 ⊢ <;> first | exact ⟨True.intro, fun _ => True.intro⟩ | exact ⟨True.intro, fun h => h⟩ | contradiction
        · cases kindc <;> cases execc <;> cases exec <;>
            simp only [cellKindOf, toCellKind, CellKind.withExec, kindOf, ↓reduceCtorEq] at hk2 ⊢ <;> first | exact ⟨True.intro, fun _ => True.intro⟩ | exact ⟨True.intro, fun h => h⟩ | contradiction
        · obtain ⟨k', rfl⟩ : ∃ k', kind = k' + 2 := ⟨kind - 2, by omega⟩
          cases kindc <;> cases execc <;> cases exec <;>
            simp only [cellKindOf, toCellKind, CellKind.withExec, kindOf, ↓reduceCtorEq] at hk2 ⊢ <;> first | exact ⟨True.intro, fun _ => True.intro⟩ | exact ⟨True.intro, fun h => h⟩ | contradiction
      rw [decide_eq_true hkindParts.1, decide_eq_true hkindParts.2]
      rfl
    rw [hkeeps] at hkeep
    cases hkeep

end Gabbro.Core.AB
