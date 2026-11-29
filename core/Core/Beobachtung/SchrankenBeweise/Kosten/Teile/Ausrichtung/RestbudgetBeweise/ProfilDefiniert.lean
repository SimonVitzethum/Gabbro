module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Einstiege
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Neustart.NeustartProfil
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestLader

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- An oracle transfer keeps every defined call site defined. -/
def OracleTraegt (o₁ o₂ : Identifier → Nat → Option Nat) : Prop :=
  ∀ name cost, (o₁ name cost).isSome = true → (o₂ name cost).isSome = true

theorem option_ist_some_zeuge {α} {x : Option α} (h : x.isSome = true) : ∃ v, x = some v := by
  cases x with
  | none => cases h
  | some v => exact ⟨v, rfl⟩

mutual

theorem schaetzeStmt_isSome_erhaelt {o₁ o₂ : Identifier → Nat → Option Nat}
    (h : OracleTraegt o₁ o₂) {result : Option (Ty .value)} {before after : Scope}
    (s : Stmt result before after) :
    (schaetzeStmt o₁ s).isSome = true → (schaetzeStmt o₂ s).isSome = true :=
  match s with
  | .whileBounded condition bound _ _ _ body => by
    intro success
    dsimp only [schaetzeStmt] at success ⊢
    cases hb : schaetzeBracedBlock o₁ body with
    | none => simp only [hb, Option.bind_eq_bind, Option.bind_none, Bool.false_eq_true] at success; cases success
    | some b =>
      obtain ⟨b', hb'⟩ := option_ist_some_zeuge
        (schaetzeBracedBlock_isSome_erhaelt h body (by rw [hb]; rfl))
      rw [hb']
      rfl
  | @Stmt.forRange _ _ _ _ _ _ _ _ lo hi _ _ body => by
    intro success
    dsimp only [schaetzeStmt] at success ⊢
    cases hb : schaetzeBracedBlock o₁ body with
    | none => simp only [hb, Option.bind_eq_bind, Option.bind_none, Bool.false_eq_true] at success; cases success
    | some b =>
      obtain ⟨b', hb'⟩ := option_ist_some_zeuge
        (schaetzeBracedBlock_isSome_erhaelt h body (by rw [hb]; rfl))
      rw [hb']
      rfl
  | .ite condition yes no => by
    intro success
    dsimp only [schaetzeStmt] at success ⊢
    cases hy : schaetzeBracedBlock o₁ yes with
    | none => simp only [hy, Option.bind_eq_bind, Option.bind_none, Bool.false_eq_true] at success; cases success
    | some y =>
      cases hn : schaetzeBracedBlock o₁ no with
      | none =>
        simp only [hy, hn, Option.bind_eq_bind, Option.bind_some, Option.bind_none,
          Bool.false_eq_true] at success
        cases success
      | some n =>
        obtain ⟨y', hy'⟩ := option_ist_some_zeuge
          (schaetzeBracedBlock_isSome_erhaelt h yes (by rw [hy]; rfl))
        obtain ⟨n', hn'⟩ := option_ist_some_zeuge
          (schaetzeBracedBlock_isSome_erhaelt h no (by rw [hn]; rfl))
        rw [hy', hn']
        rfl
  | .variantMatch value arms => by
    intro success
    dsimp only [schaetzeStmt] at success ⊢
    cases ha : schaetzeArme o₁ arms with
    | none => simp only [ha, Option.bind_eq_bind, Option.bind_none, Bool.false_eq_true] at success; cases success
    | some a =>
      obtain ⟨a', ha'⟩ := option_ist_some_zeuge
        (schaetzeArme_isSome_erhaelt h arms (by rw [ha]; rfl))
      rw [ha']
      rfl
  | .directCall call => by
    intro success
    dsimp only [schaetzeStmt] at success ⊢
    exact h call.name (fragmentKosten (callCode call none)) success
  | .bindDirect name ordinary written valid call => by
    intro success
    dsimp only [schaetzeStmt] at success ⊢
    exact h call.name (fragmentKosten (callCode call (some written.type))) success
  | .forever label body => by
    intro success
    dsimp only [schaetzeStmt] at success
    cases success
  | .letValue .. | .assignVar .. | .ret .. | .retVoid .. | .letMutable .. |
    .tupleBind .. | .assignField .. | .letMutableValue .. | .letOption .. |
    .retOption .. | .letRegion .. | .access .. | .emit .. | .release .. => by
    intro success
    dsimp only [schaetzeStmt] at success ⊢
    exact success
termination_by structural s

theorem schaetzeBlock_isSome_erhaelt {o₁ o₂ : Identifier → Nat → Option Nat}
    (h : OracleTraegt o₁ o₂) {result : Option (Ty .value)} {before after : Scope}
    (b : Block result before after) :
    (schaetzeBlock o₁ b).isSome = true → (schaetzeBlock o₂ b).isSome = true :=
  match b with
  | .done => by intro success; exact success
  | .step first rest => by
    intro success
    dsimp only [schaetzeBlock] at success ⊢
    cases hf : schaetzeStmt o₁ first with
    | none => simp only [hf, Option.bind_eq_bind, Option.bind_none, Bool.false_eq_true] at success; cases success
    | some f =>
      cases hr : schaetzeBlock o₁ rest with
      | none =>
        simp only [hf, hr, Option.bind_eq_bind, Option.bind_some, Option.bind_none,
          Bool.false_eq_true] at success
        cases success
      | some r =>
        obtain ⟨f', hf'⟩ := option_ist_some_zeuge
          (schaetzeStmt_isSome_erhaelt h first (by rw [hf]; rfl))
        obtain ⟨r', hr'⟩ := option_ist_some_zeuge
          (schaetzeBlock_isSome_erhaelt h rest (by rw [hr]; rfl))
        rw [hf', hr']
        rfl
termination_by structural b

theorem schaetzeBracedBlock_isSome_erhaelt {o₁ o₂ : Identifier → Nat → Option Nat}
    (h : OracleTraegt o₁ o₂) {result : Option (Ty .value)} {before : Scope}
    (b : BracedBlock result before) :
    (schaetzeBracedBlock o₁ b).isSome = true → (schaetzeBracedBlock o₂ b).isSome = true :=
  match b with
  | @BracedBlock.braces _ _ after body => by
    intro success
    dsimp only [schaetzeBracedBlock] at success ⊢
    cases hb : schaetzeBlock o₁ body with
    | none => simp only [hb, Option.bind_eq_bind, Option.bind_none, Bool.false_eq_true] at success; cases success
    | some s =>
      obtain ⟨s', hs'⟩ := option_ist_some_zeuge
        (schaetzeBlock_isSome_erhaelt h body (by rw [hb]; rfl))
      rw [hs']
      rfl
termination_by structural b

theorem schaetzeArme_isSome_erhaelt {o₁ o₂ : Identifier → Nat → Option Nat}
    (h : OracleTraegt o₁ o₂) {result : Option (Ty .value)} {scope : Scope} {allow : Bool}
    {labels : List Identifier} {payloads : List (Option (Ty .value))}
    (arms : VariantArms result scope allow labels payloads) :
    (schaetzeArme o₁ arms).isSome = true → (schaetzeArme o₂ arms).isSome = true :=
  match arms with
  | .done => by intro success; exact success
  | .nullary label caseName body rest => by
    intro success
    dsimp only [schaetzeArme] at success ⊢
    cases hb : schaetzeBracedBlock o₁ body with
    | none => simp only [hb, Option.bind_eq_bind, Option.bind_none, Bool.false_eq_true] at success; cases success
    | some b =>
      obtain ⟨b', hb'⟩ := option_ist_some_zeuge
        (schaetzeBracedBlock_isSome_erhaelt h body (by rw [hb]; rfl))
      cases hr : schaetzeArme o₁ rest with
      | none =>
        simp only [hb, hr, Option.bind_eq_bind, Option.bind_some, Option.bind_none,
          Bool.false_eq_true] at success
        cases success
      | some r =>
        obtain ⟨r', hr'⟩ := option_ist_some_zeuge
          (schaetzeArme_isSome_erhaelt h rest (by rw [hr]; rfl))
        rw [hb', hr']
        rfl
  | .payload (type := type) label binder ordinary body rest => by
    intro success
    dsimp only [schaetzeArme] at success ⊢
    cases hb : schaetzeBracedBlock o₁ body with
    | none => simp only [hb, Option.bind_eq_bind, Option.bind_none, Bool.false_eq_true] at success; cases success
    | some b =>
      obtain ⟨b', hb'⟩ := option_ist_some_zeuge
        (schaetzeBracedBlock_isSome_erhaelt h body (by rw [hb]; rfl))
      cases hr : schaetzeArme o₁ rest with
      | none =>
        simp only [hb, hr, Option.bind_eq_bind, Option.bind_some, Option.bind_none,
          Bool.false_eq_true] at success
        cases success
      | some r =>
        obtain ⟨r', hr'⟩ := option_ist_some_zeuge
          (schaetzeArme_isSome_erhaelt h rest (by rw [hr]; rfl))
        rw [hb', hr']
        rfl
  | .wildcard body nonempty shape => by
    intro success
    dsimp only [schaetzeArme] at success ⊢
    exact schaetzeBracedBlock_isSome_erhaelt h body success
termination_by structural arms

end

theorem tabelle_lookup_isSome_gleich {t₁ t₂ : KostenTabelle}
    (names : t₁.map Prod.fst = t₂.map Prod.fst) (name : Identifier) :
    (t₁.lookup name).isSome = (t₂.lookup name).isSome := by
  unfold KostenTabelle.lookup
  have mapIsSome (t : KostenTabelle) :
      (t.find? (fun p : Identifier × Nat => p.1.val == name.val)).isSome =
        ((t.map Prod.fst).find? (fun n : Identifier => n.val == name.val)).isSome := by
    rw [List.find?_map]
    simp only [Function.comp_apply]
    cases h : t.find? (fun p : Identifier × Nat => p.1.val == name.val) with
    | none => simp only [h, Option.map_none, Option.isSome_none]
    | some p => simp only [h, Option.map_some, Option.isSome_some]
  have sndIsSome (t : KostenTabelle) :
      ((t.find? (fun p : Identifier × Nat => p.1.val == name.val)).map Prod.snd).isSome =
        (t.find? (fun p : Identifier × Nat => p.1.val == name.val)).isSome := by
    cases h : t.find? (fun p : Identifier × Nat => p.1.val == name.val) with
    | none => simp only [h, Option.map_none, Option.isSome_none]
    | some p => simp only [h, Option.map_some, Option.isSome_some]
  rw [sndIsSome t₁, sndIsSome t₂, mapIsSome t₁, mapIsSome t₂, names]

theorem tabellenOracle_traegt {t₁ t₂ : KostenTabelle}
    (names : t₁.map Prod.fst = t₂.map Prod.fst) :
    OracleTraegt (fun callee site => (t₁.lookup callee).map (site + ·))
      (fun callee site => (t₂.lookup callee).map (site + ·)) := by
  intro name cost success
  have h₁ : (t₁.lookup name).isSome = true := by
    cases h : t₁.lookup name with
    | none => simp only [h, Option.map_none, Option.isSome_none, Bool.false_eq_true] at success
    | some v => simp only [h, Option.map_some, Option.isSome_some]
  have h₂ : (t₂.lookup name).isSome = true := by
    rw [← tabelle_lookup_isSome_gleich names name]
    exact h₁
  cases h : t₂.lookup name with
  | none => simp only [h, Option.isSome_none, Bool.false_eq_true] at h₂
  | some v => simp only [h, Option.map_some, Option.isSome_some]

end Gabbro.Core.Beobachtung
