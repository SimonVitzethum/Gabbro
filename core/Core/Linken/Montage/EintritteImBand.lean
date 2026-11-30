module

public import Core.Linken.Montage.Band

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- Link-plan well-formedness: every entry a module declares for a context lies inside that
    module's own code. The linker refuses a plan with a declaration outside its module; this is a
    strengthening of acceptance, never a weakening. -/
def EintritteImModulAussage (plan : Bauplan) : Prop :=
  ∀ m ∈ plan.module, ∀ c p, m.fragment.eintritte c = some p → p < m.fragment.code.length

/-- The entries of a layout in plan order: the first module that declares a context wins, and
    later declarations are shifted by the widths of the modules before them. -/
def eintritteFold (ms : List Modul) (c : Kontext) : Option Nat :=
  match ms with
  | [] => none
  | m :: rest => (m.fragment.eintritte c).or ((eintritteFold rest c).map (fun p => p + m.fragment.code.length))

/-- Binding does not change where a module declares its context entries. -/
theorem bindefragment_eintritte (m : Modul) (weiter : Bool) :
    (m.bindefragment weiter).eintritte = m.fragment.eintritte := by
  obtain ⟨name, inhalt, exporte, importe⟩ := m
  cases inhalt with
  | roh p => rfl
  | quelle category tree => rfl
  | mitInvarianten u => rfl
  | bibliothek tree =>
      funext c
      cases weiter <;>
        simp only [Modul.bindefragment, Modul.fragment, Fragment.anhaengen, Fragment.einzel] <;>
        cases (unitBody tree.2).eintritte c <;> rfl

/-- The concatenated layout installs exactly the folded entries: the accumulated prefix keeps
    its own declarations and shifts all later ones by its width. -/
theorem foldl_eintritte (ms : List Modul) (acc : Fragment) (c : Kontext) :
    ((bindefragmente ms).foldl Fragment.anhaengen acc).eintritte c =
      (acc.eintritte c).or ((eintritteFold ms c).map (fun p => p + acc.code.length)) := by
  induction ms generalizing acc with
  | nil =>
      cases h : acc.eintritte c <;>
        simp only [bindefragmente, List.foldl_nil, eintritteFold, h, Option.or, Option.map]
  | cons m rest ih =>
      let bound := m.bindefragment (hatFortsetzung rest)
      have hlenbound : (acc.anhaengen bound).code.length =
          acc.code.length + m.fragment.code.length := by
        simp only [bound, fragment_anhaengen_code, List.length_append, bindefragment_laenge]
      change ((bindefragmente rest).foldl Fragment.anhaengen (acc.anhaengen bound)).eintritte c = _
      rw [ih]
      simp only [eintritteFold]
      rw [anhaengen_eintritte, bindefragment_eintritte]
      cases hacc : acc.eintritte c with
      | some q =>
          simp only [Option.or, Option.map]
      | none =>
          cases hm : m.fragment.eintritte c with
          | some q =>
              simp only [Option.or, Option.map]
          | none =>
              cases hr : eintritteFold rest c with
              | none => simp only [Option.or, Option.map]
              | some q =>
                  simp only [Option.or, Option.map]
                  rw [hlenbound]
                  congr 1
                  omega

/-- Moving a band layout forward adds the start to every offset. -/
theorem modulBaender_von_vorne (ms : List Modul) (base delta : Nat) :
    ∀ o m, (o, m) ∈ modulBaender ms base →
      (delta + o, m) ∈ modulBaender ms (base + delta) := by
  induction ms generalizing base with
  | nil => intro o m h; cases h
  | cons m' rest ih =>
      intro o m h
      simp only [modulBaender, List.mem_cons] at h ⊢
      rcases h with heq | htail
      · cases heq
        exact Or.inl (by congr 1 <;> omega)
      · right
        have hres := ih (base + m'.fragment.code.length) o m htail
        convert hres using 2 <;> omega

/-- Moving a band layout back to start zero subtracts the original start from every offset. -/
theorem modulBaender_verschiebe (ms : List Modul) (start : Nat) :
    ∀ o m, (o, m) ∈ modulBaender ms start → (o - start, m) ∈ modulBaender ms 0 := by
  induction ms generalizing start with
  | nil => intro o m h; cases h
  | cons m' rest ih =>
      intro o m h
      simp only [modulBaender, List.mem_cons] at h ⊢
      rcases h with heq | htail
      · cases heq
        exact Or.inl (by congr 1; omega)
      · right
        have hge := modulBaender_ge rest (start + m'.fragment.code.length) o m htail
        have hih := ih (start + m'.fragment.code.length) o m htail
        have heqsub : o - (start + m'.fragment.code.length) =
            o - start - m'.fragment.code.length := by omega
        have hih' : (o - start - m'.fragment.code.length, m) ∈ modulBaender rest 0 := by
          simpa only [heqsub] using hih
        have hlen : o - start = m'.fragment.code.length + (o - start - m'.fragment.code.length) := by omega
        rw [hlen]
        exact modulBaender_von_vorne rest 0 m'.fragment.code.length
          (o - start - m'.fragment.code.length) m hih'

/-- Entry localization in the folded layout: a declared entry of the whole that lies in a module's
    band comes from that module's own declaration, relocated by the band's offset. -/
theorem eintritteFold_im_band (ms : List Modul) (c : Kontext) (p off : Nat) (m : Modul)
    (hband : (off, m) ∈ modulBaender ms 0)
    (hlo : off ≤ p) (hhi : p < off + m.fragment.code.length)
    (hwell : ∀ m' ∈ ms, ∀ c' p', m'.fragment.eintritte c' = some p' → p' < m'.fragment.code.length)
    (hentry : eintritteFold ms c = some p) :
    m.fragment.eintritte c = some (p - off) := by
  induction ms generalizing c p off with
  | nil => simp only [modulBaender, List.not_mem_nil] at hband
  | cons m0 rest ih =>
      simp only [eintritteFold] at hentry
      simp only [modulBaender, List.mem_cons, Nat.zero_add] at hband
      cases hm0 : m0.fragment.eintritte c with
      | some q =>
          have hq := hwell m0 (by exact (List.mem_cons_self : m0 ∈ m0 :: rest)) c q hm0
          simp only [hm0, Option.or] at hentry
          cases hentry
          rcases hband with heq | htail
          · cases heq
            simpa using hm0
          · have hge := modulBaender_ge rest m0.fragment.code.length off m htail
            omega
      | none =>
          simp only [hm0, Option.or] at hentry
          cases hr : eintritteFold rest c with
          | none => simp only [hr, Option.map] at hentry; cases hentry
          | some q =>
              simp only [hr, Option.map] at hentry
              have hqp : q + m0.fragment.code.length = p := by simpa using hentry
              rcases hband with heq | htail
              · cases heq
                omega
              · have hge := modulBaender_ge rest m0.fragment.code.length off m htail
                have hband' : (off - m0.fragment.code.length, m) ∈ modulBaender rest 0 :=
                  modulBaender_verschiebe rest m0.fragment.code.length off m htail
                have hp' : q = p - m0.fragment.code.length := by omega
                have hres := ih c (p - m0.fragment.code.length) (off - m0.fragment.code.length)
                  hband' (by omega) (by omega)
                  (fun m' hm' c' p'' hp'' => hwell m' (List.mem_cons_of_mem m0 hm') c' p'' hp'')
                  (by simpa only [hp'] using hr)
                rw [hres]
                congr 1
                omega

/-- A declared entry of the linked whole that lies in a module's band is that module's own entry,
    relocated by the band's offset. The premise rules out a declaration in an earlier module
    landing past that module's own code. -/
theorem eintritte_im_band (plan : Bauplan) (c : Kontext) (p off : Nat) (m : Modul)
    (hwell : EintritteImModulAussage plan)
    (hband : (off, m) ∈ modulBaender plan.module 0)
    (hlo : off ≤ p) (hhi : p < off + m.fragment.code.length)
    (hentry : (verknuepfteFragmente plan).eintritte c = some p) :
    m.fragment.eintritte c = some (p - off) := by
  unfold verknuepfteFragmente at hentry
  rw [foldl_eintritte] at hentry
  simp only [Fragment.leer, Option.or] at hentry
  cases h : eintritteFold plan.module c with
  | none => simp only [h, List.length_nil, Option.map] at hentry; cases hentry
  | some q =>
      simp only [h, List.length_nil, Nat.add_zero, Option.map] at hentry
      cases hentry
      exact eintritteFold_im_band plan.module c p off m hband hlo hhi hwell h

/-- The well-formedness condition holds for the two-module example plan: neither module declares
    a context entry. -/
theorem beispiel_eintritte_im_modul : EintritteImModulAussage beispielPlan := by
  intro m hm c p hp
  simp only [beispielPlan, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;>
    simp only [modulDef, modulCall, Modul.fragment, Modul.bindefragment] at hp <;>
    cases hp

end Gabbro.Core.Linken
