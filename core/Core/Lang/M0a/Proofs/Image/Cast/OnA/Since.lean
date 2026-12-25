module

public import Core.Lang.M0a.Proofs.Image.Cast.OnA.Stage

/-
  A run of machine A from the start on (`Since`): what it exchanged with the outside and marked, and that what a context
  asked since the last crash is what its lines asked. Where the lines of a context are at a look for an answer, it asked
  for it and has none yet (`Since.looks`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.ByA

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- Machine A ran from `a₀` along `es` to `a`: the exchanges with the outside are `E`, context `c` did the marked
    operations `K c`, and since the last crash the contexts asked and were answered what their exchanges `X` say. -/
structure Since (code : Code) (decl : Decl) (hw : Hw) (a₀ : CSys) (X : Ctx → List Exchange) (E : List Shown)
    (K : Ctx → List (Nat × Nat)) (es : List (Option CEv)) (a : CSys) : Prop where
  run : ReachesBy (CStep code decl hw) a₀ es a
  shown : aExchangesAll (emitted CEv.emit es) = E
  marks : ∀ c, aMarksOf (emitted CEv.emit es) c = K c
  sound : ∀ x ∈ emitted CEv.emit es, isFault x = false
  clean : ∀ e ∈ es, isGlitch e = false
  asked : ∀ c q, asksOpen (emitted CEv.emit es) c q = (asksOf (X c)).count q
  took : ∀ c q, q ∉ Lang.M0a.answered [] (X c) → answersIn E c q = 0

variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {P : Nat → Nat}
  {w a a₀ b : CSys} {X : Ctx → List Exchange} {L : Ctx → Mid} {σ : Shelf} {c d : Ctx} {u v : Mid} {ev : List Exchange}
  {E ex : List Shown} {K : Ctx → List (Nat × Nat)} {mk : List (Nat × Nat)} {as : List Nat} {es : List (Option CEv)}
  {Q : CSys → Prop} {q : Nat} {e : Option Deed}

theorem Since.nil : Since code decl hw a (fun _ => []) [] (fun _ => []) [] a := by
  have h : emitted CEv.emit [] = [] := List.flatMap_nil
  refine ⟨.refl a, ?_, fun c => ?_, fun x hx => ?_, fun x hx => absurd hx List.not_mem_nil, fun c q => ?_, fun c q _ =>
      ?_⟩
  · rw [h]
    exact List.filterMap_nil
  · rw [h]
    exact List.flatMap_nil
  · rw [h] at hx
    exact absurd hx List.not_mem_nil
  · rw [h, asksOpen_at, List.foldl_nil]
    exact List.count_nil.symm
  · exact List.foldl_nil

/-- An answer among the exchanges `ex` of context `d` is one its lines took. -/
def Fair (d : Ctx) (ex : List Shown) (ev : List Exchange) : Prop :=
  ∀ x ∈ ex, x ≠ crashExchange ∧ x.1 = d ∧ ∀ q, (x.2.1, x.2.2.1, x.2.2.2.1) = (false, 0, q) → ∀ A,
    q ∈ Lang.M0a.answered A ev

theorem fair_shows (d : Ctx) (e : Option Deed) : Fair d (showsOf d e) (exOf e) := by
  intro x hx
  cases e with
  | none => cases hx
  | some e =>
    cases e with
    | send l v =>
      cases List.mem_singleton.mp hx
      exact ⟨by unfold crashExchange; exact nofun, rfl, nofun⟩
    | look q' w =>
      cases w with
      | none => cases hx
      | some w =>
        cases List.mem_singleton.mp hx
        exact ⟨by unfold crashExchange; exact nofun, rfl, fun q hq A => by cases hq; exact .head _⟩
    | _ => cases hx

theorem asks_shows (e : Option Deed) : asksOf (exOf e) = asksBy e := by
  cases e with
  | none => rfl
  | some e => cases e <;> rfl

theorem answers_fair {A : List Nat} (hf : Fair d ex ev) (hq : c = d → q ∉ Lang.M0a.answered A ev) :
    answersIn (E ++ ex) c q = answersIn E c q := by
  rw [answersIn, List.foldl_append]
  show ex.foldl _ (answersIn E c q) = _
  generalize answersIn E c q = n
  induction ex with
  | nil => rfl
  | cons x ex ih =>
    obtain ⟨h1, h2, h3⟩ := hf x (.head _)
    rw [List.foldl_cons, if_neg h1, if_neg fun he => ?_]
    · exact ih fun y hy => hf y (.tail _ hy)
    · exact hq ((congrArg Prod.fst he).symm.trans h2) (h3 q (congrArg Prod.snd he) A)

/-- The run goes on with what one context shows. -/
theorem Since.comes (h : Since code decl hw a₀ X E K es a) (hc : Comes code decl hw a d ex mk as Q)
    (h1 : asksOf ev = as) (h2 : Fair d ex ev) : ∃ es' b, es <+: es' ∧
      Since code decl hw a₀ (upd X d (X d ++ ev)) (E ++ ex) (upd K d (K d ++ mk)) es' b ∧ Q b := by
  obtain ⟨es', b, h3, h4, h5⟩ := hc
  refine ⟨es ++ es', b, List.prefix_append _ _, ⟨reaches_trans h.run h3, ?_, fun c => ?_, fun x hx => ?_, fun x hx =>
      ?_,
    fun c q => ?_, fun c q hq => ?_⟩, h5⟩
  · rw [emitted_append, ← h.shown, ← h4.told.ex]
    exact List.filterMap_append
  · rw [emitted_append]
    refine List.flatMap_append.trans ?_
    show aMarksOf _ c ++ aMarksOf _ c = _
    rw [h.marks, h4.told.marks, upd]
    split
    · rename_i hc; rw [hc]
    · exact List.append_nil _
  · rw [emitted_append] at hx
    exact (List.mem_append.mp hx).elim (h.sound x) (h4.told.sound x)
  · exact (List.mem_append.mp hx).elim (h.clean x) (h4.clean x)
  · have h6 := h.asked c q
    rw [asksOpen_at] at h6 ⊢
    rw [emitted_append, List.foldl_append, h6, h4.told.asks, upd]
    split
    · rename_i hc
      rw [hc, asksOf_append, List.count_append, h1]
    · rfl
  · rw [upd] at hq
    split at hq
    · rename_i hc
      rw [answered_append] at hq
      rw [answers_fair h2 fun _ => hq]
      exact h.took c q fun hn => hq (answered_sub (hc ▸ hn))
    · rename_i hc
      rw [answers_fair (A := []) h2 fun he => absurd he hc]
      exact h.took c q hq

/-- A crash of the machine: every context begins anew. -/
theorem Since.crash (hG : G.Ok code decl hw ρ t W) (h : Since code decl hw a₀ X E K es a)
    (hs : Stage G code decl hw ρ t W P w X L σ a) (hr : hw.crashes = true) : ∃ es' b w', es <+: es' ∧
      Since code decl hw a₀ (fun _ => []) (E ++ [crashExchange]) K es' b ∧
        Stage G code decl hw ρ t W P w' (fun _ => []) (fun c => Mid.first (G.tree c) (Regs.begin (G.gifts c)))
          Shelf.new b := by
  obtain ⟨b, h1, h2, h3⟩ := hs.scene.crash hG hr
  refine ⟨es ++ [some (.env .crash)], b, b, List.prefix_append _ _, ⟨reaches_trans h.run (.cons _ h1 (.refl b)), ?_,
    fun c => ?_, fun x hx => ?_, fun x hx => ?_, fun c q => ?_, fun c q _ => ?_⟩, h2, h3, fun c hc _ => ?_⟩
  · rw [emitted_append, ← h.shown]
    exact List.filterMap_append
  · rw [emitted_append]
    refine List.flatMap_append.trans ((congrArg (· ++ _) (h.marks c)).trans ?_)
    refine (congrArg (K c ++ ·) ?_).trans (List.append_nil _)
    show (if (Step.crash).ctx = c ∧ _ then _ else _) ++ [] = _
    rw [List.append_nil]
    split <;> rfl
  · rw [emitted_append] at hx
    refine (List.mem_append.mp hx).elim (h.sound x) fun hx => ?_
    cases List.mem_singleton.mp hx
    rfl
  · refine (List.mem_append.mp hx).elim (h.clean x) fun hx => ?_
    cases List.mem_singleton.mp hx
    rfl
  · rw [asksOpen_at, emitted_append, List.foldl_append]
    rfl
  · rw [answersIn, List.foldl_append, List.foldl_cons, List.foldl_nil, if_pos rfl]
  · exact ⟨fun h => h, fun _ => trivial⟩

/-- **Where the lines are at a look**, the context asked and has no answer since the last crash. -/
theorem Since.looks (hO : G.Once) (h : Since code decl hw a₀ X E K es a) (hs : Stage G code decl hw ρ t W P w X L σ a)
    (hd : a.ref.started d = true) (hl : (L d).Looks q) : answersIn E d q < asksOpen (emitted CEv.emit es) d q := by
  obtain ⟨h1, m, p, k, h2, rfl⟩ := hl
  have h3 := hs.told d (hs.member hd) h1
  rw [h2] at h3
  obtain ⟨h4, h5⟩ := hO d (hs.member hd) h3.here
  rw [h.took d _ h5, h.asked]
  exact List.count_pos_iff.mpr h4

end Gabbro.Core.Lang.M0a.OnS.ByA
