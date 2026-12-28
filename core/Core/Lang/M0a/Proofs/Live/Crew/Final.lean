module

public import Core.Lang.M0a.Proofs.Live.Crew.Ends
import Core.Trusted.Proofs.Code.FairRuns

/-
  Every context of a text comes to its end: from every state of a run there is a run by the instructions of the text
  after which every context of the program that was started has ended.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core Gabbro.Core.Ref

variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat}
  {see : Ctx → List Nat} {u v w : CSys} {c d : Ctx}

theorem filter_drop {α : Type} {p q : α → Bool} {l : List α} {x : α} (h : ∀ a, p a = true → q a = true) (hx : x ∈ l)
    (h1 : q x = true) (h2 : p x = false) : (l.filter p).length < (l.filter q).length := by
  have h3 := length_filter_lt_of_mem (p := p) (List.mem_filter.mpr ⟨hx, h1⟩) h2
  rwa [List.filter_filter, show (fun a => p a && q a) = p from funext fun a => by
    cases h4 : p a with
    | true => rw [h a h4]; rfl
    | false => rfl] at h3

/-- No instruction starts an ended context again. -/
theorem ActOf.ended {e : Option CEv} (h : ActOf e d) (hs : CStep code decl hw u e v) (hc : u.ref.ended c = true) :
    v.ref.ended c = true := by
  obtain ⟨i, r, -, -, -, -, _, _, _, hx, hr⟩ := h.takes hs
  rw [hr]
  refine AB.apply_ended _ nofun nofun nofun ?_
  cases r with
  | none => exact hc
  | some r =>
    refine AB.apply_ended r ?_ ?_ (fun _ => ?_) hc <;> rintro rfl <;> cases hx

theorem acts_ended {es : List (Option CEv)} (h : ReachesBy (CStep code decl hw) u es v) :
    (∀ e ∈ es, ∃ d, ActOf e d) → u.ref.ended c = true → v.ref.ended c = true := by
  induction h with
  | refl => exact fun _ h => h
  | cons e h1 _ ih =>
    intro h2 hc
    obtain ⟨d, hd⟩ := h2 _ List.mem_cons_self
    exact ih (fun e he => h2 e (List.mem_cons_of_mem _ he)) (hd.ended h1 hc)

variable (hG : G.Ok code decl hw ρ t W)

include hG

theorem Rig.Alive.on (h : G.Alive code decl hw see u) {es : List (Option CEv)}
    (h1 : ReachesBy (CStep code decl hw) u es v) : ∃ see', G.Alive code decl hw see' v := by
  induction h1 generalizing see with
  | refl => exact ⟨_, h⟩
  | cons e h2 _ ih =>
    obtain ⟨_, h3⟩ := h.next hG h2
    exact ih h3

/-- **From every state of a run the contexts of the text can all come to their end.** -/
theorem Rig.Alive.final (h : G.Alive code decl hw see u) : ∃ es v, ReachesBy (CStep code decl hw) u es v ∧
    (∀ e ∈ es, ∃ d, ActOf e d) ∧ CodeFinal decl v := by
  obtain ⟨n, hn⟩ : ∃ n, (G.crew.filter fun c => !u.ref.ended c).length = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing u see with
  | _ n ih =>
    by_cases hf : CodeFinal decl u
    · exact ⟨[], u, .refl u, fun _ h => absurd h List.not_mem_nil, hf⟩
    · obtain ⟨c, hc, he⟩ : ∃ c, u.ref.started c = true ∧ u.ref.ended c = false := by
        by_contra hx
        refine hf fun c h1 _ => ?_
        cases h2 : u.ref.ended c with
        | true => rfl
        | false => exact absurd ⟨c, h1, h2⟩ hx
      have hm : c ∈ G.crew := by
        obtain ⟨_, _, hs, _⟩ := h.seg
        exact hs.member _ hc
      obtain ⟨es, w, sh, b, d, cell, x, rd, v, h1, h2, h3⟩ := h.goesOn hG hc he
      have h4 := reachesBy_append h1 (.cons _ h3 (.refl _))
      have h5 : ∀ e ∈ es ++ [some (.act c (some (.endCtx c sh)) b d cell x rd)], ∃ d, ActOf e d := fun e he => by
        rcases List.mem_append.mp he with he | he
        · exact h2 e he
        · rw [List.mem_singleton.mp he]
          exact ⟨c, _, _, _, _, _, _, rfl⟩
      have h6 : v.ref.ended c = true := by
        cases h3 with
        | act => exact if_pos rfl
      obtain ⟨_, h7⟩ := h.on hG h4
      have h8 : (G.crew.filter fun c => !v.ref.ended c).length < n := by
        rw [← hn]
        refine filter_drop (fun a ha => ?_) hm (by rw [he]; rfl) (by rw [h6]; rfl)
        cases h9 : u.ref.ended a with
        | true => rw [acts_ended h4 h5 h9] at ha; cases ha
        | false => rfl
      obtain ⟨es', t, h10, h11, h12⟩ := ih _ h8 h7 rfl
      refine ⟨_, t, reachesBy_append h4 h10, fun e he => ?_, h12⟩
      rcases List.mem_append.mp he with he | he
      · exact h5 e he
      · exact h11 e he

end Gabbro.Core.Lang.M0a
