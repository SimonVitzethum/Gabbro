module

public import Core.Lang.M0a.Proofs.Image.Cast.Back.Hushes
public import Core.Lang.M0a.Proofs.Image.Cast.OnA.Since

/-
  Machine A goes along the lines a thread of machine S has come to (`Stage.hushes`, `Stage.goes`): the steps between,
  which
  no instruction shows, and then the step one shows.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.ByA

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {P : Nat → Nat}
  {w a b : CSys} {X : Ctx → List Exchange} {L : Ctx → Mid} {σ σ' : Shelf} {c d : Ctx} {u v v' : Mid}
  {ev ev' : List Exchange} {ex : List Shown} {mk : List (Nat × Nat)} {as as' : List Nat} {es : List (Option CEv)}
  {e : Option Deed} {Q : CSys → Prop} {E : Shelf → Prop}

theorem upd_twice {α : Type} (f : Ctx → α) (d : Ctx) (x y : α) : upd (upd f d x) d y = upd f d y := by
  funext c
  rw [upd, upd, upd]
  split <;> rfl

theorem upd_at {α : Type} (f : Ctx → α) (d : Ctx) (x : α) : upd f d x d = x := if_pos rfl

/-- The started contexts are context 0 and those the exchanges started. -/
theorem Stage.started (h : Stage G code decl hw ρ t W P w X L σ a) (c : Ctx) :
    a.ref.started c = true ↔ c = 0 ∨ ∃ d, c ∈ startsOf (X d) :=
  h.scene.crew.elim fun _ hc => hc.started c

theorem starts_more (h : ∃ d, c ∈ startsOf (X d)) : ∃ e, c ∈ startsOf (upd X d (X d ++ ev) e) := by
  obtain ⟨e, h⟩ := h
  refine ⟨e, ?_⟩
  rw [upd]
  split
  · rename_i he
    rw [startsOf_append, ← he]
    exact List.mem_append_left _ h
  · exact h

theorem starts_same (h0 : startsOf ev = []) (e : Ctx) : startsOf (upd X d (X d ++ ev) e) = startsOf (X e) := by
  rw [upd]
  split
  · rename_i he
    rw [startsOf_append, h0, List.append_nil, he]
  · rfl

theorem Stage.stays (h : Stage G code decl hw ρ t W P w X L σ a)
    (h' : Stage G code decl hw ρ t W P w (upd X d (X d ++ ev)) (upd L d v) σ' b)
    (hs : a.ref.started c = true) : b.ref.started c = true :=
  (h'.started c).mpr (((h.started c).mp hs).imp id starts_more)

/-- A line, and the one after it. -/
theorem Stages.join (h : Stages G code decl hw ρ t W P w (upd X d (X d ++ ev)) (upd L d v)
    (σ.after (ev.map (d, ·))) d ev' v' b) : Stages G code decl hw ρ t W P w X L σ d (ev ++ ev') v' b := by
  rw [Stages, upd_twice, upd_twice, upd_at, ← Shelf.after_append, ← List.map_append, List.append_assoc] at h
  exact h

theorem Stage.joins (h : Stage G code decl hw ρ t W P w (upd (upd X d (X d ++ ev)) d (upd X d (X d ++ ev) d ++ ev'))
    (upd (upd L d v) d v') σ b) : Stage G code decl hw ρ t W P w (upd X d (X d ++ (ev ++ ev'))) (upd L d v') σ b := by
  rw [upd_twice, upd_twice, upd_at, List.append_assoc] at h
  exact h

theorem Comes.after (h : ReachesBy (CStep code decl hw) a es b) (h1 : Tells es d [] [] as)
    (h2 : Comes code decl hw b d ex mk as' Q) : Comes code decl hw a d ex mk (as ++ as') Q := by
  obtain ⟨es', b', h3, h4, h5⟩ := h2
  exact ⟨_, b', reaches_trans h h3, h1.append h4, h5⟩

/-- Lines that go on had not come to their end. -/
theorem hushes_over (h : Relation.ReflTransGen Hush u v) (hv : v.over = false) : u.over = false := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨_, h, _⟩
  · exact hv
  · cases h with
    | quiet h _ => exact h.source
    | pick => rfl

/-- **The steps of the lines no instruction shows** are a run of A that shows nothing. -/
theorem Stage.hushes (hG : G.Ok code decl hw ρ t W) (hO : G.Once) (hP : Far W P) (hpw : hw.pageWords = 512)
    (hh : Relation.ReflTransGen Hush u v) (hv : v.over = false) :
    ∀ {X : Ctx → List Exchange} {L : Ctx → Mid} {σ : Shelf} {a : CSys}, Stage G code decl hw ρ t W P w X L σ a →
      a.ref.started d = true → L d = u → ∃ ev, startsOf ev = [] ∧ Stays ev ∧
        Comes code decl hw a d [] [] (asksOf ev) (Stages G code decl hw ρ t W P w X L σ d ev v) := by
  induction hh using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro X L σ a h _ hl
    refine ⟨[], rfl, stays_nil, .here ?_⟩
    rw [Stages, List.append_nil, upd_same, ← hl, upd_same]
    exact h
  | @head u u' h1 h2 ih =>
    intro X L σ a h hs hl
    have hv' := hushes_over h2 hv
    have one : ∃ ev, startsOf ev = [] ∧ Stays ev ∧
        Comes code decl hw a d [] [] (asksOf ev) (Stages G code decl hw ρ t W P w X L σ d ev u') := by
      cases h1 with
      | @quiet _ _ e h3 h4 =>
        have h5 := h.go hG hO hP hpw hs hl h3 (fun b n he => by subst he; exact h4.elim)
          (fun g k hn => by cases h3 <;> first | exact h4.elim | nomatch hn) (fun he => by cases hv'.symm.trans he)
        refine ⟨exOf e, ex_starts e, ex_stays e, ?_⟩
        rw [asks_shows]
        cases e with
        | none => exact h5
        | some e => cases e <;> first | exact h5 | exact h4.elim
      | pick h3 => exact ⟨[], rfl, stays_nil, h.picks hG hs hl h3⟩
    obtain ⟨ev, h3, k3, es, b, h4, h5, h6⟩ := one
    obtain ⟨ev', h7, k7, h8⟩ := ih h6 (h.stays h6 hs) (upd_at ..)
    refine ⟨ev ++ ev', by rw [startsOf_append, h3, h7]; rfl, k3.append k7, ?_⟩
    rw [asksOf_append]
    exact .after h4 h5 (h8.mono fun _ => Stages.join)

/-- What is told of the lines stays told along the steps no instruction shows. -/
theorem hushes_obey {G : List Exchange → Atom → Regs → Prop} (h : Relation.ReflTransGen Hush u v) (hv : v.over = false)
    :
    ∀ {t : List Exchange}, Obeys G u.rest t u.regs u.now → ∃ t', Obeys G v.rest t' v.regs v.now := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun h => ⟨_, h⟩
  | head h1 h2 ih =>
    intro t ht
    cases h1 with
    | quiet h3 _ => exact ih (h3.told ht (hushes_over h2 hv))
    | pick h3 => exact ih (ht.act (.more h3))

theorem fair_nil : Fair d [] ev := nofun

theorem fair_after (h : Fair d ex ev') : Fair d ex (ev ++ ev') := fun x hx =>
  let ⟨h1, h2, h3⟩ := h x hx
  ⟨h1, h2, fun q hq A => by rw [answered_append]; exact h3 q hq _⟩

/-- What a context does from the lines `L d` on until it is at `v`, with its exchanges `ex` and marks `mk`; it starts
    the contexts `st`, and of what is then left in the places of the locks holds `E`. -/
def Follows (G : Rig) (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (t : Reg) (W : List Nat) (P : Nat → Nat)
    (w : CSys) (X : Ctx → List Exchange) (L : Ctx → Mid) (d : Ctx) (a : CSys) (ex : List Shown)
    (mk : List (Nat × Nat)) (st : List Nat) (v : Mid) (E : Shelf → Prop) : Prop :=
  ∃ ev σ, startsOf ev = st ∧ Fair d ex ev ∧ E σ ∧
    Comes code decl hw a d ex mk (asksOf ev) (Stage G code decl hw ρ t W P w (upd X d (X d ++ ev)) (upd L d v) σ)

/-- With exchanges that give no lock back. -/
theorem Follows.of (h1 : Stays ev) (h2 : Fair d ex ev)
    (h3 : Comes code decl hw a d ex mk (asksOf ev) (Stages G code decl hw ρ t W P w X L σ d ev v)) :
    Follows G code decl hw ρ t W P w X L d a ex mk (startsOf ev) v (·.left = σ.left) :=
  ⟨ev, _, rfl, h2, h1.left, h3⟩

theorem Follows.mono {F : Shelf → Prop} (h : Follows G code decl hw ρ t W P w X L d a ex mk as v E)
    (h' : ∀ σ, E σ → F σ) : Follows G code decl hw ρ t W P w X L d a ex mk as v F :=
  let ⟨ev, σ, h1, h2, h3, h4⟩ := h; ⟨ev, σ, h1, h2, h' σ h3, h4⟩

/-- A context that shows nothing stays where it is. -/
theorem Stage.rests (h : Stage G code decl hw ρ t W P w X L σ a) (d : Ctx) :
    Follows G code decl hw ρ t W P w X L d a [] [] [] (L d) (·.left = σ.left) :=
  .of (ev := []) stays_nil fair_nil (.here (by rw [Stages, List.append_nil, upd_same, upd_same]; exact h))

/-- The lines go on to `u`, and from there as it is told. -/
theorem Stage.follows (hG : G.Ok code decl hw ρ t W) (hO : G.Once) (hP : Far W P) (hpw : hw.pageWords = 512)
    (h : Stage G code decl hw ρ t W P w X L σ a) (hs : a.ref.started d = true)
    (hh : Relation.ReflTransGen Hush (L d) u) (hu : u.over = false) {st : List Nat}
    (hn : ∀ {X : Ctx → List Exchange} {σ' : Shelf} {b : CSys}, Stage G code decl hw ρ t W P w X (upd L d u) σ' b →
      (∀ c, b.ref.started c = true ↔ a.ref.started c = true) → σ'.left = σ.left →
      Follows G code decl hw ρ t W P w X (upd L d u) d b ex mk st v E) :
    Follows G code decl hw ρ t W P w X L d a ex mk st v E := by
  obtain ⟨ev, h1, k1, es, b, h2, h3, h4⟩ := Stage.hushes hG hO hP hpw hh hu h hs rfl
  obtain ⟨ev', τ, h5, h6, k2, h7⟩ := hn h4 (fun c => by
    rw [h4.started, h.started]
    refine or_congr Iff.rfl (exists_congr fun e => ?_)
    rw [starts_same h1]) k1.left
  refine ⟨ev ++ ev', τ, by rw [startsOf_append, h1, h5]; rfl, fair_after h6, k2, ?_⟩
  rw [asksOf_append]
  exact .after h2 h3 (h7.mono fun _ => Stage.joins)

/-- The lines go on to `u` and do a step one instruction shows. -/
theorem Stage.goes (hG : G.Ok code decl hw ρ t W) (hO : G.Once) (hP : Far W P) (hpw : hw.pageWords = 512)
    (h : Stage G code decl hw ρ t W P w X L σ a) (hs : a.ref.started d = true)
    (hh : Relation.ReflTransGen Hush (L d) u) (hu : u.Step e v)
    (h1 : ∀ b n, e = some (.room b n) →
      ∀ c, a.ref.started c = true → (L c).over = false → ∀ r ∈ (L c).rooms, Off (b, n) r)
    (h2 : ∀ g k, u.now = .atom (.free g) k → u.regs.key g = false) (h3 : v.over = true → u.rooms = []) :
    Follows G code decl hw ρ t W P w X L d a (showsOf d e) (marksOf e) [] v (·.left = σ.left) :=
  h.follows hG hO hP hpw hs hh hu.source fun {X σ' b} hb hst hx => by
    refine ⟨exOf e, σ'.after ((exOf e).map (d, ·)), ex_starts e, fair_shows d e, (ex_stays e).left.trans hx, ?_⟩
    rw [asks_shows]
    refine hb.go hG hO hP hpw ((hst d).mpr hs) (upd_at ..) hu (fun b n he c hc ho r hr => ?_) h2 h3
    have hc := (hst c).mp hc
    by_cases hcd : c = d
    · subst hcd
      rw [upd_at] at ho hr
      exact h1 b n he c hc (hushes_over hh ho) r (hushes_rooms hh ▸ hr)
    · rw [show upd L d u c = L c from if_neg hcd] at ho hr
      exact h1 b n he c hc ho r hr

end Gabbro.Core.Lang.M0a.OnS.ByA
