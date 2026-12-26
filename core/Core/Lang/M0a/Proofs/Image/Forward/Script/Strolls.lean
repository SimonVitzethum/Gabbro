module

public import Core.Lang.M0a.Proofs.Image.Forward.Stage
public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Script
public import Core.Lang.M0a.Proofs.Image.Cast.OnA.Line

/-
  Between two instruction lines of one context the script goes on by lines that show nothing (`Strolls`), as machine A
  does by instructions that compute (`strolled`). The lines never come to their end (`Shut`): a `stop` stands before it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Script

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal Forward

/-- The lines go on from the one to the other without an instruction line. -/
inductive Strolls : Mid → Mid → Prop
  | refl (m : Mid) : Strolls m m
  | step {m u v : Mid} : m.Step none u → (∀ a k, m.now ≠ .atom a k) → Strolls u v → Strolls m v

/-- A `stop` stands before the end of the lines. -/
def Shut (m : Mid) : Prop := Closes m.now ∨ ∃ k ∈ m.rest, Closes k

variable {m u v : Mid} {R S : Regs} {k : KCode} {K : List KCode} {a : Atom}

theorem Strolls.trans (h : Strolls m u) (h' : Strolls u v) : Strolls m v := by
  induction h with
  | refl => exact h'
  | step h1 h2 _ ih => exact .step h1 h2 (ih h')

/-- A step between two lines keeps the locks that are held, and asks for no place. -/
theorem stroll_bare (h : (bare R k K).Step none v) (hn : ∀ a m, k ≠ .atom a m) :
    ∃ S m M, v = bare S m M ∧ S.mine = R.mine := by
  unfold bare at h
  cases h <;> first | exact ⟨_, _, _, rfl, rfl⟩ | exact absurd rfl (hn _ _)

theorem Shut.step (h : m.Step none v) (hn : ∀ a k, m.now ≠ .atom a k) (hs : Shut m) : Shut v := by
  cases h with
  | pop =>
    rcases hs with h | ⟨k, h1, h2⟩
    · exact h.elim
    · rcases List.mem_cons.mp h1 with rfl | h1
      · exact .inl h2
      · exact .inr ⟨k, h1, h2⟩
  | set | skip | leave => exact hs
  | enter | other | one | again => exact .inr (hs.elim (fun h => ⟨_, .head _, h⟩)
      fun ⟨k, h1, h2⟩ => ⟨k, .tail _ h1, h2⟩)
  | _ => exact absurd rfl (hn _ _)

theorem Shut.strolls (h : Strolls m u) (hs : Shut m) : Shut u := by
  induction h with
  | refl => exact hs
  | step h1 h2 _ ih => exact ih (hs.step h1 h2)

/-- Behind an instruction line that is no `stop`. -/
theorem Shut.act (h : Shut (bare R (.atom a k) K)) (ha : a ≠ .stop) : Shut (bare S k K) :=
  h.imp (fun h => h.resolve_left ha) id

theorem Shut.goes (h : Shut (bare R .done [])) : False := h.elim id nofun

/-- What is told of the lines stays told. -/
theorem Strolls.told {G : List Exchange → Atom → Regs → Prop} {t : List Exchange} (h : Strolls m u)
    (hv : u.over = false)
    (ho : Obeys G m.rest t m.regs m.now) : Obeys G u.rest t u.regs u.now := by
  induction h with
  | refl => exact ho
  | @step m u v h1 h2 h3 ih =>
    have hu : u.over = false := by cases h3 with | refl => exact hv | step h => exact step_source h
    have := h1.told ho hu
    rw [show t ++ exOf none = t from List.append_nil t] at this
    exact ih hv this

theorem Strolls.mine (h : Strolls m u) : u.regs.mine = m.regs.mine := by
  induction h with
  | refl => rfl
  | step h1 h2 _ ih => exact ih.trans (by cases h1 <;> first | rfl | exact absurd rfl (h2 _ _))

/-- The script goes on so. -/
theorem Strolls.plays {Law : Ctx → Regs → Atom → Prop} {cr : Bool} {X₀ : Posture} {T : List Bool} {E : List Shown}
    {W : Ctx → List (Nat × Nat)} {c : Ctx} (h : Strolls m u) : ∀ {X : Posture}, X.lines c = m → X.live c = true →
      Forward.Plays Law cr X₀ T E W X → Forward.Plays Law cr X₀ T E W { X with lines := upd X.lines c u } := by
  induction h with
  | refl m =>
    intro X h1 _ h3
    rw [show upd X.lines c m = X.lines by rw [← h1]; exact ByA.upd_same _ _]
    exact h3
  | @step m u v h1 h2 _ ih =>
    intro X h3 h4 h5
    have := ih (X := { X with lines := upd X.lines c u }) (if_pos rfl) h4 (h5.quiet h4 (h3 ▸ h1) (h3 ▸ h2))
    have hu : upd (upd X.lines c u) c v = upd X.lines c v := by
      funext d
      by_cases hd : d = c
      · simp only [upd, if_pos hd]
      · simp only [upd, if_neg hd]
    rw [← hu]
    exact this

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {x : CSys}
  {c : Ctx} {mo : Crowd}
  {M : Nat}

/-- The next instruction computes on the way to a line, or it is that of an instruction line. -/
theorem strolled (hn : Names ρ t W) : ∀ {K : List KCode} {k : KCode} {R : Regs}, Shut (bare R k K) →
    Soon code decl hw c mo (Line code decl hw ρ t W (bare R k K) · c mo M) x →
    ∃ S m N, Strolls (bare R k K) (bare S m N) ∧
      (Turns code decl hw (Soon code decl hw c mo (Line code decl hw ρ t W (bare S m N) · c mo M)) x c mo ∨
        ∃ a m', m = .atom a m' ∧ Line code decl hw ρ t W (bare S m N) x c mo M) := by
  have quiet : ∀ {K : List KCode} {k : KCode} {R : Regs}, (∀ a m, k ≠ .atom a m) → k ≠ .done →
      Line code decl hw ρ t W (bare R k K) x c mo M → ∃ S m N, Strolls (bare R k K) (bare S m N) ∧
        (Turns code decl hw (Soon code decl hw c mo (Line code decl hw ρ t W (bare S m N) · c mo M)) x c mo ∨
          ∃ a m', m = .atom a m' ∧ Line code decl hw ρ t W (bare S m N) x c mo M) := fun h1 h2 h => by
    obtain ⟨v, h3, h4⟩ := quiet_line hn h h1 h2
    obtain ⟨S, m, N, rfl, _⟩ := stroll_bare h3 h1
    exact ⟨S, m, N, .step h3 h1 (.refl _), .inl h4⟩
  intro K
  induction K with
  | nil =>
    intro k R hq h
    cases h with
    | act g1 g2 g3 g4 => exact ⟨_, _, _, .refl _, .inl ⟨g1, g2, g3, g4⟩⟩
    | here h =>
      cases k with
      | done => exact hq.goes.elim
      | atom a k => exact ⟨_, _, _, .refl _, .inr ⟨_, _, rfl, h⟩⟩
      | _ => exact quiet nofun nofun h
  | cons k' K ih =>
    intro k R hq h
    cases h with
    | act g1 g2 g3 g4 => exact ⟨_, _, _, .refl _, .inl ⟨g1, g2, g3, g4⟩⟩
    | here h =>
      cases k with
      | done =>
        have h1 : (bare R .done (k' :: K)).Step none (bare R k' K) := .pop
        obtain ⟨S, m, N, h2, h3⟩ := ih (hq.step h1 nofun) (pop_line hn h)
        exact ⟨S, m, N, .step h1 nofun h2, h3⟩
      | atom a k => exact ⟨_, _, _, .refl _, .inr ⟨_, _, rfl, h⟩⟩
      | _ => exact quiet nofun nofun h

end Gabbro.Core.Lang.M0a.OnS.Script
