module

public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Script

/-
  A run of the lines of a tree as a way from line to line, with the lines behind the blocks around it (`Way`): so the
  lines of several contexts can go on by turns.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Script

open Forward (bare)

/-- From the line `k` with the lines `K` behind it the exchanges follow: watched only up to here, or up to a `stop`. -/
inductive Way : Regs → KCode → List KCode → List Exchange → Bool → Prop
  | cut (R : Regs) (k : KCode) (K : List KCode) : Way R k K [] false
  | stop (R : Regs) (k : KCode) (K : List KCode) : Way R (.atom .stop k) K [] true
  | line {R S : Regs} {k m : KCode} {K M : List KCode} {tr : List Exchange} {o : Bool} :
      (bare R k K).Step none (bare S m M) → (∀ a k', k ≠ .atom a k') → Way S m M tr o → Way R k K tr o
  | does {R S : Regs} {a : Atom} {k : KCode} {K : List KCode} {ev tr : List Exchange} {o : Bool} :
      a.Does R ev S → Way S k K tr o → Way R (.atom a k) K (ev ++ tr) o

/-- What a run of a tree is as a way, by its end. -/
def Onward (K : List KCode) (tr : List Exchange) (R : Regs) (k : KCode) : End → Prop
  | .fin S => ∀ tr' o, Way S .done K tr' o → Way R k K (tr ++ tr') o
  | .ret => Way R k K tr true
  | .cut => Way R k K tr false
  | .wrong => True

variable {R S : Regs} {k m x : KCode} {K M : List KCode} {tr ev : List Exchange} {e : End} {r : Nat}

theorem Onward.before (h : Onward K tr S m e) (hf : ∀ {t o}, Way S m K t o → Way R k K (ev ++ t) o) :
    Onward K (ev ++ tr) R k e := by
  cases e with
  | fin => exact fun _ _ hw => by rw [List.append_assoc]; exact hf (h _ _ hw)
  | wrong => trivial
  | _ => exact hf h

/-- A block that does not come to its end. -/
theorem Onward.into (h : Onward M tr S m e) (he : e.stops) (hf : ∀ {t o}, Way S m M t o → Way R k K t o) :
    Onward K tr R k e := by
  cases e with
  | fin => exact he.elim
  | wrong => trivial
  | _ => exact hf h

/-- **Every run of a tree is a way.** -/
theorem onward (h : Lines R k tr e) : ∀ K, Onward K tr R k e := by
  induction h with
  | cut => exact fun K => .cut _ _ _
  | done => exact fun K _ _ h => h
  | stop => exact fun K => .stop _ _ _
  | breaks => exact fun K => trivial
  | set _ ih => exact fun K => (ih K).before (ev := []) fun h => .line .set nofun h
  | atom hd _ ih => exact fun K => (ih K).before fun h => .does hd h
  | @cond R S r x k tr tr' o h1 _ ih1 ih2 =>
    intro K
    refine (ih2 K).before fun h => ?_
    by_cases h0 : R.num r = 0
    · rw [if_pos h0] at h1
      cases h1
      exact .line (.skip h0) nofun h
    · have h2 := ih1 (k :: K)
      rw [if_neg h0] at h2
      exact .line (.enter h0) nofun (h2 _ _ (.line .pop nofun h))
  | @condStop R r x k tr o h1 ho ih =>
    intro K
    by_cases h0 : R.num r = 0
    · rw [if_pos h0] at h1
      cases h1 with
      | cut => exact .cut _ _ _
      | done => exact ho.elim
    · have h2 := ih (k :: K)
      rw [if_neg h0] at h2
      exact h2.into ho fun h => .line (.enter h0) nofun h
  | @alt R S r x e k tr tr' o _ _ ih1 ih2 =>
    intro K
    have h2 := ih1 (k :: K)
    refine (ih2 K).before fun h => ?_
    have h3 := h2 _ _ (.line .pop nofun h)
    split at h3
    · exact .line (.other ‹_›) nofun h3
    · exact .line (.one ‹_›) nofun h3
  | @altStop R r x e k tr o _ ho ih =>
    intro K
    refine (ih (k :: K)).into ho fun h => ?_
    split at h
    · exact .line (.other ‹_›) nofun h
    · exact .line (.one ‹_›) nofun h
  | loopEnd h0 _ ih => exact fun K => (ih K).before (ev := []) fun h => .line (.leave h0) nofun h
  | loopPass h0 _ _ ih1 ih2 =>
    exact fun K => (ih2 K).before fun h => .line (.again h0) nofun (ih1 _ _ _ (.line .pop nofun h))
  | loopStop h0 _ ho ih => exact fun K => (ih _).into ho fun h => .line (.again h0) nofun h

/-- An instruction line has at most one exchange. -/
theorem does_short {a : Atom} (h : a.Does R ev S) : ev = [] ∨ ∃ x, ev = [x] := by
  cases h with
  | more h => cases h <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩
  | _ => first | exact .inl rfl | exact .inr ⟨_, rfl⟩

end Gabbro.Core.Lang.M0a.OnS.Script
