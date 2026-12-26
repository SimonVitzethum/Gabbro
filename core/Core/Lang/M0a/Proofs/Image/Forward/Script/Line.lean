module

public import Core.Lang.M0a.Proofs.Image.Forward.Script.Events
public import Core.Lang.M0a.Proofs.Image.Forward.Does
public import Core.Lang.M0a.Proofs.Image.Cast.OnA.Rooms

/-
  An instruction line that one of several contexts does on machine A: what its reference step shows is what the line
  says and marks (`line_speaks`), and the line is lawful for the registers of A as it is for those of the script
  (`lawful_like`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Script

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal Forward

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {R S V : Regs} {a : Atom}
  {u v : CSys} {c : Ctx} {M : Nat} {mo : Crowd}

/-- Whether a line fits into the crowd does not depend on numbers it does not read. -/
theorem lawful_like (h : Lawful decl mo c M S a) (h1 : R.arr = S.arr) (h2 : R.mine = S.mine) (h3 : R.key = S.key)
    (h4 : ∀ r, (false, r) ∈ a.gets → R.num r = S.num r) : a.Fit decl mo c R ∧ InHand M c a R := by
  obtain ⟨⟨_, h5⟩, h6⟩ := h
  obtain ⟨n, ar, ms, ky, mi, gi⟩ := R
  obtain ⟨n', ar', ms', ky', mi', gi'⟩ := S
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3
  cases a with
  | allocS a s w =>
    refine ⟨h6, ⟨h5.1.1, ?_⟩, h5.2⟩
    show RoomFor M _ (n w)
    rw [h4 w (.head _)]
    exact h5.1.2
  | more x on =>
    rcases Extra.on_cases on with ⟨_, g, _, rfl⟩ | ⟨g, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
      | ⟨_, g, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, g, rfl⟩ | ⟨_, _, g, _, rfl⟩
    · exact ⟨⟨h6.1, by show decl.outside (n g) = false; rw [h4 g (.head _)]; exact h6.2⟩, h5⟩
    · exact ⟨h6, h5⟩
    · exact ⟨h6, h5⟩
    · exact ⟨h6, h5⟩
    · exact ⟨h6, h5⟩
    · have h7 := h4 g (.head _)
      refine ⟨⟨h6.1, ?_, ?_⟩, ?_⟩
      · show decl.outside (n g) = false
        rw [h7]; exact h6.2.1
      · show n g ≠ c
        rw [h7]; exact h6.2.2
      · show n g ≠ c
        rw [h7]; exact h5
    · exact ⟨h6, h5⟩
    · have h7 := h4 g (.head _)
      refine ⟨⟨h6.1, ?_, h6.2.2⟩, ?_, h5.2⟩
      · show n g = 0
        rw [h7]; exact h6.2.1
      · show n g = 0
        rw [h7]; exact h5.1
    · refine ⟨h6, ⟨h5.1.1, ?_⟩, h5.2⟩
      show RoomFor M _ (n g)
      rw [h4 g (.head _)]
      exact h5.1.2
  | _ => exact ⟨h6, h5⟩

/-- **What a line says and marks is what its reference step shows.** A look is shown where its answer arrives. -/
theorem line_speaks {x : Option Step} {n : Nat} {tl : List (Ctx × Nat)} {l : Ctl} {ev : List Exchange}
    (hx : Exec hw u.ref c ((u.ctl c).atJoin code) n tl (a.instr ρ) x l) (hw' : ¬ Waits x) (hz : hw.zeroesFresh = true)
    (hr : ∀ r, (false, r) ∈ a.gets → (u.ctl c).reg (ρ r) = R.num r) (hd : a.Does R ev V)
    (he : ev = shown u.ref (u.ctl c) x (a.instr ρ) c) (ht : ∀ m p, a ≠ .take m p)
    (ho : ∀ l g, ((∃ on, a = .more (.share l g) on) ∨ ∃ on, a = .more (.grant l g) on) →
      ((u.ctl c).cap (ρ l)).write = true) :
    Speaks decl x.toList c (saidBy c ev) (toldBy R a ev) := by
  cases a with
  | take m p => exact absurd rfl (ht m p)
  | load | store | present | payload => cases hd <;> cases hx <;>
    first | exact .of .nil | exact .of (.plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl)
  | stop => cases hd
  | free => cases hd; cases hx; exact .of (.plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl)
  | allocS g s w =>
    have h1 := hr w (.head _)
    cases hx with
    | allocSFresh =>
      have h : hw.zeroesFresh = false := by assumption
      rw [hz] at h; cases h
    | allocSFail =>
      cases hd with
      | granted => injection he with he _; injection he with _ he; cases he
      | refused => exact .of (.plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl)
    | allocS =>
      cases hd with
      | refused => injection he with he _; injection he with _ he; cases he
      | granted =>
        refine .of (as := []) ?_
        rw [show Option.toList (some _) = [_] from rfl]
        show ByA.Told [Step.alloc c _ ((u.ctl c).reg (ρ w)) 0 (kindOf 0) 0 _ (fun _ => some (0, 1)) false _] _ _ _ _
        rw [h1]
        exact ByA.told_room
  | send z v l =>
    have h1 := hr z (.head _)
    have h2 := hr v (.tail _ (.head _))
    cases hx
    cases hd with
    | send h3 =>
      refine .of (as := []) ?_
      show ByA.Told [Step.send c ⟨(u.ctl c).reg (ρ z), _, (u.ctl c).reg (ρ v)⟩ l false none] _ _ _ _
      rw [h1, h2, h3]
      exact .plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl
  | ask z =>
    cases hx
    cases hd
    exact ⟨rfl, fun d _ => by
      show (if c = d ∧ false = false then [] else []) ++ [] = _
      split <;> split <;> rfl⟩
  | assert g =>
    have h1 := hr g (.head _)
    cases hx
    cases hd with
    | assert h2 =>
      refine .of (as := []) ?_
      show ByA.Told [Step.clause c (decide ((u.ctl c).reg (ρ g) ≠ 0))] _ _ _ _
      rw [h1, decide_eq_true h2]
      exact .plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl
  | more y on =>
    cases hd with
    | more hd =>
      cases hd with
      | @started s g _ | @notStarted s g _ =>
        cases hx <;> first
          | exact .of (.plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl)
          | (injection he with he _; injection he with _ he; cases he)
      | @join g =>
        have h1 := hr g (.head _)
        cases hx
        refine .of (as := []) ?_
        show ByA.Told [Step.join c ((u.ctl c).reg (ρ g))] _ _ _ _
        rw [h1]
        exact .plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl
      | mark | require | unlock => cases hx; exact .of (.plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl)
      | lock =>
        cases hx with
        | lock => exact .of (.plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl)
        | lockWait => exact (hw' trivial).elim
      | @placed l s w _ h2 =>
        have h1 := (hr w (.head _)).trans h2
        cases hx with
        | allocSFresh =>
          have h : hw.zeroesFresh = false := by assumption
          rw [hz] at h; cases h
        | allocSFail => injection he with he _; injection he with _ he; cases he
        | allocS =>
          refine .of (as := []) ?_
          show ByA.Told [Step.alloc c _ ((u.ctl c).reg (ρ w)) 0 (kindOf 0) l _ (fun _ => some (0, 1)) false _] _ _ _ _
          rw [h1]
          exact ByA.told_room
      | notPlaced =>
        cases hx with
        | allocSFresh =>
          have h : hw.zeroesFresh = false := by assumption
          rw [hz] at h; cases h
        | allocSFail => exact .of (.plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl)
        | allocS => injection he with he _; injection he with _ he; cases he
      | @share l g =>
        have h1 := hr g (.head _)
        have h2 := ho l g (.inl ⟨on, rfl⟩)
        cases hx
        refine .of (as := []) ?_
        show ByA.Told [Step.share c ((u.ctl c).reg (ρ g)) ((u.ctl c).cap (ρ l)) _] _ _ _ _
        rw [h1]
        refine .plain rfl rfl rfl ?_ (fun _ _ _ => rfl) rfl
        show [(3, Nat.pair (R.num g) (if ((u.ctl c).cap (ρ l)).write then 1 else 0))] = _
        rw [h2]
        rfl
      | @give l g =>
        have h1 := hr g (.head _)
        have h2 := ho l g (.inr ⟨on, rfl⟩)
        cases hx
        refine .of (as := []) ?_
        show ByA.Told [Step.grant c ((u.ctl c).reg (ρ g)) ((u.ctl c).cap (ρ l)) none _] _ _ _ _
        rw [h1]
        refine .plain rfl rfl rfl ?_ (fun _ _ _ => rfl) rfl
        show useMark none ++ [(2, Nat.pair (R.num g) (if ((u.ctl c).cap (ρ l)).write then 1 else 0))] = _
        rw [h2]
        rfl
      | pick => cases hx; exact .of .nil

end Gabbro.Core.Lang.M0a.OnS.Script
