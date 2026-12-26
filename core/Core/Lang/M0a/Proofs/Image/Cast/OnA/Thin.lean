module

public import Core.Lang.M0a.Proofs.Image.Cast.OnA.Same

/-
  The lines of the thin forms, each as a run of machine A: starts and ends of contexts, the points of the order, the
  places of locks that go from one context to another, and locks given back.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.ByA

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {P : Nat → Nat}
  {w a : CSys} {X : Ctx → List Exchange} {L : Ctx → Mid} {σ : Shelf} {d : Ctx} {R : Regs} {B : Nat → Nat}
  {N : List (Nat × Nat)} {x : Extra} {on : x.on = true} {k : KCode} {K : List KCode}
  (hG : G.Ok code decl hw ρ t W)
  (h : At G code decl hw ρ t W P w X L σ d ⟨R, B, N, .atom (.more x on) k, K, false⟩ a)
  (hl : Lawful decl .many d (G.room d) R (.more x on))

include hG h hl

/-- *spawn s c n* that starts context `c`. -/
theorem At.starts {s c n : Nat} (hx : x = .spawn s c n) (hg : ¬ G.AtGate X d) :
    Comes code decl hw a d [] [] [.start (R.num c) true]
    (Lands G code decl hw ρ t W P w X L σ d [.start (R.num c) true] ⟨R.set s 1, B, N, k, K, false⟩) := by
  subst hx
  have h1 := h.num (.tail _ (.head _))
  refine h.same (r := fun _ => some (.spawn d _ n)) hG hl (.inl hg) (.more .started) (fun _ _ => .spawn ..)
    (fun _ => ?_) (fun _ => .plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl) (fun _ => ⟨rfl, rfl, rfl⟩)
    fun _ _ hn hk => ⟨hn, hk, rfl⟩
  show [Exchange.start ((a.ctl d).reg (ρ c)) true] = _
  rw [h1]

/-- *spawn s c n* that the environment refuses. -/
theorem At.startsNot {s c n : Nat} (hx : x = .spawn s c n) (hg : ¬ G.AtGate X d) :
    Comes code decl hw a d [] [] [.start (R.num c) false]
    (Lands G code decl hw ρ t W P w X L σ d [.start (R.num c) false] ⟨R.set s 0, B, N, k, K, false⟩) := by
  subst hx
  have h1 := h.num (.tail _ (.head _))
  refine h.same (r := fun _ => some (.spawnFail d _ n)) hG hl (.inl hg) (.more .notStarted) (fun _ _ => .spawnFail ..)
    (fun _ => ?_) (fun _ => .plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl) (fun _ => ⟨rfl, rfl, rfl⟩)
    fun _ _ hn hk => ⟨hn, hk, rfl⟩
  show [Exchange.start ((a.ctl d).reg (ρ c)) false] = _
  rw [h1]

/-- *join c* once context `c` has ended. -/
theorem At.joins {c : Nat} (hx : x = .join c) (hg : ¬ G.AtGate X d) (he : a.ref.ended (R.num c) = true) :
    Comes code decl hw a d [] [(12, R.num c)] [.wait (R.num c)]
      (Lands G code decl hw ρ t W P w X L σ d [.wait (R.num c)] ⟨R, B, N, k, K, false⟩) := by
  subst hx
  have h1 := h.num (.head _)
  refine h.same (r := fun _ => some (.join d _)) hG hl (.inl hg) (.more .join)
    (fun _ _ => .join _ (by show a.ref.ended ((a.ctl d).reg (ρ c)) = true; rw [h1]; exact he)) (fun _ => ?_)
    (fun _ => ?_) (fun _ => ⟨rfl, rfl, rfl⟩) fun _ _ hn hk => ⟨hn, hk, rfl⟩
  · show [Exchange.wait ((a.ctl d).reg (ρ c))] = _
    rw [h1]
  · show Told [Step.join d ((a.ctl d).reg (ρ c))] _ _ _ _
    rw [h1]
    exact .plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl

/-- *mark n*. -/
theorem At.marks {n : Nat} (hx : x = .mark n) (hg : ¬ G.AtGate X d) : Comes code decl hw a d [] [(8, n)] [.mark n]
    (Lands G code decl hw ρ t W P w X L σ d [.mark n] ⟨R, B, N, k, K, false⟩) := by
  subst hx
  exact h.same (r := fun _ => some (.mark d n)) hG hl (.inl hg) (.more .mark) (fun _ _ => .mark _) (fun _ => rfl)
    (fun _ => .plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl) (fun _ => ⟨rfl, rfl, rfl⟩) fun _ _ hn hk => ⟨hn, hk, rfl⟩

/-- *require n*. -/
theorem At.requires {n : Nat} (hx : x = .require n) (hg : ¬ G.AtGate X d) :
    Comes code decl hw a d [] [(9, n)] [.require n]
    (Lands G code decl hw ρ t W P w X L σ d [.require n] ⟨R, B, N, k, K, false⟩) := by
  subst hx
  exact h.same (r := fun _ => some (.require d n)) hG hl (.inl hg) (.more .require) (fun _ _ => .require _)
    (fun _ => rfl) (fun _ => .plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl) (fun _ => ⟨rfl, rfl, rfl⟩)
    fun _ _ hn hk => ⟨hn, hk, rfl⟩

/-- *share l c*: the place of lock `l` goes to context `c` too. -/
theorem At.shares {l c : Nat} (hx : x = .share l c) (hg : ¬ G.AtGate X d) (hk : R.key l = true) :
    Comes code decl hw a d [] [(3, Nat.pair (R.num c) 1)] [.hand l (R.num c)]
      (Lands G code decl hw ρ t W P w X L σ d [.hand l (R.num c)] ⟨R, B, N, k, K, false⟩) := by
  subst hx
  have h1 := h.num (.tail _ (.head _))
  have h2 := (h.here.carries.locks rfl).opens hk
  refine h.same (r := fun _ => some (.share d _ _ _)) hG hl (.inl hg) (.more (.share hk)) (fun _ _ => .share ..)
    (fun _ => ?_) (fun _ => ?_) (fun _ => ⟨rfl, rfl, rfl⟩) fun _ _ hn hk => ⟨hn, hk, rfl⟩
  · show [Exchange.hand (lockAt a.ref ((a.ctl d).cap (ρ l))) ((a.ctl d).reg (ρ c))] = _
    rw [h2.at_, h1]
  · show Told [Step.share d ((a.ctl d).reg (ρ c)) ((a.ctl d).cap (ρ l)) _] _ _ _ _
    rw [h1]
    refine .plain rfl rfl rfl ?_ (fun _ _ _ => rfl) rfl
    show [(3, Nat.pair (R.num c) (if ((a.ctl d).cap (ρ l)).write then 1 else 0))] = _
    rw [h2.1]
    rfl

/-- *grant l c*: context `c` has the place of lock `l` alone again. -/
theorem At.gives {l c : Nat} (hx : x = .grant l c) (hg : ¬ G.AtGate X d) (hk : R.key l = true) (hm : R.mine l = none)
    (ha : R.arr l = none) : Comes code decl hw a d [] [(2, Nat.pair (R.num c) 1)] [.back l]
      (Lands G code decl hw ρ t W P w X L σ d [.back l] ⟨R.back l, B, N, k, K, false⟩) := by
  subst hx
  have h1 := h.num (.tail _ (.head _))
  have h2 := (h.here.carries.locks rfl).opens hk
  refine h.same (r := fun _ => some (.grant d _ _ none _)) hG hl (.inl hg) (.more (.give hk hm ha))
      (fun _ _ => .grant ..)
    (fun _ => ?_) (fun _ => ?_) (fun _ => ⟨rfl, rfl, rfl⟩) fun g _ hn hk => ⟨hn, ?_, rfl⟩
  · show [Exchange.back (lockAt a.ref ((a.ctl d).cap (ρ l)))] = _
    rw [h2.at_]
  · show Told [Step.grant d ((a.ctl d).reg (ρ c)) ((a.ctl d).cap (ρ l)) none _] _ _ _ _
    rw [h1]
    refine .plain rfl rfl rfl ?_ (fun _ _ _ => rfl) rfl
    show useMark none ++ [(2, Nat.pair (R.num c) (if ((a.ctl d).cap (ρ l)).write then 1 else 0))] = _
    rw [h2.1]
    rfl
  · exact (if_neg fun he : g = l => hn (by rw [he]; exact ha)).symm.trans hk

/-- *pick l i*: the context takes up a handle it was given. -/
theorem At.picks {l i : Nat} (hx : x = .pick l i) (hg : ¬ G.AtGate X d) (h1 : R.given[R.num i]? = some l)
    (h2 : R.key l = false) (h3 : ∀ a, R.arr a = none) : Comes code decl hw a d [] [] []
      (Lands G code decl hw ρ t W P w X L σ d [] ⟨{ R with key := upd R.key l true }, B, N, k, K, false⟩) := by
  subst hx
  exact h.same (r := fun _ => none) hG hl (.inl hg) (.more (.pick h1 h2 h3)) (fun _ _ => .pick ..) (fun _ => rfl)
    (fun _ => .nil) (fun _ => ⟨rfl, rfl, rfl⟩) fun g _ hn _ => absurd (h3 g) hn

/-- *unlock l*. -/
theorem At.unlocks {l : Nat} {v : Option Nat} (hx : x = .unlock l) (hg : ¬ G.AtGate X d) (h1 : R.mine l ≠ none)
    (h2 : R.Leaves l v) (h3 : placeWord a.ref d l = v) : Comes code decl hw a d [] [(5, l)] [.unlock l v]
      (Lands G code decl hw ρ t W P w X L σ d [.unlock l v] ⟨R.gave l v, B, N, k, K, false⟩) := by
  subst hx
  refine h.same (r := fun _ => some (.lockRelease d l)) hG hl (.inl hg) (.more (.unlock h1 h2)) (fun _ _ => .unlock _)
    (fun _ => ?_) (fun _ => .plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl) (fun _ => ⟨rfl, rfl, rfl⟩)
    fun g _ hn hk => ⟨?_, hk, rfl⟩
  · show [Exchange.unlock l (placeWord a.ref d l)] = _
    rw [h3]
  · cases v with
    | none => exact hn
    | some v => exact fun h' => hn (by
        show upd R.arr l none g = none
        rw [upd, h', ite_self])

end Gabbro.Core.Lang.M0a.OnS.ByA
