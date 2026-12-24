module

public import Core.Lang.M0a.Proofs.Front.Latches

/-
  The first lines of each context, before those of its body: the order of the static variables and the places of the
  locks.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

variable {p : Prog} {k m : KCode} {n : Nat}

theorem alloc_on {l s w : Nat} (h : l ≠ 0) : (Extra.allocL l s w 0 0 l).on = true := by
  rw [Extra.on, Extra.sole, bne_iff_ne.mpr h, Bool.or_true, Bool.and_true]
  rfl

theorem lineOf_app (x : Extra) (k m : KCode) : (lineOf x k).app m = lineOf x (k.app m) := by
  unfold lineOf
  split <;> rfl

theorem requireAll_app (k m : KCode) : ∀ ps : List Nat, (requireAll ps k).app m = requireAll ps (k.app m)
  | [] => rfl
  | p :: ps => (lineOf_app (.require p) _ m).trans (congrArg (lineOf (.require p)) (requireAll_app k m ps))

theorem openLines_app (point : Name → Nat) (k m : KCode) : ∀ (n : Nat) (l : List Static),
    (openLines point n l k).app m = openLines point n l (k.app m)
  | _, [] => rfl
  | n, s :: l => (requireAll_app _ m _).trans (congrArg (fun k => requireAll (s.after.map point) k)
      ((lineOf_app (.mark n) _ m).trans (congrArg (lineOf (.mark n)) (openLines_app point k m (n + 1) l))))

theorem placeAll_app (k m : KCode) : ∀ (ls : List (Nat × Nat)) (d : List Nat),
    (placeAll n ls d k).app m = placeAll n ls d (k.app m)
  | [], _ => rfl
  | (l, v) :: ls, d => by
    rw [placeAll, placeAll, ← placeAll_app k m ls, KCode.app, KCode.app, lineOf_app]
    rfl

theorem pickAll_app (k m : KCode) : ∀ (i : Nat) (ls : List Nat), (pickAll n i ls k).app m = pickAll n i ls (k.app m)
  | _, [] => rfl
  | i, l :: ls => congrArg (fun x : KCode => KCode.set n (.lit i) (.atom (.more (.pick l n) rfl) x))
    (pickAll_app k m (i + 1) ls)

theorem pickLines_app (k m : KCode) (ls : List Nat) : (pickLines n ls k).app m = pickLines n ls (k.app m) := by
  unfold pickLines
  split
  · rfl
  · exact congrArg (KCode.atom _) (pickAll_app _ _ _ _)

/-- The first lines of context `0`. -/
def Prog.mainLead (p : Prog) : KCode := openLines p.point 1 p.statics (placeAll (p.locks.length + 1) p.places [] .done)

/-- The first lines of a context with the body `b` that the entry starts. -/
def Prog.crewLead (p : Prog) (b : Body) : KCode :=
  pickLines (p.locks.length + 1) (p.giftsOf b) (requireAll ((List.range p.statics.length).map (· + 1)) .done)

theorem Prog.code_lead (p : Prog) : p.code = p.mainLead.app (p.linesOf p.number p.main) := by
  rw [Prog.mainLead, openLines_app, placeAll_app]
  rfl

theorem Prog.crewCode_lead (p : Prog) (b : Body) : p.crewCode b = (p.crewLead b).app (p.linesOf (p.crewNumber b) b) :=
    by
  rw [Prog.crewLead, pickLines_app, requireAll_app]
  rfl

end Gabbro.Core.Lang.M0a
