module

public import Core.Lang.M0a.Proofs.Decls.Contexts
public import Core.Lang.M0a.Proofs.Keep.App

/-
  The body of a context that has places of locks: its last statement is `return`, so its end gives them up.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

variable {p : Prog} {c : Ref.Ctx}

theorem closed_ends : ∀ b : Body, b.closed.ends = true
  | .done | .ret => rfl
  | .letNum _ _ _ _ k | .letLoad _ _ _ _ k | .store _ _ _ k | .free _ k | .setNum _ _ k | .setLoad _ _ _ k
  | .assert _ k | .send _ _ k | .ask _ _ _ k | .alloc _ _ _ _ k | .poll _ _ _ _ _ k | .ite _ _ k | .loop _ _ _ _ k
  | .more _ _ _ _ _ _ k => closed_ends k
  | .alt _ _ _ k => by
    have := closed_ends k
    cases k <;> exact this

theorem closed_takes : ∀ b : Body, b.closed.takes = b.takes
  | .done | .ret => rfl
  | .letNum _ _ _ _ k | .letLoad _ _ _ _ k | .store _ _ _ k | .free _ k | .setNum _ _ k | .setLoad _ _ _ k
  | .assert _ k | .send _ _ k | .ask _ _ _ k => closed_takes k
  | .alloc _ _ _ _ k | .poll _ _ _ _ _ k | .ite _ _ k | .loop _ _ _ _ k | .alt _ _ _ k | .more _ _ _ _ _ _ k =>
    congrArg (_ ++ ·) (closed_takes k)

theorem closed_started : ∀ b : Body, b.closed.started = b.started
  | .done | .ret => rfl
  | .letNum _ _ _ _ k | .letLoad _ _ _ _ k | .store _ _ _ k | .free _ k | .setNum _ _ k | .setLoad _ _ _ k
  | .assert _ k | .send _ _ k | .ask _ _ _ k => closed_started k
  | .alloc _ _ _ _ k | .poll _ _ _ _ _ k | .ite _ _ k | .loop _ _ _ _ k | .alt _ _ _ k | .more _ _ _ _ _ _ k =>
    congrArg (_ ++ ·) (closed_started k)

theorem sealed_takes (l : List (LockDecl × Nat)) (b : Body) : (b.sealed l).takes = b.takes := by
  unfold Body.sealed
  split
  · rfl
  · exact closed_takes b

theorem sealed_started (l : List (LockDecl × Nat)) (b : Body) : (b.sealed l).started = b.started := by
  unfold Body.sealed
  split
  · rfl
  · exact closed_started b

theorem sealed_ends {l : List (LockDecl × Nat)} (b : Body) (h : l ≠ []) : (b.sealed l).ends = true := by
  unfold Body.sealed
  split
  · rename_i hc
    exact (Bool.or_eq_true_iff.mp hc).resolve_left fun hn => h (List.isEmpty_iff.mp hn)
  · exact closed_ends b

theorem started_under (b : Body) : ∀ l : List Static, (Body.under l b).started = b.started
  | [] => rfl
  | _ :: l => started_under b l

theorem takes_under (b : Body) : ∀ l : List Static, (Body.under l b).takes = b.takes
  | [] => rfl
  | _ :: l => takes_under b l

theorem ends_under (b : Body) : ∀ l : List Static, (Body.under l b).ends = b.ends
  | [] => rfl
  | _ :: l => ends_under b l

theorem Prog.main_started (p : Prog) : p.main.started = p.body.started := by
  rw [Prog.main, started_under, sealed_started]

/-- The body of a context that has a lock ends with `return`. -/
theorem Prog.bodyOf_ends (hc : c ∈ p.contexts) (h : (p.numberAt c).locks ≠ []) : (p.bodyOf c).ends = true := by
  rcases p.mem_contexts.mp hc with rfl | ⟨i, b, hb, rfl⟩
  · rw [p.bodyOf_zero, Prog.main, ends_under]
    refine sealed_ends _ fun hn => h ?_
    rw [p.numberAt_zero, Prog.number, hn]
    rfl
  · rw [p.numberAt_started hb] at h
    rw [p.bodyOf_started hb]
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hb)
    dsimp only at h ⊢
    rw [ends_under]
    refine sealed_ends _ fun hn => h ?_
    show (p.heldBy _).map Prod.snd = []
    rw [Prog.heldBy, takes_under, sealed_takes, ← Prog.heldBy, hn]
    rfl

/-- A context that has a lock never comes to the end of its body but by a `return`. -/
theorem Prog.stays {num : Numbers} {s s' : Vals} {tr : List Exchange} (hc : c ∈ p.contexts)
    (h : Run num s (p.bodyOf c) tr (.fin s')) : (p.numberAt c).locks = [] :=
  Classical.byContradiction fun hn => ends_stops h (Prog.bodyOf_ends hc hn)

end Gabbro.Core.Lang.M0a
