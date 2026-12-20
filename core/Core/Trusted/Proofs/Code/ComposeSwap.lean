module

public import Core.Trusted.Runs.Compose
public import Core.Trusted.Proofs.Code.ProbRefutable

/-
  The swapping wire of the composition leg (moved from `ComposeNonVacuous`): without the
  `authenticLink` row the buffer may deliver linked messages out of order.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Code: send question `0`, set register `0` to `1`, send again (now question `1`). -/
def swapCode : Code :=
  { instr := fun pc => if pc = 0 then some (.send 0 1 0 0 false none)
      else if pc = 1 then some (.const 0 1)
      else if pc = 2 then some (.send 0 1 0 0 false none) else none, entry := fun _ => 0 }

/-- A start state of `swapCode` with context `0` running and none ended. -/
def swapState : CSys :=
  { ref := { State.empty (fun _ => 0) with started := fun _ => true },
    ctl := fun c => Ctl.init swapCode c, uarch := fun _ => 0, timeline := [] }

/-- Without the `authenticLink` row the wire may deliver linked messages out of order: given the
    two sends (questions `0`, then `1`, payloads `0`, then `1`) and the peer's two receives in the
    swapped order, the buffer run realising them is a system run whose delivered sequence does not
    walk the session the sends were made in. -/
theorem swapWire_refutable {codes : Nat → Code} {decls : Nat → Decl} {hws : Nat → Hw}
    {u0 : Nat → CSys} (hauth : ∀ k, (hws k).authenticLink = false)
    (hchain : ∃ v1 v2 v3 v4 d0 c0 w0 d1 c1 w1 d2 c2 w2 d3 c3 w3,
      CStep (codes 0) (decls 0) (hws 0) (u0 0)
        (some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d0 c0 w0 false)) v1 ∧
      CStep (codes 0) (decls 0) (hws 0) v1
        (some (.act 0 none false d1 c1 w1 true)) v2 ∧
      CStep (codes 0) (decls 0) (hws 0) v2
        (some (.act 0 none false d2 c2 w2 true)) v3 ∧
      CStep (codes 0) (decls 0) (hws 0) v3
        (some (.act 0 (some (.send 0 ⟨1, 0, 1⟩ 0 false none)) true d3 c3 w3 false)) v4)
    (hrecv : ∃ r1 r2, CStep (codes 1) (decls 1) (hws 1) (u0 1)
        (some (.env (.recv 0 ⟨0, 0, 1⟩))) r1 ∧
      CStep (codes 1) (decls 1) (hws 1) r1
        (some (.env (.recv 0 ⟨0, 0, 0⟩))) r2 ∧ r1.ref.ended 0 = false)
    (hend0 : (u0 1).ref.ended 0 = false)
    (hqlab : (decls 1).qlabel 0 = 0) :
    ∃ (state : Nat → (Nat → CSys) × Buffer) (label : Nat → Nat → Option CEv),
      (∀ t, SysStep codes decls hws 2 [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] (state t) (label t)
        (state (t + 1))) ∧
      label 4 1 = some (.env (.recv 0 ⟨0, 0, 1⟩)) ∧
      label 5 1 = some (.env (.recv 0 ⟨0, 0, 0⟩)) ∧
      walksSession [(0, false, 0, 1), (1, false, 1, 0)] 0 [(false, 1), (false, 0)] = false := by
  obtain ⟨v1, v2, v3, v4, d0, c0, w0, d1, c1, w1, d2, c2, w2, d3, c3, w3,
    hv1, hv2, hv3, hv4⟩ := hchain
  obtain ⟨r1, r2, hr1, hr2, hr1en⟩ := hrecv
  refine ⟨fun t => if t = 0 then (u0, [])
      else if t = 1 then (upd u0 0 v1, [(0, 1, 0, ⟨0, 0, 0⟩)])
      else if t = 2 then (upd (upd u0 0 v1) 0 v2, [(0, 1, 0, ⟨0, 0, 0⟩)])
      else if t = 3 then (upd (upd (upd u0 0 v1) 0 v2) 0 v3, [(0, 1, 0, ⟨0, 0, 0⟩)])
      else if t = 4 then (upd (upd (upd (upd u0 0 v1) 0 v2) 0 v3) 0 v4,
        [(0, 1, 0, ⟨0, 0, 0⟩), (0, 1, 0, ⟨0, 0, 1⟩)])
      else if t = 5 then (upd (upd (upd (upd (upd u0 0 v1) 0 v2) 0 v3) 0 v4) 1 r1,
        [(0, 1, 0, ⟨0, 0, 0⟩)])
      else (upd (upd (upd (upd (upd (upd u0 0 v1) 0 v2) 0 v3) 0 v4) 1 r1) 1 r2, []),
    fun t => if t = 0 then only 0 (some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d0 c0 w0 false))
      else if t = 1 then only 0 (some (.act 0 none false d1 c1 w1 true))
      else if t = 2 then only 0 (some (.act 0 none false d2 c2 w2 true))
      else if t = 3 then only 0 (some (.act 0 (some (.send 0 ⟨1, 0, 1⟩ 0 false none)) true d3 c3 w3 false))
      else if t = 4 then only 1 (some (.env (.recv 0 { qid := 0, label := (decls 1).qlabel 0, payload := 1 })))
      else if t = 5 then only 1 (some (.env (.recv 0 { qid := 0, label := (decls 1).qlabel 0, payload := 0 })))
      else fun _ => none,
    ?_, by simp only [show ¬ ((4 : Nat) = 0) by decide, show ¬ ((4 : Nat) = 1) by decide,
        show ¬ ((4 : Nat) = 2) by decide, show ¬ ((4 : Nat) = 3) by decide, only, ↓reduceIte, hqlab],
      by simp only [show ¬ ((5 : Nat) = 0) by decide, show ¬ ((5 : Nat) = 1) by decide,
        show ¬ ((5 : Nat) = 2) by decide, show ¬ ((5 : Nat) = 3) by decide,
        show ¬ ((5 : Nat) = 4) by decide, only, ↓reduceIte, hqlab], rfl⟩
  intro t
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ 6 ≤ t) with
    rfl | rfl | rfl | rfl | rfl | rfl | ht6
  · simp only []
    refine SysStep.sendIns (by decide) (by decide) hv1 ?_
    exact rfl
  · simp only []
    refine SysStep.solo (by decide) hv2 ?_ ?_
    · rfl
    · intro h
      exact (Bool.false_ne_true ((hauth 0).symm.trans h)).elim
  · simp only []
    refine SysStep.solo (by decide) hv3 ?_ ?_
    · rfl
    · intro h
      exact (Bool.false_ne_true ((hauth 0).symm.trans h)).elim
  · simp only []
    refine SysStep.sendIns (by decide) (by decide) hv4 ?_
    exact rfl
  · simp only [show ¬ ((4 : Nat) = 0) by decide, show ¬ ((4 : Nat) = 1) by decide,
      show ¬ ((4 : Nat) = 2) by decide, show ¬ ((4 : Nat) = 3) by decide,
      show ¬ ((4 + 1 : Nat) = 0) by decide, show ¬ ((4 + 1 : Nat) = 1) by decide,
      show ¬ ((4 + 1 : Nat) = 2) by decide, show ¬ ((4 + 1 : Nat) = 3) by decide,
      show ¬ ((4 + 1 : Nat) = 4) by decide, ↓reduceIte]
    apply SysStep.deliverBuf (k := 0) (j := 1) (c := 0) (m := ⟨0, 0, 1⟩)
    · decide
    · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
    · rfl
    · intro h
      exact (Bool.false_ne_true ((hauth 1).symm.trans h)).elim
    · exact hend0
    · simp only [] at hr1 ⊢
      rw [hqlab]
      exact hr1
  · simp only [show ¬ ((5 : Nat) = 0) by decide, show ¬ ((5 : Nat) = 1) by decide,
      show ¬ ((5 : Nat) = 2) by decide, show ¬ ((5 : Nat) = 3) by decide,
      show ¬ ((5 : Nat) = 4) by decide, show ¬ ((5 + 1 : Nat) = 0) by decide,
      show ¬ ((5 + 1 : Nat) = 1) by decide, show ¬ ((5 + 1 : Nat) = 2) by decide,
      show ¬ ((5 + 1 : Nat) = 3) by decide, show ¬ ((5 + 1 : Nat) = 4) by decide,
      show ¬ ((5 + 1 : Nat) = 5) by decide, ↓reduceIte]
    apply SysStep.deliverBuf (k := 0) (j := 1) (c := 0) (m := ⟨0, 0, 0⟩)
    · decide
    · exact List.mem_singleton_self _
    · rfl
    · intro h
      exact (Bool.false_ne_true ((hauth 1).symm.trans h)).elim
    · exact hr1en
    · simp only [] at hr2 ⊢
      rw [hqlab]
      exact hr2
  · simp only [show ¬ ((t : Nat) = 0) by omega, show ¬ ((t : Nat) = 1) by omega,
      show ¬ ((t : Nat) = 2) by omega, show ¬ ((t : Nat) = 3) by omega,
      show ¬ ((t : Nat) = 4) by omega, show ¬ ((t : Nat) = 5) by omega,
      show ¬ ((t + 1 : Nat) = 0) by omega, show ¬ ((t + 1 : Nat) = 1) by omega,
      show ¬ ((t + 1 : Nat) = 2) by omega, show ¬ ((t + 1 : Nat) = 3) by omega,
      show ¬ ((t + 1 : Nat) = 4) by omega, show ¬ ((t + 1 : Nat) = 5) by omega, ↓reduceIte]
    exact SysStep.wait

end Gabbro.Core.Ref
