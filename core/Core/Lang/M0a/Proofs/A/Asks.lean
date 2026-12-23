module

public import Core.Lang.M0a.Proofs.A.Said
public import Core.Lang.M0a.Proofs.B.Text
public import Core.Lang.M0a.Proofs.Run.Steady

/-
  The channels and questions of a run of an accepted program: every message goes to a declared one.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- The channels and questions of the messages in the exchanges. -/
def sentTo (tr : List Exchange) : List Nat := tr.filterMap fun e => match e with
  | .send c _ => some c
  | _ => none

theorem sentTo_append (t tr : List Exchange) : sentTo (t ++ tr) = sentTo t ++ sentTo tr := List.filterMap_append

theorem sentTo_missed (q : Nat) : ∀ n, sentTo (missed q n) = []
  | 0 => rfl
  | n + 1 => sentTo_missed q n

variable {num : Name → Nat} {s : Vals} {b : Body} {tr : List Exchange} {o : Outcome}

/-- A run sends to the channels and questions of the block only. -/
theorem sent_of_run (h : Run num s b tr o) : ∀ c ∈ sentTo tr, c ∈ b.exchanges.map num := by
  have left : ∀ {a c : List Name} {l : List Exchange}, (∀ x ∈ sentTo l, x ∈ a.map num) →
      ∀ x ∈ sentTo l, x ∈ (a ++ c).map num := fun h x hx => by
    rw [List.map_append]
    exact List.mem_append_left _ (h x hx)
  have right : ∀ {a c : List Name} {l : List Exchange}, (∀ x ∈ sentTo l, x ∈ c.map num) →
      ∀ x ∈ sentTo l, x ∈ (a ++ c).map num := fun h x hx => by
    rw [List.map_append]
    exact List.mem_append_right _ (h x hx)
  have both : ∀ {a : List Name} {t t' : List Exchange}, (∀ x ∈ sentTo t, x ∈ a.map num) →
      (∀ x ∈ sentTo t', x ∈ a.map num) → ∀ x ∈ sentTo (t ++ t'), x ∈ a.map num := fun h h' x hx => by
    rw [sentTo_append] at hx
    exact (List.mem_append.mp hx).elim (h x) (h' x)
  have looks : ∀ {a : List Name} (q n : Nat), ∀ x ∈ sentTo (missed q n), x ∈ a.map num := fun q n x hx => by
    rw [sentTo_missed] at hx
    cases hx
  have done : ∀ {b : Bool} {t : Body} {l : List Exchange},
      (∀ x ∈ sentTo l, x ∈ (if b then t else Body.done).exchanges.map num) → ∀ x ∈ sentTo l, x ∈ t.exchanges.map num :=
    fun {b t l} h x hx => by
      cases b with
      | true => exact h x hx
      | false => cases h x hx
  have part : ∀ {b : Bool} {t e : Body} {l : List Exchange},
      (∀ x ∈ sentTo l, x ∈ (if b then t else e).exchanges.map num) →
      ∀ x ∈ sentTo l, x ∈ (t.exchanges ++ e.exchanges).map num :=
    fun {b t e l} h => by
      cases b with
      | true => exact left h
      | false => exact right h
  induction h with
  | cut | wrong | done | ret => exact fun _ h => by cases h
  | looking => exact looks _ _
  | letNum _ _ ih | letLoad _ _ _ _ ih | assert _ _ ih | setNum _ _ _ ih | setLoad _ _ _ _ _ ih
  | store _ _ _ _ _ ih | free _ _ ih => exact ih
  | send _ _ ih | ask _ _ ih =>
    exact fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ List.mem_cons_self) fun h =>
      List.mem_cons_of_mem _ (ih x h)
  | askSent => exact fun x hx => List.mem_singleton.mp hx ▸ List.mem_cons_self
  | granted _ _ ih => exact right ih
  | refused _ _ _ ih | refusedOn _ _ ih => exact left ih
  | answered _ _ _ _ ih => exact both (looks _ _) (right ih)
  | late _ _ _ ih | lateOn _ _ ih => exact both (looks _ _) (left ih)
  | ite _ _ _ ih1 ih2 => exact both (left (done ih1)) (right ih2)
  | iteStop _ _ _ ih => exact left (done ih)
  | alt _ _ _ ih1 ih2 => exact both (left (part ih1)) (right ih2)
  | altStop _ _ _ ih => exact left (part ih)
  | loopEnd _ _ _ ih => exact right ih
  | loopPass _ _ _ _ _ _ _ _ ih1 ih2 => exact both (left ih1) ih2
  | loopStop _ _ _ _ _ ih | loopWrong _ _ _ _ _ ih => exact left ih
  | started _ ih | waited _ _ ih => exact right ih
  | startRefused _ _ ih | startRefusedOn _ ih => exact left (right ih)

end Gabbro.Core.Lang.M0a
