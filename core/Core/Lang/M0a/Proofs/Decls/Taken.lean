module

public import Core.Lang.M0a.Proofs.Decls.Single
public import Core.Lang.M0a.Proofs.Front.Header
public import Core.Lang.M0a.Proofs.Decls.Program

/-
  An accepted block takes only locks its context may take.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {α β : Type} {P : Prop} {g : Decls} {x : Name}

/-- If the check accepts, `P` holds. -/
def Gives (r : Res α) (P : Prop) : Prop := ∀ a, r = .ok a → P

theorem Gives.first {r : Res α} {f : α → Res β} (h : Gives r P) : Gives (r >>= f) P := fun _ hb => by
  obtain ⟨a, h1, _⟩ := bind_ok hb
  exact h a h1

theorem Gives.step {r : Res α} {f : α → Res β} (h : ∀ a, Gives (f a) P) : Gives (r >>= f) P := fun b hb => by
  obtain ⟨a, _, h2⟩ := bind_ok hb
  exact h a b h2

theorem Gives.error {e : Refusal} : Gives (.error e : Res α) P := fun _ h => nomatch h

theorem Gives.need {c : Bool} {e : Refusal} {f : Unit → Res β} (h : c = true → Gives (f ()) P) :
    Gives (need c e >>= f) P := fun b hb => by
  obtain ⟨a, h1, h2⟩ := bind_ok hb
  exact h (need_ok h1) b h2

theorem done_takes {b : Body} (h : b.isDone = true) : b.takes = [] := by
  cases b with
  | done => rfl
  | _ => exact absurd h nofun

/-- The context may take the lock `x`. -/
def Decls.May (g : Decls) (x : Name) : Prop := ∃ y l, g.locks.find? (fun l => l.1 == x) = some (y, l)

theorem Gives.append {r : Res α} {l m : List Name} {K : Prop} (h : Gives r (x ∈ l → K)) (h' : Gives r (x ∈ m → K)) :
    Gives r (x ∈ l ++ m → K) := fun a ha hx => (List.mem_append.mp hx).elim (h a ha) (h' a ha)

/-- The rest behind a merge: it is empty or checked. -/
theorem gives_rest {b : Body} {q : Place} {ws : List Place} (h : ∀ p, Gives (b.check g p) (x ∈ b.takes → g.May x)) :
    Gives (if b.isDone then (.ok ws : Res (List Place)) else b.check g q) (x ∈ b.takes → g.May x) := by
  cases b with
  | done => exact fun _ _ h => nomatch h
  | _ => exact h q

theorem check_takes : ∀ (b : Body) (p : Place), Gives (b.check g p) (x ∈ b.takes → g.May x) := by
  intro b
  induction b with
  | done | ret => exact fun _ _ _ h => nomatch h
  | letNum _ _ _ _ _ ih | letLoad _ _ _ _ _ ih => exact fun p => .step fun _ => .step fun _ => .step fun _ => ih _
  | setNum _ _ _ ih => exact fun p => .step fun _ => .step fun _ => .step fun _ => ih _
  | setLoad _ _ _ _ ih => exact fun p => .step fun _ => .step fun _ => .step fun _ => .step fun _ => ih _
  | store _ _ _ _ ih =>
    exact fun p => .step fun _ => .step fun _ => .step fun _ => .step fun _ => .step fun _ => ih _
  | alloc _ _ _ _ _ ih ih' =>
    exact fun p => .append (.step fun _ => .step fun _ => .step fun _ => .step fun _ => .first (ih _))
      (.step fun _ => .step fun _ => .step fun _ => .step fun _ => .step fun _ => .step fun _ => .step fun _ => ih' _)
  | free _ _ ih => exact fun p => .step fun _ => ih _
  | send _ _ _ ih => exact fun p => .step fun _ => .step fun _ => .step fun _ => ih _
  | ask _ _ _ _ ih => exact fun p => .step fun _ => .step fun _ => .step fun _ => .step fun _ => ih _
  | poll _ _ _ _ _ _ ih ih' =>
    refine fun p => .append ?_ ?_ <;> unfold Body.check <;> dsimp only <;> split <;> first
    | exact .error
    | exact .step fun _ => .step fun _ => .first (ih _)
    | exact .step fun _ => .step fun _ => .step fun _ => .step fun _ => .step fun _ => ih' _
    | exact .step fun _ => .step fun _ => .step fun _ => .first (ih _)
    | exact .step fun _ => .step fun _ => .step fun _ => .step fun _ => .step fun _ => .step fun _ => ih' _
  | ite _ _ _ ih ih' =>
    exact fun p => .append (.step fun _ => .step fun _ => .first (ih _))
      (.step fun _ => .step fun _ => .step fun _ => .step fun _ => .step fun _ => .step fun _ => gives_rest ih')
  | alt _ t e k ih ih' ih'' =>
    refine fun p => .append (.append (.step fun _ => .step fun _ => .first (ih _))
      (.step fun _ => .step fun _ => .step fun _ => .step fun _ => .step fun _ => .first (ih' _)))
      (.step fun _ => .step fun _ => .step fun ws => .step fun ws => .step fun _ => .step fun vs => .step fun vs => ?_)
    cases ws ++ vs with
    | nil =>
      cases k with
      | done => exact fun _ _ h => nomatch h
      | _ => exact .error
    | cons w r => exact .step fun _ => gives_rest ih''
  | loop _ _ _ _ _ ih ih' =>
    exact fun p => .append (.step fun _ => .step fun _ => .first (ih _))
      (.step fun _ => .step fun _ => .step fun _ => .step fun _ => .step fun _ => .step fun _ => ih' _)
  | assert _ _ ih => exact fun p => .step fun _ => .step fun _ => ih _
  | more f on xs es b e k ihb ih ih' =>
    intro p
    unfold Body.check Body.takes
    split
    · refine .need fun h => ?_
      rw [done_takes (Bool.and_eq_true_iff.mp h).2]
      exact .append (.append (fun _ _ h => nomatch h) (.step fun _ => .step fun _ => .first (ih _)))
        (.step fun _ => .step fun _ => .step fun _ => .step fun _ => .step fun _ => ih' _)
    · refine .need fun h => ?_
      have h := Bool.and_eq_true_iff.mp h
      rw [done_takes h.2, done_takes (Bool.and_eq_true_iff.mp h.1).2]
      refine .append (fun _ _ h => nomatch h) ?_
      dsimp only
      split <;> first
        | exact .error
        | exact .step fun _ => ih' _
        | exact .step fun _ => .step fun _ => ih' _
    · refine .need fun h => ?_
      rw [done_takes (Bool.and_eq_true_iff.mp h).2, List.append_nil]
      split
      · exact .error
      · rename_i y x' o y' l hf
        refine .append (.append (fun _ _ h => ⟨y', l, List.mem_singleton.mp h ▸ hf⟩)
          (.step fun _ => .step fun _ => .step fun _ => .first (ihb _)))
          (.step fun _ => .step fun _ => .step fun _ => .step fun _ => .step fun ws => ?_)
        cases ws with
        | nil => exact .error
        | cons w r => exact .step fun _ => gives_rest ih'
    · exact .error

variable {p : Prog}

/-- A context takes only locks of the program. -/
theorem Prog.Ok.takes_locks (hp : p.Ok) {c : Ctx} (hc : c ∈ p.contexts) {x : Name} (hx : x ∈ (p.bodyOf c).takes) :
    x ∈ p.locks.map LockDecl.name := by
  obtain ⟨_, _, h, _, rfl⟩ := hp.contextChecked hc
  obtain ⟨y, l, h⟩ := check_takes _ _ _ h hx
  obtain ⟨z, hz, he⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
  cases he
  have h1 : z.1.name = x := beq_iff_eq.mp (List.find?_some (p := fun l : Name × Nat => l.1 == x) h)
  rw [← h1]
  refine List.mem_map_of_mem (Prog.latch_decl ?_)
  rw [Prog.heldAt] at hz
  split at hz
  · exact hz
  · exact p.held_sub _ hz

/-- In a program without a lock no context takes one. -/
theorem Prog.Ok.lockless (hp : p.Ok) (hn : p.locks = []) : p.Lockless := by
  have none : ∀ {c : Ctx}, c ∈ p.contexts → (p.bodyOf c).takes = [] := fun hc =>
    List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
      have := hp.takes_locks hc hx
      rw [hn] at this
      cases this
  refine ⟨hn, p.bodyOf_zero ▸ none p.zero_context, fun b hb => ?_⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hb
  exact p.bodyOf_started hi ▸ none (p.mem_contexts.mpr (.inr ⟨i, b, hi, rfl⟩))

theorem Prog.Accepted.lockless (hp : p.Accepted) : p.Lockless := Prog.Ok.lockless hp.toOk hp.no_locks

theorem Prog.Accepted.crewForm (hp : p.Accepted) {pc : Nat} {i : Instr}
    (h : (elaborateText p.text).instr pc = some i) : CrewForm i := hp.lockless.crewForm h

end Gabbro.Core.Lang.M0a
