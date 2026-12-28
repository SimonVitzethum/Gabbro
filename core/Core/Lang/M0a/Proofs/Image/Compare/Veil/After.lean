module

public import Core.Lang.M0a.Proofs.Image.Compare.Veil.Spec

/-
  The states behind a system call and behind the one beside it.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {hid : Nat → Bool} {img : SImage} {Γ : Nat → Level} {os : Os} {hw : SHw} {c : OsContract} {ℓ : Nat}
  {Z : Prop}

/-- Whether a call makes the buffered stores of its thread reach memory. -/
def drainsAt (os : Os) (n : Nat) (args : List Nat) (r : Nat) : Bool :=
  (os.maps n args r).isSome || ((os.unmaps n args).isSome && r == 0)

/-- What a call leaves mapped. -/
def mappedAt (os : Os) (n : Nat) (args : List Nat) (r : Nat) (m : List (Nat × Nat)) : List (Nat × Nat) :=
  match os.maps n args r with
  | some (a, len) => (a, len) :: m
  | none => ((os.unmaps n args).filter fun _ => r = 0 ∧ os.leavesMapped n args = false).elim m m.erase

/-- Two threads one call apart: what they hold behind it. -/
def calledThread (os : Os) (hw : SHw) (t : Thread) (r : Nat) (b : Bool) : Thread :=
  { ((({ t with reg := fun q => word (os.callRegs (t.reg .rax) t.args t.reg t.flags q),
                flags := os.callFlags (t.reg .rax) t.args t.reg t.flags } : Thread).set .rax r).set .rcx
      (hw.retAddr (t.rip + 1))).set .r11 (hw.rflags t.flags) |>.next with
    buf := (if b = true then [] else t.buf ++ wordPendings []), done := os.exits (t.reg .rax), blocked := false }

theorem Mirror.behind {s s' : SState} (h : Mirror img ℓ hid Γ s s') {k r r' : Nat} {t t' : Thread}
    {ans : HostHist → Nat → List Nat → Bytes → List (Nat × Nat) → Nat → List Pending → Prop}
    {sp : HostHist → Nat → List Nat → Option (Nat × Nat)}
    (ht : Twin hid Γ t t') (e0 : t'.reg .rax = t.reg .rax)
    (hM : ∀ m, mappedAt os (t.reg .rax) t'.args r' m = mappedAt os (t.reg .rax) t.args r m)
    (hR : os.maps (t.reg .rax) t'.args r' = os.maps (t.reg .rax) t.args r)
    (hD : drainsAt os (t.reg .rax) t'.args r' = drainsAt os (t.reg .rax) t.args r)
    (hS : sp s'.hist (t.reg .rax) t'.args = os.spawn s.hist (t.reg .rax) t.args)
    (hT : os.stops (t.reg .rax) t'.args = os.stops (t.reg .rax) t.args)
    (hc : ∀ e q, os.spawn s.hist (t.reg .rax) t.args = some (e, q) → t'.args = t.args ∧ (Γ e).flags = false ∧
      ∀ q, (Γ e).val q = none ∧ ((Γ e).pub q = true → q = .rsp))
    (hu : ∀ b, Twin hid Γ (calledThread os hw t r b) (calledThread os hw t' r' b))
    (hh : AlikeEntry img ℓ (k, t.reg .rax, t.args, r, []) (k, t.reg .rax, t'.args, r', [])) :
    Mirror img ℓ hid Γ (callState os hw s k t r [])
      (callState { os with answer := ans, spawn := sp } hw s' k t' r' []) := by
  have hb : (drainsAt os (t.reg .rax) t'.args r' = true) = (drainsAt os (t.reg .rax) t.args r = true) := by rw [hD]
  constructor
  · intro j
    show Option.Rel _ (if j = k then some (calledThread os hw t r (drainsAt os (t.reg .rax) t.args r))
        else match os.spawn s.hist (t.reg .rax) t.args with
          | some (entry, sp) => if (s.threads j).isNone ∧ (∀ j', j' < j → (s.threads j').isSome) then
              some ⟨entry, fun q => if q = .rsp then word sp else
                word (os.spawnRegs (t.reg .rax) t.args t.reg t.flags q),
                os.spawnFlags (t.reg .rax) t.args t.reg t.flags, [], false, (entry, t.args.getD 2 0), false⟩
            else s.threads j
          | none => s.threads j)
      (if j = k then some (calledThread os hw t' r' (drainsAt os (t'.reg .rax) t'.args r'))
        else match sp s'.hist (t'.reg .rax) t'.args with
          | some (entry, q') => if (s'.threads j).isNone ∧ (∀ j', j' < j → (s'.threads j').isSome) then
              some ⟨entry, fun q => if q = .rsp then word q' else
                word (os.spawnRegs (t'.reg .rax) t'.args t'.reg t'.flags q),
                os.spawnFlags (t'.reg .rax) t'.args t'.reg t'.flags, [], false, (entry, t'.args.getD 2 0), false⟩
            else s'.threads j
          | none => s'.threads j)
    rw [e0, hS, hD]
    split
    · exact .some (hu _)
    · split
      · rename_i e sp h1
        obtain ⟨h2, h3, h4⟩ := hc _ _ h1
        have h5 : ((s.threads j).isNone ∧ ∀ j', j' < j → (s.threads j').isSome) =
            ((s'.threads j).isNone ∧ ∀ j', j' < j → (s'.threads j').isSome) := by
          rw [h.threads.isNone j]
          simp only [h.threads.isSome]
        by_cases h6 : (s'.threads j).isNone ∧ ∀ j', j' < j → (s'.threads j').isSome
        · rw [if_pos h6, if_pos (h5 ▸ h6)]
          refine .some ⟨rfl, rfl, rfl, by rw [h2], .nil, fun _ =>
            ⟨rfl, fun q h7 => ?_, fun h7 => ?_, fun q v h7 => ?_, .nil⟩⟩
          · cases (h4 q).2 h7
            rfl
          · exact (Bool.false_ne_true (h3.symm.trans h7)).elim
          · exact nomatch (h4 q).1.symm.trans h7
        · rw [if_neg h6, if_neg (h5 ▸ h6)]
          exact h.threads j
      · exact h.threads j
  · have h1 : SameMem hid (if drainsAt os (t.reg .rax) t.args r = true then
          (let d1 := drainAll k t.buf s.mem s.stale; drainAll k [] d1.1 d1.2) else (s.mem, s.stale)).1
        (if drainsAt os (t'.reg .rax) t'.args r' = true then
          (let d1 := drainAll k t'.buf s'.mem s'.stale; drainAll k [] d1.1 d1.2) else (s'.mem, s'.stale)).1 := by
      rw [e0, hD]
      split
      · exact SamePending.applyAll ht.buf h.mem _ _ _ _
      · exact h.mem
    have key : ∀ (x x' : Option (Nat × Nat)), x' = x → ∀ {n n' : Bytes}, SameMem hid n n' →
        SameMem hid (match x with
          | some (a, len) => fun y => if a ≤ y ∧ y < a + len ∧ os.persistent y = false ∧ os.zeroesMaps = true then 0
              else n y
          | none => n)
        (match x' with
          | some (a, len) => fun y => if a ≤ y ∧ y < a + len ∧ os.persistent y = false ∧ os.zeroesMaps = true then 0
              else n' y
          | none => n') := by
      intro x x' hx n n' hn
      subst hx
      cases x' with
      | none => exact hn
      | some p => exact SameMem.pick (m := fun _ => 0) (m' := fun _ => 0) (fun _ _ => rfl) hn _
    exact key (os.maps (t.reg .rax) t.args r) (os.maps (t'.reg .rax) t'.args r') (by rw [e0, hR]) h1
  · exact h.durable
  · exact h.starts
  · exact h.quot
  · exact h.flushing
  · show mappedAt os (t.reg .rax) t.args r s.mapped = mappedAt os (t'.reg .rax) t'.args r' s'.mapped
    rw [e0, hM, h.mapped]
  · show s.offer.erase (k, t.reg .rax) = s'.offer.erase (k, t'.reg .rax)
    rw [e0, h.offer]
  · refine List.rel_append h.hist (.cons ?_ .nil)
    rw [e0]
    exact hh
  · have h1 : ∀ j, ((s.threads j).bind fun u => if u.done then none else some (j, u)).map Prod.fst =
        ((s'.threads j).bind fun u => if u.done then none else some (j, u)).map Prod.fst := by
      intro j
      have h2 := h.threads j
      revert h2
      cases s.threads j <;> cases s'.threads j <;> intro h2
      · rfl
      · cases h2
      · cases h2
      · cases h2 with
        | some h2 =>
          dsimp only [Option.bind_some]
          rw [h2.done]
          split <;> rfl
    have h3 : (s.stopped os k t).map Prod.fst = (s'.stopped os k t').map Prod.fst := by
      unfold SState.stopped
      rw [e0, hT, h.stopping]
      split
      · split
        · rfl
        · split
          · rfl
          · exact h1 _
      · rfl
    show (match s.stopped os k t with
        | some (j, _) => (j, k) :: s.stopping
        | none => s.stopping) = match s'.stopped os k t' with
        | some (j, _) => (j, k) :: s'.stopping
        | none => s'.stopping
    rw [h.stopping]
    revert h3
    cases s.stopped os k t <;> cases s'.stopped os k t' <;> intro h3
    · rfl
    · cases h3
    · cases h3
    · exact congrArg (fun j => (j, k) :: s'.stopping) (Option.some.inj h3)
  · exact h.aliases

end Gabbro.Core.S
