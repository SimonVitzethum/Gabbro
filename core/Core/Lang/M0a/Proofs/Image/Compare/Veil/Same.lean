module

public import Core.Lang.M0a.Proofs.Image.Compare.Veil.Run

/-
  What two runs side by side have in common: threads, contexts, domains, windows, the answers of the host and what the
  environment does.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {hid : Nat → Bool} {img : SImage} {Γ : Nat → Level} {os : Os} {hw : SHw} {c : OsContract} {ℓ : Nat}
  {tr tr' : STrace} {Z : Prop}

/-- A run of an image with levels and one beside it. -/
structure Both (img : SImage) (os : Os) (hw : SHw) (ℓ : Nat) (Z : Prop) (hid : Nat → Bool) (Γ : Nat → Level)
    (tr tr' : STrace) : Prop where
  veil : Veil img hid Γ
  io : img.io = blindContract.io
  pair : Paired img ℓ Z hid Γ tr tr'
  steps : ∃ u f, SRun img os hw u tr f
  known : ∀ p ∈ tr, Known Γ p.1
  veiled : Veiled img ℓ hid Γ tr

theorem filterMap_forall₂ {α β : Type} {R : α → α → Prop} {l l' : List α} (h : List.Forall₂ R l l') {f : α → Option β}
    (hf : ∀ a b, R a b → f b = f a) : l'.filterMap f = l.filterMap f := by
  induction h with
  | nil => rfl
  | cons h1 _ ih => rw [List.filterMap_cons, List.filterMap_cons, hf _ _ h1, ih]

theorem Paired.length (h : Paired img ℓ Z hid Γ tr tr') : tr'.length = tr.length := h.length_eq.symm

theorem Beside.thread {e e' : SEv} (h : Beside img ℓ Z hid e e') : e'.thread = e.thread := by
  cases h <;> rfl

theorem Paired.thread_eq (h : Paired img ℓ Z hid Γ tr tr') (i : Nat) : tr'.thread i = tr.thread i := by
  unfold STrace.thread
  rcases h.at_ i with ⟨h1, h2⟩ | ⟨s, e, s', e', h1, h2, -, h3⟩
  · rw [h1, h2]
  · rw [h1, h2]
    cases h3 <;> rfl

theorem Paired.schedule (h : Paired img ℓ Z hid Γ tr tr') :
    tr'.map (fun p => p.2.thread) = tr.map (fun p => p.2.thread) := by
  induction h with
  | nil => rfl
  | cons h1 _ ih => rw [List.map_cons, List.map_cons, ih, h1.2.thread]

/-- The time of a step. -/
def STrace.timeAt (tr : STrace) (i : Nat) : Nat :=
  ((List.range i).filter fun m => (tr[m]?.bind (·.2.thread)).isSome || (tr.thread m).isSome).length

theorem Paired.time (h : Paired img ℓ Z hid Γ tr tr') (i : Nat) : tr'.timeAt i = tr.timeAt i := by
  unfold STrace.timeAt
  refine congrArg List.length (List.filter_congr fun m _ => ?_)
  rw [h.thread_eq m]
  rcases h.at_ m with ⟨h1, h2⟩ | ⟨s, e, s', e', h1, h2, -, h3⟩
  · rw [h1, h2]
  · rw [h1, h2, Option.bind_some, Option.bind_some, h3.thread]

theorem Paired.ctx (h : Paired img ℓ Z hid Γ tr tr') (i k : Nat) : tr'.ctx img i k = tr.ctx img i k := by
  unfold STrace.ctx STrace.threadAt
  rcases h.at_ i with ⟨h1, h2⟩ | ⟨s, e, s', e', h1, h2, h3, -⟩
  · rw [h1, h2]
  · rw [h1, h2, Option.bind_some, Option.bind_some]
    have h4 := h3.threads k
    dsimp only
    revert h4
    cases s.threads k <;> cases s'.threads k <;> intro h4
    · rfl
    · cases h4
    · cases h4
    · cases h4 with
      | some h4 => exact congrArg img.decl.ctxOf h4.entry.symm

/-- The mark of a step is the same beside; what it reads from registers may differ. -/
theorem Paired.op (h : Paired img ℓ Z hid Γ tr tr') (i : Nat) : (tr.op img i = none ∧ tr'.op img i = none) ∨
    ∃ (o : SOp) (t t' : Thread), tr.op img i = some (o.read t) ∧ tr'.op img i = some (o.read t') := by
  unfold STrace.op
  rcases h.at_ i with ⟨h1, h2⟩ | ⟨s, e, s', e', h1, h2, h3, h4⟩
  · rw [h1, h2]; exact .inl ⟨rfl, rfl⟩
  rw [h1, h2]
  have line : ∀ k, ((s.threads k).bind (fun t => (img.ann t.rip).map fun o => o.read t) = none ∧
      (s'.threads k).bind (fun t => (img.ann t.rip).map fun o => o.read t) = none) ∨
      ∃ (o : SOp) (t t' : Thread), (s.threads k).bind (fun t => (img.ann t.rip).map fun o => o.read t) =
        some (o.read t) ∧ (s'.threads k).bind (fun t => (img.ann t.rip).map fun o => o.read t) = some (o.read t') := by
    intro k
    have h5 := h3.threads k
    revert h5
    cases s.threads k <;> cases s'.threads k <;> intro h5
    · exact .inl ⟨rfl, rfl⟩
    · cases h5
    · cases h5
    · cases h5 with
      | some h5 =>
        rename_i t t'
        rw [Option.bind_some, Option.bind_some, ← h5.rip]
        cases img.ann t.rip with
        | none => exact .inl ⟨rfl, rfl⟩
        | some o => exact .inr ⟨o, t, t', rfl, rfl⟩
  cases h4 with
  | same e _ =>
    cases e with
    | exec k rip =>
      dsimp only
      cases img.ann rip with
      | none => exact .inl ⟨rfl, rfl⟩
      | some o =>
        rw [Option.bind_some, Option.bind_some]
        have h5 := h3.threads k
        revert h5
        cases s.threads k <;> cases s'.threads k <;> intro h5
        · exact .inl ⟨rfl, rfl⟩
        · cases h5
        · cases h5
        · exact .inr ⟨o, _, _, rfl, rfl⟩
    | intr k | miss k | call k => exact line k
    | _ => exact .inl ⟨rfl, rfl⟩
  | call k => exact line k
  | _ => exact .inl ⟨rfl, rfl⟩

theorem Paired.released (h : Paired img ℓ Z hid Γ tr tr') (i : Nat) :
    tr'.op img i = some .released ↔ tr.op img i = some .released := by
  rcases h.op i with ⟨h1, h2⟩ | ⟨o, t, t', h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    cases o <;> exact ⟨fun h => by cases h <;> rfl, fun h => by cases h <;> rfl⟩

theorem foldl_range_congr {α : Type} {f g : α → Nat → α} (h : ∀ a j, f a j = g a j) (a : α) (n : Nat) :
    (List.range n).foldl f a = (List.range n).foldl g a := by
  rw [show f = g from funext fun a => funext fun j => h a j]

theorem Paired.domain (h : Paired img ℓ Z hid Γ tr tr') (k i : Nat) : tr'.domainAt img k i = tr.domainAt img k i := by
  unfold STrace.domainAt
  rw [h.ctx i k]
  refine congrArg (fun a : Option Nat => a.orElse _) (foldl_range_congr (fun acc j => ?_) _ _)
  rw [h.thread_eq j]
  have h5 : ∀ {a b : Option Nat}, a = b → (match tr'[j]? with
      | some (_, SEv.crash) => none
      | some (_, SEv.crashWarm) => none
      | _ => a) = match tr[j]? with
      | some (_, SEv.crash) => none
      | some (_, SEv.crashWarm) => none
      | _ => b := by
    rintro a _ rfl
    rcases h.at_ j with ⟨h1, h2⟩ | ⟨s, e, s', e', h1, h2, -, h4⟩
    · rw [h1, h2]
    · rw [h1, h2]
      cases h4 with
      | same e => cases e <;> rfl
      | _ => rfl
  refine h5 ?_
  split
  · rcases h.op j with ⟨h1, h2⟩ | ⟨o, t, t', h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]
      cases o <;> rfl
  · rfl

theorem Paired.shared (h : Paired img ℓ Z hid Γ tr tr') (hio : img.io = blindContract.io) (i : Nat) :
    sharedView img ℓ tr' i = sharedView img ℓ tr i := by
  unfold sharedView
  refine congrArg _ (foldl_range_congr (fun acc j => ?_) _ _)
  rcases h.at_ j with ⟨h1, h2⟩ | ⟨s, e, s', e', h1, h2, -, h4⟩
  · rw [h1, h2]
  · rw [h1, h2]
    cases h4 with
    | same e a => cases e <;> first | rfl | exact a.elim
    | call _ a =>
      dsimp only
      rw [(a.io hio).1, (a.io hio).2.1]
    | _ => rfl

end Gabbro.Core.S
