module

public import Core.Lang.M0a.Proofs.Image.Compare.Veil.Known
public import Core.Lang.M0a.Proofs.Image.Compare.Kept

/-
  Two states of an image with levels that differ in secrets alone: one of a run, the other of the run beside it that is
  given zero for every secret.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {hid : Nat → Bool} {img : SImage} {Γ : Nat → Level} {os : Os} {hw : SHw} {c : OsContract} {ℓ : Nat}

/-- Two threads at the same place that differ, while they run, only in what is not public there. -/
structure Twin (hid : Nat → Bool) (Γ : Nat → Level) (t t' : Thread) : Prop where
  rip : t.rip = t'.rip
  done : t.done = t'.done
  blocked : t.blocked = t'.blocked
  entry : t.entry = t'.entry
  buf : List.Forall₂ (SamePending hid) t.buf t'.buf
  alive : t.done = false → Alike hid (Γ t.rip) t t'

/-- The same threads, each beside its twin. -/
def Twins (hid : Nat → Bool) (Γ : Nat → Level) (f f' : Nat → Option Thread) : Prop :=
  ∀ k, Option.Rel (Twin hid Γ) (f k) (f' k)

/-- Two states that differ in secrets alone. -/
structure Mirror (img : SImage) (ℓ : Nat) (hid : Nat → Bool) (Γ : Nat → Level) (s s' : SState) : Prop where
  threads : Twins hid Γ s.threads s'.threads
  mem : SameMem hid s.mem s'.mem
  durable : SameMem hid s.durable s'.durable
  starts : s.starts = s'.starts
  quot : s.quot = s'.quot
  flushing : s.flushing = s'.flushing
  mapped : s.mapped = s'.mapped
  offer : s.offer = s'.offer
  hist : List.Forall₂ (AlikeEntry img ℓ) s.hist s'.hist
  stopping : s.stopping = s'.stopping
  aliases : s.aliases = s'.aliases

theorem Twin.symm {t t' : Thread} (h : Twin hid Γ t t') : Twin hid Γ t' t :=
  ⟨h.rip.symm, h.done.symm, h.blocked.symm, h.entry.symm, h.buf.flip.imp fun _ _ h => h.symm,
    fun h1 => h.rip ▸ (h.alive (h.done.trans h1)).symm⟩

theorem Twins.at_ {f f' : Nat → Option Thread} (h : Twins hid Γ f f') {k : Nat} {t : Thread} (h1 : f k = some t) :
    ∃ t', f' k = some t' ∧ Twin hid Γ t t' := by
  have h2 := h k
  rw [h1] at h2
  revert h2
  cases f' k with
  | none => exact nofun
  | some t' => exact fun h2 => ⟨t', rfl, match h2 with | .some h2 => h2⟩

theorem Twins.isSome {f f' : Nat → Option Thread} (h : Twins hid Γ f f') (k : Nat) :
    (f k).isSome = (f' k).isSome := by
  have h2 := h k
  revert h2
  cases f k <;> cases f' k <;> first | exact fun _ => rfl | exact nofun

theorem Twins.isNone {f f' : Nat → Option Thread} (h : Twins hid Γ f f') (k : Nat) :
    (f k).isNone = (f' k).isNone := by
  have h2 := h k
  revert h2
  cases f k <;> cases f' k <;> first | exact fun _ => rfl | exact nofun

theorem Twins.symm {f f' : Nat → Option Thread} (h : Twins hid Γ f f') : Twins hid Γ f' f := by
  intro k
  have h2 := h k
  revert h2
  cases f k <;> cases f' k <;> first | exact fun _ => .none | (intro h2; cases h2; done) |
    exact fun h2 => match h2 with | .some h2 => .some h2.symm

theorem Twins.put {f f' : Nat → Option Thread} (h : Twins hid Γ f f') {k : Nat} {u u' : Thread}
    (hu : Twin hid Γ u u') : Twins hid Γ (fun j => if j = k then some u else f j)
      (fun j => if j = k then some u' else f' j) := by
  intro j
  dsimp only
  split
  · exact .some hu
  · exact h j

/-- All threads end at once: the program stops. -/
theorem Twins.ended {f f' : Nat → Option Thread} (h : Twins hid Γ f f') (k : Nat) :
    Twins hid Γ (fun j => (f j).map fun u => { u with
      done := true, buf := if j = k then [] else u.buf, reg := fun _ => 0, flags := cmpFlags 0 0 })
      (fun j => (f' j).map fun u => { u with
        done := true, buf := if j = k then [] else u.buf, reg := fun _ => 0, flags := cmpFlags 0 0 }) := by
  intro j
  dsimp only
  have h2 := h j
  revert h2
  cases f j <;> cases f' j <;> first | exact fun _ => .none | (intro h2; cases h2; done) |
    (intro h2
     cases h2 with
     | some h2 =>
      refine .some ⟨h2.rip, rfl, h2.blocked, h2.entry, ?_, nofun⟩
      dsimp only
      split
      · exact .nil
      · exact h2.buf)

theorem SamePending.applyAll {l l' : List Pending} (h : List.Forall₂ (SamePending hid) l l') {m m' : Bytes}
    (hm : SameMem hid m m') (j j' : Nat) (st st' : List (Option Nat × Nat × Nat × List Nat)) :
    SameMem hid (drainAll j l m st).1 (drainAll j' l' m' st').1 := by
  have fst : ∀ (i : Nat) (bs : List Pending) (m : Bytes) st, (drainAll i bs m st).1 =
      bs.foldl (fun m p => p.apply m) m := by
    intro i bs
    induction bs with
    | nil => exact fun _ _ => rfl
    | cons p bs ih => exact fun m st => ih _ _
  rw [fst, fst]
  exact SameMem.fold h hm

/-- The states of the thread table where one thread moves on. -/
theorem Mirror.move {s s' u u' : SState} (h : Mirror img ℓ hid Γ s s') {k : Nat} {v v' : Thread}
    (hv : Twin hid Γ v v') (ht : u.threads = fun j => if j = k then some v else s.threads j)
    (ht' : u'.threads = fun j => if j = k then some v' else s'.threads j) : Twins hid Γ u.threads u'.threads := by
  rw [ht, ht']
  exact h.threads.put hv

/-- An instruction leaves a thread what it is. -/
theorem Exec.stays {i : SInstr} {t u : Thread} {m n : Bytes} {start : Nat} (h : Exec hw start m t i u n) :
    u.done = t.done ∧ u.blocked = t.blocked ∧ u.entry = t.entry := by
  cases h with
  | locked l => cases l <;> exact ⟨rfl, rfl, rfl⟩
  | _ => exact ⟨rfl, rfl, rfl⟩

theorem SameMem.set {m m' : Bytes} (h : SameMem hid m m') (a v : Nat) : SameMem hid (setByte m a v) (setByte m' a v) :=
  fun x hx => by
    unfold setByte
    split
    · rfl
    · exact h x hx

theorem SameMem.set_hidden {m m' : Bytes} (h : SameMem hid m m') {a : Nat} (ha : hid a = true) (v v' : Nat) :
    SameMem hid (setByte m a v) (setByte m' a v') :=
  fun x hx => by
    unfold setByte
    split
    · rename_i h1
      exact (Bool.false_ne_true (hx.symm.trans (h1 ▸ ha))).elim
    · exact h x hx

/-- A choice between two memories, byte by byte the same for both. -/
theorem SameMem.pick {m m' n n' : Bytes} (h : SameMem hid m m') (hn : SameMem hid n n') (p : Nat → Prop)
    [DecidablePred p] : SameMem hid (fun x => if p x then m x else n x) (fun x => if p x then m' x else n' x) :=
  fun x hx => by
    dsimp only
    split
    · exact h x hx
    · exact hn x hx

end Gabbro.Core.S
