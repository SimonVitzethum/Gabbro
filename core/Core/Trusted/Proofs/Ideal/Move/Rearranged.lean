module

public import Core.Trusted.Proofs.Ideal.Move.AnyClock
public import Core.Trusted.Proofs.Ideal.Move.Contiguous

/-
  What whole units mean on machine A. For every run whose units are whole there is a run of A in which every unit
  stands in one piece (`implOf_contiguous`): it shows the same visible steps in the same order, every context makes the
  same steps in the same order, and it ends with the same memory, cells, handles, locks, messages and controls.

  What may differ is time (`SameButTime`, `SameStep`): durations, timing cells, the timeline, the measured times, and
  the contents of a transient run, which leaves nothing but time. A clock shows the same number in both runs, so the
  rearranged run is one of A under some clock (`implAny`); a clock that shows the time of the rearranged run may
  show another. The hardware's own acts stay where they are. A fault of a word that a hidden step of an open unit acts
  on is a reason for which that unit cannot stand in one piece, and so is a write-back between two writes of the word in
  one unit: the durable image would be another. A write-back of a word the unit only reads is none. So the theorem asks
  for units that are whole with these counted (`implOpen`), or for whole units, no fault and no write-back of a hidden write
  of an open unit (`implOf_contiguous_quiet`).
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref Gabbro.Core.IdealRun

variable {code : Code} {decl : Decl} {hw : Hw}

/-- Which words a step touches and which contexts it completes says nothing about what is a run. -/
theorem path_books {M : Impl} (f : M.State → Option M.Label → Nat → Bool) (g : Option M.Label → Option Nat)
    {s t : M.State} {tr : List (M.State × Option M.Label)} (h : Path M s tr t) :
    Path { M with touches := f, completes := g } s tr t := by
  induction h with
  | nil s => apply Path.nil
  | cons h1 _ ih =>
      refine Path.cons ?_ ih
      exact h1

/-- For every run of A whose units are whole, a write-back and a fault counted as acts on their word, there is a run of
    A in which every unit stands in one piece: with the same visible steps in the same order, the same steps of every
    context in the same order, and the same end state but for time. -/
theorem implOf_contiguous (hpos : ∀ ins w v, 0 < hw.dur ins w v)
    {u v : CSys} {tr : List (CSys × Option (CEv × Bool))}
    (hp : Path (implAny code decl hw) u tr v) (hw' : WholeUnits (implOpen code decl hw) tr) (ho : ∀ x ∈ tr, Stays x) :
    ∃ tr' v', Path (implAny code decl hw) u tr' v' ∧ SameButTime v v' ∧
      Contiguous (implOpen code decl hw) tr'.reverse ∧
      List.Forall₂ (SameStep code decl hw) (tr.filter fun x => (implOf code decl hw).visible x.2)
        (tr'.filter fun x => (implOf code decl hw).visible x.2) ∧
      ∀ c, List.Forall₂ (SameStep code decl hw) (tr.filter fun x => (implOf code decl hw).actor x.2 == some c)
        (tr'.filter fun x => (implOf code decl hw).actor x.2 == some c) := by
  obtain ⟨tr', v', h1, h2⟩ := whole_run (implOpen_movable code decl hw hpos) implOpen_tame (path_books _ _ hp) hw' ho
  exact ⟨tr', v', path_books (M := implOpen code decl hw) (implAny code decl hw).touches (implAny code decl
      hw).completes h1, h2⟩

/-- The step an event of A makes in the cells and handles. -/
def headOf : Option (CEv × Bool) → Option Step
  | some (.act _ r .., _) => r
  | some (.env r, _) => some r
  | some (.restore snap, _) => some (.restore snap)
  | _ => none

/-- Between a hidden write of a word and a write-back of it lies a visible step of the writer or its end. Durable memory
    asks nothing: a write to it is visible. -/
def ImagesWhole (code : Code) (decl : Decl) (hw : Hw) (tr : List (CSys × Option (CEv × Bool))) : Prop :=
  ∀ (c i j l : Nat) (x y : CSys × Option (CEv × Bool)) (r : Step) (b : Bool), tr[i]? = some x → tr[j]? = some y →
    (implOf code decl hw).actor x.2 = some c → (implOf code decl hw).visible x.2 = false →
    headOf x.2 = some r → Step.stores? r = true → Step.touchesAt x.1.ref r l = true →
    y.2 = some (.env (.writeBack l), b) →
    ∃ k z, tr[k]? = some z ∧ (i < k ∧ k < j ∨ j < k ∧ k < i) ∧
      ((implOf code decl hw).actor z.2 = some c ∧ (implOf code decl hw).visible z.2 = true ∨
        (implOf code decl hw).ends z.2 c = true)

/-- A word or an image the rearrangement counts is a word the refinement counts, but for faults and write-backs. -/
theorem marks_touches {s : State} {r : Step} (h1 : ∀ l v, r ≠ .fault l v) (h2 : ∀ l, r ≠ .writeBack l) {a : Nat}
    (h : Step.marks s r a = true) : Step.touchesAt s r (a / 2) = true ∧ (a % 2 = 1 → Step.stores? r = true) := by
  rw [marks_eq s h2] at h
  obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨?_, fun h5 => by rw [h5] at h4; exact h4⟩
  cases r <;> first
    | exact absurd rfl (h1 _ _)
    | exact absurd rfl (h2 _)
    | exact (Bool.or_false _).symm.trans h3

theorem headOf_marks {x : CSys × Option (CEv × Bool)} {a : Nat} (h : (implOpen code decl hw).touches x.1 x.2 a = true) :
    ∃ r, headOf x.2 = some r ∧ Step.marks x.1.ref r a = true ∧
      ∀ a', Step.touchesAt x.1.ref r a' = true → (implOf code decl hw).touches x.1 x.2 a' = true := by
  obtain ⟨u, l⟩ := x
  rcases l with _ | ⟨e, b⟩
  · cases h
  · cases e with
    | act c r v d cell w rd =>
        cases r with
        | none => cases h
        | some r => exact ⟨r, rfl, h, fun _ h => h⟩
    | env r => exact ⟨r, rfl, h, fun _ h => h⟩
    | _ => cases h

theorem path_step {M : Impl} {s t : M.State} {tr : List (M.State × Option M.Label)} (hp : Path M s tr t) :
    ∀ x ∈ tr, ∃ v, M.step x.1 x.2 v := by
  induction hp with
  | nil => intro x hx; cases hx
  | cons h1 _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with h2 | h2
      · rw [h2]; exact ⟨_, h1⟩
      · exact ih x h2

/-- A fault and a write-back are steps of the outside, never of a context. -/
theorem head_env {u v : CSys} {l : Option (CEv × Bool)} {r : Step} (hs : (implOf code decl hw).step u l v)
    (h : headOf l = some r) (hr : (∃ a v, r = .fault a v) ∨ ∃ a, r = .writeBack a) : ∃ b, l = some (.env r, b) := by
  obtain ⟨e, hs, rfl⟩ := hs
  cases hs with
  | act g1 g2 g3 g4 g5 g6 =>
      cases h
      rcases hr with ⟨a, v, h1⟩ | ⟨a, h1⟩ <;> (cases h1; cases g6)
  | env => cases h; exact ⟨_, rfl⟩
  | restore => cases h; rcases hr with ⟨a, v, h1⟩ | ⟨a, h1⟩ <;> cases h1
  | _ => cases h

theorem image_word {l a : Nat} (h : 2 * l + 1 = a) : a / 2 = l ∧ a % 2 = 1 := by
  rw [← h]
  exact ⟨Nat.mul_add_div (Nat.succ_pos 1) l 1, Nat.mul_add_mod 2 l 1⟩

/-- Whole units are whole with the durable images counted, where no word faults and no hidden write of an open unit is
    written back. -/
theorem whole_open {u v : CSys} {tr : List (CSys × Option (CEv × Bool))} (hp : Path (implOf code decl hw) u tr v)
    (hw' : WholeUnits (implOf code decl hw) tr) (hb : ImagesWhole code decl hw tr)
    (hq : ∀ x ∈ tr, ∀ l v b, x.2 ≠ some (.env (.fault l v), b)) : WholeUnits (implOpen code decl hw) tr := by
  intro c i j a x y hi hj h1 h2 h3 _ h5 h6
  obtain ⟨r, hr, hm, hrt⟩ := headOf_marks h5
  obtain ⟨r', hr', hm', hrt'⟩ := headOf_marks h6
  obtain ⟨v1, hx⟩ := path_step hp x (List.mem_of_getElem? hi)
  obtain ⟨v2, hy⟩ := path_step hp y (List.mem_of_getElem? hj)
  have henv : ∀ {r₀}, r = r₀ → ((∃ a v, r₀ = .fault a v) ∨ ∃ a, r₀ = .writeBack a) → False := fun h g => by
    subst h
    obtain ⟨b, h⟩ := head_env hx hr g
    rw [h] at h1; cases h1
  obtain ⟨h7, h8⟩ := marks_touches (fun l v h => henv h (Or.inl ⟨l, v, rfl⟩)) (fun l h => henv h (Or.inr ⟨l, rfl⟩)) hm
  by_cases h9 : ∃ l, r' = .writeBack l
  · obtain ⟨l, rfl⟩ := h9
    obtain ⟨h10, h11⟩ := image_word (eq_of_beq hm')
    rw [h10] at h7
    obtain ⟨b, h12⟩ := head_env hy hr' (Or.inr ⟨l, rfl⟩)
    exact hb c i j l x y r b hi hj h1 h2 hr (h8 h11) h7 h12
  · have hf' : ∀ l v, r' ≠ .fault l v := by
      rintro l v rfl
      obtain ⟨b, h12⟩ := head_env hy hr' (Or.inl ⟨l, v, rfl⟩)
      exact hq _ (List.mem_of_getElem? hj) l v b h12
    obtain ⟨h10, -⟩ := marks_touches hf' (fun l h => h9 ⟨l, h⟩) hm'
    exact hw' c i j (a / 2) x y hi hj h1 h2 h3 (fun h => by cases h) (hrt _ h7) (hrt' _ h10)

/-- What whole units mean on A: a run in which no word faults and no hidden write of an open unit is written back is,
    but for time, one in which every unit stands in one piece. -/
theorem implOf_contiguous_quiet (hpos : ∀ ins w v, 0 < hw.dur ins w v)
    {u v : CSys} {tr : List (CSys × Option (CEv × Bool))}
    (hp : Path (implOf code decl hw) u tr v) (hw' : WholeUnits (implOf code decl hw) tr) (ho : ∀ x ∈ tr, Stays x)
    (hb : ImagesWhole code decl hw tr) (hq : ∀ x ∈ tr, ∀ l v b, x.2 ≠ some (.env (.fault l v), b)) :
    ∃ tr' v', Path (implAny code decl hw) u tr' v' ∧ SameButTime v v' ∧
      Contiguous (implOpen code decl hw) tr'.reverse ∧
      List.Forall₂ (SameStep code decl hw) (tr.filter fun x => (implOf code decl hw).visible x.2)
        (tr'.filter fun x => (implOf code decl hw).visible x.2) ∧
      ∀ c, List.Forall₂ (SameStep code decl hw) (tr.filter fun x => (implOf code decl hw).actor x.2 == some c)
        (tr'.filter fun x => (implOf code decl hw).actor x.2 == some c) :=
  implOf_contiguous hpos (path_any hp) (whole_open hp hw' hb hq) ho

/-- A step that `MemorySafe` accepts and that starts no running context stays inside its cell. -/
theorem inside_of_safe {s : State} {r : Step} (h : memorySafeAt s r)
    (hs : ∀ a b d, r = .spawn a b d → s.started b = false) : r.Inside s := by
  have usable : ∀ {c cap}, Usable s c cap → ∃ cell, s.cells cap.loc = some cell := fun h => by
    obtain ⟨-, cell, h1, -⟩ := h
    exact ⟨cell, h1⟩
  cases r with
  | access c via ev auth dur => obtain ⟨-, -, cell, h1, h2, h3, -⟩ := h; exact ⟨cell, h1, h2, h3⟩
  | erase c via =>
      rcases h.1 with h | ⟨-, -, cell, h1, -⟩
      · exact usable h
      · exact ⟨cell, h1⟩
  | persist c via => exact usable h
  | free c via dur shp =>
      rcases h with h | ⟨-, -, cell, h1, -⟩
      · exact usable h.1
      · exact ⟨cell, h1⟩
  | crypto c key nonce purpose auth dur => exact usable h.1
  | wrap c key dest => exact usable h.1
  | ctEq c a b dur told => exact h.2.2
  | alloc c base size label kind purpose dur layout exec shape => exact h.2.2.2.1
  | allocFresh c base size label kind purpose dur layout exec shape content => exact h.2.2.2.1
  | spawn a b d => exact hs a b d rfl
  | undReg => exact h.elim
  | undRegRead => exact h.elim
  | physObsCF => exact h.elim
  | _ => exact True.intro

/-- Where the first step an event hands to the run is one `MemorySafe` accepts and starts no running context, as the
    goal proves of every run of an accepted program, the event stays inside its cell: the premise `ho` of
    `implOf_contiguous` is met. -/
theorem stays_of_safe {x : CSys × Option (CEv × Bool)}
    (h : ∀ e b, x.2 = some (e, b) → ∀ r, (CEv.emit e).head? = some r → memorySafeAt x.1.ref r ∧
      ∀ a c d, r = .spawn a c d → x.1.ref.started c = false) : Stays x := by
  obtain ⟨u, l⟩ := x
  cases l with
  | none => exact True.intro
  | some l =>
      obtain ⟨e, b⟩ := l
      have h := h e b rfl
      cases e with
      | act c r v d cell w rd =>
          cases r with
          | none => exact True.intro
          | some r => exact inside_of_safe (h r rfl).1 (h r rfl).2
      | env r => exact inside_of_safe (h r rfl).1 (h r rfl).2
      | undSet => exact (h _ rfl).1.elim
      | undRegRead => exact (h _ rfl).1.elim
      | physObsCF => exact (h _ rfl).1.elim
      | _ => exact True.intro

end Gabbro.Core.Goal
