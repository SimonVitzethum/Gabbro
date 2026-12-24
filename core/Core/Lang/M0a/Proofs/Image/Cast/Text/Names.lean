module

public import Core.Lang.M0a.Proofs.B.Text
public import Core.Lang.M0a.Proofs.Keep.Quiet
public import Core.Lang.M0a.Proofs.Front.Words
public import Core.Lang.M0a.Image.Shape

/-
  The number a start or a wait finds is the one its lines name (`Spot.litOf`): no line puts another one into that
  register (`KCode.fixed`), so where it is not zero it is that number, known where the code is made.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {r v : Nat} {R S T : Regs} {k x e : KCode} {tr ev : List Exchange}

/-- No line of `k` puts anything but `v` into register `r`. -/
def KCode.Fix (r v : Nat) (k : KCode) : Prop := ∀ l ∈ k.lines, KLine.fixes r v l = true

/-- Register `r` holds what it did, or `v`. -/
def Regs.Held (r v : Nat) (R S : Regs) : Prop := S.num r = R.num r ∨ S.num r = v % wordBound

theorem Regs.Held.trans (h : R.Held r v S) (h' : S.Held r v T) : R.Held r v T :=
  h'.elim (fun h1 => h.imp h1.trans h1.trans) .inr

theorem fix_if {c : Prop} [Decidable c] (h : x.Fix r v) (h' : e.Fix r v) : (if c then e else x).Fix r v := by
  split
  · exact h'
  · exact h

theorem fix_done : KCode.done.Fix r v := fun _ h => by cases h

theorem KCode.Fix.cond {q : Nat} (h : (KCode.cond q x k).Fix r v) : x.Fix r v ∧ k.Fix r v :=
  ⟨fun l hl => h l (List.mem_append_left _ (List.mem_cons_of_mem _ hl)),
    fun l hl => h l (List.mem_append_right _ (List.mem_cons_of_mem _ hl))⟩

theorem KCode.Fix.loop {q : Nat} (h : (KCode.loop q x k).Fix r v) : x.Fix r v ∧ k.Fix r v :=
  ⟨fun l hl => h l (List.mem_append_left _ (List.mem_cons_of_mem _ hl)),
    fun l hl => h l (List.mem_append_right _ (List.mem_cons_of_mem _ hl))⟩

theorem KCode.Fix.alt {q : Nat} (h : (KCode.alt q x e k).Fix r v) : x.Fix r v ∧ e.Fix r v ∧ k.Fix r v :=
  ⟨fun l hl => h l (List.mem_append_left _ (List.mem_cons_of_mem _ hl)),
    fun l hl => h l (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hl))),
    fun l hl => h l (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_cons_of_mem _ hl))))⟩

theorem set_held {q : Nat} {a : KExpr} (h : KLine.fixes r v (.set q a) = true) : R.Held r v (R.set q (a.val R)) := by
  by_cases hq : r = q
  · subst hq
    have h1 : a = .lit v := by
      rw [KLine.fixes, Bool.or_eq_true, bne_self_eq_false, beq_iff_eq] at h
      exact h.elim nofun id
    rw [h1]
    refine .inr ((set_num R r _).trans ?_)
    exact Nat.mod_mod _ _
  · exact .inl (set_num_ne R _ hq)

theorem does_held {a : Atom} (h : KLine.fixes r v (.atom a) = true) (hd : a.Does R ev S) : R.Held r v S := by
  have hw : r ∉ a.writes := fun hr => by
    rw [KLine.fixes, List.contains_iff_mem.mpr hr] at h
    cases h
  refine .inl ?_
  cases hd with
  | load | present | payload => exact set_num_ne _ _ fun h => hw (h ▸ List.mem_cons_self)
  | granted | refused => exact set_num_ne _ _ fun h => hw (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  | more hd =>
    cases hd with
    | started | notStarted => exact set_num_ne _ _ fun h => hw (h ▸ List.mem_cons_self)
    | placed | notPlaced =>
      exact set_num_ne _ _ fun h => hw (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    | _ => rfl
  | _ => rfl

theorem Lines.held {o : End} (h : Lines R k tr o) : k.Fix r v → ∀ S, o = .fin S → R.Held r v S := by
  induction h with
  | cut | stop | breaks => exact fun _ _ h => by cases h
  | done => exact fun _ _ h => by cases h; exact .inl rfl
  | set _ ih =>
    exact fun hf S he => (set_held (hf _ List.mem_cons_self)).trans (ih (fun l hl => hf l (List.mem_cons_of_mem _ hl))
        S he)
  | atom hd _ ih =>
    exact fun hf S he => (does_held (hf _ List.mem_cons_self) hd).trans
      (ih (fun l hl => hf l (List.mem_cons_of_mem _ hl)) S he)
  | cond _ _ ih ih' => exact fun hf S he => (ih (fix_if hf.cond.1 fix_done) _ rfl).trans (ih' hf.cond.2 S he)
  | condStop _ _ ih => exact fun hf S he => ih (fix_if hf.cond.1 fix_done) S he
  | alt _ _ ih ih' => exact fun hf S he => (ih (fix_if hf.alt.1 hf.alt.2.1) _ rfl).trans (ih' hf.alt.2.2 S he)
  | altStop _ _ ih => exact fun hf S he => ih (fix_if hf.alt.1 hf.alt.2.1) S he
  | loopEnd _ _ ih => exact fun hf S he => ih hf.loop.2 S he
  | loopPass _ _ _ ih ih' => exact fun hf S he => (ih hf.loop.1 _ rfl).trans (ih' hf S he)
  | loopStop _ _ _ ih => exact fun hf S he => ih hf.loop.1 S he

theorem Spot.held {a : Atom} (h : Spot R k tr a S) : k.Fix r v → R.Held r v S := by
  induction h with
  | here => exact fun _ => .inl rfl
  | set _ ih => exact fun hf => (set_held (hf _ List.mem_cons_self)).trans (ih fun l hl => hf l
      (List.mem_cons_of_mem _ hl))
  | atom hd _ ih =>
    exact fun hf => (does_held (hf _ List.mem_cons_self) hd).trans (ih fun l hl => hf l (List.mem_cons_of_mem _ hl))
  | condIn _ ih => exact fun hf => ih (fix_if hf.cond.1 fix_done)
  | condPast h _ ih => exact fun hf => (h.held (fix_if hf.cond.1 fix_done) _ rfl).trans (ih hf.cond.2)
  | altIn _ ih => exact fun hf => ih (fix_if hf.alt.1 hf.alt.2.1)
  | altPast h _ ih => exact fun hf => (h.held (fix_if hf.alt.1 hf.alt.2.1) _ rfl).trans (ih hf.alt.2.2)
  | loopPast _ _ ih => exact fun hf => ih hf.loop.2
  | loopIn _ _ ih => exact fun hf => ih hf.loop.1
  | loopPass _ h _ ih => exact fun hf => (h.held hf.loop.1 _ rfl).trans (ih hf)

/-- A line a run comes to is a line of the tree: what holds of every line holds of it. -/
theorem Spot.keeps {P : KLine → Prop} {a : Atom} (h : Spot R k tr a S) : (∀ l ∈ k.lines, P l) → P (.atom a) := by
  have hi : ∀ {c : Prop} [Decidable c] {x e : KCode}, (∀ l ∈ x.lines, P l) → (∀ l ∈ e.lines, P l) →
      ∀ l ∈ (if c then e else x).lines, P l := by
    intro c _ x e h h'
    split
    · exact h'
    · exact h
  induction h with
  | here => exact fun h => h _ List.mem_cons_self
  | set _ ih | atom _ _ ih => exact fun h => ih fun l hl => h l (List.mem_cons_of_mem _ hl)
  | condIn _ ih =>
    exact fun h => ih (hi (fun l hl => h l (List.mem_append_left _ (List.mem_cons_of_mem _ hl))) fun _ h => by cases h)
  | condPast _ _ ih => exact fun h => ih fun l hl => h l (List.mem_append_right _ (List.mem_cons_of_mem _ hl))
  | altIn _ ih =>
    exact fun h => ih (hi (fun l hl => h l (List.mem_append_left _ (List.mem_cons_of_mem _ hl)))
      fun l hl => h l (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hl))))
  | altPast _ _ ih =>
    exact fun h => ih fun l hl => h l (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_cons_of_mem _ hl))))
  | loopPast _ _ ih => exact fun h => ih fun l hl => h l (List.mem_append_right _ (List.mem_cons_of_mem _ hl))
  | loopIn _ _ ih => exact fun h => ih fun l hl => h l (List.mem_append_left _ (List.mem_cons_of_mem _ hl))
  | loopPass _ _ _ ih => exact ih

theorem Spot.line {a : Atom} (h : Spot R k tr a S) : KLine.atom a ∈ k.lines := h.keeps fun _ hl => hl

/-- The numbers of the lines are words. -/
def KLine.LitWord : KLine → Prop
  | .set _ (.lit n) => n < wordBound
  | _ => True

theorem KCode.Words.lits : ∀ {k : KCode}, k.Words → ∀ l ∈ k.lines, l.LitWord
  | .done, _, _, h => by cases h
  | .set _ a k, h, l, hl => by
    rcases List.mem_cons.mp hl with rfl | hl
    · cases a with
      | lit n => exact h.1
      | _ => trivial
    · exact KCode.Words.lits h.2 l hl
  | .atom _ k, h, l, hl => by
    rcases List.mem_cons.mp hl with rfl | hl
    · trivial
    · exact KCode.Words.lits h.2 l hl
  | .cond _ x k, h, l, hl | .loop _ x k, h, l, hl => by
    rcases List.mem_append.mp hl with hl | hl <;> rcases List.mem_cons.mp hl with rfl | hl
    · trivial
    · exact KCode.Words.lits h.1 l hl
    · trivial
    · exact KCode.Words.lits h.2 l hl
  | .alt _ x e k, h, l, hl => by
    rcases List.mem_append.mp hl with hl | hl <;> rcases List.mem_cons.mp hl with rfl | hl
    · trivial
    · exact KCode.Words.lits h.1 l hl
    · trivial
    · rcases List.mem_append.mp hl with hl | hl
      · exact KCode.Words.lits h.2.1 l hl
      · rcases List.mem_cons.mp hl with rfl | hl
        · trivial
        · exact KCode.Words.lits h.2.2 l hl

theorem litOf_word (h : k.Words) (r : Nat) : k.litOf r < wordBound := by
  rw [KCode.litOf]
  cases hf : k.lines.findSome? _ with
  | none => exact Nat.two_pow_pos 64
  | some v =>
    obtain ⟨l, hl, hv⟩ := List.exists_of_findSome?_eq_some hf
    split at hv
    · split at hv
      · cases hv
        exact h.lits _ hl
      · cases hv
    · cases hv

/-- **A register that names a context holds the number its line put there, or nothing yet.** -/
theorem Spot.litOf {a : Atom} (hz : ∀ r, R.num r = 0) (h : Spot R k tr a S) (hf : k.fixed = true) (hw : k.Words)
    (hr : r ∈ k.names)
    (h0 : S.num r ≠ 0) : S.num r = k.litOf r := by
  have h1 : k.Fix r (k.litOf r) := List.all_eq_true.mp (List.all_eq_true.mp hf r hr)
  exact (h.held h1).elim (fun h2 => absurd (h2.trans (hz r)) h0) fun h2 => h2.trans (Nat.mod_eq_of_lt (litOf_word hw r))

end Gabbro.Core.Lang.M0a
