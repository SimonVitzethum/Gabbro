module

public import Core.Trusted.Goal.LegsSteps
public import Core.Trusted.Proofs.Ideal.Move.Alike

/-
  An edit of context `c` and a step of somebody else that touches none of the edited words can be exchanged
  (`Edit.comm`). Beyond the words the refinement counts as touched, a fault and a write-back act on their word here.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The words a step acts on: those the refinement counts as touched, and the word of a fault or of a write-back. -/
def Step.actsAt (s : State) (r : Step) (a : Loc) : Bool :=
  Goal.Step.touchesAt s r a || match r with
    | .fault l _ | .writeBack l => l == a
    | _ => false

/-- A step that ends or starts context `c`, moves it to another domain or puts the machine back, does not pass `c`; a
    fence of `c` itself does not either. -/
def Step.Passes (c : Ctx) : Step → Prop
  | .crash | .crashWarm | .restore _ => False
  | .spawn _ c' _ | .endCtx c' _ | .switchDomain c' _ _ | .preempt _ c' _ | .fence c' _ | .resetDev c' => c' ≠ c
  | _ => True

theorem Step.touches_acts {s : State} {r : Step} {a : Loc} (h : r.actsAt s a = false) :
    Goal.Step.touchesAt s r a = false := (Bool.or_eq_false_iff.mp h).1

/-- Two lists that each grow at the front and lose entries the other did not add, in either order. -/
theorem perm_comm {α : Type _} (A B L : List α) (p q : α → Bool) (hA : ∀ a ∈ A, q a = true) (hB : ∀ b ∈ B, p b = true) :
    (A ++ (B ++ L.filter q).filter p).Perm (B ++ (A ++ L.filter p).filter q) := by
  rw [List.filter_append, List.filter_append, List.filter_eq_self.mpr hA, List.filter_eq_self.mpr hB,
    List.filter_filter, List.filter_filter, ← List.append_assoc, ← List.append_assoc]
  refine List.Perm.append List.perm_append_comm ?_
  rw [List.filter_congr fun x _ => Bool.and_comm (p x) (q x)]

theorem perm_grow {α : Type _} (A B L : List α) (p : α → Bool) (hB : ∀ b ∈ B, p b = true) :
    (A ++ (B ++ L).filter p).Perm (B ++ (A ++ L.filter p)) := by
  rw [List.filter_append, List.filter_eq_self.mpr hB, ← List.append_assoc, ← List.append_assoc]
  exact .append_right _ List.perm_append_comm

theorem perm_front {α : Type _} (A B L : List α) : (A ++ (B ++ L)).Perm (B ++ (A ++ L)) := by
  rw [← List.append_assoc, ← List.append_assoc]
  exact .append_right _ List.perm_append_comm

theorem perm_drop {α : Type _} (A L : List α) (p q : α → Bool) (hA : ∀ a ∈ A, q a = true) :
    (A ++ (L.filter q).filter p).Perm ((A ++ L.filter p).filter q) := perm_comm A [] L p q hA fun _ h => by cases h

theorem perm_pass {α : Type _} (L : List α) (p q : α → Bool) :
    ((L.filter q).filter p).Perm ((L.filter p).filter q) := perm_drop [] L p q fun _ h => by cases h

theorem ite_word {f g : Loc → Nat} {w : Loc → Nat} {p q : Loc → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ l, q l → ¬ p l) : (fun l => if p l then f l else if q l then g l else w l) =
      fun l => if q l then g l else if p l then f l else w l := by
  funext l
  by_cases h1 : q l
  · rw [if_neg (h l h1), if_pos h1, if_pos h1]
  · by_cases h2 : p l
    · rw [if_pos h2, if_neg h1, if_pos h2]
    · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2]

/-- The edit leaves the words of `S` alone. -/
structure Edit.Clear (e : Edit) (S : Loc → Prop) : Prop where
  at_ : ∀ l, S l → e.at_ l = false
  gone : ∀ l, S l → e.gone l = false

theorem Edit.Of.clear {e : Edit} {c : Ctx} (he : e.Of c) {S : Loc → Prop} (h : ∀ l, S l → e.at_ l = false) :
    e.Clear S :=
  ⟨h, fun l hl => Bool.eq_false_iff.mpr fun h1 => Bool.false_ne_true ((h l hl).symm.trans (he.gone l h1))⟩

theorem Edit.Clear.off {e : Edit} {S : Loc → Prop} (h : e.Clear S) {l : Loc} (h1 : e.at_ l = true) : ¬ S l :=
  fun h2 => Bool.false_ne_true ((h.at_ l h2).symm.trans h1)

/-- What a step needs for the words it acts on to be those counted: the cell it names is there. -/
def Step.Inside (s : State) : Step → Prop
  | .access _ via ev _ _ => ∃ cell, s.cells via.loc = some cell ∧ via.loc ≤ ev.loc ∧ ev.loc < via.loc + cell.size
  | .erase _ via | .persist _ via | .free _ via .. | .crypto _ via .. | .wrap _ via _ =>
      ∃ cell, s.cells via.loc = some cell
  | .ctEq _ a b _ _ => (∃ cell, s.cells a.loc = some cell ∧ 0 < cell.size) ∧
      ∃ cell, s.cells b.loc = some cell ∧ 0 < cell.size
  | .alloc _ _ size .. | .allocFresh _ _ size .. => 0 < size
  | .spawn _ c _ => s.started c = false
  | .undReg .. | .undRegRead .. | .physObsCF .. => False
  | _ => True

theorem perm_front_ite {α : Type _} {p : Prop} [Decidable p] {A B B' L : List α} (h : B = B') :
    (A ++ if p then L else B ++ L).Perm (if p then A ++ L else B' ++ (A ++ L)) := by
  cases h
  by_cases h1 : p
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]; exact perm_front A B L

theorem perm_fresh_ite {α : Type _} {k : Prop} [Decidable k] {B L : List α} {p q : α → Bool}
    (hB : ∀ b ∈ B, p b = true) :
    ((if k then L.filter q else B ++ L.filter q).filter p).Perm
      (if k then (L.filter p).filter q else B ++ (L.filter p).filter q) := by
  by_cases h1 : k
  · rw [if_pos h1, if_pos h1]; exact perm_drop [] L p q fun _ h => by cases h
  · rw [if_neg h1, if_neg h1]; exact perm_comm [] B L p q (fun _ h => by cases h) hB

theorem map_fix {α : Type _} {g : α → α} : ∀ {L : List α}, (∀ a ∈ L, g a = a) → L = L.map g
  | [], _ => rfl
  | a :: L, h => by
      rw [List.map_cons, h a List.mem_cons_self, ← map_fix fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem perm_grow_ite {α : Type _} {k : Prop} [Decidable k] (A B L : List α) (p : α → Bool) (hB : ∀ b ∈ B, p b = true) :
    (A ++ (if k then B ++ L else L).filter p).Perm (if k then B ++ (A ++ L.filter p) else A ++ L.filter p) := by
  by_cases h1 : k
  · rw [if_pos h1, if_pos h1]; exact perm_grow A B L p hB
  · rw [if_neg h1, if_neg h1]

theorem perm_drop_ite {α : Type _} {k : Prop} [Decidable k] (A L : List α) (p q : α → Bool) (hA : ∀ a ∈ A, q a = true) :
    (A ++ (if k then L.filter q else L).filter p).Perm (if k then (A ++ L.filter p).filter q else A ++ L.filter p) := by
  by_cases h1 : k
  · rw [if_pos h1, if_pos h1]; exact perm_drop A L p q hA
  · rw [if_neg h1, if_neg h1]

/-- A step on a whole cell acts on every word of it. -/
theorem covers_acts {s : State} {via : Cap} {cell : Cell} (h : s.cells via.loc = some cell) {l : Loc}
    (hl : via.loc ≤ l ∧ l < via.loc + (s.cells via.loc).elim 1 Cell.size) {b : Bool} :
    ((match s.cells via.loc with
      | some cell => decide (via.loc ≤ l ∧ l < via.loc + cell.size)
      | none => false) || b) = true := by
  rw [h] at hl ⊢
  change via.loc ≤ l ∧ l < via.loc + cell.size at hl
  change (decide (via.loc ≤ l ∧ l < via.loc + cell.size) || b) = true
  rw [decide_eq_true hl]; rfl

/-- An edit of `c` and a step that passes `c` and acts on none of the edited words can be exchanged. -/
theorem Edit.comm {e : Edit} {c : Ctx} {s : State} {r : Step} (he : e.Of c) (hp : r.Passes c) (hi : r.Inside s)
    (ha : ∀ l, r.actsAt s l = true → e.at_ l = false) : Alike (e.on (r.apply s)) (r.apply (e.on s)) := by
  have hc := he.clear ha
  have notIn : ∀ {b n l : Nat}, (∀ l, b ≤ l ∧ l < b + n → r.actsAt s l = true) → e.at_ l = true →
      (!decide (b ≤ l ∧ l < b + n)) = true := by
    intro b n l h h1
    rw [decide_eq_false fun h2 => hc.off h1 (h l h2)]; rfl
  have orIn : ∀ {b n l : Nat} (k : Bool), (∀ l, b ≤ l ∧ l < b + n → r.actsAt s l = true) → e.at_ l = true →
      (k || !decide (b ≤ l ∧ l < b + n)) = true := by
    intro b n l k h h1
    rw [notIn h h1, Bool.or_true]
  have ne : ∀ {x l : Nat}, r.actsAt s x = true → e.at_ l = true → l ≠ x := fun h h1 h2 => hc.off h1 (h2 ▸ h)
  have gone : ∀ {l : Nat}, r.actsAt s l = true → (!e.gone l) = true := fun h => by rw [hc.gone _ h]; rfl
  have keepAt : ∀ {l : Nat}, r.actsAt s l = true → (!e.at_ l || e.stays l) = true :=
    fun h => by rw [hc.at_ _ h]; rfl
  have word : ∀ {l : Nat}, r.actsAt s l = true → (e.on s).word l = s.word l := fun {l} h => by
    change (if e.at_ l = true then e.value l else s.word l) = s.word l
    rw [hc.at_ _ h]; rfl
  cases r with
  | crash => cases hp
  | crashWarm => cases hp
  | restore snap => cases hp
  | alloc d base size label kind purpose dur layout exec shape =>
      have hr : ∀ l, base ≤ l ∧ l < base + size →
          (Step.alloc d base size label kind purpose dur layout exec shape).actsAt s l = true := fun l h => by
        change (decide (base ≤ l ∧ l < base + size) || false) = true
        rw [decide_eq_true h]; rfl
      refine ⟨.mk .., ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, .refl _, .refl _, .refl _⟩⟩
      · exact ite_word fun l h1 h2 => hc.off h2 (hr l h1.2)
      · exact ite_word fun l h1 h2 => hc.off (he.gone l h2) (hr l h1.2)
      · exact perm_pass _ _ _
      · refine perm_front_ite (List.map_congr_left fun k hk => ?_)
        rw [word (hr _ ⟨Nat.le_add_right .., Nat.add_lt_add_left (List.mem_range.mp hk) _⟩)]
      · exact perm_drop _ _ _ _ fun p h => orIn _ hr (he.dirty p h)
      · exact perm_drop _ _ _ _ fun p h => orIn _ hr (he.secretWrites p h)
      · exact perm_drop _ _ _ _ fun p h => orIn _ hr (he.written p h)
  | allocFresh d base size label kind purpose dur layout exec shape content =>
      have hr : ∀ l, base ≤ l ∧ l < base + size →
          (Step.allocFresh d base size label kind purpose dur layout exec shape content).actsAt s l = true :=
        fun l h => by
          change (decide (base ≤ l ∧ l < base + size) || false) = true
          rw [decide_eq_true h]; rfl
      refine ⟨.mk .., ?_, ?_, ⟨?_, ?_, ?_, .refl _, .refl _, .refl _, .refl _, .refl _⟩⟩
      · exact ite_word fun l h1 h2 => hc.off h2 (hr l h1.2)
      · exact ite_word fun l h1 h2 => hc.off (he.gone l h2) (hr l h1.2)
      · refine perm_fresh_ite fun l h => ?_
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
        exact keepAt (hr _ ⟨Nat.le_add_right .., Nat.add_lt_add_left (List.mem_range.mp hk) _⟩)
      · refine perm_front_ite (List.map_congr_left fun k hk => ?_)
        rw [word (hr _ ⟨Nat.le_add_right .., Nat.add_lt_add_left (List.mem_range.mp hk) _⟩)]
      · exact perm_drop _ _ _ _ fun p h => orIn _ hr (he.dirty p h)
  | access d via ev auth dur =>
      obtain ⟨ctx, kind, loc, order, value, rf, width, ty, label, part, base, exch⟩ := ev
      have hr : (Step.access d via ⟨ctx, kind, loc, order, value, rf, width, ty, label, part, base, exch⟩ auth
          dur).actsAt s
          loc = true :=
        by change ((loc == loc) || false) = true; rw [beq_self_eq_true]; rfl
      have hl : ∀ l, l = loc → ¬ e.at_ l = true := fun l h1 h2 => ne hr h2 h1
      have writes : Alike (e.on (Step.apply s (.access d via ⟨ctx, .write, loc, order, value, rf, width, ty, label,
          part, base, exch⟩ auth
          dur))) (Step.apply (e.on s) (.access d via ⟨ctx, .write, loc, order, value, rf, width, ty,
              label, part, base, exch⟩ auth dur)) := by
        refine ⟨.mk .., ?_, rfl, ⟨?_, ?_, ?_, ?_, ?_, .refl _, .refl _, .refl _⟩⟩
        · exact ite_word hl
        · exact perm_pass _ _ _
        · change (e.bypass ++ ((d, loc, s.word loc, false) :: s.bypass)).Perm
            ((d, loc, (e.on s).word loc, false) :: (e.bypass ++ s.bypass))
          rw [word hr]
          exact perm_front _ [_] _
        · exact perm_grow _ [_] _ _ fun b hb => by cases List.mem_singleton.mp hb; exact gone hr
        · exact perm_grow_ite e.secretWrites [(s.dom d, loc, via.loc, via.gen)] s.secretWrites (fun p => !e.gone p.2.1)
            fun b hb => by cases List.mem_singleton.mp hb; exact gone hr
        · exact perm_grow _ [_] _ _ fun b hb => by cases List.mem_singleton.mp hb; exact gone hr
      cases kind with
      | read => exact .refl _
      | write => exact writes
      | rmw => exact ⟨.mk .., writes.2, writes.3, ⟨writes.4.1, writes.4.2, writes.4.3, writes.4.4, writes.4.5, .refl _,
          .refl _, .refl _⟩⟩
  | devWrite d via ev =>
      have hr : (Step.devWrite d via ev).actsAt s ev.loc = true := by
        change ((ev.loc == ev.loc) || false) = true; rw [beq_self_eq_true]; rfl
      refine ⟨.mk .., rfl, rfl, ⟨.refl _, .refl _, .refl _, ?_, ?_, .refl _, .refl _, .refl _⟩⟩
      · exact perm_grow_ite e.secretWrites [(s.dom d, ev.loc, via.loc, via.gen)] s.secretWrites (fun p => !e.gone p.2.1)
          fun b hb => by cases List.mem_singleton.mp hb; exact gone hr
      · exact perm_grow _ [_] _ _ fun b hb => by cases List.mem_singleton.mp hb; exact gone hr
  | crypto d key nonce purpose auth dur =>
      cases nonce with
      | none => exact ⟨.mk .., rfl, rfl, ⟨.refl _, .refl _, .refl _, .refl _, .refl _, .refl _, perm_front _ [_] _,
          perm_front _ [_] _⟩⟩
      | some n =>
          have hr : (Step.crypto d key (some n) purpose auth dur).actsAt s n = true := by
            change ((_ || (some n == some n)) || false) = true
            rw [beq_self_eq_true, Bool.or_true]; rfl
          refine ⟨.mk .., rfl, rfl, ⟨.refl _, .refl _, .refl _, .refl _, .refl _, ?_, perm_front _ [_] _, .refl _⟩⟩
          change (e.noncesSeen ++ (((key.loc, key.gen), s.word n) :: s.noncesSeen)).Perm
            (((key.loc, key.gen), (e.on s).word n) :: (e.noncesSeen ++ s.noncesSeen))
          rw [word hr]
          exact perm_front _ [_] _
  | fence d order =>
      refine ⟨.mk .., rfl, rfl, ⟨.refl _, .of_eq ?_, .refl _, .refl _, .refl _, .refl _, .refl _, .refl _⟩⟩
      change e.bypass ++ s.bypass.map _ = (e.bypass ++ s.bypass).map _
      rw [List.map_append]
      congr 1
      exact map_fix fun p h => if_neg fun h1 => hp (h1.symm.trans (he.bypass p h).1)
  | erase d via =>
      obtain ⟨cell, hcell⟩ := hi
      have hr : ∀ l, via.loc ≤ l ∧ l < via.loc + (s.cells via.loc).elim 1 Cell.size →
          (Step.erase d via).actsAt s l = true := fun l h => covers_acts hcell h
      refine ⟨.mk .., ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, .refl _, .refl _, .refl _⟩⟩
      · exact ite_word fun l h1 h2 => hc.off h2 (hr l h1)
      · exact ite_word fun l h1 h2 => hc.off (he.gone l h2) (hr l h1)
      · exact perm_pass _ _ _
      · refine .trans (perm_front e.bypass _ s.bypass) (.append_right _ (.of_eq (List.map_congr_left fun k hk => ?_)))
        rw [word (hr _ ⟨Nat.le_add_right .., Nat.add_lt_add_left (List.mem_range.mp hk) _⟩)]
      · exact perm_drop _ _ _ _ fun p h => notIn hr (he.dirty p h)
      · exact perm_drop _ _ _ _ fun p h => notIn hr (he.secretWrites p h)
      · exact perm_drop _ _ _ _ fun p h => notIn hr (he.written p h)
  | persist d via =>
      obtain ⟨cell, hcell⟩ := hi
      have hr : ∀ l, via.loc ≤ l ∧ l < via.loc + (s.cells via.loc).elim 1 Cell.size →
          (Step.persist d via).actsAt s l = true := fun l h => covers_acts hcell h
      refine ⟨.mk .., rfl, ?_, ⟨.refl _, .refl _, ?_, .refl _, .refl _, .refl _, .refl _, .refl _⟩⟩
      · funext l
        change (if e.gone l = true then 0 else if via.loc ≤ l ∧ l < via.loc + (s.cells via.loc).elim 1 Cell.size
          then s.word l else s.durable l) = if via.loc ≤ l ∧ l < via.loc + (s.cells via.loc).elim 1 Cell.size
          then (e.on s).word l else if e.gone l = true then 0 else s.durable l
        by_cases h1 : via.loc ≤ l ∧ l < via.loc + (s.cells via.loc).elim 1 Cell.size
        · rw [if_pos h1, if_pos h1, hc.gone l (hr l h1), word (hr l h1)]; rfl
        · rw [if_neg h1, if_neg h1]
      · exact perm_drop _ _ _ _ fun p h => notIn hr (he.dirty p h)
  | fault l v =>
      have hr : (Step.fault l v).actsAt s l = true := by
        change (false || (l == l)) = true; rw [beq_self_eq_true]; rfl
      have hz : ∀ p : Loc, e.at_ p = true → (!decide (p = l)) = true := fun p h => by
        rw [decide_eq_false (ne hr h)]; rfl
      refine ⟨.mk .., ite_word fun x h1 h2 => ne hr h2 h1, ite_word fun x h1 h2 => ne hr (he.gone x h2) h1,
        ⟨perm_pass _ _ _, .refl _, perm_drop _ _ _ _ fun p h => hz _ (he.dirty p h), ?_, ?_,
          .refl _, .refl _, .refl _⟩⟩
      · exact perm_drop_ite e.secretWrites s.secretWrites (fun p => !e.gone p.2.1) (fun p => !decide (p.2.1 = l))
          fun p h => hz _ (he.secretWrites p h)
      · exact perm_drop_ite e.written s.written (fun p => !e.gone p.2) (fun p => !decide (p.2 = l))
          fun p h => hz _ (he.written p h)
  | undWrite l v =>
      have hr : (Step.undWrite l v).actsAt s l = true := by
        change ((l == l) || false) = true; rw [beq_self_eq_true]; rfl
      exact ⟨.mk .., ite_word fun x h1 h2 => ne hr h2 h1, ite_word fun x h1 h2 => ne hr (he.gone x h2) h1,
        ⟨.refl _, .refl _, perm_drop _ _ _ _ fun p h => by
          rw [decide_eq_false (ne hr (he.dirty p h))]; rfl, .refl _, .refl _, .refl _, .refl _, .refl _⟩⟩
  | writeBack l =>
      have hr : (Step.writeBack l).actsAt s l = true := by
        change (false || (l == l)) = true; rw [beq_self_eq_true]; rfl
      refine ⟨.mk .., rfl, ?_, ⟨.refl _, .refl _, perm_drop _ _ _ _ fun p h => by
          rw [decide_eq_false (ne hr (he.dirty p h))]; rfl, .refl _, .refl _, .refl _, .refl _, .refl _⟩⟩
      funext x
      change (if e.gone x = true then 0 else if x = l then s.word l else s.durable x) =
        if x = l then (e.on s).word l else if e.gone x = true then 0 else s.durable x
      by_cases h1 : x = l
      · rw [if_pos h1, if_pos h1, h1, hc.gone l hr, word hr]; rfl
      · rw [if_neg h1, if_neg h1]
  | drainDev l =>
      have hr : (Step.drainDev l).actsAt s l = true := by
        change ((l == l) || false) = true; rw [beq_self_eq_true]; rfl
      cases ho : s.devPending.find? (fun p => p.2.2.loc = l) with
      | none =>
          refine ⟨.mk .., ?_, rfl, ⟨?_, ?_, ?_, .refl _, .refl _, .refl _, .refl _, .refl _⟩⟩
          · funext x
            change (if e.at_ x = true then e.value x else if x = l then (s.devPending.find? fun p => p.2.2.loc =
                l).elim (s.word x) _
              else s.word x) = if x = l then (s.devPending.find? fun p => p.2.2.loc = l).elim ((e.on s).word x) _ else
                  (e.on s).word x
            rw [ho]
            change (if e.at_ x = true then e.value x else if x = l then s.word x else s.word x) =
              if x = l then (e.on s).word x else (e.on s).word x
            rw [ite_self, ite_self]; rfl
          · refine .of_eq ?_
            change ((s.devPending.find? fun p => p.2.2.loc = l).elim s.freshFree _).filter _ = (s.devPending.find? fun
                p => p.2.2.loc = l).elim _ _
            rw [ho]; rfl
          · refine .of_eq ?_
            change _ ++ (s.devPending.find? fun p => p.2.2.loc = l).elim s.bypass _ = (s.devPending.find? fun p =>
                p.2.2.loc = l).elim _ _
            rw [ho]; rfl
          · refine .of_eq ?_
            change _ ++ ((s.devPending.find? fun p => p.2.2.loc = l).elim s.dirty _).filter _ = (s.devPending.find?
                fun p => p.2.2.loc = l).elim _ _
            rw [ho]; rfl
      | some q =>
          refine ⟨.mk .., ?_, rfl, ⟨?_, ?_, ?_, .refl _, .refl _, .refl _, .refl _, .refl _⟩⟩
          · funext x
            change (if e.at_ x = true then e.value x else if x = l then (s.devPending.find? fun p => p.2.2.loc =
                l).elim (s.word x) _
              else s.word x) = if x = l then (s.devPending.find? fun p => p.2.2.loc = l).elim ((e.on s).word x) _ else
                  (e.on s).word x
            rw [ho]
            by_cases h1 : x = l
            · rw [if_pos h1, if_pos h1, h1, hc.at_ l hr]; rfl
            · rw [if_neg h1, if_neg h1]; rfl
          · change (((s.devPending.find? fun p => p.2.2.loc = l).elim s.freshFree _).filter _).Perm
                ((s.devPending.find? fun p => p.2.2.loc = l).elim _ _)
            rw [ho]
            exact perm_pass _ _ _
          · change (_ ++ (s.devPending.find? fun p => p.2.2.loc = l).elim s.bypass _).Perm ((s.devPending.find? fun p
                => p.2.2.loc = l).elim _ _)
            rw [ho]
            change (e.bypass ++ ((q.1, l, s.word l, false) :: s.bypass)).Perm
              ((q.1, l, (e.on s).word l, false) :: (e.bypass ++ s.bypass))
            rw [word hr]
            exact perm_front _ [_] _
          · change (_ ++ ((s.devPending.find? fun p => p.2.2.loc = l).elim s.dirty _).filter _).Perm
                ((s.devPending.find? fun p => p.2.2.loc = l).elim _ _)
            rw [ho]
            exact perm_grow _ [_] _ _ fun b hb => by cases List.mem_singleton.mp hb; exact gone hr
  | drainDevTo d via ev v =>
      have hr : (Step.drainDevTo d via ev v).actsAt s ev.loc = true := by
        change ((ev.loc == ev.loc) || false) = true; rw [beq_self_eq_true]; rfl
      refine ⟨.mk .., ite_word fun x h1 h2 => ne hr h2 h1, rfl, ⟨perm_pass _ _ _, ?_,
        perm_grow _ [_] _ _ fun b hb => by cases List.mem_singleton.mp hb; exact gone hr, .refl _, .refl _, .refl _,
        .refl _, .refl _⟩⟩
      change (e.bypass ++ ((d, ev.loc, s.word ev.loc, false) :: s.bypass)).Perm
        ((d, ev.loc, (e.on s).word ev.loc, false) :: (e.bypass ++ s.bypass))
      rw [word hr]
      exact perm_front _ [_] _
  | resetDev d =>
      have hr : ∀ l, e.at_ l = false := fun l => hc.at_ l rfl
      have hg : ∀ l, e.gone l = false := fun l => hc.gone l rfl
      have hd : ∀ p ∈ e.dirty, False := fun p h => Bool.false_ne_true ((hr _).symm.trans (he.dirty p h))
      refine ⟨.mk .., ?_, ?_, ⟨perm_pass _ _ _, .refl _,
        perm_drop _ _ _ _ fun p h => (hd p h).elim, .refl _, .refl _, .refl _, .refl _, .refl _⟩⟩
      · exact ite_word fun l _ h2 => Bool.false_ne_true ((hr l).symm.trans h2)
      · exact ite_word fun l _ h2 => Bool.false_ne_true ((hg l).symm.trans h2)
  | _ => exact ⟨.mk .., rfl, rfl, ⟨.refl _, .refl _, .refl _, .refl _, .refl _, .refl _, .refl _, .refl _⟩⟩

end Gabbro.Core.Ref
