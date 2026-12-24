module

public import Core.Trusted.Proofs.Ideal.Move.Cross
public import Core.Trusted.Goal.Legs2

/-
  The hidden steps of an instruction. Each is an edit of memory (`editOf`), and it can be made before a step of somebody
  else that acts on none of its words (`Exec.earlier`), with the same outcome.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The step an instruction makes is one a unit may hide: a plain access, an erasure, a use of a key, a comparison, the
    check of a clause, or none. -/
def Hides : Option Step → Prop
  | none | some (.access ..) | some (.erase ..) | some (.crypto ..) | some (.wrap ..) | some (.ctEq ..)
    | some (.clause ..) => True
  | _ => False

/-- The edit that changes nothing. -/
def Edit.none : Edit := ⟨fun _ => false, fun _ => 0, fun _ => false, [], [], [], [], [], [], [],
  fun _ => false⟩

/-- The edit of memory a hidden step makes in `s`. -/
def editOf (s : State) : Option Step → Edit
  | some (.access c via ev _ _) => if ev.kind.writes then
      { Edit.none with
        at_ := fun l => l == ev.loc, value := fun _ => ev.value, bypass := [(c, ev.loc, s.word ev.loc, false)],
        dirty := [(ev.loc, ev.value)], written := [(c, ev.loc)],
        secretWrites := if 0 < ev.label then [(s.dom c, ev.loc, via.loc, via.gen)] else [],
        stays := fun _ => decide (ev.part ≠ {}) } else .none
  | some (.erase c via) =>
      let size := (s.cells via.loc).elim 1 Cell.size
      { Edit.none with
        at_ := fun l => decide (via.loc ≤ l ∧ l < via.loc + size), gone := fun l => decide (via.loc ≤ l ∧
            l < via.loc + size),
        bypass := (List.range size).map fun k => (c, via.loc + k, s.word (via.loc + k), false) }
  | some (.crypto _ key nonce _ _ _) =>
      { Edit.none with
        noncesSeen := match nonce with | some n => [((key.loc, key.gen), s.word n)] | none => []
        keysUsed := [(key.loc, key.gen)]
        keysOnce := match nonce with | some _ => [] | none => [(key.loc, key.gen)] }
  | _ => .none

theorem filter_all {α : Type _} (L : List α) : L.filter (fun _ => true) = L := List.filter_eq_self.mpr fun _ _ => rfl

theorem Edit.none_on (s : State) : Alike s (Edit.none.on s) :=
  ⟨.mk .., rfl, rfl, ⟨.of_eq (filter_all _).symm, .refl _, .of_eq (filter_all _).symm, .of_eq (filter_all _).symm,
    .of_eq (filter_all _).symm, .refl _, .refl _, .refl _⟩⟩

theorem Edit.frame (e : Edit) (s : State) : Framed s (e.on s) := .mk ..

theorem Edit.alike (e : Edit) {s s' : State} (h : Alike s s') : Alike (e.on s) (e.on s') := by
  obtain ⟨hf, hw, hd, hb⟩ := h
  refine ⟨?_, ?_, ?_, ⟨hb.1.filter _, .append_left _ hb.2, .append_left _ (hb.3.filter _),
      .append_left _ (hb.4.filter _),
    .append_left _ (hb.5.filter _), .append_left _ hb.6, .append_left _ hb.7, .append_left _ hb.8⟩⟩
  · exact (e.frame s).symm.trans (hf.trans (e.frame s'))
  · funext l
    change (if e.at_ l = true then e.value l else s.word l) = if e.at_ l = true then e.value l else s'.word l
    rw [hw]
  · funext l
    change (if e.gone l = true then 0 else s.durable l) = if e.gone l = true then 0 else s'.durable l
    rw [hd]

/-- A hidden step is its edit. -/
theorem editOf_alike (s : State) {r : Option Step} (h : Hides r) : Alike (applyOpt s r) ((editOf s r).on s) := by
  cases r with
  | none => exact Edit.none_on s
  | some r =>
      cases r with
      | access c via ev auth dur =>
          obtain ⟨ctx, kind, loc, order, value, rf, width, ty, label, part, base, exch⟩ := ev
          have hw : Alike (applyOpt s (some (.access c via ⟨ctx, .write, loc, order, value, rf, width, ty, label, part,
              base, exch⟩ auth
              dur))) ((editOf s (some (.access c via ⟨ctx, .write, loc, order, value, rf, width, ty, label, part, base,
                  exch⟩
                  auth
              dur))).on s) := by
            refine ⟨.mk .., ?_, rfl, ⟨?_, .refl _, .cons _ (.of_eq (filter_all _).symm), ?_,
              .cons _ (.of_eq (filter_all _).symm), .refl _, .refl _, .refl _⟩⟩
            · funext l
              change (if l = loc then value else s.word l) = if (l == loc) = true then value else s.word l
              by_cases h1 : l = loc
              · rw [if_pos h1, if_pos (beq_iff_eq.mpr h1)]
              · rw [if_neg h1, if_neg fun h2 => h1 (beq_iff_eq.mp h2)]
            · refine .of_eq (List.filter_congr fun l _ => ?_)
              change decide (l ≠ loc ∨ part ≠ {}) = (!(l == loc) || decide (part ≠ {}))
              by_cases h1 : l = loc
              · rw [beq_iff_eq.mpr h1]
                exact decide_eq_decide.mpr ⟨fun h => h.resolve_left fun h2 => h2 h1, .inr⟩
              · rw [decide_eq_true (Or.inl h1), beq_eq_false_iff_ne.mpr h1]; rfl
            · refine .of_eq ?_
              change (if (true && decide (0 < label)) = true then _ else _) =
                (if 0 < label then [(s.dom c, loc, via.loc, via.gen)] else []) ++ s.secretWrites.filter fun _ => true
              rw [filter_all]
              by_cases h1 : 0 < label
              · rw [if_pos h1, if_pos (by rw [decide_eq_true h1]; rfl)]; rfl
              · rw [if_neg h1, if_neg (by rw [decide_eq_false h1]; exact Bool.false_ne_true)]; rfl
          cases kind with
          | read => exact ⟨.mk .., rfl, rfl, ⟨.of_eq (filter_all _).symm, .refl _, .of_eq (filter_all _).symm,
              .of_eq (filter_all _).symm, .of_eq (filter_all _).symm, .refl _, .refl _, .refl _⟩⟩
          | write => exact hw
          | rmw => exact ⟨.mk .., hw.2, hw.3, ⟨hw.4.1, hw.4.2, hw.4.3, hw.4.4, hw.4.5, .refl _, .refl _, .refl _⟩⟩
      | erase c via => exact ⟨.mk .., rfl.trans (funext fun l => by
          change (if via.loc ≤ l ∧ l < via.loc + (s.cells via.loc).elim 1 Cell.size then 0 else s.word l) =
            if decide (via.loc ≤ l ∧ l < via.loc + (s.cells via.loc).elim 1 Cell.size) = true then 0 else s.word l
          by_cases h1 : via.loc ≤ l ∧ l < via.loc + (s.cells via.loc).elim 1 Cell.size
          · rw [if_pos h1, if_pos (decide_eq_true h1)]
          · rw [if_neg h1, if_neg fun h2 => h1 (decide_eq_true_iff.mp h2)]), funext fun l => by
          change (if via.loc ≤ l ∧ l < via.loc + (s.cells via.loc).elim 1 Cell.size then 0 else s.durable l) =
            if decide (via.loc ≤ l ∧ l < via.loc + (s.cells via.loc).elim 1 Cell.size) = true then 0 else s.durable l
          by_cases h1 : via.loc ≤ l ∧ l < via.loc + (s.cells via.loc).elim 1 Cell.size
          · rw [if_pos h1, if_pos (decide_eq_true h1)]
          · rw [if_neg h1, if_neg fun h2 => h1 (decide_eq_true_iff.mp h2)],
          ⟨.of_eq (List.filter_congr fun _ _ => (Bool.or_false _).symm), .refl _, .refl _, .refl _, .refl _, .refl _,
              .refl _, .refl _⟩⟩
      | crypto c key nonce purpose auth dur =>
          cases nonce <;> exact ⟨.mk .., rfl, rfl, ⟨.of_eq (filter_all _).symm, .refl _, .of_eq (filter_all _).symm,
            .of_eq (filter_all _).symm, .of_eq (filter_all _).symm, .refl _, .refl _, .refl _⟩⟩
      | wrap c key dest => exact Edit.none_on s
      | ctEq c a b dur told => exact Edit.none_on s
      | clause c b => exact Edit.none_on s
      | _ => exact h.elim

theorem none_in {α : Type _} {P : α → Prop} : ∀ p ∈ ([] : List α), P p := fun _ h => absurd h List.not_mem_nil

theorem Edit.none_of (c : Ctx) : Edit.none.Of c :=
  ⟨fun _ h => absurd h Bool.false_ne_true, none_in, none_in, none_in, none_in⟩

/-- The edit of a step of `c` is one of `c`. -/
theorem editOf_of (s : State) (r : Option Step) {c : Ctx} (hc : ∀ r', r = some r' → r'.ctx = c) :
    (editOf s r).Of c := by
  cases r with
  | none => exact Edit.none_of c
  | some r =>
      cases r with
      | access d via ev auth dur =>
          cases hc _ rfl
          have hl : (ev.loc == ev.loc) = true := beq_self_eq_true _
          change Edit.Of (if ev.kind.writes = true then _ else Edit.none) d
          split
          · refine ⟨fun _ h => absurd h Bool.false_ne_true, fun p h => ?_, fun p h => ?_, fun p h => ?_, fun p h => ?_⟩
            · cases List.mem_singleton.mp h; exact ⟨rfl, hl⟩
            · cases List.mem_singleton.mp h; exact hl
            · change p ∈ (if 0 < ev.label then [(s.dom d, ev.loc, via.loc, via.gen)] else []) at h
              split at h
              · cases List.mem_singleton.mp h; exact hl
              · cases h
            · cases List.mem_singleton.mp h; exact hl
          · exact Edit.none_of _
      | erase d via =>
          cases hc _ rfl
          refine ⟨fun _ h => h, fun p h => ?_, none_in, none_in, none_in⟩
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
          exact ⟨rfl, decide_eq_true ⟨Nat.le_add_right .., Nat.add_lt_add_left (List.mem_range.mp hk) _⟩⟩
      | crypto d key nonce purpose auth dur =>
          exact ⟨fun _ h => absurd h Bool.false_ne_true, none_in, none_in, none_in, none_in⟩
      | _ => exact Edit.none_of c

/-- An edit changes only words its step acts on. -/
theorem editOf_acts {s : State} {r : Option Step} (hi : (stepOf r).Inside s) {l : Loc}
    (h : (editOf s r).at_ l = true) : (stepOf r).actsAt s l = true := by
  cases r with
  | none => cases h
  | some r =>
      cases r with
      | access d via ev auth dur =>
          change Edit.at_ (if ev.kind.writes = true then _ else Edit.none) l = true at h
          split at h
          · have h1 : l = ev.loc := eq_of_beq h
            change ((ev.loc == l) || false) = true
            rw [h1, beq_self_eq_true]; rfl
          · cases h
      | erase d via =>
          obtain ⟨cell, hcell⟩ := hi
          exact covers_acts hcell (decide_eq_true_iff.mp h)
      | _ => cases h

end Gabbro.Core.Ref
