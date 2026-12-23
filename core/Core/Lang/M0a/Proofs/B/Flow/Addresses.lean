module

public import Core.Lang.M0a.Proofs.B.Flow.Sites

/-
  Lines and addresses of a tree of core text correspond: `sites_core`.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {ρ : Nat → Reg} {t : Reg}

theorem length_lines (k : KCode) : k.lines.length = k.len := by
  have := length_forms k
  rwa [KCode.forms, List.length_map] at this

/-- Every instruction is that of a line, or has no effect. -/
theorem instrs_line (k : KCode) : ∀ j a, ∀ q ∈ k.instrs ρ t j a, (q.2 = none ∧ q.1.names = none) ∨
    ∃ m b, q.2 = some (j + m) ∧ k.lines[m]? = some (.atom b) ∧ q.1 = b.instr ρ := by
  induction k with
  | done => intro _ _ q h; cases h
  | set r e k ih =>
    intro j a q h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      exact .inl ⟨rfl, names_expr ρ e _ _ i hi⟩
    · rcases ih _ _ q h with h | ⟨m, b, h1, h2, h3⟩
      · exact .inl h
      · exact .inr ⟨m + 1, b, by rw [h1]; congr 1; omega, h2, h3⟩
  | atom s k ih =>
    intro j a q h
    rcases List.mem_cons.mp h with rfl | h
    · exact .inr ⟨0, s, rfl, rfl, rfl⟩
    · rcases ih _ _ q h with h | ⟨m, b, h1, h2, h3⟩
      · exact .inl h
      · exact .inr ⟨m + 1, b, by rw [h1]; congr 1; omega, h2, h3⟩
  | cond r b k ihb ihk | loop r b k ihb ihk =>
    intro j a q h
    simp only [KCode.instrs, List.mem_append, List.mem_cons] at h
    rcases h with (rfl | rfl | h) | rfl | h
    · exact .inl ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · rcases ihb _ _ q h with h | ⟨m, b', h1, h2, h3⟩
      · exact .inl h
      · exact .inr ⟨m + 1, b', by rw [h1]; congr 1; omega, at_left (xs := _ :: b.lines) h2, h3⟩
    · exact .inl ⟨rfl, rfl⟩
    · rcases ihk _ _ q h with h | ⟨m, b', h1, h2, h3⟩
      · exact .inl h
      · refine .inr ⟨b.len + 2 + m, b', by rw [h1]; congr 1; omega, ?_, h3⟩
        refine (at_right (xs := _ :: b.lines) (m := m + 1) ?_).trans h2
        rw [List.length_cons, length_lines]; omega
  | alt r b e k ihb ihe ihk =>
    intro j a q h
    simp only [KCode.instrs, List.mem_append, List.mem_cons] at h
    rcases h with ((rfl | rfl | h) | rfl | h) | rfl | h
    · exact .inl ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · rcases ihb _ _ q h with h | ⟨m, b', h1, h2, h3⟩
      · exact .inl h
      · exact .inr ⟨m + 1, b', by rw [h1]; congr 1; omega, at_left (xs := _ :: b.lines) h2, h3⟩
    · exact .inl ⟨rfl, rfl⟩
    · rcases ihe _ _ q h with h | ⟨m, b', h1, h2, h3⟩
      · exact .inl h
      · refine .inr ⟨b.len + 2 + m, b', by rw [h1]; congr 1; omega, ?_, h3⟩
        refine (at_right (xs := _ :: b.lines) (m := m + 1) ?_).trans (at_left (xs := e.lines) h2)
        rw [List.length_cons, length_lines]; omega
    · exact .inl ⟨rfl, rfl⟩
    · rcases ihk _ _ q h with h | ⟨m, b', h1, h2, h3⟩
      · exact .inl h
      · refine .inr ⟨b.len + e.len + 3 + m, b', by rw [h1]; congr 1; omega, ?_, h3⟩
        refine (at_right (xs := _ :: b.lines) (m := e.len + 1 + m + 1) ?_).trans
          ((at_right (xs := e.lines) (m := m + 1) ?_).trans h2)
        · rw [List.length_cons, length_lines]; omega
        · rw [length_lines]; omega

/-- Every instruction line has its instruction. -/
theorem line_instrs (k : KCode) : ∀ j a m b, k.lines[m]? = some (.atom b) →
    (b.instr ρ, some (j + m)) ∈ k.instrs ρ t j a := by
  induction k with
  | done => intro _ _ _ _ h; cases h
  | set r e k ih =>
    intro j a m b h
    rcases at_cons h with h | ⟨m, rfl, h⟩
    · cases h
    · have := ih (j + 1) (a + e.size) m b h
      rw [show j + 1 + m = j + (m + 1) by omega] at this
      exact List.mem_append_right _ this
  | atom s k ih =>
    intro j a m b h
    rw [KCode.instrs]
    cases m with
    | zero => cases h; exact List.mem_cons_self
    | succ m =>
      have := ih (j + 1) (a + 1) m b h
      rw [show j + 1 + m = j + (m + 1) by omega] at this
      exact List.mem_cons_of_mem _ this
  | cond r c k ihb ihk | loop r c k ihb ihk =>
    intro j a m b h
    rcases at_cases h with h | ⟨m', rfl, h'⟩
    · rcases at_cons h with h | ⟨m, rfl, h⟩
      · cases h
      · have := ihb (j + 1) (a + 2) m b h
        rw [show j + 1 + m = j + (m + 1) by omega] at this
        exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ this))
    · rcases at_cons h' with h | ⟨m, rfl, h2⟩
      · cases h
      · have := ihk (j + c.len + 2) (a + c.size + 3) m b h2
        rw [show j + c.len + 2 + m = j + ((KLine.ifL r :: c.lines).length + (m + 1)) by
          rw [List.length_cons, length_lines]; omega] at this
        exact List.mem_append_right _ (List.mem_cons_of_mem _ this)
  | alt r c e k ihb ihe ihk =>
    intro j a m b h
    rcases at_cases h with h | ⟨m', rfl, h'⟩
    · rcases at_cons h with h | ⟨m, rfl, h⟩
      · cases h
      · have := ihb (j + 1) (a + 2) m b h
        rw [show j + 1 + m = j + (m + 1) by omega] at this
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ this)))
    · rcases at_cons h' with h | ⟨m, rfl, h2⟩
      · cases h
      · rcases at_cases h2 with h3 | ⟨m', rfl, h3⟩
        · have := ihe (j + c.len + 2) (a + c.size + 3) m b h3
          rw [show j + c.len + 2 + m = j + ((KLine.ifL r :: c.lines).length + (m + 1)) by
            rw [List.length_cons, length_lines]; omega] at this
          exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ this))
        · rcases at_cons h3 with h | ⟨m, rfl, h4⟩
          · cases h
          · have := ihk (j + c.len + e.len + 3) (a + c.size + e.size + 4) m b h4
            rw [show j + c.len + e.len + 3 + m = j + ((KLine.ifL r :: c.lines).length + (e.lines.length + (m + 1) +
              1)) by
              rw [List.length_cons, length_lines, length_lines]; omega] at this
            exact List.mem_append_right _ (List.mem_cons_of_mem _ this)

/-- The line of the later of two instructions with a line is the later one. -/
def Later (q q' : Instr × Option Nat) : Prop := ∀ u v, q.2 = some u → q'.2 = some v → u < v

theorem later_bound {k : KCode} {j a u : Nat} {q : Instr × Option Nat} (h : q ∈ k.instrs ρ t j a) (hu : q.2 = some u) :
    j ≤ u ∧ u < j + k.len := by
  rcases instrs_line k j a q h with ⟨h, -⟩ | ⟨m, b, h1, h2, -⟩
  · rw [h] at hu; cases hu
  · rw [h1] at hu
    obtain ⟨h3, -⟩ := List.getElem?_eq_some_iff.mp h2
    rw [length_lines] at h3
    cases hu
    omega

theorem instrs_later (k : KCode) : ∀ j a, (k.instrs ρ t j a).Pairwise Later := by
  have no : ∀ {i : Instr} {q : Instr × Option Nat}, Later (i, none) q := fun _ _ h => by cases h
  induction k with
  | done => exact fun _ _ => .nil
  | set r e k ih =>
    intro j a
    refine List.pairwise_append.mpr ⟨?_, ih _ _, fun q hq q' _ => ?_⟩
    · exact List.pairwise_map.mpr (List.pairwise_of_forall fun _ _ => no)
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
      exact no
  | atom s k ih =>
    intro j a
    refine .cons (fun q hq u v h1 h2 => ?_) (ih _ _)
    cases h1
    exact (later_bound hq h2).1
  | cond r b k ihb ihk | loop r b k ihb ihk =>
    intro j a
    refine List.pairwise_append.mpr ⟨.cons (fun _ _ => no) (.cons (fun _ _ => no) (ihb _ _)),
      .cons (fun _ _ => no) (ihk _ _), fun q hq q' hq' u v h1 h2 => ?_⟩
    simp only [List.mem_cons] at hq hq'
    rcases hq with rfl | rfl | hq
    · cases h1
    · cases h1
    · rcases hq' with rfl | hq'
      · cases h2
      · have h3 := later_bound hq h1
        have h4 := later_bound hq' h2
        omega
  | alt r b e k ihb ihe ihk =>
    intro j a
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨.cons (fun _ _ => no) (.cons (fun _ _ => no) (ihb _ _)),
      .cons (fun _ _ => no) (ihe _ _), fun q hq q' hq' u v h1 h2 => ?_⟩, .cons (fun _ _ => no) (ihk _ _),
      fun q hq q' hq' u v h1 h2 => ?_⟩
    · simp only [List.mem_cons] at hq hq'
      rcases hq with rfl | rfl | hq
      · cases h1
      · cases h1
      · rcases hq' with rfl | hq'
        · cases h2
        · have h3 := later_bound hq h1
          have h4 := later_bound hq' h2
          omega
    · simp only [List.mem_append, List.mem_cons] at hq hq'
      rcases hq' with rfl | hq'
      · cases h2
      · have h4 := later_bound hq' h2
        rcases hq with (rfl | rfl | hq) | rfl | hq
        · cases h1
        · cases h1
        · have h3 := later_bound hq h1
          omega
        · cases h1
        · have h3 := later_bound hq h1
          omega

/-- Sites and addresses of a core text correspond: every site is performed at one address, an instruction at an
    address with a site performs the effect the site names, and one at an address without a site performs none. -/
theorem sites_core {h : List HLine} (hh : h ≠ []) (k : KCode) :
    (∀ s, s < (sitesOf (coreText h k)).length → ∃ pc, siteOfAddr (coreText h k) pc = some s) ∧
    (∀ pc pc' s, siteOfAddr (coreText h k) pc = some s → siteOfAddr (coreText h k) pc' = some s → pc = pc') ∧
    ∀ pc ins, (elaborateText (coreText h k)).instr pc = some ins →
      (siteOfAddr (coreText h k) pc = none ∧ ins.names = none) ∨
        ∃ s ef, siteOfAddr (coreText h k) pc = some s ∧ (sitesOf (coreText h k))[s]? = some [ef] ∧
          ins.names = some ef := by
  have hraw : splitCharsAll (· == '\n') (stripText 0 (coreText h k).toList) = coreLines h k := rawLines_core hh k
  have hprog : progLinesOf (coreText h k) = k.lines.map KLine.text := by
    rw [progLinesOf, hraw, dropWhile_core]
  have hsites : sitesOf (coreText h k) = k.lines.flatMap fun l => l.names.toList.map fun e => [e] := by
    rw [sitesOf, hprog, List.flatMap_map]
    exact congrArg (fun f => List.flatMap f k.lines) (funext lineSites_text)
  have hline : ∀ m, siteOfText (coreText h k) (h.length + m) = (k.lines[m]?).bind fun l =>
      if l.names = none then none else some (sitesBefore KLine.names k.lines m) := fun m => by
    have hlen : (coreLines h k).length - (k.lines.map KLine.text).length = h.length := by
      rw [coreLines, List.length_append, List.length_map, Nat.add_sub_cancel]
    unfold siteOfText
    dsimp only
    rw [hraw, hprog, hlen, if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left, List.getElem?_map]
    cases k.lines[m]? with
    | none => rfl
    | some l =>
      show (if (lineSites l.text).isEmpty = true then none else some _) = if l.names = none then none else some _
      rw [lineSites_text, ← List.map_take, List.flatMap_map, funext lineSites_text]
      cases l.names <;> rfl
  have haddr := lineOfAddr_core hh k
  have hinstr := instr_core hh k
  generalize hI : k.instrs (wordReg (coreText h k)) (tempBase (coreText h k)) h.length h.length = I at haddr hinstr
  have hsound := hI ▸ instrs_line (ρ := wordReg (coreText h k)) (t := tempBase (coreText h k)) k h.length h.length
  have hfull := hI ▸ line_instrs (ρ := wordReg (coreText h k)) (t := tempBase (coreText h k)) k h.length h.length
  have hlate := hI ▸ instrs_later (ρ := wordReg (coreText h k)) (t := tempBase (coreText h k)) k h.length h.length
  rw [hsites]
  generalize coreText h k = text at hline haddr hinstr hfull hsound ⊢
  -- the site of an address, read at the instruction there
  have hsite : ∀ n q, I[n]? = some q → siteOfAddr text (h.length + n) = q.2.bind (siteOfText text) := fun n q hq => by
    rw [siteOfAddr, haddr, if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left, hq]
    rfl
  have hback : ∀ pc s, siteOfAddr text pc = some s → ∃ n q m b, pc = h.length + n ∧ I[n]? = some q ∧
      q.2 = some (h.length + m) ∧ k.lines[m]? = some (.atom b) ∧ (b.instr id).names ≠ none ∧
        sitesBefore KLine.names k.lines m = s := fun pc s hs => by
    rcases Nat.lt_or_ge pc h.length with hl | hl
    · rw [siteOfAddr, haddr, if_pos hl] at hs; cases hs
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hl
      cases hq : I[n]? with
      | none =>
        rw [siteOfAddr, haddr, if_neg (Nat.not_lt.mpr hl), Nat.add_sub_cancel_left, hq] at hs
        cases hs
      | some q =>
        rw [hsite n q hq] at hs
        rcases hsound q (List.mem_of_getElem? hq) with ⟨h1, -⟩ | ⟨m, b, h1, h2, -⟩
        · rw [h1] at hs; cases hs
        · rw [h1] at hs
          have hs : siteOfText text (h.length + m) = some s := hs
          rw [hline, h2] at hs
          have hs : (if (b.instr id).names = none then none else some (sitesBefore KLine.names k.lines m)) = some s :=
            hs
          split at hs
          · cases hs
          · exact ⟨n, q, m, b, rfl, hq, h1, h2, by assumption, Option.some.inj hs⟩
  refine ⟨fun s hs => ?_, fun pc pc' s h1 h2 => ?_, fun pc ins hi => ?_⟩
  · obtain ⟨m, l, h1, h2, h3⟩ := sitesBefore_onto hs
    cases l with
    | atom b =>
      obtain ⟨n, h4⟩ := List.getElem?_of_mem (hfull m b h1)
      refine ⟨h.length + n, ?_⟩
      rw [hsite n _ h4]
      show siteOfText text (h.length + m) = some s
      rw [hline, h1]
      exact (if_neg h2).trans (congrArg some h3)
    | _ => exact absurd rfl h2
  · obtain ⟨n, q, m, b, rfl, h3, h4, h5, h6, h7⟩ := hback pc s h1
    obtain ⟨n', q', m', b', rfl, h3', h4', h5', h6', h7'⟩ := hback pc' s h2
    cases sitesBefore_inj h5 h5' h6 h6' (h7.trans h7'.symm)
    obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.mp h3
    obtain ⟨hn', rfl⟩ := List.getElem?_eq_some_iff.mp h3'
    have key := List.pairwise_iff_getElem.mp hlate
    rcases Nat.lt_trichotomy n n' with hlt | rfl | hlt
    · exact absurd (key n n' hn hn' hlt _ _ h4 h4') (Nat.lt_irrefl _)
    · rfl
    · exact absurd (key n' n hn' hn hlt _ _ h4' h4) (Nat.lt_irrefl _)
  · rw [hinstr] at hi
    split at hi
    · cases hi
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp ‹_›)
      rw [Nat.add_sub_cancel_left] at hi
      cases hq : I[n]? with
      | none => rw [hq] at hi; cases hi
      | some q =>
        rw [hq] at hi
        cases hi
        rw [hsite n q hq]
        rcases hsound q (List.mem_of_getElem? hq) with ⟨h1, h2⟩ | ⟨m, b, h1, h2, h3⟩
        · exact .inl ⟨by rw [h1]; rfl, h2⟩
        · rw [h1, h3, Atom.names_instr]
          show (siteOfText text (h.length + m) = none ∧ _) ∨ ∃ s ef, siteOfText text (h.length + m) = some s ∧ _
          rw [hline, h2]
          cases hb : (b.instr id).names with
          | none => exact .inl ⟨if_pos hb, rfl⟩
          | some e =>
            exact .inr ⟨_, e, if_neg fun hn => (by cases hb.symm.trans hn), sitesBefore_get h2 hb, rfl⟩

end Gabbro.Core.Lang.M0a
