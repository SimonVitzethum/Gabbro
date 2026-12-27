module

public import Core.Lang.M0a.Proofs.Place.Words
public import Core.Lang.M0a.Proofs.Place.Reads
public import Core.Lang.M0a.Image.Model
public import Core.Trusted.Goal.Legs2
public import Core.Trusted.Proofs.Runs.Flow.Clock.ClockFlowRun
public import Core.Trusted.Axiomatic.Sites

/-
  The effects of a run follow the sites of the text on machines A and B for every text at all, refused or ill-formed
  ones too, from every start, on every hardware, as long as the code is the elaboration of the text alone: the effect of
  a step or an event is the one its instruction names, and the elaboration places the instruction of a line once.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

section count

variable {α β : Type} {f : α → List β}

/-- The place of a line's sites among all of them. -/
theorem count_get : ∀ {ls : List α} {m : Nat} {l : α} {e : β}, ls[m]? = some l → f l = [e] →
    (ls.flatMap f)[((ls.take m).flatMap f).length]? = some e
  | [], _, _, _, h, _ => by cases h
  | l :: ls, 0, _, e, h, he => by
    cases h
    rw [List.flatMap_cons, he]
    rfl
  | l :: ls, m + 1, _, e, h, he => by
    have := count_get (ls := ls) (m := m) h he
    rw [List.take_succ_cons, List.flatMap_cons, List.flatMap_cons, List.length_append,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact this

theorem count_lt {ls : List α} {m n : Nat} {l : α} {e : β} (h : ls[m]? = some l) (he : f l = [e]) (hn : m < n) :
    ((ls.take m).flatMap f).length < ((ls.take n).flatMap f).length := by
  have h1 : (ls.take n)[m]? = some l := by rw [List.getElem?_take, if_pos hn]; exact h
  have h2 := (List.getElem?_eq_some_iff.mp (count_get h1 he)).1
  rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hn)] at h2
  exact h2

/-- Every site is the first of a line, where a line has at most one. -/
theorem count_all (h1 : ∀ l, (f l).length ≤ 1) : ∀ {ls : List α} {s : Nat}, s < (ls.flatMap f).length →
    ∃ m l e, ls[m]? = some l ∧ f l = [e] ∧ ((ls.take m).flatMap f).length = s
  | [], _, h => by cases h
  | l :: ls, s, h => by
    rw [List.flatMap_cons, List.length_append] at h
    have on : ∀ {n}, (f l).length = n → n ≤ s → ∃ m l' e, (l :: ls)[m]? = some l' ∧ f l' = [e] ∧
        (((l :: ls).take m).flatMap f).length = s := fun {n} hn hs => by
      obtain ⟨m, l', e, h2, h3, h4⟩ := count_all h1 (ls := ls) (s := s - n) (by omega)
      refine ⟨m + 1, l', e, h2, h3, ?_⟩
      rw [List.take_succ_cons, List.flatMap_cons, List.length_append, h4, hn]
      omega
    cases hf : f l with
    | nil => exact on (by rw [hf]; rfl) (Nat.zero_le _)
    | cons e es =>
      have h5 := h1 l
      rw [hf, List.length_cons] at h5
      have h6 : es = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst h6
      cases s with
      | zero => exact ⟨0, l, e, rfl, hf, rfl⟩
      | succ s => exact on (n := 1) (by rw [hf]; rfl) (by omega)

end count

theorem gather_from {α : Type} {g : Nat → List α} {x : α} : ∀ {n s pc : Nat}, (gather g s n)[pc]? = some x →
    ∃ i j : Nat, i < n ∧ (g (s + i))[j]? = some x ∧ pc = (gather g s i).length + j
  | 0, _, _, h => by cases h
  | n + 1, s, pc, h => by
    rw [gather] at h
    by_cases hl : pc < (g s).length
    · rw [List.getElem?_append_left hl] at h
      exact ⟨0, pc, Nat.succ_pos _, h, (Nat.zero_add _).symm⟩
    · rw [List.getElem?_append_right (Nat.not_lt.mp hl)] at h
      obtain ⟨i, j, h1, h2, h3⟩ := gather_from h
      refine ⟨i + 1, j, Nat.succ_lt_succ h1, by rw [show s + (i + 1) = s + 1 + i by omega]; exact h2, ?_⟩
      rw [gather, List.length_append]
      omega

/-- An instruction of an expression names no effect. -/
theorem expr_silent (names : List (List Char)) : ∀ (e : Expr) (r t : Reg), ∀ i ∈ compileExpr names e r t,
    effectNamed i = none
  | .lit _, _, _, i, h => by rw [List.mem_singleton.mp h]; rfl
  | .reg _, _, _, i, h => by rw [List.mem_singleton.mp h]; rfl
  | .bin _ a b, r, t, i, h => by
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact expr_silent names a _ _ i h
      · exact expr_silent names b _ _ i h
    · rw [List.mem_singleton.mp h]; rfl

/-- What the fragment of a line holds: the instruction of the line under its number, or one that names no effect. -/
theorem fragment_fine {text : String} {fs : List LineForm} {addr : Nat → Nat} {i j : Nat} {f : LineForm}
    {x : Option Instr × Option Nat} (h : (lineFragment text fs addr i f)[j]? = some x) :
    (∃ s, f = .atom s ∧ j = 0 ∧ x = (some (elaborateStmt (namedRegs text) (s.relocate addr)), some i)) ∨
      x.2 = none ∧ ∀ ins, x.1 = some ins → effectNamed ins = none := by
  have h1 := List.mem_of_getElem? h
  have two : ∀ {a b : Option Instr × Option Nat}, x ∈ [a, b] → x = a ∨ x = b := fun h =>
    (List.mem_cons.mp h).imp_right List.mem_singleton.mp
  cases f with
  | empty => cases h1
  | bad => rw [List.mem_singleton.mp h1]; exact .inr ⟨rfl, nofun⟩
  | atom s =>
    refine .inl ⟨s, rfl, ?_, List.mem_singleton.mp h1⟩
    exact Nat.lt_one_iff.mp (List.getElem?_eq_some_iff.mp h).1
  | assign r e =>
    obtain ⟨ins, h2, rfl⟩ := List.mem_map.mp h1
    refine .inr ⟨rfl, fun _ h3 => ?_⟩
    cases h3
    exact expr_silent _ _ _ _ _ h2
  | ifL r | whileL r =>
    refine .inr ?_
    simp only [lineFragment] at h1
    split at h1 <;> rcases two h1 with rfl | rfl <;> exact ⟨rfl, fun _ h => by cases h; try rfl⟩
  | elseL | endL =>
    refine .inr ?_
    simp only [lineFragment] at h1
    split at h1 <;> rw [List.mem_singleton.mp h1] <;> exact ⟨rfl, fun _ h => by cases h; try rfl⟩

/-- The address of line `n`. -/
abbrev placeOf (text : String) (n : Nat) : Nat := addrIn ((lineForms text).map (sizeIn text)) n

/-- What stands at an address of the elaboration. -/
theorem placed_fine {text : String} {pc : Nat} {x : Option Instr × Option Nat} (h : (placed text)[pc]? = some x) :
    (∃ n s, (lineForms text)[n]? = some (.atom s) ∧ pc = placeOf text n ∧
      x = (some (elaborateStmt (namedRegs text) (s.relocate (placeOf text))), some n)) ∨
      x.2 = none ∧ ∀ ins, x.1 = some ins → effectNamed ins = none := by
  rw [placed_eq] at h
  obtain ⟨i, j, h1, h2, h3⟩ := gather_from h
  rw [Nat.zero_add, placeAt, List.getElem?_eq_getElem h1] at h2
  rw [length_gather text _ i (Nat.le_of_lt h1)] at h3
  rcases fragment_fine h2 with ⟨s, h4, rfl, h5⟩ | h4
  · exact .inl ⟨i, s, by rw [List.getElem?_eq_getElem h1, h4], h3, h5⟩
  · exact .inr h4

theorem relocate_effect (names : List (List Char)) (addr : Nat → Nat) (s : Stmt) :
    effectNamed (elaborateStmt names (s.relocate addr)) = effectNamed (elaborateStmt names s) := by
  cases s <;> rfl

/-- A line with a brace is no instruction. -/
theorem block_atom {o c : Nat} {ws : List (List Char)} {s : Stmt} (h : blockForm o c ws = .atom s) : False := by
  have bad : LineForm.bad = .atom s → False := fun h => (by cases h)
  rcases o with _ | _ | o
  · rcases c with _ | _ | c
    · exact bad h
    · rcases ws with _ | ⟨w, ws⟩
      · have h : LineForm.endL = .atom s := h
        cases h
      · exact bad h
    · exact bad h
  · rcases c with _ | _ | c
    · rcases ws with _ | ⟨w, _ | ⟨r, _ | ⟨q, ws⟩⟩⟩
      · exact bad h
      · exact bad h
      · have h : (if w == "if".toList then LineForm.ifL (parseOperand r)
            else if w == "while".toList then .whileL (parseOperand r) else .bad) = .atom s := h
        split at h
        · cases h
        · split at h <;> cases h
      · exact bad h
    · rcases ws with _ | ⟨w, _ | ⟨r, ws⟩⟩
      · exact bad h
      · have h : (if w == "else".toList then LineForm.elseL else .bad) = .atom s := h
        split at h <;> cases h
      · exact bad h
    · exact bad h
  · exact bad h

/-- A line read as an instruction: its words, the effect they name, and that it is no line of the header. -/
theorem atom_line {line : List Char} {s : Stmt} (h : classifyLine line = .atom s) (names : List (List Char)) :
    lineSites line = ((effectNamed (elaborateStmt names s)).map fun e => [e]).toList ∧ headerLine line = false := by
  have h1 : line.all (fun ch => isWordChar ch || isSepChar ch) = true ∧ parseLine line = some s := by
    unfold classifyLine at h
    dsimp only at h
    split at h
    · split at h
      · exact (block_atom h).elim
      · cases h
    · split at h
      · split at h
        · split at h <;> cases h
        · cases h
      · split at h
        · rename_i ha
          split at h
          · rename_i hp
            cases h
            exact ⟨ha, hp⟩
          · split at h <;> cases h
        · cases h
  have h2 := h1.2
  rw [parseLine, if_pos h1.1] at h2
  cases hw : splitChars (fun ch => !isWordChar ch) line with
  | nil => rw [hw] at h2; cases h2
  | cons w rest =>
    rw [hw] at h2
    have h3 := parse_fine h2
    constructor
    · rw [lineSites, h, hw]
      show (effectsOfWord w).map _ = _
      rw [h3.1 names]
      cases effectNamed (elaborateStmt names s) <;> rfl
    · have h4 : wordsOf line = w :: rest := by
        rw [← hw]
        unfold wordsOf splitChars
        refine congrArg _ (List.foldr_ext _ _ _ fun ch hc acc => ?_)
        have h5 := List.all_eq_true.mp h1.1 ch hc
        have h6 : isSepChar ch = !isWordChar ch := by
          cases h7 : isWordChar ch with
          | true => rw [isSepChar, h7]; rfl
          | false => rw [h7] at h5; exact h5
        rw [h6]
      exact headerLine_false h4 h3.2

/-- The lines of the text behind its header. -/
theorem line_behind {text : String} {n : Nat} {s : Stmt} (h : (lineForms text)[n]? = some (.atom s)) :
    ∃ line m, (progLinesOf text)[m]? = some line ∧ classifyLine line = .atom s ∧
      n = (rawLines text).length - (progLinesOf text).length + m := by
  rw [lineForms, List.getElem?_map] at h
  obtain ⟨line, h1, h2⟩ := Option.map_eq_some_iff.mp h
  have hd : rawLines text = (rawLines text).takeWhile headerLine ++ progLinesOf text :=
    (List.takeWhile_append_dropWhile (p := headerLine)).symm
  have hn : ((rawLines text).takeWhile headerLine).length ≤ n := Nat.not_lt.mp fun hl => by
    rw [hd, List.getElem?_append_left hl] at h1
    have h3 := List.all_eq_true.mp List.all_takeWhile _ (List.mem_of_getElem? h1)
    rw [(atom_line h2 []).2] at h3
    cases h3
  have hl := congrArg List.length hd
  rw [List.length_append] at hl
  refine ⟨line, n - ((rawLines text).takeWhile headerLine).length, ?_, h2, by omega⟩
  rw [hd, List.getElem?_append_right hn] at h1
  exact h1

/-- The site of the line of an instruction: none where the instruction names no effect. -/
theorem site_line {text : String} {n : Nat} {s : Stmt} (h : (lineForms text)[n]? = some (.atom s))
    (names : List (List Char)) : (effectNamed (elaborateStmt names s) = none ∧ siteOfText text n = none) ∨
      ∃ e m line, effectNamed (elaborateStmt names s) = some e ∧ (progLinesOf text)[m]? = some line ∧
        lineSites line = [[e]] ∧ n = (rawLines text).length - (progLinesOf text).length + m ∧
        siteOfText text n = some (((progLinesOf text).take m).flatMap lineSites).length := by
  obtain ⟨line, m, h1, h2, h3⟩ := line_behind h
  have h4 := (atom_line h2 names).1
  have h5 : siteOfText text n = if (lineSites line).isEmpty then none
      else some (((progLinesOf text).take m).flatMap lineSites).length := by
    unfold siteOfText
    show (if n < (rawLines text).length - (progLinesOf text).length then none else _) = _
    rw [if_neg (by omega)]
    show (match (progLinesOf text)[n - ((rawLines text).length - (progLinesOf text).length)]? with
      | some line => if (lineSites line).isEmpty then none else
        some (((progLinesOf text).take (n - ((rawLines text).length - (progLinesOf text).length))).flatMap
          lineSites).length
      | none => none) = _
    rw [show n - ((rawLines text).length - (progLinesOf text).length) = m by omega, h1]
  cases he : effectNamed (elaborateStmt names s) with
  | none =>
    rw [he] at h4
    exact .inl ⟨rfl, by rw [h5, h4]; rfl⟩
  | some e =>
    rw [he] at h4
    exact .inr ⟨e, m, line, rfl, h1, h4, h3, by rw [h5, h4]; rfl⟩

/-- What stands at an address and the site of the address: the site names what the instruction names. -/
theorem site_at {text : String} {pc : Nat} {i : Instr} (h : (elaborateText text).instr pc = some i) :
    (effectNamed i = none ∧ siteOfAddr text pc = none) ∨
      ∃ e k, effectNamed i = some e ∧ siteOfAddr text pc = some k ∧ (sitesOf text)[k]? = some [e] := by
  obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.mp (show ((placed text)[pc]?).bind Prod.fst = some i from h)
  have h3 : siteOfAddr text pc = x.2.bind (siteOfText text) := by
    rw [siteOfAddr, lineOfAddr, h1]
    rfl
  rcases placed_fine h1 with ⟨n, s, h4, _, h5⟩ | ⟨h4, h5⟩
  · rw [h5] at h2 h3
    cases h2
    rw [relocate_effect]
    rcases site_line h4 (namedRegs text) with ⟨h6, h7⟩ | ⟨e, m, line, h6, h7, h8, _, h9⟩
    · exact .inl ⟨h6, h3.trans h7⟩
    · exact .inr ⟨e, _, h6, h3.trans h9, count_get h7 h8⟩
  · refine .inl ⟨h5 _ h2, ?_⟩
    rw [h3, h4]
    rfl

/-- An address with a site is the address of the line of the site. -/
theorem site_addr {text : String} {pc k : Nat} (h : siteOfAddr text pc = some k) :
    ∃ m line e, (progLinesOf text)[m]? = some line ∧ lineSites line = [e] ∧
      k = (((progLinesOf text).take m).flatMap lineSites).length ∧
        pc = placeOf text ((rawLines text).length - (progLinesOf text).length + m) := by
  obtain ⟨n, h1, h2⟩ := Option.bind_eq_some_iff.mp (show (lineOfAddr text pc).bind (siteOfText text) = some k from h)
  obtain ⟨x, h3, h4⟩ := Option.bind_eq_some_iff.mp (show ((placed text)[pc]?).bind Prod.snd = some n from h1)
  rcases placed_fine h3 with ⟨n', s, h5, h6, h7⟩ | ⟨h5, _⟩
  · rw [h7] at h4
    cases h4
    rcases site_line h5 [] with ⟨_, h8⟩ | ⟨e, m, line, _, h8, h9, h10, h11⟩
    · rw [h8] at h2
      cases h2
    · refine ⟨m, line, [e], h8, h9, ?_, by rw [← h10]; exact h6⟩
      exact Option.some.inj (h2.symm.trans h11)
  · rw [h5] at h4
    cases h4

/-- A line has one site or none. -/
theorem sites_few (line : List Char) : (lineSites line).length ≤ 1 := by
  cases h : classifyLine line with
  | atom s =>
    rw [(atom_line h []).1]
    cases effectNamed (elaborateStmt [] s) <;> first | exact Nat.zero_le _ | exact Nat.le_refl _
  | _ => rw [lineSites, h]; exact Nat.zero_le _

/-- Every site of a text has one address. -/
theorem sites_once (text : String) : (∀ k, k < (sitesOf text).length → ∃ pc, siteOfAddr text pc = some k) ∧
    ∀ pc pc' k, siteOfAddr text pc = some k → siteOfAddr text pc' = some k → pc = pc' := by
  constructor
  · intro k hk
    obtain ⟨m, line, e, h1, h2, h3⟩ := count_all sites_few hk
    have hd : rawLines text = (rawLines text).takeWhile headerLine ++ progLinesOf text :=
      (List.takeWhile_append_dropWhile (p := headerLine)).symm
    have hl := congrArg List.length hd
    rw [List.length_append] at hl
    generalize hq : ((rawLines text).takeWhile headerLine).length = q at hl
    have h4 : (rawLines text)[q + m]? = some line := by
      rw [hd, List.getElem?_append_right (by omega), hq, Nat.add_sub_cancel_left]
      exact h1
    cases hf : classifyLine line with
    | atom s =>
      have h5 : (lineForms text)[q + m]? = some (.atom s) := by
        rw [lineForms, List.getElem?_map, h4]
        exact congrArg some hf
      refine ⟨placeOf text (q + m), ?_⟩
      have h6 := placed_line h5 (j := 0) (x := (some (elaborateStmt (namedRegs text) (s.relocate (placeOf text))),
        some (q + m))) rfl
      rw [Nat.add_zero] at h6
      have h7 : siteOfAddr text (placeOf text (q + m)) = siteOfText text (q + m) := by
        rw [siteOfAddr, lineOfAddr, h6]
        rfl
      rw [h7]
      rcases site_line h5 [] with ⟨h8, _⟩ | ⟨_, m', _, _, _, _, h8, h9⟩
      · have h9 := (atom_line hf []).1
        rw [h8, h2] at h9
        cases h9
      · have : m' = m := by omega
        subst this
        rw [h9, h3]
    | _ => rw [lineSites, hf] at h2; cases h2
  · intro pc pc' k h1 h2
    obtain ⟨m, l, e, h3, h4, h5, h6⟩ := site_addr h1
    obtain ⟨m', l', e', h3', h4', h5', h6'⟩ := site_addr h2
    have hm : m = m' := by
      rcases Nat.lt_trichotomy m m' with hl | hl | hl
      · have := count_lt h3 h4 hl
        omega
      · exact hl
      · have := count_lt h3' h4' hl
        omega
    rw [h6, h6', hm]

/-- On machine B an event of an instruction has the effect the instruction names. -/
theorem emits_effect {x : Axiomatic.Execution} {hw : Hw} {dur : Instr → Nat} {c : Ctx} {n : Nat} {t t' : Axiomatic.TCtl}
    {i : Instr} {e : Axiomatic.Ev} (h : Axiomatic.Emits x hw dur c n t i e t') : e.effect = effectNamed i := by
  cases h <;> rfl

/-- An instruction without an event names no effect. -/
theorem silent_effect {x : Axiomatic.Execution} {f : Nat → Nat → Nat} {c : Ctx} {n : Nat} {t t' : Axiomatic.TCtl}
    {i : Instr} (h : Axiomatic.Silent x f c n t i t') : effectNamed i = none := by
  cases h <;> rfl

/-- **The effects of a run follow the sites of the text, for every text.** The text may be refused or ill-formed, the
    start, the declarations and the hardware are free: the leg says what the elaboration does with the lines of a text,
    and nothing about its runs. -/
theorem effects_always (text : String) (decl : Decl) (hw : Hw) (u₀ : CSys) (dev : Ctx → Bool) :
    EffectsFaithful (CStep (elaborateText text) decl hw) u₀ (sitesOf text) (siteOfAddr text) dev := by
  refine ⟨(sites_once text).1, (sites_once text).2, fun tr ht k c r v d cell w rd hk _ => ?_⟩
  obtain ⟨i, l, h1, _, h2⟩ := acted (ht.step_at hk)
  rw [exec_effect h2]
  rcases site_at h1 with ⟨h3, h4⟩ | ⟨e, q, h3, h4, h5⟩
  · rw [h3, h4]
    exact ⟨nofun, nofun⟩
  · rw [h3, h4]
    refine ⟨fun ef he => ⟨q, [e], rfl, h5, ?_⟩, fun q' es hq hs => ⟨e, rfl, ?_⟩⟩
    · cases he
      exact List.mem_singleton.mpr rfl
    · cases hq
      rw [h5] at hs
      cases hs
      exact List.mem_singleton.mpr rfl

/-- **The same on machine B, for all sets of executions.** -/
theorem effects_alwaysB (text : String) (E : Axiomatic.Execution → Prop) (hw : Hw) (out dev : Ctx → Bool) :
    Axiomatic.EffectsFaithfulB E (elaborateText text) hw out (sitesOf text) (siteOfAddr text) dev := by
  refine ⟨(sites_once text).1, (sites_once text).2, fun x _ c evs u rest ins _ _ _ _ t0 _ _ _ hi => ?_⟩
  rcases site_at hi with ⟨h3, h4⟩ | ⟨e, q, h3, h4, h5⟩
  · rw [h4]
    refine ⟨fun w i e t' ef hem he => ?_, nofun⟩
    rw [emits_effect hem, h3] at he
    cases he
  · rw [h4]
    refine ⟨fun w i e' t' ef hem he => ⟨q, [e], rfl, h5, ?_⟩, fun q' es hq hs => ?_⟩
    · rw [emits_effect hem, h3] at he
      cases he
      exact List.mem_singleton.mpr rfl
    · cases hq
      rw [h5] at hs
      cases hs
      refine ⟨fun h => ?_, fun t' h => ?_, fun w i e' t' hem => ⟨e, (emits_effect hem).trans h3,
        List.mem_singleton.mpr rfl⟩⟩
      · rw [h] at h3
        cases h3
      · rw [silent_effect h] at h3
        cases h3

/-- The code of a text without a device is its elaboration. -/
theorem code_undeviced {p : String} (hd : devicesOfText p = []) : stage.code p = elaborateText p := by
  show Gabbro.Core.LibAB.withDevices _ _ (devicesOfText p) = _
  rw [hd]
  rfl

/-- The leg of the goal on machine A holds of every text without a device, from every start and on every hardware. -/
theorem effects_undeviced {p : String} (hd : devicesOfText p = []) (h : Hw) (u₀ : CSys) :
    EffectsFaithful (stage.step p h) u₀ (sitesOf p) (stage.siteOf p) (deviceCtx p) := by
  have h1 := effects_always p (stage.decl p) h u₀ (deviceCtx p)
  rw [← code_undeviced hd] at h1
  exact h1

/-- And on machine B, for all sets of executions. -/
theorem effects_undevicedB {p : String} (hd : devicesOfText p = []) (E : Axiomatic.Execution → Prop) (h : Hw) :
    Axiomatic.EffectsFaithfulB E (stage.code p) h (stage.decl p).outside (sitesOf p) (stage.siteOf p)
      (deviceCtx p) := by
  rw [code_undeviced hd]
  exact effects_alwaysB p E h _ _

end Gabbro.Core.Lang.M0a
