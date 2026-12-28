module

public import Core.Lang.M0a.Raise
public import Core.Lang.M0a.Proofs.Decls.Search
public import Core.Lang.M0a.Proofs.Decls.Contexts
public import Core.Lang.M0a.Proofs.Place.Reads

/-
  An accepted core text is the text of a program in order, and it is well formed.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

theorem need_ok {b : Bool} {e : Refusal} {u : Unit} (h : need b e = .ok u) : b = true := by
  cases b with
  | true => rfl
  | false => cases h

theorem bind_ok {α β : Type} {x : Res α} {f : α → Res β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | error e => cases h

theorem forM_ok {α : Type} {f : α → Res Unit} : ∀ {l : List α} {u : Unit}, l.forM f = .ok u →
    ∀ x ∈ l, f x = .ok ()
  | [], _, _, x, hx => by cases hx
  | a :: l, u, h, x, hx => by
    obtain ⟨_, h1, h2⟩ := bind_ok (x := f a) (f := fun _ => l.forM f) h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact forM_ok h2 x hx

/-- What the checker found: the program is in order, a host can map its memory, and its size and its text are within the
    limits. -/
structure Prog.Ok (p : Prog) : Prop where
  accept : p.accept = .ok ()
  short : p.text.toList.length ≤ textLimit

/-- The program is in order and has one context and no lock: every line is one of a program of one context. -/
structure Prog.Lone (p : Prog) : Prop extends p.Ok where
  alone : p.code.alone = true

instance {p : Prog} : Coe p.Lone p.Ok := ⟨Prog.Lone.toOk⟩

/-- An accepted text is the text of a program in order. -/
theorem accepts_program {text : String} (h : accepts text = true) : ∃ p : Prog, p.Ok ∧ p.text = text := by
  obtain ⟨⟨p, h⟩, _⟩ := Option.isSome_iff_exists.mp h
  rw [Prog.fitsText, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨p, ⟨?_, by rw [h2]; exact h3⟩, h2⟩
  cases ha : p.accept with
  | ok u => rfl
  | error e => rw [ha] at h1; cases h1

/-- The text of every program in order is accepted. -/
theorem Prog.Ok.accepts {p : Prog} (hp : p.Ok) : accepts p.text = true := by
  obtain ⟨_, _, h⟩ := bind_ok hp.accept
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, h, _⟩ := bind_ok h
  have h1 : p.fitsText p.text = true := by
    rw [Prog.fitsText, hp.accept, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨rfl, rfl⟩, hp.short⟩
  exact miss (ofProg_finds p sizeLimit (decide_eq_true_eq.mp (need_ok h)) _ (by rw [dif_pos h1]; rfl))

/-- The checker accepts exactly the texts of the programs in order. -/
theorem accepts_iff {text : String} : Gabbro.Core.Lang.M0a.accepts text = true ↔ ∃ p : Prog, p.Ok ∧ p.text = text
    :=
  ⟨accepts_program, fun ⟨_, hp, h⟩ => h ▸ hp.accepts⟩

/-- What the compiler makes is the text of the program it read, and that program is in order. -/
theorem compile_ok {source text : String} (h : compile source = .ok text) :
    ∃ p : Prog, parse source.toList = .ok p ∧ p.Ok ∧ p.text = text := by
  obtain ⟨p, h1, h⟩ := bind_ok h
  obtain ⟨_, h2, h⟩ := bind_ok h
  obtain ⟨_, h3, h⟩ := bind_ok h
  exact ⟨p, h1, ⟨h2, decide_eq_true_eq.mp (need_ok h3)⟩, by cases h; rfl⟩

/-- Every text the compiler makes is accepted: what the goal says of accepted texts holds for all that it makes. -/
theorem compile_accepts {source text : String} (h : compile source = .ok text) :
    Gabbro.Core.Lang.M0a.accepts text = true :=
  have ⟨_, _, hp, ht⟩ := compile_ok h
  ht ▸ hp.accepts

theorem joinLines_length : ∀ {ls : List (List Char)}, (∀ l ∈ ls, l ≠ []) → ls.length ≤ (joinLines ls).length
  | [], _ => Nat.le_refl _
  | l :: ls, h => by
    have ih := joinLines_length fun x hx => h x (List.mem_cons_of_mem l hx)
    have hl := List.length_pos_iff.mpr (h l List.mem_cons_self)
    rw [joinLines, List.length_append, List.length_cons]
    split
    · rename_i he
      rw [List.isEmpty_iff.mp he, List.length_nil]
      omega
    · rw [List.length_cons]
      omega

theorem length_front (limit parties : Nat) (links questions : List Nat) :
    parties + links.length ≤ (headerLines limit parties links questions).length := by
  have h : ∀ ps : List Nat, ps.length ≤
      (ps.flatMap fun p => [HLine.outside p 0, .domain p p, .confined p]).length := by
    intro ps
    induction ps with
    | nil => exact Nat.le_refl _
    | cons p ps ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, List.length_cons]
      omega
  have h := h ((List.range parties).map (· + 1))
  rw [List.length_map, List.length_range] at h
  rw [headerLines_eq, List.length_append, List.length_append, List.length_append,
    List.length_map (as := List.zip _ _), List.length_zip, List.length_map, List.length_range,
    Nat.min_self]
  omega

theorem coreText_length (h : List HLine) (k : KCode) : h.length + k.lines.length ≤ (coreText h k).toList.length := by
  rw [coreText_toList]
  refine Nat.le_trans (Nat.le_of_eq ?_) (joinLines_length coreLines_ne)
  rw [coreLines, List.length_append, List.length_map, List.length_map]

theorem textLimit_lt : textLimit < 2 ^ 64 ∧ 32 * textLimit < 2 ^ 64 := by
  refine ⟨Nat.pow_lt_pow_right Nat.one_lt_two (by omega), ?_⟩
  show 2 ^ 5 * 2 ^ 24 < 2 ^ 64
  rw [← Nat.pow_add]
  exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)

section program

variable {p : Prog}

theorem Prog.headLines_eq : p.headLines =
    headerWith p.limit p.parties.length (p.links.map fun l => p.partyNumber l.party) p.questionNumbers p.starts
      p.bound := rfl

theorem question_link {q : Nat} (h : q ∈ p.questionNumbers) : 1 ≤ q ∧ q ≤ p.links.length := by
  obtain ⟨x, hx, h⟩ := List.mem_filterMap.mp h
  split at h
  · cases h
    exact mem_numbers (List.of_mem_zip hx).1
  · cases h

variable (hp : p.Ok)

include hp

/-- The code of each context the entry starts keeps the room and the private memory it has. -/
theorem Prog.Ok.fitsWorker {b : Body} (hb : b ∈ p.crew) :
    (p.crewCode b).workerCode.length ≤ workerRoom ∧ (p.crewCode b).words ≤ workerWords := by
  obtain ⟨_, _, h⟩ := bind_ok hp.accept
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, h, _⟩ := bind_ok h
  have h1 := List.all_eq_true.mp (need_ok h) b hb
  rw [KCode.fitsWorker, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
  exact h1

/-- What `Prog.accept` refuses by `KCode.known`: code with a line that names a context none of its lines starts. A start
    is no such line, so it is a wait without a start; a program without contexts has none. -/
theorem KCode.known_false {k : KCode} : k.known = false ↔ ∃ r ∈ k.names, k.litOf r ∉ k.starts := by
  rw [KCode.known, List.all_eq_false]
  exact exists_congr fun r => and_congr_right fun _ => not_congr List.contains_iff_mem

/-- What `Prog.accept` refuses because a context names another: a program with a context that starts one, which
    `Item.startsNone` refuses too, or waits for one. -/
theorem Prog.nameless_false {p : Prog} : (p.crew.all fun b => (p.crewCode b).names.isEmpty) = false ↔
    ∃ b ∈ p.crew, (p.crewCode b).names ≠ [] := by
  rw [List.all_eq_false]
  exact exists_congr fun b => and_congr_right fun _ => not_congr List.isEmpty_iff

omit hp in
/-- The header says something of the end of the entry only where its lines take no lock. -/
theorem Prog.unlatched (h : p.bound.1 = true ∨ p.bound.2.isSome = true) : p.code.latched = [] := by
  rw [Prog.bound] at h
  split at h
  · rename_i hl
    exact List.isEmpty_iff.mp hl
  · rcases h with h | h <;> cases h

omit hp in
/-- **The header says that the entry ends wherever its lines take no lock.** -/
theorem Prog.ending (h : p.code.latched = []) : p.bound.1 = true := by
  rw [Prog.bound, if_pos (List.isEmpty_iff.mpr h)]

omit hp in
/-- **And it gives the number of its steps wherever it has no `while` besides, if a word holds the number.** -/
theorem Prog.expecting (h : p.code.latched = []) (hw : p.main.whileless = true) (hm : p.most < wordBound) :
    p.bound.2 = some p.most := by
  rw [Prog.bound, if_pos (List.isEmpty_iff.mpr h)]
  exact if_pos ⟨hw, hm⟩

omit hp in
/-- The number of steps the header gives fits a word; the entry has no `while`, and it is the number of its steps. -/
theorem Prog.expects {n : Nat} (h : p.bound.2 = some n) : n < 2 ^ 64 ∧ p.main.whileless = true ∧ n = p.most := by
  rw [Prog.bound] at h
  split at h
  · dsimp only at h
    split at h
    · rename_i hw
      cases h
      exact ⟨hw.2, hw.1, rfl⟩
    · cases h
  · cases h

/-- Its code starts the contexts in their order, from registers that hold nothing else. -/
theorem Prog.Ok.fixed : p.code.starts = (List.range p.crew.length).map (p.firstStarted + ·) ∧ p.code.fixed = true := by
  obtain ⟨_, _, h⟩ := bind_ok hp.accept
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  have h1 := need_ok h
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  exact h1.1

/-- Every context its code starts or waits for is one it starts. -/
theorem Prog.Ok.known {r : Nat} (hr : r ∈ p.code.names) : p.code.litOf r ∈ p.code.starts := by
  obtain ⟨_, _, h⟩ := bind_ok hp.accept
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (need_ok h)).2 r hr)

/-- The code of a context the entry starts names no context. -/
theorem Prog.Ok.nameless {b : Body} (hb : b ∈ p.crew) : (p.crewCode b).names = [] := by
  obtain ⟨_, _, h⟩ := bind_ok hp.accept
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, h, _⟩ := bind_ok h
  exact List.isEmpty_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (need_ok h)).2 b hb)

/-- The memory of an accepted program is no more than a host can map. -/
theorem Prog.Ok.mapped : p.limit ≤ hostWords := by
  obtain ⟨_, _, h⟩ := bind_ok hp.accept
  obtain ⟨_, h, _⟩ := bind_ok h
  exact decide_eq_true_eq.mp (need_ok h)

theorem Prog.Ok.limit : p.limit < 2 ^ 64 := Nat.lt_of_le_of_lt hp.mapped (Nat.le_of_ble_eq_true rfl)

/-- The parts of the check. -/
theorem Prog.Ok.checked : p.header = .ok () ∧ ∃ ways, p.main.check p.decls .start = .ok ways ∧
    noneLives ways = true := by
  obtain ⟨_, h, _⟩ := bind_ok hp.accept
  obtain ⟨ways, h1, h⟩ := bind_ok h
  obtain ⟨_, h2, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  refine ⟨h, ways, ?_, need_ok h2⟩
  rw [Prog.ways] at h1
  split at h1
  · cases h1
  · exact h1

/-- The body of each context the entry starts is in order with the words it needs. -/
theorem Prog.Ok.crewChecked {b : Body} (hb : b ∈ p.crew) : ∃ ways, b.check (p.declsOf (p.heldBy b) (p.roomOf b))
    .start = .ok ways ∧
    noneLives ways = true := by
  obtain ⟨_, h, _⟩ := bind_ok hp.accept
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, h, _⟩ := bind_ok h
  obtain ⟨ways, h1, h2⟩ := bind_ok (forM_ok h b hb)
  exact ⟨ways, h1, need_ok h2⟩

/-- The checker accepts the body of every context with the declarations of the context. -/
theorem Prog.Ok.contextChecked {c : Ctx} (hc : c ∈ p.contexts) :
    ∃ g ws, (p.bodyOf c).check g .start = .ok ws ∧ noneLives ws = true ∧ g = p.declsAt c := by
  rcases p.mem_contexts.mp hc with rfl | ⟨i, b, hb, rfl⟩
  · obtain ⟨_, ws, h1, h2⟩ := hp.checked
    exact ⟨_, ws, by rw [p.bodyOf_zero]; exact h1, h2, p.declsAt_zero.symm⟩
  · obtain ⟨ws, h1, h2⟩ := hp.crewChecked (List.mem_of_getElem? hb)
    exact ⟨_, ws, by rw [p.bodyOf_started hb]; exact h1, h2, (p.declsAt_started hb).symm⟩

/-- The contexts together may take no more than the `memory` of the domain. -/
theorem Prog.Ok.crewRoom_le : p.crewRoom ≤ p.memory := by
  obtain ⟨_, h, _⟩ := bind_ok hp.accept
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, h, _⟩ := bind_ok h
  exact decide_eq_true_eq.mp (need_ok h)

theorem Prog.Ok.linked : ∀ l ∈ p.links, l.party ∈ p.parties := by
  have h := hp.checked.1
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, h, _⟩ := bind_ok h
  intro l hl
  exact List.contains_iff_mem.mp (need_ok (forM_ok h l hl))

/-- The parties, the links and the contexts the entry starts each take a line of the text. -/
theorem Prog.Ok.parts_short : p.parties.length + p.links.length + p.crew.length ≤ textLimit := by
  have h1 := length_front p.limit p.parties.length (p.links.map fun l => p.partyNumber l.party) p.questionNumbers
  have h2 := coreText_length p.headLines p.whole
  have h3 := hp.short
  have h0 : p.headLines.length = _ := congrArg List.length p.headLines_eq
  rw [headerWith, List.length_append, List.length_append] at h0
  have h6 := crewLines_ge ((List.range (p.links.map fun l => p.partyNumber l.party).length).map (· + 1))
      p.questionNumbers
    p.starts (p.parties.length + 1)
  rw [p.starts_length] at h6
  rw [show p.text = coreText p.headLines p.whole from rfl] at h3
  rw [List.length_map] at h1
  omega

theorem Prog.Ok.head : HeadFits p.limit p.parties.length (p.links.map fun l => p.partyNumber l.party)
    p.questionNumbers p.starts p.bound := by
  have h1 := length_front p.limit p.parties.length (p.links.map fun l => p.partyNumber l.party) p.questionNumbers
  have h2 := coreText_length p.headLines p.whole
  have h3 := hp.short
  have h0 : p.headLines.length = _ := congrArg List.length p.headLines_eq
  rw [headerWith, List.length_append, List.length_append] at h0
  have h6 := crewLines_ge ((List.range (p.links.map fun l => p.partyNumber l.party).length).map (· + 1))
      p.questionNumbers
    p.starts (p.parties.length + 1)
  rw [show p.text = coreText p.headLines p.whole from rfl] at h3
  have h4 : p.headLines.length ≤ textLimit := by omega
  have h5 : p.parties.length ≤ textLimit := by omega
  refine ⟨hp.limit, Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 32 h5) textLimit_lt.2,
    Nat.lt_of_le_of_lt (by omega) textLimit_lt.1, Nat.lt_of_le_of_lt h4 textLimit_lt.1, fun q hq => ?_,
    fun q hq => ?_, Nat.lt_of_le_of_lt (by omega) textLimit_lt.1, fun e he => ?_, nodup_linesFrom _ _ p.crew_pos,
    fun n hn => (Prog.expects hn).1⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hq
    refine ⟨Nat.succ_pos _, ?_⟩
    exact List.findIdx_lt_length_of_exists ⟨_, hp.linked l hl, beq_self_eq_true _⟩
  · rw [List.length_map]
    exact question_link hq
  · have := (p.starts_in e he).2
    exact Nat.lt_of_le_of_lt (by omega) textLimit_lt.1

omit hp in
theorem Prog.headed (p : Prog) : Headed p.limit p.parties.length (p.links.map fun l => p.partyNumber l.party)
    p.questionNumbers p.starts p.text := by
  intro d hd
  obtain ⟨o, ho, he⟩ := List.mem_filterMap.mp hd
  rw [show o = some d from he] at ho
  exact shape_decls ho

theorem Prog.Ok.headed : Headed p.limit p.parties.length (p.links.map fun l => p.partyNumber l.party)
    p.questionNumbers p.starts p.text := p.headed

/-- The text of a program in order is well formed. -/
theorem Prog.Ok.wellFormed : WellFormedText p.text := by
  have hf := hp.head
  have hh : p.headLines ≠ [] := headerWith_ne
  have hd : DeclsWellFormed p.text := declsWellFormed_core hf p.starts_in
  obtain ⟨k, hk⟩ := p.whole_ending
  have ht : p.text = coreText p.headLines k.whole := by rw [← hk]; rfl
  refine ⟨strip?_core _ _, ascii_core _ _, hd, fun i f hi => ?_, fun c l hc => ?_⟩
  · by_cases h : i < headerLen p.text
    · exact .inl h
    · rw [show headerLen p.text = p.headLines.length from headerLen_core hh _] at h
      rw [ht] at hi ⊢
      refine .inr ⟨lineReads_core hh k (Nat.not_lt.mp h) hi, ?_⟩
      rw [lineForms_core hh _, List.getElem?_append_right (by
        rw [List.length_map]
        exact Nat.not_lt.mp h), List.getElem?_map] at hi
      obtain ⟨l, _, rfl⟩ := Option.map_eq_some_iff.mp hi
      exact namesRead_form l
  · have := Prog.entry_instr hc
    rwa [elaborateText_instr] at this

omit hp in
/-- What holds of the instruction of each line of a program, and of every one without an exchange, holds of its text. -/
theorem Prog.text_all {P : Atom → Prop} {Q : Instr → Prop} (plain : ∀ {i}, InstrForm i → Q i)
    (ha : ∀ {ρ : Nat → Reg} {a}, P a → Q (a.instr ρ)) (hw : p.whole.All P) {pc : Nat} {i : Instr}
    (h : (elaborateText p.text).instr pc = some i) : Q i := by
  rw [show p.text = coreText p.headLines p.whole from rfl, instr_core (show p.headLines ≠ [] from headerWith_ne)] at h
  split at h
  · cases h
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    exact instrs_all _ _ plain ha _ hw _ _ x (List.mem_of_getElem? hx)

omit hp in
/-- Every instruction of the text of a program without locks is one the runs of several contexts are proved for. -/
theorem Prog.Lockless.crewForm (hl : p.Lockless) {pc : Nat} {i : Instr} (h :
    (elaborateText p.text).instr pc = some i) : CrewForm i :=
  Prog.text_all InstrForm.crew (fun h => crewForm_atom _ h) (Prog.whole_tame hl) h

end program

end Gabbro.Core.Lang.M0a
