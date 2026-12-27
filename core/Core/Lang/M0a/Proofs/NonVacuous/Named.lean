module

public import Core.Lang.M0a.Proofs.Refuted.Well
public import Core.Lang.M0a.Proofs.Image.Conjuncts
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Forms
public import Core.Lang.M0a.Proofs.Goal.Stage
public import Core.Trusted.Proofs.Platform.S.Contract2
public import Core.Trusted.Proofs.Platform.S.Whole.Pages
import Core.Trusted.Proofs.Decl.PrintDeclTheorems

/-
  A text of any declarations and a code tree: the checker may refuse it, and the rules of the translation give it its
  image all the same. What such a text says is what the lists it was made of say, and its image is that of the tree.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- The number of lines of the text of `ds` and `k`. -/
def namedLength (ds : List DeclLine) (k : KCode) : Nat := ds.length + k.whole.lines.length

/-- The declarations pass the test, and none of them starts a context. -/
def namedOk (ds : List DeclLine) (k : KCode) : Bool :=
  headOk ds (namedLength ds k) && (ds.filterMap entryOf).isEmpty

/-- The lines of the header for `ds`. -/
def namedHead (ds : List DeclLine) (h : ∀ d ∈ ds, DeclPrintable d) : List HLine :=
  ds.attach.map fun d => .more d.1 (h d.1 d.2)

theorem named_printable {ds : List DeclLine} {k : KCode} (h : namedOk ds k = true) : ∀ d ∈ ds, DeclPrintable d :=
  fun d hd => printable_line ((head_of (Bool.and_eq_true_iff.mp h).1).line d hd)

/-- The text of the declarations `ds` and the lines of `k`, with a last `stop`. -/
@[irreducible] def namedText (ds : List DeclLine) (k : KCode) (h : namedOk ds k = true) : String :=
  coreText (namedHead ds (named_printable h)) k.whole

variable {ds : List DeclLine} {k : KCode} (h : namedOk ds k = true)

theorem named_decls (hd : ∀ d ∈ ds, DeclPrintable d) :
    (namedHead ds hd).map (fun l => some l.toDecl) = ds.map some := by
  rw [namedHead, List.map_map]
  exact (List.attach_map_val (l := ds) (f := some))

theorem named_ne : namedHead ds (named_printable h) ≠ [] := by
  intro he
  have h1 := (head_of (Bool.and_eq_true_iff.mp h).1).some
  exact h1 (List.attach_eq_nil_iff.mp (List.map_eq_nil_iff.mp he))

theorem named_text : namedText ds k h = coreText (namedHead ds (named_printable h)) k.whole := by
  unfold namedText
  rfl

/-- What a text of the declarations and any tree says of itself. -/
theorem head_reads {ds : List DeclLine} {hd : ∀ d ∈ ds, DeclPrintable d} (hh : namedHead ds hd ≠ []) (k : KCode) :
    Reads (coreText (namedHead ds hd) k) ds (ds.length + k.lines.length) := by
  have hl : (namedHead ds hd).length = ds.length := by
    rw [namedHead, List.length_map, List.length_attach]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [declsOf_core hh, named_decls]
  · rw [headerLen_core hh, hl]
  · rw [rawLines_core hh, coreLines, List.length_append, List.length_map, List.length_map, hl]
  · rw [pieces_core hh, dropWhile_core]
    intro line hl
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hl
    exact declareLine_text l

theorem named_reads : Reads (namedText ds k h) ds (namedLength ds k) := by
  rw [named_text h]
  exact head_reads (named_ne h) k.whole

theorem named_entries : entriesOfText (namedText ds k h) = [] := by
  rw [entriesOfText, families_eq, (named_reads h).declLines, List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp h).2]
  rfl

/-- A text of declarations that pass the test is well formed, where each entry it declares reaches an instruction. -/
theorem head_well {hd : ∀ d ∈ ds, DeclPrintable d} (hh : namedHead ds hd ≠ []) {k : KCode} (hk : k.Ending)
    (hw : DeclsWellFormed (coreText (namedHead ds hd) k))
    (he : ∀ c l, (c, l) ∈ entriesOfText (coreText (namedHead ds hd) k) →
      ((placed (coreText (namedHead ds hd) k))[addrOfText (coreText (namedHead ds hd) k) l]?.bind
        Prod.fst).isSome = true) :
    WellFormedText (coreText (namedHead ds hd) k) := by
  obtain ⟨k, rfl⟩ := hk
  refine ⟨strip?_core _ _, ascii_core _ _, hw, fun i f hi => ?_, he⟩
  by_cases hs : i < headerLen (coreText (namedHead ds hd) k.whole)
  · exact .inl hs
  · rw [headerLen_core hh _] at hs
    refine .inr ⟨lineReads_core hh k (Nat.not_lt.mp hs) hi, ?_⟩
    rw [lineForms_core hh _, List.getElem?_append_right (by
      rw [List.length_map]
      exact Nat.not_lt.mp hs), List.getElem?_map] at hi
    obtain ⟨l, _, rfl⟩ := Option.map_eq_some_iff.mp hi
    exact namesRead_form l

/-- The text is well formed. -/
theorem named_well : WellFormedText (namedText ds k h) := by
  have hd := (named_reads h).declsWell (head_of (Bool.and_eq_true_iff.mp h).1)
  have he := named_entries h
  rw [named_text h] at hd he ⊢
  refine head_well (named_ne h) ⟨k, rfl⟩ hd fun c l hc => ?_
  rw [he] at hc
  cases hc

/-- The instructions of the text: those of its tree. -/
def KCode.whole.image (k : KCode) : SCode := if k.whole.alone then k.whole.fullImage else k.whole.mainImage

theorem named_code : srules.code (namedText ds k h) = KCode.whole.image k := by
  have hk : k.whole.lines ≠ [] := List.length_pos_iff.mp (KCode.Ending.lines_ne ⟨k, rfl⟩)
  have ht : template (namedText ds k h) = KCode.whole.image k := by
    rw [template, headed_text (named_ne h) (named_text h) hk, named_text h, splitText_core hk, readCode_lines hk]
    rfl
  rw [S.Rules.code, srules_forms, formsOf_one (named_entries h), S.layout, S.layout, List.append_nil, reloc_zero,
    srules_template, ht]

theorem image_ann (R : S.Rules) (t : String) (d : S.SDecl) (c : S.OsContract) :
    (R.image t d c).ann = fun a => ((R.code t)[a]?).bind Prod.snd := rfl

/-- The image of a text is the instructions of its code with their marks. -/
theorem image_of {t : String} {l : SCode} (h : srules.code t = l) (a : Nat) :
    (stage.simage t).code a = (l[a]?).map Prod.fst ∧ (stage.simage t).ann a = (l[a]?).bind Prod.snd := by
  constructor
  · exact (congrFun (image_code srules t _ _) a).trans (by rw [h])
  · exact (congrFun (image_ann srules t _ _) a).trans (by rw [h])

/-- The instruction at an address, with its mark. -/
theorem named_line {a : Nat} {i : S.SInstr} {o : Option S.SOp} (ha : (KCode.whole.image k)[a]? = some (i, o)) :
    (stage.simage (namedText ds k h)).code a = some i ∧ (stage.simage (namedText ds k h)).ann a = o := by
  obtain ⟨h1, h2⟩ := image_of (named_code h) a
  rw [ha] at h1 h2
  exact ⟨h1, h2⟩

section platform

/-- Hardware without a row but the two every text has, on which what is named happens: crashes, faults of memory,
    faults of the processor, accesses of undeclared parties and restores of an earlier state. The image may change. -/
def someHw (crashes faults cpu und restores : Bool) : S.SHw :=
  { S.shwZero with crashes := crashes, faults := faults, cpuFaults := cpu, noUndeclaredAccess := !und,
                   noRestore := !restores, retAddr := fun i => i % 2 ^ 32, bufLimit := some 7, fixedFreq := true,
                   stableHw := true, noPartialReset := true, imageIntact := false }

/-- Hardware on which everything but undeclared accesses happens. -/
def looseHw : S.SHw := someHw true true true false true

/-- The same hardware as A sees it. -/
def looseA (crashes faults cpu : Bool) : Hw :=
  { hwZero with crashes := crashes, faults := faults, cpuFaults := cpu, pageWords := 512, hash := fun _ _ => 0,
                dur := fun _ _ _ => 1, stableHw := true, noPartialReset := true }

/-- A text that selects no row but those of parties that keep to what they were given runs on hardware that keeps them
    there, whether its core forwards what it holds (`leaky`) or not. -/
theorem lent_ok (M : CodeModel) {p : String} {conf : Nat → Bool}
    (hr : ∀ i ∈ rowsOfText p, i = 29 ∨ i = 30 ∨ i % 32 = 0) (hc : ∀ c, conf c = true ↔ 32 * c ∈ rowsOfText p)
    (hl : (M.srules.code p).length ≤ 2 ^ 32) (crashes faults cpu und restores intact leaky : Bool) :
    M.hwOkS p { someHw crashes faults cpu und restores with
      imageIntact := intact, sampling := leaky, confined := conf } := by
  have no : ∀ {k : Nat} {P : Prop}, k ≠ 29 ∧ k ≠ 30 ∧ k ≠ 0 → (∃ i ∈ M.rowsOfS p, i % 32 = k) → P := by
    rintro k P ⟨h1, h2, h3⟩ ⟨i, hi, h⟩
    rcases hr i hi with rfl | rfl | h4
    · exact (h1 h.symm).elim
    · exact (h2 h.symm).elim
    · exact (h3 (h.symm.trans h4)).elim
  have no₂ : ∀ {d : Nat} {P : Prop}, (∃ i ∈ M.rowsOfS p, (i % 32 = 1 ∨ i % 32 = 2) ∧ i / 32 = d) → P := by
    rintro d P ⟨i, hi, h, -⟩
    rcases h with h | h
    · exact no (by omega) ⟨i, hi, h⟩
    · exact no (by omega) ⟨i, hi, h⟩
  refine ⟨{ looseA crashes faults cpu with confined := fun _ => true }, fun i hi => ?_,
    ⟨⟨9, by omega, rfl⟩, fun _ _ _ => Nat.one_pos⟩, rfl, rfl, rfl, rfl, rfl, (contractOf_page p).symm, id, id, id,
    fun i => Nat.mod_lt _ (Nat.two_pow_pos 32), fun i j hi hj hij => ?_, fun h => ?_, fun _ => rfl, no (by omega),
    no (by omega), no (by omega), no (by omega), no (by omega), no (by omega), fun _ => rfl, fun _ => rfl,
    fun _ => no₂, no (by omega), no (by omega), no (by omega), no (by omega), no (by omega), no (by omega), ⟨7, rfl⟩,
    fun c => (hc c).trans ⟨fun h => ⟨_, h, Nat.mul_mod_right 32 c, Nat.mul_div_cancel_left c (Nat.succ_pos 31)⟩,
      fun ⟨i, hi, h1, h2⟩ => ?_⟩, rfl, fun _ => no₂⟩
  · rcases hr i hi with rfl | rfl | h
    · exact rfl
    · exact rfl
    · unfold catalogue
      rw [h]
      exact ⟨rfl, rfl, nofun⟩
  · have lt : ∀ {i}, ((M.simage p).code i).isSome → i < 2 ^ 32 := by
      intro i h
      obtain ⟨x, h⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨y, h, _⟩ := Option.map_eq_some_iff.mp h
      exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h).1 hl
    show i % 2 ^ 32 < j % 2 ^ 32
    rw [Nat.mod_eq_of_lt (lt hi), Nat.mod_eq_of_lt (lt hj)]
    exact hij
  · exact no (k := 5) (by omega) ⟨5, h, rfl⟩
  · rw [← h2, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h1)]
    exact hi

/-- A text that selects no row runs on it. -/
theorem bare_ok (M : CodeModel) {p : String} (hr : rowsOfText p = [29, 30]) (hl : (M.srules.code p).length ≤ 2 ^ 32)
    (crashes faults cpu und restores intact : Bool) :
    M.hwOkS p { someHw crashes faults cpu und restores with imageIntact := intact } := by
  refine lent_ok M (conf := fun _ => false) (fun i hi => ?_) (fun c => ⟨nofun, fun h => ?_⟩) hl
    crashes faults cpu und restores intact false
  · rw [hr] at hi
    rcases List.mem_cons.mp hi with h | h
    · exact .inl h
    · exact .inr (.inl (List.mem_singleton.mp h))
  · rw [hr] at h
    rcases List.mem_cons.mp h with h | h
    · exact Nat.noConfusion ((Nat.mul_mod_right 32 c).symm.trans (congrArg (· % 32) h))
    · exact Nat.noConfusion ((Nat.mul_mod_right 32 c).symm.trans (congrArg (· % 32) (List.mem_singleton.mp h)))

theorem some_ok (M : CodeModel) {p : String} (hr : rowsOfText p = [29, 30]) (hl : (M.srules.code p).length ≤ 2 ^ 32)
    (crashes faults cpu und restores : Bool) : M.hwOkS p (someHw crashes faults cpu und restores) :=
  bare_ok M hr hl crashes faults cpu und restores false

theorem loose_ok (M : CodeModel) {p : String} (hr : rowsOfText p = [29, 30])
    (hl : (M.srules.code p).length ≤ 2 ^ 32) : M.hwOkS p looseHw := some_ok M hr hl _ _ _ _ _

/-- The generic host as a text selects it. -/
def hostFor (c : S.OsContract) : S.Os :=
  { S.genericOs with persistent := c.persistent, signals := c.signals, loaded := c.loaded }

theorem host_ok (M : CodeModel) (p : String) : S.OsOk (M.scontract p) (hostFor (M.scontract p)) := by
  have hc : ((contractOf p).io = S.genericContract.io ∨ (contractOf p).io = S.blindContract.io) ∧
      (contractOf p).spawnCall = 3 ∧ (contractOf p).exitCall = 4 := by
    unfold contractOf
    match osOfText p with
    | 0 => exact ⟨.inl rfl, rfl, rfl⟩
    | 1 => exact ⟨.inr rfl, rfl, rfl⟩
    | _ + 2 => exact ⟨.inl rfl, rfl, rfl⟩
  have h1 : (M.scontract p).io = (contractOf p).io := by
    unfold CodeModel.scontract
    rfl
  have h2 : (M.scontract p).spawnCall = (contractOf p).spawnCall := by
    unfold CodeModel.scontract
    rfl
  have h3 : (M.scontract p).exitCall = (contractOf p).exitCall := by
    unfold CodeModel.scontract
    rfl
  rw [← h1, ← h2, ← h3] at hc
  generalize M.scontract p = c at hc ⊢
  unfold hostFor
  exact S.osOk_generic c hc.1 hc.2.1 hc.2.2

end platform

/-- What a text of the declarations `ds` and the tree `k` says, as far as its runs need it. -/
structure Speaks (ds : List DeclLine) (k : KCode) (p : String) : Prop where
  well : WellFormedText p
  reads : ∃ n, Reads p ds n
  code : srules.code p = KCode.whole.image k
  alone : entriesOfText p = []

theorem named_speaks {ds : List DeclLine} {k : KCode} (h : namedOk ds k = true) : Speaks ds k (namedText ds k h) :=
  ⟨named_well _, ⟨_, named_reads _⟩, named_code _, named_entries _⟩

namespace Speaks

variable {ds : List DeclLine} {k : KCode} {p : String} (T : Speaks ds k p)

include T

theorem lines : declLines p = ds := T.reads.choose_spec.declLines

/-- The instruction at an address, with its mark. -/
theorem at_line {a : Nat} {i : S.SInstr} {o : Option S.SOp} (ha : (KCode.whole.image k)[a]? = some (i, o)) :
    (stage.simage p).code a = some i ∧ (stage.simage p).ann a = o := by
  obtain ⟨h1, h2⟩ := image_of T.code a
  rw [ha] at h1 h2
  exact ⟨h1, h2⟩

theorem starts : (stage.simage p).decl.ctxOf (0, 0) = some 0 := by
  show srules.ctxOf p (familiesOfText p) (0, 0) = _
  rw [S.Rules.ctxOf, List.map_eq_nil_iff.mp T.alone]
  rfl

theorem none_at (e : Nat) : (stage.simage p).decl.ctxOf (e + 1, 0) = none := by
  show srules.ctxOf p (familiesOfText p) (e + 1, 0) = _
  rw [S.Rules.ctxOf, List.map_eq_nil_iff.mp T.alone]
  rfl

theorem no_other : (stage.simage p).decl.ctxOf (1, 0) = none := T.none_at 0

end Speaks

end Gabbro.Core.Lang.M0a
