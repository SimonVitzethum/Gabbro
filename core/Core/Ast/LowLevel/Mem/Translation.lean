module

public import Core.Ast.LowLevel.Mem.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

def pageRange (base pages index : Nat) : Prop := base ≤ index ∧ index < base + pages

instance (base pages index : Nat) : Decidable (pageRange base pages index) :=
  inferInstanceAs (Decidable (_ ∧ _))

def validVirtualRange (target : ZielDaten) (virt pages : Nat) : Bool :=
  decide (0 < pages ∧ virt % target.seitengranule = 0) &&
    (List.range pages).all fun i => decide (target.virtuell (virt + i * target.seitengranule))

/-- The cells of a page range of one space, on every core. -/
def TlbZelle.imBereich (zelle : TlbZelle) (space base pages : Nat) : Bool :=
  decide (zelle.raum = space ∧ pageRange base pages zelle.seite)

/-- Dropping the cells of a page range on every core. -/
def TranslationCache.invalidate (cache : TranslationCache) (space base pages : Nat) : TranslationCache :=
  ⟨cache.zellen.filter fun zelle => !zelle.imBereich space base pages⟩

/-- No core caches a translation of a page of the range. -/
def TranslationCache.Frei (cache : TranslationCache) (space base pages : Nat) : Prop :=
  ∀ zelle ∈ cache.zellen, zelle.imBereich space base pages = false

def TranslationCache.frei (cache : TranslationCache) (space base pages : Nat) : Bool :=
  cache.zellen.all fun zelle => !zelle.imBereich space base pages

theorem TranslationCache.frei_eq_true {cache : TranslationCache} {space base pages : Nat} :
    cache.frei space base pages = true ↔ cache.Frei space base pages := by
  simp only [TranslationCache.frei, TranslationCache.Frei, List.all_eq_true, Bool.not_eq_true']

theorem TranslationCache.frei_invalidate (cache : TranslationCache) (space base pages : Nat) :
    (cache.invalidate space base pages).Frei space base pages := by
  intro zelle mem
  have kept := (List.mem_filter.mp mem).2
  simpa only [Bool.not_eq_true'] using kept

theorem TranslationCache.haelt_invalidate (cache : TranslationCache)
    (space base pages core sp page : Nat) (entry : Seiteneintrag) :
    (cache.invalidate space base pages).Haelt core sp page entry ↔
      cache.Haelt core sp page entry ∧ ¬ (sp = space ∧ pageRange base pages page) := by
  simp only [TranslationCache.Haelt, TranslationCache.invalidate, List.mem_filter,
    TlbZelle.imBereich, Bool.not_eq_true', decide_eq_false_iff_not]

/-- A cached translation grants no more than the table entry of its page: whenever the entry maps the
    cell's frame, every right the cell carries is a right of the entry. -/
def TlbZelle.RechteGedeckt (zelle : TlbZelle) (space : Adressraum) : Prop :=
  ∀ entry, space.abbildung zelle.seite = some entry → entry.frame = zelle.eintrag.frame →
    ∀ right ∈ zelle.eintrag.rights, right ∈ entry.rights

def TlbZelle.rechteGedeckt (zelle : TlbZelle) (space : Adressraum) : Bool :=
  match space.abbildung zelle.seite with
  | none => true
  | some entry =>
    !decide (entry.frame = zelle.eintrag.frame) ||
      zelle.eintrag.rights.all fun right => decide (right ∈ entry.rights)

theorem TlbZelle.rechteGedeckt_eq_true {zelle : TlbZelle} {space : Adressraum} :
    zelle.rechteGedeckt space = true ↔ zelle.RechteGedeckt space := by
  unfold TlbZelle.rechteGedeckt TlbZelle.RechteGedeckt
  rcases hm : space.abbildung zelle.seite with _ | entry
  · constructor
    · intro _ entry hfound
      simp only [hm, reduceCtorEq] at hfound
    · intro _
      (try simp only [hm])
      (try rfl)
  · have key : (!decide (entry.frame = zelle.eintrag.frame) ||
        zelle.eintrag.rights.all fun right => decide (right ∈ entry.rights)) = true ↔
        (entry.frame = zelle.eintrag.frame → ∀ right ∈ zelle.eintrag.rights, right ∈ entry.rights) := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro (h | h) same
        · exact absurd same h
        · exact h
      · intro h
        by_cases same : entry.frame = zelle.eintrag.frame
        · exact Or.inr (h same)
        · exact Or.inl same
    simp only [hm]
    refine Iff.trans key ?_
    constructor
    · intro h entry' hfound same
      have e : entry = entry' := Option.some.inj hfound
      subst e
      exact h same
    · intro h same
      exact h entry rfl same

/-- No cell of the page range is wider than the table of its space: the shootdown of a narrowing has
    finished. Cells of other pages and other spaces are not asked. -/
def TranslationCache.NichtBreiter (cache : TranslationCache) (space : Adressraum)
    (raum base pages : Nat) : Prop :=
  ∀ zelle ∈ cache.zellen, zelle.imBereich raum base pages = true → zelle.RechteGedeckt space

def TranslationCache.nichtBreiter (cache : TranslationCache) (space : Adressraum)
    (raum base pages : Nat) : Bool :=
  cache.zellen.all fun zelle => !zelle.imBereich raum base pages || zelle.rechteGedeckt space

theorem TranslationCache.nichtBreiter_eq_true {cache : TranslationCache} {space : Adressraum}
    {raum base pages : Nat} :
    cache.nichtBreiter space raum base pages = true ↔ cache.NichtBreiter space raum base pages := by
  simp only [TranslationCache.nichtBreiter, TranslationCache.NichtBreiter, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', TlbZelle.rechteGedeckt_eq_true]
  constructor
  · intro h zelle mem inside
    rcases h zelle mem with h | h
    · rw [inside] at h
      cases h
    · exact h
  · intro h zelle mem
    by_cases inside : zelle.imBereich raum base pages = true
    · exact Or.inr (h zelle mem inside)
    · exact Or.inl (by simpa only [Bool.not_eq_true] using inside)

/-- The pending narrowings of `space` over the page range do not overlap: no page of the range is
    covered by a token of this space. -/
def MemFrame.verengtFrei (frame : MemFrame) (raum base pages : Nat) : Bool :=
  frame.verengt.all fun token =>
    !decide (token.raum = raum) || (List.range pages).all fun i => !decide (token.contains (base + i))

theorem MemFrame.verengtFrei_eq_true {frame : MemFrame} {raum base pages : Nat} :
    frame.verengtFrei raum base pages = true ↔
      ∀ token ∈ frame.verengt, token.raum = raum → ∀ i < pages, ¬ token.contains (base + i) := by
  simp only [MemFrame.verengtFrei, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.mem_range]
  constructor
  · intro h token mem same i hi
    rcases h token mem with h | h
    · exact absurd same h
    · exact h i hi
  · intro h token mem
    by_cases same : token.raum = raum
    · exact Or.inr fun i hi => h token mem same i hi
    · exact Or.inl same

end Gabbro.Core.Ast.LowLevel
