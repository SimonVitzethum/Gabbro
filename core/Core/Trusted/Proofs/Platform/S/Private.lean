module

public import Core.Trusted.Runs.OnS
public import Core.Trusted.Proofs.Platform.S.Satisfiable.SatisfiableSteps

/-
  Private memory of an image of S: regions of the compiler, where it keeps the values it has no register for. No
  mark shows them, so the runs of A stay the ones the image realises; no context and no party gets one; and at an
  exit or a domain switch they are ended.
-/

@[expose] public section

namespace Gabbro.Core.S

open Gabbro.Core.Goal

variable {tr : STrace} {img : SImage} {hw : SHw}

/-- The operation creates or ends private memory. -/
def SOpV.isPrivate : SOpV → Bool
  | .alloc _ _ _ kind _ _ => kind == privateKind
  | .finishPrivate _ => true
  | _ => false

/-- No operation on private memory leaves a mark. -/
theorem private_unmarked {o : SOpV} (h : o.isPrivate = true) : sMarkOf o = none := by
  cases o with
  | alloc b s l k p ly => exact if_pos (beq_iff_eq.mp h)
  | finishPrivate b => rfl
  | _ => cases h

/-- No kind of cell of the language is the private one, so a creation of A always leaves its mark on S. -/
theorem kindNum_ne_private (k : Ref.Kind) : kindNum k ≠ privateKind := by
  cases k <;> decide

/-- The marks of a context are those of its steps that touch no private memory: a compiler may add and end private
    regions anywhere, and the image realises the same runs of A. -/
theorem sMarksOf_without_private (img : SImage) (tr : STrace) (c : Nat) :
    sMarksOf img tr c = ((List.range tr.length).filter fun i => !((tr.op img i).elim false SOpV.isPrivate)).filterMap
      fun i => match tr.thread i with
        | some k => if tr.ctx img i k = some c then (tr.op img i).bind sMarkOf else none
        | none => none := by
  rw [List.filterMap_filter]
  refine congrArg (fun f => List.filterMap f (List.range tr.length)) (funext fun i => ?_)
  cases hop : tr.op img i with
  | none => rfl
  | some o =>
    cases hp : o.isPrivate with
    | false =>
      simp only [Option.elim_some, hp, Bool.not_false, if_true]
      cases tr.thread i <;> rfl
    | true =>
      simp only [Option.elim_some, hp, Bool.not_true, Option.bind_some, private_unmarked hp, ite_self,
        Bool.false_eq_true, if_false]
      split <;> rfl

/-- Only its allocation gives a thread a private region: a step that gives a thread the region at `base` while the last
    region there is private allocates a new one. -/
theorem private_given_only_new (hp : PrivateKept tr img) {k base g c : Nat} {w : Bool} (hc : PrivateAt tr img c base g)
    (hg : GivesWith tr img k base g w) : ∃ s l, Allocates tr img g base s l ∧ tr.thread g = some k := by
  obtain ⟨hgive, hprot, -, -⟩ := hp.2.2 g c base hc
  rcases hg with ⟨s, l, ha, ht, -⟩ | ⟨keep, c', ho, -⟩ | ⟨k', c', ho, -⟩
  · exact ⟨s, l, ha, ht⟩
  · exact absurd ho (hgive c' keep w)
  · exact absurd ho hprot

/-- A thread that exits, traps or switches its domain with a private region has ended it before: `NoLeak` binds it as
    every region, and the durable region, which alone may stay, is never private. -/
theorem private_ended_on_leave {s : SState} (hp : PrivateKept tr img) (hd : Disjoint tr img) (hn : NoLeak tr img s)
    {i k base c : Nat} (hc : PrivateAt tr img c base i)
    (hi : ((tr.ends i k ∨ tr.endsEnd s i k) ∧ (tr.thread i = some k ∨ ∃ s kt, tr[i]? = some (s, SEv.trap kt)) ∨
      ∃ d, tr.thread i = some k ∧ tr.op img i = some (.switchDomain d)))
    (hh : HoldsAt tr img k base i) :
    ∃ f, c < f ∧ SHb tr img f i ∧ tr.op img f = some (.finishPrivate base) := by
  obtain ⟨⟨s₀, l₀, p₀, ly₀, ha₀⟩, hci, hlast⟩ := hc
  obtain ⟨c', s', l', ha, hci', hlast', hend⟩ := hn.1 i k base hi hh
  have hcc : c' = c := by
    rcases Nat.lt_trichotomy c' c with h | h | h
    · exact absurd ⟨_, _, _, ha₀⟩ (hlast' c s₀ l₀ h hci)
    · exact h
    · exact absurd ha (hlast c' s' l' h hci')
  subst hcc
  rcases hend with ⟨f, hcf, he, hfi⟩ | ⟨-, -, b, n, hdur, hb, hs⟩
  · have hf : PrivateAt tr img c' base f :=
      ⟨⟨s₀, l₀, p₀, ly₀, ha₀⟩, hcf, fun m s l h h' => hlast m s l h (Nat.lt_trans h' (shb_lt hfi))⟩
    obtain ⟨-, -, hrev, hfin⟩ := hp.2.2 f c' base hf
    rcases he with ⟨r, he⟩ | he | he
    · exact absurd he (hfin r)
    · exact absurd he hrev
    · exact ⟨f, hcf, hfi, he⟩
  · obtain ⟨k', p', ly', ha'⟩ := ha
    rw [ha₀] at ha'
    simp only [Option.some.injEq, SOpV.alloc.injEq] at ha'
    have h0 := (hd.1 c' base s₀ l₀ ⟨_, _, _, ha₀⟩).1.1
    rcases hp.1 c' base s₀ l₀ p₀ ly₀ b n ha₀ hdur with h | h
    · rw [hb] at h
      exact absurd h (Nat.not_le.mpr (Nat.lt_add_of_pos_right h0))
    · rw [hb] at h
      have hn0 : 0 < n := Nat.pos_of_ne_zero fun h' => by
        rw [ha'.2.1, hs, h'] at h0
        exact Nat.lt_irrefl _ h0
      exact absurd (Nat.le_of_mul_le_mul_left h (Nat.succ_pos 7)) (Nat.not_le.mpr (Nat.lt_add_of_pos_right hn0))

/-- No window the host opens to a party covers a byte of a live private region: a grant hands out whole pages of one
    region, and that one is not private. -/
theorem private_not_granted (hc : Confined tr img hw) (hd : Disjoint tr img) {i k n r q base size c b s l : Nat}
    {st : SState} {args : List Nat} {ps : List Pending} {w : Bool}
    (hi : tr[i]? = some (st, SEv.call k n args r ps)) (hg : img.io.grants n args = some (q, base, size, w))
    (ho : img.decl.outside q = true ∨ img.decl.device q = true) (hp : PrivateAt tr img c b i)
    (ha : Allocates tr img c b s l) (hl : LiveAt tr img c i) :
    b + s ≤ base / hw.pageBytes * hw.pageBytes ∨
      (base + size + hw.pageBytes - 1) / hw.pageBytes * hw.pageBytes ≤ b := by
  obtain ⟨hpr, hgive, hcall, -⟩ := hc
  obtain ⟨keep, hop⟩ := hcall i st k n args r ps q base size w hi hg
  have ht : tr.thread i = some k := by simp only [STrace.thread, hi, Option.bind_some, SEv.thread]
  obtain ⟨-, -, hout⟩ := hgive i k q base keep w ht hop
  obtain ⟨-, st', n', args', r', ps', c', size', l', hi', hg', ha', hl', hb', hs', -⟩ := hout ho
  rw [hi] at hi'
  simp only [Option.some.injEq, Prod.mk.injEq, SEv.call.injEq] at hi'
  obtain ⟨-, -, rfl, rfl, -, -⟩ := hi'
  rw [hg] at hg'
  simp only [Option.some.injEq, Prod.mk.injEq] at hg'
  obtain ⟨-, -, rfl, -⟩ := hg'
  have hpos := (hd.1 c' base size l' ha').1.1
  have hne : c ≠ c' := by
    rintro rfl
    obtain ⟨k₁, p₁, ly₁, h₁⟩ := ha
    obtain ⟨k₂, p₂, ly₂, h₂⟩ := ha'
    rw [h₁] at h₂
    simp only [Option.some.injEq, SOpV.alloc.injEq] at h₂
    obtain ⟨rfl, -⟩ := h₂
    exact (hpr.2.2 i c b hp).1 q keep w hop
  have hdis : ¬ (b < base + size ∧ base < b + s) := fun h =>
    hne (hd.2.2.1 i c c' b s l base size l' hl hl' ha ha' h.1 h.2)
  have hpg : 0 < hw.pageBytes := by
    rcases Nat.eq_zero_or_pos hw.pageBytes with h | h
    · rw [h, Nat.mod_zero] at hs'
      omega
    · exact h
  have hbs : (base + size) % hw.pageBytes = 0 := by rw [Nat.add_mod, hb', hs', Nat.zero_add, Nat.zero_mod]
  have e₁ : base / hw.pageBytes * hw.pageBytes = base := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hb')
  have e₂ : (base + size + hw.pageBytes - 1) / hw.pageBytes * hw.pageBytes = base + size := by
    have hq : (base + size + hw.pageBytes - 1) / hw.pageBytes = (base + size) / hw.pageBytes := by
      rw [Nat.add_sub_assoc hpg]
      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hbs
      rw [hm, Nat.mul_add_div hpg, Nat.mul_div_cancel_left m hpg, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [hq]
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hbs)
  rw [e₁, e₂]
  omega

/-- The memory an image is loaded with is mapped when the program starts, whatever the host answers later: an image that
    keeps its private regions there needs no mapping call, which a host may refuse again and again. -/
theorem loaded_at_start {c : OsContract} {os : Os} (h : OsOk c os) : (SState.start os).mapped = c.loaded := h.loads

/-- A region in the memory the image is loaded with is mapped, unless an unmap of the same start gave it back. -/
theorem loaded_region_mapped {c base size label : Nat} {p : Nat × Nat} (hA : Allocates tr img c base size label)
    (hp : p ∈ img.loaded) (h1 : p.1 ≤ base) (h2 : base + size ≤ p.1 + p.2) (hu : ∀ u, ¬ Unmaps tr img u p) :
    Mapped tr img c := .inl ⟨base, size, label, p, hA, hp, h1, h2, fun u _ h => absurd h (hu u)⟩

/-- Satisfiable: a trace that allocates a private region and ends it keeps `PrivateKept`. -/
theorem privateKept_erfuellbar : ∃ img tr, PrivateKept tr img ∧
    ∃ c i base, PrivateAt tr img c base i ∧ tr.op img i = some (.finishPrivate base) := by
  let img : SImage := { witImg with
    code := fun _ => some (.movRI .rax 0)
    ann := fun a => if a = 0 then some (.alloc .rdi .rsi 0 privateKind 0)
      else if a = 1 then some (.finishPrivate .rdi) else none }
  let tr : STrace := [(witState 0, .exec 0 0), (witState 1, .exec 0 1)]
  have h0 : tr.op img 0 = some (.alloc (2 ^ 32) 4096 0 privateKind 0 (layoutBytes 4096)) := rfl
  have h1 : tr.op img 1 = some (.finishPrivate (2 ^ 32)) := rfl
  have h2 : ∀ i, 2 ≤ i → tr.op img i = none := fun i hi => by
    have hnone : tr[i]? = none := List.getElem?_eq_none hi
    simp only [STrace.op, hnone]
  have hat : PrivateAt tr img 0 (2 ^ 32) 1 :=
    ⟨⟨_, _, _, _, h0⟩, Nat.zero_lt_one, fun m _ _ h h' => by omega⟩
  refine ⟨img, tr, ⟨?_, ?_, ?_⟩, 0, 1, 2 ^ 32, hat, h1⟩
  · intro c base s l p ly b n _ hd
    cases hd
  · intro i base h
    match i, h with
    | 0, h => rw [h0] at h; cases h
    | 1, h =>
      rw [h1] at h
      cases h
      exact ⟨0, hat⟩
    | i + 2, h => rw [h2 (i + 2) (by omega)] at h; cases h
  · intro i c base h
    match i, h with
    | 0, h => exact absurd h.2.1 (Nat.not_lt_zero c)
    | 1, _ => rw [h1]; exact ⟨fun _ _ _ h => (by cases h), fun h => (by cases h), fun h => (by cases h), fun _ h => (by cases h)⟩
    | i + 2, _ =>
      rw [h2 (i + 2) (by omega)]
      exact ⟨fun _ _ _ h => (by cases h), fun h => (by cases h), fun h => (by cases h), fun _ h => (by cases h)⟩

end Gabbro.Core.S
