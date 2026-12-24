module

public import Core.Lang.M0a.Proofs.Decls.Program
public import Core.Lang.M0a.Proofs.Sound.Op

/-
  A number the checker evaluates has a value, and its term stands for it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- A value has the shape, with `d` for its word or its length. -/
def Shape.Fits (num : Numbers) : Shape → Val → Int → Prop
  | .word _ _, .word w, d => d = w
  | .arr _ m, .arr ws, d => d = ws.length ∧ max 1 ws.length ≤ m ∧ ∀ w ∈ ws, w < wordBound
  | .ans q, .ans k, _ => k = num q
  | .gone, .gone, _ | .ctx, .ctx _, _ => True
  | .cell l, .cell k, _ => k = l
  | _, _, _ => False

/-- The variable of the checker is the one of the run. -/
structure Slot.Is (num : Numbers) (f : Facts) (σ : Nat → Int) (s : Slot) (v : Name × Val) : Prop where
  name : s.name = v.1
  known : s.term.v < f.tab.size
  word : 0 ≤ s.term.den σ ∧ s.term.den σ ≤ maxWord
  fits : s.shape.Fits num v.2 (s.term.den σ)

/-- The variables of the checker are those of the run. -/
abbrev Vars (num : Numbers) (f : Facts) (σ : Nat → Int) (vars : List Slot) (s : Vals) : Prop :=
  List.Forall₂ (Slot.Is num f σ) vars s

variable {num : Numbers} {f g : Facts} {σ τ : Nat → Int} {vars : List Slot} {s : Vals} {d : Decls}

theorem Slot.Is.grows {l : Slot} {v : Name × Val} (h : l.Is num f σ v) (hg : Grows f σ g τ) : l.Is num g τ v := by
  have := hg.agree.den h.known
  exact ⟨h.name, Nat.lt_of_lt_of_le h.known hg.size, by rw [this]; exact h.word, by rw [this]; exact h.fits⟩

theorem Vars.grows (h : Vars num f σ vars s) (hg : Grows f σ g τ) : Vars num g τ vars s := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.grows hg) ih

theorem Vars.find (h : Vars num f σ vars s) {x : Name} {l : Slot} (hl : findSlot vars x = some l) :
    ∃ v, s.find x = some v ∧ l.Is num f σ (x, v) := by
  induction h with
  | nil => cases hl
  | @cons a b vars s hab _ ih =>
    rw [findSlot, List.find?_cons] at hl
    rw [Vals.find, List.find?_cons]
    have hn := hab.name
    cases hb : a.name == x with
    | true =>
      rw [hb] at hl
      cases hl
      rw [← hn, hb]
      refine ⟨b.2, rfl, ?_⟩
      have hx := beq_iff_eq.mp hb
      exact ⟨hx, hab.known, hab.word, hab.fits⟩
    | false =>
      rw [hb] at hl
      rw [← hn, hb]
      exact ih hl

/-- The names of the number are words and living arrays of the run, its numbers words. -/
def Num.Named (s : Vals) : Num → Prop
  | .lit n => n < wordBound
  | .var x => s.word x ≠ none
  | .len a => s.array a ≠ none
  | .paren e | .cast e _ => e.Named s
  | .bin _ a b => a.Named s ∧ b.Named s

theorem ty_named (h : Vars num f σ vars s) (e : Num) : ∀ {t}, e.ty d vars = .ok t → e.Named s := by
  induction e with
  | lit n =>
    intro t ht
    rw [Num.ty] at ht
    split at ht
    · assumption
    · cases ht
  | var x =>
    intro t ht
    rw [Num.ty] at ht
    split at ht
    · rename_i hf
      obtain ⟨v, hv, hi⟩ := h.find hf
      have hi := hi.fits
      rw [Num.Named, Vals.word, hv]
      cases v with
      | word w => exact nofun
      | _ => exact hi.elim
    · cases ht
  | len a =>
    intro t ht
    rw [Num.ty] at ht
    split at ht
    · rename_i hf
      obtain ⟨v, hv, hi⟩ := h.find hf
      have hi := hi.fits
      rw [Num.Named, Vals.array, hv]
      cases v with
      | arr ws => exact nofun
      | _ => exact hi.elim
    · cases ht
    · cases ht
  | paren e ih => exact fun ht => ih ht
  | cast e u ih =>
    intro t ht
    obtain ⟨_, ht, _⟩ := bind_ok ht
    exact ih ht
  | bin o a b iha ihb =>
    intro t ht
    obtain ⟨_, ha, ht⟩ := bind_ok ht
    obtain ⟨_, hb, _⟩ := bind_ok ht
    exact ⟨iha ha, ihb hb⟩

theorem asked_named (h : Vars num f σ vars s) {e : Num} {t : Ty} {u : Unit} (ha : e.asked d vars t = .ok u) :
    e.Named s := by
  obtain ⟨_, h1, _⟩ := bind_ok ha
  exact ty_named h e h1

/-- The value of a named variable and its term. -/
theorem Vars.word_den (h : Vars num f σ vars s) {x : Name} {l : Slot} {w : Nat} (hl : findSlot vars x = some l)
    (hw : s.word x = some w) : l.term.den σ = w ∧ l.term.v < f.tab.size ∧ w < wordBound := by
  obtain ⟨v, hv, hi⟩ := h.find hl
  have hf := hi.fits
  have hb := hi.word
  rw [Vals.word, hv] at hw
  cases v with
  | word z =>
    cases hw
    cases hs : l.shape with
    | word m t =>
      rw [hs] at hf
      rw [show l.term.den σ = w from hf] at hb ⊢
      exact ⟨rfl, hi.known, lt_word hb.2⟩
    | _ => rw [hs] at hf; exact hf.elim
  | _ => cases hw

theorem Vars.array_den (h : Vars num f σ vars s) {x : Name} {l : Slot} {ws : List Nat} (hl : findSlot vars x = some l)
    (hw : s.array x = some ws) : l.term.den σ = ws.length ∧ l.term.v < f.tab.size ∧ ws.length < wordBound ∧
      ∀ w ∈ ws, w < wordBound := by
  obtain ⟨v, hv, hi⟩ := h.find hl
  have hf := hi.fits
  have hb := hi.word
  rw [Vals.array, hv] at hw
  cases v with
  | arr z =>
    cases hw
    cases hs : l.shape with
    | arr m t =>
      rw [hs] at hf
      obtain ⟨h1, h2, h3⟩ := hf
      rw [h1] at hb ⊢
      exact ⟨rfl, hi.known, lt_word hb.2, h3⟩
    | _ => rw [hs] at hf; exact hf.elim
  | _ => cases hw

theorem Num.eval_sound {cl : Bool} (e : Num) : ∀ {f g : Facts} {σ : Nat → Int} {t : Term}, f.Sat σ → 0 < f.tab.size →
    Vars num f σ vars s → e.Named s → e.eval cl vars f = .ok (t, g) →
    ∃ τ w, Valued f σ (e.run s) t g τ w := by
  induction e with
  | lit n =>
    intro f g σ t h h0 _ hn he
    cases he
    exact ⟨σ, n, .refl h, if_pos hn, by rw [Term.den, Term.const, h.zero, Int.zero_add], h0, hn⟩
  | var x =>
    intro f g σ t h h0 hv hn he
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hn
    rw [Num.eval] at he
    split at he
    · rename_i hf
      cases he
      obtain ⟨h1, h2, h3⟩ := hv.word_den hf hw
      exact ⟨σ, w, .refl h, hw, h1, h2, h3⟩
    · cases he
  | len a =>
    intro f g σ t h h0 hv hn he
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hn
    rw [Num.eval] at he
    split at he
    · rename_i hf
      cases he
      obtain ⟨h1, h2, h3, _⟩ := hv.array_den hf hw
      exact ⟨σ, w.length, .refl h, by rw [Num.run, hw]; rfl, h1, h2, h3⟩
    · cases he
  | paren e ih => exact fun h h0 hv hn he => ih h h0 hv hn he
  | cast e u ih => exact fun h h0 hv hn he => ih h h0 hv hn he
  | bin o a b iha ihb =>
    intro f g σ t h h0 hv hn he
    obtain ⟨⟨r1, f1⟩, h1, he⟩ := bind_ok he
    obtain ⟨⟨r2, f2⟩, h2, he⟩ := bind_ok he
    obtain ⟨τ, x, h3⟩ := iha h h0 hv hn.1 h1
    obtain ⟨υ, y, h4⟩ := ihb h3.grows.sat (Nat.lt_of_lt_of_le h0 h3.grows.size) (hv.grows h3.grows) hn.2 h2
    obtain ⟨φ, w, h5⟩ := Op.eval_sound (cl := cl) ⟨h4.grows.sat, (h4.grows.agree.den h3.known).trans h3.den, h4.den,
      Nat.lt_of_lt_of_le h3.known h4.grows.size, h4.known, h3.word, h4.word⟩ he
    exact ⟨φ, w, (h3.grows.trans h4.grows).trans h5.grows, by rw [Num.run, h3.runs, h4.runs]; exact h5.runs, h5.den,
      h5.known, h5.word⟩

theorem CmpOp.follows_run {o : CmpOp} {a b : Term} {x y : Nat} (h : f.Sat σ) (ha : a.den σ = x) (hb : b.den σ = y)
    (hf : o.follows f a b = true) : o.run x y = true := by
  have fo : ∀ {k : Int}, f.follows a b k = true → (x : Int) ≤ y + k := fun hk => by
    have := h.follows hk
    rwa [ha, hb] at this
  have of : ∀ {k : Int}, f.follows b a k = true → (y : Int) ≤ x + k := fun hk => by
    have := h.follows hk
    rwa [ha, hb] at this
  cases o with
  | eq =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hf
    have := fo h1
    have := of h2
    exact beq_iff_eq.mpr (by omega)
  | ne =>
    refine bne_iff_ne.mpr ?_
    rcases (Bool.or_eq_true _ _).mp hf with h1 | h1
    · have := fo h1
      omega
    · have := of h1
      omega
  | lt => have := fo hf; exact decide_eq_true (by omega)
  | le => have := fo hf; exact decide_eq_true (by omega)
  | gt => have := of hf; exact decide_eq_true (by omega)
  | ge => have := of hf; exact decide_eq_true (by omega)

theorem CmpOp.assume_sound {o : CmpOp} {a b : Term} {x y : Nat} (h : f.Sat σ) (ha : a.den σ = x) (hb : b.den σ = y)
    (hr : o.run x y = true) : Grows f σ (o.assume f a b) σ := by
  have ab : ∀ {f : Facts} {k : Int}, f.Sat σ → (x : Int) ≤ y + k → Grows f σ (f.add a b k) σ := fun h hk =>
    sat_add h (by rw [ha, hb]; exact hk)
  have ba : ∀ {f : Facts} {k : Int}, f.Sat σ → (y : Int) ≤ x + k → Grows f σ (f.add b a k) σ := fun h hk =>
    sat_add h (by rw [ha, hb]; exact hk)
  cases o with
  | eq =>
    have hr : x = y := beq_iff_eq.mp hr
    have h1 := ab (k := 0) h (by omega)
    exact h1.trans (ba h1.sat (by omega))
  | ne =>
    have hr : x ≠ y := bne_iff_ne.mp hr
    rw [CmpOp.assume]
    split
    · rename_i hf
      have := h.follows hf
      rw [ha, hb] at this
      exact ab h (by omega)
    · split
      · rename_i hf
        have := h.follows hf
        rw [ha, hb] at this
        exact ba h (by omega)
      · exact .refl h
  | lt => have hr := decide_eq_true_eq.mp hr; exact ab h (by omega)
  | le => have hr := decide_eq_true_eq.mp hr; exact ab h (by omega)
  | gt => have hr := decide_eq_true_eq.mp hr; exact ba h (by omega)
  | ge => have hr := decide_eq_true_eq.mp hr; exact ba h (by omega)

theorem CmpOp.opposite_run (o : CmpOp) (x y : Nat) : o.opposite.run x y = !o.run x y := by
  cases o with
  | eq => rfl
  | ne => exact (Bool.not_not _).symm
  | lt | le | gt | ge =>
    rw [CmpOp.opposite, CmpOp.run, CmpOp.run, ← decide_not]
    exact decide_eq_decide.mpr (by omega)

/-- Both sides of the comparisons are named. -/
def NamedAll (s : Vals) (cs : List Cmp) : Prop := ∀ c ∈ cs, c.a.Named s ∧ c.b.Named s

theorem cond_named (h : Vars num f σ vars s) {c : Cond} {u : Unit} (hc : c.ty d vars = .ok u) : NamedAll s c.all := by
  intro e he
  have h2 := forM_ok hc e he
  obtain ⟨_, ha, h2⟩ := bind_ok h2
  obtain ⟨_, hb, _⟩ := bind_ok h2
  exact ⟨ty_named h _ ha, ty_named h _ hb⟩

/-- The comparisons are decided from left to right; where all hold, so do the facts after them; and where each had to
    follow, all hold. -/
theorem assumeAll_sound {cl : Bool} {r : Demand} : ∀ {cs : List Cmp} {f g : Facts} {σ : Nat → Int}, f.Sat σ →
    0 < f.tab.size → Vars num f σ vars s → NamedAll s cs → assumeAll cl r vars cs f = .ok g →
    ∃ b, cmpsRun s cs = some b ∧ (r ≠ none → b = true) ∧ (b = true → ∃ τ, Grows f σ g τ)
  | [], f, g, σ, h, _, _, _, he => by
    cases he
    exact ⟨true, rfl, fun _ => rfl, fun _ => ⟨σ, .refl h⟩⟩
  | c :: cs, f, g, σ, h, h0, hv, hn, he => by
    obtain ⟨⟨t1, f1⟩, h1, he⟩ := bind_ok he
    obtain ⟨⟨t2, f2⟩, h2, he⟩ := bind_ok he
    have he : (r ≠ none → c.op.follows f2 t1 t2 = true) ∧ assumeAll cl r vars cs (c.op.assume f2 t1 t2) = .ok g := by
      cases r with
      | none => exact ⟨fun h => absurd rfl h, he⟩
      | some r =>
        obtain ⟨_, h3, he⟩ := bind_ok he
        exact ⟨fun _ => need_ok h3, he⟩
    obtain ⟨h3, he⟩ := he
    obtain ⟨n1, n2⟩ := hn c List.mem_cons_self
    obtain ⟨τ, x, h4⟩ := c.a.eval_sound h h0 hv n1 h1
    have h0' := Nat.lt_of_lt_of_le h0 h4.grows.size
    obtain ⟨υ, y, h5⟩ := c.b.eval_sound h4.grows.sat h0' (hv.grows h4.grows) n2 h2
    have hx := (h5.grows.agree.den h4.known).trans h4.den
    have hrun : c.run s = some (c.op.run x y) := by
      rw [Cmp.run, h4.runs, h5.runs]
      rfl
    have hsure : r ≠ none → c.op.run x y = true := fun hr =>
      CmpOp.follows_run h5.grows.sat hx h5.den (h3 hr)
    rw [cmpsRun, hrun, Option.bind_some]
    cases hb : c.op.run x y with
    | false => exact ⟨false, rfl, fun hr => hb ▸ hsure hr, nofun⟩
    | true =>
      have h6 := CmpOp.assume_sound h5.grows.sat hx h5.den hb
      have h7 := (h4.grows.trans h5.grows).trans h6
      obtain ⟨b, h8, h9, h10⟩ := assumeAll_sound h6.sat (Nat.lt_of_lt_of_le h0 h7.size) (hv.grows h7)
        (fun c hc => hn c (List.mem_cons_of_mem _ hc)) he
      exact ⟨b, h8, h9, fun hb => let ⟨φ, h⟩ := h10 hb; ⟨φ, h7.trans h⟩⟩

/-- Where a condition does not hold. -/
theorem unless_sound {c : Cond} (h : f.Sat σ) (h0 : 0 < f.tab.size) (hv : Vars num f σ vars s) (hn : NamedAll s c.all)
    (hr : c.run s = some false) (he : c.unless vars f = .ok g) : ∃ τ, Grows f σ g τ := by
  obtain ⟨a, l⟩ := c
  cases l with
  | cons => cases he; exact ⟨σ, .refl h⟩
  | nil =>
    obtain ⟨b, h1, _, h3⟩ := assumeAll_sound (r := none) h h0 hv (cs := [⟨a.op.opposite, a.a, a.b⟩]) (fun c hc => by
      rw [List.mem_singleton.mp hc]
      exact hn a List.mem_cons_self) he
    refine h3 ?_
    have hr : ((a.a.run s).bind fun x => (a.b.run s).map fun y => a.op.run x y).bind (fun b => if b then some true else
        some false) = some false := hr
    have h1 : ((a.a.run s).bind fun x => (a.b.run s).map fun y => a.op.opposite.run x y).bind (fun b => if b then
        some true else some false) = some b := h1
    cases hx : a.a.run s with
    | none => rw [hx] at hr; cases hr
    | some x =>
      cases hy : a.b.run s with
      | none => rw [hx, hy] at hr; cases hr
      | some y =>
        rw [hx, hy] at h1 hr
        have hr : (if a.op.run x y then some true else some false) = some false := hr
        have h1 : (if a.op.opposite.run x y then some true else some false) = some b := h1
        rw [CmpOp.opposite_run] at h1
        cases ho : a.op.run x y with
        | true => rw [ho] at hr; cases hr
        | false => rw [ho] at h1; cases h1; rfl

/-- Clauses, one after another. -/
theorem clauses_sound {r : Demand} : ∀ {cs : List Cond} {f g : Facts} {σ : Nat → Int}, f.Sat σ → 0 < f.tab.size →
    Vars num f σ vars s → (∀ c ∈ cs, NamedAll s c.all) → (r ≠ none ∨ Holds s cs) → clauses r vars cs f = .ok g →
    Holds s cs ∧ ∃ τ, Grows f σ g τ
  | [], f, g, σ, h, _, _, _, _, he => by
    cases he
    exact ⟨fun _ hc => (by cases hc), σ, .refl h⟩
  | c :: cs, f, g, σ, h, h0, hv, hn, hh, he => by
    obtain ⟨f1, h1, he⟩ := bind_ok (x := assumeAll true r vars c.all f) (f := fun f => clauses r vars cs f) (by
      rw [clauses, List.foldlM_cons] at he
      exact he)
    obtain ⟨b, h2, h3, h4⟩ := assumeAll_sound h h0 hv (hn c List.mem_cons_self) h1
    have hb : b = true := by
      rcases hh with hh | hh
      · exact h3 hh
      · exact Option.some.inj (h2.symm.trans (hh c List.mem_cons_self))
    obtain ⟨τ, h5⟩ := h4 hb
    obtain ⟨h6, υ, h7⟩ := clauses_sound h5.sat (Nat.lt_of_lt_of_le h0 h5.size) (hv.grows h5)
      (fun c hc => hn c (List.mem_cons_of_mem _ hc))
      (hh.imp_right fun hh c hc => hh c (List.mem_cons_of_mem _ hc)) he
    refine ⟨fun e he => ?_, υ, h5.trans h7⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact h2.trans (congrArg some hb)
    · exact h6 e he

end Gabbro.Core.Lang.M0a
