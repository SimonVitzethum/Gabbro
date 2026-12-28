module

public import Core.Trusted.Axiomatic.Thread
public import Core.Trusted.Proofs.Code.ClockTicks
public import Core.Trusted.Proofs.Ideal.Later.Later

/-
  Two executions of B that are the same below an index (`Below`): what an execution records of the events before an
  index, and what an update before it writes, is the same in both, whatever comes at the index and after it.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- `x` and `y` are the same below the index `n`: the same start, the same events and the same order of them. -/
structure Below (x y : Execution) (n : Nat) : Prop where
  img0 : y.img0 = x.img0
  ua0 : y.ua0 = x.ua0
  domain0 : y.domain0 = x.domain0
  durRegion : y.durRegion = x.durRegion
  event : ∀ k, k < n → y.event k = x.event k
  po : ∀ j k, j < n → k < n → (y.po j k ↔ x.po j k)
  hb : ∀ j k, k < n → (Hb y j k ↔ Hb x j k)

theorem Below.symm {x y : Execution} {n : Nat} (L : Below x y n) : Below y x n :=
  ⟨L.img0.symm, L.ua0.symm, L.domain0.symm, L.durRegion.symm, fun k h => (L.event k h).symm,
    fun j k h h' => (L.po j k h h').symm, fun j k h => (L.hb j k h).symm⟩

theorem Below.mono {x y : Execution} {n m : Nat} (L : Below x y n) (h : m ≤ n) : Below x y m :=
  ⟨L.img0, L.ua0, L.domain0, L.durRegion, fun k h' => L.event k (Nat.lt_of_lt_of_le h' h),
    fun j k h1 h2 => L.po j k (Nat.lt_of_lt_of_le h1 h) (Nat.lt_of_lt_of_le h2 h),
    fun j k h' => L.hb j k (Nat.lt_of_lt_of_le h' h)⟩

theorem find?_agree {α : Type} {p q : α → Bool} {l : List α} (h : ∀ a ∈ l, p a = q a) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.find?_cons, List.find?_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem all_agree {α : Type} {p q : α → Bool} {l : List α} (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.all_cons, List.all_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem elim_agree {α β : Type} {o : Option α} {b : β} {f g : α → β} (h : ∀ a, o = some a → f a = g a) :
    o.elim b f = o.elim b g := by
  cases o with
  | none => rfl
  | some a => exact h a rfl

section
variable {f g : Nat → Option Ev} {u : Nat} (h : ∀ k, k < u → g k = f k)
include h

theorem identAlive_below (l : Nat) (hd : Handle) (e : Event) (w : Nat) {m : Nat} (hm : m ≤ u) :
    identAlive g l hd e w m = identAlive f l hd e w m := by
  rw [identAlive, identAlive, identState, identState]
  refine congrArg Prod.snd (foldl_agree (fun a k hk => ?_) _)
  rw [identStep, identStep, h k (Nat.lt_of_lt_of_le (List.mem_range.mp hk) hm)]

theorem newest_below {l w : Nat} {hd : Handle} {e : Event} (hn : newestDevWriteAt f l w u hd e) :
    newestDevWriteAt g l w u hd e := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hn
  refine ⟨by rw [h w h4]; exact h1, h2, h3, h4, fun w' h' e' k1 k2 k3 k4 => ?_, fun k k1 k2 => ?_, fun k k1 k2 => ?_,
    fun k k1 k2 => ?_, by rw [identAlive_below h _ _ _ _ (Nat.le_refl u)]; exact h9⟩
  · rw [h w' k2] at k3
    rcases h5 w' h' e' k1 k2 k3 k4 with h10 | ⟨k, k5, k6, h10⟩
    · exact Or.inl h10
    · refine Or.inr ⟨k, k5, k6, ?_⟩
      rw [h k k6, identAlive_below h _ _ _ _ k6]
      exact h10
  · rw [h k k2]; exact h6 k k1 k2
  · rw [h k k2]; exact h7 k k1 k2
  · rw [h k k2]; exact h8 k k1 k2

theorem pending_below {l w : Nat} {hd : Handle} {e : Event} (hn : pendingDevWriteAt f l w u hd e) :
    pendingDevWriteAt g l w u hd e := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hn
  refine ⟨by rw [h w h4]; exact h1, h2, h3, h4, fun k k1 k2 => ?_,
    by rw [identAlive_below h _ _ _ _ (Nat.le_refl u)]; exact h6⟩
  rw [h k k2]
  exact h5 k k1 k2

end

namespace Below

variable {x y : Execution} {n : Nat} (L : Below x y n)
include L

theorem range {i k : Nat} (hi : i ≤ n) (hk : k ∈ List.range i) : y.event k = x.event k :=
  L.event k (Nat.lt_of_lt_of_le (List.mem_range.mp hk) hi)

theorem cellsAt {i : Nat} (hi : i ≤ n) : y.cellsAt i = x.cellsAt i := by
  induction i with
  | zero => rfl
  | succ i ih => funext b; rw [Execution.cellsAt, Execution.cellsAt, L.event i hi, ih (Nat.le_of_succ_le hi)]

theorem shapeAt {i : Nat} (hi : i ≤ n) : y.shapeAt i = x.shapeAt i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Execution.shapeAt, Execution.shapeAt, L.event i hi, ih (Nat.le_of_succ_le hi)]

theorem poolAt {i : Nat} (hi : i ≤ n) : y.poolAt i = x.poolAt i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Execution.poolAt, Execution.poolAt, L.event i hi, ih (Nat.le_of_succ_le hi)]

theorem roomAt (hw : Hw) {i : Nat} (hi : i ≤ n) : y.roomAt hw i = x.roomAt hw i := by
  rw [Execution.roomAt, Execution.roomAt, L.poolAt hi, L.shapeAt hi]

theorem sizesAt {i : Nat} (hi : i ≤ n) : y.sizesAt i = x.sizesAt i := by
  funext b
  rw [Execution.sizesAt, Execution.sizesAt, L.cellsAt hi]

theorem youngest (b : Nat) {i : Nat} (hi : i ≤ n) : y.youngestAllocLabel b i = x.youngestAllocLabel b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      rw [Execution.youngestAllocLabel, Execution.youngestAllocLabel, L.event i hi, ih (Nat.le_of_succ_le hi)]

theorem upTo {i : Nat} (hi : i ≤ n) : y.upTo i = x.upTo i := filterMap_agree fun _ hk => L.range hi hk

theorem heldList (c : Ctx) {i : Nat} (hi : i ≤ n) : y.heldList c i = x.heldList c i := by
  have h := L.upTo hi
  rw [Execution.upTo, Execution.upTo] at h
  rw [Execution.heldList, Execution.heldList, h]

theorem createdLabelAt (h : Handle) {i : Nat} (hi : i ≤ n) : y.createdLabelAt h i = x.createdLabelAt h i := by
  rw [Execution.createdLabelAt, Execution.createdLabelAt, L.cellsAt hi, L.youngest _ hi]

theorem cellBases (t : TCtl) {i : Nat} (hi : i ≤ n) (ins : Instr) : t.cellBases y i ins = t.cellBases x i ins := by
  cases ins <;> simp only [TCtl.cellBases, L.cellsAt hi, L.heldList _ hi]

theorem view (t : TCtl) {i : Nat} (hi : i ≤ n) (ins : Instr) : t.view y i ins = t.view x i ins := by
  rw [TCtl.view, TCtl.view, L.cellBases t hi]

theorem touchOf (t t' : TCtl) {i : Nat} (hi : i ≤ n) (ins : Instr) : t.touchOf y i t' ins = t.touchOf x i t' ins := by
  rw [TCtl.touchOf, TCtl.touchOf, L.cellBases t hi]

theorem uarchAt {i : Nat} (hi : i ≤ n) (cell : Nat) : y.uarchAt i cell = x.uarchAt i cell := by
  rw [Execution.uarchAt, Execution.uarchAt, L.ua0]
  exact foldl_agree (fun a k hk => by rw [L.range hi hk]) _

theorem timelineBefore {i : Nat} (hi : i ≤ n) : y.timelineBefore i = x.timelineBefore i :=
  filterMap_agree fun k hk => by rw [L.range hi hk]

theorem startNo {i : Nat} (hi : i ≤ n) : y.startNo i = x.startNo i :=
  startNo_congr fun k hk => congrArg (Option.any _) (L.event k (Nat.lt_of_lt_of_le hk hi))

theorem ticksBy {i : Nat} (hi : i ≤ n) {q q' : Ctx × Nat → Nat → Bool}
    (hq : ∀ k p, k < i → x.tickAt k = some p → q' p k = q p k) : y.ticksBy q' i = x.ticksBy q i :=
  ticksBy_congr (fun k hk => congrArg (Option.bind · Ev.tickOf) (L.event k (Nat.lt_of_lt_of_le hk hi)))
    (fun k hk => congrArg (Option.any _) (L.event k (Nat.lt_of_lt_of_le hk hi))) hq

theorem visibleUpdate {i : Nat} (hi : i ≤ n) (l : Nat) :
    visibleUpdate y.durRegion (y.upTo i) l = visibleUpdate x.durRegion (x.upTo i) l := by
  rw [L.durRegion, L.upTo hi]

theorem bypassAt {i : Nat} (hi : i ≤ n) : y.bypassAt i = x.bypassAt i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      have h1 := Nat.le_of_succ_le hi
      have hb : ∀ l, ((List.range i).reverse.find? fun u => match y.event u with
            | some (.devWrite hh e) => e.kind.writes && decide (e.loc = l) &&
                ((List.range i).all fun k => !(decide (u < k) && !Axiomatic.identAlive y.event l hh e u (k + 1)))
            | _ => false) = (List.range i).reverse.find? fun u => match x.event u with
            | some (.devWrite hh e) => e.kind.writes && decide (e.loc = l) &&
                ((List.range i).all fun k => !(decide (u < k) && !Axiomatic.identAlive x.event l hh e u (k + 1)))
            | _ => false := by
        intro l
        refine find?_agree fun u hu => ?_
        rw [L.range h1 (List.mem_reverse.mp hu)]
        have ha : ∀ hh e, ((List.range i).all fun k =>
            !(decide (u < k) && !Axiomatic.identAlive y.event l hh e u (k + 1))) = (List.range i).all fun k =>
              !(decide (u < k) && !Axiomatic.identAlive x.event l hh e u (k + 1)) := fun hh e =>
          all_agree fun k hk => by
            rw [identAlive_below (u := n) L.event l hh e u (Nat.lt_of_lt_of_le (List.mem_range.mp hk) h1)]
        simp only [ha]
      rw [Execution.bypassAt, Execution.bypassAt, ih h1, Execution.bypassStep, Execution.bypassStep, L.event i hi,
        L.durRegion, L.upTo hi, L.upTo h1]
      cases he : x.event i with
      | none => rfl
      | some e =>
          cases e with
          | drainDev l =>
              refine (congrArg (fun o => Option.elim o (x.bypassAt i) fun u => match y.event u with
                | some (.devWrite _ e) => (e.ctx, l, i, false) :: x.bypassAt i
                | _ => x.bypassAt i) (hb l)).trans (elim_agree fun u hu => ?_)
              rw [L.range h1 (List.mem_reverse.mp (List.mem_of_find?_eq_some hu))]
              rfl
          | _ => rfl

theorem seedVal (l : Nat) : y.seedVal l = x.seedVal l := by
  rw [Execution.seedVal, Execution.seedVal, L.durRegion, L.img0]

/-- What an update before the index writes is the same in both. -/
theorem updateValue {u l v : Nat} (hu : u < n) (h : x.UpdateValue u l v) : y.UpdateValue u l v := by
  have ev := L.event u hu
  have old : ∀ k, k < u → y.event k = x.event k := fun k hk => L.event k (Nat.lt_trans hk hu)
  unfold Execution.UpdateValue at h ⊢
  rw [ev]
  rcases h with h | h | h | ⟨m, h1, h2⟩ | h | ⟨l', w, hh, e, h1, h2, h3⟩ | ⟨hh, e, v', w, h1, h2, h3⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · obtain ⟨d, a, c, base, size, gen, o, lb, k, p, h3, h4, h5, h6, h7, h8, h9⟩ := h1
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨m, ⟨d, a, c, base, size, gen, o, lb, k, p, by rw [ev]; exact h3, h4, h5, h6,
      by rw [old a h8]; exact h7, h8, fun a' c'' s g o l k p d y q k1 k2 => ?_⟩, h2⟩)))
    rw [old a' k2]
    exact h9 a' c'' s g o l k p d y q k1 k2
  · obtain ⟨m, h⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, ev.trans h⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l', w, hh, e, h1, h2, newest_below old h3⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hh, e, v', w, h1, h2, pending_below old h3⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

theorem readValue {l v : Nat} {rf : Option Nat} (hr : ∀ w, rf = some w → w < n) (h : ReadValue x l rf v) :
    ReadValue y l rf v := by
  cases rf with
  | none => exact h.trans (L.seedVal l).symm
  | some w => exact L.updateValue (hr w rfl) h

theorem created {a b s g o l p : Nat} {k : CellKind} (ha : a < n) (h : x.Created a b s g o l k p) :
    y.Created a b s g o l k p := by
  rw [Execution.Created, L.event a ha]
  exact h

theorem crash {k : Nat} (hk : k < n) (h : x.event k = some .crash ∨ x.event k = some .crashWarm) :
    y.event k = some .crash ∨ y.event k = some .crashWarm := by
  rw [L.event k hk]
  exact h

end Below

end Gabbro.Core.Axiomatic
