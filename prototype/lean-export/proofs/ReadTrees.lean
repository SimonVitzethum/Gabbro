import ReadItems
import Page
import UniqueStatements
import Prog.parse
import Prog.translate
/-! # The declarations of a group: read, turned into Lean and put on the page -/
open Gab' Spec Source Grammar

/-- `ds` are the declarations `order[first]`, `order[first + 1]` and so on, as the grammar reads them. -/
def Listed (D : Desk) (first : Int) (ds : List Decl) : Prop :=
  ∀ (n : Nat) (d : Decl), ds[n]? = some d → DeclAt D D.t.begins[D.order[first + n]!]! D.order[first + n]! d

theorem Listed.det {D : Desk} {first : Int} {ds es : List Decl} (h : Listed D first ds) (h' : Listed D first es)
    (hn : ds.length = es.length) : ds = es := by
  refine List.ext_getElem? fun n => ?_
  by_cases k : n < ds.length
  · have k1 := List.getElem?_eq_getElem k
    have k2 := List.getElem?_eq_getElem (hn ▸ k : n < es.length)
    have k3 := (h n _ k1).det (h' n _ k2)
    rw [k1, k2, k3]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem Listed.push {D : Desk} {first k : Int} {ds : List Decl} (h : Listed D first ds) (hk : (ds.length : Int) = k - first)
    {d : Decl} (hd : DeclAt D D.t.begins[D.order[k]!]! D.order[k]! d) : Listed D first (ds ++ [d]) := by
  intro n e h1
  by_cases k1 : n < ds.length
  · rw [List.getElem?_append_left k1] at h1; exact h n e h1
  · rw [List.getElem?_append_right (by omega)] at h1
    by_cases k2 : n - ds.length = 0
    · rw [k2] at h1; cases h1
      rwa [show first + (n : Int) = k by omega]
    · rw [List.getElem?_eq_none (by rw [List.length_singleton]; omega)] at h1; cases h1

/-- The desk `d` is `D`, but for which declarations are ready. -/
def OnlyReady (D d : Desk) : Prop := ∃ v, d = Prog.desk.Desk.set'ready D v

theorem OnlyReady.rfl {D : Desk} : OnlyReady D D := ⟨D.ready, Eq.refl _⟩
theorem OnlyReady.set {D d : Desk} (h : OnlyReady D d) (v : List Bool) : OnlyReady D (Prog.desk.Desk.set'ready d v) := by
  obtain ⟨w, h⟩ := h; subst h; exact ⟨v, Eq.refl _⟩
theorem OnlyReady.order {D d : Desk} (h : OnlyReady D d) : d.order = D.order := by obtain ⟨w, h⟩ := h; subst h; exact Eq.refl _
theorem OnlyReady.begins {D d : Desk} (h : OnlyReady D d) : d.t.begins = D.t.begins := by obtain ⟨w, h⟩ := h; subst h; exact Eq.refl _
theorem OnlyReady.sort {D d : Desk} (h : OnlyReady D d) : d.t.sort = D.t.sort := by obtain ⟨w, h⟩ := h; subst h; exact Eq.refl _
theorem OnlyReady.line {D d : Desk} (h : OnlyReady D d) : d.t.line = D.t.line := by obtain ⟨w, h⟩ := h; subst h; exact Eq.refl _

/-- What a group owes: only what is ready changes in the desk, and the words are the trees of its declarations. -/
structure Grouped (D : Desk) (first last : Int) (c : Bool) (y : Desk × Reading × Wds) : Prop where
  desk : OnlyReady D y.1
  read : ∃ ds : List Decl, (ds.length : Int) = last - first ∧ Listed y.1 first ds ∧ y.2.2.all = forest (ds.map Decl.tree)
  good : Good y.2.2
  circle : c = true → ∀ k, first ≤ k → k < last → D.t.sort[D.order[k]!]! = Prog.desk.FN

theorem cleared {o : Wds} (h : o.word.len = Prog.tree.WORDS) :
    Good (Prog.tree.Words.set'used o 0) ∧ (Prog.tree.Words.set'used o 0).all = [] :=
  ⟨⟨h, Int.le_refl _, h ▸ len_nonneg _⟩, rfl⟩

theorem trees_get (D : Desk) {r : Reading} {o : Wds} {first last : Int} (h : Room r) (ho : o.word.len = Prog.tree.WORDS)
    (hl : first < last) (hb : ∀ k, first ≤ k → k < last → 0 ≤ D.t.begins[D.order[k]!]!) :
    Owes (Prog.parse.trees D r o first last) fun (_ : Unit) y =>
      Grouped D first last (Prog.parse.is_circle D first last) y := by
  unfold Prog.parse.trees
  have hi := fun (d : Desk) (c : Int) r o1 q s (h : Room r) (hb : 0 ≤ d.t.begins[c]!) (hs : Since o1 s q) =>
    item_gets d h hb hs
  cover one := Prog.«parse.items».one at hi
  have h1 : Good (Prog.tree.Words.set'used o 0) ∧ (Prog.tree.Words.set'used o 0).all = [] :=
    cleared ho
  cover q := Prog.tree.Words.set'used o 0 at h1
  obtain ⟨h1, hz⟩ := h1
  obtain ⟨c, hc⟩ : ∃ c, c = Prog.parse.is_circle D first last := ⟨_, rfl⟩
  rw [← hc]
  clear hc
  change Owes (body _) _
  refine owes_body ?_
  let I := fun (k : Int) (y : Reading × Desk) => y.1 = r ∧ OnlyReady D y.2 ∧
    (c = true → ∀ k', first ≤ k' → k' < k → D.t.sort[D.order[k']!]! = Prog.desk.FN)
  refine next_of (I last) (eachFlow_wp I ⟨rfl, .rfl, fun _ _ _ _ => by omega⟩ ?_
    fun y h => by rwa [show max first last = last by omega] at h) ?_
  · intro k ⟨r1, d1⟩ h1 h2 ⟨k1, k2, k3⟩
    dsimp only at k1 k2 ⊢
    subst k1
    rw [k2.order, k2.sort]
    room
    rw [wp_ite]; refine ⟨fun k4 => ?_, fun k4 => ?_⟩
    · tidy; rw [wp_must]; exact ⟨fun e _ => by done, fun _ _ => by done⟩
    have k5 : c = true → ∀ k', first ≤ k' → k' < k + 1 → D.t.sort[D.order[k']!]! = Prog.desk.FN := by
      intro k6 k' k7 k8
      by_cases k9 : k' = k
      · subst k9; exact Decidable.not_not.1 fun e => k4 ⟨k6, e⟩
      · exact k3 k6 k' k7 (by omega)
    cases c with
    | true => exact ⟨rfl, k2.set _, k5⟩
    | false => exact ⟨rfl, k2, k5⟩
  · intro ⟨r1, d⟩ ⟨k1, k2, k3⟩
    dsimp only at k1 k2 k3 ⊢
    subst k1
    let J := fun (k : Int) (y : Reading × Wds) => ∃ ds : List Decl, (ds.length : Int) = k - first ∧
      Listed d first ds ∧ Since q (forest (ds.map Decl.tree)) y.2 ∧ Room y.1
    refine next_of (J last) (eachFlow_wp J
      ⟨[], by rw [List.length_nil]; omega, fun _ _ h => (by cases h), Since.start h1, h⟩ ?_
      fun y h => by rwa [show max first last = last by omega] at h) ?_
    · intro k ⟨r2, o2⟩ h1 h2 ⟨ds, l1, l2, l3, l4⟩
      dsimp only at l3 l4 ⊢
      room
      have h5 := hb k h1 h2
      rw [← k2.order, ← k2.begins] at h5
      read hi d _ _ _ _ _ l4 h5 l3 with u ⟨r3, o3⟩ ⟨e, L2, j2, m1, m2, m3⟩
      refine ⟨ds ++ [e], ?_, l2.push l1 m1, ?_, m2.room, m2.room'⟩
      · rw [List.length_append, List.length_singleton]; omega
      · rw [List.map_append, forest_append, List.map_singleton, forest_one]; exact m3
    · intro ⟨r2, o2⟩ ⟨ds, l1, l2, l3, l4⟩
      dsimp only at l3 l4 ⊢
      done
      exact ⟨k2, ⟨ds, by omega, l2, by rw [l3.2, hz, List.nil_append]⟩, l3.1, k3⟩

/-- Whatever becomes of a group, only what is ready changes in the desk. -/
theorem trees_desk (D : Desk) (r : Reading) (o : Wds) (first last : Int) : OnlyReady D (Prog.parse.trees D r o first last).2.1 := by
  unfold Prog.parse.trees
  hide q := Prog.tree.Words.set'used o 0
  hide c := Prog.parse.is_circle D first last
  hide one := Prog.«parse.items».one
  refine body_of (Q := fun y : Except Failure Unit × Desk × Reading × Wds => OnlyReady D y.2.1) ?_
  dsimp only
  refine next_of (fun y => OnlyReady D y.2) (eachFlow_wp (fun _ y => OnlyReady D y.2) .rfl ?_ fun _ h => h) ?_
  · intro k ⟨r1, d⟩ _ _ h
    dsimp only at h ⊢
    rw [wp_ite]; refine ⟨fun _ => h, fun _ => ?_⟩
    rw [wp_ite]; refine ⟨fun _ => ?_, fun _ => ?_⟩
    · rw [wp_must]; exact ⟨fun _ _ => h, fun _ _ => h⟩
    · cases c with
      | true => exact h.set _
      | false => exact h
  · intro ⟨r1, d⟩ h
    dsimp only at h ⊢
    refine next_of (fun _ => True) (eachFlow_wp (fun _ _ => True) trivial ?_ fun _ h => h) (fun _ _ => h)
    intro k ⟨r2, o2⟩ _ _ _
    dsimp only
    rw [wp_ite]; refine ⟨fun _ => h, fun _ => ?_⟩
    rw [wp_must]; exact ⟨fun _ _ => h, fun _ _ => trivial⟩

#print axioms trees_get
