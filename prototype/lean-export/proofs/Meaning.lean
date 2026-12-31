import SameGroup
import Fitted
import Program
/-!
# What a page says is what the program does

A page is, group by group, the text of Lean trees. Read as `Means` and `Defines` say, the definitions of such a group make
each of its functions compute what the function in the source computes, as `Runs` says. Names are their letters.
-/
open Gab' Spec Prog Source Grammar Means Runs

namespace Same

/-- The letters of a token. -/
def letters (T : desk.Tables) (a : Int) : List Int := textAt T T.start[a]! T.stop[a]!

theorem same_letters {D : desk.Desk} (h : Spelt D.t) : Texts D (letters D.t) := by
  intro a b ha hb
  rw [same_iff]
  constructor
  · intro g
    unfold letters textAt chars
    rw [← g.long]
    exact List.map_congr_left fun n hn => g.letters n (by have := List.mem_range.mp hn; omega)
  · intro g
    have l := congrArg List.length g
    unfold letters textAt at l g
    rw [chars_length, chars_length] at l
    have h1 := h a; have h2 := h b
    refine ⟨⟨ha, hb⟩, ⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩, by omega, fun n hn => ?_⟩
    unfold chars at g
    have g := congrArg (fun l : List Int => l[n]?) g
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_range (by omega), List.getElem?_range (by omega)] at g
    exact Option.some.inj g

/-! ## Which declarations a group holds -/

theorem together_same (D : desk.Desk) {k last : Int} (h : k < last) (hf : ∀ p, k ≤ p → p < last → D.order[p]! < desk.ITEMS) :
    (∀ p, k ≤ p → p < parse.together D k last → D.low[D.order[p]!]! = D.low[D.order[k]!]!) ∧
      (parse.together D k last < last → D.low[D.order[parse.together D k last]!]! ≠ D.low[D.order[k]!]!) := by
  unfold parse.together
  refine body_of (Q := fun m => (∀ p, k ≤ p → p < m → D.low[D.order[p]!]! = D.low[D.order[k]!]!) ∧
    (m < last → D.low[D.order[m]!]! ≠ D.low[D.order[k]!]!)) ?_
  rw [wp_ite]; refine ⟨fun n => absurd (hf k (Int.le_refl _) h) (Int.not_lt.mpr n), fun _ => ?_⟩
  refine while_wp (G := fun m => Flow.wp (Flow.ret m) _ _ _ _)
    (fun m => k < m ∧ ∀ p, k ≤ p → p < m → D.low[D.order[p]!]! = D.low[D.order[k]!]!)
    ⟨by omega, fun p p0 p1 => by rw [show p = k by omega]⟩ ?_ (fun m g c => ?_)
  · intro m ⟨k1, k2⟩ k3
    have k3 := of_decide_eq_true k3
    refine ⟨(⟨by omega, fun p p0 p1 => ?_⟩ : k < m + 1 ∧ ∀ p, k ≤ p → p < m + 1 → D.low[D.order[p]!]! = D.low[D.order[k]!]!),
      (by have := k3.1; omega : (last - (m + 1)).toNat < (last - m).toNat)⟩
    by_cases e : p = m
    · rw [e]; exact k3.2.2
    · exact k2 p p0 (by omega)
  · have c := of_decide_eq_false c
    exact ⟨g.2, fun l e => c ⟨l, hf m (by have := g.1; omega) l, e⟩⟩

/-- No group reaches over `k`. -/
def Cut (D : desk.Desk) (first last k : Int) : Prop :=
  ∀ p q, first ≤ p → p < k → k ≤ q → q < last → D.low[D.order[p]!]! ≠ D.low[D.order[q]!]!

theorem Cut.next {D : desk.Desk} {first last k : Int} (ho : Ordered D first last) (h0 : first ≤ k) (h : k < last) (hc : k < parse.together D k last) :
    Cut D first last (parse.together D k last) := by
  obtain ⟨h1, h2⟩ := together_same D h fun p p0 p1 => ho.few p (by omega) p1
  intro p q p0 p1 p2 p3 e
  have g1 := ho.rising p (parse.together D k last - 1) p0 (by omega) (by omega)
  have g2 := h1 (parse.together D k last - 1) (by omega) (by omega)
  have g3 := ho.rising (parse.together D k last - 1) (parse.together D k last) (by omega) (by omega) (by omega)
  have g4 := h2 (by omega)
  have g5 := ho.rising (parse.together D k last) q (by omega) (by omega) p3
  omega

/-- The declarations of the file have their entries. -/
structure InFile (D : desk.Desk) (file first last : Int) : Prop where
  bound : file < desk.FILES
  begins : first = D.t.first[file]!
  stops : last = lastOf D.t file
  of : ∀ i, first ≤ i → i < last → D.t.file_of[i]! = file

theorem listed_item {D : desk.Desk} {k : Int} {ds : List Decl} (h : Listed D k ds) {n : Nat} {f : Function} (hn : ds[n]? = some (.function f)) :
    f.item = D.order[k + n]! ∧ FunctionAt D D.t.begins[D.order[k + n]!]! D.order[k + n]! f := by
  cases h n _ hn with
  | function _ h => exact ⟨by cases h; rfl, h⟩

theorem functions_at {ds : List Decl} {f : Function} (h : f ∈ functions ds) : ∃ n : Nat, ds[n]? = some (.function f) := by
  unfold functions at h
  obtain ⟨d, h1, h2⟩ := List.mem_filterMap.mp h
  cases d with
  | function g => cases h2; exact List.mem_iff_getElem?.mp h1
  | _ => exact nomatch h2

/-- Whom a group calls its own. -/
theorem member_iff {D : desk.Desk} {file first last k m : Int} {ds : List Decl} (ho : Ordered D first last) (he : InFile D file first last)
    (h0 : first ≤ k) (hk : k < m) (hm : m ≤ last) (hg : m = parse.together D k last) (hc : Cut D first last k)
    (hl : Listed D k ds) (hn : (ds.length : Int) = m - k) (hf : ∀ d ∈ ds, ∃ f, d = .function f) {f : Function} (hx : f ∈ functions ds) (g : Int) :
    Lower.isMember D (Lower.self f true) g = true ↔ ∃ f' ∈ functions ds, f'.item = g := by
  obtain ⟨h1, -⟩ := together_same D (show k < last by omega) fun p p0 p1 => ho.few p (by omega) p1
  rw [← hg] at h1
  have hcut := Cut.next ho h0 (show k < last by omega) (by omega)
  rw [← hg] at hcut
  have at_ : ∀ {f}, f ∈ functions ds → ∃ p, k ≤ p ∧ p < m ∧ f.item = D.order[p]! := fun hx => by
    obtain ⟨n, h2⟩ := functions_at hx
    have h3 := (List.getElem?_eq_some_iff.mp h2).1
    exact ⟨k + n, by omega, by omega, (listed_item hl h2).1⟩
  obtain ⟨p, p0, p1, p2⟩ := at_ hx
  have hr := ho.toOnce.range (show first ≤ p by omega) (show p < last by omega)
  have hfile : D.t.file_of[f.item]! = file := by rw [p2]; exact he.of _ hr.1 hr.2
  unfold Lower.isMember
  rw [show (Lower.self f true).item = f.item from rfl, hfile, ← he.begins, decide_eq_true_iff]
  rw [show (if file + 1 < D.t.files then D.t.first[file + 1]! else D.t.items) = last from he.stops.symm]
  constructor
  · rintro ⟨-, -, -, g1, g2, g3⟩
    obtain ⟨n, h2⟩ := List.mem_iff_getElem?.mp (ho.all g g1 g2)
    have h3 := (List.getElem?_eq_some_iff.mp h2).1
    have h4 : n < (last - first).toNat := by unfold _root_.part at h3; rwa [List.length_map, List.length_range] at h3
    have h5 := part_at D.order (show first ≤ first + (n : Int) by omega) (show first + (n : Int) < last by omega)
    rw [show (first + (n : Int) - first).toNat = n by omega, h2] at h5
    have h5 := Option.some.inj h5
    rw [h5, p2] at g3
    have h6 : k ≤ first + n := Int.not_lt.mp fun l => hc _ p (by omega) l p0 (by omega) g3
    have h7 : first + n < m := Int.not_le.mp fun l => hcut p _ (by omega) p1 l (by omega) g3.symm
    have h8 : (first + n - k).toNat < ds.length := by omega
    obtain ⟨f', h9⟩ := hf _ (List.getElem_mem h8)
    have h10 : ds[(first + n - k).toNat]? = some (.function f') := by rw [List.getElem?_eq_getElem h8, h9]
    refine ⟨f', List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? h10, rfl⟩, ?_⟩
    rw [(listed_item hl h10).1, h5]; congr 1; omega
  · rintro ⟨f', h2, rfl⟩
    obtain ⟨q, q0, q1, q2⟩ := at_ h2
    have hq := ho.toOnce.range (show first ≤ q by omega) (show q < last by omega)
    rw [p2, q2]
    exact ⟨rfl, ⟨ho.few q (by omega) (by omega), ho.few p (by omega) (by omega)⟩, he.bound, hq.1, hq.2, (h1 q q0 q1).trans (h1 p p0 p1).symm⟩

/-! ## A group -/
section
variable {V : Type} (I : Sem (List Int) V) (D : desk.Desk)

/-- What Lean knows once it has read these definitions. -/
def Holds (c : Bool) (ds : List Decl) : Prop :=
  if c then DefinesGroup I (letters D.t) (leanOf D c ds) else ∀ t ∈ leanOf D c ds, Defines I (letters D.t) t

/-- What the checker has shown of these functions. Those that call each other: their measures fall, and no other
declaration has the module and the name of one of them. -/
structure Checked (c : Bool) (ds : List Decl) : Prop where
  body : ∀ f ∈ functions ds, CheckedB (letters D.t) f.body
  alone : c = true → ∀ f ∈ functions ds, ∀ g, full (letters D.t) D g = full (letters D.t) D f.item → g = f.item
  falls : c = true → ∀ f ∈ functions ds, ∀ vs, Runs.function I (letters D.t) D f vs ≠ none → Falls I (letters D.t) D (functions ds) f vs

/-- Each function computes in Lean what it computes in the program; each constant is what it is there. -/
def Computes (ds : List Decl) : Prop :=
  (∀ f ∈ functions ds, ∀ vs r, Runs.function I (letters D.t) D f vs = some r → I.call (full (letters D.t) D f.item) vs = r) ∧
    ∀ i t e, Decl.constant i t e ∈ ds → I.const (full (letters D.t) D i) = expr I (letters D.t) D (fun _ => I.unit) e
end

variable {V : Type} {I : Sem (List Int) V} {D : desk.Desk}

theorem constant_same {i : Item} {t : Ty} {e : Expr} (h : Defines I (letters D.t) (Lower.constant D i t e)) :
    I.const (full (letters D.t) D i) = expr I (letters D.t) D (fun _ => I.unit) e := by
  have h1 : I.const (full (letters D.t) D i) = val I (letters D.t) (outer I) (fun _ => I.unit) (Lower.value D { item := i, circle := false, fails := false } e) := h
  rw [h1]
  exact (value_same (fun _ => rfl) (fun f => by
    have : Lower.isMember D { item := i, circle := false, fails := false } f = false := decide_eq_false fun h => nomatch h.1
    unfold called; rw [this]; rfl) e).val

theorem written_same {file first last k m : Int} {c : Bool} {ds : List Decl} (hs : Spelt D.t) (ho : Ordered D first last)
    (he : InFile D file first last) (h0 : first ≤ k) (hk : k < m) (hm : m ≤ last) (hg : m = parse.together D k last)
    (hc : Cut D first last k) (hci : Circle c ds) (hl : Listed D k ds) (hn : (ds.length : Int) = m - k) (hw : Checked I D c ds)
    (h : Holds I D c ds) : Computes I D ds := by
  have ht := same_letters hs
  have hfit : ∀ f ∈ functions ds, FitsF (letters D.t) f := fun f hf => by
    obtain ⟨n, h1⟩ := functions_at hf
    exact function_fits ht (listed_item hl h1).2
  cases c with
  | false =>
    have h : ∀ t ∈ ds.map (Lower.declaration D), Defines I (letters D.t) t := h
    refine ⟨fun f hf vs r hr => ?_, fun i t e hd => constant_same (h _ (List.mem_map_of_mem hd))⟩
    obtain ⟨n, h1⟩ := functions_at hf
    exact defined_same ht f (hfit f hf) (hw.body f hf) (h _ (List.mem_map_of_mem (List.mem_of_getElem? h1))) vs hr
  | true =>
    obtain ⟨hf, hme⟩ := hci.1 rfl
    refine ⟨?_, fun i t e hd => by obtain ⟨f, hf⟩ := hf _ hd; cases hf⟩
    have h : DefinesGroup I (letters D.t) (Lower.group D (functions ds)) := h
    have hmem := fun {f} (hx : f ∈ functions ds) g => member_iff ho he h0 hk hm hg hc hl hn hf hx g
    have hall := functions_all hf
    have hnod : ((functions ds).map fun f => letters D.t D.t.item[f.item]!).Nodup := by
      refine List.pairwise_iff_getElem.mpr fun i j hi hj hij e => ?_
      rw [List.length_map] at hi hj
      rw [List.getElem_map, List.getElem_map] at e
      have at_ : ∀ n (hn' : n < (functions ds).length), (functions ds)[n].item = D.order[k + n]! ∧ k + n < m := fun n hn' => by
        have h2 : ds[n]? = some (.function (functions ds)[n]) := by
          conv => lhs; rw [hall]
          rw [List.getElem?_map, List.getElem?_eq_getElem hn']; rfl
        have h3 := (List.getElem?_eq_some_iff.mp h2).1
        exact ⟨(listed_item hl h2).1, by omega⟩
      obtain ⟨a1, a2⟩ := at_ i (by omega)
      obtain ⟨b1, b2⟩ := at_ j hj
      have ri := ho.toOnce.range (show first ≤ k + i by omega) (show k + i < last by omega)
      have rj := ho.toOnce.range (show first ≤ k + j by omega) (show k + j < last by omega)
      have h4 := hw.alone rfl _ (List.getElem_mem hj) (functions ds)[i].item (by
        unfold full
        rw [show D.t.file_of[(functions ds)[i].item]! = file by rw [a1]; exact he.of _ ri.1 ri.2,
          show D.t.file_of[(functions ds)[j].item]! = file by rw [b1]; exact he.of _ rj.1 rj.2]
        exact congrArg _ e)
      rw [a1, b1] at h4
      have := ho.toOnce.apart (by omega) (by omega) (by omega) (by omega) h4
      omega
    cases hfs : functions ds with
    | nil => intro f hx; exact nomatch hx
    | cons f0 fs =>
      rw [hfs] at h
      rw [← hfs]
      refine group_same ht f0.item (functions ds) hfit hw.body hme hnod (fun f hx g => ?_) (by rw [hfs]; exact h) (hw.falls rfl)
      rw [hmem hx g]
      exact ⟨fun ⟨f', h1, h2⟩ => ⟨f', h1, by rw [h2]⟩, fun ⟨f', h1, h2⟩ => ⟨f', h1, (hw.alone rfl f' h1 g h2.symm).symm⟩⟩

end Same
