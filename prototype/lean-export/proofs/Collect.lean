import Frame
import File
/-!
# The declarations are collected

The texts and the tokens stay what they are, and every declaration begins at a token.
-/
open Gab' Spec Source Grammar

abbrev Tables := Prog.desk.Tables

/-- What the desk holds of the texts and their tokens. -/
def Prog.desk.Tables.texts (d : Tables) := (d.bytes, d.bytes_used, d.title, d.text, d.close, d.files, d.kind, d.start, d.stop, d.line,
  d.tokens, d.module)

structure Kept (D d : Tables) : Prop where
  texts : d.texts = D.texts
  begins : ∀ c : Int, 0 ≤ d.begins[c]!
  first : ∀ c : Int, 0 ≤ d.first[c]!
  items : 0 ≤ d.items

theorem wp_of {α σ ρ : Type} {x : Flow α σ ρ} {G : α → Prop} {S A : σ → Prop} {R : ρ → Prop} (I : α → Prop) (h : x.wp I S A R)
    (k : ∀ b, I b → G b) : x.wp G S A R := by
  cases x with
  | go b => exact k b h
  | _ => exact h

theorem get_set_from0 {xs : List Int} (h : ∀ c : Int, 0 ≤ xs[c]!) {v : Int} (hv : 0 ≤ v) (i c : Int) : 0 ≤ (Gab'.set xs i v)[c]! := by
  by_cases hc : 0 ≤ c
  · have h1 := h c
    rw [get_eq _ hc, List.getD_eq_getElem?_getD] at *
    unfold Gab'.set
    rw [List.getElem?_set]
    split
    · split
      · exact hv
      · exact Int.le_refl _
    · exact h1
  · show 0 ≤ (if 0 ≤ c then _ else none).getD default
    rw [ite_eq_right hc]; exact Int.le_refl _

theorem Kept.begin {D d : Tables} (h : Kept D d) {v : Int} (hv : 0 ≤ v) (i : Int) : Kept D (d.set'begins (Gab'.set d.begins i v)) :=
  ⟨h.texts, get_set_from0 h.begins hv i, h.first, h.items⟩

theorem next_input_from0 (D : Tables) {k : Int} (hk : 0 ≤ k) : 0 ≤ Prog.«parse.read».next_input D k := by
  unfold Prog.«parse.read».next_input
  have h0 : 0 ≤ Prog.desk.TOKENS := by decide
  revert h0; generalize Prog.desk.TOKENS = T; intro h0
  refine body_of (Q := fun k : Int => 0 ≤ k) ?_
  dsimp only
  refine next_of (fun _ => True) (loop_wp (fun y => 0 ≤ y.2) hk ?_ fun _ _ _ => trivial) fun _ _ => h0
  intro ⟨n, i⟩ h1 h2
  have h2 : i < T := of_decide_eq_true h2
  have h1 : 0 ≤ i := h1
  dsimp only
  rw [wp_ite]; refine ⟨fun _ => h1, fun _ => ?_⟩
  rw [wp_ite]; refine ⟨fun _ => h1, fun _ => ?_⟩
  rw [wp_ite]; refine ⟨fun _ => (by omega : 0 ≤ i + 1), fun _ => ?_⟩
  refine next_of (fun _ => True) ?_ fun _ _ => next_of (fun _ => True) ?_ fun _ _ => ⟨(by omega : 0 ≤ i + 1), by dsimp only; omega⟩
  · rw [wp_ite]; refine ⟨fun _ => ?_, fun _ => trivial⟩
    rw [wp_ite]; exact ⟨fun _ => h1, fun _ => trivial⟩
  · rw [wp_ite]; refine ⟨fun _ => ?_, fun _ => trivial⟩
    rw [wp_ite]; exact ⟨fun _ => h1, fun _ => trivial⟩

/-- A desk on which these tables lie: what is said of a desk is said of its tables. -/
def over (T : Tables) : Desk := ⟨T, [], 0, [], [], [], 0, [], [], [], [], [], [], [], []⟩

theorem step_all {L : Env} {i : Int} {r : Reading} (h : Stand L i r) (T : Tables) :
    Owes (Prog.«parse.read».step T r) fun v r' => v = i ∧ Stand L (i + 1) r' := step_owes h (over T)

theorem pass_all {L : Env} {i : Int} {r : Reading} (h : Stand L i r) {T : Tables} :
    Owes (Prog.«parse.collect».pass_item T r) fun (_ : Unit) r' => ∃ j, PassAt (over T) 0 i j ∧ Stand L j r' :=
  pass_owes (D := over T) h

/-- The reading stands at some token and knows no variables. -/
def Bare (r : Reading) : Prop := ∃ i, Stand [] i r

/-- The reading knows no variables, wherever it stands. -/
def Blank (r : Reading) : Prop := ∀ j, 0 ≤ j → Stand [] j { r with «at» := j }

theorem Stand.blank {i : Int} {r : Reading} (h : Stand [] i r) : Blank r := fun j hj => h.move j hj

theorem step_blank {D : Tables} {r : Reading} (h : Blank r) : Blank (Prog.«parse.read».step D r).2 := by
  unfold Prog.«parse.read».step
  refine body_of (Q := fun y : Except Failure Int × Reading => Blank y.2) ?_
  dsimp only
  rw [wp_ite]; exact ⟨fun _ => h, fun _ => h⟩

theorem attribute_bare {D : Tables} {r : Reading} (h : Bare r) : Owes (Prog.«parse.collect».attribute D r) fun (_ : Unit) r' => Bare r' := by
  obtain ⟨i, h⟩ := h
  unfold Prog.«parse.collect».attribute
  refine owes_body ?_
  read step_all h D with u r1 ⟨-, h1⟩
  read step_all h1 D with u r2 ⟨-, h2⟩
  rw [wp_ite]; refine ⟨fun _ => ?_, fun _ => by done; exact ⟨_, h2⟩⟩
  have h0 := next_input_from0 D (show 0 ≤ i + 1 + 1 + 1 by have := h2.from0; omega)
  rw [h2.place, wp_next]
  refine loop_wp (fun y : Int × Int => 0 ≤ y.2) ?_ ?_ ?_
  · exact h0
  · intro ⟨n, k⟩ h3 _
    have h3 : 0 ≤ k := h3
    dsimp only
    room
    exact ⟨next_input_from0 D h3, by dsimp only; omega⟩
  · intro ⟨n, k⟩ h3 _
    have h3 : 0 ≤ k := h3
    dsimp only
    room
    done; exact ⟨_, h2.move (k + 1) (by omega)⟩

theorem head_kept {D d : Tables} (h : Kept D d) {r : Reading} (hr : Blank r) (k : Int) :
    Kept D (Prog.«parse.collect».head d r k).2.1 ∧ Blank (Prog.«parse.collect».head d r k).2.2 := by
  have h1 : ∀ a, Kept D (d.set'inputs a) := fun _ => ⟨h.texts, h.begins, h.first, h.items⟩
  have h2 : ∀ a b, Kept D ((d.set'inputs a).set'back b) := fun _ _ => ⟨h.texts, h.begins, h.first, h.items⟩
  have h3 : ∀ a b c, Kept D (((d.set'inputs a).set'back b).set'fails c) := fun _ _ _ => ⟨h.texts, h.begins, h.first, h.items⟩
  unfold Prog.«parse.collect».head
  refine body_of (Q := fun y : Except Failure Unit × Tables × Reading => Kept D y.2.1 ∧ Blank y.2.2) ?_
  dsimp only
  refine next_of (fun y : Int × Int × Int × Reading => Blank y.2.2.2) (loop_wp (fun y => Blank y.2.2.2) hr ?_ fun _ h _ => h) ?_
  · intro ⟨n, b, x, r⟩ hr _
    dsimp only at hr ⊢
    rw [wp_ite]; refine ⟨fun _ => ⟨h1 _, hr⟩, fun _ => ?_⟩
    rw [wp_ite]; refine ⟨fun _ => ⟨h1 _, hr⟩, fun _ => ⟨hr, by dsimp only; omega⟩⟩
  intro ⟨n, b, x, r⟩ hr
  dsimp only at hr ⊢
  refine next_of (fun y : Int × Reading => Blank y.2) (loop_wp (fun y => Blank y.2) hr ?_ fun _ h _ => h) fun _ hr => ⟨h3 _ _ _, hr⟩
  intro ⟨n, r⟩ hr _
  dsimp only at hr ⊢
  rw [wp_ite]; refine ⟨fun _ => ⟨h2 _ _, hr⟩, fun _ => ?_⟩
  rw [wp_must]; exact ⟨fun _ _ => ⟨h2 _ _, step_blank hr⟩, fun _ _ => ⟨step_blank hr, by dsimp only; omega⟩⟩

theorem is_plain_kept {D d : Tables} (h : Kept D d) {r : Reading} (hr : Blank r) (k : Int) :
    Kept D (Prog.«parse.collect».is_plain d r k).2.1 ∧ Blank (Prog.«parse.collect».is_plain d r k).2.2 := by
  have h1 := head_kept h hr k
  unfold Prog.«parse.collect».is_plain
  refine body_of (Q := fun y : Bool × Tables × Reading => Kept D y.2.1 ∧ Blank y.2.2) ?_
  dsimp only
  rw [wp_must]; exact ⟨fun _ _ => h1, fun _ _ => h1⟩

theorem enter_kept {D d : Tables} (h : Kept D d) (k : Int) : Kept D (Prog.«parse.names».enter d k).2 := by
  unfold Prog.«parse.names».enter
  refine body_of (Q := fun y : Except Failure Unit × Tables => Kept D y.2) ?_
  dsimp only
  rw [wp_ite]; refine ⟨fun _ => h, fun _ => ?_⟩
  refine next_of (fun y => Kept D y.1) (eachFlow_wp (fun _ y => Kept D y.1) h ?_ fun _ h => h) fun _ h => h
  intro i ⟨d, a⟩ _ _ h
  dsimp only at h ⊢
  rw [wp_ite]; exact ⟨fun _ => ⟨h.texts, h.begins, h.first, h.items⟩, fun _ => h⟩

theorem declaration_kept {D d : Tables} (h : Kept D d) {r : Reading} (hr : Bare r) (file : Int) :
    Owes (Prog.«parse.collect».declaration d r file) fun (_ : Unit) y => Kept D y.1 ∧ Bare y.2 := by
  have hp := fun (d : Tables) r k (h : Kept D d) (hr : Blank r) => is_plain_kept h hr k
  have he := fun (d : Tables) k (h : Kept D d) => enter_kept h k
  unfold Prog.«parse.collect».declaration
  cover plain := Prog.«parse.collect».is_plain at hp
  cover enter := Prog.«parse.names».enter at he
  refine owes_body ?_
  rw [wp_ite]; refine ⟨fun _ => ?_, fun _ => ?_⟩
  · read attribute_bare hr with u r1 h1
    done; exact ⟨h, h1⟩
  refine next_of Bare ?_ fun r hr => ?_
  · rw [wp_ite]; refine ⟨fun _ => ?_, fun _ => hr⟩
    obtain ⟨i, hr⟩ := hr
    read step_all hr d with u r1 ⟨-, h1⟩
    exact ⟨_, h1⟩
  obtain ⟨i, hr⟩ := hr
  dsimp only
  rw [wp_ite]; refine ⟨fun _ => ?_, fun _ => ?_⟩
  · read pass_all hr with u r1 ⟨j, -, h1⟩
    done; exact ⟨h, _, h1⟩
  room
  read step_all hr d with u r1 ⟨-, h1⟩
  rw [hr.place]
  have h2 : ∀ (a b : List Int) (e : List Bool) (f g : List Int), Kept D ((((((d.set'begins (Gab'.set d.begins d.items i)).set'item
    a).set'file_of b).set'fails e).set'back f).set'inputs g) :=
    fun _ _ _ _ _ => ⟨h.texts, (h.begin hr.from0 d.items).begins, h.first, h.items⟩
  have h2 := h2 (Gab'.set d.item d.items r1.at) (Gab'.set d.file_of d.items file)
    (Gab'.set d.fails d.items false) (Gab'.set d.back d.items 0) (Gab'.set d.inputs d.items 0)
  read step_all h1 _ with u r2 ⟨-, h3⟩
  refine wp_of (fun y : Reading × Tables × Int => Blank y.1 ∧ Kept D y.2.1) ?_ fun y hy => ?_
  · rw [wp_ite]; refine ⟨fun _ => ?_, fun _ => ⟨h3.blank, h2⟩⟩
    refine next_of (fun y : Reading × Bool × Tables => Blank y.1 ∧ Kept D y.2.2) ?_ fun _ h => h
    rw [wp_ite]; refine ⟨fun _ => ?_, fun _ => ⟨h3.blank, h2⟩⟩
    read step_all h3 _ with u r3 ⟨-, h4⟩
    exact ⟨(hp _ _ _ h2 h4.blank).2, (hp _ _ _ h2 h4.blank).1⟩
  obtain ⟨r3, d3, sort⟩ := y
  obtain ⟨h4, h5⟩ := hy
  dsimp only at h4 h5 ⊢
  read pass_all (h4 i hr.from0) with u r4 ⟨j, -, h6⟩
  rw [wp_must]; refine ⟨fun _ _ => (by done), fun _ _ => ?_⟩
  done; exact ⟨he _ _ ⟨h5.texts, h5.begins, h5.first, Int.le_trans h.items (Int.le_of_lt (Int.lt_succ _))⟩, _, h6⟩

theorem modules_kept {D d : Tables} (h : Kept D d) : Kept D (Prog.«parse.collect».modules d).2 := by
  have he := fun (d : Tables) k (h : Kept D d) => enter_kept h k
  unfold Prog.«parse.collect».modules
  cover enter := Prog.«parse.names».enter at he
  refine body_of (Q := fun y : Except Failure Unit × Tables => Kept D y.2) ?_
  refine next_of (fun d => Kept D d) (eachFlow_wp (fun _ d => Kept D d) h ?_ fun _ h => h) fun _ h => h
  intro i d _ _ h
  dsimp only
  rw [wp_ite]; refine ⟨fun _ => h, fun _ => ?_⟩
  rw [wp_must]; exact ⟨fun _ _ => he _ _ ⟨h.texts, h.begins, h.first, Int.le_trans h.items (Int.le_of_lt (Int.lt_succ _))⟩, fun _ _ => he _ _ ⟨h.texts, h.begins, h.first, Int.le_trans h.items (Int.le_of_lt (Int.lt_succ _))⟩⟩

theorem collect_kept {D d : Tables} (h : Kept D d) {r : Reading} (hr : Bare r) :
    Owes (Prog.«parse.collect».all d r) fun (_ : Unit) y => Kept D y.1 := by
  have hd := fun (d : Tables) r (h : Kept D d) (f : Int) (hr : Bare r) => declaration_kept h hr f
  have hm := fun (d : Tables) (h : Kept D d) => modules_kept h
  unfold Prog.«parse.collect».all
  cover one := Prog.«parse.collect».declaration at hd
  cover modules := Prog.«parse.collect».modules at hm
  refine owes_body ?_
  rw [wp_ite]; refine ⟨fun _ => by done, fun _ => ?_⟩
  dsimp only
  generalize hh : Gab'.each _ _ _ _ = e
  have h1 : Kept D e := by
    rw [← hh]
    exact each_wp (fun _ e => Kept D e) ⟨h.texts, h.begins, h.first, Int.le_refl 0⟩ (fun _ _ _ _ h => ⟨h.texts, h.begins, h.first, h.items⟩) fun _ h => h
  clear hh
  rw [wp_must]; refine ⟨fun _ _ => (by done), fun _ _ => ?_⟩
  obtain ⟨i, hr⟩ := hr
  let I := fun y : Tables × Reading × Int × Int => Kept D y.1 ∧ Bare y.2.1
  have h2 : Bare (r.set'at 0) := ⟨0, hr.move 0 (Int.le_refl _)⟩
  have h3 := hm e h1
  refine next_of I (loop_wp I ⟨h3, h2⟩ ?_ fun _ h _ => h) ?_
  · intro ⟨d, r, f, n⟩ ⟨k1, i, k2⟩ _
    dsimp only at k1 k2 ⊢
    room
    read step_all k2 _ with u r1 ⟨-, k3⟩
    let J := fun y : Int × Tables × Reading => Kept D y.2.1 ∧ Bare y.2.2
    refine loop_wp J ⟨⟨k1.texts, k1.begins, get_set_from0 k1.first k1.items _, k1.items⟩, _, k3⟩ ?_ fun _ h _ => ⟨h, by omega⟩
    intro ⟨n, d, r⟩ ⟨k4, k5⟩ _
    dsimp only at k4 k5 ⊢
    room
    read hd _ _ k4 _ k5 with u ⟨d1, r2⟩ h6
    exact ⟨h6, by omega⟩
  · intro ⟨d, r, f, n⟩ ⟨k1, _⟩
    dsimp only at k1 ⊢
    room
    done; exact k1

/-- Once the program has begun, every file can have its turn: the texts and tokens are what they were. -/
theorem begin_kept {D : Tables} (h : ∀ c : Int, 0 ≤ D.begins[c]!)
    (hf : ∀ c : Int, 0 ≤ D.first[c]!) (hi : 0 ≤ D.items) {r : Reading} (hr : Bare r) :
    Owes (Prog.parse.begin D r) fun (_ : Unit) y => Kept D y.1 := by
  have h1 := collect_kept (D := D) ⟨rfl, h, hf, hi⟩ hr
  unfold Prog.parse.begin
  cover all := Prog.«parse.collect».all at h1
  refine owes_body ?_
  read h1 with u ⟨d, r1⟩ h3
  done; exact h3

theorem Kept.file {D : Tables} {d : Desk} (h : Kept D d.t) (hD : ∀ k : Int, 0 ≤ D.start[k]!) (r : Reading) (k : Int) :
    Begun (Prog.parse.file d r k).2.1 := by
  have h1 : (Prog.parse.file d r k).2.1.t = d.t := by
    have g : (Prog.parse.file d r k).2.1.fixed = d.fixed := file_fixed d r k
    have g2 : (Prog.parse.file d r k).2.1.fixed.t = d.fixed.t := by rw [g]
    exact g2
  refine ⟨fun j => ?_, fun j => ?_⟩
  · rw [h1, show d.t.start = D.start from congrArg (fun t => t.2.2.2.2.2.2.2.1) h.texts]; exact hD j
  · rw [h1]; exact h.begins j

#print axioms begin_kept
#print axioms Kept.file
