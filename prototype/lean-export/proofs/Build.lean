import Words
import Prog.desk
/-! # Trees that are written behind others, and trees that are read -/
open Gab' Spec

abbrev Desk := Prog.desk.Desk
abbrev Wds := Prog.tree.Words
abbrev Trouble := Prog.tree.Trouble

/-- What stands in the words. -/
def Prog.tree.Words.all (o : Wds) : List Int := upto o.word o.used

/-- The words have their length, and no more are used than there are. -/
def Good (o : Wds) : Prop := o.word.len = Prog.tree.WORDS ∧ 0 ≤ o.used ∧ o.used ≤ Prog.tree.WORDS

theorem Good.len {o : Wds} (h : Good o) : o.all.len = o.used := by
  obtain ⟨a, b, c⟩ := h
  simp only [Prog.tree.Words.all, List.len, List.length_take] at *; omega

/-- Since `o` the words `ws` came, and `q` has them. -/
def Since (o : Wds) (ws : List Int) (q : Wds) : Prop := Good q ∧ q.all = o.all ++ ws

theorem Since.start {o : Wds} (h : Good o) : Since o [] o := ⟨h, (List.append_nil _).symm⟩

theorem Since.trans {o q r : Wds} {a b : List Int} (h : Since o a q) (g : Since q b r) : Since o (a ++ b) r :=
  ⟨g.1, by rw [g.2, h.2, List.append_assoc]⟩

/-- What a call owes that writes the words `ws` behind the others. -/
def Adds {τ : Type} (o : Wds) (ws : List Int) (r : Except Trouble τ × Wds) : Prop := ∀ v, r.1 = .ok v → Since o ws r.2

@[elab_as_elim]
theorem Adds.next {τ : Type} {o o0 : Wds} {s ws : List Int} {x : Except Trouble τ × Wds}
    {Q : Except Trouble τ × Wds → Prop} (h : Good o → Adds o ws x) (h0 : Since o0 s o)
    (he : ∀ e q, Q (.error e, q)) (hk : ∀ v q, Since o0 (s ++ ws) q → Q (.ok v, q)) : Q x := by
  obtain ⟨r, q⟩ := x
  rcases r with e | v
  · exact he e q
  · exact hk v q (h0.trans (h h0.1 v rfl))

/-- Past a call that adds words: `build spec on state with value words state`. -/
macro "build " t:term " on " h:term " with " v:ident q:ident h':ident : tactic => `(tactic|
  (tidy
   first
   | refine Adds.next $t $h (fun e' q' => ?_) (fun $v:ident $q:ident $h':ident => ?_)
   | refine Adds.next (fun _ => $t) $h (fun e' q' => ?_) (fun $v:ident $q:ident $h':ident => ?_)
   · intro _ h'; cases h'
   tidy))

theorem push_adds (o : Wds) (x : Int) (h : Good o) : Adds o [x] (Prog.tree.push o x) := by
  obtain ⟨a, b, c⟩ := h
  unfold Prog.tree.push
  refine body_of ?_
  rw [wp_ite]
  refine ⟨fun _ => ?_, fun h1 => ?_⟩
  · intro _ h; cases h
  · intro _ h; cases h
    refine ⟨⟨(set_len ..).trans a, ?_, ?_⟩, upto_set (u := o.used) _ _ b (by omega)⟩
    · show 0 ≤ o.used + 1; omega
    · show o.used + 1 ≤ _; omega

theorem leaf_adds (o : Wds) (r v : Int) (h : Good o) : Adds o (Tree.node r v []).words (Prog.tree.leaf o r v) := by
  unfold Prog.tree.leaf
  refine body_of ?_
  build push_adds o r on Since.start h with x q1 s1
  build push_adds q1 v on s1 with x q2 s2
  build push_adds q2 0 on s2 with x q3 s3
  intro _ h; cases h; exact s3

/-- `q` is `o` where a node was opened, which starts at `n`. -/
def Opened (o : Wds) (n : Int) (q : Wds) : Prop := n = o.used ∧ Since o [0, 0, 0] q

theorem open_opens (o : Wds) (h : Good o) : ∀ v, (Prog.tree.open o).1 = .ok v → Opened o v (Prog.tree.open o).2 := by
  unfold Prog.tree.open
  refine body_of (Q := fun (r : Except Trouble Int × Wds) => ∀ v, r.1 = .ok v → Opened o v r.2) ?_
  build push_adds o 0 on Since.start h with x q1 s1
  build push_adds q1 0 on s1 with x q2 s2
  build push_adds q2 0 on s2 with x q3 s3
  intro _ h; cases h; exact ⟨rfl, s3⟩

@[elab_as_elim]
theorem Opened.next {o : Wds} {Q : Except Trouble Int × Wds → Prop} (h : Good o) (he : ∀ e q, Q (.error e, q))
    (hk : ∀ v q, Opened o v q → Since q [] q → Q (.ok v, q)) : Q (Prog.tree.open o) := by
  have h1 := open_opens o h
  generalize Prog.tree.open o = x at *
  obtain ⟨r, q⟩ := x
  rcases r with e | v
  · exact he e q
  · exact hk v q (h1 v rfl) (Since.start (h1 v rfl).2.1)

/-- Past the questions that this row answers with no, and into the one that it answers with yes. -/
macro "other" : tactic => `(tactic| repeat rw [ite_eq_right (of_decide_eq_true rfl)])
macro "this" : tactic => `(tactic| (other; rw [ite_eq_left (of_decide_eq_true rfl)]))

/-- A node is opened in the state of `h`: `node on h with start words opened state`. -/
macro "node " "on " h:term " with " v:ident q:ident ho:ident h':ident : tactic => `(tactic|
  (tidy; refine Opened.next ($h).1 (fun e' q' => ?_) (fun $v:ident $q:ident $ho:ident $h':ident => ?_)
   · intro _ h'; cases h'
   tidy))

theorem set_at (a b : List Int) (x y : Int) (i : Int) (h : i = a.len) :
    Gab'.set (a ++ x :: b) i y = a ++ y :: b := by
  subst h; unfold Gab'.set
  rw [show a.len.toNat = a.length by simp only [List.len, Int.toNat_natCast]]
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]; rfl

theorem upto_set_low (xs : List Int) {i u : Int} (v : Int) (h0 : 0 ≤ i) :
    upto (Gab'.set xs i v) u = Gab'.set (upto xs u) i v := by
  unfold upto Gab'.set; exact List.take_set

theorem close_adds {o q p : Wds} {n : Int} {ws : List Int} (r v : Int) (ho : Opened o n q) (hq : Since q ws p) (h : Good o) :
    Adds o (r :: v :: ws.len :: ws) (Prog.tree.close p n r v) := by
  obtain ⟨rfl, h1⟩ := ho
  have h2 := h1.trans hq
  have h3 := h2.1.len
  have h4 := h.len
  have h5 := len_nonneg ws
  rw [h2.2, len_append, h4] at h3
  simp only [List.cons_append, List.nil_append, len_cons] at h3
  obtain ⟨⟨a, b, c⟩, h6⟩ := h2
  unfold Prog.tree.close
  refine body_of ?_
  rw [wp_ite]
  refine ⟨fun _ => ?_, fun h1 => ?_⟩
  · intro _ h; cases h
  tidy
  intro _ h; cases h
  have h7 := h.2.1
  refine ⟨⟨by simp only [set_len]; exact a, b, c⟩, ?_⟩
  unfold Prog.tree.Words.all at h6 h4 ⊢
  dsimp only
  rw [upto_set_low _ _ (by omega), upto_set_low _ _ (by omega), upto_set_low _ _ h7, h6]
  simp only [List.cons_append, List.nil_append]
  rw [set_at _ _ _ _ _ h4.symm, List.append_cons, set_at _ _ _ _ _ (by rw [len_append, h4]; rfl), List.append_cons,
    set_at _ _ _ _ _ (by rw [len_append, len_append, h4]; simp only [len_cons, len_nil]; omega)]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  congr 4; omega
