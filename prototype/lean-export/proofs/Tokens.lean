import Build
import Prog.parse.build
/-!
# Tokens and the variables that are there

`Stand L i r`: the reading `r` stands at token `i` and knows the variables `L`, each with whether the caller gets it back.
-/
open Gab' Spec

abbrev Reading := Prog.desk.Reading
abbrev Failure := Prog.«parse.read».Trouble
abbrev kind := Prog.«parse.read».kind
abbrev Env := List (Int × Bool)

namespace Grammar

/-- Whether token `k` names one of the variables `L`. -/
def known (D : Prog.desk.Desk) (L : Env) (k : Int) : Bool := L.any fun x => Prog.desk.same D.t x.1 k

/-- Whether token `k` names a parameter that the caller gets back: the first variable of the name decides. -/
def lent (D : Prog.desk.Desk) (L : Env) (k : Int) : Bool :=
  match L.find? fun x => Prog.desk.same D.t x.1 k with
  | some x => x.2
  | none => false

end Grammar

def Prog.desk.Reading.env (r : Reading) : Env := (upto r.local r.locals).zip (upto r.lent r.locals)

structure Stand (L : Env) (i : Int) (r : Reading) : Prop where
  place : r.at = i
  from0 : 0 ≤ i
  some : 0 ≤ r.locals
  few : r.locals ≤ Prog.desk.LOCALS
  room : r.local.len = Prog.desk.LOCALS
  room' : r.lent.len = Prog.desk.LOCALS
  env : r.env = L

/-- What a call owes that gives a value and a state. -/
def Owes {ε τ σ : Type} (x : Except ε τ × σ) (P : τ → σ → Prop) : Prop := ∀ v, x.1 = .ok v → P v x.2

@[elab_as_elim]
theorem Owes.past {ε τ σ : Type} {x : Except ε τ × σ} {P : τ → σ → Prop} {Q : Except ε τ × σ → Prop} (h : Owes x P)
    (he : ∀ e q, Q (.error e, q)) (hk : ∀ v q, P v q → Q (.ok v, q)) : Q x := by
  obtain ⟨r, q⟩ := x
  rcases r with e | v
  · exact he e q
  · exact hk v q (h v rfl)

theorem owes_body {ε τ σ : Type} {x : Flow Empty Empty (Except ε τ × σ)} {P : τ → σ → Prop}
    (h : x.wp Empty.elim Empty.elim Empty.elim fun r => Owes r P) : Owes (body x) P := body_of (Q := fun r => Owes r P) h

/-- Past a call: its value, the state, and what it owes. -/
macro "read " h:term " with " v:rcasesPat q:rcasesPat p:rcasesPat : tactic => `(tactic|
  (tidy; refine Owes.past $h (fun e' q' => ?_) ?_
   · intro _ h'; cases h'
   rintro $v:rcasesPat $q:rcasesPat $p:rcasesPat; tidy))

macro "done" : tactic => `(tactic| (intro _ h'; cases h'))

theorem Stand.peek {L : Env} {i : Int} {r : Reading} (h : Stand L i r) (D : Desk) :
    Prog.«parse.read».peek D.t r 0 = kind D.t i := by
  unfold Prog.«parse.read».peek
  rw [ite_eq_right (of_decide_eq_true rfl), h.place, Int.add_zero]; rfl

theorem Stand.peek1 {L : Env} {i : Int} {r : Reading} (h : Stand L i r) (D : Desk) :
    Prog.«parse.read».peek D.t r 1 = kind D.t (i + 1) := by
  unfold Prog.«parse.read».peek
  rw [ite_eq_right (of_decide_eq_true rfl), h.place]; rfl

theorem Stand.move {L : Env} {i : Int} {r : Reading} (h : Stand L i r) (j : Int) (hj : 0 ≤ j) :
    Stand L j { r with «at» := j } := ⟨rfl, hj, h.some, h.few, h.room, h.room', h.env⟩

section
variable {L : Env} {i : Int} {r : Reading} (h : Stand L i r) (D : Desk)
include h

theorem step_owes : Owes (Prog.«parse.read».step D.t r) fun v r' => v = i ∧ Stand L (i + 1) r' := by
  unfold Prog.«parse.read».step
  refine owes_body ?_
  rw [wp_ite]; refine ⟨fun _ => by done, fun _ => ?_⟩
  done; have h0 := h.from0
  refine ⟨h.place, ?_⟩; rw [h.place]; exact h.move _ (by omega)

theorem take_owes (t : Int) :
    Owes (Prog.«parse.read».take D.t r t) fun v r' => v = i ∧ kind D.t i = t ∧ Stand L (i + 1) r' := by
  unfold Prog.«parse.read».take
  refine owes_body ?_
  rw [h.peek D, wp_ite]; refine ⟨fun _ => by done, fun h1 => ?_⟩
  read step_owes h D with v r1 ⟨h2, h3⟩
  done; exact ⟨h2, Decidable.not_not.1 h1, h3⟩

theorem may_owes (t : Int) : Owes (Prog.«parse.read».may D.t r t) fun b r' =>
    (b = true ∧ kind D.t i = t ∧ Stand L (i + 1) r') ∨ (b = false ∧ kind D.t i ≠ t ∧ Stand L i r') := by
  unfold Prog.«parse.read».may
  refine owes_body ?_
  rw [h.peek D, wp_ite]; refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · done; exact .inr ⟨rfl, h1, h⟩
  read step_owes h D with v r1 ⟨h2, h3⟩
  done; exact .inl ⟨rfl, Decidable.not_not.1 h1, h3⟩

theorem env_len : (L.length : Int) = r.locals := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [← h7]; unfold Prog.desk.Reading.env
  simp only [List.length_zip, upto, List.length_take, List.len] at *; omega

/-- Variable `n` of the reading. -/
theorem env_at {n : Nat} (hn : n < L.length) : L[n] = (r.local[(n : Int)]!, r.lent[(n : Int)]!) := by
  have h0 := env_len h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  subst h7
  rw [get_eq _ (Int.natCast_nonneg _), get_eq _ (Int.natCast_nonneg _)]
  simp only [Prog.desk.Reading.env, List.getElem_zip, upto, List.getElem_take, List.len, Int.toNat_natCast, List.length_zip, List.length_take] at h5 h6 ⊢
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]; rfl

end

theorem env_back {L M : Env} {i : Int} {r : Reading} (h : Stand (L ++ M) i r) {n : Int} (hn : (L.length : Int) = n) :
    Stand L i { r with locals := n } := by
  have h0 := env_len h
  rw [List.length_append] at h0
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, by show 0 ≤ n; omega, by show n ≤ _; omega, h5, h6, ?_⟩
  have h8 : (r.env).take n.toNat = L := by rw [h7, ← hn]; exact List.take_left' rfl
  rw [← h8]
  show (upto r.local n).zip (upto r.lent n) = _
  unfold Prog.desk.Reading.env
  unfold List.zip
  rw [List.take_zipWith, List.take_take, List.take_take, Nat.min_eq_left (by omega)]

theorem local_eq {L : Env} {i : Int} {r : Reading} (h : Stand L i r) (D : Desk) (k : Int) :
    Prog.«parse.read».is_local D.t r k = Grammar.known D L k := by
  have h0 := env_len h
  unfold Prog.«parse.read».is_local
  refine body_of (Q := fun x => x = _) ?_
  tidy
  refine eachFlow_wp (fun j _ => ∀ n : Nat, (n : Int) < j → ∀ hn : n < L.length, Prog.desk.same D.t L[n].1 k = false)
    (fun n h1 => by omega) (fun j _ h1 h2 h3 => ?_) (fun _ h3 => ?_)
  · rw [wp_ite]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h1
    have h4 := env_at h (n := m) (by omega)
    refine ⟨fun h5 => ?_, fun h5 => ?_⟩
    · tidy; symm; unfold Grammar.known; rw [List.any_eq_true]
      exact ⟨L[m]'(by omega), List.getElem_mem _, by rw [h4]; exact h5.2⟩
    · tidy; intro n h6 hn
      by_cases h7 : n = m
      · subst h7; rw [h4]; refine Bool.eq_false_iff.2 fun h8 => h5 ⟨?_, h8⟩
        have := h.few; omega
      · exact h3 n (by omega) hn
  · tidy; symm; unfold Grammar.known; rw [List.any_eq_false]
    intro x hx
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
    rw [h3 n (by have := h.some; omega) hn]; exact Bool.false_ne_true

theorem declare_owes {L : Env} {i : Int} {r : Reading} (h : Stand L i r) (D : Desk) (k : Int) (b : Bool) :
    Owes (Prog.«parse.read».declare_local D.t r k b) fun (_ : Unit) r' => Stand (L ++ [(k, b)]) i r' ∧ Grammar.known D L k = false := by
  have h9 := local_eq h D k
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  unfold Prog.«parse.read».declare_local
  refine owes_body ?_
  rw [wp_ite]; refine ⟨fun _ => by done, fun h8 => ?_⟩
  rw [h9, wp_ite]; refine ⟨fun _ => by done, fun h10 => ?_⟩
  done
  refine ⟨?_, Bool.eq_false_iff.2 h10⟩
  refine ⟨h1, h2, ?_, ?_, (set_len ..).trans h5, (set_len ..).trans h6, ?_⟩
  · show 0 ≤ r.locals + 1; omega
  · show r.locals + 1 ≤ _; omega
  · show (upto (Gab'.set r.local r.locals k) (r.locals + 1)).zip (upto (Gab'.set r.lent r.locals b) (r.locals + 1)) = _
    rw [upto_set _ _ h3 (by omega), upto_set _ _ h3 (by omega), List.zip_append, ← h7]; · rfl
    simp only [upto, List.length_take, List.len] at *; omega

theorem lent_eq {L : Env} {i : Int} {r : Reading} (h : Stand L i r) (D : Desk) (k : Int) :
    Prog.«parse.read».is_lent D.t r k = Grammar.lent D L k := by
  have h0 := env_len h
  unfold Prog.«parse.read».is_lent
  refine body_of (Q := fun x => x = _) ?_
  tidy
  refine eachFlow_wp (fun j _ => ∀ n : Nat, (n : Int) < j → ∀ hn : n < L.length, Prog.desk.same D.t L[n].1 k = false)
    (fun n h1 => by omega) (fun j _ h1 h2 h3 => ?_) (fun _ h3 => ?_)
  · rw [wp_ite]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h1
    have h4 := env_at h (n := m) (by omega)
    refine ⟨fun h5 => ?_, fun h5 => ?_⟩
    · tidy; symm; unfold Grammar.lent
      rw [show L.find? (fun x => Prog.desk.same D.t x.1 k) = some (L[m]'(by omega)) from ?_]
      · rw [h4]
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨by rw [h4]; exact h5.2, m, by omega, rfl, fun n h6 => ?_⟩
      rw [h3 n (by omega) (by omega)]; rfl
    · tidy; intro n h6 hn
      by_cases h7 : n = m
      · subst h7; rw [h4]; refine Bool.eq_false_iff.2 fun h8 => h5 ⟨?_, h8⟩
        have := h.few; omega
      · exact h3 n (by omega) hn
  · tidy; symm; unfold Grammar.lent
    rw [List.find?_eq_none.2]
    intro x hx
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
    rw [h3 n (by have := h.some; omega) hn]; exact Bool.false_ne_true

/-! Writing a source tree while it is read. -/

theorem leaf_owes {o0 o : Wds} {s : List Int} (h : Since o0 s o) (row v : Int) :
    Owes (Prog.«parse.build».leaf o row v) fun _ q => Since o0 (s ++ (Tree.node row v []).words) q := by
  unfold Prog.«parse.build».leaf
  refine owes_body ?_
  build leaf_adds o row v on h with x q hq
  done; exact hq

theorem open_owes {o0 o : Wds} {s : List Int} (h : Since o0 s o) :
    Owes (Prog.«parse.build».open o) fun n q => Opened o n q := by
  unfold Prog.«parse.build».open
  refine owes_body ?_
  node on h with n q hn hq
  done; exact hn


/-- Words of trees one behind the other are a forest. -/
macro "parts" : tactic => `(tactic| simp only [forest_cons, forest_nil, forest_append, List.nil_append, List.append_nil,
  List.append_assoc, List.cons_append, List.map_append, List.map_cons, List.map_nil])

theorem close_owes {o0 o q p : Wds} {s ws : List Int} {n : Int} (hs : Since o0 s o) (ho : Opened o n q) (r v : Int)
    (ks : List Tree) (hq : Since q ws p) (e : ws = forest ks := by parts) :
    Owes (Prog.«parse.build».close p n r v) fun _ q => Since o0 (s ++ (Tree.node r v ks).words) q := by
  unfold Prog.«parse.build».close
  refine owes_body ?_
  subst e
  build close_adds r v ho hq hs.1 on hs with x q hq'
  done; exact hq'
