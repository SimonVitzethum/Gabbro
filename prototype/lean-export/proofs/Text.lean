import Leaves
/-! # Letters and texts -/
open Gab' Spec Source Grammar

/-- What a call owes that reads one thing: `P a j`, where it stands at `j` afterwards, and its words behind the others. -/
def Gets {τ α : Type} (L : Env) (o0 : Wds) (s : List Int) (words : α → List Int) (P : α → Int → Prop)
    (x : Except Failure τ × Reading × Wds) : Prop :=
  Owes x fun _ s' => ∃ a j, P a j ∧ Stand L j s'.1 ∧ Since o0 (s ++ words a) s'.2

theorem escaped_is (c : Int) : Prog.«parse.values».escaped c > 255 ∨ single c = some (Prog.«parse.values».escaped c) := by
  by_cases h : c = 110 ∨ c = 116 ∨ c = 114 ∨ c = 48 ∨ c = 92 ∨ c = 39 ∨ c = 34
  · rcases h with h | h | h | h | h | h | h <;> subst h <;> exact .inr rfl
  · unfold Prog.«parse.values».escaped
    refine body_of (Q := fun x => x > 255 ∨ _ = some x) ?_
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    exact .inl (by decide)

theorem hex_is (c : Int) : Prog.«parse.values».hex c > 15 ∨ digit c = some (Prog.«parse.values».hex c) := by
  unfold Prog.«parse.values».hex digit
  refine body_of (Q := fun x => x > 15 ∨ _ = some x) ?_
  rw [wp_ite]; refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [ite_eq_left (show code ['0'] ≤ c ∧ c ≤ code ['9'] from h)]; exact .inr rfl
  rw [ite_eq_right (show ¬ (code ['0'] ≤ c ∧ c ≤ code ['9']) from h), wp_ite]; refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [ite_eq_left (show code ['a'] ≤ c ∧ c ≤ code ['f'] from h)]; exact .inr rfl
  rw [ite_eq_right (show ¬ (code ['a'] ≤ c ∧ c ≤ code ['f']) from h), wp_ite]; refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [ite_eq_left (show code ['A'] ≤ c ∧ c ≤ code ['F'] from h)]; exact .inr rfl
  exact .inl (by decide)

theorem span_next (D : Desk) {i e : Int} (h : i < e) :
    span D (e - i).toNat i = D.t.bytes[i]! :: span D (e - (i + 1)).toNat (i + 1) := by
  rw [show (e - i).toNat = (e - (i + 1)).toNat + 1 by omega]; rfl

abbrev codeWords (cs : List Int) : List Int := forest (cs.map (Source.leaf Prog.source.CODE))

theorem text_gets {L : Env} {i : Int} {r : Reading} (h : Stand L i r) (D : Desk) {o0 o : Wds} {s : List Int}
    (hs : Since o0 s o) (hk : kind D.t i = Prog.desk.LETTER ∨ kind D.t i = Prog.desk.STRING) :
    Gets L o0 s (fun p => p.tree.words) (PartAt D L i) (Prog.«parse.values».text D r o) := by
  unfold Prog.«parse.values».text
  refine owes_body ?_
  rw [h.place, h.peek D]
  read step_owes h D with v r1 ⟨-, h1⟩
  rw [wp_ite]; refine ⟨fun _ => by done, fun _ => ?_⟩
  rw [wp_ite]; refine ⟨fun _ => by done, fun h2 => ?_⟩
  rw [not_or] at h2
  tidy
  refine wp_join (P := fun x : Int × Wds => (kind D.t i = Prog.desk.STRING → Opened o x.1 x.2) ∧
    (kind D.t i ≠ Prog.desk.STRING → x.2 = o) ∧ Good x.2) ?_ (fun x hx => ?_)
  · rw [wp_ite]; refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · read open_owes hs with n q hn
      exact ⟨fun _ => hn, fun k => absurd h3 k, hn.2.1⟩
    · tidy; exact ⟨fun k => absurd k h3, fun _ => by trivial, hs.1⟩
  obtain ⟨n, o1⟩ := x
  obtain ⟨hn, ho, hg⟩ := hx
  dsimp only at hn ho hg ⊢
  generalize he : D.t.stop[i]! - 1 = e
  have h6 : D.t.start[i]! + 1 ≤ e := by omega
  have h7 : D.t.stop[i]! ≤ Prog.desk.BYTES := by omega
  tidy
  refine loop_wp (fun x : Int × Wds × Int => ∃ cs : List Int, x.1 ≤ e ∧ x.2.2 = cs.length ∧ Since o1 (codeWords cs) x.2.1 ∧
      ∀ ds, Codes (decide (kind D.t i = Prog.desk.STRING)) (span D (e - x.1).toNat x.1) ds →
        Codes (decide (kind D.t i = Prog.desk.STRING)) (inner D i) (cs ++ ds)) ?_ ?_ ?_
  · refine ⟨[], h6, rfl, Since.start hg, fun ds k => ?_⟩
    unfold inner; rw [show D.t.stop[i]! - D.t.start[i]! - 2 = e - (D.t.start[i]! + 1) by omega]; exact k
  · intro ⟨j, q, c⟩ ⟨cs, k1, k2, k3, k4⟩ k5
    have k5 : j < e := of_decide_eq_true k5
    dsimp only at k1 k2 k3 k4 ⊢
    rw [span_next D k5] at k4
    generalize D.t.bytes[j]! = b at k4 ⊢
    rw [wp_ite]; refine ⟨fun _ => by done, fun k6 => ?_⟩
    tidy
    refine wp_join (P := fun x : Int × Int => ∃ d, x.1 = d ∧ j < x.2 ∧ x.2 ≤ e ∧
        ∀ ds, Codes (decide (kind D.t i = Prog.desk.STRING)) (span D (e - x.2).toNat x.2) ds →
        Codes (decide (kind D.t i = Prog.desk.STRING)) (b :: span D (e - (j + 1)).toNat (j + 1)) (d :: ds)) ?_ (fun x hx => ?_)
    · rw [wp_ite]; refine ⟨fun k7 => ?_, fun k7 => ?_⟩
      · subst k7
        rw [wp_ite]; refine ⟨fun _ => by done, fun k8 => ?_⟩
        have k8 : j + 1 < e := by omega
        rw [span_next D k8]
        have k9 := escaped_is D.t.bytes[j + 1]!
        generalize D.t.bytes[j + 1]! = b at k9 ⊢
        rw [wp_next, wp_ite]; refine ⟨fun k10 => ?_, fun k10 => ?_⟩
        · subst k10
          rw [wp_ite]; refine ⟨fun _ => by done, fun k11 => ?_⟩
          have k11 : j + 1 + 2 < e := by omega
          rw [span_next D (show j + 1 + 1 < e by omega), span_next D (show j + 1 + 1 + 1 < e by omega),
            show D.t.bytes[j + 1 + 2]! = D.t.bytes[j + 1 + 1 + 1]! by rw [show j + 1 + 2 = j + 1 + 1 + 1 by omega]]
          have l1 := hex_is D.t.bytes[j + 1 + 1]!
          have l2 := hex_is D.t.bytes[j + 1 + 1 + 1]!
          rw [wp_ite]; refine ⟨fun _ => by done, fun k12 => ?_⟩
          rw [not_or] at k12
          tidy
          rw [wp_ite]; refine ⟨fun _ => by done, fun _ => ?_⟩
          tidy
          refine ⟨_, rfl, by omega, by omega, fun ds k => ?_⟩
          rw [show j + 1 + 2 + 1 = j + 1 + 1 + 1 + 1 by omega] at k
          exact .hex (l1.resolve_left k12.1) (l2.resolve_left k12.2) k
        · tidy
          rw [wp_ite]; refine ⟨fun _ => by done, fun k11 => ?_⟩
          tidy
          exact ⟨_, rfl, by omega, by omega, fun ds k => .single (k9.resolve_left k11) k⟩
      · tidy
        refine ⟨_, rfl, by omega, by omega, fun ds k => .plain k7 (fun l => k6 ⟨of_decide_eq_true l.1, l.2⟩) k⟩
    obtain ⟨d, j'⟩ := x
    obtain ⟨_, rfl, l1, l2, l3⟩ := hx
    read leaf_owes k3 Prog.source.CODE d with u q1 hq
    refine ⟨⟨cs ++ [d], l2, ?_, ?_, fun ds k => ?_⟩, ?_⟩
    · rw [k2, List.length_append]; rfl
    · unfold codeWords at *; rw [List.map_append, forest_append]; exact hq
    · rw [List.append_assoc]; exact k4 _ (l3 _ k)
    · omega
  · intro ⟨j, q, c⟩ ⟨cs, k1, k2, k3, k4⟩ k5
    have k5 : ¬ j < e := of_decide_eq_false k5
    dsimp only at k1 k2 k3 k4 ⊢
    have k6 := k4 [] (by rw [show (e - j).toNat = 0 by omega]; exact .done)
    rw [List.append_nil] at k6
    rcases hk with hk | hk
    · have l1 : kind D.t i ≠ Prog.desk.STRING := by rw [hk]; exact of_decide_eq_true rfl
      rw [decide_eq_false l1] at k6
      rw [ite_eq_right l1]
      tidy
      rw [wp_ite]; refine ⟨fun _ => by done, fun k7 => ?_⟩
      have k7 : c = 1 := by by_cases l : c = 1; · exact l
                            · exact absurd ⟨l1, l⟩ k7
      match cs, k2 with
      | [c'], _ =>
        done; refine ⟨.code c', _, .letter hk k6, h1, ?_⟩
        rw [ho l1] at k3; exact hs.trans k3
      | [], k2 => exact absurd k2 (by rw [k7]; decide)
      | _ :: _ :: l, k2 => exact absurd k2 (by rw [k7]; simp only [List.length_cons]; omega)
    · rw [decide_eq_true hk] at k6
      rw [ite_eq_left hk]
      read close_owes hs (hn hk) Prog.source.BYTES 0 _ k3 rfl with u q1 hq
      rw [ite_eq_right (fun k => k.1 hk)]
      done; exact ⟨.bytes cs, _, .text hk k6, h1, hq⟩
