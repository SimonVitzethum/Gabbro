module

public import Core.Trusted.Proofs.Satisfied.NoiseRun

/-!
  What the noisy release shows: the view of each step, the output with the bit, and the end of the thread, which an
  observer sees exactly where the bit is one.
-/

@[expose] public section

namespace Gabbro.Core.Satisfied

open Gabbro.Core.Goal
open Gabbro.Core.S (LoneAct Lone Play)

variable {hw : S.SHw} {D : S.SDecl}

/-- An answer to one of the two questions hides its value at the lowest level. -/
theorem noisy_hidden (H : NoisyDecl D) {k n r q : Nat} {args : List Nat}
    (hq : (noisyImg D).io.input n args = some q) (h2 : q < 2) :
    S.viewS (noisyImg D) 0 (some (.call k n args r [])) = some (.call k 0 [q] 0 []) := by
  have hl : ¬ (noisyImg D).decl.qlabel q &&& 0 = (noisyImg D).decl.qlabel q := by
    show ¬ D.qlabel q &&& 0 = D.qlabel q
    rw [H.label q h2]
    exact nofun
  simp only [S.viewS, hq, Option.isNone_some, Bool.false_eq_true, if_false, hl, decide_false, Option.toList_some,
    List.map_nil]

/-- What register `rdx` holds at the send. -/
def noisyOut (x d : Nat) : Nat :=
  S.word (S.AluOp.and.eval (S.word (S.AluOp.add.eval (S.word (S.word d)) (S.word (S.word (S.word x))))) (S.word 1))

theorem noisyOut_eq {x d : Nat} (hx : x < 2) (hd : d < 4) : noisyOut x d = (x + d) % 2 := by
  match x, d, hx, hd with
  | 0, 0, _, _ | 0, 1, _, _ | 0, 2, _, _ | 0, 3, _, _ | 1, 0, _, _ | 1, 1, _, _ | 1, 2, _, _ | 1, 3, _, _ => rfl
  | x + 2, _, h, _ => exact absurd h (Nat.not_lt.2 (Nat.le_add_left 2 x))
  | _, d + 4, _, h => exact absurd h (Nat.not_lt.2 (Nat.le_add_left 4 d))

/-- The bit that goes out. -/
theorem noisy_bit {x d : Nat} (hx : x < 2) (hd : d < 4) :
    S.outOf (noisyImg D) (((noisyPlay x).path noisyOs hw d 19).state noisyOs) ((noisyPlay x).mv noisyOs hw d 19) =
      some ((0, 0, (x + d) % 2), []) := by
  rw [← noisyOut_eq hx hd]
  rfl

/-- Nothing else goes out. -/
theorem noisy_silent (x d : Nat) {n : Nat} (hn : n ≠ 19) : S.outOf (noisyImg D)
    (((noisyPlay x).path noisyOs hw d n).state noisyOs) ((noisyPlay x).mv noisyOs hw d n) = none := by
  by_cases h20 : 20 ≤ n
  · rw [S.outOf, noisy_late x d h20]
    by_cases h : (x + d) % 2 = 1
    · rw [if_pos h]
      by_cases h1 : n = 20
      · rw [if_pos h1]
      · rw [if_neg h1]
        by_cases h2 : n = 21
        · rw [if_pos h2]
          rfl
        · rw [if_neg h2]
    · rw [if_neg h]
  · match n, hn, h20 with
    | 0, _, _ | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ | 9, _, _ | 10, _, _
    | 11, _, _ | 12, _, _ | 13, _, _ | 14, _, _ | 15, _, _ | 16, _, _ | 17, _, _ | 18, _, _ => rfl
    | 19, h, _ => exact absurd rfl h
    | n + 20, _, h => exact absurd (Nat.le_add_left 20 n) h

/-- Equal outputs after the send are equal bits. -/
theorem noisy_same_bit (H : NoisyDecl D) {x x' d d' n : Nat} (hx : x < 2) (hx' : x' < 2) (hd : d < 4) (hd' : d' < 4)
    (hn : 20 ≤ n) (h : S.outsS (noisyImg D) noisyOs ((noisyPlay x).hist noisyOs hw d n) =
      S.outsS (noisyImg D) noisyOs ((noisyPlay x').hist noisyOs hw d' n)) : (x + d) % 2 = (x' + d') % 2 := by
  rw [(noisy_fits H hx).outs, (noisy_fits H hx').outs] at h
  have hm := (List.mem_filterMap (f := fun i => S.outOf (noisyImg D) (((noisyPlay x).path noisyOs hw d i).state noisyOs)
    ((noisyPlay x).mv noisyOs hw d i))).2 ⟨19, List.mem_range.2 hn, noisy_bit hx hd⟩
  rw [h] at hm
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 hm
  by_cases h19 : i = 19
  · rw [h19, noisy_bit hx' hd'] at hi
    exact (congrArg (fun o : Option ((Nat × Nat × Nat) × List Nat) => (o.map fun p => p.1.2.2).getD 0) hi).symm
  · rw [noisy_silent x' d' h19] at hi
    cases hi

/-- What the scheduler sees of the steps up to the send. -/
def noisyShown : Nat → Option S.SEv
  | 2 | 8 => some (.wait 0)
  | 3 | 9 => some (.offer 0 0)
  | 4 => some (.call 0 0 [0] 0 [])
  | 10 => some (.call 0 0 [1] 0 [])
  | 19 => some (.call 0 0 [] 0 [])
  | _ => some (.exec 0 0)

theorem noisy_shown (H : NoisyDecl D) (x d : Nat) {n : Nat} (h20 : ¬ 20 ≤ n) :
    S.viewS (noisyImg D) 0 ((noisyPlay x).mv noisyOs hw d n).1 = noisyShown n := by
  match n, h20 with
  | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _
  | 17, _ | 18, _ | 19, _ => rfl
  | 4, _ => exact noisy_hidden H (q := 0) rfl Nat.two_pos
  | 10, _ => exact noisy_hidden H (q := 1) rfl Nat.one_lt_two
  | n + 20, h => exact absurd (Nat.le_add_left 20 n) h

/-- The scheduler sees the same step in two runs with the same bit. -/
theorem noisy_view (H : NoisyDecl D) {x x' d d' n : Nat} (hb : 20 ≤ n → (x + d) % 2 = (x' + d') % 2) :
    S.viewS (noisyImg D) 0 ((noisyPlay x).mv noisyOs hw d n).1 =
      S.viewS (noisyImg D) 0 ((noisyPlay x').mv noisyOs hw d' n).1 := by
  by_cases h20 : 20 ≤ n
  · rw [noisy_late x d h20, noisy_late x' d' h20, hb h20]
    by_cases h : (x' + d') % 2 = 1
    · rw [if_pos h, if_pos h]
      by_cases h1 : n = 20
      · rw [if_pos h1, if_pos h1]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : n = 21
        · rw [if_pos h2, if_pos h2]
          exact Eq.trans (b := some (.call 0 0 [] 0 [])) rfl rfl
        · rw [if_neg h2, if_neg h2]
    · rw [if_neg h, if_neg h]
  · rw [noisy_shown H x d h20, noisy_shown H x' d' h20]

/-- Only the fourth step gives an answer the adversary chooses. -/
theorem noisy_no_answer (H : NoisyDecl D) (x d : Nat) {n : Nat} (hn : n ≠ 4) :
    S.privAnswerS (noisyImg D) ((noisyPlay x).mv noisyOs hw d n) = none := by
  by_cases h20 : 20 ≤ n
  · rw [S.privAnswerS, noisy_late x d h20]
    by_cases h : (x + d) % 2 = 1
    · rw [if_pos h]
      by_cases h1 : n = 20
      · rw [if_pos h1]
      · rw [if_neg h1]
        by_cases h2 : n = 21
        · rw [if_pos h2]
          rfl
        · rw [if_neg h2]
    · rw [if_neg h]
  · match n, hn, h20 with
    | 0, _, _ | 1, _, _ | 2, _, _ | 3, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ | 9, _, _
    | 11, _, _ | 12, _, _ | 13, _, _ | 14, _, _ | 15, _, _ | 16, _, _ | 17, _, _ | 18, _, _ | 19, _, _ => rfl
    | 4, h, _ => exact absurd rfl h
    | 10, _, _ =>
      show (if D.random 1 = [] then some (d, []) else none) = none
      rw [H.random]
      rfl
    | n + 20, _, h => exact absurd (Nat.le_add_left 20 n) h

/-- The text has a secret. -/
theorem noisy_secret (H : NoisyDecl D) : ¬ S.AllPublicS (noisyImg D) 0 := fun h => by
  have h0 : D.qlabel 0 &&& 0 = D.qlabel 0 := h.question 0
  rw [H.label 0 Nat.two_pos] at h0
  cases h0

/-- The adversaries of both private answers decide alike from what they see. -/
theorem noisy_alike (H : NoisyDecl D) {x x' : Nat} (hx : x < 2) (hx' : x' < 2) {free : Option (Nat × Nat)}
    (hf : x = x' ∨ free = some (0, 0)) : S.AlikeSF (noisyImg D) noisyOs hw 0 free
      ((noisyPlay x).adv noisyOs hw) ((noisyPlay x').adv noisyOs hw) := by
  intro h h' hr hr' hv _ ho _
  have hlen := congrArg List.length hv
  simp only [List.length_map] at hlen
  obtain ⟨d, hd, hh⟩ := (noisy_fits H hx).reached hr
  obtain ⟨d', hd', hh'⟩ := (noisy_fits H hx').reached hr'
  rw [← hlen] at hh'
  generalize h.length = n at hh hh'
  subst hh hh'
  obtain ⟨e, -, h1, h2⟩ := (noisy_fits H hx).picks (hw := hw) hd n
  obtain ⟨e', -, h1', h2'⟩ := (noisy_fits H hx').picks (hw := hw) hd' n
  refine ⟨?_, fun hp => absurd hp (noisy_secret H), ?_⟩
  · rw [h1, h1']
    refine noisy_view H fun hn => ?_
    have h10 : n ≠ 10 := by omega
    rw [h2 h10, h2' h10]
    exact noisy_same_bit H hx hx' hd hd' hn ho
  · by_cases h4 : n = 4
    · subst h4
      rcases hf with rfl | rfl
      · left
        rw [h1, h1']
        rfl
      · right
        rw [h1]
        exact ⟨0, 0, 0, 0, _, x, [], rfl, rfl, rfl, rfl⟩
    · left
      rw [h1, h1', noisy_no_answer H x e h4, noisy_no_answer H x' e' h4]

/-- An observer sees the thread end exactly where the bit is one. -/
theorem noisy_end (H : NoisyDecl D) {x d : Nat} (hx : x < 2) : (∃ a t, S.SObs.call 4 a t ∈
    S.observe (noisyImg D) hw 0 (S.traceOf noisyOs ((noisyPlay x).hist noisyOs hw d 22))) ↔ (x + d) % 2 = 1 := by
  constructor
  · rintro ⟨a, t, h⟩
    by_contra hb
    obtain ⟨s, e, hm, he⟩ := S.seen_call h
    obtain ⟨i, -, hi, -⟩ := (noisy_fits H hx).mem_trace.1 hm
    have hi' : ((noisyPlay x).mv noisyOs hw d i).1 = some e := hi
    by_cases h20 : 20 ≤ i
    · rw [noisy_late x d h20, if_neg hb] at hi'
      cases hi'
    · match i, h20 with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _
      | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ =>
        cases hi'
        rcases he with ⟨k, args, r, ps, he⟩ | ⟨k, he⟩ | ⟨k, he⟩ <;> cases he
      | i + 20, h => exact absurd (Nat.le_add_left 20 i) h
  · intro hb
    have hl := noisy_late (hw := hw) x d (n := 21) (by decide)
    rw [if_pos hb] at hl
    exact S.call_seen (k := 0) (r := 0) (args := ((noisyPlay x).path noisyOs hw d 21).t.args) (ps := [])
      ((noisy_fits H hx).mem_trace.2 ⟨21, by decide, hl, rfl⟩)

end Gabbro.Core.Satisfied
