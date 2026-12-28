module

public import Core.Lang.M0a.Proofs.NonVacuous.Steer.Calls

/-
  An answer that is no longer the newest: the first thread looks for the answer to one question three times, and its
  third look still depends on the first answer (`steer_answersCurrent`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

section looks

variable {p : String} {a : Nat} {s : S.SState} {t : S.Thread}

theorem contract_looks (p : String) : (contractOf p).io.input = S.genericContract.io.input ∧
    (contractOf p).io.looks = S.genericContract.io.looks := by
  unfold contractOf
  match osOfText p with
  | 0 | 1 | _ + 2 => exact ⟨rfl, rfl⟩

/-- The question a look asks. -/
theorem image_input (p : String) {args : List Nat} (h : args.getD 2 0 ≠ 0) :
    (stage.simage p).io.input 9 args = some (args.getD 0 0) :=
  (congrFun (congrFun (contract_looks p).1 _) _).trans <| by
    show (if 9 = 0 then some (args.getD 0 0) else if 9 = 9 ∧ args.getD 2 0 ≠ 0 then some (args.getD 0 0) else none) = _
    rw [if_neg (Nat.succ_ne_zero 8), if_pos ⟨rfl, h⟩]

theorem image_looks (p : String) {args : List Nat} (h : args.getD 2 0 ≠ 0) :
    (stage.simage p).io.looks 9 args = true :=
  (congrFun (congrFun (contract_looks p).2 _) _).trans (decide_eq_true ⟨rfl, h⟩)

/-- A look is answered with zero. -/
theorem On.look (U : On s t a) (hc : (stage.simage p).code a = some .syscall) (hn : t.reg .rax = 9) :
    S.SStep (stage.simage p).code (textHost p) looseHw s (.call 0 9 t.args 0 [])
      (S.callState (textHost p) looseHw s 0 t 0 []) := by
  obtain rfl := U.place
  have e1 : (textHost p).stops (t.reg .rax) t.args = none := by rw [hn]; rfl
  have e2 : (textHost p).spawn s.hist (t.reg .rax) t.args = none := by rw [hn]; rfl
  have e3 : (textHost p).awaits (t.reg .rax) t.args = none := by rw [hn]; rfl
  have e4 : (textHost p).blocks (t.reg .rax) t.args = false := by rw [hn]; rfl
  have e5 : (textHost p).answer s.hist (t.reg .rax) t.args (t.view s.mem) s.mapped 0 [] := by
    rw [hn]
    exact ⟨rfl, nought_word⟩
  have h := S.SStep.call (code := (stage.simage p).code) (os := textHost p) (hw := looseHw) (r := 0) (ps := [])
    U.first U.runs hc (by rw [e1]; exact nofun) (by rw [e2]; exact nofun)
    (fun _ => room_fits (Nat.le_succ_of_le U.room)) (by rw [e4]; exact nofun) nought_word (fun _ h => nomatch h) e5
    U.calm (by rw [e3]; exact nofun)
  rw [hn] at h
  exact h

/-- The thread goes on behind its look, and its look keeps the registers of a question. -/
theorem On.looked (U : On s t a) (hn : t.reg .rax = 9) :
    ∃ t', On (S.callState (textHost p) looseHw s 0 t 0 []) t' (a + 1) ∧ t'.reg .rdi = S.word (t.reg .rdi) ∧
      t'.reg .rdx = S.word (t.reg .rdx) := by
  have e1 : (textHost p).stops (t.reg .rax) t.args = none := by rw [hn]; rfl
  have e2 : (textHost p).maps (t.reg .rax) t.args 0 = none := by rw [hn]; rfl
  have e3 : (textHost p).unmaps (t.reg .rax) t.args = none := by rw [hn]; rfl
  have e4 : (textHost p).exits (t.reg .rax) = false := by rw [hn]; rfl
  have H : ∃ t', (S.callState (textHost p) looseHw s 0 t 0 []).threads 0 = some t' ∧
      t'.done = (textHost p).exits (t.reg .rax) ∧ t'.blocked = false ∧ t'.rip = t.rip + 1 ∧
      t'.buf = (if (((textHost p).maps (t.reg .rax) t.args 0).isSome ||
        (((textHost p).unmaps (t.reg .rax) t.args).isSome && 0 == 0)) = true then [] else t.buf ++ []) ∧
      t'.reg .rdi = S.word (t.reg .rdi) ∧ t'.reg .rdx = S.word (t.reg .rdx) := by
    unfold S.callState
    dsimp only
    rw [if_pos rfl]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨t', h1, h2, h3, h4, h5, h6, h7⟩ := H
  refine ⟨t', ⟨h1, h2.trans e4, h3, h4.trans (congrArg (· + 1) U.place), ?_, ?_⟩, h6, h7⟩
  · unfold S.callState
    dsimp only
    unfold S.SState.stopped
    rw [e1]
    exact U.quiet
  · rw [h5, e2, e3, if_neg (by nofun), List.append_nil]
    exact U.room

variable {τ : S.Taint} {args : List Nat} {x : Nat × Nat}

/-- What a look answers depends on its question, and on everything its registers depend on. -/
theorem looks_new (h : args.getD 2 0 ≠ 0) (h0 : args.getD 0 0 = 0) :
    (0, τ.now) ∈ (S.Taint.step (stage.simage p) τ (s, .call 0 9 args 0 [])).ans 0 .rdx := by
  show _ ∈ (S.Taint.step0 _ τ (s, .call 0 9 args 0 [])).ans 0 .rdx
  unfold S.Taint.step0
  dsimp only
  rw [if_pos ⟨rfl, by rw [image_looks p h]; rfl⟩, image_input p h, h0]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (.head _)))

theorem looks_old (h : args.getD 2 0 ≠ 0) (hx : x ∈ τ.argsAns 0) :
    x ∈ (S.Taint.step (stage.simage p) τ (s, .call 0 9 args 0 [])).ans 0 .rdx := by
  show _ ∈ (S.Taint.step0 _ τ (s, .call 0 9 args 0 [])).ans 0 .rdx
  unfold S.Taint.step0
  dsimp only
  rw [if_pos ⟨rfl, by rw [image_looks p h]; rfl⟩]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))

theorem looks_taken (h : args.getD 2 0 ≠ 0) (h0 : args.getD 0 0 = 0) :
    (S.Taint.step (stage.simage p) τ (s, .call 0 9 args 0 [])).taken 0 0 = some τ.now := by
  show (S.Taint.step0 _ τ (s, .call 0 9 args 0 [])).taken 0 0 = _
  unfold S.Taint.step0
  dsimp only
  exact if_pos ⟨rfl, by rw [image_input p h, h0]⟩

theorem args_third (h : x ∈ τ.ans 0 .rdx) : x ∈ τ.argsAns 0 :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨.rdx, .tail _ (.tail _ (.tail _ (.head _))), h⟩)

/-- The first thread again at a look for the answer to question zero. -/
theorem looks_again (U : On s t a) (h1 : t.reg .rdi = 0) (h2 : t.reg .rdx = 1) (hn : t.reg .rax = 9) (b : Nat) :
    ∃ t', On (S.callState (textHost p) looseHw s 0 t 0 []) t' (a + 1) ∧ (jumped t' .rax 9 b).args.getD 0 0 = 0 ∧
      (jumped t' .rax 9 b).args.getD 2 0 = 1 := by
  have h : 1 < 2 ^ 64 := small_word (Nat.le_of_ble_eq_true rfl)
  obtain ⟨t', V, e1, e2⟩ := U.looked (p := p) hn
  refine ⟨t', V, ?_, ?_⟩
  · show t'.reg .rdi = 0
    rw [e1, h1]
    exact Nat.zero_mod _
  · show t'.reg .rdx = 1
    rw [e2, h2]
    exact Nat.mod_eq_of_lt h

/-- Three looks in a row: the third depends on the first, which the second replaced. -/
theorem third_look {s₀ s₁ s₂ s₃ s₄ s₅ s₆ : S.SState} {a₁ a₂ a₃ : List Nat} (x1 : a₁.getD 0 0 = 0) (x2 : a₁.getD 2 0 ≠ 0)
    (y1 : a₂.getD 0 0 = 0) (y2 : a₂.getD 2 0 ≠ 0)
    (hd : ¬ ((stage.simage p).decl.items 0 = true ∨ (stage.simage p).decl.random 0 ≠ [])) :
    ¬ S.AnswersCurrent [(s₀, .glitch 0 .rdx 1), (s₁, .glitchPc 0 .rax 9 a flat), (s₂, .call 0 9 a₁ 0 []),
      (s₃, .glitchPc 0 .rax 9 a flat), (s₄, .call 0 9 a₂ 0 []), (s₅, .glitchPc 0 .rax 9 a flat),
      (s₆, .call 0 9 a₃ 0 [])] (stage.simage p) := by
  intro h
  let τ := S.Taint.step (stage.simage p) (S.Taint.step (stage.simage p) S.Taint.start (s₀, .glitch 0 .rdx 1))
    (s₁, .glitchPc 0 .rax 9 a flat)
  have m1 : (0, 2) ∈ (S.Taint.step (stage.simage p) τ (s₂, .call 0 9 a₁ 0 [])).ans 0 .rdx := looks_new (τ := τ) x2 x1
  have m2 := looks_old (p := p) (s := s₄) y2 (args_third (τ := S.Taint.step (stage.simage p)
    (S.Taint.step (stage.simage p) τ (s₂, .call 0 9 a₁ 0 [])) (s₃, .glitchPc 0 .rax 9 a flat)) m1)
  rcases h 6 0 rfl 0 2 (List.mem_append_left _ (List.mem_append_left _
    (args_third (τ := S.Taint.step (stage.simage p) _ (s₅, .glitchPc 0 .rax 9 a flat)) m2))) with ⟨k, hk, ht⟩ | h5
  rotate_left
  · exact hd h5
  obtain rfl : 0 = k := Option.some.inj hk
  have h4 : some 4 = some 2 := (looks_taken (p := p) (s := s₄) (τ := S.Taint.step (stage.simage p)
    (S.Taint.step (stage.simage p) τ (s₂, .call 0 9 a₁ 0 [])) (s₃, .glitchPc 0 .rax 9 a flat)) y2 y1).symm.trans ht
  exact absurd (Option.some.inj h4) (Nat.ne_of_beq_eq_false rfl)

/-- A look that depends on an answer a later one replaced. -/
theorem steer_answersCurrent (L : Driven p) (na : a < 2 ^ 64) (hc : (stage.simage p).code a = some .syscall) :
    SRefuted 26 := by
  have h1 : 1 < 2 ^ 64 := small_word (Nat.le_of_ble_eq_true rfl)
  have h9 : 9 < 2 ^ 64 := small_word (Nat.le_of_ble_eq_true rfl)
  have U := (on_start (textHost p)).turned .rdx 1
  have hn : ∀ t : S.Thread, (jumped t .rax 9 a).reg .rax = 9 := fun _ => Nat.mod_eq_of_lt h9
  have V := U.jumped .rax 9 a
  have x1 : (jumped ((first p).set .rdx 1) .rax 9 a).args.getD 0 0 = 0 := Nat.zero_mod _
  have x2 : (jumped ((first p).set .rdx 1) .rax 9 a).args.getD 2 0 = 1 := Nat.mod_eq_of_lt h1
  obtain ⟨t₁, V₁, y1, y2⟩ := looks_again (p := p) V x1 x2 (hn _) a
  have W₁ := V₁.jumped .rax 9 a
  obtain ⟨t₂, V₂, z1, z2⟩ := looks_again (p := p) W₁ y1 y2 (hn _) a
  have W₂ := V₂.jumped .rax 9 a
  refine .of_inner L (.cons ((on_start _).turn .rdx h1) (.cons (U.jump .rax h9 na) (.cons (V.look hc (hn _))
    (.cons (V₁.jump .rax h9 na) (.cons (W₁.look hc (hn _)) (.cons (V₂.jump .rax h9 na)
    (.cons (W₂.look hc (hn _)) (.nil _)))))))) rfl
    (third_look x1 ?_ y1 ?_ (L.newest 0))
  · rw [x2]
    exact Nat.one_ne_zero
  · rw [y2]
    exact Nat.one_ne_zero

end looks

end Gabbro.Core.Lang.M0a
