module

public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Mate

/-
  What one step of a thread makes of a script (`Moves`): an instruction before the line it comes to leaves the script
  where it is, the instruction that is the line takes it on by that line, and the last call ends the context.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Book Up howOf norm Shifts Few)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {γ γ' : Nat → Tale} {k c N b : Nat} {J : List Nat} {d : Due} {o : How} {σ μ ν : Sight} {t t' : S.Thread} {g : Tale}
  {X : Posture} {L : Nat → Mid} {u : Mid} {R V : Regs} {B : Nat → Nat} {L₀ : List (Nat × Nat)} {a : Atom} {kk : KCode}
  {K : List KCode} {ev : List Exchange}

/-- Only a call for a thread counts as one. -/
theorem begun_else (h : Stepped img os hw s e s' k o t t')
    (h1 : img.code t.rip = some .syscall → t.reg .rax ≠ 3) : begun s'.hist = begun s.hist := by
  obtain ⟨h2, h3, h4, h5, _⟩ := h
  cases e with
  | call j nn args r ps =>
    cases (show ps = [] from h3)
    cases (congrArg Prod.fst (Option.some.inj h2) : j = k)
    obtain ⟨u, a1, a2, _⟩ := S.Ledger.step_code h4
    cases h5.symm.trans a1
    obtain ⟨u, a1, _, a3, _, rfl, _⟩ := S.Ledger.step_call h4
    cases h5.symm.trans a1
    show List.countP _ (s.hist ++ [(k, t.reg .rax, t.args, r, [])]) = _
    rw [List.countP_append, List.countP_singleton, if_neg fun h => h1 a2 (beq_iff_eq.mp h)]
    rfl
  | exec => cases h4; rfl
  | miss => cases h4; rfl
  | intr => cases h4; rfl
  | _ => cases h2

/-- And it counts once. -/
theorem begun_start (H : Hosted img os hw) (h : Stepped img os hw s e s' k o t t')
    (h0 : img.code t.rip = some .syscall) (h1 : t.reg .rax = 3) : begun s'.hist = begun s.hist + 1 := by
  obtain ⟨c, hc, hio, _⟩ := H.keeps
  obtain ⟨h2, h3, h4, h5, _⟩ := h
  cases e with
  | call j nn args r ps =>
    cases (show ps = [] from h3)
    cases (congrArg Prod.fst (Option.some.inj h2) : j = k)
    obtain ⟨u, a1, _, a3, _, rfl, _⟩ := S.Ledger.step_call h4
    cases h5.symm.trans a1
    show List.countP _ (s.hist ++ [(k, t.reg .rax, t.args, r, [])]) = _
    rw [List.countP_append, List.countP_singleton, if_pos (beq_iff_eq.mpr h1)]
    rfl
  | exec j =>
    cases (congrArg Prod.fst (Option.some.inj h2) : j = k)
    cases h4 with
    | exec a1 _ _ a4 _ a6 =>
      cases h5.symm.trans a1
      cases h0.symm.trans a4
      cases a6
  | miss j =>
    cases (congrArg Prod.fst (Option.some.inj h2) : j = k)
    cases h4 with
    | miss a1 _ _ a4 =>
      cases h5.symm.trans a1
      rw [(hc.looksAgree _ _).1, hio, h1] at a4
      cases a4
  | intr j =>
    cases (congrArg Prod.fst (Option.some.inj h2) : j = k)
    cases h4 with
    | intr a1 _ _ _ a5 =>
      cases h5.symm.trans a1
      rw [hc.blocksAgree, hio, h1] at a5
      cases a5
  | _ => cases h2

theorem tried_one (h : tries ev = true) : (tried ev).length = 1 := by
  unfold tries at h
  split at h
  · rfl
  · cases h

theorem tried_none (h : tries ev = false) : tried ev = [] := by
  unfold tries at h
  split at h
  · cases h
  · next h1 =>
    unfold tried
    split
    · exact absurd rfl (h1 _ _)
    · rfl

theorem shelve_left (h : Nat → Option Ctx) (f : Nat → Option Nat) : shelve ⟨h, f⟩ ev = ⟨h, leaves f ev⟩ := by
  unfold shelve leaves
  split
  · rfl
  · next h1 =>
    split
    · exact absurd rfl (h1 _ _)
    · rfl

/-- An instruction that shows nothing leaves the tale. -/
theorem Paces.rests (h : S.Ledger.Silent img σ) : Paces img os hw g.line σ ν .on g.ctx g.kids g.due g where
  on := rfl
  ctx := rfl
  kids := rfl
  line := .refl
  due := .inr (.inr (.inl rfl))
  marks := ⟨[], silent_reveals h, rfl⟩
  keeps l h' := nomatch h.1.symm.trans h'
  calls h' := absurd h' h.2

/-- **An instruction before the line** leaves the script where it is. -/
theorem Moves.paces (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') (hN : begun s.hist = N)
    (hX : ∀ c, Alike (X.lines c) (L c)) (h : Paces img os hw u μ ν o (γ k).ctx (γ k).kids (γ k).due (γ' k))
    (hL : ∃ w, Relation.ReflTransGen Hush u w ∧ Relation.ReflTransGen Hush (L (γ k).ctx) w)
    (ho : (L (γ k).ctx).over = false) (hb : ∀ a, Asks img μ none 10 a → ν.t.reg .rax = 0) :
    Moves Z img os hw s' X X L L (γ k).ctx N (γ k) (γ' k) μ ν o [] [] [] where
  marks := let ⟨m, h1, h2⟩ := h.marks; ⟨m, h1, h2.trans (List.append_nil _).symm⟩
  ctx := h.ctx
  kids := h.kids.trans (List.append_nil _).symm
  live _ := (or_iff_left List.not_mem_nil).symm
  others _ _ := ⟨rfl, rfl⟩
  here := hX _
  over := by rw [ho, h.on]; exact iff_of_false nofun nofun
  meets _ := let ⟨w, h1, h2⟩ := hL; ⟨w, h.line.trans h1, h2⟩
  count := (begun_else T.stepped fun h1 h2 => h.calls (by rw [T.sees]; exact h1) (by rw [T.sees]; exact h2)).trans hN
  left := Passes.same h.keeps
  back := hb

/-- **The instruction that is the line** takes the script on. -/
theorem Moves.wished (H : Hosted img os hw) (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') (hN : begun s.hist = N)
    (h : Wished Z img os hw b μ ν o (γ k).ctx (γ k).kids (γ k).due R B L₀ a kk K ev V (γ' k))
    (hb : ∀ a, Asks img μ none 10 a → ν.t.reg .rax = 0) : ∃ B' L', (γ' k).line = ⟨V, B', L', kk, K, false⟩ ∧
      Stored (Z.img (γ k).ctx) b ⟨R, B, L₀, .atom a kk, K, false⟩ ⟨V, B', L', kk, K, false⟩ ∧
      Moves Z img os hw s' X (X.next (γ k).ctx ev (bare V kk K)) L (upd L (γ k).ctx ⟨V, B', L', kk, K, false⟩) (γ k).ctx
        (N + (tried ev).length) (γ k) (γ' k) μ ν o (saidBy (γ k).ctx ev) (toldBy R a ev) (startsOf ev) := by
  obtain ⟨B', L', h1, h2⟩ := h.line
  have on : o ≠ .gone := by
    rcases h.on with h3 | h3 <;> rw [h3] <;> exact nofun
  have h3 : upd L (γ k).ctx ⟨V, B', L', kk, K, false⟩ (γ k).ctx = ⟨V, B', L', kk, K, false⟩ := if_pos rfl
  refine ⟨B', L', h1, h2, h.marks, h.ctx, h.kids, fun d => ?_, fun d hd => ⟨if_neg hd, if_neg hd⟩, ?_, ?_,
    fun _ => ?_, ?_, ?_, hb⟩
  · show (X.live d || decide _) = true ↔ _
    rw [Bool.or_eq_true, decide_eq_true_iff]
  · rw [h3, show (X.next (γ k).ctx ev (bare V kk K)).lines (γ k).ctx = bare V kk K from if_pos rfl]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [h3]
    exact iff_of_false nofun on
  · rw [h3, h1]
    exact ⟨_, .refl, .refl⟩
  · have h4 := h.calls
    rw [T.sees] at h4
    cases h5 : tries ev with
    | true =>
      obtain ⟨h6, h7⟩ := h4.mpr h5
      rw [begun_start H T.stepped h6 h7, hN, tried_one h5]
    | false =>
      rw [begun_else T.stepped fun h6 h7 => (by cases h5.symm.trans (h4.mp ⟨h6, h7⟩)), hN, tried_none h5]
      rfl
  · have h4 := h.left ⟨fun _ => none, X.left⟩
    rw [shelve_left] at h4
    exact h4

/-- **The last call** ends the context. -/
theorem Moves.gone (T : Z.Turn img os hw Q s e s' γ γ' k .gone μ ν t t') (hN : begun s.hist = N)
    (h : γ' k = ⟨(γ k).ctx, (γ k).kids, ⟨R, B, L₀, kk, K, true⟩, (γ k).due⟩) (h1 : Asks img μ none 4 0)
    (h2 : Reveals img os hw μ ν .gone (γ k).ctx [] []) :
    Moves Z img os hw s' X { X with lines := upd X.lines (γ k).ctx (bare R kk K true) } L
      (upd L (γ k).ctx ⟨R, B, L₀, kk, K, true⟩) (γ k).ctx N (γ k) (γ' k) μ ν .gone [] [] [] where
  marks := ⟨[], h2, by rw [h, List.append_nil]; rfl⟩
  ctx := by rw [h]
  kids := by rw [h, List.append_nil]
  live _ := (or_iff_left List.not_mem_nil).symm
  others d hd := ⟨if_neg hd, if_neg hd⟩
  here := by
    rw [show upd L (γ k).ctx ⟨R, B, L₀, kk, K, true⟩ (γ k).ctx = ⟨R, B, L₀, kk, K, true⟩ from if_pos rfl]
    show Alike (upd X.lines (γ k).ctx (bare R kk K true) (γ k).ctx) _
    rw [show upd X.lines (γ k).ctx (bare R kk K true) (γ k).ctx = bare R kk K true from if_pos rfl]
    exact ⟨rfl, rfl, rfl, rfl⟩
  over := by
    rw [show upd L (γ k).ctx ⟨R, B, L₀, kk, K, true⟩ (γ k).ctx = ⟨R, B, L₀, kk, K, true⟩ from if_pos rfl]
    exact iff_of_true rfl rfl
  meets h' := absurd rfl h'
  count := (begun_else T.stepped fun _ h3 => by
    have h4 := h1.num
    rw [T.sees] at h4
    cases h4.symm.trans h3).trans hN
  left := Passes.same fun l h' => nomatch h1.ann.symm.trans h'
  back _ h' := by cases h1.num.symm.trans h'.num

end Gabbro.Core.Lang.M0a.OnS.Forward
