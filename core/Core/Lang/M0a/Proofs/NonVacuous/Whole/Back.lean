module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Never

/-
  The run in which a thread reads its own store back over a fault of memory (`back`), and why no run in which every
  store reaches memory at once shows the same (`Stage.never`): on hardware with faults of memory and of the processor
  the text is not sequentially consistent.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

section never

variable {p : String} {s s' : S.SState} {e : S.SEv} {E E' : List S.SEv} {R R' : List Rec}

/-- An instruction of a thread without a waiting store leaves none, unless it stores. -/
theorem exec_waits {hw : S.SHw} {n : Nat} {m m' : S.Bytes} {t t' : S.Thread} {i : S.SInstr}
    (h : S.Exec hw n m t i t' m') (hb : t.buf = []) (hn : t'.buf ≠ []) : ∃ o r, i = .store o r := by
  cases h with
  | store o r => exact ⟨o, r, rfl⟩
  | locked l _ r =>
    refine (hn ?_).elim
    unfold S.Thread.locked
    cases l.out r <;> exact hb
  | _ => exact (hn hb).elim

/-- A store waits only right after the thread executed it. -/
theorem Stage.late (T : Steered p) (P : Stage s E R)
    (hl : ∀ u, s.threads 0 = some u → u.done = false → u.buf ≠ [] → ∃ k q, e = .drain k q)
    (h : S.SStep (stage.simage p).code (textHost p) faultHw s e s')
    (hR : (recordOf (stage.simage p) 0 (s, e)).toList ++ R' = R) {u : S.Thread} (h1 : s'.threads 0 = some u)
    (h2 : u.done = false) (h3 : u.buf ≠ []) :
    ∃ k a o r, e = .exec k a ∧ (stage.simage p).code a = some (.store o r) := by
  rcases P.who with ⟨t, U, hb, -⟩ | hd
  · rcases hb with hb | hb
    · have stay : ∀ {v : S.Thread}, v.buf = [] → some v = some u → False := fun h4 h5 => by
        cases h5
        exact h3 h4
      cases h with
      | exec h4 _ _ h5 _ h6 =>
        obtain ⟨rfl, h7⟩ := U.at h4
        obtain rfl := h7.symm
        cases h1
        obtain ⟨o, r, rfl⟩ := exec_waits h6 hb h3
        exact ⟨_, _, _, _, rfl, h5⟩
      | drain h4 h5 =>
        obtain ⟨-, rfl⟩ := U.at h4
        rw [hb] at h5
        cases h5
      | call h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 =>
        exact (P.no_call T (.call h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15) hR).elim
      | flush h4 | wait h4 | glitch _ _ h4 | glitchPc _ _ _ h4 =>
        obtain ⟨rfl, h7⟩ := U.at h4
        obtain rfl := h7.symm
        cases h1
        exact (h3 hb).elim
      | crash | crashWarm => exact (stay rfl h1).elim
      | trap | splitTrap | udTrap | memTrap =>
        obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp h1
        cases h2
      | stopNow _ _ h4 =>
        rw [U.quiet] at h4
        cases h4
      | resetDev h4 | undWrite h4 | undSet h4 | undRip h4 | undFlagsSet h4 | restore h4 => cases h4
      | miss h4 | intr h4 =>
        obtain ⟨rfl, h7⟩ := U.at h4
        obtain rfl := h7.symm
        cases h1
        exact (h3 hb).elim
      | _ => exact (stay hb (U.first.symm.trans h1)).elim
    · obtain ⟨k, q, rfl⟩ := hl t U.first U.runs (by rw [hb]; exact List.cons_ne_nil _ _)
      cases h with
      | drain h4 h5 =>
        obtain ⟨rfl, h7⟩ := U.at h4
        obtain rfl := h7.symm
        cases h1
        rw [hb] at h5
        cases h5
        exact (h3 rfl).elim
  · by_cases hc : e ≠ .crash ∧ e ≠ .crashWarm
    · rw [(over_step hd h hc).1 _ _ h1] at h2
      cases h2
    · cases h with
      | crash | crashWarm =>
        cases h1
        exact (h3 rfl).elim
      | _ => exact (hc ⟨nofun, nofun⟩).elim

theorem split_map {α β : Type} (f : α → Option β) (a : α) (l : List α) :
    (a :: l).filterMap f = (f a).toList ++ l.filterMap f := by
  rw [List.filterMap_cons]
  cases f a <;> rfl

theorem SCRun.tail {img : S.SImage} {q : S.SState × S.SEv} {tr : S.STrace} (h : S.SCRun img (q :: tr)) :
    S.SCRun img tr := by
  refine ⟨fun i s k rip o r h1 h2 h3 => h.1 (i + 1) s k rip o r h1 h2 (Nat.succ_lt_succ h3),
    fun i s k n args r ps m h1 h2 h3 => ?_⟩
  have h4 := h.2 (i + 1) s k n args r ps m h1 h2 (by rw [List.length_cons]; omega)
  rw [show i + 1 + 1 + m = (i + 1 + m) + 1 by omega] at h4
  exact h4

/-- Where every store reaches memory at once no stage leads to the end. -/
theorem Stage.never (T : Steered p) : ∀ {tr : S.STrace} {s s' : S.SState} {E : List S.SEv} {R : List Rec},
    S.SRun (stage.simage p) (textHost p) faultHw s tr s' → S.SCRun (stage.simage p) tr →
    tr.filterMap (fun q => envOf q.2) = E → tr.filterMap (recordOf (stage.simage p) 0) = R → Stage s E R →
    (∀ u, s.threads 0 = some u → u.done = false → u.buf ≠ [] → ∀ q l, tr = q :: l → ∃ k x, q.2 = .drain k x) → False
  | [], _, _, _, _, _, _, _, hR, P, _ => by
    subst hR
    cases P
  | q :: tr, _, _, _, _, .cons h h', hc, hE, hR, P, hl => by
    rw [split_map] at hE hR
    have hl' := fun u h1 h2 h3 => hl u h1 h2 h3 _ _ rfl
    refine Stage.never T h' (SCRun.tail hc) rfl rfl (P.step T hl' h hE hR) fun u h1 h2 h3 q' l h4 => ?_
    subst h4
    obtain ⟨k, a, o, r, h5, h6⟩ := P.late T hl' h hR h1 h2 h3
    obtain ⟨s'', x, t, h7, -⟩ := hc.1 0 _ k a o r
      (congrArg (fun e => some (_, e)) h5) h6 (Nat.succ_lt_succ (Nat.succ_pos _))
    rw [Option.some.inj h7]
    exact ⟨k, x, rfl⟩

end never

section back

/-- The word on its way, read back. -/
theorem reads_back (m : S.Bytes) : S.read64 (onWay.apply m) 64 = 1 := by
  refine read64_digits (l := 8) (v := 1) (fun k hk => ?_) (small_word (Nat.le_of_ble_eq_true rfl))
  refine (if_pos ⟨Nat.le_add_right 64 k, Nat.add_lt_add_left hk 64⟩).trans ?_
  rw [show 8 * 8 + k - onWay.addr = k from Nat.add_sub_cancel_left 64 k]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem addr_held {t : S.Thread} {r : S.GReg} {v : Nat} (h : t.reg r = v) (hv : v < 2 ^ 64) : t.addr ⟨r, 0⟩ = v := by
  unfold S.Thread.addr
  rw [h]
  exact Nat.mod_eq_of_lt hv

theorem One.turned {s : S.SState} {t : S.Thread} (U : One s t) (r : S.GReg) (v : Nat) :
    One (putT s (t.set r v)) (t.set r v) := U.put rfl rfl U.runs rfl

theorem One.jumped {s : S.SState} {t : S.Thread} (U : One s t) (r : S.GReg) (v b : Nat) :
    One (putT s (jumped t r v b)) (jumped t r v b) := U.put rfl rfl U.runs rfl

theorem one_start (p : String) : One (S.SState.start (textHost p)) (first p) :=
  ⟨rfl, fun _ hj => if_neg hj, rfl, rfl, rfl⟩

theorem two_records {α β : Type} {f : α → Option β} {q₁ q₂ q₃ q₄ q₅ q₆ q₇ : α} {a b : β} (h₁ : f q₁ = none)
    (h₂ : f q₂ = none) (h₃ : f q₃ = some a) (h₄ : f q₄ = none) (h₅ : f q₅ = none) (h₆ : f q₆ = none)
    (h₇ : f q₇ = some b) : [q₁, q₂, q₃, q₄, q₅, q₆, q₇].filterMap f = [a, b] := by
  simp only [List.filterMap_cons, h₁, h₂, h₃, h₄, h₅, h₆, h₇, List.filterMap_nil]

/-- The state after a fault of memory. -/
def byteFault (os : S.Os) (s : S.SState) (a v : Nat) : S.SState :=
  ⟨s.threads, S.setByte s.mem a v, if os.persistent a then S.setByte s.durable a v else s.durable,
    (none, a / 8 * 8, S.read64 s.mem (a / 8 * 8), []) :: s.stale, s.starts, s.quot, s.flushing,
    s.mapped, s.offer, s.hist, s.stopping, s.aliases⟩

theorem On.kept {os : S.Os} {s : S.SState} {t : S.Thread} {b : Nat} (U : On s t b) (a v : Nat) :
    On (byteFault os s a v) t b := ⟨U.first, U.runs, U.awake, U.place, U.quiet, U.room⟩

theorem One.kept {os : S.Os} {s : S.SState} {t : S.Thread} (U : One s t) (a v : Nat) :
    One (byteFault os s a v) t := ⟨U.first, U.only, U.entry, U.runs, U.quiet⟩

/-- The thread stores a word, a fault clears a byte of it in memory, and the thread reads its own store back. -/
theorem back {p : String} (T : Steered p) : ∃ tr, S.Runs (stage.simage p) (textHost p) faultHw tr ∧
    (∀ (i : Nat) (s : S.SState) k a o r, tr[i]? = some (s, S.SEv.exec k a) →
      (stage.simage p).code a = some (.store o r) → (stage.simage p).ann a ≠ some .atomic) ∧
    S.envSeq tr = pushes ∧ S.behaviour (stage.simage p) tr 0 = [stores₁, loads₁] := by
  have small : ∀ {n}, n ≤ 127 → n < 2 ^ 64 := fun h =>
    Nat.lt_of_le_of_lt h (Nat.lt_of_lt_of_le (Nat.lt_succ_self 127)
      (Nat.pow_le_pow_right (i := 7) Nat.two_pos (by omega)))
  have U0 := on_start (textHost p)
  have O0 := one_start p
  have U1 := U0.turned .rax 64
  have O1 := O0.turned .rax 64
  have U2 := U1.jumped .rcx 1 68
  have O2 := O1.jumped .rcx 1 68
  have c1 := T.at_line (a := 68) rfl
  have c2 := T.at_line (a := 34) rfl
  have h3 := U2.store (img := stage.simage p) (os := textHost p) (cr := false) (fa := true) (cp := true) (un := false)
    (re := false) c1.1 rfl
  have b3 : (stored (jumped ((first p).set .rax 64) .rcx 1 68) ⟨.rax, 0⟩ .rcx).buf = [onWay] := by
    have e1 : S.Thread.addr (jumped ((first p).set .rax 64) .rcx 1 68) ⟨.rax, 0⟩ = 64 :=
      addr_held (Nat.mod_eq_of_lt (small (by omega))) (small (by omega))
    have e2 : (jumped ((first p).set .rax 64) .rcx 1 68).reg .rcx = 1 := Nat.mod_eq_of_lt (small (by omega))
    show [(⟨S.Thread.addr _ _, S.bytesOf (S.Thread.reg _ _)⟩ : S.Pending)] = _
    rw [e1, e2]
    rfl
  have U3 : On (putT _ _) (stored (jumped ((first p).set .rax 64) .rcx 1 68) ⟨.rax, 0⟩ .rcx) 69 :=
    U2.put rfl rfl rfl (by rw [b3]; exact Nat.succ_le_succ (Nat.zero_le _))
  have O3 : One (putT _ _) (stored (jumped ((first p).set .rax 64) .rcx 1 68) ⟨.rax, 0⟩ .rcx) :=
    O2.put rfl rfl O2.runs rfl
  have l1 := O2.leaves T (i := .store ⟨.rax, 0⟩ .rcx) rfl
  generalize stored _ _ _ = t3 at h3 b3 U3 O3
  have U4 := U3.jumped .rcx 1 100
  have O4 := O3.jumped .rcx 1 100
  have U5 := U4.kept (os := textHost p) 64 0
  have O5 := O4.kept (os := textHost p) 64 0
  have U6 := U5.jumped .rbp 64 34
  have O6 := O5.jumped .rbp 64 34
  have h7 := U6.ran (img := stage.simage p) (os := textHost p) (hw := faultHw) rfl c2.1 rfl (.load _ _) rfl rfl
  have l2 := O6.leaves T (i := .load .rdi ⟨.rbp, 0⟩) rfl
  have e3 : S.Thread.addr (jumped (jumped t3 .rcx 1 100) .rbp 64 34) ⟨.rbp, 0⟩ = 64 :=
    addr_held (Nat.mod_eq_of_lt (small (by omega))) (small (by omega))
  have l3 : ∀ m, seenBy (jumped (jumped t3 .rcx 1 100) .rbp 64 34) m (.load .rdi ⟨.rbp, 0⟩) = (64, [], 1, []) :=
      fun m => by
    have e4 : S.Thread.view (jumped (jumped t3 .rcx 1 100) .rbp 64 34) m = onWay.apply m := by
      show t3.buf.foldl _ m = _
      rw [b3]
      rfl
    show (_, _, S.read64 _ _, _) = _
    rw [e3, e4, reads_back]
  rw [l3] at l2
  have R := S.SRun.cons (U0.turn (img := stage.simage p) (os := textHost p) (cr := false) (fa := true) (un := false)
    (re := false) .rax (small (n := 64) (by omega))) (.cons (U1.jump .rcx (small (n := 1) (by omega))
      (small (n := 68) (by omega))) (.cons h3 (.cons (U3.jump .rcx (small (n := 1) (by omega))
        (small (n := 100) (by omega))) (.cons (.fault (.inl rfl) (Nat.succ_pos 255))
          (.cons (U5.jump .rbp (small (n := 64) (by omega)) (small (n := 34) (by omega))) (.cons h7 (.nil _)))))))
  refine ⟨_, runs_inner R rfl, fun i s k a o r hi hc => ?_, rfl, ?_⟩
  · have h8 : a = 68 ∨ a = 34 := by
      match i with
      | 2 =>
        cases hi
        exact .inl rfl
      | 6 =>
        cases hi
        exact .inr rfl
      | 0 | 1 | 3 | 4 | 5 | _ + 7 => cases hi
    rcases h8 with rfl | rfl
    · rw [c1.2]
      exact nofun
    · rw [c2.2]
      exact nofun
  · rw [behaviour_map]
    exact two_records (unmoved_rec rfl) (unmoved_rec rfl) l1 (unmoved_rec rfl) (unmoved_rec rfl) (unmoved_rec rfl) l2

/-- No run whose stores reach memory at once does what this one does. -/
theorem Steered.no_order {p : String} (T : Steered p) : WRefuted 5 := by
  refine .of_not faultHw T.well ?_ nofun fun h => ?_
  · refine some_ok stage T.rows ?_ _ _ _ _ _
    rw [show stage.srules.code p = _ from T.code]
    exact Nat.le_of_ble_eq_true rfl
  · obtain ⟨tr, h1, h2, h3, h4⟩ := back T
    obtain ⟨tr', ⟨⟨s', h5⟩, -⟩, h6, h7, h8⟩ := (show S.SeqConsistent _ _ _ from h) tr
      ⟨h1, fun k pt hf => by
        rw [show (stage.simage p).decl.faults = none from T.driven.faults] at hf
        cases hf⟩ h2
    rw [h3, env_map] at h7
    have h8 := h8 0
    rw [h4, behaviour_map] at h8
    have O := one_start p
    have B : Zeroed (S.SState.start (textHost p)) := by
      refine ⟨fun x => ?_, fun j t ht => by rw [(O.at ht).2]; rfl⟩
      show (if _ then _ else _) = 0
      split <;> rfl
    exact Stage.never T h5 h6 h7 h8 (.begin _ O B rfl) fun u h9 _ h10 => by
      rw [(O.at h9).2] at h10
      exact (h10 rfl).elim

end back

end Gabbro.Core.Lang.M0a
