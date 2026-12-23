module

public import Core.Trusted.Proofs.Asked.Counts
public import Core.Trusted.Proofs.Runs.Flow.Same.Steps
public import Core.Trusted.Proofs.Solo.Answers
public import Core.Trusted.Axiomatic.Thread

/-
  A text that asks one question again and again and waits for every answer:

      q := 0;  L: ask q;  M: take a;  absent, goto M;  goto L

  On both machines, whatever the outside answers and whenever, no ask of it finds an earlier one open, in any number of
  rounds and over crashes.
-/

@[expose] public section

namespace Gabbro.Core

open Gabbro.Core.Ref

/-- The text. -/
def askLoop : Code where
  instr := fun pc => match pc with
    | 0 => some (.const 0 0)
    | 1 => some (.ask 0)
    | 2 => some (.take 0 0)
    | 3 => some (.msgPresent 1 0)
    | 4 => some (.branch 1 1)
    | 5 => some (.jump 2)
    | _ => none
  entry := fun _ => 0

/-- What holds where a context of the text stands: the question is closed where it is about to be asked, and from the
    look that found an answer on. -/
structure LoopAt (pc : Nat) (reg : Nat → Nat) (found closed : Prop) : Prop where
  low : pc ≤ 5
  number : 1 ≤ pc → reg 0 = 0
  start : pc ≤ 1 → closed
  look : pc = 3 → found → closed
  test : pc = 4 → reg 1 ≠ 0 → closed

namespace LoopAt

variable {pc : Nat} {reg : Nat → Nat} {found closed closed' : Prop}

theorem mono (h : LoopAt pc reg found closed) (hc : closed → closed') : LoopAt pc reg found closed' :=
  ⟨h.low, h.number, fun h1 => hc (h.start h1), fun h1 h2 => hc (h.look h1 h2), fun h1 h2 => hc (h.test h1 h2)⟩

theorem zero (h : pc = 0) (hc : closed) : LoopAt pc reg found closed :=
  ⟨by omega, fun h1 => by omega, fun _ => hc, fun _ _ => hc, fun _ _ => hc⟩

theorem one (h : pc = 1) (h0 : reg 0 = 0) (hc : closed) : LoopAt pc reg found closed :=
  ⟨by omega, fun _ => h0, fun _ => hc, fun _ _ => hc, fun _ _ => hc⟩

theorem two (h : pc = 2) (h0 : reg 0 = 0) : LoopAt pc reg found closed :=
  ⟨by omega, fun _ => h0, fun h1 => by omega, fun h1 => by omega, fun h1 => by omega⟩

theorem three (h : pc = 3) (h0 : reg 0 = 0) (hc : found → closed) : LoopAt pc reg found closed :=
  ⟨by omega, fun _ => h0, fun h1 => by omega, fun _ => hc, fun h1 => by omega⟩

theorem four (h : pc = 4) (h0 : reg 0 = 0) (hc : reg 1 ≠ 0 → closed) : LoopAt pc reg found closed :=
  ⟨by omega, fun _ => h0, fun h1 => by omega, fun h1 => by omega, fun _ => hc⟩

theorem five (h : pc = 5) (h0 : reg 0 = 0) : LoopAt pc reg found closed :=
  ⟨by omega, fun _ => h0, fun h1 => by omega, fun h1 => by omega, fun h1 => by omega⟩

end LoopAt

/-- The instruction at an address of the text. -/
theorem askLoop_instr {pc : Nat} {i : Instr} (h : askLoop.instr pc = some i) :
    pc = 0 ∧ i = .const 0 0 ∨ pc = 1 ∧ i = .ask 0 ∨ pc = 2 ∧ i = .take 0 0 ∨ pc = 3 ∧ i = .msgPresent 1 0 ∨
      pc = 4 ∧ i = .branch 1 1 ∨ pc = 5 ∧ i = .jump 2 := by
  match pc, h with
  | 0, rfl => exact .inl ⟨rfl, rfl⟩
  | 1, rfl => exact .inr (.inl ⟨rfl, rfl⟩)
  | 2, rfl => exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  | 3, rfl => exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  | 4, rfl => exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
  | 5, rfl => exact .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))

/-- The present flag of a look. -/
theorem flag_present {b : Bool} (h : (if b = true then 1 else 0) % 2 ^ 64 ≠ 0) : b = true := by
  cases b with
  | true => rfl
  | false => exact absurd rfl h

namespace Ref

variable {s : State} {c : Ctx} {l l' : Ctl} {hw : Hw} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {o : Option Step}
  {decl : Decl} {u v : CSys}

/-- Where context `c` of a run of A stands in the text. -/
def LoopOf (s : State) (l : Ctl) (c : Ctx) : Prop := LoopAt l.pc l.reg ((l.msg 0).isSome = true) (¬ openAsk s c 0)

theorem Exec.loop (hx : Exec hw s c l d tl i o l') (hi : askLoop.instr l.pc = some i) (h : LoopOf s l c) :
    (o = none ∨ o = some (.ask c 0) ∧ askProvenanceAt s (.ask c 0)) ∧ LoopOf (applyOpt s o) l' c := by
  rcases askLoop_instr hi with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ <;>
    have hc := h.start <;> have h0 := h.number <;> rw [hp] at hc h0 <;> cases hx
  · exact ⟨.inl rfl, .one (congrArg Nat.succ hp) rfl (hc (Nat.zero_le _))⟩
  · have h0 := h0 (Nat.le_refl _)
    rw [h0]
    exact ⟨.inr ⟨rfl, Nat.le_of_not_lt (hc (Nat.le_refl _))⟩, .two (congrArg Nat.succ hp) h0⟩
  · have h0 := h0 (Nat.le_succ _)
    refine ⟨.inl rfl, .three (congrArg Nat.succ hp) h0 fun hf => ?_⟩
    have hf : (shownAnswer s c (l.reg 0)).isSome = true := hf
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hf
    rw [h0] at hm
    exact (newest_of_shown hm).1
  · exact ⟨.inl rfl, .four (congrArg Nat.succ hp) (h0 (Nat.le_add_left _ _)) fun hf => h.look hp (flag_present hf)⟩
  · rename_i hr
    exact ⟨.inl rfl, .one rfl (h0 (Nat.le_add_left _ _)) (h.test hp hr)⟩
  · exact ⟨.inl rfl, .five (congrArg Nat.succ hp) (h0 (Nat.le_add_left _ _))⟩
  · exact ⟨.inl rfl, .two rfl (h0 (Nat.le_add_left _ _))⟩

/-- Hardware that keeps registers and running contexts: rows 7, 18, 24 and 27, and no reset of a part. -/
structure Hw.Steady (hw : Hw) : Prop where
  faults : hw.cpuFaults = false
  stable : hw.stableHw = true
  declared : hw.noUndeclaredAccess = true
  restores : hw.noRestore = true
  whole : hw.noPartialReset = true

/-- Where every context of a run of A stands in the text. -/
def Loops (u : CSys) : Prop := ∀ c, LoopOf u.ref (u.ctl c) c

theorem restart_entry {ctl : Ctx → Ctl} (h : RestartCtlOk askLoop ctl) (c : Ctx) : (ctl c).pc = 0 :=
  (h c).elim (fun h => h.1) fun h => by rw [h]; rfl

/-- A step of the outside asks nothing. -/
theorem OutsideStep.asks {conf : Ctx → Bool} {fa cr : Bool} {r : Step} (h : OutsideStep decl hw conf fa cr s r) :
    (∀ snap : Snap, r ≠ .restore snap) ∧ ∀ c q, r ≠ .ask c q :=
  ⟨by rintro _ rfl; exact h, by rintro _ _ rfl; exact h⟩

theorem CStep.loops {l : Option CEv} (hs : CStep askLoop decl hw u l v) (H : hw.Steady) (h : Loops u) :
    Loops v := by
  cases hs with
  | @act c i o l' _ _ _ _ hi hx =>
    obtain ⟨ho, hl⟩ := hx.loop hi (h c)
    intro c'
    by_cases hcc : c' = c
    · subst hcc
      have h1 : upd u.ctl c' l' c' = l' := if_pos rfl
      show LoopOf _ (upd u.ctl c' l' c') c'
      rw [h1]
      exact hl.mono fun hc => closed_apply hc nofun nofun
    · have h1 : upd u.ctl c l' c' = u.ctl c' := if_neg hcc
      show LoopOf _ (upd u.ctl c l' c') c'
      rw [h1]
      refine (h c').mono fun hc => closed_apply ?_ nofun nofun
      rcases ho with rfl | ⟨rfl, -⟩
      · exact hc
      · exact closed_apply hc nofun fun h2 => by cases h2; exact hcc rfl
  | @env r ctl' ho hk =>
    obtain ⟨h1, h2⟩ := ho.asks
    intro c'
    by_cases hc : r = .crash ∨ r = .crashWarm
    · exact .zero (restart_entry (hk.1 hc) c') fun h3 => Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq h3 (counts_reset hc).2)
    · have h3 : ctl' = u.ctl := by
        rw [hk.2 (not_or.mp hc)]
        cases r <;> first
          | rfl
          | exact absurd (.inl rfl) hc
          | exact absurd (.inr rfl) hc
          | exact absurd (H.whole.symm.trans ho.1) (by decide)
      show LoopOf _ (ctl' c') c'
      rw [h3]
      exact (h c').mono fun hc' => closed_apply hc' h1 (h2 _ _)
  | spec => exact fun c' => (h c').mono fun hc => closed_apply hc nofun nofun
  | glitch _ h1 => exact absurd h1 (by rw [H.faults, H.stable]; decide)
  | glitchPc _ h1 => exact absurd h1 (by rw [H.faults, H.stable]; decide)
  | undSet _ h1 => cases H.declared.symm.trans h1
  | restore h1 => cases H.restores.symm.trans h1
  | _ => exact h

theorem CStep.loop_asks {r : Step} {vis rd : Bool} {n cell w : Nat}
    (hs : CStep askLoop decl hw u (some (.act c (some r) vis n cell w rd)) v) (h : Loops u) :
    askProvenanceAt u.ref r := by
  cases hs with
  | act _ _ _ _ hi hx =>
    rcases (hx.loop hi (h c)).1 with h1 | ⟨h1, h2⟩
    · cases h1
    · cases h1
      exact h2

/-- In every run of A no context asks while its question is open. -/
theorem askLoop_asks {s₀ : CSys} {es : List (Option CEv)} (H : hw.Steady)
    (hr : ReachesBy (CStep askLoop decl hw) s₀ es u) (h0 : RestartCtlOk askLoop s₀.ctl) (hq : s₀.ref.askedBy = []) :
    Loops u ∧ ∀ c r vis d cell w rd v, CStep askLoop decl hw u (some (.act c (some r) vis d cell w rd)) v →
      askProvenanceAt u.ref r := by
  have h1 : Loops s₀ := fun c => .zero (restart_entry h0 c) fun h2 => by
    rw [openAsk, hq] at h2
    exact Nat.not_lt_zero _ h2
  suffices h : Loops u from ⟨h, fun c r vis d cell w rd v hs => hs.loop_asks h⟩
  clear h0 hq
  induction hr with
  | refl => exact h1
  | cons _ hs _ ih => exact ih (hs.loops H h1)

end Ref

end Gabbro.Core
