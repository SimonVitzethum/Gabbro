module

public import Core.Lang.M0a.Proofs.Image.Compare.Veil.Base

/-
  The values the levels of an image name stand in the registers of its threads, all along a run.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {hid : Nat → Bool} {A : Level} {img : SImage} {Γ : Nat → Level} {os : Os} {hw : SHw} {c : OsContract}

/-- The registers of `t` hold the values `A` names. -/
def Level.Holds (A : Level) (t : Thread) : Prop := ∀ r v, A.val r = some v → t.reg r = v ∧ v < 2 ^ 64

/-- Every thread that runs holds the values named at its instruction. -/
def Known (Γ : Nat → Level) (s : SState) : Prop :=
  ∀ k t, s.threads k = some t → t.done = false → (Γ t.rip).Holds t

theorem Level.Holds.put {t : Thread} (h : A.Holds t) {d : GReg} {b : Bool} {v : Option Nat} {x : Nat}
    (hv : ∀ w, v = some w → word x = w) : (A.put d b v).Holds (t.set d x) := by
  intro r w hw
  change (if r = d then v else A.val r) = some w at hw
  show (if r = d then word x else t.reg r) = w ∧ w < 2 ^ 64
  split at hw
  · rename_i h1
    rw [if_pos h1]
    exact ⟨hv w hw, hv w hw ▸ Nat.mod_lt _ (Nat.two_pow_pos 64)⟩
  · rename_i h1
    rw [if_neg h1]
    exact h r w hw

theorem Level.Holds.weaken {B : Level} {t : Thread} (h : A.Holds t) (hl : A.Le B) : B.Holds t :=
  fun r v hv => h r v (hl.val r v hv)

/-- An instruction leaves the values its level goes on with. -/
theorem Level.Holds.exec {t u : Thread} {m n : Bytes} {i : SInstr} {start : Nat} (h : A.Holds t) (hf : A.Fit hid i)
    (hx : Exec hw start m t i u n) : (A.after hid i).Holds u := by
  cases hx with
  | movRI d imm => exact h.put fun _ h => Option.some.inj h
  | movRR | load | setcc => exact h.put nofun
  | alu o d s f => exact Holds.put (A := A) (b := A.pub d && A.pub s) h nofun
  | div s f => exact Holds.put (A := A.put .rax true none) (b := true) (h.put nofun) nofun
  | store | cmp | jmp | jccTaken | jccNext | mfence | lfence => exact h
  | locked | hash | mac => exact hf.elim

/-- What a line leaves is what the line the thread goes to relies on. -/
theorem Veil.onward (V : Veil img hid Γ) {t u : Thread} {m n : Bytes} {i : SInstr} {start : Nat}
    (hc : img.code t.rip = some i) (hx : Exec hw start m t i u n) : ((Γ t.rip).after hid i).Le (Γ u.rip) := by
  have next : ((Γ t.rip).after hid i).Le (Γ (t.rip + 1)) := by
    cases h : (Γ t.rip).wild i with
    | true => exact V.loaded _ _ hc h
    | false => exact V.levels.next _ _ hc h
  cases hx with
  | jmp k => exact V.levels.jump _ _ hc
  | jccTaken cc k => exact V.levels.branch _ _ _ hc
  | locked | hash | mac => exact (V.levels.fit _ _ hc).elim
  | _ => exact next

/-- The levels ask nothing of the values a started thread begins with. -/
def Starts (img : SImage) (Γ : Nat → Level) (e : SEv) : Prop :=
  ∀ k n args r ps, e = .call k n args r ps → img.io.spawns n = true → ∀ q, (Γ (args.getD 0 0)).val q = none

/-- After a system call every register holds what it held, but the four the call writes. -/
theorem Level.Holds.called {B : Level} {t u : Thread} (h : A.Holds t) (hl : A.Le B)
    (hb : ∀ r ∈ [GReg.rax, .rdx, .rcx, .r11], B.val r = none)
    (hu : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rcx → r ≠ .r11 → t.reg r < 2 ^ 64 → u.reg r = t.reg r) : B.Holds u := by
  intro r v hv
  have h1 : r ∉ [GReg.rax, .rdx, .rcx, .r11] := fun h1 => nomatch (hb r h1).symm.trans hv
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
  obtain ⟨h2, h3⟩ := h r v (hl.val r v hv)
  exact ⟨(hu r h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 (h2 ▸ h3)).trans h2, h3⟩

theorem Known.put {s s' : SState} (h : Known Γ s) {k : Nat} {u : Thread} (hu : u.done = false → (Γ u.rip).Holds u)
    (ht : ∀ j, s'.threads j = if j = k then some u else s.threads j) : Known Γ s' := by
  intro j t h1 h2
  rw [ht j] at h1
  split at h1
  · cases h1; exact hu h2
  · exact h _ _ h1 h2

/-- A step keeps the values. -/
theorem Known.step (V : Veil img hid Γ) (ho : OsOk c os) (hio : img.io = blindContract.io) (hc : c.io = img.io)
    (hs : c.spawnCall = 3) (hq : Quiet hw) {s s' : SState} {e : SEv} (h : Known Γ s) (hst : Starts img Γ e)
    (hx : SStep img.code os hw s e s') : Known Γ s' := by
  have ended : ∀ {k : Nat}, ∀ j u, ((s.threads j).map fun u : Thread => { u with
      done := true, buf := if j = k then [] else u.buf, reg := fun _ => 0, flags := cmpFlags 0 0 }) = some u →
      u.done = false → (Γ u.rip).Holds u := by
    intro k j u h1 h2
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h1
    cases h2
  have back : ∀ {t : Thread}, img.code t.rip = some .syscall → (Γ t.rip).Le (Γ (t.rip + 1)) := fun h1 =>
    V.levels.next _ _ h1 rfl
  cases hx with
  | exec h1 h2 h3 h4 h5 h6 =>
    refine h.put (fun _ => ?_) fun _ => rfl
    exact ((h _ _ h1 h2).exec (V.levels.fit _ _ h4) h6).weaken (V.onward h4 h6)
  | @drain k t _ _ h1 h2 =>
    refine h.put ?_ fun _ => rfl
    exact fun h3 => h k t h1 h3
  | flush h1 h2 h3 h4 => exact (V.levels.fit _ _ h4).elim
  | @wait k t h1 h2 =>
    refine h.put ?_ fun _ => rfl
    exact fun _ => h k t h1 h2
  | stopNow h1 h2 =>
    refine h.put ?_ fun _ => rfl
    exact fun h3 => nomatch h3
  | intr h1 h2 h3 h4 =>
    exact h.put (fun _ => (h _ _ h1 h2).called (back h4) (V.back _ h4) fun r a1 a2 a3 a4 _ => by
      simp only [Thread.next, Thread.set, if_neg a1, if_neg a3, if_neg a4]) (fun _ => rfl)
  | miss h1 h2 h3 =>
    exact h.put (fun _ => (h _ _ h1 h2).called (back h3) (V.back _ h3) fun r a1 a2 a3 a4 _ => by
      simp only [Thread.next, Thread.set, if_neg a1, if_neg a2, if_neg a3, if_neg a4]) (fun _ => rfl)
  | crash | crashWarm =>
    intro j t h1 h2
    change (if j = 0 then _ else _) = _ at h1
    split at h1
    · cases h1
      intro r v hv
      exact nomatch (V.start r).symm.trans hv
    · cases h1
  | trap | udTrap | splitTrap | memTrap => exact ended
  | call h1 h2 h3 =>
    intro j t h4 h5
    change (if j = _ then _ else _) = _ at h4
    split at h4
    · cases h4
      exact (h _ _ h1 h2).called (back h3) (V.back _ h3) fun r a1 a2 a3 a4 a5 => by
        simp only [Thread.next, Thread.set, if_neg a1, if_neg a3, if_neg a4]
        rw [ho.keepsRegs _ _ _ _ _ (by rw [hc, hio]; rfl)]
        exact Nat.mod_eq_of_lt a5
    · split at h4
      · rename_i entry sp h6
        split at h4
        · cases h4
          obtain ⟨h7, rfl, -⟩ := ho.spawns _ _ _ _ _ h6
          intro r v hv
          exact nomatch (hst _ _ _ _ _ rfl (by rw [hio, h7, hs]; rfl) r).symm.trans hv
        · exact h _ _ h4 h5
      · exact h _ _ h4 h5
  | restore h1 => exact (Bool.false_ne_true (h1.symm.trans hq.onward)).elim
  | undSet h1 | undRip h1 | undFlagsSet h1 => exact (Bool.false_ne_true (h1.symm.trans hq.declared)).elim
  | resetDev h1 => exact (Bool.false_ne_true (h1.symm.trans hq.whole)).elim
  | glitch h1 | glitchPc h1 =>
    rcases h1 with h1 | h1
    · exact (Bool.false_ne_true (hq.processor.symm.trans h1)).elim
    · exact (Bool.false_ne_true (h1.symm.trans hq.stable)).elim
  | _ => exact h

/-- **The values the levels name stand in the registers all along a run.** -/
theorem run_known (V : Veil img hid Γ) (ho : OsOk c os) (hio : img.io = blindContract.io) (hc : c.io = img.io)
    (hs : c.spawnCall = 3) (hq : Quiet hw) {u f : SState} {tr : STrace} (hr : SRun img os hw u tr f) (h : Known Γ u)
    (hst : ∀ s e, Known Γ s → (s, e) ∈ tr → (∃ s', SStep img.code os hw s e s') → Starts img Γ e) :
    ∀ p ∈ tr, Known Γ p.1 := by
  induction hr with
  | nil => exact nofun
  | cons h1 _ ih =>
    intro p hp
    have h2 := hst _ _ h (.head _) ⟨_, h1⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h
    · exact ih (h.step V ho hio hc hs hq h2 h1) (fun s e a b => hst s e a (.tail _ b)) p hp

theorem known_start (V : Veil img hid Γ) (os : Os) : Known Γ (SState.start os) := by
  intro j t h1 h2
  change (if j = 0 then _ else _) = _ at h1
  split at h1
  · cases h1
    intro r v hv
    exact nomatch (V.start r).symm.trans hv
  · cases h1

end Gabbro.Core.S
