module

public import Core.Trusted.Proofs.Platform.S.StartTaint

/-
  A transient run of S shows nothing of what a start or a keyed hash left in a register or the flags: where the text
  clears it first (`SImage.ClearsFirst`) and speculation follows the code, the run shows the same whatever stands there.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- Two threads are the same but for what the registers and the flags with a leftover hold. -/
def Thread.SameClean (reg : GReg → Nat) (flag : Nat) (t u : Thread) : Prop :=
  u = { t with reg := u.reg, flags := u.flags } ∧ (∀ q, reg q &&& (1 <<< 64) = 0 → t.reg q = u.reg q) ∧
    (flag &&& (1 <<< 64) = 0 → t.flags = u.flags)

theorem Thread.SameClean.symm {reg : GReg → Nat} {flag : Nat} {t u : Thread} (h : t.SameClean reg flag u) :
    u.SameClean reg flag t := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun q hq => (h2 q hq).symm, fun hq => (h3 hq).symm⟩
  rw [h1]

theorem Thread.SameClean.const {reg : GReg → Nat} {flag : Nat} {t u : Thread} (h : t.SameClean reg flag u) (d : GReg)
    (v : Nat) : (t.set d v).next.SameClean (fun q => if q = d then 0 else reg q) flag (u.set d v).next := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun q hq => ?_, h3⟩
  · rw [h1]
    rfl
  · change (if q = d then word v else t.reg q) = if q = d then word v else u.reg q
    by_cases hd : q = d
    · rw [if_pos hd, if_pos hd]
    · rw [if_neg hd, if_neg hd]
      exact h2 q (by simpa only [if_neg hd] using hq)

theorem Thread.SameClean.cmp {reg : GReg → Nat} {flag : Nat} {t u : Thread} (h : t.SameClean reg flag u) {a b : GReg}
    (ha : reg a &&& (1 <<< 64) = 0) (hb : reg b &&& (1 <<< 64) = 0) :
    ({ t.next with flags := cmpFlags (t.reg a) (t.reg b) } : Thread).SameClean reg 0
      { u.next with flags := cmpFlags (u.reg a) (u.reg b) } := by
  obtain ⟨h1, h2, -⟩ := h
  refine ⟨?_, h2, fun _ => ?_⟩
  · rw [h1]
    rfl
  · change cmpFlags (t.reg a) (t.reg b) = cmpFlags (u.reg a) (u.reg b)
    rw [h2 a ha, h2 b hb]

variable {img : SImage} {hw : SHw} {samp : Option Nat → Src → Option Nat} {start : Nat}

/-- From where the text clears first, a transient run shows the same from every thread that differs in leftovers
    alone. -/
theorem SImage.ClearsFirst.transient {reg : GReg → Nat} {flag rip : Nat} (h : img.ClearsFirst reg flag rip)
    (hs : hw.specFollowsCode = true ∧ hw.rsbSafe = true ∧ hw.bhiSafe = true) :
    ∀ {t u : Thread} {m : Bytes} {sc : List SpecStep} {obs : List (Nat × Nat × Nat)}, t.rip = rip →
      t.SameClean reg flag u → Transient img.code hw samp start t m sc obs →
      Transient img.code hw samp start u m sc obs := by
  have hred : ¬ (hw.specFollowsCode = false ∨ hw.rsbSafe = false ∨ hw.bhiSafe = false) := by
    rw [hs.1, hs.2.1, hs.2.2]
    rintro (h | h | h) <;> cases h
  induction h with
  | clean h1 h2 =>
    rintro t u m sc obs - ⟨h3, h4, h5⟩ ht
    have : t = u := by
      rw [h3, ← funext fun q => h4 q (h1 q), ← h5 h2]
    exact this ▸ ht
  | @const reg flag rip v d hi _ ih =>
    rintro t u m sc obs rfl hc ht
    have hu : u.rip = t.rip := by rw [hc.1]
    have hiu : img.code u.rip = some (.movRI d v) := by rw [hu]; exact hi
    cases ht with
    | stop => exact .stop _ _
    | exec h1 h2 h3 h4 h5 h6 h7 =>
      cases Option.some.inj (h1.symm.trans hi)
      cases h5
      exact .exec hiu h2 h3 h4 (.movRI d v) h6 (ih rfl (hc.const d v) h7)
    | redirect h1 => exact (hred h1).elim
    | squash hn =>
      refine .squash fun hf => hn ?_
      cases ‹SpecStep› with
      | exec w =>
        obtain ⟨i, t', m', h1, h2, h3, h4, h5, h6⟩ := hf
        cases Option.some.inj (h1.symm.trans hiu)
        cases h5
        exact ⟨_, _, _, hi, h2, h3, h4, .movRI d v, h6⟩
      | redirect => exact (hred hf).elim
      | sls => obtain ⟨_, h1⟩ := hf; cases h1.symm.trans hiu
      | branch => obtain ⟨_, _, h1, -⟩ := hf; cases h1.symm.trans hiu
      | bypass => obtain ⟨_, _, _, h1, -⟩ := hf; cases h1.symm.trans hiu
      | skip | pastCall => cases Eq.trans (Eq.symm hf) hiu
      | sample =>
        rcases hf with ⟨_, _, _, h1, -⟩ | ⟨_, _, _, h1 | h1, -⟩ <;> cases h1.symm.trans hiu
      | xchg | cmpxchg => obtain ⟨_, _, h1, -⟩ := hf; cases h1.symm.trans hiu
      | clflush => obtain ⟨_, h1, -⟩ := hf; cases h1.symm.trans hiu
      | divFault => obtain ⟨_, _, _, h1, -⟩ := hf; cases h1.symm.trans hiu
    | bypass _ _ h1 | sls h1 | branch h1 | skip h1 | sample _ _ h1 | xchgBuf h1 | cmpxchgBuf h1 | clflush h1
    | divFault _ _ _ _ h1 | pastCall h1 | xchgSample _ _ h1 | cmpxchgSample _ _ h1 => cases h1.symm.trans hi
  | @cmp reg flag rip a b hi ha hb _ ih =>
    rintro t u m sc obs rfl hc ht
    have hu : u.rip = t.rip := by rw [hc.1]
    have hiu : img.code u.rip = some (.cmp a b) := by rw [hu]; exact hi
    cases ht with
    | stop => exact .stop _ _
    | exec h1 h2 h3 h4 h5 h6 h7 =>
      cases Option.some.inj (h1.symm.trans hi)
      cases h5
      have hm : (SInstr.cmp a b).micro t m = (SInstr.cmp a b).micro u m := by
        change [(2, t.reg a, t.reg b)] = [(2, u.reg a, u.reg b)]
        rw [hc.2.1 a ha, hc.2.1 b hb]
      rw [hm]
      exact .exec hiu h2 h3 h4 (.cmp a b) h6 (ih rfl (hc.cmp ha hb) h7)
    | redirect h1 => exact (hred h1).elim
    | squash hn =>
      refine .squash fun hf => hn ?_
      cases ‹SpecStep› with
      | exec w =>
        obtain ⟨i, t', m', h1, h2, h3, h4, h5, h6⟩ := hf
        cases Option.some.inj (h1.symm.trans hiu)
        cases h5
        exact ⟨_, _, _, hi, h2, h3, h4, .cmp a b, h6⟩
      | redirect => exact (hred hf).elim
      | sls => obtain ⟨_, h1⟩ := hf; cases h1.symm.trans hiu
      | branch => obtain ⟨_, _, h1, -⟩ := hf; cases h1.symm.trans hiu
      | bypass => obtain ⟨_, _, _, h1, -⟩ := hf; cases h1.symm.trans hiu
      | skip | pastCall => cases Eq.trans (Eq.symm hf) hiu
      | sample =>
        rcases hf with ⟨_, _, _, h1, -⟩ | ⟨_, _, _, h1 | h1, -⟩ <;> cases h1.symm.trans hiu
      | xchg | cmpxchg => obtain ⟨_, _, h1, -⟩ := hf; cases h1.symm.trans hiu
      | clflush => obtain ⟨_, h1, -⟩ := hf; cases h1.symm.trans hiu
      | divFault => obtain ⟨_, _, _, h1, -⟩ := hf; cases h1.symm.trans hiu
    | bypass _ _ h1 | sls h1 | branch h1 | skip h1 | sample _ _ h1 | xchgBuf h1 | cmpxchgBuf h1 | clflush h1
    | divFault _ _ _ _ h1 | pastCall h1 | xchgSample _ _ h1 | cmpxchgSample _ _ h1 => cases h1.symm.trans hi

/-- A transient run that starts anywhere in a run of S shows nothing of a leftover: any other contents of the registers
    and flags that still hold one show the same. -/
theorem NoDownFlow.transient_leftover {tr : STrace} (h : NoDownFlow tr img)
    (hs : hw.specFollowsCode = true ∧ hw.rsbSafe = true ∧ hw.bhiSafe = true) {i k : Nat} {t u : Thread}
    (ht : tr.threadAt i k = some t) (hu : t.SameClean ((tr.taint img i).reg k) ((tr.taint img i).flag k) u) {m : Bytes}
    {sc : List SpecStep} {obs : List (Nat × Nat × Nat)} (hr : Transient img.code hw samp start t m sc obs) :
    Transient img.code hw samp start u m sc obs :=
  (h.2.1 i k t ht).transient hs rfl hu hr

/-- A transient run through a keyed hash shows nothing of what the hash leaves of the key in `rcx`, `r11` and the
    flags: it goes on the same for every word `w` that stands there. -/
theorem NoDownFlow.transient_past_mac {tr : STrace} (h : NoDownFlow tr img)
    (hs : hw.specFollowsCode = true ∧ hw.rsbSafe = true ∧ hw.bhiSafe = true) {t : Thread} {d kr a : GReg}
    (hm : img.code t.rip = some (.mac d kr a)) (w w' : Nat × Nat × Flags) {v : Nat} {m : Bytes}
    {sc : List SpecStep} {obs : List (Nat × Nat × Nat)}
    (hr : Transient img.code hw samp start (t.afterRow w d v) m sc obs) :
    Transient img.code hw samp start (t.afterRow w' d v) m sc obs := by
  have hc : (t.afterRow w d v).SameClean (fun q => if q ≠ d ∧ (q = .rcx ∨ q = .r11) then 1 <<< 64 else 0) (1 <<< 64)
      (t.afterRow w' d v) := by
    refine ⟨rfl, fun q hq => ?_, fun hf => (leftover_ne hf).elim⟩
    change (if q = d then word v else if q = .r11 then word w.2.1 else if q = .rcx then word w.1 else t.reg q) =
      if q = d then word v else if q = .r11 then word w'.2.1 else if q = .rcx then word w'.1 else t.reg q
    by_cases hd : q = d
    · rw [if_pos hd, if_pos hd]
    · by_cases h2 : q = .rcx ∨ q = .r11
      · exact (leftover_ne (by simpa only [ne_eq, hd, not_false_eq_true, true_and, h2, if_true] using hq)).elim
      · rw [if_neg hd, if_neg hd, if_neg fun h => h2 (Or.inr h), if_neg fun h => h2 (Or.inr h),
          if_neg fun h => h2 (Or.inl h), if_neg fun h => h2 (Or.inl h)]
  exact (h.2.2 t.rip d kr a hm).transient hs rfl hc hr

end Gabbro.Core.S
