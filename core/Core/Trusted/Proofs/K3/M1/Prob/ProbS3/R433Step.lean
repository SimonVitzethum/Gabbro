module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS3.R433
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.StepClass

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The reachable-state invariant of `r433` on S (assignment K3-W9, for NV:433) and
  its preservation: only thread `0`, at an address of `r433Template`, with `rdi`
  set from address `1`, `rax` the question register at address `2` and the exit
  number at address `4`.
-/

/-- The reachable-state invariant of `r433` on S. -/
def r433Inv (s : S.SState) : Prop :=
  (∀ j, j ≠ 0 → s.threads j = none) ∧ (∃ t, s.threads 0 = some t) ∧
  (∀ t, s.threads 0 = some t →
    t.entry = 0 ∧ t.buf = [] ∧ t.rip ≤ 5 ∧
    (t.blocked = true → t.rip = 2) ∧
    (t.done = true → t.rip = 5) ∧
    (t.rip = 5 → t.done = true) ∧
    (1 ≤ t.rip → t.reg .rdi = 0) ∧
    (t.rip = 2 → t.reg .rax = 0) ∧
    (t.rip = 4 → t.reg .rax = 4)) ∧
  s.stopping = []

/-- The start state satisfies the invariant of `r433`. -/
theorem r433Inv_start (os : S.Os) : r433Inv (S.SState.start os) := by
  refine ⟨fun j hj => ?_, ⟨S.Thread.start os.startRegs os.startFlags, rfl⟩, fun t ht => ?_,
    rfl⟩
  · show (if j = 0 then some (S.Thread.start os.startRegs os.startFlags) else none) = none
    rw [if_neg hj]
  · have ht0 : t = S.Thread.start os.startRegs os.startFlags := by
      injection ht with h'
      exact h'.symm
    subst ht0
    have hrip0 : (S.Thread.start os.startRegs os.startFlags).rip = 0 := rfl
    refine ⟨rfl, rfl, Nat.zero_le 5, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hb; cases hb
    · intro hd; cases hd
    · intro hr; rw [hrip0] at hr; exact absurd hr (by decide)
    · intro hr; rw [hrip0] at hr; exact absurd hr (by decide)
    · intro hr; rw [hrip0] at hr; exact absurd hr (by decide)
    · intro hr; rw [hrip0] at hr; exact absurd hr (by decide)

/-- One step of the image of `r433` from a state satisfying the invariant keeps it. -/
theorem r433Inv_step {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms r433 = [r433]) (ht : M.srules.template r433 = r433Template)
    (hos0 : S.OsOk (M.scontract r433) os) (hhw : M.hwOkS r433 hw)
    {s s' : S.SState} {e : S.SEv} (hinv : r433Inv s)
    (hstep : S.SStep (M.simage r433).code os hw s e s') : r433Inv s' := by
  have hinv0 : r433Inv s := hinv
  obtain ⟨honly, ⟨t, ht0⟩, hinvt, hstopping⟩ := hinv
  obtain ⟨hentry, hbuf, hrip5, hblockedc, hdonec, hrip5donec, hrdi, hrax2c, hrax4c⟩ := hinvt t ht0
  have hos : S.OsOk S.genericContract os :=
    osOk_generic_of_scontract r433_text.2.2.1 r433_text.2.2.2.2 hos0
  have hio : (M.simage r433).io = S.genericContract.io :=
    (scontract_generic (M := M) r433_text.2.2.1 r433_text.2.2.2.2).1
  have hrowsS : M.rowsOfS r433 = [7, 3] := by
    simp only [CodeModel.rowsOfS, r433_rowsOf hE]
  have hcpu : hw.cpuFaults = false :=
    (hwOkS_facts (M := M) (p := r433)
      (by rw [hrowsS]; exact List.mem_cons_self)
      (by rw [hrowsS]; exact List.mem_cons_of_mem _ List.mem_cons_self) hhw).1
  by_cases hrip5eq : t.rip = 5
  · have hdonetrue : t.done = true := hrip5donec hrip5eq
    cases hstep with
    | exec hk hd hb hcode henc hexec' hbl hmf hsp _ =>
        rename_i k tt t' i m' _
        by_cases hk0 : k = 0
        · subst hk0
          rw [ht0] at hk
          cases hk
          exact absurd hd (by rw [hdonetrue]; decide)
        · rw [honly k hk0] at hk
          cases hk
    | drain hk hbufk =>
        rename_i k tt p rest
        by_cases hk0 : k = 0
        · subst hk0
          rw [ht0] at hk
          have htt : t = tt := Option.some.inj hk
          subst htt
          rw [hbuf] at hbufk
          cases hbufk
        · rw [honly k hk0] at hk
          cases hk
    | call hk hd hcodei hstops hspawn hbuflim hblocks hrbound hbytes hans _ =>
        rename_i k r tt ps _
        by_cases hk0 : k = 0
        · subst hk0
          rw [ht0] at hk
          have htt : t = tt := Option.some.inj hk
          subst htt
          exact absurd hd (by rw [hdonetrue]; decide)
        · rw [honly k hk0] at hk
          cases hk
    | flush hk hd hb hcodei henc _ =>
        rename_i k tt o _
        by_cases hk0 : k = 0
        · subst hk0
          rw [ht0] at hk
          cases hk
          exact absurd hd (by rw [hdonetrue]; decide)
        · rw [honly k hk0] at hk
          cases hk
    | evict => exact ⟨honly, ⟨t, ht0⟩, hinvt, hstopping⟩
    | crash _ =>
        refine ⟨fun j hj => ?_, ⟨S.Thread.start (os.restartRegs (s.starts + 1))
          (os.restartFlags (s.starts + 1)), rfl⟩, fun tt htt => ?_, rfl⟩
        · show (if j = 0 then some (S.Thread.start (os.restartRegs (s.starts + 1))
            (os.restartFlags (s.starts + 1))) else none) = none
          rw [if_neg hj]
        · have htt2 : tt = S.Thread.start (os.restartRegs (s.starts + 1))
              (os.restartFlags (s.starts + 1)) := by
            injection htt with h'
            exact h'.symm
          subst htt2
          have hrip0 : (S.Thread.start (os.restartRegs (s.starts + 1))
              (os.restartFlags (s.starts + 1))).rip = 0 := rfl
          refine ⟨rfl, rfl, Nat.zero_le 5, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro hb; cases hb
          · intro hd; cases hd
          · intro hr; rw [hrip0] at hr; exact absurd hr (by decide)
          · intro hr; rw [hrip0] at hr; exact absurd hr (by decide)
          · intro hr; rw [hrip0] at hr; exact absurd hr (by decide)
          · intro hr; rw [hrip0] at hr; exact absurd hr (by decide)
    | fault h1 h2 => exact ⟨honly, ⟨t, ht0⟩, hinvt, hstopping⟩
    | glitch hgl hv hk hd hb _ =>
        rename_i k tt r v _
        by_cases hk0 : k = 0
        · subst hk0
          rw [ht0] at hk
          cases hk
          exact absurd hd (by rw [hdonetrue]; decide)
        · rw [honly k hk0] at hk
          cases hk
    | spec hk hd hb htrans _ =>
        rename_i k tt sc obs _
        by_cases hk0 : k = 0
        · subst hk0
          rw [ht0] at hk
          have htt : t = tt := Option.some.inj hk
          subst htt
          exact absurd hd (by rw [hdonetrue]; decide)
        · rw [honly k hk0] at hk
          cases hk
    | outside hvlt => exact ⟨honly, ⟨t, ht0⟩, hinvt, hstopping⟩
    | outsideRead => exact hinv0
    | sampled h1 h2 h3 h4 => exact hinv0
    | trap hk hd hb hcodei hnd _ =>
        rename_i k tt rdiv _
        by_cases hk0 : k = 0
        · subst hk0
          rw [ht0] at hk
          cases hk
          exact absurd hd (by rw [hdonetrue]; decide)
        · rw [honly k hk0] at hk
          cases hk
    | flushDone hmem => exact ⟨honly, ⟨t, ht0⟩, hinvt, hstopping⟩
    | wait hk hd hcodei hblocks hb _ =>
        rename_i k tt _
        by_cases hk0 : k = 0
        · subst hk0
          rw [ht0] at hk
          have htt : t = tt := Option.some.inj hk
          subst htt
          exact absurd hd (by rw [hdonetrue]; decide)
        · rw [honly k hk0] at hk
          cases hk
    | splitTrap hk hd hb henc hsplit hcodei hlt _ =>
        rename_i k tt o rreg _
        by_cases hk0 : k = 0
        · subst hk0
          rw [ht0] at hk
          cases hk
          exact absurd hd (by rw [hdonetrue]; decide)
        · rw [honly k hk0] at hk
          cases hk
    | outsideOffer hk hd hcodei hblocks _ =>
        rename_i k tt
        by_cases hk0 : k = 0
        · subst hk0
          rw [ht0] at hk
          have htt : t = tt := Option.some.inj hk
          subst htt
          exact absurd hd (by rw [hdonetrue]; decide)
        · rw [honly k hk0] at hk
          cases hk
    | udTrap hk hd hb hbad _ =>
        rename_i k tt _
        by_cases hk0 : k = 0
        · subst hk0
          rw [ht0] at hk
          cases hk
          exact absurd hd (by rw [hdonetrue]; decide)
        · rw [honly k hk0] at hk
          cases hk
    | stopNow _ _ hstopin _ =>
        rw [hstopping] at hstopin
        exact absurd hstopin List.not_mem_nil
  ·
    have hcoderip : ∃ i, (M.simage r433).code t.rip = some i := by
      have hlt : t.rip < r433Template.length := by
        rw [r433Template_length]; omega
      exact ⟨(r433Template[t.rip]'hlt).1, by
        rw [r433_image_code hf ht]
        simp only [List.getElem?_eq_getElem hlt, Option.map_some]⟩
    have hsys : (M.simage r433).code t.rip = some .syscall →
        t.reg .rax = 0 ∨ t.reg .rax = 1 ∨ t.reg .rax = 4 := by
      intro hc
      have hripdisj : t.rip = 0 ∨ t.rip = 1 ∨ t.rip = 2 ∨ t.rip = 3 ∨ t.rip = 4 ∨ t.rip = 5 := by
        omega
      rcases hripdisj with h | h | h | h | h | h <;>
        rw [r433_code_table hf ht, h] at hc <;> try simp only [↓reduceIte, Option.some.injEq] at hc
      · cases hc
      · cases hc
      · exact Or.inl (hrax2c h)
      · cases hc
      · exact Or.inr (Or.inr (hrax4c h))
      · cases hc
    have hdonef_of : ∀ {c : Nat}, t.rip ≠ 5 → t.done = false := by
      intro c hc
      cases hd : t.done with
      | false => rfl
      | true => exact absurd (hdonec hd) hc
    obtain ⟨t', ht'0, honly', hbuf', hentry', hclass, hstop'⟩ :=
      step_class (r433_image_code hf ht) r433Template_kind hos hio hcpu honly ht0 hstopping
        hbuf hcoderip hsys hstep
    refine ⟨honly', ⟨t', ht'0⟩, fun tt htt => ?_, hstop'⟩
    rw [ht'0] at htt
    cases htt
    rcases hclass with ⟨i, t'', he, hcodei, hexec, ⟨rfl, _, _⟩⟩ |
      ⟨r, he, hcodei, hrip', hdone', hblocked', hrax', hregq, hflags', hrlt⟩ |
      ⟨he, hcodei, hrax0step, hblocked', hrip', hreg', hflags', hdone'⟩ |
      ⟨he, rfl⟩ | ⟨rfl, hthreads⟩
    · have hdonex0 : t.done = false := by
        cases hstep with
        | exec hk hd hb hcode henc hexec' hbl hmf hsp _ =>
            rename_i k tt t' i m' _
            by_cases hk0 : k = 0
            · subst hk0
              rw [ht0] at hk
              cases hk
              exact hd
            · rw [honly k hk0] at hk
              cases hk
        | drain => injection he
        | call => injection he
        | flush => injection he
        | evict => injection he
        | crash => injection he
        | fault => injection he
        | glitch => injection he
        | spec => injection he
        | outside => injection he
        | outsideRead => injection he
        | sampled => injection he
        | trap => injection he
        | flushDone => injection he
        | wait => injection he
        | splitTrap => injection he
        | outsideOffer => injection he
        | udTrap => injection he
        | stopNow => injection he
      have hcases : t.rip = 0 ∨ t.rip = 1 ∨ t.rip = 2 ∨ t.rip = 3 ∨ t.rip = 4 ∨ t.rip = 5 := by
        omega
      rcases hcases with h | h | h | h | h | h
      · have hi : i = .movRI .rdi 0 := by
          have hc : (M.simage r433).code t.rip = some (.movRI .rdi 0) := by
            rw [r433_code_table hf ht, h]; rfl
          rw [hc] at hcodei
          simp only [Option.some.injEq] at hcodei
          exact hcodei.symm
        subst hi
        cases hexec
        have hrip'' : ((t.set .rdi 0).next).rip = t.rip + 1 := rfl
        have hreg : ∀ q, ((t.set .rdi 0).next).reg q =
            (if q = .rdi then S.word 0 else t.reg q) := fun q => rfl
        refine ⟨hentry, hbuf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hrip'', h]; decide
        · intro hb
          exact absurd (hblockedc hb) (by rw [h]; decide)
        · intro hd
          exact absurd (hdonec hd) (by rw [h]; decide)
        · intro hr; rw [hrip''] at hr; exact absurd hr (by rw [h]; decide)
        · intro _
          rw [hreg .rdi, if_pos rfl]; rfl
        · intro hr; rw [hrip''] at hr; exact absurd hr (by rw [h]; decide)
        · intro hr; rw [hrip''] at hr; exact absurd hr (by rw [h]; decide)
      · have hi : i = .movRI .rax 0 := by
          have hc : (M.simage r433).code t.rip = some (.movRI .rax 0) := by
            rw [r433_code_table hf ht, h]; rfl
          rw [hc] at hcodei
          simp only [Option.some.injEq] at hcodei
          exact hcodei.symm
        subst hi
        cases hexec
        have hrip'' : ((t.set .rax 0).next).rip = t.rip + 1 := rfl
        have hreg : ∀ q, ((t.set .rax 0).next).reg q =
            (if q = .rax then S.word 0 else t.reg q) := fun q => rfl
        refine ⟨hentry, hbuf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hrip'', h]; decide
        · intro hb
          exact absurd (hblockedc hb) (by rw [h]; decide)
        · intro hd
          exact absurd (hdonec hd) (by rw [h]; decide)
        · intro hr; rw [hrip''] at hr; exact absurd hr (by rw [h]; decide)
        · intro _
          rw [hreg .rdi, if_neg (fun hh => by cases hh)]
          exact hrdi (by omega)
        · intro _
          rw [hreg .rax, if_pos rfl]
          rfl
        · intro hr; rw [hrip''] at hr; exact absurd hr (by rw [h]; decide)
      · have hi : i = .syscall := by
          have hc : (M.simage r433).code t.rip = some .syscall := by
            rw [r433_code_table hf ht, h]; rfl
          rw [hc] at hcodei
          simp only [Option.some.injEq] at hcodei
          exact hcodei.symm
        subst hi
        cases hexec
      · have hi : i = .movRI .rax 4 := by
          have hc : (M.simage r433).code t.rip = some (.movRI .rax 4) := by
            rw [r433_code_table hf ht, h]; rfl
          rw [hc] at hcodei
          simp only [Option.some.injEq] at hcodei
          exact hcodei.symm
        subst hi
        cases hexec
        have hrip'' : ((t.set .rax 4).next).rip = t.rip + 1 := rfl
        have hreg : ∀ q, ((t.set .rax 4).next).reg q =
            (if q = .rax then S.word 4 else t.reg q) := fun q => rfl
        refine ⟨hentry, hbuf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hrip'', h]; decide
        · intro hb
          exact absurd (hblockedc hb) (by rw [h]; decide)
        · intro hd
          exact absurd (hdonec hd) (by rw [h]; decide)
        · intro hr; rw [hrip''] at hr; exact absurd hr (by rw [h]; decide)
        · intro _
          rw [hreg .rdi, if_neg (fun hh => by cases hh)]
          exact hrdi (by rw [h]; exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl 1)))
        · intro hr; rw [hrip''] at hr; exact absurd hr (by rw [h]; decide)
        · intro _
          rw [hreg .rax, if_pos rfl]
          rfl
      · have hi : i = .syscall := by
          have hc : (M.simage r433).code t.rip = some .syscall := by
            rw [r433_code_table hf ht, h]; rfl
          rw [hc] at hcodei
          simp only [Option.some.injEq] at hcodei
          exact hcodei.symm
        subst hi
        cases hexec
      · rw [r433_code_table hf ht, h] at hcodei
        cases hcodei
    · rcases hentry' with hentry'' | hcrash
      · have hrip24 : t.rip = 2 ∨ t.rip = 4 := by
          have hcases : t.rip = 0 ∨ t.rip = 1 ∨ t.rip = 2 ∨ t.rip = 3 ∨ t.rip = 4 ∨
              t.rip = 5 := by omega
          rcases hcases with h | h | h | h | h | h
          · have hc : (M.simage r433).code t.rip = some (.movRI .rdi 0) := by
              rw [r433_code_table hf ht, h]; rfl
            rw [hc] at hcodei
            injection hcodei with h1
            injection h1
          · have hc : (M.simage r433).code t.rip = some (.movRI .rax 0) := by
              rw [r433_code_table hf ht, h]; rfl
            rw [hc] at hcodei
            injection hcodei with h1
            injection h1
          · exact Or.inl h
          · have hc : (M.simage r433).code t.rip = some (.movRI .rax 4) := by
              rw [r433_code_table hf ht, h]; rfl
            rw [hc] at hcodei
            injection hcodei with h1
            injection h1
          · exact Or.inr h
          · have hc : (M.simage r433).code t.rip = none := by
              rw [r433_code_table hf ht, h]; rfl
            rw [hc] at hcodei
            cases hcodei
        rcases hrip24 with hrip2 | hrip4
        · have hrip2' : t.rip = 2 := hrip2
          have hrax0 : t.reg .rax = 0 := hrax2c hrip2'
          refine ⟨?_, hbuf', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hentry'']; exact hentry
          · rw [hrip', hrip2]; decide
          · intro hb
            rw [hblocked'] at hb
            cases hb
          · intro hd
            rw [hdone'] at hd
            rw [hrax0] at hd
            exact absurd hd (by decide)
          · intro hr; rw [hrip', hrip2] at hr; exact absurd hr (by decide)
          · intro _
            rw [hregq .rdi (by intro hh; cases hh) (by intro hh; cases hh) (by intro hh; cases hh),
              hrdi (by rw [hrip2]; exact Nat.le_succ_of_le (Nat.le_refl 1))]
            exact word_zero
          · intro hr; rw [hrip', hrip2] at hr; exact absurd hr (by decide)
          · intro hr; rw [hrip', hrip2] at hr; exact absurd hr (by decide)
        · have hrax4 : t.reg .rax = 4 := hrax4c hrip4
          refine ⟨?_, hbuf', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hentry'']; exact hentry
          · rw [hrip', hrip4]
          · intro hb
            rw [hblocked'] at hb
            cases hb
          · intro _
            rw [hrip', hrip4]
          · intro _
            rw [hdone', hrax4]
            decide
          · intro _
            rw [hregq .rdi (by intro hh; cases hh) (by intro hh; cases hh) (by intro hh; cases hh),
              hrdi (by rw [hrip4]; decide)]
            exact word_zero
          · intro hr; rw [hrip', hrip4] at hr; exact absurd hr (by decide)
          · intro hr; rw [hrip', hrip4] at hr; exact absurd hr (by decide)
      · rw [hcrash] at he
        cases he
    · rcases hentry' with hentry'' | hcrash
      · have hrip2 : t.rip = 2 := by
          have hcases : t.rip = 0 ∨ t.rip = 1 ∨ t.rip = 2 ∨ t.rip = 3 ∨ t.rip = 4 ∨
              t.rip = 5 := by omega
          rcases hcases with h | h | h | h | h | h <;>
            rw [r433_code_table hf ht, h] at hcodei
          · simp only [↓reduceIte, Option.some.injEq] at hcodei
            cases hcodei
          · simp only [↓reduceIte, Option.some.injEq] at hcodei
            cases hcodei
          · exact h
          · simp only [↓reduceIte, Option.some.injEq] at hcodei
            cases hcodei
          · exact absurd (hrax0step.symm.trans (hrax4c h)) (by decide)
          · cases hcodei
        refine ⟨?_, hbuf', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hentry'']; exact hentry
        · rw [hrip', hrip2]; decide
        · intro _
          rw [hrip']; exact hrip2
        · intro hd
          rw [hdone'] at hd
          exact absurd (hdonec hd) (by rw [hrip2]; decide)
        · intro hr; rw [hrip'] at hr; exact absurd (hrip2.symm.trans hr) (by decide)
        · intro _
          rw [hreg']
          exact hrdi (by rw [hrip2]; exact Nat.le_succ_of_le (Nat.le_refl 1))
        · intro _
          rw [hreg']
          exact hrax0step
        · intro hr; rw [hrip', hrip2] at hr; exact absurd hr (by decide)
      · rw [hcrash] at he
        cases he
    · have hrip0 : (S.Thread.start (os.restartRegs (s.starts + 1))
          (os.restartFlags (s.starts + 1))).rip = 0 := rfl
      refine ⟨rfl, rfl, Nat.zero_le 5, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hb; cases hb
      · intro hd; cases hd
      · intro hr; rw [hrip0] at hr; exact absurd hr (by decide)
      · intro hr; rw [hrip0] at hr; exact absurd hr (by decide)
      · intro hr; rw [hrip0] at hr; exact absurd hr (by decide)
      · intro hr; rw [hrip0] at hr; exact absurd hr (by decide)
    · have ht0s : s.threads 0 = some t' := by
        rw [← hthreads]
        exact ht'0
      exact hinvt t' ht0s

end Gabbro.Core.Goal.M1
