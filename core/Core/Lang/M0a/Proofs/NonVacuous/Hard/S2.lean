module

public import Core.Lang.M0a.Proofs.NonVacuous.Hard.S
public import Core.Lang.M0a.Proofs.Image.Conjuncts

/-
  Runs of machine S in which a fault of the hardware, a reset, a signal or a bad address meets an instruction of a
  program: the instruction pointer of its first thread is set to an address where the image reads memory or calls.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- The image of a program of one context, address by address. -/
theorem Prog.Lone.code_at {p : Prog} (hp : p.Lone) (a : Nat) :
    (stage.simage p.text).code a = (p.code.fullImage[a]?).map Prod.fst := by
  exact (congrFun (image_code srules p.text _ _) a).trans (by rw [hp.code_text])

/-- The instruction reads memory at an address the processor can encode. -/
def loads : S.SInstr → Bool
  | .load _ o => o.encodable
  | _ => false

/-- The program that fills an array reads memory at address `30`. -/
theorem filler_loads : ∃ d o, (stage.simage Prog.filler.text).code 30 = some (.load d o) ∧ o.encodable = true := by
  rw [Prog.filler_ok.code_at]
  have h : ((Prog.filler.code.fullImage[30]?).map Prod.fst).elim false loads = true := rfl
  cases hi : (Prog.filler.code.fullImage[30]?).map Prod.fst with
  | none => rw [hi] at h; cases h
  | some i =>
    rw [hi] at h
    cases i <;> first | exact ⟨_, _, rfl, h⟩ | cases h

/-- The program that asks calls the host at address `26`. -/
theorem asker_calls : (stage.simage Prog.asker.text).code 26 = some .syscall := by
  rw [Prog.asker_ok.code_at]
  rfl

/-- The flags of a start. -/
def flat : S.Flags := ⟨false, false, false, false, false, false⟩

/-- The first thread runs in the state, at address `a`; nothing is mapped and nothing is stopped. -/
structure Up (s : S.SState) (t : S.Thread) (a : Nat) : Prop where
  first : s.threads 0 = some t
  runs : t.done = false
  awake : t.blocked = false
  place : t.rip = a
  quiet : s.stopping = []
  bare : s.mapped = []

section up

variable {img : S.SImage} {os : S.Os} {s : S.SState} {t : S.Thread} {a : Nat}

theorem Up.calm (U : Up s t a) : 0 ∉ s.stopping.map Prod.fst := by
  rw [U.quiet]
  exact List.not_mem_nil

theorem up_start : Up (S.SState.start S.genericOs) (S.Thread.start S.genericOs.startRegs S.genericOs.startFlags) 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Up.reset (U : Up s t a) : ∃ s', S.SStep img.code os S.shwZero s (.resetDev 0) s' ∧ Up s' t.reset t.entry.1 :=
  ⟨_, .resetDev rfl U.first, rfl, rfl, rfl, rfl, U.quiet, U.bare⟩

theorem Up.glitch (U : Up s t a) (r : S.GReg) {v : Nat} (hv : v < 2 ^ 64) :
    ∃ s', S.SStep img.code os S.shwZero s (.glitch 0 r v) s' ∧ Up s' (t.set r v) a :=
  ⟨_, .glitch (.inr rfl) hv U.first U.runs U.awake U.calm, rfl, U.runs, U.awake, U.place, U.quiet, U.bare⟩

theorem Up.skip (U : Up s t a) (r : S.GReg) {v b : Nat} (hv : v < 2 ^ 64) (hb : b < 2 ^ 64) :
    ∃ s', S.SStep img.code os S.shwZero s (.glitchPc 0 r v b flat) s' ∧
      Up s' { t.set r v with rip := b, flags := flat } b :=
  ⟨_, .glitchPc (.inr rfl) hv hb U.first U.runs U.awake U.calm, rfl, U.runs, U.awake, rfl, U.quiet, U.bare⟩

theorem Up.load (U : Up s t a) {d : S.GReg} {o : S.Mem} (hc : img.code a = some (.load d o))
    (he : o.encodable = true) : ∃ s', S.SStep img.code os S.shwZero s (.exec 0 a) s' := by
  obtain rfl := U.place
  exact ⟨_, .exec U.first U.runs U.awake hc he (.load d o) (fun _ h => nomatch h) (fun h => nomatch h)
    (fun _ _ _ h => nomatch h) U.calm⟩

/-- A signal ends the wait of a thread for an answer. -/
theorem Up.signal (U : Up s t a) (hc : img.code a = some .syscall) (hb : os.blocks (t.reg .rax) t.args = true)
    (hs : os.signals = true) :
    ∃ s' s'', S.SStep img.code os S.shwZero s (.wait 0) s' ∧ S.SStep img.code os S.shwZero s' (.intr 0) s'' := by
  obtain rfl := U.place
  exact ⟨_, _, .wait U.first U.runs hc hb U.awake U.calm,
    .intr (t := { t with blocked := true }) rfl U.runs rfl hc hb hs U.calm⟩

/-- Where nothing is mapped every address is a bad one. -/
theorem Up.bad (U : Up s t a) (b : Nat) : S.badAddr s b := .inr fun ⟨_, _, h, _⟩ => by
  rw [U.bare] at h
  cases h

end up

theorem small_word {n : Nat} (h : n ≤ 63) : n < 2 ^ 64 := Nat.lt_trans (Nat.lt_succ_of_le h) (Nat.lt_two_pow_self)

/-- A run in which the first thread is reset, its address and a register are set by faults, and it reads memory. -/
theorem faulted : ∃ s₀ s₁ s₂ s₃ s₄ d o, ∃ t : S.Thread, S.Runs (stage.simage Prog.filler.text) S.genericOs S.shwZero
      [(s₀, .resetDev 0), (s₁, .glitchPc 0 .rax 0 30 flat), (s₂, .glitch 0 .rax 0), (s₃, .exec 0 30),
        (s₄, .hwFlip 0 0)] ∧
    s₃.threads 0 = some t ∧ (stage.simage Prog.filler.text).code 30 = some (.load d o) := by
  obtain ⟨d, o, hc, he⟩ := filler_loads
  obtain ⟨_, h1, U1⟩ := up_start.reset (img := stage.simage Prog.filler.text) (os := S.genericOs)
  obtain ⟨_, h2, U2⟩ := U1.skip (img := stage.simage Prog.filler.text) (os := S.genericOs) .rax nought_word
    (small_word (n := 30) (Nat.le_of_ble_eq_true rfl))
  obtain ⟨_, h3, U3⟩ := U2.glitch (img := stage.simage Prog.filler.text) (os := S.genericOs) .rax nought_word
  obtain ⟨_, h4⟩ := U3.load (os := S.genericOs) hc he
  exact ⟨_, _, _, _, _, d, o, _, runs_inner (.cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons (.hwFlip (.inl rfl))
    (.nil _)))))) rfl, U3.first, hc⟩

/-- The access of the run is a step of it, and the run is not safe. -/
theorem faulted_ends {s₀ s₁ s₂ s₃ s₄ : S.SState} {d : S.GReg} {o : S.Mem} {t : S.Thread} {a b c : S.SEv}
    (ht : s₃.threads 0 = some t) (hc : (stage.simage Prog.filler.text).code 30 = some (.load d o)) :
    (∃ x, S.STrace.access [(s₀, a), (s₁, b), (s₂, c), (s₃, .exec 0 30), (s₄, .hwFlip 0 0)]
      (stage.simage Prog.filler.text) 3 = some x) ∧
    ¬ S.MemSafe [(s₀, a), (s₁, b), (s₂, c), (s₃, .exec 0 30), (s₄, .hwFlip 0 0)] (stage.simage Prog.filler.text) := by
  refine ⟨Option.isSome_iff_exists.mp ?_, fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 4 _ _ _ rfl⟩
  show ((s₃.threads 0).bind _).isSome = true
  rw [ht, Option.bind_some, hc]
  rfl

theorem hardS_29 : ∃ (p : String) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i : Nat) (st : S.SState) (k : Nat)
    (r : S.GReg) (v : Nat), hw.stableHw = false ∧ hw.cpuFaults = false ∧ S.Runs (stage.simage p) os hw tr ∧
      tr[i]? = some (st, S.SEv.glitch k r v) ∧ (∃ j a, i < j ∧ tr.access (stage.simage p) j = some a) ∧
      ¬ S.MemSafe tr (stage.simage p) := by
  obtain ⟨s₀, s₁, s₂, s₃, s₄, d, o, t, hr, ht, hc⟩ := faulted
  obtain ⟨⟨x, hx⟩, hm⟩ := faulted_ends (a := .resetDev 0) (b := .glitchPc 0 .rax 0 30 flat) (c := .glitch 0 .rax 0)
    (s₀ := s₀) (s₁ := s₁) (s₂ := s₂) (s₄ := s₄) ht hc
  exact ⟨_, _, _, _, 2, _, _, _, _, rfl, rfl, hr, rfl, ⟨3, x, by omega, hx⟩, hm⟩

theorem hardS_30 : ∃ (p : String) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i : Nat) (st : S.SState) (k : Nat),
    hw.noPartialReset = false ∧ S.Runs (stage.simage p) os hw tr ∧ tr[i]? = some (st, S.SEv.resetDev k) ∧
      (∃ j a, i < j ∧ tr.access (stage.simage p) j = some a) := by
  obtain ⟨s₀, s₁, s₂, s₃, s₄, d, o, t, hr, ht, hc⟩ := faulted
  obtain ⟨⟨x, hx⟩, -⟩ := faulted_ends (a := .resetDev 0) (b := .glitchPc 0 .rax 0 30 flat) (c := .glitch 0 .rax 0)
    (s₀ := s₀) (s₁ := s₁) (s₂ := s₂) (s₄ := s₄) ht hc
  exact ⟨_, _, _, _, 0, _, _, rfl, hr, rfl, 3, x, by omega, hx⟩

theorem hardS_skip : ∃ (p : String) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i : Nat) (st : S.SState) (k : Nat)
    (r : S.GReg) (v npc : Nat) (fl : S.Flags), hw.stableHw = false ∧ hw.cpuFaults = false ∧
      S.Runs (stage.simage p) os hw tr ∧ tr[i]? = some (st, S.SEv.glitchPc k r v npc fl) ∧
      (∃ j a, i < j ∧ tr.access (stage.simage p) j = some a) ∧ ¬ S.MemSafe tr (stage.simage p) := by
  obtain ⟨s₀, s₁, s₂, s₃, s₄, d, o, t, hr, ht, hc⟩ := faulted
  obtain ⟨⟨x, hx⟩, hm⟩ := faulted_ends (a := .resetDev 0) (b := .glitchPc 0 .rax 0 30 flat) (c := .glitch 0 .rax 0)
    (s₀ := s₀) (s₁ := s₁) (s₂ := s₂) (s₄ := s₄) ht hc
  exact ⟨_, _, _, _, 1, _, _, _, _, _, _, rfl, rfl, hr, rfl, ⟨3, x, by omega, hx⟩, hm⟩

/-- Nothing is mapped yet, so the access traps. -/
theorem hardS_trap : ∃ (p : String) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i k : Nat) (st : S.SState)
    (t : S.Thread) (o : S.Mem) (d : S.GReg), S.Runs (stage.simage p) os hw tr ∧
      tr[i]? = some (st, S.SEv.trap k) ∧ st.threads k = some t ∧ (stage.simage p).code t.rip = some (.load d o) ∧
      S.badAddr st (t.addr o) ∧ ¬ S.MemSafe tr (stage.simage p) := by
  obtain ⟨d, o, hc, he⟩ := filler_loads
  obtain ⟨_, h1, U⟩ := up_start.skip (img := stage.simage Prog.filler.text) (os := S.genericOs) .rax nought_word
    (small_word (n := 30) (Nat.le_of_ble_eq_true rfl))
  exact ⟨_, _, _, _, 1, 0, _, _, o, d, runs_inner (.cons h1 (.cons (.memTrap U.first U.runs U.awake he
    (.inl ⟨d, hc⟩) (U.bad _) U.calm) (.nil _))) rfl, rfl, U.first, hc, U.bad _,
    fun h => h.2.2.2.2.2.2.2.2.2.2.1 1 _ _ rfl⟩

theorem hardS_signal : ∃ (p : String) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i k : Nat) (st : S.SState),
    os.signals = true ∧ S.Runs (stage.simage p) os hw tr ∧ tr[i]? = some (st, S.SEv.intr k) := by
  obtain ⟨_, h1, U⟩ := up_start.skip (img := stage.simage Prog.asker.text) (os := S.genericOs) .rax nought_word
    (small_word (n := 26) (Nat.le_of_ble_eq_true rfl))
  obtain ⟨_, _, h2, h3⟩ := U.signal asker_calls (os := S.genericOs) rfl rfl
  exact ⟨_, S.genericOs, _, _, 2, 0, _, rfl, runs_inner (.cons h1 (.cons h2 (.cons h3 (.nil _)))) rfl, rfl⟩

/-- A host whose first thread starts with a length in the register of a call's length. -/
def lengthOs : S.Os := { S.genericOs with startRegs := fun q => if q = .r8 then 8 else 0 }

/-- Every contract of the catalogue names the same bytes a call reads. -/
theorem contract_reads (p : String) : (contractOf p).io.reads = S.genericContract.io.reads := by
  unfold contractOf
  match osOfText p with
  | 0 | 1 | _ + 2 => rfl

/-- An output reads the bytes its arguments name. -/
theorem image_reads (p : String) (args : List Nat) :
    (stage.simage p).io.reads 1 args = some (args.getD 3 0, args.getD 4 0) :=
  (congrFun (congrFun (contract_reads p) _) _).trans rfl

/-- An output whose memory is not mapped is answered with the error for a bad address. -/
theorem lengthOs_answers {h : S.HostHist} {n : Nat} {args : List Nat} {view : S.Bytes} (hn : n = 1)
    (hl : args.getD 4 0 = 8) : lengthOs.answer h n args view [] (2 ^ 64 - 14) [] := by
  subst hn
  refine ⟨rfl, ?_⟩
  show 2 ^ 64 - 14 = if S.covered [] (args.getD 3 0) (args.getD 4 0) = true then _ else 2 ^ 64 - 14
  rw [hl, if_neg]
  exact Bool.false_ne_true

/-- A thread asks to send bytes no memory is mapped at. -/
theorem Up.efault {img : S.SImage} {s : S.SState} {t : S.Thread} {a : Nat} (U : Up s t a)
    (hc : img.code a = some .syscall) (hn : t.reg .rax = 1) (hl : t.args.getD 4 0 = 8) :
    ∃ s' args, S.SStep img.code lengthOs S.shwZero s (.call 0 1 args (2 ^ 64 - 14) []) s' ∧ args.getD 4 0 = 8 := by
  obtain rfl := U.place
  have h1 : lengthOs.stops 1 t.args = none := rfl
  have h2 : lengthOs.spawn s.hist 1 t.args = none := rfl
  have h3 : lengthOs.awaits 1 t.args = none := rfl
  have h4 : lengthOs.blocks 1 t.args = false := rfl
  have h := S.SStep.call (code := img.code) (os := lengthOs) (hw := S.shwZero) (r := 2 ^ 64 - 14) (ps := [])
    U.first U.runs hc (by rw [hn, h1]; exact nofun) (by rw [hn, h2]; exact nofun) (fun _ h => nomatch h)
    (by rw [hn, h4]; exact nofun) (Nat.sub_lt nought_word (Nat.succ_pos 13)) (fun _ h => nomatch h)
    (by rw [U.bare]; exact lengthOs_answers hn hl) U.calm (by rw [hn, h3]; exact nofun)
  rw [hn] at h
  exact ⟨_, _, h, hl⟩

theorem hardS_efault : ∃ (p : String) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i k n a len : Nat) (st : S.SState)
    (args : List Nat), S.Runs (stage.simage p) os hw tr ∧
      tr[i]? = some (st, S.SEv.call k n args (2 ^ 64 - 14) []) ∧
      (stage.simage p).io.reads n args = some (a, len) ∧ S.covered st.mapped a len = false := by
  have h0 : Up (S.SState.start lengthOs) (S.Thread.start lengthOs.startRegs lengthOs.startFlags) 0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s, h1, U⟩ := h0.skip (img := stage.simage Prog.asker.text) (os := lengthOs) .rax (v := 1) (b := 26)
    (small_word (Nat.le_of_ble_eq_true rfl)) (small_word (Nat.le_of_ble_eq_true rfl))
  obtain ⟨_, args, h2, hl⟩ := U.efault asker_calls rfl rfl
  have h3 := image_reads Prog.asker.text args
  rw [hl] at h3
  refine ⟨_, _, _, _, 1, 0, _, _, _, _, _, runs_inner (.cons h1 (.cons h2 (.nil _))) rfl, rfl, h3, ?_⟩
  rw [U.bare]
  rfl

end Gabbro.Core.Lang.M0a
