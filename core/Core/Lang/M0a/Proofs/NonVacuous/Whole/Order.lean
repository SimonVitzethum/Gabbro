module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Serial

/-
  A thread stores a word, the environment overwrites it in memory, and the thread reads its own store back from its
  buffer. No run in which every store reaches memory at once shows this: `Stage` follows such a run by the steps of the
  environment and the records that are still to come, and none of its stages is the end (`Stage.never`). This rests on
  faults of the processor, which row 7 excludes: they lead the thread to its store and to its load.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- What the environment does, in order. -/
def pushes : List S.SEv :=
  [.glitch 0 .rax 64, .glitchPc 0 .rcx 1 68 flat, .glitchPc 0 .rcx 1 100 flat, .fault 64 0, .glitchPc 0 .rbp 64 34 flat]

/-- What the store and the load leave. -/
def stores₁ : Rec := (none, 0, [], 0, [])

def loads₁ : Rec := (none, 64, [], 1, [])

/-- The words the thread writes: one on its way, or in memory. -/
def onWay : S.Pending := ⟨64, S.bytesOf 1⟩

/-- Memory is zero but for one byte. -/
def Speck (s : S.SState) : Prop := ∀ x, x ≠ 64 → s.mem x = 0

/-- Where a run with these steps of the environment and these records can stand. -/
inductive Stage (s : S.SState) : List S.SEv → List Rec → Prop
  | begin (t : S.Thread) : One s t → Zeroed s → t.rip = 0 → Stage s pushes [stores₁, loads₁]
  | aimed (t : S.Thread) : One s t → Zeroed s → t.rip = 0 → t.reg .rax = 64 →
      Stage s (pushes.drop 1) [stores₁, loads₁]
  | ready (t : S.Thread) : One s t → Zeroed s → t.rip = 68 → t.reg .rax = 64 → t.reg .rcx = 1 →
      Stage s (pushes.drop 2) [stores₁, loads₁]
  | early (t : S.Thread) (n : Nat) : One s t → Zeroed s → t.rip = 100 → n = 3 ∨ n = 4 →
      Stage s (pushes.drop n) [stores₁, loads₁]
  | lost (t : S.Thread) : One s t → Zeroed s → t.rip = 34 → t.reg .rbp = 64 → Stage s [] [stores₁, loads₁]
  | sent (t : S.Thread) : One s t → (∀ x, s.mem x = 0) → t.buf = [onWay] → t.rip = 69 → Stage s (pushes.drop 2) [loads₁]
  | landed (t : S.Thread) : One s t → t.buf = [] → Speck s → t.rip = 69 → Stage s (pushes.drop 2) [loads₁]
  | away (t : S.Thread) : One s t → t.buf = [] → Speck s → t.rip = 100 → Stage s (pushes.drop 3) [loads₁]
  | bare (t : S.Thread) (E : List S.SEv) : One s t → Zeroed s → (∀ e ∈ E, e ∈ pushes) → Stage s E [loads₁]
  | over (E : List S.SEv) (r : Rec) (R : List Rec) : (∀ j t, s.threads j = some t → t.done = true) →
      (∀ e ∈ E, e ∈ pushes) → Stage s E (r :: R)

section steps

variable {p : String} {s s' : S.SState} {e : S.SEv} {E : List S.SEv} {R : List Rec} {t : S.Thread}

/-- After a trap every thread is done. -/
theorem trapped_done {k : Nat} (h : S.SStep (stage.simage p).code (textHost p) faultHw s (.trap k) s') :
    ∀ j t, s'.threads j = some t → t.done = true := by
  intro j t ht
  cases h <;>
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp ht
    rfl

/-- Where all threads are done they stay so, and leave nothing. -/
theorem over_step (hd : ∀ j t, s.threads j = some t → t.done = true)
    (h : S.SStep (stage.simage p).code (textHost p) faultHw s e s') (hc : e ≠ .crash ∧ e ≠ .crashWarm) :
    (∀ j t, s'.threads j = some t → t.done = true) ∧ recordOf (stage.simage p) 0 (s, e) = none := by
  have no : ∀ {k t} {P : Prop}, s.threads k = some t → t.done = false → P := fun h1 h2 => by
    rw [hd _ _ h1] at h2
    cases h2
  cases h with
  | crash => exact (hc.1 rfl).elim
  | crashWarm => exact (hc.2 rfl).elim
  | exec h1 h2 | call h1 h2 | flush h1 h2 | trap h1 h2 | splitTrap h1 h2 | udTrap h1 h2 | memTrap h1 h2 | wait h1 h2
    | intr h1 h2 | miss h1 h2 | stopNow h1 h2 => exact no h1 h2
  | glitch _ _ h1 h2 | glitchPc _ _ _ h1 h2 => exact no h1 h2
  | resetDev h1 | undWrite h1 | undSet h1 | undRip h1 | undFlagsSet h1 | restore h1 => cases h1
  | drain h1 =>
    refine ⟨fun j t ht => ?_, rfl⟩
    dsimp only at ht
    split at ht
    · cases ht
      have h2 := hd _ _ h1
      exact h2
    · exact hd _ _ ht
  | _ => exact ⟨hd, rfl⟩

/-- A step of the thread executes, traps, or stands at a call or a flush. -/
theorem One.moves (U : One s t) (h : S.SStep (stage.simage p).code (textHost p) faultHw s e s')
    (hm : mover e = some 0) :
    (e = .exec 0 t.rip ∧ ∃ i, (stage.simage p).code t.rip = some i) ∨ (∃ k, e = .trap k) ∨
      (stage.simage p).code t.rip = some .syscall ∨ ∃ o, (stage.simage p).code t.rip = some (.clflush o) := by
  cases h with
  | exec h1 _ _ h2 =>
    obtain ⟨rfl, rfl⟩ := U.at h1
    exact .inl ⟨rfl, _, h2⟩
  | trap | splitTrap | udTrap | memTrap => exact .inr (.inl ⟨_, rfl⟩)
  | call h1 _ h2 | wait h1 _ h2 | miss h1 _ h2 | intr h1 _ _ h2 =>
    obtain ⟨-, rfl⟩ := U.at h1
    exact .inr (.inr (.inl h2))
  | flush h1 _ _ h2 =>
    obtain ⟨-, rfl⟩ := U.at h1
    exact .inr (.inr (.inr ⟨_, h2⟩))
  | _ => cases hm

theorem unmoved_rec {img : S.SImage} (h : mover e = none) : recordOf img 0 (s, e) = none := by
  cases e <;> first | cases h; done | rfl

theorem One.ctx (T : Steered p) (U : One s t) :
    (s.threads 0).bind (fun t => (stage.simage p).decl.ctxOf t.entry) = some 0 := by
  rw [U.first]
  show (stage.simage p).decl.ctxOf t.entry = _
  rw [U.entry]
  exact T.starts

/-- What an instruction without a mark leaves. -/
theorem One.leaves (T : Steered p) (U : One s t) {i : S.SInstr}
    (hc : (KCode.whole.image steerTree)[t.rip]? = some (i, none)) :
    recordOf (stage.simage p) 0 (s, .exec 0 t.rip) = some (none, seenBy t s.mem i) := by
  have h0 := T.at_line hc
  have ho : S.STrace.op [(s, S.SEv.exec 0 t.rip)] (stage.simage p) 0 = none := by
    rw [op_exec (i := 0) rfl U.first, h0.2]
    rfl
  have hx : (stage.simage p).decl.ctxOf t.entry = some 0 := by
    rw [U.entry]
    exact T.starts
  have h1 := record_exec U.first h0.1 hx
  rw [ho] at h1
  exact h1

theorem read_zero {m : S.Bytes} (h : ∀ x, m x = 0) (a : Nat) : S.read64 m a = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
  rw [h, Nat.zero_mod, Nat.zero_mul]

/-- Where memory is zero no step of the thread reads the word. -/
theorem bare_record (U : One s t) (B : Zeroed s) (T : Steered p)
    (h : S.SStep (stage.simage p).code (textHost p) faultHw s e s') :
    recordOf (stage.simage p) 0 (s, e) ≠ some loads₁ := by
  intro hr
  rcases record_other hr with ⟨k, a, rfl⟩ | ⟨k, n, args, a, ps, rfl, h1⟩ | h1
  · have h5 : ∀ {k u} i, s.threads k = some u → (seenBy u s.mem i).2.2.1 = 0 := fun i h1 => by
      unfold seenBy
      split
      · unfold S.Thread.view
        rw [B.buf _ _ h1]
        exact read_zero B.mem _
      · exact read_zero B.mem _
      · rfl
    cases h with
    | exec h1 _ _ h2 =>
      have h3 := record_exec h1 h2 (by rw [(U.at h1).2, U.entry]; exact T.starts)
      rw [hr] at h3
      have h4 := (congrArg (fun r : Rec => r.2.2.2.1) (Option.some.inj h3)).trans (h5 _ h1)
      cases h4
  · cases h
    cases h1
  · exact h1 rfl

theorem exec_inv {code : Nat → Option S.SInstr} {os : S.Os} {hw : S.SHw} {k a : Nat}
    (h : S.SStep code os hw s (.exec k a) s') : ∃ t t' i m, s.threads k = some t ∧ code a = some i ∧
      S.Exec hw s.starts s.mem t i t' m ∧ s'.mem = m ∧ s'.stopping = s.stopping ∧
      s'.threads = fun j => if j = k then some t' else s.threads j := by
  cases h with
  | exec h1 _ _ h2 _ h3 => exact ⟨_, _, _, _, h1, h2, h3, rfl, rfl, rfl⟩

/-- The thread's own step from one of the stages in which its address is known: the program ends, or it executes the
    instruction there. -/
theorem One.acts (T : Steered p) (U : One s t) (h : S.SStep (stage.simage p).code (textHost p) faultHw s e s')
    (hm : mover e = some 0) {i : S.SInstr} (hc : (KCode.whole.image steerTree)[t.rip]? = some (i, none))
    (h1 : i ≠ .syscall) (h2 : ∀ o, i ≠ .clflush o) :
    (∃ k, e = .trap k) ∨ e = .exec 0 t.rip ∧ recordOf (stage.simage p) 0 (s, e) = some (none, seenBy t s.mem i) ∧
      ∃ t' m, S.Exec faultHw s.starts s.mem t i t' m ∧ s'.mem = m ∧ s'.stopping = s.stopping ∧
        s'.threads = fun j => if j = 0 then some t' else s.threads j := by
  have h0 := (T.at_line hc).1
  rcases U.moves h hm with ⟨rfl, -⟩ | h3 | h3 | ⟨o, h3⟩
  · refine .inr ⟨rfl, U.leaves T hc, ?_⟩
    obtain ⟨u, t', j, m, h4, h5, h6, h7⟩ := exec_inv h
    rw [(U.at h4).2] at h6
    rw [h0] at h5
    cases h5
    exact ⟨t', m, h6, h7⟩
  · exact .inl h3
  · rw [h0] at h3
    exact (h1 (Option.some.inj h3)).elim
  · rw [h0] at h3
    exact (h2 o (Option.some.inj h3)).elim

end steps

end Gabbro.Core.Lang.M0a
