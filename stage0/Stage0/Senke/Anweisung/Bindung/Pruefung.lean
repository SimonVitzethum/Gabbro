/-
  File:      stage0/Stage0/Senke/Anweisung/Pruefung.lean
  Subject:   The test of a gate's answer against its declared range (`chkC`): inside, the code runs to its end and
             changes no slot below `s + 1`; outside, the stop 110 (G's hardware outcome at the gate).
-/
module
public import Stage0.Senke.Anweisung.Bindung.Tor
public import Stage0.Senke.Ausdruck.Arithmetik.Interval
public import Stage0.Senke.Bild.Lauf
@[expose] public section


namespace Gabbro.Stage0.Senke

open Gabbro.Grammatik Runner.IR Runner.Mem BildLauf

set_option linter.unusedSectionVars false

variable [Kern]

variable {reserved : Nat}

variable {D : Deklaration} {L : Lay D}

theorem bool_ne_zero {b : Bool} : Runner.IR.bool b ≠ 0 ↔ b = true := by cases b <;> decide

theorem slt_lit {w : Runner.W} {k : Int} (hk : inW k k = true) : w.slt (BitVec.ofInt 64 k) = decide (w.toInt < k) := by
  simp only [inW, Bool.and_eq_true, decide_eq_true_eq] at hk
  rw [BitVec.slt_eq_decide, toInt_ofInt_in (by omega) (by omega)]

/-- `d := slot s < k` with `d = s + 1`. -/
theorem sltC_ok {m : Runner.Mem} {pc fp : Runner.W} {K s : Nat} {k : Int} {Γ : Ctx} {ρ : Env D Γ} {w : Runner.W}
    (hp : PreS L m pc fp K (s + 1) (sltC s k) ρ reserved) (hk : inW k k = true) (hs : s + 2 < K)
    (hw : m.rd64 (slot fp (BitVec.ofNat 64 s)) = some w) :
    MemoryOk m pc fp K (s + 1) (sltC s k) (· = Runner.IR.bool (decide (w.toInt < k))) := by
  have hp' : PreS L m pc fp K (s + 1)
      ((wordConstant (s + 1) k).1 ++ [ci 13 (s + 1) s (s + 1)]) ρ reserved := hp
  have fit := wordConstant_top (s + 1) k
  obtain ⟨n, m1, s1, a1, w1, r1, rfl⟩ := wordConstant_memory (by omega) hp'.left
  have hp1 := hp'.next a1 (Nat.le_refl _) (by omega)
  have hw1 : m1.rd64 (slot fp (BitVec.ofNat 64 s)) = some w := by
    rw [agree_rd_low a1 hp.frame.room (by omega) (by omega)]; exact hw
  obtain ⟨steps, m2, s2, a2, w2, r2, hv2⟩ := binary_memory (d := s + 1) (a := s) (b := s + 1) hp1 (by omega) (by omega) (by omega) hw1 r1
    (g := fun x y => some (Runner.IR.bool (x.slt y))) rfl (by decide) rfl
  refine ⟨n + steps, m2, ?_, a1.trans a2, w2, r2, ?_⟩
  · simpa only [sltC, List.length_append, List.length_singleton, pc_add] using s1.trans s2
  · rw [hv2, slt_lit hk]

/-- A test `c` leaving `v` in slot `d`, then the guard over `d`. -/
theorem test_memory {m : Runner.Mem} {pc fp : Runner.W} {K d s : Nat} {c : List II} {Γ : Ctx} {ρ : Env D Γ}
    {v : Runner.W} (hp : PreS L m pc fp K d (c ++ guardC d 110 s) ρ reserved) (ho : MemoryOk m pc fp K d c (· = v))
    (hd : d < K) (hs : s + 8 ≤ K) :
    (v ≠ 0 → ∃ count m', StarM count ⟨pc, fp⟩ m ⟨pc + BitVec.ofNat 64 (16 * (c ++ guardC d 110 s).length), fp⟩ m' ∧
      Agree fp d K m m') ∧ (v = 0 → MemoryStopReference ⟨pc, fp⟩ m 110) := by
  obtain ⟨n, m1, s1, a1, w, hw, rfl⟩ := ho
  have hp1 := hp.next a1 (Nat.le_refl _) (by omega)
  have hlen : (guardC d 110 s).length = 5 := rfl
  refine ⟨fun hne => ⟨n + 2, m1, ?_, a1⟩, fun h0 => ?_⟩
  · have sg := guard_pass_memory hp1.code (by have := hp.small; omega) hw hne
    rw [List.length_append, ← pc_add]
    exact s1.trans sg
  · subst h0
    exact MemoryStopReference.prefix s1 (guard_stop_reference hp1.code (by simpa [hlen] using hp1.far) hp1.frame hd hs hp.small (by decide) hw)

/-- The lower bound. -/
theorem loC_ok {m : Runner.Mem} {pc fp : Runner.W} {K s : Nat} {lo : Int} {Γ : Ctx} {ρ : Env D Γ} {w : Runner.W}
    (hp : PreS L m pc fp K (s + 1) (loC s lo) ρ reserved) (hk : inW lo lo = true) (hs : s + 10 ≤ K)
    (hw : m.rd64 (slot fp (BitVec.ofNat 64 s)) = some w) :
    (lo ≤ w.toInt → ∃ count m', StarM count ⟨pc, fp⟩ m ⟨pc + BitVec.ofNat 64 (16 * (loC s lo).length), fp⟩ m' ∧
      Agree fp (s + 1) K m m') ∧ (¬ lo ≤ w.toInt → MemoryStopReference ⟨pc, fp⟩ m 110) := by
  have hp' : PreS L m pc fp K (s + 1) ((sltC s lo ++ [ci 1 (((s + 1 : Nat) : Int) + 1) 0 0,
      ci 14 ((s + 1 : Nat) : Int) ((s + 1 : Nat) : Int) (((s + 1 : Nat) : Int) + 1)]) ++ guardC (s + 1) 110 (s + 2)) ρ reserved :=
    hp
  have := hp.small
  have ho := MemoryOk.seq hp'.left (by omega) (sltC_ok hp'.left.left hk (by omega) hw)
    (Q := (· = Runner.IR.bool (Runner.IR.bool (decide (w.toInt < lo)) == 0)))
    (fun m' w' hp'' hr he => by
      have temporary : (((s + 1 : Nat) : Int) + 1) = ((s + 2 : Nat) : Int) := by omega
      have zero := eq_zero_memory (temporary := s + 2) (dest := s + 1) (source := s + 1)
        (by rwa [← temporary]) (by omega) (by omega) (by omega) hr
      simpa only [← temporary, he] using zero)
  obtain ⟨h1, h2⟩ := test_memory hp' ho (by omega) (by omega)
  refine ⟨fun hl => h1 ?_, fun hl => h2 ?_⟩
  · have : decide (w.toInt < lo) = false := by simp only [decide_eq_false_iff_not]; omega
    rw [this]; decide
  · have : decide (w.toInt < lo) = true := by simp only [decide_eq_true_eq]; omega
    rw [this]; decide

/-- The upper bound. -/
theorem hiC_ok {m : Runner.Mem} {pc fp : Runner.W} {K s : Nat} {hi : Int} {Γ : Ctx} {ρ : Env D Γ} {w : Runner.W}
    (hp : PreS L m pc fp K (s + 1) (hiC s hi) ρ reserved) (hk : inW (hi + 1) (hi + 1) = true) (hs : s + 10 ≤ K)
    (hw : m.rd64 (slot fp (BitVec.ofNat 64 s)) = some w) :
    (w.toInt ≤ hi → ∃ count m', StarM count ⟨pc, fp⟩ m ⟨pc + BitVec.ofNat 64 (16 * (hiC s hi).length), fp⟩ m' ∧
      Agree fp (s + 1) K m m') ∧ (¬ w.toInt ≤ hi → MemoryStopReference ⟨pc, fp⟩ m 110) := by
  have := hp.small
  obtain ⟨h1, h2⟩ := test_memory hp (sltC_ok hp.left hk (by omega) hw) (by omega) (by omega)
  refine ⟨fun hl => h1 ?_, fun hl => h2 ?_⟩
  · rw [bool_ne_zero]; simp only [decide_eq_true_eq]; omega
  · have : decide (w.toInt < hi + 1) = false := by simp only [decide_eq_false_iff_not]; omega
    rw [this]; rfl

/-- A part of the test: nothing, or a test that passes in the range `P` and stops outside it. -/
theorem part_ok {m : Runner.Mem} {pc fp : Runner.W} {K s : Nat} {c : List II} {Γ : Ctx} {ρ : Env D Γ}
    {P : Prop} (hp : PreS L m pc fp K (s + 1) c ρ reserved)
    (h : (c = [] ∧ P) ∨ ((P → ∃ count m', StarM count ⟨pc, fp⟩ m ⟨pc + BitVec.ofNat 64 (16 * c.length), fp⟩ m' ∧
      Agree fp (s + 1) K m m') ∧ (¬ P → MemoryStopReference ⟨pc, fp⟩ m 110))) :
    (P → ∃ count m', StarM count ⟨pc, fp⟩ m ⟨pc + BitVec.ofNat 64 (16 * c.length), fp⟩ m' ∧ Agree fp (s + 1) K m m') ∧
      (¬ P → MemoryStopReference ⟨pc, fp⟩ m 110) := by
  rcases h with ⟨rfl, hP⟩ | h
  · exact ⟨fun _ => ⟨0, m, by simpa using StarM.refl _ m, Agree.refl _ _ _ _⟩, fun h => absurd hP h⟩
  · exact h

/-- **The test of an answer**: inside `lo .. hi` on to the end, outside the stop 110. -/
theorem chkC_ok {lo hi : Int} {s : Nat} {c : List II} (h : chkC (some (.int lo hi)) s = some c)
    {m : Runner.Mem} {pc fp : Runner.W} {K : Nat} {Γ : Ctx} {ρ : Env D Γ} {w : Runner.W}
    (hp : PreS L m pc fp K (s + 1) c ρ reserved) (hK : s + 10 ≤ K) (hw : m.rd64 (slot fp (BitVec.ofNat 64 s)) = some w) :
    (lo ≤ w.toInt ∧ w.toInt ≤ hi → ∃ count m', StarM count ⟨pc, fp⟩ m ⟨pc + BitVec.ofNat 64 (16 * c.length), fp⟩ m' ∧
      Agree fp (s + 1) K m m') ∧ (¬ (lo ≤ w.toInt ∧ w.toInt ≤ hi) → MemoryStopReference ⟨pc, fp⟩ m 110) := by
  have hwi := BitVec.toInt_lt (x := w)
  have hwl := BitVec.le_toInt (x := w)
  simp only [Nat.reduceSub] at hwi hwl
  simp only [chkC] at h
  split at h
  · next width =>
    split at h
    · next a b ha hb =>
      simp only [Option.some.injEq] at h
      subst h
      have hroom := hp.frame.room
      have hA : (a = [] ∧ lo ≤ w.toInt) ∨ ((lo ≤ w.toInt → ∃ count m', StarM count ⟨pc, fp⟩ m
          ⟨pc + BitVec.ofNat 64 (16 * a.length), fp⟩ m' ∧ Agree fp (s + 1) K m m') ∧
          (¬ lo ≤ w.toInt → MemoryStopReference ⟨pc, fp⟩ m 110)) := by
        split at ha
        · cases ha; exact .inl ⟨rfl, by omega⟩
        · split at ha
          · cases ha; exact .inr (loC_ok hp.left (by assumption) (by omega) hw)
          · cases ha
      obtain ⟨hA1, hA2⟩ := part_ok hp.left hA
      refine ⟨fun ⟨hl, hh⟩ => ?_, fun hn => ?_⟩
      · obtain ⟨n, m1, s1, a1⟩ := hA1 hl
        have hp1 := hp.next a1 (Nat.le_refl _) (by omega)
        have hw1 : m1.rd64 (slot fp (BitVec.ofNat 64 s)) = some w := by
          rw [agree_rd_low a1 hroom (by omega) (by omega)]; exact hw
        have hB : (b = [] ∧ w.toInt ≤ hi) ∨ ((w.toInt ≤ hi → ∃ count m', StarM count ⟨pc + BitVec.ofNat 64 (16 * a.length), fp⟩ m1
            ⟨pc + BitVec.ofNat 64 (16 * a.length) + BitVec.ofNat 64 (16 * b.length), fp⟩ m' ∧
            Agree fp (s + 1) K m1 m') ∧ (¬ w.toInt ≤ hi → MemoryStopReference ⟨pc + BitVec.ofNat 64 (16 * a.length), fp⟩ m1 110)) := by
          split at hb
          · cases hb; exact .inl ⟨rfl, by omega⟩
          · split at hb
            · cases hb; exact .inr (hiC_ok hp1 (by assumption) (by omega) hw1)
            · cases hb
        obtain ⟨k, m2, s2, a2⟩ := (part_ok hp1 hB).1 hh
        exact ⟨n + k, m2, by rw [List.length_append, ← pc_add]; exact s1.trans s2, a1.trans a2⟩
      · by_cases hl : lo ≤ w.toInt
        · obtain ⟨n, m1, s1, a1⟩ := hA1 hl
          have hp1 := hp.next a1 (Nat.le_refl _) (by omega)
          have hw1 : m1.rd64 (slot fp (BitVec.ofNat 64 s)) = some w := by
            rw [agree_rd_low a1 hroom (by omega) (by omega)]; exact hw
          have hh : ¬ w.toInt ≤ hi := fun hh => hn ⟨hl, hh⟩
          split at hb
          · omega
          · split at hb
            · cases hb; exact MemoryStopReference.prefix s1 ((hiC_ok hp1 (by assumption) (by omega) hw1).2 hh)
            · cases hb
        · exact hA2 hl
    · cases h

  · cases h

private theorem boolean_pair_memory {s : Nat} {m : Runner.Mem} {pc fp : Runner.W} {K : Nat}
    {Γ : Ctx} {ρ : Env D Γ} {w : Runner.W}
    (pre : PreS L m pc fp K s ([ci 1 (s + 1) 0 0] ++ [ci 14 s s (s + 1)]) ρ reserved)
    (room : s + 2 ≤ K) (raw : m.rd64 (slot fp (BitVec.ofNat 64 s)) = some w) :
    ∃ finish, StarM 2 ⟨pc, fp⟩ m ⟨pc + 32, fp⟩ finish ∧ Agree fp s K m finish ∧
      finish.rd64 (slot fp (BitVec.ofNat 64 s)) = some (Runner.IR.bool (w == 0)) := by
  have small := pre.small
  have scratch : sx (II.f ((s : Int) + 1)) = BitVec.ofNat 64 (s + 1) := by
    rw [show (s : Int) + 1 = ((s + 1 : Nat) : Int) by omega]
    exact sx_nat (by omega)
  have destination : sx (II.f (s : Int)) = BitVec.ofNat 64 s := sx_nat (by omega)
  let temporary := write m (slot fp (BitVec.ofNat 64 (s + 1))) 8 0
  obtain ⟨saved, zero, kept⟩ := wr_slot pre.frame (d := s + 1) (by omega) 0
  have imm := pre.left.code 0 (by simp)
  simp only [ci, II.o, List.getElem_cons_zero, Nat.mul_zero, BitVec.add_zero] at imm
  have first : RunM (step ⟨pc, fp⟩) m ⟨pc + 16, fp⟩ temporary := by
    apply RunM.fetch imm (by decide)
    change RunM (f2 ⟨pc, fp⟩ (ret1 ⟨pc, fp⟩)) m _ _
    unfold f2 ret1 f1
    refine RunM.read32 imm.f2 (RunM.read32 imm.f1 ?_)
    rw [scratch]
    exact RunM.write64 saved
  have middle := pre.next (kept.mono (Nat.le_succ s)) (Nat.le_refl _) (by omega)
  have raw' : temporary.rd64 (slot fp (BitVec.ofNat 64 s)) = some w := by
    change (write m (slot fp (BitVec.ofNat 64 (s + 1))) 8 (0 : Runner.W).toNat).rd64 _ = _
    rw [agree_rd_low (i := s) kept pre.frame.room (by omega) (by omega)]
    exact raw
  have compare := middle.code 0 (by simp)
  simp only [ci, II.o, List.getElem_cons_zero, Nat.mul_zero, BitVec.add_zero] at compare
  let finish := write temporary (slot fp (BitVec.ofNat 64 s)) 8 (Runner.IR.bool (w == 0)).toNat
  obtain ⟨written, result, changed⟩ := wr_slot middle.frame (d := s) (by omega) (Runner.IR.bool (w == 0))
  have second : RunM (step ⟨pc + 16, fp⟩) temporary ⟨pc + 16 + 16, fp⟩ finish := by
    apply RunM.fetch compare (by decide)
    change RunM (bin (fun a b => some (Runner.IR.bool (a == b))) ⟨pc + 16, fp⟩) _ _ _
    unfold bin ld f2 f3 ret1 f1
    refine RunM.read32 compare.f2 ?_
    rw [destination]
    refine RunM.read64 raw' (RunM.read32 compare.f3 ?_)
    rw [scratch]
    refine RunM.read64 zero ?_
    change RunM (Runner.rd32 (pc + 16 + 4) fun dest =>
      Runner.wr64 (slot fp (sx dest)) (Runner.IR.bool (w == 0)) ⟨pc + 16 + 16, fp⟩) _ _ _
    refine RunM.read32 compare.f1 ?_
    rw [destination]
    exact RunM.write64 written
  have samePC : pc + 16 + 16 = pc + 32 := by rw [BitVec.add_assoc]; rfl
  rw [samePC] at second
  exact ⟨finish, .next first (.next second (.refl _ _)), (kept.mono (Nat.le_succ s)).trans changed, result⟩

/-- Four memory-only instructions normalize every Boolean host word. -/
theorem boolC_memory {s : Nat} {m : Runner.Mem} {pc fp : Runner.W} {K : Nat}
    {Γ : Ctx} {ρ : Env D Γ} {w : Runner.W}
    (hp : PreS L m pc fp K s
      ([ci 1 (s + 1) 0 0, ci 14 s s (s + 1)] ++ [ci 1 (s + 1) 0 0, ci 14 s s (s + 1)]) ρ reserved)
    (hK : s + 2 ≤ K) (hw : m.rd64 (slot fp (BitVec.ofNat 64 s)) = some w) :
    ∃ finish result, StarM 4 ⟨pc, fp⟩ m ⟨pc + 64, fp⟩ finish ∧ Agree fp s K m finish ∧
      finish.rd64 (slot fp (BitVec.ofNat 64 s)) = some result ∧ Enc L .bool (decide (w.toInt ≠ 0)) result := by
  obtain ⟨temporary, first, kept, word⟩ := boolean_pair_memory hp.left hK hw
  have pre := hp.next kept (Nat.le_refl _) (by omega)
  obtain ⟨finish, second, changed, result⟩ := boolean_pair_memory pre hK word
  have run : StarM 4 ⟨pc, fp⟩ m ⟨pc + 64, fp⟩ finish := by
    have samePC : pc + 32 + 32 = pc + 64 := by rw [BitVec.add_assoc]; rfl
    change StarM 2 ⟨pc + 32, fp⟩ temporary ⟨pc + 32 + 32, fp⟩ finish at second
    rw [samePC] at second
    cases first with
    | next a rest =>
      cases rest with
      | next b tail =>
        cases tail
        exact .next a (.next b second)
  refine ⟨finish, _, run, kept.trans changed, result, ?_⟩
  by_cases hz : w = 0
  · subst w; simp [Enc, wahr?, Runner.IR.bool]
  · have hi : w.toInt ≠ 0 := by simpa [← BitVec.toInt_inj] using hz
    simp [Enc, wahr?, Runner.IR.bool, hi]
    exact hz

theorem boolC_ok {s : Nat} {m : Runner.Mem} {pc fp : Runner.W} {K : Nat}
    {Γ : Ctx} {ρ : Env D Γ} {w : Runner.W}
    (hp : PreS L m pc fp K s
      ([ci 1 (s + 1) 0 0, ci 14 s s (s + 1)] ++ [ci 1 (s + 1) 0 0, ci 14 s s (s + 1)]) ρ reserved)
    (hK : s + 2 ≤ K) (hw : m.rd64 (slot fp (BitVec.ofNat 64 s)) = some w) :
    Ok m pc fp K s
      ([ci 1 (s + 1) 0 0, ci 14 s s (s + 1)] ++ [ci 1 (s + 1) 0 0, ci 14 s s (s + 1)])
      (Enc L .bool (decide (w.toInt ≠ 0))) := by
  obtain ⟨finish, value, run, changed, stored, encoded⟩ := boolC_memory hp hK hw
  exact ⟨finish, run.star, changed, value, stored, encoded⟩

end Gabbro.Stage0.Senke
