module

public import Core.Trusted.Proofs.Platform.S.Whole.Mapped

/-
  What a step of S touches, read off its trace: the access of an instruction, the bytes of a buffered store, and that a
  step which makes or ends a region is visible.
-/

@[expose] public section

namespace Gabbro.Core.S

open IdealRun

variable {img : SImage} {os : Os} {hw : SHw} {tr : STrace}

theorem line_kind {m : Bytes} {a : Nat} {w : Nat × Nat × Nat} (h : w ∈ lineWords m a) : w.1 = 3 := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl
  · split at h
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl
    · cases h

/-- The byte address among the records of a memory access is the address of the access. -/
theorem first_word {x : Nat} {l l' : List (Nat × Nat × Nat)} (h1 : ∀ w ∈ l, w.1 = 3 ∨ w.1 = 2)
    (h2 : ∀ w ∈ l', w.1 = 3) {a : Nat}
    (h : (((0, x, 0) :: l) ++ l').any (fun w => w.1 == 0 && decide (w.2.1 ≤ a ∧ a < w.2.1 + 8)) = true) :
    x ≤ a ∧ a < x + 8 := by
  obtain ⟨w, h3, h4⟩ := List.any_eq_true.mp h
  obtain ⟨h5, h6⟩ := (Bool.and_eq_true _ _).mp h4 |> fun h => (⟨eq_of_beq h.1, (@decide_eq_true_iff _ (_)).mp h.2⟩ :
    w.1 = 0 ∧ (w.2.1 ≤ a ∧ a < w.2.1 + 8))
  rcases List.mem_append.mp h3 with h7 | h7
  · rcases List.mem_cons.mp h7 with rfl | h7
    · exact h6
    · rcases h1 w h7 with h8 | h8 <;> rw [h8] at h5 <;> cases h5
  · rw [h2 w h7] at h5; cases h5

theorem touched_exec {s : SState} {k : Nat} {t : Thread} {i : SInstr} (h1 : s.threads k = some t)
    (h2 : img.code t.rip = some i) : touchedWords img os s (.exec k t.rip) = i.micro t s.mem := by
  show ((s.threads k).bind _).getD [] = _
  rw [h1]
  show ((img.code t.rip).map _).getD [] = _
  rw [h2]; rfl

/-- An instruction that touches a word accesses it, and where the step is hidden the access is no locked one and
    carries no mark. -/
theorem exec_access {i k rip a : Nat} {s v : SState} (hi : tr[i]? = some (s, SEv.exec k rip))
    (hx : SStep img.code os hw s (.exec k rip) v)
    (ht : (implS img os hw).touches s (some (.exec k rip, touchedWords img os s (.exec k rip))) a = true) :
    ∃ acc, tr.access img i = some acc ∧ acc.thread = k ∧ acc.addr ≤ a ∧ a < acc.addr + 8 ∧
      (SEv.visibleB img (.exec k rip) = false → acc.locked = false ∧
        ¬ (img.ann rip = some .shared ∨ isAtomicMark (img.ann rip) = true)) := by
  cases hx with
  | @exec _ t t' ins m' h1 _ _ h2 _ h3 =>
      rw [touched_exec h1 h2] at ht
      have hacc := STrace.access_exec hi h1 h2
      have hvis : SEv.visibleB img (.exec k t.rip) = (match img.code t.rip with
        | some (.locked ..) => true
        | some (.load ..) => isAtomicMark (img.ann t.rip) || isSharedMark (img.ann t.rip) ||
            isRegionMark (img.ann t.rip)
        | some (.store ..) => isAtomicMark (img.ann t.rip) || isSharedMark (img.ann t.rip) ||
            isRegionMark (img.ann t.rip)
        | _ => isRegionMark (img.ann t.rip)) := rfl
      change (match img.code t.rip with
        | some (.mac ..) | some .lfence => false
        | _ => (ins.micro t s.mem).any fun w => w.1 == 0 && decide (w.2.1 ≤ a ∧ a < w.2.1 + 8)) = true at ht
      rw [h2] at ht hvis
      have plain : (isAtomicMark (img.ann t.rip) || isSharedMark (img.ann t.rip) || isRegionMark (img.ann t.rip)) =
          false → ¬ (img.ann t.rip = some .shared ∨ isAtomicMark (img.ann t.rip) = true) := fun h => by
        obtain ⟨h, -⟩ := Bool.or_eq_false_iff.mp h
        obtain ⟨h, h'⟩ := Bool.or_eq_false_iff.mp h
        rintro (h4 | h4)
        · rw [h4] at h'; cases h'
        · rw [h] at h4; cases h4
      cases h3 with
      | load d o =>
          obtain ⟨h4, h5⟩ := first_word (l := [(3, read64 (t.view s.mem) (t.addr o), 0)])
            (fun w h => Or.inl (by rw [List.mem_singleton.mp h])) (fun w h => line_kind h) ht
          exact ⟨_, hacc, rfl, h4, h5, fun h => ⟨rfl, plain (hvis.symm.trans h)⟩⟩
      | store o r =>
          obtain ⟨h4, h5⟩ := first_word (l := [(3, t.reg r, 0), (3, read64 (t.view s.mem) (t.addr o), 0)])
            (fun w h => Or.inl (by
              rcases List.mem_cons.mp h with rfl | h
              · rfl
              · rw [List.mem_singleton.mp h])) (fun w h => line_kind h) ht
          exact ⟨_, hacc, rfl, h4, h5, fun h => ⟨rfl, plain (hvis.symm.trans h)⟩⟩
      | locked l o r =>
          obtain ⟨h4, h5⟩ := first_word (l := [(3, read64 s.mem (t.addr o), t.reg r),
              (2, if l = .cmpxchg then t.reg .rax else t.reg r, read64 s.mem (t.addr o))])
            (fun w h => by
              rcases List.mem_cons.mp h with rfl | h
              · exact Or.inl rfl
              · exact Or.inr (by rw [List.mem_singleton.mp h])) (fun w h => line_kind h) ht
          exact ⟨_, hacc, rfl, h4, h5, fun h => by cases hvis.symm.trans h⟩
      | _ => cases ht

/-- The byte of a buffered store, read off the records of the buffer. -/
theorem word_of {ps : List Pending} {a : Nat}
    (h : (ps.flatMap Pending.toWords).any (fun w => w.1 == 0 && w.2.1 == a) = true) :
    ∃ p ∈ ps, p.addr ≤ a ∧ a < p.addr + p.bytes.length := by
  obtain ⟨w, h1, h2⟩ := List.any_eq_true.mp h
  obtain ⟨p, h3, h4⟩ := List.mem_flatMap.mp h1
  obtain ⟨n, h5, rfl⟩ := List.mem_map.mp h4
  have h6 : p.addr + n = a := eq_of_beq ((Bool.and_eq_true _ _).mp h2).2
  have h7 := List.mem_range.mp h5
  exact ⟨p, h3, by omega, by omega⟩

/-- The operation makes or ends a region. -/
def SOpV.shapes : SOpV → Bool
  | .alloc .. | .finishRegion .. | .revoke _ | .finishPrivate _ => true
  | _ => false

/-- A step that makes or ends a region is a visible step of its thread, and no crash. -/
theorem region_shown {q : Nat} {o : SOpV} (ho : tr.op img q = some o) (hs : o.shapes = true) :
    ∃ s e c, tr[q]? = some (s, e) ∧ tr.thread q = some c ∧ (implS img os hw).actor (some (e, [])) = some c ∧
      SEv.visibleB img e = true ∧ e ≠ .crash := by
  unfold STrace.op at ho
  unfold STrace.thread
  cases hq : tr[q]? with
  | none => rw [hq] at ho; cases ho
  | some z =>
      obtain ⟨s, e⟩ := z
      rw [hq] at ho
      cases e with
      | exec k' rip =>
          refine ⟨s, _, k', rfl, rfl, rfl, ?_, nofun⟩
          have h1 : isRegionMark (img.ann rip) = true := by
            change (img.ann rip).bind _ = _ at ho
            cases h2 : img.ann rip with
            | none => rw [h2] at ho; cases ho
            | some o' =>
                rw [h2] at ho
                change (s.threads k').map _ = _ at ho
                cases h3 : s.threads k' with
                | none => rw [h3] at ho; cases ho
                | some t =>
                    rw [h3] at ho
                    cases o' <;> first | rfl | (cases ho; cases hs)
          show (match img.code rip with
            | some (.locked ..) => true
            | some (.load ..) => isAtomicMark (img.ann rip) || isSharedMark (img.ann rip) ||
                isRegionMark (img.ann rip)
            | some (.store ..) => isAtomicMark (img.ann rip) || isSharedMark (img.ann rip) ||
                isRegionMark (img.ann rip)
            | _ => isRegionMark (img.ann rip)) = true
          rw [h1, Bool.or_true]
          split <;> rfl
      | call k' n args r ps => exact ⟨s, _, k', rfl, rfl, rfl, rfl, nofun⟩
      | intr k' => exact ⟨s, _, k', rfl, rfl, rfl, rfl, nofun⟩
      | miss k' => exact ⟨s, _, k', rfl, rfl, rfl, rfl, nofun⟩
      | _ => cases ho

theorem ends_shapes {f b : Nat} (h : EndsRegion tr img f b) : ∃ o, tr.op img f = some o ∧ o.shapes = true := by
  rcases h with ⟨r, h⟩ | h | h <;> exact ⟨_, h, rfl⟩

/-- One step makes one region. -/
theorem Allocates.same {c b s l b' s' l' : Nat} (h : Allocates tr img c b s l) (h' : Allocates tr img c b' s' l') :
    b = b' ∧ s = s' ∧ l = l' := by
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨_, _, _, h'⟩ := h'
  cases h.symm.trans h'
  exact ⟨rfl, rfl, rfl⟩

end Gabbro.Core.S
