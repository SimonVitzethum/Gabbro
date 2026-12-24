module

public import Core.Trusted.Proofs.Platform.S.Whole.Mapped

/-
  Whole units over S, out of S's own legs: an access without the mark `shared` touches a word no other thread
  accesses, flushes or allocated and no party outside reaches (`SharedMarked`), and memory another thread's call maps is
  a range of its own (`MemSafe`), so nobody touches a word of a unit's hidden steps inside the unit.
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
        | some (.xchg ..) => true
        | some (.cmpxchg ..) => true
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
      | xchg o r =>
          obtain ⟨h4, h5⟩ := first_word (l := [(3, read64 s.mem (t.addr o), t.reg r)])
            (fun w h => Or.inl (by rw [List.mem_singleton.mp h])) (fun w h => line_kind h) ht
          exact ⟨_, hacc, rfl, h4, h5, fun h => by cases hvis.symm.trans h⟩
      | cmpxchgEq o r =>
          obtain ⟨h4, h5⟩ := first_word (l := [(3, read64 s.mem (t.addr o), t.reg r),
              (2, t.reg .rax, read64 s.mem (t.addr o))])
            (fun w h => by
              rcases List.mem_cons.mp h with rfl | h
              · exact Or.inl rfl
              · exact Or.inr (by rw [List.mem_singleton.mp h])) (fun w h => line_kind h) ht
          exact ⟨_, hacc, rfl, h4, h5, fun h => by cases hvis.symm.trans h⟩
      | cmpxchgNe o r =>
          obtain ⟨h4, h5⟩ := first_word (l := [(3, read64 s.mem (t.addr o), t.reg r),
              (2, t.reg .rax, read64 s.mem (t.addr o))])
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
            | some (.xchg ..) => true
            | some (.cmpxchg ..) => true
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

/-- **Whole units over S.** A run from the start that is memory safe, whose accesses to words others reach are marked,
    without a restored snapshot and on hardware that resets no thread alone, has whole units. -/
theorem SRun.whole {t : SState} (hr : SRun img os hw (SState.start os) tr t) (hm : MemSafe tr img)
    (hs : SharedMarked tr img hw) (hres : ∀ (i : Nat) (s : SState), tr[i]? ≠ some (s, SEv.restore))
    (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hun : ∀ n args p, os.unmaps n args = some p → img.io.unmaps n args = some p) (hload : os.loaded = img.loaded)
    (h30 : hw.noPartialReset = true) :
    WholeUnits (implS img os hw) (tr.map fun p => (p.1, some (p.2, touchedWords img os p.1 p.2))) := by
  intro c i j a x y hi₀ hj₀ h1 h2 h3 h4 h5 h6
  rw [List.getElem?_map] at hi₀ hj₀
  obtain ⟨⟨s, e⟩, hi, rfl⟩ := Option.map_eq_some_iff.mp hi₀
  obtain ⟨⟨s', e'⟩, hj, rfl⟩ := Option.map_eq_some_iff.mp hj₀
  have mapped : ∀ {q : Nat} {u : SState} {d : SEv}, tr[q]? = some (u, d) →
      (tr.map fun p => (p.1, some (p.2, touchedWords img os p.1 p.2)))[q]? =
        some (u, some (d, touchedWords img os u d)) := fun h => by rw [List.getElem?_map, h]; rfl
  -- the hidden step is an unmarked access
  obtain ⟨rip, rfl⟩ : ∃ rip, e = .exec c rip := by
    cases e with
    | exec k rip => exact ⟨rip, by rw [show k = c from Option.some.inj h1]⟩
    | _ => first | (cases h1; done) | (cases h2; done) | (cases h5; done)
  obtain ⟨v, hx, -⟩ := hr.at_ hi
  obtain ⟨acc, k1, k2, k3, k4, k5⟩ := exec_access hi hx h5
  obtain ⟨k6, k7⟩ := k5 h2
  have marks := hs i acc s c rip k1 hi k6
  have others : ∀ {q : Nat} {z : STouch}, z ∈ tr.touches img q → z.outside = false → z.who ≠ c → z.addr ≤ a →
      a < z.addr + z.len → False := fun {q z} h1 h2 h3 h4 h5 =>
    k7 (marks (Or.inl ⟨q, z, h1, h2, fun h => h3 (h.trans k2), by omega, by omega⟩))
  have stores : ∀ {k : Nat} {p : Pending}, Backed tr img k p → k ≠ c → p.addr ≤ a → a < p.addr + p.bytes.length →
      False := fun ⟨q, z, h1, h2, h3, h4, h5⟩ h6 h7 h8 => others h1 h2 (fun h => h6 (h3.symm.trans h)) (by omega)
    (by omega)
  have flushed : ∀ {k b : Nat}, (k, b) ∈ s'.flushing → k ≠ c → b ≤ a → a < b + 8 → False := fun h1 h2 h3 h4 => by
    obtain ⟨q, u, d, w, h5, h6, h7⟩ := hr.flushed hres _ hj h1
    subst h7
    have h8 : 8 * w + 8 ≤ 64 := Nat.mul_le_mul_left 8 h6
    exact k7 (marks (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, u, _, d, h5, fun h => h2 (h.trans k2),
      Nat.lt_of_le_of_lt ((Nat.le_add_right _ _).trans h3) k4,
      Nat.lt_of_le_of_lt k3 (h4.trans_le ((Nat.le_of_eq (Nat.add_assoc _ _ _)).trans (Nat.add_le_add_left h8 _)))⟩))))))
  obtain ⟨w', hy, -⟩ := hr.at_ hj
  cases e' with
  | exec k rip' =>
      obtain ⟨acc', m1, m2, m3, m4, -⟩ := exec_access hj hy h6
      exact (others (STrace.access_touches m1) rfl (fun h => h3 (congrArg some (m2.symm.trans h))) m3 m4).elim
  | drain k p =>
      obtain ⟨m1, m2⟩ := (@decide_eq_true_iff _ (_)).mp h6
      obtain ⟨_, m3⟩ : ∃ a, (⟨k, false, p.addr, p.bytes.length, true, a⟩ : STouch) ∈ tr.touches img j := by
        unfold STrace.touches; rw [hj]; exact ⟨_, List.mem_singleton.mpr rfl⟩
      exact (others m3 rfl (fun h => h4 (congrArg some h)) m1 m2).elim
  | flushDone k b =>
      obtain ⟨m1, m2, -⟩ := (@decide_eq_true_iff _ (_)).mp h6
      cases hy with
      | flushDone m3 => exact (flushed m3 (fun h => h4 (congrArg some h)) m1 m2).elim
  | flushTorn k b mask =>
      obtain ⟨m1, m2, -⟩ := (@decide_eq_true_iff _ (_)).mp h6
      cases hy with
      | flushTorn _ m3 => exact (flushed m3 (fun h => h4 (congrArg some h)) m1 m2).elim
  | trap k =>
      change (((s'.threads k).map fun t => t.buf.flatMap Pending.toWords).getD []).any
        (fun w => w.1 == 0 && w.2.1 == a) = true at h6
      cases m1 : s'.threads k with
      | none => rw [m1] at h6; cases h6
      | some th =>
          rw [m1] at h6
          obtain ⟨p, m2, m3, m4⟩ := word_of h6
          exact (stores (hr.backed hres _ hj m1 m2) (fun h => h3 (congrArg some h)) m3 m4).elim
  | outside party b v =>
      have m1 : b = a := eq_of_beq h6
      subst m1
      exact (k7 (marks (Or.inr (Or.inl ⟨j, s', party, b, v, hj, k3, k4⟩)))).elim
  | outsideRead party b =>
      have m1 : b = a := eq_of_beq h6
      subst m1
      exact (k7 (marks (Or.inr (Or.inr (Or.inl ⟨j, s', party, b, hj, k3, k4⟩))))).elim
  | undWrite party b v => exact (hm.untouched.write j s' party b v hj).elim
  | undRead party b => exact (hm.untouched.read j s' party b hj).elim
  | resetDev k =>
      cases hy with
      | resetDev m1 => rw [h30] at m1; cases m1
  | call k n args r ps =>
      have kc : k ≠ c := fun h => h3 (congrArg some h)
      have own : ∀ {b len : Nat} {w : Bool}, (⟨k, false, b, len, w, false⟩ : STouch) ∈ tr.touches img j → b ≤ a →
          a < b + len → False := fun h h' h'' => others h rfl kc h' h''
      have hio : tr.touches img j = ((img.io.reads n args).toList.map fun r => ⟨k, false, r.1, r.2, false, false⟩) ++
          ((img.io.fills n args).toList.map fun r => ⟨k, false, r.1, r.2, true, false⟩) ++
          ps.map fun p => ⟨k, false, p.addr, p.bytes.length, true, false⟩ := by
        unfold STrace.touches; rw [hj]
      -- the memory the call maps
      have fresh : ∀ {b len : Nat}, os.maps n args r = some (b, len) → b ≤ a → a < b + len →
          ∃ k z, (tr.map fun p => (p.1, some (p.2, touchedWords img os p.1 p.2)))[k]? = some z ∧
            (i < k ∧ k < j ∨ j < k ∧ k < i) ∧ ((implS img os hw).actor z.2 = some c ∧
              (implS img os hw).visible z.2 = true ∨ (implS img os hw).ends z.2 c = true) := by
        intro b len m1 m2 m3
        obtain ⟨q, base, size, label, n1, n2, n3, n4, n5, -⟩ := hm.accessLive k1
        obtain ⟨b₀, s₀, l₀, n0, n6, n7, n8⟩ := id n4
        obtain ⟨rfl, rfl, rfl⟩ := n1.same n0
        obtain ⟨kd, pp, ly, q1⟩ := id n1
        obtain ⟨sq, eq, kq, q3, q4, q5, q6, -⟩ := region_shown (os := os) (hw := hw) q1 rfl
        have qi := shb_lt n6
        have qmark : kq ≠ c → False := fun h => k7 (marks (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨q, base, size, label, kq, n1, n4, n2, n3, fun h' => h (h'.trans k2), Or.inl q4⟩))))))
        have crash : ∀ {d : Nat} {sc : SState}, tr[d]? = some (sc, SEv.crash) → q < d → ¬ d < i := fun h h' h'' =>
          n7 ⟨_, _, h', h'', h⟩
        rcases Nat.lt_trichotomy q j with o1 | rfl | o1
        rotate_left
        · exact (qmark fun h => kc ((Option.some.inj (q4.symm.trans (by unfold STrace.thread; rw [hj]; rfl))).symm.trans
            h)).elim
        · by_cases h : kq = c
          · subst h
            exact ⟨q, _, mapped q3, Or.inr ⟨o1, qi⟩, Or.inl ⟨q5, q6⟩⟩
          · exact (qmark h).elim
        by_cases stop : ∃ d sd, i < d ∧ d < j ∧ (tr[d]? = some (sd, SEv.crash) ∨
            ∃ kk, tr[d]? = some (sd, SEv.stopNow c kk))
        · obtain ⟨d, sd, d1, d2, d3 | ⟨kk, d3⟩⟩ := stop
          · exact ⟨d, _, mapped d3, Or.inl ⟨d1, d2⟩, Or.inr rfl⟩
          · exact ⟨d, _, mapped d3, Or.inl ⟨d1, d2⟩, Or.inr (beq_self_eq_true c)⟩
        have calm : ∀ {d sd}, tr[d]? = some (sd, SEv.crash) → q < d → ¬ d < j := fun {d sd} h h' h'' => by
          rcases Nat.lt_trichotomy d i with h9 | rfl | h9
          · exact crash h h' h9
          · rw [hi] at h; cases h
          · exact stop ⟨d, sd, h9, h'', Or.inl h⟩
        -- memory of the region that is given back before the call: the region ended there
        by_cases gone : ∃ u p, q ≤ u ∧ u < j ∧ Unmaps tr img u p ∧ base < p.1 + p.2 ∧ p.1 < base + size
        · obtain ⟨u, p, u1, u2, u3, u4, u5⟩ := gone
          obtain ⟨f, f1, f2, f3, f4⟩ := hm.unmapEnds u3 n1 u1 (fun ⟨d, sd, d1, d2, d3⟩ => calm d3 d1 (d2.trans u2)) u4
              u5
          have f5 := shb_lt f3
          obtain ⟨o, g1, g2⟩ := ends_shapes f2
          obtain ⟨sf, ef, kf, g3, g4, g5, g6, -⟩ := region_shown (os := os) (hw := hw) g1 g2
          have f6 : i < f := by
            rcases n8 f f1 f2 f4 with rfl | h
            · cases g3.symm.trans hi
              exact (Bool.false_ne_true ((show false = _ from h2.symm).trans g6)).elim
            · exact shb_lt h
          by_cases h : kf = c
          · subst h
            exact ⟨f, _, mapped g3, Or.inl ⟨f6, f5.trans u2⟩, Or.inl ⟨g5, g6⟩⟩
          · exact (k7 (marks (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, base, size, label, kf, n1, n4, n2, n3,
              fun h' => h (h'.trans k2), Or.inr ⟨f, f6, g4, f2, f4, fun m sm kk h6 h7 h8 =>
                stop ⟨m, sm, h6, h7.trans (f5.trans u2), Or.inr ⟨kk, by rw [← k2]; exact h8⟩⟩⟩⟩))))))).elim
        -- memory that is still mapped lies apart from what the call maps
        have apart : ∀ {p : Nat × Nat}, p.1 ≤ base → base + size ≤ p.1 + p.2 → p ∈ s'.mapped → False :=
          fun h h' h'' => by
            rcases hm.mapsApart hj ((hmap n args r).symm.trans m1) _ h'' with h9 | h9
            · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le m3 (h9.trans (h.trans (n2.trans k3))))
            · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le k4 (n3.trans (h'.trans (h9.trans m2))))
        have pos : 0 < size := by omega
        rcases n5 with ⟨b₁, s₁, l₁, p, p1, p2, p3, p4, p5⟩ | ⟨b₁, s₁, l₁, m, sm, k', n', args', r', ps', mb, ms, p1, p2,
          p3, p4, p5, p6, p7, p8⟩
        · obtain ⟨rfl, rfl, -⟩ := n1.same p1
          refine (apart p3 p4 (hr.still_loaded hres hun (hload ▸ p2) j hj fun u u1 u2 => ?_)).elim
          by_cases h : u < q
          · obtain ⟨d, sd, d1, d2, d3⟩ := p5 u h u2
            exact ⟨d, sd, d1, d2.trans o1, d3⟩
          · exact (gone ⟨u, p, Nat.le_of_not_lt h, u1, u2, by omega, by omega⟩).elim
        · obtain ⟨rfl, rfl, -⟩ := n1.same p1
          refine (apart (p := (mb, ms)) p6 p7 (hr.still_mapped hres hun p2 ((hmap _ _ _).trans p3) j hj
            ((shb_lt p4).trans o1) (fun ⟨d, sd, d1, d2, d3⟩ => ?_) fun u u1 u2 u3 => ?_)).elim
          · rcases Nat.lt_trichotomy d q with h | rfl | h
            · exact p5 ⟨d, sd, d1, h, d3⟩
            · unfold STrace.thread at q4; rw [d3] at q4; cases q4
            · exact calm d3 h d2
          · by_cases h : u < q
            · exact p8 u u1 h u3
            · exact gone ⟨u, (mb, ms), Nat.le_of_not_lt h, u2, u3, by show base < mb + ms; omega,
                by show mb < base + size; omega⟩
      have h7 : (((ps.flatMap Pending.toWords ++ ((if os.drains n args r then
            ((s'.threads k).map fun t => t.buf.flatMap Pending.toWords).getD [] else []) ++
          (match os.maps n args r with
          | some (aa, len) => (List.range len).map fun i => (0, aa + i, 0)
          | none => []))).any fun w => w.1 == 0 && w.2.1 == a) || (match os.maps n args r with
          | some (b, len) => decide (b ≤ a ∧ a < b + len ∧ os.persistent a = false)
          | none => false) ||
        ((img.io.reads n args).toList ++ (img.io.fills n args).toList).any fun q =>
          decide (q.1 ≤ a ∧ a < q.1 + q.2)) = true := h6
      rcases (Bool.or_eq_true _ _).mp h7 with h7 | h7
      · rcases (Bool.or_eq_true _ _).mp h7 with h7 | h7
        · rw [List.any_append] at h7
          rcases (Bool.or_eq_true _ _).mp h7 with h7 | h7
          · obtain ⟨p, m1, m2, m3⟩ := word_of h7
            exact (own (hio ▸ List.mem_append_right _ (List.mem_map.mpr ⟨p, m1, rfl⟩)) m2 m3).elim
          · rw [List.any_append] at h7
            rcases (Bool.or_eq_true _ _).mp h7 with h7 | h7
            · split at h7
              · cases m2 : s'.threads k with
                | none => rw [m2] at h7; cases h7
                | some th =>
                    rw [m2] at h7
                    obtain ⟨p, m3, m4, m5⟩ := word_of h7
                    exact (stores (hr.backed hres _ hj m2 m3) kc m4 m5).elim
              · cases h7
            · split at h7
              · rename_i b len m1
                obtain ⟨w, m2, m3⟩ := List.any_eq_true.mp h7
                obtain ⟨d, m4, rfl⟩ := List.mem_map.mp m2
                have m5 : b + d = a := eq_of_beq ((Bool.and_eq_true _ _).mp m3).2
                have m6 := List.mem_range.mp m4
                exact fresh m1 (by omega) (by omega)
              · cases h7
        · split at h7
          · rename_i b len m1
            obtain ⟨m2, m3, -⟩ := (@decide_eq_true_iff _ (_)).mp h7
            exact fresh m1 m2 m3
          · cases h7
      · obtain ⟨q, m1, m2⟩ := List.any_eq_true.mp h7
        obtain ⟨m3, m4⟩ := (@decide_eq_true_iff _ (_)).mp m2
        rcases List.mem_append.mp m1 with m1 | m1
        · exact (own (hio ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨q, m1, rfl⟩))) m3
            m4).elim
        · exact (own (hio ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨q, m1, rfl⟩))) m3
            m4).elim
  | _ => cases h6

/-- An access to a live region another thread allocated is marked, so the refinement shows it. -/
theorem SharedMarked.given (h : SharedMarked tr img hw) {i k rip c base size label k' : Nat} {s : SState}
    {acc : SAccess} (ha : tr.access img i = some acc) (hi : tr[i]? = some (s, SEv.exec k rip))
    (hl : acc.locked = false) (h1 : Allocates tr img c base size label) (h2 : LiveAt tr img c i)
    (h3 : base ≤ acc.addr) (h4 : acc.addr + 8 ≤ base + size) (h5 : tr.thread c = some k') (h6 : k' ≠ acc.thread) :
    img.ann rip = some .shared ∨ isAtomicMark (img.ann rip) = true :=
  h i acc s k rip ha hi hl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, base, size, label, k', h1, h2, h3, h4, h6,
    Or.inl h5⟩)))))

/-- An access to a line another thread flushes is marked, so the refinement shows it. -/
theorem SharedMarked.flushed (h : SharedMarked tr img hw) {i j k rip k' a : Nat} {s s' : SState} {acc : SAccess}
    (ha : tr.access img i = some acc) (hi : tr[i]? = some (s, SEv.exec k rip)) (hl : acc.locked = false)
    (h1 : tr[j]? = some (s', SEv.flush k' a)) (h2 : k' ≠ acc.thread) (h3 : a / 64 * 64 < acc.addr + 8)
    (h4 : acc.addr < a / 64 * 64 + 64) : img.ann rip = some .shared ∨ isAtomicMark (img.ann rip) = true :=
  h i acc s k rip ha hi hl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, s', k', a, h1, h2, h3, h4⟩)))))

/-- The mark is asked for and given: a marked load of a line another thread flushes. -/
theorem sharedMarked_erfuellbar : ∃ (img : SImage) (tr : STrace) (acc : SAccess) (s : SState) (k a : Nat),
    SharedMarked tr img shwZero ∧ tr.access img 1 = some acc ∧ acc.locked = false ∧
      tr[0]? = some (s, SEv.flush k a) ∧ k ≠ acc.thread ∧ a / 64 * 64 < acc.addr + 8 ∧
      acc.addr < a / 64 * 64 + 64 := by
  let st : SState := { witState 1 with
    threads := fun j => if j = 0 then some { witThread with rip := 1, reg := fun _ => 0 } else none }
  refine ⟨{ witImg with ann := fun _ => some .shared }, [(st, .flush 1 0), (st, .exec 0 1)],
    ⟨0, 0, false, 0, false, false⟩, st, 1, 0, fun i acc s k rip _ _ _ _ => Or.inl rfl, rfl, rfl, rfl,
    (by decide), (by decide), (by decide)⟩

end Gabbro.Core.S
