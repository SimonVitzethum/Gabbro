module

public import Core.Trusted.Proofs.Platform.S.Whole.Regions
public import Core.Trusted.Proofs.Platform.S.Whole.Left

/-
  Whole units over S, out of S's own legs: an access without the mark `shared` touches a word no other thread
  accesses in the same life of its memory, flushes or allocated and no party outside reaches (`SharedMarked`), memory
  allocated anew between two steps ended the unit (`regionsWhole`), and memory another thread's call maps is a range of
  its own (`MemSafe`), so nobody touches a word of a unit's hidden steps inside the unit.
-/

@[expose] public section

namespace Gabbro.Core.S

open IdealRun

variable {img : SImage} {os : Os} {hw : SHw} {tr : STrace}

theorem MemSafe.traps (h : MemSafe tr img) : ∀ (i : Nat) (s : SState) (k : Nat), tr[i]? ≠ some (s, SEv.trap k) :=
  h.2.2.2.2.2.2.2.2.2.2.1

/-- A buffered store was issued by a step that touches its bytes in a live region. -/
theorem Born.region (hm : MemSafe tr img)
    (hfill : ∀ hist n args view mapped r ps, os.answer hist n args view mapped r ps → ∀ p ∈ ps, ∃ a len,
      img.io.fills n args = some (a, len) ∧ a ≤ p.addr ∧ p.addr + p.bytes.length ≤ a + len)
    {q k a : Nat} {u v : SState} {e : SEv} {p : Pending} (hq : tr[q]? = some (u, e))
    (hx : SStep img.code os hw u e v) (h : Born img u e k p) (h1 : p.addr ≤ a) (h2 : a < p.addr + p.bytes.length) :
    (∃ z ∈ tr.touches img q, z.outside = false ∧ z.who = k ∧ z.addr ≤ a ∧ a < z.addr + z.len) ∧
      ∃ c b s l, Allocates tr img c b s l ∧ b ≤ a ∧ a < b + s ∧ LiveAt tr img c q := by
  rcases h with ⟨t, o, r, rfl, h3, h4, rfl⟩ | ⟨n, args, r, ps, rfl, h3⟩
  · have h5 := STrace.access_exec hq h3 h4
    have h6 : (bytesOf (t.reg r)).length = 8 := by unfold bytesOf; rw [List.length_map, List.length_range]
    change a < t.addr o + (bytesOf (t.reg r)).length at h2
    rw [h6] at h2
    refine ⟨⟨_, STrace.access_touches h5, rfl, rfl, h1, h2⟩, ?_⟩
    obtain ⟨c, b, s, l, g1, g2, g3, g4, -⟩ := hm.accessLive h5 rfl
    exact ⟨c, b, s, l, g1, Nat.le_trans g2 h1, Nat.lt_of_lt_of_le h2 g3, g4⟩
  · obtain ⟨p', h4, h5, h6⟩ := wordPendings_inside h3
    refine ⟨⟨⟨k, false, p'.addr, p'.bytes.length, true, false⟩, ?_, rfl, rfl, by show p'.addr ≤ a; omega,
      by show a < p'.addr + p'.bytes.length; omega⟩, ?_⟩
    · unfold STrace.touches
      rw [hq]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨p', h4, rfl⟩)
    · cases hx with
      | call _ _ _ _ _ _ _ _ _ g1 =>
          obtain ⟨b₀, len, g2, g3, g4⟩ := hfill _ _ _ _ _ _ _ g1 p' h4
          obtain ⟨c, b, s, l, kd, pp, ly, g5, -, g6, g7, g8, -⟩ :=
            hm.2.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ _ hq true (.inr ⟨g2, rfl⟩) (by omega)
          exact ⟨c, b, s, l, ⟨kd, pp, ly, g5⟩, by omega, by omega, g8⟩

/-- **An older store of another thread.** Where a store over a word that `i` accesses as its own still stands in the
    buffer of another thread at `j`, the word was allocated anew between `i` and `j`. -/
theorem SRun.renewed {t : SState} (hr : SRun img os hw (SState.start os) tr t) (ho : Drained tr img os)
    (hc : tr.Cold) (hs : tr.Unstopped) (hm : MemSafe tr img) (hd : Disjoint tr img)
    (hfill : ∀ hist n args view mapped r ps, os.answer hist n args view mapped r ps → ∀ p ∈ ps, ∃ a len,
      img.io.fills n args = some (a, len) ∧ a ≤ p.addr ∧ p.addr + p.bytes.length ≤ a + len)
    {i j k a : Nat} {acc : SAccess} (hacc : tr.access img i = some acc) (hl : acc.locked = false)
    (ha1 : acc.addr ≤ a) (ha2 : a < acc.addr + 8)
    (own : ∀ c b s l, Allocates tr img c b s l → LiveAt tr img c i → b ≤ acc.addr → acc.addr + 8 ≤ b + s →
      tr.thread c = some acc.thread)
    (mark : ∀ q z, z ∈ tr.touches img q → z.outside = false → z.who ≠ acc.thread → z.addr ≤ a → a < z.addr + z.len →
      Renewed tr img i q acc.addr) {s : SState} {e : SEv} (hj : tr[j]? = some (s, e)) (hk : tr.thread j = some k)
    (kc : k ≠ acc.thread) {th : Thread} (h1 : s.threads k = some th) {p : Pending} (h2 : p ∈ th.buf)
    (h3 : p.addr ≤ a) (h4 : a < p.addr + p.bytes.length) : Renewed tr img i j acc.addr := by
  by_contra new
  obtain ⟨q, u, e', q1, q2, q3, q4, q5⟩ := hr.left ho hc hs hj h1 h2
  obtain ⟨v, hx, -⟩ := hr.at_ q1
  obtain ⟨⟨z, z1, z2, z3, z4, z5⟩, cr, br, sr, lr, r1, r2, r3, r4⟩ := q2.region hm hfill q1 hx h3 h4
  obtain ⟨hn, m, b, n, l, m1, m2, m3, m4⟩ := mark q z z1 z2 (fun h => kc (z3.symm.trans h)) z4 z5
  obtain ⟨cq, bq, sq, lq, c1, c2, c3, c4, -, -⟩ := hm.accessLive hacc hl
  have c5 := own cq bq sq lq c1 c4 c2 c3
  have c6 : cq < i := by obtain ⟨-, -, -, -, h, -⟩ := id c4; exact shb_lt h
  have r5 : cr < q := by obtain ⟨-, -, -, -, h, -⟩ := id r4; exact shb_lt h
  obtain ⟨-, -, -, hd4⟩ := hd
  have m5 : q < m ∧ m < i := by
    rcases m1 with m1 | m1
    · exact (new ⟨hn, m, b, n, l, .inl ⟨m1.1, Nat.lt_trans m1.2 q3⟩, m2, m3, m4⟩).elim
    · exact m1
  have c7 : m ≤ cq := by
    by_contra h
    have h := Nat.lt_of_not_le h
    rcases hd4 cq m _ _ _ _ _ _ h c1 m2 (by omega) (by omega) with ⟨d, sd, d1, d2, d3⟩ | ⟨f, f1, f2⟩
    · obtain ⟨-, -, -, -, -, h', -⟩ := id c4
      exact h' ⟨d, sd, d1, Nat.lt_trans d2 m5.2, d3⟩
    · have := c4.first c1 f1
      have := shb_lt f2
      omega
  have c8 : cq < j := by
    rcases Nat.lt_trichotomy cq j with h | rfl | h
    · exact h
    · exact (kc (Option.some.inj (hk.symm.trans c5))).elim
    · exact (new ⟨hn, cq, bq, sq, lq, .inr ⟨h, c6⟩, c1, c2, c3⟩).elim
  have c9 : tr.arrives cq = none := Option.eq_none_iff_forall_ne_some.mpr fun k' h => by
    obtain ⟨_, _, h⟩ := arrives_some h
    rw [thread_drain h] at c5; cases c5
  rcases hd4 cr cq _ _ _ _ _ _ (by omega) r1 c1 (by omega) (by omega) with ⟨d, sd, d1, d2, d3⟩ | ⟨f, f1, f2⟩
  · rcases Nat.lt_trichotomy d q with h | rfl | h
    · obtain ⟨-, -, -, -, -, h', -⟩ := id r4
      exact h' ⟨d, sd, d1, h, d3⟩
    · obtain ⟨h, -⟩ := q2.thread q1
      unfold STrace.thread at h
      rw [d3] at h; cases h
    · exact q4 ⟨d, sd, h, Nat.lt_trans d2 c8, d3⟩
  · obtain ⟨b', s', l', g1, -, -, g2⟩ := id r4
    obtain ⟨rfl, -, -⟩ := r1.same g1
    have g3 : SHb tr img q cq := by
      rcases g2 f f1.1 f1.ends f1.2.2 with rfl | g3
      · exact f2
      · exact g3.trans f2
    exact kc (Option.some.inj ((q5 cq g3 c8 c9).symm.trans c5))

/-- **Whole units over S.** A run from the start that is memory safe, whose accesses to words others reach are marked,
    without a restored snapshot or a stop taking effect and on hardware that resets no thread alone, has whole units. -/
theorem SRun.whole {t : SState} (hr : SRun img os hw (SState.start os) tr t) (hm : MemSafe tr img)
    (hd : Disjoint tr img) (hs : SharedMarked tr img hw)
    (hres : ∀ (i : Nat) (s : SState), tr[i]? ≠ some (s, SEv.restore))
    (hstop : tr.Unstopped) (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hunm : ∀ n args, os.unmaps n args = img.io.unmaps n args) (hload : os.loaded = img.loaded)
    (hfill : ∀ hist n args view mapped r ps, os.answer hist n args view mapped r ps → ∀ p ∈ ps, ∃ a len,
      img.io.fills n args = some (a, len) ∧ a ≤ p.addr ∧ p.addr + p.bytes.length ≤ a + len)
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
  have hun : ∀ n args p, os.unmaps n args = some p → img.io.unmaps n args = some p := fun n args p h =>
    (hunm n args).symm.trans h
  have marks := hs i acc s c rip k1 hi k6
  -- the word was allocated anew between the two steps: the unit ended there, or before
  by_cases new : Renewed tr img i j acc.addr
  · obtain ⟨-, m, b, n, l, m1, m2, m3, m4⟩ := new
    obtain ⟨_, _, _, o0⟩ := id m2
    obtain ⟨sm, em, cm, n1, n2, n3, n4, -⟩ := region_shown (os := os) (hw := hw) o0 rfl
    by_cases h : cm = c
    · exact ⟨m, _, mapped n1, m1, Or.inl ⟨n3.trans (congrArg some h), n4⟩⟩
    · obtain ⟨m', ⟨sz, ez⟩, o1, o2, o3⟩ :=
        hr.regionsWhole hm hd hs i m m c rip acc.addr b n l s acc hi h2 k1 (Nat.le_refl _)
        (by omega) (Or.inl rfl) m2 m3 (by omega) (fun h' => h (Option.some.inj (n2.symm.trans h')))
      refine ⟨m', _, mapped o1, by omega, o3.imp id fun h => ?_⟩
      cases ez <;> exact h
  have others : ∀ {z : STouch}, z ∈ tr.touches img j → z.outside = true ∨ z.who ≠ c → z.addr ≤ a →
      a < z.addr + z.len → False := fun {z} h1 h2 h3 h4 =>
    k7 (marks (Or.inl ⟨j, z, h1, h2.imp_right fun h h' => h (h'.trans k2), by omega, by omega, new⟩))
  have flushed : ∀ {k b : Nat}, (k, b) ∈ s'.flushing → k ≠ c → b ≤ a → a < b + 8 → False := fun h1 h2 h3 h4 => by
    obtain ⟨q, u, d, w, h5, h6, h7⟩ := hr.flushed hres _ hj h1
    subst h7
    have h8 : 8 * w + 8 ≤ 64 := Nat.mul_le_mul_left 8 h6
    exact k7 (marks (Or.inr (Or.inr (Or.inr ⟨q, u, _, d, h5, fun h => h2 (h.trans k2),
      Nat.lt_of_le_of_lt ((Nat.le_add_right _ _).trans h3) k4,
      Nat.lt_of_le_of_lt k3 (h4.trans_le ((Nat.le_of_eq (Nat.add_assoc _ _ _)).trans (Nat.add_le_add_left h8 _)))⟩))))
  obtain ⟨w', hy, -⟩ := hr.at_ hj
  cases e' with
  | exec k rip' =>
      obtain ⟨acc', m1, m2, m3, m4, -⟩ := exec_access hj hy h6
      exact (others (STrace.access_touches m1) (.inr fun h => h3 (congrArg some (m2.symm.trans h))) m3 m4).elim
  | drain k p =>
      obtain ⟨m1, m2⟩ := (@decide_eq_true_iff _ (_)).mp h6
      obtain ⟨_, m3⟩ : ∃ a, (⟨k, false, p.addr, p.bytes.length, true, a⟩ : STouch) ∈ tr.touches img j := by
        unfold STrace.touches; rw [hj]; exact ⟨_, List.mem_singleton.mpr rfl⟩
      exact (others m3 (.inr fun h => h4 (congrArg some h)) m1 m2).elim
  | flushDone k b =>
      obtain ⟨m1, m2, -⟩ := (@decide_eq_true_iff _ (_)).mp h6
      cases hy with
      | flushDone m3 => exact (flushed m3 (fun h => h4 (congrArg some h)) m1 m2).elim
  | flushTorn k b mask =>
      obtain ⟨m1, m2, -⟩ := (@decide_eq_true_iff _ (_)).mp h6
      cases hy with
      | flushTorn _ m3 => exact (flushed m3 (fun h => h4 (congrArg some h)) m1 m2).elim
  | trap k =>
      exact (hm.traps j s' k hj).elim
  | outside party b v =>
      have m1 : b = a := eq_of_beq h6
      subst m1
      have m2 : (⟨party, true, b, 1, true, true⟩ : STouch) ∈ tr.touches img j := by
        unfold STrace.touches; rw [hj]; exact List.mem_singleton.mpr rfl
      exact (others m2 (.inl rfl) (Nat.le_refl _) (Nat.lt_succ_self _)).elim
  | outsideRead party b =>
      have m1 : b = a := eq_of_beq h6
      subst m1
      have m2 : (⟨party, true, b, 1, false, true⟩ : STouch) ∈ tr.touches img j := by
        unfold STrace.touches; rw [hj]; exact List.mem_singleton.mpr rfl
      exact (others m2 (.inl rfl) (Nat.le_refl _) (Nat.lt_succ_self _)).elim
  | undWrite party b v => exact (hm.untouched.write j s' party b v hj).elim
  | undRead party b => exact (hm.untouched.read j s' party b hj).elim
  | resetDev k =>
      cases hy with
      | resetDev m1 => rw [h30] at m1; cases m1
  | call k n args r ps =>
      have kc : k ≠ c := fun h => h3 (congrArg some h)
      have own : ∀ {b len : Nat} {w : Bool}, (⟨k, false, b, len, w, false⟩ : STouch) ∈ tr.touches img j → b ≤ a →
          a < b + len → False := fun h h' h'' => others h (.inr kc) h' h''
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
        obtain ⟨q, base, size, label, n1, n2, n3, n4, n5, -⟩ := hm.accessLive k1 k6
        obtain ⟨b₀, s₀, l₀, n0, n6, n7, n8⟩ := id n4
        obtain ⟨rfl, rfl, rfl⟩ := n1.same n0
        obtain ⟨kd, pp, ly, q1⟩ := id n1
        obtain ⟨sq, eq, kq, q3, q4, q5, q6, -⟩ := region_shown (os := os) (hw := hw) q1 rfl
        have qi := shb_lt n6
        have qmark : kq ≠ c → False := fun h => k7 (marks (Or.inr (Or.inr (Or.inl
          ⟨q, base, size, label, kq, n1, n4, n2, n3, fun h' => h (h'.trans k2), Or.inl q4⟩))))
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
          · exact (k7 (marks (Or.inr (Or.inr (Or.inl ⟨q, base, size, label, kf, n1, n4, n2, n3,
              fun h' => h (h'.trans k2), Or.inr ⟨f, f6, g4, f2, f4, fun m sm kk h6 h7 h8 =>
                stop ⟨m, sm, h6, h7.trans (f5.trans u2), Or.inr ⟨kk, by rw [← k2]; exact h8⟩⟩⟩⟩))))).elim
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
                    refine (new (hr.renewed ⟨hres, hm.traps, fun n args r => by
                        rw [Os.drains, SysIO.drains, hmap, hunm]⟩ (hr.cold h30) hstop hm hd hfill k1 k6 k3 k4
                      (fun cq bq sq lq c1 c2 c3 c4 => ?_) (fun q z z1 z2 z3 z4 z5 => ?_) hj
                      (by unfold STrace.thread; rw [hj]; rfl) (fun h => kc (h.trans k2)) m2 m3 m4 m5)).elim
                    · obtain ⟨kd, pp, ly, c5⟩ := id c1
                      obtain ⟨-, -, kq, -, c6, -⟩ := region_shown (os := os) (hw := hw) c5 rfl
                      by_contra h
                      exact k7 (marks (Or.inr (Or.inr (Or.inl ⟨cq, bq, sq, lq, kq, c1, c2, c3, c4,
                        fun h' => h (c6.trans (congrArg some h')), Or.inl c6⟩))))
                    · by_contra h
                      exact k7 (marks (Or.inl ⟨q, z, z1, .inr z3, by omega, by omega, h⟩))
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
  h i acc s k rip ha hi hl (Or.inr (Or.inr (Or.inl ⟨c, base, size, label, k', h1, h2, h3, h4, h6, Or.inl h5⟩)))

/-- An access to a line another thread flushes is marked, so the refinement shows it. -/
theorem SharedMarked.flushed (h : SharedMarked tr img hw) {i j k rip k' a : Nat} {s s' : SState} {acc : SAccess}
    (ha : tr.access img i = some acc) (hi : tr[i]? = some (s, SEv.exec k rip)) (hl : acc.locked = false)
    (h1 : tr[j]? = some (s', SEv.flush k' a)) (h2 : k' ≠ acc.thread) (h3 : a / 64 * 64 < acc.addr + 8)
    (h4 : acc.addr < a / 64 * 64 + 64) : img.ann rip = some .shared ∨ isAtomicMark (img.ann rip) = true :=
  h i acc s k rip ha hi hl (Or.inr (Or.inr (Or.inr ⟨j, s', k', a, h1, h2, h3, h4⟩)))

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
