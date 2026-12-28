module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Safety.Buffers

/-
  **What others can see is marked** (`Cast.sharedMarked`): an access without a mark lies in memory of its thread alone
  (`Cast.alone`), which no other thread touches while it is there (`Cast.none_else`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S (LiveAt Allocates)
open Gabbro.Core.S.Ledger (How Sites Sight Book Annals bufOf)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {a b i j k l m n rip : Nat} {r : Nat × Nat}
  {s : S.SState} {x y : S.SAccess} {tr : S.STrace} {needs : Nat → List Nat}

/-- Two words with a common byte are one. -/
theorem WordIn.one {q : Nat × Nat} (h : WordIn a r) (h' : WordIn b q) (h1 : a < b + 8) (h2 : b < a + 8) : a = b := by
  obtain ⟨z, rfl, _⟩ := h
  obtain ⟨w, rfl, _⟩ := h'
  have go : ∀ {z w}, 8 * z < 8 * w + 8 → z ≤ w := fun {z w} h =>
    Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := 8) (by rw [Nat.mul_succ]; exact h))
  rw [Nat.le_antisymm (go h1) (go h2)]

/-- A word lies in one of two regions that are apart. -/
theorem Off.no_word {q : Nat × Nat} (h : Off r q) (h1 : WordIn a r) (h2 : WordIn a q) : False := by
  obtain ⟨z, rfl, h3, h4⟩ := h2
  exact h.no_byte h1 (Nat.mul_le_mul_left 8 h3)
    (by rw [← Nat.mul_add]; exact Nat.mul_lt_mul_of_pos_left h4 (Nat.succ_pos 7))
    ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos 7)⟩

theorem WordIn.low (h : WordIn a r) : 8 * r.1 ≤ a ∧ a + 8 ≤ 8 * r.1 + 8 * r.2 := by
  obtain ⟨z, rfl, h3, h4⟩ := h
  exact ⟨Nat.mul_le_mul_left 8 h3, up' h4⟩

section run

variable {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState} (O : Z.Ok img os hw Q) (R : Z.Orders needs)
  (P : Z.Plots img.decl.locks) (N : Z.Racked) (G : Z.Gives) (hap : S.Ledger.Apart os) (h0 : Z.entry 0 = 0)
  (hz : img.decl.ctxOf (0, 0) = some 0) (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V)
  (hp : ∀ i b, tr.op img i ≠ some (.protect b)) (hw' : ∀ i d, tr.op img i ≠ some (.switchDomain d))
  (F : Reticent img) (H : Z.Grounds img.decl.locks) (hE : S.LockExclusive tr img) (hl : img.loaded = os.loaded)
  (hd : ∀ x, S.Taint.inDurable img x = false) (hW : ∀ i, S.LFlows (tr.writeLabel img i) 0)

include O R P N G hap h hp hw' F H

/-- **An access without a mark lies in a region of its thread that is no place of a lock.** -/
theorem Cast.alone (hx : tr.access img i = some x) (hq : tr[i]? = some (s, .exec k rip)) (h1 : x.locked = false)
    (h2 : img.ann rip ≠ some .shared) : k = x.thread ∧ ∃ m r, Made tr img i m k r ∧ LiveAt tr img m i ∧
      WordIn x.addr r ∧ ∀ l ∈ Z.locks, r ≠ Z.seat l := by
  obtain ⟨_, _, t, c, hq', h3, h4, ⟨h5, _⟩ | ⟨_, h5⟩⟩ := access_exec hx
  · cases h1.symm.trans h5
  cases hq.symm.trans hq'
  refine ⟨rfl, ?_⟩
  have hi := (List.getElem?_eq_some_iff.mp hq).1
  have hk : tr.thread i = some x.thread := by rw [S.STrace.thread, hq]; rfl
  obtain ⟨rfl, k, o, μ, ν, t1, t', y, T, hc, ht⟩ := Cast.at_turn O R h hq nofun
  cases hk.symm.trans (thread_how hq T.stepped.how)
  cases h3.symm.trans T.stepped.before
  have h6 : rip = t.rip := by
    have h6 := T.stepped.step
    generalize V (i + 1) = s' at h6
    cases h6 with
    | exec b1 => cases b1.symm.trans h3; rfl
  subst h6
  have h7 := (T.reached F h4 h5).resolve_right fun h8 => h2 h8.1
  obtain ⟨_, r, a1, a2, a3⟩ := h7.region O N H hc ht
  obtain ⟨m, b1, b2, _⟩ := Cast.own_region O R P N G hap h hp hw' hk h3 T.runs a1
  refine ⟨m, r, b1, b2, a2, fun l hl' he => ?_⟩
  have h8 := (O.latched.under (.cell l) hl').2.1
  rcases a3 with rfl | a3
  · have h9 := P.first (.cell l) hl' _ hc
    rw [show (Z.img (γ i x.thread).ctx).base = (Z.seat l).1 from congrArg Prod.fst he] at h9
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h9)
  · have h9 := (Cast.fates O R P N hap h i (Nat.le_of_lt hi)).1.high h3 T.runs r a3
    rw [he] at h9
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h8 h9)

include h0 hz hE hl hd hW

/-- **No other thread touches memory of a thread alone while it is there**: before one does, the word is made anew. -/
theorem Cast.none_else (M : Made tr img i m k r) (hr : ∀ l ∈ Z.locks, r ≠ Z.seat l)
    (hn : ∀ b z l, ¬ Allocates tr img i b z l) (ha : WordIn a r) (hy : tr.access img n = some y) (hne : y.thread ≠ k)
    (h1 : a < y.addr + 8) (h2 : y.addr < a + 8) (h3 : m ≤ n) : ∃ c b z l, i < c ∧ c < n ∧ Allocates tr img c b z l ∧
      b ≤ a ∧ a + 8 ≤ b + z := by
  obtain ⟨s, rip, t, _, hq, ht, _⟩ := access_exec hy
  have hn' := (List.getElem?_eq_some_iff.mp hq).1
  have hk : tr.thread n = some y.thread := by rw [S.STrace.thread, hq]; rfl
  obtain ⟨rfl, k', o, μ, ν, t1, t', _, T, _⟩ := Cast.at_turn O R h hq nofun
  cases hk.symm.trans (thread_how hq T.stepped.how)
  have h3 : m < n := Nat.lt_of_le_of_ne h3 fun he => hne (Option.some.inj (hk.symm.trans (he ▸ M.thread)))
  obtain ⟨u, a1, a2, a3, a4⟩ : ∃ u, m < u ∧ u ≤ i ∧ u ≤ n ∧ (u = n ∨ u = i) := by
    rcases Nat.le_total n i with h4 | h4
    · exact ⟨n, h3, h4, Nat.le_refl n, .inl rfl⟩
    · exact ⟨i, M.lt, Nat.le_refl i, h4, .inr rfl⟩
  have hu := Nat.le_trans a3 (Nat.le_of_lt hn')
  obtain ⟨v, b1, b2, b3⟩ := Cast.maker_has O R P N hap h (M.earlier a1 a2) hu
  have E := (Cast.fates O R P N hap h u hu).1
  rcases Cast.accessed O R P N G hap h0 hz h hp hw' F H hE hl hd hW hy with ⟨c, j, q, c1, c2, _, c3⟩ | ⟨l, c1, c2⟩
  · cases ha.one c2 h1 h2
    rcases Nat.lt_or_ge c u with h4 | h4
    · exfalso
      obtain ⟨v', d1, d2, d3⟩ := Cast.maker_has O R P N hap h (c1.earlier h4 a3) hu
      rcases E.off O.latched P b1 b2 d1 d2 b3.owns d3.owns with ⟨rfl, rfl⟩ | h5
      · rcases c3 with c3 | ⟨_, l, h6, h7⟩
        · obtain ⟨_, h6⟩ := Cast.opened O R P N hap h n (Nat.le_of_lt hn') _ t1 r T.stepped.before T.runs c3
          exact hne (h6.same c1 rfl).2
        · exact hr l h6 h7
      · exact h5.no_word ha c2
    · rcases a4 with rfl | rfl
      · exact absurd c1.lt (Nat.not_lt_of_le h4)
      · refine ⟨c, _, _, _, Nat.lt_of_le_of_ne h4 fun he => hn _ _ _ (he ▸ c1.alloc), c1.lt, c1.alloc, c2.low⟩
  · cases ha.one c2 h1 h2
    refine (Off.no_word ?_ ha c2).elim
    rcases b3.owns with h4 | h4
    · exact h4.no_lock O.latched P (E.mem b1) c1
    · have h5 := (O.latched.under (.turn l) c1).2.1
      rw [P.pair l c1] at h5
      exact .inr (Nat.le_trans h5 (E.high b1 b2 _ h4))

/-- **What others can see is marked.** -/
theorem Cast.sharedMarked (hD : S.Disjoint tr img) (hno : ∀ i b, tr.op img i ≠ some (.revoke b)) :
    S.SharedMarked tr img hw := by
  intro i x s k rip hx hq h1 hor
  refine .inl (Classical.byContradiction fun h2 => ?_)
  obtain ⟨rfl, m, r, M, hv, hw₁, hr⟩ := Cast.alone O R P N G hap h hp hw' F H hx hq h1 h2
  have hi := (List.getElem?_eq_some_iff.mp hq).1
  have hop : ∀ b z l, ¬ Allocates tr img i b z l := fun b z l ⟨_, _, _, h3⟩ => by
    obtain ⟨_, _, t, c, hq', h4, h5, ⟨h6, _⟩ | ⟨_, h6⟩⟩ := access_exec hx
    · cases h1.symm.trans h6
    cases hq.symm.trans hq'
    obtain ⟨rfl, k, o, μ, ν, t1, t', y, T, hc, ht⟩ := Cast.at_turn O R h hq nofun
    rw [S.Ledger.op_read hq T.stepped.step T.stepped.before T.stepped.how] at h3
    have hk : tr.thread i = some x.thread := by rw [S.STrace.thread, hq]; rfl
    cases hk.symm.trans (thread_how hq T.stepped.how)
    cases h4.symm.trans T.stepped.before
    have h7 : rip = t.rip := by
      have h6 := T.stepped.step
      generalize V (i + 1) = s' at h6
      cases h6 with
      | exec b1 => cases b1.symm.trans h4; rfl
    subst h7
    cases h8 : img.ann t.rip with
    | none => rw [h8] at h3; cases h3
    | some q =>
      have h9 := F _ _ _ h8 (fun h10 => h2 (h10 ▸ h8)) h5 t
      cases h9.symm.trans h6
  have key : ∀ {n y}, tr.access img n = some y → y.thread ≠ x.thread → x.addr < y.addr + 8 → y.addr < x.addr + 8 →
      m ≤ n → ∃ c b z l, i < c ∧ c < n ∧ Allocates tr img c b z l ∧ b ≤ x.addr ∧ x.addr + 8 ≤ b + z :=
    Cast.none_else O R P N G hap h0 hz h hp hw' F H hE hl hd hW M hr hop hw₁
  have anew : ∀ {j c b z l}, i < c ∧ c < j ∨ j < c ∧ c < i → Allocates tr img c b z l → b ≤ x.addr →
      x.addr + 8 ≤ b + z → S.Renewed tr img i j x.addr := fun h3 h4 h5 h6 =>
    ⟨fun a _ _ => by rw [hd]; exact nofun, _, _, _, _, h3, h4, h5, h6⟩
  have old : ∀ {j}, j < m → S.Renewed tr img i j x.addr := fun h3 =>
    anew (.inr ⟨h3, M.lt⟩) M.alloc hw₁.low.1 hw₁.low.2
  rcases hor with ⟨j, y, a1, a2, a3, a4, a5⟩ | ⟨_, _, _, _, a1⟩ | ⟨c, b, z, l, k', a1, a2, a3, a4, a5, a6⟩ |
    ⟨j, _, _, _, a1, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, a1, _⟩
  · obtain ⟨b1, b2⟩ := Cast.touched O R h a1
    replace a2 : y.who ≠ x.thread := a2.resolve_left fun h3 => nomatch b1.symm.trans h3
    rcases b2 with ⟨y', c1, c2, c3, c4⟩ | ⟨s', p, c1, c2, c3⟩ | ⟨c1, c2⟩
    · rw [c3, c4] at a3
      rw [c3] at a4
      rcases Nat.lt_or_ge j m with h3 | h3
      · exact a5 (old h3)
      · obtain ⟨c, b, z, l, d1, d2, d3, d4, d5⟩ := key c1 (c2 ▸ a2) a3 a4 h3
        exact a5 (anew (.inl ⟨d1, d2⟩) d3 d4 d5)
    · rw [c2, c3] at a3
      rw [c2] at a4
      rcases Nat.lt_or_ge j m with h3 | h3
      · exact a5 (old h3)
      have hj := (List.getElem?_eq_some_iff.mp c1).1
      obtain ⟨rfl, d1, _⟩ := Cast.went h hj c1
      have d2 : p ∈ bufOf (V j) y.who := by
        generalize V (j + 1) = s'' at d1
        cases d1 with
        | drain e1 e2 => rw [S.Ledger.bufOf_some e1, e2]; exact .head _
      have long : p.bytes.length = 8 := by
        rcases Cast.buffered h (Nat.zero_le j) (Nat.le_of_lt hj) d2 with d3 | ⟨_, _, _, _, _, _, _, _, d3⟩
        · rw [h.state] at d3
          exact (S.Ledger.start_buf d3).elim
        · exact d3
      rcases Cast.buffered h h3 (Nat.le_of_lt hj) d2 with d3 | ⟨n, y', d3, d4, d5, d6, _, d7, _⟩
      · obtain ⟨w, e1, e2, e3⟩ := hw₁
        obtain ⟨b, e4, e5, e6, e7⟩ : ∃ b, x.addr ≤ b ∧ b < x.addr + 8 ∧ p.addr ≤ b ∧ b < p.addr + p.bytes.length := by
          rcases Nat.le_total x.addr p.addr with h4 | h4
          · exact ⟨p.addr, h4, a4, Nat.le_refl _, Nat.lt_add_of_pos_right (by rw [long]; exact Nat.succ_pos 7)⟩
          · exact ⟨x.addr, Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos 7), h4, a3⟩
        have e8 := WordIn.low ⟨w, e1, e2, e3⟩
        exact (Cast.fresh O R P N G hap h0 hz h hp hw' F H hE hl hd hW M.alloc (Nat.le_trans e8.1 e4)
          (Nat.lt_of_lt_of_le e5 e8.2)).2 _ p d3 ⟨e6, e7⟩
      · rw [long, d7] at a3
        rw [d7] at a4
        obtain ⟨c, b, z, l, e1, e2, e3, e4, e5⟩ := key d5 (d6 ▸ a2) a3 a4 d3
        exact a5 (anew (.inl ⟨e1, Nat.lt_trans e2 d4⟩) e3 e4 e5)
    · rw [c1, c2] at a3
      cases a3
  · obtain ⟨_, _, _, _, _, _, _, _, h2, h3⟩ := window_call a1
    rw [(Cast.meek O R h h2).2] at h3
    cases h3
  · have h3 := hw₁.low
    have lt : ∀ {a b c : Nat}, a ≤ b → b + 8 ≤ c → a < c := fun h4 h5 =>
      Nat.lt_of_le_of_lt h4 (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 7)) h5)
    cases hD.2.2.1 i c m _ _ _ _ _ _ a2 hv a1 M.alloc (lt a3 h3.2) (lt h3.1 a4)
    rcases a6 with a6 | ⟨f, b1, b2, b3, b4, _⟩
    · exact a5 (Option.some.inj (a6.symm.trans M.thread))
    · obtain ⟨k₁, _, c1, _, _, c2⟩ := Cast.ended_by O R P N hap h a1 (Nat.lt_trans M.lt b1) b3 fun c a l d1 d2 =>
        b4 c a l d1 d2
      cases c1.symm.trans b2
      exact a5 (Option.some.inj (c2.thread.symm.trans M.thread))
  · exact Cast.no_flush h a1
  · exact hno _ _ a1

end run

end Gabbro.Core.Lang.M0a.OnS
