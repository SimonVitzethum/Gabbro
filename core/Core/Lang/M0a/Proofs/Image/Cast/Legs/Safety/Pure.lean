module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Safety.Makes

/-
  **A new region reads zero to every thread** (`Cast.fresh`): what is still to be made is unwritten (`Cast.Pure`), for
  each access lies in a region that was made, or in the words of a lock.
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

/-- What a call maps nobody owned. -/
theorem Act.mapped_free {tr : STrace} {img : SImage} {os : Os} {W : Sites} {B B' : Book} {s s' : SState}
    {a b k n nn len r : Nat} {args : List Nat} (h : Act tr img os W n B s (.call k nn args r []) s' B')
    (hm : os.maps nn args r = some (a, len)) (hb : a ≤ b ∧ b < a + len) : B.own b = none := by
  generalize he : SEv.call k nn args r [] = e at h
  cases h with
  | run _ _ h1 | take _ _ h1 | join _ _ h1 =>
    subst he
    cases h1.2.2.1.symm.trans hm
  | drain h1 | look h1 | enter h1 | leave h1 | crash h1 => cases he.trans h1
  | start _ h1 _ h2 | finish h1 _ _ h2 | lose h1 _ _ h2 =>
    cases he.trans h1
    cases h2.symm.trans hm
  | gain h1 _ _ h2 _ _ _ _ h3 =>
    cases he.trans h1
    cases h2.symm.trans hm
    exact h3 b hb

end Gabbro.Core.S.Ledger

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S (Allocates CrashBetween)
open Gabbro.Core.S.Ledger (How Sites Sight Few Book Annals howOf Unwritten)

/-- What is still to be made before step `n` is unwritten: each region at a fixed place that no step made since the last
    crash, and the room a call mapped for a running thread. -/
structure Cast.Pure (Z : Cast) (tr : S.STrace) (img : S.SImage) (γ : Nat → Tale) (s : S.SState) (n : Nat) : Prop where
  fixed : ∀ c r, Z.mem c → Z.Fixed c r → (∀ m < n, Smooth tr m n → ∀ a l, ¬ Allocates tr img m (8 * r.1) a l) →
    ∀ b, 8 * r.1 ≤ b → b < 8 * r.1 + 8 * r.2 → Unwritten s b
  room : ∀ k u c z, s.threads k = some u → u.done = false → (γ k).due = .room c z →
    ∀ b, 8 * c ≤ b → b < 8 * c + 8 * z → Unwritten s b

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {a b c i j k l m n z : Nat} {u : S.Thread}
  {r q : Nat × Nat} {tr : S.STrace} {needs : Nat → List Nat} {x : S.SAccess}

/-- A word of one region has no byte of a region apart from it. -/
theorem Off.no_byte (h : Off r q) (h1 : WordIn a r) (h2 : 8 * q.1 ≤ b) (h3 : b < 8 * q.1 + 8 * q.2) :
    ¬ (a ≤ b ∧ b < a + 8) := fun ⟨h4, h5⟩ => by
  obtain ⟨w, rfl, h6, h7⟩ := h1
  rcases h with h | h
  · have h8 : 8 * (w + 1) ≤ 8 * q.1 := Nat.mul_le_mul_left 8 (Nat.le_trans h7 h)
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h5 (Nat.le_trans h8 h2))
  · rw [← Nat.mul_add] at h3
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h3 (Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_trans h h6)) h4))

section run

variable {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState} (O : Z.Ok img os hw Q) (R : Z.Orders needs)
  (P : Z.Plots img.decl.locks) (N : Z.Racked) (G : Z.Gives) (hap : S.Ledger.Apart os) (h0 : Z.entry 0 = 0)
  (hz : img.decl.ctxOf (0, 0) = some 0) (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V)
  (hp : ∀ i b, tr.op img i ≠ some (.protect b)) (hw' : ∀ i d, tr.op img i ≠ some (.switchDomain d))
  (F : Reticent img) (H : Z.Grounds img.decl.locks) (hE : S.LockExclusive tr img) (hl : img.loaded = os.loaded)
  (hd : ∀ x, S.Taint.inDurable img x = false) (hW : ∀ i, S.LFlows (tr.writeLabel img i) 0)

include O R P N G hap h0 hz h hp hw' F H hE hl hd hW

/-- An access lies in a region that was made, of its thread or the place of a lock, or in the words of a lock. -/
theorem Cast.accessed (hx : tr.access img i = some x) : (∃ m j r, Made tr img i m j r ∧ WordIn x.addr r ∧
    (γ i x.thread).due = .no ∧ (Z.Hand (γ i x.thread) r ∨ Z.Fixed 0 r ∧ ∃ l ∈ Z.locks, r = Z.seat l)) ∨
      ∃ l ∈ Z.locks, WordIn x.addr (Z.latch (.next l), 2) := by
  cases h1 : x.locked with
  | false =>
    obtain ⟨m, j, r, a1, _, _, a2, a3, a4⟩ := Cast.reached O R P N G hap h0 hz h hp hw' F H hE hx h1
    exact .inl ⟨m, j, r, a1, a2, a3, a4⟩
  | true =>
    obtain ⟨_, h2, _, l, b, n, h3, h4, h5, _⟩ := Cast.on_lock O R P N hap h H hl hd (hW i) hx h1
    obtain ⟨l', h6, h7⟩ := (H.locks _).mp h3
    cases h7
    refine .inr ⟨l, h6, x.addr / 8, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2)).symm, ?_, ?_⟩
    · exact (Nat.le_div_iff_mul_le (Nat.succ_pos 7)).mpr (by rw [Nat.mul_comm]; exact h4)
    · refine (Nat.div_lt_iff_lt_mul (Nat.succ_pos 7)).mpr ?_
      rw [Nat.mul_comm, Nat.mul_add]
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 7)) h5

/-- No access touches a region at a fixed place before it is made. -/
theorem Cast.spares_fixed (hx : tr.access img i = some x) (hc : Z.mem c) (hf : Z.Fixed c r)
    (h1 : ∀ m < i, Smooth tr m i → ∀ a l, ¬ Allocates tr img m (8 * r.1) a l) (h2 : 8 * r.1 ≤ b)
    (h3 : b < 8 * r.1 + 8 * r.2) : ¬ (x.addr ≤ b ∧ b < x.addr + 8) := by
  obtain ⟨s, rip, t, _, hq, ht, _⟩ := access_exec hx
  have hi := (List.getElem?_eq_some_iff.mp hq).1
  obtain ⟨rfl, k, o, μ, ν, t1, t', _, T, _⟩ := Cast.at_turn O R h hq nofun
  have hk : tr.thread i = some x.thread := by rw [S.STrace.thread, hq]; rfl
  cases hk.symm.trans (thread_how hq T.stepped.how)
  have E := (Cast.fates O R P N hap h i (Nat.le_of_lt hi)).1
  rcases Cast.accessed O R P N G hap h0 hz h hp hw' F H hE hl hd hW hx with ⟨m, j, q, a1, a2, _, a3⟩ | ⟨l, a1, a2⟩
  · refine Off.no_byte ?_ a2 h2 h3
    have go : ∀ {d}, Z.mem d → Z.Fixed d q → Off q r := fun hd h4 =>
      (h4.off O.latched P hf hd hc).resolve_left fun h5 => h1 m a1.lt a1.smooth _ _ (h5.2 ▸ a1.alloc)
    rcases a3 with a3 | a3
    · rcases a3.owns with h4 | h4
      · exact go (E.mem T.stepped.before) h4
      · exact E.room_off O.latched P T.stepped.before T.runs h4 hf hc
    · exact go O.main a3.1
  · exact Off.no_byte (hf.no_lock O.latched P hc a1).symm a2 h2 h3

/-- No access touches a room before it is made. -/
theorem Cast.spares_room (hx : tr.access img i = some x) (hu : (V i).threads k = some u) (hd' : u.done = false)
    (h1 : (γ i k).due = .room c z) (h2 : 8 * c ≤ b) (h3 : b < 8 * c + 8 * z) :
    ¬ (x.addr ≤ b ∧ b < x.addr + 8) := by
  obtain ⟨s, rip, t, _, hq, ht, _⟩ := access_exec hx
  have hi := (List.getElem?_eq_some_iff.mp hq).1
  obtain ⟨rfl, k', o, μ, ν, t1, t', _, T, _⟩ := Cast.at_turn O R h hq nofun
  have hk : tr.thread i = some x.thread := by rw [S.STrace.thread, hq]; rfl
  cases hk.symm.trans (thread_how hq T.stepped.how)
  have E := (Cast.fates O R P N hap h i (Nat.le_of_lt hi)).1
  have hr : (c, z) ∈ (γ i k).rooms := by
    obtain ⟨L, h4⟩ := E.due hu hd' c z h1
    rw [Tale.rooms, h1]
    show (c, z) ∈ (γ i k).line.rooms
    rw [h4]
    exact .head _
  rcases Cast.accessed O R P N G hap h0 hz h hp hw' F H hE hl hd hW hx with ⟨m, j, q, a1, a2, a3, a4⟩ | ⟨l, a1, a2⟩
  · refine Off.no_byte (q := (c, z)) ?_ a2 h2 h3
    rcases a4 with a4 | a4
    · rcases a4.owns with h4 | h4
      · exact (E.room_off O.latched P hu hd' hr h4 (E.mem T.stepped.before)).symm
      · refine (E.off O.latched P T.stepped.before T.runs hu hd' (.inr h4) (.inr hr)).resolve_left fun h5 => ?_
        rw [h5.1] at a3
        cases a3.symm.trans h1
    · exact (E.room_off O.latched P hu hd' hr a4.1 O.main).symm
  · refine Off.no_byte (r := (Z.latch (.next l), 2)) (q := (c, z)) (.inl ?_) a2 h2 h3
    have h4 := (O.latched.under (.turn l) a1).2.1
    rw [P.pair l a1] at h4
    exact Nat.le_trans h4 (E.high hu hd' _ hr)

/-- **What is still to be made is unwritten.** -/
theorem Cast.pure : ∀ n ≤ tr.length, Z.Pure tr img (γ n) (V n) n := by
  have fresh : ∀ {c d w}, (Z.start c).due ≠ .room d w := fun {c d w} h1 => by
    replace h1 : (if (Z.img c).marked = 0 then Due.no else .before) = .room d w := h1
    split at h1 <;> cases h1
  intro n
  induction n with
  | zero =>
    refine fun _ => ⟨fun _ _ _ _ _ b _ _ => ?_, fun k u c z _ _ h1 => ?_⟩
    · rw [h.state]
      exact S.Ledger.start_unwritten O.host.persistent
    · rw [h.tale] at h1
      exact absurd h1 fresh
  | succ n ih =>
    intro hn
    have ih := ih (Nat.le_of_succ_le hn)
    obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[n]? = some q := ⟨_, List.getElem?_eq_getElem hn⟩
    obtain ⟨rfl, hs, ⟨rfl, h2⟩ | ⟨he, h2⟩⟩ := Cast.went h hn hq
    · refine ⟨fun _ _ _ _ _ b _ _ => S.Ledger.crash_unwritten hs O.host.persistent, fun k u c z _ _ h1 => ?_⟩
      rw [h2] at h1
      exact absurd h1 fresh
    have hc : ∀ s, tr[n]? ≠ some (s, .crash) := fun s h3 => by
      cases hq.symm.trans h3
      exact he
    have stay : ∀ {k u c z b}, (V n).threads k = some u → u.done = false → (γ n k).due = .room c z → 8 * c ≤ b →
        b < 8 * c + 8 * z → Unwritten (V (n + 1)) b := fun h3 h4 h5 h6 h7 =>
      (ih.room _ _ _ _ h3 h4 h5 _ h6 h7).step hs he hq fun x hx _ =>
        Cast.spares_room O R P N G hap h0 hz h hp hw' F H hE hl hd hW hx h3 h4 h5 h6 h7
    refine ⟨fun c r h3 h4 h5 b h6 h7 => ?_, fun k u c z hu hd' h1 b h6 h7 => ?_⟩
    · have h5 : ∀ m < n, Smooth tr m n → ∀ a l, ¬ Allocates tr img m (8 * r.1) a l := fun m h8 h9 =>
        h5 m (Nat.lt_succ_of_lt h8) (h9.next hc)
      exact (ih.fixed c r h3 h4 h5 b h6 h7).step hs he hq fun x hx _ =>
        Cast.spares_fixed O R P N G hap h0 hz h hp hw' F H hE hl hd hW hx h3 h4 h5 h6 h7
    · rcases h2 with ⟨h2, h3⟩ | ⟨j, o, μ, ν, t, t', T⟩
      · rw [h3] at h1
        cases h4 : (V n).threads k with
        | some u' =>
          obtain ⟨_, a1, _, _, a2⟩ := Cast.slot h (fun m s a1 a2 => by
            cases Nat.le_antisymm a1 (Nat.le_of_lt_succ a2)
            exact hc s) (Nat.le_succ n) h4 hn
          cases hu.symm.trans a1
          exact stay h4 ((Bool.eq_false_or_eq_true _).resolve_left fun h5 => by cases hd'.symm.trans (a2 h5)) h1 h6 h7
        | none =>
          obtain ⟨_, _, _, _, _, rfl, _⟩ := S.Ledger.calm_none hs he.calm h4 (by rw [hu]; exact nofun)
          cases h2
      rcases T.who hu with ⟨rfl, _⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4, d, _, _, h5⟩
      · cases T.traded O hap with
        | kept _ _ _ h4 => exact stay T.stepped.before T.runs (h4 c z h1).1 h6 h7
        | map _ _ h4 _ _ _ _ h5 h8 =>
          cases h4.symm.trans h1
          subst h5
          refine S.Ledger.maps_unwritten hs (O.host.persistent b) O.host.zeroes h8 ⟨h6, h7⟩ ?_
          obtain ⟨_, hP⟩ := h.passed n hn _ _ hq
          rcases hP.goes with ⟨h9, _⟩ | ⟨_, h9, h10, _⟩
          · cases h9
          · exact hP.world.apart h9 (h10.mapped_free h8 ⟨h6, h7⟩)
        | unmap _ h4 => cases h4.symm.trans h1
      · rw [h5] at h1
        exact stay h4 hd' h1 h6 h7
      · rw [h5] at h1
        exact absurd h1 fresh

/-- **A new region reads zero**, as every thread sees memory. -/
theorem Cast.fresh (h1 : Allocates tr img n a z l) (h2 : a ≤ b) (h3 : b < a + z) : Unwritten (V n) b := by
  obtain ⟨_, op, hop⟩ : ∃ q : Unit, ∃ o, tr.op img n = some o := let ⟨_, _, _, h3⟩ := h1; ⟨(), _, h3⟩
  have hn := S.Ledger.op_lt hop
  obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[n]? = some q := ⟨_, List.getElem?_eq_getElem hn⟩
  obtain ⟨rfl, k, o, μ, ν, t, t', x, T, hx, ht⟩ := Cast.at_turn O R h hq (op_how hq hop)
  have A := Cast.pure O R P N G hap h0 hz h hp hw' F H hE hl hd hW n (Nat.le_of_lt hn)
  have go : ∀ {c r}, Z.mem c → Z.Fixed c r → a = 8 * r.1 → z = 8 * r.2 → Unwritten (V n) b := fun h4 h5 h6 h7 => by
    subst h6 h7
    exact A.fixed _ _ h4 h5 (fun m h6 h7 => Cast.made_once O R P N G hap h H h4 h5 h1 h6 h7) b h2 h3
  cases T.kinds O N H hx ht hq h1 with
  | room f1 f2 f3 =>
    subst f2 f3
    exact A.room k t _ _ T.stepped.before T.runs f1 b h2 h3
  | own _ f2 f3 f4 => exact go hx (.inl ⟨rfl, f4⟩) f2 f3
  | @place c _ _ _ f4 f5 f6 => exact go (r := Z.seat c) O.main (.inr ⟨rfl, rfl, c, f4⟩) f5 f6

end run

end Gabbro.Core.Lang.M0a.OnS
