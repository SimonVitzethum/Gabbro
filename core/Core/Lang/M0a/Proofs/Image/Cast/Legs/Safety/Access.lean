module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Safety.Queued
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Safety.Waited

/-
  Where the loads and stores of a thread lie (`Cast.reached`): in a region it made, or in the place of a lock that was
  handed to its context. Such a region is live at the step, and the thread holds it with the right to write.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S (SHb Allocates EndsRegion CrashBetween HoldsWith LiveAt)
open Gabbro.Core.S.Ledger (How Sites Sight Few Book Annals howOf reach)

/-- An instruction with a mark loads and stores nothing, unless the mark is that of an access to shared memory. -/
def Reticent (img : S.SImage) : Prop :=
  ∀ a o c, img.ann a = some o → o ≠ .shared → img.code a = some c → ∀ t, reach t c = none

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {a i j k l m n : Nat} {x : S.SAccess}
  {s s' : S.SState} {e : S.SEv} {o : How} {μ ν : Sight} {t t' u : S.Thread} {c : S.SInstr} {r : Nat × Nat} {g : Tale}
  {tr : S.STrace} {needs : Nat → List Nat} {ls : List (Nat × Nat × Nat)}

/-- What a load or store of a thread reaches: what its lines may, or the place of a lock they hold. -/
theorem Cast.Turn.reached {γ γ' : Nat → Tale} (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') (F : Reticent img)
    (h1 : img.code t.rip = some c) (h2 : reach t c = some a) : Z.May (γ k) a ∨
      img.ann t.rip = some .shared ∧ ∃ v, Relation.ReflTransGen Hush (γ k).line v ∧
        Lends (Z.img (γ k).ctx) v (γ k).due a := by
  have h3 : μ.t.rip = t.rip := by rw [T.sees]; rfl
  have h4 : ∀ c, reach μ.t c = reach t c := fun c => by rw [T.sees]; cases c <;> rfl
  rcases T.tale with ⟨v, hv, ha⟩ | ⟨h5, _⟩
  · have mark : ∀ {q}, Bears img μ q → q ≠ .shared → False := fun h5 h6 => by
      have h7 := F _ _ _ (h3 ▸ h5.ann) h6 h1 t
      cases h7.symm.trans h2
    have call : ∀ {q n b}, Asks img μ q n b → False := fun h5 => by
      cases h1.symm.trans (h3 ▸ h5.code)
      cases h2
    generalize hg : ({ γ k with line := v } : Tale) = g at ha
    generalize γ' k = g' at ha
    cases ha with
    | held h5 | drop h5 | given h5 | enter h5 | leave h5 | lock _ h5 | unlock _ h5 => exact (mark h5 nofun).elim
    | noted h5 _ h6 =>
      refine (mark h5 fun h7 => ?_).elim
      subst h7
      cases h6 with
      | more _ hx => cases hx
    | map h5 | noRoom h5 | asked h5 | denied h5 | unmap h5 | send h5 | look h5 | miss h5 | wait h5 | intr h5
      | exit h5 | joined _ _ _ h5
      | started _ _ _ h5 | refused _ _ _ h5 => exact (call h5).elim
    | lent h5 h6 =>
      refine .inr ⟨h3 ▸ h5.ann, v, hv, ?_⟩
      have h7 := h6 c a (h3.symm ▸ h1) ((h4 c).trans h2)
      rw [← hg] at h7
      exact h7
  · exact .inl (h5.2 c a (h3.symm ▸ h1) ((h4 c).trans h2))

/-- The word at `a` lies in the region `r`. -/
def WordIn (a : Nat) (r : Nat × Nat) : Prop := ∃ z, a = 8 * z ∧ r.1 ≤ z ∧ z < r.1 + r.2

section run

variable {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState} (O : Z.Ok img os hw Q) (R : Z.Orders needs)
  (P : Z.Plots ls) (N : Z.Racked) (G : Z.Gives) (hap : S.Ledger.Apart os) (h0 : Z.entry 0 = 0)
  (hz : img.decl.ctxOf (0, 0) = some 0) (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V)
  (hp : ∀ i b, tr.op img i ≠ some (.protect b)) (hw' : ∀ i d, tr.op img i ≠ some (.switchDomain d))

include O R P N G hap h hp hw'

/-- A region of its own is live at each step of a thread, which holds it with the right to write. -/
theorem Cast.own_region (hk : tr.thread i = some k) (hu : (V i).threads k = some u) (hd : u.done = false)
    (hr : Z.Hand (γ i k) r) : ∃ m, Made tr img i m k r ∧ LiveAt tr img m i ∧
      HoldsWith tr img k (8 * r.1) i true :=
  let ⟨m, h1⟩ := Cast.opened O R P N hap h i (Nat.le_of_lt (S.Ledger.thread_lt hk)) k u r hu hd hr
  ⟨m, h1, Cast.alive O R P N hap h h1 hk, Cast.owned O R P N G hap h hp hw' h1 hk hu hd hr⟩

omit R P G hap h0 hz h hp hw' in
/-- What the lines may reach lies in the private memory of the thread, or in a room. -/
theorem Cast.May.region (H : Z.Grounds ls) (hc : Z.mem g.ctx) {y : List Exchange} (ht : Z.Tells g y)
    (hm : Z.May g a) : g.due = .no ∧ ∃ r, Z.Hand g r ∧ WordIn a r ∧
      (r = ((Z.img g.ctx).base, (Z.img g.ctx).marked) ∨ r ∈ g.rooms) := by
  rcases hm with ⟨v, hv, hd, l, rfl, c, h1, h2, h3⟩ | ⟨hc0, hd, e, h1, h2, rfl⟩
  · rcases List.mem_cons.mp h1 with rfl | h1
    · have h4 := Nat.lt_of_lt_of_le h3 (Nat.add_le_add_left (H.own _ hc) _)
      refine ⟨hd, _, .inl ⟨rfl, fun h5 => ?_, by rw [hd]; exact nofun, by rw [hd]; exact nofun⟩, ⟨l, rfl, h2, h4⟩,
        .inl rfl⟩
      rw [h5] at h4
      exact absurd h4 (Nat.not_lt_of_le h2)
    · refine ⟨hd, c, (Cast.Hand.hush N hc ht hv c).mp (.inr (.inl ?_)), ⟨l, rfl, h2, h3⟩, .inr ?_⟩
      · show c ∈ v.used g.due
        rw [hd]
        exact h1
      · rw [← Tale.rooms_on hv, Tale.rooms, hd]
        exact h1
  · have h4 := H.kid e h1 h2
    refine ⟨hd, _, .inl ⟨rfl, fun h5 => ?_, by rw [hd]; exact nofun, by rw [hd]; exact nofun⟩, ⟨_, rfl, ?_⟩, .inl rfl⟩
    · rw [hc0] at h5
      rw [h5] at h4
      exact absurd h4.2 (Nat.not_lt_of_le h4.1)
    · rw [hc0]
      exact h4

include h0 hz

/-- The place of a lock that a started context names is live, and its thread holds it. -/
theorem Cast.lent_region (hE : S.LockExclusive tr img) (hk : tr.thread i = some k) (hu : (V i).threads k = some u)
    (hd : u.done = false) (hc : (γ i k).ctx ≠ 0) {w : List (Nat × Exchange)} (L : Z.Log tr img γ V i k w)
    (hl : l ∈ Z.gifts (γ i k).ctx) (hb : .back l ∉ w.map Prod.snd) {v : Option Nat} {t : List Exchange}
    (hw : w.map Prod.snd = .lock 0 v :: t) : ∃ m, Made tr img i m 0 (Z.seat l) ∧ LiveAt tr img m i ∧
      HoldsWith tr img k (8 * (Z.seat l).1) i true := by
  have hi := Nat.le_of_lt (S.Ledger.thread_lt hk)
  obtain ⟨hl', hs⟩ := G.seat (Cast.pointed O R h i hi k u hu).1 l hl
  have small : ∀ {l}, l ∈ Z.locks → S.word (8 * Z.latch (.cell l)) = 8 * Z.latch (.cell l) := fun {l} h1 =>
    Nat.mod_eq_of_lt (O.latched.under (.cell l) h1).2.2
  cases w with
  | nil => cases hw
  | cons q w =>
    obtain ⟨a, q⟩ := q
    cases (List.cons.inj hw).1
    obtain ⟨g, H⟩ := Cast.handed O R P N G hap h hE hk hu hc L hl
    obtain ⟨m, h1, h2, h3⟩ := Cast.lent_live O R P N G hap h0 hz h hl' hs hk hu hd hc H
    refine ⟨m, h1, h2, ?_⟩
    have h4 := H.op
    rw [small hl'] at h4
    have hg := S.Ledger.op_lt h4
    obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[g]? = some q := ⟨_, List.getElem?_eq_getElem hg⟩
    obtain ⟨rfl, _⟩ := h.passed g hg _ _ hq
    obtain ⟨v', h5, h6⟩ := H.there
    have h7 : tr.ctx img g k = some (γ i k).ctx := by
      rw [S.STrace.ctx, S.STrace.threadAt, hq]
      show ((V g).threads k).bind _ = _
      rw [h5]
      show img.decl.ctxOf v'.entry = _
      rw [Cast.entries h h0 g (Nat.le_of_lt hg) k v' h5, h6]
      exact O.context _ (Cast.pointed O R h i hi k u hu).1 hc
    refine .given H.before H.smooth.calm (.inr (.inl ⟨true, _, h4, h7⟩)) id
      (Cast.unlost O R h hp hw' H.smooth hi hu hd (fun n h8 h9 h10 d w' h11 => ?_) fun f h8 h9 =>
        h3 f (S.shb_lt h8) (S.shb_lt h9))
    obtain ⟨l', b1, b2, b3⟩ := L.backs n h9 h10 (H.smooth.sub (Nat.le_of_lt h8) (Nat.le_refl i)) d _ w' h11
    rw [small b1] at b2
    cases O.latched.single (.cell l) (.cell l') hl' b1 (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) b2)
    exact hb (List.mem_map.mpr ⟨_, b3, rfl⟩)

/-- **A load or store lies in a live region its thread holds** with the right to write: one it made, or the place of a
    lock, which context `0` made, and then it is marked. -/
theorem Cast.reached (F : Reticent img) (H : Z.Grounds ls) (hE : S.LockExclusive tr img)
    (hx : tr.access img i = some x) (h1 : x.locked = false) : ∃ m j r, Made tr img i m j r ∧ LiveAt tr img m i ∧
      HoldsWith tr img x.thread (8 * r.1) i true ∧ WordIn x.addr r ∧ (γ i x.thread).due = .no ∧
        (Z.Hand (γ i x.thread) r ∨ Z.Fixed 0 r ∧ ∃ l ∈ Z.locks, r = Z.seat l) := by
  obtain ⟨s, rip, t, c, hq, h2, h3, ⟨h4, _⟩ | ⟨_, h4⟩⟩ := access_exec hx
  · cases h1.symm.trans h4
  have hi := (List.getElem?_eq_some_iff.mp hq).1
  have hk : tr.thread i = some x.thread := by rw [S.STrace.thread, hq]; rfl
  obtain ⟨rfl, k, o, μ, ν, t1, t', y, T, hc, _⟩ := Cast.at_turn O R h hq nofun
  cases hk.symm.trans (thread_how hq T.stepped.how)
  cases h2.symm.trans T.stepped.before
  have h5 : rip = t.rip := by
    have h6 := T.stepped.step
    generalize V (i + 1) = s' at h6
    cases h6 with
    | exec b1 => cases b1.symm.trans h2; rfl
  subst h5
  obtain ⟨w, L⟩ := Cast.logged O R h G N i (Nat.le_of_lt hi) _ t h2
  rcases T.reached F h3 h4 with h6 | ⟨_, v, hv, hd, a, l, h6, _, h7, h8⟩
  · obtain ⟨h9, r, h7, h8, _⟩ := h6.region O N H hc L.tells
    obtain ⟨m, b1, b2, b3⟩ := Cast.own_region O R P N G hap h hp hw' hk h2 T.runs h7
    exact ⟨m, _, r, b1, b2, b3, h8, h9, .inl h7⟩
  · obtain ⟨y', a1, _, a3⟩ := L.tells.dull N G hc L.keyed hv
    have a4 := a3.names a (fun h9 => nomatch h9.symm.trans h6) h7
    obtain ⟨a5, rfl⟩ := O.latched.cells _ hc a l h6
    have a6 : WordIn x.addr (Z.seat a) := ⟨_, h8, Nat.le_refl _, Nat.lt_succ_self _⟩
    by_cases h0' : (γ i x.thread).ctx = 0
    · have a7 : Z.Hand { γ i x.thread with line := v } (Z.seat a) := .inr (.inr ⟨h0', rfl, a, h0' ▸ h6, a4⟩)
      have a8 := (Cast.Hand.hush N hc L.tells hv _).mp a7
      obtain ⟨m, b1, b2, b3⟩ := Cast.own_region O R P N G hap h hp hw' hk h2 T.runs a8
      exact ⟨m, _, _, b1, b2, b3, a6, hd, .inl a8⟩
    · obtain ⟨b1, b2, v', t', b3⟩ := a3.mine h0' a a4
      obtain ⟨t'', b4⟩ : ∃ t'', w.map Prod.snd = .lock 0 v' :: t'' := by
        cases hw : w.map Prod.snd with
        | nil =>
          rw [hw] at b3
          exact absurd trivial (a1 (.lock 0 v') (by rw [show y' = _ from b3]; exact .head _))
        | cons z w' =>
          rw [hw] at b3
          exact ⟨w', by rw [(List.cons.inj b3).1]⟩
      obtain ⟨m, c1, c2, c3⟩ := Cast.lent_region O R P N G hap h0 hz h hp hw' hE hk h2 T.runs h0' L b1
        (fun h9 => b2 (List.mem_append_left _ h9)) b4
      exact ⟨m, _, _, c1, c2, c3, a6, hd, .inr ⟨.inr ⟨rfl, rfl, a, (G.seat hc a b1).2⟩, a, (G.seat hc a b1).1, rfl⟩⟩

end run

end Gabbro.Core.Lang.M0a.OnS
