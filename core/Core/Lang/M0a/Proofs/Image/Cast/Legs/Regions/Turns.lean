module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Regions.Marking

/-
  The step of a thread and its regions (`Cast.Turn.marking`): what the trace shows at the step, and that a thread that
  ended has no region left.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S (Allocates EndsRegion)
open Gabbro.Core.S.Ledger (How Sites Sight Few howOf norm)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {γ γ' : Nat → Tale} {g g' : Tale} {k n : Nat} {o : How} {μ ν : Sight} {t t' : S.Thread} {r q : Nat × Nat}
  {ls : List (Nat × Nat × Nat)} {x : List Exchange} {v : Mid} {tr : S.STrace}

/-- A thread that ends has ended every region it made. -/
theorem Cast.Acts.bare (N : Z.Racked) (ht : Z.Tells g x) (ha : Z.Acts img Q μ ν .gone g g') : ¬ Z.Hand g' r := by
  cases ha with
  | @exit c J u v d h1 h2 h3 _ hu hv =>
    have h4 : v.rooms = [] := hu.rooms_eq.trans h3
    rintro (⟨_, h, _, h'⟩ | h | ⟨hc, _, a, _, h⟩)
    · exact h2.elim h' fun h2 => h h2.2
    · have h := v.used_sub d r h
      rw [h4] at h
      cases h
    · replace hc : c = 0 := hc
      subst hc
      cases hu with
      | stop => cases (N.stop (ht rfl).here a).symm.trans h
      | _ => cases hv

/-- A room whose mark ended waits for the call that gives it back, and its thread runs. -/
theorem Cast.Acts.waits (ha : Z.Acts img Q μ ν o g g') {b n : Nat} :
    (g.due = .gone b n → (g'.due = .gone b n) ∨ g'.due = .no ∧ g.rooms = (b, n) :: g'.rooms) ∧
      (g'.due = .gone b n → o ≠ .gone) := by
  cases ha with
  | lent => exact ⟨.inl, fun _ => nofun⟩
  | unmap h1 => exact ⟨fun h => by cases h; exact .inr ⟨rfl, rfl⟩, nofun⟩
  | @exit c J u v d h1 h2 =>
    refine ⟨.inl, fun h => ?_⟩
    replace h : d = _ := h
    rcases h2 with h2 | ⟨h2, _⟩ <;> cases h2.symm.trans h
  | drop => exact ⟨nofun, fun _ => nofun⟩
  | noted _ _ _ hd => exact ⟨fun h => absurd (hd.symm.trans h) (dueAt_gone _ _), nofun⟩
  | _ => exact ⟨nofun, nofun⟩

theorem Cast.Estate.settled (E : Z.Estate γ s) (h : s.threads k = some t) (hd : t.done = false)
    (hv : Relation.ReflTransGen Hush (γ k).line v) : Z.Settled { γ k with line := v } := by
  have h1 := Tale.rooms_on (g := γ k) hv
  refine ⟨E.mem h, fun r hr => ?_, ?_, fun r hr => ?_, fun b n hb => ?_⟩
  · rw [h1] at hr
    exact (E.housed.room h hd r hr).1
  · rw [h1]
    exact E.housed.off h hd
  · rw [h1] at hr
    exact E.high h hd r hr
  · rw [show Mid.rooms _ = _ from hushes_rooms hv]
    exact E.due h hd b n hb

section turn

variable (L : Z.Latched Q) (P : Z.Plots ls) (h0 : Z.mem 0) (N : Z.Racked) (E : Z.Estate γ s) (ht : Z.Tells (γ k) x)
  (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t')

include E ht T N

/-- A thread with a region runs. -/
theorem Cast.Turn.alive (h : Z.Hand (γ' k) r) : t'.done = false := by
  rcases Bool.eq_false_or_eq_true t'.done with hd | hd
  · cases T.done.mp hd
    rcases T.tale with ⟨v, hv, ha⟩ | ⟨_, h1, _⟩
    · obtain ⟨y, _, h2⟩ := ht.hush hv
      exact absurd h (ha.bare N h2)
    · cases h1
  · exact hd

include L P h0

/-- **What a step marks of the regions of its thread.** -/
theorem Cast.Turn.marking : Z.Marking img μ (γ k) (γ' k) := by
  rcases T.tale with ⟨v, hv, ha⟩ | ⟨h1, _, h2⟩
  · obtain ⟨y, _, h3⟩ := ht.hush hv
    have hh := Cast.Hand.hush N (E.mem T.stepped.before) ht hv
    have hr := Tale.rooms_on (g := γ k) hv
    cases ha.marking L P (E.settled T.stepped.before T.runs hv) h0 N h3 with
    | same h4 h5 => exact .same (fun r => (h4 r).trans (hh r)) h5
    | @made r a l kind p h4 h5 h6 h7 h8 h9 =>
      refine .made h4 h5 h6 (h7.imp_right fun h => hr ▸ h) (fun h => h8 ((hh r).mpr h)) fun q => (h9 q).trans ?_
      exact or_congr_right (hh q)
    | @done r a h4 h5 h6 h7 h8 =>
      exact .done h4 h5 ((hh r).mp h6) (fun q => (h7 q).trans (and_congr_left' (hh q))) h8
  · rw [h2]
    exact .same (fun _ => Iff.rfl) fun o h => by cases h1.1.1.symm.trans h

/-- A region a step makes is new for its thread, and the thread has it. -/
theorem Cast.Turn.makes (hq : tr[n]? = some (s, e)) {b m l : Nat} (h : Allocates tr img n b m l) :
    ∃ r, b = 8 * r.1 ∧ m = 8 * r.2 ∧ l = 0 ∧ Z.Owns (γ k) r ∧ ¬ Z.Hand (γ k) r ∧
      ∀ q, Z.Hand (γ' k) q ↔ q = r ∨ Z.Hand (γ k) q := by
  obtain ⟨a1, a2, a3, h⟩ := h
  rw [S.Ledger.op_read hq T.stepped.step T.stepped.before T.stepped.how] at h
  have hr : μ.t.rip = t.rip := by rw [T.sees]; rfl
  have hg : μ.t.reg = t.reg := by rw [T.sees]; rfl
  obtain ⟨op, h1, h2⟩ := Option.map_eq_some_iff.mp h
  rw [← hr] at h1
  cases T.marking L P h0 N E ht with
  | same _ h3 =>
    have h3 := h3 _ h1
    cases op <;> cases h2
    exact h3.elim
  | @made r a l' kind p h3 h4 h5 h6 h7 h8 =>
    cases h1.symm.trans h3
    rw [hg] at h4 h5
    cases h2
    exact ⟨r, h4, h5, rfl, h6, h7, h8⟩
  | done h3 =>
    rcases h3 with h3 | h3 <;> cases h1.symm.trans h3 <;> cases h2

/-- A region a step ends is one its thread had. -/
theorem Cast.Turn.finishes (hq : tr[n]? = some (s, e)) {b : Nat} (h : EndsRegion tr img n b) :
    (tr.op img n = some (.finishRegion b true) ∨ tr.op img n = some (.finishPrivate b)) ∧ ∃ r, b = 8 * r.1 ∧
      Z.Hand (γ k) r ∧ (∀ q, Z.Hand (γ' k) q ↔ Z.Hand (γ k) q ∧ q ≠ r) ∧
        (Z.Fixed (γ k).ctx r ∨ (γ' k).due = .gone r.1 r.2) := by
  rw [EndsRegion, S.Ledger.op_read hq T.stepped.step T.stepped.before T.stepped.how] at h
  rw [S.Ledger.op_read hq T.stepped.step T.stepped.before T.stepped.how]
  have hr : μ.t.rip = t.rip := by rw [T.sees]; rfl
  have hg : μ.t.reg = t.reg := by rw [T.sees]; rfl
  have key : ∃ op, img.ann t.rip = some op ∧ ¬ Dull op ∧ (∀ a l y k p, op ≠ .alloc a l y k p) ∧
      ((∃ r, op.read t = .finishRegion b r) ∨ op.read t = .revoke b ∨ op.read t = .finishPrivate b) := by
    have go : ∀ {w}, (img.ann t.rip).map (fun o => o.read t) = some w → (∃ r, w = .finishRegion b r) ∨ w = .revoke b ∨
        w = .finishPrivate b → ∃ op, img.ann t.rip = some op ∧ ¬ Dull op ∧ (∀ a l y k p, op ≠ .alloc a l y k p) ∧
          ((∃ r, op.read t = .finishRegion b r) ∨ op.read t = .revoke b ∨ op.read t = .finishPrivate b) :=
      fun {w} h1 h2 => by
      obtain ⟨op, h3, rfl⟩ := Option.map_eq_some_iff.mp h1
      refine ⟨op, h3, ?_, ?_, h2⟩
      · cases op <;> first | exact id | (rcases h2 with ⟨_, h2⟩ | h2 | h2 <;> cases h2)
      · rintro _ _ _ _ _ rfl
        rcases h2 with ⟨_, h2⟩ | h2 | h2 <;> cases h2
    rcases h with ⟨w, h⟩ | h | h
    · exact go h (.inl ⟨w, rfl⟩)
    · exact go h (.inr (.inl rfl))
    · exact go h (.inr (.inr rfl))
  obtain ⟨op, h1, h2, h3, h4⟩ := key
  rw [h1]
  rw [← hr] at h1
  cases T.marking L P h0 N E ht with
  | same _ h5 => exact absurd (h5 _ h1) h2
  | made h5 =>
    cases h1.symm.trans h5
    exact absurd rfl (h3 _ _ _ _ _)
  | @done r a h5 h6 h7 h8 h9 =>
    rw [hg] at h6
    rcases h5 with h5 | h5 <;> cases h1.symm.trans h5
    · rcases h4 with ⟨_, h4⟩ | h4 | h4 <;> cases h4
      exact ⟨.inl rfl, r, h6, h7, h8, h9⟩
    · rcases h4 with ⟨_, h4⟩ | h4 | h4 <;> cases h4
      exact ⟨.inr rfl, r, h6, h7, h8, h9⟩

/-- A region goes on to be there but for its end. -/
theorem Cast.Turn.stays (hq : tr[n]? = some (s, e)) (h : Z.Hand (γ k) r) (h2 : ¬ EndsRegion tr img n (8 * r.1)) :
    Z.Hand (γ' k) r := by
  have hop := S.Ledger.op_read (img := img) hq T.stepped.step T.stepped.before T.stepped.how
  have hr : μ.t.rip = t.rip := by rw [T.sees]; rfl
  have hg : μ.t.reg = t.reg := by rw [T.sees]; rfl
  cases T.marking L P h0 N E ht with
  | same h3 _ => exact (h3 r).mpr h
  | made _ _ _ _ _ h3 => exact (h3 r).mpr (.inr h)
  | @done q a h3 h4 _ h5 =>
    refine (h5 r).mpr ⟨h, fun he => h2 ?_⟩
    subst he
    rw [hr] at h3
    rw [hg] at h4
    rcases h3 with h3 | h3 <;> rw [h3] at hop
    · exact .inl ⟨true, by rw [hop, ← h4]; rfl⟩
    · exact .inr (.inr (by rw [hop, ← h4]; rfl))

/-- A region a thread has behind a step it had before, or the step made it. -/
theorem Cast.Turn.came (hq : tr[n]? = some (s, e)) (h : Z.Hand (γ' k) r) :
    Z.Hand (γ k) r ∨ Allocates tr img n (8 * r.1) (8 * r.2) 0 := by
  have hop := S.Ledger.op_read (img := img) hq T.stepped.step T.stepped.before T.stepped.how
  have hr : μ.t.rip = t.rip := by rw [T.sees]; rfl
  have hg : μ.t.reg = t.reg := by rw [T.sees]; rfl
  cases T.marking L P h0 N E ht with
  | same h3 _ => exact .inl ((h3 r).mp h)
  | @made _ a l kind p h4 h5 h6 _ _ h3 =>
    rcases (h3 r).mp h with rfl | h
    · rw [hr] at h4
      rw [hg] at h5 h6
      have h7 := hop.trans (congrArg (Option.map _) h4)
      change _ = some (S.SOpV.alloc (t.reg a) (t.reg l) 0 kind p _) at h7
      rw [h5, h6] at h7
      exact .inr ⟨_, _, _, h7⟩
    · exact .inl h
  | done _ _ _ h5 => exact .inl ((h5 r).mp h).1

end turn

end Gabbro.Core.Lang.M0a.OnS
