module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Duel.Order

/-
  The first thread stands at its load while the word the second one stored waits in a buffer (`Duo.meets`): the store
  can reach memory right behind the load, and nothing of the first thread that others see stands between the two. So the
  units of the first context are not whole (`Duo.no_units`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

section meet

variable {A B : Lane} {c : Nat} {img : S.SImage} {o : S.OsContract} {hw : S.SHw}

theorem blank_start (a : Nat) : (S.SState.start (hostFor o)).mem a = 0 := by
  show (if (hostFor o).persistent a then (hostFor o).startDurable a % 256 else 0) = 0
  split <;> rfl

/-- The first thread at its load, before and behind the first store of the second one. -/
theorem Duo.meets (D : Duo A B c img) (Q : QuietHw hw) (hl : hw.bufLimit = some 7) (hs : hw.splitDetect = false)
    (W : Duo.Rides A B c) :
    ∃ tr wk s z t u p, S.SRun img (hostFor o) hw (S.SState.start (hostFor o)) tr s ∧ S.SRun img (hostFor o) hw s wk z ∧
      A.Stand 0 s A.look t ∧ A.Stand 0 z A.look t ∧ z.threads 1 = some u ∧ t.entry = (0, 0) ∧ t.buf.length ≤ 8 ∧
      u.buf = [p] ∧ (B.Fair p ∧ Lights p B.own) ∧ (∀ a, s.mem a = 0) ∧ (∀ a, z.mem a = 0) ∧
      (∀ q ∈ tr, Ours A B A.look 0 q) ∧ ∀ q ∈ wk, B.Does 1 (B.base, 0) 0 (B.hot + 1) q := by
  obtain ⟨x, h₂, hx⟩ := W.first
  obtain ⟨tr, s, r1, T, E, ⟨t, H⟩, ⟨u, G⟩, r2, r3⟩ := D.started (o := o) Q hl hs W.lead W.early
  have h5 : c + 1 + (A.look - (c + 1)) = A.look :=
    Nat.add_sub_of_le (Nat.lt_trans W.early (Nat.lt_trans D.fitA.order.1 D.fitA.order.2.1))
  obtain ⟨tr₁, s₁, t₁, q1, q2, q3, q4, q5, q6, q7⟩ := Lane.fare (o := o) D.fitA hl hs false _ _ x s t H h₂
    (by rw [E _ _ H.here]; exact (Nat.zero_add x).symm ▸ hx) nofun
  rw [h5] at q2
  have G' : B.Stand 1 s₁ 0 u :=
    ⟨(q4 1 Nat.one_ne_zero).trans G.here, G.runs, by rw [q3]; exact G.near, q2.quiet, q2.still⟩
  obtain ⟨tr₂, s₂, u₁, p1, p2, p3, p4, p5, -, p7⟩ := Lane.fare (o := o) D.fitB hl hs false _ _ 1 s₁ u G' W.brief
    (by rw [E _ _ G.here]; exact Nat.le_add_left 1 7) nofun
  rw [Nat.zero_add] at p2
  rw [E _ _ H.here] at q5
  rw [E _ _ G.here] at p5
  obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp p5
  have m₁ : ∀ a, s₁.mem a = 0 := fun a => by rw [q3, r2]; exact blank_start a
  have m₂ : ∀ a, s₂.mem a = 0 := fun a => by rw [p3]; exact m₁ a
  refine ⟨tr ++ tr₁, tr₂, s₁, s₂, t₁, u₁, p, r1.append q1, p1, q2,
    ⟨(p4 0 Nat.zero_ne_one).trans q2.here, q2.runs, by rw [p3]; exact q2.near, p2.quiet, p2.still⟩, p2.here,
    q6.trans (T.at₀ H.here).1, by rw [q5]; exact (Nat.zero_add x).symm ▸ hx, hp,
    ⟨p2.near.own p (by rw [hp]; exact .head _), ?_⟩, m₁, m₂,
    fun q hq => ?_, fun q hq => ?_⟩
  · rcases p2.near.sent (Nat.lt_succ_self _) with h | ⟨p', h, h'⟩
    · rw [m₂] at h
      cases h
    · rw [hp] at h
      rwa [← List.mem_singleton.mp h]
  · rcases List.mem_append.mp hq with hq | hq
    · exact (r3 q hq).wide (by omega) (Nat.le_refl _)
    · have h := q7 q hq
      rw [(T.at₀ H.here).1, h5] at h
      exact Or.inl (h.wide (Nat.zero_le _) (Nat.le_refl _))
  · have h := p7 q hq
    rw [(T.at₁ G.here).1, Nat.zero_add] at h
    exact h

/-- **The units of the first context are not whole.** -/
theorem Duo.no_units (D : Duo A B c img) (Q : QuietHw hw) (hl : hw.bufLimit = some 7) (hs : hw.splitDetect = false)
    (W : Duo.Rides A B c) (RA : A.Looks img) : ¬ S.RefinesIdealS img (hostFor o) hw := by
  intro h
  obtain ⟨tr, wk, s, z, t, u, p, r1, r2, -, H, hu, he, hb, hp, ⟨-, hL⟩, -, hz, o1, o2⟩ := D.meets (o := o) Q hl hs W
  obtain ⟨d, w, K, v, h4, h5, h6, h7, h8⟩ := RA.load
  obtain ⟨z₁, t₁, p1, -, -, p4, -⟩ := H.goes (o := o) (hw := hw) D.fitA h4 h5 nofun nofun hl
    (by rw [show buffered t (.load d w) = [] from rfl, List.append_nil]; exact hb) hs
  have p5 := S.SStep.drain (code := img.code) (os := hostFor o) (hw := hw) ((p4 1 Nat.one_ne_zero).trans hu) hp
  have hr := within_calm ⟨_, (r1.append r2).append (.cons p1 (.cons p5 (.nil _)))⟩ fun q hq => by
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · exact (o1 q hq).calm
      · exact Ours.calm (A := A) (a := 0) (.inr (.inr (o2 q hq)))
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨rfl, nofun⟩
      · rw [List.mem_singleton.mp hq]
        exact ⟨rfl, nofun⟩
  have h1 := (h _ hr).1
  have hc := D.fitA.at_ _ _ h4
  obtain ⟨-, -, K', g1, g2⟩ := H.near.runs H.runs
  cases g1.symm.trans h6
  have ha : t.addr w = A.aim := by
    unfold S.Thread.addr
    rw [g2.regs _ _ h7]
    exact h8
  have hv : S.SEv.visibleB img (.exec 0 (A.base + A.look)) = false := by
    unfold S.SEv.visibleB
    dsimp only
    rw [hc, RA.bare]
    rfl
  have hcov : OnS.Covers p A.far := Classical.byContradiction fun h2 => by
    rw [D.farA] at h2
    have h3 := hL z.mem
    rw [show p.apply z.mem B.own = z.mem B.own from if_neg h2, hz] at h3
    cases h3
  rw [List.map_append] at h1
  have n1 : ∀ {l : List (S.SState × Option (S.SEv × List (Nat × Nat × Nat)))} {x y}, (l ++ [x, y])[l.length]? = some x ∧
      (l ++ [x, y])[l.length + 1]? = some y := fun {l x y} => by
    refine ⟨?_, ?_⟩
    · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    · rw [List.getElem?_append_right (Nat.le_succ _), Nat.succ_sub (Nat.le_refl _), Nat.sub_self]
      rfl
  have hw' : (S.implS img (hostFor o) hw).touches s (some (.exec 0 (A.base + A.look),
      S.touchedWords img (hostFor o) z (.exec 0 (A.base + A.look)))) A.far = true := by
    show (match img.code (A.base + A.look) with
      | some (.mac ..) | some .lfence => false
      | _ => (S.touchedWords img (hostFor o) z (.exec 0 (A.base + A.look))).any
          fun w => w.1 == 0 && decide (w.2.1 ≤ A.far ∧ A.far < w.2.1 + 8)) = true
    rw [show S.touchedWords img (hostFor o) z (.exec 0 (A.base + A.look)) = (S.SInstr.load d w).micro t z.mem by
      show (((z.threads 0).bind fun t => (img.code (A.base + A.look)).map fun i => i.micro t z.mem).getD []) = _
      rw [H.here, hc]
      rfl, hc]
    refine List.any_eq_true.mpr ⟨(0, t.addr w, 0), .head _, ?_⟩
    rw [ha]
    exact decide_eq_true ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.lt_of_sub_eq_succ rfl) _⟩
  obtain ⟨k, _, _, h9, -⟩ := h1 0 _ _ A.far _ _ n1.1 n1.2 rfl hv nofun nofun hw' (decide_eq_true hcov)
  omega

end meet

end Gabbro.Core.Lang.M0a
