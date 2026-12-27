module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Duel.Fare
public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Spared

/-
  Store buffering between two contexts: each finds the other's word empty while its own still waits in its buffer. No
  sequentially consistent run shows both what they saw (`Duo.no_order`), nor does any run on a processor with room for
  one store (`Duo.no_port`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- The load of the lane goes to its word, and it is plain, as every store of the lane. -/
structure Lane.Looks (L : Lane) (img : S.SImage) : Prop where
  load : ∃ d o K v, L.code[L.look]? = some (.load d o) ∧ (S.SInstr.load d o).encodable = true ∧
    L.know L.look = some K ∧ regWord K.regs o.base = some v ∧ S.word (v + o.disp) = L.aim
  bare : img.ann (L.base + L.look) = none
  plain : ∀ y o r, y < L.last → L.code[y]? = some (.store o r) → img.ann (L.base + y) ≠ some .atomic

/-- What the run up to the two loads asks of the lanes: how many stores wait. -/
structure Duo.Rides (A B : Lane) (c : Nat) : Prop where
  lead : A.ride true 0 c = some 0
  first : ∃ x, A.ride false (c + 1) (A.look - (c + 1)) = some x ∧ x ≤ 8
  second : ∃ y, B.ride false 0 B.look = some y ∧ y ≤ 8
  brief : B.ride false 0 (B.hot + 1) = some 1
  early : c < A.hot

section order

variable {A B L : Lane} {c k : Nat} {img : S.SImage} {o : S.OsContract} {hw : S.SHw} {s : S.SState} {t : S.Thread}
  {tr : S.STrace}

/-- A thread at its load finds nothing where memory is empty. -/
theorem Lane.Stand.misses (F : L.Fit img) (R : L.Looks img) (H : L.Stand k s L.look t) (hm : ∀ a, s.mem a = 0) {x : Nat}
    (hx : img.decl.ctxOf t.entry = some x) : Bare₁ img x L.aim (s, .exec k (L.base + L.look)) := by
  obtain ⟨d, w, K, v, h1, -, h2, h3, h4⟩ := R.load
  obtain ⟨-, -, K', h5, h6⟩ := H.near.runs H.runs
  cases h5.symm.trans h2
  have h7 : t.addr w = L.aim := by
    unfold S.Thread.addr
    rw [h6.regs _ _ h3]
    exact h4
  have h8 : S.read64 (t.view s.mem) L.aim = 0 := by
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    rw [show t.view s.mem (L.aim + j) = s.mem (L.aim + j) from
      OnS.behind_out fun p hp => (H.near.own p hp).2 j (List.mem_range.mp hj), hm, Nat.zero_mod, Nat.zero_mul]
  refine ⟨S.STrace.op [(s, .exec k (L.base + L.look))] img 0, ?_⟩
  rw [record_exec H.here (F.at_ _ _ h1) hx]
  show some (_, t.addr w, [], S.read64 (t.view s.mem) (t.addr w), []) = _
  rw [h7, h8]

/-- The steps of the two threads are none of the environment. -/
theorem Ours.calm {a b : Nat} {q : S.SState × S.SEv} (h : Ours A B a b q) :
    envOf q.2 = none ∧ ∀ p a, q.2 ≠ .outsideRead p a := by
  rcases h with ⟨_, _, _, -, -, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, -, -, h, -⟩ <;>
  · rw [h]
    exact ⟨rfl, nofun⟩

/-- A run without a step of the environment is one within every envelope. -/
theorem within_calm (h : ∃ s', S.SRun img (hostFor o) hw (S.SState.start (hostFor o)) tr s')
    (h0 : ∀ q ∈ tr, envOf q.2 = none ∧ ∀ p a, q.2 ≠ .outsideRead p a) :
    S.RunsWithin img (hostFor o) hw tr := by
  refine ⟨⟨h, ⟨fun i s p a v hq => ?_, fun i s p a hq => absurd rfl ((h0 _ (List.mem_of_getElem? hq)).2 p a)⟩⟩,
    fun k pt _ => ?_⟩
  · cases (h0 _ (List.mem_of_getElem? hq)).1
  · rw [unfaulted fun q hq a v e => by
      have h2 := (h0 q hq).1
      rw [e] at h2
      cases h2]
    exact Nat.zero_le _

/-- **Each finds the other's word empty.** -/
theorem Duo.crosses (D : Duo A B c img) (Q : QuietHw hw) (hl : hw.bufLimit = some 7) (hs : hw.splitDetect = false)
    (W : Duo.Rides A B c) (RA : A.Looks img) (RB : B.Looks img) :
    ∃ tr, S.RunsWithin img (hostFor o) hw tr ∧ (∃ q ∈ tr, Bare₁ img 0 A.aim q) ∧ (∃ q ∈ tr, Bare₁ img 1 B.aim q) ∧
      ∀ q ∈ tr, Ours A B A.last B.last q := by
  obtain ⟨x, h₂, hx⟩ := W.first
  obtain ⟨y, h₃, hy⟩ := W.second
  obtain ⟨tr, s, t, u, r1, H, G, e1, e2, r2, r3, b1, b2⟩ := D.both (o := o) Q hl hs W.lead h₂ hx h₃ hy W.early
  have hm : ∀ a, s.mem a = 0 := fun a => by
    rw [r2]
    show (if (hostFor o).persistent a then (hostFor o).startDurable a % 256 else 0) = 0
    split <;> rfl
  obtain ⟨d, w, _, _, h4, h5, -⟩ := RA.load
  obtain ⟨d', w', _, _, h6, h7, -⟩ := RB.load
  obtain ⟨s₁, t₁, p1, p2, p3, p4, -⟩ := H.goes (o := o) (hw := hw) D.fitA h4 h5 nofun nofun hl
    (by rw [show buffered t (.load d w) = [] from rfl, List.append_nil]; exact b1) hs
  have G' : B.Stand 1 s₁ B.look u :=
    ⟨(p4 1 Nat.one_ne_zero).trans G.here, G.runs, by rw [p3]; exact G.near, p2.quiet, p2.still⟩
  obtain ⟨s₂, u₁, z1, -⟩ := G'.goes (o := o) (hw := hw) D.fitB h6 h7 nofun nofun hl
    (by rw [show buffered u (.load d' w') = [] from rfl, List.append_nil]; exact b2) hs
  have all : ∀ q ∈ tr ++ [(s, .exec 0 (A.base + A.look)), (s₁, .exec 1 (B.base + B.look))],
      Ours A B A.last B.last q := fun q hq => by
    rcases List.mem_append.mp hq with hq | hq
    · exact (r3 q hq).wide (Nat.le_of_lt D.fitA.order.2.2) (Nat.le_of_lt D.fitB.order.2.2)
    · rcases List.mem_cons.mp hq with rfl | hq
      · have h := H.does
        rw [e1] at h
        exact .inl (h.wide (Nat.zero_le _) D.fitA.order.2.2)
      · rw [List.mem_singleton.mp hq]
        have h := G'.does
        rw [e2] at h
        exact .inr (.inr (h.wide (Nat.zero_le _) D.fitB.order.2.2))
  refine ⟨_, within_calm ⟨s₂, r1.append (.cons p1 (.cons z1 (.nil _)))⟩ fun q hq => (all q hq).calm,
    ⟨_, List.mem_append_right _ (.head _), H.misses D.fitA RA hm (by rw [e1]; exact D.ctxA)⟩,
    ⟨_, List.mem_append_right _ (.tail _ (.head _)),
      G'.misses D.fitB RB (by rw [p3]; exact hm) (by rw [e2]; exact D.ctxB)⟩, all⟩

/-- What the behaviours of a run say of such a load. -/
theorem bare_kept {tr' : S.STrace} {x d : Nat} (h : S.behaviour img tr' x = S.behaviour img tr x)
    (h1 : ∃ q ∈ tr, Bare₁ img x d q) : ∃ q ∈ tr', Bare₁ img x d q := by
  obtain ⟨q, hq, m, h2⟩ := h1
  rw [behaviour_map, behaviour_map] at h
  have h3 := List.mem_filterMap.mpr ⟨q, hq, h2⟩
  rw [← h] at h3
  obtain ⟨q', h4, h5⟩ := List.mem_filterMap.mp h3
  exact ⟨q', h4, m, h5⟩

theorem calm_kept {tr' : S.STrace} (h : S.envSeq tr' = S.envSeq tr) (h1 : ∀ q ∈ tr, envOf q.2 = none) :
    ∀ q ∈ tr', envOf q.2 = none := by
  rw [env_map, env_map, List.filterMap_eq_nil_iff.mpr h1] at h
  exact List.filterMap_eq_nil_iff.mp h

/-- **The image is not sequentially consistent.** -/
theorem Duo.no_order (D : Duo A B c img) (Q : QuietHw hw) (hl : hw.bufLimit = some 7) (hs : hw.splitDetect = false)
    (W : Duo.Rides A B c) (RA : A.Looks img) (RB : B.Looks img) : ¬ S.SeqConsistent img (hostFor o) hw := by
  intro h
  obtain ⟨tr, h1, h2, h3, h4⟩ := D.crosses (o := o) Q hl hs W RA RB
  obtain ⟨tr', ⟨⟨s', h5⟩, -⟩, h6, h7, h8⟩ := h tr h1 fun i s k r w g hi hc => by
    rcases h4 _ (List.mem_of_getElem? hi) with ⟨y, _, _, -, h5, h6, -⟩ | ⟨_, _, _, _, _, h6, -⟩ |
        ⟨y, _, _, -, h5, h6, -⟩
    · cases h6
      obtain ⟨j, _, _, h7, -⟩ := D.fitA.known y h5
      cases (D.fitA.at_ _ _ h7).symm.trans hc
      exact RA.plain y w g h5 h7
    · cases h6
    · cases h6
      obtain ⟨j, _, _, h7, -⟩ := D.fitB.known y h5
      cases (D.fitB.at_ _ _ h7).symm.trans hc
      exact RB.plain y w g h5 h7
  have he := calm_kept h7 fun q hq => (h4 q hq).calm.1
  refine D.apart Q h5 he (dry_ordered Q h5 he h6 (.inl fun j t ht => ?_)) ⟨bare_kept (h8 0) h2, bare_kept (h8 1) h3⟩
  match j with
  | 0 => cases ht; rfl
  | j + 1 => cases ht

/-- **Nor is it portable.** -/
theorem Duo.no_port (D : Duo A B c img) (Q : QuietHw hw) (hl : hw.bufLimit = some 7) (hs : hw.splitDetect = false)
    (W : Duo.Rides A B c) (RA : A.Looks img) (RB : B.Looks img) : ¬ S.Portable img (hostFor o) hw := by
  intro h
  obtain ⟨tr, h1, h2, h3, h4⟩ := D.crosses (o := o) Q hl hs W RA RB
  obtain ⟨tr', ⟨⟨s', h5⟩, -⟩, h7, h8⟩ := h { hw with bufLimit := some 0 } tr rfl rfl rfl rfl rfl rfl rfl rfl h1
  have Q' : QuietHw { hw with bufLimit := some 0 } := ⟨⟨Q.own.crashes, Q.own.cpu, Q.own.und, Q.own.reset,
    Q.own.restores, Q.own.stable⟩, Q.faults, Q.intact, Q.resident, Q.physical, Q.told⟩
  exact D.apart Q' h5 (calm_kept h7 fun q hq => (h4 q hq).calm.1) (dry_narrow rfl h5)
    ⟨bare_kept (h8 0) h2, bare_kept (h8 1) h3⟩

end order

end Gabbro.Core.Lang.M0a
