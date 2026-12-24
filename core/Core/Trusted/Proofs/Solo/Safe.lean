module

public import Core.Trusted.Proofs.Solo.Duty
public import Core.Trusted.Axiomatic.Consistent

/-
  A solo execution whose program context does its duty is consistent (`Dutiful.consistent`): its accesses are safe and
  free of races, nothing leaks, and what its text has no form for never happens.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The kinds of events a solo execution has. -/
def Ev.Usual : Ev → Prop
  | .recv .. | .tick .. | .touch .. | .spec .. | .alloc .. | .allocFail .. | .free .. | .access .. | .send .. | .ask ..
  | .clause .. | .endCtx .. | .grant .. | .share .. | .flushDev .. | .crash | .noise .. | .writeBack .. | .clockJump ..
      => True
  | _ => False

variable {x : Execution} {hw : Hw} {B : Nat}

theorem Solo.usual (S : Solo x hw) {i : Nat} {e : Ev} (he : x.event i = some e) : e.Usual := by
  rcases S.ev _ _ he with h | h | h <;> cases h <;> exact trivial

/-- An outside party that grants or shares holds a live cell. -/
theorem Solo.grants (S : Solo x hw) {i : Nat} {c d : Ctx} {h : Handle}
    (he : (∃ a shp, x.event i = some (.grant c d h a shp)) ∨ ∃ shp, x.event i = some (.share c d h shp)) :
    c ≠ 0 ∧ x.Holds c h i ∧ x.LiveAt i h.base h.gen := by
  rcases he with ⟨_, _, h⟩ | ⟨_, h⟩ <;> rcases S.ev _ _ h with h' | h' | h' <;> cases h' <;> exact ⟨‹_›, ‹_›, ‹_›⟩

/-- No event cites an answer. -/
theorem Solo.cites (S : Solo x hw) {i : Nat} {e : Ev} (he : x.event i = some e) : e.cites = none := by
  rcases S.ev _ _ he with h | h | h <;> cases h <;> rfl

/-- No event reads or writes a word but an access. -/
theorem Solo.memory (S : Solo x hw) {i l : Nat} {e : Ev} (he : x.event i = some e) :
    ¬ e.ReadsMem l ∧ ¬ e.WritesMem l := by
  rcases S.ev _ _ he with h | h | h <;> cases h <;> exact ⟨id, id⟩

/-- What an event uses: an access or a free, through a held handle of a live cell; the program context uses only cells
it
    created in the same start. -/
theorem Dutiful.uses (D : Dutiful x hw B) {i : Nat} {e : Ev} {c : Ctx} {h : Handle} (he : x.event i = some e)
    (hu : e.Uses c h) : x.Holds c h i ∧ x.LiveAt i h.base h.gen ∧ e.ctx = c ∧ e.ofHw = false ∧ ∃ n m,
      (c = 0 ∧ x.Mine n h.base m h.gen ∨ c ≠ 0 ∧ x.Theirs hw n h.base m h.gen) ∧ Hb x n i ∧
      ∀ k, n < k → k < i → ¬ x.Down k := by
  have hk := D.solo.usual he
  cases e with
  | access h' e' a d =>
    obtain ⟨rfl, rfl⟩ := hu
    obtain ⟨-, -, -, n, m, h1, h2, h3, h4, h5, -⟩ := D.reached he
    exact ⟨h4, h5, rfl, rfl, n, m, h1, h2, h3⟩
  | free c' h' d sh =>
    obtain ⟨rfl, rfl⟩ := hu
    obtain ⟨h1, -, -, n, m, h2, h3, h4, h5, h6⟩ := D.freed he
    exact ⟨h6, h5, rfl, rfl, n, m, .inl ⟨h1, h2⟩, h4, h3.up⟩
  | _ => first | exact False.elim hk | exact False.elim hu

variable (D : Dutiful x hw B)
include D

theorem Dutiful.spatial : Spatial x := by
  have S := D.solo
  refine ⟨⟨fun i h e a d he => ?_, fun _ _ _ he => False.elim (S.usual he)⟩,
    fun _ _ _ _ _ _ _ _ he => False.elim (S.usual he)⟩
  obtain ⟨-, -, h1, n, m, h2, h3, -, -, -, h4, h5⟩ := D.reached he
  obtain ⟨_, _, _, _, hc⟩ := S.cell (h2.imp And.right And.right)
  have hb := (S.rt.disjoint.1 _ _ _ _ _ _ _ _ hc).2
  exact ⟨fun h => h.elim h1 fun h => (by rw [(S.whole he).2.2] at h; cases h), Nat.lt_of_lt_of_le h5 hb, n, m, _, _, _,
      _, hc, h4, h5, S.wf.hbForward _ _ h3, hb,
    fun _ h => (by rcases (S.plain hc).2 with h' | h' <;> cases h'.symm.trans h),
        by rw [(S.whole he).1]; exact Bytes.ok_whole⟩

theorem Dutiful.once {f g b n : Nat} (hf : x.Frees f b n) (hg : x.Frees g b n) : f = g := by
  have key : ∀ {f g : Nat}, x.Frees f b n → x.Frees g b n → ¬ f < g := fun {f g} hf hg hlt => by
    obtain ⟨_, _, _, he, rfl, rfl⟩ := D.solo.frees hg
    obtain ⟨_, _, -, _, ha⟩ := D.tidy (g + 1) g (Nat.lt_succ_self g) _ _ _ he
    exact ha.kept f hlt hf
  exact Nat.le_antisymm (Nat.le_of_not_lt (key hg hf)) (Nat.le_of_not_lt (key hf hg))

theorem Dutiful.temporal : Temporal x := by
  have S := D.solo
  refine ⟨fun i e c h he hu => .inl ((D.uses he hu).imp id And.left), fun _ _ _ _ he => False.elim (S.usual he),
    fun _ _ _ _ _ _ _ _ _ he => False.elim (S.usual he), fun f g b n hf hg => D.once (S.ends.mp hf) (S.ends.mp hg),
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h' => S.same h h', fun _ _ _ _ _ he => False.elim (S.usual he),
    fun _ _ he => False.elim (S.usual he), fun _ _ _ _ he => False.elim (S.usual he),
    fun _ _ _ _ _ he => False.elim (S.usual he)⟩

theorem Dutiful.raceFree : RaceFree x := by
  have S := D.solo
  refine ⟨fun i j h1 e1 a1 d1 h2 e2 a2 d2 he he' hc hl _ _ ho => ?_, fun _ _ _ _ _ _ _ _ _ _ _ h => False.elim (S.usual
    h),
    fun _ _ _ _ _ _ _ _ _ _ h => False.elim (S.usual h), fun _ _ _ _ _ _ _ _ _ _ _ h => False.elim (S.usual h),
    fun _ _ _ _ _ _ _ _ _ _ h => False.elim (S.usual h)⟩
  have up : ∀ {i h e a d}, x.event i = some (.access h e a d) → ¬ x.Down i ∧ ∀ b g, ¬ x.Frees i b g :=
    fun h => ⟨S.not_down h rfl, fun _ _ ⟨_, _, _, _, h', _⟩ => by cases h.symm.trans h'⟩
  have soft : ∀ {i h e a d}, x.event i = some (.access h e a d) → e.ctx ≠ 0 → e.order.atomic = true := fun h hc => by
    rcases S.ev _ _ h with h' | h' | h'
    · cases h' <;> exact absurd rfl hc
    · cases h' with
      | access _ _ _ _ ho => rw [ho]; rfl
    · cases h'
  obtain ⟨-, -, -, n, m, h3, h4, h5, -, h6, h7, h8⟩ := D.reached he
  obtain ⟨-, -, -, n', m', h3', h4', h5', -, h6', h7', h8'⟩ := D.reached he'
  rw [← hl] at h7' h8'
  rcases h3 with ⟨h0, h3⟩ | ⟨h0, h3⟩ <;> rcases h3' with ⟨h0', h3'⟩ | ⟨h0', h3'⟩
  · exact absurd (h0.trans h0'.symm) hc
  · exact D.cross he he' (up he).1 (up he').1 ((up he).2 _ _) h3 h6 h4 h5 h3' h4' h5' (Nat.lt_of_le_of_lt h7 h8')
      (Nat.lt_of_le_of_lt h7' h8)
  · exact (D.cross he' he (up he').1 (up he).1 ((up he').2 _ _) h3' h6' h4' h5' h3 h4 h5 (Nat.lt_of_le_of_lt h7' h8)
      (Nat.lt_of_le_of_lt h7 h8')).symm
  · rcases ho with ho | ho | ⟨ho, -⟩
    · rw [soft he h0] at ho; cases ho
    · rw [soft he' h0'] at ho; cases ho
    · exact absurd ((S.whole he).1.trans (S.whole he').1.symm) ho

theorem Dutiful.current : Current x := by
  have S := D.solo
  exact ⟨fun _ _ _ _ _ he => (by cases S.cites he), fun _ _ _ _ _ _ he => (by cases S.cites he),
    fun _ _ _ _ _ _ he => (by cases S.cites he)⟩

/-- What the program context owes is a cell of its own of the same start. -/
theorem Dutiful.owes {c : Ctx} {h : Handle} {i : Nat} (ho : x.Owes c h i) : c = 0 →
    ∃ a m, x.Mine a h.base m h.gen ∧ Hb x a i ∧ ∀ k, a < k → k < i → (∃ e, x.event i = some e) → ¬ x.Down k := by
  have S := D.solo
  have keep : ∀ {c h s i}, x.Keeps c h s i → ∀ k, s < k → k < i → (∃ e, x.event i = some e) → ¬ x.Down k :=
    fun ⟨_, hk⟩ k h1 h2 ⟨_, he⟩ hd => by
      refine hk k (S.wf.hbDown hd h1) (S.wf.downHb hd he h2) ?_
      rcases hd with hd | hd
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl hd))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hd)))))))
  cases ho with
  | made h1 _ h3 =>
    rintro rfl
    rcases h1 with ⟨_, _, _, _, _, _, _, _, h1⟩ | ⟨_, _, _, _, _, _, _, _, _, h1⟩
    · rcases S.ev _ _ h1 with h' | h' | h'
      · cases h'; exact ⟨_, _, ⟨_, _, _, h1⟩, h3.1, keep h3⟩
      · cases h'; exact absurd rfl ‹(0 : Ctx) ≠ 0›
      · cases h'
    · exact False.elim (S.usual h1)
  | give h1 h2 _ =>
    intro _
    rcases h2 with rfl | ⟨_, _, _, h2, -⟩
    · exact absurd rfl (S.grants h1).1
    · exact False.elim (S.usual h2)
  | protect h1 => exact False.elim (S.usual h1)
  | force h1 => exact False.elim (S.usual h1)
  | @used _ _ g s _ e z st h1 h2 h3 h4 h5 h6 h7 h8 =>
    intro hc
    rcases h7 with ⟨c', h', h7, hb⟩ | h7 | h7
    · rcases h7 with h7 | ⟨d, a, shp, rfl⟩ | ⟨d, shp, rfl⟩
      · obtain ⟨-, -, h9, -, a, m, h10, h11, h12⟩ := D.uses h5 h7
        have hc' : c' = 0 := h9.symm.trans (h6.trans hc)
        rcases h10 with ⟨-, h10⟩ | ⟨h10, -⟩
        · have hal : x.Alive a h'.base h'.gen s := by
            have hmem := D.uses h5 h7
            refine ⟨S.wf.hbForward _ _ h11, h12, fun f hf hfr => ?_⟩
            obtain ⟨_, _, _, _, _, _, _, -, -, hl⟩ := hmem.2.1
            rcases hl f (S.ends.mpr hfr) with rfl | hl
            · exact Nat.lt_irrefl _ hf
            · exact Nat.lt_asymm hf (S.wf.hbForward _ _ hl)
          have hr := S.recorded h10 (D.tidy s) hal
          rw [hb, h8] at hr
          have hg : h'.gen = h.gen := (congrArg (·.2.1) (Option.some.inj hr)).symm
          rw [hb, hg] at h10
          refine ⟨a, _, h10, .trans h11 h4, fun k hk hk' he => ?_⟩
          rcases Nat.lt_trichotomy k s with h13 | rfl | h13
          · exact h12 k hk h13
          · refine S.not_down h5 ?_
            exact (D.uses h5 h7).2.2.2.1
          · refine keep h2 k ?_ hk' he
            rcases h3 with rfl | h3
            · exact h13
            · exact Nat.lt_trans (S.wf.hbForward _ _ h3) h13
        · exact absurd hc' h10
      · exact absurd (h6.trans hc) (S.grants (.inl ⟨_, _, h5⟩)).1
      · exact absurd (h6.trans hc) (S.grants (.inr ⟨_, h5⟩)).1
    · exact ((S.memory h5).1 h7).elim
    · exact ((S.memory h5).2 h7).elim

theorem Dutiful.noLeak : NoLeak x := by
  have S := D.solo
  refine ⟨fun i c h sh he ho => ?_, fun _ _ _ _ _ _ => ⟨fun _ h => False.elim (S.usual h),
    fun _ h => False.elim (S.usual h)⟩,
    fun _ _ _ _ _ he => False.elim (S.usual he), fun _ _ _ _ _ _ he => False.elim (S.usual he),
    fun _ _ _ _ _ _ _ he => False.elim (S.usual he)⟩
  have hc : c = 0 := by rcases S.ev _ _ he with h' | h' | h' <;> cases h'; rfl
  subst hc
  have up : ∀ f, x.Frees f h.base h.gen → f < i → Hb x f i := fun f hf hlt => by
    obtain ⟨_, _, _, hf, -⟩ := S.frees hf
    exact S.wf.hbSame hf he rfl rfl rfl hlt
  refine ⟨fun f hf => up f (S.ends.mp hf), fun _ => ?_⟩
  obtain ⟨a, m, h1, h2, h3⟩ := D.owes ho rfl
  obtain ⟨-, z, hz, h4⟩ := D.own _ _ he rfl rfl
  have hlt := S.wf.hbForward _ _ h2
  obtain ⟨f, h5, h6⟩ := h4 a _ _ _ h1 (hz.within hlt h1.up fun k h5 h6 => h3 k h5 h6 ⟨_, he⟩) hlt
  exact ⟨f, S.ends.mpr h6, up f h6 h5⟩

theorem Dutiful.erased {outside : Ctx → Bool} : Erasure x outside := by
  have S := D.solo
  refine ⟨fun _ _ _ _ he => False.elim (S.usual he), fun _ _ _ _ he => False.elim (S.usual he),
    fun _ _ _ _ _ _ _ _ he _ hl => ?_, fun _ _ _ _ _ _ _ _ _ he _ _ _ _ _ ⟨_, _, _, _, _, hc, hl⟩ => ?_⟩
  · rw [(D.reached he).2.1] at hl
    cases hl
  · rw [(S.plain hc).1] at hl
    cases hl

theorem Dutiful.hygiene : CryptoHygiene x := by
  have S := D.solo
  exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ hc => (by rcases (S.plain hc).2 with h | h <;> cases h), fun _ _ _ _ _ _ _ _ he =>
      False.elim (S.usual he),
    fun _ _ _ _ he => False.elim (S.usual he), fun _ _ _ _ _ _ _ _ he => False.elim (S.usual he),
    fun _ _ _ _ _ _ _ _ _ he => False.elim (S.usual he), fun _ _ _ _ _ _ _ _ _ _ _ _ he => False.elim (S.usual he),
    ⟨fun _ _ _ _ _ _ _ he => False.elim (S.usual he), fun _ he => False.elim (S.usual he)⟩,
    fun _ he => False.elim (S.usual he)⟩

/-- The guarantees of a single execution, for a text that declares no budget and no recovery. -/
theorem Dutiful.consistent {chan : Nat → Nat} {d : Option Nat} {budget : Nat → Option Nat}
    {recover : (Nat → Nat) → Bool} {outside : Ctx → Bool} {atomic : Bool} (hb : ∀ d, budget d = none)
    (hr : ∀ w, recover w = true) : Consistent x chan d budget recover outside atomic where
  wellFormed := D.solo.wf
  spatial := D.spatial
  temporal := D.temporal
  disjoint := D.solo.rt.disjoint
  raceFree := D.raceFree
  current := D.current
  noLeak := D.noLeak
  confined _ _ _ _ _ _ he := (D.solo.grants (.inl ⟨_, _, he⟩)).2
  lockDiscipline := ⟨fun _ _ _ _ he => False.elim (D.solo.usual he), fun _ _ _ he => False.elim (D.solo.usual he)⟩
  askProvenance _ _ _ _ _ he hc := by cases (D.solo.cites he).symm.trans hc
  constTime _ _ _ _ _ _ _ _ _ he := False.elim (D.solo.usual he)
  noDownFlow i c m ch r a he := by
    have h : m.label = 0 := by
      rcases D.solo.ev _ _ he with h' | h' | h' <;> cases h'
      exact (D.own _ _ he rfl rfl).1
    rw [h]
    exact Nat.zero_and _
  cryptoHygiene := D.hygiene
  erasure := D.erased
  budgetsMet d b h := by rw [hb d] at h; cases h
  required _ _ _ he := False.elim (D.solo.usual he)
  crashConsistent _ _ _ _ := hr _
  lockExclusive := D.solo.rt.lockExclusive
  readsFrom := D.solo.rt.readsFrom

end Gabbro.Core.Axiomatic
