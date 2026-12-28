module

public import Core.Lang.M0a.Proofs.Decls.Single
public import Core.Lang.M0a.Proofs.B.Ran

/-
  The shape of an execution of the text of a program in B: `Ran.solo`.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal

variable {x : Execution} {hw : Hw} {p : Prog} {t0 : Ctx → TCtl}

theorem Ran.wf (R : Ran p hw t0 x) : x.WellFormed := by
  obtain ⟨_, _, X⟩ := R.run
  exact X.parts.2.2.1

/-- The events of a context of the program and its thread. -/
theorem Ran.thread (R : Ran p hw t0 x) {c : Ctx} (ho : (Decl.ofText p.text).outside c = false) : ∃ evs,
    x.EventsOf c evs ∧ Thread x (elaborateText p.text) hw c (t0 c) evs ∧ (c ≠ 0 → ∀ q ∈ evs, q.2 ≠ .crash ∧
      q.2 ≠ .crashWarm → ∃ s c₀ d, x.event s = some (.spawn c₀ c d)) := by
  obtain ⟨_, _, X⟩ := R.run
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := X
  obtain ⟨evs, h1, h2, -⟩ := h c
  obtain ⟨h3, h4, -⟩ := h2 ho
  refine ⟨evs, h1, h3, fun hc q hq hn => ?_⟩
  obtain ⟨s, c₀, d, h5, -⟩ := h4 hc q hq hn
  exact ⟨s, c₀, d, h5⟩

/-- A step of the program context makes each of its events. -/
theorem Ran.go (R : Ran p hw t0 x) {c : Ctx} (ho : (Decl.ofText p.text).outside c = false) {i : Nat} {e : Ev}
    (he : x.event i = some e) (hc : e.Of c) : ∃ s s', ThreadGo x (elaborateText p.text) hw c i s e s' := by
  obtain ⟨evs, h1, h2, -⟩ := R.thread ho
  obtain ⟨s, s', -, h⟩ := h2.walk (P := fun _ _ => True) R.wf (fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial) h1 trivial he hc
  exact ⟨s, s', h⟩

variable (hp : p.Lone) (hs : Selected p.text hw)
include hp hs

/-- Every context but 0 is an outside party. -/
theorem Ran.others (R : Ran p hw t0 x) {i : Nat} {e : Ev} (he : x.event i = some e) (hh : e.ofHw = false)
    (hc : e.ctx ≠ 0) : (Decl.ofText p.text).outside e.ctx = true := by
  cases ho : (Decl.ofText p.text).outside e.ctx with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨evs, h1, -, h2⟩ := R.thread ho
    obtain ⟨s, c₀, d, h3⟩ := h2 hc _ (h1.1 i e he (.inl ⟨rfl, hh⟩))
      ⟨fun h => (by cases (show e = .crash from h); cases hh),
        fun h => (by cases (show e = .crashWarm from h); cases hh)⟩
    cases ho' : (Decl.ofText p.text).outside c₀ with
    | false =>
      obtain ⟨_, _, h4⟩ := R.go ho' h3 (.inl ⟨rfl, rfl⟩)
      exact go_no_spawn (fun _ _ => hp.instrForm) h4 rfl
    | true =>
      obtain ⟨_, _, X⟩ := R.run
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := X
      obtain ⟨evs, h4, -, h5⟩ := h c₀
      rcases h5 ho' _ (h4.1 s _ h3 (.inl ⟨rfl, rfl⟩)) with ⟨_, h⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | h | h |
        ⟨_, _, _, _, _, _, _, -, h, -⟩ | ⟨_, _, _, _, _, _, _, _, -, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _,
            _, h, -⟩ |
        ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h

/-- An execution of the text of a program is one of a single program context among outside parties that reach only
    memory of their own. -/
theorem Ran.solo (R : Ran p hw t0 x) : Solo x hw := by
  have K := hp.calm hs
  obtain ⟨_, _, X⟩ := id R.run
  obtain ⟨-, -, hwf, hd, hrt, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, -, h19, -, -, -, -, h24, h25, h26,
    h27, h28, -⟩ := id X
  have no : ∀ {a : Prop} {b : Bool}, b = true → (b = false → a) := fun h h' => by rw [h] at h'; cases h'
  refine ⟨hwf, hrt, R.dur, K.pages, fun i e he => ?_⟩
  cases hh : e.ofHw with
  | true =>
    refine .inr (.inr ?_)
    cases e with
    | crash => exact .crash
    | noise => exact .noise _ _
    | writeBack => exact .writeBack _
    | clockJump => exact .jump _ _
    | crashWarm => exact no K.reset (h19 _ he).2
    | fault =>
      rcases h6 _ _ _ he with h | h
      · rw [K.faults] at h; cases h
      · exact no K.stable h
    | drainDev => exact no K.coherent (h25 _ _ he).1
    | drainDevTo => exact no K.coherent (h26 _ _ _ _ he).1
    | undRead => exact no K.undeclared (h7 _ _ _ he).1
    | undWrite => exact (h8 _ _ _ he).1.elim (no K.undeclared) fun h => no K.quiet h.1
    | undRegRead => exact no K.undeclared (h10 _ _ _ _ he).1
    | aliasPage => exact no K.resident (h11 _ _ _ _ he).1
    | copyOut => exact no K.resident (h12 _ _ _ he).1
    | physObs => exact no K.physical (h13 _ _ _ he).1
    | physObsCF => exact no K.physical (h14 _ _ _ _ he).1
    | restore => exact no K.restore (h15 _ he)
    | fork => exact no K.restore (h16 _ he)
    | hwFlip =>
      rcases h17 _ _ _ he with h | h
      · exact no K.stable h
      · exact no K.image h.2
    | _ => cases hh
  | false =>
    by_cases hc : e.ctx = 0
    · refine .inl ?_
      obtain ⟨_, _, h⟩ := R.go K.main he (.inl ⟨hc, hh⟩)
      rcases go_main (fun _ _ => hp.instrForm) (fun c m h => R.msgs i c m (h ▸ he)) h with h | rfl | h
      · exact h
      · cases hh
      · obtain ⟨evs, h1, h2, -⟩ := R.thread K.main
        obtain ⟨h3, h4, h5⟩ := thread_even K.cpuFaults K.stable K.undeclared h2 _ (h1.1 i e he (.inl ⟨hc, hh⟩))
        cases e with
        | glitch => exact (h3 _ _ _ _ _ rfl).elim
        | glitchPc => exact (h4 _ _ _ _ _ _ rfl).elim
        | undSet => exact (h5 _ _ _ _ _ _ rfl).elim
        | resetDev => exact no K.reset (h24 _ _ he)
        | crashWarm => cases hh
        | allocFresh => exact (X.zeroed K.zeroes _ _ _ _ _ _ _ _ _ _ _ _ _ he).elim
        | _ => exact h.elim
    · refine .inr (.inl ?_)
      have ho := R.others hp hs he hh hc
      have hcl := hp.headed.clearance
      obtain ⟨evs, h1, -, h2⟩ := h28 e.ctx
      have hcf := hp.confined hs ho
      have h3 := h2 ho _ (h1.1 i e he (.inl ⟨rfl, hh⟩))
      dsimp only at h3
      rcases h3 with ⟨m, h⟩ | ⟨h, e', h, h4, h5, h6', hq, ⟨hb, hx⟩, h7', -, -, h8'⟩ | ⟨_, _, h, -, h', -⟩ | h | h |
        ⟨b, n, g, o, l, kd, pu, hkd, h, -, -, h4, h5, h6', h7', -, h8', h9', -⟩ | ⟨_, _, _, _, _, _, _, _, -, h, h', -⟩
            |
        ⟨d, h', _, h, -, h4, h5, h6', -⟩ | ⟨d, h', _, h, -, h4, h5, h6', -⟩ | ⟨c', _, _, h, -, -, -, h4⟩ |
        ⟨l, g, h⟩ | ⟨_, h⟩
      · have := R.msgs i e.ctx m (by rw [← h]; exact he)
        rw [h]
        exact .recv _ _ hc this.1 this.2
      · subst h
        obtain ⟨h9', h10', -, n, c', size, o, lb, k, pu, du, ly, shp, h11', -, h12', h13'⟩ := h8' hcf
        refine .access _ _ hc h4 h5 h6' h7' h10' (R.words i _ _ _ _ he ho) ?_ ⟨n, c', size, o, lb, k, pu, du, ly,
          shp, ?_,
          h12', h13'⟩ hq hb hx
        · rcases h9' with h | ⟨r, h14', h15', -, -, h16'⟩
          · exact ⟨_, rfl, rfl, h, .inl rfl⟩
          · rcases h16' with h16' | ⟨h16', -, h'', h17', h18', h19'⟩
            · exact no K.iommu h16'
            · exact ⟨h'', h17', h18', h19', .inr ⟨r, h14', h16'⟩⟩
        · rcases h11' with h | ⟨_, h⟩
          · exact h
          · exact (X.zeroed K.zeroes _ _ _ _ _ _ _ _ _ _ _ _ _ h).elim
      · exact no K.coherent h'
      · rw [h] at hh; cases hh
      · rw [h] at hh; cases hh
      · rw [hcl] at h8'
        rw [h, h8', h9', ← congrFun hd]
        exact .alloc _ _ _ _ _ _ hc h4 h5 h6' h7' hkd
      · exact no K.zeroes h'
      · rw [hcl] at h4
        rw [h, h4]
        exact .grant _ _ _ hc h5 h6'
      · rw [hcl] at h4
        rw [h, h4]
        exact .share _ _ _ hc h5 h6'
      · rcases h4 with ⟨h4, -⟩ | ⟨h4, -⟩
        · exact no K.signals h4
        · rw [K.device] at h4; cases h4
      · rw [h]
        exact .flush _ _ _ hc
      · rw [h] at he
        exact no K.reset (h24 _ _ he)

end Gabbro.Core.Lang.M0a
