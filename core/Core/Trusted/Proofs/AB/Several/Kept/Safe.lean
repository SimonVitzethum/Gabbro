module

public import Core.Trusted.Proofs.AB.Several.Kept.Use

/-
  Memory safety of an execution with several contexts: accesses stay inside live cells the context holds
  (`Watch.spatial`, `Watch.temporal`), at typed slots (`Watch.typed`), and no key cell is touched.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {x : Execution} {t0 : Ctx → TCtl}
  {img ua : Nat → Nat}

/-- Every outside party is confined. -/
abbrev Confines (decl : Decl) (hw : Hw) : Prop := ∀ c, decl.outside c = true → hw.confined c = true

variable (W : Watch code decl hw dom t0 img ua x)
include W

theorem Watch.created {a b m g o l : Nat} {k : CellKind} {pu : Nat} (h : x.Created a b m g o l k pu) :
    ∃ c d ly shp, x.event a = some (.alloc c b m g o l k pu d ly shp) := by
  rcases h with h | ⟨_, _, _, _, _, h⟩
  · exact h
  · exact (W.several.plain _ _ h).elim

theorem Watch.spatial (hcf : Confines decl hw) : Spatial x := by
  have hP := W.several.plain
  refine ⟨⟨fun i h e a d he => ?_, fun _ _ _ he => (hP _ _ he).elim⟩, fun _ _ _ _ _ _ _ _ he => (hP _ _ he).elim⟩
  obtain ⟨n, c, m, o, l, k, pu, du, ly, shp, h1, h2, h3, h4, -, -, -, h5, -, h6⟩ := W.reach hcf he
  have hb := (W.several.rt.disjoint.1 _ _ _ _ _ _ _ _ (.inl ⟨_, _, _, _, h1⟩)).2
  exact ⟨fun h => (h5 h).1, Nat.lt_of_lt_of_le h4 hb, n, m, o, l, k, pu, .inl ⟨_, _, _, _, h1⟩, h3, h4,
    W.several.wf.hbForward _ _ h2, hb, fun h => (h5 h).2, h6⟩

theorem Watch.once_freed {f g b n : Nat} (hf : x.Frees f b n) (hg : x.Frees g b n) : f = g := by
  have hw' := W.several.wf
  obtain ⟨c, h, d, shp, h1, rfl, rfl⟩ := id hf
  obtain ⟨c', h', d', shp', h2, h3, h4⟩ := id hg
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, h5⟩ := W.live h1 (.inl ⟨rfl, rfl⟩)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, h6⟩ := W.live h2 (.inl ⟨rfl, rfl⟩)
  rcases h5 g hg with h7 | h7
  · exact h7.symm
  · rcases h6 f (by rw [h3, h4]; exact hf) with h8 | h8
    · exact h8
    · exact absurd (hw'.hbForward _ _ h7) (Nat.lt_asymm (hw'.hbForward _ _ h8))

theorem Watch.temporal (hcf : Confines decl hw) : Temporal x := by
  have hP := W.several.plain
  refine ⟨fun i e c h he hu => .inl ⟨W.held hcf he (.inl hu), W.liveAt he (.inl hu)⟩,
    fun _ _ _ _ he => (hP _ _ he).elim, fun _ _ _ _ _ _ _ _ _ he => (hP _ _ he).elim,
    fun f g b n hf hg => W.once_freed (W.ends.mp hf) (W.ends.mp hg), fun a b _ _ _ _ _ _ _ _ _ _ _ _ h h' => ?_,
    fun _ _ _ _ _ he => (hP _ _ he).elim, fun _ _ he => (hP _ _ he).elim, fun _ _ _ _ he => (hP _ _ he).elim,
    fun _ _ _ _ _ he => (hP _ _ he).elim⟩
  obtain ⟨_, _, _, _, h⟩ := W.created h
  obtain ⟨_, _, _, _, h'⟩ := W.created h'
  exact W.once h h'

theorem Watch.confinement (hcf : Confines decl hw) : Confined x ∧ SharesConfined x :=
  ⟨fun _ _ _ _ _ _ he => ⟨W.held hcf he (.inr (.inl ⟨_, _, _, rfl⟩)), W.liveAt he (.inr (.inl ⟨_, _, _, rfl⟩))⟩,
    fun _ _ _ _ _ he => ⟨W.held hcf he (.inr (.inr ⟨_, _, rfl⟩)), W.liveAt he (.inr (.inr ⟨_, _, rfl⟩))⟩⟩

theorem Watch.typed (hcf : Confines decl hw) : Typed x := by
  have S := W.several
  have hP := S.plain
  have none_ : ∀ {b n : Nat} {P : Prop}, x.durRegion = some (b, n) → P := fun h => by cases S.dur.symm.trans h
  refine ⟨fun i h e a d he => ?_, fun i c h d shp he => ?_, fun _ _ _ he => (hP _ _ he).elim,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => none_ h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ he => (hP _ _ he).elim,
    fun _ _ _ he => hP _ _ he, fun _ _ _ he => hP _ _ he, fun _ _ _ _ _ _ _ he => hP _ _ he,
    fun _ _ _ _ he => hP _ _ he, fun _ _ _ _ he => hP _ _ he, fun _ _ _ _ _ _ _ _ _ _ he => (hP _ _ he).elim,
    fun _ _ _ he => (hP _ _ he).elim, fun _ _ he => (hP _ _ he).elim, fun _ _ _ _ he => (hP _ _ he).elim,
    fun _ _ _ he => hP _ _ he, fun _ _ _ he => hP _ _ he, fun _ _ _ _ he => hP _ _ he,
    fun _ _ _ he => (hP _ _ he).elim, fun i c b m g o l k pu du ly shp he => ?_,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ he => (hP _ _ he).elim, fun _ _ _ he => hP _ _ he⟩
  · obtain ⟨n, c, m, o, l, k, pu, du, ly, shp, h1, h2, h3, -, h4, h5, h6, h7, -⟩ := W.reach hcf he
    exact ⟨n, c, m, o, l, k, pu, du, ly, shp, .inl h1, S.wf.hbForward _ _ h2, h3, h4, h5, h6, fun h => (h7 h).2⟩
  · have hn : (Ev.free c h d shp).Needs c h := .inl ⟨rfl, rfl⟩
    obtain ⟨k, R, u, run, ix, L, H, h1, -, hK, -⟩ := W.seen he rfl
    obtain ⟨j, _, h2, h3, h4⟩ := H.mirrored h1 (Nat.lt_succ_self i) he rfl
    cases h4
    obtain ⟨n, c', m, o, l, kd, pu, du, ly, shp', h5, h6, -, h7⟩ := H.cell hK S h2 h3 id
      (H.needs hK h3 (.inl ⟨rfl, rfl⟩)).2
    rcases (agree_typed (ua := fun _ => 0) hK fun snap =>
        not_mem_restore_of_cryptoHygienic hK.guar.cryptoHygienic snap).2.1 _ _ _ _ _ h3 with
      h8 | ⟨_, _, _, _, _, _, _, _, _, h8 | ⟨_, h8⟩, -⟩
    · exact .inl h8
    · obtain ⟨-, rfl, -⟩ := h7 _ _ _ _ _ _ _ _ _ _ h8
      obtain ⟨_, _, _, _, _, _, _, _, _, _, g1, -, g2, g3⟩ := W.live he hn
      cases W.once h5 g1
      exact .inr ⟨n, m, o, l, kd, pu, du, ly, shp', .inl h5, h6, g2, fun f hf => g3 f (W.ends.mp hf)⟩
    · exact H.never h8 rfl
  · obtain ⟨_, _, _, _, _, _, st, H, h1, h2, -, -, h3⟩ := W.step he rfl rfl
    cases h1
    exact (h3 _ fun _ hK _ => hK.guar.memorySafe).2.2.2.2.2.1

theorem Watch.hygiene (hcf : Confines decl hw) : CryptoHygiene x := by
  have hP := W.several.plain
  refine ⟨fun i h e a d he _ _ _ _ _ hc => ?_, fun _ _ _ _ _ _ _ _ he => (hP _ _ he).elim,
    fun _ _ _ _ he => (hP _ _ he).elim, fun _ _ _ _ _ _ _ _ he => (hP _ _ he).elim,
    fun _ _ _ _ _ _ _ _ _ he => (hP _ _ he).elim, fun _ _ _ _ _ _ _ _ _ _ _ _ he => (hP _ _ he).elim,
    ⟨fun _ _ _ _ _ _ _ he => (hP _ _ he).elim, fun _ he => (hP _ _ he).elim⟩, fun _ he => (hP _ _ he).elim⟩
  obtain ⟨_, _, _, _, hc⟩ := W.created hc
  obtain ⟨n, c, m, o, l, k, pu, du, ly, shp, h1, -, -, -, -, -, -, -, h2, -⟩ := W.reach hcf he
  cases W.once h1 hc
  cases h1.symm.trans hc
  exact h2 rfl

/-- No event cites an answer. -/
theorem Watch.cites {i : Nat} {e : Ev} (he : x.event i = some e) : e.cites = none := by
  have hP := W.several.plain _ _ he
  cases e with
  | access => exact hP.2.2.1
  | send => exact hP.2
  | grant => exact hP
  | crypto => exact hP.elim
  | _ => rfl

theorem Watch.current : Current x :=
  ⟨fun _ _ _ _ _ he => (by cases W.cites he), fun _ _ _ _ _ _ he => (by cases W.cites he),
    fun _ _ _ _ _ _ he => (by cases W.cites he)⟩

/-- Accesses and cells carry no secret. -/
theorem Watch.low {i : Nat} {e : Ev} (he : x.event i = some e) : (∀ h ev a d, e = .access h ev a d → ev.label = 0) ∧
    (∀ c b m g o l k pu d ly shp, e = .alloc c b m g o l k pu d ly shp → l = 0) ∧
    ∀ c d h, ((∃ a shp, e = .grant c d h a shp) ∨ ∃ shp, e = .share c d h shp) → decl.outside c = false →
      decl.outside d = false := by
  refine ⟨fun h ev a d h1 => ?_, fun c b m g o l k pu d ly shp h1 => ?_, fun c d h h1 hc => ?_⟩
  · subst h1
    cases hc : decl.outside ev.ctx with
    | true => exact (W.loose he hc).1
    | false =>
      obtain ⟨_, _, _, _, _, _, st, H, h1, -, -, h2, -⟩ := W.step he rfl rfl
      cases h1 with
      | access _ _ _ _ _ _ h3 => rw [(h3 (W.several.own _ _ _ _ _ he hc)).1]; exact h2.2
  · subst h1
    obtain ⟨_, _, _, _, _, _, st, H, h1, -, -, h2, -⟩ := W.step he rfl rfl
    cases h1
    exact h2.2
  · rcases h1 with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;>
    · obtain ⟨_, _, _, _, _, _, st, H, h1, -, -, h2, -⟩ := W.step he rfl rfl
      cases h1 <;> exact h2.2 hc

theorem Watch.erased {outside : Ctx → Bool} : Erasure x outside := by
  have hP := W.several.plain
  refine ⟨fun _ _ _ _ he => (hP _ _ he).elim, fun _ _ _ _ he => (hP _ _ he).elim,
    fun _ _ _ _ _ _ _ _ he _ hl => ?_, fun _ _ _ _ _ _ _ _ _ he _ _ _ _ _ ⟨_, _, _, _, _, hc, hl⟩ => ?_⟩
  · rw [(W.low he).1 _ _ _ _ rfl] at hl
    cases hl
  · obtain ⟨_, _, _, _, hc⟩ := W.created hc
    rw [(W.low hc).2.1 _ _ _ _ _ _ _ _ _ _ _ rfl] at hl
    cases hl

theorem Watch.stores : StoresWithinLabel x :=
  ⟨fun _ _ _ _ _ he _ _ _ => by rw [(W.low he).1 _ _ _ _ rfl]; exact Nat.zero_and _,
    fun _ _ _ he => (W.several.plain _ _ he).elim⟩

end Gabbro.Core.Axiomatic
