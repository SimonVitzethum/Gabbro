module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Labels.Places

/-
  The legs on S that read the labels of a run, for several threads: no label flows down, what is stored stays within
  the label of its region, and what a thread leaves behind holds no secret.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {I : Img} {img : S.SImage} {os : S.Os} {hw : S.SHw} {s f : S.SState} {k i : Nat} {tr : S.STrace}

theorem lflows_zero {a b : Nat} (h : a = 0) : S.LFlows a b := by rw [h]; exact Nat.zero_and b

theorem Wipes.clears_in {reg : S.GReg → Nat} {flag rip : Nat} (h : Wipes I reg flag rip) (H : Standing I img) :
    img.ClearsFirst reg flag rip := by
  induction h with
  | clean h1 h2 => exact .clean (fun q => by rw [h1]; rfl) (by rw [h2]; rfl)
  | const h1 _ ih => exact .const (H _ _ h1).1 ih
  | cmp h1 h2 h3 _ ih => exact .cmp (H _ _ h1).1 (by rw [h2]; rfl) (by rw [h3]; rfl) ih

variable (C : Crowded img tr) (H : Standing I img) (hl : ∀ q, img.decl.qlabel q = 0) (h0 : Wiping I S.Taint.start 0)
  (hD : ∀ x, S.Taint.inDurable img x = false) (hr : S.SRun img os hw (S.SState.start os) tr f)

include C H hl h0 hD hr

/-- At a call the caller has no label, and the host stores nothing. -/
theorem Crowded.call_blank {n r : Nat} {args : List Nat} {ps : List S.Pending}
    (hq : tr[i]? = some (s, .call k n args r ps)) :
    (∃ t, s.threads k = some t) ∧ ps = [] ∧ Spotless (tr.taint img i) k := by
  obtain ⟨v, h1, _⟩ := hr.at_ hq
  cases h1 with
  | call h2 _ h3 =>
    exact ⟨⟨_, h2⟩, (C.quiet_at hq).resolve_left nofun, C.spotless H hl h0 hD hr hq h2 h3 nofun nofun⟩

/-- **No downward flow.** -/
theorem Crowded.noDownFlow : S.NoDownFlow tr img := by
  have shown : ∀ {i k n r : Nat} {args : List Nat} {ps : List S.Pending} {s : S.SState},
      tr[i]? = some (s, .call k n args r ps) → tr.outLabel img i k = 0 ∧ tr.releaseLabel img i k = 0 :=
    fun {i k n r args ps s} hq => by
      obtain ⟨⟨t, ht⟩, _, h⟩ := C.call_blank H hl h0 hD hr hq
      have M := (C.labelled H hl h0 hD hr hq).toStainless
      rw [S.STrace.outLabel, S.STrace.releaseLabel, hq]
      dsimp only
      rw [ht]
      constructor
      · refine or_zero h.args ?_
        split
        · exact M.range _ _
        · rfl
      · refine or_zero (h.argsBut _) ?_
        split
        · exact M.range _ _
        · rfl
  refine ⟨⟨fun i k ch q v ⟨s, n, args, r, ps, hq, _⟩ => ?_, fun i s k n args r ps hq _ => ?_,
    fun i s k rip m r hq hc => ?_⟩, fun i k t ht => ?_, fun rip d k a hc => ?_⟩
  · obtain ⟨h1, h2⟩ := shown hq
    exact ⟨fun _ => lflows_zero h1, lflows_zero h2⟩
  · exact lflows_zero (C.call_blank H hl h0 hD hr hq).2.2.args
  · obtain ⟨t, ht, rfl⟩ := run_exec hr hq
    have h := C.spotless H hl h0 hD hr hq ht hc nofun nofun
    refine lflows_zero ?_
    rw [taint_succ hq]
    exact (h.exec (C.labelled H hl h0 hD hr hq).toStainless ht hc rfl).2.flag
  · obtain ⟨⟨s, e⟩, hq, ht⟩ := Option.bind_eq_some_iff.mp ht
    exact ((C.labelled H hl h0 hD hr hq).wipes k t ht).clears_in H
  · cases C.code _ _ hc

/-- **What is stored stays within the label of its region.** -/
theorem Crowded.storesWithinLabel : S.StoresWithinLabel tr img := by
  refine ⟨fun i _ _ _ _ _ _ _ _ _ _ _ => lflows_zero (C.writeLabel H hl h0 hD hr i),
    fun i s k n args r ps p hq hp => ?_⟩
  obtain ⟨_, rfl, _⟩ := C.call_blank H hl h0 hD hr hq
  cases hp

/-- No thread stores a secret. -/
theorem Crowded.no_secret {w a : Nat} : ¬ S.StoresSecret tr img w k a := by
  rintro (⟨_, _, _, _, _, h⟩ | ⟨s, n, args, r, ps, p, hq, _, hp, _⟩)
  · rw [C.writeLabel H hl h0 hD hr w] at h
    exact Nat.lt_irrefl _ h
  · obtain ⟨_, rfl, _⟩ := C.call_blank H hl h0 hD hr hq
    cases hp

/-- **Nothing secret is left behind.** -/
theorem Crowded.erasure : S.Erasure tr img f := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd h (C.no_secret H hl h0 hD hr),
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq => ((C.quiet_at hq).resolve_left nofun).elim,
    fun i st k n args r ps hq _ => ?_, fun i k kt st hq => ?_, fun i k d' _ ho => absurd ho (C.not_op rfl)⟩
  · obtain ⟨_, _, h⟩ := C.call_blank H hl h0 hD hr hq
    exact ⟨fun q => by rw [h.reg q], by rw [h.flag]⟩
  · exact ((C.quiet_at hq).resolve_left nofun).elim

end Gabbro.Core.Lang.M0a.OnS
