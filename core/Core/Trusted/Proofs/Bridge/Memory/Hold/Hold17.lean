module

public import Core.Trusted.Proofs.Bridge.Memory.Hold.Hold16

/-
  Temporal safety, leak freedom, confinement, shrinking rights and device phases of the reading of every
  admitted run.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv)

theorem uses_ctx {ev : Ev} {c : Ctx} {h : Handle} (hu : ev.Uses c h) : ev.ctx = c := by
  cases ev with
  | access h' e a d => exact hu.2
  | free c0 h0 d => exact hu.1.symm
  | quarantine c0 h0 => exact hu.1.symm
  | protect c0 h0 r => exact hu.1.symm
  | crypto c0 k n p a d => exact hu.1.symm
  | wrap c0 k d => exact hu.1.symm
  | erase c0 h0 => exact hu.1.symm
  | persist c0 h0 => exact hu.1.symm
  | revoke c0 h0 => exact hu.1.symm
  | takeBack c0 h0 => exact hu.1.symm
  | _ => exact False.elim hu

/-- Every event that ends a cell uses a handle of that cell. -/
theorem ends_uses {L : List Ev} {f b gen : Nat} (hend : (XL L).Ends f b gen) :
    ∃ ev c h, L[f]? = some ev ∧ ev.Uses c h ∧ h.base = b ∧ h.gen = gen := by
  rcases hend with ⟨c, h, d, hev, hb, hg⟩ | ⟨c, h, hev, hb, hg⟩ | ⟨c, h, hev, hb, hg⟩ | ⟨c, h, hev, hb, hg⟩
  · exact ⟨_, c, h, hev, ⟨rfl, rfl⟩, hb, hg⟩
  · exact ⟨_, c, h, hev, ⟨rfl, rfl⟩, hb, hg⟩
  · exact ⟨_, c, h, hev, ⟨rfl, rfl⟩, hb, hg⟩
  · exact ⟨_, c, h, hev, ⟨rfl, rfl⟩, hb, hg⟩

theorem temporal_readB {p : Program} {d : Nat} {budget : Domain → Option Nat} {run : Run}
    (h : AdmRun d budget (Sys.init p).ref Book.empty run) : Temporal (readB p run) := by
  obtain ⟨⟨rd, k, ⟨⟨hc, _⟩, hh⟩, hx⟩, ⟨_, _, hw⟩⟩ := fInv_readB h
  refine ⟨?_, ?_, ?_⟩
  · intro i ev c hd hi hu
    obtain ⟨hH, hne, a, sz, o, l, kd, pu, du, hai, hev⟩ := hh.uses i ev c hd hi (Or.inl hu)
    have hec := uses_ctx hu
    exact ⟨hh_to_holds hw.swf hx.selfGrant hH hi hec, live_at hc hh hi hec hne hai hev⟩
  · intro f g base gen hf hg
    obtain ⟨evf, cf, hf', hif, huf, hbf, hgf⟩ := ends_uses hf
    obtain ⟨evg, cg, hg', hig, hug, hbg, hgg⟩ := ends_uses hg
    obtain ⟨_, hnf, _⟩ := hh.uses f evf cf hf' hif (Or.inl huf)
    obtain ⟨_, hng, _⟩ := hh.uses g evg cg hg' hig (Or.inl hug)
    rw [hbf, hgf] at hnf
    rw [hbg, hgg] at hng
    rcases Nat.lt_trichotomy f g with hlt | heq | hgt
    · exact absurd hf (hng f hlt)
    · exact heq
    · exact absurd hg (hnf g hgt)
  · intro a b base s1 s2 gen o1 o2 l1 l2 k1 k2 p1 p2 ha hb
    obtain ⟨c1, d1, ha⟩ := ha
    obtain ⟨c2, d2, hb⟩ := hb
    exact hc.once a b c1 c2 base s1 s2 ⟨gen, o1, l1, k1, p1, d1, ha⟩ ⟨gen, o2, l2, k2, p2, d2, hb⟩

theorem noLeak_readB {p : Program} {d : Nat} {budget : Domain → Option Nat} {run : Run}
    (h : AdmRun d budget (Sys.init p).ref Book.empty run) : NoLeak (readB p run) := by
  obtain ⟨⟨_, _, _, hx⟩, ⟨_, _, hw⟩⟩ := fInv_readB h
  intro i c hd hi hH
  obtain ⟨f, hf, hend, e, he, hec⟩ := hx.leak i c hi hd (holds_to_hh hw.swf hx.selfGrant hH hi rfl)
  exact ⟨f, hend, hb_po hf he hi hec⟩

theorem confined_readB {p : Program} {d : Nat} {budget : Domain → Option Nat} {run : Run}
    (h : AdmRun d budget (Sys.init p).ref Book.empty run) : Confined (readB p run) := by
  obtain ⟨⟨rd, k, ⟨⟨hc, _⟩, hh⟩, hx⟩, ⟨_, _, hw⟩⟩ := fInv_readB h
  intro i c dd hd a hi
  obtain ⟨hH, hne, a', sz, o, l, kd, pu, du, hai, hev⟩ := hh.uses i _ c hd hi (Or.inr ⟨dd, a, rfl⟩)
  exact ⟨hh_to_holds hw.swf hx.selfGrant hH hi rfl, live_at hc hh hi rfl hne hai hev⟩

theorem rightsShrink_readB {p : Program} {d : Nat} {budget : Domain → Option Nat} {run : Run}
    (h : AdmRun d budget (Sys.init p).ref Book.empty run) : RightsShrink (readB p run) := by
  obtain ⟨⟨_, _, _, hx⟩, ⟨_, _, hw⟩⟩ := fInv_readB h
  intro i c hd r hi
  obtain ⟨h0, hH, hb, hgn, hl⟩ := hx.shrink i c hd r hi
  exact ⟨h0, hh_to_holds hw.swf hx.selfGrant hH hi rfl, hb, hgn, hl⟩

theorem devicePhase_readB {p : Program} {d : Nat} {budget : Domain → Option Nat} {run : Run}
    (h : AdmRun d budget (Sys.init p).ref Book.empty run) : DevicePhase (readB p run) := by
  obtain ⟨⟨_, _, _, hx⟩, ⟨_, _, hw⟩⟩ := fInv_readB h
  intro i c dev ph hi
  obtain ⟨hd, hH, hb, hwr, a, sz, o, l, pu, du, c', ha⟩ := hx.device i c dev ph hi
  refine ⟨hd, hh_to_holds hw.swf hx.selfGrant hH hi rfl, hb, hwr, a, sz, o, l, pu, c', du, ?_⟩
  rw [hb]
  exact ha

end Gabbro.Core.Bridge
