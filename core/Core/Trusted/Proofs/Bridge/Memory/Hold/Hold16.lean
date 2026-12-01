module

public import Core.Trusted.Proofs.Bridge.Memory.Hold.Hold15

/-
  The final facts about the reading of an admitted run, and their translation from index form to B's
  forms with happens-before: holding a handle and a cell being live at an event.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv)

/-- Cell, access, handle and event-time facts together. -/
def FInv : List Ev → Reader → Book → Prop := fun P rd k => HMInv P rd k ∧ HExt P

theorem fInv_kept {d0 : Ctx → Nat} {m0 : Nat → List Ctx} {d : Nat} {budget : Domain → Option Nat} :
    Kept d0 m0 d budget FInv := by
  intro P rd k r hw ⟨hm, hx⟩ hb hg hadm
  exact ⟨hmInv_kept P rd k r hw hm hb hg hadm, hext_step hm.2 hm.1.1 hx hg hadm⟩

theorem fInv_readB {p : Program} {d : Nat} {budget : Domain → Option Nat} {run : Run}
    (h : AdmRun d budget (Sys.init p).ref Book.empty run) :
    (∃ rd k, FInv (readEvents (startReader p) 0 run) rd k) ∧
      ∃ rd k, WInv (fun _ => p.dom0) p.groups (readEvents (startReader p) 0 run) rd k := by
  refine ⟨kept_readB fInv_kept ⟨⟨memInv_start p, holdInv_start p⟩, ⟨?_, ?_, ?_, ?_⟩⟩ h, ?_⟩
  · intro i c d h a hi
    cases hi
  · intro i c hi
    cases hi
  · intro i c h r hi
    cases hi
  · intro i c dev ph hi
    cases hi
  · obtain ⟨rd, k, hw⟩ := wInv_run run [] (startReader p) Book.empty (wInv_start p (fun _ => p.dom0) p.groups) h
    rw [List.nil_append] at hw
    exact ⟨rd, k, hw⟩

/-- A give in a reading where grants stay with their context is an event of the receiving context. -/
theorem gives_ctx {L : List Ev} (hsg : ∀ (i c d : Nat) (h : Handle) (a : Option Nat), L[i]? = some (Ev.grant c d h a) → c = d)
    {c : Ctx} {h : Handle} {g : Nat} (hgv : (XL L).Gives c h g) : ∃ e, L[g]? = some e ∧ e.ctx = c := by
  rcases hgv with ⟨_, _, _, _, _, _, hev, _⟩ | ⟨d, a, hev⟩ | ⟨_, hev, _⟩
  · exact ⟨_, hev, rfl⟩
  · exact ⟨_, hev, hsg g d c h a hev⟩
  · exact ⟨_, hev, rfl⟩

/-- Every event that takes a handle from a context is an event of that context. -/
theorem loses_ctx {L : List Ev} {c : Ctx} {h : Handle} {l : Nat} (hl : (XL L).Loses c h l) :
    ∃ e, L[l]? = some e ∧ e.ctx = c := by
  rcases hl with ⟨_, _, hev⟩ | ⟨_, hev⟩ | hev | hev | hev | ⟨_, hev⟩ | hev <;> exact ⟨_, hev, rfl⟩

theorem hh_to_holds {L : List Ev} {d0 : Ctx → Nat} {m0 : Nat → List Ctx}
    (hf : ∀ i j, Sw (Execution.ofList L d0 m0) i j → i < j)
    (hsg : ∀ (i c d : Nat) (h : Handle) (a : Option Nat), L[i]? = some (Ev.grant c d h a) → c = d)
    {c : Ctx} {h : Handle} {i : Nat} {e : Ev} (hH : HH L c h i) (hi : L[i]? = some e) (hc : e.ctx = c) :
    (Execution.ofList L d0 m0).Holds c h i := by
  obtain ⟨g, hgi, hgv, hno⟩ := hH
  obtain ⟨eg, hg, hgc⟩ := gives_ctx hsg hgv
  exact ⟨g, hb_po hgi hg hi (hgc.trans hc.symm), hgv, fun l h1 h2 hlos =>
    hno l (hb_lt hf h1) (hb_lt hf h2) hlos⟩

theorem holds_to_hh {L : List Ev} {d0 : Ctx → Nat} {m0 : Nat → List Ctx}
    (hf : ∀ i j, Sw (Execution.ofList L d0 m0) i j → i < j)
    (hsg : ∀ (i c d : Nat) (h : Handle) (a : Option Nat), L[i]? = some (Ev.grant c d h a) → c = d)
    {c : Ctx} {h : Handle} {i : Nat} {e : Ev} (hH : (Execution.ofList L d0 m0).Holds c h i)
    (hi : L[i]? = some e) (hc : e.ctx = c) : HH L c h i := by
  obtain ⟨s, hsi, hgv, hno⟩ := hH
  obtain ⟨eg, hg, hgc⟩ := gives_ctx hsg hgv
  refine ⟨s, hb_lt hf hsi, hgv, fun l hsl hli hlos => ?_⟩
  obtain ⟨el, hel, helc⟩ := loses_ctx hlos
  exact hno l (hb_po hsl hg hel (hgc.trans helc.symm)) (hb_po hli hel hi (helc.trans hc.symm)) hlos

/-- A cell allocated by context `c` before event `i` of `c` and not ended before it is live at `i`,
    since every later end of it is an event of `c`. -/
theorem live_at {L : List Ev} {d0 : Ctx → Nat} {m0 : Nat → List Ctx} {rd : Reader} {k : Book}
    (hc : CellInv L rd k) (hh : HoldInv L rd) {c : Ctx} {b gen i a sz o l pu du : Nat} {kd : CellKind} {e : Ev}
    (hi : L[i]? = some e) (hec : e.ctx = c) (hne : NoEndBefore L b gen i) (hai : a < i)
    (ha : L[a]? = some (Ev.alloc c b sz gen o l kd pu du)) : (Execution.ofList L d0 m0).LiveAt i b gen := by
  refine ⟨a, sz, o, l, kd, pu, ⟨c, du, ha⟩, hb_po hai ha hi hec.symm, ?_⟩
  intro f hend
  rcases Nat.lt_trichotomy f i with hfi | rfl | hif
  · exact absurd hend (hne f hfi)
  · exact Or.inl rfl
  · right
    obtain ⟨ef, a', sz', hef, hat⟩ := hh.endsBy f b gen hend
    have hsame := hc.once a' a ef.ctx c b sz' sz hat ⟨gen, o, l, kd, pu, du, ha⟩
    subst hsame
    obtain ⟨g1, o1, l1, k1, p1, d1, h1⟩ := hat
    have h12 := Option.some.inj (h1.symm.trans ha)
    injection h12 with hctx
    exact hb_po hif hi hef (hec.trans hctx.symm)

end Gabbro.Core.Bridge
