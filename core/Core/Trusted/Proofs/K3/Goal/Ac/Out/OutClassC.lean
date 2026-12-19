module

public import Core.Trusted.Proofs.K3.Goal.Ac.Out.OutClassB
public import Core.Trusted.Proofs.K3.M1.Inout2.MemAllStepsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The reference invariant of `p_out` after every prefix of the emitted run of a
  free-start run: at an acting event the head step is the classified step (its
  preservation lemmas from `OutRefA` and the facts the form carries) and the
  following tick and touch keep it; at an outside event the preservation lemmas
  of `OutClassA` apply.
-/

/-- The reference invariant after any prefix of one classified event at `p_out`. -/
theorem outRefInv_after_emit_take {hw : Hw} (hpw : hw.pageWords ≠ 0)
    {u : CSys} (hu : InvOutFree hw u) {e : Option CEv} (hev : OutEvForm hw u e)
    {n : Nat} (hn : n ≤ (CEv.emit e).length) :
    OutRefInv hw (u.ref.after ((CEv.emit e).take n)) := by
  have href0 : OutRefInv hw u.ref := hu.1
  rcases hev with (⟨d, cell, w, vv, rd, rfl⟩ | ⟨b, d, cell, w, vv, rd, rfl, -, hover,
      hfreed, halign, hbound⟩ | ⟨d, cell, w, vv, rd, rfl, -⟩ |
    ⟨b, g, d, cell, w, vv, rd, rfl, -, -, -, -⟩ | ⟨b, g, shp, d, cell, w, vv, rd, rfl, -, hshp,
      hlive, -, -⟩ | ⟨b, g, shp, d, cell, w, vv, rd, rfl, -, hshp, hlive, -, -⟩ |
    ⟨b, g, shp, d, cell, w, vv, rd, rfl, -, hshp, hlive, -, -⟩ | ⟨q, d, cell, w, vv, rd, rfl, -, -⟩ |
    ⟨cap, ev, rfl, -, hlab, -, -, -, -, -⟩ | ⟨m, rfl, hl, hp⟩ | ⟨loc, gen, rfl⟩ |
    ⟨⟨shp, rfl, hshp0⟩, -⟩ | ⟨base, size, pup, rfl, hsizepos, hbasealign, hsizealign, hbound, hover,
      hfreed⟩ | ⟨dd, cap, rfl, -, hwr, husable⟩ | ⟨dd, cap, rfl, -, hwr, husable⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, nn, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩)
  · have hemit : CEv.emit (some (.act 0 none vv d cell w rd)) =
        [.tick 0 d rd, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 2 := hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · exact href0
    · exact outRefInv_tick href0 0 d rd
    · exact outRefInv_tick href0 0 d rd
  · have hemit : CEv.emit (some (.act 0 (some (.alloc 0 b hw.pageWords 0 .data 0 d
        (rawLayout hw.pageWords) false 0)) vv d cell w rd)) =
        [.alloc 0 b hw.pageWords 0 .data 0 d (rawLayout hw.pageWords) false 0,
          .tick 0 d rd, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 3 := hn
    have halloc : OutRefInv hw (Step.apply u.ref (.alloc 0 b hw.pageWords 0 .data 0 d
        (rawLayout hw.pageWords) false 0)) :=
      outRefInv_allocCell href0 (Nat.pos_of_ne_zero hpw) (Nat.mod_self _) halign hover
        hfreed hbound
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · exact href0
    · exact halloc
    · exact outRefInv_tick halloc 0 d rd
    · exact outRefInv_tick halloc 0 d rd
  · have hemit : CEv.emit (some (.act 0 (some (.allocFail 0 hw.pageWords 0 .data 0 d
        (rawLayout hw.pageWords) false)) vv d cell w rd)) =
        [.allocFail 0 hw.pageWords 0 .data 0 d (rawLayout hw.pageWords) false,
          .tick 0 d rd, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 3 := hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · exact href0
    · exact href0
    · exact outRefInv_tick href0 0 d rd
    · exact outRefInv_tick href0 0 d rd
  · have hemit : CEv.emit (some (.act 0 (some (.access 0 ⟨b, g, true⟩
        ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d)) vv d cell w rd)) =
        [.access 0 ⟨b, g, true⟩ ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d,
          .tick 0 d rd, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 3 := hn
    have hacc : OutRefInv hw (Step.apply u.ref (.access 0 ⟨b, g, true⟩
        ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d)) :=
      outRefInv_access_label0 href0 rfl
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · exact href0
    · exact hacc
    · exact outRefInv_tick hacc 0 d rd
    · exact outRefInv_tick hacc 0 d rd
  · subst hshp
    have hemit : CEv.emit (some (.act 0 (some (.grant 0 1 ⟨b, g, true⟩ none 0))
        vv d cell w rd)) =
        [.grant 0 1 ⟨b, g, true⟩ none 0, .tick 0 d rd, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 3 := hn
    obtain ⟨cell2, hcells2, hgen2, hstate2⟩ := hlive
    have hgrant : OutRefInv hw (Step.apply u.ref (.grant 0 1 ⟨b, g, true⟩ none 0)) :=
      outRefInv_grant href0 rfl ⟨cell2, hcells2, hgen2.symm, hstate2⟩
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · exact href0
    · exact hgrant
    · exact outRefInv_tick hgrant 0 d rd
    · exact outRefInv_tick hgrant 0 d rd
  · subst hshp
    have hemit : CEv.emit (some (.act 0 (some (.share 0 1 ⟨b, g, true⟩ 0))
        vv d cell w rd)) =
        [.share 0 1 ⟨b, g, true⟩ 0, .tick 0 d rd, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 3 := hn
    obtain ⟨cell2, hcells2, hgen2, hstate2⟩ := hlive
    have hshare : OutRefInv hw (Step.apply u.ref (.share 0 1 ⟨b, g, true⟩ 0)) :=
      outRefInv_share href0 rfl ⟨cell2, hcells2, hgen2.symm, hstate2⟩
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · exact href0
    · exact hshare
    · exact outRefInv_tick hshare 0 d rd
    · exact outRefInv_tick hshare 0 d rd
  · have hemit : CEv.emit (some (.act 0 (some (.revoke 0 ⟨b, g, true⟩ shp)) vv d cell w rd)) =
        [.revoke 0 ⟨b, g, true⟩ shp, .tick 0 d rd, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 3 := hn
    obtain ⟨cell2, hcells2, hgen2, hstate2⟩ := hlive
    have hshp0 : shp = 0 := by
      obtain ⟨cell2', hcells2', hgen2', hstate2'⟩ := hlive
      have hlab0 : cell2'.label = 0 :=
        (href0.2.2.2.2.2.2.2.2.1 b cell2' hcells2').2.2.2.2.2.2.1
      have hcl : cellLabel u.ref ⟨b, g, true⟩ = 0 := by
        unfold cellLabel
        rw [hcells2', if_pos ⟨hgen2'.symm, by rw [hstate2']; intro hh; cases hh⟩]
        exact hlab0
      subst hshp
      simp [hcl, (hu.2.2.2.1).2.1 1, ctlLab_atJoin_zero hu.2.2.2.1]
    have hrevoke : OutRefInv hw (Step.apply u.ref (.revoke 0 ⟨b, g, true⟩ shp)) :=
      outRefInv_revoke href0 shp hshp0 ⟨cell2, hcells2, hgen2.symm, hstate2⟩
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · exact href0
    · exact hrevoke
    · exact outRefInv_tick hrevoke 0 d rd
    · exact outRefInv_tick hrevoke 0 d rd
  · have hemit : CEv.emit (some (.act 0 (some (.send 0 ⟨q, 0, q⟩ 0 false none))
        vv d cell w rd)) =
        [.send 0 ⟨q, 0, q⟩ 0 false none, .tick 0 d rd, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 3 := hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · exact href0
    · exact outRefInv_send href0 0 ⟨q, 0, q⟩ 0 false none
    · exact outRefInv_tick (outRefInv_send href0 0 ⟨q, 0, q⟩ 0 false none) 0 d rd
    · exact outRefInv_tick (outRefInv_send href0 0 ⟨q, 0, q⟩ 0 false none) 0 d rd
  · have hemit : CEv.emit (some (.env (.access 1 cap ev none 0))) =
        [.access 1 cap ev none 0] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 1 := hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact href0
    · have hacc : OutRefInv hw (Step.apply u.ref (.access 1 cap ev none 0)) :=
        outRefInv_access_label0 href0 hlab
      exact hacc
  · have hemit : CEv.emit (some (.env (.recv 0 m))) = [.recv 0 m] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 1 := hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact href0
    · exact outRefInv_recv href0 hl hp
  · have hemit : CEv.emit (some (.env (.flushDev 1 loc gen))) =
        [.flushDev 1 loc gen] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 1 := hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact href0
    · exact href0
  · have hemit : CEv.emit (some (.env (.preempt 1 0 shp))) = [.preempt 1 0 shp] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 1 := hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact href0
    · exact outRefInv_preempt href0 hshp0
  · have hemit : CEv.emit (some (.env (.alloc 1 base size 0 .data pup 0
        (rawLayout size) false 0))) =
        [.alloc 1 base size 0 .data pup 0 (rawLayout size) false 0] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 1 := hn
    have halloc : OutRefInv hw (Step.apply u.ref (.alloc 1 base size 0 .data pup 0
        (rawLayout size) false 0)) :=
      outRefInv_allocCell href0 hsizepos hsizealign hbasealign hover hfreed hbound
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact href0
    · exact halloc
  · have hemit : CEv.emit (some (.env (.grant 1 dd cap none 0))) =
        [.grant 1 dd cap none 0] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 1 := hn
    obtain ⟨cell, hcells, hstate, hgen⟩ := husable.2
    have hgrant : OutRefInv hw (Step.apply u.ref (.grant 1 dd cap none 0)) :=
      outRefInv_grant href0 hwr ⟨cell, hcells, hgen, hstate⟩
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact href0
    · exact hgrant
  · have hemit : CEv.emit (some (.env (.share 1 dd cap 0))) =
        [.share 1 dd cap 0] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 1 := hn
    obtain ⟨cell, hcells, hstate, hgen⟩ := husable.2
    have hshare : OutRefInv hw (Step.apply u.ref (.share 1 dd cap 0)) :=
      outRefInv_share href0 hwr ⟨cell, hcells, hgen, hstate⟩
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact href0
    · exact hshare
  · have hemit : CEv.emit (some (.env .crash)) = [.crash] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 1 := hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact href0
    · exact outRefInv_crash href0
  · have hemit : CEv.emit (some (.env (.writeBack l))) = [.writeBack l] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 1 := hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact href0
    · exact href0
  · have hemit : CEv.emit (some (.spec 0 pc nn cell w sc ds)) =
        [.spec 0 pc nn cell w sc ds] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 1 := hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact href0
    · exact href0
  · have hemit : CEv.emit (some (.noise cell w)) = [.noise cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 1 := hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact href0
    · exact href0

/-- The reference invariant after any prefix of the emitted run of a free-start
    `p_out` run. -/
theorem outRefInv_after_take_emitted {hw : Hw} (hpw : hw.pageWords ≠ 0)
    (hconf1 : hw.confined 1 = true) (hdma : hw.dmaCoherent = true)
    (hflush : hw.iommuFlushOnRevoke = true) (hf : hw.faults = false)
    (hc : hw.cpuFaults = false) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, InvOutFree hw s →
    ReachesBy (CStep (elaborateText p_out) (Decl.ofText p_out) hw) s es u →
    ∀ {n : Nat}, n ≤ (emitted CEv.emit es).length →
    OutRefInv hw (s.ref.after ((emitted CEv.emit es).take n)) := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    intro n hn
    simp only [emitted, List.flatMap_nil, List.length_nil] at hn
    have hn0 : n = 0 := by omega
    subst hn0
    exact hs.1
  | cons e hstep _ ih =>
    intro n hn
    obtain ⟨hinv, hev, -⟩ := out_class_free hpw hconf1 hdma hflush hf hc hs hstep
    simp only [emitted, List.flatMap_cons, List.length_append] at hn
    simp only [emitted, List.flatMap_cons] at ⊢
    by_cases hn1 : n ≤ (CEv.emit e).length
    · rw [Gabbro.Core.Goal.M1.Inout.mem_take_append_of_le hn1]
      exact outRefInv_after_emit_take hpw hs hev hn1
    · have hn_eq : n = (CEv.emit e).length + (n - (CEv.emit e).length) := by omega
      rw [hn_eq]
      rw [Gabbro.Core.Goal.M1.Inout.mem_take_append_length_add,
        Gabbro.Core.Goal.M1.Inout.mem_after_append,
        ← Gabbro.Core.Goal.M1.Inout.ref_after_emit hstep]
      exact ih hinv (by simp only [emitted]; omega)

end Gabbro.Core.Goal.M1.Ac
