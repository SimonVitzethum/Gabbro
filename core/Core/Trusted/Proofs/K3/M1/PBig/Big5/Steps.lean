module
public import Core.Trusted.Proofs.K3.M1.PBig.Big5.Transfer
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Per-step guarantee facts at `p_big` (assignment K3-BA2): for every leg of
  `AGuarantees` that is an `AllSteps` predicate, the predicate holds at every step in
  extended classified form `PBigFormX` and at every harmless outside step `PBigEnvOk`,
  read off the step form and the extra premises `PBigExtra`. The bundle lemmas below
  name, for each step constructor, exactly the components of `PBigForm`/`PBigExtra`
  that the legs read.
-/

/-- The components of an access step in classified form at `p_big`. -/
theorem pBig_access_formX {h : Hw} {s : State} {c : Ctx} {via : Cap} {ev : Event}
    {a : Option Msg} {d : Nat} (hf : PBigFormX h s (.access c via ev a d)) :
    c = 0 ∧ a = none ∧ Usable s 0 via ∧
      (∃ cell, s.cells via.loc = some cell ∧ cell.kind = .data ∧
        (0 < cell.size ∧ cell.size ≤ 512) ∧ cell.label = 0 ∧ cell.exec = false ∧
        cell.layout (ev.loc - via.loc) = some (0, 1) ∧ ev.loc = via.loc ∧ ev.ty = 0 ∧
        ev.width = 1 ∧ ev.order = .sc ∧ (ev.label = 0 ∨ ev.label = 1 <<< 64) ∧
        (ev.kind = .write → ev.value = 7) ∧ s.durRegion = none) ∧
      (ev.kind.writes = true → via.write = true) ∧
      (∀ cell, s.cells via.loc = some cell → via.loc + cell.size ≤ 2 ^ 64) := by
  rcases hf.1 with ⟨c', d', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ | ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ |
      ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq | ⟨l, heq⟩ |
      ⟨cap, ev', a', d', cell, heq, ha, hUs, hcell, hkind, hsize, hlabel, hexec, hlayout,
        hloc, hty, hwidth, horder, hevlab, hval, hdur⟩ |
      ⟨base, size, label, kind, purpose, dd', layout, exec, shp, heq, -⟩ |
<<<<<<< HEAD
      ⟨size, label, kind, purpose, dd', layout, exec, heq, -⟩ | ⟨cap, dd', shp, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ |
=======
      ⟨size, label, kind, purpose, dd', layout, exec, heq, -⟩ | ⟨cap, dd', shp, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap,
      heq, -⟩ |
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
      ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ |
      ⟨key, nloc, purpose, alg, dd', cell', ncell, ncap, heq, -⟩ | ⟨key, purpose, dd', cell', heq, -⟩ |
      ⟨key, dest', dcell, dcap, heq, -⟩ | ⟨aa, bb, dd', heq, -⟩ | ⟨o, heq, -⟩ | heq | heq | heq | heq | heq |
      heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | ⟨m, heq, -⟩ | heq <;>
    cases heq
  exact ⟨rfl, ha, hUs, ⟨cell, hcell, hkind, hsize, hlabel, hexec, hlayout, hloc, hty, hwidth,
    horder, hevlab, hval, hdur⟩, hf.2.1.1, hf.2.1.2.1⟩

/-- The components of an allocation step in classified form at `p_big`. -/
theorem pBig_alloc_formX {h : Hw} {s : State} {c : Ctx} {base size label : Nat} {kind : Kind}
<<<<<<< HEAD
    {purpose dur shp : Nat} {layout : Nat → Option (Nat × Nat)} {exec : Bool}
    (hf : PBigFormX h s (.alloc c base size label kind purpose dur layout exec shp)) :
=======
    {purpose dur : Nat} {layout : Nat → Option (Nat × Nat)} {exec : Bool} {shape : Nat}
    (hf : PBigFormX h s (.alloc c base size label kind purpose dur layout exec shape)) :
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
    c = 0 ∧ label = 0 ∧ exec = false ∧ (0 < size ∧ size ≤ 512) ∧
      (∀ off, off < size → layout off = some (0, 1)) ∧ base + size ≤ 2 ^ 64 ∧
      ((kind = .data ∧ purpose = 0) ∨ (kind = .key ∧ purpose = 3) ∨
        (kind = .nonce ∧ purpose = 0)) ∧
      (∀ b cell, s.cells b = some cell → cell.state ≠ .freed →
        b + cell.size ≤ base ∨ base + size ≤ b) ∧
      (∀ cell, s.cells base = some cell → cell.state = .freed) ∧ s.durRegion = none ∧
      (∀ off ty w, layout off = some (ty, w) → 0 < w) := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ | ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ |
      ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq | ⟨l, heq⟩ | ⟨cap, ev, aa, dd', cell', heq, -⟩ |
<<<<<<< HEAD
      ⟨base', size', label', kind', purpose', dd', layout', exec', shp', heq, hsize, hlabel, hexec, hlayout, hfit, hkindord,
        hdisj, hfree, hdur⟩ |
      ⟨size', label', kind', purpose', dd', layout', exec', heq, -⟩ | ⟨cap, dd', shp, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ |
=======
      ⟨base', size', label', kind', purpose', dd', layout', exec', shp', heq, hsize, hlabel, hexec, hlayout,
      hfit, hkindord,
        hdisj, hfree, hdur⟩ |
      ⟨size', label', kind', purpose', dd', layout', exec', heq, -⟩ | ⟨cap, dd', shp, heq, -⟩ | ⟨cap, heq, -⟩ |
      ⟨cap, heq, -⟩ |
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
      ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ |
      ⟨key, nloc, purpose', alg, dd', cell', ncell, ncap, heq, -⟩ | ⟨key, purpose', dd', cell', heq, -⟩ |
      ⟨key, dest', dcell, dcap, heq, -⟩ | ⟨aa, bb, dd', heq, -⟩ | ⟨o, heq, -⟩ | heq | heq | heq | heq | heq |
      heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | ⟨m, heq, -⟩ | heq <;>
    cases heq
  exact ⟨rfl, hlabel, hexec, hsize, hlayout, hfit, hkindord, hdisj, hfree, hdur, hf.2.1⟩

/-- The components of a cryptographic step in classified form at `p_big`. -/
theorem pBig_crypto_formX {h : Hw} {s : State} {c : Ctx} {key : Cap} {nonce : Option Loc}
    {purpose : Nat} {alg : Option Msg} {d : Nat}
    (hf : PBigFormX h s (.crypto c key nonce purpose alg d)) :
    c = 0 ∧ purpose = 3 ∧ alg = none ∧ Usable s 0 key ∧
      (∀ n, nonce = some n →
        (∃ cell, s.cells n = some cell ∧ cell.kind = .nonce ∧ 0 < cell.size) ∧
        (∃ ncap, Usable s 0 ncap ∧ ncap.loc = n) ∧
        ((key.loc, key.gen), s.word n) ∉ s.noncesSeen) ∧
      (key.loc, key.gen) ∉ s.keysOnce ∧ (nonce = none → (key.loc, key.gen) ∉ s.keysUsed) ∧
      (∃ cell, s.cells key.loc = some cell ∧ cell.kind = .key ∧ cell.purpose = purpose ∧
        0 < cell.size) := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ | ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ |
      ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq | ⟨l, heq⟩ | ⟨cap, ev, aa, dd', cell', heq, -⟩ |
      ⟨base, size, label, kind, purpose', dd', layout, exec, shp, heq, -⟩ |
<<<<<<< HEAD
      ⟨size', label', kind', purpose', dd', layout', exec', heq, -⟩ | ⟨cap, dd', shp, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ |
=======
      ⟨size, label, kind, purpose', dd', layout, exec, heq, -⟩ | ⟨cap, dd', shp, heq, -⟩ | ⟨cap, heq, -⟩ |
      ⟨cap, heq, -⟩ |
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
      ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ |
      ⟨key', nloc, purpose', alg', dd', cell, ncell, ncap, heq, halg, hpurp, hUsK, hcellK, hkindK, hpurpK, hsizeK,
        hcellN, hkindN, hsizeN, hUsN, hlocN, hnonce, hkeysOnce⟩ |
      ⟨key', purpose', dd', cell, heq, hpurp, hcellK, hkindK, hpurpK, hsizeK, hkeysOnce, hkeysUsed⟩ |
      ⟨key', dest', dcell, dcap, heq, -⟩ | ⟨aa, bb, dd', heq, -⟩ | ⟨o, heq, -⟩ | heq | heq | heq | heq | heq |
      heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | ⟨m, heq, -⟩ | heq <;>
    cases heq
  · refine ⟨rfl, hpurp, halg, hUsK, ?_, hkeysOnce, ?_,
      ⟨cell, hcellK, hkindK, hpurpK.trans hpurp.symm, hsizeK.1⟩⟩
    · intro n hn
      cases hn
      exact ⟨⟨ncell, hcellN, hkindN, hsizeN.1⟩, ⟨ncap, hUsN, hlocN⟩, hnonce⟩
    · intro hn
      cases hn
  · refine ⟨rfl, hpurp, rfl, hf.2.1, ?_, hkeysOnce, fun _ => hkeysUsed,
      ⟨cell, hcellK, hkindK, hpurpK.trans hpurp.symm, hsizeK.1⟩⟩
    intro n hn
    cases hn

/-- The components of a wrap step in classified form at `p_big`. -/
theorem pBig_wrap_formX {h : Hw} {s : State} {c : Ctx} {key : Cap} {dest : Loc}
    (hf : PBigFormX h s (.wrap c key dest)) :
    c = 0 ∧ Usable s 0 key ∧
      (∃ cell, s.cells key.loc = some cell ∧ cell.kind = .key ∧
        (0 < cell.size ∧ cell.size ≤ 512)) ∧
      (∃ cell, s.cells dest = some cell ∧ cell.kind = .data ∧
        (0 < cell.size ∧ cell.size ≤ 512) ∧ cell.state = .live ∧ cell.exec = false) ∧
      s.inDurable dest = false ∧
      (∃ dcap, Usable s 0 dcap ∧ dcap.loc = dest ∧ dcap.write = true) := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ | ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ |
      ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq | ⟨l, heq⟩ | ⟨cap, ev, aa, dd', cell', heq, -⟩ |
      ⟨base, size, label, kind, purpose, dd', layout, exec, shp, heq, -⟩ |
<<<<<<< HEAD
      ⟨size, label, kind, purpose, dd', layout, exec, heq, -⟩ | ⟨cap, dd', shp, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ |
=======
      ⟨size, label, kind, purpose, dd', layout, exec, heq, -⟩ | ⟨cap, dd', shp, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap,
      heq, -⟩ |
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
      ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ |
      ⟨key', nloc, purpose, alg, dd', cell', ncell, ncap, heq, -⟩ | ⟨key', purpose, dd', cell', heq, -⟩ |
      ⟨key', dest', dcell, dcap, heq, hkeyex, hcellD, hkindD, hsizeD, hdurD, hUsD, hlocD, hwriteD⟩ |
      ⟨aa, bb, dd', heq, -⟩ | ⟨o, heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
      ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | ⟨m, heq, -⟩ | heq <;>
    cases heq
  obtain ⟨cell2, hcell2, hlive, hexec⟩ := hf.2.1.2
  have hcd : cell2 = dcell := Option.some.inj (hcell2.symm.trans hcellD)
  rw [hcd] at hlive hexec
  exact ⟨rfl, hf.2.1.1, hkeyex, ⟨dcell, hcellD, hkindD, hsizeD, hlive, hexec⟩, hdurD,
    ⟨dcap, hUsD, hlocD, hwriteD⟩⟩

/-- The components of a comparison step in classified form at `p_big`. -/
theorem pBig_ctEq_formX {h : Hw} {s : State} {c : Ctx} {a b : Cap} {d : Nat}
    (hf : PBigFormX h s (.ctEq c a b d)) :
    c = 0 ∧ Usable s 0 a ∧ Usable s 0 b ∧
      (∃ cell, s.cells a.loc = some cell ∧ cell.kind = .data ∧
        (0 < cell.size ∧ cell.size ≤ 512)) ∧
      (∃ cell, s.cells b.loc = some cell ∧ cell.kind = .data ∧
        (0 < cell.size ∧ cell.size ≤ 512)) ∧
      s.word a.loc = 7 ∧ s.word b.loc = 7 := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ | ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ |
      ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq | ⟨l, heq⟩ | ⟨cap, ev, aa, dd', cell', heq, -⟩ |
      ⟨base, size, label, kind, purpose, dd', layout, exec, shp, heq, -⟩ |
<<<<<<< HEAD
      ⟨size, label, kind, purpose, dd', layout, exec, heq, -⟩ | ⟨cap, dd', shp, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ |
=======
      ⟨size, label, kind, purpose, dd', layout, exec, heq, -⟩ | ⟨cap, dd', shp, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap,
      heq, -⟩ |
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
      ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ |
      ⟨key, nloc, purpose, alg, dd', cell', ncell, ncap, heq, -⟩ | ⟨key, purpose, dd', cell', heq, -⟩ |
      ⟨key, dest', dcell, dcap, heq, -⟩ | ⟨aa, bb, dd', heq, hA, hB, hwa, hwb⟩ | ⟨o, heq, -⟩ | heq | heq | heq |
      heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | ⟨m, heq, -⟩ | heq <;>
    cases heq
  exact ⟨rfl, hf.2.1.1, hf.2.1.2, hA, hB, hwa, hwb⟩

/-- The components of a freeing step in classified form at `p_big`. -/
<<<<<<< HEAD
theorem pBig_free_formX {h : Hw} {s : State} {c : Ctx} {cap : Cap} {d shp : Nat}
    (hf : PBigFormX h s (.free c cap d shp)) : c = 0 ∧ Usable s 0 cap ∧ cap.write = true := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ | ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ |
      ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq | ⟨l, heq⟩ | ⟨cap', ev, aa, dd', cell', heq, -⟩ |
      ⟨base, size, label, kind, purpose, dd', layout, exec, shp, heq, -⟩ |
      ⟨size, label, kind, purpose, dd', layout, exec, heq, -⟩ | ⟨cap', dd', shp', heq, hUs, hwrite⟩ | ⟨cap', heq, -⟩ |
=======
theorem pBig_free_formX {h : Hw} {s : State} {c : Ctx} {cap : Cap} {d shape : Nat}
    (hf : PBigFormX h s (.free c cap d shape)) : c = 0 ∧ Usable s 0 cap ∧ cap.write = true := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ | ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ |
      ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq | ⟨l, heq⟩ | ⟨cap', ev, aa, dd', cell', heq, -⟩ |
      ⟨base, size, label, kind, purpose, dd', layout, exec, shp, heq, -⟩ |
      ⟨size, label, kind, purpose, dd', layout, exec, heq, -⟩ | ⟨cap', dd', shp, heq, hUs, hwrite⟩ | ⟨cap', heq, -⟩ |
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
      ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨key, nloc, purpose, alg, dd', cell', ncell, ncap, heq, -⟩ | ⟨key, purpose, dd', cell', heq, -⟩ |
      ⟨key, dest', dcell, dcap, heq, -⟩ | ⟨aa, bb, dd', heq, -⟩ | ⟨o, heq, -⟩ | heq | heq | heq | heq | heq |
      heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | ⟨m, heq, -⟩ | heq <;>
    cases heq
  exact ⟨rfl, hUs, hwrite⟩

/-- The components of an erasure step in classified form at `p_big`. -/
theorem pBig_erase_formX {h : Hw} {s : State} {c : Ctx} {via : Cap}
    (hf : PBigFormX h s (.erase c via)) : c = 0 ∧ Usable s 0 via ∧ via.write = true := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ | ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ |
      ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq | ⟨l, heq⟩ | ⟨cap, ev, aa, dd', cell', heq, -⟩ |
      ⟨base, size, label, kind, purpose, dd', layout, exec, shp, heq, -⟩ |
      ⟨size, label, kind, purpose, dd', layout, exec, heq, -⟩ | ⟨cap, dd', shp, heq, -⟩ | ⟨cap', heq, hUs, hwrite⟩ |
      ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨key, nloc, purpose, alg, dd', cell', ncell, ncap, heq, -⟩ | ⟨key, purpose, dd', cell', heq, -⟩ |
      ⟨key, dest', dcell, dcap, heq, -⟩ | ⟨aa, bb, dd', heq, -⟩ | ⟨o, heq, -⟩ | heq | heq | heq | heq | heq |
      heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | ⟨m, heq, -⟩ | heq <;>
    cases heq
  exact ⟨rfl, hUs, hwrite⟩

/-- The components of a usable-handle step in classified form at `p_big`. -/
theorem pBig_usable_formX {h : Hw} {s : State} {c : Ctx} {cap : Cap}
    (hf : PBigFormX h s (.quarantine c cap)) : c = 0 ∧ Usable s 0 cap := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ | ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ |
      ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq | ⟨l, heq⟩ | ⟨cap', ev, aa, dd', cell', heq, -⟩ |
      ⟨base, size, label, kind, purpose, dd', layout, exec, shp, heq, -⟩ |
<<<<<<< HEAD
      ⟨size, label, kind, purpose, dd', layout, exec, heq, -⟩ | ⟨cap', dd', shp', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, hUs⟩ |
=======
      ⟨size, label, kind, purpose, dd', layout, exec, heq, -⟩ | ⟨cap', dd', shp, heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨cap', heq, hUs⟩ |
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
      ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨key, nloc, purpose, alg, dd', cell', ncell, ncap, heq, -⟩ | ⟨key, purpose, dd', cell', heq, -⟩ |
      ⟨key, dest', dcell, dcap, heq, -⟩ | ⟨aa, bb, dd', heq, -⟩ | ⟨o, heq, -⟩ | heq | heq | heq | heq | heq |
      heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | ⟨m, heq, -⟩ | heq <;>
    cases heq
  exact ⟨rfl, hUs⟩

/-- The components of a persist step in classified form at `p_big`. -/
theorem pBig_persist_formX {h : Hw} {s : State} {c : Ctx} {via : Cap}
    (hf : PBigFormX h s (.persist c via)) : c = 0 ∧ Usable s 0 via := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ | ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ |
      ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq | ⟨l, heq⟩ | ⟨cap', ev, aa, dd', cell', heq, -⟩ |
      ⟨base', size', label', kind', purpose', dd', layout', exec', shp', heq, -⟩ |
<<<<<<< HEAD
      ⟨size', label', kind', purpose', dd', layout', exec', heq, -⟩ | ⟨cap', dd', shp', heq, -⟩ | ⟨cap', heq, -⟩ |
=======
      ⟨size', label', kind', purpose', dd', layout', exec', heq, -⟩ | ⟨cap', dd', shp, heq, -⟩ | ⟨cap', heq, -⟩ |
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
      ⟨cap', heq, -⟩ | ⟨cap', heq, hUs⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨key', nloc', purpose', alg', dd', cell', ncell', ncap', heq, -⟩ | ⟨key', purpose', dd', cell', heq, -⟩ |
      ⟨key', dest', dcell', dcap', heq, -⟩ | ⟨aa', bb', dd', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq |
      heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ | ⟨m', heq, -⟩ | heq <;>
    cases heq
  exact ⟨rfl, hUs⟩

/-- The components of a revoke step in classified form at `p_big`. -/
theorem pBig_revoke_formX {h : Hw} {s : State} {c : Ctx} {via : Cap}
    (hf : PBigFormX h s (.revoke c via)) : c = 0 ∧ Usable s 0 via := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ | ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ |
      ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq | ⟨l, heq⟩ | ⟨cap', ev, aa, dd', cell', heq, -⟩ |
      ⟨base', size', label', kind', purpose', dd', layout', exec', shp', heq, -⟩ |
<<<<<<< HEAD
      ⟨size', label', kind', purpose', dd', layout', exec', heq, -⟩ | ⟨cap', dd', shp', heq, -⟩ | ⟨cap', heq, -⟩ |
=======
      ⟨size', label', kind', purpose', dd', layout', exec', heq, -⟩ | ⟨cap', dd', shp, heq, -⟩ | ⟨cap', heq, -⟩ |
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
      ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, hUs⟩ | ⟨cap', heq, -⟩ |
      ⟨key', nloc', purpose', alg', dd', cell', ncell', ncap', heq, -⟩ | ⟨key', purpose', dd', cell', heq, -⟩ |
      ⟨key', dest', dcell', dcap', heq, -⟩ | ⟨aa', bb', dd', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq |
      heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ | ⟨m', heq, -⟩ | heq <;>
    cases heq
  exact ⟨rfl, hUs⟩

/-- The components of a protect step in classified form at `p_big`. -/
theorem pBig_protect_formX {h : Hw} {s : State} {c : Ctx} {via : Cap}
    (hf : PBigFormX h s (.protect c via)) :
    c = 0 ∧ Usable s 0 via ∧ via.write = true := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ | ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ |
      ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq | ⟨l, heq⟩ | ⟨cap', ev, aa, dd', cell', heq, -⟩ |
      ⟨base', size', label', kind', purpose', dd', layout', exec', shp', heq, -⟩ |
<<<<<<< HEAD
      ⟨size', label', kind', purpose', dd', layout', exec', heq, -⟩ | ⟨cap', dd', shp', heq, -⟩ | ⟨cap', heq, -⟩ |
=======
      ⟨size', label', kind', purpose', dd', layout', exec', heq, -⟩ | ⟨cap', dd', shp, heq, -⟩ | ⟨cap', heq, -⟩ |
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
      ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, hUs, hwrite⟩ |
      ⟨key', nloc', purpose', alg', dd', cell', ncell', ncap', heq, -⟩ | ⟨key', purpose', dd', cell', heq, -⟩ |
      ⟨key', dest', dcell', dcap', heq, -⟩ | ⟨aa', bb', dd', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq |
      heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ | ⟨m', heq, -⟩ | heq <;>
    cases heq
  exact ⟨rfl, hUs, hwrite⟩

/-- The components of a grant step in classified form at `p_big`. -/
theorem pBig_grant_formX {h : Hw} {s : State} {c dst : Ctx} {cap : Cap} {a : Option Msg}
    (hf : PBigFormX h s (.grant c dst cap a)) :
    (c = 0 ∧ dst = 1 ∧ a = none ∧ Usable s 0 cap) ∨
      (c = 1 ∧ dst ≠ 1 ∧ a = none ∧ Usable s 1 cap) := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ | ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ |
      ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq | ⟨l, heq⟩ | ⟨cap', ev, aa, dd', cell', heq, -⟩ |
      ⟨base, size, label, kind, purpose, dd', layout, exec, shp, heq, -⟩ |
<<<<<<< HEAD
      ⟨size, label, kind, purpose, dd', layout, exec, heq, -⟩ | ⟨cap', dd', shp', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
=======
      ⟨size, label, kind, purpose, dd', layout, exec, heq, -⟩ | ⟨cap', dd', shp, heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨cap', heq, -⟩ |
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
      ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨key, nloc, purpose, alg, dd', cell', ncell, ncap, heq, -⟩ | ⟨key, purpose, dd', cell', heq, -⟩ |
      ⟨key, dest', dcell, dcap, heq, -⟩ | ⟨aa, bb, dd', heq, -⟩ | ⟨o, heq, -⟩ | heq | heq | heq | heq | heq |
      heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | ⟨m, heq, -⟩ | heq <;>
    cases heq

/-- The components of a share step in classified form at `p_big`. -/
theorem pBig_share_formX {h : Hw} {s : State} {c dst : Ctx} {cap : Cap}
    (hf : PBigFormX h s (.share c dst cap)) :
    (c = 0 ∧ dst = 1 ∧ Usable s 0 cap) ∨ (c = 1 ∧ dst ≠ 1 ∧ Usable s 1 cap) := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ | ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ |
      ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq | ⟨l, heq⟩ | ⟨cap', ev, aa, dd', cell', heq, -⟩ |
      ⟨base, size, label, kind, purpose, dd', layout, exec, shp, heq, -⟩ |
<<<<<<< HEAD
      ⟨size, label, kind, purpose, dd', layout, exec, heq, -⟩ | ⟨cap', dd', shp', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
=======
      ⟨size, label, kind, purpose, dd', layout, exec, heq, -⟩ | ⟨cap', dd', shp, heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨cap', heq, -⟩ |
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
      ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨key, nloc, purpose, alg, dd', cell', ncell, ncap, heq, -⟩ | ⟨key, purpose, dd', cell', heq, -⟩ |
      ⟨key, dest', dcell, dcap, heq, -⟩ | ⟨aa, bb, dd', heq, -⟩ | ⟨o, heq, -⟩ | heq | heq | heq | heq | heq |
      heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | ⟨m, heq, -⟩ | heq <;>
    cases heq

/-- The components of a send step in classified form at `p_big` -/
theorem pBig_send_formX {h : Hw} {s : State} {c : Ctx} {m : Msg} {ch : Nat} {rl : Bool}
    {a : Option Msg} (hf : PBigFormX h s (.send c m ch rl a)) :
<<<<<<< HEAD
    (c = 0 ∧ ch = 0 ∧ rl = false ∧ a = none ∧ m.qid = 0 ∧ (m.label = 0 ∨ m.label = 1 <<< 64)) ∨
      (c = 0 ∧ ch = 0 ∧ rl = true ∧ a = none ∧ m.qid = 512 ∧ (m.label = 0 ∨ m.label = 1 <<< 64)) ∨
      (c = 0 ∧ ch = 0 ∧ rl = false ∧ a = none ∧ m.qid = 512 ∧ (m.label = 0 ∨ m.label = 1 <<< 64)) := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ | ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ |
      ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq | ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
      ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
      ⟨size', label', kind', purpose', dd'', layout', exec', heq, -⟩ | ⟨cap', dd'', shp', heq, -⟩ | ⟨cap', heq, -⟩ |
=======
    (c = 0 ∧ ch = 0 ∧ rl = false ∧ a = none ∧ m.qid = 0 ∧ m.label = 0) ∨
      (c = 0 ∧ ch = 0 ∧ rl = true ∧ a = none ∧ m.qid = 512 ∧ m.label = 0) ∨
      (c = 0 ∧ ch = 0 ∧ rl = false ∧ a = none ∧ m.qid = 512 ∧ m.label = 0) := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ | ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ |
      ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq | ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
      ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
      ⟨size', label', kind', purpose', dd'', layout', exec', heq, -⟩ | ⟨cap', dd'', shp, heq, -⟩ | ⟨cap', heq, -⟩ |
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
      ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ |
      ⟨key', purpose', dd'', cell'', heq, -⟩ | ⟨key', dest'', dcell', dcap', heq, -⟩ |
      ⟨aa'', bb', dd'', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
      ⟨m', ch', heq, hch, hqid, hlab⟩ | ⟨m', heq, hqid, hlab⟩ | ⟨m', heq, hqid, hlab⟩ | heq <;>
<<<<<<< HEAD
    cases heq
  · exact Or.inl ⟨rfl, hch, rfl, rfl, hqid, hlab⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, hqid, hlab⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, hqid, hlab⟩)
=======
    cases heq <;>
    first
      | exact Or.inl ⟨rfl, hch, rfl, rfl, hqid, hlab⟩
      | exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, hqid, hlab⟩)
      | exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, hqid, hlab⟩)
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19

/-- The components of a domain-switch step in classified form at `p_big` -/
theorem pBig_switch_formX {h : Hw} {s : State} {c : Ctx} {d : Domain}
    (hf : PBigFormX h s (.switchDomain c d)) :
    (c = 0 ∧ d = 1 ∧ s.dom 0 = 0) ∨ (c = 0 ∧ d = 0 ∧ s.dom 0 = 1) := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ | ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ |
      ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq | ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
      ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
<<<<<<< HEAD
      ⟨size', label', kind', purpose', dd'', layout', exec', heq, -⟩ | ⟨cap', dd'', shp', heq, -⟩ | ⟨cap', heq, -⟩ |
=======
      ⟨size', label', kind', purpose', dd'', layout', exec', heq, -⟩ | ⟨cap', dd'', shp, heq, -⟩ | ⟨cap', heq, -⟩ |
>>>>>>> 7652d8afcebd15fee2d0ccdcf17b86f27928eb19
      ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ |
      ⟨key', purpose', dd'', cell'', heq, -⟩ | ⟨key', dest'', dcell', dcap', heq, -⟩ |
      ⟨aa'', bb', dd'', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, hdom⟩ | ⟨heq, hdom⟩ |
      heq | ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ | ⟨m', heq, -⟩ | heq <;>
    cases heq <;>
    first
      | exact Or.inl ⟨rfl, rfl, hdom⟩
      | exact Or.inr ⟨rfl, rfl, hdom⟩

end Gabbro.Core.Goal.M1
