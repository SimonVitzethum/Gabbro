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
        ev.width = 1 ∧ ev.order = .sc ∧ ev.label = 0 ∧
        (ev.kind = .write → ev.value = 7) ∧ s.durRegion = none) ∧
      (ev.kind.writes = true → via.write = true) ∧
      (∀ cell, s.cells via.loc = some cell → via.loc + cell.size ≤ 2 ^ 64) := by
  rcases hf.1 with ⟨c', d', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq |
    ⟨l, heq⟩ | ⟨cap, ev', a', d', cell, heq, ha, hUs, hcell, hkind, hsize, hlabel, hexec,
      hlayout, hloc, hty, hwidth, horder, hevlab, hval, hdur⟩ |
    ⟨base, size, label, kind, purpose, dd', layout, exec, heq, -⟩ |
    ⟨label, kind, purpose, dd', layout, exec, heq⟩ | ⟨cap, dd', heq, -⟩ | ⟨cap, heq, -⟩ |
    ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨dst, cap, aa, heq, -⟩ |
    ⟨dst, cap, heq, -⟩ |
    ⟨key, nloc, purpose, alg, dd', cell', ncell, ncap, heq, -⟩ |
    ⟨key, purpose, dd', cell', heq, -⟩ | ⟨key, dest', dcell, dcap, heq, -⟩ |
    ⟨aa, bb, dd', heq, -⟩ |
    ⟨o, heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
    ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | heq | ⟨dd, cap, aa, heq, -⟩ | ⟨dd, cap, heq, -⟩ <;>
    cases heq
  exact ⟨rfl, ha, hUs, cell, hcell, hkind, hsize, hlabel, hexec, hlayout, hloc, hty, hwidth,
    horder, hevlab, hval, hdur, hf.2.1.1, hf.2.1.2.1⟩

/-- The components of an allocation step in classified form at `p_big`. -/
theorem pBig_alloc_formX {h : Hw} {s : State} {c : Ctx} {base size label : Nat} {kind : Kind}
    {purpose dur : Nat} {layout : Nat → Option (Nat × Nat)} {exec : Bool}
    (hf : PBigFormX h s (.alloc c base size label kind purpose dur layout exec)) :
    c = 0 ∧ label = 0 ∧ exec = false ∧ (0 < size ∧ size ≤ 512) ∧
      (∀ off, off < size → layout off = some (0, 1)) ∧ base + size ≤ 2 ^ 64 ∧
      ((kind = .data ∧ purpose = 0) ∨ (kind = .key ∧ purpose = 3) ∨
        (kind = .nonce ∧ purpose = 0)) ∧
      (∀ b cell, s.cells b = some cell → cell.state ≠ .freed →
        b + cell.size ≤ base ∨ base + size ≤ b) ∧
      (∀ cell, s.cells base = some cell → cell.state = .freed) ∧ s.durRegion = none ∧
      (∀ off ty w, layout off = some (ty, w) → 0 < w) := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq |
    ⟨l, heq⟩ | ⟨cap, ev, aa, dd', cell', heq, -⟩ |
    ⟨base', size', label', kind', purpose', dd', layout', exec', heq, hsize, hlabel, hexec,
      hlayout, hfit, hkindord, hdisj, hfree, hdur⟩ |
    ⟨label', kind', purpose', dd', layout', exec', heq⟩ | ⟨cap, dd', heq, -⟩ |
    ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ |
    ⟨dst, cap, aa, heq, -⟩ | ⟨dst, cap, heq, -⟩ |
    ⟨key, nloc, purpose', alg, dd', cell', ncell, ncap, heq, -⟩ |
    ⟨key, purpose', dd', cell', heq, -⟩ | ⟨key, dest', dcell, dcap, heq, -⟩ |
    ⟨aa, bb, dd', heq, -⟩ |
    ⟨o, heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
    ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | heq | ⟨dd, cap, aa, heq, -⟩ | ⟨dd, cap, heq, -⟩ <;>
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
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq |
    ⟨l, heq⟩ | ⟨cap, ev, aa, dd', cell', heq, -⟩ |
    ⟨base, size, label, kind, purpose', dd', layout, exec, heq, -⟩ |
    ⟨label, kind, purpose', dd', layout, exec, heq⟩ | ⟨cap, dd', heq, -⟩ |
    ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ |
    ⟨dst, cap, aa, heq, -⟩ | ⟨dst, cap, heq, -⟩ |
    ⟨key', nloc, purpose', alg', dd', cell, ncell, ncap, heq, halg, hpurp, hUsK, hcellK,
      hkindK, hpurpK, hsizeK, hcellN, hkindN, hsizeN, hUsN, hlocN, hnonce, hkeysOnce⟩ |
    ⟨key', purpose', dd', cell, heq, hpurp, hcellK, hkindK, hpurpK, hsizeK, hkeysOnce,
      hkeysUsed⟩ |
    ⟨key', dest', dcell, dcap, heq, -⟩ | ⟨aa, bb, dd', heq, -⟩ |
    ⟨o, heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
    ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | heq | ⟨dd, cap, aa, heq, -⟩ | ⟨dd, cap, heq, -⟩ <;>
    cases heq <;>
    first
      | exact ⟨rfl, hpurp, halg, hUsK, fun n hn => by
          cases hn
          exact ⟨⟨ncell, hcellN, hkindN, hsizeN.1⟩, ⟨ncap, hUsN, hlocN⟩, hnonce⟩,
          hkeysOnce, fun hn => by cases hn, ⟨cell, hcellK, hkindK, hpurpK, hsizeK.1⟩⟩
      | exact ⟨rfl, hpurp, rfl, hf.2.1, fun n hn => by cases hn, hkeysOnce,
          fun _ => hkeysUsed, ⟨cell, hcellK, hkindK, hpurpK, hsizeK.1⟩⟩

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
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq |
    ⟨l, heq⟩ | ⟨cap, ev, aa, dd', cell', heq, -⟩ |
    ⟨base, size, label, kind, purpose, dd', layout, exec, heq, -⟩ |
    ⟨label, kind, purpose, dd', layout, exec, heq⟩ | ⟨cap, dd', heq, -⟩ |
    ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ |
    ⟨dst, cap, aa, heq, -⟩ | ⟨dst, cap, heq, -⟩ |
    ⟨key', nloc, purpose, alg, dd', cell', ncell, ncap, heq, -⟩ |
    ⟨key', purpose, dd', cell', heq, -⟩ |
    ⟨key', dest', dcell, dcap, heq, hkeyex, hcellD, hkindD, hsizeD, hdurD, hUsD, hlocD,
      hwriteD⟩ |
    ⟨aa, bb, dd', heq, -⟩ |
    ⟨o, heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
    ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | heq | ⟨dd, cap, aa, heq, -⟩ | ⟨dd, cap, heq, -⟩ <;>
    cases heq
  obtain ⟨cell2, hcell2, hlive, hexec⟩ := hf.2.1.2
  have hcd : cell2 = dcell := Option.some.inj (hcell2.symm.trans hcellD)
  subst hcd
  exact ⟨rfl, hf.2.1.1, hkeyex, dcell, hcellD, hkindD, hsizeD, hlive, hexec, hdurD,
    dcap, hUsD, hlocD, hwriteD⟩

/-- The components of a comparison step in classified form at `p_big`. -/
theorem pBig_ctEq_formX {h : Hw} {s : State} {c : Ctx} {a b : Cap} {d : Nat}
    (hf : PBigFormX h s (.ctEq c a b d)) :
    c = 0 ∧ Usable s 0 a ∧ Usable s 0 b ∧
      (∃ cell, s.cells a.loc = some cell ∧ cell.kind = .data ∧
        (0 < cell.size ∧ cell.size ≤ 512)) ∧
      (∃ cell, s.cells b.loc = some cell ∧ cell.kind = .data ∧
        (0 < cell.size ∧ cell.size ≤ 512)) ∧
      s.word a.loc = 7 ∧ s.word b.loc = 7 := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq |
    ⟨l, heq⟩ | ⟨cap, ev, aa, dd', cell', heq, -⟩ |
    ⟨base, size, label, kind, purpose, dd', layout, exec, heq, -⟩ |
    ⟨label, kind, purpose, dd', layout, exec, heq⟩ | ⟨cap, dd', heq, -⟩ |
    ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ | ⟨cap, heq, -⟩ |
    ⟨dst, cap, aa, heq, -⟩ | ⟨dst, cap, heq, -⟩ |
    ⟨key, nloc, purpose, alg, dd', cell', ncell, ncap, heq, -⟩ |
    ⟨key, purpose, dd', cell', heq, -⟩ | ⟨key, dest', dcell, dcap, heq, -⟩ |
    ⟨aa, bb, dd', heq, hA, hB, hwa, hwb⟩ |
    ⟨o, heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
    ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | heq | ⟨dd, cap, aa, heq, -⟩ | ⟨dd, cap, heq, -⟩ <;>
    cases heq
  exact ⟨rfl, hf.2.1.1, hf.2.1.2, hA, hB, hwa, hwb⟩

/-- The components of a freeing step in classified form at `p_big`. -/
theorem pBig_free_formX {h : Hw} {s : State} {c : Ctx} {cap : Cap} {d : Nat}
    (hf : PBigFormX h s (.free c cap d)) : c = 0 ∧ Usable s 0 cap ∧ cap.write = true := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq |
    ⟨l, heq⟩ | ⟨cap', ev, aa, dd', cell', heq, -⟩ |
    ⟨base, size, label, kind, purpose, dd', layout, exec, heq, -⟩ |
    ⟨label, kind, purpose, dd', layout, exec, heq⟩ | ⟨cap', dd', heq, hUs, hwrite⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨dst, cap', aa, heq, -⟩ | ⟨dst, cap', heq, -⟩ |
    ⟨key, nloc, purpose, alg, dd', cell', ncell, ncap, heq, -⟩ |
    ⟨key, purpose, dd', cell', heq, -⟩ | ⟨key, dest', dcell, dcap, heq, -⟩ |
    ⟨aa, bb, dd', heq, -⟩ |
    ⟨o, heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
    ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | heq | ⟨dd, cap', aa, heq, -⟩ | ⟨dd, cap', heq, -⟩ <;>
    cases heq
  exact ⟨rfl, hUs, hwrite⟩

/-- The components of an erasure step in classified form at `p_big`. -/
theorem pBig_erase_formX {h : Hw} {s : State} {c : Ctx} {via : Cap}
    (hf : PBigFormX h s (.erase c via)) : c = 0 ∧ Usable s 0 via ∧ via.write = true := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq |
    ⟨l, heq⟩ | ⟨cap, ev, aa, dd', cell', heq, -⟩ |
    ⟨base, size, label, kind, purpose, dd', layout, exec, heq, -⟩ |
    ⟨label, kind, purpose, dd', layout, exec, heq⟩ | ⟨cap, dd', heq, -⟩ |
    ⟨cap', heq, hUs, hwrite⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨dst, cap', aa, heq, -⟩ | ⟨dst, cap', heq, -⟩ |
    ⟨key, nloc, purpose, alg, dd', cell', ncell, ncap, heq, -⟩ |
    ⟨key, purpose, dd', cell', heq, -⟩ | ⟨key, dest', dcell, dcap, heq, -⟩ |
    ⟨aa, bb, dd', heq, -⟩ |
    ⟨o, heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
    ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | heq | ⟨dd, cap', aa, heq, -⟩ | ⟨dd, cap', heq, -⟩ <;>
    cases heq
  exact ⟨rfl, hUs, hwrite⟩

/-- The components of a usable-handle step in classified form at `p_big`. -/
theorem pBig_usable_formX {h : Hw} {s : State} {c : Ctx} {cap : Cap} {d : Nat}
    (hf : PBigFormX h s (.quarantine c cap)) : c = 0 ∧ Usable s 0 cap := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq |
    ⟨l, heq⟩ | ⟨cap', ev, aa, dd', cell', heq, -⟩ |
    ⟨base, size, label, kind, purpose, dd', layout, exec, heq, -⟩ |
    ⟨label, kind, purpose, dd', layout, exec, heq⟩ | ⟨cap', dd', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, hUs⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨dst, cap', aa, heq, -⟩ | ⟨dst, cap', heq, -⟩ |
    ⟨key, nloc, purpose, alg, dd', cell', ncell, ncap, heq, -⟩ |
    ⟨key, purpose, dd', cell', heq, -⟩ | ⟨key, dest', dcell, dcap, heq, -⟩ |
    ⟨aa, bb, dd', heq, -⟩ |
    ⟨o, heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
    ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | heq | ⟨dd, cap', aa, heq, -⟩ | ⟨dd, cap', heq, -⟩ <;>
    cases heq
  exact ⟨rfl, hUs⟩

/-- The components of a grant step in classified form at `p_big`. -/
theorem pBig_grant_formX {h : Hw} {s : State} {c dst : Ctx} {cap : Cap} {a : Option Msg}
    (hf : PBigFormX h s (.grant c dst cap a)) :
    (c = 0 ∧ dst = 1 ∧ a = none ∧ Usable s 0 cap) ∨
      (c = 1 ∧ dst ≠ 1 ∧ a = none ∧ Usable s 1 cap) := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq |
    ⟨l, heq⟩ | ⟨cap', ev, aa, dd', cell', heq, -⟩ |
    ⟨base, size, label, kind, purpose, dd', layout, exec, heq, -⟩ |
    ⟨label, kind, purpose, dd', layout, exec, heq⟩ | ⟨cap', dd', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨dst', cap', aa, heq, hdst, ha, hUs⟩ | ⟨dst', cap', heq, -⟩ |
    ⟨key, nloc, purpose, alg, dd', cell', ncell, ncap, heq, -⟩ |
    ⟨key, purpose, dd', cell', heq, -⟩ | ⟨key, dest', dcell, dcap, heq, -⟩ |
    ⟨aa, bb, dd', heq, -⟩ |
    ⟨o, heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
    ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | heq | ⟨dd', cap', aa, heq, hd, ha, hUs⟩ |
    ⟨dd', cap', heq, -⟩ <;>
    cases heq <;>
    first
      | exact Or.inl ⟨rfl, hdst, ha, hUs⟩
      | exact Or.inr ⟨rfl, hd, ha, hUs⟩

/-- The components of a share step in classified form at `p_big`. -/
theorem pBig_share_formX {h : Hw} {s : State} {c dst : Ctx} {cap : Cap}
    (hf : PBigFormX h s (.share c dst cap)) :
    (c = 0 ∧ dst = 1 ∧ Usable s 0 cap) ∨ (c = 1 ∧ dst ≠ 1 ∧ Usable s 1 cap) := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq |
    ⟨l, heq⟩ | ⟨cap', ev, aa, dd', cell', heq, -⟩ |
    ⟨base, size, label, kind, purpose, dd', layout, exec, heq, -⟩ |
    ⟨label, kind, purpose, dd', layout, exec, heq⟩ | ⟨cap', dd', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨dst', cap', aa, heq, -⟩ | ⟨dst', cap', heq, hdst, hUs⟩ |
    ⟨key, nloc, purpose, alg, dd', cell', ncell, ncap, heq, -⟩ |
    ⟨key, purpose, dd', cell', heq, -⟩ | ⟨key, dest', dcell, dcap, heq, -⟩ |
    ⟨aa, bb, dd', heq, -⟩ |
    ⟨o, heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
    ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | heq | ⟨dd', cap', aa, heq, -⟩ |
    ⟨dd', cap', heq, hd, hUs⟩ <;>
    cases heq <;>
    first
      | exact Or.inl ⟨rfl, hdst, hUs⟩
      | exact Or.inr ⟨rfl, hd, hUs⟩

/-- Memory safety at a classified step of `p_big`. -/
theorem pBig_memorySafeAt_formX {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    memorySafeAt s r := by
  cases r with
  | alloc c base size label kind purpose dur layout exec =>
    obtain ⟨hc, hlabel, hexec, hsize, hlayout, hfit, hkindord, hdisj, hfree, hdur, hwidth⟩ :=
      pBig_alloc_formX hf
    subst hc
    exact ⟨hdisj, hfree, fun he => by
      rw [hexec] at he
      cases he, hsize.1, hfit, hwidth, fun b n hdn => by
      rw [hdur] at hdn
      cases hdn⟩
  | free c cap dur =>
    obtain ⟨hc, hUs, hwrite⟩ := pBig_free_formX hf
    subst hc
    exact ⟨hUs, hwrite⟩
  | access c via ev a d =>
    obtain ⟨hc, ha, hUs, cell, hcell, hkind, hsize, hlabel, hexec, hlayout, hloc, hty,
      hwidth, horder, hevlab, hval, hdur, hwrite, hbound⟩ := pBig_access_formX hf
    subst hc
    exact ⟨hUs, by
      have hb := hbound cell hcell
      have hs := hsize.1
      omega, cell, hcell, le_of_eq hloc.symm, by
      have hs := hsize.1
      omega, hwrite, by
      rw [hty, hwidth]
      exact hlayout, fun _ => hexec, by
      have hs := hsize.1
      rw [hloc, hwidth]
      omega⟩
  | grant c dst cap a =>
    rcases pBig_grant_formX hf with ⟨hc, -, -, hUs⟩ | ⟨hc, -, -, hUs⟩ <;> subst hc
    · exact hUs
    · exact hUs
  | quarantine c cap =>
    obtain ⟨hc, hUs⟩ := by
      have hq : PBigFormX h s (.quarantine c cap) := hf
      exact pBig_usable_formX hq
    subst hc
    exact hUs
  | crypto c key nonce purpose alg d =>
    obtain ⟨hc, hpurp, halg, hUsK, hnonce, hkeysOnce, hkeysUsed, hkeycell⟩ :=
      pBig_crypto_formX hf
    subst hc
    exact ⟨hUsK, hnonce⟩
  | wrap c key dest =>
    obtain ⟨hc, hUsK, hkeyex, cell, hcell, hkind, hsize, hlive, hexec, hdurD, dcap, hUsD,
      hlocD, hwriteD⟩ := pBig_wrap_formX hf
    subst hc
    exact ⟨hUsK, cell, hcell, hlive, hsize.1, hexec, dcap, hUsD, hlocD, hwriteD⟩
  | erase c via =>
    obtain ⟨hc, hUs, hwrite⟩ := pBig_erase_formX hf
    subst hc
    exact ⟨hUs, hwrite⟩
  | ctEq c a b d =>
    obtain ⟨hc, hUsA, hUsB, ⟨cellA, hcA, -, hsA⟩, ⟨cellB, hcB, -, hsB⟩, hwa, hwb⟩ :=
      pBig_ctEq_formX hf
    subst hc
    exact ⟨hUsA, hUsB, ⟨cellA, hcA, hsA.1⟩, ⟨cellB, hcB, hsB.1⟩⟩
  | protect c via =>
    have hq : PBigFormX h s (.protect c via) := hf
    rcases hq.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
      ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq |
      ⟨l, heq⟩ | ⟨cap', ev, aa, dd', cell', heq, -⟩ |
      ⟨base, size, label, kind, purpose, dd', layout, exec, heq, -⟩ |
      ⟨label, kind, purpose, dd', layout, exec, heq⟩ | ⟨cap', dd', heq, -⟩ |
      ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨cap', heq, -⟩ | ⟨cap', heq, hUs, hwrite⟩ | ⟨dst', cap', aa, heq, -⟩ |
      ⟨dst', cap', heq, -⟩ |
      ⟨key, nloc, purpose, alg, dd', cell', ncell, ncap, heq, -⟩ |
      ⟨key, purpose, dd', cell', heq, -⟩ | ⟨key, dest', dcell, dcap, heq, -⟩ |
      ⟨aa, bb, dd', heq, -⟩ |
      ⟨o, heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
      ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | heq | ⟨dd', cap', aa, heq, -⟩ |
      ⟨dd', cap', heq, -⟩ <;>
      cases heq
    exact ⟨hUs, hwrite⟩
  | persist c via =>
    have hq : PBigFormX h s (.persist c via) := hf
    rcases hq.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
      ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq |
      ⟨l, heq⟩ | ⟨cap', ev, aa, dd', cell', heq, -⟩ |
      ⟨base, size, label, kind, purpose, dd', layout, exec, heq, -⟩ |
      ⟨label, kind, purpose, dd', layout, exec, heq⟩ | ⟨cap', dd', heq, -⟩ |
      ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, hUs⟩ |
      ⟨cap', heq, -⟩ | ⟨dst', cap', aa, heq, -⟩ | ⟨dst', cap', heq, -⟩ |
      ⟨key, nloc, purpose, alg, dd', cell', ncell, ncap, heq, -⟩ |
      ⟨key, purpose, dd', cell', heq, -⟩ | ⟨key, dest', dcell, dcap, heq, -⟩ |
      ⟨aa, bb, dd', heq, -⟩ |
      ⟨o, heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
      ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | heq | ⟨dd', cap', aa, heq, -⟩ |
      ⟨dd', cap', heq, -⟩ <;>
      cases heq
    exact hUs
  | revoke c via =>
    have hq : PBigFormX h s (.revoke c via) := hf
    rcases hq.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
      ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq |
      ⟨l, heq⟩ | ⟨cap', ev, aa, dd', cell', heq, -⟩ |
      ⟨base, size, label, kind, purpose, dd', layout, exec, heq, -⟩ |
      ⟨label, kind, purpose, dd', layout, exec, heq⟩ | ⟨cap', dd', heq, -⟩ |
      ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨cap', heq, hUs⟩ | ⟨dst', cap', aa, heq, -⟩ | ⟨dst', cap', heq, -⟩ |
      ⟨key, nloc, purpose, alg, dd', cell', ncell, ncap, heq, -⟩ |
      ⟨key, purpose, dd', cell', heq, -⟩ | ⟨key, dest', dcell, dcap, heq, -⟩ |
      ⟨aa, bb, dd', heq, -⟩ |
      ⟨o, heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
      ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | heq | ⟨dd', cap', aa, heq, -⟩ |
      ⟨dd', cap', heq, -⟩ <;>
      cases heq
    exact hUs
  | share c dst cap =>
    rcases pBig_share_formX hf with ⟨hc, -, hUs⟩ | ⟨hc, -, hUs⟩ <;> subst hc
    · exact hUs
    · exact hUs
  | send .. => exact True.intro
  | recv .. => exact True.intro
  | endCtx .. => exact True.intro
  | spawn .. => exact True.intro
  | join .. => exact True.intro
  | switchDomain .. => exact True.intro
  | clockRead .. => exact True.intro
  | lockAcquire .. => exact True.intro
  | ask .. => exact True.intro
  | fence .. => exact True.intro
  | mark .. => exact True.intro
  | require .. => exact True.intro
  | crash .. => exact True.intro
  | clause .. => exact True.intro
  | share .. => exact True.intro
  | fault .. => exact True.intro
  | lockWait .. => exact True.intro
  | lockRelease .. => exact True.intro
  | tick .. => exact True.intro
  | touch .. => exact True.intro
  | spec .. => exact True.intro
  | noise .. => exact True.intro
  | writeBack .. => exact True.intro
  | glitch .. => exact True.intro
  | preempt .. => exact True.intro
  | allocFail .. => exact True.intro

/-- Memory safety at a harmless outside step at `p_big`. -/
theorem pBig_memorySafeAt_envOk {h : Hw} {s : State} {r : Step} (he : PBigEnvOk h s r) :
    memorySafeAt s r := by
  rcases he with
    ⟨cap, ev, dur, rfl, hctx, hkind, horder, hrf, hlabel, hdur0, hval, hheld, hwrite, hrev,
      cell, hcell, hstate, hkind2, hexec, hbound, hgen, hle, hlt, hlayout, hend⟩ |
    ⟨base, size, label, kind, purpose, dur, layout, exec, rfl, hdur0, hkind, hpurpose,
      hsizepos, hsizele, hexec, hlabel0, hlayout, hbaseal, hsizeal, hfit, hdisj, hfree,
      hdurreg⟩
  · exact ⟨⟨hheld, cell, hcell, hstate, hgen⟩, hlt.trans_le hbound,
      cell, hcell, hle, hlt, fun _ => hwrite, hlayout, fun _ => hexec, hend⟩
  · exact ⟨hdisj, hfree, fun he2 => by
        rw [hexec] at he2
        cases he2, hsizepos, hfit, by
        intro off ty w hoff
        simp only [hlayout, rawLayout] at hoff
        by_cases ho : off < size
        · rw [if_pos ho] at hoff
          cases hoff
          omega
        · rw [if_neg ho] at hoff
          cases hoff, hdurreg⟩

end Gabbro.Core.Goal.M1
