module

public import Core.Trusted.Proofs.AB.Agree.Crypto
public import Core.Trusted.Proofs.Ref.RaceSteps

/-
  A and B agree on erasure. A write of secret data by a context of a domain is recorded by A, with the cell
  it went through, until an erasure of that cell; A lets no context leave the domain while such a record
  remains. So between the write and the switch an erasure of the cell comes, which zeroes the written word;
  A orders it after the write (an unordered write and erasure of one cell are a race) and before the switch.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- A step keeps a record of a secret write unless it erases the cell the write went through, or it is a crash
    and the word lies outside the durable region. -/
theorem apply_secret_keep (s : State) (r : Step) {x : Domain × Loc × Loc × Nat} (h : x ∈ s.secretWrites) :
    x ∈ (Step.apply s r).secretWrites ∨ (∃ cz e, r = .erase cz e ∧ e.loc = x.2.2.1 ∧ e.gen = x.2.2.2) ∨
      (r = .crash ∧ s.inDurable x.2.1 = false) := by
  cases r with
  | access c via ev a dur =>
    left
    show x ∈ (if _ then _ else s.secretWrites)
    split
    · exact List.mem_cons_of_mem _ h
    · exact h
  | erase cz e =>
    by_cases hm : x.2.2.1 = e.loc ∧ x.2.2.2 = e.gen
    · exact Or.inr (Or.inl ⟨cz, e, rfl, hm.1.symm, hm.2.symm⟩)
    · left
      exact List.mem_filter.mpr ⟨h, by rw [decide_eq_false hm]; rfl⟩
  | crash =>
    cases hd : s.inDurable x.2.1 with
    | true => exact Or.inl (List.mem_filter.mpr ⟨h, hd⟩)
    | false => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  | _ => exact Or.inl h

/-- A record of a secret write stays until an erasure of its cell. -/
theorem secret_stays {dom : Ctx → Domain} {run : Run} {x : Domain × Loc × Loc × Nat} {m : Nat} :
    ∀ d, m + d ≤ run.length → x ∈ ((State.empty dom dR).after (run.take m)).secretWrites →
      (∀ k, m ≤ k → k < m + d → ∀ cz e, run[k]? = some (.erase cz e) → e.loc = x.2.2.1 → e.gen = x.2.2.2 → False) →
      (∀ k, m ≤ k → k < m + d → run[k]? = some .crash → ((State.empty dom dR).after (run.take k)).inDurable x.2.1 =
        false → False) →
      x ∈ ((State.empty dom dR).after (run.take (m + d))).secretWrites := by
  intro d
  induction d with
  | zero => intro _ h _ _; exact h
  | succ d ih =>
    intro hd h hno hnc
    have hk : m + d < run.length := by omega
    rw [show m + (d + 1) = m + d + 1 from rfl, after_succ _ run hk]
    rcases apply_secret_keep _ run[m + d] (ih (by omega) h (fun k h1 h2 => hno k h1 (by omega))
        (fun k h1 h2 => hnc k h1 (by omega))) with h' | ⟨cz, e, he, h1, h2⟩ | ⟨he, hd'⟩
    · exact h'
    · exact (hno (m + d) (by omega) (by omega) cz e (by rw [List.getElem?_eq_getElem hk, he]) h1 h2).elim
    · exact (hnc (m + d) (by omega) (by omega) (by rw [List.getElem?_eq_getElem hk, he]) hd').elim

theorem run_switch_of {dom : Ctx → Domain} {run : Run} {k : Nat} {c : Ctx} {d : Nat}
    (he : (readX dom dR run).event k = some (.switchDomain c d)) : run[k]? = some (.switchDomain c d) := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st <;> cases hs
  rfl

/-- The domain B finds for the context of a program step is A's. -/
theorem dom_agree {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {k : Nat} {e : Ev} {c : Ctx} {d : Nat} (he : (readX dom dR run).event k = some e) (hctx : e.ctx = c)
    (hhw : e.ofHw = false) (hst : ((State.empty dom dR).after (run.take k)).started c = true) (hd : (readX dom dR run).DomainAt c k d) :
    ((State.empty dom dR).after (run.take k)).dom c = d :=
  domainAt_unique hR.wf (agree_spawnOnce hR.guar.confinement)
    (domainAt_of hR.origin hR.guar.confinement hR.guar.outsideCleared hR.guar.faithful he hctx hhw hst) hd

/-- When a context of the reading of a run of A leaves a domain, every secret its domain wrote before has
    been zeroed between the write and the switch. -/
theorem agree_erasure {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    Gabbro.Core.Axiomatic.Erasure (readX dom dR run) := by
  intro i c d' he d hdi w h e a dur hew hwr hlab hdw hwi
  have hri := run_switch_of he
  have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
  have hwi' := hwi
  -- the switch is a step of a started context
  have hsti : ((State.empty dom dR).after (run.take i)).started c = true := by
    have ho := allSteps_at hR.origin hil
    rw [List.getElem?_eq_getElem hil] at hri
    rw [Option.some.inj hri] at ho
    rcases ho with ⟨c0, hs, _, _, hc, _⟩ | ho | ⟨hT, _⟩
    · have : c = c0 := hc
      rw [this]
      exact hs
    · exact (ho : False).elim
    · cases hT
  have hdc : ((State.empty dom dR).after (run.take i)).dom c = d := dom_agree hR he rfl rfl hsti hdi
  -- the write is a step of A
  obtain ⟨hwl, hs⟩ := reading_at (hew : (readRun (State.empty dom dR) [] run)[w]? = _)
  have hgetw : run[w]? = some run[w] := List.getElem?_eq_getElem hwl
  have hfw := allSteps_at hR.guar.faithful hwl
  have how := allSteps_at hR.origin hwl
  have hmsw := allSteps_at hR.guar.memorySafe hwl
  revert hs hgetw hfw how hmsw
  generalize run[w] = st
  intro hs hgetw hfw how hmsw
  cases st with
  | access cw v E a' du' =>
    injection hs with hh heE _ _
    subst hh heE
    have hctxw : E.ctx = cw := hfw.1
    -- a write of secret data is a step of the program, of a started context
    have hstw : ((State.empty dom dR).after (run.take w)).started cw = true := by
      rcases how with ⟨c0, hs0, _, _, hc, _⟩ | ho | ⟨hT, _⟩
      · have : cw = c0 := hc
        rw [this]
        exact hs0
      · obtain ⟨_, _, _, _, _, _, hl0, _⟩ := ho
        exact absurd hl0 (Nat.ne_of_gt hlab)
      · cases hT
    have hdw2 : (readX dom dR run).DomainAt cw w d := by rw [← hctxw]; exact hdw
    have hdw' := dom_agree hR hew hctxw rfl hstw hdw2
    -- A records the write
    have hrec : (d, E.loc, v.loc, v.gen) ∈ ((State.empty dom dR).after (run.take (w + 1))).secretWrites := by
      rw [after_succ _ run hwl]
      rw [List.getElem?_eq_getElem hwl] at hgetw
      rw [Option.some.inj hgetw]
      show _ ∈ (if E.kind.writes && decide (0 < E.label) then _ else _)
      have hwr' : E.kind.writes = true := hwr
      have hlab' : 0 < E.label := hlab
      rw [hwr', decide_eq_true hlab']
      rw [← hdw']
      exact List.mem_cons_self ..
    have hsome : ∀ n, n < run.length → ((readRun (State.empty dom dR) [] run)[n]?).isSome = true :=
      fun n hn => isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil]; omega)
    -- a crash in between ends a secret outside the durable region
    by_cases hcr : ∃ k, w < k ∧ k < i ∧ run[k]? = some .crash ∧
        ((State.empty dom dR).after (run.take k)).inDurable E.loc = false
    · obtain ⟨k, h1, h2, hk, hnd⟩ := hcr
      have hkB := (crash_reading (dR := dR) (dom := dom)).mp hk
      refine Or.inr ⟨⟨k, hkB, hb_to_crash h1 (hsome w hwl) hkB, hb_from_crash h2 hkB (hsome i hil)⟩,
        fun b n hd hin => ?_⟩
      have hdr : ((State.empty dom dR).after (run.take k)).durRegion = some (b, n) :=
        (empty_after_durRegion _ _ _).trans hd
      have hin' : ((State.empty dom dR).after (run.take k)).inDurable E.loc = true := by
        unfold State.inDurable
        rw [hdr]
        exact decide_eq_true hin
      rw [hin'] at hnd
      cases hnd
    -- the record is gone at the switch, so an erasure of the cell comes in between
    have hgone : (d, E.loc, v.loc, v.gen) ∉ ((State.empty dom dR).after (run.take i)).secretWrites := by
      intro hin
      have her := allSteps_at hR.guar.erasure hil
      rw [List.getElem?_eq_getElem hil] at hri
      rw [Option.some.inj hri] at her
      exact her.2 _ hin hdc.symm
    have hex : ∃ k, w < k ∧ k ≤ i - 1 ∧ ∃ cz e', run[k]? = some (.erase cz e') ∧ e'.loc = v.loc ∧ e'.gen = v.gen := by
      apply Classical.byContradiction
      intro hne
      apply hgone
      have := secret_stays (dR := dR) (dom := dom) (m := w + 1) (i - (w + 1)) (by omega) hrec
        (fun k h1 h2 cz e' hk hl hg => hne ⟨k, by omega, by omega, cz, e', hk, hl, hg⟩)
        (fun k h1 h2 hk hnd => hcr ⟨k, by omega, by omega, hk, hnd⟩)
      rwa [show w + 1 + (i - (w + 1)) = i by omega] at this
    obtain ⟨z, hwz, hzi, ⟨cz, e', hrz, hzl, hzg⟩, hfirst⟩ := exists_first
      (fun k => ∃ cz e', run[k]? = some (.erase cz e') ∧ e'.loc = v.loc ∧ e'.gen = v.gen) w (i - 1) hex
    have hrecz : (d, E.loc, v.loc, v.gen) ∈ ((State.empty dom dR).after (run.take z)).secretWrites := by
      have := secret_stays (dR := dR) (dom := dom) (m := w + 1) (z - (w + 1)) (by omega) hrec
        (fun k h1 h2 cz' e'' hk hl hg => hfirst k (by omega) (by omega) ⟨cz', e'', hk, hl, hg⟩)
        (fun k h1 h2 hk hnd => hcr ⟨k, by omega, by omega, hk, hnd⟩)
      rwa [show w + 1 + (z - (w + 1)) = z by omega] at this
    -- the erasure comes after the write and before the switch
    have hwz' : StepHb run w z := by
      apply Classical.byContradiction
      intro hn
      exact hR.guar.raceFree.1 w z (Or.inr (Or.inr (Or.inr ⟨cw, v, E, a', du', cz, e', hgetw, hrz, hzl, hzg, hn,
        fun h => absurd (stepHb_lt h) (by omega)⟩)))
    have hzi' : StepHb run z i := hR.guar.raceFree.2.2 i c d' z cz e' hri hrz (by omega)
      ⟨E.loc, by rw [hdc, hzl, hzg]; exact hrecz⟩
    refine Or.inl ⟨z, ?_, stepHb_read hR hwz', stepHb_read hR hzi'⟩
    -- the erasure zeroes the written word
    obtain ⟨⟨_, cell, hcell, _, hgen⟩, cell', hcell', hlo, hhi, _⟩ := hmsw
    rw [hcell] at hcell'
    cases hcell'
    obtain ⟨n, cn, o, du, _, hen⟩ := cells_created_kind dom run w (Nat.le_of_lt hwl) v.loc cell hcell
    refine Or.inr ⟨cz, toHandle e', ev_of_run hrz, n, cell.size, o, cell.label, toCellKind cell.kind cell.exec, cell.purpose,
      ⟨cn, du, cell.layout, ?_⟩, ?_, ?_⟩
    · show (readRun (State.empty dom dR) [] run)[n]? = _
      rw [hen]
      show some (Ev.alloc cn v.loc cell.size cell.gen o cell.label (toCellKind cell.kind cell.exec) cell.purpose du cell.layout) =
        some (Ev.alloc cn e'.loc cell.size e'.gen o cell.label (toCellKind cell.kind cell.exec) cell.purpose du cell.layout)
      rw [hzl, hzg, hgen]
    · show e'.loc ≤ E.loc
      rw [hzl]
      exact hlo
    · show E.loc < e'.loc + cell.size
      rw [hzl]
      exact hhi
  | _ => cases hs

end Gabbro.Core.AB
