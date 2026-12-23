module

public import Core.Trusted.Proofs.AB.Agree.Protocol

/- The reading of a free hands its memory to the allocation that reuses it: the cell a free ends is the
   cell of the freed handle, its generation is the one its last allocation at that base gave it, and the
   reading's free-to-allocates handoff edge follows. Split out of `Agree/StepHb` for size. -/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- The event the reading gives a step of the run. -/
theorem ev_of_run {dom : Ctx → Domain} {run : Run} {k : Nat} {r : Step} (h : run[k]? = some r) :
    (readX dom dR ua run).event k = some (readStep ((State.empty dom dR).after (run.take k))
      (readRun (State.empty dom dR) [] (run.take k)) r) :=
  reading_at_step h

theorem apply_cells_gen {base : Loc} (s : State) (r : Step) (hr : ∀ snap : Snap, r ≠ .restore snap) (h : ∀ sz, r.allocExtent ≠ some (base, sz)) :
    ((Step.apply s r).cells base).map Cell.gen = (s.cells base).map Cell.gen := by
  cases r with
  | alloc c b size label kind purpose dur layout exec shp =>
    have hne : base ≠ b := fun he => h size (by rw [he]; rfl)
    show ((if base = b then _ else s.cells base).map Cell.gen) = _
    rw [if_neg hne]
  | allocFresh c b size label kind purpose dur layout exec shp content =>
    have hne : base ≠ b := fun he => h size (by rw [he]; rfl)
    show ((if base = b then _ else s.cells base).map Cell.gen) = _
    rw [if_neg hne]
  | free c via dur shp =>
    show ((if base = via.loc then _ else s.cells base).map Cell.gen) = _
    split
    · next he =>
      rw [he]
      cases s.cells via.loc <;> rfl
    · rfl
  | quarantine c via =>
    show ((if base = via.loc then _ else s.cells base).map Cell.gen) = _
    split
    · next he =>
      rw [he]
      cases s.cells via.loc <;> rfl
    · rfl
  | revoke c via =>
    show ((if base = via.loc then _ else s.cells base).map Cell.gen) = _
    split
    · next he =>
      rw [he]
      cases s.cells via.loc <;> rfl
    · rfl
  | crash =>
    show ((s.cells base).map fun (cell : Cell) => { cell with state := .freed }).map Cell.gen = _
    cases s.cells base <;> rfl
  | crashWarm =>
    show ((s.cells base).map fun (cell : Cell) => { cell with state := .freed }).map Cell.gen = _
    cases s.cells base <;> rfl
  | restore snap => exact absurd rfl (hr snap)
  | _ => rfl

/-- The cell at a base has the generation its last allocation there gave it. -/
theorem gen_last_alloc {dom : Ctx → Domain} {run : Run} {a : Nat} {base : Loc} {asz : Nat}
    (ha : (run[a]?).bind Step.allocExtent = some (base, asz))
    (hres : ∀ snap : Snap, Step.restore snap ∉ run) :
    ∀ d, a + 1 + d ≤ run.length →
      (∀ k, a < k → k < a + 1 + d → ∀ sz, (run[k]?).bind Step.allocExtent ≠ some (base, sz)) →
      (((State.empty dom dR).after (run.take (a + 1 + d))).cells base).map Cell.gen =
        some ((((State.empty dom dR).after (run.take a)).cells base).elim 0 fun cell => cell.gen + 1) := by
  intro d
  induction d with
  | zero =>
    intro hl _
    have hal : a < run.length := by omega
    rw [show a + 1 + 0 = a + 1 from rfl, after_succ _ run hal]
    rw [List.getElem?_eq_getElem hal] at ha
    revert ha
    generalize run[a] = r
    intro ha
    cases r with
    | alloc c b size label kind purpose dur layout exec shp =>
      have ha' : (b, size) = (base, asz) := Option.some.inj ha
      injection ha' with hb _
      show ((if base = b then _ else _ : Option Cell).map Cell.gen) = _
      rw [if_pos hb.symm, hb]
      rfl
    | allocFresh c b size label kind purpose dur layout exec shp content =>
      have ha' : (b, size) = (base, asz) := Option.some.inj ha
      injection ha' with hb _
      show ((if base = b then _ else _ : Option Cell).map Cell.gen) = _
      rw [if_pos hb.symm, hb]
      rfl
    | _ => cases ha
  | succ d ih =>
    intro hl hno
    have hn : a + 1 + d < run.length := by omega
    rw [show a + 1 + (d + 1) = a + 1 + d + 1 from rfl, after_succ _ run hn,
      apply_cells_gen _ _ (fun snap heq => hres snap (heq ▸ List.getElem_mem hn))
        (fun sz he => hno (a + 1 + d) (by omega) (by omega) sz
        (by rw [List.getElem?_eq_getElem hn]; exact he))]
    exact ih (by omega) fun k h1 h2 => hno k h1 (by omega)

/-- A free of A hands its memory, in the reading, to an allocation that reuses it. -/
theorem freeAlloc_read {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i j : Nat} (hij : i < j) {c : Ctx} {cap : Cap} {d b s a asz : Nat} (hI : run[i]? = some (.free c cap d shp))
    (hJ : (run[j]?).bind Step.allocExtent = some (b, s)) (hai : a < i)
    (ha : (run[a]?).bind Step.allocExtent = some (cap.loc, asz))
    (hno : ∀ k, a < k → k < i → ∀ sz, (run[k]?).bind Step.allocExtent ≠ some (cap.loc, sz))
    (h1 : b < cap.loc + asz) (h2 : cap.loc < b + s) : Hb (readX dom dR ua run) i j := by
  have hil : i < run.length := (List.getElem?_eq_some_iff.mp hI).1
  have hms := allSteps_at hR.guar.memorySafe hil
  rw [List.getElem?_eq_getElem hil] at hI
  rw [Option.some.inj hI] at hms
  obtain ⟨cell, hcell, hgen⟩ : ∃ cell, ((State.empty dom dR).after (run.take i)).cells cap.loc = some cell ∧
      cap.gen = cell.gen := by
    rcases hms with ⟨⟨_, cell, hcell, _, hgen⟩, _⟩ | ⟨_, _, cell, hcell, _, hgen⟩ <;> exact ⟨cell, hcell, hgen⟩
  have hg := gen_last_alloc (dR := dR) (dom := dom) ha (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (i - (a + 1)) (by omega) (fun k k1 k2 => hno k k1 (by omega))
  rw [show a + 1 + (i - (a + 1)) = i by omega, hcell] at hg
  have hcg := hgen.trans (Option.some.inj hg)
  have hI' : run[i]? = some (.free c cap d shp) := by rw [List.getElem?_eq_getElem hil, hI]
  cases hra : run[a]? with
  | none => rw [hra] at ha; cases ha
  | some ra =>
    rw [hra] at ha
    cases ra with
    | alloc c' b' sz' label kind purpose dur layout exec shp =>
      have ha' : (b', sz') = (cap.loc, asz) := Option.some.inj ha
      injection ha' with hb' hs'
      have heA : (readX dom dR ua run).event a = some (.alloc c' b' sz'
          ((((State.empty dom dR).after (run.take a)).cells b').elim 0 fun cell => cell.gen + 1)
          (((State.empty dom dR).after (run.take a)).dom c') label (toCellKind kind exec) purpose dur layout shp) :=
        ev_of_run hra
      rw [hb', hs', ← hcg] at heA
      cases hrj : run[j]? with
      | none => rw [hrj] at hJ; cases hJ
      | some rj =>
        rw [hrj] at hJ
        cases rj with
        | alloc c2 b2 s2 label2 kind2 purpose2 dur2 layout2 exec2 shp2 =>
          have hJ' : (b2, s2) = (b, s) := Option.some.inj hJ
          injection hJ' with hb2 hs2
          rw [← hb2] at h1
          rw [← hb2, ← hs2] at h2
          refine Hb.sw (Or.inr (Or.inl ⟨hij, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨c, toHandle cap, d, asz, a, _, c2, b2, s2, _, _, _, _, _, _, _, ev_of_run (ua := ua) hI', hai,
              ⟨c', _, _, _, _, _, _, _, Or.inl heA, ?_⟩, _, Or.inl (ev_of_run (ua := ua) hrj), h1, h2⟩))))⟩))
          intro a' c'' sz'' o'' l'' k'' p'' d'' shp'' ly'' haa' hai'
          refine ⟨fun heq' => ?_, fun content heq' => ?_⟩
          · have ha'l : a' < run.length := (reading_at heq').1
            have heq'' : (readRun (State.empty dom dR) [] run)[a']? =
                some (.alloc c'' cap.loc sz'' cap.gen o'' l'' k'' p'' d'' ly'' shp'') := heq'
            have hstep := reading_at_step (s₀ := State.empty dom dR) (List.getElem?_eq_getElem ha'l)
            rw [heq''] at hstep
            have hinj := Option.some.inj hstep
            cases hr : run[a'] with
            | alloc cₐ bₐ szₐ lb kd pp du lay ex shpₐ =>
              rw [hr] at hinj
              simp only [readStep] at hinj
              injection hinj with hcc hbb hss _ _ _ _ _ _ _ _
              exact hno a' haa' hai' sz'' (by rw [List.getElem?_eq_getElem ha'l, hr, hbb, hss]; rfl)
            | _ =>
              rw [hr] at hinj
              simp only [readStep] at hinj
              cases hinj
          · have ha'l : a' < run.length := (reading_at heq').1
            have heq'' : (readRun (State.empty dom dR) [] run)[a']? =
                some (.allocFresh c'' cap.loc sz'' cap.gen o'' l'' k'' p'' d'' ly'' shp'' content) := heq'
            have hstep := reading_at_step (s₀ := State.empty dom dR) (List.getElem?_eq_getElem ha'l)
            rw [heq''] at hstep
            have hinj := Option.some.inj hstep
            cases hr : run[a'] with
            | allocFresh cₐ bₐ szₐ lb kd pp du lay ex shpₐ cvₐ =>
              rw [hr] at hinj
              simp only [readStep] at hinj
              injection hinj with hcc hbb hss _ _ _ _ _ _ _ _ _
              exact hno a' haa' hai' sz'' (by rw [List.getElem?_eq_getElem ha'l, hr, hbb, hss]; rfl)
            | _ =>
              rw [hr] at hinj
              simp only [readStep] at hinj
              cases hinj
        | allocFresh c2 b2 s2 label2 kind2 purpose2 dur2 layout2 exec2 shp2 content2 =>
          have hJ' : (b2, s2) = (b, s) := Option.some.inj hJ
          injection hJ' with hb2 hs2
          rw [← hb2] at h1
          rw [← hb2, ← hs2] at h2
          refine Hb.sw (Or.inr (Or.inl ⟨hij, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨c, toHandle cap, d, asz, a, _, c2, b2, s2, _, _, _, _, _, _, _, ev_of_run (ua := ua) hI', hai,
              ⟨c', _, _, _, _, _, _, _, Or.inl heA, ?_⟩, _, Or.inr ⟨content2, ev_of_run (ua := ua) hrj⟩, h1, h2⟩))))⟩))
          intro a' c'' sz'' o'' l'' k'' p'' d'' shp'' ly'' haa' hai'
          refine ⟨fun heq' => ?_, fun content heq' => ?_⟩
          · have ha'l : a' < run.length := (reading_at heq').1
            have heq'' : (readRun (State.empty dom dR) [] run)[a']? =
                some (.alloc c'' cap.loc sz'' cap.gen o'' l'' k'' p'' d'' ly'' shp'') := heq'
            have hstep := reading_at_step (s₀ := State.empty dom dR) (List.getElem?_eq_getElem ha'l)
            rw [heq''] at hstep
            have hinj := Option.some.inj hstep
            cases hr : run[a'] with
            | alloc cₐ bₐ szₐ lb kd pp du lay ex shpₐ =>
              rw [hr] at hinj
              simp only [readStep] at hinj
              injection hinj with hcc hbb hss _ _ _ _ _ _ _ _
              exact hno a' haa' hai' sz'' (by rw [List.getElem?_eq_getElem ha'l, hr, hbb, hss]; rfl)
            | _ =>
              rw [hr] at hinj
              simp only [readStep] at hinj
              cases hinj
          · have ha'l : a' < run.length := (reading_at heq').1
            have heq'' : (readRun (State.empty dom dR) [] run)[a']? =
                some (.allocFresh c'' cap.loc sz'' cap.gen o'' l'' k'' p'' d'' ly'' shp'' content) := heq'
            have hstep := reading_at_step (s₀ := State.empty dom dR) (List.getElem?_eq_getElem ha'l)
            rw [heq''] at hstep
            have hinj := Option.some.inj hstep
            cases hr : run[a'] with
            | allocFresh cₐ bₐ szₐ lb kd pp du lay ex shpₐ cvₐ =>
              rw [hr] at hinj
              simp only [readStep] at hinj
              injection hinj with hcc hbb hss _ _ _ _ _ _ _ _ _
              exact hno a' haa' hai' sz'' (by rw [List.getElem?_eq_getElem ha'l, hr, hbb, hss]; rfl)
            | _ =>
              rw [hr] at hinj
              simp only [readStep] at hinj
              cases hinj
        | _ => cases hJ
    | allocFresh c' b' sz' label kind purpose dur layout exec shp content =>
      have ha' : (b', sz') = (cap.loc, asz) := Option.some.inj ha
      injection ha' with hb' hs'
      have heA : (readX dom dR ua run).event a = some (.allocFresh c' b' sz'
          ((((State.empty dom dR).after (run.take a)).cells b').elim 0 fun cell => cell.gen + 1)
          (((State.empty dom dR).after (run.take a)).dom c') label (toCellKind kind exec) purpose dur layout shp content) :=
        ev_of_run hra
      rw [hb', hs', ← hcg] at heA
      cases hrj : run[j]? with
      | none => rw [hrj] at hJ; cases hJ
      | some rj =>
        rw [hrj] at hJ
        cases rj with
        | alloc c2 b2 s2 label2 kind2 purpose2 dur2 layout2 exec2 shp2 =>
          have hJ' : (b2, s2) = (b, s) := Option.some.inj hJ
          injection hJ' with hb2 hs2
          rw [← hb2] at h1
          rw [← hb2, ← hs2] at h2
          refine Hb.sw (Or.inr (Or.inl ⟨hij, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨c, toHandle cap, d, asz, a, _, c2, b2, s2, _, _, _, _, _, _, _, ev_of_run (ua := ua) hI', hai,
              ⟨c', _, _, _, _, _, _, _, Or.inr ⟨content, heA⟩, ?_⟩, _, Or.inl (ev_of_run (ua := ua) hrj), h1, h2⟩))))⟩))
          intro a' c'' sz'' o'' l'' k'' p'' d'' shp'' ly'' haa' hai'
          refine ⟨fun heq' => ?_, fun content heq' => ?_⟩
          · have ha'l : a' < run.length := (reading_at heq').1
            have heq'' : (readRun (State.empty dom dR) [] run)[a']? =
                some (.alloc c'' cap.loc sz'' cap.gen o'' l'' k'' p'' d'' ly'' shp'') := heq'
            have hstep := reading_at_step (s₀ := State.empty dom dR) (List.getElem?_eq_getElem ha'l)
            rw [heq''] at hstep
            have hinj := Option.some.inj hstep
            cases hr : run[a'] with
            | alloc cₐ bₐ szₐ lb kd pp du lay ex shpₐ =>
              rw [hr] at hinj
              simp only [readStep] at hinj
              injection hinj with hcc hbb hss _ _ _ _ _ _ _ _
              exact hno a' haa' hai' sz'' (by rw [List.getElem?_eq_getElem ha'l, hr, hbb, hss]; rfl)
            | _ =>
              rw [hr] at hinj
              simp only [readStep] at hinj
              cases hinj
          · have ha'l : a' < run.length := (reading_at heq').1
            have heq'' : (readRun (State.empty dom dR) [] run)[a']? =
                some (.allocFresh c'' cap.loc sz'' cap.gen o'' l'' k'' p'' d'' ly'' shp'' content) := heq'
            have hstep := reading_at_step (s₀ := State.empty dom dR) (List.getElem?_eq_getElem ha'l)
            rw [heq''] at hstep
            have hinj := Option.some.inj hstep
            cases hr : run[a'] with
            | allocFresh cₐ bₐ szₐ lb kd pp du lay ex shpₐ cvₐ =>
              rw [hr] at hinj
              simp only [readStep] at hinj
              injection hinj with hcc hbb hss _ _ _ _ _ _ _ _ _
              exact hno a' haa' hai' sz'' (by rw [List.getElem?_eq_getElem ha'l, hr, hbb, hss]; rfl)
            | _ =>
              rw [hr] at hinj
              simp only [readStep] at hinj
              cases hinj
        | allocFresh c2 b2 s2 label2 kind2 purpose2 dur2 layout2 exec2 shp2 content2 =>
          have hJ' : (b2, s2) = (b, s) := Option.some.inj hJ
          injection hJ' with hb2 hs2
          rw [← hb2] at h1
          rw [← hb2, ← hs2] at h2
          refine Hb.sw (Or.inr (Or.inl ⟨hij, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨c, toHandle cap, d, asz, a, _, c2, b2, s2, _, _, _, _, _, _, _, ev_of_run (ua := ua) hI', hai,
              ⟨c', _, _, _, _, _, _, _, Or.inr ⟨content, heA⟩, ?_⟩, _, Or.inr ⟨content2, ev_of_run (ua := ua) hrj⟩, h1, h2⟩))))⟩))
          intro a' c'' sz'' o'' l'' k'' p'' d'' shp'' ly'' haa' hai'
          refine ⟨fun heq' => ?_, fun content heq' => ?_⟩
          · have ha'l : a' < run.length := (reading_at heq').1
            have heq'' : (readRun (State.empty dom dR) [] run)[a']? =
                some (.alloc c'' cap.loc sz'' cap.gen o'' l'' k'' p'' d'' ly'' shp'') := heq'
            have hstep := reading_at_step (s₀ := State.empty dom dR) (List.getElem?_eq_getElem ha'l)
            rw [heq''] at hstep
            have hinj := Option.some.inj hstep
            cases hr : run[a'] with
            | alloc cₐ bₐ szₐ lb kd pp du lay ex shpₐ =>
              rw [hr] at hinj
              simp only [readStep] at hinj
              injection hinj with hcc hbb hss _ _ _ _ _ _ _ _
              exact hno a' haa' hai' sz'' (by rw [List.getElem?_eq_getElem ha'l, hr, hbb, hss]; rfl)
            | _ =>
              rw [hr] at hinj
              simp only [readStep] at hinj
              cases hinj
          · have ha'l : a' < run.length := (reading_at heq').1
            have heq'' : (readRun (State.empty dom dR) [] run)[a']? =
                some (.allocFresh c'' cap.loc sz'' cap.gen o'' l'' k'' p'' d'' ly'' shp'' content) := heq'
            have hstep := reading_at_step (s₀ := State.empty dom dR) (List.getElem?_eq_getElem ha'l)
            rw [heq''] at hstep
            have hinj := Option.some.inj hstep
            cases hr : run[a'] with
            | allocFresh cₐ bₐ szₐ lb kd pp du lay ex shpₐ cvₐ =>
              rw [hr] at hinj
              simp only [readStep] at hinj
              injection hinj with hcc hbb hss _ _ _ _ _ _ _ _ _
              exact hno a' haa' hai' sz'' (by rw [List.getElem?_eq_getElem ha'l, hr, hbb, hss]; rfl)
            | _ =>
              rw [hr] at hinj
              simp only [readStep] at hinj
              cases hinj
        | _ => cases hJ
    | _ => cases ha

end Gabbro.Core.AB
