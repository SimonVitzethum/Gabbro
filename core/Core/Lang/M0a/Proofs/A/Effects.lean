module

public import Core.Lang.M0a.Proofs.Front.Held
public import Core.Lang.M0a.Proofs.A.Shadow.Current
public import Core.Lang.M0a.Proofs.A.Model
public import Core.Lang.M0a.Proofs.A.Sites

/-
  The effects of a run of an accepted text are those its text names, each at its line; and with the flow and the answer
  leg the three legs of the goal about effects on machine A.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

section text

variable {h : List HLine} {k : KCode}

theorem progLines_core (hh : h ≠ []) (k : KCode) : progLinesOf (coreText h k) = k.lines.map KLine.text := by
  show (rawLines (coreText h k)).dropWhile headerLine = _
  rw [rawLines_core hh, dropWhile_core]

theorem sitesOf_core (hh : h ≠ []) (k : KCode) : sitesOf (coreText h k) =
    k.lines.flatMap fun l => lineSites l.text := by
  rw [sitesOf, progLines_core hh, List.flatMap_map]

/-- The site of line `m` of the tree. -/
theorem siteOfText_core (hh : h ≠ []) (k : KCode) {m : Nat} {l : KLine} (hl : k.lines[m]? = some l) :
    siteOfText (coreText h k) (h.length + m) = if (lineSites l.text).isEmpty then none else
      some ((k.lines.take m).flatMap fun l => lineSites l.text).length := by
  have hn : (splitCharsAll (· == '\n') (stripText 0 (coreText h k).toList)).length = h.length + k.lines.length := by
    show (rawLines (coreText h k)).length = _
    rw [rawLines_core hh, coreLines, List.length_append, List.length_map, List.length_map]
  rw [siteOfText]
  rw [hn, progLines_core hh, List.length_map, Nat.add_sub_cancel, if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _)),
    Nat.add_sub_cancel_left, List.getElem?_map, hl, ← List.map_take, List.flatMap_map]
  rfl

variable {ρ : Nat → Reg} {t : Reg}

/-- The number and the instruction of a place of a tree with a line. -/
theorem place_line {j a q n : Nat} {i : Instr} (hq : (k.instrs ρ t j a)[q]? = some (i, some n)) :
    ∃ m b, n = j + m ∧ k.lines[m]? = some (.atom b) ∧ i = b.instr ρ := by
  refine tagged_mem (x := (i, n)) ?_
  rw [← instrs_tagged t k j a]
  exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hq, rfl⟩

theorem line_place {j a m : Nat} {b : Atom} (hl : k.lines[m]? = some (.atom b)) :
    ∃ q : Nat, (k.instrs ρ t j a)[q]? = some (b.instr ρ, some (j + m)) := by
  have h := tagged_get (ρ := ρ) (j := j) hl
  rw [← instrs_tagged t k j a] at h
  obtain ⟨⟨i, o⟩, h1, h2⟩ := List.mem_filterMap.mp h
  obtain ⟨n, h3, h4⟩ := Option.map_eq_some_iff.mp h2
  cases h4
  obtain ⟨q, h5⟩ := List.mem_iff_getElem?.mp h1
  have h3 : o = some (j + m) := h3
  subst h3
  exact ⟨q, h5⟩

/-- A line has one place. -/
theorem place_one {j a q q' n : Nat} {i i' : Instr} (h1 : (k.instrs ρ t j a)[q]? = some (i, some n))
    (h2 : (k.instrs ρ t j a)[q']? = some (i', some n)) : q = q' := by
  have hs := tagged_sorted (ρ := ρ) k.lines j
  rw [← instrs_tagged t k j a, List.pairwise_filterMap] at hs
  have hs := List.pairwise_iff_getElem.mp hs
  have lt : ∀ {q q' : Nat} {i i' : Instr}, (k.instrs ρ t j a)[q]? = some (i, some n) →
      (k.instrs ρ t j a)[q']? = some (i', some n) → ¬ q < q' := fun {q q' i i'} h1 h2 hlt => by
    obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.mp h1
    obtain ⟨h5, h6⟩ := List.getElem?_eq_some_iff.mp h2
    exact Nat.lt_irrefl n (hs q q' h3 h5 hlt (i, n) (by rw [h4]; rfl) (i', n) (by rw [h6]; rfl))
  exact Nat.le_antisymm (Nat.not_lt.mp (lt h2 h1)) (Nat.not_lt.mp (lt h1 h2))

theorem sites_atom (b : Atom) : lineSites (KLine.atom b).text = ((Instr.names (b.instr ρ)).map fun e => [e]).toList :=
  lineSites_form _

/-- What the instruction at an address names is the site of its address. -/
theorem site_core (hh : h ≠ []) (k : KCode) {pc : Nat} {i : Instr}
    (hi : (elaborateText (coreText h k)).instr pc = some i) :
    (siteOfAddr (coreText h k) pc = none ∧ Instr.names i = none) ∨ ∃ m e, (sitesOf (coreText h k))[
      ((k.lines.take m).flatMap fun l => lineSites l.text).length]? = some [e] ∧ Instr.names i = some e ∧
        siteOfAddr (coreText h k) pc = some ((k.lines.take m).flatMap fun l => lineSites l.text).length := by
  rw [instr_core hh] at hi
  rw [siteOfAddr, lineOfAddr_core hh]
  split at hi
  · cases hi
  · rename_i hp
    rw [if_neg hp]
    obtain ⟨⟨i', o⟩, h1, h2⟩ := Option.map_eq_some_iff.mp hi
    cases h2
    rw [h1, Option.bind_some]
    cases o with
    | none => exact .inl ⟨rfl, names_silent (instrs_silent _ k _ _ _ (List.mem_of_getElem? h1) rfl)⟩
    | some n =>
      obtain ⟨m, b, rfl, h3, rfl⟩ := place_line h1
      show (siteOfText _ _ = none ∧ _) ∨ ∃ m e, _ ∧ _ ∧ siteOfText _ _ = _
      rw [siteOfText_core hh k h3]
      have h4 := sites_atom (ρ := wordReg (coreText h k)) b
      cases h5 : Instr.names (b.instr (wordReg (coreText h k))) with
      | none =>
        rw [h5] at h4
        exact .inl ⟨by rw [h4]; rfl, rfl⟩
      | some e =>
        rw [h5] at h4
        refine .inr ⟨m, e, ?_, rfl, by rw [h4]; rfl⟩
        rw [sitesOf_core hh]
        exact count_get h3 h4

/-- The place and the line of an address with a site. -/
theorem site_place (hh : h ≠ []) (k : KCode) {pc s : Nat} (hs : siteOfAddr (coreText h k) pc = some s) :
    ∃ q m b e, pc = h.length + q ∧ k.lines[m]? = some (.atom b) ∧ lineSites (KLine.atom b).text = [e] ∧
      s = ((k.lines.take m).flatMap fun l => lineSites l.text).length ∧
        (k.instrs (wordReg (coreText h k)) (tempBase (coreText h k)) h.length h.length)[q]? =
          some (b.instr (wordReg (coreText h k)), some (h.length + m)) := by
  rw [siteOfAddr, lineOfAddr_core hh] at hs
  split at hs
  · cases hs
  · rename_i hp
    obtain ⟨n, h1, h2⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨⟨i, o⟩, h3, h4⟩ := Option.bind_eq_some_iff.mp h1
    cases h4
    obtain ⟨m, b, rfl, h5, rfl⟩ := place_line h3
    rw [siteOfText_core hh k h5] at h2
    have h6 := sites_atom (ρ := wordReg (coreText h k)) b
    cases h7 : Instr.names (b.instr (wordReg (coreText h k))) with
    | none =>
      rw [h6, h7] at h2
      cases h2
    | some e =>
      rw [h7] at h6
      refine ⟨pc - h.length, m, b, [e], by omega, h5, h6, ?_, h3⟩
      rw [h6] at h2
      exact (Option.some.inj h2).symm

/-- Every site has one address. -/
theorem site_one (hh : h ≠ [])
    (k : KCode) : (∀ s, s < (sitesOf (coreText h k)).length → ∃ pc, siteOfAddr (coreText h k) pc = some s) ∧
    ∀ pc pc' s, siteOfAddr (coreText h k) pc = some s → siteOfAddr (coreText h k) pc' = some s → pc = pc' := by
  constructor
  · intro s hs
    rw [sitesOf_core hh] at hs
    have one : ∀ l : KLine, (lineSites l.text).length ≤ 1 := fun l => by
      rw [lineSites_form (ρ := id)]
      cases l with
      | atom b => cases b with
        | more x on =>
          rcases Extra.on_cases on with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ |
            ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
              <;> first | exact Nat.le_refl 1 | exact Nat.zero_le 1
        | allocS | free | send | ask | assert => exact Nat.le_refl 1
        | _ => exact Nat.zero_le 1
      | _ => exact Nat.zero_le 1
    obtain ⟨m, l, e, h1, h2, h3⟩ := count_all one hs
    cases l with
    | atom b =>
      obtain ⟨q, h4⟩ := line_place (ρ := wordReg (coreText h k)) (t := tempBase (coreText h k)) (j := h.length)
        (a := h.length) h1
      refine ⟨h.length + q, ?_⟩
      rw [siteOfAddr, lineOfAddr_core hh, if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left, h4]
      show siteOfText _ _ = _
      rw [siteOfText_core hh k h1, h2, ← h3]
      rfl
    | _ =>
      rw [lineSites_form (ρ := id)] at h2
      cases h2
  · intro pc pc' s h1 h2
    obtain ⟨q, m, b, e, rfl, h3, h4, h5, h6⟩ := site_place hh k h1
    obtain ⟨q', m', b', e', rfl, h3', h4', h5', h6'⟩ := site_place hh k h2
    have hm : m = m' := by
      rcases Nat.lt_trichotomy m m' with hl | hl | hl
      · have := count_lt (f := fun l : KLine => lineSites l.text) h3 h4 hl
        omega
      · exact hl
      · have := count_lt (f := fun l : KLine => lineSites l.text) h3' h4' hl
        omega
    subst hm
    rw [place_one h6 h6']

end text

variable {p : Prog} {hw : Hw} {u₀ : CSys}

/-- No text of the stage has a line for a point of the order: their numbers are for the proofs only. -/
theorem Prog.pointless {pc : Nat} {i : Instr} (h : (elaborateText p.text).instr pc = some i) :
    ∀ n, i ≠ .mark n ∧ i ≠ .require n := by
  refine Prog.text_all (Q := fun i => ∀ n, i ≠ .mark n ∧ i ≠ .require n)
    (fun h n => ⟨fun he => (by rw [he] at h; exact h), fun he => (by rw [he] at h; exact h)⟩) (fun {_ a} _ n => ?_)
    p.whole_held h
  cases a with
  | more x on => rcases Extra.on_cases on with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
      | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> exact ⟨nofun, nofun⟩
  | _ => exact ⟨nofun, nofun⟩

theorem exec_names {s : State} {c : Ctx} {l l' : Ctl} {i : Instr} {r : Option Step} {d : Nat} {tl : List (Ctx × Nat)}
    (hf : TeamForm i) (hn : ∀ n, i ≠ .mark n ∧ i ≠ .require n)
    (h : Exec hw s c l d tl i r l') : r.bind Step.effect = Instr.names i := by
  cases h with
  | mark n => exact ((hn n).1 rfl).elim
  | require n => exact ((hn n).2 rfl).elim
  | const | arith | jump | branchTaken | branchNext | load | store | send | ask | msgPayload | msgPresent | free |
  assert
    | allocS | allocSFail | allocSFresh | stop | take | spawn | spawnFail | join | lock | lockWait | unlock | share
    | pick | grant => rfl
  | _ => exact hf.elim

/-- The effect leg on A from every start of an accepted text. -/
theorem Starts.effects (hp : p.Ok) (hw' : Selected p.text hw) (h : Starts p hw u₀) (dev : Ctx → Bool) :
    EffectsFaithful (CStep (elaborateText p.text) (Decl.ofText p.text) hw) u₀ (sitesOf p.text)
      (siteOfAddr p.text) dev := by
  have hh : p.headLines ≠ [] := headLines_ne
  obtain ⟨h1, h2⟩ := site_one hh p.whole
  refine ⟨h1, h2, fun tr ht k c r b d cell w rd hk _ => ?_⟩
  have hl : k < tr.length := by
    obtain ⟨x, hx, _⟩ := Option.map_eq_some_iff.mp hk
    exact (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨⟨_, h3⟩, _⟩ := (h.rig hp hw').dim (hp.rig hw') (fun c _ => h.begins.at_ c) ht k (Nat.le_of_lt hl)
  obtain ⟨_, i, _, _, _, _, h4, h5, _, h6, _⟩ := h3.wrote (hp.rig hw') (ht.step_at hk)
  rw [exec_names h5 (Prog.pointless h4) h6]
  rcases site_core hh p.whole h4 with ⟨h7, h8⟩ | ⟨m, e, h7, h8, h9⟩
  · refine ⟨fun ef he => ?_, fun s es hs => ?_⟩
    · rw [h8] at he
      cases he
    · cases (h7.symm.trans hs)
  · refine ⟨fun ef he => ?_, fun s es hs he => ?_⟩
    · rw [h8] at he
      cases he
      exact ⟨_, _, h9, h7, List.mem_singleton.mpr rfl⟩
    · cases (h9.symm.trans hs)
      cases (h7.symm.trans he)
      exact ⟨e, h8, List.mem_singleton.mpr rfl⟩

section model

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (he : ∀ t, M.elaborate t = elaborateText t)
  (hs : M.siteOf = siteOfAddr)

include ha he

theorem model_starts {t : String} {hw : Hw} (h : M.accepts t = true) (hr : M.rowsHold t hw) :
    ∃ p : Prog, p.Accepted ∧ p.text = t ∧ M.code p.text = elaborateText p.text ∧ Selected p.text hw ∧
      Starts p hw (M.init p.text) ∧
      ∀ s ctl ua, AdmissibleStart s → s.dom = M.initDom p.text → s.durRegion = durableOfText p.text →
        AdmissibleCtl (M.code p.text) ctl → Starts p hw ⟨s, ctl, ua, []⟩ := by
  obtain ⟨p, hp, rfl, hc, hw'⟩ := accepted_text ha he h hr
  refine ⟨p, hp, rfl, hc, hw', ?_, fun s ctl ua h5 h6 h7 h8 => ?_⟩
  · rw [CodeModel.init, hc]
    exact hp.init hw
  · rw [hc] at h8
    exact hp.free hw h5 h6 h7 h8

/-- The answer leg on A, from the start of the text. -/
theorem aAnswers : ∀ p h, M.accepts p → M.rowsHold p h →
    AnswersCurrent (M.step p h) (M.code p) (M.init p) (M.decl p).outside := by
  intro t hw h1 h2
  obtain ⟨p, hp, rfl, hc, hw', h3, _⟩ := model_starts M ha he h1 h2
  have := h3.current hp.toOk hw'
  rw [CodeModel.step, hc]
  exact this

/-- The answer leg on A, from every free start. -/
theorem aAnswersFrom : ∀ p h, M.accepts p → M.rowsHold p h → ∀ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat),
    AdmissibleStart s → s.dom = M.initDom p → s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl →
      AnswersCurrent (M.step p h) (M.code p) ⟨s, ctl, ua, []⟩ (M.decl p).outside := by
  intro t hw h1 h2 s ctl ua h5 h6 h7 h8
  obtain ⟨p, hp, rfl, hc, hw', _, h3⟩ := model_starts M ha he h1 h2
  have := (h3 s ctl ua h5 h6 h7 h8).current hp.toOk hw'
  rw [CodeModel.step, hc]
  exact this

include hs

/-- The effect and the flow leg on A, from the start of the text. -/
theorem aEffects : ∀ p h, M.accepts p → M.rowsHold p h →
    EffectsFaithful (M.step p h) (M.init p) (sitesOf p) (M.siteOf p) (deviceCtx p) ∧
      FlowsKept (M.step p h) (M.code p) (M.decl p).level (M.decl p).channelLevel (M.init p) := by
  intro t hw h1 h2
  obtain ⟨p, hp, rfl, hc, hw', h3, _⟩ := model_starts M ha he h1 h2
  rw [CodeModel.step, hs]
  have h4 := h3.effects hp.toOk hw' (deviceCtx p.text)
  have h5 := h3.flows hp.toOk hw' (level := (M.decl p.text).level) (chan := (M.decl p.text).channelLevel)
  rw [hc]
  exact ⟨h4, h5⟩

/-- The effect and the flow leg on A, from every free start. -/
theorem aEffectsFrom : ∀ p h, M.accepts p → M.rowsHold p h → ∀ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat),
    AdmissibleStart s → s.dom = M.initDom p → s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl →
      EffectsFaithful (M.step p h) ⟨s, ctl, ua, []⟩ (sitesOf p) (M.siteOf p) (deviceCtx p) ∧
        FlowsKept (M.step p h) (M.code p) (M.decl p).level (M.decl p).channelLevel ⟨s, ctl, ua, []⟩ := by
  intro t hw h1 h2 s ctl ua h5 h6 h7 h8
  obtain ⟨p, hp, rfl, hc, hw', _, h3⟩ := model_starts M ha he h1 h2
  have h3 := h3 s ctl ua h5 h6 h7 h8
  rw [CodeModel.step, hs]
  have h4 := h3.effects hp.toOk hw' (deviceCtx p.text)
  have h5 := h3.flows hp.toOk hw' (level := (M.decl p.text).level) (chan := (M.decl p.text).channelLevel)
  rw [hc]
  exact ⟨h4, h5⟩

end model

end Gabbro.Core.Lang.M0a
