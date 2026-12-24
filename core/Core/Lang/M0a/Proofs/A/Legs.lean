module

public import Core.Lang.M0a.Proofs.A.Life
public import Core.Trusted.Goal.Legs2
public import Core.Trusted.Proofs.Ref.Independent.Extra

/-
  The guarantees of machine A, one lemma each, for every run whose steps are those of the stage. Race freedom and the
  memory limit come in as premises; they are proved from more than single steps.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

/-- What the declarations of a text of the stage say, as far as the guarantees of A read them. -/
structure Meek (decl : Decl) (cs qs : List Nat) (lim : Nat) : Prop where
  main : decl.outside 0 = false
  budget : ∀ d, decl.budget d = none
  hold : ∀ l, decl.holdLimit l = none
  recover : ∀ w, decl.recover w = true
  limit : ∀ d n, decl.memLimit d = some n → d = 0 ∧ n = lim
  protocol : ∀ c, decl.protocol c = none
  channel : ∀ n, n ∈ cs ∨ n ∈ qs → (decl.channel n).isSome = true
  reach : ∀ c r, decl.reach c = some r → decl.outside c = false ∧ r = (cs, qs)
  device : ∀ c, decl.device c = false

theorem Meek.recoverFrom {decl : Decl} {cs qs : List Nat} {lim : Nat} (h : Meek decl cs qs lim) (img : Nat → Nat) :
    Meek (decl.recoverFrom img) cs qs lim :=
  ⟨h.main, h.budget, h.hold, fun w => by
    show (!decl.recover img || decl.recover w) = true
    rw [h.recover w, Bool.or_true], h.limit, h.protocol, h.channel, h.reach, h.device⟩

section steps

variable {decl : Decl} {cs qs : List Nat} {lim : Nat} {hw : Hw} {s : State} {r : Step}

theorem flows_zero (b : Nat) : Flows 0 b := Nat.zero_and b

theorem Mild.safe (h : Tidy decl.outside s) (hm : Mild decl.outside cs qs s r) : memorySafeAt s r := by
  cases r with
  | alloc c b n lb kd pu d ly ex sh =>
    obtain ⟨h1, h2, h3, h4, _, _, rfl, h5, _⟩ := hm
    refine ⟨h1, h2, nofun, h3, h4, fun o ty w ho hl => ?_, fun b n hd => ?_⟩
    · rw [h5 o ho] at hl
      cases hl
      exact ⟨Nat.one_pos, ho⟩
    · rw [h.region] at hd
      cases hd
  | access c via ev a d =>
    obtain ⟨h1, ⟨x, h2, h3, h4⟩, h5, h6, h7, _, _, _, ⟨hp, _, hq⟩, _⟩ := hm
    have hx := h.cell _ _ h2
    have ho : ev.loc - via.loc < x.size := Nat.sub_lt_left_of_lt_add h3 h4
    refine ⟨h1, Nat.lt_of_lt_of_le h4 hx.fits, x, h2, h3, h4, fun h => h.elim h5 fun h => (by rw [hq] at h; cases h),
        ?_, fun _ => hx.exec, by rw [h7]; exact ho, ?_⟩
    · rw [h6, h7]
      exact hx.slot _ ho
    · rw [h.aliases]
      exact ⟨fun _ _ _ h => (by cases h), hp ▸ Bytes.ok_whole⟩
  | free c via d sh => exact .inl ⟨hm.2.1, .inl hm.2.2.1⟩
  | grant => exact hm.1
  | share => exact hm.1
  | spawn | spawnFail | join | mark | require | send | ask | endCtx | clause | recv | allocFail | tick | touch |
      flushDev | writeBack | lockAcquire | lockWait | lockRelease
    | spec | noise | clockJump | crash => trivial
  | _ => exact hm.elim

theorem Mild.toctou (hm : Mild decl.outside cs qs s r) : toctouFreeAt s r := by
  cases r with
  | access c via ev a d => obtain ⟨_, _, _, _, _, _, rfl, _⟩ := hm; trivial
  | send c m ch rel a => obtain ⟨_, _, _, rfl, _⟩ := hm; trivial
  | grant c d cap a sh => obtain ⟨_, rfl, _⟩ := hm; trivial
  | _ => trivial

theorem Mild.up (chan : Nat → Nat) (hm : Mild decl.outside cs qs s r) : noDownFlowAt chan s r := by
  cases r with
  | access c via ev a d =>
    intro _
    rw [show ev.label = 0 from hm.2.2.2.2.2.1]
    exact flows_zero _
  | send c m ch rel a =>
    show Flows m.label _
    rw [show m.label = 0 from hm.2.1]
    exact flows_zero _
  | devWrite => exact hm.elim
  | _ => trivial

theorem Mild.crypto (h : Tidy decl.outside s) (hm : Mild decl.outside cs qs s r) : cryptoHygienicAt s r := by
  cases r with
  | access c via ev a d =>
    intro x hx
    rcases (h.cell _ _ hx).kind with h | h <;> rw [h] <;> exact nofun
  | crypto | wrap | ctEq | restore | fork => exact hm.elim
  | _ => trivial

theorem Mild.erased (h : Tidy decl.outside s) (hm : Mild decl.outside cs qs s r) : erasureAt decl.outside s r := by
  cases r with
  | free c via d sh =>
    refine ⟨fun x hx _ hl => ?_, fun w hw' => ?_⟩
    · rw [(h.cell _ _ hx).label] at hl
      exact absurd hl (Nat.lt_irrefl 0)
    · rw [h.secrets] at hw'
      cases hw'
  | switchDomain | quarantine | revoke => exact hm.elim
  | _ => trivial

theorem Mild.confined (hm : Mild decl.outside cs qs s r) : confinementAt s r := by
  cases r with
  | grant => exact hm.1
  | share => exact hm.1
  | spawn => exact hm.1
  | join => exact hm
  | preempt => exact hm.elim
  | _ => trivial

theorem Mild.locked (hm : Mild decl.outside cs qs s r) : lockDisciplineAt s r := by
  cases r with
  | lockAcquire | lockWait | lockRelease => exact hm.2
  | _ => trivial

theorem Mild.asked (hm : Mild decl.outside cs qs s r) : askProvenanceAt s r := by
  cases r with
  | ask c q =>
    show s.askedBy.count (c, q) ≤ _
    rw [List.count_eq_zero_of_not_mem hm.2.2]
    exact Nat.zero_le _
  | access c via ev a d => obtain ⟨_, _, _, _, _, _, rfl, _⟩ := hm; trivial
  | send c m ch rel a => obtain ⟨_, _, _, rfl, _⟩ := hm; trivial
  | grant c d cap a sh => obtain ⟨_, rfl, _⟩ := hm; trivial
  | crypto => exact hm.elim
  | _ => trivial

theorem Mild.timed (d : Option Nat) (hm : Mild decl.outside cs qs s r) : ctEqDurAt d s r := by
  cases r with
  | ctEq => exact hm.elim
  | _ => trivial

theorem Mild.required (hm : Mild decl.outside cs qs s r) : requiredAt s r := by
  cases r with
  | require => exact hm
  | _ => trivial

theorem Mild.crashed (hd : ∀ w, decl.recover w = true) (at8 : Bool) : crashConsistentAt decl at8 s r := by
  cases at8 <;> cases r <;> first | exact trivial | exact fun img _ => hd img

theorem Mild.clauses (hm : Mild decl.outside cs qs s r) : clausesHoldAt s r := by
  cases r with
  | clause => exact hm
  | _ => trivial

theorem Mild.bounded (hd : Meek decl cs qs lim) (hm : Mild decl.outside cs qs s r) (hl : LiveWithin (r.apply s) 0 lim) :
    boundsMetAt decl s r := by
  refine ⟨fun d n h => ?_, fun l n c k h => ?_, fun c d sh h => ?_⟩
  · obtain ⟨rfl, rfl⟩ := hd.limit d n h
    exact hl
  · rw [hd.hold] at h
    cases h
  · rw [h] at hm
    exact hm.elim

theorem Mild.faithful (hm : Mild decl.outside cs qs s r) : faithfulAt s r := by
  cases r with
  | access => exact hm.2.2.2.2.2.2.2.1
  | devWrite => exact hm.elim
  | _ => trivial

theorem not_outside {c : Ctx} (h1 : decl.outside c = true) (h2 : decl.outside c = false) : False := by
  rw [h1] at h2
  cases h2

/-- A handle a context of the program passes on goes to a context of the program that runs. -/
theorem Mild.cleared (hd : ∀ c, decl.device c = false) (h : Tidy decl.outside s) (hm : Mild decl.outside cs qs s r) :
    outsideClearAt decl hw s r := by
  have in_ : ∀ {d : Ctx}, decl.outside d = false → ∀ cap, MayReach decl hw s d cap := fun ho _ hd' =>
    (hd'.elim (not_outside · ho) fun h => absurd ((hd _).symm.trans h) Bool.false_ne_true).elim
  cases r with
  | grant c d cap a sh =>
    intro hc
    obtain ⟨⟨_, x, h1, h2, h3⟩, _, _, h4 | ⟨_, _, rfl, _, h4⟩⟩ := hm
    · exact (not_outside h4.1 hc).elim
    · refine ⟨in_ h.own cap, fun _ _ => ⟨h.main, ?_⟩⟩
      rw [h3] at h4
      have := h.maker _ x h1 h2
      rw [h4] at this
      exact (this.resolve_right fun ho => not_outside ho h.own).2
  | share c d cap sh =>
    intro hc
    obtain ⟨_, _, h4 | ⟨_, h4, h5, h6, _⟩⟩ := hm
    · exact (not_outside h4.1 hc).elim
    · exact ⟨in_ h4 cap, fun _ _ => ⟨h5, h6⟩⟩
  | spawn => exact hm.2.1
  | preempt => exact hm.elim
  | _ => trivial

theorem Mild.released (hm : Mild decl.outside cs qs s r) : releaseDeclaredAt decl s r := by
  cases r with
  | send c m ch rel a =>
    intro h
    rw [hm.2.2.1] at h
    cases h
  | _ => trivial

theorem Mild.reached (hd : Meek decl cs qs lim) (o : Ctx → Bool) (ho : ∀ c, decl.outside c = false → o c = false)
    (hm : Mild decl.outside cs qs s r)
    (hs : ∀ c c' d, r = .spawn c c' d → decl.reach c' = decl.reach c) :
    reachAt { decl with outside := o } s r := by
  cases r with
  | send c m ch rel a =>
    refine ⟨fun _ => hd.channel ch (.inl hm.2.2.2.2), fun r hr => ?_⟩
    obtain ⟨_, rfl⟩ := hd.reach c r hr
    exact hm.2.2.2.2
  | ask c q =>
    refine ⟨fun _ _ => hd.channel q (.inr hm.2.1), fun r hr => ?_⟩
    obtain ⟨_, rfl⟩ := hd.reach c r hr
    exact hm.2.1
  | grant c d cap a sh =>
    intro r hr
    rcases hm.2.2.2 with h | ⟨_, _, rfl, _⟩
    · exact (not_outside h.1 (hd.reach c r hr).1).elim
    · exact ho 0 hd.main
  | share c d cap sh =>
    intro r hr
    rcases hm.2.2 with h | ⟨_, h, _⟩
    · exact (not_outside h.1 (hd.reach c r hr).1).elim
    · exact ho d h
  | spawn c c' d => exact fun r hr => ⟨r, (hs c c' d rfl).trans hr, fun _ => id, fun _ => id⟩
  | preempt => exact hm.elim
  | _ => trivial

theorem Mild.switched (h : Tidy decl.outside s) (hm : Mild decl.outside cs qs s r) : switchDeclaredAt decl s r := by
  cases r with
  | spawn => exact hm.2.2.trans (congrFun h.dom _).symm
  | switchDomain => exact hm.elim
  | _ => trivial

theorem Mild.scoped (h : Tidy decl.outside s) (hm : Mild decl.outside cs qs s r) (ho : decl.outside r.ctx = false)
    {cap : Cap} (hc : r.capUsed = some cap) :
    cap.loc ∈ s.sinceStart ∧ ∃ x, s.cells cap.loc = some x ∧ x.gen = cap.gen := by
  have use : ∀ {c}, Usable s c cap → cap.loc ∈ s.sinceStart ∧ ∃ x, s.cells cap.loc = some x ∧ x.gen = cap.gen :=
    fun ⟨_, x, h1, h2, h3⟩ => ⟨h.since _ x h1 h2, x, h1, h3.symm⟩
  cases r with
  | access => cases hc; exact use hm.1
  | free => cases hc; exact use hm.2.1
  | grant => cases hc; exact use hm.1
  | share => cases hc; exact use hm.1
  | alloc | spawn | spawnFail | join | mark | require | send | ask | endCtx | clause | recv | allocFail | tick | touch
      | flushDev | writeBack | lockAcquire | lockWait | lockRelease
    | spec | noise | clockJump | crash =>
    cases hc
  | _ => exact hm.elim

end steps

section runs

variable {decl : Decl} {cs qs : List Nat} {lim : Nat} {hw : Hw} {init : State} {run : Ref.Run}

/-- A step of a run of the stage, with the state before it. -/
theorem Mildly.all (h : Mildly decl.outside cs qs init run) {P : State → Step → Prop}
    (hp : ∀ s r, Tidy decl.outside s → Mild decl.outside cs qs s r → P s r) : AllSteps init run P :=
  fun k r hk => hp _ r (h.at_ k) (h.steps k r hk)

theorem Mildly.never (h : Mildly decl.outside cs qs init run) {k : Nat} {r : Step}
    (hr : ∀ s, ¬ Mild decl.outside cs qs s r) :
    run[k]? ≠ some r := fun hk => hr _ (h.steps k r hk)

theorem Mildly.leakFree (h : Mildly decl.outside cs qs init run) : LeakFree init run := by
  intro k r hk
  have hm := h.steps k r hk
  have ht := h.at_ k
  cases r with
  | endCtx c sh =>
    obtain ⟨h2, h1, _, h3, h4, h5⟩ := hm
    refine ⟨fun cap ho x hx hg hs hl => h1 _ x hx hl ?_, h3, h4⟩
    obtain ⟨cap', g1, g2, g3⟩ := h.owed ho
    have g4 := h5 cap' g1
    rw [g2, g3] at g4
    rw [← hg]
    exact g4.resolve_right fun g4 => absurd (g4.symm.trans (ht.hired _ hs.1)) nofun
  | switchDomain | preempt => exact hm.elim
  | _ => trivial

theorem Mildly.guarantees (hd : Meek decl cs qs lim) (h : Mildly decl.outside cs qs init run)
    (hl : AllSteps init run fun s r => LiveWithin (r.apply s) 0 lim) (hr : RaceFree init run)
    (hq : RequiredOrdered run) :
    RunGuarantees decl init run hw where
  memorySafe := h.all fun _ _ => Mild.safe
  toctouFree := h.all fun _ _ _ => Mild.toctou
  leakFree := h.leakFree
  noDownFlow := h.all fun _ _ _ => Mild.up _
  cryptoHygienic := ⟨h.all fun _ _ => Mild.crypto, fun _ _ _ _ _ _ _ _ _ _ hw' => absurd hw' (h.never fun _ => id),
    fun _ _ _ _ _ _ _ _ _ _ hw' => absurd hw' (h.never fun _ => id),
    fun _ _ _ _ _ _ _ hw' => absurd hw' (h.never fun _ => id)⟩
  erasure := h.all fun _ _ => Mild.erased
  confinement := h.all fun _ _ _ => Mild.confined
  lockDiscipline := h.all fun _ _ _ => Mild.locked
  askProvenance := h.all fun _ _ _ => Mild.asked
  constTime := h.all fun _ _ _ => Mild.timed _
  raceFree := hr
  budgetsMet d b hb := by rw [hd.budget] at hb; cases hb
  required := ⟨h.all fun _ _ _ => Mild.required, hq⟩
  crashConsistent := h.all fun _ _ _ _ => Mild.crashed hd.recover _
  crashImages _ _ img _ := hd.recover img
  clausesHold := h.all fun _ _ _ => Mild.clauses
  boundsMet k r hk := (h.steps k r hk).bounded hd (hl k r hk)
  faithful _ := h.all fun _ _ _ => Mild.faithful
  outsideCleared := h.all fun _ _ => Mild.cleared hd.device

theorem Mildly.disjoint (h : Mildly decl.outside cs qs init run) : DisjointRun init run :=
  ⟨fun n _ b x hx => ⟨((h.at_ n).cell b x hx).pos, ((h.at_ n).cell b x hx).fits⟩,
    fun n _ b b' x y hx hy hne h1 h2 => (h.at_ n).apart b b' x y hx hy h1 h2 hne⟩

theorem Mildly.typed (h : Mildly decl.outside cs qs init run) : TypedRun init run := by
  refine h.all fun s r ht hm => ?_
  cases r with
  | access c via ev a d =>
    obtain ⟨_, _, x, h1, h2, h3, _, h4, h5, h6, h7⟩ := hm.safe ht
    exact ⟨x, h1, h2, h4, h5, by rw [hm.2.2.2.2.1]; exact Nat.one_pos, h6, h7⟩
  | free => exact .inl hm.2.2.1
  | erase | devWrite | undRegRead | aliasPage | physObsCF | hwFlip => exact hm.elim
  | _ => trivial

theorem Mildly.extra (h : Mildly decl.outside cs qs init run) : RunGuaranteesExtra init run where
  disjoint := h.disjoint
  lockExclusive := lockExclusive_of_discipline (h.all fun _ _ _ => Mild.locked) fun _ hr => by
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hr
    exact h.steps k _ hk
  typed := h.typed
  askOnce := askOnce_of_provenance (h.all fun _ _ _ => Mild.asked)
  spawnOnce := spawnOnce_of_confinement (h.all fun _ _ _ => Mild.confined)
  storesWithinLabel := stores_of_noDownFlow (chan := fun _ => 0) (h.all fun _ _ _ => Mild.up _)
  sharesConfined := shares_of_confinement (h.all fun _ _ _ => Mild.confined)
  readsFromReal := reads_of_faithful (h.all fun _ _ _ => Mild.faithful)

theorem Mildly.releases (h : Mildly decl.outside cs qs init run) : ReleasesDeclared decl init run := by
  refine ⟨h.all fun _ _ _ => Mild.released, fun c i j _ => ?_⟩
  rw [List.countP_eq_zero.mpr fun k _ hk => ?_]
  · exact Nat.zero_le _
  · obtain ⟨_, hk⟩ := Bool.and_eq_true_iff.mp hk
    obtain ⟨r, hr, ht⟩ := (Option.any_eq_true ..).mp hk
    have hm := h.steps k r hr
    cases r with
    | ctEq => exact hm
    | _ => cases ht

theorem Mildly.protocols (hd : Meek decl cs qs lim) : Axiomatic.ProtocolsKept decl.protocol run := fun ch ts h => by
  rw [hd.protocol] at h
  cases h

/-- No context of the program takes a word of a device, and no text of the stage declares one. -/
theorem Mildly.registers (h : Mildly decl.outside cs qs init run) {device : Ctx → Bool} (hd : ∀ c, device c = false) :
    RegistersKept device decl.outside init run := by
  intro k r hk
  have hm := h.steps k r hk
  cases r with
  | access c via ev a d =>
    refine ⟨fun h => absurd ((hd c).symm.trans h) Bool.false_ne_true, fun _ ho hr => ?_⟩
    rcases hm.2.2.2.2.2.2.2.2.2 with h1 | h1
    · have h2 := hm.2.2.2.2.2.2.2.2.1.2
      rcases hr with hr | hr
      · exact absurd hr (h2.1 h1.1)
      · rw [h2.2] at hr
        cases hr
    · exact absurd (ho.symm.trans h1.1) Bool.false_ne_true
  | _ => trivial

theorem Mildly.reaches (hd : Meek decl cs qs lim) (o : Ctx → Bool)
    (ho : ∀ c, decl.outside c = false → o c = false) (h : Mildly decl.outside cs qs init run)
    (hs : ∀ (k c c' d : Nat), run[k]? = some (.spawn c c' d) → decl.reach c' = decl.reach c) :
    ReachKept { decl with outside := o } init run := fun k _ hr => (h.steps k _ hr).reached hd o ho fun c c' d he =>
      hs k c c' d (he ▸ hr)

theorem Mildly.scoped (h : Mildly decl.outside cs qs init run) : CrashScoped none decl.outside init run :=
  h.all fun _ _ ht hm => ⟨fun ho _ => hm.scoped ht ho, fun _ _ _ _ _ h => by cases h⟩

theorem Mildly.switches (h : Mildly decl.outside cs qs init run) : SwitchesDeclared decl init run :=
  h.all fun _ _ => Mild.switched

end runs

end Gabbro.Core.Lang.M0a
