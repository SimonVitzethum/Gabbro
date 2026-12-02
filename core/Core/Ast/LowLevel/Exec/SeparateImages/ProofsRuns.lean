module

public import Core.Ast.LowLevel.Exec.SeparateImages.Proofs
public import Core.Ast.LowLevel.Accel.Dispatch.Proofs
public import Core.Ast.LowLevel.Exec.Image.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.SeparateImages

open Gabbro.Core.Text
open Gabbro.Core.Ast.LowLevel.ModuleLoad
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Ast.LowLevel.AccelRender
open Gabbro.Core.Katalog

/-- Revocation only removes aliases: a region without a writable alias keeps none. -/
theorem revokeAliases_preserves_none (s : ExecutableState) (region r : CodeRegion)
    (h : s.writableAlias r = none) : (s.revokeAliases region).writableAlias r = none := by
  simp only [ExecutableState.writableAlias, ExecutableState.revokeAliases] at h ⊢
  exact List.Sublist.find?_eq_none List.filter_sublist h

/-- Publication only adds authority: a region without a writable alias keeps none. -/
theorem commit_preserves_none (s : ExecutableState) (d : ExecutableDecision) (r : CodeRegion)
    (h : s.writableAlias r = none) : (s.commit d).writableAlias r = none := by
  cases d with
  | published _ _ => exact h
  | refusedWritableAlias _ => exact h
  | refusedRawBytes _ => exact h
  | refusedNoPublication _ => exact h

/-- A live slot names a module outside the retired set. -/
theorem slotLive_not_mem (slot : SepSlot) (retired : List Nat) (mod : Nat)
    (horig : slot.origin = some mod) (hlive : slotLive slot retired = true) :
    mod ∉ retired := by
  intro hmem
  have hcon : retired.contains mod = true := by
    simp only [List.contains_eq_mem, hmem, decide_true]
  simp only [slotLive, horig, hcon, Bool.not_true] at hlive
  cases hlive

/-- A published decision carries exactly the revoked region as executable authority with the
    row's execute-only choice and steps. -/
theorem makeExecutable_published_shape (s : ExecutableState) (region : CodeRegion)
    (producer : CodeProducer) (row : CodePublicationRow) (cores : Identifier)
    (auth : CodeAuthority) (pub : Publication)
    (h : s.makeExecutable (.produced producer region) row cores = .published auth pub) :
    auth = ⟨region, true, row.executeOnly⟩ ∧ pub = ⟨row, cores, row.steps⟩ := by
  simp only [ExecutableState.makeExecutable] at h
  cases hw : s.writableAlias region with
  | some _ =>
    simp only [hw] at h
    cases h
  | none =>
    simp only [hw] at h
    cases hpub : row.publishes with
    | false =>
      simp only [hpub, Bool.false_eq_true, reduceIte] at h
      cases h
    | true =>
      simp only [hpub, Bool.true_eq_false, reduceIte] at h
      cases h
      exact ⟨rfl, rfl⟩

/-- An admitted dispatch carries a slot without a writable alias. -/
theorem sepDispatchChecks_clean : ∀ dispatch slots argSigs exec retired device code args slot,
    sepDispatchChecks dispatch slots argSigs exec retired device code args = true →
    slotOf slots code = some slot → exec.writableAlias slot.region = none := by
  intro dispatch slots argSigs exec retired device code args slot h hslot
  simp only [sepDispatchChecks, Bool.and_eq_true] at h
  obtain ⟨_, hrest⟩ := h
  cases hslot2 : slotOf slots code with
  | none =>
    simp only [hslot2] at hrest
    cases hrest
  | some slot2 =>
    simp only [hslot2] at hrest
    rw [hslot] at hslot2
    cases hslot2
    cases harg : argSigOf argSigs args with
    | none =>
      simp only [harg] at hrest
      cases hrest
    | some _ =>
      cases hcode : dispatch.codes[code]? with
      | none =>
        simp only [harg, hcode] at hrest
        cases hrest
      | some _ =>
        cases hargs : dispatch.argumentRecords[args]? with
        | none =>
          simp only [harg, hcode, hargs] at hrest
          cases hrest
        | some _ =>
          simp only [harg, hcode, hargs] at hrest
          obtain ⟨hrest4, hnoalias⟩ := Bool.and_eq_true_iff.mp hrest
          obtain ⟨hrest3, hlive⟩ := Bool.and_eq_true_iff.mp hrest4
          obtain ⟨hrest2, hsig⟩ := Bool.and_eq_true_iff.mp hrest3
          obtain ⟨_, _⟩ := Bool.and_eq_true_iff.mp hrest2
          exact of_decide_eq_true hnoalias

/-- No dispatch executes code whose region is still mapped writable. -/
theorem sepStep_dispatch_clean : ∀ m device code args fence m' out slot,
    sepStep m (.dispatch device code args fence) = some (m', out) →
    out = .dispatched → slotOf m.slots code = some slot →
    m.exec.writableAlias slot.region = none := by
  intro m device code args fence m' out slot hstep hout hslot
  simp only [sepStep, hslot] at hstep
  by_cases hchk : sepDispatchChecks m.dispatch m.slots m.argSigs m.exec m.retired
      device code args = true
  · simp only [hchk, Bool.not_true, Bool.true_eq_false, reduceIte] at hstep
    obtain ⟨hadm, _⟩ := Bool.and_eq_true_iff.mp hchk
    obtain ⟨_, _, hevEq⟩ :=
      evaluateLaunch_submitted m.dispatch device code args fence 0 hadm
    simp only [hevEq] at hstep
    cases hstep
    exact sepDispatchChecks_clean m.dispatch m.slots m.argSigs m.exec m.retired
      device code args slot hchk hslot
  · have hchk' : sepDispatchChecks m.dispatch m.slots m.argSigs m.exec m.retired
        device code args = false :=
      Bool.eq_false_iff.mpr hchk
    simp only [hchk', Bool.not_false, Bool.false_eq_true, reduceIte] at hstep
    have hpair := Option.some_inj.mp hstep
    have ho : out = .elseLaunch := (congrArg Prod.snd hpair).symm
    rw [ho] at hout
    cases hout

/-- After `unload` no slot of the old code is left behind. -/
theorem sepStep_unload_removes : ∀ m mod m' out code slot,
    sepStep m (.unload mod) = some (m', out) → out = .unloaded →
    slotOf m'.slots code = some slot → slot.origin ≠ some mod := by
  intro m mod m' out code slot hstep hout hslot
  simp only [sepStep] at hstep
  cases hret : retireReady m.modules mod m.pending with
  | false =>
    simp only [hret, Bool.not_false, Bool.false_eq_true, reduceIte] at hstep
    have hpair := Option.some_inj.mp hstep
    have ho : out = .busy := (congrArg Prod.snd hpair).symm
    rw [ho] at hout
    cases hout
  | true =>
    simp only [hret, Bool.not_true, Bool.true_eq_false, reduceIte] at hstep
    cases hlm : m.modules.unloadModule mod with
    | busy =>
      simp only [hlm] at hstep
      have hpair := Option.some_inj.mp hstep
      have ho : out = .busy := (congrArg Prod.snd hpair).symm
      rw [ho] at hout
      cases hout
    | unloaded _ =>
      simp only [hlm] at hstep
      cases hstep
      simp only [slotOf] at hslot
      have hmem := List.mem_of_find?_eq_some hslot
      simp only [List.mem_filter] at hmem
      exact bne_iff_ne.mp hmem.2

/-- A dispatch of a retired module is refused. -/
theorem sepStep_dispatch_refused_retired : ∀ m device code args fence m' out slot mod,
    sepStep m (.dispatch device code args fence) = some (m', out) →
    slotOf m.slots code = some slot → slot.origin = some mod → mod ∈ m.retired →
    out = .elseLaunch := by
  intro m device code args fence m' out slot mod hstep hslot horig hmem
  have hlive : slotLive slot m.retired = false := by
    have hcon : m.retired.contains mod = true := by
      simp only [List.contains_eq_mem, hmem, decide_true]
    simp only [slotLive, horig, hcon, Bool.not_true]
  have hchk : sepDispatchChecks m.dispatch m.slots m.argSigs m.exec m.retired
      device code args = false := by
    unfold sepDispatchChecks
    rw [hslot]
    cases harg : argSigOf m.argSigs args with
    | none => simp only [Bool.and_false]
    | some asig =>
      cases hcode : m.dispatch.codes[code]? with
      | none => simp only [Bool.and_false]
      | some codeValue =>
        cases hargs : m.dispatch.argumentRecords[args]? with
        | none => simp only [Bool.and_false]
        | some argsValue =>
          simp only [hlive, Bool.and_false, Bool.false_and]
  simp only [sepStep, hslot, hchk, Bool.not_false, Bool.false_eq_true, reduceIte] at hstep
  have hout : out = .elseLaunch := (congrArg Prod.snd (Option.some_inj.mp hstep)).symm
  exact hout

/-- Every step keeps the composition invariant: loaded code stays published executable, no
    slot keeps a writable alias, and no slot names a retired module. -/
theorem sepStep_preserves_checks : ∀ m step m' out, machineChecks m →
    sepStep m step = some (m', out) → machineChecks m' := by
  intro m step m' out hchecks hstep
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hchecks
  cases step with
  | load mod region image declared family space provided row cores slot =>
    simp only [sepStep] at hstep
    cases hforok : loadForOk m.exec row provided space region image declared family with
    | false =>
      simp only [hforok, Bool.not_false, reduceIte] at hstep
      have hm : m' = m := (congrArg Prod.fst (Option.some_inj.mp hstep)).symm
      subst hm
      exact ⟨hc1, hc2, hc3, hc4⟩
    | true =>
      simp only [hforok, Bool.not_true, reduceIte] at hstep
      cases hslotgate : decide (mod = m.modules.nextId) && decide (slot.origin = some mod) &&
          decide (slot.region = region) && slotLive slot m.retired with
      | false =>
        simp only [hslotgate, Bool.not_false, reduceIte] at hstep
        have hm : m' = m := (congrArg Prod.fst (Option.some_inj.mp hstep)).symm
        subst hm
        exact ⟨hc1, hc2, hc3, hc4⟩
      | true =>
        simp only [hslotgate, Bool.not_true, reduceIte] at hstep
        cases hlm : m.modules.loadModule region declared image true with
        | malformed =>
          simp only [hlm] at hstep
          have hm : m' = m := (congrArg Prod.fst (Option.some_inj.mp hstep)).symm
          subst hm
          exact ⟨hc1, hc2, hc3, hc4⟩
        | loaded mods _ =>
          simp only [hlm] at hstep
          cases hmk : (m.exec.revokeAliases region).makeExecutable
              (.produced (.loadedModule declared) region) row cores with
          | published auth pub =>
            simp only [hmk] at hstep
            cases hstep
            have hload := sepLoadFor m.exec row provided space region image declared
              family hforok
            obtain ⟨_, _, hfmt, hdesc, _, _, _⟩ := hload
            obtain ⟨h3, hlive⟩ := Bool.and_eq_true_iff.mp hslotgate
            obtain ⟨h2, hregion⟩ := Bool.and_eq_true_iff.mp h3
            obtain ⟨_, horigin⟩ := Bool.and_eq_true_iff.mp h2
            have hauth := makeExecutable_published_shape _ _ _ _ _ _ _ hmk
            have hregionEq : slot.region = region := of_decide_eq_true hregion
            have hrevokeNone : (m.exec.revokeAliases region).writableAlias region = none :=
              revoke_aliases m.exec region
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro mod' region' image' hmem
              simp only [List.mem_cons] at hmem
              rcases hmem with hmemEq | hmemRest
              · have h2 : region' = region :=
                  congrArg (fun t : Nat × CodeRegion × ModuleImage => t.2.1) hmemEq
                rw [h2]
                have hmemAuth : auth ∈ ((m.exec.revokeAliases region).commit
                    (.published auth pub)).authorities := by
                  have h1 : ((m.exec.revokeAliases region).commit
                      (.published auth pub)).authorities =
                      m.exec.authorities ++ [auth] := rfl
                  rw [h1]
                  exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
                refine ⟨auth, hmemAuth, ?_, ?_⟩ <;> (rw [hauth.1])
              · obtain ⟨auth0, hmem0, hreg0, hexe0⟩ := hc1 mod' region' image' hmemRest
                exact ⟨auth0, List.mem_append.mpr (Or.inl hmem0), hreg0, hexe0⟩
            · intro s hs
              simp only [List.mem_cons] at hs
              rcases hs with hseq | hsRest
              · rw [hseq, hregionEq]
                exact commit_preserves_none _ _ _ hrevokeNone
              · exact commit_preserves_none _ _ _
                  (revokeAliases_preserves_none _ _ _ (hc2 s hsRest))
            · intro mod' hmret s hs
              simp only [List.mem_cons] at hs
              rcases hs with hseq | hsRest
              · intro hcon
                rw [hseq] at hcon
                have horigEq : slot.origin = some mod :=
                  of_decide_eq_true horigin
                have heq : mod = mod' := Option.some_inj.mp (by rw [horigEq] at hcon; exact hcon)
                have hnotin := slotLive_not_mem slot m.retired mod horigEq hlive
                rw [heq] at hnotin
                exact hnotin hmret
              · exact hc3 mod' hmret s hsRest
            · intro mod' region' image' hmem
              simp only [List.mem_cons] at hmem
              rcases hmem with hmemEq | hmemRest
              · have h2 : region' = region :=
                  congrArg (fun t : Nat × CodeRegion × ModuleImage => t.2.1) hmemEq
                have h3 : image' = image :=
                  congrArg (fun t : Nat × CodeRegion × ModuleImage => t.2.2) hmemEq
                rw [h2, h3]
                exact hfmt
              · exact hc4 mod' region' image' hmemRest
          | refusedWritableAlias _ =>
            simp only [hmk] at hstep
            have hm : m' = m := (congrArg Prod.fst (Option.some_inj.mp hstep)).symm
            subst hm
            exact ⟨hc1, hc2, hc3, hc4⟩
          | refusedRawBytes _ =>
            simp only [hmk] at hstep
            have hm : m' = m := (congrArg Prod.fst (Option.some_inj.mp hstep)).symm
            subst hm
            exact ⟨hc1, hc2, hc3, hc4⟩
          | refusedNoPublication _ =>
            simp only [hmk] at hstep
            have hm : m' = m := (congrArg Prod.fst (Option.some_inj.mp hstep)).symm
            subst hm
            exact ⟨hc1, hc2, hc3, hc4⟩
  | dispatch device code args fence =>
    simp only [sepStep] at hstep
    cases hslot : slotOf m.slots code with
    | none =>
      simp only [hslot] at hstep
      have hm : m' = m := (congrArg Prod.fst (Option.some_inj.mp hstep)).symm
      subst hm
      exact ⟨hc1, hc2, hc3, hc4⟩
    | some _ =>
      by_cases hchk : sepDispatchChecks m.dispatch m.slots m.argSigs m.exec m.retired
          device code args = true
      · simp only [hslot, hchk, Bool.not_true, Bool.true_eq_false, reduceIte] at hstep
        obtain ⟨hadm, _⟩ := Bool.and_eq_true_iff.mp hchk
        obtain ⟨_, _, hevEq⟩ :=
          evaluateLaunch_submitted m.dispatch device code args fence 0 hadm
        simp only [hevEq] at hstep
        cases hstep
        exact ⟨fun a b c h => hc1 a b c h, fun s h => hc2 s h,
          fun a h s h2 => hc3 a h s h2, fun a b c h => hc4 a b c h⟩
      · have hchk' : sepDispatchChecks m.dispatch m.slots m.argSigs m.exec m.retired
            device code args = false :=
          Bool.eq_false_iff.mpr hchk
        simp only [hslot, hchk', Bool.not_false, Bool.false_eq_true, reduceIte] at hstep
        have hm : m' = m := (congrArg Prod.fst (Option.some_inj.mp hstep)).symm
        subst hm
        exact ⟨hc1, hc2, hc3, hc4⟩
  | fenceDone device =>
    simp only [sepStep] at hstep
    cases hev : evaluateCompletion m.dispatch device 0 with
    | none =>
      simp only [hev] at hstep
      cases hstep
    | some pair =>
      cases pair with
      | mk dispatch' result =>
        cases result with
        | submitted entry =>
          simp only [hev] at hstep
          cases hstep
          exact ⟨fun a b c h => hc1 a b c h, fun s h => hc2 s h,
            fun a h s h2 => hc3 a h s h2, fun a b c h => hc4 a b c h⟩
        | completed entry =>
          simp only [hev] at hstep
          cases hstep
          exact ⟨fun a b c h => hc1 a b c h, fun s h => hc2 s h,
            fun a h s h2 => hc3 a h s h2, fun a b c h => hc4 a b c h⟩
        | pending =>
          simp only [hev] at hstep
          cases hstep
          exact ⟨fun a b c h => hc1 a b c h, fun s h => hc2 s h,
            fun a h s h2 => hc3 a h s h2, fun a b c h => hc4 a b c h⟩
        | elseLaunch handler =>
          simp only [hev] at hstep
          cases hstep
          exact ⟨fun a b c h => hc1 a b c h, fun s h => hc2 s h,
            fun a h s h2 => hc3 a h s h2, fun a b c h => hc4 a b c h⟩
        | elseCompletion handler =>
          simp only [hev] at hstep
          cases hstep
          exact ⟨fun a b c h => hc1 a b c h, fun s h => hc2 s h,
            fun a h s h2 => hc3 a h s h2, fun a b c h => hc4 a b c h⟩
  | beginGrace _ _ =>
    simp only [sepStep] at hstep
    cases hstep
    exact ⟨fun a b c h => hc1 a b c h, fun s h => hc2 s h,
      fun a h s h2 => hc3 a h s h2, fun a b c h => hc4 a b c h⟩
  | release _ =>
    simp only [sepStep] at hstep
    cases hstep
    exact ⟨fun a b c h => hc1 a b c h, fun s h => hc2 s h,
      fun a h s h2 => hc3 a h s h2, fun a b c h => hc4 a b c h⟩
  | quiesce _ _ =>
    simp only [sepStep] at hstep
    cases hstep
    exact ⟨fun a b c h => hc1 a b c h, fun s h => hc2 s h,
      fun a h s h2 => hc3 a h s h2, fun a b c h => hc4 a b c h⟩
  | unload mod =>
    simp only [sepStep] at hstep
    cases hret : retireReady m.modules mod m.pending with
    | false =>
      simp only [hret, Bool.not_false, reduceIte] at hstep
      have hm : m' = m := (congrArg Prod.fst (Option.some_inj.mp hstep)).symm
      subst hm
      exact ⟨hc1, hc2, hc3, hc4⟩
    | true =>
      simp only [hret, Bool.not_true, reduceIte] at hstep
      have hcan : m.modules.canRetire mod = true := (sepRetire _ _ _ hret).1
      cases hmod : m.modules.module mod with
      | none =>
        simp only [ModuleState.canRetire, hmod, Option.isSome_none,
          Bool.false_and] at hcan
        cases hcan
      | some loaded =>
        have hlm := unloadModule_unloaded _ _ _ hmod hcan
        simp only [hlm] at hstep
        cases hstep
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro mod' region' image' hmem
          simp only [List.mem_filter] at hmem
          exact hc1 mod' region' image' hmem.1
        · intro s hs
          simp only [List.mem_filter] at hs
          exact hc2 s hs.1
        · intro mod' hmret s hs
          simp only [List.mem_cons, List.mem_filter] at hmret hs ⊢
          rcases hmret with rfl | hmret
          · obtain ⟨_, hpred⟩ := hs
            exact bne_iff_ne.mp hpred
          · exact hc3 mod' hmret s hs.1
        · intro mod' region' image' hmem
          simp only [List.mem_filter] at hmem
          exact hc4 mod' region' image' hmem.1
  | update mod region image declared row cores slot =>
    simp only [sepStep] at hstep
    cases hok : updateOk m.modules mod m.pending region image declared row slot
        m.retired with
    | false =>
      simp only [hok, Bool.not_false, reduceIte] at hstep
      have hm : m' = m := (congrArg Prod.fst (Option.some_inj.mp hstep)).symm
      subst hm
      exact ⟨hc1, hc2, hc3, hc4⟩
    | true =>
      simp only [hok, Bool.not_true, reduceIte] at hstep
      have hupd := sepUpdateOk _ _ _ _ _ _ _ _ _ hok
      obtain ⟨hretire, hfmt, hdesc, _, horigin, hregion, hlive⟩ := hupd
      have hcan : m.modules.canRetire mod = true := (sepRetire _ _ _ hretire).1
      have hdescB : (image.descriptor.val == declared.val) = true := by
        simp only [hdesc, beq_self_eq_true]
      have hcond : (m.modules.canRetire mod && image.formatOk region &&
          image.descriptor.val == declared.val && true) = true := by
        simp only [hcan, hfmt, hdescB, Bool.true_and]
      cases hmod : m.modules.module mod with
      | none =>
        simp only [ModuleState.canRetire, hmod, Option.isSome_none,
          Bool.false_and] at hcan
        cases hcan
      | some old =>
        obtain ⟨mods, handles, hupdEq⟩ := updateModule_updated _ _ _ _ _ _ hmod hcond
        simp only [hupdEq] at hstep
        cases hmk : (m.exec.revokeAliases region).makeExecutable
            (.produced (.loadedModule declared) region) row cores with
        | published auth pub =>
          simp only [hmk] at hstep
          cases hstep
          have hauth := makeExecutable_published_shape _ _ _ _ _ _ _ hmk
          have hregionEq : slot.region = region := hregion
          have hrevokeNone : (m.exec.revokeAliases region).writableAlias region = none :=
            revoke_aliases m.exec region
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro mod' region' image' hmem
            simp only [List.mem_cons] at hmem
            rcases hmem with hmemEq | hmemRest
            · have h2 : region' = region :=
                congrArg (fun t : Nat × CodeRegion × ModuleImage => t.2.1) hmemEq
              rw [h2]
              have hmemAuth : auth ∈ ((m.exec.revokeAliases region).commit
                  (.published auth pub)).authorities := by
                have h1 : ((m.exec.revokeAliases region).commit
                    (.published auth pub)).authorities =
                    m.exec.authorities ++ [auth] := rfl
                rw [h1]
                exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
              refine ⟨auth, hmemAuth, ?_, ?_⟩ <;> (rw [hauth.1])
            · simp only [List.mem_filter] at hmemRest
              obtain ⟨auth0, hmem0, hreg0, hexe0⟩ := hc1 mod' region' image' hmemRest.1
              exact ⟨auth0, List.mem_append.mpr (Or.inl hmem0), hreg0, hexe0⟩
          · intro s hs
            simp only [List.mem_cons] at hs
            rcases hs with hseq | hsRest
            · rw [hseq, hregionEq]
              exact commit_preserves_none _ _ _ hrevokeNone
            · simp only [List.mem_filter] at hsRest
              exact commit_preserves_none _ _ _
                (revokeAliases_preserves_none _ _ _ (hc2 s hsRest.1))
          · intro mod' hmret s hs
            simp only [List.mem_cons] at hs
            cases hs with
            | inl hseq =>
              rw [hseq]
              cases horig : slot.origin with
              | none =>
                intro hcon
                cases hcon
              | some mod'' =>
                intro hcon
                have heq : mod'' = mod' := Option.some_inj.mp hcon
                have hnotin := slotLive_not_mem slot m.retired mod'' horig hlive
                rw [heq] at hnotin
                exact hnotin hmret
            | inr hs =>
              simp only [List.mem_filter] at hs
              exact hc3 mod' hmret s hs.1
          · intro mod' region' image' hmem
            simp only [List.mem_cons] at hmem
            rcases hmem with hmemEq | hmemRest
            · have h2 : region' = region :=
                congrArg (fun t : Nat × CodeRegion × ModuleImage => t.2.1) hmemEq
              have h3 : image' = image :=
                congrArg (fun t : Nat × CodeRegion × ModuleImage => t.2.2) hmemEq
                rw [h2, h3]
                exact hfmt
              · simp only [List.mem_filter] at hmemRest
                exact hc4 mod' region' image' hmemRest.1
        | refusedWritableAlias _ =>
          simp only [hmk] at hstep
          cases hstep
          exact ⟨hc1, hc2, hc3, hc4⟩
        | refusedRawBytes _ =>
          simp only [hmk] at hstep
          cases hstep
          exact ⟨hc1, hc2, hc3, hc4⟩
        | refusedNoPublication _ =>
          simp only [hmk] at hstep
          cases hstep
          exact ⟨hc1, hc2, hc3, hc4⟩

end Gabbro.Core.Ast.LowLevel.SeparateImages
