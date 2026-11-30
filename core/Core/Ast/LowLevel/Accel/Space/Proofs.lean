module

public import Core.Ast.LowLevel.Accel.Space.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelSpace

open Katalog

theorem accelSpace_print : AccelSpacePrintAussage := by
  intro form tree
  exact accelSpace_production_print tree

theorem accelSpace_elaborate : AccelSpaceElaborateAussage := by
  intro form tree scope op helab
  cases tree with
  | newSpace device tables elseHandler =>
      cases hd : scope.device device with
      | none =>
          simp only [elaborateAccelSpace, hd] at helab
          cases helab
      | some d =>
          cases hs : scope.space tables with
          | none =>
              simp only [elaborateAccelSpace, hd, hs] at helab
              cases helab
          | some s =>
              cases hh : scope.handler elseHandler with
              | none =>
                  simp only [elaborateAccelSpace, hd, hs, hh] at helab
                  cases helab
              | some h =>
                  simp only [elaborateAccelSpace, hd, hs, hh] at helab
                  cases helab
                  exact ⟨d, s, h, hd, hs, hh, rfl⟩
  | map space region right elseHandler =>
      cases hs : scope.space space with
      | none =>
          simp only [elaborateAccelSpace, hs] at helab
          cases helab
      | some s =>
          cases hr : scope.region region with
          | none =>
              simp only [elaborateAccelSpace, hs, hr] at helab
              cases helab
          | some r =>
              cases hh : scope.handler elseHandler with
              | none =>
                  simp only [elaborateAccelSpace, hs, hr, hh] at helab
                  cases helab
              | some h =>
                  simp only [elaborateAccelSpace, hs, hr, hh] at helab
                  cases helab
                  exact ⟨s, r, h, hs, hr, hh, rfl⟩
  | unmap space address elseHandler =>
      cases hs : scope.space space with
      | none =>
          simp only [elaborateAccelSpace, hs] at helab
          cases helab
      | some s =>
          cases ha : scope.address address with
          | none =>
              simp only [elaborateAccelSpace, hs, ha] at helab
              cases helab
          | some a =>
              cases hh : scope.handler elseHandler with
              | none =>
                  simp only [elaborateAccelSpace, hs, ha, hh] at helab
                  cases helab
              | some h =>
                  simp only [elaborateAccelSpace, hs, ha, hh] at helab
                  cases helab
                  exact ⟨s, a, h, hs, ha, hh, rfl⟩
  | flush space token elseHandler =>
      cases hs : scope.space space with
      | none =>
          simp only [elaborateAccelSpace, hs] at helab
          cases helab
      | some s =>
          cases ht : scope.token token with
          | none =>
              simp only [elaborateAccelSpace, hs, ht] at helab
              cases helab
          | some t =>
              cases hh : scope.handler elseHandler with
              | none =>
                  simp only [elaborateAccelSpace, hs, ht, hh] at helab
                  cases helab
              | some h =>
                  simp only [elaborateAccelSpace, hs, ht, hh] at helab
                  cases helab
                  exact ⟨s, t, h, hs, ht, hh, rfl⟩

theorem newSpace_admissible : NewSpaceAdmissibleAussage := by
  constructor
  · intro s device space h
    exact (newSpaceAdmissible_iff s device space).1 h
  · intro s device space h
    exact (newSpaceAdmissible_iff s device space).2 h

theorem map_admissible : MapAdmissibleAussage := by
  constructor
  · intro s space region right h
    exact (mapAdmissible_iff s space region right).1 h
  · intro s space region right h
    exact (mapAdmissible_iff s space region right).2 h

theorem unmap_admissible : UnmapAdmissibleAussage := by
  constructor
  · intro s space address h
    exact (unmapAdmissible_iff s space address).1 h
  · intro s space address h
    exact (unmapAdmissible_iff s space address).2 h

theorem flush_admissible : FlushAdmissibleAussage := by
  constructor
  · intro s space token h
    exact (flushAdmissible_iff s space token).1 h
  · intro s space token h
    exact (flushAdmissible_iff s space token).2 h

theorem accelSpace_else : AccelSpaceElseAussage := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s device space handler h
    unfold evaluateNewSpace
    simp only [h, if_true]
  · intro s space region right handler h
    unfold evaluateMap
    simp only [h, if_true]
  · intro s space address handler h
    unfold unmapAdmissible at h
    have hnone : mappingAt s space address = none := by
      cases hm : mappingAt s space address with
      | none => rfl
      | some m =>
          simp only [hm, Option.isSome_some] at h
          cases h
    unfold evaluateUnmap
    simp only [hnone]
  · intro s space token handler h
    unfold evaluateFlush
    simp only [h, if_true]

theorem accelSpace_map_right : AccelMapRightAussage := by
  intro s space region right handler next mapping heval
  unfold evaluateMap at heval
  cases hb : mapAdmissible s space region right with
  | false =>
      simp only [hb, if_true] at heval
      cases heval
  | true =>
      simp only [hb, Bool.true_eq_false, if_false] at heval
      cases heval
      obtain ⟨_, held, hreg, hheld, hrow, _⟩ := (mapAdmissible_iff s space region right).1 hb
      refine ⟨⟨held, hreg, hheld, hrow⟩, ?_, rfl, rfl, rfl, rfl⟩
      simp only [List.mem_cons]
      exact Or.inl True.intro

theorem accelSpace_unmap : AccelUnmapAussage := by
  intro s space address handler next mapping heval
  unfold evaluateUnmap at heval
  cases hfind : mappingAt s space address with
  | none =>
      simp only [hfind] at heval
      cases heval
  | some found =>
      simp only [hfind] at heval
      cases heval
      have hmem : mapping ∈ s.mappings := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some (p := fun m : Mapping => m.space == space && m.address == address) hfind
      have hpair := Bool.and_eq_true_iff.mp hpred
      refine ⟨hmem, ?_, ?_, ?_, ?_⟩
      · simp only [List.mem_cons]
        exact Or.inl True.intro
      · exact beq_iff_eq.mp hpair.2
      · exact beq_iff_eq.mp hpair.1
      · simp only [List.mem_cons]
        exact Or.inl True.intro

theorem accelSpace_flush : AccelFlushAussage := by
  intro s space token handler next hgen heval
  unfold evaluateFlush at heval
  cases hb : flushAdmissible s space token with
  | false =>
      simp only [hb, if_true] at heval
      cases heval
  | true =>
      simp only [hb, Bool.true_eq_false, if_false] at heval
      cases heval
      refine ⟨?_, ?_, rfl⟩
      · constructor
        · intro m hmem hmspace
          have hold := hgen m hmem hmspace
          change m.generation < (if space = space then s.generations space + 1 else s.generations space)
          simp only [if_pos rfl, if_true]
          rw [hold]
          omega
        · intro m hmem hmspace
          cases hmem
      · change (if space = space then s.generations space + 1 else s.generations space) =
          s.generations space + 1
        simp only [if_pos rfl, if_true]

theorem accelSpace_take_back : AccelTakeBackAussage := by
  intro s space address handler next next2 mapping region huniq hgen hunmap hflush hregion
  have hu := accelSpace_unmap s space address handler next mapping hunmap
  have hnextMap : next.mappings = s.mappings.filter (fun m => m.address != address) := by
    unfold evaluateUnmap at hunmap
    cases hfind : mappingAt s space address with
    | none =>
        simp only [hfind] at hunmap
        cases hunmap
    | some found =>
        simp only [hfind] at hunmap
        cases hunmap
        rfl
  have hnextGen : next.generations = s.generations := by
    unfold evaluateUnmap at hunmap
    cases hfind : mappingAt s space address with
    | none =>
        simp only [hfind] at hunmap
        cases hunmap
    | some found =>
        simp only [hfind] at hunmap
        cases hunmap
        rfl
  have hnext2Map : next2.mappings = next.mappings := by
    unfold evaluateFlush at hflush
    cases hb : flushAdmissible next space mapping.generation with
    | false =>
        simp only [hb, if_true] at hflush
        cases hflush
    | true =>
        simp only [hb, Bool.true_eq_false, if_false] at hflush
        cases hflush
        rfl
  have hgenNext : ∀ m ∈ next.mappings, m.space = space → m.generation = next.generations space := by
    intro m hmem hmspace
    rw [hnextMap] at hmem
    have hmemS := (List.mem_filter.mp hmem).1
    rw [hnextGen]
    exact hgen m hmemS hmspace
  have hgone := accelSpace_flush next space mapping.generation handler next2 hgenNext hflush
  refine ⟨?_, ?_⟩
  · intro m hmem hmregion
    rw [hnext2Map, hnextMap] at hmem
    have hmemS := (List.mem_filter.mp hmem).1
    have hkept := (List.mem_filter.mp hmem).2
    have heq := huniq m hmemS hmregion
    subst m
    rw [hu.2.2.1] at hkept
    exact (bne_iff_ne.mp hkept) rfl
  · intro m hmem hmregion
    rw [hgone.2.2] at hmem
    cases hmem

theorem accelSpace_satisfiable : AccelSpaceSatisfiableAussage := by
  let s : AccelSpaceState :=
    { devices := [0], spaces := [0], rowRights := [AccelMapRight.read]
      regions := [(0, [AccelMapRight.read])] }
  have hadm : mapAdmissible s 0 0 AccelMapRight.read = true := by
    unfold mapAdmissible
    simp only [s, regionRights, List.find?_cons, beq_self_eq_true, if_true,
      decide_eq_true_eq, List.contains_cons, Bool.true_or, List.contains_nil,
      Bool.not_eq_true, and_self, true_and, Option.isSome_some, Option.getD_some,
      List.all_nil]
  let mapping : Mapping := ⟨0, 0, AccelMapRight.read, 0, 0⟩
  let next : AccelSpaceState := { s with pc := s.pc + 1, mappings := [mapping], nextAddress := 1 }
  refine ⟨.map 0 0 AccelMapRight.read 0, s, next, mapping, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [evaluateMap, hadm, Bool.true_eq_false, if_false, next, mapping, s,
      List.getElem?_nil]
  · refine ⟨[AccelMapRight.read], ?_, ?_, ?_⟩
    · simp only [mapping, regionRights, s, List.find?_cons, beq_self_eq_true, if_true]
    · simp only [mapping, List.contains_cons, beq_self_eq_true, Bool.true_or]
    · simp only [mapping, s, List.contains_cons, beq_self_eq_true, Bool.true_or]
  · simp only [next, List.mem_cons]
    exact Or.inl True.intro

end Gabbro.Core.Ast.LowLevel.AccelSpace
