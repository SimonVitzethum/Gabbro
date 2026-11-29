module

public import Core.Ast.LowLevel.Mem.Proofs.Tabelle.Deckung

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

/-! # The table invariant survives every instruction

Each space keeps its entries disjoint from its pending `unmap` tokens, its tokens own frames and
belong to it, its entries carry rights and reached generations; pending narrowings own no frame.
`map` adds entries outside every pending token, `protect` narrows rights in place and records the
narrowing, `unmap` clears the range and reserves it with a token, `flush` ends a token. -/

private theorem frei_narrow (space : Adressraum) (base pages : Nat) (rights : List Speicherdienst)
    (wf : space.FreiAusstehend) :
    (narrowRights space base pages rights).FreiAusstehend := by
  intro entry hentry token tmem
  unfold narrowRights at hentry
  obtain ⟨old, hold, heq⟩ := List.mem_map.mp hentry
  have hpage : entry.1 = old.1 := by
    cases old with
    | mk pg ent =>
      by_cases hc : pageRange base pages pg
      · simp only [hc, ite_true] at heq
        cases heq
        rfl
      · simp only [hc, ite_false] at heq
        cases heq
        rfl
  rw [hpage]
  exact wf old hold token tmem

private theorem rechte_narrow (space : Adressraum) (base pages : Nat)
    (rights : List Speicherdienst) (hne : rights ≠ [])
    (ok : ∀ entry ∈ space.entries, entry.2.rights ≠ [] ∧ entry.2.generation ≤ space.generation)
    (entry : Nat × Seiteneintrag)
    (hmem : entry ∈ (narrowRights space base pages rights).entries) :
    entry.2.rights ≠ [] ∧
      entry.2.generation ≤ (narrowRights space base pages rights).generation := by
  unfold narrowRights at hmem
  obtain ⟨old, hold, heq⟩ := List.mem_map.mp hmem
  have hgen : (narrowRights space base pages rights).generation = space.generation := rfl
  rw [hgen]
  have holdOk := ok old hold
  cases old with
  | mk pg ent =>
    by_cases hc : pageRange base pages pg
    · simp only [hc, ite_true] at heq
      cases heq
      exact ⟨hne, holdOk.2⟩
    · simp only [hc, ite_false] at heq
      cases heq
      exact holdOk

theorem tabellenGedeckt_allocateSpace (target : ZielDaten) (guestPhysical : Bool) (tables : Nat) (s : MemState) (c : Kontext)
    {next : MemFrame} (h : allocateAddressSpace target guestPhysical s c tables = some next)
    (inv : (s.lokal c).TabellenGedeckt) : next.TabellenGedeckt := by
  simp only [allocateAddressSpace] at h
  cases hr : heldMemRegion target s c tables with
  | none =>
    simp only [hr, Option.bind_eq_bind, Option.bind_none] at h
    cases h
  | some region =>
    simp only [hr, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · simp only [Option.pure_def, Option.some.injEq] at h
      subst h
      obtain ⟨hspaces, hnarrow⟩ := inv
      refine ⟨?spaces, ?narrow⟩
      · intro sp space found
        by_cases hlt : sp < (s.lokal c).spaces.length
        · have appended : ((s.lokal c).spaces ++ _)[sp]? = some space := found
          rw [List.getElem?_append_left hlt] at appended
          exact hspaces sp space appended
        · have hlt' := (List.getElem?_eq_some_iff.mp found).1
          simp only [List.length_append, List.length_cons, List.length_nil,
            Nat.add_zero] at hlt'
          have hsp : sp = (s.lokal c).spaces.length := by
            omega
          have hge : (s.lokal c).spaces.length ≤ sp := by
            omega
          have appended : ((s.lokal c).spaces ++ _)[sp]? = some space := found
          rw [List.getElem?_append_right hge] at appended
          have hsub : sp - (s.lokal c).spaces.length = 0 := by
            omega
          rw [hsub] at appended
          simp only [List.getElem?_cons_zero] at appended
          have heq := Option.some.inj appended
          subst heq
          refine ⟨?frei, ?flags, ?rights⟩
          · intro entry hentry
            cases hentry
          · intro token tmem
            cases tmem
          · intro entry hentry
            cases hentry
      · intro token mem
        have hmem : token ∈ (s.lokal c).verengt := mem
        exact hnarrow token hmem
    · cases h

private theorem neue_rechte_map (space : Adressraum) (rights : List Speicherdienst) (kind : MemoryKind)
    (hne : rights ≠ []) (von gen pages base : Nat) (hgen : gen ≤ space.generation)
    (ok : ∀ entry ∈ space.entries, entry.2.rights ≠ [] ∧ entry.2.generation ≤ space.generation)
    (entry : Nat × Seiteneintrag)
    (hmem : entry ∈ space.entries ++
      (List.range pages).map fun i => (base + i, (⟨von + i, rights, gen, kind⟩ : Seiteneintrag))) :
    entry.2.rights ≠ [] ∧ entry.2.generation ≤ space.generation := by
  rcases List.mem_append.mp hmem with hold | hnew
  · exact ok entry hold
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hnew
    exact ⟨hne, hgen⟩

private theorem tabellenGedeckt_installMapping (target : ZielDaten) (sp virt : Nat)
    (rights : List Speicherdienst) (kind : MemoryKind) (s : MemState) (c : Kontext)
    {space : Adressraum} {extent : Strecke} {allowed : Bool} {next : MemFrame}
    (hs : (s.lokal c).spaces[sp]? = some space)
    (h : (s.lokal c).installMapping target sp virt space extent rights kind allowed = some next)
    (inv : (s.lokal c).TabellenGedeckt) : next.TabellenGedeckt := by
  simp only [MemFrame.installMapping, Bool.false_eq_true, ite_false] at h
  split at h
  · rename_i cond
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    obtain ⟨hspaces, hnarrow⟩ := inv
    have hlt : sp < (s.lokal c).spaces.length :=
      (List.getElem?_eq_some_iff.mp hs).1
    have hall := cond.2.2.2.2.2
    have hne := cond.2.1
    refine ⟨?spaces, ?narrow⟩
    · intro sp' space' found
      by_cases same : sp' = sp
      · subst same
        simp only [List.getElem?_set_self hlt] at found
        have heq : space' = _ := (Option.some.inj found).symm
        subst heq
        have hspace := hspaces sp' space hs
        obtain ⟨hfrei, hflags, hrights⟩ := hspace
        refine ⟨?frei, ?flags, ?rights⟩
        · exact Adressraum.mapFreiAusstehend space _ hfrei
            (mapSpace_neue_eintraege_fern space (virt / target.seitengranule)
              ((extent.bis - extent.von) / target.seitengranule)
              hall rights kind (extent.von / target.seitengranule) space.generation)
        · exact hflags
        · intro entry hmem
          exact neue_rechte_map space rights kind hne _ _ _ _ (Nat.le_refl _) hrights entry hmem
      · have found0 : (s.lokal c).spaces[sp']? = some space' := by
          have : ((s.lokal c).spaces.set sp _)[sp']? = some space' := found
          rw [List.getElem?_set_ne (Ne.symm same)] at this
          exact this
        exact hspaces sp' space' found0
    · intro token mem
      have hmem : token ∈ (s.lokal c).verengt := mem
      exact hnarrow token hmem
  · cases h

theorem tabellenGedeckt_mapSpace (target : ZielDaten) (sp virt slot : Nat)
    (rights : List Speicherdienst) (kind : MemoryKind) (s : MemState) (c : Kontext) {next : MemFrame}
    (h : (MemInstruction.mapSpace sp virt slot rights kind).evaluate target s c = some next)
    (inv : (s.lokal c).TabellenGedeckt) : next.TabellenGedeckt := by
  obtain ⟨_, _, space, _, installed⟩ := MemInstruction.mapSpaceExtent h
  exact tabellenGedeckt_installMapping target sp virt rights kind s c space installed inv

theorem tabellenGedeckt_mapDevice (target : ZielDaten) (sp virt : Nat) (endpoint : Endpunkt)
    (rights : List Speicherdienst) (s : MemState) (c : Kontext) {next : MemFrame}
    (h : (MemInstruction.mapDevice sp virt endpoint rights).evaluate target s c = some next)
    (inv : (s.lokal c).TabellenGedeckt) : next.TabellenGedeckt := by
  obtain ⟨_, _, _, space, _, _, installed⟩ := MemInstruction.mapDeviceExtent h
  exact tabellenGedeckt_installMapping target sp virt rights .device s c space installed inv

theorem tabellenGedeckt_protectSpace (target : ZielDaten) (sp virt pages : Nat)
    (rights : List Speicherdienst) (s : MemState) (c : Kontext) {next : MemFrame}
    (h : (MemInstruction.protectSpace sp virt pages rights).evaluate target s c = some next)
    (inv : (s.lokal c).TabellenGedeckt) : next.TabellenGedeckt := by
  simp only [MemInstruction.evaluate] at h
  cases hs : (s.lokal c).spaces[sp]? with
  | none =>
    simp only [hs, Option.bind_eq_bind, Option.bind_none] at h
    cases h
  | some space =>
    simp only [hs, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · rename_i cond
      simp only [Option.pure_def, Option.some.injEq] at h
      subst h
      obtain ⟨hspaces, hnarrow⟩ := inv
      have hlt : sp < (s.lokal c).spaces.length :=
        (List.getElem?_eq_some_iff.mp hs).1
      have hne := cond.1
      refine ⟨?spaces, ?narrow⟩
      · intro sp' space' found
        by_cases same : sp' = sp
        · subst same
          simp only [List.getElem?_set_self hlt] at found
          have heq : space' = _ := (Option.some.inj found).symm
          subst heq
          have hspace := hspaces sp' space hs
          obtain ⟨hfrei, hflags, hrights⟩ := hspace
          refine ⟨?frei, ?flags, ?rights⟩
          · exact frei_narrow space (virt / target.seitengranule) pages rights hfrei
          · exact hflags
          · intro entry hmem
            exact rechte_narrow space (virt / target.seitengranule) pages rights hne
              hrights entry hmem
        · have found0 : (s.lokal c).spaces[sp']? = some space' := by
            have : ((s.lokal c).spaces.set sp _)[sp']? = some space' := found
            rw [List.getElem?_set_ne (Ne.symm same)] at this
            exact this
          exact hspaces sp' space' found0
      · intro token mem
        rcases List.mem_cons.mp mem with rfl | hold
        · rfl
        · exact hnarrow token hold
    · cases h

private theorem rechte_filter_unmap (space : Adressraum) (base pages : Nat) (gen : Nat)
    (hle : space.generation ≤ gen)
    (ok : ∀ entry ∈ space.entries, entry.2.rights ≠ [] ∧ entry.2.generation ≤ space.generation)
    (entry : Nat × Seiteneintrag)
    (hmem : entry ∈ space.entries.filter fun (page, _) => !decide (pageRange base pages page)) :
    entry.2.rights ≠ [] ∧ entry.2.generation ≤ gen := by
  have hold : entry ∈ space.entries := (List.mem_filter.mp hmem).1
  have hok := ok entry hold
  exact ⟨hok.1, Nat.le_trans hok.2 hle⟩

theorem tabellenGedeckt_unmapSpace (target : ZielDaten) (sp virt pages : Nat) (s : MemState)
    (c : Kontext) {next : MemFrame}
    (h : (MemInstruction.unmapSpace sp virt pages).evaluate target s c = some next)
    (inv : (s.lokal c).TabellenGedeckt) : next.TabellenGedeckt := by
  simp only [MemInstruction.evaluate] at h
  cases hs : (s.lokal c).spaces[sp]? with
  | none =>
    simp only [hs, Option.bind_eq_bind, Option.bind_none] at h
    cases h
  | some space =>
    cases hf : space.abbildung (virt / target.seitengranule) with
    | none =>
      simp only [hs, hf, Option.bind_eq_bind, Option.bind_some, Option.bind_none] at h
      cases h
    | some first =>
      simp only [hs, hf, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · rename_i cond
        simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        obtain ⟨hspaces, hnarrow⟩ := inv
        have hlt : sp < (s.lokal c).spaces.length :=
          (List.getElem?_eq_some_iff.mp hs).1
        refine ⟨?spaces, ?narrow⟩
        · intro sp' space' found
          by_cases same : sp' = sp
          · subst same
            simp only [List.getElem?_set_self hlt] at found
            have heq : space' = _ := (Option.some.inj found).symm
            subst heq
            have hspace := hspaces sp' space hs
            obtain ⟨hfrei, hflags, hrights⟩ := hspace
            refine ⟨?frei, ?flags, ?rights⟩
            · exact Adressraum.unmapFreiAusstehend space sp' (virt / target.seitengranule)
                pages first.frame hfrei
            · intro token tmem
              rcases List.mem_cons.mp tmem with rfl | hold
              · exact ⟨rfl, rfl⟩
              · exact hflags token hold
            · intro entry hmem
              exact rechte_filter_unmap space (virt / target.seitengranule) pages
                (space.generation + 1) (Nat.le_succ _) hrights entry hmem
          · have found0 : (s.lokal c).spaces[sp']? = some space' := by
              have : ((s.lokal c).spaces.set sp _)[sp']? = some space' := found
              rw [List.getElem?_set_ne (Ne.symm same)] at this
              exact this
            exact hspaces sp' space' found0
        · intro token mem
          have hmem : token ∈ (s.lokal c).verengt := mem
          exact hnarrow token hmem
      · cases h

end Gabbro.Core.Ast.LowLevel
