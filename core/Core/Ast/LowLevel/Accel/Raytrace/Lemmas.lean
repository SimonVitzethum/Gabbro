module

public import Core.Ast.LowLevel.Accel.Raytrace.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Raytracing

/-- Lane values read into a list once; reordering is a permutation of the
    incoming hit lanes, decided by key. -/
theorem rtZip_map_snd_of_length_eq (keys hits : List Nat)
    (h : keys.length = hits.length) : (keys.zip hits).map Prod.snd = hits := by
  induction keys generalizing hits with
  | nil =>
      cases hits with
      | nil => rfl
      | cons _ _ =>
          simp only [List.length_nil, List.length_cons] at h
          cases h
  | cons k ks ih =>
      cases hits with
      | nil => simp only [List.length_nil, List.length_cons, Nat.succ_ne_zero] at h
      | cons hit hs =>
          simp only [List.zip_cons_cons, List.map_cons, Prod.snd]
          congr 1
          apply ih
          simpa only [List.length_cons, Nat.succ.injEq] using h

theorem rtInsert_perm (key : Nat × Nat) (l : List (Nat × Nat)) :
    (rtInsert key l).Perm (key :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons head tail ih =>
      by_cases hc : key.1 ≤ head.1
      · simp only [rtInsert, hc, if_true]
        exact List.Perm.refl _
      · simp only [rtInsert, hc, if_false]
        exact ((List.perm_cons head).mpr ih).trans (List.Perm.swap _ _ _)

theorem rtSort_perm (l : List (Nat × Nat)) : (rtSort l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons head tail ih =>
      exact (rtInsert_perm head (rtSort tail)).trans ((List.perm_cons head).mpr ih)

theorem rtReorderHits_perm (keys hits : List Nat)
    (h : keys.length = hits.length) : (rtReorderHits keys hits).Perm hits := by
  unfold rtReorderHits
  have hp := (rtSort_perm (keys.zip hits)).map Prod.snd
  simpa [rtZip_map_snd_of_length_eq keys hits h] using hp

/-- One role list of the table is well typed when an intersection role never
    meets a triangle. -/
theorem sbtRoleEntries_ok (idx : Nat) (kind : RtGeomKind) (role : Nat)
    (prog : Option (List RtGuardedOp)) (hrole : (role == 2) = true → kind ≠ .triangle) :
    ∀ entry ∈ sbtRoleEntries idx kind role prog,
      sbtEntryOk entry.kind entry.role = true := by
  cases prog with
  | none =>
      simp only [sbtRoleEntries, List.not_mem_nil]
      intro entry hmem
      cases hmem
  | some _ =>
      intro entry hmem
      simp only [sbtRoleEntries, List.mem_singleton] at hmem
      subst hmem
      show sbtEntryOk kind role = true
      simp only [sbtEntryOk]
      cases hr : role == 2 with
      | true =>
          simp only [hr, if_true]
          exact bne_iff_ne.mpr (hrole hr)
      | false => rfl

/-- Every entry generated from one geometry row matches its kind. -/
theorem sbtSlotEntries_ok (idx : Nat) (decl : RtGeomDecl)
    (h : hitKindOk decl = true) :
    ∀ entry ∈ sbtRoleEntries idx decl.kind 0 decl.closest ++
      sbtRoleEntries idx decl.kind 1 decl.anyHit ++
      sbtRoleEntries idx decl.kind 2 decl.intersect,
      sbtEntryOk entry.kind entry.role = true := by
  rcases decl with ⟨kind, closest, anyHit, intersect⟩
  have h01 : ∀ role : Nat, role = 0 ∨ role = 1 →
      ((role == 2) = true → kind ≠ .triangle) := by
    intro role hr hcon
    rcases hr with rfl | rfl
    · have hempty : ((0 : Nat) == 2) = false := by decide
      simp only [hempty] at hcon
      cases hcon
    · have hempty : ((1 : Nat) == 2) = false := by decide
      simp only [hempty] at hcon
      cases hcon
  cases kind with
  | triangle =>
      have hi : intersect = none := by
        cases hInt : intersect with
        | none => rfl
        | some prog =>
            have hfalse : hitKindOk ⟨.triangle, closest, anyHit, some prog⟩ = false := by
              rfl
            rw [hInt] at h
            rw [hfalse] at h
            cases h
      have hempty : sbtRoleEntries idx .triangle 2 intersect = [] := by
        simp only [hi, sbtRoleEntries]
      simp only [hempty, List.append_nil]
      intro entry hmem
      simp only [List.mem_append] at hmem
      rcases hmem with h0 | h1
      · exact sbtRoleEntries_ok idx .triangle 0 closest (h01 0 (Or.inl rfl)) entry h0
      · exact sbtRoleEntries_ok idx .triangle 1 anyHit (h01 1 (Or.inr rfl)) entry h1
  | sphere =>
      intro entry hmem
      rcases List.mem_append.mp hmem with hAB | h2
      · rcases List.mem_append.mp hAB with h0 | h1
        · exact sbtRoleEntries_ok idx .sphere 0 closest (h01 0 (Or.inl rfl)) entry h0
        · exact sbtRoleEntries_ok idx .sphere 1 anyHit (h01 1 (Or.inr rfl)) entry h1
      · exact sbtRoleEntries_ok idx .sphere 2 intersect (fun _ => by decide) entry h2
  | curve =>
      intro entry hmem
      rcases List.mem_append.mp hmem with hAB | h2
      · rcases List.mem_append.mp hAB with h0 | h1
        · exact sbtRoleEntries_ok idx .curve 0 closest (h01 0 (Or.inl rfl)) entry h0
        · exact sbtRoleEntries_ok idx .curve 1 anyHit (h01 1 (Or.inr rfl)) entry h1
      · exact sbtRoleEntries_ok idx .curve 2 intersect (fun _ => by decide) entry h2
  | custom =>
      intro entry hmem
      rcases List.mem_append.mp hmem with hAB | h2
      · rcases List.mem_append.mp hAB with h0 | h1
        · exact sbtRoleEntries_ok idx .custom 0 closest (h01 0 (Or.inl rfl)) entry h0
        · exact sbtRoleEntries_ok idx .custom 1 anyHit (h01 1 (Or.inr rfl)) entry h1
      · exact sbtRoleEntries_ok idx .custom 2 intersect (fun _ => by decide) entry h2

/-- Every entry of the generated table matches its geometry. -/
theorem sbtFromDeclAux_ok (idx : Nat) (geoms : List RtGeomDecl)
    (h : geomsOk geoms = true) :
    ∀ entry ∈ sbtFromDeclAux idx geoms,
      sbtEntryOk entry.kind entry.role = true := by
  induction geoms generalizing idx with
  | nil =>
      simp only [sbtFromDeclAux, List.not_mem_nil]
      intro entry hmem
      cases hmem
  | cons decl rest ih =>
      have hdecl : hitKindOk decl = true ∧ geomsOk rest = true :=
        (Bool.and_eq_true _ _).mp h
      intro entry hmem
      rcases List.mem_append.mp hmem with hABC | hrest
      · rcases List.mem_append.mp hABC with hAB | h2
        · rcases List.mem_append.mp hAB with h0 | h1
          · exact sbtSlotEntries_ok idx decl hdecl.1 entry
              (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h0))))
          · exact sbtSlotEntries_ok idx decl hdecl.1 entry
              (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr h1))))
        · exact sbtSlotEntries_ok idx decl hdecl.1 entry
            (List.mem_append.mpr (Or.inr h2))
      · exact ih (idx + 1) hdecl.2 entry hrest

end Gabbro.Core.Ast.LowLevel.Raytracing
