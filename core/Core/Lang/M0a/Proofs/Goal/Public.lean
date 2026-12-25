module

public import Core.Lang.M0a.Proofs.Decls.Rows
public import Core.Trusted.Proofs.AB.Runtime.AllocA
public import Core.Trusted.Proofs.AB.Read.Facts
public import Core.Trusted.Proofs.Code.FairProgress
public import Core.Trusted.Proofs.Runs.Flow.Same.SecretFree
public import Core.Trusted.Proofs.Runs.Flow.PublicB

/-
  All data of a program of the stage is public: whatever machine A or B does for it, every answer that arrives and every
  cell that is made has the label zero. So every run and every execution is its own
  secret-free one, and every write of an outside party is one the lowest observer may see.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal

/-! ### Machine A -/

/-- The step brings and makes nothing with a label above zero, and is no return to an earlier state. -/
def PublicStep : Step → Prop
  | .alloc _ _ _ label .. | .allocFresh _ _ _ label .. => label = 0
  | .recv _ m => m.label = 0
  | .restore _ => False
  | _ => True

section
variable {code : Code} {decl : Decl} {hw : Hw}
  (hi : ∀ pc i, code.instr pc = some i → TeamForm i) (hq : ∀ q, decl.qlabel q = 0) (hc : ∀ c, decl.clearance c = 0)
  (hn : hw.noRestore = true)

theorem publicStep_exec {s : State} {c : Ctx} {l l' : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Step}
    (hi : TeamForm i) (h : Exec hw s c l d tl i (some r) l') : PublicStep r := by
  cases h <;> first | exact trivial | exact hi.1 | exact hi.elim

include hq hc in
theorem publicStep_outside {s : State} {r : Step}
    (h : OutsideStep decl hw hw.confined hw.faults hw.crashes s r) : PublicStep r := by
  cases r with
  | recv c m => exact h.2.1.trans (hq _)
  | alloc => exact h.2.2.2.2.2.2.1.trans (hc _)
  | allocFresh => exact h.2.2.2.2.2.2.2.2.1.trans (hc _)
  | restore => exact h.elim
  | _ => trivial

include hi hq hc hn

theorem publicStep_cstep {u v : CSys} {e : Option CEv} (h : CStep code decl hw u e v) :
    ∀ r ∈ CEv.emit e, PublicStep r := by
  intro r hr
  cases h with
  | @act c i r' l _ _ _ _ h5 h6 =>
    rcases List.mem_append.mp hr with hr | hr
    · cases r' with
      | none => cases hr
      | some r' =>
        cases List.mem_singleton.mp hr
        exact publicStep_exec (hi _ _ h5) h6
    · rcases List.mem_cons.mp hr with rfl | hr
      · trivial
      · cases List.mem_singleton.mp hr
        trivial
  | env h1 _ =>
    cases List.mem_singleton.mp hr
    exact publicStep_outside hq hc h1
  | restore h => exact nomatch hn.symm.trans h
  | _ =>
    cases List.mem_singleton.mp hr
    trivial

theorem publicStep_run {u v : CSys} {es : List (Option CEv)} (h : ReachesBy (CStep code decl hw) u es v) :
    ∀ r ∈ emitted CEv.emit es, PublicStep r := by
  induction h with
  | refl => intro r hr; cases hr
  | cons e h1 _ ih =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact publicStep_cstep hi hq hc hn h1 r hr
    · exact ih r hr

end

/-- Every cell has the label zero. -/
def PublicCells (s : State) : Prop := ∀ l cell, s.cells l = some cell → cell.label = 0

theorem publicCells_apply {s : State} {r : Step} (hr : PublicStep r) (h : PublicCells s) :
    PublicCells (r.apply s) := by
  have old : ∀ {l : Nat} {st : CellState} {cell : Cell},
      ((s.cells l).map fun (c : Cell) => { c with state := st }) = some cell → cell.label = 0 := by
    intro l st cell he
    obtain ⟨c', h1, rfl⟩ := Option.map_eq_some_iff.mp he
    exact h l c' h1
  cases ht : AB.touchesCells r with
  | false => intro l cell hl; rw [AB.apply_cells_other s r ht] at hl; exact h l cell hl
  | true =>
    intro l cell hl
    cases r with
    | alloc =>
      rw [AB.apply_alloc_cells] at hl
      split at hl
      · cases hl; exact hr
      · exact h l cell hl
    | allocFresh =>
      rw [AB.apply_allocFresh_cells] at hl
      split at hl
      · cases hl; exact hr
      · exact h l cell hl
    | free =>
      rw [AB.apply_free_cells] at hl
      split at hl
      · exact old hl
      · exact h l cell hl
    | quarantine =>
      rw [AB.apply_quarantine_cells] at hl
      split at hl
      · exact old hl
      · exact h l cell hl
    | revoke =>
      rw [AB.apply_revoke_cells] at hl
      split at hl
      · exact old hl
      · exact h l cell hl
    | crash => exact old hl
    | crashWarm => exact old hl
    | restore => exact hr.elim
    | _ => cases ht

theorem publicCells_run {run : Ref.Run} : ∀ {s : State}, (∀ r ∈ run, PublicStep r) → PublicCells s →
    PublicCells (s.after run) := by
  induction run with
  | nil => exact fun _ h => h
  | cons r rs ih =>
    exact fun hr h => ih (fun r' h' => hr r' (List.mem_cons_of_mem _ h'))
      (publicCells_apply (hr r List.mem_cons_self) h)

/-- The reading of a run of public steps holds no secret. -/
theorem secretsZero_read {s : State} {run : Ref.Run} {dom0 : Ctx → Nat} {dur : Option (Nat × Nat)} {img ua : Nat → Nat}
    {outside : Ctx → Bool} {clearance : Ctx → Nat} {ℓ : Nat} (hc : ∀ c, clearance c = 0)
    (hr : ∀ r ∈ run, PublicStep r) :
    (Execution.ofList (AB.readRun s [] run) dom0 dur img ua).SecretsZero outside clearance ℓ := by
  have at_ : ∀ {i : Nat} {e : Ev}, (AB.readRun s [] run)[i]? = some e →
      ∃ s' evs, ∃ r ∈ run, AB.readStep s' evs r = e := by
    intro i e he
    have hl : i < run.length := by
      have := (List.getElem?_eq_some_iff.mp he).1
      rw [AB.readRun_length] at this
      rwa [List.length_nil, Nat.zero_add] at this
    rw [AB.readRun_get s run i hl] at he
    exact ⟨_, _, _, List.getElem_mem hl, Option.some.inj he⟩
  refine secretsZero_of_labels hc (fun i c m he => ?_) fun a base size gen owner label kind purpose he => ?_
  · obtain ⟨s', evs, r, h1, h2⟩ := at_ he
    have h3 := hr r h1
    cases r <;> first | (cases h2; exact h3) | (cases h2; done)
  · rcases he with ⟨c, dur, ly, shp, he⟩ | ⟨c, dur, ly, shp, content, he⟩
    all_goals
      obtain ⟨s', evs, r, h1, h2⟩ := at_ he
      have h3 := hr r h1
      cases r <;> first | (cases h2; exact h3) | (cases h2; done)

/-! ### Machine B -/

section
variable {x : Execution} {code : Code} {hw : Hw} {decl : Decl} {device : Ctx → Bool} {dom0 : Ctx → Nat}
  {t0 : Ctx → TCtl} {img ua0 : Nat → Nat} (hi : ∀ pc i, code.instr pc = some i → TeamForm i)
  (hz : hw.zeroesFresh = true)
  (X : ExecutionOfFrom code hw decl.outside device decl.clearance dom0 t0 img ua0 x)

include X

/-- An event a program context comes by is a step of its thread. -/
theorem threadGo_of {i : Nat} {e : Ev} (he : x.event i = some e) (hh : e.ofHw = false)
    (ho : decl.outside e.ctx = false) : ∃ s s', ThreadGo x code hw e.ctx i s e s' := by
  obtain ⟨evs, h1, h2⟩ := X.steps ho
  exact h2.mem _ (h1.1 i _ he (.inl ⟨rfl, hh⟩))

/-- What an outside party does is one of its events. -/
theorem outside_of {i : Nat} {e : Ev} (he : x.event i = some e) (hh : e.ofHw = false)
    (ho : decl.outside e.ctx = true) : (∀ c c' d, e ≠ .spawn c c' d) ∧
      ∀ c base size gen owner label kind purpose dur ly shp,
        e = .alloc c base size gen owner label kind purpose dur ly shp → label = decl.clearance c := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := X
  obtain ⟨evs, h1, -, h2⟩ := h e.ctx
  have h3 := h2 ho _ (h1.1 i e he (.inl ⟨rfl, hh⟩))
  dsimp only at h3
  rcases h3 with ⟨_, h⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | h | h | ⟨_, _, _, _, _, _, _, -, h, -, -, -, -, -, -, hl, -⟩ |
    ⟨_, _, _, _, _, _, _, _, -, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, h⟩ | ⟨_, h⟩
  case inr.inr.inr.inr.inr.inl =>
    rw [h]
    refine ⟨nofun, fun _ _ _ _ _ _ _ _ _ _ _ he => ?_⟩
    cases he
    exact hl
  all_goals rw [h]; exact ⟨nofun, nofun⟩

/-- A text without such a line starts no context. -/
theorem noSpawn (hn : ∀ pc x y d, code.instr pc ≠ some (.spawn x y d)) (i : Nat)
    (c c' : Ctx) (d : Nat) : x.event i ≠ some (.spawn c c' d) := by
  intro he
  cases ho : decl.outside c with
  | true => exact (outside_of X he rfl ho).1 _ _ _ rfl
  | false =>
    obtain ⟨s, s', h⟩ := threadGo_of X he rfl ho
    cases h with
    | emit _ _ _ _ _ _ h1 h2 => cases h2; exact hn _ _ _ _ h1

theorem spawnsOnce (hn : ∀ pc x y d, code.instr pc ≠ some (.spawn x y d)) : x.SpawnsOnce :=
  fun i _ c₁ _ c' d₁ _ h => (noSpawn X hn i c₁ c' d₁ h).elim

include hi hz

/-- Every cell is made with the label zero. -/
theorem created_public (hc : ∀ c, decl.clearance c = 0) {a base size gen owner label : Nat} {kind : CellKind}
    {purpose : Nat} (h : x.Created a base size gen owner label kind purpose) : label = 0 := by
  rcases h with ⟨c, dur, ly, shp, he⟩ | ⟨c, dur, ly, shp, content, he⟩
  · cases ho : decl.outside c with
    | true => exact ((outside_of X he rfl ho).2 _ _ _ _ _ _ _ _ _ _ _ rfl).trans (hc c)
    | false =>
      obtain ⟨s, s', h⟩ := threadGo_of X he rfl ho
      cases h with
      | emit _ _ _ _ _ _ h1 h2 =>
        have h3 := hi _ _ h1
        cases h2 <;> first | exact h3.1 | exact h3.elim
  · exact (X.zeroed hz _ _ _ _ _ _ _ _ _ _ _ _ _ he).elim

/-- What is added last is public at every level. -/
theorem allPublic_event (hc : ∀ c, decl.clearance c = 0)
    (hr : ∀ i c m, x.event i = some (.recv c m) → m.label = 0) {ℓ i : Nat} {e : Ev} (he : x.event i = some e) :
    e.PublicAt decl ℓ x := by
  refine ⟨fun c m h => ?_, fun h v a d _ _ => not_locAbove (fun _ _ _ _ _ _ _ _ h => created_public hi hz X hc h) _ _⟩
  subst h
  rw [hr i c m he]
  exact Nat.zero_and _

end

end Gabbro.Core.Lang.M0a
