module

public import Core.Trusted.Properties2

/-
  A context may leave its domain while the secrets another running context of the domain still uses stay: the erasure
  leg asks only for the secrets nobody left in the domain holds. When the last running context leaves, nothing stays
  and the whole domain is erased, but for the live durable cell that no context holds.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A switch is erased when every secret the domain keeps lies in a cell another running context of it holds. -/
theorem switch_erased_of_stays {outside : Ctx → Bool} {s : State} {c : Ctx} {d shp : Nat}
    (hcells : ∀ b cell, s.cells b = some cell → cell.owner = s.dom c → 0 < cell.label →
      (∃ w l, (w, l) ∈ s.written ∧ b ≤ l ∧ l < b + cell.size ∧ outside w = false) → StaysInDomain s c b)
    (hwrites : ∀ w ∈ s.secretWrites, w.1 = s.dom c → StaysInDomain s c w.2.2.1) :
    erasureAt outside s (.switchDomain c d shp) := by
  refine ⟨fun b cell hc ho hl _ hns _ w l hw h1 h2 => ?_, fun w hw hd => .inl (hwrites w hw hd)⟩
  cases hout : outside w with
  | true => rfl
  | false => exact (hns (hcells b cell hc ho hl ⟨w, l, hw, h1, h2, hout⟩)).elim

/-- The last running context of a domain leaves it erased: no secret of the program is left in a cell of the domain,
    and no secret the domain wrote is left anywhere, but in its durable cell while no context holds it. -/
theorem last_leaves_erased {outside : Ctx → Bool} {s : State} {c : Ctx} {d shp : Nat}
    (hlast : ∀ c', c' ≠ c → s.started c' = true → s.ended c' = false → s.dom c' ≠ s.dom c)
    (h : erasureAt outside s (.switchDomain c d shp)) :
    (∀ b cell, s.cells b = some cell → cell.owner = s.dom c → 0 < cell.label →
      (cell.state = .freed → s.inDurable b = true) → ¬ LeftDurable s c b →
      ∀ w l, (w, l) ∈ s.written → b ≤ l → l < b + cell.size → outside w = true) ∧
    ∀ w ∈ s.secretWrites, w.1 = s.dom c → LeftDurable s c w.2.2.1 := by
  have hns : ∀ b, ¬ StaysInDomain s c b := fun _ ⟨c', _, hne, ⟨hst, hen, hdom⟩, _⟩ => hlast c' hne hst hen hdom
  exact ⟨fun b cell hc ho hl hf => h.1 b cell hc ho hl hf (hns _), fun w hw hd =>
    (h.2 w hw hd).resolve_left (hns _)⟩

/-- A durable cell some context holds is not left: the leaving context that holds it itself or took it over from a
    context it forced out, and a context that was passed a handle and has not started, keep it owed. -/
theorem held_not_leftDurable {s : State} {c d : Ctx} {cap : Cap} (h : Usable s d cap) :
    ¬ LeftDurable s c cap.loc := by
  obtain ⟨hm, cell, hc, hl, hg⟩ := h
  rintro ⟨cell', hc', -, -, h⟩
  cases hc.symm.trans hc'
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · exact h d cap hm rfl hg
  · cases hl.symm.trans h

/-- A secret written before a crash stays with the domain where another running context of it holds the cell created
    again since: the older entry is judged by the cell there now. -/
theorem stays_recreated {s : State} {c d : Ctx} {cap : Cap} (hne : d ≠ c) (hr : s.RunsIn d (s.dom c))
    (h : Usable s d cap) {w : Domain × Loc × Loc × Nat} (hw : w.2.2.1 = cap.loc) : StaysInDomain s c w.2.2.1 :=
  ⟨d, cap, hne, hr, h, hw.symm⟩

/-- A crash leaves the durable cell in place: until a start creates it again, no context of its domain owes it. -/
theorem crash_leftDurable {s : State} {c : Ctx} {b : Loc} {cell : Cell} (hc : s.cells b = some cell)
    (ho : cell.owner = s.startDom c) (hd : s.durRegion = some (b, cell.size)) :
    LeftDurable (Step.apply s .crash) c b ∧ LeftDurable (Step.apply s .crashWarm) c b := by
  have hx : (s.cells b).map (fun cell => { cell with state := .freed }) = some { cell with state := .freed } := by
    rw [hc]; rfl
  exact ⟨⟨_, hx, ho, hd, .inr ⟨rfl, List.not_mem_nil⟩⟩, ⟨_, hx, ho, hd, .inr ⟨rfl, List.not_mem_nil⟩⟩⟩

/-- A cell the program ended in this start is not left: its end owed the erasure. -/
theorem ended_not_leftDurable {s : State} {c : Ctx} {b : Loc} {cell : Cell} (hc : s.cells b = some cell)
    (hl : cell.state ≠ .live) (hs : b ∈ s.sinceStart) : ¬ LeftDurable s c b := by
  rintro ⟨cell', hc', -, -, h⟩
  cases hc.symm.trans hc'
  rcases h with ⟨h, -⟩ | ⟨-, h⟩
  · exact hl h
  · exact h hs

/-- The context that forces another out holds what the victim held, so a durable cell the victim held is owed. -/
theorem forced_not_leftDurable {s : State} {c c' x : Ctx} {shp : Nat} {cap : Cap} (hne : c' ≠ c)
    (h : Usable s c' cap) : ¬ LeftDurable (Step.apply s (.preempt c c' shp)) x cap.loc := by
  refine held_not_leftDurable (d := c) ⟨?_, h.2⟩
  show cap ∈ upd (upd s.held c (s.held c' ++ s.held c)) c' [] c
  simp only [upd, if_neg hne.symm, if_true, List.mem_append]
  exact .inl h.1

/-- An eraser that has ended, was forced out or left the domain is waited for: the switch of a race-free run comes after
    its erasure in happens-before. Only an eraser that still runs in the domain is not, and its own leaving comes after
    its erasure in program order. -/
theorem erasure_before_leaving {init : State} {run : Run} (h : RaceFree init run) {i z : Nat} {c cz : Ctx}
    {d' shp : Nat} {e : Cap} (hi : run[i]? = some (.switchDomain c d' shp)) (hz : run[z]? = some (.erase cz e))
    (hzi : z < i)
    (hsec : ∃ l b g, ((init.after (run.take i)).dom c, l, b, g) ∈ (init.after (run.take z)).secretWrites ∧ e.loc ≤ l ∧
      l < e.loc + ((init.after (run.take z)).cells e.loc).elim 1 Cell.size)
    (hout : cz ≠ c → ¬ (init.after (run.take i)).RunsIn cz ((init.after (run.take i)).dom c)) : StepHb run z i := by
  by_cases hc : cz = c
  · subst hc
    exact .po hzi hz hi rfl rfl rfl
  · exact (h.2.2.1 i c d' z cz e shp hi hz hzi hsec).resolve_right (hout hc)

end Gabbro.Core.Ref
