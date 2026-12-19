module

public import Core.Trusted.Proofs.AB.Sim.Values

/-
  A step of a context of A that records a step, other than a stop, is a step of B that emits the reading of
  that step, with agreeing controls after it.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- Removing repeated elements commutes with an injective map. -/
theorem distinct_map_inj {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (hf : ∀ a b, f a = f b → a = b) :
    ∀ l : List α, distinct (l.map f) = (distinct l).map f := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hm : (f a ∈ l.map f) ↔ a ∈ l := by
      constructor
      · intro h
        obtain ⟨b, hb, hab⟩ := List.mem_map.mp h
        rw [← hf b a hab]
        exact hb
      · intro h
        exact List.mem_map.mpr ⟨a, h, rfl⟩
    show (if f a ∈ l.map f then _ else _) = List.map f (if a ∈ l then _ else _)
    by_cases ha : a ∈ l
    · rw [if_pos (hm.mpr ha), if_pos ha, ih]
    · rw [if_neg (fun h => ha (hm.mp h)), if_neg ha, ih]
      rfl

/-- Removing repeated handles commutes with reading caps as handles. -/
theorem distinct_map_toHandle (l : List Cap) : distinct (l.map toHandle) = (distinct l).map toHandle :=
  distinct_map_inj toHandle (fun a b h => by
    cases a
    cases b
    simp only [toHandle, Handle.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h1 h2 h3
    rfl) l


/-- A recorded cell was created by the last allocation at its base before the current index. -/
theorem cellsAt_some_creation {evs : List Ev} {domB : Ctx → Nat} :
    ∀ τ b sz g st, (Execution.ofList evs domB dR).cellsAt τ b = some (sz, g, st) →
    ∃ a c o l k p du ly shp, a < τ ∧ lastKeyAt evs b τ = some (l, o, k) ∧
      (evs[a]? = some (.alloc c b sz g o l k p du ly shp) ∨
       ∃ cv, evs[a]? = some (.allocFresh c b sz g o l k p du ly shp cv)) := by
  intro τ
  induction τ with
  | zero =>
    intro b sz g st h
    cases h
  | succ τ ih =>
    intro b sz g st h
    have hlast : lastKeyAt evs b (τ + 1) =
        if allocAt b evs[τ]? then allocKey evs[τ]? else lastKeyAt evs b τ := by
      unfold lastKeyAt
      rw [List.range_succ, List.reverse_append]
      simp only [List.reverse_singleton, List.find?_append, List.find?_cons]
      by_cases h1 : allocAt b evs[τ]? = true <;> simp [h1]
    have hstep : (Execution.ofList evs domB dR).cellsAt (τ + 1) b =
        Execution.cellsStep ((Execution.ofList evs domB dR).event τ)
          ((Execution.ofList evs domB dR).cellsAt τ) b := rfl
    rw [hstep] at h
    have hevE : (Execution.ofList evs domB dR).event τ = evs[τ]? := rfl
    rw [hevE] at h
    by_cases halloc : allocAt b evs[τ]? = true
    · cases hev : evs[τ]? with
      | none =>
        simp [allocAt, hev] at halloc
      | some e =>
        cases e with
        | alloc c₁ b₁ s₁ g₁ o₁ l₁ k₁ p₁ du ly shp =>
          simp only [allocAt, hev] at halloc
          have hb1 : b₁ = b := by
            have := decide_eq_true_iff.mp halloc
            exact this
          subst hb1
          simp only [Execution.cellsStep, hev, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_true] at h
          obtain ⟨rfl, rfl, -⟩ := h
          refine ⟨τ, c₁, o₁, l₁, k₁, p₁, du, ly, shp, by omega, ?_, Or.inl hev⟩
          rw [hlast]
          simp [allocAt, hev, allocKey]
        | allocFresh c₁ b₁ s₁ g₁ o₁ l₁ k₁ p₁ du ly shp cv =>
          simp only [allocAt, hev] at halloc
          have hb1 : b₁ = b := by
            have := decide_eq_true_iff.mp halloc
            exact this
          subst hb1
          simp only [Execution.cellsStep, hev, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_true] at h
          obtain ⟨rfl, rfl, -⟩ := h
          refine ⟨τ, c₁, o₁, l₁, k₁, p₁, du, ly, shp, by omega, ?_, Or.inr ⟨cv, hev⟩⟩
          rw [hlast]
          simp [allocAt, hev, allocKey]
        | _ => simp [allocAt, hev] at halloc
    · have hτ : ∃ st', (Execution.ofList evs domB dR).cellsAt τ b = some (sz, g, st') := by
        cases hev : evs[τ]? with
        | none =>
          refine ⟨st, ?_⟩
          simpa [Execution.cellsStep, hev] using h
        | some e =>
          cases e with
          | alloc c₁ b₁ s₁ g₁ o₁ l₁ k₁ p₁ du ly shp =>
            by_cases hb1 : b = b₁
            · subst hb1
              simp [allocAt, hev] at halloc
            · refine ⟨st, ?_⟩
              simpa [Execution.cellsStep, hev, hb1] using h
          | allocFresh c₁ b₁ s₁ g₁ o₁ l₁ k₁ p₁ du ly shp cv =>
            by_cases hb1 : b = b₁
            · subst hb1
              simp [allocAt, hev] at halloc
            · refine ⟨st, ?_⟩
              simpa [Execution.cellsStep, hev, hb1] using h
          | free c₁ hh d shp =>
            by_cases hb1 : b = hh.base
            · cases hcτ : (Execution.ofList evs domB dR).cellsAt τ b with
              | none =>
                simp only [Execution.cellsStep, hev, if_pos hb1, hcτ, Option.map_none, reduceCtorEq] at h
              | some cell =>
                obtain ⟨sz', g', st'⟩ := cell
                refine ⟨st', ?_⟩
                simp only [Execution.cellsStep, hev, if_pos hb1, hcτ, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, -⟩ := h
                first | exact hcτ | rfl
            · refine ⟨st, ?_⟩
              simpa [Execution.cellsStep, hev, hb1] using h
          | quarantine c₁ hh =>
            by_cases hb1 : b = hh.base
            · cases hcτ : (Execution.ofList evs domB dR).cellsAt τ b with
              | none =>
                simp only [Execution.cellsStep, hev, if_pos hb1, hcτ, Option.map_none, reduceCtorEq] at h
              | some cell =>
                obtain ⟨sz', g', st'⟩ := cell
                refine ⟨st', ?_⟩
                simp only [Execution.cellsStep, hev, if_pos hb1, hcτ, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, -⟩ := h
                first | exact hcτ | rfl
            · refine ⟨st, ?_⟩
              simpa [Execution.cellsStep, hev, hb1] using h
          | revoke c₁ hh =>
            by_cases hb1 : b = hh.base
            · cases hcτ : (Execution.ofList evs domB dR).cellsAt τ b with
              | none =>
                simp only [Execution.cellsStep, hev, if_pos hb1, hcτ, Option.map_none, reduceCtorEq] at h
              | some cell =>
                obtain ⟨sz', g', st'⟩ := cell
                refine ⟨st', ?_⟩
                simp only [Execution.cellsStep, hev, if_pos hb1, hcτ, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, -⟩ := h
                first | exact hcτ | rfl
            · refine ⟨st, ?_⟩
              simpa [Execution.cellsStep, hev, hb1] using h
          | crash =>
            cases hcτ : (Execution.ofList evs domB dR).cellsAt τ b with
            | none =>
              simp only [Execution.cellsStep, hev, hcτ, Option.map_none, reduceCtorEq] at h
            | some cell =>
              obtain ⟨sz', g', st'⟩ := cell
              refine ⟨st', ?_⟩
              simp only [Execution.cellsStep, hev, hcτ, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, -⟩ := h
              first | exact hcτ | rfl
          | _ =>
            refine ⟨st, ?_⟩
            simpa [Execution.cellsStep, hev] using h
      obtain ⟨st', hτ⟩ := hτ
      obtain ⟨a, c, o, l, k, pp, du, ly, shp, ha, hlk, hev'⟩ := ih b sz g st' hτ
      refine ⟨a, c, o, l, k, pp, du, ly, shp, by omega, ?_, hev'⟩
      rw [hlast]
      simp [halloc, hlk]

/-- A fresh creation that does not keep its contents (`State.keeps` false in A) is not a keeping
    creation over B either: the previous cell at its base, if the durable region is recreated exactly,
    does not flow into it. -/
theorem not_keeps_premise {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat}
    (E : EmitCtx s c evs pre domB dR τ) {base size label kind : Nat} {exec : Bool}
    (hkeep : s.keeps c base size label (kindOf kind) exec = false)
    (hτfresh : ∃ c₁ o₁ l₁ k₁ p₁ du ly shp cv, evs[τ]? =
      some (.allocFresh c₁ base size (((s.cells base).elim 0 (fun cell => cell.gen + 1))) o₁ l₁ k₁ p₁ du ly shp cv)) :
    ∀ b n, (Execution.ofList evs domB dR).durRegion = some (b, n) → base = b → size = n →
      ∀ a' o' l' k' p', a' ≠ τ →
        (Execution.ofList evs domB dR).Created a' base size
          (((s.cells base).elim 0 (fun cell => cell.gen + 1)) - 1) o' l' k' p' →
        ¬ (Flows l' label ∧ o' = s.dom c ∧ k' = (cellKindOf kind).withExec exec) := by
  intro b n hdur hb hn a' o' l' k' p' hne hcr ⟨hfl, how, hkind⟩
  have hdurS : s.durRegion = some (b, n) := by rw [E.durEq]; exact hdur
  cases hc : s.cells base with
  | none =>
    have hlk : lastKeyAt pre base τ = none := by
      have h := E.vis.labels base
      rw [hc, E.hlen] at h
      simpa using h.symm
    have hgen : (((s.cells base).elim 0 (fun cell => cell.gen + 1)) - 1) = 0 := by rw [hc]; rfl
    rcases Nat.lt_or_ge a' τ with hlt | hge
    · have hfind : ((List.range τ).reverse.find? (fun a => allocAt base pre[a]?)) = none := by
        by_contra hne
        obtain ⟨a0, hf⟩ := Option.ne_none_iff_exists.mp hne
        have hmem := List.mem_of_find?_eq_some hf.symm
        have ha0τ : a0 < τ := by
          rwa [List.mem_reverse, List.mem_range] at hmem
        have hpa : allocAt base pre[a0]? = true := List.find?_some (p := fun a => allocAt base pre[a]?) hf.symm
        unfold lastKeyAt at hlk
        rw [hf.symm] at hlk
        simp only [Option.bind_some] at hlk
        cases hev : pre[a0]? with
        | none => simp [allocAt, hev] at hpa
        | some e =>
          cases e <;> simp [allocAt, allocKey, hev] at hpa hlk
      rw [List.find?_eq_none] at hfind
      have hcontra := hfind a' (by simp [List.mem_reverse, List.mem_range, hlt])
      rcases hcr with ⟨c₂, du₂, ly₂, shp₂, hev⟩ | ⟨c₂, du₂, ly₂, shp₂, cv₂, hev⟩ <;>
        rw [hgen] at hev
      · have hev' : evs[a']? = some (.alloc c₂ base size 0 o' l' k' p' du₂ ly₂ shp₂) := hev
        exact hcontra (by rw [E.hpre a' hlt, hev']; simp [allocAt])
      · have hev' : evs[a']? = some (.allocFresh c₂ base size 0 o' l' k' p' du₂ ly₂ shp₂ cv₂) := hev
        exact hcontra (by rw [E.hpre a' hlt, hev']; simp [allocAt])
    · obtain ⟨c₁, o₁, l₁, k₁, p₁, du₁, ly₁, shp₁, cv₁, hτev⟩ := hτfresh
      have hgen0 : (((s.cells base).elim 0 (fun cell => cell.gen + 1)) - 1) = 0 := by rw [hc]; rfl
      have hevτ : (Execution.ofList evs domB dR).event τ =
          some (.allocFresh c₁ base size 0 o₁ l₁ k₁ p₁ du₁ ly₁ shp₁ cv₁) := by
        rw [hc] at hτev
        exact hτev
      rcases hcr with ⟨c₂, du₂, ly₂, shp₂, hev⟩ | ⟨c₂, du₂, ly₂, shp₂, cv₂, hev⟩
      · rw [hgen0] at hev
        exact E.fresh a' τ c₂ c₁ base size size 0 o' o₁ l' l₁ k' k₁ p' p₁ du₂ du₁ ly₂ ly₁ shp₂ shp₁ (fun _ => 0) cv₁
          hne (Or.inl hev) (Or.inr hevτ)
      · rw [hgen0] at hev
        exact E.fresh a' τ c₂ c₁ base size size 0 o' o₁ l' l₁ k' k₁ p' p₁ du₂ du₁ ly₂ ly₁ shp₂ shp₁ cv₂ cv₁
          hne (Or.inr hev) (Or.inr hevτ)
  | some cell =>
    have hlk : lastKeyAt pre base τ = some (cell.label, cell.owner, toCellKind cell.kind cell.exec) := by
      have h := E.vis.labels base
      rw [hc, E.hlen] at h
      simpa [cellKey] using h.symm
    have hcells : (Execution.ofList evs domB dR).cellsAt τ base = some (cell.size, cell.gen, cell.state) := by
      rw [E.cells base, hc]
      rfl
    obtain ⟨a0, c₁, o₁, l₁, k₁, p₁, du₁, ly₁, shp₁, ha0, hlk0, hev0⟩ :=
      cellsAt_some_creation τ base cell.size cell.gen cell.state hcells
    have hlkEq : lastKeyAt evs base τ = lastKeyAt pre base τ := by
      show (lastWhere τ (fun a => allocAt base evs[a]?)).bind (fun a => allocKey evs[a]?) =
        (lastWhere τ (fun a => allocAt base pre[a]?)).bind (fun a => allocKey pre[a]?)
      rw [lastWhere_congr (fun a ha => by rw [← E.hpre a ha])]
      cases hw : lastWhere τ (fun a => allocAt base pre[a]?) with
      | none => rfl
      | some a1 =>
        have ha1 : a1 < τ := (lastWhere_some hw).1
        show allocKey evs[a1]? = allocKey pre[a1]?
        rw [← E.hpre a1 ha1]
    have htriple : (l₁, o₁, k₁) = (cell.label, cell.owner, toCellKind cell.kind cell.exec) := by
      have h1 : lastKeyAt evs base τ = some (l₁, o₁, k₁) := hlk0
      rw [hlkEq] at h1
      rw [hlk] at h1
      exact (Option.some.inj h1).symm
    have haa : a' = a0 := by
      by_contra hne2
      have hgen : (((s.cells base).elim 0 (fun cell => cell.gen + 1)) - 1) = cell.gen := by
        rw [hc]; simp
      rcases hcr with ⟨c₂, du₂, ly₂, shp₂, hev⟩ | ⟨c₂, du₂, ly₂, shp₂, cv₂, hev⟩
      · rw [hgen] at hev
        rcases hev0 with hev0 | ⟨cv0, hev0⟩
        · exact E.fresh a' a0 c₂ c₁ base size cell.size cell.gen o' o₁ l' l₁ k' k₁ p' p₁ du₂ du₁ ly₂ ly₁ shp₂ shp₁
            (fun _ => 0) (fun _ => 0) hne2 (Or.inl hev) (Or.inl hev0)
        · exact E.fresh a' a0 c₂ c₁ base size cell.size cell.gen o' o₁ l' l₁ k' k₁ p' p₁ du₂ du₁ ly₂ ly₁ shp₂ shp₁
            (fun _ => 0) cv0 hne2 (Or.inl hev) (Or.inr hev0)
      · rw [hgen] at hev
        rcases hev0 with hev0 | ⟨cv0, hev0⟩
        · exact E.fresh a' a0 c₂ c₁ base size cell.size cell.gen o' o₁ l' l₁ k' k₁ p' p₁ du₂ du₁ ly₂ ly₁ shp₂ shp₁
            cv₂ (fun _ => 0) hne2 (Or.inr hev) (Or.inl hev0)
        · exact E.fresh a' a0 c₂ c₁ base size cell.size cell.gen o' o₁ l' l₁ k' k₁ p' p₁ du₂ du₁ ly₂ ly₁ shp₂ shp₁
            cv₂ cv0 hne2 (Or.inr hev) (Or.inr hev0)
    subst haa
    have hcell : cell.label = l' ∧ cell.owner = o' ∧ toCellKind cell.kind cell.exec = k' := by
      have hcomp : l₁ = l' ∧ o₁ = o' ∧ k₁ = k' := by
        have hkey : allocKey evs[a']? = some (l', o', k') := by
          show allocKey ((Execution.ofList evs domB dR).event a') = _
          rcases hcr with ⟨c₂, du₂, ly₂, shp₂, hev⟩ | ⟨c₂, du₂, ly₂, shp₂, cv₂, hev⟩ <;>
            simp [allocKey, hev]
        have hkey0 : allocKey evs[a']? = some (l₁, o₁, k₁) := by
          rcases hev0 with hev0 | ⟨cv0, hev0⟩ <;> simp [allocKey, hev0]
        rw [hkey] at hkey0
        simp only [Option.some.injEq, Prod.mk.injEq] at hkey0
        obtain ⟨h1, h2, h3⟩ := hkey0
        exact ⟨h1.symm, h2.symm, h3.symm⟩
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. |>.mp htriple
      exact ⟨hcomp.1, hcomp.2.1, hcomp.2.2⟩

    have hkeeps : s.keeps c base size label (kindOf kind) exec = true := by
      unfold State.keeps
      rw [hdurS, hc]
      simp only [hb, hn]
      unfold Cell.keepsFor
      rw [hcell.1, hcell.2.1]
      simp only [decide_eq_true hfl, decide_eq_true how, Bool.true_and]
      have hkindParts : cell.kind = kindOf kind ∧ (kindOf kind = .data → cell.exec = exec) := by
        have hk2 : toCellKind cell.kind cell.exec = (cellKindOf kind).withExec exec := hcell.2.2.trans hkind
        obtain ⟨szc, ownc, genc, labc, kindc, purpc, stc, layc, execc⟩ := cell
        rcases (show kind = 0 ∨ kind = 1 ∨ 2 ≤ kind by omega) with rfl | rfl | hk2bound
        · cases kindc <;> cases execc <;> cases exec <;>
            simp [cellKindOf, toCellKind, CellKind.withExec, kindOf] at hk2 ⊢
        · cases kindc <;> cases execc <;> cases exec <;>
            simp [cellKindOf, toCellKind, CellKind.withExec, kindOf] at hk2 ⊢
        · obtain ⟨k', rfl⟩ : ∃ k', kind = k' + 2 := ⟨kind - 2, by omega⟩
          cases kindc <;> cases execc <;> cases exec <;>
            simp [cellKindOf, toCellKind, CellKind.withExec, kindOf] at hk2 ⊢
      rw [decide_eq_true hkindParts.1, decide_eq_true hkindParts.2]
      rfl
    rw [hkeeps] at hkeep
    cases hkeep

theorem sim_emit {code : Code} {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Step} {l' : Ctl}
    {evs pre : List Ev} {domB : Ctx → Nat} {τ w : Nat} {t : TCtl}
    (hx : Exec hw s c (l.atJoin code) d tl i (some r) l') (hd : d = hw.dur i w (ctlView l i)) (hstop : i ≠ .stop)
    (hrel : CtlRel evs c τ (l.atJoin code) (t.atJoin code.joinAt)) (E : EmitCtx s c evs pre domB dR τ)
    (hτ : evs[τ]? = some (readStep s pre r)) (hms : memorySafeAt s r) (hto : toctouFreeAt s r) (hch : cryptoHygienicAt s r)
    (htl : (Execution.ofList evs domB dR).timelineBefore τ = tl)
    {F : Nat → Nat}
    (hF : ∀ k c' d _rd, k < τ → (Execution.ofList evs domB dR).event k = some (.tick c' d _rd) →
      (Execution.ofList evs domB dR).DomainAt c' k (F k))
    (hel : (Execution.ofList evs domB dR).elapsedWith F (s.dom c) τ = s.elapsed (s.dom c)) :
    ∃ t', Emits (Execution.ofList evs domB dR) hw (fun ins => hw.dur ins w (ctlView l ins)) c τ (t.atJoin code.joinAt) i (readStep s pre r) t' ∧
      CtlRel evs c (τ + 1) l' t' := by
  subst hd
  have hctl : (l.atJoin code).ctlLab = (t.atJoin code.joinAt).ctlLab := hrel.ctlLab
  have hnc1 : ∀ k, τ ≤ k → k < τ + 1 → evs[k]? ≠ some .crash := by
    intro k h1 h2 he
    have hk : k = τ := by omega
    subst hk
    rw [hτ] at he
    have hr := readStep_crash_inv (Option.some.inj he)
    subst hr
    exact (exec_progStep hx : False)
  have hnext := hrel.next.mono (Nat.le_succ τ) hnc1
  cases hx with
  | alloc k size label kind purpose layout exec base hpos halign _ _ hbnd hdur =>
    refine ⟨_, ?_, (hrel.withCapLab k _ (joinLabel (joinLabel ((l.atJoin code).lab size) (l.atJoin code).ctlLab) s.shapeLab)).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.alloc (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k size label kind purpose layout exec base ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c)
      E.dom (by rw [← hrel.reg]; exact hpos) (by rw [← hrel.reg]; exact halign) (by rw [← hrel.reg]; exact hbnd) (fun b n h => by rw [← hrel.reg]; exact hdur b n (E.durEq.trans h))
      (by rw [E.cells base]; cases hc : s.cells base <;> rfl)
    rw [← toCellKind_kindOf] at hE
    rw [hrel.reg, hrel.lab, hrel.ctlLab, E.shapeEq]
    exact hE
  | allocFresh k size label kind purpose layout exec base content hz hkeep hpos halign hdisj hfreed hbnd hdur =>
    refine ⟨_, ?_, (hrel.withCapLab k _ (joinLabel (joinLabel ((l.atJoin code).lab size) (l.atJoin code).ctlLab) s.shapeLab)).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.allocFresh (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k size label kind purpose layout exec base ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c) content
      hz E.dom (by rw [← hrel.reg]; exact hpos) (by rw [← hrel.reg]; exact halign) (by rw [← hrel.reg]; exact hbnd)
      (fun b n h => by rw [← hrel.reg]; exact hdur b n (E.durEq.trans h))
      (fun b n hdur hb hn => not_keeps_premise E (by rw [← hrel.reg]; exact hkeep)
        ⟨c, s.dom c, label, toCellKind (kindOf kind) exec, purpose,
          hw.dur (.alloc k size label kind purpose layout exec) w (ctlView l (.alloc k size label kind purpose layout exec)),
          layout, joinLabel ((l.atJoin code).lab size) ((l.atJoin code).ctlLab), content,
          by rw [hτ]; simp only [readStep, hrel.reg]⟩ b n hdur hb hn)
      (by rw [E.cells base]; cases hc : s.cells base <;> rfl)
    rw [← toCellKind_kindOf] at hE
    rw [hrel.reg, hrel.lab, hrel.ctlLab, E.shapeEq]
    exact hE
  | allocFail k size label kind purpose layout exec =>
    refine ⟨{ (t.atJoin code.joinAt) with cap := fun r => if r = k then noHandle else (t.atJoin code.joinAt).cap r, capLab := fun r => if r = k then joinLabel (joinLabel ((l.atJoin code).lab size) (l.atJoin code).ctlLab) s.shapeLab else (t.atJoin code.joinAt).capLab r, pc := (t.atJoin code.joinAt).pc + 1 }, ?_,
      (hrel.withCapLab k noCap (joinLabel (joinLabel ((l.atJoin code).lab size) (l.atJoin code).ctlLab) s.shapeLab)).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.allocFail (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k size label kind purpose layout exec
    rw [← toCellKind_kindOf] at hE
    rw [hrel.reg, hrel.lab, hrel.ctlLab, E.shapeEq]
    exact hE
  | allocS k st size label kind purpose layout exec base hpos halign _ _ hbnd hdur =>
    refine ⟨_, ?_, ((hrel.withCapLab k _ (joinLabel (joinLabel ((l.atJoin code).lab size) (l.atJoin code).ctlLab) s.shapeLab)).set st 1 (joinLabel (joinLabel ((l.atJoin code).lab size) (l.atJoin code).ctlLab) s.shapeLab)).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.allocS (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k st size label kind purpose layout exec base ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c)
      E.dom (by rw [← hrel.reg]; exact hpos) (by rw [← hrel.reg]; exact halign) (by rw [← hrel.reg]; exact hbnd) (fun b n h => by rw [← hrel.reg]; exact hdur b n (E.durEq.trans h))
      (by rw [E.cells base]; cases hc : s.cells base <;> rfl)
    rw [← toCellKind_kindOf] at hE
    rw [hrel.reg, hrel.lab, hrel.ctlLab, E.shapeEq]
    exact hE
  | allocSFresh k st size label kind purpose layout exec base content hz hkeep hpos halign hdisj hfreed hbnd hdur =>
    refine ⟨_, ?_, ((hrel.withCapLab k _ (joinLabel (joinLabel ((l.atJoin code).lab size) (l.atJoin code).ctlLab) s.shapeLab)).set st 1 (joinLabel (joinLabel ((l.atJoin code).lab size) (l.atJoin code).ctlLab) s.shapeLab)).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.allocSFresh (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k st size label kind purpose layout exec base ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c) content
      hz E.dom (by rw [← hrel.reg]; exact hpos) (by rw [← hrel.reg]; exact halign) (by rw [← hrel.reg]; exact hbnd)
      (fun b n h => by rw [← hrel.reg]; exact hdur b n (E.durEq.trans h))
      (fun b n hdur hb hn => not_keeps_premise E (by rw [← hrel.reg]; exact hkeep)
        ⟨c, s.dom c, label, toCellKind (kindOf kind) exec, purpose,
          hw.dur (.allocS k st size label kind purpose layout exec) w (ctlView l (.allocS k st size label kind purpose layout exec)),
          layout, joinLabel ((l.atJoin code).lab size) ((l.atJoin code).ctlLab), content,
          by rw [hτ]; simp only [readStep, hrel.reg]⟩ b n hdur hb hn)
      (by rw [E.cells base]; cases hc : s.cells base <;> rfl)
    rw [← toCellKind_kindOf] at hE
    rw [hrel.reg, hrel.lab, hrel.ctlLab, E.shapeEq]
    exact hE
  | allocSFail k st size label kind purpose layout exec =>
    refine ⟨_, ?_, ((hrel.withCapLab k noCap (joinLabel (joinLabel ((l.atJoin code).lab size) (l.atJoin code).ctlLab) s.shapeLab)).set st 0 (joinLabel (joinLabel ((l.atJoin code).lab size) (l.atJoin code).ctlLab) s.shapeLab)).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.allocSFail (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k st size label kind purpose layout exec
    rw [← toCellKind_kindOf] at hE
    rw [hrel.reg, hrel.lab, hrel.ctlLab, E.shapeEq]
    exact hE
  | allocP k st pages label purpose base hpos halign _ _ hbnd hdur =>
    refine ⟨_, ?_, ((hrel.withCapLab k _ (joinLabel (joinLabel ((l.atJoin code).lab pages) (l.atJoin code).ctlLab) s.shapeLab)).set st 1
      (joinLabel (joinLabel ((l.atJoin code).lab pages) (l.atJoin code).ctlLab) s.shapeLab)).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.allocP (x := Execution.ofList evs domB dR) (hw := hw)
      (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k st pages label purpose base ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c)
      E.dom (by rw [← hrel.reg]; exact hpos) halign (by rw [← hrel.reg]; exact hbnd)
      (fun b n h => by rw [← hrel.reg]; exact hdur b n (E.durEq.trans h))
      (by rw [E.cells base]; cases hc : s.cells base <;> rfl)
    rw [hrel.reg, hrel.lab, hrel.ctlLab, E.shapeEq]
    exact hE
  | allocPFresh k st pages label purpose base content hz hkeep hpos halign hdisj hfreed hbnd hdur =>
    refine ⟨_, ?_, ((hrel.withCapLab k _ (joinLabel (joinLabel ((l.atJoin code).lab pages) (l.atJoin code).ctlLab) s.shapeLab)).set st 1
      (joinLabel (joinLabel ((l.atJoin code).lab pages) (l.atJoin code).ctlLab) s.shapeLab)).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.allocPFresh (x := Execution.ofList evs domB dR) (hw := hw)
      (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k st pages label purpose base ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c) content
      hz E.dom (by rw [← hrel.reg]; exact hpos) halign (by rw [← hrel.reg]; exact hbnd)
      (fun b n h => by rw [← hrel.reg]; exact hdur b n (E.durEq.trans h))
      (fun b n hdur hb hn => not_keeps_premise E (by rw [← hrel.reg]; exact hkeep)
        ⟨c, s.dom c, label, toCellKind (kindOf 0) false, purpose,
          hw.dur (.allocP k st pages label purpose) w (ctlView l (.allocP k st pages label purpose)),
          rawLayout (((l.atJoin code).reg pages) * hw.pageWords),
          joinLabel ((l.atJoin code).lab pages) ((l.atJoin code).ctlLab), content,
          by rw [hτ]; simp only [readStep, hrel.reg, kindOf]⟩ b n hdur hb hn)
      (by rw [E.cells base]; cases hc : s.cells base <;> rfl)
    rw [hrel.reg, hrel.lab, hrel.ctlLab, E.shapeEq]
    exact hE
  | allocPFail k st pages label purpose =>
    refine ⟨_, ?_, ((hrel.withCapLab k noCap (joinLabel (joinLabel ((l.atJoin code).lab pages) (l.atJoin code).ctlLab) s.shapeLab)).set st 0
      (joinLabel (joinLabel ((l.atJoin code).lab pages) (l.atJoin code).ctlLab) s.shapeLab)).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.allocPFail (x := Execution.ofList evs domB dR) (hw := hw)
      (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k st pages label purpose
    rw [hrel.reg, hrel.lab, hrel.ctlLab, E.shapeEq]
    exact hE
  | free k =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    obtain ⟨⟨_, cell, hcell, hstL, hgen⟩, _⟩ := hms
    have hcl := hrel.cap k ▸ E.cl (l.cap k) cell hcell hgen (by rw [hstL]; decide)
    have hE := Emits.free (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k (cellLabel s (l.cap k)) hcl
    rw [← hrel.cap k, ← hrel.capLab, ← hrel.ctlLab] at hE
    exact hE
  | load r k off order ty width =>
    have hloc : (t.atJoin code.joinAt).addr k off = ((l.atJoin code).addr k off) := by
      show wrapLoc (((t.atJoin code.joinAt).cap k).base + (t.atJoin code.joinAt).reg off) =
        wrapLoc (((l.atJoin code).cap k).loc + (l.atJoin code).reg off)
      rw [← hrel.cap k, ← hrel.reg]
      rfl
    obtain ⟨⟨_, cell, hcell, hstL, hgen⟩, _⟩ := hms
    have hcl := hrel.cap k ▸ E.cl (l.cap k) cell hcell hgen (by rw [hstL]; decide)
    refine ⟨((t.atJoin code.joinAt).put r (s.word (l.addr k off)) (joinLabel (joinLabel (cellLabel s (l.cap k)) ((l.atJoin code).lab off)) (joinLabel ((l.atJoin code).capLab k) (l.atJoin code).ctlLab))).next, ?_,
      (hrel.set _ _ _).next.mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.load (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) r k off order ty width (visibleUpdate s.durRegion pre (l.addr k off)) (s.word (l.addr k off))
      (cellLabel s (l.cap k)) (readValue_of E _)
      (fun w hw => by have h := readsAt_of E (l.addr k off); rw [hw] at h; exact h.2.2.1) hcl
    rw [hloc, ← hrel.cap k, ← hrel.lab, ← hrel.capLab, ← hctl] at hE
    exact hE
  | store k off v order ty width auth =>
    have hloc : (t.atJoin code.joinAt).addr k off = ((l.atJoin code).addr k off) := by
      show wrapLoc (((t.atJoin code.joinAt).cap k).base + (t.atJoin code.joinAt).reg off) =
        wrapLoc (((l.atJoin code).cap k).loc + (l.atJoin code).reg off)
      rw [← hrel.cap k, ← hrel.reg]
      rfl
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hreal : ∀ q, auth = some q → ∃ m, newestReceived s c (l.reg q) = some m := by
      intro q hq
      subst hq
      exact newestReceived_some_of rfl hto.1
    have hE := Emits.store (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k off v order ty width auth ((authMsg s c l auth).bind (answerIndex pre c))
      (authIdx_take hrel E hτ rfl rfl auth hreal)
    rw [hloc, ← hrel.cap k, ← hrel.reg, ← hrel.lab, ← hrel.capLab, ← hctl] at hE
    exact hE
  | swap r k off v order ty width =>
    have hloc : (t.atJoin code.joinAt).addr k off = ((l.atJoin code).addr k off) := by
      show wrapLoc (((t.atJoin code.joinAt).cap k).base + (t.atJoin code.joinAt).reg off) =
        wrapLoc (((l.atJoin code).cap k).loc + (l.atJoin code).reg off)
      rw [← hrel.cap k, ← hrel.reg]
      rfl
    obtain ⟨⟨_, cell, hcell, hstL, hgen⟩, _⟩ := hms
    have hcl := hrel.cap k ▸ E.cl (l.cap k) cell hcell hgen (by rw [hstL]; decide)
    refine ⟨((t.atJoin code.joinAt).put r (s.word (l.addr k off)) (joinLabel (joinLabel (cellLabel s (l.cap k)) ((l.atJoin code).lab off)) (joinLabel ((l.atJoin code).capLab k) (l.atJoin code).ctlLab))).next, ?_,
      (hrel.set _ _ _).next.mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.swap (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) r k off v order ty width (visibleUpdate s.durRegion pre (l.addr k off))
      (s.word (l.addr k off)) (cellLabel s (l.cap k)) (readValue_of E _)
      (fun w hw => by have h := readsAt_of E (l.addr k off); rw [hw] at h; exact h.2.2.1) hcl
    rw [hloc, ← hrel.cap k, ← hrel.reg, ← hrel.lab, ← hrel.capLab, ← hctl] at hE
    exact hE
  | fence order => exact ⟨_, Emits.fence order, hnext⟩
  | send qid payload label channel released auth =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hreal : ∀ q, auth = some q → ∃ m, newestReceived s c (l.reg q) = some m := by
      intro q hq
      subst hq
      exact newestReceived_some_of rfl hto.1
    have hE := Emits.send (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) qid payload label channel released auth ((authMsg s c l auth).bind (answerIndex pre c))
      (authIdx_take hrel E hτ rfl rfl auth hreal)
    rw [← hrel.reg, ← hrel.lab, ← hrel.rel, ← hctl] at hE
    exact hE
  | ask qid =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    rw [hrel.reg]
    exact Emits.ask qid
  | grant k dst auth =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hreal : ∀ q, auth = some q → ∃ m, newestReceived s c (l.reg q) = some m := by
      intro q hq
      subst hq
      exact newestReceived_some_of rfl hto.1
    have hE := Emits.grant (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k dst auth ((authMsg s c l auth).bind (answerIndex pre c)) (authIdx_take hrel E hτ rfl rfl auth hreal)
    rw [← hrel.reg, ← hrel.cap k, ← hrel.capLab, ← hctl, E.createdLab] at hE
    exact hE
  | quarantine k =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hE := Emits.quarantine (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c)
      (i := τ) (t := t.atJoin code.joinAt) k
    rw [← hrel.cap k] at hE
    exact hE
  | revoke k =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hE := Emits.revoke (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k
    rw [← hrel.cap k] at hE
    exact hE
  | erase k =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hE := Emits.erase (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k
    rw [← hrel.cap k] at hE
    exact hE
  | persist k =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hE := Emits.persist (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c)
      (i := τ) (t := t.atJoin code.joinAt) k
    rw [← hrel.cap k] at hE
    exact hE
  | protect k =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hE := Emits.protect (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c)
      (i := τ) (t := t.atJoin code.joinAt) k
    rw [← hrel.cap k] at hE
    exact hE
  | spawn r dom =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    rw [hrel.reg]
    exact Emits.spawn r dom
  | join r _ =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    rw [hrel.reg]
    exact Emits.join r
  | preempt r hne =>
    refine ⟨_, ?_, (hrel.set r (distinct (s.held (l.reg r))).length (joinLabel (1 <<< 64) (l.atJoin code).ctlLab)).next.mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.preempt (x := Execution.ofList evs domB dR) (hw := hw)
      (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ) (t := t.atJoin code.joinAt) r (by rw [← hrel.reg]; exact hne.1)
      (by rw [← hrel.reg]; simp only [Execution.ofList]; exact E.startedB (l.reg r) hne.2.1)
      (by rw [← hrel.reg]; simp only [Execution.ofList]; exact E.endedB (l.reg r) hne.2.2.1)
      ⟨fun ll rk hl => hne.2.2.2.1 ll rk (by
        have hf : ((Execution.ofList evs domB dR).locksAt τ) ll = s.locks ll :=
          congrFun E.locksAt ll
        rw [← hf, hl, hrel.reg]),
       fun ll => by
        have hf := congrArg (fun p => p.1 ((t.atJoin code.joinAt).reg r) ll) E.ticketsAt
        rw [hf, ← hrel.reg]
        exact hne.2.2.2.2 ll⟩
    rw [← hrel.reg, ← hctl, E.held, distinct_map_toHandle, List.length_map] at hE
    exact hE
  | stop => exact absurd rfl hstop
  | switchDomain dom => exact ⟨_, Emits.switchDomain dom, hrel.cleared.mono (Nat.le_succ τ) hnc1⟩
  | clock r v hiv =>
    refine ⟨_, Emits.clock r v ⟨s.dom c, E.dom, fun hiso => by rw [htl]; exact hiv.2 hiso,
        fun hiso => ⟨F, hF, by rw [hel]; exact hiv.1 hiso⟩⟩, ?_⟩
    rw [← hctl]
    exact (hrel.set r v (joinLabel (1 <<< 64) (l.atJoin code).ctlLab)).next.mono (Nat.le_succ τ) hnc1
  | crypto key nonce purpose algo =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have halgo : authMsg s c l algo = none := hch.2.1
    have hreal : ∀ q, algo = some q → ∃ m, newestReceived s c (l.reg q) = some m := by
      intro q hq
      subst hq
      exfalso
      have hne : authMsg s c l (some q) ≠ none := by
        intro hcon
        cases hn : newestReceived s c (l.reg q) <;> simp only [authMsg, hn, Option.getD, reduceCtorEq] at hcon
      exact hne halgo
    cases nonce with
    | none =>
      have hE := Emits.crypto (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c)
        (i := τ) (t := t.atJoin code.joinAt) key none purpose algo none ((authMsg s c l algo).bind (answerIndex pre c)) none
        (authIdx_take hrel E hτ rfl rfl algo hreal) rfl
      rw [← hrel.cap key] at hE
      exact hE
    | some nr =>
      have hE := Emits.crypto (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c)
        (i := τ) (t := t.atJoin code.joinAt) key (some nr) purpose algo (some ((l.cap nr).loc, s.word (l.cap nr).loc))
        ((authMsg s c l algo).bind (answerIndex pre c))
        (visibleUpdate s.durRegion pre (l.cap nr).loc) (authIdx_take hrel E hτ rfl rfl algo hreal)
        ⟨congrArg Handle.base (hrel.cap nr), readsAt_of E _⟩
      rw [← hrel.cap key] at hE
      exact hE
  | mac r key data purpose =>
    refine ⟨_, ?_, (hrel.setRel r (hw.mac (hw.keyOf (l.cap key).loc (l.cap key).gen) (l.reg data)) (joinLabel (joinLabel ((l.atJoin code).lab data) ((l.atJoin code).capLab key)) (l.atJoin code).ctlLab)).next.mono
      (Nat.le_succ τ) hnc1⟩
    have hE := Emits.mac (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins))
      (c := c) (i := τ) (t := t.atJoin code.joinAt) r key data purpose
    rw [← hrel.cap key, ← hrel.reg, ← hrel.lab, ← hrel.capLab, ← hctl] at hE
    exact hE
  | wrap key dest =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hE := Emits.wrap (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) key dest
    rw [← hrel.cap key, ← hrel.cap dest] at hE
    exact hE
  | lock lk rank _ _ => exact ⟨_, Emits.lock lk rank, hnext⟩
  | lockWait lk rank _ => exact ⟨_, Emits.lockWait lk rank, hrel.mono (Nat.le_succ τ) hnc1⟩
  | unlock lk => exact ⟨_, Emits.unlock lk, hnext⟩
  | ctEq r a b =>
    obtain ⟨⟨_, ca, hca, hstA, hga⟩, ⟨_, cb, hcb, hstB, hgb⟩, _⟩ := hms
    have hla := hrel.cap a ▸ E.cl (l.cap a) ca hca hga (by rw [hstA]; decide)
    have hlb := hrel.cap b ▸ E.cl (l.cap b) cb hcb hgb (by rw [hstB]; decide)
    refine ⟨((t.atJoin code.joinAt).putRel r (if s.word (l.cap a).loc = s.word (l.cap b).loc then 1 else 0)
      (joinLabel (joinLabel (joinLabel (cellLabel s (l.cap a)) (cellLabel s (l.cap b)))
        (joinLabel ((l.atJoin code).capLab a) ((l.atJoin code).capLab b))) (l.atJoin code).ctlLab)).next, ?_,
      (hrel.setRel _ _ _).next.mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.ctEq (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) r a b (s.word (l.cap a).loc) (s.word (l.cap b).loc) (cellLabel s (l.cap a))
      (cellLabel s (l.cap b)) _ _ hla hlb (by rw [← hrel.cap a]; exact readsAt_of E _) (by rw [← hrel.cap b]; exact readsAt_of E _)
    simp only [← hrel.cap a, ← hrel.cap b, ← hrel.capLab, ← hctl] at hE
    exact hE
  | mark p => exact ⟨_, Emits.mark p, hnext⟩
  | require p => exact ⟨_, Emits.require p, hnext⟩
  | assert r =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hE := Emits.assert (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) r
    rw [← hrel.reg] at hE
    exact hE
  | share k dst =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hE := Emits.share (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k dst
    rw [← hrel.cap k, ← hrel.reg, ← hrel.capLab, ← hctl, E.createdLab] at hE
    exact hE

end Gabbro.Core.AB
