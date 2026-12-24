module

public import Core.Trusted.Proofs.AB.Runtime.Seen.InLine
public import Core.Trusted.Proofs.AB.Run.Facts
public import Core.Trusted.Proofs.AB.Read.Held
public import Core.Trusted.Proofs.Ref.NonEmpty
public import Core.Trusted.Proofs.AB.Sim.FreshFreeRest
public import Core.Trusted.Proofs.AB.Run.PointA
public import Core.Trusted.Proofs.AB.Sim.FreshFree.FreshFreeRestC2

/-
  At every point of a code run of A that keeps A's guarantees, the facts the simulation of a
  context's step needs hold: what B's `take` and `pick` need at the context's next event, and the facts of an
  event-producing step (`EmitCtx`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- The facts of an event-producing step of a started context `c` at `τ`. -/
theorem emitCtx_of {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (h : RunOk decl hw dom dR run)
    {τ : Nat} (hτ : τ < run.length) {c : Ctx} {e : Ev}
    (he : (readRun (State.empty dom dR) [] run)[τ]? = some e) (hctx : e.ctx = c) (hhw : e.ofHw = false)
    (hst : ((State.empty dom dR).after (run.take τ)).started c = true) :
    EmitCtx ((State.empty dom dR).after (run.take τ)) c (readRun (State.empty dom dR) [] run)
      (readRun (State.empty dom dR) [] (run.take τ)) dom dR ua τ where
  durEq := empty_after_durRegion _ _ _ (fun snap hmem => not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic snap (List.mem_of_mem_take hmem))
  hpre := fun k hk => (reading_get_prefix (State.empty dom dR) run hk (Nat.le_of_lt hτ)).symm
  hlen := readRun_take_length (State.empty dom dR) run (Nat.le_of_lt hτ)
  vis := (vis_run dom run h.guar.memorySafe (h.guar.faithful h.coh) (not_mem_restore_of_cryptoHygienic
      h.guar.cryptoHygienic) (not_mem_undWrite_of_memorySafe h.guar.memorySafe) τ (Nat.le_of_lt hτ)).1
  cl := fun _ _ hc hg hst => cellLabel_agrees (Nat.le_of_lt hτ) (not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic) dom hc hg hst
  dom := domainAt_of h.origin h.guar.confinement h.guar.outsideCleared (h.guar.faithful h.coh) (not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic) he hctx hhw hst
  hb := h.hb
  freshIn := by
    have hms_take : ∀ n, n ≤ run.length → MemorySafe (State.empty dom dR) (run.take n) := by
      intro n hn k st hk
      have hkτ : k < n := by
        have h2 := List.getElem?_eq_some_iff.mp hk
        obtain ⟨h2, -⟩ := h2
        rwa [List.length_take_of_le hn] at h2
      have h1 : run[k]? = some st := by
        rwa [List.getElem?_take_of_lt hkτ] at hk
      have h2 := h.guar.memorySafe k st h1
      rwa [List.take_take, Nat.min_eq_left (Nat.le_of_lt hkτ)]
    have hsτ : MemorySafe (State.empty dom dR) (run.take τ) := hms_take τ (Nat.le_of_lt hτ)
    have heraseτ : EraseCreatedBound dR ua (readRun (State.empty dom dR) [] run) dom τ := by
      intro w c hh hw hev n size owner label kind purpose hcr
      have hpre : (readRun (State.empty dom dR) [] run)[w]? = some (.erase c hh) := hev
      obtain ⟨hwlen, hstep⟩ := reading_at hpre
      have hms := (allSteps_at h.guar.memorySafe hwlen)
      obtain ⟨st, hstw, hstev⟩ : ∃ st, run[w] = st ∧ readStep ((State.empty dom dR).after (run.take w))
          (readRun (State.empty dom dR) [] (run.take w)) st = .erase c hh := by
        refine ⟨run[w], rfl, ?_⟩
        have h1 : (readRun (State.empty dom dR) [] run)[w]? =
            readStep ((State.empty dom dR).after (run.take w)) (readRun (State.empty dom dR) [] (run.take w)) run[w] := by
          rw [readRun_get _ run w hwlen]
        rw [hpre] at h1
        exact (Option.some.inj h1).symm
      subst hstw
      obtain ⟨a0, c₀, o₀, l₀, k₀, p₀, du₀, ly₀, shp₀, szc, ha0, hev0⟩ :
          ∃ a0 c₀ o₀ l₀ k₀ p₀ du₀ ly₀ shp₀ szc, a0 < w ∧
            ((readRun (State.empty dom dR) [] run)[a0]? =
              some (.alloc c₀ hh.base szc hh.gen o₀ l₀ k₀ p₀ du₀ ly₀ shp₀) ∨
             ∃ cv, (readRun (State.empty dom dR) [] run)[a0]? =
              some (.allocFresh c₀ hh.base szc hh.gen o₀ l₀ k₀ p₀ du₀ ly₀ shp₀ cv)) := by
        cases hstw2 : run[w] with
        | erase c' via =>
          rw [hstw2] at hstev hms
          simp only [readStep, Ev.erase.injEq] at hstev
          obtain ⟨rfl, hvia⟩ := hstev
          obtain ⟨⟨_, cell, hcell, -, hgen⟩, -⟩ := hms
          obtain ⟨szc, ownc, genc, labc, kindc, purpc, stc, layc, execc⟩ := cell
          have hhgen : hh.gen = genc := by
            rw [← hvia]
            exact hgen
          have hhbase : hh.base = via.loc := congrArg Handle.base hvia.symm
          have hcells : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).cellsAt w hh.base =
              some (szc, hh.gen, stc) := by
            rw [cellsAt_after dom dom run (not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic) w (Nat.le_of_lt hwlen) hh.base, hhbase, hcell]
            simp only [hhgen, Option.map_some]
          obtain ⟨a1, c1, o1, l1, k1, p1, du1, ly1, shp1, ha1, -, hev1⟩ :=
            cellsAt_some_creation w hh.base szc hh.gen stc hcells
          exact ⟨a1, c1, o1, l1, k1, p1, du1, ly1, shp1, szc, ha1, hev1⟩
        | _ =>
          simp only [readStep, hstw2, ↓reduceCtorEq] at hstev
      have hfres : FreshGen (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) :=
        reading_freshGen (State.empty dom dR) run dom (not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic)
      have ha0app : ∃ (c₁ : Ctx) (o₁ l₁ p₁ du₁ shp₁ : Nat) (k₁ : CellKind) (ly₁ : Nat → Option (Nat × Nat)), (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).Created
          a0 hh.base szc hh.gen o₁ l₁ k₁ p₁ := by
        rcases hev0 with hev0 | ⟨cv0, hev0⟩
        · exact ⟨c₀, o₀, l₀, p₀, du₀, shp₀, k₀, ly₀, Or.inl ⟨c₀, du₀, ly₀, shp₀, hev0⟩⟩
        · exact ⟨c₀, o₀, l₀, p₀, du₀, shp₀, k₀, ly₀, Or.inr ⟨c₀, du₀, ly₀, shp₀, cv0, hev0⟩⟩
      obtain ⟨c₁, o₁, l₁, p₁, du₁, shp₁, k₁, ly₁, hcr0⟩ := ha0app
      have hna : n = a0 := by
        by_contra hne2
        rcases hcr with ⟨c₂, du₂, ly₂, shp₂, hev2⟩ | ⟨c₂, du₂, ly₂, shp₂, cv₂, hev2⟩ <;>
          rcases hcr0 with ⟨c₃, du₃, ly₃, shp₃, hev3⟩ | ⟨c₃, du₃, ly₃, shp₃, cv₃, hev3⟩
        · exact hfres n a0 c₂ c₃ hh.base size szc hh.gen owner o₁ label l₁ kind k₁ purpose p₁ du₂ du₃ ly₂ ly₃ shp₂ shp₃
            (fun _ => 0) (fun _ => 0) hne2 (Or.inl hev2) (Or.inl hev3)
        · exact hfres n a0 c₂ c₃ hh.base size szc hh.gen owner o₁ label l₁ kind k₁ purpose p₁ du₂ du₃ ly₂ ly₃ shp₂ shp₃
            (fun _ => 0) cv₃ hne2 (Or.inl hev2) (Or.inr hev3)
        · exact hfres n a0 c₂ c₃ hh.base size szc hh.gen owner o₁ label l₁ kind k₁ purpose p₁ du₂ du₃ ly₂ ly₃ shp₂ shp₃
            cv₂ (fun _ => 0) hne2 (Or.inr hev2) (Or.inl hev3)
        · exact hfres n a0 c₂ c₃ hh.base size szc hh.gen owner o₁ label l₁ kind k₁ purpose p₁ du₂ du₃ ly₂ ly₃ shp₂ shp₃
            cv₂ cv₃ hne2 (Or.inr hev2) (Or.inr hev3)
      omega
    intro w
    have hf := (freshFree_iff (ua := ua) (domB := dom) (run.take τ) hsτ
      (allSteps_left (rest := run.drop τ) (by rw [List.take_append_drop]; exact h.guar.faithful h.coh)) (fun snap hmem
          => not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic snap (List.mem_of_mem_take hmem)) w).1
    rw [readRun_take_length (State.empty dom dR) run (Nat.le_of_lt hτ)] at hf
    refine hf.trans ?_
    exact (freshIn_congr (fun a ha => reading_get_prefix (State.empty dom dR) run ha (Nat.le_of_lt hτ))
      (by rw [readRun_length]; simp only [List.length_nil, Nat.zero_add]; omega)
      (readRun_take_length (State.empty dom dR) run (Nat.le_of_lt hτ)).ge
      (readRun_take_length (State.empty dom dR) run (Nat.le_of_lt hτ)) heraseτ).symm
  fresh := reading_freshGen (State.empty dom dR) run dom (not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic)
  cov := (vis_run dom run h.guar.memorySafe (h.guar.faithful h.coh) (not_mem_restore_of_cryptoHygienic
      h.guar.cryptoHygienic) (not_mem_undWrite_of_memorySafe h.guar.memorySafe) τ (Nat.le_of_lt hτ)).2.1
  here := by rw [he]; rfl
  take := by
    have hτs : τ < (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).size := by
      show τ < (readRun (State.empty dom dR) [] run).length
      rw [readRun_length]
      simp only [List.length_nil]
      omega
    exact takeFacts_of h (Nat.le_of_lt hτ) (evsFrom_mine hτs he hctx hhw) rfl
  held := fun c' => heldList_read dom dom run c' (not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic) (Nat.le_of_lt hτ)
  locksAt := locksAt_read dom dom run (not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic) (Nat.le_of_lt hτ)
  ticketsAt := ticketsAt_read dom dom run (not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic) (Nat.le_of_lt hτ)
  cells := fun b => cellsAt_after dom dom run (not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic) τ (Nat.le_of_lt hτ) b
  startedB := by
    intro c' hc'
    by_cases hc0 : c' = 0
    · exact Or.inl hc0
    · obtain ⟨k, c0, d, hkτ, hrk, hnk⟩ := started_origin dom run c' hc0 (not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic) τ (Nat.le_of_lt hτ) hc'
      refine Or.inr ⟨k, c0, d, ?_, hkτ, ?_⟩
      · exact reading_at_step hrk
      · intro m hm1 hm2
        refine ⟨fun hev => ?_, fun hev => ?_⟩
        · obtain ⟨_, heq⟩ := reading_at hev
          have hcr : run[m] = .crash := readStep_crash_inv heq.symm
          exact (hnk m hm1 hm2).1 (by rw [List.getElem?_eq_getElem (by omega), hcr])
        · obtain ⟨_, heq⟩ := reading_at hev
          have hcr : run[m] = .crashWarm := readStep_crashWarm_inv heq.symm
          exact (hnk m hm1 hm2).2 (by rw [List.getElem?_eq_getElem (by omega), hcr])
  endedB := by
    intro c' hc' e shp heτ hev
    have hrun : run[e]? = some (.endCtx c' shp) ∨ ∃ c0 shp, run[e]? = some (.preempt c0 c' shp) := by
      rcases hev with hev | ⟨c0, hs, _shp, hev⟩
      · obtain ⟨hel, heq⟩ := reading_at hev
        left
        cases hr : run[e] with
        | endCtx c'' shp2 =>
            rw [hr] at heq
            simp only [readStep] at heq
            cases heq
            rw [List.getElem?_eq_getElem hel, hr]
        | _ =>
            rw [hr] at heq
            simp only [readStep] at heq <;> cases heq
      · obtain ⟨hel, heq⟩ := reading_at hev
        right
        cases hr : run[e] with
        | preempt c1 c2 shp2 =>
            rw [hr] at heq
            simp only [readStep] at heq
            simp only [Ev.preempt.injEq] at heq
            obtain ⟨rfl, rfl, _, _⟩ := heq
            exact ⟨c0, shp2, by rw [List.getElem?_eq_getElem hel, hr]⟩
        | _ =>
            rw [hr] at heq
            simp only [readStep] at heq <;> cases heq
    obtain ⟨k, hek, hkτ, hrk⟩ := ended_crash_origin dom run c' (not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic) τ (Nat.le_of_lt hτ) hc' e shp heτ hrun
    rcases hrk with hrk | hrk
    · exact ⟨k, hek, hkτ, Or.inl (reading_at_step hrk)⟩
    · exact ⟨k, hek, hkτ, Or.inr (reading_at_step hrk)⟩
  shapeEq := shapeLab_after_take (not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic) τ (Nat.le_of_lt hτ)
  createdLab := fun cap => createdLabelAt_after_take (not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic) τ (Nat.le_of_lt hτ) cap
  partOk := fun _ _ _ _ _ hu => reading_part_ok h.guar.memorySafe hu
  noUnd := by
    intro l v i hi
    obtain ⟨hk, hread⟩ := reading_at hi
    have hmem : (run.take τ)[i]'hk ∈ run :=
      List.mem_of_mem_take (List.getElem_mem hk)
    cases hst : (run.take τ)[i]'hk with
    | undWrite l'' v'' =>
      rw [hst] at hread hmem
      dsimp only [readStep] at hread
      injection hread with h1 h2
      subst h1
      subst h2
      exact not_mem_undWrite_of_memorySafe h.guar.memorySafe l v hmem
    | _ =>
      rw [hst] at hread
      dsimp only [readStep] at hread
      cases hread

/-- The nonce value a crypto step of a reading uses is the value of the update the reading names for its
    word (zero, with no certainly surviving update, when it names none). -/
theorem cryptoNonce_reads {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run)
    {i : Nat} {c : Ctx} {key : Handle} {purpose d : Nat} {algo nf : Option Nat} {nl : Nat}
    (he : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event i = some (.crypto c key
      (some (nl, ((State.empty dom dR).after (run.take i)).word nl)) purpose algo d nf)) :
    (∃ w, nf = some w ∧ (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).Updates w nl ∧
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).UpdateValue w nl (((State.empty dom dR).after (run.take i)).word nl) ∧ w < i ∧
      ¬ Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) i w ∧ (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).Survives w nl i ∧
      ∀ u, (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).Updates u nl → Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) w u →
        Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) u i → ¬ (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).SurelySurvives u nl i) ∨
    (nf = none ∧ ((State.empty dom dR).after (run.take i)).word nl = 0 ∧
      ∀ u, (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).Updates u nl → Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) u i →
        ¬ (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).SurelySurvives u nl i) := by
  have hil : i < run.length := (reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)).1
  have hstep : ∃ key' algo', run[i] = .crypto c key' (some nl) purpose algo' d ∧
      nf = visibleUpdate ((State.empty dom dR).after (run.take i)).durRegion
        (readRun (State.empty dom dR) [] (run.take i)) nl := by
    obtain ⟨_, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
    cases hri : run[i] with
    | crypto c' key' nonce' purpose' algo' d' =>
      rw [hri] at hs
      injection hs with hc _ hnonce hp _ hd hnf'
      cases nonce' with
      | none => cases hnonce
      | some nl' =>
        injection hnonce with h2
        injection h2 with h3 _
        subst hc
        subst h3
        subst hp
        subst hd
        exact ⟨key', algo', rfl, hnf'⟩
    | _ =>
      rw [hri] at hs
      cases hs
  obtain ⟨key', algo', hstep_eq, hnf⟩ := hstep
  have hstarted : ((State.empty dom dR).after (run.take i)).started c = true := by
    have ho := allSteps_at hR.origin hil
    rw [hstep_eq] at ho
    rcases ho with ⟨c0, hst, _, _, hc, _⟩ | ho | ⟨ht, _, _, _⟩
    · have hc' : c = c0 := hc
      rw [hc']
      exact hst
    · exact (ho : False).elim
    · cases ht
  have hE := emitCtx_of (ua := ua) hR hil (he : (readRun (State.empty dom dR) [] run)[i]? = _) rfl rfl hstarted
  have hra := readsAt_of hE nl
  rw [hnf]
  cases hv : visibleUpdate ((State.empty dom dR).after (run.take i)).durRegion
      (readRun (State.empty dom dR) [] (run.take i)) nl with
  | none =>
    rw [hv] at hra
    have hs0 : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).seedVal nl = 0 := by
      cases dR with
      | none => rfl
      | some bn =>
        obtain ⟨b, n⟩ := bn
        show (if b ≤ nl ∧ nl < b + n then (0 : Nat) else 0) = 0
        split <;> rfl
    refine Or.inr ⟨rfl, ?_, hra.2⟩
    rw [← hs0]
    exact hra.1
  | some w =>
    rw [hv] at hra
    exact Or.inl ⟨w, rfl, hra.1, hra.2.1, hra.2.2.1, hra.2.2.2.1, hra.2.2.2.2.1, hra.2.2.2.2.2⟩

end Gabbro.Core.AB
