module

public import Core.Trusted.Proofs.AB.NoLeakParts
public import Core.Trusted.Proofs.AB.Inv.Cells
public import Core.Trusted.Proofs.AB.Sim.FreshFreeB
public import Core.Trusted.Proofs.Ref.Owed
public import Core.Trusted.Proofs.Axiomatic.IndepA.Owed

/-
  A handle B finds owed by a context is owed by it on A: each way B's context came to owe it is the same way
  on A, and the handle is kept on A as long as B sees it not lost.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- The handle of A a handle of B names. -/
def ofHandle (h : Handle) : Cap := ⟨h.base, h.gen, h.write⟩

theorem ofHandle_toHandle (cap : Cap) : ofHandle (toHandle cap) = cap := rfl

/-- A handle owed right after an event stays owed to `i` while B sees the context not lose it in between. -/
theorem owes_stays {dom : Ctx → Domain} {run : Run} {s i : Nat} {c : Ctx} {h : Handle}
    (hres : ∀ snap : Snap, Step.restore snap ∉ run)
    (hnl : ∀ k, s < k → k < i → ¬ (readX dom dR ua run).Loses c h k) (hi : i ≤ run.length) :
    ∀ d, s + 1 + d ≤ i → Owes (State.empty dom dR) run (s + 1) c (ofHandle h) →
      Owes (State.empty dom dR) run (s + 1 + d) c (ofHandle h) := by
  intro d
  induction d with
  | zero => intro _ h; exact h
  | succ d ih =>
    intro hd h0
    have hk : s + 1 + d < run.length := by omega
    have ho := ih (by omega) h0
    refine Owes.keep ho ?_
    show ofHandle h ∈ ((State.empty dom dR).after (run.take (s + 1 + d + 1))).held c
    rw [after_succ _ run hk]
    rcases apply_held_keep _ run[s + 1 + d] (fun snap heq => hres snap (heq ▸ List.getElem_mem hk)) ho.held with h' | hl
    · exact h'
    · exact (hnl _ (by omega) (by omega) (loses_read hk hl)).elim

/-- An unended context before a step the program takes in it. -/
theorem not_ended_of_origin {decl : Decl} {hw : Hw} {s : State} {r : Step} (ho : Origin decl hw s r)
    (hout : ¬ OutsideStep decl hw hw.confined hw.faults hw.crashes s r) (ht : r.isTime = false) :
    s.ended r.ctx = false := by
  rcases ho with ⟨c0, _, hend, _, hc0, _⟩ | ho | ⟨hT, _⟩
  · rw [hc0]
    exact hend
  · exact (hout ho).elim
  · rw [ht] at hT
    cases hT

/-- A step whose event touches the cell at `l` touches it. -/
theorem touches_read {s : State} {evs : List Ev} {r : Step} {l : Nat} (h : (readStep s evs r).Touches l) :
    r.Touches l := by
  rcases h with ⟨c, h, h1 | ⟨d, a, shp, h1⟩ | ⟨d, shp, h1⟩, hl⟩ | h | h
  · cases r with
    | ctEq c' a b dur t =>
      rcases h1.2 with rfl | rfl
      · exact Or.inr (Or.inl (Or.inl hl.symm))
      · exact Or.inr (Or.inl (Or.inr hl.symm))
    | access c' via ev a dur => rw [h1.1] at hl; exact Or.inl ⟨via, rfl, hl⟩
    | devWrite c' via ev => rw [h1.1] at hl; exact Or.inl ⟨via, rfl, hl⟩
    | free c' via d shp => rw [h1.2] at hl; exact Or.inl ⟨via, rfl, hl⟩
    | quarantine c' via shp => rw [h1.2] at hl; exact Or.inl ⟨via, rfl, hl⟩
    | protect c' via shp => rw [h1.2] at hl; exact Or.inl ⟨via, rfl, hl⟩
    | crypto c' key n p al d => rw [h1.2] at hl; exact Or.inl ⟨key, rfl, hl⟩
    | wrap c' key dest => rw [h1.2] at hl; exact Or.inl ⟨key, rfl, hl⟩
    | erase c' via => rw [h1.2] at hl; exact Or.inl ⟨via, rfl, hl⟩
    | persist c' via => rw [h1.2] at hl; exact Or.inl ⟨via, rfl, hl⟩
    | revoke c' via shp => rw [h1.2] at hl; exact Or.inl ⟨via, rfl, hl⟩
    | _ => exact absurd h1 (fun h => h)
  · cases r <;> simp only [readStep, reduceCtorEq, Ev.grant.injEq] at h1
    obtain ⟨_, _, rfl, _⟩ := h1
    exact Or.inl ⟨_, rfl, hl⟩
  · cases r <;> simp only [readStep, reduceCtorEq, Ev.share.injEq] at h1
    obtain ⟨_, _, rfl, _⟩ := h1
    exact Or.inl ⟨_, rfl, hl⟩
  · cases r with
    | ctEq c' a b dur t => exact Or.inr (Or.inl h)
    | crypto c' key n p al d =>
      cases n with
      | none => exact absurd h (fun h => h)
      | some n => exact Or.inr (Or.inl h)
    | _ => exact absurd h (fun h => h)
  · cases r with
    | wrap c' key dest => exact Or.inr (Or.inr h)
    | _ => exact absurd h (fun h => h)

/-- The creator A records for a cell the run created before `i` is the context that created it. -/
theorem creator_of_creation {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {a i : Nat} {c' : Ctx} {base gen size o lb : Nat} {kd : CellKind} {p du : Nat} {ly : Nat → Option (Nat × Nat)}
    {shp' : Nat} {kd' : Kind} {ex : Bool} {shp₂ : Nat} (hai : a < i) (hil : i ≤ run.length)
    (hea : (readX dom dR ua run).event a = some (.alloc c' base size gen o lb kd p du ly shp') ∨
      ∃ content, (readX dom dR ua run).event a = some (.allocFresh c' base size gen o lb kd p du ly shp' content))
    (hra : run[a]? = some (.alloc c' base size lb kd' p du ly ex shp₂) ∨
      ∃ content, run[a]? = some (.allocFresh c' base size lb kd' p du ly ex shp₂ content))
    (hgen : gen = (((State.empty dom dR).after (run.take a)).cells base).elim 0 (fun cell => cell.gen + 1)) :
    ((State.empty dom dR).after (run.take i)).creator base gen = c' := by
  have hres := not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic
  rw [hgen]
  rcases creator_until (s₀ := State.empty dom dR) hra (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (i - (a + 1)) (by omega) with hc' |
      ⟨k, c₂, s₂, lb₂, kd₂, p₂, du₂, ly₂, ex₂, shp₂, h1, h2, h3, h4⟩ |
      ⟨k, c₂, s₂, lb₂, kd₂, p₂, du₂, ly₂, ex₂, shp₂, cv₂, h1, h2, h3, h4⟩
  · rw [show a + 1 + (i - (a + 1)) = i by omega] at hc'
    exact hc'
  · exfalso
    have hek : (readX dom dR ua run).event k = some (.alloc c₂ base s₂
        ((((State.empty dom dR).after (run.take k)).cells base).elim 0 (fun cell => cell.gen + 1)) _ _ _ _ _ _ shp₂) :=
      reading_at_step (s₀ := State.empty dom dR) h3
    rw [h4] at hek
    rw [hgen] at hea
    rcases hea with hea | ⟨cv', hea⟩
    · exact reading_freshGen _ run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) a k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) (fun _ => 0) (by omega) (Or.inl hea) (Or.inl hek)
    · exact reading_freshGen _ run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) a k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv' (fun _ => 0) (by omega) (Or.inr hea) (Or.inl hek)
  · exfalso
    have hek : (readX dom dR ua run).event k = some (.allocFresh c₂ base s₂
        ((((State.empty dom dR).after (run.take k)).cells base).elim 0 (fun cell => cell.gen + 1)) _ _ _ _ _ _ shp₂ cv₂) :=
      reading_at_step (s₀ := State.empty dom dR) h3
    rw [h4] at hek
    rw [hgen] at hea
    rcases hea with hea | ⟨cv', hea⟩
    · exact reading_freshGen _ run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) a k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) cv₂ (by omega) (Or.inl hea) (Or.inr hek)
    · exact reading_freshGen _ run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) a k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv' cv₂ (by omega) (Or.inr hea) (Or.inr hek)

/-- A handle B finds owed by `c` at `i` is owed by `c` there on A, when the events of `c` before `i` happen
    before `i` and `c` has not ended there, or every forced exit of `c` before `i` happens before `i`. -/
theorem owes_read {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {c : Ctx} {h : Handle} {i : Nat} (ho : (readX dom dR ua run).Owes c h i) (hil : i < run.length)
    (hown : ∀ k e', k < i → (readX dom dR ua run).event k = some e' → e'.ctx = c → e'.ofHw = false →
      Hb (readX dom dR ua run) k i)
    (hnend : ((State.empty dom dR).after (run.take i)).ended c = false ∨ ∀ k c₀ hs shp, k < i →
      (readX dom dR ua run).event k = some (.preempt c₀ c hs shp) → Hb (readX dom dR ua run) k i) :
    Owes (State.empty dom dR) run i c (ofHandle h) := by
  have hres := not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic
  -- a handle owed right after its giving is still owed at `i`
  have keep : ∀ {c h s i}, (readX dom dR ua run).Gives c h s → (readX dom dR ua run).Keeps c h s i → i < run.length →
      (∀ k e', k < i → (readX dom dR ua run).event k = some e' → e'.ctx = c → e'.ofHw = false →
        Hb (readX dom dR ua run) k i) →
      (((State.empty dom dR).after (run.take i)).ended c = false ∨ ∀ k c₀ hs shp, k < i →
        (readX dom dR ua run).event k = some (.preempt c₀ c hs shp) → Hb (readX dom dR ua run) k i) →
      Owes (State.empty dom dR) run (s + 1) c (ofHandle h) → Owes (State.empty dom dR) run i c (ofHandle h) := by
    intro c h s i hg hk hil hown hnend ho
    have hsi := hR.hb _ _ hk.1
    have := owes_stays hres (kept_between hR hil hg hsi hk.2 hown hnend) (Nat.le_of_lt hil) (i - (s + 1)) (by omega) ho
    rwa [show s + 1 + (i - (s + 1)) = i by omega] at this
  induction ho with
  | @made c h s i hev hw' hk =>
    refine keep ?_ hk hil hown hnend ?_
    · rcases hev with ⟨size, o, lb, kd, pu, du, ly, shp, hev⟩ | ⟨size, o, lb, kd, pu, du, ly, shp, w, hev⟩
      · exact Or.inl ⟨size, o, lb, kd, pu, du, ly, shp, hev, hw'⟩
      · exact Or.inr (Or.inl ⟨size, o, lb, kd, pu, du, ly, shp, w, hev, hw'⟩)
    · rcases hev with ⟨size, o, lb, kd, pu, du, ly, shp, hev⟩ | ⟨size, o, lb, kd, pu, du, ly, shp, w, hev⟩
      · obtain ⟨kd', ex, shp, hrs, hgen, _⟩ := run_alloc_of hev
        exact Owes.made (size := size) hrs rfl hw' hgen
      · obtain ⟨kd', ex, shp, content, hrs, hgen, _⟩ := run_allocFresh_of hev
        exact Owes.made (size := size) hrs rfl hw' hgen
  | @give c h s i d hev hst hk =>
    have hsi := hR.hb _ _ hk.1
    have hd := startedAt_read hR hst (by omega)
    refine keep ?_ hk hil hown hnend ?_
    · rcases hev with ⟨a, shp, hev⟩ | ⟨shp, hev⟩
      · exact Or.inr (Or.inr (Or.inl ⟨d, a, shp, hev⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, shp, hev⟩)))
    · rcases hev with ⟨a, shp, hev⟩ | ⟨shp, hev⟩
      · obtain ⟨cap, a', shp', hrs, hcap⟩ := run_grant_of hev
        subst hcap
        exact Owes.give (Or.inl ⟨a', shp', hrs⟩) hd
      · obtain ⟨cap, shp', hrs, hcap⟩ := run_share_of hev
        subst hcap
        exact Owes.give (Or.inr ⟨shp', hrs⟩) hd
  | @protect c h s i h0 h1 shp hev hb hg hwf _ hb1 hg1 hk ih =>
    have hsi := hR.hb _ _ hk.1
    have hsl : s < run.length := by omega
    obtain ⟨via, hrs, hvia⟩ := run_protect_of hev
    have hrs' : run[s] = .protect c via shp := by
      rw [List.getElem?_eq_getElem hsl] at hrs
      exact Option.some.inj hrs
    have hne := allSteps_at hR.origin hsl
    rw [hrs'] at hne
    have ho1 := ih hsl (fun k e' hks hek hck hfk => Hb.po ⟨hks, _, _, hek, hev, hck, hfk, rfl⟩)
      (Or.inl (not_ended_of_origin hne (fun h => h) rfl))
    refine keep (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, shp, hev, hb, hg, hwf⟩))))) hk hil hown hnend ?_
    have hp := Owes.protect hrs ho1 ((congrArg Handle.base hvia).trans (hb.trans hb1.symm))
      ((congrArg Handle.gen hvia).trans (hg.trans hg1.symm))
    have heq : ({ ofHandle h1 with write := false } : Cap) = ofHandle h := by
      show (⟨h1.base, h1.gen, false⟩ : Cap) = ⟨h.base, h.gen, h.write⟩
      rw [hb1, hg1, hwf]
    rwa [heq] at hp
  | @force c h s i c' hs shp hev hne hm _ hk ih =>
    have hsi := hR.hb _ _ hk.1
    have hsl : s < run.length := by omega
    obtain ⟨_, hst⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[s]? = _)
    obtain ⟨hrr, _⟩ := readStep_preempt_inv hst.symm
    have hrs : run[s]? = some (.preempt c c' shp) := by rw [List.getElem?_eq_getElem hsl, hrr]
    have hor := allSteps_at hR.origin hsl
    rw [hrr] at hor
    have hend : ((State.empty dom dR).after (run.take s)).ended c' = false ∨ ∀ k c₀ hs shp, k < s →
        (readX dom dR ua run).event k = some (.preempt c₀ c' hs shp) → Hb (readX dom dR ua run) k s := by
      rcases hor with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨hT, _⟩
      · exact Or.inl hp
      · rcases ho.2.2.2 with ho | ⟨hdev, hbus, _⟩
        · exact Or.inl ho.1
        · -- the bus side of a device is the only context that forces it out
          refine Or.inr fun k c₀ hs₀ shp₀ hks hek => ?_
          obtain ⟨hkl, hst₀⟩ := reading_at (hek : (readRun (State.empty dom dR) [] run)[k]? = _)
          obtain ⟨hrr₀, _⟩ := readStep_preempt_inv hst₀.symm
          have hoc := allSteps_at hR.guar.outsideCleared hkl
          rw [hrr₀] at hoc
          exact Hb.po ⟨hks, _, _, hek, hev, (hoc.2.1.mp hdev).trans hbus.symm, rfl, rfl⟩
      · cases hT
    have ho1 := ih hsl (fun k e' hks hek hck hfk => Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hks, Or.inl ⟨c, c', hs, e', shp, hev, hek, Or.inl ⟨hck, hfk⟩⟩⟩)))))) hend
    exact keep (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c', hs, shp, hev, hne, hm⟩))))) hk hil hown hnend
      (Owes.force hrs hne ho1)
  | @used c h g s i ev z st hg hk hgs hsi hev hc ht hcell hp =>
    have hgi := hR.hb _ _ hk.1
    have hsi' := hR.hb _ _ hsi
    have hgs' : g ≤ s := by
      rcases hgs with rfl | hgs
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (hR.hb _ _ hgs)
    have hnl := kept_between hR hil hg hgi hk.2 hown hnend
    obtain ⟨hsl, hst⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[s]? = _)
    have hrs : run[s]? = some run[s] := List.getElem?_eq_getElem hsl
    have hctx : run[s].ctx = c := by
      rw [← hc, hst]
      exact (readStep_ctx (allSteps_at (hR.guar.faithful hR.coh) hsl)).symm
    rw [hst] at ht
    obtain ⟨cap, hin, hcap⟩ := gives_to_held hR (by omega) hg
    subst hcap
    have hin' := held_stays hres (fun k h1 h2 => hnl k h1 (by omega)) (by omega : s + 1 ≤ run.length) (s - g)
      (by omega) hin
    rw [show g + 1 + (s - g) = s + 1 by omega] at hin'
    have hcA := cellsAt_after (ua := ua) (dR := dR) dom dom run hres s (Nat.le_of_lt hsl) cap.loc
    rw [show (readX dom dR ua run).cellsAt s cap.loc = some (z, cap.gen, st) from hcell] at hcA
    cases hce : ((State.empty dom dR).after (run.take s)).cells cap.loc with
    | none => rw [hce] at hcA; cases hcA
    | some cell =>
      rw [hce] at hcA
      have hgc : cap.gen = cell.gen := congrArg (fun q => q.2.1) (Option.some.inj hcA)
      obtain ⟨a, c', o, l, k, p, du, ly, shp, has, _, hea⟩ := cellsAt_some_creation s cap.loc z cap.gen st hcell
      have hstart : ((State.empty dom dR).after (run.take s)).started
          (((State.empty dom dR).after (run.take s)).creator cap.loc cap.gen) = true := by
        have hea' : (readX dom dR ua run).event a = some (.alloc c' cap.loc z cap.gen o l k p du ly shp) ∨
            ∃ content, (readX dom dR ua run).event a = some (.allocFresh c' cap.loc z cap.gen o l k p du ly shp content) :=
          hea
        have hcr : ((State.empty dom dR).after (run.take s)).creator cap.loc cap.gen = c' := by
          rcases hea' with he | ⟨cv, he⟩
          · obtain ⟨kd', ex, shp₂, hra, hgen, _⟩ := run_alloc_of he
            exact creator_of_creation hR has (Nat.le_of_lt hsl) (Or.inl he) (Or.inl hra) hgen
          · obtain ⟨kd', ex, shp₂, cv₂, hra, hgen, _⟩ := run_allocFresh_of he
            exact creator_of_creation hR has (Nat.le_of_lt hsl) (Or.inr ⟨cv, he⟩) (Or.inr ⟨cv₂, hra⟩) hgen
        rw [hcr]
        exact startedAt_read hR (hp a c' z o l k p du ly shp hea') (Nat.le_of_lt hsl)
      have hou : Owes (State.empty dom dR) run (s + 1) run[s].ctx cap :=
        Owes.used hrs (touches_read ht) hce hgc (by rw [hctx]; exact hin') hstart
      rw [hctx] at hou
      have := owes_stays (h := toHandle cap) hres (fun k h1 h2 => hnl k (by omega) h2) (Nat.le_of_lt hil) (i - (s + 1))
        (by omega) hou
      rwa [show s + 1 + (i - (s + 1)) = i by omega] at this

end Gabbro.Core.AB
