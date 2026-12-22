module

public import Core.Trusted.Proofs.AB.NoLeakParts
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

variable {dR : Option (Nat × Nat)}

/-- The handle of A a handle of B names. -/
def ofHandle (h : Handle) : Cap := ⟨h.base, h.gen, h.write⟩

theorem ofHandle_toHandle (cap : Cap) : ofHandle (toHandle cap) = cap := rfl

/-- A context B finds started by the program is started on A. -/
theorem startedAt_read {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {c : Ctx} {i : Nat} (h : (readX dom dR run).StartedAt c i) (hi : i ≤ run.length) :
    ((State.empty dom dR).after (run.take i)).started c = true := by
  have hres := not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic
  rcases h with h0 | ⟨s, c₀, d, hs, hsi, hnc⟩
  · rw [h0]
    exact started_zero dom run hres i hi
  · obtain ⟨hsl, hsr⟩ := reading_at (hs : (readRun (State.empty dom dR) [] run)[s]? = _)
    have hrs : run[s] = .spawn c₀ c d := by
      revert hsr
      generalize run[s] = st
      intro hsr
      cases st <;> cases hsr
      rfl
    have hst : ((State.empty dom dR).after (run.take (s + 1))).started c = true := by
      rw [after_succ _ run hsl, hrs]
      exact apply_spawn_started _ _ _ _
    rcases started_until hres hst i (by omega) hi with h' | ⟨k, h1, h2, h3⟩
    · exact h'
    · rcases h3 with h3 | h3
      · exact absurd ((crash_reading (dR := dR) (dom := dom)).mp h3) ((hnc k (by omega) h2).1)
      · exact absurd ((crashWarm_reading (dR := dR) (dom := dom)).mp h3) ((hnc k (by omega) h2).2)

/-- A handle owed right after an event stays owed to `i` while B sees the context not lose it in between. -/
theorem owes_stays {dom : Ctx → Domain} {run : Run} {s i : Nat} {c : Ctx} {h : Handle}
    (hres : ∀ snap : Snap, Step.restore snap ∉ run)
    (hnl : ∀ k, s < k → k < i → ¬ (readX dom dR run).Loses c h k) (hi : i ≤ run.length) :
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

/-- A handle B finds owed by `c` at `i` is owed by `c` there on A, when the events of `c` before `i` happen
    before `i` and `c` has not ended there. -/
theorem owes_read {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {c : Ctx} {h : Handle} {i : Nat} (ho : (readX dom dR run).Owes c h i) (hil : i < run.length)
    (hown : ∀ k e', k < i → (readX dom dR run).event k = some e' → e'.ctx = c → e'.ofHw = false →
      Hb (readX dom dR run) k i)
    (hnend : ((State.empty dom dR).after (run.take i)).ended c = false) :
    Owes (State.empty dom dR) run i c (ofHandle h) := by
  have hres := not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic
  -- a handle owed right after its giving is still owed at `i`
  have keep : ∀ {c h s i}, (readX dom dR run).Gives c h s → (readX dom dR run).Keeps c h s i → i < run.length →
      (∀ k e', k < i → (readX dom dR run).event k = some e' → e'.ctx = c → e'.ofHw = false →
        Hb (readX dom dR run) k i) →
      ((State.empty dom dR).after (run.take i)).ended c = false →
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
      (not_ended_of_origin hne (fun h => h) rfl)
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
    have hend : ((State.empty dom dR).after (run.take s)).ended c' = false := by
      rcases hor with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨hT, _⟩
      · exact hp
      · exact ho.2.2.2.1
      · cases hT
    have ho1 := ih hsl (fun k e' hks hek hck hfk => Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hks, Or.inl ⟨c, c', hs, e', shp, hev, hek, Or.inl ⟨hck, hfk⟩⟩⟩)))))) hend
    exact keep (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c', hs, shp, hev, hne, hm⟩))))) hk hil hown hnend
      (Owes.force hrs hne ho1)

end Gabbro.Core.AB
