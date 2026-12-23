module

public import Core.Trusted.Proofs.AB.Run.Spec
public import Core.Trusted.Proofs.AB.Run.DomainDet

/- The patched-hardware form of `sim_transient` (the row-29 patched transient case): a transient run
   under the patched fields (no speculation barrier, no code-following speculation, buffer sampling
   and store bypass on) of A is a transient run of B under the same patched fields. The reading facts
   are those of the run under the unpatched hardware, which the patched fields do not touch. -/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat} {t₀ : Ctx → TCtl}

theorem sim_transient_patched {decl : Decl} {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) {c : Ctx} {τ : Nat} (hτl : τ < run.length) {e₀ : Ev}
    (he : (readRun (State.empty dom dR) [] run)[τ]? = some e₀) (hctx : e₀.ctx = c) (hhw : e₀.ofHw = false)
    (hnr : ∀ m, e₀ ≠ .recv c m)
    (hst : ((State.empty dom dR).after (run.take τ)).started c = true) {tl : List (Ctx × Nat)}
    (htl : (readX dom dR ua run).timelineBefore τ = tl)
    (hF : ∀ k c' d _rd, k < τ → (readX dom dR ua run).event k = some (.tick c' d _rd) →
      (readX dom dR ua run).DomainAt c' k (tickDom dom dR run k))
    (hFspec : ∀ k c' pc n cell w ds sc, k < τ → (readX dom dR ua run).event k = some (.spec c' pc n cell w sc ds) →
      (readX dom dR ua run).DomainAt c' k (tickDom dom dR run k))
    {ctlτ : Ctx → Ctl}
    (ht₀ : ∀ c', RestartTCtlOk code c' (t₀ c'))
    (hfold : ∀ c', decl.outside c' = false → ∃ t' evs,
      CtrlFold (readX dom dR ua run) code ({ hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true } : Hw) c' (t₀ c') evs t' ∧
      t'.reg = (ctlτ c').reg ∧ t'.lab = (ctlτ c').lab ∧
      (∀ p ∈ evs, p.1 < τ ∧ (readX dom dR ua run).event p.1 = some p.2 ∧
        ((p.2.ctx = c' ∧ p.2.ofHw = false) ∨ p.2 = .crash ∨ p.2 = .crashWarm)) ∧
      (∀ j e, (readX dom dR ua run).event j = some e →
        ((e.ctx = c' ∧ e.ofHw = false) ∨ e = .crash ∨ e = .crashWarm) → j < τ → (j, e) ∈ evs))
    (hfoldOut : ∀ c', decl.outside c' = true → ∃ t' evs,
      CtrlFold (readX dom dR ua run) code ({ hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true } : Hw) c' (TCtl.init code c') evs t' ∧
      t'.reg = (fun _ => 0) ∧ t'.lab = (fun _ => 0) ∧
      (∀ p ∈ evs, p.1 < τ ∧ (readX dom dR ua run).event p.1 = some p.2 ∧
        ((p.2.ctx = c' ∧ p.2.ofHw = false) ∨ p.2 = .crash ∨ p.2 = .crashWarm)) ∧
      (∀ j e, (readX dom dR ua run).event j = some e →
        ((e.ctx = c' ∧ e.ofHw = false) ∨ e = .crash ∨ e = .crashWarm) → j < τ → (j, e) ∈ evs)) :
    ∀ {done : List (Ctx × Nat)} {fw : List (Loc × Nat)} {n : Nat} {l : Ctl} {w w' ds : Nat} {sc : List TChoice},
      Transient code ({ hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true } : Hw) (((State.empty dom dR).after (run.take τ)).withRegs decl ctlτ) c tl done fw n l w w' ds sc →
      ∀ t, CtlRel (readRun (State.empty dom dR) [] run) c τ l t → TransientB (readX dom dR ua run) code { hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true } c τ done fw n t w w' ds sc := by
  intro done fw n l w w' ds sc htr
  have hτs : τ < (readX dom dR ua run).size := by rw [readX_size]; exact hτl
  have hev := evsFrom_mine (c := c) hτs he hctx hhw
  have E := emitCtx_of (ua := ua) hR hτl he hctx hhw hst
  have hS : SizeRel (((State.empty dom dR).after (run.take τ)).withRegs decl ctlτ) (readX dom dR ua run) τ :=
    sizeRel_run hR (Nat.le_of_lt hτl)
  induction htr with
  | stop => exact fun _ _ => TransientB.done
  | @stale done fw n l w w' ds r k off order ty width v lb f c' a' sc i hins hsb hmem _ ih =>
    intro t hrel
    have hins' : code.instr t.pc = some (.load r k off order ty width) := by rw [← hrel.pc]; exact hins
    change ((State.empty dom dR).after (run.take τ)).bypass[i]? = some (_, _, _, _) at hmem
    rw [bypass_read hR τ (Nat.le_of_lt hτl), List.getElem?_map] at hmem
    obtain ⟨⟨c'', l'', j, f'⟩, hp, hg⟩ := Option.map_eq_some_iff.mp hmem
    simp only [entryOf, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl, hv, rfl⟩ := hg
    have hjτ : j < τ := bypassAt_lt _ τ _ (List.mem_of_getElem? hp)
    have hjl : j ≤ run.length := by omega
    obtain ⟨hvis, _⟩ := vis_run (dR := dR) dom run hR.guar.memorySafe (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (not_mem_undWrite_of_memorySafe hR.guar.memorySafe) j hjl
    have huw : ∀ (l v i : Nat), (readRun (State.empty dom dR) [] (run.take j))[i]? ≠
        some (Ev.undWrite l v) := by
      intro l v i hi
      obtain ⟨hk, hread⟩ := reading_at hi
      have hmem : (run.take j)[i]'hk ∈ run := List.mem_of_mem_take (List.getElem_mem hk)
      cases hst : (run.take j)[i]'hk with
      | undWrite l'' v'' =>
        rw [hst] at hread hmem
        dsimp only [readStep] at hread
        injection hread with h1 h2
        subst h1
        subst h2
        exact not_mem_undWrite_of_memorySafe hR.guar.memorySafe l v hmem
      | _ =>
        rw [hst] at hread
        dsimp only [readStep] at hread
        cases hread
    have hrv := readValue_vis (ua := ua) (dR := dR) (domB := dom) (evs := readRun (State.empty dom dR) [] run) hvis
      (fun k hk => (reading_get_prefix _ run hk hjl).symm) (readRun_take_length _ run hjl) huw l''
    rw [empty_after_durRegion _ _ _ (fun snap hmem => not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap (List.mem_of_mem_take hmem)), ← upTo_readX (dR := dR) dom run hjl, hv] at hrv
    have hloc : l.addr k off = t.addr k off := by
      show wrapLoc ((l.cap k).loc + l.reg off) = wrapLoc ((t.cap k).base + t.reg off)
      rw [hrel.reg, ← hrel.cap k]
      rfl
    have hsb' : (c'' = c ∧ l'' = t.addr k off ∧ ({ hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true } : Hw).storeBypass = true ∧ (f' = true → ({ hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true } : Hw).specBarrier = false)) ∨
        ({ hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true } : Hw).bufferSampling = true := by
      rw [← hloc]
      exact hsb
    rw [congrArg (({ hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true } : Hw).dur (.load r k off order ty width) w) (view_rel hS hrel (.load r k off order ty width))]
    refine TransientB.stale (lb := lb) i hins' hsb' hp hrv ?_
    have hrel' := (hrel.set r v lb).next
    have h1 := ih _ hrel'
    rw [touchOf_rel hS hrel hrel' _, view_rel hS hrel (.load r k off order ty width)] at h1
    exact h1
  | @redirect done fw n l w w' ds sc pc' hfc _ ih =>
    intro t hrel
    refine TransientB.redirect pc' (fun h => ?_) (ih _ (hrel.jump pc'))
    rcases hfc h with ⟨r, tg, hins, htg⟩ | ⟨tg, hins, htg⟩
    · exact Or.inl ⟨r, tg, by rw [← hrel.pc]; exact hins, by rw [← hrel.pc]; exact htg⟩
    · exact Or.inr ⟨tg, by rw [← hrel.pc]; exact hins, by rw [← hrel.pc]; exact htg⟩
  | @forward done fw n l w w' ds r k off order ty width v lb a' sc i hins hfw haddr _ ih =>
    intro t hrel
    have hins' : code.instr t.pc = some (.load r k off order ty width) := by rw [← hrel.pc]; exact hins
    have hloc : l.addr k off = t.addr k off := by
      show wrapLoc ((l.cap k).loc + l.reg off) = wrapLoc ((t.cap k).base + t.reg off)
      rw [hrel.reg, ← hrel.cap k]
      rfl
    rw [congrArg (({ hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true } : Hw).dur (.load r k off order ty width) w) (view_rel hS hrel (.load r k off order ty width))]
    refine TransientB.forward (lb := lb) i hins' hfw (by rw [← hloc]; exact haddr) ?_
    have hrel' := (hrel.set r v lb).next
    have h1 := ih _ hrel'
    rw [touchOf_rel hS hrel hrel' _, view_rel hS hrel (.load r k off order ty width)] at h1
    exact h1
  | @pass done fw n l w w' ds i sc hins hkind _ ih =>
    intro t hrel
    have hins' : code.instr t.pc = some i := by rw [← hrel.pc]; exact hins
    rw [congrArg (({ hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true } : Hw).dur i w) (view_rel hS hrel i)]
    refine TransientB.pass hins' hkind ?_
    have hrel' := hrel.next
    have h1 := ih _ hrel'
    rw [touchOf_rel hS hrel hrel' i, view_rel hS hrel i] at h1
    exact h1
  | @squash done fw l w ch sc hnf =>
    intro t hrel
    refine TransientB.squash fun hB => hnf ?_
    cases ch with
    | step =>
      obtain ⟨ins, hins, htr, hp⟩ := hB
      exact ⟨ins, by rw [hrel.pc]; exact hins, htr, hp⟩
    | stale idx =>
      obtain ⟨r, k, off, order, ty, width, c', l', j, f, hins, hp, hg⟩ := hB
      have hloc : l.addr k off = t.addr k off := by
        show wrapLoc ((l.cap k).loc + l.reg off) = wrapLoc ((t.cap k).base + t.reg off)
        rw [hrel.reg, ← hrel.cap k]
        rfl
      have hg' : (c' = c ∧ l' = l.addr k off ∧ ({ hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true } : Hw).storeBypass = true ∧ (f = true → ({ hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true } : Hw).specBarrier = false)) ∨
          ({ hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true } : Hw).bufferSampling = true := by
        rw [hloc]
        exact hg
      refine ⟨r, k, off, order, ty, width, c', l',
        ((State.empty dom dR).after (run.take j)).word l', f, by rw [hrel.pc]; exact hins, ?_, hg'⟩
      rw [bypass_read hR τ (Nat.le_of_lt hτl), List.getElem?_map, hp]
      rfl
    | redirect pc' =>
      intro hf
      rcases hB hf with ⟨r, tg, hins, htg⟩ | ⟨tg, hins, htg⟩
      · exact Or.inl ⟨r, tg, by rw [hrel.pc]; exact hins, by rw [hrel.pc]; exact htg⟩
      · exact Or.inr ⟨tg, by rw [hrel.pc]; exact hins, by rw [hrel.pc]; exact htg⟩
    | forward idx =>
      obtain ⟨r, k, off, order, ty, width, a', v, hins, hfw, haddr⟩ := hB
      have hloc : l.addr k off = t.addr k off := by
        show wrapLoc ((l.cap k).loc + l.reg off) = wrapLoc ((t.cap k).base + t.reg off)
        rw [hrel.reg, ← hrel.cap k]
        rfl
      exact ⟨r, k, off, order, ty, width, a', v, by rw [hrel.pc]; exact hins, hfw, by rw [hloc]; exact haddr⟩
    | pass =>
      obtain ⟨ins, hins, hp⟩ := hB
      exact ⟨ins, by rw [hrel.pc]; exact hins, hp⟩
    | alloc base =>
      rcases hB with ⟨k, size, label, kind, purpose, layout, exec, hins⟩ |
        ⟨k, st, size, label, kind, purpose, layout, exec, hins⟩ | ⟨k, st, pages, label, purpose, hins⟩
      · exact Or.inl ⟨k, size, label, kind, purpose, layout, exec, by rw [hrel.pc]; exact hins⟩
      · exact Or.inr (Or.inl ⟨k, st, size, label, kind, purpose, layout, exec, by rw [hrel.pc]; exact hins⟩)
      · exact Or.inr (Or.inr ⟨k, st, pages, label, purpose, by rw [hrel.pc]; exact hins⟩)
    | current a =>
      obtain ⟨⟨r, k, off, order, ty, width, hins⟩, hs⟩ := hB
      exact ⟨⟨r, k, off, order, ty, width, by rw [hrel.pc]; exact hins⟩, hs⟩
    | regSample c' rr =>
      obtain ⟨⟨r, k, off, order, ty, width, hins⟩, hs⟩ := hB
      exact ⟨⟨r, k, off, order, ty, width, by rw [hrel.pc]; exact hins⟩, hs⟩
    | divStale c' rr =>
      obtain ⟨⟨r, a, b, hins⟩, hs⟩ := hB
      exact ⟨⟨r, a, b, by rw [hrel.pc]; exact hins⟩, hs⟩
  | @current done fw n l w w' ds r k off order ty width lb sc a hins hsamp _ ih =>
    intro t hrel
    have hins' : code.instr t.pc = some (.load r k off order ty width) := by rw [← hrel.pc]; exact hins
    have hτl' : τ ≤ run.length := Nat.le_of_lt hτl
    obtain ⟨hvis, _⟩ := vis_run (dR := dR) dom run hR.guar.memorySafe (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (not_mem_undWrite_of_memorySafe hR.guar.memorySafe) τ hτl'
    have huw : ∀ (l v i : Nat), (readRun (State.empty dom dR) [] (run.take τ))[i]? ≠
        some (Ev.undWrite l v) := by
      intro l v i hi
      obtain ⟨hk, hread⟩ := reading_at hi
      have hmem : (run.take τ)[i]'hk ∈ run := List.mem_of_mem_take (List.getElem_mem hk)
      cases hst : (run.take τ)[i]'hk with
      | undWrite l'' v'' =>
        rw [hst] at hread hmem
        dsimp only [readStep] at hread
        injection hread with h1 h2
        subst h1
        subst h2
        exact not_mem_undWrite_of_memorySafe hR.guar.memorySafe l v hmem
      | _ =>
        rw [hst] at hread
        dsimp only [readStep] at hread
        cases hread
    have hrv := readValue_vis (ua := ua) (dR := dR) (domB := dom) (evs := readRun (State.empty dom dR) [] run) hvis
      (fun kk hk => (reading_get_prefix _ run hk hτl').symm) (readRun_take_length _ run hτl') huw a
    rw [empty_after_durRegion _ _ _ (fun snap hmem => not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap (List.mem_of_mem_take hmem)), ← upTo_readX (dR := dR) dom run hτl'] at hrv
    rw [congrArg (({ hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true } : Hw).dur (.load r k off order ty width) w) (view_rel hS hrel (.load r k off order ty width))]
    refine TransientB.current (lb := lb) a hins' hsamp hrv ?_
    have hrel' := (hrel.set r (((State.empty dom dR).after (run.take τ)).word a) lb).next
    have h1 := ih _ hrel'
    rw [touchOf_rel hS hrel hrel' _, view_rel hS hrel (.load r k off order ty width)] at h1
    exact h1
  | @regSample done fw n l w w' ds r k off order ty width v lb sc c' rr hins hsamp hv hlb _ ih =>
    intro t hrel
    have hins' : code.instr t.pc = some (.load r k off order ty width) := by rw [← hrel.pc]; exact hins
    rw [congrArg (({ hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true } : Hw).dur (.load r k off order ty width) w) (view_rel hS hrel (.load r k off order ty width))]
    by_cases hout : decl.outside c' = false
    · obtain ⟨t', evs, hfold', hreg', hlab', hmem', hcomp'⟩ := hfold c' hout
      simp only [hout] at hv hlb
      refine TransientB.regSample (v := v) (lb := lb) c' rr hins' hsamp
        ⟨t₀ c', t', evs, ht₀ c', hfold', (fun _ h => nomatch h), ?_, ?_, hmem', hcomp'⟩ ?_
      · exact hv.trans (congrFun hreg' rr).symm
      · exact hlb.trans (congrFun hlab' rr).symm
      · have hrel' := (hrel.set r v lb).next
        have h1 := ih _ hrel'
        rw [touchOf_rel hS hrel hrel' _, view_rel hS hrel (.load r k off order ty width)] at h1
        exact h1
    · have hout' : decl.outside c' = true := by
        cases h : decl.outside c' with
        | false => exact absurd h hout
        | true => rfl
      obtain ⟨t', evs, hfold', hreg', hlab', hmem', hcomp'⟩ := hfoldOut c' hout'
      have hv0 : v = 0 := by
        have h1 : v = ((((State.empty dom dR).after (run.take τ)).withRegs decl ctlτ).regOf c' rr).1 := hv
        simp only [State.withRegs, hout'] at h1
        exact h1
      have hlb0 : lb = 0 := by
        have h2 : lb = ((((State.empty dom dR).after (run.take τ)).withRegs decl ctlτ).regOf c' rr).2 := hlb
        simp only [State.withRegs, hout'] at h2
        exact h2
      refine TransientB.regSample (v := v) (lb := lb) c' rr hins' hsamp
        ⟨TCtl.init code c', t', evs, Or.inr rfl, hfold', (fun _ h => nomatch h), ?_, ?_, hmem', hcomp'⟩ ?_
      · rw [hv0, congrFun hreg' rr]
      · rw [hlb0, congrFun hlab' rr]
      · have hrel' := (hrel.set r v lb).next
        have h1 := ih _ hrel'
        rw [touchOf_rel hS hrel hrel' _, view_rel hS hrel (.load r k off order ty width)] at h1
        exact h1
  | @divStale done fw n l w w' ds o r a b v lb sc c' rr hins ho hsamp hv hlb _ ih =>
    intro t hrel
    have hins' : code.instr t.pc = some (.arith o r a b) := by rw [← hrel.pc]; exact hins
    rw [congrArg (({ hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true } : Hw).dur (.arith o r a b) w) (view_rel hS hrel (.arith o r a b))]
    cases c' with
    | some c' =>
      simp only [Option.elim_some] at hv hlb
      by_cases hout : decl.outside c' = false
      · obtain ⟨t', evs, hfold', hreg', hlab', hmem', hcomp'⟩ := hfold c' hout
        simp only [hout] at hv hlb
        refine TransientB.divStale (v := v) (lb := lb) (some c') rr hins' ho hsamp
          (Or.inl ⟨c', t₀ c', t', evs, rfl, ht₀ c', hfold', (fun _ h => nomatch h), ?_, ?_, hmem', hcomp'⟩) ?_
        · exact hv.trans (congrFun hreg' rr).symm
        · rw [hlb]
          congr 1
          · exact (congrFun hlab' rr).symm
          · rw [hrel.lab, hrel.ctlLab]
        · have hrel' := (hrel.set r v lb).next
          have h1 := ih _ hrel'
          rw [touchOf_rel hS hrel hrel' _, view_rel hS hrel (.arith o r a b)] at h1
          exact h1
      · have hout' : decl.outside c' = true := by
          cases h : decl.outside c' with
          | false => exact absurd h hout
          | true => rfl
        obtain ⟨t', evs, hfold', hreg', hlab', hmem', hcomp'⟩ := hfoldOut c' hout'
        have hv0 : v = 0 := by
          have h1 : v = ((((State.empty dom dR).after (run.take τ)).withRegs decl ctlτ).regOf c' rr).1 := hv
          simp only [State.withRegs, hout'] at h1
          exact h1
        have hlb0 : lb = joinLabel 0 (joinLabel (joinLabel (l.lab a) (l.lab b)) l.ctlLab) := by
          have h2 : lb = joinLabel ((((State.empty dom dR).after (run.take τ)).withRegs decl ctlτ).regOf c' rr).2
              (joinLabel (joinLabel (l.lab a) (l.lab b)) l.ctlLab) := hlb
          simp only [State.withRegs, hout'] at h2
          exact h2
        refine TransientB.divStale (v := v) (lb := lb) (some c') rr hins' ho hsamp
          (Or.inl ⟨c', TCtl.init code c', t', evs, rfl, Or.inr rfl, hfold', (fun _ h => nomatch h), ?_, ?_, hmem', hcomp'⟩) ?_
        · rw [hv0, congrFun hreg' rr]
        · rw [hlb0, hrel.lab, hrel.ctlLab]
          exact congrArg (fun x => joinLabel x (joinLabel (joinLabel (t.lab a) (t.lab b)) t.ctlLab))
            (congrFun hlab' rr).symm
        · have hrel' := (hrel.set r v lb).next
          have h1 := ih _ hrel'
          rw [touchOf_rel hS hrel hrel' _, view_rel hS hrel (.arith o r a b)] at h1
          exact h1
    | none =>
      rw [Option.elim_none] at hv hlb
      refine TransientB.divStale (v := v) (lb := lb) none rr hins' ho hsamp (Or.inr ⟨rfl, hv, ?_⟩) ?_
      · rw [hlb, hrel.lab, hrel.ctlLab]
      · have hrel' := (hrel.set r v lb).next
        have h1 := ih _ hrel'
        rw [touchOf_rel hS hrel hrel' _, view_rel hS hrel (.arith o r a b)] at h1
        exact h1
  | @alloc done fw n l w w' ds k size label kind purpose layout exec sc base hins _ ih =>
    intro t hrel
    have hins' : code.instr t.pc = some (.alloc k size label kind purpose layout exec) := by
      rw [← hrel.pc]; exact hins
    rw [congrArg (({ hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true } : Hw).dur (.alloc k size label kind purpose layout exec) w) (view_rel hS hrel (.alloc k size label kind purpose layout exec))]
    refine TransientB.alloc base hins' ?_
    have hrel' := hrel.withCap k ⟨base, 0, true⟩
    have h1 := ih _ hrel'
    rw [touchOf_rel hS hrel hrel' _, view_rel hS hrel (.alloc k size label kind purpose layout exec)] at h1
    exact h1
  | @allocS done fw n l w w' ds k st size label kind purpose layout exec sc base hins _ ih =>
    intro t hrel
    have hins' : code.instr t.pc = some (.allocS k st size label kind purpose layout exec) := by
      rw [← hrel.pc]; exact hins
    rw [congrArg (({ hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true } : Hw).dur (.allocS k st size label kind purpose layout exec) w) (view_rel hS hrel (.allocS k st size label kind purpose layout exec))]
    refine TransientB.allocS base hins' ?_
    have hrel' := (hrel.withCap k ⟨base, 0, true⟩).set st 1 0
    have h1 := ih _ hrel'
    rw [touchOf_rel hS hrel hrel' _, view_rel hS hrel (.allocS k st size label kind purpose layout exec)] at h1
    exact h1
  | @allocP done fw n l w w' ds k st pages label purpose sc base hins _ ih =>
    intro t hrel
    have hins' : code.instr t.pc = some (.allocP k st pages label purpose) := by
      rw [← hrel.pc]; exact hins
    rw [congrArg (({ hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true } : Hw).dur (.allocP k st pages label purpose) w) (view_rel hS hrel (.allocP k st pages label purpose))]
    refine TransientB.allocP base hins' ?_
    have hrel' := (hrel.withCap k ⟨base, 0, true⟩).set st 1 0
    have h1 := ih _ hrel'
    rw [touchOf_rel hS hrel hrel' _, view_rel hS hrel (.allocP k st pages label purpose)] at h1
    exact h1
  | @step done fw n l l' w w' ds i r sc hins htrans hpass hnc hns hx _ ih =>
    intro t hrel
    have hins' : code.instr t.pc = some i := by rw [← hrel.pc]; exact hins
    rw [congrArg (({ hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true } : Hw).dur i w) (view_rel hS hrel i)]
    cases r with
    | none =>
      obtain ⟨t', hs, hrel'⟩ := sim_silent hx hrel (takeFacts_of hR (Nat.le_of_lt hτl) hev rfl)
        (heldList_read dom dom run c (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (Nat.le_of_lt hτl)) (shapeLab_after_take (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) τ (Nat.le_of_lt hτl))
        (fun m h => hnr m (Option.some.inj (he.symm.trans h)))
      refine TransientB.silent l'.lab hins' htrans hpass hs ?_
      have h1 := ih _ hrel'.lab'
      rw [touchOf_rel hS hrel hrel' i, view_rel hS hrel i] at h1
      exact h1
    | some st =>
      by_cases hstop : i = .stop
      · subst hstop
        exact absurd (show true = false from hpass) Bool.noConfusion
      · obtain ⟨t', e, hne, hem, hsteq, hreads, hvisE, hrel'⟩ := sim_emitT_start (fun ins' => ({ hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true } : Hw).dur ins' w (t.view (readX dom dR ua run) τ ins')) (exec_of_withRegs hx)
          (congrArg (({ hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true } : Hw).dur i w) (view_rel hS hrel i)) hstop (fun _ _ _ h => hns _ _ _ (congrArg some h)) hrel E he hctx hhw htl
          (domainAtDet_readX_eq hR E.dom)
          (fun k c' d _rd hk hek => domainAtDet_readX_eq hR (hF k c' d _rd hk hek))
          (fun k c' pc n cell w ds sc hk hek => domainAtDet_readX_eq hR (hFspec k c' pc n cell w ds sc hk hek))
          (elapsed_read dom run (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) τ (Nat.le_of_lt hτl) _)
        have hvis : (readStep ((State.empty dom dR).after (run.take τ)) (readRun (State.empty dom dR) [] (run.take τ))
            st).RfVisible (readX dom dR ua run).durRegion ((readX dom dR ua run).upTo τ) := by
          have := rfVisible_readStep ((State.empty dom dR).after (run.take τ))
            (readRun (State.empty dom dR) [] (run.take τ)) st
          rw [empty_after_durRegion _ _ _ (fun snap hmem => not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap (List.mem_of_mem_take hmem))] at this
          rw [upTo_readX dom run (Nat.le_of_lt hτl)]
          exact this
        refine TransientB.emit l'.lab hins' htrans hpass hnc hne hem
          (fun w hw => by have hl := readStep_from_lt ((hreads w).mp hw); rw [E.hlen] at hl; exact hl)
          ((hvisE _ _).mpr hvis) ?_
        · have h1 := ih _ hrel'
          rw [touchOf_rel hS hrel hrel' i, view_rel hS hrel i, ← stores_read (s := (State.empty dom dR).after (run.take τ))
            (pre := readRun (State.empty dom dR) [] (run.take τ)), ← hsteq] at h1
          exact h1
  | @clock done fw n l w w' ds cr v sc hins htrans hpass hv _ ih =>
    intro t hrel
    have hins' : code.instr t.pc = some (.clock cr) := by rw [← hrel.pc]; exact hins
    rw [congrArg (({ hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true } : Hw).dur (.clock cr) w) (view_rel hS hrel (.clock cr))]
    refine TransientB.clock (v := v) ((l.set cr v 0).next.lab) hins' htrans hpass ?_ ?_
    · refine ⟨((State.empty dom dR).after (run.take τ)).dom c, E.dom,
        fun hiso => by rw [htl]; exact hv.2 hiso,
        fun hiso => ⟨tickDom dom dR run, tickOf_domainAt hF hFspec, by
          rw [elapsed_read dom run (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) τ (Nat.le_of_lt hτl) _]; exact hv.1 hiso⟩⟩
    · have h1 := ih _ ((hrel.set cr v 0).next.lab')
      rw [touchOf_rel hS hrel ((hrel.set cr v 0).next.lab') (.clock cr),
        view_rel hS hrel (.clock cr)] at h1
      exact h1

end Gabbro.Core.AB