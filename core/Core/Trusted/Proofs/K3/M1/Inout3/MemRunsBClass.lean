module

public import Core.Trusted.Proofs.K3.M1.Inout3.MemUpToThreadB
public import Core.Trusted.Proofs.K3.M1.Inout3.MemBridgeB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Execution classification for `p_mem` over machine B (assignment K3-W2b,
  revised in r3): every event of every B execution has the classified form,
  with no hypothesis on allocation failure. The proof is by strong induction
  on the event index: at an event of context `0`, the thread classification
  up to that index (`thread_mem_class_upto`) reads the classification of all
  earlier events, under which the allocation at index `i` cannot fail (base
  `0` admits in the segment, `mem_allocFail_absurd`); an event of another
  context would need a spawn before it, itself an earlier event, which the
  classification excludes. A hardware event is a crash, a noise or a
  write-back (a fault is excluded by the rows).
-/

/-- Execution classification for `p_mem` (`b_class_mem`). -/
theorem b_class_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hrows : M.rowsHold txt h) {x : Execution}
    (hx : M.execsB txt h x) : ∀ i e, x.event i = some e → BEventFormMem base e := by
  obtain ⟨hfaults, hcpu⟩ := F.rowsFF h hrows
  obtain ⟨hexec, hdurEq, hrecv, -, -, -⟩ := hx
  obtain ⟨hwf, -, -, hfaultExec, -, -, -, -, -, -, hctxs, -⟩ := hexec
  have hout : ∀ c, (M.decl txt).outside c = false := F.outsideF
  have hbf : ∀ {i j : Nat}, Hb x i j → i < j := fun {i j} hb => hwf.hbForward i j hb
  have hdom : ∀ i, (x.event i).isSome = true ↔ i < x.size := hwf.domain
  have hdur : x.durRegion = none := by
    rw [hdurEq]
    exact F.durableF
  have hrecv0 : ∀ i c m, x.event i = some (.recv c m) → m.label = 0 ∧
      m.payload < 2 ^ 64 := by
    intro i c m hi
    obtain ⟨hl, hp⟩ := hrecv i c m hi
    rw [hl, labelOfText_eq_qlabel, F.qlabelF]
    exact ⟨rfl, hp⟩
  have key : ∀ i e, x.event i = some e → BEventFormMem base e := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro e hi
      by_cases hof : e.ofHw = true
      · cases e <;> simp only [Ev.ofHw, Bool.false_eq_true, reduceCtorEq] at hof
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        · exact absurd (hfaultExec i _ _ hi) (by rw [hfaults]; exact Bool.false_ne_true)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, rfl⟩))))))))))))
      · have hofF : e.ofHw = false := by
          cases h2 : e.ofHw with
          | false => rfl
          | true => exact absurd h2 hof
        obtain ⟨evs, hevOf, hcInfo⟩ := hctxs e.ctx
        have hmem : (i, e) ∈ evs := hevOf.1 i e hi (Or.inl ⟨rfl, hofF⟩)
        have hcomplete : ∀ j ev, x.event j = some ev →
            ((ev.ctx = e.ctx ∧ ev.ofHw = false) ∨ ev = .crash) →
            (j, ev) ∈ evs ∨ j ≤ memHeadIdx x evs :=
          fun j ev hj hctx => Or.inl (hevOf.1 j ev hj hctx)
        by_cases hc0 : e.ctx = 0
        · have hform := thread_mem_class_upto F hcpu hc0 hdur hbf hdom
            (fun j ev hj hev => ih j hj ev hev)
            (hcInfo.1 (hout e.ctx)).1 (bInv_init_mem F e.ctx) (fun _ => rfl)
            (fun p hp => (hevOf.2.1 p hp).1) hevOf.2.2 hcomplete
            (fun a b g owner d shp ha halt hnc =>
              (mem_hpast_init_absurd hbf hevOf.1 hevOf.2.2 a b g owner d shp ha halt hnc).elim)
            (fun b g hcap _ => by
              exfalso
              have h2 : (⟨0, 0, false⟩ : Handle) = ⟨b, g, true⟩ := hcap
              have h3 : false = true := congrArg Handle.write h2
              cases h3)
            (i, e) hmem (Nat.le_refl i)
          rcases hform with ⟨b, gen, owner, dd, hh, hb⟩ | ⟨dd, hh⟩ | ⟨b, g, dd, hh⟩ |
            ⟨b, g, rf, v, dd, hh⟩ | ⟨dd, _rd, hh⟩ | ⟨cell, w, hh⟩ | hh | ⟨m, hh⟩ | hh |
            ⟨pc, n, cell, w, sc, ds, hh, hpc⟩
          · have hh' : e = .alloc e.ctx b 512 gen owner 0 .data 0 dd
                (fun _ => some (0, 1)) 0 := hh
            rw [hh', hc0]
            exact Or.inl ⟨b, gen, owner, dd, rfl, hb⟩
          · have hh' : e = .allocFail e.ctx 512 0 .data 0 dd
                (fun _ => some (0, 1)) false := hh
            rw [hh', hc0]
            exact Or.inr (Or.inl ⟨dd, rfl⟩)
          · have hh' : e = .access ⟨b, g, true⟩ ⟨e.ctx, .write, b, .sc, 7, none, 1, 0, 0⟩
                none dd := hh
            rw [hh', hc0]
            exact Or.inr (Or.inr (Or.inl ⟨b, g, dd, rfl⟩))
          · have hh' : e = .access ⟨b, g, true⟩ ⟨e.ctx, .read, b, .sc, v, rf, 1, 0, 0⟩
                none dd := hh
            rw [hh', hc0]
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, g, rf, v, dd, rfl⟩)))
          · have hh' : e = .tick e.ctx dd _rd := hh
            rw [hh', hc0]
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨dd, _rd, rfl⟩))))
          · have hh' : e = .touch e.ctx cell w := hh
            rw [hh', hc0]
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))))
          · have hh' : e = .send e.ctx ⟨512, 0, 512⟩ 0 false none := hh
            rw [hh', hc0]
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
          · have hh' : e = .recv e.ctx m := hh
            have hlab := (hrecv0 i e.ctx m (by rw [← hh']; exact hi))
            rw [hh', hc0]
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hlab.1, hlab.2⟩)))))))
          · have hh' : e = .crash := hh
            rw [hh']
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
          · have hh' : e = .spec e.ctx pc n cell w sc ds := hh
            rw [hh', hc0]
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, n, cell, w, sc, ds, rfl, hpc⟩)))))))))
        · have hecrash : e ≠ .crash := fun hcr => by
            rw [hcr] at hofF
            cases hofF
          obtain ⟨s, c₀, d, hs, hbHb, -⟩ :=
            (hcInfo.1 (hout e.ctx)).2.1 hc0 (i, e) hmem hecrash
          have hsi : s < i := hbf hbHb
          rcases ih s hsi _ hs with ⟨b, gen, owner, dd, hh, -⟩ | ⟨d, hh⟩ | ⟨b, g, dd, hh⟩ |
            ⟨b, g, rf, v, dd, hh⟩ | ⟨dd, _rd, hh⟩ | ⟨cell, w, hh⟩ | hh | ⟨m, hh, -, -⟩ | hh |
            ⟨pc, n, cell, w, sc, ds, hh, -⟩ | ⟨cell, w, hh⟩ | ⟨l, hh⟩ | ⟨l, hh⟩ <;>
            simp only [reduceCtorEq] at hh
  intro i e hi
  exact key i e hi

end Gabbro.Core.Goal.M1.Inout
