module

public import Core.Trusted.Proofs.K3.M1.Inout3.MemThreadB
public import Core.Trusted.Proofs.K3.M1.Inout3.MemBridgeB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Execution classification for `p_mem` over machine B (assignment K3-W2b): every
  event of every B execution has the classified form, under the hypothesis that no
  allocation of the 512-word cell at label `0` fails in the execution (see the
  report: an execution whose other contexts allocate the whole address space makes
  the allocation fail, and the following store then goes through the empty handle).
  A hardware event is a crash, a noise or a write-back (a fault is excluded by the
  rows); an event of a context other than `0` would need a spawn of it since the
  last crash, and no spawn occurs.
-/

/-- Execution classification for `p_mem` (`b_class_mem`), under the hypothesis that
    no 512-word allocation at label `0` fails in the execution. -/
theorem b_class_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hrows : M.rowsHold txt h) {x : Execution}
    (hallocFail : ∀ ci i d, x.event i ≠
      some (.allocFail ci 512 0 .data 0 d (fun _ => some (0, 1)) false))
    (hx : M.execsB txt h x) : ∀ i e, x.event i = some e → BEventFormMem base e := by
  obtain ⟨hfaults, hcpu⟩ := F.rowsFF h hrows
  obtain ⟨hexec, -, hrecv, -, -, -⟩ := hx
  obtain ⟨-, -, -, hfaultExec, -, -, -, -, hctxs, -⟩ := hexec
  have hout : ∀ c, (M.decl txt).outside c = false := F.outsideF
  have hrecv0 : ∀ i c m, x.event i = some (.recv c m) → m.label = 0 ∧
      m.payload < 2 ^ 64 := by
    intro i c m hi
    obtain ⟨hl, hp⟩ := hrecv i c m hi
    rw [hl, labelOfText_eq_qlabel, F.qlabelF]
    exact ⟨rfl, hp⟩
  have hspawn : ∀ (s : Nat) (c₀ c' d : Nat), x.event s ≠ some (.spawn c₀ c' d) := by
    intro s c₀ c' d hs
    obtain ⟨evs, hevOf, hcInfo⟩ := hctxs c₀
    have hmem : (s, .spawn c₀ c' d) ∈ evs :=
      hevOf.1 s (.spawn c₀ c' d) hs (Or.inl ⟨rfl, rfl⟩)
    have hform := thread_mem_class F hcpu (hallocFail c₀)
      (hcInfo.1 (hout c₀)).1 (bInv_init_mem F c₀)
      (fun p hp => (hevOf.2.1 p hp).1) (s, .spawn c₀ c' d) hmem
    rcases hform with ⟨b, gen, owner, dd, hh, -⟩ | ⟨b, g, dd, hh⟩ |
      ⟨b, g, rf, v, dd, hh⟩ | ⟨dd, _rd, hh⟩ | ⟨cell, w, hh⟩ | hh | ⟨m, hh⟩ | hh |
      ⟨pc, n, cell, w, sc, ds, hh, -⟩ <;> cases hh
  intro i e hi
  by_cases hof : e.ofHw = true
  · cases e <;> simp only [Ev.ofHw, Bool.false_eq_true, reduceCtorEq] at hof
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    · exact absurd (hfaultExec i _ _ hi) (by rw [hfaults]; exact Bool.false_ne_true)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨_, _, rfl⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨_, rfl⟩)))))))))
  · have hofF : e.ofHw = false := by
      cases h2 : e.ofHw with
      | false => rfl
      | true => exact absurd h2 hof
    obtain ⟨evs, hevOf, hcInfo⟩ := hctxs e.ctx
    have hmem : (i, e) ∈ evs := hevOf.1 i e hi (Or.inl ⟨rfl, hofF⟩)
    have hform := thread_mem_class F hcpu (hallocFail e.ctx)
      (hcInfo.1 (hout e.ctx)).1 (bInv_init_mem F e.ctx)
      (fun p hp => (hevOf.2.1 p hp).1) (i, e) hmem
    by_cases hc0 : e.ctx = 0
    · rcases hform with ⟨b, gen, owner, dd, hh, hb⟩ | ⟨b, g, dd, hh⟩ |
        ⟨b, g, rf, v, dd, hh⟩ | ⟨dd, _rd, hh⟩ | ⟨cell, w, hh⟩ | hh | ⟨m, hh⟩ | hh |
        ⟨pc, n, cell, w, sc, ds, hh, hpc⟩
      · have hh' : e = .alloc e.ctx b 512 gen owner 0 .data 0 dd
            (fun _ => some (0, 1)) := hh
        rw [hh', hc0]
        exact Or.inl ⟨b, gen, owner, dd, rfl, hb⟩
      · have hh' : e = .access ⟨b, g, true⟩ ⟨e.ctx, .write, b, .sc, 7, none, 1, 0, 0⟩
            none dd := hh
        rw [hh', hc0]
        exact Or.inr (Or.inl ⟨b, g, dd, rfl⟩)
      · have hh' : e = .access ⟨b, g, true⟩ ⟨e.ctx, .read, b, .sc, v, rf, 1, 0, 0⟩
            none dd := hh
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inl ⟨b, g, rf, v, dd, rfl⟩))
      · have hh' : e = .tick e.ctx dd _rd := hh
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨dd, _rd, rfl⟩)))
      · have hh' : e = .touch e.ctx cell w := hh
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))))
      · have hh' : e = .send e.ctx ⟨512, 0, 512⟩ 0 false none := hh
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · have hh' : e = .recv e.ctx m := hh
        have hlab := (hrecv0 i e.ctx m (by rw [← hh']; exact hi))
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨m, rfl, hlab.1, hlab.2⟩))))))
      · have hh' : e = .crash := hh
        rw [hh']
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · have hh' : e = .spec e.ctx pc n cell w sc ds := hh
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨pc, n, cell, w, sc, ds, rfl, hpc⟩))))))))
    · by_cases hcr : e = .crash
      · rw [hcr]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · obtain ⟨s, c₀, d, hs, -, -⟩ :=
          (hcInfo.1 (hout e.ctx)).2.1 hc0 (i, e) hmem (fun hcontra => hcr hcontra)
        exact absurd hs (hspawn s c₀ e.ctx d)

end Gabbro.Core.Goal.M1.Inout
