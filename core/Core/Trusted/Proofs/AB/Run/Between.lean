module

public import Core.Trusted.Proofs.AB.Run.Induct

/-
  A code run of A emits every instruction as one block: its step, if any, its tick and its touch, one after the
  other (`emitted_block`). So a context that another forces out stands between two of its instructions in the
  reading: its last event before the exit, answers aside, ends an instruction (`reading_between`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- Every step of the emitted run of a code run is a tick followed by its touch, a step of timing, a change of a
    register, a step of the outside, or the step of an instruction followed by its tick. -/
theorem emitted_block {code : Code} {decl : Decl} {hw : Hw} :
    ∀ {u : CSys} {es : List (Option CEv)} {v : CSys}, ReachesBy (CStep code decl hw) u es v →
    ∀ i r, (emitted CEv.emit es)[i]? = some r →
      (∃ c d _rd, r = .tick c d _rd ∧ ∃ cl w, (emitted CEv.emit es)[i + 1]? = some (.touch c cl w)) ∨
      (∃ c cl w, r = .touch c cl w) ∨ (∃ c pc n cl w sc ds, r = .spec c pc n cl w sc ds) ∨ (∃ cl w, r = .noise cl w) ∨
      (∃ c pc rg v cap, r = .glitch c pc rg v cap) ∨ (∃ s, OutsideStep decl hw hw.confined hw.faults hw.crashes s r) ∨
      (∃ d _rd, (emitted CEv.emit es)[i + 1]? = some (.tick r.ctx d _rd)) ∨
      (∃ d, r = .resetDev d) ∨ (∃ c d, r = .clockJump c d) ∨
      (∃ c pc rg v cap npc, r = .undReg c pc rg v cap npc) ∨
      (∃ snap : Snap, r = .restore snap) ∨ (∃ c pc rg v cap npc, r = .glitchPc c pc rg v cap npc) := by
  intro u es v h
  induction h with
  | refl =>
    intro i r hr
    rw [show emitted CEv.emit ([] : List (Option CEv)) = [] from rfl, List.getElem?_nil] at hr
    cases hr
  | @cons s t w e es hst _ ih =>
    intro i r hr
    have hsplit : emitted CEv.emit (e :: es) = CEv.emit e ++ emitted CEv.emit es := List.flatMap_cons
    rw [hsplit] at hr ⊢
    by_cases hi : i < (CEv.emit e).length
    · rw [List.getElem?_append_left hi] at hr
      cases hst with
      | @act c ins ro l _ _ _ _ _ hx =>
        cases ro with
        | none =>
          obtain rfl | rfl : i = 0 ∨ i = 1 := by
            simp only [CEv.emit, Option.toList, List.nil_append, List.length_cons, List.length_nil] at hi
            omega
          · simp only [CEv.emit, Option.toList, List.nil_append, List.getElem?_cons_zero, Option.some.injEq] at hr
            subst hr
            exact Or.inl ⟨_, _, _, rfl, _, _, rfl⟩
          · simp only [CEv.emit, Option.toList, List.nil_append, List.getElem?_cons_succ,
              List.getElem?_cons_zero, Option.some.injEq] at hr
            subst hr
            exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
        | some r0 =>
          obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by
            simp only [CEv.emit, Option.toList, List.cons_append, List.nil_append, List.length_cons,
              List.length_nil] at hi
            omega
          · simp only [CEv.emit, Option.toList, List.cons_append, List.nil_append, List.getElem?_cons_zero,
              Option.some.injEq] at hr
            subst hr
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨hw.dur ins (s.uarch (hw.timingCell (s.ref.dom c))) (ctlView s.ref (s.ctl c) ins), ins.readsArrival, ?_⟩))))))
            rw [(exec_ctx hx).1]
            rfl
          · simp only [CEv.emit, Option.toList, List.cons_append, List.nil_append, List.getElem?_cons_succ,
              List.getElem?_cons_zero, Option.some.injEq] at hr
            subst hr
            exact Or.inl ⟨_, _, _, rfl, _, _, rfl⟩
          · simp only [CEv.emit, Option.toList, List.cons_append, List.nil_append, List.getElem?_cons_succ,
              List.getElem?_cons_zero, Option.some.injEq] at hr
            subst hr
            exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
      | @env r' _ ho _ =>
        obtain rfl : i = 0 := by
          simp only [CEv.emit, List.length_cons, List.length_nil] at hi
          omega
        simp only [CEv.emit, List.cons_append, List.nil_append, List.getElem?_cons_zero, Option.some.injEq] at hr
        subst hr
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, ho⟩)))))
      | spec =>
        obtain rfl : i = 0 := by
          simp only [CEv.emit, List.length_cons, List.length_nil] at hi
          omega
        simp only [CEv.emit, List.cons_append, List.nil_append, List.getElem?_cons_zero, Option.some.injEq] at hr
        subst hr
        exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, rfl⟩))
      | noise =>
        obtain rfl : i = 0 := by
          simp only [CEv.emit, List.length_cons, List.length_nil] at hi
          omega
        simp only [CEv.emit, List.cons_append, List.nil_append, List.getElem?_cons_zero, Option.some.injEq] at hr
        subst hr
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
      | glitch =>
        obtain rfl : i = 0 := by
          simp only [CEv.emit, List.length_cons, List.length_nil] at hi
          omega
        simp only [CEv.emit, List.cons_append, List.nil_append, List.getElem?_cons_zero, Option.some.injEq] at hr
        subst hr
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))))
      | glitchPc =>
        obtain rfl : i = 0 := by
          simp only [CEv.emit, List.length_cons, List.length_nil] at hi
          omega
        simp only [CEv.emit, List.cons_append, List.nil_append, List.getElem?_cons_zero, Option.some.injEq] at hr
        subst hr
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, _, _, _, _, _, rfl⟩)))))))))))
      | clockJump =>
        obtain rfl : i = 0 := by
          simp only [CEv.emit, List.length_cons, List.length_nil] at hi
          omega
        simp only [CEv.emit, List.cons_append, List.nil_append, List.getElem?_cons_zero, Option.some.injEq] at hr
        subst hr
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))))
      | undSet =>
        obtain rfl : i = 0 := by
          simp only [CEv.emit, List.length_cons, List.length_nil] at hi
          omega
        simp only [CEv.emit, List.cons_append, List.nil_append, List.getElem?_cons_zero, Option.some.injEq] at hr
        subst hr
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, rfl⟩)))))))))
      | @undRegRead c' r v hrow hv _ =>
        obtain rfl : i = 0 := by
          simp only [CEv.emit, List.length_cons, List.length_nil] at hi
          omega
        simp only [CEv.emit, List.cons_append, List.nil_append, List.getElem?_cons_zero, Option.some.injEq] at hr
        subst hr
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s.ref, ⟨hrow, hv⟩⟩)))))
      | @physObsCF c' pc nxt hrow _ hnxt =>
        obtain rfl : i = 0 := by
          simp only [CEv.emit, List.length_cons, List.length_nil] at hi
          omega
        simp only [CEv.emit, List.cons_append, List.nil_append, List.getElem?_cons_zero, Option.some.injEq] at hr
        subst hr
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s.ref, ⟨hrow, hnxt⟩⟩)))))
      | restore =>
        obtain rfl : i = 0 := by
          simp only [CEv.emit, List.length_cons, List.length_nil] at hi
          omega
        simp only [CEv.emit, List.cons_append, List.nil_append, List.getElem?_cons_zero, Option.some.injEq] at hr
        subst hr
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))))))))))
    · have hsh : ∀ k, (CEv.emit e ++ emitted CEv.emit es)[(CEv.emit e).length + k]? = (emitted CEv.emit es)[k]? :=
        fun k => by
          rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      obtain ⟨n, rfl⟩ : ∃ n, i = (CEv.emit e).length + n := ⟨i - (CEv.emit e).length, by omega⟩
      rw [hsh] at hr
      rw [show (CEv.emit e).length + n + 1 = (CEv.emit e).length + (n + 1) by omega, hsh]
      exact ih n r hr

/-- In the reading of a code run of A, a context of the program forced out stands between two of its
    instructions: its last event before the exit, answers aside, ends an instruction with its touch, is a
    transient run, a change of a register or a crash. -/
theorem reading_between {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {es : List (Option CEv)}
    {u₀ u : CSys} (hreach : ReachesBy (CStep code decl hw) u₀ es u) (hR : RunFit decl hw dom dR (emitted CEv.emit es))
    {c : Ctx} (hc : decl.outside c = false) :
    ∀ j c₀ hs shp, (readX dom dR ua (emitted CEv.emit es)).event j = some (.preempt c₀ c hs shp) →
      ∀ p ∈ evsFrom (readX dom dR ua (emitted CEv.emit es)) c 0, p.1 < j →
      (∀ q ∈ evsFrom (readX dom dR ua (emitted CEv.emit es)) c 0, p.1 < q.1 → q.1 < j → ∃ m, q.2 = .recv c m) →
      (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ p.2 = .crashWarm ∨ (∃ cell w, p.2 = .touch c cell w) ∨
      (∃ pc n cell w sc ds, p.2 = .spec c pc n cell w sc ds) ∨ (∃ pc r v h, p.2 = .glitch c pc r v h) ∨
      p.2 = .resetDev c ∨ (∃ c' d, p.2 = .clockJump c' d) ∨
      (∃ pc r v h npc, p.2 = .undSet c pc r v h npc) ∨
      ∃ pc r v h npc, p.2 = .glitchPc c pc r v h npc := by
  have hblk := emitted_block hreach
  generalize emitted CEv.emit es = run at hR hblk ⊢
  intro j c₀ hs shp hj p hp hpj hlast
  have hdom := (hR.wf (ua := ua)).domain
  obtain ⟨_, hpe, hpm⟩ := (mem_evsFrom hdom _ 0 rfl p).mp hp
  rcases mine_iff.mp hpm with hpc | hpcr
  rotate_left
  · rcases hpcr with hpcr | hpcr
    · exact Or.inr (Or.inl hpcr)
    · exact Or.inr (Or.inr (Or.inl hpcr))
  obtain ⟨hpl, hep⟩ := reading_at (hpe : (readRun (State.empty dom dR) [] run)[p.1]? = _)
  obtain ⟨hjl, hjs⟩ := reading_at (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
  have hrj : run[j] = .preempt c₀ c shp := by
    revert hjs
    generalize run[j] = r
    intro hjs
    cases r <;> cases hjs
    rfl
  have hno : ∀ k e, p.1 < k → k < j → (readX dom dR ua run).event k = some e → e.ctx = c → e.ofHw = false →
      (∀ m, e ≠ .recv c m) → False := fun k e h1 h2 he hc1 hc2 hnr => by
    obtain ⟨m, hm⟩ := hlast (k, e)
      ((mem_evsFrom hdom _ 0 rfl _).mpr ⟨Nat.zero_le _, he, mine_iff.mpr (Or.inl ⟨hc1, hc2⟩)⟩) h1 h2
    exact hnr m hm
  have hnext : ∀ r', run[p.1 + 1]? = some r' → (∀ a b shp, r' ≠ .preempt a b shp) → p.1 + 1 < j := by
    intro r' hr' hnp
    rcases Nat.lt_or_ge (p.1 + 1) j with h | h
    · exact h
    · have hpj' : p.1 + 1 = j := by omega
      rw [hpj', List.getElem?_eq_getElem hjl, hrj] at hr'
      exact False.elim (hnp _ _ _ (Option.some.inj hr').symm)
  have hctx : run[p.1].ctx = c := by
    have h1 := hpc.1
    rw [hep, readStep_ctx (allSteps_at (hR.guar.faithful hR.coh) hpl)] at h1
    exact h1
  have hofHw := hpc.2
  rw [hep] at hofHw
  rcases hblk p.1 run[p.1] (List.getElem?_eq_getElem hpl) with
    ⟨c', d, _rd, hr, cl, w, hn⟩ | ⟨c', cl, w, hr⟩ | ⟨c', pc, n, cl, w, sc, ds, hr⟩ | ⟨cl, w, hr⟩ |
    ⟨c', pc, rg, v, cap, hr⟩ | ⟨s, ho⟩ | ⟨d, _rd, hn⟩ | ⟨d, hr⟩ | ⟨c', d, hr⟩ |
    ⟨c', pc, rg, v, cap, npc, hr⟩ | ⟨snap, hr⟩ | ⟨c', pc, rg, v, cap, npc, hr⟩
  · exfalso
    have hc' : c' = c := by rw [hr] at hctx; exact hctx
    subst hc'
    have hk := (List.getElem?_eq_some_iff.mp hn).1
    exact hno (p.1 + 1) (.touch c' cl w) (by omega) (hnext _ hn fun _ _ _ h => by cases h)
      (readX_at hk (List.getElem?_eq_some_iff.mp hn).2) rfl rfl fun _ h => by cases h
  · have hc' : c' = c := by rw [hr] at hctx; exact hctx
    subst hc'
    rw [hr] at hep
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cl, w, hep⟩)))
  · have hc' : c' = c := by rw [hr] at hctx; exact hctx
    subst hc'
    rw [hr] at hep
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, n, cl, w, sc, ds, hep⟩))))
  · rw [hr] at hofHw
    cases hofHw
  · have hc' : c' = c := by rw [hr] at hctx; exact hctx
    subst hc'
    rw [hr] at hep
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, rg, v, toHandle cap, hep⟩)))))
  · cases hr : run[p.1] with
    | recv c'' m =>
      rw [hr] at hctx hep
      have hcc : c'' = c := hctx
      subst hcc
      exact Or.inl ⟨toMessage m, hep⟩
    | access o cap ev a dur =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | alloc o base size label kind purpose dur layout exec shp =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | grant o d cap a =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | share o d cap =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | crash =>
      rw [hr] at hofHw
      cases hofHw
    | fault l v =>
      rw [hr] at hofHw
      cases hofHw
    | writeBack l =>
      rw [hr] at hofHw
      cases hofHw
    | preempt o c' =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | devWrite o via ev =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | allocFresh o base size label kind purpose dur layout exec shp content =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | drainDev l =>
      rw [hr] at hofHw
      cases hofHw
    | drainDevTo o via ev v =>
      rw [hr] at hofHw
      cases hofHw
    | flushDev o loc gen =>
      rw [hr] at ho hctx
      have h1 : decl.outside o = true := ho
      rw [show o = c from hctx, hc] at h1
      cases h1
    | resetDev d =>
      have hd' : d = c := by rw [hr] at hctx; exact hctx
      subst hd'
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hr] at hep; exact hep)))))))
    | clockJump c' d =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c', d, by rw [hr] at hep; exact hep⟩)))))))
    | undRead l =>
      rw [hr] at hofHw
      cases hofHw
    | undWrite l v =>
      rw [hr] at hofHw
      cases hofHw
    | undReg c' pc' rg v cap npc =>
      rw [hr] at ho
      exact (ho : False).elim
    | copyOut l =>
      rw [hr] at hofHw
      cases hofHw
    | physObs l =>
      rw [hr] at hofHw
      cases hofHw
    | undRegRead o r' v =>
      rw [hr] at hofHw
      cases hofHw
    | aliasPage virt phys size =>
      rw [hr] at hofHw
      cases hofHw
    | physObsCF o pc nxt =>
      rw [hr] at hofHw
      cases hofHw
    | hwFlip k v =>
      rw [hr] at hofHw
      cases hofHw
    | fork snap =>
      rw [hr] at hofHw
      cases hofHw
    | glitchPc c' pc' rg' v' cap' npc' =>
      rw [hr] at ho
      exact (ho : False).elim
    | restore snap =>
      rw [hr] at hofHw
      cases hofHw
    | crashWarm =>
      exact Or.inr (Or.inr (Or.inl (by rw [hr] at hep; exact hep)))
    | _ =>
      rw [hr] at ho
      exact (ho : False).elim
  · exfalso
    rw [hctx] at hn
    have hk := (List.getElem?_eq_some_iff.mp hn).1
    exact hno (p.1 + 1) (.tick c d _rd) (by omega) (hnext _ hn fun _ _ _ h => by cases h)
      (readX_at hk (List.getElem?_eq_some_iff.mp hn).2) rfl rfl fun _ h => by cases h
  · have hd' : d = c := by rw [hr] at hctx; exact hctx
    subst hd'
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hr] at hep; exact hep)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c', d, by rw [hr] at hep; exact hep⟩)))))))

  · have hc' : c' = c := by rw [hr] at hctx; exact hctx
    subst hc'
    rw [hr] at hep
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (a := ∃ pc r v h npc, p.2 = .undSet c' pc r v h npc) ⟨pc, rg, v, toHandle cap, npc, hep⟩))))))))
  · rw [hr] at hofHw
    cases hofHw
  · have hc' : c' = c := by rw [hr] at hctx; exact hctx
    subst hc'
    rw [hr] at hep
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pc, rg, v, toHandle cap, npc, hep⟩))))))))

end Gabbro.Core.AB
