module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn5.AssemblyBase
public import Core.Trusted.Proofs.K3.M1.Conc.Spawn5.DoneSj10
public import Core.Trusted.Proofs.K3.PG.PrefixB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Spawn5

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.ProbB
open Gabbro.Core.Goal

/-!
  Assembly of an appended execution (assignment K3-W6 r5): an execution built by
  appending tail events to the event list of a B execution is again a B execution
  when the whole list has the classified forms (no allocation, access or lock
  event), the tail has no crash, fault, noise, write-back or answer, every join
  in the whole list has its end before it, and every context's thread and side
  conditions are supplied in the appended execution. The runtime and
  multi-copy-atomicity of a list execution follow from its forms.
-/

/-- Assembly of an appended B execution: appending tail events to a B execution
    whose whole event list has the classified forms, with no crash, fault,
    noise, write-back, glitch or answer in the tail, every join in the whole
    list ended before it, and every context's thread and side conditions
    supplied in the appended execution, is again a B execution extending it. -/
theorem execsB_append_one {M : CodeModel} {p : String} {h : Hw}
    (hdurable : durableOfText p = none)
    {y : Execution} (hyE : M.execsB p h y) {tail : List Ev}
    {F : Ev → Prop} (hforms : ∀ e ∈ evList y ++ tail, F e) (hprops : BFormProps F)
    (hrecvF : ∀ e, F e → ∀ c m, e = .recv c m →
      m.label = labelOfText p m.qid ∧ m.payload < 2 ^ 64)
    (hjoin : ∀ j c c',
      (Execution.ofList (evList y ++ tail) (M.initDom p) none).event j =
        some (.join c c') →
      ∃ e, ((Execution.ofList (evList y ++ tail) (M.initDom p) none).event e =
          some (.endCtx c') ∨ ∃ c₀ hs,
          (Execution.ofList (evList y ++ tail) (M.initDom p) none).event e =
            some (.preempt c₀ c' hs)) ∧ e < j ∧ ∀ k, e < k → k < j →
        (Execution.ofList (evList y ++ tail) (M.initDom p) none).event k ≠ some .crash)
    (htailnc : ∀ e ∈ tail, e ≠ .crash)
    (htailnf : ∀ e ∈ tail, ∀ l v, e ≠ .fault l v)
    (htailnnoise : ∀ e ∈ tail, ∀ cell w, e ≠ .noise cell w)
    (htailnwb : ∀ e ∈ tail, ∀ l, e ≠ .writeBack l)
    (htailng : ∀ e ∈ tail, ∀ c pc r v hh, e ≠ .glitch c pc r v hh)
    (htailnrecv : ∀ e ∈ tail, ∀ c m, e ≠ .recv c m)
    (htailndrain : ∀ e ∈ tail, ∀ l, e ≠ .drainDev l)
    (htailndev : ∀ e ∈ tail, ∀ hh ev, e ≠ .devWrite hh ev)
    (hctxdata : ∀ c, ∃ evs,
      (Execution.ofList (evList y ++ tail) (M.initDom p) none).EventsOf c evs ∧
      (((M.decl p).outside c = false →
        Thread (Execution.ofList (evList y ++ tail) (M.initDom p) none) (M.code p) h c
          (TCtl.init (M.code p) c) evs ∧
        (c ≠ 0 → ∀ q ∈ evs, q.2 ≠ .crash → ∃ s c₀ d,
          (Execution.ofList (evList y ++ tail) (M.initDom p) none).event s =
            some (.spawn c₀ c d) ∧
          Hb (Execution.ofList (evList y ++ tail) (M.initDom p) none) s q.1 ∧
          ¬ (Execution.ofList (evList y ++ tail) (M.initDom p) none).CrashBetween
            s q.1) ∧
        (∀ j c₀ hs, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event j =
            some (.preempt c₀ c hs) → ∀ q ∈ evs, j < q.1 →
          (∃ m, q.2 = .recv c m) ∨ q.2 = .crash ∨ ∃ k, j < k ∧ k < q.1 ∧
            (Execution.ofList (evList y ++ tail) (M.initDom p) none).event k =
              some .crash) ∧
        (∀ j c₀ hs, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event j =
            some (.preempt c₀ c hs) → ∀ q ∈ evs, q.1 < j →
          (∀ q' ∈ evs, q.1 < q'.1 → q'.1 < j → ∃ m, q'.2 = .recv c m) →
          (∃ m, q.2 = .recv c m) ∨ q.2 = .crash ∨
            (∃ cell w, q.2 = .touch c cell w) ∨
            (∃ pc n cell w sc ds, q.2 = .spec c pc n cell w sc ds) ∨
            ∃ pc r v hh, q.2 = .glitch c pc r v hh)) ∧
       ((M.decl p).outside c = true → ∀ q ∈ evs, (∃ m, q.2 = .recv c m) ∨ (∃ hh e, q.2 = .access hh e none 0 ∧
      (e.kind = .write ∨ e.kind = .read) ∧ e.order = .rlx ∧ e.label = 0 ∧ (h.confined c = true → (Execution.ofList (evList y ++ tail) (M.initDom p) none).Holds c hh q.1 ∧ (e.kind = .write → hh.write = true) ∧
        ((∀ r c' h', r < q.1 → (Execution.ofList (evList y ++ tail) (M.initDom p) none).event r = some (.revoke c' h') → ¬ (h'.base = hh.base ∧ h'.gen = hh.gen)) ∨
        (h.iommuFlushOnRevoke = false ∧ ∃ r c' h', r < q.1 ∧ (Execution.ofList (evList y ++ tail) (M.initDom p) none).event r = some (.revoke c' h') ∧ h'.base = hh.base ∧ h'.gen = hh.gen ∧
          ∀ f, r < f → f < q.1 → (Execution.ofList (evList y ++ tail) (M.initDom p) none).event f ≠ some (.flushDev c hh.base hh.gen))) ∧
        ∃ n c' size o lb k pu du ly shp, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event n = some (.alloc c' hh.base size hh.gen o lb k pu du ly shp) ∧
          OnPages h hh.base size e.loc ∧
          ((∀ r c' h', r < q.1 →
              (Execution.ofList (evList y ++ tail) (M.initDom p) none).event r =
                some (.revoke c' h') → ¬ (h'.base = hh.base ∧ h'.gen = hh.gen)) →
            hh.base ≤ e.loc → e.loc < hh.base + size →
              ly (e.loc - hh.base) = some (e.ty, e.width)))) ∨
      (∃ hh e, q.2 = .devWrite hh e ∧ e.kind = .write ∧ h.dmaCoherent = false ∧ e.order = .rlx ∧ e.label = 0 ∧
        (h.confined c = true → (Execution.ofList (evList y ++ tail) (M.initDom p) none).Holds c hh q.1 ∧ hh.write = true ∧
        ((∀ r c' h', r < q.1 → (Execution.ofList (evList y ++ tail) (M.initDom p) none).event r = some (.revoke c' h') → ¬ (h'.base = hh.base ∧ h'.gen = hh.gen)) ∨
        (h.iommuFlushOnRevoke = false ∧ ∃ r c' h', r < q.1 ∧ (Execution.ofList (evList y ++ tail) (M.initDom p) none).event r = some (.revoke c' h') ∧ h'.base = hh.base ∧ h'.gen = hh.gen ∧
          ∀ f, r < f → f < q.1 → (Execution.ofList (evList y ++ tail) (M.initDom p) none).event f ≠ some (.flushDev c hh.base hh.gen))) ∧
        ∃ n c' size o lb k pu du ly shp, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event n = some (.alloc c' hh.base size hh.gen o lb k pu du ly shp) ∧
          OnPages h hh.base size e.loc ∧
          ((∀ r c' h', r < q.1 →
              (Execution.ofList (evList y ++ tail) (M.initDom p) none).event r =
                some (.revoke c' h') → ¬ (h'.base = hh.base ∧ h'.gen = hh.gen)) →
            hh.base ≤ e.loc → e.loc < hh.base + size →
              ly (e.loc - hh.base) = some (e.ty, e.width)))) ∨
        q.2 = .crash ∨
      (∃ base size gen owner label purpose,
        q.2 = .alloc c base size gen owner label .data purpose 0 (rawLayout size) label ∧
        (∀ b n, (Execution.ofList (evList y ++ tail) (M.initDom p) none).durRegion = some (b, n) → base + size ≤ b ∨ b + n ≤ base) ∧
        0 < size ∧ base % h.pageWords = 0 ∧ size % h.pageWords = 0 ∧ base + size ≤ 2 ^ 64 ∧
        gen = (((Execution.ofList (evList y ++ tail) (M.initDom p) none).cellsAt q.1 base).elim 0 fun c => c.2.1 + 1)) ∨
      (∃ d h shp, q.2 = .grant c d h none shp ∧ (M.decl p).outside d = false ∧ (M.decl p).device d = false ∧ (Execution.ofList (evList y ++ tail) (M.initDom p) none).Holds c h q.1 ∧
        (Execution.ofList (evList y ++ tail) (M.initDom p) none).LiveAt q.1 h.base h.gen) ∨
      (∃ d h shp, q.2 = .share c d h shp ∧ (M.decl p).outside d = false ∧ (M.decl p).device d = false ∧ (Execution.ofList (evList y ++ tail) (M.initDom p) none).Holds c h q.1 ∧
        (Execution.ofList (evList y ++ tail) (M.initDom p) none).LiveAt q.1 h.base h.gen) ∨
      (∃ c' hs, q.2 = .preempt c c' hs ∧ (M.decl p).outside c' = false ∧ h.noSignals = false) ∨
      (∃ l g, q.2 = .flushDev c l g)))) :
    M.execsB p h (Execution.ofList (evList y ++ tail) (M.initDom p) none) ∧
    y.Extends (Execution.ofList (evList y ++ tail) (M.initDom p) none) ∧
    (∀ i, y.size ≤ i →
      (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i ≠ some .crash ∧
      (∀ l v, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i ≠
        some (.fault l v)) ∧
      ∀ c' pc r v hh, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i ≠
        some (.glitch c' pc r v hh)) ∧
    (Execution.ofList (evList y ++ tail) (M.initDom p) none).size =
      y.size + tail.length := by
  obtain ⟨hExec, hDurY, hRecvY, -, hFaultValY, -⟩ := hyE
  obtain ⟨hWF, hDom0, -, hFaultY, hCrashY, -, hNoiseY, hWbY, hDrainY, hDevY, -, hHoffY⟩ := hExec
  have hlen : (evList y).length = y.size := length_evList hWF
  have hsizeZ : (Execution.ofList (evList y ++ tail) (M.initDom p) none).size =
      y.size + tail.length := by
    rw [ofList_size, List.length_append, length_evList hWF]
  have hevZ : ∀ k, k < y.size →
      (Execution.ofList (evList y ++ tail) (M.initDom p) none).event k = y.event k :=
    fun k hk => ofList_append_event_term hWF tail hk
  have htailmem : ∀ {i : Nat} {e : Ev}, y.size ≤ i →
      (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i = some e →
      e ∈ tail := by
    intro i e hi hev
    have hk : tail[i - (evList y).length]? = some e := by
      have h2 : (evList y ++ tail)[i]? = some e := hev
      rwa [List.getElem?_append_right (by rw [hlen]; exact hi)] at h2
    exact List.mem_of_getElem? hk
  have hFaultZ : ∀ i l v, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i =
      some (.fault l v) → h.faults = true := by
    intro i l v hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.fault l v) := by
        rw [← hevZ i hi2]
        exact hi
      exact hFaultY i l v hiy
    · exact (htailnf _ (htailmem (by omega) hi) l v rfl).elim
  have hCrashZ : ∀ i, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i =
      some .crash → h.crashes = true := by
    intro i hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some .crash := by
        rw [← hevZ i hi2]
        exact hi
      exact hCrashY i hiy
    · exact (htailnc _ (htailmem (by omega) hi) rfl).elim
  have hNoiseZ : ∀ i cell w,
      (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i =
        some (.noise cell w) → h.outsideTouches cell = true := by
    intro i cell w hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.noise cell w) := by
        rw [← hevZ i hi2]
        exact hi
      exact hNoiseY i cell w hiy
    · exact (htailnnoise _ (htailmem (by omega) hi) cell w rfl).elim
  have hWbZ : ∀ i l, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i =
      some (.writeBack l) → h.crashes = true := by
    intro i l hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.writeBack l) := by
        rw [← hevZ i hi2]
        exact hi
      exact hWbY i l hiy
    · exact (htailnwb _ (htailmem (by omega) hi) l rfl).elim
  have hDrainZ : ∀ i l, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i =
      some (.drainDev l) → h.dmaCoherent = false := by
    intro i l hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.drainDev l) := by
        rw [← hevZ i hi2]
        exact hi
      exact hDrainY i l hiy
    · exact (htailndrain _ (htailmem (by omega) hi) l rfl).elim
  have hDevZ : ∀ i hh e, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i =
      some (.devWrite hh e) → h.dmaCoherent = false := by
    intro i hh e hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.devWrite hh e) := by
        rw [← hevZ i hi2]
        exact hi
      exact hDevY i hh e hiy
    · exact (htailndev _ (htailmem (by omega) hi) hh e rfl).elim
  have hRecvZ : ∀ i c m,
      (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i =
        some (.recv c m) → m.label = labelOfText p m.qid ∧ m.payload < 2 ^ 64 := by
    intro i c m hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.recv c m) := by
        rw [← hevZ i hi2]
        exact hi
      exact hRecvY i c m hiy
    · exact (htailnrecv _ (htailmem (by omega) hi) c m rfl).elim
  have hFaultValZ : ∀ i l v, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i =
      some (.fault l v) → v < 2 ^ 64 := by
    intro i l v hi
    by_cases hi2 : i < y.size
    · have hiy : y.event i = some (.fault l v) := by
        rw [← hevZ i hi2]
        exact hi
      exact hFaultValY i l v hiy
    · exact (htailnf _ (htailmem (by omega) hi) l v rfl).elim
  have hExtendsZ : y.Extends (Execution.ofList (evList y ++ tail) (M.initDom p) none) := by
    refine ⟨?_, hDom0.symm, fun i hi => hevZ i hi, fun i j hi hj => ?_⟩
    · rw [hsizeZ]
      exact Nat.le_add_right _ _
    · refine ⟨po_append_iff_term hWF tail hi hj, ?_⟩
      show canonicalHandoff
          (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i j ↔
        y.handoff i j
      rw [hHoffY]
      exact canonical_append_iff_term hWF tail hi hj
  have hNoBadZ : ∀ i, y.size ≤ i →
      (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i ≠ some .crash ∧
      (∀ l v, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i ≠
        some (.fault l v)) ∧
      ∀ c' pc r v hh, (Execution.ofList (evList y ++ tail) (M.initDom p) none).event i ≠
        some (.glitch c' pc r v hh) := by
    intro i hi
    refine ⟨fun hc => (htailnc _ (htailmem hi hc) rfl).elim, fun l v hc => ?_,
      fun c' pc r v hh hc => ?_⟩
    · exact htailnf _ (htailmem hi hc) l v rfl
    · exact htailng _ (htailmem hi hc) c' pc r v hh rfl
  refine ⟨⟨⟨ofList_wellFormed_any, rfl, forms_runtime hforms hprops hjoin, hFaultZ,
      hCrashZ, fun _ => forms_mca hforms hprops, hNoiseZ, hWbZ, hDrainZ, hDevZ, ?_, rfl⟩,
    hdurable.symm, hRecvZ,
    fun i hh ea a d hi _ => (hprops.2.1 _ (hforms _ (List.mem_of_getElem? hi)) hh ea a d
      rfl).elim, hFaultValZ,
    fun i c base size gen owner label kind purpose du ly shp hi =>
      (hprops.1 _ (hforms _ (List.mem_of_getElem? hi)) c base size gen owner label kind
        purpose du ly shp rfl).elim⟩, hExtendsZ, hNoBadZ, hsizeZ⟩
  intro c
  obtain ⟨evs, hEvOf, hconds⟩ := hctxdata c
  refine ⟨evs, hEvOf, ?_, ?_⟩
  · exact hconds.1
  · intro ht q hq
    have hF : F q.2 := hforms q.2 (List.mem_of_getElem?
      (show (evList y ++ tail)[q.1]? = some q.2 from (hEvOf.2.1 q hq).1))
    rcases hconds.2 ht q hq with hm | hacc | hdev | hcr | halloc | hgr | hsh | hpre | hfl
    · exact Or.inl hm
    · obtain ⟨hh, e, hacc2, -⟩ := hacc
      exact (hprops.2.1 q.2 hF hh e none 0 hacc2).elim
    · obtain ⟨hh, e, h2, hkind, hdma, hord, hlab, hconf⟩ := hdev
      refine Or.inr (Or.inr (Or.inl ⟨hh, e, h2, hkind, hdma, hord, hlab, ?_⟩))
      intro hc
      obtain ⟨hholds, hwrite, hrev, n, c', size, o, lb, k, pu, du, ly, shp, hev, honp, hly⟩ :=
        hconf hc
      refine ⟨hholds, hwrite, ?_, n, c', size, o, lb, k, pu, du, ly, shp, hev, honp, ?_⟩
      · rcases hrev with hall | ⟨hiommu, r, c2, h2, hr, hevr, hb, hg, hnf⟩
        · exact Or.inl hall
        · exact Or.inr (Or.inr ⟨hiommu, r, c2, h2, hr, hevr, hb, hg, hnf⟩)
      · intro hnend hle hlt
        rcases hrev with hall | ⟨-, r, c2, h2, hr, hevr, hb, hg, -⟩
        · exact Or.inr (hly hall hle hlt)
        · exact (hnend ⟨r, hr, Or.inr (Or.inr ⟨c2, h2, hevr, hb, hg⟩)⟩).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inl hcr)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl halloc))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hgr)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hsh))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpre)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hfl)))))))

end Gabbro.Core.Goal.M1.Spawn5
