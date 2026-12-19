module

public import Core.Trusted.Proofs.K3.A.PortableA
public import Core.Trusted.Proofs.K3.S.SecureS
public import Core.Trusted.Proofs.K3.SR.StepsS
public import Core.Trusted.Proofs.K3.A.ReplayA

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Common facts for `SRealises` at `p0` (assignment K3-SRE): the image of `p0` marks nothing
  (its annotations are all `none`), so both mark lists are empty; the exchanges of a trace
  of the image read off its entries, with the output call exchanging `(0, true, 0, 0, 0, [])`
  and a crash `(0, false, 1, 0, 0, [])`; the ends of the two machines agree (`EndRel`); and
  the hardware satisfying the rows of `hwOkS` realises a hardware choice of A with the same
  hash, mac, key store, crashes, faults and page size.
-/

/-- The marked operation of every step of every trace of the image of `p0` is none: the
    image annotates no instruction. -/
theorem p0_op_none (tr : S.STrace) (i : Nat) : tr.op (M0.simage p0) i = none := by
  cases hi : tr[i]? with
  | none => simp only [STrace.op, hi]
  | some p =>
      obtain ⟨s, e⟩ := p
      cases e with
      | exec k rip =>
          simp only [STrace.op, hi, p0_simage_ann_none, Option.bind_none]
      | call k n args r ps =>
          cases hth : s.threads k <;>
            simp only [STrace.op, hi, hth, p0_simage_ann_none, Option.map_none] <;>
            rfl
      | drain k p => simp only [STrace.op, hi]
      | stopNow j k => simp only [STrace.op, hi]
      | flush k a => simp only [STrace.op, hi]
      | evict w => simp only [STrace.op, hi]
      | crash => simp only [STrace.op, hi]
      | fault a v => simp only [STrace.op, hi]
      | glitch k r v => simp only [STrace.op, hi]
      | spec k sc obs => simp only [STrace.op, hi]
      | outside party a v => simp only [STrace.op, hi]
      | outsideRead party a => simp only [STrace.op, hi]
      | sampled src v => simp only [STrace.op, hi]
      | trap k => simp only [STrace.op, hi]
      | flushDone k a => simp only [STrace.op, hi]
      | wait k => simp only [STrace.op, hi]
      | offer k n => simp only [STrace.op, hi]

/-- The marks of context `c` in every trace of the image of `p0` are empty. -/
theorem p0_sMarksOf_nil (tr : S.STrace) (c : Nat) :
    sMarksOf (M0.simage p0) tr c = [] := by
  show (List.range tr.length).filterMap _ = []
  apply filterMap_range_none
  intro i
  cases hth : tr.thread i with
  | none => simp only [hth]
  | some k =>
      by_cases hc : tr.ctx (M0.simage p0) i k = some c <;>
        simp only [hth, hc, ↓reduceIte, p0_op_none, Option.bind_none]

/-- Every allowed step of `p0` marks nothing on A. -/
theorem allowed_aMarkList_nil {r : Step} (hr : AllowedStep r) : aMarkList r = [] := by
  rcases hr with rfl | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
    ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> rfl

/-- The marks of context `c` in a run of A all of whose steps are allowed at `p0` are
    empty. -/
theorem aMarksOf_nil_of_allowed {run : Run} (h : ∀ st ∈ run, AllowedStep st) (c : Ctx) :
    aMarksOf run c = [] := by
  apply flatMap_nil_of_forall
  intro st hst
  by_cases hc : st.ctx = c ∧ st.ofHw = false
  · simp only [hc, ↓reduceIte]
    exact allowed_aMarkList_nil (h st hst)
  · simp only [hc, ↓reduceIte]

/-- `p0` declares no device, on S. -/
theorem p0_sdecl_device (c : Nat) : (M0.sdeclOf p0).device c = false := by
  have hdev : devicesOfText p0 = [] := p0_selections.2.2.2.1
  simp only [CodeModel.sdeclOf, hdev, List.any_nil]

/-- `p0` declares no outside party, on S. -/
theorem p0_sdecl_outside (c : Nat) : (M0.sdeclOf p0).outside c = false :=
  p0_sdeclOf.2.1 c

/-- Filtering by a predicate that holds everywhere is the identity. -/
theorem filter_id_of_forall {α : Type} {pr : α → Bool} {l : List α}
    (h : ∀ x ∈ l, pr x = true) : l.filter pr = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      have ha : pr a = true := h a List.mem_cons_self
      simp only [List.filter_cons, ha, ↓reduceIte,
        ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

/-- Runs append: the events of the first run, then those of the second. -/
theorem reachesBy_append {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop}
    {a b c : Sys} {es1 es2 : List (Option Ev)} :
    ReachesBy step a es1 b → ReachesBy step b es2 c →
      ReachesBy step a (es1 ++ es2) c := by
  intro h1
  induction h1 with
  | refl b =>
      intro h2
      exact h2
  | cons e hstep _ ih =>
      intro h2
      exact ReachesBy.cons e hstep (ih h2)

/-- The exchange one entry of a trace of the image of `p0` makes, read as
    `S.exchangesAll` reads it. -/
def sExchEntry (p : S.SState × S.SEv) :
    Option (Nat × Bool × Nat × Nat × Nat × List Nat) :=
  match p.2 with
  | .call k n args r ps =>
      match (p.1.threads k).bind (fun t => (M0.simage p0).decl.ctxOf t.entry) with
      | some c =>
          if (M0.simage p0).io.stops n = true ∧ args.getD 0 0 ≠ k ∧
              args.getD 0 0 ∉ p.1.stopping.map Prod.fst ∧
              ((p.1.threads (args.getD 0 0)).map S.Thread.done = some false) then
            ((p.1.threads (args.getD 0 0)).bind fun u =>
              (M0.simage p0).decl.ctxOf u.entry).map fun c' => (c, false, 2, c', 0, [])
          else match (M0.simage p0).io.output n args, (M0.simage p0).io.input n args with
          | some (ch, q, v), _ =>
              some (c, true, ch, q, v, S.sentBytes (M0.simage p0) p.1 k n args)
          | none, some q =>
              some (c, false, 0, q, S.word r,
                ps.flatMap fun p' => p'.addr :: p'.bytes.length :: p'.bytes)
          | none, none => none
      | none => none
  | .crash => some (0, false, 1, 0, 0, [])
  | .trap _ => some (0, false, 3, 0, 0, [])
  | .exec _ _ => none
  | .drain _ _ => none
  | .flush _ _ => none
  | .evict _ => none
  | .fault _ _ => none
  | .glitch _ _ _ => none
  | .spec _ _ _ => none
  | .outside _ _ _ => none
  | .outsideRead _ _ => none
  | .sampled _ _ => none
  | .flushDone _ _ => none
  | .wait _ => none
  | .offer _ _ => none
  | .stopNow _ _ => none

/-- A filterMap over a list is the filterMap over its index range. -/
theorem filterMap_range_bindS {α β : Type} (l : List α) (g : α → Option β) :
    l.filterMap g = (List.range l.length).filterMap (fun i => (l[i]?).bind g) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
      have hlast : (l ++ [x])[l.length]? = some x := by
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero]
      have hlen : (l ++ [x]).length = l.length + 1 := by
        simp only [List.length_append, List.length_cons, List.length_nil]
      rw [List.filterMap_append, ih, hlen, List.range_succ, List.filterMap_append]
      simp only [List.filterMap_cons, List.filterMap_nil, List.nil_append, hlast,
        Option.bind_some, List.append_assoc]
      congr 1
      apply List.filterMap_congr
      intro i hi
      rw [List.getElem?_append_left (List.mem_range.mp hi)]

/-- The exchanges of a trace of the image of `p0` are its entries' exchanges. -/
theorem exchangesAll_eq_filterMap (tr : S.STrace) :
    S.exchangesAll (M0.simage p0) tr = tr.filterMap sExchEntry := by
  have h1 : S.exchangesAll (M0.simage p0) tr =
      (List.range tr.length).filterMap (fun i => tr[i]?.bind sExchEntry) := by
    show (List.range tr.length).filterMap _ = _
    apply List.filterMap_congr
    intro i _
    cases hi : tr[i]? with
    | none => rfl
    | some p =>
        obtain ⟨s, e⟩ := p
        cases e <;> rfl
  rw [h1]
  exact (filterMap_range_bindS tr sExchEntry).symm

/-- The exchanges of an appended trace append. -/
theorem exchangesAll_append (tr tr' : S.STrace) :
    S.exchangesAll (M0.simage p0) (tr ++ tr') =
      S.exchangesAll (M0.simage p0) tr ++ S.exchangesAll (M0.simage p0) tr' := by
  rw [exchangesAll_eq_filterMap, exchangesAll_eq_filterMap, exchangesAll_eq_filterMap,
    List.filterMap_append]

/-- The output call of the image of `p0` exchanges the zero message with no sent bytes. -/
theorem call_entry_p0 {s : S.SState} {t : S.Thread} {args : List Nat} {r : Nat}
    (hinv : p0Inv s) (ht : s.threads 0 = some t) (hrip : t.rip = 6)
    (h0 : args.getD 0 0 = 0) (h1 : args.getD 1 0 = 0) (h2 : args.getD 2 0 = 0)
    (h4 : args.getD 4 0 = 0) :
    sExchEntry (s, .call 0 1 args r []) = some (0, true, 0, 0, 0, []) := by
  obtain ⟨hentry, -⟩ := hinv.2.1 t ht
  have hout : (M0.simage p0).io.output 1 args = some (0, 0, 0) := by
    have h := congrFun p0_io_one.1 args
    rw [h0, h1, h2] at h
    exact h
  have hreads : (M0.simage p0).io.reads 1 args = some (args.getD 3 0, 0) := by
    have h := p0_io_one.2.2.2.2.2.2.2.1 args
    rw [h4] at h
    exact h
  have hsent : S.sentBytes (M0.simage p0) s 0 1 args = [] := by
    simp only [S.sentBytes, ht, hreads, List.range_zero, List.map_nil]
  have hstops1 : (M0.simage p0).io.stops 1 = false := by
    rw [p0_simage.2.2.1]
    rfl
  simp only [sExchEntry, ht, hentry, p0_simage_ctxOf, hout, hsent, hstops1, Option.bind_some,
    Bool.false_eq_true, false_and, ↓reduceIte]

/-- A transient run leaves the threads unchanged, as a sampled step does. -/
theorem sampled_threads {os : S.Os} {hw : S.SHw} {s u : S.SState} {src : S.Src} {v : Nat}
    (hstep : S.SStep (M0.simage p0).code os hw s (.sampled src v) u) :
    u.threads = s.threads := by
  cases hstep with
  | sampled => rfl

/-- After a crash, thread `0` stands at the start address. -/
theorem crash_thread0 {os : S.Os} {hw : S.SHw} {s u : S.SState}
    (hstep : S.SStep (M0.simage p0).code os hw s .crash u) :
    ∃ t, u.threads 0 = some t ∧ t.rip = 0 ∧ t.entry = 0 := by
  cases hstep with
  | crash _ => exact ⟨_, rfl, rfl, rfl⟩

/-- The phase of a coupled pair of states: thread `0` of S stands before its call exactly
    while context `0` of A stands at the send, and at the jump back exactly while A stands
    at the jump. -/
def Phase (s : S.SState) (u : CSys) : Prop :=
  ∃ t, s.threads 0 = some t ∧ ((t.rip ≤ 6 ∧ (u.ctl 0).pc = 4) ∨
    (t.rip = 7 ∧ (u.ctl 0).pc = 5))

/-- The ends of a coupled pair agree: context `0` has started and not ended, in domain
    `0`, on both machines, and no other context has started. -/
theorem endRel_p0 {tr : S.STrace} {s : S.SState} {u : CSys}
    (hs : p0Inv s) (ht : ∃ t, s.threads 0 = some t) (hu : P0Inv u) :
    M0.EndRel p0 tr s u := by
  obtain ⟨t0, ht0⟩ := ht
  obtain ⟨hentry0, hdone0, -⟩ := hs.2.1 t0 ht0
  intro c _ _
  constructor
  · intro k t hk hctx
    have hk0 : k = 0 := by
      by_cases hk0 : k = 0
      · exact hk0
      · rw [hs.1 k hk0] at hk
        cases hk
    subst hk0
    have htt : t = t0 := Option.some.inj (hk.symm.trans ht0)
    subst htt
    have hc0 : c = 0 := by
      rw [hentry0, p0_simage_ctxOf] at hctx
      simp only [↓reduceIte, Option.some.injEq] at hctx
      exact hctx.symm
    subst hc0
    refine ⟨?_, ?_, ?_⟩
    · show u.ref.started 0 = true
      rw [hu.1.1 0]
      rfl
    · show (t.done || (s.stopping.map Prod.fst).contains 0) = u.ref.ended 0
      have hinvstop : s.stopping = [] := hs.2.2.2.2
      rw [hdone0, hinvstop, hu.1.2.1 0]
      rfl
    · show S.DomainAtEnd tr (M0.simage p0) 0 t (u.ref.dom 0)
      rw [hu.1.2.2.1 0]
      refine Or.inr ⟨?_, 0, ?_, ?_⟩
      · intro w d' _ _ hop
        rw [p0_op_none] at hop
        cases hop
      · simp only [hentry0, p0_simage_ctxOf, ↓reduceIte]
      · rw [p0_simage_decl]
        exact p0_sdeclOf.2.2.1 0
  · intro hcne hstarted
    rw [hu.1.1 c] at hstarted
    simp only [decide_eq_true_eq] at hstarted
    exact (hcne hstarted).elim

/-- The exchanges the send event of `p0` emits on A. -/
theorem aExch_send {d cell w : Nat} :
    aExchangesAll (CEv.emit
      (some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d cell w false))) =
      [(0, true, 0, 0, 0, [])] := rfl

/-- The exchanges the jump event of `p0` emits on A: none. -/
theorem aExch_jump {d cell w : Nat} {rd : Bool} :
    aExchangesAll (CEv.emit (some (.act 0 none false d cell w rd))) = [] := rfl

/-- The exchanges the crash event emits on A. -/
theorem aExch_crash :
    aExchangesAll (CEv.emit (some (.env .crash))) = [(0, false, 1, 0, 0, [])] := rfl

/-- The exchanges a write-back emits on A: none. -/
theorem aExch_writeBack {l : Nat} :
    aExchangesAll (CEv.emit (some (.env (.writeBack l)))) = [] := rfl

/-- The exchanges a transient run emits on A: none. -/
theorem aExch_spec {c pc n cell w ds : Nat} {sc : List TChoice} :
    aExchangesAll (CEv.emit (some (.spec c pc n cell w sc ds))) = [] := rfl

/-- The exchanges a noise step emits on A: none. -/
theorem aExch_noise {cell w : Nat} :
    aExchangesAll (CEv.emit (some (.noise cell w))) = [] := rfl

/-- The exchanges of an emitted run appends over the events. -/
theorem aExch_emitted_append (es es' : List (Option CEv)) :
    aExchangesAll (emitted CEv.emit (es ++ es')) =
      aExchangesAll (emitted CEv.emit es) ++ aExchangesAll (emitted CEv.emit es') := by
  simp only [emitted, List.flatMap_append, aExchangesAll, List.filterMap_append]

/-- The exchanges of an emitted cons appends. -/
theorem aExch_emitted_cons (e : Option CEv) (es : List (Option CEv)) :
    aExchangesAll (emitted CEv.emit (e :: es)) =
      aExchangesAll (CEv.emit e) ++ aExchangesAll (emitted CEv.emit es) := by
  simp only [emitted, List.flatMap_cons, aExchangesAll, List.filterMap_append]

/-- Filtering a singleton by the device predicate of `p0` keeps it where the device
    predicate is false at its head. -/
theorem filter_device_singleton {x : Nat × Bool × Nat × Nat × Nat × List Nat}
    (hx : (M0.sdeclOf p0).device x.1 = false) :
    [x].filter (fun e => !(M0.sdeclOf p0).device e.1) = [x] := by
  simp only [List.filter_cons, hx, show (!false) = true from rfl, ↓reduceIte,
    List.filter_nil]

/-- A hardware choice satisfying the rows the image's hardware admits, with the same
    hash, mac, key store, crash and fault kinds and page size. -/
theorem forward_hw {hw : S.SHw} (hhw : M0.hwOkS p0 hw) :
    ∃ h, M0.rowsHold p0 h ∧ h.hash = hw.hash ∧ h.mac = hw.mac ∧ h.keyOf = hw.keyOf ∧
      h.crashes = hw.crashes ∧ h.faults = hw.faults ∧ h.cpuFaults = hw.cpuFaults ∧
      hw.pageBytes = 8 * h.pageWords := by
  obtain ⟨hcpuF, hfaultF, -, -, -⟩ := p0_hwOkS_facts hhw
  obtain ⟨h0, hrowsS, hplat, hhash, hmac, hkey, hpage, -, -, -, -, -, -, -, -, -, -,
    -, -⟩ := hhw
  have hm3 : 3 ∈ M0.rowsOfS p0 := by
    rw [p0_rowsOfS]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have hm18 : 18 ∈ M0.rowsOfS p0 := by
    rw [p0_rowsOfS]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hm19 : 19 ∈ M0.rowsOfS p0 := by
    rw [p0_rowsOfS]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))
  have hm7 : 7 ∈ M0.rowsOfS p0 := by
    rw [p0_rowsOfS]
    exact List.mem_cons_self
  have h3 : h0.faults = false := hrowsS 3 hm3
  have h7 : h0.cpuFaults = false := hrowsS 7 hm7
  refine ⟨{ h0 with blindHost := false, crashes := hw.crashes }, ⟨?_, hplat, ?_⟩,
    hhash.symm, hmac.symm, hkey.symm, rfl, ?_, ?_, hpage⟩
  · intro i hi
    rw [p0_rowsOf] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact h7
    · exact h3
    · exact hrowsS 18 hm18
    · exact hrowsS 19 hm19
  · show false = ((S.osCatalogue (osOfText p0)).map fun c => c.io.blind).getD false
    exact p0_blind_false.symm
  · show h0.faults = hw.faults
    rw [hfaultF]
    exact h3
  · show h0.cpuFaults = hw.cpuFaults
    rw [hcpuF]
    exact h7

end Gabbro.Core.Goal
