module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Images.ImagesO

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `RefinesIdealS` refuter (NV:235, index `10`): one thread loads the word at
  `60`, an outside party writes `2` there, and the thread loads it again. The
  two loads are silent, so an ideal unit containing both cannot be split at
  the outside write (the footprint premise of `IRun.split` forbids it: both
  loads touch `60`). The outside party is declared in the header and the
  hardware confines no party, so by `OutsideKeeps` it may write at any time
  with no window open; `SStep.outside` itself is unconditional. This file
  holds the gadget template, the hardware and image facts, the concrete run,
  and the phase predicates the ideal-run invariant (next files) is stated
  over.
-/
/-- The gadget template of the `RefinesIdealS` refuter: set the address `60`,
    load it into `rdx`, load it into `rcx`, exchange at `60`, loop. -/
def ref10Template : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .rbx 60, none), (S.SInstr.load .rdx ⟨.rbx, 0⟩, none),
    (S.SInstr.load .rcx ⟨.rbx, 0⟩, none), (S.SInstr.xchg ⟨.rbx, 0⟩ .rax, none),
    (S.SInstr.jmp 4, none)]

/-- The word at `60` in a memory of the gadget: byte `60` is `b`, bytes
    `61` to `67` are `0`. -/
def MemR10 (m : S.Bytes) (b : Nat) : Prop :=
  m 60 = b ∧ ∀ a, 60 < a → a < 68 → m a = 0

/-- The phase of the single thread of the two-load gadget. -/
def Phase10 (s : S.SState) : Prop :=
  ∃ t b, (∀ j, s.threads j = if j = 0 then some t else none) ∧ t.buf = [] ∧
    t.done = false ∧ t.blocked = false ∧ t.entry = 0 ∧ s.flushing = [] ∧
    MemR10 s.mem b ∧ (b = 0 ∨ b = 2) ∧
    ((t.rip = 0 ∧ t.reg .rbx = 0 ∧ t.reg .rdx = 0 ∧ t.reg .rcx = 0 ∧ t.reg .rax = 0) ∨
    (t.rip = 1 ∧ t.reg .rbx = 60 ∧ t.reg .rdx = 0 ∧ t.reg .rcx = 0 ∧ t.reg .rax = 0) ∨
    (t.rip = 2 ∧ t.reg .rbx = 60 ∧ (t.reg .rdx = 0 ∨ t.reg .rdx = 2) ∧ t.reg .rcx = 0 ∧
      t.reg .rax = 0) ∨
    (t.rip = 3 ∧ t.reg .rbx = 60 ∧ (t.reg .rdx = 0 ∨ t.reg .rdx = 2) ∧
      (t.reg .rcx = 0 ∨ t.reg .rcx = 2) ∧ t.reg .rax = 0) ∨
    (t.rip = 4 ∧ t.reg .rbx = 60 ∧ (t.reg .rdx = 0 ∨ t.reg .rdx = 2) ∧
      (t.reg .rcx = 0 ∨ t.reg .rcx = 2) ∧ (t.reg .rax = 0 ∨ t.reg .rax = 2) ∧ b = 0))

/-- The weak phase of the gadget state: one thread, empty buffer, at a gadget
    address, no flush in flight. -/
def Weak10 (s : S.SState) : Prop :=
  ∃ t, (∀ j, s.threads j = if j = 0 then some t else none) ∧ t.buf = [] ∧
    t.done = false ∧ t.blocked = false ∧ t.entry = 0 ∧ t.rip ≤ 4 ∧ s.flushing = [] ∧
    s.stopping = []

/-- A gadget phase is a weak phase. -/
theorem phase10_weak {s : S.SState} (hs : Phase10 s) (hstop : s.stopping = []) :
    Weak10 s := by
  obtain ⟨t, b, hthreads, hbuf, hdone, hblocked, hentry, hflushing, -, -, hphase⟩ := hs
  refine ⟨t, hthreads, hbuf, hdone, hblocked, hentry, ?_, hflushing, hstop⟩
  rcases hphase with ⟨hrip, -⟩ | ⟨hrip, -⟩ | ⟨hrip, -⟩ | ⟨hrip, -⟩ | ⟨hrip, -⟩ <;> omega

/-- Relations between the starting and ending thread of a counted path or an
    ideal run of the gadget: the first load sets `rdx` to the word at `60` of
    the start state when the path reaches its address, the second sets `rcx`
    likewise; every other register keeps its start value. -/
def RegRel10 (s t : S.SState) : Prop :=
  ∀ ts tt, s.threads 0 = some ts → t.threads 0 = some tt →
    ts.rip ≤ tt.rip ∧
    tt.reg .rdx = (if ts.rip ≤ 1 ∧ 2 ≤ tt.rip then s.mem 60 else ts.reg .rdx) ∧
    tt.reg .rcx = (if ts.rip ≤ 2 ∧ 3 ≤ tt.rip then s.mem 60 else ts.reg .rcx)

/-- The word at `60` across a counted path or an ideal run of the gadget: it
    changes only at the exchange, which writes `0` over it. -/
def MemRel10 (s t : S.SState) : Prop :=
  ∀ ts tt, s.threads 0 = some ts → t.threads 0 = some tt →
    (tt.rip ≤ 3 → t.mem 60 = s.mem 60) ∧
    (tt.rip = 4 → (ts.rip = 4 → t.mem 60 = s.mem 60) ∧ (ts.rip ≤ 3 → t.mem 60 = 0))

/-- The hardware and image facts of the two-load gadget text. -/
theorem ref10_setup {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hforms : M.srules.forms (rText [.outside 1 0, .switch 20010 20010]) =
      [rText [.outside 1 0, .switch 20010 20010]])
    (hT : M.srules.template (rText [.outside 1 0, .switch 20010 20010]) = ref10Template) :
    ∃ hw, M.hwOkS (rText [.outside 1 0, .switch 20010 20010]) hw ∧ hw.splitDetect = false ∧
      hw.confined = (fun _ => false) ∧ hw.crashes = false ∧ hw.faults = false ∧
      hw.cpuFaults = false ∧ hw.sampling = false ∧ hw.specFollowsCode = true ∧
      (M.simage (rText [.outside 1 0, .switch 20010 20010])).code 0 = some (.movRI .rbx 60) ∧
      (M.simage (rText [.outside 1 0, .switch 20010 20010])).code 1 = some (.load .rdx ⟨.rbx, 0⟩) ∧
      (M.simage (rText [.outside 1 0, .switch 20010 20010])).code 2 = some (.load .rcx ⟨.rbx, 0⟩) ∧
      (M.simage (rText [.outside 1 0, .switch 20010 20010])).code 3 = some (.xchg ⟨.rbx, 0⟩ .rax) ∧
      (M.simage (rText [.outside 1 0, .switch 20010 20010])).code 4 = some (.jmp 4) ∧
      (∀ a, 5 ≤ a → (M.simage (rText [.outside 1 0, .switch 20010 20010])).code a = none) ∧
      (∀ a, (M.simage (rText [.outside 1 0, .switch 20010 20010])).ann a = none) ∧
      (M.simage (rText [.outside 1 0, .switch 20010 20010])).decl.outside 1 = true ∧
      (M.simage (rText [.outside 1 0, .switch 20010 20010])).decl.ctxOf 0 = some 0 := by
  have hprint : ∀ d ∈ ([.outside 1 0, .switch 20010 20010] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> exact True.intro
  have hdev : ∀ d ∈ ([.outside 1 0, .switch 20010 20010] : List DeclLine), ∀ dv c ps,
      d ≠ DeclLine.device dv c ps := by
    intro d hd dv c ps h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hos : ∀ d ∈ ([.outside 1 0, .switch 20010 20010] : List DeclLine), ∀ m, d ≠ DeclLine.os m := by
    intro d hd m h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hentry : ∀ d ∈ ([.outside 1 0, .switch 20010 20010] : List DeclLine), ∀ c l,
      d ≠ DeclLine.entry c l := by
    intro d hd c l h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hrowsText : rowsOfText (rText [.outside 1 0, .switch 20010 20010]) = [] := by
    show rowsOfText (printTextOf [.outside 1 0, .switch 20010 20010] [p0Send]) = []
    rw [rowsOfText_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.filterMap_cons, List.filterMap_nil]
  have hfaults : (Decl.ofText (rText [.outside 1 0, .switch 20010 20010])).faults = none := by
    show (Decl.ofText (printTextOf [.outside 1 0, .switch 20010 20010] [p0Send])).faults = none
    rw [decl_faults_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.foldl_cons, List.foldl_nil]
  have hrows : M.rowsOfS (rText [.outside 1 0, .switch 20010 20010]) = [7, 7, 3] := by
    rw [rText_rowsOfS hE hprint hdev hos, hrowsText]
    simp only [CodeModel.decl, hfaults, ↓reduceIte, List.nil_append, List.cons_append]
  obtain ⟨hw, hhw, hcrash, hfault, -, hcpu, hsamp, -, hspecf, -, -, -, hconf, -, -⟩ :=
    exists_hwOkS_rText (crashes := false) (faults := false) hrows
      (fun i hi => by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl))
      (fun c hc => by
        obtain ⟨i, hi, hm, -⟩ := hc
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> omega)
      (image_code_lt hforms hT)
      (by simp only [ref10Template, List.length_cons, List.length_nil]; omega)
      (fun _ => rfl)
  have hhwF : M.hwOkS (rText [.outside 1 0, .switch 20010 20010]) { hw with splitDetect := false } := by
    obtain ⟨h, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17,
      c18, c19, c20⟩ := hhw
    exact ⟨h, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17,
      c18, c19, c20⟩
  have hcodeOf : ∀ a, (M.simage (rText [.outside 1 0, .switch 20010 20010])).code a =
      (ref10Template[a]?).map Prod.fst := fun a => (image_code_of hforms hT a).1
  have hcode0 : (M.simage (rText [.outside 1 0, .switch 20010 20010])).code 0 =
      some (.movRI .rbx 60) := by
    rw [hcodeOf]
    simp only [ref10Template, List.getElem?_cons_zero, Option.map_some]
  have hcode1 : (M.simage (rText [.outside 1 0, .switch 20010 20010])).code 1 =
      some (.load .rdx ⟨.rbx, 0⟩) := by
    rw [hcodeOf]
    simp only [ref10Template, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode2 : (M.simage (rText [.outside 1 0, .switch 20010 20010])).code 2 =
      some (.load .rcx ⟨.rbx, 0⟩) := by
    rw [hcodeOf]
    simp only [ref10Template, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode3 : (M.simage (rText [.outside 1 0, .switch 20010 20010])).code 3 =
      some (.xchg ⟨.rbx, 0⟩ .rax) := by
    rw [hcodeOf]
    simp only [ref10Template, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode4 : (M.simage (rText [.outside 1 0, .switch 20010 20010])).code 4 =
      some (.jmp 4) := by
    rw [hcodeOf]
    simp only [ref10Template, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode5 : ∀ a, 5 ≤ a → (M.simage (rText [.outside 1 0, .switch 20010 20010])).code a = none := by
    intro a ha
    rw [hcodeOf, List.getElem?_eq_none_iff.mpr (by
      simp only [ref10Template, List.length_cons, List.length_nil]; omega)]
    simp only [Option.map_none]
  have hann : ∀ a, (M.simage (rText [.outside 1 0, .switch 20010 20010])).ann a = none := by
    have hmem2 : ∀ q ∈ ref10Template, q.2 = none := by
      intro q hq
      simp only [ref10Template, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl
    intro a
    rw [(image_code_of hforms hT a).2]
    cases h : ref10Template[a]? with
    | none => simp only [h, Option.bind_none]
    | some q =>
        have hq : q ∈ ref10Template := List.mem_of_getElem? h
        simp only [h, Option.bind_some, hmem2 q hq]
  have houtside1 : (M.simage (rText [.outside 1 0, .switch 20010 20010])).decl.outside 1 = true := by
    have h1 : (Decl.ofText (rText [.outside 1 0, .switch 20010 20010])).outside 1 = true := by
      show (Decl.ofText (printTextOf [.outside 1 0, .switch 20010 20010] [p0Send])).outside 1 = true
      rw [decl_outside_printTextOf hprint rText_textOk (rText_ne _)]
      rfl
    exact h1
  have hentries : entriesOfText (rText [.outside 1 0, .switch 20010 20010]) = [] :=
    rText_entries hprint hentry
  have hctx0 : (M.simage (rText [.outside 1 0, .switch 20010 20010])).decl.ctxOf 0 = some 0 := by
    rw [image_ctxOf_of hentries 0]
    exact if_pos rfl
  exact ⟨{ hw with splitDetect := false }, hhwF, rfl, hconf, hcrash, hfault, hcpu, hsamp,
    hspecf, hcode0, hcode1, hcode2, hcode3, hcode4, hcode5, hann, houtside1, hctx0⟩

/-- The zero memory reads `0` at every address. -/
theorem read64_zero10 (a : Nat) : S.read64 (fun _ => 0) a = 0 := by
  simp only [S.read64, Nat.zero_mod, zero_mul, List.map_const]
  rfl

/-- The start state is in the initial phase of the gadget. -/
theorem phase10_start : Phase10 (S.SState.start S.genericOs) := by
  refine ⟨S.Thread.start S.genericOs.startRegs S.genericOs.startFlags, 0, fun j => ?_, rfl,
    thread_start_facts.2.1, thread_start_facts.2.2.1, rfl, rfl, ⟨rfl, fun a _ _ => rfl⟩,
    Or.inl rfl, Or.inl ⟨rfl, ?_, ?_, ?_, ?_⟩⟩
  · exact start_thread j
  · show (S.Thread.start S.genericOs.startRegs S.genericOs.startFlags).reg .rbx = 0
    exact start_reg .rbx
  · exact start_reg .rdx
  · exact start_reg .rcx
  · exact start_reg .rax

/-- The concrete two-load run: load, outside write `2` at `60`, load again. -/
theorem ref10_concrete {img : S.SImage}
    (hcode0 : img.code 0 = some (.movRI .rbx 60))
    (hcode1 : img.code 1 = some (.load .rdx ⟨.rbx, 0⟩))
    (hcode2 : img.code 2 = some (.load .rcx ⟨.rbx, 0⟩))
    (houtside1 : img.decl.outside 1 = true)
    (hw : S.SHw) (hconf : hw.confined = (fun _ => false)) :
    ∃ tr sfin tfin, S.SRun img S.genericOs hw (S.SState.start S.genericOs) tr sfin ∧
      S.OutsideKeeps tr img hw hw.confined ∧ sfin.threads 0 = some tfin ∧
      tfin.rip = 3 ∧ tfin.reg .rdx = 0 ∧ tfin.reg .rcx = 2 ∧ tfin.reg .rbx = 60 ∧
      tfin.reg .rax = 0 ∧ sfin.mem 60 = 2 ∧ (∀ a, a ≠ 60 → sfin.mem a = 0) ∧
      sfin.threads 0 = some tfin := by
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have hstep0 := step_movRI (os := S.genericOs) (hw := hw) ht0 thread_start_facts.2.1
    thread_start_facts.2.2.1 (by
      show img.code t0.rip = some (.movRI .rbx 60)
      rw [show t0.rip = 0 from rfl]
      exact hcode0) (by omega)
    (fun m hm => by
      have hb : ((t0.set .rbx 60).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t1 : S.Thread := (t0.set .rbx 60).next with ht1def
  set s1 := execSucc (S.SState.start S.genericOs) 0 t1 (S.SState.start S.genericOs).mem
    with hs1def
  have ht1 : s1.threads 0 = some t1 := by
    rw [hs1def, execSucc_threads]
    simp only [↓reduceIte]
  have ht1rip : t1.rip = 1 := rfl
  have ht1rbx : t1.reg .rbx = 60 := rfl
  have ht1done : t1.done = false := thread_start_facts.2.1
  have ht1blocked : t1.blocked = false := thread_start_facts.2.2.1
  have ht1buf : t1.buf = [] := rfl
  have ht1addr : t1.addr ⟨.rbx, 0⟩ = 60 := rfl
  have hmem1 : s1.mem = (fun _ => 0) := rfl
  have hread1 : S.read64 (t1.view s1.mem) (t1.addr ⟨.rbx, 0⟩) = 0 := by
    have hview : t1.view s1.mem = s1.mem := by
      simp only [S.Thread.view, ht1buf, List.foldl_nil]
    rw [hview, ht1addr, hmem1]
    exact read64_zero10 60
  have hstep1 := step_load (os := S.genericOs) (hw := hw) ht1 ht1done ht1blocked
    (by rw [ht1rip]; exact hcode1)
    (by simp only [S.Mem.encodable, decide_eq_true_eq]; exact Or.inl (by omega))
    (fun m hm => by
      have hb : ((t1.set .rdx (S.read64 (t1.view s1.mem) (t1.addr ⟨.rbx, 0⟩))).next).buf =
          [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t2 : S.Thread :=
    (t1.set .rdx (S.read64 (t1.view s1.mem) (t1.addr ⟨.rbx, 0⟩))).next with ht2def
  set s2 := execSucc s1 0 t2 s1.mem with hs2def
  have ht2 : s2.threads 0 = some t2 := by
    rw [hs2def, execSucc_threads]
    simp only [↓reduceIte]
  have ht2rip : t2.rip = 2 := rfl
  have ht2rbx : t2.reg .rbx = 60 := ht1rbx
  have ht2rdx : t2.reg .rdx = 0 := by
    show (t1.set .rdx (S.read64 (t1.view s1.mem) (t1.addr ⟨.rbx, 0⟩))).reg .rdx = 0
    rw [set_reg, if_pos rfl, hread1]
    exact word_zero
  have ht2rcx : t2.reg .rcx = 0 := by
    show (t1.set .rdx (S.read64 (t1.view s1.mem) (t1.addr ⟨.rbx, 0⟩))).reg .rcx = 0
    rw [set_reg_ne (show (S.GReg.rcx) ≠ .rdx by intro h; cases h)]
    exact start_reg .rcx
  have ht2rax : t2.reg .rax = 0 := by
    show (t1.set .rdx (S.read64 (t1.view s1.mem) (t1.addr ⟨.rbx, 0⟩))).reg .rax = 0
    rw [set_reg_ne (show (S.GReg.rax) ≠ .rdx by intro h; cases h)]
    exact start_reg .rax
  have ht2done : t2.done = false := ht1done
  have ht2blocked : t2.blocked = false := ht1blocked
  have ht2buf : t2.buf = [] := rfl
  have ht2addr : t2.addr ⟨.rbx, 0⟩ = 60 := rfl
  have hmem2 : s2.mem = (fun _ => 0) := rfl
  set su : S.SState := ⟨s2.threads, S.setByte s2.mem 60 2, s2.durable,
    (none, 60 / 8 * 8, S.read64 s2.mem (60 / 8 * 8), []) :: s2.stale, s2.starts,
    s2.quot, s2.flushing, s2.mapped, s2.offer, s2.hist, s2.stopping⟩ with hsudef
  have hstepo : S.SStep img.code S.genericOs hw s2 (.outside 1 60 2) su :=
    S.SStep.outside (by omega)
  have htsu : su.threads 0 = some t2 := ht2
  have hmemsu : su.mem = S.setByte s2.mem 60 2 := rfl
  have hread2 : S.read64 (t2.view su.mem) (t2.addr ⟨.rbx, 0⟩) = 2 := by
    have hview : t2.view su.mem = su.mem := by
      simp only [S.Thread.view, ht2buf, List.foldl_nil]
    rw [hview, ht2addr, hmemsu, hmem2]
    show S.read64 (S.setByte (fun _ => 0) 60 2) 60 = 2
    simp only [S.read64]
    rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    simp only [S.setByte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.zero_add,
      show ¬ ((61 : Nat) = 60) by omega, show ¬ ((62 : Nat) = 60) by omega,
      show ¬ ((63 : Nat) = 60) by omega, show ¬ ((64 : Nat) = 60) by omega,
      show ¬ ((65 : Nat) = 60) by omega, show ¬ ((66 : Nat) = 60) by omega,
      show ¬ ((67 : Nat) = 60) by omega, ↓reduceIte,
      Nat.mod_eq_of_lt (show (2 : Nat) < 256 by omega),
      Nat.zero_mod, zero_mul, pow_zero, mul_one, Nat.add_zero]
  have hstep2 := step_load (os := S.genericOs) (hw := hw) htsu ht2done ht2blocked
    (by rw [ht2rip]; exact hcode2)
    (by simp only [S.Mem.encodable, decide_eq_true_eq]; exact Or.inl (by omega))
    (fun m hm => by
      have hb : ((t2.set .rcx (S.read64 (t2.view su.mem) (t2.addr ⟨.rbx, 0⟩))).next).buf =
          [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t3 : S.Thread :=
    (t2.set .rcx (S.read64 (t2.view su.mem) (t2.addr ⟨.rbx, 0⟩))).next with ht3def
  set sfin := execSucc su 0 t3 su.mem with hsfdef
  have ht3 : sfin.threads 0 = some t3 := by
    rw [hsfdef, execSucc_threads]
    simp only [↓reduceIte]
  have ht3rip : t3.rip = 3 := rfl
  have ht3rbx : t3.reg .rbx = 60 := by
    show (t2.set .rcx (S.read64 (t2.view su.mem) (t2.addr ⟨.rbx, 0⟩))).reg .rbx = 60
    rw [set_reg_ne (show (S.GReg.rbx) ≠ .rcx by intro h; cases h)]
    exact ht2rbx
  have ht3rdx : t3.reg .rdx = 0 := by
    show (t2.set .rcx (S.read64 (t2.view su.mem) (t2.addr ⟨.rbx, 0⟩))).reg .rdx = 0
    rw [set_reg_ne (show (S.GReg.rdx) ≠ .rcx by intro h; cases h)]
    exact ht2rdx
  have ht3rcx : t3.reg .rcx = 2 := by
    show (t2.set .rcx (S.read64 (t2.view su.mem) (t2.addr ⟨.rbx, 0⟩))).reg .rcx = 2
    rw [set_reg, if_pos rfl, hread2]
    rfl
  have ht3rax : t3.reg .rax = 0 := by
    show (t2.set .rcx (S.read64 (t2.view su.mem) (t2.addr ⟨.rbx, 0⟩))).reg .rax = 0
    rw [set_reg_ne (show (S.GReg.rax) ≠ .rcx by intro h; cases h)]
    exact ht2rax
  set tr : S.STrace := [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, S.SEv.exec 0 1),
    (s2, S.SEv.outside 1 60 2), (su, S.SEv.exec 0 2)] with htrdef
  have hrun : S.SRun img S.genericOs hw (S.SState.start S.genericOs) tr sfin :=
    S.SRun.cons hstep0 (S.SRun.cons hstep1 (S.SRun.cons hstepo
      (S.SRun.cons hstep2 (S.SRun.nil _))))
  have hkeep : S.OutsideKeeps tr img hw hw.confined := by
    have htr0 : tr[0]? = some (S.SState.start S.genericOs, S.SEv.exec 0 0) := rfl
    have htr1 : tr[1]? = some (s1, S.SEv.exec 0 1) := rfl
    have htr2 : tr[2]? = some (s2, S.SEv.outside 1 60 2) := rfl
    have htr3 : tr[3]? = some (su, S.SEv.exec 0 2) := rfl
    constructor
    · intro i s party a v hi
      have hi2 : i < 4 := by
        have h1 := (List.getElem?_eq_some_iff.mp hi).1
        rw [htrdef] at h1
        simp only [List.length_cons, List.length_nil] at h1
        omega
      have hi0123 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi0123 with rfl | rfl | rfl | rfl
      · rw [htr0] at hi; cases hi
      · rw [htr1] at hi; cases hi
      · rw [htr2] at hi
        cases hi
        exact ⟨Or.inl houtside1, fun hcon => by rw [hconf] at hcon; cases hcon⟩
      · rw [htr3] at hi; cases hi
    · intro i s party a hi
      have hi2 : i < 4 := by
        have h1 := (List.getElem?_eq_some_iff.mp hi).1
        rw [htrdef] at h1
        simp only [List.length_cons, List.length_nil] at h1
        omega
      have hi0123 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi0123 with rfl | rfl | rfl | rfl
      · rw [htr0] at hi; cases hi
      · rw [htr1] at hi; cases hi
      · rw [htr2] at hi; cases hi
      · rw [htr3] at hi; cases hi
  have hmemfin60 : sfin.mem 60 = 2 := by
    show su.mem 60 = 2
    rw [hmemsu]
    simp only [S.setByte, ↓reduceIte, Nat.mod_eq_of_lt (show (2 : Nat) < 256 by omega)]
  have hmemfin : ∀ a, a ≠ 60 → sfin.mem a = 0 := by
    intro a ha
    show su.mem a = 0
    rw [hmemsu]
    simp only [S.setByte, if_neg ha, hmem2]
  exact ⟨tr, sfin, t3, hrun, hkeep, ht3, ht3rip, ht3rdx, ht3rcx, ht3rbx, ht3rax,
    hmemfin60, hmemfin, ht3⟩

end Gabbro.Core.Goal.M1.RefS
