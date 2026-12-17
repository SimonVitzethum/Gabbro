module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Base
public import Core.Trusted.Proofs.Platform.S.Contract

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-- A hardware of S for a refuter text: the rows it selects are among `7`, `3` and `38`
    (none confined), or exactly the given list `rows` with those properties; the image
    code lies below `N ≤ 2 ^ 32`; crashes and faults of the hardware are the given
    Booleans (row `3` holds only when faults are off, which the caller ensures through
    `h3`). -/
theorem exists_hwOkS_rText {M : CodeModel} {p : String} {rows : List Nat} {N : Nat}
    (hrows : M.rowsOfS p = rows) (hsub : ∀ i ∈ rows, i = 7 ∨ i = 3 ∨ i = 38)
    (hconf : ∀ c, ¬ ∃ i ∈ rows, i % 32 = 0 ∧ i / 32 = c)
    (hcode : ∀ a, (∃ i, (M.simage p).code a = some i) → a < N)
    (hN : N ≤ 2 ^ 32) {crashes faults : Bool}
    (h3 : 3 ∈ rows → faults = false) :
    ∃ hw, M.hwOkS p hw ∧ hw.crashes = crashes ∧ hw.faults = faults ∧
      hw.bufLimit = some 0 ∧ hw.cpuFaults = false ∧ hw.sampling = false ∧
      hw.specBarrier = true ∧ hw.specFollowsCode = true ∧ hw.doit = true ∧
      hw.fixedFreq = true ∧ hw.valPrefetch = false ∧ hw.confined = (fun _ => false) ∧
      hw.retAddr = (fun i => i % 2 ^ 32) ∧ hw.pageBytes = 4096 := by
  obtain ⟨h0, hh0⟩ := Hw.CryptoOk_erfuellbar
  set h : Hw := { h0 with
    pageWords := 512, dur := fun _ _ _ => 1, touch := fun _ _ _ => 0,
    wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, storeBypass := false,
    bufferSampling := false, specBarrier := true, specFollowsCode := true, cpuFaults := false,
    faults := faults, crashes := crashes, dmaCoherent := true, iommuFlushOnRevoke := true,
    persistAtomic8 := true, blindHost := false, specWindow := 0 } with hhdef
  set hw : S.SHw := { S.shwZero with
    hash := h.hash, mac := h.mac, keyOf := h.keyOf, crashes := crashes, faults := faults,
    retAddr := fun i => i % 2 ^ 32, doit := true, fixedFreq := true, valPrefetch := false,
    specBarrier := true, specFollowsCode := true, sampling := false, bufLimit := some 0,
    pageBytes := 4096, confined := fun _ => false } with hwdef
  have hplat : h.PlatformOk := by
    refine ⟨hh0, ⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one, rfl, ?_, rfl, rfl, rfl⟩
    intro tl x
    show tl.foldl (fun acc p => acc + p.2) 0 + x.2 ≤ (tl ++ [x]).foldl (fun acc p => acc + p.2) 0
    rw [List.foldl_append]
    exact Nat.le_refl _
  have hholds : ∀ i ∈ rows, (catalogue i).holds h := by
    intro i hi
    rcases hsub i hi with rfl | rfl | rfl
    · show h.cpuFaults = false
      rfl
    · show h.faults = false
      exact h3 hi
    · exact ⟨by omega, fun _ _ _ _ _ => rfl⟩
  refine ⟨hw, ⟨h, ?_, hplat, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    (fun _ => rfl), ?_, ⟨0, rfl⟩, ?_, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩
  · intro i hi
    rw [hrows] at hi
    exact hholds i hi
  · intro hc
    exact hc
  · intro hc
    exact hc
  · intro hc
    change (false = true) at hc
    cases hc
  · intro i
    show i % 2 ^ 32 < 2 ^ 32
    exact Nat.mod_lt i (by omega)
  · intro i j hi hj hij
    have hiN : i < N := hcode i (Option.isSome_iff_exists.mp hi)
    have hjN : j < N := hcode j (Option.isSome_iff_exists.mp hj)
    show i % 2 ^ 32 < j % 2 ^ 32
    rw [Nat.mod_eq_of_lt (show i < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show j < 2 ^ 32 by omega)]
    omega
  · intro hcon
    obtain ⟨i, hi, hm⟩ := hcon
    rw [hrows] at hi
    rcases hsub i hi with rfl | rfl | rfl <;> omega
  · intro hcon
    obtain ⟨i, hi, hm⟩ := hcon
    rw [hrows] at hi
  · intro hcon
    obtain ⟨i, hi, hm⟩ := hcon
    rw [hrows] at hi
  · intro hcon
    obtain ⟨i, hi, hm⟩ := hcon
    rw [hrows] at hi
  · intro hcon
    obtain ⟨i, hi, hm⟩ := hcon
    rw [hrows] at hi
    rcases hsub i hi with rfl | rfl | rfl <;> exact absurd hm (by omega)
  · intro c
    constructor
    · intro hc
      change (false = true) at hc
      cases hc
    · intro hc
      obtain ⟨i, hi, hm, hd⟩ := hc
      rw [hrows] at hi
      exact absurd ⟨i, hi, hm, hd⟩ (hconf c)

/-- The host contract of a refuter text with no durable region is the generic one, kept
    by `os0`. -/
theorem rText_scontract {M : CodeModel} {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d)
    (hos : ∀ d ∈ ds, ∀ n, d ≠ DeclLine.os n)
    (hdur : ∀ d ∈ ds, ∀ b n, d ≠ DeclLine.durable b n)
    (h17 : 17 ∉ rowsOfText (rText ds)) (h19 : 19 ∉ rowsOfText (rText ds)) :
    M.scontract (rText ds) = S.genericContract := by
  have hos0 : osOfText (rText ds) = 0 := rText_osOfText hds hos
  have hdur0 : durableOfText (rText ds) = none := by
    show durableOfText (printTextOf ds [p0Send]) = none
    rw [durableOfText_printTextOf hds rText_textOk (rText_ne ds)]
    have key : ∀ ds : List DeclLine, (∀ d ∈ ds, ∀ b n, d ≠ DeclLine.durable b n) →
        ds.foldl (fun o d => match d with | .durable b n => some (b, n) | _ => o) none = none := by
      intro ds
      induction ds with
      | nil => intro _; rfl
      | cons d ds ih =>
        intro hh
        cases d with
        | durable b n => exact absurd rfl (hh _ List.mem_cons_self b n)
        | _ =>
          simp only [List.foldl_cons]
          exact ih (fun x hx => hh x (List.mem_cons_of_mem _ hx))
    exact key ds hdur
  have hf : (decide (17 ∈ rowsOfText (rText ds))) = false := by
    rw [decide_eq_false_iff_not]; exact h17
  have hs : (decide (19 ∈ rowsOfText (rText ds))) = false := by
    rw [decide_eq_false_iff_not]; exact h19
  simp only [CodeModel.scontract, hos0, hdur0, S.osCatalogue, Option.getD_some, hf, hs]
  rfl

/-- A host keeping the contract of a refuter text (any durable region), from the
    catalogue transfer. -/
theorem rText_osOk_ex {M : CodeModel} {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d)
    (hos : ∀ d ∈ ds, ∀ n, d ≠ DeclLine.os n) :
    ∃ os, S.OsOk (M.scontract (rText ds)) os := by
  have hos0 : osOfText (rText ds) = 0 := rText_osOfText hds hos
  obtain ⟨os, hosOk⟩ := osOk_erfuellbar (M.scontract (rText ds)) (by
    simp only [CodeModel.scontract, hos0, S.osCatalogue, Option.getD_some]
    exact Or.inl True.intro) (by
    simp only [CodeModel.scontract, hos0, S.osCatalogue, Option.getD_some]
    rfl) (by
    simp only [CodeModel.scontract, hos0, S.osCatalogue, Option.getD_some]
    rfl)
  exact ⟨os, hosOk⟩

theorem reloc_zero (i : S.SInstr) : i.reloc 0 = i := by
  cases i <;> simp only [S.SInstr.reloc, Nat.add_zero]

/-- The code list a one-form image produces is its template relabelled by `0`. -/
theorem image_code_of {M : CodeModel} {p : String} {T : List (S.SInstr × Option S.SOp)}
    (hforms : M.srules.forms p = [p]) (hT : M.srules.template p = T) (a : Nat) :
    (M.simage p).code a = (T[a]?).map Prod.fst ∧
      (M.simage p).ann a = (T[a]?).bind Prod.snd := by
  have hcode : M.srules.code p = T.map (fun q => (q.1.reloc 0, q.2)) := by
    simp only [S.Rules.code, hforms, hT, S.layout, List.append_nil]
  constructor
  · show (((M.srules.code p)[a]?).map Prod.fst) = (T[a]?).map Prod.fst
    rw [hcode, List.getElem?_map]
    cases h : T[a]? with
    | none => rfl
    | some q => simp only [h, Option.map_some, reloc_zero]
  · show (((M.srules.code p)[a]?).bind Prod.snd) = (T[a]?).bind Prod.snd
    rw [hcode, List.getElem?_map]
    cases h : T[a]? with
    | none => rfl
    | some q => simp only [h, Option.map_some, reloc_zero]

/-- The context map of a one-form image of a text declaring no entry. -/
theorem image_ctxOf_of {M : CodeModel} {p : String}
    (hentries : entriesOfText p = []) (a : Nat) :
    (M.simage p).decl.ctxOf a = if a = 0 then some 0 else none := by
  show M.srules.ctxOf p (entriesOfText p) a = if a = 0 then some 0 else none
  rw [hentries]
  simp only [S.Rules.ctxOf, List.find?_nil, Option.map_none]

/-- Happens-before on S strictly increases the step index. -/
theorem shb_lt {tr : S.STrace} {img : S.SImage} {a b : Nat} (h : S.SHb tr img a b) : a < b := by
  induction h with
  | po hlt _ _ _ => exact hlt
  | sync hsync => exact hsync.1
  | trans _ _ ih1 ih2 => omega

theorem not_crashBetween_succ {tr : S.STrace} {a : Nat} : ¬ S.CrashBetween tr a (a + 1) := by
  rintro ⟨k, _, hk1, hk2, -⟩
  omega

theorem not_crashBetween_of_event {tr : S.STrace} {a b : Nat} (h : a = b ∨ b < a + 2) :
    ¬ S.CrashBetween tr a b := by
  rintro ⟨k, _, hk1, hk2, -⟩
  omega

/-- The generic host keeps the contract of a refuter text with no durable region. -/
theorem rText_osOk_generic {M : CodeModel} {ds : List DeclLine}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hos : ∀ d ∈ ds, ∀ n, d ≠ DeclLine.os n)
    (hdur : ∀ d ∈ ds, ∀ b n, d ≠ DeclLine.durable b n) :
    S.OsOk (M.scontract (rText ds)) S.genericOs := by
  have hos0 : osOfText (rText ds) = 0 := rText_osOfText hds hos
  have hdur0 : durableOfText (rText ds) = none := by
    show durableOfText (printTextOf ds [p0Send]) = none
    rw [durableOfText_printTextOf hds rText_textOk (rText_ne ds)]
    have key : ∀ ds : List DeclLine, (∀ d ∈ ds, ∀ b n, d ≠ DeclLine.durable b n) →
        ds.foldl (fun o d => match d with | .durable b n => some (b, n) | _ => o) none = none := by
      intro ds
      induction ds with
      | nil => intro _; rfl
      | cons d ds ih =>
        intro hh
        cases d with
        | durable b n => exact absurd rfl (hh _ List.mem_cons_self b n)
        | _ =>
          simp only [List.foldl_cons]
          exact ih (fun x hx => hh x (List.mem_cons_of_mem _ hx))
    exact key ds hdur
  obtain ⟨hio, hsp, hex, hpers⟩ : (M.scontract (rText ds)).io = S.genericContract.io ∧
      (M.scontract (rText ds)).spawnCall = 3 ∧ (M.scontract (rText ds)).exitCall = 4 ∧
      (∀ x, (M.scontract (rText ds)).persistent x = false) := by
    unfold CodeModel.scontract
    rw [hos0, hdur0]
    exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  have hg := S.osOk_genericOs.1
  refine ⟨hg.total, hg.answerWord, ?_, ?_, ?_, ?_, ?_, ?_, hg.spawnAnswers, hg.spawnFails, ?_,
    ?_, ?_, ?_, ?_, hg.keepsRegs, hg.keepsFlags, ?_, ?_, ?_, hg.disjointMaps, ?_, ?_⟩
  · intro n args view view' mapped r r' ps ps' hinput hanswer hr' hps'
    rw [hio] at hinput
    exact hg.inputsFree n args view view' mapped r r' ps ps' hinput hanswer hr' hps'
  · intro n args v v' mapped r ps hinput hsame hanswer
    rw [hio] at hinput
    have hsame' : S.SameReads S.genericContract n args v v' := by
      intro a b len hr hab hlt
      exact hsame a b len (by rw [hio]; exact hr) hab hlt
    exact hg.readsOnly n args v v' mapped r ps hinput hsame' hanswer
  · intro n args view mapped r ps hanswer pp hp
    obtain ⟨h1, h2, a, len, hfill, hle1, hle2⟩ :=
      hg.stores n args view mapped r ps hanswer pp hp
    exact ⟨h1, h2, a, len, by rw [hio]; exact hfill, hle1, hle2⟩
  · intro n args e sp h
    have h' := hg.spawns n args e sp h
    rw [hsp]
    exact h'
  · intro n
    rw [hex]
    exact hg.exits n
  · intro n args k
    rw [hio]
    exact hg.stops n args k
  · intro n args view mapped r ps h1 hanswer
    rw [hio] at h1
    exact hg.stopAnswer n args view mapped r ps h1 hanswer
  · intro n args view mapped r ps h1 hanswer hr
    rw [hio] at h1
    rw [hio]
    exact hg.mapsFixed n args view mapped r ps h1 hanswer hr
  · intro x
    rw [hpers x]
  · intro n args args' view mapped r ps hblind houtput hlen hagree hanswer
    rw [hio] at hblind houtput hagree
    exact hg.blindAnswers n args args' view mapped r ps hblind houtput hlen hagree hanswer
  · intro n args view mapped r ps h1 hanswer
    rw [hio] at h1
    exact hg.revokeAnswer n args view mapped r ps h1 hanswer
  · intro n args r
    rw [hio]
    exact hg.mapsAgree n args r
  · intro n
    rw [hio]
    exact hg.fixedAgree n
  · intro n args
    rw [hio]
    exact hg.blocksAgree n args
  · intro hf
    refine ⟨rfl, ?_⟩
    intro n args view view' mapped mapped' r ps hinput hanswer
    rw [hio] at hinput
    have hn0 : n = 0 := by
      by_contra hn
      change (if n = 0 then some (args.getD 0 0) else none).isSome = true at hinput
      rw [if_neg hn] at hinput; cases hinput
    subst hn0
    obtain ⟨hps, hcond⟩ := hanswer
    exact ⟨hps, by rw [if_pos rfl] at hcond ⊢; exact hcond⟩
  · intro hf
    rfl

/-- The successor state of an execution step that leaves stale entries and the quotient
    unchanged (moves, loads, stores and jumps). -/
def execSucc (s : S.SState) (k : Nat) (t' : S.Thread) (m' : S.Bytes) : S.SState :=
  ⟨fun j => if j = k then some t' else s.threads j, m', s.durable, s.stale, s.starts, s.quot,
    s.flushing, s.mapped, s.offer⟩

theorem execSucc_threads (s : S.SState) (k : Nat) (t' : S.Thread) (m' : S.Bytes) (j : Nat) :
    (execSucc s k t' m').threads j = if j = k then some t' else s.threads j := rfl

theorem step_movRI {img : S.SImage} {os : S.Os} {hw : S.SHw} {s : S.SState} {k : Nat}
    {t : S.Thread} {d : S.GReg} {v : Nat} (hk : s.threads k = some t) (hdone : t.done = false)
    (hblocked : t.blocked = false) (hcode : img.code t.rip = some (.movRI d v))
    (henc : v < 2 ^ 64)
    (hbuf : ∀ n, hw.bufLimit = some n → ((t.set d v).next).buf.length ≤ n + 1) :
    S.SStep img.code os hw s (.exec k t.rip) (execSucc s k (t.set d v).next s.mem) := by
  refine S.SStep.exec hk hdone hblocked hcode ?_ (S.Exec.movRI d v) hbuf ?_ ?_
  · simp only [S.SInstr.encodable, decide_eq_true_eq]
    exact henc
  · intro h
    cases h
  · intro o r h
    rcases h with h | h <;> cases h

theorem step_movRR {img : S.SImage} {os : S.Os} {hw : S.SHw} {s : S.SState} {k : Nat}
    {t : S.Thread} {d src : S.GReg} (hk : s.threads k = some t) (hdone : t.done = false)
    (hblocked : t.blocked = false) (hcode : img.code t.rip = some (.movRR d src))
    (hbuf : ∀ n, hw.bufLimit = some n → ((t.set d (t.reg src)).next).buf.length ≤ n + 1) :
    S.SStep img.code os hw s (.exec k t.rip) (execSucc s k (t.set d (t.reg src)).next s.mem) := by
  refine S.SStep.exec hk hdone hblocked hcode rfl (S.Exec.movRR d src) hbuf ?_ ?_
  · intro h
    cases h
  · intro o r h
    rcases h with h | h <;> cases h

theorem step_load {img : S.SImage} {os : S.Os} {hw : S.SHw} {s : S.SState} {k : Nat}
    {t : S.Thread} {d : S.GReg} {o : S.Mem} (hk : s.threads k = some t) (hdone : t.done = false)
    (hblocked : t.blocked = false) (hcode : img.code t.rip = some (.load d o))
    (henc : o.encodable = true)
    (hbuf : ∀ n, hw.bufLimit = some n →
      ((t.set d (S.read64 (t.view s.mem) (t.addr o))).next).buf.length ≤ n + 1) :
    S.SStep img.code os hw s (.exec k t.rip)
      (execSucc s k (t.set d (S.read64 (t.view s.mem) (t.addr o))).next s.mem) := by
  refine S.SStep.exec hk hdone hblocked hcode henc (S.Exec.load d o) hbuf ?_ ?_
  · intro h
    cases h
  · intro o' r h
    rcases h with h | h <;> cases h

theorem step_store {img : S.SImage} {os : S.Os} {hw : S.SHw} {s : S.SState} {k : Nat}
    {t : S.Thread} {o : S.Mem} {r : S.GReg} (hk : s.threads k = some t) (hdone : t.done = false)
    (hblocked : t.blocked = false) (hcode : img.code t.rip = some (.store o r))
    (henc : o.encodable = true)
    (hbuf : ∀ n, hw.bufLimit = some n →
      ({ t.next with buf := t.buf ++ [⟨t.addr o, S.bytesOf (t.reg r)⟩] } : S.Thread).buf.length ≤
        n + 1) :
    S.SStep img.code os hw s (.exec k t.rip)
      (execSucc s k { t.next with buf := t.buf ++ [⟨t.addr o, S.bytesOf (t.reg r)⟩] } s.mem) := by
  refine S.SStep.exec hk hdone hblocked hcode henc (S.Exec.store o r) hbuf ?_ ?_
  · intro h
    cases h
  · intro o' r' h
    rcases h with h | h <;> cases h

theorem step_jmp {img : S.SImage} {os : S.Os} {hw : S.SHw} {s : S.SState} {k : Nat}
    {t : S.Thread} {target : Nat} (hk : s.threads k = some t) (hdone : t.done = false)
    (hblocked : t.blocked = false) (hcode : img.code t.rip = some (.jmp target))
    (hbuf : ∀ n, hw.bufLimit = some n → ({ t with rip := target } : S.Thread).buf.length ≤ n + 1) :
    S.SStep img.code os hw s (.exec k t.rip) (execSucc s k { t with rip := target } s.mem) := by
  refine S.SStep.exec hk hdone hblocked hcode rfl (S.Exec.jmp target) hbuf ?_ ?_
  · intro h
    cases h
  · intro o r h
    rcases h with h | h <;> cases h

theorem step_cmp {img : S.SImage} {os : S.Os} {hw : S.SHw} {s : S.SState} {k : Nat}
    {t : S.Thread} {a b : S.GReg} (hk : s.threads k = some t) (hdone : t.done = false)
    (hblocked : t.blocked = false) (hcode : img.code t.rip = some (.cmp a b))
    (hbuf : ∀ n, hw.bufLimit = some n → ({ t.next with flags := S.cmpFlags (t.reg a) (t.reg b) } :
      S.Thread).buf.length ≤ n + 1) :
    S.SStep img.code os hw s (.exec k t.rip)
      (execSucc s k { t.next with flags := S.cmpFlags (t.reg a) (t.reg b) } s.mem) := by
  refine S.SStep.exec hk hdone hblocked hcode rfl (S.Exec.cmp a b) hbuf ?_ ?_
  · intro h
    cases h
  · intro o r h
    rcases h with h | h <;> cases h

/-- A system call step under a host whose classification facts are supplied. -/
theorem step_call {img : S.SImage} {os : S.Os} {hw : S.SHw} {s : S.SState} {k : Nat}
    {t : S.Thread} {r : Nat} {ps : List S.Pending} (hk : s.threads k = some t)
    (hdone : t.done = false) (hcode : img.code t.rip = some .syscall)
    (hstop : os.stops (t.reg .rax) t.args ≠ some k)
    (hspawn : (os.spawn (t.reg .rax) t.args).isSome → t.buf = [] ∧
      ∀ j, (s.threads j).isNone → (∀ j', j' < j → (s.threads j').isSome) →
        r = j ∧ j < 2 ^ 64 - 1)
    (hbuf : ∀ n, hw.bufLimit = some n → (t.buf ++ ps).length ≤ n + 1)
    (hblocks : os.blocks (t.reg .rax) t.args = true →
      t.blocked = true ∧ (k, t.reg .rax) ∈ s.offer)
    (hr : r < 2 ^ 64) (hbytes : ∀ p ∈ ps, ∀ b ∈ p.bytes, b < 256)
    (hans : os.answer (t.reg .rax) t.args (t.view s.mem) s.mapped r ps) :
    S.SStep img.code os hw s (.call k (t.reg .rax) t.args r ps)
      (S.callState os hw s k t r ps) :=
  S.SStep.call hk hdone hcode hstop hspawn hbuf hblocks hr hbytes hans

theorem generic_answer_input {args : List Nat} {view : S.Bytes} {mapped : List (Nat × Nat)}
    {r : Nat} (hr : r < 2 ^ 64) : S.genericOs.answer 0 args view mapped r [] :=
  ⟨rfl, by rw [if_pos rfl]; exact hr⟩

theorem generic_answer_output_zero {args : List Nat} {view : S.Bytes}
    {mapped : List (Nat × Nat)} (h0 : args.getD 0 0 = 0) (h1 : args.getD 1 0 = 0)
    (h4 : args.getD 4 0 = 0) : S.genericOs.answer 1 args view mapped 0 [] := by
  refine ⟨rfl, ?_⟩
  rw [if_neg (show ¬ ((1 : Nat) = 0) by omega), if_pos rfl, h0, h1, h4]
  rfl

theorem generic_answer_spawn {args : List Nat} {view : S.Bytes} {mapped : List (Nat × Nat)}
    {r : Nat} (hr : r < 2 ^ 64) : S.genericOs.answer 3 args view mapped r [] := by
  refine ⟨rfl, ?_⟩
  rw [if_neg (show ¬ ((3 : Nat) = 0) by omega), if_neg (show ¬ ((3 : Nat) = 1) by omega),
    if_neg (show ¬ ((3 : Nat) = 2) by omega), if_pos rfl]
  exact hr

theorem generic_answer_other {n : Nat} (h0 : n ≠ 0) (h1 : n ≠ 1) (h2 : n ≠ 2) (h3 : n ≠ 3)
    (h5 : n ≠ 5) {args : List Nat} {view : S.Bytes} {mapped : List (Nat × Nat)} :
    S.genericOs.answer n args view mapped 0 [] := by
  refine ⟨rfl, ?_⟩
  rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h5]

theorem generic_answer_map {args : List Nat} {view : S.Bytes} {mapped : List (Nat × Nat)}
    {a : Nat} (ha1 : 2 ^ 32 ≤ a) (ha2 : a % 4096 = 0) (ha3 : a + args.getD 0 0 ≤ 2 ^ 47)
    (ha4 : ∀ a' len', (a', len') ∈ mapped → a + args.getD 0 0 ≤ a' ∨ a' + len' ≤ a) :
    S.genericOs.answer 2 args view mapped a [] := by
  refine ⟨rfl, ?_⟩
  rw [if_neg (show ¬ ((2 : Nat) = 0) by omega), if_neg (show ¬ ((2 : Nat) = 1) by omega),
    if_pos rfl]
  exact Or.inl ⟨a, ha1, ha2, ha3, ha4, rfl⟩

/-- The first thread of a start under the generic host. -/
theorem start_thread (j : Nat) :
    (S.SState.start S.genericOs).threads j =
      if j = 0 then some ⟨0, fun q => S.word 0, ⟨false, false, false, false, false, false, false⟩,
        [], false, 0, false⟩ else none := rfl

theorem start_thread_reg (q : S.GReg) :
    ((S.SState.start S.genericOs).threads 0).map (fun t => t.reg q) = some 0 := by
  show (some (S.Thread.start S.genericOs.startRegs S.genericOs.startFlags)).map
    (fun t => t.reg q) = some 0
  simp only [Option.map_some, S.Thread.start, S.genericOs, word_zero]

/-- A register move on a thread changes no register but its destination (as a value). -/
theorem set_reg (t : S.Thread) (d : S.GReg) (v : Nat) (q : S.GReg) :
    (t.set d v).reg q = if q = d then S.word v else t.reg q := rfl

theorem set_reg_ne {t : S.Thread} {d q : S.GReg} (h : q ≠ d) (v : Nat) :
    (t.set d v).reg q = t.reg q := by
  simp only [set_reg, h, ↓reduceIte]

end Gabbro.Core.Goal.M1.RefS
