module

public import Core.Trusted.Proofs.Platform.S.Whole.Pages
public import Core.Lang.M0a.Proofs.Decls.Pages
public import Core.Lang.M0a.Proofs.Image.Run.Step
public import Core.Lang.M0a.Proofs.Image.Conjuncts
public import Core.Lang.M0a.Proofs.Run.Rows

/-
  The runs of the image of a program, on every machine and under every host its text admits.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable {p : Prog}

theorem leads_over {I : Img} {T : Mid → Due → Pt → Prop} (hT : ∀ u d p, T u d p → u.over = false) {u : Mid} {d : Due}
    {q : Pt} (h : Leads I T u d q) : u.over = false := by
  induction h with
  | here h => exact hT _ _ _ h
  | quiet h => exact h.source
  | move T' h _ ih =>
    cases h with
    | go _ _ _ h | lent _ _ _ _ h => exact ih _ _ _ (h ⟨false, false, false, false, false, false⟩)
    | noted _ _ h => cases h <;> rfl
    | asked _ _ _ h => exact ih _ _ _ (h 0 0)
    | held _ _ h | drop _ _ h | send _ _ _ _ _ _ _ h | exit _ _ _ _ h => exact h.source
    | given _ _ _ h | enter _ _ _ _ h | leave _ _ _ h => exact ih _ _ _ h
    | map _ _ _ _ _ _ h | look _ _ _ _ _ h | wait _ _ _ _ _ h => exact h.choose_spec.1.source
    | unmap _ _ _ _ _ h => exact ih _ _ _ (h 0 0)

/-- No line of a program of today waits for an answer: a wait begins with a loose register, and the lowering of a
    block has none. -/
theorem prog_awake (hl : p.Lockless) : ¬ (treeImg p.code).waits := fun ⟨m, hm⟩ => by
  obtain ⟨ro, hro, h1⟩ := typed_low p.number p.main hl.main [] 0 (fun _ => .num) nofun ⟨rfl, nofun⟩
  have ht : By ro .no p.code := by
    rw [p.code_split hl.locks, p.lowBody_main hl.locks]
    exact Typed.app (t := .atom .stop .done) ⟨.no, ⟨rfl, rfl⟩, rfl⟩ h1
  exact ht.awake (fun r h => absurd h (hro.2 (fun _ => nofun) r)) (fun r h1 h2 => by cases h1.symm.trans h2) m hm

/-- What holds at every line of an accepted program: it has one context. -/
theorem _root_.Gabbro.Core.Lang.M0a.Prog.Accepted.spotSound (hp : p.Accepted) {tr : List Exchange} {a : Atom} {S : Regs}
    (h : Spot Regs.zero p.code tr a S) : Sound none p.decls.memory a S :=
  let ⟨h1, h2⟩ := hp.spotEntry hp.no_locks Regs.new_zero h
  ⟨h1, .of h2, fun _ => h.all hp.code_plain⟩

/-- The lines of a program, and that a thread that begins them goes on along them. -/
theorem prog_runs (hp : p.Accepted) : ∃ T, Runs (treeImg p.code) T (Mid.first p.code) (.first p.code.slots) := by
  obtain ⟨ro, hro, h1⟩ := typed_low p.number p.main hp.lockless.main [] 0 (fun _ => .num) nofun ⟨rfl, nofun⟩
  have ht : By ro .no p.code := by
    rw [p.code_split hp.no_locks, p.lowBody_main hp.no_locks]
    exact Typed.app (t := .atom .stop .done) ⟨.no, ⟨rfl, rfl⟩, rfl⟩ h1
  have hf : Fine (Sound none p.decls.memory) (fun _ => True) Regs.zero p.code :=
    ⟨fun h => hp.spotSound h, fun _ => trivial⟩
  have hc : Closes p.code := by
    rw [p.code_split hp.no_locks]
    exact closes_app (.atom .stop .done) (Or.inl rfl) p.lowBody.1
  have hl : Slack p.code ro := fun r h => absurd h (hro.2 (fun _ => nofun) r)
  refine ⟨Rel (treePlan p.code ro hl) p.decls.memory, fun q hq => start_leads hp.small.2.1 ht hf hc hl hq,
    fun _ _ _ => goes_on rfl, fun _ _ _ h => h.over, rfl, fun b n => ?_⟩
  rw [Due.first]
  split <;> exact ⟨nofun, nofun⟩

/-- A thread that begins the lines. -/
theorem alive_start {I : Img} {T : Mid → Due → Pt → Prop} {o : Mid} {d₀ : Due} {img : S.SImage} {os : S.Os}
    {hw : S.SHw} (R : Runs I T o d₀) (H : Host I img os hw) :
    Alive I T o d₀ (S.Thread.start os.startRegs os.startFlags) (S.SState.start os) := by
  refine .first R H (r := os.startRegs) (f := os.startFlags) rfl (fun x => ?_) rfl rfl
  show (if os.persistent x = true then os.startDurable x % 256 else 0) = 0
  rw [H.persistent]
  rfl

/-- The start of the machine is the start of the lines. -/
theorem tells_start {I : Img} {T : Mid → Due → Pt → Prop} {o : Mid} {d₀ : Due} {img : S.SImage} {os : S.Os}
    {hw : S.SHw} (R : Runs I T o d₀) (H : Host I img os hw) : Tells I T o img [] (S.SState.start os) :=
  ⟨nofun, nofun, nofun, o, d₀, _, alive_start R H, o, Told.nil, behind_self fun b n => (R.plain b n).1⟩

theorem own_high : ownBase + (8 * 2 ^ 28 + 4095) ≤ 2 ^ 47 := by
  rw [ownBase]
  exact Nat.le_of_ble_eq_true rfl

theorem own_page : ownBase % 4096 = 0 := by
  rw [ownBase]
  exact Nat.eq_of_beq_eq_true rfl

theorem image_ann (R : S.Rules) (t : String) (d : S.SDecl) (c : S.OsContract) :
    (R.image t d c).ann = fun a => ((R.code t)[a]?).bind Prod.snd := rfl

theorem simage_ctx (M : CodeModel) (t : String) (a : Nat × Nat) :
    (M.simage t).decl.ctxOf a = M.srules.ctxOf t (familiesOfText t) a := rfl

theorem simage_outside (M : CodeModel) (t : String) (c : Nat) :
    (M.simage t).decl.outside c = ((Decl.ofText t).outside c && decide (c < 2 ^ 64)) := rfl

theorem simage_device (M : CodeModel) (t : String) (c : Nat) :
    (M.simage t).decl.device c = (devicesOfText t).any fun dv => dv.2.1 == c := rfl

theorem image_io (R : S.Rules) (t : String) (d : S.SDecl) (c : S.OsContract) : (R.image t d c).io = c.io := rfl

theorem contract_zeroes (M : CodeModel) (t : String) :
    (M.scontract t).zeroesMaps = (rowsOfText t).contains 31 := rfl

theorem in_range (r : Nat × Nat) (h1 : 2 ^ 32 ≤ r.1) (h2 : r.1 % 4096 = 0) (h3 : r.2 % 4096 = 0)
    (h4 : r.1 + r.2 ≤ 2 ^ 47) : ((some r).filter fun r => decide (2 ^ 32 ≤ r.1 ∧ r.1 % 4096 = 0 ∧ r.2 % 4096 = 0 ∧
      r.1 + r.2 ≤ 2 ^ 47)).toList = [r] := by
  rw [Option.filter_some, if_pos (decide_eq_true_iff.mpr ⟨h1, h2, h3, h4⟩)]
  rfl

variable (M : CodeModel) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory)

include ho in
/-- What the loader maps for a program. -/
theorem loaded_text (hp : p.Accepted) : M.loaded p.text =
    if p.code.slots = 0 then [] else [(ownBase, (8 * p.code.slots + 4095) / 4096 * 4096)] := by
  have h3 : (8 * p.code.slots + 4095) / 4096 * 4096 ≤ 8 * 2 ^ 28 + 4095 :=
    Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hp.small.2.1) _)
  rw [CodeModel.loaded_page, ho, ownMemory_text hp]
  split
  · rfl
  · exact in_range (ownBase, (8 * p.code.slots + 4095) / 4096 * 4096) (Nat.le_refl _) own_page (Nat.mul_mod_left _ _)
      (Nat.le_trans (Nat.add_le_add_left h3 _) own_high)

include ho in
/-- The private memory lies in what the loader maps. -/
theorem loaded_own (hp : p.Accepted) (h0 : p.code.slots ≠ 0) :
    ∃ n, 8 * p.code.slots ≤ n ∧ (8 * ownWord, n) ∈ M.loaded p.text := by
  refine ⟨_, round_up (8 * p.code.slots), ?_⟩
  rw [loaded_text M ho hp, if_neg h0]
  exact List.mem_singleton.mpr rfl

/-- The machine a text admits, as far as the image needs it. -/
theorem prog_hw (hp : p.Ok) {hw : S.SHw} (hh : M.hwOkS p.text hw) : (hw.freeTold = fun _ _ => false) ∧
    hw.faults = false ∧ hw.cpuFaults = false ∧ hw.stableHw = true ∧ hw.noPartialReset = true ∧ hw.imageIntact = true ∧
    hw.noUndeclaredAccess = true ∧ hw.residentPrivate = true ∧ hw.noPhysicalObservation = true ∧
    hw.noRestore = true ∧ ∀ c, 32 * c ∈ M.rowsOfS p.text → hw.confined c = true := by
  have row : ∀ {i}, i ∈ rowsNamed ∨ i = 29 ∨ i = 30 → i % 32 = i → ∃ j ∈ M.rowsOfS p.text, j % 32 = i :=
    fun {i} h h' => ⟨i, hp.rows h, h'⟩
  have named : ∀ {i}, i ∈ rowsNamed → i % 32 = i → ∃ j ∈ M.rowsOfS p.text, j % 32 = i := fun h => row (.inl h)
  obtain ⟨h, hrow, _, told, _, _, _, _, _, _, hfault, _, _, _, _, _, _, _, _, r7, r18, _, r29, r30, _, _, r24, r25, r26,
    r27, _, _, hconf, _⟩ := hh
  refine ⟨told, Bool.eq_false_iff.mpr fun hf => ?_, r7 (named (row_named ?_) rfl), r29 (row (.inr (.inl rfl)) rfl),
    r30 (row (.inr (.inr rfl)) rfl), r18 (named (row_named ?_) rfl), r24 (named (row_named ?_) rfl),
    r25 (named (row_named ?_) rfl), r26 (named (row_named ?_) rfl), r27 (named (row_named ?_) rfl), fun c hc =>
      (hconf c).mpr ⟨_, hc, Nat.mul_mod_right 32 c, Nat.mul_div_cancel_left c (Nat.succ_pos 31)⟩⟩
  · have h1 : h.faults = false := hrow 3 (hp.rows (.inl (row_named (.inl rfl))))
    rw [hfault hf] at h1
    cases h1
  all_goals simp only [true_or, or_true]

/-- The calls of the host contract of a program are those of the generic one. -/
theorem contract_calls (hp : p.Ok) : (M.scontract p.text).io = S.genericContract.io ∧
    (M.scontract p.text).spawnCall = 3 ∧ (M.scontract p.text).exitCall = 4 := by
  have hz : osOfText p.text = 0 := by
    have hd := hp.headed
    exact foldl_keep fun d h => by have := hd d h; cases d <;> first | exact this.elim | rfl
  exact ⟨by rw [CodeModel.scontract, contractOf, hz]; rfl, by rw [CodeModel.scontract, contractOf, hz]; rfl,
    by rw [CodeModel.scontract, contractOf, hz]; rfl⟩

/-- The host a text admits, whatever private memory its contexts have. -/
theorem prog_service (hp : p.Ok) {os : S.Os} (hos : S.OsOk (M.scontract p.text) os) :
    (M.scontract p.text).io = S.genericContract.io ∧ (M.scontract p.text).spawnCall = 3 ∧
      (M.scontract p.text).exitCall = 4 ∧ (∀ x, os.persistent x = false) ∧ os.zeroesMaps = true := by
  obtain ⟨h1, h2, h3⟩ := contract_calls M hp
  refine ⟨h1, h2, h3, fun x => ?_, hos.zeroesMaps ?_⟩
  · rw [hos.persists]
    simp only [CodeModel.scontract, hp.headed.durable]
  · rw [contract_zeroes]
    refine List.contains_iff_mem.mpr (hp.rows (.inl (row_named ?_)))
    simp only [or_true, true_or]

include ho in
theorem prog_os (hp : p.Accepted) {os : S.Os} (hos : S.OsOk (M.scontract p.text) os) :
    (M.scontract p.text).io = S.genericContract.io ∧ (M.scontract p.text).spawnCall = 3 ∧
      (M.scontract p.text).exitCall = 4 ∧ (∀ x, os.persistent x = false) ∧ os.zeroesMaps = true ∧
      (p.code.slots ≠ 0 → ∃ n, 8 * p.code.slots ≤ n ∧ (8 * ownWord, n) ∈ os.loaded) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := prog_service M hp hos
  refine ⟨h1, h2, h3, h4, h5, fun h0 => ?_⟩
  rw [hos.loads]
  exact loaded_own M ho hp h0

include hr ho in
theorem prog_host (hp : p.Accepted) {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M.scontract p.text) os)
    (hh : M.hwOkS p.text hw) : Host (treeImg p.code) (M.simage p.text) os hw := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := prog_hw M hp hh
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := prog_os M ho hp hos
  have hi : M.simage p.text = srules.image p.text (M.sdeclOf p.text) (M.scontract p.text) := by
    rw [CodeModel.simage, hr]
  have hio : (M.simage p.text).io = S.genericContract.io := by
    rw [hi, image_io, g1]
  have hf : p.code.slots ≤ 2 ^ 28 := hp.small.2.1
  refine ⟨⟨hio, ⟨M.scontract p.text, hos, g1, g2, g3⟩, g4, g5, h1⟩, fun l => ?_, fun l => ?_, fun l i h => ?_, ?_, hf,
      g6,
    fun c hc => ?_, h2, h3, h4, h5, h6, h7, h8, h9, h10, treeImg_alone _⟩
  · rw [hi, image_code, hp.code_text]
    rfl
  · rw [hi, image_ann, hp.code_text]
    rfl
  · rw [hi] at h
    exact (hp.image_closed (M.sdeclOf p.text) (M.scontract p.text) l i h).1
  · exact (simage_ctx M _ 0).trans (by rw [hr, hp.ctxOf]; exact if_pos rfl)
  · rcases hc with hc | hc
    · rw [simage_outside] at hc
      exact h11 c (hp.confinedRows (Bool.and_eq_true_iff.mp hc).1).2
    · rw [simage_device, hp.headed.devices] at hc
      cases hc

include hr ho in
/-- **The runs of the image of a program tell the story of its lines**: whatever the host answers, wherever it maps,
    however often the machine crashes, no step traps, no party reaches the memory, and the exchanges and marks of the
    trace, at its end and before every step, are those of the lines. -/
theorem prog_tells (hp : p.Accepted) : ∃ T, Runs (treeImg p.code) T (Mid.first p.code) (.first p.code.slots) ∧
    ∀ {os : S.Os} {hw : S.SHw} {tr : S.STrace} {s : S.SState}, S.OsOk (M.scontract p.text) os → M.hwOkS p.text hw →
      S.SRun (M.simage p.text) os hw (S.SState.start os) tr s →
      S.OutsideKeeps tr (M.simage p.text) hw hw.confined →
      Tells (treeImg p.code) T (Mid.first p.code) (M.simage p.text) tr s ∧
        ∀ a q b, tr = a ++ q :: b → Tells (treeImg p.code) T (Mid.first p.code) (M.simage p.text) a q.1 := by
  obtain ⟨T, R⟩ := prog_runs hp
  refine ⟨T, R, fun hos hh hrun hout => ?_⟩
  have H := prog_host M hr ho hp hos hh
  exact tells_run R H hrun (tells_start R H) hout

end Gabbro.Core.Lang.M0a.OnS
