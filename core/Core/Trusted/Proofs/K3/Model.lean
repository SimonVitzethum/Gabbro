module

public import Core.Trusted.Proofs.K3.TextCode
public import Core.Trusted.Proofs.K3.M1.TextOf
public import Core.Trusted.Goal.LegsS
public import Core.Trusted.Proofs.Platform.Hardware

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The concrete model `M0` and program `p0` of K3: `p0` is a sending loop of two lines,
  accepted alone, elaborated by the trusted elaborator, sited by `siteOfAddr`, and compiled
  to S by rules that make the whole text one form. This file proves the text, code, row and
  image facts of `p0` (assignment A1); the run legs over A, B and S are later assignments.
-/

/-- The checker of `M0`: it accepts `p0` and no other text. -/
def accepts0 : String → Bool := fun p => decide (p = p0)

/-- The rules of `M0`: the whole text is one form. The text `p0` compiles to a call of the
    generic contract (call `1`, the output call) with every argument register `0` (channel,
    question and payload `0`, and the read range `[rcx, rcx + r8)` empty), then back to its
    start. Every other text compiles to a length-two exit-shaped fragment whose only role is
    that the split into forms is total (`Splits`). -/
def srules0 : S.Rules where
  forms := fun p => [p]
  template := fun f => if f = p0 then
    [(S.SInstr.movRI .rdx 0, none), (S.SInstr.movRI .rdi 0, none),
     (S.SInstr.movRI .rsi 0, none), (S.SInstr.movRI .rcx 0, none),
     (S.SInstr.movRI .r8 0, none), (S.SInstr.movRI .rax 1, none),
     (S.SInstr.syscall, none), (S.SInstr.jmp 0, none)]
  else [(S.SInstr.movRI .rax 4, none), (S.SInstr.syscall, none)]

/-- The model `M0`: the trusted elaboration, the checker accepting `p0` alone, the trusted
    site map, and the rules above. -/
def M0 : CodeModel where
  elaborate := elaborateText
  accepts := accepts0
  siteOf := siteOfAddr
  srules := srules0

/-- `accepts0` accepts exactly `p0`. -/
theorem accepts0_eq_true_iff : ∀ p, accepts0 p = true ↔ p = p0 := by
  intro p
  simp only [accepts0, decide_eq_true_eq]

/-- `accepts0` accepts `p0`. -/
theorem accepts0_p0 : accepts0 p0 = true := (accepts0_eq_true_iff p0).mpr rfl

/-- `M0` accepts `p0`. -/
theorem m0_accepts_p0 : M0.accepts p0 = true := accepts0_p0

/-- `M0` accepts a text exactly when it is `p0`. -/
theorem m0_accepts_iff : ∀ p, M0.accepts p = true ↔ p = p0 :=
  accepts0_eq_true_iff

/-- The elaboration pinning of `M0`: definitional. -/
theorem m0_elaborate_pin : ∀ p, M0.elaborate p = elaborateText p := fun _ => rfl

/-- The site-map pinning of `M0`: definitional. -/
theorem m0_site_pin : ∀ p pc, M0.siteOf p pc = siteOfAddr p pc := fun _ _ => rfl

/-- The rules of `M0` split every text: the single form is the text itself. -/
theorem srules0_splits : ∀ p, srules0.Splits p := by
  intro p
  simp only [S.Rules.Splits, srules0]
  rw [String.join_cons, String.join_nil]
  apply String.toList_injective
  rw [String.toList_append]
  show p.toList ++ [] = p.toList
  exact List.append_nil _

/-- The `Splits` conjunct of `GabbroGoal` for `M0`. -/
theorem m0_splits : ∀ p, M0.srules.Splits p := srules0_splits

/-- The template list of `p0` under `srules0`: the generic output call with every
    argument register `0`, then back to the start. -/
def p0Template : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .rdx 0, none), (S.SInstr.movRI .rdi 0, none),
   (S.SInstr.movRI .rsi 0, none), (S.SInstr.movRI .rcx 0, none),
   (S.SInstr.movRI .r8 0, none), (S.SInstr.movRI .rax 1, none),
   (S.SInstr.syscall, none), (S.SInstr.jmp 0, none)]

/-- The template of `p0` under `srules0`. -/
theorem srules0_template_p0 : srules0.template p0 = p0Template := by
  simp only [srules0, p0Template, eq_self_iff_true, if_true]

/-- The template of any other text under `srules0`. -/
theorem srules0_template_ne {f : String} (hf : f ≠ p0) : srules0.template f =
    [(S.SInstr.movRI .rax 4, none), (S.SInstr.syscall, none)] := by
  simp only [srules0, hf, ↓reduceIte]

/-- The code `srules0` produces for `p0`: eight instructions at addresses `0` to `7`. -/
theorem srules0_code_p0 : srules0.code p0 = p0Template := by
  simp only [S.Rules.code, srules0, p0Template, S.layout, eq_self_iff_true, if_true,
    S.SInstr.reloc, Nat.add_zero, List.map_cons, List.map_nil, List.append_nil]

/-- The image code of `p0` under `srules0`: the eight template instructions read off at
    each address. -/
theorem srules0_image_code : ∀ a, (M0.simage p0).code a = (p0Template[a]?).map Prod.fst := by
  intro a
  show (((srules0.code p0)[a]?).map Prod.fst) = (p0Template[a]?).map Prod.fst
  rw [srules0_code_p0]

/-- The code `srules0` produces for any other text: two instructions. -/
theorem srules0_code_ne {p : String} (hp : p ≠ p0) : srules0.code p =
    [(S.SInstr.movRI .rax 4, none), (S.SInstr.syscall, none)] := by
  simp only [S.Rules.code, srules0, S.layout, hp, ↓reduceIte, S.SInstr.reloc,
    List.map_cons, List.map_nil, List.append_nil]

/-- The length of the code `srules0` produces for `p0` is eight, within the bound of the
    accepted-program bundle. -/
theorem srules0_code_p0_length : (srules0.code p0).length = 8 := by
  rw [srules0_code_p0]
  simp only [p0Template, List.length_cons, List.length_nil]

/-- The code bound of the accepted-program bundle for `M0`. -/
theorem m0_srules_length_le : (M0.srules.code p0).length ≤ 2 ^ 32 := by
  have hsr : M0.srules = srules0 := rfl
  rw [hsr, srules0_code_p0_length]
  omega

/-- The code of `M0` at `p0` is its elaboration (no devices are declared). -/
theorem m0_code_eq_elaborate : M0.code p0 = elaborateText p0 := by
  have hdev : devicesOfText p0 = [] := p0_selections.2.2.2.1
  simp only [CodeModel.code, m0_elaborate_pin, hdev, Gabbro.Core.LibAB.withDevices]

/-- The instruction of `M0.code p0` at each address: none at a header address, the send at
    `3`, the send at `4`, the jump at `5`. -/
theorem p0_code_instr : ∀ pc, (M0.code p0).instr pc =
    if pc = 3 then some (.const 0 0)
    else if pc = 4 then some (.send 0 0 0 0 false none)
    else if pc = 5 then some (.jump 3) else none := by
  intro pc
  rw [m0_code_eq_elaborate]
  by_cases h3 : pc = 3
  · subst h3
    simp only [elaborateText, p0_placed, ↓reduceIte, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.bind_some]
  · by_cases h4 : pc = 4
    · subst h4
      simp only [elaborateText, p0_placed, h3, ↓reduceIte, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.bind_some]
    · by_cases h5 : pc = 5
      · subst h5
        simp only [elaborateText, p0_placed, h3, h4, ↓reduceIte, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.bind_some]
      · have hnone : ([(none, none), (none, none), (none, none), (some (.const 0 0), some 3),
              (some (.send 0 0 0 0 false none), some 4),
              (some (.jump 3), some 5)] : List (Option Instr × Option Nat))[pc]? = none ∨
            ([(none, none), (none, none), (none, none), (some (.const 0 0), some 3),
              (some (.send 0 0 0 0 false none), some 4),
              (some (.jump 3), some 5)] : List (Option Instr × Option Nat))[pc]? =
              some (none, none) := by
          by_cases hlt : pc < 6
          · by_cases hlt3 : pc < 3
            · rcases (show pc = 0 ∨ pc = 1 ∨ pc = 2 by omega) with rfl | rfl | rfl <;>
                exact Or.inr rfl
            · rcases (show pc = 3 ∨ pc = 4 ∨ pc = 5 by omega) with rfl | rfl | rfl
              · exact absurd rfl h3
              · exact absurd rfl h4
              · exact absurd rfl h5
          · apply Or.inl
            apply List.getElem?_eq_none_iff.mpr
            simp only [List.length_cons, List.length_nil]
            omega
        rcases hnone with hnone | hnone <;>
          simp only [elaborateText, p0_placed, h3, h4, h5, ↓reduceIte, hnone, Option.bind_some,
            Option.bind_none]

/-- Every instruction of `M0.code p0` is the sending or the jump form. -/
theorem p0_code_instr_cases : ∀ pc i, (M0.code p0).instr pc = some i →
    (pc = 3 ∧ i = .const 0 0) ∨ (pc = 4 ∧ i = .send 0 0 0 0 false none) ∨
      (pc = 5 ∧ i = .jump 3) := by
  intro pc i hi
  rw [p0_code_instr] at hi
  by_cases h3 : pc = 3
  · subst h3
    simp only [↓reduceIte, Option.some.injEq] at hi
    exact Or.inl ⟨rfl, hi.symm⟩
  · by_cases h4 : pc = 4
    · subst h4
      simp only [h3, ↓reduceIte, Option.some.injEq] at hi
      exact Or.inr (Or.inl ⟨rfl, hi.symm⟩)
    · by_cases h5 : pc = 5
      · subst h5
        simp only [h3, h4, ↓reduceIte, Option.some.injEq] at hi
        exact Or.inr (Or.inr ⟨rfl, hi.symm⟩)
      · simp only [h3, h4, h5, ↓reduceIte] at hi
        cases hi

/-- The instruction of the elaboration of `p0` at each address (the same as the code, no
    devices being declared). -/
theorem p0_elaborate_instr : ∀ pc, (M0.elaborate p0).instr pc =
    if pc = 3 then some (.const 0 0)
    else if pc = 4 then some (.send 0 0 0 0 false none)
    else if pc = 5 then some (.jump 3) else none := by
  intro pc
  rw [m0_elaborate_pin, ← m0_code_eq_elaborate]
  exact p0_code_instr pc

/-- Every instruction of the elaboration of `p0` is the sending or the jump form. -/
theorem p0_elaborate_instr_cases : ∀ pc i, (M0.elaborate p0).instr pc = some i →
    (pc = 3 ∧ i = .const 0 0) ∨ (pc = 4 ∧ i = .send 0 0 0 0 false none) ∨
      (pc = 5 ∧ i = .jump 3) := by
  intro pc i hi
  rw [m0_elaborate_pin, ← m0_code_eq_elaborate] at hi
  exact p0_code_instr_cases pc i hi

/-- Every context starts `p0` at address `3`, its first body line. -/
theorem p0_code_entry : ∀ c, (M0.code p0).entry c = 3 := by
  intro c
  rw [m0_code_eq_elaborate]
  simp only [elaborateText, p0_entries, List.find?_nil, Option.map_none, Option.getD_none,
    p0_headerLen, p0_addrOfText]

/-- The code facts of `p0`. -/
theorem p0_code : (∀ pc, (M0.code p0).instr pc =
      if pc = 3 then some (.const 0 0)
      else if pc = 4 then some (.send 0 0 0 0 false none)
      else if pc = 5 then some (.jump 3) else none) ∧
    (∀ c, (M0.code p0).entry c = 3) ∧ M0.code p0 = elaborateText p0 :=
  ⟨p0_code_instr, p0_code_entry, m0_code_eq_elaborate⟩

/-- The host contract `p0` selects is the generic contract. -/
theorem p0_osCatalogue : S.osCatalogue (osOfText p0) = some S.genericContract := by
  have hos : osOfText p0 = 0 := p0_selections.2.1
  rw [hos]
  rfl

/-- The generic contract is not blind, so `p0` selects no blind row. -/
theorem p0_blind_false :
    ((S.osCatalogue (osOfText p0)).map fun c => c.io.blind).getD false = false := by
  rw [p0_osCatalogue]
  rfl

/-- The rows `M0` selects for `p0`: exactly the rows its text selects. -/
theorem p0_rowsOf : M0.rowsOf p0 = [7, 3, 18] := by
  simp only [CodeModel.rowsOf, p0_selections.1]

/-- The rows of `p0` on S: exactly its rows of A. -/
theorem p0_rowsOfS : M0.rowsOfS p0 = [7, 3, 18] := by
  simp only [CodeModel.rowsOfS, p0_rowsOf]

/-- The entry bound of `p0`: no declared entries, every context starts at `0`, below the
    device base and at an instruction. -/
theorem p0_entryBound : M0.EntryBound p0 := by
  have hbase : deviceBaseOfText p0 = 2 ^ 40 := p0_selections.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c l hl
    rw [p0_entries] at hl
    cases hl
  · intro c₁ l₁ c₂ l₂ hl1
    rw [p0_entries] at hl1
    cases hl1
  · intro c _
    rw [p0_code_entry c, hbase]
    omega
  · intro c _ _
    rw [p0_code_entry c, p0_headerLen, p0_addrOfText]
  · intro c _
    rw [p0_code_entry c, p0_code_instr]
    simp only [↓reduceIte]
    intro hcontra
    cases hcontra
  · intro c l hl
    rw [p0_entries] at hl
    cases hl
  · intro c₁ l₁ c₂ l₂ hl1
    rw [p0_entries] at hl1
    cases hl1

/-- `p0` elaborates to bounded instructions and is closed; its program ends below the
    device base, its jump stays below the base, it holds no branch, and no instruction
    stands at the last address below the base. -/
theorem p0_bounded_closed : Code.Bounded (M0.code p0) ∧ Code.Closed (M0.elaborate p0) ∧
    (∀ a, deviceBaseOfText p0 ≤ a → (M0.elaborate p0).instr a = none) ∧
    (∀ pc t, pc < deviceBaseOfText p0 → (M0.code p0).instr pc = some (.jump t) →
      t < deviceBaseOfText p0) ∧
    (∀ pc r t, pc < deviceBaseOfText p0 → (M0.code p0).instr pc = some (.branch r t) →
      t < deviceBaseOfText p0) ∧
    (∀ pc i, pc + 1 = deviceBaseOfText p0 → (M0.code p0).instr pc = some i →
      (∃ t, i = .jump t) ∨ i = .stop) := by
  have hbase : deviceBaseOfText p0 = 2 ^ 40 := p0_selections.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro pc i hi
    obtain (⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩) := p0_code_instr_cases pc i hi
    · simp only [Instr.Bounded]
      exact ⟨pow_pos (show (0 : Nat) < 2 by omega) 64,
        pow_pos (show (0 : Nat) < 2 by omega) 64⟩
    · simp only [Instr.Bounded]
      exact ⟨pow_pos (show (0 : Nat) < 2 by omega) 64,
        pow_pos (show (0 : Nat) < 2 by omega) 64,
        pow_pos (show (0 : Nat) < 2 by omega) 64,
        pow_pos (show (0 : Nat) < 2 by omega) 64, fun a ha => by cases ha⟩
    · exact True.intro
  · intro pc i hi t ht
    obtain (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) := p0_elaborate_instr_cases pc i hi
    · have ht4 : t = 4 := List.mem_singleton.mp ht
      subst ht4
      rw [p0_elaborate_instr]
      simp only [show ¬ ((4 : Nat) = 3) by omega, ↓reduceIte, ↓reduceIte]
      intro hcontra
      cases hcontra
    · have ht5 : t = 5 := List.mem_singleton.mp ht
      subst ht5
      rw [p0_elaborate_instr]
      simp only [show ¬ ((5 : Nat) = 3) by omega, show ¬ ((5 : Nat) = 4) by omega, ↓reduceIte,
        ↓reduceIte]
      intro hcontra
      cases hcontra
    · have ht3 : t = 3 := List.mem_singleton.mp ht
      subst ht3
      rw [p0_elaborate_instr]
      simp only [↓reduceIte]
      intro hcontra
      cases hcontra
  · intro a ha
    rw [hbase] at ha
    rw [p0_elaborate_instr]
    simp only [show a ≠ 3 by omega, show a ≠ 4 by omega, show a ≠ 5 by omega, ↓reduceIte,
      ite_false]
  · intro pc t _ hi
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hí⟩) := p0_code_instr_cases pc _ hi
    · cases hcontra
    · cases hcontra
    · have ht3 : t = 3 := by
        cases hí
        rfl
      rw [ht3, hbase]
      omega
  · intro pc r t _ hi
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩) :=
      p0_code_instr_cases pc _ hi <;> cases hcontra
  · intro pc i hpc hi
    have hpc3 : pc ≠ 3 := by omega
    have hpc4 : pc ≠ 4 := by omega
    have hpc5 : pc ≠ 5 := by omega
    rw [p0_code_instr] at hi
    simp only [hpc3, hpc4, hpc5, ↓reduceIte] at hi
    cases hi

/-- The durable region of `p0` (none) is mappable on S, vacuously. -/
theorem p0_durableMappable : durableMappableS p0 := by
  intro b n hb
  rw [p0_declsOf] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq, reduceCtorEq] at hb

/-- The accepted-program bundle of `GabbroGoal` for `p0`, excepting `SRealises` (assignment
    A9): the host contract is in the catalogue, the durable region is mappable, the image
    length is bounded, the entry bound, boundedness, closedness, device tail and jump,
    branch and last-address clauses hold. -/
theorem p0_accepted_bundle : (S.osCatalogue (osOfText p0)).isSome ∧ durableMappableS p0 ∧
    (M0.srules.code p0).length ≤ 2 ^ 32 ∧ M0.EntryBound p0 ∧
    Code.Bounded (M0.code p0) ∧ Code.Closed (M0.elaborate p0) ∧
    (∀ a, deviceBaseOfText p0 ≤ a → (M0.elaborate p0).instr a = none) ∧
    (∀ pc t, pc < deviceBaseOfText p0 → (M0.code p0).instr pc = some (.jump t) →
      t < deviceBaseOfText p0) ∧
    (∀ pc r t, pc < deviceBaseOfText p0 → (M0.code p0).instr pc = some (.branch r t) →
      t < deviceBaseOfText p0) ∧
    (∀ pc i, pc + 1 = deviceBaseOfText p0 → (M0.code p0).instr pc = some i →
      (∃ t, i = .jump t) ∨ i = .stop) := by
  obtain ⟨hb, hcl, htail, hjump, hbranch, hlast⟩ := p0_bounded_closed
  refine ⟨?_, p0_durableMappable, m0_srules_length_le, p0_entryBound, hb, hcl, htail, hjump,
    hbranch, hlast⟩
  rw [p0_osCatalogue]
  rfl

/-- The context map of `p0` on S: address `0` alone belongs to context `0` (no entries are
    declared). -/
theorem p0_sdeclOf_ctxOf : ∀ a, (M0.sdeclOf p0).ctxOf a =
    if a = 0 then some 0 else none := by
  intro a
  simp only [CodeModel.sdeclOf, p0_entries, S.Rules.ctxOf, List.find?_nil, Option.map_none]

/-- The declarations of `p0` on S: every field stands at the empty default of the text
    declarations. -/
theorem p0_sdeclOf : (∀ a, (M0.sdeclOf p0).ctxOf a = if a = 0 then some 0 else none) ∧
    (∀ c, (M0.sdeclOf p0).outside c = false) ∧
    (∀ c, (M0.sdeclOf p0).domain0 c = 0) ∧ (∀ d, (M0.sdeclOf p0).level d = 0) ∧
    (∀ c, (M0.sdeclOf p0).clearance c = 0) ∧
    (∀ d, (M0.sdeclOf p0).memLimit d = none) ∧ (∀ d, (M0.sdeclOf p0).budget d = none) ∧
    (∀ d, (M0.sdeclOf p0).share d = none) ∧ (∀ l, (M0.sdeclOf p0).holdLimit l = none) ∧
    (∀ c, (M0.sdeclOf p0).reach c = none) ∧
    (∀ c ch, (M0.sdeclOf p0).release c ch = false) ∧
    (∀ ch, (M0.sdeclOf p0).protocol ch = none) ∧
    (∀ ch, (M0.sdeclOf p0).session ch = none) ∧ (M0.sdeclOf p0).ctDuration = none ∧
    (∀ b, (M0.sdeclOf p0).recover b = true) ∧ (M0.sdeclOf p0).deterministic = false ∧
    (M0.sdeclOf p0).faults = none ∧ (∀ q, (M0.sdeclOf p0).random q = []) ∧
    (M0.sdeclOf p0).ends = [] ∧ (∀ c, (M0.sdeclOf p0).terminates c = false) ∧
    (∀ c, (M0.sdeclOf p0).expected c = none) ∧
    (∀ q, (M0.sdeclOf p0).privacy q = none) ∧ (∀ q, (M0.sdeclOf p0).guess q = none) ∧
    (∀ q, (M0.sdeclOf p0).qlabel q = 0) ∧ (M0.sdeclOf p0).durable = none ∧
    (∀ d e, (M0.sdeclOf p0).switches d e = decide (d = e)) ∧
    (∀ c, (M0.sdeclOf p0).device c = false) := by
  obtain ⟨ho, hc, hl, hq, hdet, hf, hr, he, ht, hexp, hpriv, hguess, hproto, hsess, hreach,
    hshare, hbudget, hmem, hhold, hconst, hrecover, hrelease, hswitches, hdevice, hdurable,
    hdomains, hlabel⟩ := p0_decl
  have hdev : devicesOfText p0 = [] := p0_selections.2.2.2.1
  refine ⟨p0_sdeclOf_ctxOf, ho, hdomains, hl, hc, hmem, hbudget, hshare, hhold, hreach,
    hrelease, hproto, hsess, hconst, fun b => hrecover _, hdet, hf, hr, he, ht, hexp, hpriv,
    hguess, hlabel, hdurable, hswitches, fun c => ?_⟩
  simp only [CodeModel.sdeclOf, hdev, List.any_nil]

/-- The declaration of the image of `p0` on S is its `sdeclOf`. -/
theorem p0_simage_decl : (M0.simage p0).decl = M0.sdeclOf p0 := rfl

/-- The context map of the image of `p0` on S. -/
theorem p0_simage_ctxOf : ∀ a, (M0.simage p0).decl.ctxOf a =
    if a = 0 then some 0 else none := by
  intro a
  rw [p0_simage_decl]
  exact p0_sdeclOf_ctxOf a

/-- The host contract of `p0` on S: the generic contract, with no persistent byte (it
    declares no durable region). -/
theorem p0_scontract : (M0.scontract p0).io = S.genericContract.io ∧
    (M0.scontract p0).spawnCall = 3 ∧ (M0.scontract p0).exitCall = 4 ∧
    (∀ x, (M0.scontract p0).persistent x = false) := by
  have hos : osOfText p0 = 0 := p0_selections.2.1
  have hdur : durableOfText p0 = none := p0_selections.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [CodeModel.scontract, hos, hdur, S.osCatalogue, S.genericContract,
      Option.getD_some] <;>
    first
      | rfl
      | (intro _; exact True.intro)

/-- The image facts of `p0` on S. -/
theorem p0_simage : (M0.simage p0).decl = M0.sdeclOf p0 ∧
    (∀ a, (M0.simage p0).decl.ctxOf a = if a = 0 then some 0 else none) ∧
    (M0.simage p0).io = S.genericContract.io ∧
    (∀ a, 8 ≤ a → (M0.simage p0).code a = none) ∧
    (M0.srules.code p0).length = 8 := by
  refine ⟨p0_simage_decl, p0_simage_ctxOf, ?_, ?_, srules0_code_p0_length⟩
  · simp only [CodeModel.simage, p0_scontract.1]
    rfl
  · intro a ha
    have hnone : (srules0.code p0)[a]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [srules0_code_p0_length]; omega)
    show (((srules0.code p0)[a]?).map Prod.fst) = none
    rw [hnone]
    rfl

/-- The definitional conjuncts of `GabbroGoal` for `M0`: the elaboration pinning, the
    unconditional `Splits`, and the site-map pinning. -/
theorem m0_pins : (∀ p, M0.elaborate p = elaborateText p) ∧
    (∀ p, M0.srules.Splits p) ∧ (∀ p pc, M0.siteOf p pc = siteOfAddr p pc) :=
  ⟨m0_elaborate_pin, m0_splits, m0_site_pin⟩

end Gabbro.Core.Goal
