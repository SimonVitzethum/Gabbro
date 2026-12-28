module

public import Core.Lang.M0a.Proofs.NonVacuous.Single.Twin.Base
import all Core.Lang.M0a.Code
import all Core.Lang.M0a.Header
import all Core.Lang.M0a.Instr
import all Core.Lang.M0a.Lower

/-!
  The two texts of `Twin.Base` declare the same, and from the start of the program both do the same (`Idles`), so what
  holds of the runs of the first holds of those of the second.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

/-- An instruction that reads and writes registers at most, and never the divider. -/
def plainLine : Instr → Bool
  | .const .. | .arith .lor .. | .arith .eq .. | .assert _ => true
  | _ => false

/-- The code compares a register with one, and ends where it does not hold one. -/
structure Idles (code : Code) (n : Nat) : Prop where
  entry : ∀ c, code.entry c = n
  lines : ∃ z y x k s : Reg, x ≠ k ∧ code.instr n = some (.const z 0) ∧
    code.instr (n + 1) = some (.arith .lor x y y) ∧ code.instr (n + 2) = some (.const k 1) ∧
    code.instr (n + 3) = some (.arith .eq s x k) ∧ code.instr (n + 4) = some (.branch s (n + 6)) ∧
    code.instr (n + 5) = some (.jump (n + 10)) ∧ code.instr (n + 10) = some .stop ∧
    code.instr (n + 11) = none ∧ ∃ i, code.instr (n + 6) = some i ∧ plainLine i = true

/-- What a text declares depends on the lines of its header alone. -/
theorem decl_eq {p q : String} (h : declLines p = declLines q) : Decl.ofText p = Decl.ofText q := by
  unfold Decl.ofText labelOfText channelOfText levelOfText domainsOfText headOfText familiesOfText durableOfText
  rw [h]

/-- The text the runs of the refused one are compared with. -/
abbrev twinP : String := refText unsetHead unsetText

theorem twin_same : declLines twinP = declLines Prog.twin.text := twin_lines.declLines.trans twin_declared.symm

theorem twin_decl : stage.decl twinP = stage.decl Prog.twin.text := decl_eq twin_same

theorem twin_start : stage.start twinP = stage.start Prog.twin.text ∧
    stage.initDom twinP = stage.initDom Prog.twin.text ∧
    durableOfText twinP = durableOfText Prog.twin.text ∧ rowsOfText twinP = rowsOfText Prog.twin.text ∧
    osOfText twinP = osOfText Prog.twin.text ∧ (∀ q, labelOfText twinP q = labelOfText Prog.twin.text q) := by
  unfold CodeModel.start CodeModel.initDom labelOfText channelOfText domainsOfText headOfText familiesOfText
      durableOfText
    rowsOfText osOfText
  rw [twin_same]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem twin_undeviced : devicesOfText twinP = [] ∧ durableOfText twinP = none ∧ entriesOfText twinP = [] := by
  unfold devicesOfText durableOfText entriesOfText familiesOfText
  rw [twin_lines.declLines]
  exact ⟨rfl, rfl, rfl⟩

theorem twin_length : unsetHead.length = 23 := rfl

theorem twin_exact (pc : Nat) : (stage.code twinP).instr pc = refInstr 23 unsetText pc := by
  rw [code_undeviced twin_undeviced.1, ← twin_length]
  exact twin_lines.instr pc

theorem twin_line {pc : Nat} {i : Instr} (h : refInstr 23 unsetText pc = some i) :
    (stage.code twinP).instr pc = some i := by
  rw [← h, twin_exact]

theorem twin_reads :
    refInstr 23 unsetText 23 = some (.const 5 0) ∧ refInstr 23 unsetText 24 = some (.arith .lor 6 0 0) ∧
    refInstr 23 unsetText 25 = some (.const 7 1) ∧ refInstr 23 unsetText 26 = some (.arith .eq 1 6 7) ∧
    refInstr 23 unsetText 27 = some (.branch 1 29) ∧ refInstr 23 unsetText 28 = some (.jump 33) ∧
    refInstr 23 unsetText 33 = some .stop ∧ refInstr 23 unsetText 29 = some (.assert 3) ∧
    refInstr 23 unsetText 34 = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem idles_reads {code : Code} (he : ∀ c, code.entry c = 23)
    (h : ∀ pc, code.instr pc = refInstr 23 unsetText pc) : Idles code 23 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := twin_reads
  exact ⟨he, 5, 0, 6, 7, 1, nofun, (h _).trans h0, (h _).trans h1, (h _).trans h2, (h _).trans h3, (h _).trans h4,
    (h _).trans h5, (h _).trans h6, (h _).trans h8, _, (h _).trans h7, rfl⟩

/-- The lines of `Idles`, as the translation makes them. -/
theorem idles_holds {code : Code} {n : Nat} {r s t : Reg} {i j k m : Instr × Option Nat}
    {a₁ a₂ a₃ a₄ a₅ a₆ a₇ : Option Nat} (he : ∀ c, code.entry c = n)
    (h : ∀ pc, code.instr pc = if pc < n then none else
        (([(.const r 0, a₁), (.arith .lor t r r, a₂), (.const (t + 1) 1, a₃),
      (.arith .eq s t (t + 1), a₄), (.branch s (n + 6), a₅), (.jump (n + 10), a₆), i, j, k, m, (.stop, a₇)] :
        List (Instr × Option Nat))[pc - n]?).map Prod.fst) (hi : plainLine i.1 = true) : Idles code n := by
  have h' : ∀ q, code.instr (n + q) = (([(.const r 0, a₁), (.arith .lor t r r, a₂), (.const (t + 1) 1, a₃),
      (.arith .eq s t (t + 1), a₄), (.branch s (n + 6), a₅), (.jump (n + 10), a₆), i, j, k, m, (.stop, a₇)] :
        List (Instr × Option Nat))[q]?).map Prod.fst := fun q => by
    rw [h, if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]
  exact ⟨he, r, r, t, t + 1, s, (Nat.succ_ne_self _).symm, h' 0, h' 1, h' 2, h' 3, h' 4, h' 5,
      h' 10, h' 11, _, h' 6, hi⟩

theorem entry_start {t : String} (h : entriesOfText t = []) (c : Ctx) :
    (elaborateText t).entry c = addrOfText t (headerLen t) := by
  show addrOfText _ _ = _
  rw [h, List.find?_nil]
  rfl

theorem twin_idlesP : Idles (stage.code twinP) 23 := by
  refine idles_reads (fun c => ?_) twin_exact
  rw [code_undeviced twin_undeviced.1, entry_start twin_undeviced.2.2, twin_lines.addr, twin_lines.headerLen,
    twin_length]

theorem twin_clause : (stage.code twinP).instr 29 = some (.assert 3) :=
  twin_line twin_reads.2.2.2.2.2.2.2.1

theorem twin_count : Prog.twin.headLines.length = 23 := rfl

theorem twin_idlesQ : Idles (stage.code Prog.twin.text) 23 := by
  have hc : stage.code Prog.twin.text = elaborateText Prog.twin.text :=
    Prog.Ok.model_code stage (fun _ => ⟨rfl, rfl⟩) Prog.twin_ok.toOk
  rw [hc]
  have h : ∀ pc, (elaborateText Prog.twin.text).instr pc = _ := fun pc => by
    rw [Prog.text, instr_core headLines_ne, Prog.twin_ok.whole_one, twin_count]
  have he := Prog.twin_ok.entry
  rw [twin_count] at he
  generalize elaborateText Prog.twin.text = code at h he ⊢
  exact idles_holds he h rfl

end Gabbro.Core.Lang.M0a
