module

public import Core.Trusted.Proofs.K3.M1.BigS.Class3

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Counterexample schemas for the S legs of `p_big` (assignment K3-W4): the `Confined` leg
  against a give to context `1` (the `Grant` and `Share` segments give to `1`, which no thread
  of the image ever runs and which is neither outside nor a device), and the `MemSafe` leg
  against an end of a region followed by its free (the `Quarantine` and `Revoke` segments, and
  likewise `Protect`/`Grant` against the write right at the free). Both are stated
  conditionally on the operations occurring in a trace: exhibiting the reaching traces (the
  straight-line runs through the segment templates) is the remaining instantiation work.
-/

/-- Happens-before on S only goes forward in the trace. -/
theorem shb_lt {tr : S.STrace} {img : S.SImage} {a b : Nat} (h : S.SHb tr img a b) : a < b := by
  induction h with
  | po hlt _ _ _ => exact hlt
  | sync hsync => exact hsync.1
  | trans _ _ ih1 ih2 => exact lt_trans ih1 ih2

/-- MemSafe against end-then-free: if the unique allocation at base `b` before step `j` (at
    `c`) is ended at `i < j` and finished (reusable) at `j`, the region is not live at `j`,
    against the end conjunct of `MemSafe`. -/
theorem memSafe_false_of_end_then_finish {tr : S.STrace} {img : S.SImage} {hw : S.SHw}
    {c i j b k s0 l0 : Nat}
    (halloc : S.Allocates tr img c b s0 l0) (hci : c < i)
    (huniq : ∀ c' s' l', S.Allocates tr img c' b s' l' → c' < j → c' = c)
    (hends : S.EndsRegion tr img i b)
    (hfinish : tr.op img j = some (S.SOpV.finishRegion b true))
    (hthread : tr.thread j = some k) (hij : i < j) :
    ¬ S.MemSafe tr img hw := by
  intro hmem
  obtain ⟨-, -, c', s', l', halloc', hlive⟩ :=
    hmem.2.2.2.2.2.2.2.2.1 j k b hthread (Or.inl ⟨true, hfinish⟩)
  obtain ⟨b', s'', l'', halloc'', hshb, -, hinner⟩ := hlive
  have hc'j : c' < j := shb_lt hshb
  have hcc : c' = c := huniq c' s' l' halloc' hc'j
  subst hcc
  obtain ⟨k1, p1, ly1, hop1⟩ := halloc'
  obtain ⟨k2, p2, ly2, hop2⟩ := halloc''
  have hbb : b' = b := by
    rw [hop2] at hop1
    injection hop1 with h4 _ _ _ _ _
    exact h4
  subst hbb
  have h := hinner i hci hends (fun m s l hcm hmi hallocm => by
    have hmc := huniq m s l hallocm (by omega)
    omega)
  rcases h with h | h
  · omega
  · have hlt := shb_lt h
    omega

/-- Confined against a give to a context no thread of the trace runs (and which is neither
    outside nor a device). -/
theorem not_confined_of_give {tr : S.STrace} {img : S.SImage} {hw : S.SHw}
    {i k to base : Nat} {keep w : Bool}
    (hthread : tr.thread i = some k)
    (hop : tr.op img i = some (S.SOpV.give to base keep w))
    (hout : img.decl.outside to = false) (hdev : img.decl.device to = false)
    (hno : ∀ (s : S.SState) (e : S.SEv) (j : Nat) (t : S.Thread),
      tr[i]? = some (s, e) → s.threads j = some t →
      img.decl.ctxOf t.entry ≠ some to ∨ t.done = true) :
    ¬ S.Confined tr img hw := by
  intro hconf
  obtain ⟨s, e, j, t, hi, ht, hdone, hctx⟩ :=
    hconf.2.2.2.1 i k to base keep w hthread hop hout hdev
  rcases hno s e j t hi ht with h | h
  · exact h hctx
  · rw [h] at hdone
    cases hdone

/-- The context map of the image of `p_big`: context `0` at address `0`, none elsewhere (the
    text declares no entry). -/
theorem big_ctxOf {M : CodeModel} (a : Nat) :
    (M.simage p_big).decl.ctxOf a = if a = 0 then some 0 else none := by
  have hent : entriesOfText p_big = [] := pBig_text.2.2.2.1
  simp only [CodeModel.simage, CodeModel.sdeclOf, S.Rules.image, hent, S.Rules.ctxOf,
    List.find?_nil, Option.map_none]

/-- `p_big` declares no outside party. -/
theorem big_outside_false {M : CodeModel} (c : Nat) :
    (M.sdeclOf p_big).outside c = false := by
  simp only [CodeModel.sdeclOf]
  show (Decl.ofText (printTextOf pBigD pBigS)).outside c = false
  rw [decl_outside_printTextOf pBig_declPrintable pBig_textOk pBig_ne]
  simp only [pBigD, List.any_cons, List.any_nil, Bool.false_or]

/-- `p_big` declares no device. -/
theorem big_device_false {M : CodeModel} (c : Nat) :
    (M.sdeclOf p_big).device c = false := by
  have hdev : devicesOfText p_big = [] := by
    show devicesOfText (printTextOf pBigD pBigS) = []
    rw [devicesOfText_printTextOf pBig_declPrintable pBig_textOk pBig_ne]
    rfl
  simp only [CodeModel.sdeclOf, hdev, List.any_nil]

/-- The `Confined` leg of the image of `p_big` fails at every give to context `1` in a run:
    the only thread is thread `0` at entry `0`, whose context is `0`, and context `1` is
    neither outside nor a device. (The `Grant` and `Share` segments emit such a give; reaching
    one is the straight-line run through the template, not exhibited here.) -/
theorem k3m1_big_not_confined_of_give {M : CodeModel}
    (hS : M.srules.forms p_big = [p_big])
    (hT : M.srules.template p_big = bigTemplate)
    {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M.scontract p_big) os)
    (hhw : M.hwOkS p_big hw)
    {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M.simage p_big) os hw (S.SState.start os) tr s)
    {i k base : Nat} {keep w : Bool}
    (hthread : tr.thread i = some k)
    (hop : tr.op (M.simage p_big) i = some (S.SOpV.give 1 base keep w)) :
    ¬ S.Confined tr (M.simage p_big) hw := by
  apply not_confined_of_give hthread hop (big_outside_false 1) (big_device_false 1)
  intro s0 e j t hi ht
  obtain ⟨-, hentries⟩ := big_run_class hS hT hos hhw tr s hrun
  obtain ⟨hinv, -⟩ := hentries i s0 e hi
  by_cases hj : j = 0
  · subst hj
    obtain ⟨hentry, -⟩ := hinv.2 t ht
    refine Or.inl ?_
    rw [hentry, big_ctxOf]
    simp only [↓reduceIte]
    intro hcon
    injection hcon with hcon'; cases hcon'
  · rw [hinv.1 j hj] at ht
    cases ht

end Gabbro.Core.Goal.M1
