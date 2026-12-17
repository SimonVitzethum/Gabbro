module

public import Core.Trusted.Proofs.K3.M1.PBig.BigS.Class3
public import Core.Trusted.Proofs.K3.M1.PBig.Big.Code

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Counterexample schemas for the S legs of `p_big` (assignment K3-W4), retained for the
  current text: the conditional `if` both stated schemas occur in a trace. On the current
  text neither instantiation is available: context `1` is a declared outside party with
  clearance `0` (header `.outside 1 0`), so the give of the `Grant` and `Share` segments to
  `1` is confined (lemma `big_outside_party` below), and the `Quarantine`, `Protect`,
  `Revoke`, `Grant` and `Share` segments carry no trailing free, so no end-then-finish pair
  arises from them. The `MemSafe` schema is kept as the precise shape a double end would
  have to take; the remaining legs of `SRealises` are the straight-line runs through the
  segment templates.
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
theorem memSafe_false_of_end_then_finish {tr : S.STrace} {img : S.SImage}
    {c i j b k s0 l0 : Nat}
    (halloc : S.Allocates tr img c b s0 l0) (hci : c < i)
    (huniq : ∀ c' s' l', S.Allocates tr img c' b s' l' → c' < j → c' = c)
    (hends : S.EndsRegion tr img i b)
    (hfinish : tr.op img j = some (S.SOpV.finishRegion b true))
    (hthread : tr.thread j = some k) (hij : i < j) :
    ¬ S.MemSafe tr img := by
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
    cases hop1
    rfl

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
    {i k dst base : Nat} {keep w : Bool}
    (hthread : tr.thread i = some k)
    (hop : tr.op img i = some (S.SOpV.give dst base keep w))
    (hout : img.decl.outside dst = false) (hdev : img.decl.device dst = false)
    (hno : ∀ (s : S.SState) (e : S.SEv) (j : Nat) (t : S.Thread),
      tr[i]? = some (s, e) → s.threads j = some t →
      img.decl.ctxOf t.entry ≠ some dst ∨ t.done = true) :
    ¬ S.Confined tr img hw := by
  intro hconf
  obtain ⟨s, e, j, t, hi, ht, hdone, hctx⟩ :=
    hconf.2.2.2.1 i k dst base keep w hthread hop hout hdev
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

/-- `p_big` declares no device. -/
theorem big_device_false {M : CodeModel} (c : Nat) :
    (M.sdeclOf p_big).device c = false := by
  have hdev : devicesOfText p_big = [] := by
    show devicesOfText (printTextOf pBigD pBigS) = []
    rw [devicesOfText_printTextOf pBig_declPrintable pBig_textOk pBig_ne]
    rfl
  simp only [CodeModel.sdeclOf, hdev, List.any_nil]

/-- Context `1` is a declared outside party of `p_big` on S (header `.outside 1 0`), so the
    give premise of `not_confined_of_give` fails for the `Grant` and `Share` segments. -/
theorem big_outside_party (M : CodeModel) : (M.sdeclOf p_big).outside 1 = true := by
  have h1 : (Decl.ofText p_big).outside 1 = true := pBig_declAt.1.1
  simp only [CodeModel.sdeclOf, h1]

end Gabbro.Core.Goal.M1
