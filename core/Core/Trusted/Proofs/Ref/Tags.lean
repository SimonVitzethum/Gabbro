module

public import Core.Trusted.Code
public import Core.Trusted.Axiomatic.Thread.Ctrl
public import Core.Trusted.Proofs.Ref.NonEmpty

/-
  A key of a tag purpose computes any number of tags. No use of the key, however often it was used before, makes a
  further tag unhygienic; a nonce operation never takes such a key; and a tag is no release's result, so what a
  program shows of it is judged by the label of the data it covers. A key of any other purpose still serves once
  without a nonce.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Every further tag under a tag key is hygienic, whatever the key computed before. -/
theorem tag_hygienic {s : State} {key : Cap} {cell : Cell} (hc : s.cells key.loc = some cell) (hk : cell.kind = .key)
    (hsize : 0 < cell.size) (ht : TagPurpose cell.purpose) (c : Ctx) (d : Nat) :
    cryptoHygienicAt s (.crypto c key none cell.purpose none d) :=
  ⟨⟨cell, hc, hk, rfl, hsize⟩, rfl, fun _ h => (nomatch h), fun _ => rfl, Or.inl ht⟩

/-- After a tag the next one under the same key is hygienic again. -/
theorem tag_again {s : State} {c d : Ctx} {key : Cap} {purpose n n' : Nat} (ht : TagPurpose purpose)
    (h : cryptoHygienicAt s (.crypto c key none purpose none n)) :
    cryptoHygienicAt (Step.apply s (.crypto c key none purpose none n)) (.crypto d key none purpose none n') := by
  obtain ⟨⟨cell, hc, hk, hp, hsize⟩, _⟩ := h
  exact ⟨⟨cell, hc, hk, hp, hsize⟩, rfl, fun _ h => (nomatch h), fun _ => rfl, Or.inl ht⟩

/-- No operation with a nonce takes a tag key. -/
theorem tag_no_nonce {s : State} {c : Ctx} {key : Cap} {nonce : Loc} {purpose d : Nat} {algo : Option Msg}
    (ht : TagPurpose purpose) : ¬ cryptoHygienicAt s (.crypto c key (some nonce) purpose algo d) := fun h =>
  nomatch h.2.2.2.1 ht

/-- A key of another purpose serves once without a nonce: the second operation is refused. -/
theorem once_only {s : State} {c d : Ctx} {key : Cap} {purpose n n' : Nat} {algo : Option Msg}
    (ht : ¬ TagPurpose purpose) (nonce : Option Loc) :
    ¬ cryptoHygienicAt (Step.apply s (.crypto c key none purpose none n)) (.crypto d key nonce purpose algo n') :=
  fun h => (h.2.2.2.2.resolve_left ht).1 List.mem_cons_self

/-- In A a tag of a tag key is no release's result: it keeps the label of its data, its handle's choice and the
    control, and the release of secret data by it is refused as of the data itself. -/
theorem tag_keeps_label {hw : Hw} {s : State} {c : Ctx} {l l' : Ctl} {d : Nat} {tl : List (Nat × Nat)} {r key data : Reg}
    {purpose : Nat} {st : Option Step} (ht : TagPurpose purpose)
    (h : Exec hw s c l d tl (.mac r key data purpose) st l') :
    l'.rel r = false ∧ l'.lab r = joinLabel (joinLabel (l.lab data) (l.capLab key)) l.ctlLab := by
  cases h
  refine ⟨?_, if_pos rfl⟩
  exact (if_pos rfl).trans (decide_eq_false fun h => h ht)

/-- In B a tag of a tag key is no release's result and keeps the label of its data. -/
theorem tag_keeps_labelB {x : Axiomatic.Execution} {hw : Hw} {dur : Instr → Nat} {c i : Nat} {t t' : Axiomatic.TCtl}
    {r key data : Reg} {purpose : Nat} {e : Axiomatic.Ev} (ht : TagPurpose purpose)
    (h : Axiomatic.Emits x hw dur c i t (.mac r key data purpose) e t') :
    t'.rel r = false ∧ t'.lab r = joinLabel (joinLabel (t.lab data) (t.capLab key)) t.ctlLab := by
  cases h
  refine ⟨?_, if_pos rfl⟩
  exact (if_pos rfl).trans (decide_eq_false fun h => h ht)

end Gabbro.Core.Ref
