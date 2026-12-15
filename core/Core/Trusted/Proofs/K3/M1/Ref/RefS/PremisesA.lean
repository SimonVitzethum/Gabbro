module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Premises

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  The joint templates of the first `NV:232` refuters under `refTemplate`.
-/

/-- The joint template of the refuter for `NV:232` index `0`. -/
theorem refTemplate_232_0 :
    refTemplate (rText (([] : List DeclLine) ++ [.switch 10000 10000])) =
      [(S.SInstr.load .rax ⟨.rbx, 0⟩, none)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_nil 10000), if_pos rfl]

/-- The joint template of the refuter for `NV:232` index `1`. -/
theorem refTemplate_232_1 :
    refTemplate (rText (([] : List DeclLine) ++ [.switch 10001 10001])) =
      [(S.SInstr.movRI .rax 0, some (.alloc .rbx .rcx 0 0 0))] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_nil 10001),
    if_neg (tagged_list_ne_of_tag_ne (show (10001 : Nat) ≠ 10000 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:232` index `2`. -/
theorem refTemplate_232_2 :
    refTemplate (rText ([.outside 1 0] ++ [.switch 10002 10002])) =
      [(S.SInstr.load .rax ⟨.rbx, 0⟩, none)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_outside 10002),
    if_neg (tagged_list_ne_of_tag_ne (show (10002 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10002 : Nat) ≠ 10001 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:232` index `3`. -/
theorem refTemplate_232_3 :
    refTemplate (rText (([] : List DeclLine) ++ [.switch 10003 10003])) =
      [(S.SInstr.movRI .rax 0, some (.acquire 0 1)),
        (S.SInstr.movRI .rax 0, some (.acquire 0 0))] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_nil 10003),
    if_neg (tagged_list_ne_of_tag_ne (show (10003 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10003 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10003 : Nat) ≠ 10002 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:232` index `4`. -/
theorem refTemplate_232_4 :
    refTemplate (rText (([] : List DeclLine) ++ [.switch 10004 10004])) =
      [(S.SInstr.movRI .rax 0, some (.acquire 0 0)),
        (S.SInstr.movRI .rax 0, some (.acquire 0 0))] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_nil 10004),
    if_neg (tagged_list_ne_of_tag_ne (show (10004 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10004 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10004 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10004 : Nat) ≠ 10003 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:232` index `5`. -/
theorem refTemplate_232_5 :
    refTemplate (rText ([.outside 1 0] ++ [.switch 10005 10005])) =
      [(S.SInstr.movRI .rax 0, some (.give 1 .rbx false false))] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_outside 10005),
    if_neg (tagged_list_ne_of_tag_ne (show (10005 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10005 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10005 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10005 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10005 : Nat) ≠ 10004 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:232` index `6`. -/
theorem refTemplate_232_6 :
    refTemplate (rText (([] : List DeclLine) ++ [.switch 10006 10006])) =
      [(S.SInstr.movRI .rax 0, some (.alloc .rbx .rcx 0 0 0)),
        (S.SInstr.movRI .rax 4, none), (S.SInstr.syscall, none)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_nil 10006),
    if_neg (tagged_list_ne_of_tag_ne (show (10006 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10006 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10006 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10006 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10006 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10006 : Nat) ≠ 10005 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:232` index `7`. -/
theorem refTemplate_232_7 :
    refTemplate (rText ([.faults 1 none] ++ [.switch 10007 10007])) =
      [(S.SInstr.load .rax ⟨.rbx, 0⟩, none),
        (S.SInstr.movRI .rbx 0, some (.switchDomain 1))] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_faults 10007),
    if_neg (tagged_list_ne_of_tag_ne (show (10007 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10007 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10007 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10007 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10007 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10007 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10007 : Nat) ≠ 10006 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:232` index `8`. -/
theorem refTemplate_232_8 :
    refTemplate (rText ([.memLimit 0 1] ++ [.switch 10008 10008])) =
      [(S.SInstr.movRI .rcx 16, none),
        (S.SInstr.movRI .rax 0, some (.alloc .rbx .rcx 0 0 0)),
        (S.SInstr.movRI .rax 0, none)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_memLimit 10008),
    if_neg (tagged_list_ne_of_tag_ne (show (10008 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10008 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10008 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10008 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10008 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10008 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10008 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10008 : Nat) ≠ 10007 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:232` index `9`. -/
theorem refTemplate_232_9 :
    refTemplate (rText ([.faults 1 none] ++ [.switch 10009 10009])) =
      [(S.SInstr.load .rax ⟨.rbx, 0⟩, none),
        (S.SInstr.movRR .rdx .rax, none), (S.SInstr.movRI .rdi 0, none),
        (S.SInstr.movRI .rsi 0, none), (S.SInstr.movRI .r8 0, none),
        (S.SInstr.movRI .rax 1, none), (S.SInstr.syscall, none)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_faults 10009),
    if_neg (tagged_list_ne_of_tag_ne (show (10009 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10009 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10009 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10009 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10009 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10009 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10009 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10009 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10009 : Nat) ≠ 10008 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:232` index `10`. -/
theorem refTemplate_232_10 :
    refTemplate (rText (([] : List DeclLine) ++ [.switch 10010 10010])) =
      [(S.SInstr.movRI .rax 0, some (.clause .rax))] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_nil 10010),
    if_neg (tagged_list_ne_of_tag_ne (show (10010 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10010 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10010 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10010 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10010 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10010 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10010 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10010 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10010 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10010 : Nat) ≠ 10009 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:232` index `11`. -/
theorem refTemplate_232_11 :
    refTemplate (rText (([] : List DeclLine) ++ [.switch 10011 10011])) =
      [(S.SInstr.movRI .rax 0, some (.require 7))] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_nil 10011),
    if_neg (tagged_list_ne_of_tag_ne (show (10011 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10011 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10011 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10011 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10011 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10011 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10011 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10011 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10011 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10011 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10011 : Nat) ≠ 10010 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:232` index `12`. -/
theorem refTemplate_232_12 :
    refTemplate (rText (([] : List DeclLine) ++ [.switch 10012 10012])) =
      [(S.SInstr.movRI .rax 0, some (.use 0 .rax))] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_nil 10012),
    if_neg (tagged_list_ne_of_tag_ne (show (10012 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10012 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10012 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10012 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10012 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10012 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10012 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10012 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10012 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10012 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10012 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10012 : Nat) ≠ 10011 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:232` index `13`. -/
theorem refTemplate_232_13 :
    refTemplate (rText (([] : List DeclLine) ++ [.switch 10013 10013])) =
      [(S.SInstr.movRI .rax 0, some (.use 0 .rax))] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_nil 10013),
    if_neg (tagged_list_ne_of_tag_ne (show (10013 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10013 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10013 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10013 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10013 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10013 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10013 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10013 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10013 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10013 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10013 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10013 : Nat) ≠ 10011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10013 : Nat) ≠ 10012 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:232` index `14`. -/
theorem refTemplate_232_14 :
    refTemplate (rText (([] : List DeclLine) ++ [.switch 10014 10014])) =
      [(S.SInstr.movRI .rax 0, some (.crypto .rax none 0))] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_nil 10014),
    if_neg (tagged_list_ne_of_tag_ne (show (10014 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10014 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10014 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10014 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10014 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10014 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10014 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10014 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10014 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10014 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10014 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10014 : Nat) ≠ 10011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10014 : Nat) ≠ 10012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10014 : Nat) ≠ 10013 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:232` index `15`. -/
theorem refTemplate_232_15 :
    refTemplate (rText ([.constTime 1] ++ [.switch 10015 10015])) =
      [(S.SInstr.movRI .rax 0, some .ctBegin),
        (S.SInstr.movRI .rax 0, some .ctEnd)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_constTime 10015),
    if_neg (tagged_list_ne_of_tag_ne (show (10015 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10015 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10015 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10015 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10015 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10015 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10015 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10015 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10015 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10015 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10015 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10015 : Nat) ≠ 10011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10015 : Nat) ≠ 10012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10015 : Nat) ≠ 10013 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10015 : Nat) ≠ 10014 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:232` index `16`. -/
theorem refTemplate_232_16 :
    refTemplate (rText ([.budget 0 1] ++ [.switch 10016 10016])) =
      [(S.SInstr.movRI .rax 0, none), (S.SInstr.movRI .rax 0, none)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_budget 10016),
    if_neg (tagged_list_ne_of_tag_ne (show (10016 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10016 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10016 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10016 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10016 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10016 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10016 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10016 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10016 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10016 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10016 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10016 : Nat) ≠ 10011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10016 : Nat) ≠ 10012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10016 : Nat) ≠ 10013 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10016 : Nat) ≠ 10014 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10016 : Nat) ≠ 10015 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:232` index `17`. -/
theorem refTemplate_232_17 :
    refTemplate (rText ([.holdLimit 0 1] ++ [.switch 10017 10017])) =
      [(S.SInstr.movRI .rax 0, some (.acquire 0 0)),
        (S.SInstr.movRI .rax 0, none), (S.SInstr.movRI .rax 0, none)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_holdLimit 10017),
    if_neg (tagged_list_ne_of_tag_ne (show (10017 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10017 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10017 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10017 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10017 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10017 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10017 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10017 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10017 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10017 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10017 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10017 : Nat) ≠ 10011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10017 : Nat) ≠ 10012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10017 : Nat) ≠ 10013 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10017 : Nat) ≠ 10014 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10017 : Nat) ≠ 10015 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10017 : Nat) ≠ 10016 by omega)), if_pos rfl]

end Gabbro.Core.Goal.M1.RefS
