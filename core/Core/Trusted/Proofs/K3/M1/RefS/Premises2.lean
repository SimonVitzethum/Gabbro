module

public import Core.Trusted.Proofs.K3.M1.RefS.PremisesB
public import Core.Trusted.Proofs.K3.M1.Programs
public import Core.Trusted.Proofs.K3.M1.Programs2
public import Core.Trusted.Proofs.K3.M1.ProgramsB
public import Core.Trusted.Proofs.K3.M1.Big
public import Core.Trusted.Proofs.K3.Text

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  The joint templates of the `NV:235` refuters under `refTemplate`, the joint
  satisfiability of all refuter premises over `refSModel`, and the distinctness of
  the refuter texts from the eighteen program texts of `M1`.
-/

/-- The joint template of the refuter for `NV:235` index `3`. -/
theorem refTemplate_235_3 :
    refTemplate (rText ([.expected 0 0] ++ [.switch 20003 20003])) =
      [(S.SInstr.jmp 0, none)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_expected 20003),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10013 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10014 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10015 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10016 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10017 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10018 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10019 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10020 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10021 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10022 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10023 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10024 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10025 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10026 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10027 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20003 : Nat) ≠ 10028 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:235` index `4`. -/
theorem refTemplate_235_4 :
    refTemplate (rText ([.outside 1 0, .deterministic] ++ [.switch 20004 20004])) =
      [(S.SInstr.load .rax ⟨.rbx, 0⟩, none)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_outsideDet 20004),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10013 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10014 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10015 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10016 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10017 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10018 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10019 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10020 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10021 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10022 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10023 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10024 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10025 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10026 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10027 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 10028 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20004 : Nat) ≠ 20003 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:235` index `7`. -/
theorem refTemplate_235_7 :
    refTemplate (rText (([] : List DeclLine) ++ [.switch 20007 20007])) =
      [(S.SInstr.jmp 0, none)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_nil 20007),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10013 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10014 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10015 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10016 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10017 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10018 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10019 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10020 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10021 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10022 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10023 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10024 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10025 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10026 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10027 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 10028 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 20003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20007 : Nat) ≠ 20004 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:235` index `8`. -/
theorem refTemplate_235_8 :
    refTemplate (rText ([.share 0 1] ++ [.switch 20008 20008])) =
      [(S.SInstr.jmp 0, none)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_share 20008),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10013 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10014 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10015 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10016 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10017 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10018 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10019 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10020 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10021 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10022 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10023 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10024 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10025 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10026 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10027 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 10028 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 20003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 20004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20008 : Nat) ≠ 20007 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:235` index `9`. -/
theorem refTemplate_235_9 :
    refTemplate (rText (([] : List DeclLine) ++ [.switch 20009 20009])) =
      [(S.SInstr.jmp 0, none)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_nil 20009),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10013 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10014 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10015 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10016 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10017 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10018 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10019 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10020 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10021 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10022 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10023 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10024 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10025 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10026 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10027 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 10028 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 20003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 20004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 20007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20009 : Nat) ≠ 20008 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:235` index `11`. -/
theorem refTemplate_235_11 :
    refTemplate (rText (([] : List DeclLine) ++ [.switch 20011 20011])) =
      [(S.SInstr.movRI .rax 9, none), (S.SInstr.syscall, none)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_nil 20011),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10013 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10014 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10015 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10016 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10017 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10018 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10019 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10020 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10021 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10022 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10023 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10024 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10025 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10026 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10027 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 10028 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 20003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 20004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 20007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 20008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20011 : Nat) ≠ 20009 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:235` index `12`. -/
theorem refTemplate_235_12 :
    refTemplate (rText ([.faults 1 (some 0)] ++ [.switch 20012 20012])) =
      [(S.SInstr.movRI .rax 0, some (.mark 0))] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_faultsSome 20012),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10013 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10014 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10015 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10016 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10017 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10018 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10019 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10020 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10021 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10022 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10023 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10024 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10025 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10026 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10027 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 10028 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 20003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 20004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 20007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 20008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 20009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20012 : Nat) ≠ 20011 by omega)), if_pos rfl]

/-- All refuter premises hold of the one model `refSModel`: trusted elaboration,
    refusal of every refuter text, its single form, and its gadget template. -/
theorem refS_premises_erfuellbar :
    ∃ M : CodeModel, (∀ p, M.elaborate p = elaborateText p) ∧
      ∀ pr ∈ refPairs, M.accepts pr.1 = false ∧ M.srules.forms pr.1 = [pr.1] ∧
        M.srules.template pr.1 = pr.2 := by
  refine ⟨refSModel, fun p => rfl, ?_⟩
  intro pr hpr
  simp only [refPairs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hpr
  rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, rfl, refTemplate_232_0⟩
  · exact ⟨rfl, rfl, refTemplate_232_1⟩
  · exact ⟨rfl, rfl, refTemplate_232_2⟩
  · exact ⟨rfl, rfl, refTemplate_232_3⟩
  · exact ⟨rfl, rfl, refTemplate_232_4⟩
  · exact ⟨rfl, rfl, refTemplate_232_5⟩
  · exact ⟨rfl, rfl, refTemplate_232_6⟩
  · exact ⟨rfl, rfl, refTemplate_232_7⟩
  · exact ⟨rfl, rfl, refTemplate_232_8⟩
  · exact ⟨rfl, rfl, refTemplate_232_9⟩
  · exact ⟨rfl, rfl, refTemplate_232_10⟩
  · exact ⟨rfl, rfl, refTemplate_232_11⟩
  · exact ⟨rfl, rfl, refTemplate_232_12⟩
  · exact ⟨rfl, rfl, refTemplate_232_13⟩
  · exact ⟨rfl, rfl, refTemplate_232_14⟩
  · exact ⟨rfl, rfl, refTemplate_232_15⟩
  · exact ⟨rfl, rfl, refTemplate_232_16⟩
  · exact ⟨rfl, rfl, refTemplate_232_17⟩
  · exact ⟨rfl, rfl, refTemplate_232_18⟩
  · exact ⟨rfl, rfl, refTemplate_232_19⟩
  · exact ⟨rfl, rfl, refTemplate_232_20⟩
  · exact ⟨rfl, rfl, refTemplate_232_21⟩
  · exact ⟨rfl, rfl, refTemplate_232_22⟩
  · exact ⟨rfl, rfl, refTemplate_232_23⟩
  · exact ⟨rfl, rfl, refTemplate_232_24⟩
  · exact ⟨rfl, rfl, refTemplate_232_25⟩
  · exact ⟨rfl, rfl, refTemplate_232_26⟩
  · exact ⟨rfl, rfl, refTemplate_232_27⟩
  · exact ⟨rfl, rfl, refTemplate_232_28⟩
  · exact ⟨rfl, rfl, refTemplate_235_3⟩
  · exact ⟨rfl, rfl, refTemplate_235_4⟩
  · exact ⟨rfl, rfl, refTemplate_235_7⟩
  · exact ⟨rfl, rfl, refTemplate_235_8⟩
  · exact ⟨rfl, rfl, refTemplate_235_9⟩
  · exact ⟨rfl, rfl, refTemplate_235_11⟩
  · exact ⟨rfl, rfl, refTemplate_235_12⟩

/-- The eighteen program texts of `M1`. -/
def refLTexts : List String :=
  [p0, p_det, p_fault, p_share, p_secret, p_blind, p_ends, p_term, p_priv,
    p_guess, p_out, p_inout, p_sessA, p_sessB, p_mem, p_spawnjoin, p_preempt, p_big]

/-- No program text of `M1` declares a same-domain switch with a large tag: every
    header is one of the explicit small lists. -/
theorem no_large_switch_declLines :
    ∀ q ∈ refLTexts, ∀ N, 10000 ≤ N → DeclLine.switch N N ∉ declLines q := by
  intro q hq
  simp only [refLTexts, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · intro N _ hmem
    rw [p0_declLines] at hmem
    simp only [List.mem_nil_iff] at hmem
    exact False.elim hmem
  · intro N _ hmem
    rw [pDet_text.1] at hmem
    simp only [pDetD, List.mem_singleton] at hmem
    cases hmem
  · intro N _ hmem
    rw [pFault_text.1] at hmem
    simp only [pFaultD, List.mem_singleton] at hmem
    cases hmem
  · intro N _ hmem
    rw [pShare_text.1] at hmem
    simp only [pShareD, List.mem_singleton] at hmem
    cases hmem
  · intro N _ hmem
    rw [pSecret_text.1] at hmem
    simp only [pSecretD, List.mem_singleton] at hmem
    cases hmem
  · intro N _ hmem
    rw [pBlind_text.1] at hmem
    simp only [pBlindD, List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hmem
    rcases hmem with h | h <;> cases h
  · intro N _ hmem
    rw [pEnds_text.1] at hmem
    simp only [pEndsD, List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hmem
    rcases hmem with h | h <;> cases h
  · intro N _ hmem
    rw [pTerm_text.1] at hmem
    simp only [pTermD, List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hmem
    rcases hmem with h | h | h <;> cases h
  · intro N _ hmem
    rw [pPriv_text.1] at hmem
    simp only [pPrivD, List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hmem
    rcases hmem with h | h | h <;> cases h
  · intro N _ hmem
    rw [pGuess_text.1] at hmem
    simp only [pGuessD, List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hmem
    rcases hmem with h | h | h <;> cases h
  · intro N _ hmem
    rw [pOut_text.1] at hmem
    simp only [pOutD, List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hmem
    rcases hmem with h | h <;> cases h
  · intro N _ hmem
    rw [pInout_text.1] at hmem
    simp only [pInoutD, List.mem_nil_iff] at hmem
    exact False.elim hmem
  · intro N _ hmem
    rw [pSessA_text.1] at hmem
    simp only [pSessAD, List.mem_singleton] at hmem
    cases hmem
  · intro N _ hmem
    rw [pSessB_text.1] at hmem
    simp only [pSessBD, List.mem_singleton] at hmem
    cases hmem
  · intro N _ hmem
    rw [pMem_text.1] at hmem
    simp only [pMemD, List.mem_nil_iff] at hmem
    exact False.elim hmem
  · intro N _ hmem
    rw [pSpawnJoin_text.1] at hmem
    simp only [pSpawnJoinD, List.mem_singleton] at hmem
    cases hmem
  · intro N _ hmem
    rw [pPreempt_text.1] at hmem
    simp only [pPreemptD, List.mem_singleton] at hmem
    cases hmem
  · intro N hN hmem
    rw [pBig_text.1] at hmem
    simp only [pBigD, List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hmem
    rcases hmem with h | h | h
    · injection h with h1 h2
      omega
    · injection h with h1 h2
      omega
    · cases h

/-- A switch-tagged refuter text is no program text of `M1`: its declarations
    contain its large switch tag, which no program header does. -/
theorem refS_text_ne_L {ds : List DeclLine} {N : Nat} (hN : 10000 ≤ N)
    (hds : ∀ d ∈ ds ++ [DeclLine.switch N N], DeclPrintable d) {q : String}
    (hq : q ∈ refLTexts) : rText (ds ++ [DeclLine.switch N N]) ≠ q := by
  intro heq
  have hmem : DeclLine.switch N N ∈ declLines q := by
    rw [← heq, rText_declLines hds]
    simp only [List.mem_append, List.mem_singleton]
    exact Or.inr trivial
  exact no_large_switch_declLines q hq N hN hmem

/-- No refuter text is a program text of `M1`. -/
theorem refS_refTexts_ne_L :
    ∀ p ∈ refPairs.map Prod.fst, ∀ q ∈ refLTexts, p ≠ q := by
  intro p hp q hq
  simp only [refPairs, List.mem_map, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hp
  obtain ⟨⟨t, g⟩, hmem, rfl⟩ := hp
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10000) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10001) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_outside 10002) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10003) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10004) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_outside 10005) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10006) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_faults 10007) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_memLimit 10008) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_faults 10009) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10010) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10011) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10012) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10013) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10014) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_constTime 10015) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_budget 10016) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_holdLimit 10017) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_durableRecover 10018) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_protocol 10019) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_sendsAsks 10020) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10021) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10022) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10023) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10024) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_faults 10025) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_faults 10026) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10027) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_outside 10028) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_expected 20003) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_outsideDet 20004) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 20007) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_share 20008) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 20009) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 20011) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_faultsSome 20012) hq

end Gabbro.Core.Goal.M1.RefS
