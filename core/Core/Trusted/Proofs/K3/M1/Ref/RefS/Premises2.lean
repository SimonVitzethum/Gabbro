module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.PremisesB
public import Core.Trusted.Proofs.K3.M1.Programs
public import Core.Trusted.Proofs.K3.M1.Programs2
public import Core.Trusted.Proofs.K3.M1.ProgramsB
public import Core.Trusted.Proofs.K3.M1.PBig.Big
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

/-- The joint template of the refuter for `NV:235` index `0`. -/
theorem refTemplate_235_0 :
    refTemplate (rText ([.label 0 1] ++ [.switch 20000 20000])) =
      [(S.SInstr.movRI .rax 0, none), (S.SInstr.syscall, none),
        (S.SInstr.movRR .rdx .rax, none), (S.SInstr.movRI .rax 1, none),
        (S.SInstr.syscall, none)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_label 20000),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10013 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10014 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10015 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10016 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10017 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10018 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10019 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10020 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10021 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10022 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10023 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10024 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10025 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10026 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10027 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 10028 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 20003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 20004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 20007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 20008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 20009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 20011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20000 : Nat) ≠ 20012 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:235` index `1`. -/
theorem refTemplate_235_1 :
    refTemplate (rText ([.label 0 1] ++ [.switch 20001 20001])) =
      [(S.SInstr.movRI .rax 0, none), (S.SInstr.syscall, none),
        (S.SInstr.movRR .rdx .rax, none), (S.SInstr.movRI .rax 1, none),
        (S.SInstr.syscall, none)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_label 20001),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10013 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10014 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10015 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10016 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10017 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10018 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10019 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10020 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10021 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10022 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10023 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10024 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10025 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10026 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10027 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 10028 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 20003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 20004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 20007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 20008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 20009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 20011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 20012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20001 : Nat) ≠ 20000 by omega)), if_pos rfl]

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

/-- The joint template of the refuter for `NV:235` index `2`. -/
theorem refTemplate_235_2 :
    refTemplate (rText ([.label 0 1] ++ [.switch 20002 20002])) =
      [(S.SInstr.movRI .rax 0, none), (S.SInstr.syscall, none),
        (S.SInstr.movRR .rdx .rax, none), (S.SInstr.movRI .rax 1, none),
        (S.SInstr.syscall, none)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_label 20002),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10013 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10014 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10015 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10016 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10017 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10018 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10019 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10020 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10021 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10022 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10023 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10024 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10025 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10026 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10027 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 10028 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 20003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 20004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 20007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 20008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 20009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 20011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 20012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 20000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20002 : Nat) ≠ 20001 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:235` index `6`. -/
theorem refTemplate_235_6 :
    refTemplate (rText ([] ++ [.switch 20006 20006])) =
      [(S.SInstr.movRI .rbx 60, none), (S.SInstr.movRI .rax 7, none),
        (S.SInstr.xchg ⟨.rbx, 0⟩ .rax, none), (S.SInstr.load .rdx ⟨.rbx, 0⟩, none),
        (S.SInstr.jmp 4, none)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_nil 20006),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10013 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10014 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10015 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10016 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10017 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10018 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10019 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10020 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10021 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10022 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10023 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10024 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10025 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10026 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10027 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 10028 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 20003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 20004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 20007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 20008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 20009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 20011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 20012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 20000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 20001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (20006 : Nat) ≠ 20002 by omega)), if_pos rfl]

end Gabbro.Core.Goal.M1.RefS
