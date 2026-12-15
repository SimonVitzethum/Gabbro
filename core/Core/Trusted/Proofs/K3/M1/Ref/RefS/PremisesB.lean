module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.PremisesA

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  The joint templates of the remaining `NV:232` refuters under `refTemplate`.
-/

/-- The joint template of the refuter for `NV:232` index `18`. -/
theorem refTemplate_232_18 :
    refTemplate (rText ([.durable 0 1, .recover [.eq 0 1]] ++ [.switch 10018 10018])) =
      [(S.SInstr.movRI .rax 0, none)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_durableRecover 10018),
    if_neg (tagged_list_ne_of_tag_ne (show (10018 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10018 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10018 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10018 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10018 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10018 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10018 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10018 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10018 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10018 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10018 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10018 : Nat) ≠ 10011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10018 : Nat) ≠ 10012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10018 : Nat) ≠ 10013 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10018 : Nat) ≠ 10014 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10018 : Nat) ≠ 10015 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10018 : Nat) ≠ 10016 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10018 : Nat) ≠ 10017 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:232` index `19`. -/
theorem refTemplate_232_19 :
    refTemplate (rText ([.protocol 0 [(0, 0, 1)]] ++ [.switch 10019 10019])) =
      [(S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rsi 0, none),
        (S.SInstr.movRI .rdx 0, none), (S.SInstr.movRI .r8 0, none),
        (S.SInstr.movRI .rax 1, none), (S.SInstr.syscall, none),
        (S.SInstr.movRI .rax 1, none), (S.SInstr.syscall, none)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_protocol 10019),
    if_neg (tagged_list_ne_of_tag_ne (show (10019 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10019 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10019 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10019 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10019 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10019 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10019 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10019 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10019 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10019 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10019 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10019 : Nat) ≠ 10011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10019 : Nat) ≠ 10012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10019 : Nat) ≠ 10013 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10019 : Nat) ≠ 10014 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10019 : Nat) ≠ 10015 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10019 : Nat) ≠ 10016 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10019 : Nat) ≠ 10017 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10019 : Nat) ≠ 10018 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:232` index `20`. -/
theorem refTemplate_232_20 :
    refTemplate (rText ([.sends 0 [], .asks 0 []] ++ [.switch 10020 10020])) =
      [(S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rsi 0, none),
        (S.SInstr.movRI .rdx 0, none), (S.SInstr.movRI .r8 0, none),
        (S.SInstr.movRI .rax 1, none), (S.SInstr.syscall, none)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_sendsAsks 10020),
    if_neg (tagged_list_ne_of_tag_ne (show (10020 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10020 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10020 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10020 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10020 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10020 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10020 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10020 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10020 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10020 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10020 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10020 : Nat) ≠ 10011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10020 : Nat) ≠ 10012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10020 : Nat) ≠ 10013 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10020 : Nat) ≠ 10014 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10020 : Nat) ≠ 10015 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10020 : Nat) ≠ 10016 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10020 : Nat) ≠ 10017 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10020 : Nat) ≠ 10018 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10020 : Nat) ≠ 10019 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:232` index `21`. -/
theorem refTemplate_232_21 :
    refTemplate (rText (([] : List DeclLine) ++ [.switch 10021 10021])) =
      [(S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rsi 0, none),
        (S.SInstr.movRI .rdx 0, none), (S.SInstr.movRI .r8 0, none),
        (S.SInstr.movRI .rax 1, none), (S.SInstr.syscall, some .released)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_nil 10021),
    if_neg (tagged_list_ne_of_tag_ne (show (10021 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10021 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10021 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10021 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10021 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10021 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10021 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10021 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10021 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10021 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10021 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10021 : Nat) ≠ 10011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10021 : Nat) ≠ 10012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10021 : Nat) ≠ 10013 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10021 : Nat) ≠ 10014 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10021 : Nat) ≠ 10015 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10021 : Nat) ≠ 10016 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10021 : Nat) ≠ 10017 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10021 : Nat) ≠ 10018 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10021 : Nat) ≠ 10019 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10021 : Nat) ≠ 10020 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:232` index `22`. -/
theorem refTemplate_232_22 :
    refTemplate (rText (([] : List DeclLine) ++ [.switch 10022 10022])) =
      [(S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rsi 0, none),
        (S.SInstr.movRI .rax 3, none), (S.SInstr.syscall, none)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_nil 10022),
    if_neg (tagged_list_ne_of_tag_ne (show (10022 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10022 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10022 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10022 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10022 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10022 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10022 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10022 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10022 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10022 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10022 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10022 : Nat) ≠ 10011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10022 : Nat) ≠ 10012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10022 : Nat) ≠ 10013 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10022 : Nat) ≠ 10014 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10022 : Nat) ≠ 10015 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10022 : Nat) ≠ 10016 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10022 : Nat) ≠ 10017 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10022 : Nat) ≠ 10018 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10022 : Nat) ≠ 10019 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10022 : Nat) ≠ 10020 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10022 : Nat) ≠ 10021 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:232` index `23`. -/
theorem refTemplate_232_23 :
    refTemplate (rText (([] : List DeclLine) ++ [.switch 10023 10023])) =
      [(S.SInstr.movRI .rdi 999, none), (S.SInstr.movRI .rsi 0, none),
        (S.SInstr.movRI .rax 3, none), (S.SInstr.syscall, none)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_nil 10023),
    if_neg (tagged_list_ne_of_tag_ne (show (10023 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10023 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10023 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10023 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10023 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10023 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10023 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10023 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10023 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10023 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10023 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10023 : Nat) ≠ 10011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10023 : Nat) ≠ 10012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10023 : Nat) ≠ 10013 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10023 : Nat) ≠ 10014 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10023 : Nat) ≠ 10015 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10023 : Nat) ≠ 10016 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10023 : Nat) ≠ 10017 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10023 : Nat) ≠ 10018 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10023 : Nat) ≠ 10019 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10023 : Nat) ≠ 10020 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10023 : Nat) ≠ 10021 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10023 : Nat) ≠ 10022 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:232` index `24`. -/
theorem refTemplate_232_24 :
    refTemplate (rText (([] : List DeclLine) ++ [.switch 10024 10024])) =
      [(S.SInstr.movRI .rax 0, some (.switchDomain 1))] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_nil 10024),
    if_neg (tagged_list_ne_of_tag_ne (show (10024 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10024 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10024 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10024 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10024 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10024 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10024 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10024 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10024 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10024 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10024 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10024 : Nat) ≠ 10011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10024 : Nat) ≠ 10012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10024 : Nat) ≠ 10013 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10024 : Nat) ≠ 10014 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10024 : Nat) ≠ 10015 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10024 : Nat) ≠ 10016 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10024 : Nat) ≠ 10017 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10024 : Nat) ≠ 10018 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10024 : Nat) ≠ 10019 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10024 : Nat) ≠ 10020 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10024 : Nat) ≠ 10021 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10024 : Nat) ≠ 10022 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10024 : Nat) ≠ 10023 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:232` index `25`. -/
theorem refTemplate_232_25 :
    refTemplate (rText ([.faults 1 none] ++ [.switch 10025 10025])) =
      [(S.SInstr.load .rsi ⟨.rbx, 0⟩, none),
        (S.SInstr.movRI .rbx 4096, none), (S.SInstr.movRI .rcx 8, none),
        (S.SInstr.movRI .rax 0, some (.alloc .rbx .rcx 0 0 0)),
        (S.SInstr.store ⟨.rbx, 0⟩ .rsi, none)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_faults 10025),
    if_neg (tagged_list_ne_of_tag_ne (show (10025 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10025 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10025 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10025 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10025 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10025 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10025 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10025 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10025 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10025 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10025 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10025 : Nat) ≠ 10011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10025 : Nat) ≠ 10012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10025 : Nat) ≠ 10013 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10025 : Nat) ≠ 10014 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10025 : Nat) ≠ 10015 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10025 : Nat) ≠ 10016 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10025 : Nat) ≠ 10017 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10025 : Nat) ≠ 10018 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10025 : Nat) ≠ 10019 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10025 : Nat) ≠ 10020 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10025 : Nat) ≠ 10021 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10025 : Nat) ≠ 10022 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10025 : Nat) ≠ 10023 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10025 : Nat) ≠ 10024 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:232` index `26`. -/
theorem refTemplate_232_26 :
    refTemplate (rText ([.faults 1 none] ++ [.switch 10026 10026])) =
      [(S.SInstr.load .rax ⟨.rbx, 0⟩, none)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_faults 10026),
    if_neg (tagged_list_ne_of_tag_ne (show (10026 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10026 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10026 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10026 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10026 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10026 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10026 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10026 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10026 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10026 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10026 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10026 : Nat) ≠ 10011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10026 : Nat) ≠ 10012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10026 : Nat) ≠ 10013 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10026 : Nat) ≠ 10014 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10026 : Nat) ≠ 10015 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10026 : Nat) ≠ 10016 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10026 : Nat) ≠ 10017 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10026 : Nat) ≠ 10018 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10026 : Nat) ≠ 10019 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10026 : Nat) ≠ 10020 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10026 : Nat) ≠ 10021 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10026 : Nat) ≠ 10022 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10026 : Nat) ≠ 10023 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10026 : Nat) ≠ 10024 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10026 : Nat) ≠ 10025 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:232` index `27`. -/
theorem refTemplate_232_27 :
    refTemplate (rText (([] : List DeclLine) ++ [.switch 10027 10027])) =
      [(S.SInstr.load .rax ⟨.rbx, 1⟩, none)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_nil 10027),
    if_neg (tagged_list_ne_of_tag_ne (show (10027 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10027 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10027 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10027 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10027 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10027 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10027 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10027 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10027 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10027 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10027 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10027 : Nat) ≠ 10011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10027 : Nat) ≠ 10012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10027 : Nat) ≠ 10013 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10027 : Nat) ≠ 10014 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10027 : Nat) ≠ 10015 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10027 : Nat) ≠ 10016 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10027 : Nat) ≠ 10017 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10027 : Nat) ≠ 10018 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10027 : Nat) ≠ 10019 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10027 : Nat) ≠ 10020 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10027 : Nat) ≠ 10021 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10027 : Nat) ≠ 10022 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10027 : Nat) ≠ 10023 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10027 : Nat) ≠ 10024 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10027 : Nat) ≠ 10025 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10027 : Nat) ≠ 10026 by omega)), if_pos rfl]

/-- The joint template of the refuter for `NV:232` index `28`. -/
theorem refTemplate_232_28 :
    refTemplate (rText ([.outside 1 0] ++ [.switch 10028 10028])) =
      [(S.SInstr.movRI .rbx 4096, none),
        (S.SInstr.load .rax ⟨.rbx, 0⟩, none)] := by
  unfold refTemplate
  rw [rText_declLines (printable_refBase_outside 10028),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10000 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10001 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10002 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10003 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10004 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10005 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10006 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10007 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10008 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10009 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10010 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10011 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10012 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10013 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10014 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10015 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10016 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10017 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10018 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10019 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10020 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10021 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10022 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10023 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10024 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10025 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10026 by omega)),
    if_neg (tagged_list_ne_of_tag_ne (show (10028 : Nat) ≠ 10027 by omega)), if_pos rfl]

end Gabbro.Core.Goal.M1.RefS
