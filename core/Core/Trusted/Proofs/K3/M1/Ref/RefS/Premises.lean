module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Tag

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Joint satisfiability of the refuter premises: every `sRunList`/`sImageList` refuter
  carries its own switch-tagged text, so one model can take all premises at once. The
  model here refuses every text, splits every text as its single form, and reads the
  template off the declarations of the form by the unique tag of its refuter.
-/

/-- Two switch-tagged headers with different tags are different lists: their elements
    at the first tag's position are the two tags. -/
theorem tagged_list_ne_of_tag_ne {ds ds' : List DeclLine} {n m : Nat} (h : n ≠ m) :
    ds ++ [.switch n n] ≠ ds' ++ [.switch m m] := by
  intro heq
  have hlen : ds.length + 1 = ds'.length + 1 := by
    have h2 := congrArg List.length heq
    simp only [List.length_append, List.length_singleton] at h2
    exact h2
  have hlen' : ds.length = ds'.length := by omega
  have hidx := congrArg (fun l : List DeclLine => l[ds.length]?) heq
  rw [List.getElem?_append_right (Nat.le_refl _),
    List.getElem?_append_right (show ds'.length ≤ ds.length by omega), hlen'] at hidx
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq,
    DeclLine.switch.injEq] at hidx
  exact h hidx.1

/-- Printability of the empty base header with a switch tag. -/
theorem printable_refBase_nil (N : Nat) :
    ∀ d ∈ ([] : List DeclLine) ++ [DeclLine.switch N N], DeclPrintable d :=
  printable_append_switch print_nil N

/-- Printability of the `memLimit` base header with a switch tag. -/
theorem printable_refBase_memLimit (N : Nat) :
    ∀ d ∈ [.memLimit 0 1] ++ [DeclLine.switch N N], DeclPrintable d :=
  printable_append_switch (fun d hd => by
    simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro) N

/-- Printability of the `budget` base header with a switch tag. -/
theorem printable_refBase_budget (N : Nat) :
    ∀ d ∈ [.budget 0 1] ++ [DeclLine.switch N N], DeclPrintable d :=
  printable_append_switch (fun d hd => by
    simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro) N

/-- Printability of the `holdLimit` base header with a switch tag. -/
theorem printable_refBase_holdLimit (N : Nat) :
    ∀ d ∈ [.holdLimit 0 1] ++ [DeclLine.switch N N], DeclPrintable d :=
  printable_append_switch (fun d hd => by
    simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro) N

/-- Printability of the `constTime` base header with a switch tag. -/
theorem printable_refBase_constTime (N : Nat) :
    ∀ d ∈ [.constTime 1] ++ [DeclLine.switch N N], DeclPrintable d :=
  printable_append_switch (fun d hd => by
    simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro) N

/-- Printability of the `expected` base header with a switch tag. -/
theorem printable_refBase_expected (N : Nat) :
    ∀ d ∈ [.expected 0 0] ++ [DeclLine.switch N N], DeclPrintable d :=
  printable_append_switch (fun d hd => by
    simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro) N

/-- Printability of the `share` base header with a switch tag. -/
theorem printable_refBase_share (N : Nat) :
    ∀ d ∈ [.share 0 1] ++ [DeclLine.switch N N], DeclPrintable d :=
  printable_append_switch (fun d hd => by
    simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro) N

/-- Printability of the `outside` base header with a switch tag. -/
theorem printable_refBase_outside (N : Nat) :
    ∀ d ∈ [.outside 1 0] ++ [DeclLine.switch N N], DeclPrintable d :=
  printable_append_switch (fun d hd => by
    simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro) N

/-- Printability of the `faults` base header with a switch tag. -/
theorem printable_refBase_faults (N : Nat) :
    ∀ d ∈ [.faults 1 none] ++ [DeclLine.switch N N], DeclPrintable d :=
  printable_append_switch (fun d hd => by
    simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro) N

/-- Printability of the `faults` header with detection point, with a switch tag. -/
theorem printable_refBase_faultsSome (N : Nat) :
    ∀ d ∈ [.faults 1 (some 0)] ++ [DeclLine.switch N N], DeclPrintable d :=
  printable_append_switch (fun d hd => by
    simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro) N

/-- Printability of the `protocol` base header with a switch tag. -/
theorem printable_refBase_protocol (N : Nat) :
    ∀ d ∈ [.protocol 0 [(0, 0, 1)]] ++ [DeclLine.switch N N], DeclPrintable d :=
  printable_append_switch (fun d hd => by
    simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro) N

/-- Printability of the `sends`/`asks` base header with a switch tag. -/
theorem printable_refBase_sendsAsks (N : Nat) :
    ∀ d ∈ [.sends 0 [], .asks 0 []] ++ [DeclLine.switch N N], DeclPrintable d :=
  printable_append_switch (fun d hd => by
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with h | h <;> rw [h] <;> exact True.intro) N

/-- Printability of the `durable`/`recover` base header with a switch tag. -/
theorem printable_refBase_durableRecover (N : Nat) :
    ∀ d ∈ [.durable 0 1, .recover [.eq 0 1]] ++ [DeclLine.switch N N], DeclPrintable d :=
  printable_append_switch (fun d hd => by
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with h | h <;> rw [h]
    · exact True.intro
    · exact List.cons_ne_nil _ _) N

/-- Printability of the `outside`/`deterministic` base header with a switch tag. -/
theorem printable_refBase_outsideDet (N : Nat) :
    ∀ d ∈ [.outside 1 0, .deterministic] ++ [DeclLine.switch N N], DeclPrintable d :=
  printable_append_switch (fun d hd => by
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> exact True.intro) N

/-- Printability of the `label` base header with a switch tag. -/
theorem printable_refBase_label (N : Nat) :
    ∀ d ∈ [.label 0 1] ++ [DeclLine.switch N N], DeclPrintable d :=
  printable_append_switch (fun d hd => by
    simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro) N

/-- The refuter texts with their gadget templates, in the order of `NV:232` then
    `NV:235`: each text is its base header with its own switch tag appended. -/
def refPairs : List (String × List (S.SInstr × Option S.SOp)) :=
  [(rText ([] ++ [.switch 10000 10000]),
      [(S.SInstr.load .rax ⟨.rbx, 0⟩, none)]),
   (rText ([] ++ [.switch 10001 10001]),
      [(S.SInstr.movRI .rax 0, some (.alloc .rbx .rcx 0 0 0))]),
   (rText ([.outside 1 0] ++ [.switch 10002 10002]),
      [(S.SInstr.load .rax ⟨.rbx, 0⟩, none)]),
   (rText ([] ++ [.switch 10003 10003]),
      [(S.SInstr.movRI .rax 0, some (.acquire 0 1)),
        (S.SInstr.movRI .rax 0, some (.acquire 0 0))]),
   (rText ([] ++ [.switch 10004 10004]),
      [(S.SInstr.movRI .rax 0, some (.acquire 0 0)),
        (S.SInstr.movRI .rax 0, some (.acquire 0 0))]),
   (rText ([.outside 1 0] ++ [.switch 10005 10005]),
      [(S.SInstr.movRI .rax 0, some (.give 1 .rbx false false))]),
   (rText ([] ++ [.switch 10006 10006]),
      [(S.SInstr.movRI .rax 0, some (.alloc .rbx .rcx 0 0 0)),
        (S.SInstr.movRI .rax 4, none), (S.SInstr.syscall, none)]),
   (rText ([.faults 1 none] ++ [.switch 10007 10007]),
      [(S.SInstr.load .rax ⟨.rbx, 0⟩, none),
        (S.SInstr.movRI .rbx 0, some (.switchDomain 1))]),
   (rText ([.memLimit 0 1] ++ [.switch 10008 10008]),
      [(S.SInstr.movRI .rcx 16, none),
        (S.SInstr.movRI .rax 0, some (.alloc .rbx .rcx 0 0 0)),
        (S.SInstr.movRI .rax 0, none)]),
   (rText ([.faults 1 none] ++ [.switch 10009 10009]),
      [(S.SInstr.load .rax ⟨.rbx, 0⟩, none),
        (S.SInstr.movRR .rdx .rax, none), (S.SInstr.movRI .rdi 0, none),
        (S.SInstr.movRI .rsi 0, none), (S.SInstr.movRI .r8 0, none),
        (S.SInstr.movRI .rax 1, none), (S.SInstr.syscall, none)]),
   (rText ([] ++ [.switch 10010 10010]),
      [(S.SInstr.movRI .rax 0, some (.clause .rax))]),
   (rText ([] ++ [.switch 10011 10011]),
      [(S.SInstr.movRI .rax 0, some (.require 7))]),
   (rText ([] ++ [.switch 10012 10012]),
      [(S.SInstr.movRI .rax 0, some (.use 0 .rax))]),
   (rText ([] ++ [.switch 10013 10013]),
      [(S.SInstr.movRI .rax 0, some (.use 0 .rax))]),
   (rText ([] ++ [.switch 10014 10014]),
      [(S.SInstr.movRI .rax 0, some (.crypto .rax none 0))]),
   (rText ([.constTime 1] ++ [.switch 10015 10015]),
      [(S.SInstr.movRI .rax 0, some .ctBegin),
        (S.SInstr.movRI .rax 0, some .ctEnd)]),
   (rText ([.budget 0 1] ++ [.switch 10016 10016]),
      [(S.SInstr.movRI .rax 0, none), (S.SInstr.movRI .rax 0, none)]),
   (rText ([.holdLimit 0 1] ++ [.switch 10017 10017]),
      [(S.SInstr.movRI .rax 0, some (.acquire 0 0)),
        (S.SInstr.movRI .rax 0, none), (S.SInstr.movRI .rax 0, none)]),
   (rText ([.durable 0 1, .recover [.eq 0 1]] ++ [.switch 10018 10018]),
      [(S.SInstr.movRI .rax 0, none)]),
   (rText ([.protocol 0 [(0, 0, 1)]] ++ [.switch 10019 10019]),
      [(S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rsi 0, none),
        (S.SInstr.movRI .rdx 0, none), (S.SInstr.movRI .r8 0, none),
        (S.SInstr.movRI .rax 1, none), (S.SInstr.syscall, none),
        (S.SInstr.movRI .rax 1, none), (S.SInstr.syscall, none)]),
   (rText ([.sends 0 [], .asks 0 []] ++ [.switch 10020 10020]),
      [(S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rsi 0, none),
        (S.SInstr.movRI .rdx 0, none), (S.SInstr.movRI .r8 0, none),
        (S.SInstr.movRI .rax 1, none), (S.SInstr.syscall, none)]),
   (rText ([] ++ [.switch 10021 10021]),
      [(S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rsi 0, none),
        (S.SInstr.movRI .rdx 0, none), (S.SInstr.movRI .r8 0, none),
        (S.SInstr.movRI .rax 1, none), (S.SInstr.syscall, some .released)]),
   (rText ([] ++ [.switch 10022 10022]),
      [(S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rsi 0, none),
        (S.SInstr.movRI .rax 3, none), (S.SInstr.syscall, none)]),
   (rText ([] ++ [.switch 10023 10023]),
      [(S.SInstr.movRI .rdi 999, none), (S.SInstr.movRI .rsi 0, none),
        (S.SInstr.movRI .rax 3, none), (S.SInstr.syscall, none)]),
   (rText ([] ++ [.switch 10024 10024]),
      [(S.SInstr.movRI .rax 0, some (.switchDomain 1))]),
   (rText ([.faults 1 none] ++ [.switch 10025 10025]),
      [(S.SInstr.load .rsi ⟨.rbx, 0⟩, none),
        (S.SInstr.movRI .rbx 4096, none), (S.SInstr.movRI .rcx 8, none),
        (S.SInstr.movRI .rax 0, some (.alloc .rbx .rcx 0 0 0)),
        (S.SInstr.store ⟨.rbx, 0⟩ .rsi, none)]),
   (rText ([.faults 1 none] ++ [.switch 10026 10026]),
      [(S.SInstr.load .rax ⟨.rbx, 0⟩, none)]),
   (rText ([] ++ [.switch 10027 10027]),
      [(S.SInstr.load .rax ⟨.rbx, 1⟩, none)]),
   (rText ([.outside 1 0] ++ [.switch 10028 10028]),
      [(S.SInstr.movRI .rbx 4096, none),
        (S.SInstr.load .rax ⟨.rbx, 0⟩, none)]),
   (rText ([.expected 0 0] ++ [.switch 20003 20003]),
      [(S.SInstr.jmp 0, none)]),
   (rText ([.outside 1 0, .deterministic] ++ [.switch 20004 20004]),
      [(S.SInstr.load .rax ⟨.rbx, 0⟩, none)]),
   (rText ([] ++ [.switch 20007 20007]),
      [(S.SInstr.jmp 0, none)]),
   (rText ([.share 0 1] ++ [.switch 20008 20008]),
      [(S.SInstr.jmp 0, none)]),
   (rText ([] ++ [.switch 20009 20009]),
      [(S.SInstr.jmp 0, none)]),
   (rText ([] ++ [.switch 20011 20011]),
      [(S.SInstr.movRI .rax 9, none), (S.SInstr.syscall, none)]),
   (rText ([.faults 1 (some 0)] ++ [.switch 20012 20012]),
      [(S.SInstr.movRI .rax 0, some (.mark 0))]),
   (rText ([.label 0 1] ++ [.switch 20000 20000]),
      [(S.SInstr.movRI .rax 0, none), (S.SInstr.syscall, none),
        (S.SInstr.movRR .rdx .rax, none), (S.SInstr.movRI .rax 1, none),
        (S.SInstr.syscall, none)]),
   (rText ([.label 0 1] ++ [.switch 20001 20001]),
      [(S.SInstr.movRI .rax 0, none), (S.SInstr.syscall, none),
        (S.SInstr.movRR .rdx .rax, none), (S.SInstr.movRI .rax 1, none),
        (S.SInstr.syscall, none)]),
   (rText ([.label 0 1] ++ [.switch 20002 20002]),
      [(S.SInstr.movRI .rax 0, none), (S.SInstr.syscall, none),
        (S.SInstr.movRR .rdx .rax, none), (S.SInstr.movRI .rax 1, none),
        (S.SInstr.syscall, none)]),
   (rText ([] ++ [.switch 20006 20006]),
      [(S.SInstr.movRI .rbx 60, none), (S.SInstr.movRI .rax 7, none),
        (S.SInstr.xchg ⟨.rbx, 0⟩ .rax, none), (S.SInstr.load .rdx ⟨.rbx, 0⟩, none),
        (S.SInstr.jmp 4, none)])]

open Classical in
/-- The template function of the joint model: the gadget of the refuter whose tag
    ends the declarations of the form, and an exit-shaped fragment otherwise. -/
noncomputable def refTemplate (f : String) : List (S.SInstr × Option S.SOp) :=
  if declLines f = ([] : List DeclLine) ++ [.switch 10000 10000] then
    [(S.SInstr.load .rax ⟨.rbx, 0⟩, none)]
  else if declLines f = ([] : List DeclLine) ++ [.switch 10001 10001] then
    [(S.SInstr.movRI .rax 0, some (.alloc .rbx .rcx 0 0 0))]
  else if declLines f = [.outside 1 0] ++ [.switch 10002 10002] then
    [(S.SInstr.load .rax ⟨.rbx, 0⟩, none)]
  else if declLines f = ([] : List DeclLine) ++ [.switch 10003 10003] then
    [(S.SInstr.movRI .rax 0, some (.acquire 0 1)),
      (S.SInstr.movRI .rax 0, some (.acquire 0 0))]
  else if declLines f = ([] : List DeclLine) ++ [.switch 10004 10004] then
    [(S.SInstr.movRI .rax 0, some (.acquire 0 0)),
      (S.SInstr.movRI .rax 0, some (.acquire 0 0))]
  else if declLines f = [.outside 1 0] ++ [.switch 10005 10005] then
    [(S.SInstr.movRI .rax 0, some (.give 1 .rbx false false))]
  else if declLines f = ([] : List DeclLine) ++ [.switch 10006 10006] then
    [(S.SInstr.movRI .rax 0, some (.alloc .rbx .rcx 0 0 0)),
      (S.SInstr.movRI .rax 4, none), (S.SInstr.syscall, none)]
  else if declLines f = [.faults 1 none] ++ [.switch 10007 10007] then
    [(S.SInstr.load .rax ⟨.rbx, 0⟩, none),
      (S.SInstr.movRI .rbx 0, some (.switchDomain 1))]
  else if declLines f = [.memLimit 0 1] ++ [.switch 10008 10008] then
    [(S.SInstr.movRI .rcx 16, none),
      (S.SInstr.movRI .rax 0, some (.alloc .rbx .rcx 0 0 0)),
      (S.SInstr.movRI .rax 0, none)]
  else if declLines f = [.faults 1 none] ++ [.switch 10009 10009] then
    [(S.SInstr.load .rax ⟨.rbx, 0⟩, none),
      (S.SInstr.movRR .rdx .rax, none), (S.SInstr.movRI .rdi 0, none),
      (S.SInstr.movRI .rsi 0, none), (S.SInstr.movRI .r8 0, none),
      (S.SInstr.movRI .rax 1, none), (S.SInstr.syscall, none)]
  else if declLines f = ([] : List DeclLine) ++ [.switch 10010 10010] then
    [(S.SInstr.movRI .rax 0, some (.clause .rax))]
  else if declLines f = ([] : List DeclLine) ++ [.switch 10011 10011] then
    [(S.SInstr.movRI .rax 0, some (.require 7))]
  else if declLines f = ([] : List DeclLine) ++ [.switch 10012 10012] then
    [(S.SInstr.movRI .rax 0, some (.use 0 .rax))]
  else if declLines f = ([] : List DeclLine) ++ [.switch 10013 10013] then
    [(S.SInstr.movRI .rax 0, some (.use 0 .rax))]
  else if declLines f = ([] : List DeclLine) ++ [.switch 10014 10014] then
    [(S.SInstr.movRI .rax 0, some (.crypto .rax none 0))]
  else if declLines f = [.constTime 1] ++ [.switch 10015 10015] then
    [(S.SInstr.movRI .rax 0, some .ctBegin),
      (S.SInstr.movRI .rax 0, some .ctEnd)]
  else if declLines f = [.budget 0 1] ++ [.switch 10016 10016] then
    [(S.SInstr.movRI .rax 0, none), (S.SInstr.movRI .rax 0, none)]
  else if declLines f = [.holdLimit 0 1] ++ [.switch 10017 10017] then
    [(S.SInstr.movRI .rax 0, some (.acquire 0 0)),
      (S.SInstr.movRI .rax 0, none), (S.SInstr.movRI .rax 0, none)]
  else if declLines f = [.durable 0 1, .recover [.eq 0 1]] ++ [.switch 10018 10018] then
    [(S.SInstr.movRI .rax 0, none)]
  else if declLines f = [.protocol 0 [(0, 0, 1)]] ++ [.switch 10019 10019] then
    [(S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rsi 0, none),
      (S.SInstr.movRI .rdx 0, none), (S.SInstr.movRI .r8 0, none),
      (S.SInstr.movRI .rax 1, none), (S.SInstr.syscall, none),
      (S.SInstr.movRI .rax 1, none), (S.SInstr.syscall, none)]
  else if declLines f = [.sends 0 [], .asks 0 []] ++ [.switch 10020 10020] then
    [(S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rsi 0, none),
      (S.SInstr.movRI .rdx 0, none), (S.SInstr.movRI .r8 0, none),
      (S.SInstr.movRI .rax 1, none), (S.SInstr.syscall, none)]
  else if declLines f = ([] : List DeclLine) ++ [.switch 10021 10021] then
    [(S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rsi 0, none),
      (S.SInstr.movRI .rdx 0, none), (S.SInstr.movRI .r8 0, none),
      (S.SInstr.movRI .rax 1, none), (S.SInstr.syscall, some .released)]
  else if declLines f = ([] : List DeclLine) ++ [.switch 10022 10022] then
    [(S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rsi 0, none),
      (S.SInstr.movRI .rax 3, none), (S.SInstr.syscall, none)]
  else if declLines f = ([] : List DeclLine) ++ [.switch 10023 10023] then
    [(S.SInstr.movRI .rdi 999, none), (S.SInstr.movRI .rsi 0, none),
      (S.SInstr.movRI .rax 3, none), (S.SInstr.syscall, none)]
  else if declLines f = ([] : List DeclLine) ++ [.switch 10024 10024] then
    [(S.SInstr.movRI .rax 0, some (.switchDomain 1))]
  else if declLines f = [.faults 1 none] ++ [.switch 10025 10025] then
    [(S.SInstr.load .rsi ⟨.rbx, 0⟩, none),
      (S.SInstr.movRI .rbx 4096, none), (S.SInstr.movRI .rcx 8, none),
      (S.SInstr.movRI .rax 0, some (.alloc .rbx .rcx 0 0 0)),
      (S.SInstr.store ⟨.rbx, 0⟩ .rsi, none)]
  else if declLines f = [.faults 1 none] ++ [.switch 10026 10026] then
    [(S.SInstr.load .rax ⟨.rbx, 0⟩, none)]
  else if declLines f = ([] : List DeclLine) ++ [.switch 10027 10027] then
    [(S.SInstr.load .rax ⟨.rbx, 1⟩, none)]
  else if declLines f = [.outside 1 0] ++ [.switch 10028 10028] then
    [(S.SInstr.movRI .rbx 4096, none),
      (S.SInstr.load .rax ⟨.rbx, 0⟩, none)]
  else if declLines f = [.expected 0 0] ++ [.switch 20003 20003] then
    [(S.SInstr.jmp 0, none)]
  else if declLines f = [.outside 1 0, .deterministic] ++ [.switch 20004 20004] then
    [(S.SInstr.load .rax ⟨.rbx, 0⟩, none)]
  else if declLines f = ([] : List DeclLine) ++ [.switch 20007 20007] then
    [(S.SInstr.jmp 0, none)]
  else if declLines f = [.share 0 1] ++ [.switch 20008 20008] then
    [(S.SInstr.jmp 0, none)]
  else if declLines f = ([] : List DeclLine) ++ [.switch 20009 20009] then
    [(S.SInstr.jmp 0, none)]
  else if declLines f = ([] : List DeclLine) ++ [.switch 20011 20011] then
    [(S.SInstr.movRI .rax 9, none), (S.SInstr.syscall, none)]
  else if declLines f = [.faults 1 (some 0)] ++ [.switch 20012 20012] then
    [(S.SInstr.movRI .rax 0, some (.mark 0))]
  else if declLines f = [.label 0 1] ++ [.switch 20000 20000] then
    [(S.SInstr.movRI .rax 0, none), (S.SInstr.syscall, none),
      (S.SInstr.movRR .rdx .rax, none), (S.SInstr.movRI .rax 1, none),
      (S.SInstr.syscall, none)]
  else if declLines f = [.label 0 1] ++ [.switch 20001 20001] then
    [(S.SInstr.movRI .rax 0, none), (S.SInstr.syscall, none),
      (S.SInstr.movRR .rdx .rax, none), (S.SInstr.movRI .rax 1, none),
      (S.SInstr.syscall, none)]
  else if declLines f = [.label 0 1] ++ [.switch 20002 20002] then
    [(S.SInstr.movRI .rax 0, none), (S.SInstr.syscall, none),
      (S.SInstr.movRR .rdx .rax, none), (S.SInstr.movRI .rax 1, none),
      (S.SInstr.syscall, none)]
  else if declLines f = ([] : List DeclLine) ++ [.switch 20006 20006] then
    [(S.SInstr.movRI .rbx 60, none), (S.SInstr.movRI .rax 7, none),
      (S.SInstr.xchg ⟨.rbx, 0⟩ .rax, none), (S.SInstr.load .rdx ⟨.rbx, 0⟩, none),
      (S.SInstr.jmp 4, none)]
  else [(S.SInstr.movRI .rax 4, none), (S.SInstr.syscall, none)]

/-- The joint model of the refuter premises: trusted elaboration, refusal of every
    text, the trusted site map, and the rules above. -/
noncomputable def refSModel : CodeModel where
  elaborate := elaborateText
  accepts := fun _ => false
  siteOf := siteOfAddr
  srules := ⟨fun p => [p], refTemplate⟩

end Gabbro.Core.Goal.M1.RefS
