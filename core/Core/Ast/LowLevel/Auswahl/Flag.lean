module

/-
  Compile-time configuration flags (LOW-LEVEL-SYNTAX-PLAN §4.10, inventory L14.1/L14.2).
  A flag carries a name, a finite value domain (a Boolean or a closed enumeration) and a
  default value. A configuration assigns a value to every flag; it is well formed when each
  assigned value lies in the flag's declared domain.
-/
@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Auswahl

/-- A value a compile-time flag may take: a Boolean or a name of a closed enumeration. -/
inductive FlagValue where
  | bool (value : Bool)
  | name (value : String)
  deriving DecidableEq, Repr, Inhabited

namespace FlagValue

/-- Boolean equality of two flag values, used by compile-time condition evaluation. -/
def beq : FlagValue → FlagValue → Bool
  | .bool a, .bool b => a == b
  | .name a, .name b => a == b
  | _, _ => false

end FlagValue

/-- The finite domain of a flag. -/
inductive FlagDomain where
  | boolean
  | enumeration (values : List String)
  deriving DecidableEq, Repr

namespace FlagDomain

/-- Membership of a flag value in its declared finite domain. -/
def contains : FlagDomain → FlagValue → Prop
  | .boolean, .bool _ => True
  | .boolean, .name _ => False
  | .enumeration _, .bool _ => False
  | .enumeration values, .name n => n ∈ values

end FlagDomain

/-- A declared compile-time flag: its name, finite domain and default value. -/
structure Flag where
  name : String
  domain : FlagDomain
  default : FlagValue
  deriving DecidableEq, Repr

/-- A configuration assigns a value to every flag. -/
def Config := Flag → FlagValue

namespace Config

/-- A configuration is well formed when every assigned value lies in its flag's domain. -/
def wellFormed (flags : List Flag) (c : Config) : Prop :=
  ∀ f ∈ flags, f.domain.contains (c f)

/-- The configuration that assigns every flag its declared default. -/
def defaults : Config := fun f => f.default

end Config

/-- The built-in flags of the language (§4.10): architecture, width, page size, platform and image. -/
def builtinFlags : List Flag :=
  [ ⟨"target.arch", .enumeration ["x86_64", "aarch64", "riscv64"], .name "x86_64"⟩
  , ⟨"target.width", .enumeration ["32", "64"], .name "64"⟩
  , ⟨"target.page_size", .enumeration ["4096", "16384", "65536"], .name "4096"⟩
  , ⟨"platform", .enumeration ["pc", "virt"], .name "pc"⟩
  , ⟨"image", .enumeration ["pc_uefi", "pc_bios", "virt"], .name "pc_uefi"⟩ ]

end Gabbro.Core.Ast.LowLevel.Auswahl
