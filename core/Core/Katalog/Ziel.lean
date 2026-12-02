module
public import Core.Katalog.Rows.Typen

@[expose] public section

namespace Gabbro.Core.Katalog

inductive Plattform where
  | x86_64
  | aarch64
  | riscv64
  deriving DecidableEq, Repr

def Plattform.name : Plattform → String
  | .x86_64 => "x86_64"
  | .aarch64 => "aarch64"
  | .riscv64 => "riscv64"

def Plattform.vonName (name : String) : Option Plattform :=
  ([.x86_64, .aarch64, .riscv64] : List Plattform).find? (fun p => p.name == name)

/-- Neutral description of one page table: its levels, the index bits translated per
    level, the page sizes it maps, and how many rights bits each entry carries.
    The three capability flags drive the checker's decisions: `uncachedUndKombiniert`
    admits the uncached and write-combining kinds, `geraeteAbbildung` admits a device
    mapping, `kleineBreiten` admits the 16- and 32-bit execution widths beside 64.
    A new architecture is a new row of this data, never a new constructor. -/
structure Seitenbeschreibung where
  stufen : Nat
  bitsProStufe : List Nat
  seitengroessen : List Nat
  rechteBits : Nat
  uncachedUndKombiniert : Bool
  geraeteAbbildung : Bool
  kleineBreiten : Bool
  deriving DecidableEq, Repr

/-- Neutral interrupt delivery kinds: maskable lines, the non-maskable line and the
    machine-check line. The controller row selects among them; no name is an architecture. -/
inductive Zustellart where
  | maskierbar
  | nichtMaskierbar
  | maschinenpruefung
  deriving DecidableEq, Repr

/-- Neutral description of one interrupt controller: its vector count, its priority
    levels, and which delivery kinds it raises. The mask state over them is the
    neutral `Maske`; a new architecture is a new row of this data. -/
structure Steuerungsbeschreibung where
  vektoren : Nat
  prioritaetsStufen : Nat
  arten : List Zustellart
  deriving DecidableEq, Repr

/-- Neutral privilege of an arrival state: the most privileged machine state down to
    the unprivileged user state. -/
inductive AnkunftPrivileg where
  | maschine
  | hypervisor
  | kern
  | benutzer
  deriving DecidableEq, Repr

/-- Whether translation is active in the arrival state. -/
inductive AnkunftUebersetzung where
  | an
  | aus
  deriving DecidableEq, Repr

/-- Neutral description of the arrival state of a row: register width, privilege and
    translation. The 16-bit machine state with translation off is the data the x86
    reset state arrives in; a new architecture is a new row of this data. -/
structure AnkunftDaten where
  breite : Nat
  privileg : AnkunftPrivileg
  uebersetzung : AnkunftUebersetzung
  deriving DecidableEq, Repr

/-- The widths an arrival state may carry. This is the same rule the execution
    layer checks for a declared state. -/
def AnkunftDaten.gut (d : AnkunftDaten) : Prop :=
  d.breite = 16 ∨ d.breite = 32 ∨ d.breite = 64

/-- How secondary cores start: a direct inter-processor signal, or a question to a
    firmware row. The firmware row is named by its catalogue name and the service by
    the number the row's ABI gives it (a PSCI function id, an SBI hart-start call);
    which row the name selects is proved where the firmware rows live. -/
inductive KernstartMechanismus where
  | ipi
  | firmwareAnfrage (zeilenName : String) (dienstNummer : Nat)
  deriving DecidableEq, Repr

/-- Neutral description of one core start: the mechanism and the state the started
    core arrives in. -/
structure KernstartDaten where
  mechanismus : KernstartMechanismus
  startZustand : AnkunftDaten
  deriving DecidableEq, Repr

/-- One segment kind a format distinguishes: its alignment and whether segments of
    this kind may be written or executed. -/
structure BildSegment where
  ausrichtung : Nat
  schreibbar : Bool
  ausfuehrbar : Bool
  deriving DecidableEq, Repr

/-- Neutral description of one loadable image format: its row name, the header bytes
    the loader reads before the segments, the alignment of loadable extents, and the
    segment kinds it distinguishes. A format with no segments loads verbatim. -/
structure Bildbeschreibung where
  name : String
  kopfGroesse : Nat
  segmentAusrichtung : Nat
  segmente : List BildSegment
  deriving DecidableEq, Repr

/-- The executable format with a 64-byte header and readable, writable and
    executable segments, admitted by every current row. -/
def elfBild : Bildbeschreibung :=
  ⟨"elf", 64, 4096,
    [⟨4096, true, true⟩, ⟨4096, true, false⟩, ⟨4096, false, true⟩, ⟨4096, false, false⟩]⟩

/-- The firmware-executable format with a sector of headers, admitted by the x86
    and AArch64 rows. -/
def uefiBild : Bildbeschreibung :=
  ⟨"uefi", 512, 4096,
    [⟨4096, true, true⟩, ⟨4096, true, false⟩, ⟨4096, false, true⟩, ⟨4096, false, false⟩]⟩

/-- The single-sector boot image of the x86 row: no header, no segments, one
    512-byte extent loaded verbatim. -/
def bootSektorBild : Bildbeschreibung := ⟨"boot_sector", 0, 512, []⟩

/-- The raw flash image admitted by every current row: no header, byte granularity,
    loaded verbatim. -/
def flashBild : Bildbeschreibung := ⟨"flash", 0, 1, []⟩

/-- What a target row says about one core feature. A row guarantees a feature,
    excludes it, or leaves it open; only open is nondeterministic at run time. -/
inductive Verfuegbarkeit where
  | garantiert
  | ausgeschlossen
  | offen
  deriving DecidableEq, Repr

/-- A feature is named by a number. The number is chosen by the arrival scope,
    never by an instruction; no vendor name enters the model. -/
abbrev Feature := Nat

/-- The neutral register names of the row, one per register. The x86 row carries its
    sixteen fixed names; the other rows generate `x0` … from their register count. -/
def standardRegisterNamen (anzahl : Nat) : List String :=
  (List.range anzahl).map fun i => "x" ++ toString i

/-- Architecture, paging and boot configuration of an approved platform profile.
    Every row slot is neutral descriptive data; the platform name selects the row. -/
structure ZielDaten where
  triple : String
  layout : String
  wbits : Nat
  big : Bool
  registerCount : Nat
  registerNamen : List String
  page : Seitenbeschreibung
  virtualBits : Nat
  physicalBits : Nat
  pageShift : Nat
  controller : Steuerungsbeschreibung
  interruptCount : Nat
  coreStart : KernstartDaten
  arrival : AnkunftDaten
  imageFormats : List Bildbeschreibung
  features : List (Feature × Verfuegbarkeit) := []
  timing : List SharedTimingState := []
  smt : SmtTopology := SmtTopology.default
  deriving DecidableEq, Repr

/-- The row's statement about a feature; a feature the row does not mention is
    open, so an unlisted feature constrains nothing and no hardware assumption
    is added or narrowed. -/
def ZielDaten.verfuegbarkeit (z : ZielDaten) (f : Feature) : Verfuegbarkeit :=
  (z.features.find? (fun p => p.1 == f)).map Prod.snd |>.getD .offen

/-- The boolean a row permits a `cpu.has f` read to report: true when the row
    guarantees the feature, false when it excludes it, either when it is open. -/
def ZielDaten.featureErlaubt (z : ZielDaten) (f : Feature) (v : Nat) : Prop :=
  match z.verfuegbarkeit f with
  | .garantiert => v = 1
  | .ausgeschlossen => v = 0
  | .offen => v = 0 ∨ v = 1

theorem zielVerfuegbarkeit_leer (z : ZielDaten) (f : Feature) :
    z.features = [] → z.verfuegbarkeit f = .offen := by
  intro h
  simp only [ZielDaten.verfuegbarkeit, h, List.find?_nil, Option.map_none, Option.getD_none]

theorem zielFeatureErlaubt_offen (z : ZielDaten) (f v : Nat) :
    (z.verfuegbarkeit f = .offen) → (z.featureErlaubt f v ↔ (v = 0 ∨ v = 1)) := by
  intro h
  simp only [ZielDaten.featureErlaubt, h]

def Plattform.ziel : Plattform → ZielDaten
  | .x86_64 =>
    { triple := "x86_64-unknown-linux-gnu"
      layout := "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
      wbits := 64, big := false, registerCount := 16
      registerNamen :=
        ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
          "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
      page := ⟨4, [9, 9, 9, 9], [4096, 2097152, 1073741824], 3, true, true, true⟩
      virtualBits := 48, physicalBits := 52, pageShift := 12
      controller := ⟨256, 256, [.maskierbar, .nichtMaskierbar, .maschinenpruefung]⟩
      interruptCount := 256
      coreStart := ⟨.ipi, ⟨16, .maschine, .aus⟩⟩
      arrival := ⟨16, .maschine, .aus⟩
      imageFormats := [elfBild, uefiBild, bootSektorBild, flashBild] }
  | .aarch64 =>
    { triple := "aarch64-unknown-linux-gnu"
      layout := "e-m:e-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128"
      wbits := 64, big := false, registerCount := 31
      registerNamen := standardRegisterNamen 31
      page := ⟨4, [9, 9, 9, 9], [4096, 2097152, 1073741824], 3, false, true, false⟩
      virtualBits := 48, physicalBits := 48, pageShift := 12
      controller := ⟨1020, 256, [.maskierbar]⟩
      interruptCount := 1020
      coreStart := ⟨.firmwareAnfrage "psci" 0xC4000003, ⟨64, .maschine, .aus⟩⟩
      arrival := ⟨64, .maschine, .aus⟩
      imageFormats := [elfBild, uefiBild, flashBild] }
  | .riscv64 =>
    { triple := "riscv64-unknown-linux-gnu"
      layout := "e-m:e-p:64:64-i64:64-i128:128-n32:64-S128"
      wbits := 64, big := false, registerCount := 32
      registerNamen := standardRegisterNamen 32
      page := ⟨3, [9, 9, 9], [4096, 2097152, 1073741824], 3, false, false, false⟩
      virtualBits := 39, physicalBits := 56, pageShift := 12
      controller := ⟨2048, 256, [.maskierbar]⟩
      interruptCount := 2048
      coreStart := ⟨.firmwareAnfrage "sbi" 0, ⟨64, .maschine, .aus⟩⟩
      arrival := ⟨64, .maschine, .aus⟩
      imageFormats := [elfBild, flashBild] }

/-- Width of the dedicated port address space where the platform has one. -/
def Plattform.portAddressBits : Plattform → Option Nat
  | .x86_64 => some 16
  | .aarch64 | .riscv64 => none

def ZielDaten.seitengranule (z : ZielDaten) : Nat := 2 ^ z.pageShift

def ZielDaten.gut (z : ZielDaten) : Prop :=
  z.wbits = 64 ∧ z.big = false ∧ 0 < z.registerCount ∧
  z.registerNamen.length = z.registerCount ∧
  0 < z.pageShift ∧ z.pageShift < z.virtualBits ∧ z.virtualBits ≤ z.wbits ∧
  z.pageShift < z.physicalBits ∧ z.physicalBits ≤ z.wbits ∧
  z.page.stufen = z.page.bitsProStufe.length ∧
  z.page.bitsProStufe.sum + z.pageShift = z.virtualBits ∧
  z.seitengranule ∈ z.page.seitengroessen ∧
  0 < z.page.rechteBits ∧
  z.controller.vektoren = z.interruptCount ∧
  0 < z.interruptCount ∧ 0 < z.controller.prioritaetsStufen ∧
  elfBild ∈ z.imageFormats ∧
  z.coreStart.startZustand = z.arrival ∧
  z.arrival.gut

theorem ziele_gut (p : Plattform) : p.ziel.gut := by
  cases p
  · simp only [ZielDaten.gut, Plattform.ziel, AnkunftDaten.gut, ZielDaten.seitengranule,
      elfBild, standardRegisterNamen, Nat.reducePow]
    refine ⟨(by first | exact True.intro | rfl | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Or.inl True.intro | exact Or.inr (Or.inl True.intro) | exact Or.inr (Or.inr True.intro)), (by first | exact True.intro | rfl | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Or.inl True.intro | exact Or.inr (Or.inl True.intro) | exact Or.inr (Or.inr True.intro)), by omega, (by first | exact True.intro | rfl | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Or.inl True.intro | exact Or.inr (Or.inl True.intro) | exact Or.inr (Or.inr True.intro)), by omega, by omega, by omega, by omega,
      by omega, (by first | exact True.intro | rfl | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Or.inl True.intro | exact Or.inr (Or.inl True.intro) | exact Or.inr (Or.inr True.intro)), (by first | exact True.intro | rfl | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Or.inl True.intro | exact Or.inr (Or.inl True.intro) | exact Or.inr (Or.inr True.intro)), List.mem_cons_self, by omega, (by first | exact True.intro | rfl | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Or.inl True.intro | exact Or.inr (Or.inl True.intro) | exact Or.inr (Or.inr True.intro)), by omega, by omega,
      List.Mem.head _, (by first | exact True.intro | rfl | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Or.inl True.intro | exact Or.inr (Or.inl True.intro) | exact Or.inr (Or.inr True.intro)), (by first | exact True.intro | rfl | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Or.inl True.intro | exact Or.inr (Or.inl True.intro) | exact Or.inr (Or.inr True.intro))⟩
  · simp only [ZielDaten.gut, Plattform.ziel, AnkunftDaten.gut, ZielDaten.seitengranule,
      elfBild, standardRegisterNamen, List.length_map, List.length_range, Nat.reducePow]
    refine ⟨(by first | exact True.intro | rfl | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Or.inl True.intro | exact Or.inr (Or.inl True.intro) | exact Or.inr (Or.inr True.intro)), (by first | exact True.intro | rfl | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Or.inl True.intro | exact Or.inr (Or.inl True.intro) | exact Or.inr (Or.inr True.intro)), by omega, (by first | exact True.intro | rfl | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Or.inl True.intro | exact Or.inr (Or.inl True.intro) | exact Or.inr (Or.inr True.intro)), by omega, by omega, by omega, by omega,
      by omega, (by first | exact True.intro | rfl | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Or.inl True.intro | exact Or.inr (Or.inl True.intro) | exact Or.inr (Or.inr True.intro)), (by first | exact True.intro | rfl | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Or.inl True.intro | exact Or.inr (Or.inl True.intro) | exact Or.inr (Or.inr True.intro)), List.mem_cons_self, by omega, (by first | exact True.intro | rfl | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Or.inl True.intro | exact Or.inr (Or.inl True.intro) | exact Or.inr (Or.inr True.intro)), by omega, by omega,
      List.Mem.head _, (by first | exact True.intro | rfl | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Or.inl True.intro | exact Or.inr (Or.inl True.intro) | exact Or.inr (Or.inr True.intro)), (by first | exact True.intro | rfl | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Or.inl True.intro | exact Or.inr (Or.inl True.intro) | exact Or.inr (Or.inr True.intro))⟩
  · simp only [ZielDaten.gut, Plattform.ziel, AnkunftDaten.gut, ZielDaten.seitengranule,
      elfBild, standardRegisterNamen, List.length_map, List.length_range, Nat.reducePow]
    refine ⟨(by first | exact True.intro | rfl | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Or.inl True.intro | exact Or.inr (Or.inl True.intro) | exact Or.inr (Or.inr True.intro)), (by first | exact True.intro | rfl | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Or.inl True.intro | exact Or.inr (Or.inl True.intro) | exact Or.inr (Or.inr True.intro)), by omega, (by first | exact True.intro | rfl | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Or.inl True.intro | exact Or.inr (Or.inl True.intro) | exact Or.inr (Or.inr True.intro)), by omega, by omega, by omega, by omega,
      by omega, (by first | exact True.intro | rfl | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Or.inl True.intro | exact Or.inr (Or.inl True.intro) | exact Or.inr (Or.inr True.intro)), (by first | exact True.intro | rfl | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Or.inl True.intro | exact Or.inr (Or.inl True.intro) | exact Or.inr (Or.inr True.intro)), List.mem_cons_self, by omega, (by first | exact True.intro | rfl | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Or.inl True.intro | exact Or.inr (Or.inl True.intro) | exact Or.inr (Or.inr True.intro)), by omega, by omega,
      List.Mem.head _, (by first | exact True.intro | rfl | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Or.inl True.intro | exact Or.inr (Or.inl True.intro) | exact Or.inr (Or.inr True.intro)), (by first | exact True.intro | rfl | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Or.inl True.intro | exact Or.inr (Or.inl True.intro) | exact Or.inr (Or.inr True.intro))⟩

/-- Every row loads the executable format. -/
theorem ziele_elf (p : Plattform) : elfBild ∈ p.ziel.imageFormats := by
  cases p <;> simp only [Plattform.ziel] <;> exact List.Mem.head _

/-- The x86 row arrives in the 16-bit machine state with translation off: the same
    parameters the execution layer declares for its neutral 16-bit arrival. -/
def AnkunftBeschreibungAussage : Prop :=
  Plattform.x86_64.ziel.arrival = ⟨16, .maschine, .aus⟩ ∧
  Plattform.aarch64.ziel.arrival = ⟨64, .maschine, .aus⟩ ∧
  Plattform.riscv64.ziel.arrival = ⟨64, .maschine, .aus⟩ ∧
  ∀ d : AnkunftDaten, d.breite = 12 → ¬ d.gut

theorem ankunftBeschreibung : AnkunftBeschreibungAussage := by
  refine ⟨rfl, rfl, rfl, fun d h => ?_⟩
  simp only [AnkunftDaten.gut, h]
  decide

/-- The premises of the arrival description hold jointly on the x86 row: its
    arrival state is wellformed, 16-bit wide, with translation off. -/
theorem ankunftBeschreibung_erfuellbar :
    ∃ d : AnkunftDaten, d.gut ∧ d.breite = 16 ∧ d.uebersetzung = .aus :=
  ⟨Plattform.x86_64.ziel.arrival, Or.inl rfl, rfl, rfl⟩

/-- Every row starts its secondary cores in its own arrival state. -/
theorem kernstartStartZustand (p : Plattform) :
    p.ziel.coreStart.startZustand = p.ziel.arrival := by
  cases p <;> rfl

/-- The shape of each page-table row: levels, index bits and page sizes. -/
theorem seitenGestalt (p : Plattform) :
    p.ziel.page.stufen = p.ziel.page.bitsProStufe.length ∧
    p.ziel.page.bitsProStufe.sum + p.ziel.pageShift = p.ziel.virtualBits := by
  cases p <;> simp only [Plattform.ziel] <;> exact ⟨rfl, rfl⟩

/-- Neutral entry mechanism of one row: the command form that traps from the
    unprivileged caller into the kernel, with the privilege change it performs.
    Argument and result registers live in `SystemAbi`. A new architecture is a
    new row of this data, never a new constructor; the former instruction names
    remain nowhere. -/
structure EintrittMechanismus where
  befehlsForm : Nat
  quellPrivileg : AnkunftPrivileg
  zielPrivileg : AnkunftPrivileg
  deriving DecidableEq, Repr

/-- Register indices of the Linux register convention. The service number is separate from arguments. -/
structure SystemAbi where
  number : Nat
  arguments : List Nat
  result : Nat
  eintritt : EintrittMechanismus
  deriving DecidableEq, Repr

def Plattform.systemAbi : Plattform → SystemAbi
  | .x86_64 => ⟨0, [7, 6, 2, 10, 8, 9], 0, ⟨0, .benutzer, .kern⟩⟩
  | .aarch64 => ⟨8, [0, 1, 2, 3, 4, 5], 0, ⟨1, .benutzer, .kern⟩⟩
  | .riscv64 => ⟨17, [10, 11, 12, 13, 14, 15], 10, ⟨2, .benutzer, .kern⟩⟩

def SystemAbi.gut (abi : SystemAbi) (z : ZielDaten) : Prop :=
  abi.arguments.Nodup ∧ abi.number ∉ abi.arguments ∧
  abi.number < z.registerCount ∧ abi.result < z.registerCount ∧
  ∀ r ∈ abi.arguments, r < z.registerCount

theorem systemAbi_gut (p : Plattform) : p.systemAbi.gut p.ziel := by
  cases p <;>
    simp only [SystemAbi.gut, Plattform.systemAbi, Plattform.ziel, List.forall_mem_cons] <;>
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, Nat.reduceEqDiff,
      false_or, not_false_eq_true, false_imp_iff, imp_true_iff, true_and, and_true] <;>
    (repeat' apply And.intro) <;> omega

/-- The entry mechanism of each row: the x86 row traps with command form 0, the
    AArch64 row with form 1, the RISC-V row with form 2, every one from the
    unprivileged caller into the kernel. The forms are pairwise distinct, as the
    former instruction names were. -/
def SystemEintrittAussage : Prop :=
  Plattform.x86_64.systemAbi.eintritt = ⟨0, .benutzer, .kern⟩ ∧
  Plattform.aarch64.systemAbi.eintritt = ⟨1, .benutzer, .kern⟩ ∧
  Plattform.riscv64.systemAbi.eintritt = ⟨2, .benutzer, .kern⟩ ∧
  Plattform.x86_64.systemAbi.eintritt.befehlsForm ≠
    Plattform.aarch64.systemAbi.eintritt.befehlsForm ∧
  Plattform.x86_64.systemAbi.eintritt.befehlsForm ≠
    Plattform.riscv64.systemAbi.eintritt.befehlsForm ∧
  Plattform.aarch64.systemAbi.eintritt.befehlsForm ≠
    Plattform.riscv64.systemAbi.eintritt.befehlsForm

theorem systemEintritt : SystemEintrittAussage := by
  refine ⟨rfl, rfl, rfl, by decide, by decide, by decide⟩

/-- The premises of the entry description hold jointly on the x86 row: its
    register convention is wellformed and its mechanism traps with form 0. -/
theorem systemEintritt_erfuellbar :
    ∃ abi : SystemAbi, abi.gut Plattform.x86_64.ziel ∧ abi.eintritt = ⟨0, .benutzer, .kern⟩ :=
  ⟨Plattform.x86_64.systemAbi, systemAbi_gut _, rfl⟩

end Gabbro.Core.Katalog
