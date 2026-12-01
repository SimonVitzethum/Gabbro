module

public import Core.Ast.LowLevel.Syntax
public import Core.Katalog.VirtUnit

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog

/-- Memory and address-space management forms (§4.2–4.3): region partition and
    merge, space creation, mapping, protection, revocation, shootdown and
    activation. A separate sub-category of the low-level tree so device and
    register forms can grow beside it without touching these constructors. -/
inductive MemForm where
  | splitAt
  | splitPages
  | merge
  | newSpace
  | mapSpace
  | protectSpace
  | unmapSpace
  | flushSpace
  | activateSpace
  | newGuestSpace
  | vmNew
  | vmVcpu
  | newIoSpace
  | ioGroupOf
  | attachIoGroup
  | dmaFaultEntry
  | regionAt
  | deviceAt
  | unmapIoSpace
  | flushIoSpace
  deriving DecidableEq

/-- Low-level memory-management leaves of the reference AST. Region operands
    resolve through the region names of the arrival contract, spaces through a
    separate space scope, and the revocation token of `flush` through the
    token scope; the enclosing statement layer keeps the token scope and the
    frame's token bindings in the same order. -/
inductive MemTree : MemForm → Type where
  /-- `r.split_at(a)`: partition the held region `r` at the address `a`. -/
  | splitAt (region : Identifier) (point : Nat) : MemTree .splitAt
  /-- `r.split_pages(n)`: split the first `n` pages off the held region `r`. -/
  | splitPages (region : Identifier) (pages : Nat) : MemTree .splitPages
  /-- `merge(r1, r2)`: join two adjacent held regions into one. -/
  | merge (first second : Identifier) : MemTree .merge
  /-- `space.new(tables)`: create an address space from the owned table region. -/
  | newSpace (tables : Identifier) : MemTree .newSpace
  /-- `map(s, virt, frames, kind, rights { … }) else full`: install the mapping. -/
  | mapSpace (space : Identifier) (virt : Nat) (frames : Identifier)
      (rights : List Speicherdienst) (kind : MemoryKind := .normal) : MemTree .mapSpace
  /-- `protect(s, virt, n, rights { … })`: narrow the rights of mapped pages. -/
  | protectSpace (space : Identifier) (virt : Nat) (pages : Nat)
      (rights : List Speicherdienst) : MemTree .protectSpace
  /-- `unmap(s, virt, n)`: clear the entries and take the revocation token. -/
  | unmapSpace (space : Identifier) (virt : Nat) (pages : Nat) : MemTree .unmapSpace
  /-- `flush(name)`: invalidate stale translations and return the frames. -/
  | flushSpace (name : Identifier) : MemTree .flushSpace
  /-- `activate(s)`: install the well-formed space on this core. -/
  | activateSpace (space : Identifier) : MemTree .activateSpace
  /-- `space.new_guest(tables)`: reserve owned tables for a guest-physical space. -/
  | newGuestSpace (tables : Identifier) : MemTree .newGuestSpace
  /-- `vm.new(space, intercept { … }) else unsupported`. -/
  | vmNew (space : Identifier) (clauses : List VirtInterceptClause) : MemTree .vmNew
  /-- `v.vcpu(i, entry_pc = pc, width = bits)`. -/
  | vmVcpu (vm : Identifier) (id pc width : Nat) : MemTree .vmVcpu
  /-- `io.space.new(tables)`: reserve owned tables for device translation. -/
  | newIoSpace (tables : Identifier) : MemTree .newIoSpace
  | ioGroupOf (device handler : Identifier) : MemTree .ioGroupOf
  | attachIoGroup (group space : Identifier) (ats : Option Bool := none) : MemTree .attachIoGroup
  | dmaFaultEntry (parameter : Identifier) : MemTree .dmaFaultEntry
  /-- `r.at(a, n) else outside`: select the sub-span `[a, a+n)` of the held region `r`.
      `address` and `length` name integer locals whose runtime values are read. -/
  | regionAt (region : Identifier) (address length outside : Identifier) : MemTree .regionAt
  /-- `device at a len n as L in io else not_owned`: split the computed span from the device
      space `io` and hand it out as a device value with register layout `L`. -/
  | deviceAt (space address length layout handler : Identifier) : MemTree .deviceAt
  /-- `unmap(ds, virt, n)` on a DMA space: clear the entries and take the revocation token. -/
  | unmapIoSpace (domain : Identifier) (virt pages : Nat) : MemTree .unmapIoSpace
  /-- `flush(name)` on a DMA space: complete the IOTLB invalidation and return the frames. -/
  | flushIoSpace (name : Identifier) : MemTree .flushIoSpace

def ioAtsPrint : Option Bool → List PrintedToken
  | none => []
  | some false => [lowWord 'a' "ts", lowWord 'o' "ff"]
  | some true => [lowWord 'a' "ts", lowWord 'o' "n"]

def vmVcpuPrint (vm : Identifier) (id pc width : Nat) : List PrintedToken :=
  [vm.print, printDot, lowWord 'v' "cpu", printOpen, printInteger id, printComma,
    lowWord 'e' "ntry_pc", printAssignment, printInteger pc, printComma,
    lowWord 'w' "idth", printAssignment, printInteger width, printClose]

def virtClausePrint : VirtInterceptClause → List PrintedToken
  | .ports first limit =>
    [lowWord 'p' "orts", printInteger first, printSliceRange, printInteger limit]
  | .systemRegisters => [lowWord 's' "ystem_registers", lowWord 'a' "ll"]
  | .halt => [lowWord 'h' "alt"]
  | .hypercall => [lowWord 'h' "ypercall"]

def virtClausesPrint : List VirtInterceptClause → List PrintedToken
  | [] => []
  | [clause] => virtClausePrint clause
  | clause :: next :: rest => virtClausePrint clause ++ printComma :: virtClausesPrint (next :: rest)

def vmNewPrint (space : Identifier) (clauses : List VirtInterceptClause) : List PrintedToken :=
  [lowWord 'v' "m", printDot, lowWord 'n' "ew", printOpen, space.print, printComma,
    lowWord 'i' "ntercept", printOpenBrace] ++ virtClausesPrint clauses ++
    [printCloseBrace, printClose, lowWord 'e' "lse", lowWord 'u' "nsupported"]

def rightsToken : Speicherdienst → Token
  | .read => keyword "read"
  | .write => keyword "write"
  | .execute => keyword "execute"

def rightsTokens (rights : List Speicherdienst) : List Token :=
  (rights.map rightsToken).intersperse comma

def rightsPrint : Speicherdienst → PrintedToken
  | .read => lowWord 'r' "ead"
  | .write => lowWord 'w' "rite"
  | .execute => lowWord 'e' "xecute"

def rightsPrints (rights : List Speicherdienst) : List PrintedToken :=
  ((rights.map rightsPrint).intersperse printComma)

def memoryKindPrint : MemoryKind → PrintedToken
  | .normal => lowWord 'n' "ormal"
  | .uncached => lowWord 'u' "ncached"
  | .device => lowWord 'd' "evice"
  | .writeCombining => lowWord 'w' "rite_combining"

def MemTree.printPieces : MemTree form → List PrintedToken
  | .splitAt region point =>
      [region.print, printDot, lowWord 's' "plit_at", printOpen, printInteger point, printClose]
  | .splitPages region pages =>
      [region.print, printDot, lowWord 's' "plit_pages", printOpen, printInteger pages, printClose]
  | .merge first second =>
      [lowWord 'm' "erge", printOpen, first.print, printComma, second.print, printClose]
  | .newSpace tables =>
      [lowWord 's' "pace", printDot, lowWord 'n' "ew", printOpen, tables.print, printClose]
  | .mapSpace space virt frames rights kind =>
      [lowWord 'm' "ap", printOpen, space.print, printComma, printInteger virt, printComma,
        frames.print, printComma, memoryKindPrint kind, printComma,
        lowWord 'r' "ights", printOpenBrace] ++ rightsPrints rights ++
        [printCloseBrace, printClose, lowWord 'e' "lse", lowWord 'f' "ull"]
  | .protectSpace space virt pages rights =>
      [lowWord 'p' "rotect", printOpen, space.print, printComma, printInteger virt, printComma,
        printInteger pages, printComma, lowWord 'r' "ights", printOpenBrace] ++
        rightsPrints rights ++ [printCloseBrace, printClose]
  | .unmapSpace space virt pages =>
      [lowWord 'u' "nmap", printOpen, space.print, printComma, printInteger virt, printComma,
        printInteger pages, printClose]
  | .flushSpace name => [lowWord 'f' "lush", printOpen, name.print, printClose]
  | .activateSpace space => [lowWord 'a' "ctivate", printOpen, space.print, printClose]
  | .newGuestSpace tables =>
      [lowWord 's' "pace", printDot, lowWord 'n' "ew_guest", printOpen, tables.print, printClose]
  | .vmNew space clauses => vmNewPrint space clauses
  | .vmVcpu vm id pc width => vmVcpuPrint vm id pc width
  | .newIoSpace tables =>
      [lowWord 'i' "o", printDot, lowWord 's' "pace", printDot, lowWord 'n' "ew",
        printOpen, tables.print, printClose]
  | .ioGroupOf device handler =>
      [lowWord 'i' "o", printDot, lowWord 'g' "roup_of", printOpen, device.print, printClose,
        lowWord 'e' "lse", handler.print]
  | .attachIoGroup group space ats =>
      [lowWord 'a' "ttach", lowWord 'g' "roup", group.print, lowWord 't' "o", space.print] ++
        ioAtsPrint ats
  | .dmaFaultEntry parameter =>
      [lowWord 'e' "ntry", lowWord 'd' "ma_fault", printOpen, parameter.print,
        printColon, lowWord 'd' "ma_fault_info", printClose]
  | .regionAt region address length outside =>
      [region.print, printDot, lowWord 'a' "t", printOpen, address.print, printComma,
        length.print, printClose, lowWord 'e' "lse", outside.print]
  | .deviceAt space address length layout handler =>
      [lowWord 'd' "evice", lowWord 'a' "t", address.print, lowWord 'l' "en", length.print,
        lowWord 'a' "s", layout.print, lowWord 'i' "n", space.print, lowWord 'e' "lse", handler.print]
  | .unmapIoSpace domain virt pages =>
      [lowWord 'u' "nmap", printOpen, domain.print, printComma, printInteger virt, printComma,
        printInteger pages, printClose]
  | .flushIoSpace name => [lowWord 'f' "lush", printOpen, name.print, printClose]

/-- Exact productions over canonical tokens. Numbers use the decimal token and
    rights use the closed read/write/execute vocabulary. -/
def MemTree.production : MemTree form → List Token → Prop
  | .splitAt region point => fun tokens =>
      tokens = [.word region.val, dot, keyword "split_at", openParen, .natural point, closeParen]
  | .splitPages region pages => fun tokens =>
      tokens = [.word region.val, dot, keyword "split_pages", openParen, .natural pages, closeParen]
  | .merge first second => fun tokens =>
      tokens = [keyword "merge", openParen, .word first.val, comma, .word second.val, closeParen]
  | .newSpace tables => fun tokens =>
      tokens = [keyword "space", dot, keyword "new", openParen, .word tables.val, closeParen]
  | .mapSpace space virt frames rights kind => fun tokens =>
      tokens = [keyword "map", openParen, .word space.val, comma, .natural virt, comma,
        .word frames.val, comma, (memoryKindPrint kind).value, comma,
        keyword "rights", openBrace] ++ rightsTokens rights ++
        [closeBrace, closeParen, keyword "else", keyword "full"]
  | .protectSpace space virt pages rights => fun tokens =>
      tokens = [keyword "protect", openParen, .word space.val, comma, .natural virt, comma,
        .natural pages, comma, keyword "rights", openBrace] ++ rightsTokens rights ++
        [closeBrace, closeParen]
  | .unmapSpace space virt pages => fun tokens =>
      tokens = [keyword "unmap", openParen, .word space.val, comma, .natural virt, comma,
        .natural pages, closeParen]
  | .flushSpace name => fun tokens =>
      tokens = [keyword "flush", openParen, .word name.val, closeParen]
  | .activateSpace space => fun tokens =>
      tokens = [keyword "activate", openParen, .word space.val, closeParen]
  | .newGuestSpace tables => fun tokens =>
      tokens = [keyword "space", dot, keyword "new_guest", openParen, .word tables.val, closeParen]
  | .vmNew space clauses => fun tokens => tokens = (vmNewPrint space clauses).map PrintedToken.value
  | .vmVcpu vm id pc width => fun tokens => tokens = (vmVcpuPrint vm id pc width).map PrintedToken.value
  | .newIoSpace tables => fun tokens =>
      tokens = [keyword "io", dot, keyword "space", dot, keyword "new", openParen,
        .word tables.val, closeParen]
  | .ioGroupOf device handler => fun tokens =>
      tokens = [keyword "io", dot, keyword "group_of", openParen, .word device.val, closeParen,
        keyword "else", .word handler.val]
  | .attachIoGroup group space ats => fun tokens =>
      tokens = [keyword "attach", keyword "group", .word group.val, keyword "to", .word space.val] ++
        (ioAtsPrint ats).map PrintedToken.value
  | .dmaFaultEntry parameter => fun tokens =>
      tokens = [keyword "entry", keyword "dma_fault", openParen, .word parameter.val,
        colon, keyword "dma_fault_info", closeParen]
  | .regionAt region address length outside => fun tokens =>
      tokens = [.word region.val, dot, keyword "at", openParen, .word address.val, comma,
        .word length.val, closeParen, keyword "else", .word outside.val]
  | .deviceAt space address length layout handler => fun tokens =>
      tokens = [keyword "device", keyword "at", .word address.val, keyword "len",
        .word length.val, keyword "as", .word layout.val, keyword "in", .word space.val,
        keyword "else", .word handler.val]
  | .unmapIoSpace domain virt pages => fun tokens =>
      tokens = [keyword "unmap", openParen, .word domain.val, comma, .natural virt, comma,
        .natural pages, closeParen]
  | .flushIoSpace name => fun tokens =>
      tokens = [keyword "flush", openParen, .word name.val, closeParen]

def MemParse (text : RawText) (tree : MemTree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (tree : MemTree form) => tree.production tokens)) text tree

def MemTree.print (tree : MemTree form) : RawText := PrintedToken.render tree.printPieces

end Gabbro.Core.Ast.LowLevel
