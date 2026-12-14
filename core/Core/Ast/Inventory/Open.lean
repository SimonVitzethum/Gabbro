module

public import Core.Ast.Inventory.All

/-
  Open forms of the source inventory. Generated from the five inventory modules;
  a form is open when no constructor of `core/` realises it. Grammar nonterminals
  (`syntax.*`) are productions, not language forms, and are not listed here.

  Method: every inventory entry is compared with the constructors of
  `Core.Ast.Tree` (Expr, Stmt, Decl, WrittenType), `Core.Ast.Ty`, and the
  `Core.Ast.LowLevel` trees (Tree, MemTree, ExecTree, DeviceSyntax). Entries are
  grouped by what blocks them:

  * `immediate`   - a constructor of an existing inductive can be added now;
  * `substrate`  - table/pointer access (`&T`, `p->f`, `p[i]`, table slots): waits for
                 the table substrate of the other agent, do not create here;
  * `level`    - `secret`/`public`/`release` levels: waits for the level design;
  * `draft`  - async/await/join/Executor, probability (M9P), persistence (M9), fault protection (B32), accelerators (L19), B34–B41, U2, F1–F7,
                 predicates, contracts and declaration families: waits for a design.

  Counts over the 602 distinct inventory keys: 205 productions, 196 open
  (29 immediate, 9 substrate, 1 level, 157 draft). Several surface entries remain
  open although they also appear among the implemented forms.
  No form here has a grammar or parser production in `grammatik/`; enabling a
  form adds its spelling, meaning and duties in separate modules.
-/

@[expose] public section

namespace Gabbro.Core.Inventory

/-- Why a form is still open. -/
inductive OpenCategory where
  | immediate | substrate | level | draft

/-- An inventory key with the inductive it belongs to and its blocker. -/
structure OpenForm where
  key : String
  name : String
  target : String
  category : OpenCategory
  reason : String

/-- 29 entries. -/
def openImmediate : List OpenForm :=
  [
    ⟨"surface.SExpr.float", "Float", "Expr", .immediate, "A floating-point literal, retaining its spelling."⟩,
    ⟨"surface.SExpr.call", "Call", "Expr", .immediate, "A call to a named function, constructor or builtin with ordered arguments."⟩,
    ⟨"surface.SExpr.built", "Built", "Expr", .immediate, "A built-in operation selected by its source head."⟩,
    ⟨"surface.SExpr.old", "Old", "Expr", .immediate, "Refer to an expression's value at entry to a contract."⟩,
    ⟨"surface.SExpr.ext", "Ext", "Expr", .immediate, "Extended forms, including ordered arrays (layout at `XKind`). The token printer spells them separate"⟩,
    ⟨"surface.SEnde.leave", "Leave", "Stmt", .immediate, "Leave the labelled enclosing traversal."⟩,
    ⟨"surface.SEnde.next", "Next", "Stmt", .immediate, "Continue at the labelled enclosing traversal."⟩,
    ⟨"surface.SAnw.bindElse", "BindElse", "Stmt", .immediate, "Bind a fallible expression on success or run its reason handler."⟩,
    ⟨"surface.SAnw.bindLib", "BindLib", "Stmt", .immediate, "Bind the result of a library translator call."⟩,
    ⟨"surface.SAnw.shift", "Shift", "Stmt", .immediate, "Transition a place from a named state to another named state."⟩,
    ⟨"surface.SAnw.lcall", "Lcall", "Stmt", .immediate, "Call a library translator in statement position."⟩,
    ⟨"surface.SAnw.each", "Each", "Stmt", .immediate, "`traverse b [of e] over KIND of S by MODE [decreases …] [touches …] [invariant p] { … }`: binder, `o"⟩,
    ⟨"surface.SAnw.waive", "Waive", "Stmt", .immediate, "An assertion-check block with a list of named checks."⟩,
    ⟨"surface.SAnw.locks", "Locks", "Stmt", .immediate, "Execute a block holding the written lock, optionally shared."⟩,
    ⟨"surface.SAnw.watch", "Watch", "Stmt", .immediate, "Execute an observes block over a named group."⟩,
    ⟨"surface.SAnw.leave", "Leave", "Stmt", .immediate, "Leave the indicated traversal."⟩,
    ⟨"surface.SAnw.next", "Next", "Stmt", .immediate, "Continue the indicated traversal."⟩,
    ⟨"surface.SAnw.step", "Step", "Stmt", .immediate, "Advance a named progress stage to its successor."⟩,
    ⟨"surface.SAnw.alloc", "Alloc", "Stmt", .immediate, "Allocate in an arena with an optional failure block."⟩,
    ⟨"surface.SAnw.reset", "Reset", "Stmt", .immediate, "`reset A [at i count n];`"⟩,
    ⟨"surface.SAnw.grow", "Grow", "Stmt", .immediate, "`grow A by e else { … };`"⟩,
    ⟨"surface.SAnw.free", "Free", "Stmt", .immediate, "`free A[i];`"⟩,
    ⟨"surface.SAnw.child", "Child", "Stmt", .immediate, "`child { … }`"⟩,
    ⟨"surface.SAnw.start", "Start", "Stmt", .immediate, "`start { f, g };`"⟩,
    ⟨"surface.SAnw.bindQ", "BindQ", "Stmt", .immediate, "`let [mut] x [: T] = f(args) ?;` -- the reason propagation of §4.3: the call must carry a reason cha"⟩,
    ⟨"surface.SAnw.callQ", "CallQ", "Stmt", .immediate, "`f(args) ?;` -- `?` in statement position: the call's value is discarded, its reason re-raised."⟩,
    ⟨"surface.SAnw.callElse", "CallElse", "Stmt", .immediate, "Fallible foreign statement call; an empty reason name discards the reason."⟩,
    ⟨"surface.SAnw.retires", "Retires", "Stmt", .immediate, "`retires m;`: consume the held linear mark, without a runtime value."⟩,
    ⟨"surface.SAnw.callIndElse", "CallIndElse", "Stmt", .immediate, "Fallible statement call through a parenthesized function-pointer expression."⟩,
  ]
/-- 9 entries. -/
def openSubstrate : List OpenForm :=
  [
    ⟨"surface.SExpr.arrow", "Arrow", "Expr", .substrate, "Reach a field through a pointer place."⟩,
    ⟨"surface.SExpr.fnref", "Fnref", "Expr", .substrate, "Take a named function or carrier reference with the ampersand form."⟩,
    ⟨"surface.SAnw.allocVon", "AllocFrom", "Stmt", .substrate, "`let [mut] x [: T] = alloc T;` -- the call of the provider of the open table `T` (`table T from p`)."⟩,
    ⟨"surface.STabTeil.tConst", "TConst", "Ast", .substrate, "A named typed table constant."⟩,
    ⟨"surface.STabTeil.tSlot", "TSlot", "Ast", .substrate, "The slot layout of the table."⟩,
    ⟨"surface.STabTeil.tInv", "TInv", "Ast", .substrate, "An invariant of the table's slots."⟩,
    ⟨"surface.STabTeil.tOps", "TOps", "Ast", .substrate, "The declared operations of the table."⟩,
    ⟨"surface.STabTeil.tTree", "TTree", "Ast", .substrate, "The parent-child field associations of a tree."⟩,
    ⟨"surface.STabTeil.tBusy", "TBusy", "Ast", .substrate, "The field marking a slot busy."⟩
  ]
/-- 1 entries. -/
def openLevel : List OpenForm :=
  [
    ⟨"surface.SAnw.emit", "Emit", "Stmt", .level, "Assign an atomic value with a written publication payload."⟩
  ]
/-- 157 entries. -/
def openDraft : List OpenForm :=
  [
    ⟨"surface.XKind.all", "All", "Predicate (new)", .draft, "Universal quantification over the named domain."⟩,
    ⟨"surface.XKind.any", "Any", "Predicate (new)", .draft, "Existential quantification over the named domain."⟩,
    ⟨"surface.XKind.count", "Count", "Predicate (new)", .draft, "Count domain elements satisfying a predicate."⟩,
    ⟨"surface.XKind.mem", "Mem", "Predicate (new)", .draft, "Membership in a finite domain."⟩,
    ⟨"surface.XKind.reach", "Reach", "Predicate (new)", .draft, "Reachability through the indicated name of a link field."⟩,
    ⟨"surface.XKind.imp", "Imp", "Predicate (new)", .draft, "Implication from the first predicate to the second."⟩,
    ⟨"surface.XKind.text", "Text", "Predicate (new)", .draft, "A string literal, with its exact contents."⟩,
    ⟨"surface.XKind.call", "Call", "Predicate (new)", .draft, "A call through a place, followed by its argument expressions."⟩,
    ⟨"surface.XKind.label", "Label", "Predicate (new)", .draft, "One labelled call argument: `names = [label]`, `subs = [value]`."⟩,
    ⟨"surface.XKind.dyn", "Dyn", "Predicate (new)", .draft, "Producer: names = [spec], subs = [payload]."⟩,
    ⟨"surface.XKind.instantiate", "Instantiate", "Predicate (new)", .draft, "Explicit instantiation: `names = callee :: argument spellings`, `subs = call arguments`. Argument sp"⟩,
    ⟨"surface.XKind.foldAdd", "FoldAdd", "Predicate (new)", .draft, "Folds: binder/domain names; domain operands, filter, value, optional empty value."⟩,
    ⟨"surface.XKind.foldMin", "FoldMin", "Predicate (new)", .draft, "A filtered minimum, with an optional result for an empty selection."⟩,
    ⟨"surface.XKind.foldMax", "FoldMax", "Predicate (new)", .draft, "A filtered maximum, with an optional result for an empty selection."⟩,
    ⟨"surface.XKind.foldAnd", "FoldAnd", "Predicate (new)", .draft, "A filtered conjunction over the named domain."⟩,
    ⟨"surface.XKind.foldOr", "FoldOr", "Predicate (new)", .draft, "A filtered disjunction over the named domain."⟩,
    ⟨"surface.XKind.array", "Array", "Predicate (new)", .draft, "Ordered array literal elements; names are empty."⟩,
    ⟨"surface.SExpr.why", "Why", "Expr", .draft, "A named reason case or an unresolved two-segment path."⟩,
    ⟨"surface.SAnw.genericCall", "GenericCall", "Stmt", .draft, "Explicit generic call statement, consumed before ordinary export."⟩,
    ⟨"surface.SKlausel.needs", "Needs", "Ast", .draft, "A precondition the caller establishes."⟩,
    ⟨"surface.SKlausel.gives", "Gives", "Ast", .draft, "A postcondition on normal return."⟩,
    ⟨"surface.SKlausel.keeps", "Keeps", "Ast", .draft, "The named values retained by the function."⟩,
    ⟨"surface.SKlausel.refs", "Refs", "Ast", .draft, "The named resources refined by the function."⟩,
    ⟨"surface.SKlausel.cost", "Cost", "Ast", .draft, "A bound on the cost of the function."⟩,
    ⟨"surface.SKlausel.drops", "Drops", "Ast", .draft, "The decreases expression for recursive calls."⟩,
    ⟨"surface.SKlausel.induc", "Induc", "Ast", .draft, "The written induction annotation."⟩,
    ⟨"surface.SKlausel.load", "Load", "Ast", .draft, "A list of written load bindings."⟩,
    ⟨"surface.SKlausel.part", "Part", "Ast", .draft, "A named placement section."⟩,
    ⟨"surface.SKlausel.arch", "Arch", "Ast", .draft, "An architecture constraint."⟩,
    ⟨"surface.SKlausel.moves", "Moves", "Ast", .draft, "A move clause for named authority and destination."⟩,
    ⟨"surface.SKlausel.quits", "Quits", "Ast", .draft, "The written exit clause."⟩,
    ⟨"surface.SKlausel.limit", "Limit", "Ast", .draft, "The written limit clause."⟩,
    ⟨"surface.SKlausel.effs", "Effs", "Ast", .draft, "The function's declared effects."⟩,
    ⟨"surface.SGenericParam.type", "Type", "Ast", .draft, "A type parameter with its declared specification bounds."⟩,
    ⟨"surface.SGenericParam.constant", "Constant", "Ast", .draft, "A compile-time parameter at a written type."⟩,
    ⟨"surface.SGenericParam.function", "Function", "Ast", .draft, "A static function parameter with its written type."⟩,
    ⟨"surface.SAdaptParam.alle", "All", "Ast", .draft, "Forward all source parameters."⟩,
    ⟨"surface.SAdaptParam.ohne", "Without", "Ast", .draft, "Exclude the named source parameter."⟩,
    ⟨"surface.SAdaptParam.neu", "New", "Ast", .draft, "Introduce a new parameter with a written type."⟩,
    ⟨"surface.SAdapt.mk", "Mk", "Ast", .draft, "The source adapter's target call, result binder, reason arm and prelude."⟩,
    ⟨"surface.SFeld.mk", "Mk", "Ast", .draft, "A typed field with its position, association and layout constraints."⟩,
    ⟨"surface.SRegFeld.mk", "Mk", "Decl (device/register)", .draft, "One register bit field: SYNTAX.md section 10 `registerField`."⟩,
    ⟨"surface.SReg.mk", "Mk", "Decl (device/register)", .draft, "A typed register with its address, access policy, fields and dependencies."⟩,
    ⟨"surface.STrans.mk", "Mk", "Decl (device/register)", .draft, "A state transition with its steps, precondition and effects."⟩,
    ⟨"surface.SGruppenInv.mk", "Mk", "Decl (device/register)", .draft, "A named table or group invariant with its predicate."⟩,
    ⟨"surface.SKonstWert.one", "One", "Ast", .draft, "A scalar initializer expression."⟩,
    ⟨"surface.SKonstWert.rows", "Rows", "Ast", .draft, "A nested list of initializer rows."⟩,
    ⟨"surface.SRegBind.binds", "Binds", "Decl (device/register)", .draft, "Bind a source carrier to a named machine register."⟩,
    ⟨"surface.SRegBind.reg", "Reg", "Decl (device/register)", .draft, "Name a register without a source binding."⟩,
    ⟨"surface.SBootSchritt.call", "Call", "Ast", .draft, "Call a named function with boot arguments."⟩,
    ⟨"surface.SBootSchritt.set", "Set", "Ast", .draft, "Set a named boot input to an expression."⟩,
    ⟨"surface.SEingang.mk", "Mk", "Ast", .draft, "The complete source entry signature and its dispatch and register binding."⟩,
    ⟨"surface.SCheck.mk", "Mk", "Ast", .draft, "A source check and its measurement clauses, refusal block and optional counterprobe."⟩,
    ⟨"surface.SHerkunft.core", "Core", "Ast", .draft, "Binding to a function in the verified image."⟩,
    ⟨"surface.SBind.mk", "Mk", "Ast", .draft, "A syscall binding with its register, stack, dirty-register and reason specifications."⟩,
    ⟨"surface.SWay.lit", "Lit", "Ast", .draft, "An inline gate binding with ABI, architecture and provenance."⟩,
    ⟨"surface.SWay.via", "Via", "Ast", .draft, "A gate binding selected through a named variable."⟩,
    ⟨"surface.SSyscall.mk", "Mk", "Ast", .draft, "A `syscall` gate: SYNTAX.md section 12.1 `syscalldecl`."⟩,
    ⟨"surface.SItemTief.modT", "ModT", "Decl", .draft, "A module path with its nested declarations."⟩,
    ⟨"surface.SItemTief.useT", "UseT", "Decl", .draft, "Import a named declaration or module path."⟩,
    ⟨"surface.SItemTief.typeT", "TypeT", "Decl", .draft, "Declare a named type with its modifiers, members, order and optional definition."⟩,
    ⟨"surface.SItemTief.globT", "GlobT", "Decl", .draft, "Declare a static value with mutability, type, initializer, alignment, section and sharing."⟩,
    ⟨"surface.SItemTief.protoT", "ProtoT", "Decl", .draft, "Declare a function signature ending in a semicolon."⟩,
    ⟨"surface.SItemTief.specT", "SpecT", "Decl", .draft, "Define a specification predicate using its signature and expression."⟩,
    ⟨"surface.SItemTief.formatT", "FormatT", "Decl", .draft, "Declare a data format with alignment, byte order and fields."⟩,
    ⟨"surface.SItemTief.arenaT", "ArenaT", "Decl", .draft, "Declare an arena with an extent, capacity, element type and optional backing place."⟩,
    ⟨"surface.SItemTief.whyT", "WhyT", "Decl", .draft, "Declare a reason family and its cases."⟩,
    ⟨"surface.SItemTief.stateT", "StateT", "Decl", .draft, "Declare the transitions of a carrier state protocol."⟩,
    ⟨"surface.SItemTief.devT", "DevT", "Decl", .draft, "Declare a device family with parameters, a space and register parts."⟩,
    ⟨"surface.SItemTief.checkT", "CheckT", "Decl", .draft, "Declare a check with its claim, measurements, gates and refusal block."⟩,
    ⟨"surface.SItemTief.atomT", "AtomT", "Decl", .draft, "Declare an atomic carrier with its type and optional publication metadata."⟩,
    ⟨"surface.SItemTief.lockT", "LockT", "Decl", .draft, "Declare a lock with parameters, rank, sharing and guard metadata."⟩,
    ⟨"surface.SItemTief.rcuT", "RcuT", "Decl", .draft, "Declare a read-copy-update family with optional bound."⟩,
    ⟨"surface.SItemTief.groupT", "GroupT", "Decl", .draft, "Group named carriers with invariants."⟩,
    ⟨"surface.SItemTief.concT", "ConcT", "Decl", .draft, "`concurrent { m::f, m::g(a, b) }`: each start's path and its arguments (none: a function without par"⟩,
    ⟨"surface.SItemTief.accT", "AccT", "Decl", .draft, "Declare a per-core accumulator with its operator and storage bounds."⟩,
    ⟨"surface.SItemTief.walkT", "WalkT", "Decl", .draft, "Declare a table walk with its descriptor, leaf predicate and invariants."⟩,
    ⟨"surface.SItemTief.entryT", "EntryT", "Decl", .draft, "Declare an entry with its architecture binding and dispatch list."⟩,
    ⟨"surface.SItemTief.bootT", "BootT", "Decl", .draft, "Declare a boot sequence with its architecture, steps and retained resources."⟩,
    ⟨"surface.SItemTief.callT", "CallT", "Decl", .draft, "Declare a syscall gate with its signature, ABI binding and clauses."⟩,
    ⟨"surface.SItemTief.varT", "VarT", "Decl", .draft, "`syscall V;`: a system call as a named variable (SYNTAX.md 12.3)."⟩,
    ⟨"surface.SItemTief.goalT", "GoalT", "Decl", .draft, "`target T;` (the selection) or `target T abi A arch X { V = … }` (the bindings)."⟩,
    ⟨"surface.SItemTief.transT", "TransT", "Decl", .draft, "Define a library translator with its signature and body."⟩,
    ⟨"surface.SItemTief.gateT", "GateT", "Decl", .draft, "Enable a nested item only in a test build."⟩,
    ⟨"surface.SItemTief.pubT", "PubT", "Decl", .draft, "`pub item`: the item crosses the boundary of its project (its name is visible to a dependent project"⟩,
    ⟨"surface.SItemTief.adaptT", "AdaptT", "Decl", .draft, "An adapter `fn g(adaptparams) [-> T] [or R] from f [=> a [else (e) block]] clauses [prelude] body` ("⟩,
    ⟨"surface.SItemTief.specGroupT", "SpecGroupT", "Decl", .draft, "Check model A: type and effect parameters, followed by abstract function heads."⟩,
    ⟨"surface.SItemTief.implGroupT", "ImplGroupT", "Decl", .draft, "A concrete type tuple, effect arguments and ordinary implementation functions."⟩,
    ⟨"surface.SItemTief.moduleTemplateT", "ModuleTemplateT", "Decl", .draft, "A parametric module template; instantiated before ordinary name resolution."⟩,
    ⟨"surface.SItemTief.moduleUseT", "ModuleUseT", "Decl", .draft, "A generative module application: each written alias owns fresh declarations."⟩,
    ⟨"surface.SLibraryCall.mk", "Mk", "Ast", .draft, "The written library and function paths, ordinary arguments and balanced region tokens."⟩,
    ⟨"surface.SBoundedHeader.whileLoop", "WhileLoop", "Ast", .draft, "A while condition, operation bound and exceeded-handler path."⟩,
    ⟨"surface.SBoundedHeader.forRange", "ForRange", "Ast", .draft, "A loop binder, lower and exclusive upper bound, and optional label."⟩,
    ⟨"surface.SFunctionArgument.path", "Path", "Ast", .draft, "Refer to an existing static function by path."⟩,
    ⟨"surface.SFunctionArgument.literal", "Literal", "Ast", .draft, "Supply a capture-free function literal with its full signature and body."⟩,
    ⟨"further.async.await", "Await", "Stmt / Decl (executor)", .draft, "Await a child call or a stored future"⟩,
    ⟨"further.async.join", "Join", "Stmt / Decl (executor)", .draft, "Join futures, including heterogeneous child results"⟩,
    ⟨"further.async.select", "Select", "Stmt / Decl (executor)", .draft, "Select a ready future and cancel the losers"⟩,
    ⟨"further.async.cancel", "Cancel", "Stmt / Decl (executor)", .draft, "Cancel explicitly and release the saved state under its contract"⟩,
    ⟨"further.async.spawn", "Spawn", "Stmt / Decl (executor)", .draft, "Spawn a task by transferring ownership of a future"⟩,
    ⟨"further.async.blockOn", "BlockOn", "Stmt / Decl (executor)", .draft, "Run a future to completion through the executor"⟩,
    ⟨"further.async.executor", "Executor", "Stmt / Decl (executor)", .draft, "Task queues, worker threads, wakeups, timers and readiness bindings"⟩,
    ⟨"further.internal.index", "Index", "Stmt", .draft, "Statically checked internal index, slot, length and range access"⟩,
    ⟨"further.internal.boundary", "Boundary", "Stmt", .draft, "Validate an outside value before putting it into internal state"⟩,
    ⟨"further.internal.narrow", "Narrow", "Stmt", .draft, "Explicit failure path for validation or capacity exhaustion"⟩,
    ⟨"further.internal.exit", "Exit", "Stmt", .draft, "Maintain representation guarantees on success, reason and publishing exits"⟩,
    ⟨"further.region.scope", "Scope", "Stmt", .draft, "Declare a region whose authority ends at the enclosing block"⟩,
    ⟨"further.region.allocate", "Allocate", "Stmt", .draft, "Allocate in a scope region with a declared capacity and failure channel"⟩,
    ⟨"further.region.exit", "Exit", "Stmt", .draft, "Release the region on normal, loop, return and reason exits"⟩,
    ⟨"further.payload.publish", "Publish", "Stmt / Decl", .draft, "Publish a plain payload through an atomic release"⟩,
    ⟨"further.payload.await", "Await", "Stmt / Decl", .draft, "Acquire a plain payload through the confirming atomic observation"⟩,
    ⟨"further.writer.invariant", "Invariant", "Stmt / Decl", .draft, "Declare an intermediate invariant inside a running writer"⟩,
    ⟨"further.writer.mask", "Mask", "Stmt / Decl", .draft, "Exclude handler observation of a writer's broken state by a checked mask"⟩,
    ⟨"further.domain.declaration", "Declaration", "Stmt / Decl", .draft, "Declare a guest, process or compartment isolation domain"⟩,
    ⟨"further.domain.channel", "Channel", "Stmt / Decl", .draft, "Declare an authority-tracked channel between domains"⟩,
    ⟨"further.fault.envelope", "Envelope", "Decl", .draft, "Select a fault envelope row of the platform"⟩,
    ⟨"further.fault.type", "Type", "WrittenType", .draft, "Protected type: values carry a detecting, correcting or authenticating code"⟩,
    ⟨"further.fault.variable", "Variable", "Stmt / Decl", .draft, "Protected variable: its storage in memory and spilled is coded"⟩,
    ⟨"further.fault.region", "Region", "Decl", .draft, "Protected buffer region: every word coded"⟩,
    ⟨"further.fault.heap", "Heap", "Decl", .draft, "Protected heap: every allocation and the allocator state coded"⟩,
    ⟨"further.fault.function", "Function", "Decl", .draft, "Protected function: redundant execution with its frame and code protected"⟩,
    ⟨"further.fault.block", "Block", "Stmt", .draft, "Protected block: redundant execution of a statement block"⟩,
    ⟨"further.fault.channel", "Channel", "Stmt", .draft, "The else fault channel of a protected read or comparison"⟩,
    ⟨"planned.persistence.table", "Table", "Decl / Clause (new)", .draft, "Declare a persistent table"⟩,
    ⟨"planned.persistence.static", "Static", "Decl / Clause (new)", .draft, "Declare a persistent static place"⟩,
    ⟨"planned.persistence.flush", "Flush", "Decl / Clause (new)", .draft, "Flush a persistent place under the selected persistence envelope"⟩,
    ⟨"planned.persistence.fence", "Fence", "Decl / Clause (new)", .draft, "Order durability steps under the selected persistence envelope"⟩,
    ⟨"planned.persistence.invariant", "Invariant", "Decl / Clause (new)", .draft, "State a crash invariant over ghost durable state"⟩,
    ⟨"planned.persistence.cut", "Cut", "Decl / Clause (new)", .draft, "State a persistent-state predicate for interruption at a named point"⟩,
    ⟨"planned.persistence.envelope", "Envelope", "Decl / Clause (new)", .draft, "Select a pinned persistence envelope for the durable medium"⟩,
    ⟨"planned.probability.event", "Event", "Decl / Clause (new)", .draft, "Bound the probability of a run event"⟩,
    ⟨"planned.probability.cost", "Cost", "Decl / Clause (new)", .draft, "Bound expected cost"⟩,
    ⟨"planned.probability.termination", "Termination", "Decl / Clause (new)", .draft, "State almost-sure termination of a randomized loop"⟩,
    ⟨"planned.probability.progress", "Progress", "Decl / Clause (new)", .draft, "State almost-sure progress of a randomized operation"⟩,
    ⟨"planned.probability.informationTheoretic", "InformationTheoretic", "Decl / Clause (new)", .draft, "Bound advantage for every adversary with a given query budget"⟩,
    ⟨"planned.probability.reduction", "Reduction", "Decl / Clause (new)", .draft, "Bound advantage by reduction to a primitive with named hardness"⟩,
    ⟨"planned.probability.draw", "Draw", "Decl / Clause (new)", .draft, "Call a random binding whose draw law comes from a named catalogue row"⟩,
    ⟨"further.protocol.declaration", "Declaration", "Decl", .draft, "Declare a message protocol for a channel"⟩,
    ⟨"further.protocol.channel", "Channel", "Stmt / WrittenType", .draft, "Session-typed endpoint with send, recv, choose, offer and close"⟩,
    ⟨"further.parallel.for", "For", "Stmt", .draft, "Deterministic parallel loop with disjoint writes"⟩,
    ⟨"further.parallel.block", "Block", "Stmt", .draft, "Deterministic parallel branches with disjoint writes"⟩,
    ⟨"further.parallel.reduce", "Reduce", "Expr", .draft, "Parallel reduction with a decided associativity clause"⟩,
    ⟨"further.persistence.migrate", "Migrate", "Decl", .draft, "Crash-atomic migration of a persistent table version"⟩,
    ⟨"further.privacy.budget", "Budget", "Decl", .draft, "Declare the privacy budget of a data source"⟩,
    ⟨"further.privacy.release", "Release", "Expr", .draft, "Release from high data with noise within the budget"⟩,
    ⟨"further.time.isolated", "Isolated", "Decl", .draft, "Declare two domains isolated in time with colours and slices"⟩,
    ⟨"further.time.colours", "Colours", "Stmt", .draft, "Frames taken by cache colour, decided per domain"⟩,
    ⟨"further.time.switch", "Switch", "Stmt", .draft, "Switch between domains with time protection"⟩,
    ⟨"further.index.type", "Type", "WrittenType / Stmt", .draft, "Index type bound to its collection, produced by for, enumerate and indices"⟩,
    ⟨"further.slice.length", "Length", "WrittenType / Expr", .draft, "Slices with their length in the type; split_at, chunks, windows and zip keep the bounds"⟩,
    ⟨"further.perf.offset", "Offset", "Expr / WrittenType", .draft, "Offset arithmetic on handles: p + k, p - q in one region, slices and strides, every bound decided"⟩,
    ⟨"further.perf.vector", "Vector", "WrittenType / Expr", .draft, "Vector lanes vec<T, n> with lane-wise operations and masked accesses whose bounds are decided"⟩,
    ⟨"further.perf.plainView", "PlainView", "Expr", .draft, "Read the bytes of a region as a plain-data type every bit pattern of which is valid"⟩,
    ⟨"further.perf.uninit", "Uninit", "Stmt", .draft, "Allocate without zeroing; write-before-read per cell range decided by the checker"⟩,
    ⟨"further.perf.noOverflow", "NoOverflow", "Expr", .draft, "Plain machine arithmetic where decided ranges exclude overflow; wrapping and saturating explicit"⟩,
    ⟨"further.perf.hint", "Hint", "Stmt", .draft, "Hints without meaning: likely, unlikely, cold, inline, prefetch, non-temporal stores"⟩,
    ⟨"further.perf.specialise", "Specialise", "Decl", .draft, "Compile-time parameters specialised; soa, aos and packed layouts with decided alignment"⟩
  ]
def openForms : List OpenForm := openImmediate ++ openSubstrate ++ openLevel ++ openDraft
end Gabbro.Core.Inventory
