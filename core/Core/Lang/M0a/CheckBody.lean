module

public import Core.Lang.M0a.Check
public import Core.Trusted.Platform.S.Contract

/-
  The checker of statements and programs. The check of a block returns the places at which the control reaches its end,
  one for each way there through an `if` that stands last; none if the block ends. Statements after an `if` go on from
  what all its ways have in common.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- The variable holds a value that has to be freed or taken, a context that has to be waited for, or a lock
    that has to be given back. -/
def Slot.living (s : Slot) : Bool :=
  match s.shape with
  | .arr .. | .ans _ | .ctx | .cell _ => true
  | .word .. | .gone => false

/-- Names and shapes of the variables: what all ways to a place have to agree on. -/
def skeleton (vars : List Slot) : List (Name × Shape) := vars.map fun s => (s.name, s.shape)

/-- `x` may be given to a variable here. -/
def newName (g : Decls) (vars : List Slot) (x : Name) : Res Unit := do
  need (!g.own.contains x) .nameShadowed
  need (!(g.known.contains x || (findSlot vars x).isSome)) .nameTwice

/-- The variables with `x` changed by `u`. -/
def updateSlot (vars : List Slot) (x : Name) (u : Slot → Slot) : List Slot :=
  vars.map fun s => if s.name == x then u s else s

/-- The variable `x` is used up. -/
def goneSlot (vars : List Slot) (x : Name) : List Slot :=
  updateSlot vars x fun s => { s with shape := .gone, term := .const 0 }

/-- A new value equal to `t`. -/
def Facts.copy (f : Facts) (t : Term) : Term × Facts :=
  let (r, f) := f.fresh
  (r, (f.add r t 0).add t r 0)

/-- Every term the variables and the marks of a place use. -/
def Place.terms (p : Place) : List Term := p.marks ++ p.vars.map Slot.term

/-- The variables with the values `n`, `n + 1`, .. as their terms. -/
def renumber : Nat → List Slot → List Slot
  | _, [] => []
  | n, s :: r => { s with term := ⟨n, 0⟩ } :: renumber (n + 1) r

/-- The place with a table of exactly the values it uses. -/
def Place.tidy (p : Place) : Place :=
  ⟨p.facts.view p.terms, renumber (p.marks.length + 1) p.vars,
    (List.range p.marks.length).map fun i => ⟨i + 1, 0⟩⟩

/-- What the ways `p :: ws` have in common; the same values live in all. -/
def merge (p : Place) (ws : List Place) : Res Place := do
  need (ws.all fun q => skeleton q.vars == skeleton p.vars && q.marks.length == p.marks.length) .valueLeaked
  return { p.tidy with facts := ws.foldl (fun f q => f.join q.tidy.facts) p.tidy.facts }

/-- Leave a block that began with `n` variables: none of its own lives. -/
def Place.leave (n : Nat) (p : Place) : Res Place := do
  need ((p.vars.take (p.vars.length - n)).all fun s => !s.living) .valueLeaked
  return { p with vars := p.vars.drop (p.vars.length - n) }

/-- Leave the block of a lock that began with `n` variables and its two: the guard and the word behind it. -/
def Place.unlock (n : Nat) (p : Place) : Res Place := do
  let q ← p.leave (n + 2)
  return { q with vars := q.vars.drop 2 }

/-- The locks held here. -/
def cellsOf (vars : List Slot) : List Nat := vars.filterMap fun s => match s.shape with | .cell l => some l | _ => none

/-- Forget the values of the words `xs`. -/
def forget (xs : List Name) : List Slot → Facts → List Slot × Facts
  | [], f => ([], f)
  | s :: r, f =>
    let (r, f) := forget xs r f
    if xs.contains s.name then
      let (t, f) := f.fresh
      ({ s with term := t } :: r, f)
    else (s :: r, f)

/-- The living array `a`: whether it is changeable, and its length. -/
def livingArray (g : Decls) (vars : List Slot) (a : Name) : Res (Bool × Term) :=
  match findSlot vars a with
  | some ⟨_, .arr mu _, t⟩ => .ok (mu, t)
  | some ⟨_, .gone, _⟩ => .error .usedAfterMove
  | _ => .error (wrongName g vars a)

/-- The changeable word `x`: its type. -/
def changeable (g : Decls) (vars : List Slot) (x : Name) : Res Ty :=
  match findSlot vars x with
  | some ⟨_, .word true t, _⟩ => .ok t
  | some ⟨_, .word false _, _⟩ => .error .assignImmutable
  | _ => .error (wrongName g vars x)

/-- The type of the variable that `let x: t = e;` makes. -/
def letTy (g : Decls) (vars : List Slot) (e : Num) : Option Ty → Res Ty
  | some t => do
    e.asked g vars t
    return t
  | none => do
    match ← e.ty g vars with
    | some t => return t
    | none => .error .typeNeeded

/-- The words of the whole pages the host maps for `n` words. A text of the stage names no host contract, so its host
    keeps the generic one. -/
def wholePages (n : Nat) : Nat := S.genericContract.io.mappedWords (8 * n)

/-- The words the living arrays may take, each at least one and in whole pages. -/
def held (vars : List Slot) : Nat :=
  (vars.map fun s => match s.shape with | .arr _ n => wholePages n | _ => 0).sum

/-- The index `e` of the array `a`, below its length. -/
def indexOk (g : Decls) (vars : List Slot) (len : Term) (e : Num) (f : Facts) : Res Facts := do
  let _ ← e.ty g vars
  let (s, f) ← e.eval false vars f
  need (f.follows s len (-1)) .indexUnproven
  return f

/-- The measure has become smaller since the start of the pass, where its sides were `x` and `y`, and its difference
    has not wrapped. -/
def measureLess (vars : List Slot) (m : Num) (x y : Term) (f : Facts) : Res Unit := do
  let (a, f) ← m.measure.1.eval true vars f
  match m.measure.2 with
  | none => need (f.follows a x (-1)) .noMeasure
  | some n =>
    let (b, f) ← n.eval true vars f
    need (f.follows b a 0 && f.follows a x 0 && f.follows y b 0 && (f.follows a x (-1) || f.follows y b (-1)))
      .noMeasure

/-- The place at the start of every pass and after a loop, before its condition: the invariants hold, and nothing else
    is known of the variables `xs`, those the body assigns. -/
def loopHead (g : Decls) (c : Cond) (invs : List Cond) (m : Num) (xs : List Name) (p : Place) : Res Place := do
  c.ty g p.vars
  invs.forM fun i => i.ty g p.vars
  let _ ← m.ty g p.vars
  let f ← clauses (some .invariantBroken) p.vars invs p.facts
  let (vars, f) := forget xs p.vars f
  return ⟨← clauses none vars invs f, vars, p.marks⟩

/-- The place at the start of the body, with the sides of the measure as marks. -/
def loopBody (c : Cond) (m : Num) (p : Place) : Res Place := do
  let f ← assumeAll false none p.vars c.all p.facts
  let (x, f) ← m.measure.1.eval true p.vars f
  match m.measure.2 with
  | none => return ⟨f, p.vars, x :: .const 0 :: p.marks⟩
  | some n =>
    let (y, f) ← n.eval true p.vars f
    return ⟨f, p.vars, x :: y :: p.marks⟩

/-- The way `w` to the end of the body of a loop that began at `p` is in order. -/
def loopWay (invs : List Cond) (m : Num) (p w : Place) : Res Unit := do
  need (skeleton w.vars == skeleton p.vars) .usedAfterMove
  let f ← clauses (some .invariantBroken) w.vars invs w.facts
  match w.marks with
  | x :: y :: _ => measureLess w.vars m x y f
  | _ => .error .noMeasure

/-- The block is empty from here. -/
def Body.isDone : Body → Bool
  | .done => true
  | _ => false

/-- The check of a block from a place: the places at its end. -/
def Body.check (g : Decls) : Body → Place → Res (List Place)
  | .done, p => .ok [p]
  | .ret, p => do
    need (p.vars.all fun s => !s.living) .valueLeaked
    return []
  | .letNum x mu t e k, p => do
    let t ← letTy g p.vars e t
    let (s, f) ← e.eval false p.vars p.facts
    newName g p.vars x
    let (y, f) := f.copy s
    k.check g { p with facts := f, vars := ⟨x, .word mu t, y⟩ :: p.vars }
  | .setNum x e k, p => do
    let t ← changeable g p.vars x
    e.asked g p.vars t
    let (s, f) ← e.eval false p.vars p.facts
    let (y, f) := f.copy s
    k.check g { p with facts := f, vars := updateSlot p.vars x fun s => { s with term := y } }
  | .letLoad x mu a e k, p => do
    let (_, len) ← livingArray g p.vars a
    let f ← indexOk g p.vars len e p.facts
    newName g p.vars x
    let (y, f) := f.fresh
    k.check g { p with facts := f, vars := ⟨x, .word mu .u64, y⟩ :: p.vars }
  | .setLoad x a e k, p => do
    let t ← changeable g p.vars x
    need (t == .u64) .typeMismatch
    let (_, len) ← livingArray g p.vars a
    let f ← indexOk g p.vars len e p.facts
    let (y, f) := f.fresh
    k.check g { p with facts := f, vars := updateSlot p.vars x fun s => { s with term := y } }
  | .store a e v k, p => do
    let (mu, len) ← livingArray g p.vars a
    need mu .assignImmutable
    let f ← indexOk g p.vars len e p.facts
    v.asked g p.vars .u64
    let (_, f) ← v.eval false p.vars f
    k.check g { p with facts := f }
  | .alloc a mu e h k, p => do
    need g.usesMemory .nameUnknown
    e.asked g p.vars .usize
    let (s, f) ← e.eval false p.vars p.facts
    let most := max 1 (f.high s).toNat
    let needed := held p.vars + wholePages most
    need (f.bot || decide (needed ≤ g.memory)) (.memoryNeeded needed)
    let ws ← h.check g { p with facts := f }
    need ws.isEmpty .handlerFallsThrough
    newName g p.vars a
    let (y, f) := f.copy s
    k.check g { p with facts := f, vars := ⟨a, .arr mu most, y⟩ :: p.vars }
  | .free a k, p => do
    let _ ← livingArray g p.vars a
    k.check g { p with vars := goneSlot p.vars a }
  | .send c e k, p => do
    need (g.channels.contains c) (wrongName g p.vars c)
    e.asked g p.vars .u64
    let (_, f) ← e.eval false p.vars p.facts
    k.check g { p with facts := f }
  | .ask x q e k, p => do
    need (g.questions.contains q) (wrongName g p.vars q)
    e.asked g p.vars .u64
    let (_, f) ← e.eval false p.vars p.facts
    newName g p.vars x
    k.check g { p with facts := f, vars := ⟨x, .ans q, .const 0⟩ :: p.vars }
  | .poll x mu a n h k, p => do
    match findSlot p.vars a with
    | some ⟨_, .ans _, _⟩ => pure ()
    | some ⟨_, .gone, _⟩ => .error .usedAfterMove
    | _ => .error (wrongName g p.vars a)
    need (n != 0) .requiresUnproven
    need (n < wordBound) .overflowPossible
    let vars := goneSlot p.vars a
    let ws ← h.check g { p with vars := vars }
    need ws.isEmpty .handlerFallsThrough
    newName g p.vars x
    let (y, f) := p.facts.fresh
    k.check g { p with facts := f, vars := ⟨x, .word mu .u64, y⟩ :: vars }
  | .ite c t k, p => do
    c.ty g p.vars
    let ws ← t.check g { p with facts := ← assumeAll false none p.vars c.all p.facts }
    let ws ← ws.mapM (Place.leave p.vars.length)
    let q := { p with facts := ← c.unless p.vars p.facts }
    let m ← merge q ws
    if k.isDone then return q :: ws else k.check g m
  | .alt c t e k, p => do
    c.ty g p.vars
    let ws ← t.check g { p with facts := ← assumeAll false none p.vars c.all p.facts }
    let ws ← ws.mapM (Place.leave p.vars.length)
    let vs ← e.check g { p with facts := ← c.unless p.vars p.facts }
    let vs ← vs.mapM (Place.leave p.vars.length)
    match ws ++ vs with
    | [] => if k.isDone then return [] else .error .statementUnreached
    | w :: r => do
      let m ← merge w r
      if k.isDone then return w :: r else k.check g m
  | .loop c invs m b k, p => do
    let q ← loopHead g c invs m b.assigned p
    let ws ← b.check g (← loopBody c m q)
    let ws ← ws.mapM (Place.leave q.vars.length)
    ws.forM (loopWay invs m q)
    k.check g { q with facts := ← c.unless q.vars q.facts }
  | .assert c k, p => do
    c.ty g p.vars
    k.check g { p with facts := ← assumeAll true (some .assertUnproven) p.vars c.all p.facts }
  | .more f _ xs es b e k, p => match f, xs with
    | .start, [j, w] => do
      need (es.isEmpty && b.isDone) .notInModel
      need (g.workers.contains w) (wrongName g p.vars w)
      need (cellsOf p.vars).isEmpty .waitWithLock
      let ws ← e.check g p
      need ws.isEmpty .handlerFallsThrough
      newName g p.vars j
      k.check g { p with vars := ⟨j, .ctx, .const 0⟩ :: p.vars }
    | .wait, [j] => do
      need (es.isEmpty && b.isDone && e.isDone) .notInModel
      match findSlot p.vars j with
      | some ⟨_, .ctx, _⟩ => pure ()
      | some ⟨_, .gone, _⟩ => .error .usedAfterMove
      | _ => .error (wrongName g p.vars j)
      need (cellsOf p.vars).isEmpty .waitWithLock
      k.check g { p with vars := goneSlot p.vars j }
    | .lock, [z, x] => do
      need (es.isEmpty && e.isDone) .notInModel
      match g.locks.find? fun l => l.1 == x with
      | none => .error (wrongName g p.vars x)
      | some (_, l) =>
        need ((cellsOf p.vars).all fun r => decide (r < l)) .lockOrder
        newName g p.vars z
        newName g p.vars (guarded z)
        let (y, f) := p.facts.fresh
        let ws ← b.check g ⟨f, ⟨guarded z, .word true .u64, y⟩ :: ⟨z, .cell l, .const 0⟩ :: p.vars, p.marks⟩
        let ws ← ws.mapM (Place.unlock p.vars.length)
        match ws with
        | [] => .error .statementUnreached
        | w :: r => do
          let m ← merge w r
          if k.isDone then return w :: r else k.check g m
    | _, _ => .error .notInModel

end Gabbro.Core.Lang.M0a
