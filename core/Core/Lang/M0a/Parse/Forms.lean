module

public import Core.Lang.M0a.Parse.Expr
public import Core.Lang.M0a.Syntax

/-
  The thin forms read from the source. A form the stage does not have yet is read and then refused by its own name,
  `form-not-built`.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- The statement of form `f`, where the stage has the form. -/
def formOf (f : Form) (xs : List Name) (es : List Num) (b e : Body) : Res (Body → Body) :=
  if h : f.on = true then .ok (.more f h xs es b e) else .error .formNotBuilt

/-- The declaration of kind `k`, where the stage has the form. -/
def itemOf (k : ItemKind) (xs : List Name) (ns : List Nat) (b : Body) : Res Item :=
  if h : k.on = true then .ok ⟨k, h, xs, ns, b⟩ else .error .formNotBuilt

/-- The memory order a name after a point gives. -/
def orderNamed (x : Name) : Res MemOrder :=
  if x == "relaxed".toList then .ok .relaxed else if x == "acquire".toList then .ok .acquire
  else if x == "release".toList then .ok .release else if x == "acquire_release".toList then .ok .acquireRelease
  else if x == "sequential".toList then .ok .sequential else .error .notInModel

/-- The thin form `let x = r;` or `let x = r else {h}` is, if it is one. -/
def letMore (x : Name) (r : Raw) (h : Option Body) : Option (Res (Body → Body)) :=
  match r, h with
  | .call (.field (.name y) m) [], some h =>
    if m == "start".toList then some (formOf .start [x, y] [] .done h) else none
  | .call (.field (.name y) m) [], none =>
    if m == "wait_endless".toList then some (formOf .await [x, y] [] .done .done) else none
  | .call (.field (.name y) m) [(none, .dot o)], none =>
    if m == "load".toList then some do formOf (.atomicLoad (← orderNamed o)) [x, y] [] .done .done else none
  | .call (.field (.name y) m) [(none, v), (none, .dot o)], none =>
    if m == "swap".toList then some do formOf (.atomicSwap (← orderNamed o)) [x, y] [← v.num] .done .done else none
  | .call (.field (.name y) m) [(none, .cmp .eq (.name a) (.name b))], some h =>
    if m == "open".toList then some (formOf .openEqual [x, y, a, b] [] .done h) else none
  | .call (.field (.name y) m) [(none, v)], none =>
    if m == "mac".toList then some do formOf .mac [x, y] [← v.num] .done .done else none
  | .call (.name f) [], none => if f == "clock".toList then some (formOf .clock [x] [] .done .done) else none
  | _, _ => none

/-- The thin form an expression alone is, if it is one. -/
def callMore : Raw → Option (Res (Body → Body))
  | .call (.field (.name x) m) [] =>
    let f : Option Form :=
      if m == "wait".toList then some .wait else if m == "stop".toList then some .stop
      else if m == "revoke".toList then some .revoke else if m == "erase".toList then some .erase
      else if m == "enter".toList then some .enter else none
    f.map fun f => formOf f [x] [] .done .done
  | .call (.field (.name x) m) [(none, v), (none, .dot o)] =>
    if m == "store".toList then some do formOf (.atomicStore (← orderNamed o)) [x] [← v.num] .done .done else none
  | .call (.field (.name x) m) [(none, n), (none, v)] =>
    if m == "seal".toList then some do formOf .seal [x] [← n.num, ← v.num] .done .done else none
  | .call (.field (.name x) m) [(none, i)] =>
    if m == "persist".toList then some do formOf .persist [x] [← i.num] .done .done else none
  | .call (.name f) [(none, .dot o)] =>
    if f == "fence".toList then some do formOf (.fence (← orderNamed o)) [] [] .done .done else none
  | .call (.name f) [] => if f == "flush".toList then some (formOf .flush [] [] .done .done) else none
  | _ => none

/-- What stands after `with g =`: the form, its names without `g`. -/
def pWith : Parser (Form × List Name)
  | .key "lend" :: ts => do
    let (x, ts) ← takeName ts
    let (_, ts) ← takeKey "to" ts
    let (y, ts) ← takeName ts
    let (_, ts) ← takeKey "for" ts
    let (_, ts) ← takeMark "." ts
    let (w, ts) ← takeName ts
    need (w == "write".toList || w == "read".toList) .notInModel
    return ((.lend (w == "write".toList), [x, y]), ts)
  | ts => do
    let (x, ts) ← takeName ts
    let (_, ts) ← takeMark "." ts
    let (m, ts) ← takeName ts
    need (m == "lock".toList) .notInModel
    let (_, ts) ← takeMark "(" ts
    let (_, ts) ← takeMark ")" ts
    return ((.lock, [x]), ts)

/-- The numbers of a list of arguments without labels. -/
def intArgs (args : List (Option Name × Raw)) : Option (List Nat) :=
  args.mapM fun | (none, .int n) => some n | _ => none

/-- The declaration `declare x: t(args) to dest;` of a thin form, if it is one: its kind, names and numbers. -/
def declareMore (x : Name) (t : RawTy) (args : List (Option Name × Raw)) (dest : Option Raw) :
    Option (ItemKind × List Name × List Nat) :=
  match t, dest with
  | .mk k [], none =>
    if k == "domain".toList then match args with
      | [(some a, .dot s), (some m, .int n)] =>
        if a == "level".toList && s == "secret".toList && m == "memory".toList then some (.secret, [x], [n]) else none
      | [(some a, .name s), (some m, .int n)] =>
        if a == "isolated".toList && s == "true".toList && m == "memory".toList then
          some (.isolated, [x], [n])
        else none
      | _ => none
    else if k == "policy".toList then match args with
      | [(some a, .list cs)] =>
        if a != "open_channels".toList then none else match cs with
        | [(none, .dot c)] => if c == "clock_frequency".toList then some (.openChannels, [x], [0]) else none
        | [(none, .dot b), (none, .dot c), (none, .dot d)] =>
          if b == "instruction_time".toList && c == "value_prefetch".toList && d == "clock_frequency".toList then
            some (.openChannels, [x], [1])
          else none
        | _ => none
      | _ => none
    else if k == "reveal".toList then match args with
      | [(some a, .name d), (some c, .int n)] =>
        if a == "from".toList && c == "count".toList then some (.reveal, [x, d], [n]) else none
      | _ => none
    else
      let kind : Option (ItemKind × Nat) :=
        if k == "key".toList then some (.key, 0) else if k == "terminates".toList then some (.terminates, 0)
        else if k == "deterministic".toList then some (.deterministic, 0)
          else if k == "ends".toList then some (.ends, 3)
        else if k == "expected".toList then some (.expected, 1) else if k == "share".toList then some (.share, 1)
        else if k == "budget".toList then some (.budget, 1) else if k == "faults".toList then some (.faults, 1)
        else none
      match kind, intArgs args with
      | some (kind, c), some ns => if ns.length == c then some (kind, [x], ns) else none
      | _, _ => none
  | .mk k [], some (.name p) =>
    if k == "session".toList then (intArgs args).map fun ns => (.session, [x, p], ns) else none
  | .mk k [_, _], some (.name p) =>
    if k == "question".toList then match args with
      | [(some a, .bin .div (.int m) (.int r))] =>
        if a == "guess".toList then some (.guess, [x, p], [m, r])
        else if a == "privacy".toList then some (.privacy, [x, p], [m, r]) else none
      | _ => none
    else none
  | _, _ => none

/-- `IDENT { "," IDENT }`. -/
def pNames : Nat → Parser (List Name)
  | 0, _ => .error .syntaxError
  | n + 1, ts => do
    let (x, ts) ← takeName ts
    match ts with
    | .mark "," :: ts => do
      let (xs, ts) ← pNames n ts
      return (x :: xs, ts)
    | _ => return ([x], ts)

/-- A static variable after the word `static`. -/
def pStatic (n : Nat) : Parser Item := fun ts => do
  let (x, ts) ← takeName ts
  let (_, ts) ← takeMark ":" ts
  let (t, ts) ← pType n ts
  let (after, ts) ← match ts with
    | .key "after" :: ts => pNames n ts
    | _ => pure ([], ts)
  let (_, ts) ← takeMark "=" ts
  let (v, ts) ← pExpr n ts
  let (_, ts) ← takeMark ";" ts
  let u : RawTy → Bool := fun | .mk w [] => w == "u64".toList | _ => false
  match t, v with
  | .mk k [a], .call (.field (.name m) f) [(none, .int v)] => do
    need (u a && k == m && f == "new".toList) .notInModel
    let kind ← if k == "locked".toList then .ok .locked else if k == "atomic".toList then .ok .atomic
      else if k == "durable".toList then .ok .durable else .error .notInModel
    return (← itemOf kind (x :: after) [v] .done, ts)
  | t, .int v => do
    need (u t) .notInModel
    return (← itemOf .plain (x :: after) [v] .done, ts)
  | _, _ => .error .notInModel

end Gabbro.Core.Lang.M0a
