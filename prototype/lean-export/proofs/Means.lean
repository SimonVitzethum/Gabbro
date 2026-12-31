import Gab
import Source
import Prog.pattern
/-!
# What the Lean text computes

Each row of `pattern.TEXTS` is a piece of Lean text with gaps. `mean` says what such a piece gives as a value and `act`
what it does as a line; to read them beside the texts is all that has to be trusted here. What the signs, numbers, lists
and records are is left open: `Sem` is any reading of them, the same for Gabbro and for Lean.
-/
namespace Means
open Spec Prog

def rowOf : Tree → Int
  | .node r _ _ => r
def valueOf : Tree → Int
  | .node _ v _ => v
def kids : Tree → List Tree
  | .node _ _ ks => ks

/-- How values are read. `K` are the texts of names, `V` the values. -/
structure Sem (K V : Type) where
  /-- Values and signs in turn, `a + b * c`: both languages bind the signs in the same order. -/
  row : List (V ⊕ Fin 18) → V
  /-- Brackets around a value say nothing. -/
  row_one : ∀ v, row [.inl v] = v
  number : K → V
  int : Int → V
  truth : Bool → V
  isTrue : V → Bool
  toInt : V → Int
  not : V → V
  list : List V → V
  elems : V → List V
  repeated : V → V → V
  case : K → List V → V
  made : K × K → List (K × V) → V
  field : V → K → V
  index : V → V → V
  range : V → V → V → V
  setField : V → K → V → V
  setIndex : V → V → V → V
  unit : V
  ok : V → V
  error : V → V
  either : V → Except V V
  const : K × K → V
  /-- What a function gives, and what the caller gets back for the places that it lent. -/
  call : K × K → List V → V × List V

/-- A name in the Lean text. No name of a Gabbro program has a `'` in it. -/
inductive Key (K : Type) where
  | named (k : K)
  | value | result | failure
  | back (n : Int)
  | unused
deriving DecidableEq

/-- What each name stands for. -/
abbrev Store (N V : Type) := N → V

section
variable {N V : Type} [DecidableEq N]
def Store.set (ρ : Store N V) (x : N) (v : V) : Store N V := fun y => if y = x then v else ρ y
/-- Several at once; `d` where values are missing, which no text with types has. -/
def Store.sets (d : V) : Store N V → List N → List V → Store N V
  | ρ, [], _ => ρ
  | ρ, x :: xs, vs => Store.sets d (ρ.set x (vs.headD d)) xs vs.tail
end

/-- How a block ends: with a value where its text is one, or by `Gab'.Flow`. `wrong` is no Lean text. -/
inductive Out (V : Type) where
  | value (vs : List V)
  | flow (x : Gab'.Flow (List V) (List V) (List V))
  | wrong

def Out.vals {V : Type} : Out V → List V
  | .value vs => vs
  | _ => []
def Out.flows {V : Type} : Out V → Gab'.Flow (List V) (List V) (List V)
  | .flow x => x
  | _ => .ret []

/-- `Gab'.next x fun … => …` -/
def after {V : Type} (x : Gab'.Flow (List V) (List V) (List V)) (f : List V → Out V) : Out V :=
  match x with
  | .go vs => f vs
  | .stop vs => .flow (.stop vs)
  | .again vs => .flow (.again vs)
  | .ret vs => .flow (.ret vs)

/-- What a piece gives where it is part of another. -/
inductive Mean (K V : Type) where
  | val (v : V)
  | sign (s : Fin 18)
  /-- A declaration by its full name. -/
  | path (p : K × K)
  /-- A function of the group that is just defined. -/
  | own (k : K)
  | step (f : V → V)
  | member (f : K) (v : V)
  | members (fs : List (K × V))

section
variable {K V : Type} [DecidableEq K] (I : Sem K V) (key : Int → K) (calls : (K × K) ⊕ K → List V → V × List V)

def Mean.v : Mean K V → V
  | .val v => v
  | _ => I.unit
def Mean.part : Mean K V → V ⊕ Fin 18
  | .sign s => .inr s
  | m => .inl (m.v I)
def Mean.apply : Mean K V → V → V
  | .step f, v => f v
  | _, v => v
def Mean.member? : Mean K V → List (K × V)
  | .member f v => [(f, v)]
  | _ => []

/-- What a function and its arguments give: `(f a b)`. `calls` reads the functions, by their full names and by their names
in the group that is just defined. -/
def applied : List (Mean K V) → V × List V
  | .path p :: as => calls (.inl p) (as.map (Mean.v I))
  | .own k :: as => calls (.inr k) (as.map (Mean.v I))
  | ms => (I.row (ms.map (Mean.part I)), [])

open pattern in
/-- The meaning of a row, where its gaps mean `ms`. -/
def rowMean (ρ : Store (Key K) V) (r v : Int) (ms : List (Mean K V)) : Mean K V :=
  if r = SPACED then .val (I.row (ms.map (Mean.part I)))
  else if r = NAME then .val (ρ (.named (key v)))
  else if r = TOKEN then .val (I.number (key v))
  else if r = DECIMAL then .val (I.int v)
  else if r = GLOBAL then .path (key v, match ms with | .member n _ :: _ => n | _ => key v)
  else if r = MEMBER then .own (key v)
  else if r = TRUE then .val (I.truth true)
  else if r = FALSE then .val (I.truth false)
  else if r = NOT then .val (I.not ((ms.map (Mean.v I)).headD I.unit))
  else if r = GROUP ∨ r = DECIDED then .val (applied I calls ms).1
  else if r = LIST_OF then .val (I.list (ms.map (Mean.v I)))
  else if r = REPEAT then match ms with
    | [x, n] => .val (I.repeated (x.v I) (n.v I))
    | _ => .val I.unit
  else if r = CASE then .val (I.case (key v) (ms.map (Mean.v I)))
  else if r = PLACE then match ms with
    | .path p :: steps => .val (steps.foldl (fun x s => s.apply x) (I.const p))
    | m :: steps => .val (steps.foldl (fun x s => s.apply x) (m.v I))
    | [] => .val I.unit
  else if r = FIELD then .step fun x => I.field x (key v)
  else if r = INDEX then .step fun x => I.index x ((ms.map (Mean.v I)).headD I.unit)
  else if r = RANGE then match ms with
    | [a, b] => .step fun x => I.range x (a.v I) (b.v I)
    | _ => .val I.unit
  else if r = FIELD_IS then .member (key v) ((ms.map (Mean.v I)).headD I.unit)
  else if r = FIELDS then .members (ms.flatMap Mean.member?)
  else if r = MADE then match ms with
    | [.members fs, .path p] => .val (I.made p fs)
    | _ => .val I.unit
  else if PLUS ≤ r ∧ r < PLUS + 18 then .sign (Fin.ofNat 18 (r - PLUS).toNat)
  else if r = SET_FIELD then match ms with
    | [x, y] => .val (I.setField (x.v I) (key v) (y.v I))
    | _ => .val I.unit
  else if r = SET_INDEX then match ms with
    | [x, i, y] => .val (I.setIndex (x.v I) (i.v I) (y.v I))
    | _ => .val I.unit
  else if r = OK then .val (I.ok ((ms.map (Mean.v I)).headD I.unit))
  else if r = ERROR then .val (I.error ((ms.map (Mean.v I)).headD I.unit))
  else if r = UNIT_VALUE then .val I.unit
  else if r = VALUE then .val (ρ .value)
  else if r = RESULT then .val (ρ .result)
  else if r = FAILURE then .val (ρ .failure)
  else if r = BACK then .val (ρ (.back v))
  else .val I.unit

mutual
def mean (ρ : Store (Key K) V) : Tree → Mean K V
  | .node r v ks => rowMean I key calls ρ r v (if r = pattern.GLOBAL then ks.map fun k => .member (key (valueOf k)) I.unit else means ρ ks)
def means (ρ : Store (Key K) V) : List Tree → List (Mean K V)
  | [] => []
  | k :: ks => mean ρ k :: means ρ ks
end

/-- The value of a piece of text. -/
def val (ρ : Store (Key K) V) (t : Tree) : V := (mean I key calls ρ t).v I

/-- The value of a call, and what it gives back. -/
def results (ρ : Store (Key K) V) : Tree → V × List V
  | .node _ _ ks => applied I calls (means I key calls ρ ks)

open pattern in
/-- The name that a piece binds. -/
def binds : Tree → Key K
  | .node r v _ =>
    if r = NAME then .named (key v) else if r = VALUE then .value else if r = RESULT then .result
    else if r = FAILURE then .failure else if r = BACK then .back v else .unused

/-- What a line does, where `k` is what follows it. -/
abbrev Act (K V : Type) := Store (Key K) V → (Store (Key K) V → Out V) → Out V

def run : List (Act K V) → Store (Key K) V → Out V
  | [], _ => .wrong
  | a :: as, ρ => a ρ (run as)

/-- The names of a tuple. -/
def tuple (t : Tree) : List (Key K) := (kids t).map (binds key)

open pattern in
/-- What a line of the row `r` does, where the pieces in its gaps are `ks` and do `as`. -/
def rowAct (r : Int) (ks : List Tree) (as : List (Act K V)) : Act K V := fun ρ k =>
  let v := val I key calls
  let whole := fun (a : Act K V) (ρ : Store (Key K) V) => a ρ fun _ => .wrong
  if r = LINES then run as ρ
  else if r = LET ∨ r = LET_TYPED then match ks with
    | p :: e :: _ =>
      if rowOf p = TUPLE then
        let got := results I key calls ρ e
        k (ρ.sets I.unit (tuple key p) (got.1 :: got.2))
      else k (ρ.set (binds key p) (v ρ e))
    | _ => .wrong
  else if r = MUST then match ks, as with
    | [e, .node _ _ (x :: _), y], [_, h, _] => Gab'.must (I.either (v ρ e)) (fun e => whole h (ρ.set (binds key x) e)) fun a => k (ρ.set (binds key y) a)
    | _, _ => .wrong
  else if r = HANDLER then match as with
    | [_, b] => whole b ρ
    | _ => .wrong
  else if r = GO then .flow (.go ((ks.flatMap kids).map (v ρ)))
  else if r = STOP then .flow (.stop ((ks.flatMap kids).map (v ρ)))
  else if r = AGAIN then .flow (.again ((ks.flatMap kids).map (v ρ)))
  else if r = RETURN then .flow (.ret (ks.map (v ρ)))
  else if r = TUPLE then .value (ks.map (v ρ))
  else if r = IF then match ks, as with
    | [c, _, _, st], [_, a, b, _] => k (ρ.sets I.unit (tuple key st) (if I.isTrue (v ρ c) then whole a ρ else whole b ρ).vals)
    | _, _ => .wrong
  else if r = IF_NEXT then match ks, as with
    | [c, _, _, st], [_, a, b, _] => after (if I.isTrue (v ρ c) then whole a ρ else whole b ρ).flows fun vs => k (ρ.sets I.unit (tuple key st) vs)
    | _, _ => .wrong
  else if r = IF_OPEN then match ks, as with
    | [c, _], [_, a] => if I.isTrue (v ρ c) then whole a ρ else k ρ
    | _, _ => .wrong
  else if r = IF_LAST then match ks, as with
    | [c, _, _], [_, a, b] => if I.isTrue (v ρ c) then whole a ρ else whole b ρ
    | _, _ => .wrong
  else if r = WHILE then match ks, as with
    | [c, m, _, st], [_, _, b, _] =>
      let at_ := fun vs => ρ.sets I.unit (tuple key st) vs
      k (at_ (Gab'.while ((kids st).map (v ρ)) (fun s => I.toInt (v (at_ s) m)) (fun s => I.isTrue (v (at_ s) c)) fun s => (whole b (at_ s)).vals))
    | _, _ => .wrong
  else if r = LOOP then match ks, as with
    | [c, m, _, st], [_, _, b, _] =>
      let at_ := fun vs => ρ.sets I.unit (tuple key st) vs
      after (Gab'.loop ((kids st).map (v ρ)) (fun s => I.toInt (v (at_ s) m)) (fun s => I.isTrue (v (at_ s) c)) fun s => (whole b (at_ s)).flows)
        fun vs => k (at_ vs)
    | _, _ => .wrong
  else if r = FOR then match ks, as with
    | [x, a, z, _, st], [_, _, _, b, _] =>
      let at_ := fun ρ vs => Store.sets I.unit ρ (tuple key st) vs
      k (at_ ρ (Gab'.each (I.toInt (v ρ a)) (I.toInt (v ρ z)) ((kids st).map (v ρ)) fun i s => (whole b (at_ (ρ.set (binds key x) (I.int i)) s)).vals))
    | _, _ => .wrong
  else if r = FOR_NEXT then match ks, as with
    | [x, a, z, _, st], [_, _, _, b, _] =>
      let at_ := fun ρ vs => Store.sets I.unit ρ (tuple key st) vs
      after (Gab'.eachFlow (I.toInt (v ρ a)) (I.toInt (v ρ z)) ((kids st).map (v ρ)) fun i s => (whole b (at_ (ρ.set (binds key x) (I.int i)) s)).flows)
        fun vs => k (at_ ρ vs)
    | _, _ => .wrong
  else if r = EACH then match ks, as with
    | [x, xs, _, st], [_, _, b, _] =>
      let at_ := fun ρ vs => Store.sets I.unit ρ (tuple key st) vs
      k (at_ ρ (Gab'.every (I.elems (v ρ xs)) ((kids st).map (v ρ)) fun y s => (whole b (at_ (ρ.set (binds key x) y) s)).vals))
    | _, _ => .wrong
  else if r = EACH_NEXT then match ks, as with
    | [x, xs, _, st], [_, _, b, _] =>
      let at_ := fun ρ vs => Store.sets I.unit ρ (tuple key st) vs
      after (Gab'.everyFlow (I.elems (v ρ xs)) ((kids st).map (v ρ)) fun y s => (whole b (at_ (ρ.set (binds key x) y) s)).flows)
        fun vs => k (at_ ρ vs)
    | _, _ => .wrong
  else .wrong

mutual
def act : Tree → Act K V
  | .node r _ ks => rowAct I key calls r ks (acts ks)
def acts : List Tree → List (Act K V)
  | [] => []
  | t :: ts => act t :: acts ts
end

/-- `fun … => Gab'.body (…)`: what a function gives, its parameters being `xs`. -/
def bodyOf (xs : List K) (lines : Tree) (vs : List V) : V × List V :=
  match act I key calls lines (Store.sets I.unit (fun _ => I.unit) (xs.map .named) vs) fun _ => .wrong with
  | .flow (.ret (v :: vs)) => (v, vs)
  | _ => (I.unit, [])

end
end Means
