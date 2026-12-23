module

public import Core.Lang.M0a.Syntax

/-
  The size of a program, and the search through all programs up to a size. A core text is accepted if it is the text of
  a program in order; the search makes this a decision without a proof about how such a program is found. What a search
  gives back is an element of the type its question answers with, so it is right by its type; that it misses nothing is
  proved in `Proofs.Decls.Search`.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-! The size: how deep the constructors lie, with the words and the digits (base 2) of a program. -/

/-- The size of a list whose elements have the size `s`. -/
def listSize {α : Type} (s : α → Nat) : List α → Nat
  | [] => 0
  | a :: l => max (s a) (listSize s l) + 1

/-- The size of a name. -/
def nameSize (x : Name) : Nat := listSize (fun _ => 0) x

def Num.size : Num → Nat
  | .lit n => n.log2 + 1
  | .var x | .len x => nameSize x + 1
  | .paren e | .cast e _ => e.size + 1
  | .bin _ a b => max a.size b.size + 1

def Cmp.size (c : Cmp) : Nat := max c.a.size c.b.size

def Cond.size (c : Cond) : Nat := max c.first.size (listSize Cmp.size c.more)

def Body.size : Body → Nat
  | .done | .ret => 1
  | .letNum x _ _ e k | .setNum x e k | .send x e k => max (nameSize x) (max e.size k.size) + 1
  | .letLoad x _ a e k | .setLoad x a e k | .ask x a e k =>
    max (nameSize x) (max (nameSize a) (max e.size k.size)) + 1
  | .store a e f k => max (nameSize a) (max e.size (max f.size k.size)) + 1
  | .alloc a _ e h k => max (nameSize a) (max e.size (max h.size k.size)) + 1
  | .free a k => max (nameSize a) k.size + 1
  | .poll x _ p n h k => max (nameSize x) (max (nameSize p) (max n.log2 (max h.size k.size))) + 1
  | .ite c t k => max c.size (max t.size k.size) + 1
  | .alt c t e k => max c.size (max t.size (max e.size k.size)) + 1
  | .loop c is m b k => max c.size (max (listSize Cond.size is) (max m.size (max b.size k.size))) + 1
  | .assert c k => max c.size k.size + 1
  | .more _ _ xs es b e k =>
    max (listSize nameSize xs) (max (listSize Num.size es) (max b.size (max e.size k.size))) + 1

def Link.size (l : Link) : Nat := max (nameSize l.name) (nameSize l.party)

/-- The size of a domain with its `memory`. -/
def domainSize (d : Name × Nat) : Nat := max (nameSize d.1) d.2.log2

def Item.size (i : Item) : Nat := max (listSize nameSize i.names) (max (listSize Nat.log2 i.nums) i.body.size)

def Prog.size (p : Prog) : Nat :=
  max (listSize domainSize p.domains) (max (listSize nameSize p.parties) (max (listSize Link.size p.links)
    (max (nameSize p.entry) (max (nameSize p.home) (max p.body.size (listSize Item.size p.items))))))

/-! The searches: each asks `f` about every element up to the size `n` until one gets an answer. -/

/-- A search through the elements of `α` up to a size. -/
abbrev Search (α : Type) : Type 1 := Nat → {β : Type} → (α → Option β) → Option β

/-- The first answer about an element of the list. -/
def ofList {α β : Type} (f : α → Option β) : List α → Option β
  | [] => none
  | a :: l => f a <|> ofList f l

/-- The first answer about a number below `n`. -/
def belowNat {β : Type} (f : Nat → Option β) : Nat → Option β
  | 0 => none
  | n + 1 => f n <|> belowNat f n

def ofNat : Search Nat := fun n _ f => belowNat f (2 ^ (n + 1))

def ofBool {β : Type} (f : Bool → Option β) : Option β := ofList f [true, false]

/-- Every list whose elements the search `A` finds. -/
def ofLists {α : Type} (A : Search α) : Search (List α)
  | 0, _, f => f []
  | n + 1, _, f => f [] <|> A n fun a => ofLists A n fun l => f (a :: l)

def ofName : Search Name := ofLists fun _ _ f => belowNat (fun n => f (Char.ofNat n)) 0x110000

def ofNum : Search Num
  | 0, _, _ => none
  | n + 1, _, f =>
    (ofNat n fun k => f (.lit k)) <|> (ofName n fun x => f (.var x)) <|> (ofName n fun x => f (.len x)) <|>
    (ofNum n fun e => f (.paren e)) <|> (ofNum n fun e => ofList (fun t => f (.cast e t)) [.u64, .usize]) <|>
    ofList (fun o => ofNum n fun a => ofNum n fun b => f (.bin o a b))
      [.add, .sub, .mul, .div, .mod, .addW, .subW, .mulW]

def ofCmp : Search Cmp := fun n _ f =>
  ofList (fun o => ofNum n fun a => ofNum n fun b => f ⟨o, a, b⟩) [.eq, .ne, .lt, .le, .gt, .ge]

def ofCond : Search Cond := fun n _ f => ofCmp n fun c => ofLists ofCmp n fun cs => f ⟨c, cs⟩

/-- The memory orders. -/
def orders : List MemOrder := [.relaxed, .acquire, .release, .acquireRelease, .sequential]

/-- The statements of the thin forms. -/
def allForms : List Form :=
  [.start, .wait, .stop, .await, .lock] ++ orders.map .atomicLoad ++ orders.map .atomicStore ++
    orders.map .atomicSwap ++ orders.map .fence ++ [.lend true, .lend false, .revoke, .persist, .openEqual, .mac, .seal,
    .erase, .enter, .flush, .clock]

/-- The declarations of the thin forms. -/
def allKinds : List ItemKind :=
  [.worker, .locked, .atomic, .durable, .plain, .key, .reveal, .guess, .privacy, .secret, .isolated, .session,
   .terminates, .ends, .expected, .share, .budget, .deterministic, .faults, .openChannels]

/-- Every body. -/
def ofBody : Search Body
  | 0, _, _ => none
  | n + 1, _, f =>
    f .done <|> f .ret <|>
    (ofName n fun x => ofBool fun mu => ofList (fun t => ofNum n fun e => ofBody n fun k => f (.letNum x mu t e k))
      [none, some .u64, some .usize]) <|>
    (ofName n fun x => ofNum n fun e => ofBody n fun k => f (.setNum x e k)) <|>
    (ofName n fun x => ofBool fun mu => ofName n fun a => ofNum n fun e => ofBody n fun k =>
      f (.letLoad x mu a e k)) <|>
    (ofName n fun x => ofName n fun a => ofNum n fun e => ofBody n fun k => f (.setLoad x a e k)) <|>
    (ofName n fun a => ofNum n fun e => ofNum n fun v => ofBody n fun k => f (.store a e v k)) <|>
    (ofName n fun a => ofBool fun mu => ofNum n fun e => ofBody n fun h => ofBody n fun k =>
      f (.alloc a mu e h k)) <|>
    (ofName n fun a => ofBody n fun k => f (.free a k)) <|>
    (ofName n fun c => ofNum n fun e => ofBody n fun k => f (.send c e k)) <|>
    (ofName n fun p => ofName n fun q => ofNum n fun e => ofBody n fun k => f (.ask p q e k)) <|>
    (ofName n fun x => ofBool fun mu => ofName n fun p => ofNat n fun i => ofBody n fun h => ofBody n fun k =>
      f (.poll x mu p i h k)) <|>
    (ofCond n fun c => ofBody n fun t => ofBody n fun k => f (.ite c t k)) <|>
    (ofCond n fun c => ofBody n fun t => ofBody n fun e => ofBody n fun k => f (.alt c t e k)) <|>
    (ofCond n fun c => ofLists ofCond n fun is => ofNum n fun m => ofBody n fun b => ofBody n fun k =>
      f (.loop c is m b k)) <|>
    (ofCond n fun c => ofBody n fun k => f (.assert c k)) <|>
    ofList (fun m => if h : m.on = true then ofLists ofName n fun xs => ofLists ofNum n fun es => ofBody n fun b =>
      ofBody n fun e => ofBody n fun k => f (.more m h xs es b e k) else none) allForms

def ofLink : Search Link := fun n _ f => ofName n fun x => ofBool fun q => ofName n fun p => f ⟨x, q, p⟩

def ofDomain : Search (Name × Nat) := fun n _ f => ofName n fun x => ofNat n fun m => f (x, m)

def ofItem : Search Item := fun n _ f =>
  ofList (fun m => if h : m.on = true then ofLists ofName n fun xs => ofLists ofNat n fun ns => ofBody n fun b =>
    f ⟨m, h, xs, ns, b⟩ else none) allKinds

def ofProg : Search Prog := fun n _ f =>
  ofBool fun u => ofLists ofDomain n fun ds => ofLists ofName n fun ps => ofLists ofLink n fun ls =>
    ofName n fun e => ofName n fun h => ofBody n fun b => ofLists ofItem n fun is =>
      f ⟨u, ds, ps, ls, e, h, b, is⟩

/-- The largest size of a program: a deeper one is refused, as a text of too many characters is. -/
def sizeLimit : Nat := 2 ^ 24

end Gabbro.Core.Lang.M0a
