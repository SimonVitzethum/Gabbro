module

public import Core.Lang.M0a.Image.Shape
public import Core.Lang.M0a.Proofs.Image.Sim.Lines
public import Core.Lang.M0a.Proofs.Image.Sim.Word

/-
  One thread of machine S as the image sees it, and what it means that its code follows the lines of a tree: each move
  of the thread is an instruction without a mark, or a marked one or a call that is one step of the lines, for every
  answer the contract lets the host give.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref

/-- A thread: the next instruction, its registers and flags, the memory as it reads it, and the mapped ranges. -/
structure Pt where
  rip : Nat
  reg : S.GReg → Nat
  flags : S.Flags
  view : S.Bytes
  mapped : List (Nat × Nat)

/-- The address of an operand. -/
def Pt.addr (p : Pt) (o : S.Mem) : Nat := S.word (p.reg o.base + o.disp)
/-- A register is set. -/
def Pt.set (p : Pt) (r : S.GReg) (v : Nat) : Pt := { p with reg := fun q => if q = r then S.word v else p.reg q }
/-- On to the next instruction. -/
def Pt.next (p : Pt) : Pt := { p with rip := p.rip + 1 }

/-- An instruction without a call or a fence; `fr` are the flags it leaves undefined. -/
def Pt.after (p : Pt) (fr : S.Flags) : S.SInstr → Pt
  | .movRI d n => (p.set d n).next
  | .movRR d s => (p.set d (p.reg s)).next
  | .load d o => (p.set d (S.read64 p.view (p.addr o))).next
  | .store o s => { p.next with view := S.Pending.apply ⟨p.addr o, S.bytesOf (p.reg s)⟩ p.view }
  | .alu o d s => { (p.set d (o.eval (p.reg d) (p.reg s))).next with flags := S.aluFlags fr o (p.reg d) (p.reg s) }
  | .div s =>
    { ((p.set .rax ((p.reg .rdx * S.wordMod + p.reg .rax) / p.reg s)).set .rdx
        ((p.reg .rdx * S.wordMod + p.reg .rax) % p.reg s)).next with flags := fr }
  | .cmp a b => { p.next with flags := S.cmpFlags (p.reg a) (p.reg b) }
  | .jmp t => { p with rip := t }
  | .jcc cc t => if cc.holds p.flags then { p with rip := t } else p.next
  | .setcc d cc => (p.set d (S.word (p.reg d / 256 * 256 + if cc.holds p.flags then 1 else 0))).next
  | _ => p

/-- The instructions `Pt.after` runs. -/
def simple : S.SInstr → Bool
  | .movRI .. | .movRR .. | .load .. | .store .. | .alu .. | .div .. | .cmp .. | .jmp .. | .jcc .. | .setcc .. => true
  | _ => false

/-- The image of one context: its instructions with their marks, the words of private memory its lines use, the register
    of the size of each cell, whether it may wait for the host, the first word of its private memory, the first word
    behind that of all contexts, how many words it marks as private, and what its lines know of other contexts. -/
structure Img where
  code : Nat → Option (S.SInstr × Option S.SOp)
  own : Nat
  size : Nat → Nat
  waits : Prop
  base : Nat
  top : Nat
  marked : Nat
  yard : Option Yard

/-- The image of a program of one context: all private memory is that of its lines. -/
structure Img.Alone (I : Img) : Prop where
  base : I.base = ownWord
  top : I.top = ownWord + I.own
  marked : I.marked = I.own
  yard : I.yard = none

/-- What stands around the lines of the context. -/
def Img.ends (I : Img) : Around := ⟨(ownEnd I.marked).mark, I.yard⟩

/-- The word register `a` of the text names where it is the handle of a lock. -/
def Img.cell (I : Img) (a : Nat) : Option Nat := I.yard.bind (·.cell a)

theorem Img.cell_none {I : Img} (h : I.yard = none) (a : Nat) : I.cell a = none := by rw [Img.cell, h]; rfl

/-- Where a program is between two marks that belong together: before private memory is marked, in its lines, between
    the call that made a room and its mark, between the mark that ends a room and the call that gives it back, after the
    end of private memory, or between the call that grants the memory of a place and the mark of its room. -/
inductive Due where
  | before
  | no
  | room (b n : Nat)
  | gone (b n : Nat)
  | left
  | granted

/-- What is due where a line shows the mark `op`: the room of a place begins only where its memory is granted. -/
def dueAt : S.SOp → Due
  | .alloc .. => .granted
  | _ => .no

theorem dueAt_room {o : S.SOp} (b n : Nat) : dueAt o ≠ .room b n := by cases o <;> exact nofun

theorem dueAt_gone {o : S.SOp} (b n : Nat) : dueAt o ≠ .gone b n := by cases o <;> exact nofun

/-- An access of the program to memory of its own: a word of private memory or of a room it has. -/
def Reaches (I : Img) (u : Mid) (d : Due) (a : Nat) : Prop :=
  d = .no ∧ ∃ l, a = 8 * l ∧ ∃ c, c ∈ (I.base, I.own) :: u.rooms ∧ c.1 ≤ l ∧ l < c.1 + c.2

/-- An access of the program to shared memory: the place of a lock it holds, behind a handle that is there. -/
def Lends (I : Img) (u : Mid) (d : Due) (a : Nat) : Prop :=
  d = .no ∧ ∃ x l, I.cell x = some l ∧ u.regs.mine x ≠ none ∧ u.regs.arr x ≠ none ∧ a = 8 * l

/-- The instruction neither traps nor touches memory the program does not have. -/
def Allowed (I : Img) (u : Mid) (d : Due) (p : Pt) : S.SInstr → Prop
  | .load _ o | .store o _ => Reaches I u d (p.addr o)
  | .div s => p.reg s ≠ 0 ∧ (p.reg .rdx * S.wordMod + p.reg .rax) / p.reg s < S.wordMod
  | _ => True

/-- The instruction is an access to shared memory the program has. -/
def LendsBy (I : Img) (u : Mid) (d : Due) (p : Pt) : S.SInstr → Prop
  | .load _ o | .store o _ => Lends I u d (p.addr o)
  | _ => False

/-- The mark `op`, whose operands the thread `p` holds, is that of the line `x`, with the exchanges `ev`: a point of the
    order, the place of a lock that goes to another context, or a place whose room begins. -/
inductive Shows (I : Img) (p : Pt) (R : Regs) : Extra → List Exchange → S.SOp → Prop
  | mark {n : Nat} : Shows I p R (.mark n) [.mark n] (.mark n)
  | require {n : Nat} : Shows I p R (.require n) [.require n] (.require n)
  | share {a c : Nat} {t b : S.GReg} {y : Yard} : I.yard = some y → p.reg b = S.word (8 * y.home a) →
      p.reg t = R.num c → Shows I p R (.share a c) [.hand a (R.num c)] (.give t b true true)
  | grant {a c : Nat} {t b : S.GReg} {y : Yard} : I.yard = some y → p.reg b = S.word (8 * y.home a) →
      p.reg t = R.num c → Shows I p R (.grant a c) [.back a] (.give t b false true)
  | place {a s w c : Nat} {r z : S.GReg} : I.cell a = some c → p.reg r = 8 * c → p.reg z = 8 →
      Shows I p R (.allocL a s w 0 0 a) [.room 1 true] (.alloc r z 0 0 a)

/-- The mark `op` is a step of the lines from `u` to `v`: that of a line of the thin forms, or the end of the room of
    a place. -/
inductive Notes (I : Img) (p : Pt) : Mid → S.SOp → Mid → Prop
  | more {R V : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {x : Extra} {on : x.on = true} {k : KCode} {K : List KCode}
      {ev : List Exchange} {op : S.SOp} : x.Does R ev V → Shows I p R x ev op →
      Notes I p ⟨R, B, L, .atom (.more x on) k, K, false⟩ op ⟨V, B, L, k, K, false⟩
  | free {R : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {a c : Nat} {ws : List Nat} {k : KCode} {K : List KCode}
      {r : S.GReg} : I.cell a = some c → R.arr a = some ws → p.reg r = 8 * c →
      Notes I p ⟨R, B, L, .atom (.free a) k, K, false⟩ (.finishRegion r true) ⟨R.setArr a none, B, L, k, K, false⟩

/-- The host refuses the room of a place, which is a step of the lines from `u` to `v` that no mark shows. -/
inductive Refuses (I : Img) : Mid → Mid → Prop
  | place {R V : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {a s w c : Nat}
      {on : (Extra.allocL a s w 0 0 a).on = true} {k : KCode} {K : List KCode} : I.cell a = some c →
      (Extra.allocL a s w 0 0 a).Does R [.room 1 false] V →
      Refuses I ⟨R, B, L, .atom (.more (.allocL a s w 0 0 a) on) k, K, false⟩ ⟨V, B, L, k, K, false⟩

/-- What a call leaves: `r` in `rax`, and words nobody relies on in `rcx` and `r11`. -/
def Pt.answer (p : Pt) (r c e : Nat) : Pt := (((p.set .rax r).set .rcx c).set .r11 e).next

/-- One move of the thread; `T` holds after it. -/
inductive Takes (I : Img) (T : Mid → Due → Pt → Prop) : Mid → Due → Pt → Prop where
  | go {u : Mid} {d : Due} {p : Pt} {i : S.SInstr} : I.code p.rip = some (i, none) → simple i = true →
      Allowed I u d p i → (∀ fr, T u d (p.after fr i)) → Takes I T u d p
  | held {u v : Mid} {p : Pt} {r g : S.GReg} {n : Nat} : I.code p.rip = some (.movRI g n, some (.clause r)) →
      p.reg r ≠ 0 → u.Step (some .held) v → T v .no (p.set g n).next → Takes I T u .no p
  | drop {u v : Mid} {p : Pt} {r g : S.GReg} {n b s : Nat} :
      I.code p.rip = some (.movRI g n, some (.finishRegion r true)) →
      p.reg r = 8 * b → u.Step (some (.drop b s)) v → (8 * b, 8 * s) ∈ p.mapped → (b, s) ∈ u.rooms →
      (∀ c ∈ v.rooms, Off (b, s) c) → T v (.gone b s) (p.set g n).next →
      (∀ a k, u.now = .atom (.free a) k → I.cell a = none) → Takes I T u .no p
  | given {u : Mid} {p : Pt} {r l g : S.GReg} {n b s : Nat} :
      I.code p.rip = some (.movRI g n, some (.alloc r l 0 0 0)) →
      p.reg r = 8 * b → p.reg l = 8 * s → T u .no (p.set g n).next → Takes I T u (.room b s) p
  | enter {u : Mid} {p : Pt} {r l g : S.GReg} {n : Nat} :
      I.code p.rip = some (.movRI g n, some (.alloc r l 0 S.privateKind 0)) →
      p.reg r = 8 * I.base → p.reg l = 8 * I.marked → I.marked ≠ 0 → T u .no (p.set g n).next → Takes I T u .before p
  | leave {u : Mid} {p : Pt} {r g : S.GReg} {n : Nat} : I.code p.rip = some (.movRI g n, some (.finishPrivate r)) →
      p.reg r = 8 * I.base → I.marked ≠ 0 → T u .left (p.set g n).next → Takes I T u .no p
  | map {u : Mid} {p : Pt} {n : Nat} : I.code p.rip = some (.syscall, none) → p.reg .rax = 2 → p.reg .rdi = 8 * n →
      0 < n → n ≤ mapWords →
      (∀ b c e, Maps b n → (∀ q ∈ p.mapped, 8 * b + 8 * n ≤ q.1 ∨ q.1 + q.2 ≤ 8 * b) →
        ∃ v, u.Step (some (.room b n)) v ∧ T v (.room b n)
          { p.answer (8 * b) c e with view := S.zeroed p.view (8 * b) (8 * n), mapped := (8 * b, 8 * n) :: p.mapped }) →
      (∃ v, u.Step (some (.noRoom n)) v ∧ ∀ r c e, r < 2 ^ 64 → (∀ b, r = 8 * b → ¬ Maps b n) →
        T v .no (p.answer r c e)) → Takes I T u .no p
  | unmap {u : Mid} {p : Pt} {b n : Nat} : I.code p.rip = some (.syscall, none) → p.reg .rax = 10 →
      p.reg .rdi = 8 * b → p.reg .rsi = 8 * n → (∀ r c e, r < 2 ^ 64 → T u .no (p.answer r c e)) →
      (∀ c e, T u .no { p.answer 0 c e with mapped := p.mapped.erase (8 * b, 8 * n) }) → Takes I T u (.gone b n) p
  | send {u v : Mid} {p : Pt} {c x : Nat} : I.code p.rip = some (.syscall, none) → p.reg .rax = 1 → p.reg .rdi = c →
      p.reg .rsi = c → p.reg .rdx = x → p.reg .r10 = 0 → p.reg .r8 = 0 → u.Step (some (.send c x)) v →
      (∀ r c e, r < 2 ^ 64 → T v .no (p.answer r c e)) → Takes I T u .no p
  | look {u : Mid} {p : Pt} {q : Nat} : I.code p.rip = some (.syscall, none) → p.reg .rax = 9 → p.reg .rdi = q →
      p.reg .rdx = 1 →
      (∀ w, w < 2 ^ 64 → ∃ v, u.Step (some (.look q (some w))) v ∧ ∀ c e, T v .no (p.answer w c e)) →
      (∃ v, u.Step (some (.look q none)) v ∧ ∀ c e, T v .no
        ((((p.set .rax 0).set .rdx 0).set .rcx c).set .r11 e).next) → Takes I T u .no p
  | wait {u : Mid} {p : Pt} {q : Nat} : I.code p.rip = some (.syscall, none) → I.waits → p.reg .rax = 0 →
      p.reg .rdi = q →
      (∀ w, w < 2 ^ 64 → ∃ v, u.Step (some (.look q (some w))) v ∧ ∀ c e, T v .no (p.answer w c e)) →
      (∃ v, u.Step (some (.look q none)) v ∧ ∀ c e, T v .no (p.answer (2 ^ 64 - 4) c e)) → Takes I T u .no p
  | exit {u v : Mid} {d : Due} {p : Pt} : I.code p.rip = some (.syscall, none) → p.reg .rax = 4 →
      d = .left ∨ d = .no ∧ I.marked = 0 → u.rooms = [] → u.Step none v → v.over = true →
      I.yard = none → Takes I T u d p
  | lent {u : Mid} {d : Due} {p : Pt} {i : S.SInstr} : I.yard ≠ none → I.code p.rip = some (i, some .shared) →
      simple i = true → LendsBy I u d p i → (∀ fr, T u d (p.after fr i)) → Takes I T u d p
  | noted {u v : Mid} {d : Due} {p : Pt} {g : S.GReg} {n : Nat} {o : S.SOp} : I.yard ≠ none →
      I.code p.rip = some (.movRI g n, some o) → Notes I p u o v → d = dueAt o → T v .no (p.set g n).next →
      Takes I T u d p
  /-- The host is asked for the memory of a place. One answer grants it, and the lines stay where they are; with any
      other one they go on without the room. -/
  | asked {u : Mid} {p : Pt} : I.yard ≠ none → I.code p.rip = some (.syscall, none) → p.reg .rax = commitCall →
      (∀ c e, T u .granted (p.answer committed c e)) →
      (∃ v, Refuses I u v ∧ ∀ r c e, r < 2 ^ 64 → r ≠ committed → T v .no (p.answer r c e)) → Takes I T u .no p

theorem Takes.mono {I : Img} {T T' : Mid → Due → Pt → Prop} (h : ∀ u d p, T u d p → T' u d p) {u : Mid} {d : Due}
    {p : Pt} (ht : Takes I T u d p) : Takes I T' u d p := by
  cases ht with
  | go h1 h2 h3 h4 => exact .go h1 h2 h3 fun fr => h _ _ _ (h4 fr)
  | held h1 h2 h3 h4 => exact .held h1 h2 h3 (h _ _ _ h4)
  | drop h1 h2 h3 h4 h5 h6 h7 h8 => exact .drop h1 h2 h3 h4 h5 h6 (h _ _ _ h7) h8
  | given h1 h2 h3 h4 => exact .given h1 h2 h3 (h _ _ _ h4)
  | enter h1 h2 h3 h4 h5 => exact .enter h1 h2 h3 h4 (h _ _ _ h5)
  | leave h1 h2 h3 h4 => exact .leave h1 h2 h3 (h _ _ _ h4)
  | map h1 h2 h3 h4 h5 h6 h7 =>
    exact .map h1 h2 h3 h4 h5 (fun b c e hm hq => let ⟨v, h8, h9⟩ := h6 b c e hm hq; ⟨v, h8, h _ _ _ h9⟩)
      (let ⟨v, h8, h9⟩ := h7; ⟨v, h8, fun r c e hr hb => h _ _ _ (h9 r c e hr hb)⟩)
  | unmap h1 h2 h3 h4 h5 h6 =>
    exact .unmap h1 h2 h3 h4 (fun r c e hr => h _ _ _ (h5 r c e hr)) fun c e => h _ _ _ (h6 c e)
  | send h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact .send h1 h2 h3 h4 h5 h6 h7 h8 fun r c e hr => h _ _ _ (h9 r c e hr)
  | look h1 h2 h3 h4 h5 h6 =>
    exact .look h1 h2 h3 h4 (fun w hw => let ⟨v, h7, h8⟩ := h5 w hw; ⟨v, h7, fun c e => h _ _ _ (h8 c e)⟩)
      (let ⟨v, h7, h8⟩ := h6; ⟨v, h7, fun c e => h _ _ _ (h8 c e)⟩)
  | wait h1 h2 h3 h4 h5 h6 =>
    exact .wait h1 h2 h3 h4 (fun w hw => let ⟨v, h7, h8⟩ := h5 w hw; ⟨v, h7, fun c e => h _ _ _ (h8 c e)⟩)
      (let ⟨v, h7, h8⟩ := h6; ⟨v, h7, fun c e => h _ _ _ (h8 c e)⟩)
  | exit h1 h2 h3 h4 h5 h6 h7 => exact .exit h1 h2 h3 h4 h5 h6 h7
  | lent h1 h2 h3 h4 h5 => exact .lent h1 h2 h3 h4 fun fr => h _ _ _ (h5 fr)
  | noted h1 h2 h3 h4 h5 => exact .noted h1 h2 h3 h4 (h _ _ _ h5)
  | asked h1 h2 h3 h4 h5 =>
    exact .asked h1 h2 h3 (fun c e => h _ _ _ (h4 c e))
      (let ⟨v, h6, h7⟩ := h5; ⟨v, h6, fun r c e h8 h9 => h _ _ _ (h7 r c e h8 h9)⟩)

/-- A step of the lines no instruction shows: one without a deed, a question, or a room larger than any host has. -/
def Quiet : Option Deed → Prop
  | none | some (.ask _) => True
  | some (.noRoom n) => mapWords < n
  | _ => False

/-- `T` holds after finitely many moves on every way, while the lines go along. -/
inductive Leads (I : Img) (T : Mid → Due → Pt → Prop) : Mid → Due → Pt → Prop where
  | here {u : Mid} {d : Due} {p : Pt} : T u d p → Leads I T u d p
  | quiet {u v : Mid} {e : Option Deed} {d : Due} {p : Pt} : u.Step e v → Quiet e → Leads I T v d p → Leads I T u d p
  | move {u : Mid} {d : Due} {p : Pt} (T' : Mid → Due → Pt → Prop) : Takes I T' u d p →
      (∀ u d p, T' u d p → Leads I T u d p) → Leads I T u d p

theorem Leads.take {I : Img} {T : Mid → Due → Pt → Prop} {u : Mid} {d : Due} {p : Pt} (h : Takes I (Leads I T) u d p) :
    Leads I T u d p := .move _ h fun _ _ _ => id

theorem Leads.trans {I : Img} {T T' : Mid → Due → Pt → Prop} {u : Mid} {d : Due} {p : Pt} (h : Leads I T u d p)
    (ht : ∀ u d p, T u d p → Leads I T' u d p) : Leads I T' u d p := by
  induction h with
  | here h => exact ht _ _ _ h
  | quiet h1 h2 _ ih => exact .quiet h1 h2 ih
  | move T' h _ ih => exact .move T' h ih

end Gabbro.Core.Lang.M0a.OnS
