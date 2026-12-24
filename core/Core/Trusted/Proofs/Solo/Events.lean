module

public import Core.Trusted.Proofs.Solo.Walk

/-
  Executions of machine B with one program context, context 0, whose text allocates, frees, loads, stores, sends, asks
  and asserts, among outside parties that reach only memory of their own. `Solo` is the shape of their events.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {hw : Hw}

/-- What the program context does. -/
inductive Main (x : Execution) : Ev → Prop
  | recv (m : Message) : m.label = 0 → m.payload < 2 ^ 64 → Main x (.recv 0 m)
  | tick (d : Nat) (r : Bool) : Main x (.tick 0 d r)
  | touch (cell w : Nat) : Main x (.touch 0 cell w)
  | spec (pc n cell w : Nat) (sc : List TChoice) (d : Nat) : Main x (.spec 0 pc n cell w sc d)
  | alloc (b n g o d sh : Nat) : Main x (.alloc 0 b n g o 0 .data 0 d (fun _ => some (0, 1)) sh)
  | fail (n l : Nat) (k : CellKind) (pu d : Nat) (ly : Nat → Option (Nat × Nat)) (ex : Bool) (o sh : Nat) :
      Main x (.allocFail 0 n l k pu d ly ex o sh)
  | free (h : Handle) (d sh : Nat) : Main x (.free 0 h d sh)
  | load (h : Handle) (l v : Nat) (rf : Option Nat) (d : Nat) : ReadValue x l rf v →
      Main x (.access h ⟨0, .read, l, .na, v, rf, 1, 0, 0, {}, none, none⟩ none d)
  | store (h : Handle) (l v lb d : Nat) :
      Main x (.access h ⟨0, .write, l, .na, v, none, 1, 0, lb, {}, none, none⟩ none d)
  | send (m : Message) (ch : Nat) : Main x (.send 0 m ch false none)
  | ask (q : Nat) : Main x (.ask 0 q)
  | clause (b : Bool) : Main x (.clause 0 b)
  | stop (sh : Nat) : Main x (.endCtx 0 sh)

/-- What an outside party does at event `i`. -/
inductive Side (x : Execution) (hw : Hw) (i : Nat) : Ev → Prop
  | recv (c : Ctx) (m : Message) : c ≠ 0 → m.label = 0 → m.payload < 2 ^ 64 → Side x hw i (.recv c m)
  | access (h : Handle) (e : Event) : e.ctx ≠ 0 → (e.kind = .write ∨ e.kind = .read) → e.order = .rlx → e.label = 0 →
      (e.kind = .read → ReadValue x e.loc e.rf e.value) → (e.kind = .write → h.write = true) → e.value < 2 ^ 64 →
      (∃ h', h'.base = h.base ∧ h'.gen = h.gen ∧ x.Holds e.ctx h' i ∧ (h' = h ∨ ∃ r, r < i ∧ x.Ends r h.base h.gen)) →
      (∃ n c' size o lb k pu du ly shp, x.event n = some (.alloc c' h.base size h.gen o lb k pu du ly shp) ∧
        OnPages hw h.base size e.loc ∧ (¬ x.EndedBefore h.base h.gen i → h.base ≤ e.loc → e.loc < h.base + size →
          ly (e.loc - h.base) = none ∨ ly (e.loc - h.base) = some (e.ty, e.width))) →
      e.part = {} → e.base = none → e.exch = none → Side x hw i (.access h e none 0)
  | alloc (c : Ctx) (b n g pu : Nat) (kd : CellKind) : c ≠ 0 → 0 < n → b % hw.pageWords = 0 → n % hw.pageWords = 0 →
      b + n ≤ 2 ^ 64 → (kd = .data ∨ kd = .device) → Side x hw i (.alloc c b n g (x.domain0 c) 0 kd pu 0 (rawLayout n)
          0)
  | grant (c d : Ctx) (h : Handle) : c ≠ 0 → x.Holds c h i → x.LiveAt i h.base h.gen →
      Side x hw i (.grant c d h none 0)
  | share (c d : Ctx) (h : Handle) : c ≠ 0 → x.Holds c h i → x.LiveAt i h.base h.gen →
      Side x hw i (.share c d h 0)
  | flush (c : Ctx) (l g : Nat) : c ≠ 0 → Side x hw i (.flushDev c l g)

/-- What the hardware does. -/
inductive Bare : Ev → Prop
  | crash : Bare .crash
  | noise (cell w : Nat) : Bare (.noise cell w)
  | writeBack (l : Nat) : Bare (.writeBack l)
  | jump (c d : Nat) : Bare (.clockJump c d)

/-- An execution with one program context among outside parties that reach only memory of their own. -/
structure Solo (x : Execution) (hw : Hw) : Prop where
  wf : x.WellFormed
  rt : Runtime x
  dur : x.durRegion = none
  pages : hw.pageWords ≠ 0
  ev : ∀ i e, x.event i = some e → Main x e ∨ Side x hw i e ∨ Bare e

end Gabbro.Core.Axiomatic
