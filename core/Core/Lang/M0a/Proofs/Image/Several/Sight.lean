module

public import Core.Lang.M0a.Proofs.Image.Several.Stays

/-
  What one thread of S sees of a run (`Sight`): its registers, the bytes it owns and what it reads there, and where it
  stands at each lock. Nothing another thread does changes it (`Sees.stays`), nor does an arrival from its own buffer
  (`Sees.drained`). So a text can be followed thread by thread, each as if it ran alone.
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

/-- The thread without its buffer, and not waiting. -/
def norm (t : Thread) : Thread := { t with buf := [], blocked := false }

open Classical in
/-- The bytes `P` of memory, and zero elsewhere. -/
noncomputable def mask (P : Nat → Prop) (m : Bytes) : Bytes := fun b => if P b then m b else 0

/-- A thread another one started: where it began, and what it leaves at its end, of the bytes it then owns and what they
    hold. -/
structure Kid where
  entry : Nat
  brings : (Nat → Prop) → Bytes → Prop

/-- What a thread has agreed with others: what it leaves at its own end, and the threads it started. -/
structure Deal where
  due : (Nat → Prop) → Bytes → Prop
  kids : Nat → Option Kid

/-- After the start of thread `j`. -/
def Deal.started (d : Deal) (j : Nat) (K : Kid) : Deal := { d with kids := Function.update d.kids j (some K) }

/-- A thread that was waited for: it leaves nothing any more. -/
def Kid.spent (K : Kid) : Kid := ⟨K.entry, fun own _ => ∀ b, ¬ own b⟩

/-- After the wait for thread `j`. -/
def Deal.joined (d : Deal) (j : Nat) : Deal := { d with kids := Function.update d.kids j ((d.kids j).map Kid.spent) }

/-- What a thread sees: itself, the bytes it owns, what it reads in them, where it stands at each lock, whether its
    buffer is empty, whether it is the only thread that runs, and what it has agreed with others. -/
structure Sight where
  t : Thread
  own : Nat → Prop
  val : Bytes
  stand : Nat → Stand
  clean : Prop
  alone : Prop
  deal : Deal

/-- Thread `k` sees `σ` before the step `n`, in the state `s` with the books `B`. -/
structure Sees (tr : STrace) (img : SImage) (n : Nat) (B : Book) (s : SState) (k : Nat) (t : Thread) (σ : Sight) :
    Prop where
  self : σ.t = norm t
  own : ∀ b, σ.own b ↔ B.own b = some k
  val : σ.val = mask σ.own (t.view s.mem)
  stand : ∀ l, Stands tr img n (B.ring l) k (σ.stand l)
  clean : σ.clean → t.buf = []
  alone : σ.alone → ∀ j, B.live j ↔ j = k

variable {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {B B' : Book} {g : Ring}
  {a b i j k l m n nn r rip w v : Nat} {args : List Nat} {s s' : SState} {t t' : Thread} {p : Pending} {e e' : SEv}
  {x : Nat → Option Nat} {P Q : Nat → Prop} {σ : Sight} {mem mem' : Bytes}

theorem mask_in (h : P b) : mask P mem b = mem b := if_pos h

theorem mask_out (h : ¬ P b) : mask P mem b = 0 := if_neg h

theorem mask_congr (h : ∀ b, P b → mem b = mem' b) : mask P mem = mask P mem' := by
  funext b
  by_cases hb : P b
  · rw [mask_in hb, mask_in hb, h b hb]
  · rw [mask_out hb, mask_out hb]

theorem mask_mask (h : ∀ b, P b → Q b) : mask P (mask Q mem) = mask P mem :=
  mask_congr fun b hb => mask_in (h b hb)

/-- What a buffer shows at one byte hangs on memory at that byte. -/
theorem fold_at : ∀ {buf : List Pending} {mem mem' : Bytes}, mem b = mem' b →
    buf.foldl (fun m p => p.apply m) mem b = buf.foldl (fun m p => p.apply m) mem' b
  | [], _, _, h => h
  | p :: buf, mem, mem', h => by
    refine fold_at (buf := buf) (mem := p.apply mem) (mem' := p.apply mem') ?_
    show (if _ then _ else mem b) = (if _ then _ else mem' b)
    rw [h]

theorem view_at (h : mem b = mem' b) : t.view mem b = t.view mem' b := fold_at h

/-- The events of a run with nothing from the outside but answers, and with looks and waits that end without one: no
    fault, no crash and no trap. -/
def Tame : SEv → Prop
  | .exec .. | .drain .. | .wait _ | .miss _ | .intr _ | .flush .. | .evict _ | .spec .. | .sampled .. | .flushDone ..
  | .offer ..
  | .evictTorn .. | .flushTorn .. | .giveWin .. | .clockJump _ => True
  | .call _ _ _ _ ps => ps = []
  | _ => False

theorem Tame.calm (h : Tame e) : Calm e := by cases e <;> first | exact h | exact h.elim

/-- A thread is left alone by a calm step of another. -/
theorem other_thread (hs : SStep img.code os hw s e s') (hc : Calm e) (he : Else e k) (h : s.threads k = some t) :
    s'.threads k = some t := by
  have upd : ∀ {j : Nat} {u' : Thread} {z : SState}, j ≠ k →
      z.threads = (fun x => if x = j then some u' else s.threads x) → z.threads k = some t := by
    intro j u' z h1 h2
    rw [h2]
    exact (if_neg fun h3 => h1 h3.symm).trans h
  have ne : ∀ {j}, evOf e = some j → j ≠ k := fun h1 h2 => he (h1.trans (congrArg some h2))
  cases hs with
  | exec h1 => exact upd (ne rfl) (by rfl)
  | drain h1 => exact upd (ne rfl) (by rfl)
  | @call j r t' ps h1 =>
    refine (if_neg fun h2 => ne (j := j) rfl h2.symm).trans ?_
    cases h7 : os.spawn s.hist (t'.reg .rax) t'.args with
    | none => exact h
    | some x =>
      refine (if_neg fun h8 => ?_).trans h
      rw [h] at h8
      cases h8.1
  | wait h1 => exact upd (ne rfl) (by rfl)
  | intr h1 => exact upd (ne rfl) (by rfl)
  | miss h1 => exact upd (ne rfl) (by rfl)
  | flush h1 => exact upd (ne rfl) (by rfl)
  | glitch _ _ h1 => exact upd (ne rfl) (by rfl)
  | _ => first | exact hc.elim | exact h

/-- The only thread that runs stays the only one while no thread steps. -/
theorem Act.lives (h : Act tr img os W n B s e s' B') (hw' : World tr img W n B s) (hn : tr[n]? = some (s, e))
    (hs : SStep img.code os hw s e s') (hcr : e ≠ .crash) (he : Else e k) (h1 : ∀ j, B.live j ↔ j = k) :
    ∀ j, B'.live j ↔ j = k := by
  have call : ∀ {j nn args r}, e = .call j nn args r [] → False := by
    rintro j nn args r rfl
    have hk : tr.thread n = some j := by rw [STrace.thread, hn]; rfl
    exact he (congrArg some ((h1 j).mp (hw'.acting hn hs rfl hk)))
  cases h with
  | start P h2 => exact (call h2).elim
  | finish h2 => exact (call h2).elim
  | crash h2 => exact absurd h2 hcr
  | _ => exact h1

/-- What a running thread sees stays while others move. -/
theorem Sees.stays (h : Sees tr img n B s k t σ) (ha : Act tr img os W n B s e s' B') (ho : Ordered tr img W n B x)
    (hw' : World tr img W n B s) (hn : tr[n]? = some (s, e)) (hs : SStep img.code os hw s e s') (hcr : e ≠ .crash)
    (hk : B.live k) (he : Else e k) : Sees tr img (n + 1) B' s' k t σ where
  self := h.self
  own b := (h.own b).trans (ha.owns ho hw' hn hcr (.inl hk) he b).symm
  val := h.val.trans (mask_congr fun b hb => view_at (ha.keeps ho hw' hs hcr he ((h.own b).mp hb)).symm)
  stand l := ha.stands ho hn hcr hk he l (h.stand l)
  clean := h.clean
  alone h1 := ha.lives hw' hn hs hcr he (h.alone h1)

/-- What a thread sees stays when a store of its own arrives. -/
theorem Sees.drained (h : Sees tr img n B s k t σ) (ht : s.threads k = some t)
    (hs : SStep img.code os hw s (.drain k p) s') {pend : Nat → List Nat} :
    ∃ t', s'.threads k = some t' ∧ t'.done = t.done ∧
      Sees tr img (n + 1) ⟨B.own, B.ring, pend, B.live, B.done⟩ s' k t' σ := by
  cases hs with
  | @drain _ t₁ _ rest h1 h2 =>
    cases ht.symm.trans h1
    refine ⟨{ t with buf := rest }, if_pos rfl, rfl, h.self, h.own, h.val.trans ?_, fun l => (h.stand l).mono,
      fun h3 => ?_, h.alone⟩
    · refine mask_congr fun b _ => ?_
      show t.buf.foldl _ s.mem b = rest.foldl _ (p.apply s.mem) b
      rw [h2]
      rfl
    · cases (h.clean h3).symm.trans h2

/-- The eight bytes an instruction loads or stores. -/
def reach (t : Thread) : SInstr → Option Nat
  | .load _ o | .store o _ => some (t.addr o)
  | _ => none

/-- The instruction is no locked one, no call and no flush of a line. -/
def Local (i : SInstr) : Prop :=
  (∀ o r, i ≠ .xchg o r ∧ i ≠ .cmpxchg o r) ∧ i ≠ .syscall ∧ ∀ o, i ≠ .clflush o

/-- A local instruction does to what its thread sees what it does to the thread alone with the bytes it owns. -/
theorem exec_alone {start : Nat} {i : SInstr} (h : Exec hw start mem t i t' mem') (hl : Local i)
    (ho : ∀ a, reach t i = some a → ∀ b, a ≤ b → b < a + 8 → P b) :
    mem' = mem ∧ ∃ t₁ m₁, Exec hw start (mask P (t.view mem)) (norm t) i t₁ m₁ ∧ norm t₁ = norm t' ∧
      mask P (t₁.view m₁) = mask P (t'.view mem) := by
  have same : ∀ {t₁ : Thread}, t₁.buf = [] → t'.buf = t.buf →
      mask P (t₁.view (mask P (t.view mem))) = mask P (t'.view mem) := by
    intro t₁ h1 h2
    rw [Thread.view, h1]
    show mask P (mask P _) = _
    rw [mask_mask fun _ h => h, Thread.view, Thread.view, h2]
  cases h with
  | movRI d c => exact ⟨rfl, _, _, .movRI d c, rfl, same rfl rfl⟩
  | movRR d c => exact ⟨rfl, _, _, .movRR d c, rfl, same rfl rfl⟩
  | load d o =>
    refine ⟨rfl, _, _, .load d o, ?_, same rfl rfl⟩
    have h1 : read64 (mask P (t.view mem)) (t.addr o) = read64 (t.view mem) (t.addr o) :=
      read64_congr fun b h2 h3 => mask_in (ho _ rfl b h2 h3)
    show norm ((norm t).set d (read64 (mask P (t.view mem)) (t.addr o))).next = _
    rw [h1]
    rfl
  | store o c =>
    refine ⟨rfl, _, _, .store o c, rfl, ?_⟩
    show mask P (Pending.apply ⟨t.addr o, bytesOf (t.reg c)⟩ (mask P (t.view mem))) =
      mask P ((t.buf ++ [(⟨t.addr o, bytesOf (t.reg c)⟩ : Pending)]).foldl
        (fun (m : Bytes) (p : Pending) => p.apply m) mem)
    rw [List.foldl_append]
    refine mask_congr fun b hb => ?_
    show (if _ then _ else mask P (t.view mem) b) = (if _ then _ else t.view mem b)
    rw [mask_in hb]
  | alu o d c free => exact ⟨rfl, _, _, .alu o d c free, rfl, same rfl rfl⟩
  | div c free h1 h2 => exact ⟨rfl, _, _, .div c free h1 h2, rfl, same rfl rfl⟩
  | cmp a c => exact ⟨rfl, _, _, .cmp a c, rfl, same rfl rfl⟩
  | jmp c => exact ⟨rfl, _, _, .jmp c, rfl, same rfl rfl⟩
  | jccTaken cc c h1 => exact ⟨rfl, _, _, .jccTaken cc c h1, rfl, same rfl rfl⟩
  | jccNext cc c h1 => exact ⟨rfl, _, _, .jccNext cc c h1, rfl, same rfl rfl⟩
  | xchg o c => exact absurd rfl (hl.1 o c).1
  | cmpxchgEq o c => exact absurd rfl (hl.1 o c).2
  | cmpxchgNe o c => exact absurd rfl (hl.1 o c).2
  | mfence h1 => exact ⟨rfl, _, _, .mfence rfl, rfl, same rfl rfl⟩
  | hash d a c u => exact ⟨rfl, _, _, .hash d a c u, rfl, same rfl rfl⟩
  | setcc d cc v h1 h2 => exact ⟨rfl, _, _, .setcc d cc v h1 h2, rfl, same rfl rfl⟩
  | mac d c a u => exact ⟨rfl, _, _, .mac d c a u, rfl, same rfl rfl⟩
  | lfence => exact ⟨rfl, _, _, .lfence, rfl, same rfl rfl⟩

end Gabbro.Core.S.Ledger
