module

public import Core.Trusted.Platform.S.Prob
public import Core.Trusted.Platform.S.Contract

/-!
  A run of one thread of S, step by step: what the adversary lets happen (`LoneAct`), the state after it (`Lone.next`)
  and when it is a step of S (`Lone.Can`). For witnesses that need a concrete run of a concrete image: the thread moves
  between registers, computes, waits for answers and gets them; it never touches memory.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- What happens next in a run of one thread; an instruction is named, so that the run is read without its code. -/
inductive LoneAct where
  | idle
  | run (i : SInstr)
  | wait
  | offer
  | answer (r : Nat)
  /-- A signal ends the call the thread waits at. -/
  | intr
  /-- A look finds no answer. -/
  | miss

/-- What changes in such a run: the thread, the calls made ready and the history of the host. -/
structure Lone where
  t : Thread
  offer : List (Nat × Nat) := []
  hist : HostHist := []

/-- The state of S it stands for. -/
def Lone.state (os : Os) (l : Lone) : SState :=
  { SState.start os with
    threads := fun j => if j = 0 then some l.t else none, offer := l.offer, hist := l.hist }

/-- The flags an occurrence is given where its instruction leaves them undefined. -/
def noFlags : Flags := ⟨false, false, false, false, false, false⟩

/-- The thread after an instruction between registers. -/
def Thread.moved (t : Thread) : SInstr → Thread
  | .movRI d imm => (t.set d imm).next
  | .movRR d s => (t.set d (t.reg s)).next
  | .alu o d s =>
    { (t.set d (o.eval (t.reg d) (t.reg s))).next with flags := aluFlags noFlags o (t.reg d) (t.reg s) }
  | .cmp a b => { t.next with flags := cmpFlags (t.reg a) (t.reg b) }
  | .jcc cc k => if cc.holds t.flags = true then { t with rip := k } else t.next
  | _ => t

/-- The instructions between registers. -/
def SInstr.plain : SInstr → Bool
  | .movRI .. | .movRR .. | .alu .. | .cmp .. | .jcc .. => true
  | _ => false

/-- The thread after a call that maps nothing and stores nothing. -/
def Thread.answered (os : Os) (hw : SHw) (t : Thread) (r : Nat) : Thread :=
  let tc : Thread := { t with
    reg := fun q => word (os.callRegs (t.reg .rax) t.args t.reg t.flags q),
    flags := os.callFlags (t.reg .rax) t.args t.reg t.flags }
  { (((tc.set .rax r).set .rcx (hw.retAddr (t.rip + 1))).set .r11 (hw.rflags t.flags)).next with
    buf := t.buf ++ wordPendings [], done := os.exits (t.reg .rax), blocked := false }

/-- The thread after a signal ended the call it waits at. -/
def Thread.signalled (hw : SHw) (t : Thread) : Thread :=
  { (((t.set .rax (wordMod - 4)).set .rcx (hw.retAddr (t.rip + 1))).set .r11 (hw.rflags t.flags)).next with
    blocked := false }

/-- The thread after a look that found nothing. -/
def Thread.missed (hw : SHw) (t : Thread) : Thread :=
  ((((t.set .rax 0).set .rdx 0).set .rcx (hw.retAddr (t.rip + 1))).set .r11 (hw.rflags t.flags)).next

/-- The run after what happens. -/
def Lone.next (os : Os) (hw : SHw) (l : Lone) : LoneAct → Lone
  | .idle => l
  | .run i => { l with t := l.t.moved i }
  | .wait => { l with t := { l.t with blocked := true } }
  | .offer => { l with offer := (0, l.t.reg .rax) :: l.offer }
  | .answer r => ⟨l.t.answered os hw r, l.offer.erase (0, l.t.reg .rax),
      l.hist ++ [(0, l.t.reg .rax, l.t.args, r, [])]⟩
  | .intr => { l with t := l.t.signalled hw, offer := l.offer.erase (0, l.t.reg .rax) }
  | .miss => { l with t := l.t.missed hw }

/-- The event of S it is. -/
def Lone.event (l : Lone) : LoneAct → Option SEv
  | .idle => none
  | .run _ => some (.exec 0 l.t.rip)
  | .wait => some (.wait 0)
  | .offer => some (.offer 0 (l.t.reg .rax))
  | .answer r => some (.call 0 (l.t.reg .rax) l.t.args r [])
  | .intr => some (.intr 0)
  | .miss => some (.miss 0)

/-- It may happen. -/
def Lone.Can (code : Nat → Option SInstr) (os : Os) (hw : SHw) (l : Lone) : LoneAct → Prop
  | .idle => True
  | .run i => l.t.done = false ∧ l.t.blocked = false ∧ l.t.buf = [] ∧
      code l.t.rip = some i ∧ i.encodable = true ∧ i.plain = true
  | .wait => l.t.done = false ∧ l.t.blocked = false ∧ code l.t.rip = some .syscall ∧
      os.blocks (l.t.reg .rax) l.t.args = true
  | .offer => l.t.done = false ∧ code l.t.rip = some .syscall ∧ os.blocks (l.t.reg .rax) l.t.args = true
  | .answer r => l.t.done = false ∧ code l.t.rip = some .syscall ∧ l.t.buf = [] ∧ r < 2 ^ 64 ∧
      (os.blocks (l.t.reg .rax) l.t.args = true → l.t.blocked = true ∧ (0, l.t.reg .rax) ∈ l.offer) ∧
      os.stops (l.t.reg .rax) l.t.args = none ∧ os.spawn l.hist (l.t.reg .rax) l.t.args = none ∧
      os.awaits (l.t.reg .rax) l.t.args = none ∧ os.maps (l.t.reg .rax) l.t.args r = none ∧
      os.unmaps (l.t.reg .rax) l.t.args = none ∧
      os.answer l.hist (l.t.reg .rax) l.t.args (l.t.view (SState.start os).mem) os.loaded r []
  | .intr => l.t.done = false ∧ l.t.blocked = true ∧ code l.t.rip = some .syscall ∧
      os.blocks (l.t.reg .rax) l.t.args = true ∧ os.signals = true
  | .miss => l.t.done = false ∧ code l.t.rip = some .syscall ∧ os.looks (l.t.reg .rax) l.t.args = true

variable {code : Nat → Option SInstr} {os : Os} {hw : SHw} {l : Lone}

/-- One thread after another in its place. -/
theorem lone_threads (t t' : Thread) :
    (fun j => if j = 0 then some t' else if j = 0 then some t else none) =
      fun j : Nat => if j = 0 then some t' else none := by
  funext j
  split <;> rfl

/-- The state after a call. -/
theorem Lone.called {r : Nat} (hs : os.stops (l.t.reg .rax) l.t.args = none)
    (hp : os.spawn l.hist (l.t.reg .rax) l.t.args = none) (hm : os.maps (l.t.reg .rax) l.t.args r = none)
    (hu : os.unmaps (l.t.reg .rax) l.t.args = none) :
    callState os hw (l.state os) 0 l.t r [] = (l.next os hw (.answer r)).state os := by
  simp only [callState, Lone.state, Lone.next, Thread.answered, hs, hp, hm, hu, SState.stopped, Option.isSome_none,
    Bool.false_and, Bool.or_self, Bool.false_eq_true, if_false, Option.filter_none, Option.elim_none]
  congr 1
  funext j
  split <;> rfl

/-- What may happen is a step of S. -/
theorem Lone.step {a : LoneAct} {e : SEv} (h : l.Can code os hw a) (he : l.event a = some e) :
    SStep code os hw (l.state os) e ((l.next os hw a).state os) := by
  have h0 : (l.state os).threads 0 = some l.t := rfl
  have hst : (0 : Nat) ∉ (l.state os).stopping.map Prod.fst := List.not_mem_nil
  cases a with
  | idle => cases he
  | run i =>
    obtain ⟨hd, hb, hbuf, hi, henc, hpl⟩ := h
    cases he
    have key : ∀ t', l.t.moved i = t' → t'.buf = [] → Exec hw 0 (l.state os).mem l.t i t' (l.state os).mem →
        (∀ o r, i ≠ .xchg o r ∧ i ≠ .cmpxchg o r) → i ≠ .mfence → i ≠ .lfence → (∀ r, i ≠ .div r) →
        SStep code os hw (l.state os) (.exec 0 l.t.rip) ((l.next os hw (.run i)).state os) := by
      intro t' ht hbuf' hx h1 h2 h3 h4
      have := SStep.exec (code := code) (os := os) h0 hd hb hi henc hx
        (fun n _ => by rw [hbuf']; exact Nat.zero_le _) (fun e => absurd e h2)
        (fun o r e => absurd e (not_or.2 (h1 o r))) hst
      refine cast (congrArg _ ?_) this
      simp only [Lone.next, ht]
      cases i <;> first
        | exact absurd rfl h2
        | exact absurd rfl h3
        | exact absurd rfl (h4 _)
        | exact absurd rfl (h1 _ _).1
        | exact absurd rfl (h1 _ _).2
        | (simp only [Lone.state, lone_threads])
    cases i <;> first
      | exact absurd hpl Bool.false_ne_true
      | exact key _ rfl hbuf (.movRI _ _) (fun _ _ => ⟨nofun, nofun⟩) nofun nofun (fun _ => nofun)
      | exact key _ rfl hbuf (.movRR _ _) (fun _ _ => ⟨nofun, nofun⟩) nofun nofun (fun _ => nofun)
      | exact key _ rfl hbuf (.alu _ _ _ _) (fun _ _ => ⟨nofun, nofun⟩) nofun nofun (fun _ => nofun)
      | exact key _ rfl hbuf (.cmp _ _) (fun _ _ => ⟨nofun, nofun⟩) nofun nofun (fun _ => nofun)
      | (rename_i cc n
         cases hcc : cc.holds l.t.flags with
         | true =>
           exact key { l.t with rip := n } (if_pos hcc) hbuf (.jccTaken _ _ hcc) (fun _ _ => ⟨nofun, nofun⟩) nofun
             nofun (fun _ => nofun)
         | false =>
           exact key l.t.next (if_neg (by rw [hcc]; exact Bool.false_ne_true)) hbuf (.jccNext _ _ hcc)
             (fun _ _ => ⟨nofun, nofun⟩) nofun nofun (fun _ => nofun))
  | wait =>
    obtain ⟨hd, hb, hc, hw'⟩ := h
    cases he
    refine cast (congrArg _ ?_) (SStep.wait (os := os) (hw := hw) h0 hd hc hw' hb hst)
    simp only [Lone.state, Lone.next, lone_threads]
  | offer =>
    obtain ⟨hd, hc, hw'⟩ := h
    cases he
    exact SStep.outsideOffer h0 hd hc hw' hst
  | answer r =>
    obtain ⟨hd, hc, hbuf, hr, hb, hs, hp, hw', hm, hu, ha⟩ := h
    cases he
    refine cast (congrArg _ (Lone.called hs hp hm hu)) (SStep.call h0 hd hc (by rw [hs]; exact nofun)
      (fun h => by rw [show (l.state os).hist = l.hist from rfl, hp] at h; cases h)
      (fun n _ => by rw [hbuf]; exact Nat.zero_le _) hb hr nofun ha hst (fun j hj => by rw [hw'] at hj; cases hj))
  | intr =>
    obtain ⟨hd, hb, hc, hw', hg⟩ := h
    cases he
    refine cast (congrArg _ ?_) (SStep.intr (hw := hw) h0 hd hb hc hw' hg hst)
    simp only [Lone.state, Lone.next, Thread.signalled, lone_threads]
  | miss =>
    obtain ⟨hd, hc, hl⟩ := h
    cases he
    refine cast (congrArg _ ?_) (SStep.miss (hw := hw) h0 hd hc hl hst)
    simp only [Lone.state, Lone.next, Thread.missed, lone_threads]

/-- The run after a list of happenings. -/
def Lone.after (os : Os) (hw : SHw) (l : Lone) (as : List LoneAct) : Lone := as.foldl (Lone.next os hw) l

/-- Each of them may happen where it does, and each is a step. -/
def Lone.Goes (code : Nat → Option SInstr) (os : Os) (hw : SHw) : Lone → List LoneAct → Prop
  | _, [] => True
  | l, a :: as => l.Can code os hw a ∧ (l.event a).isSome = true ∧ (l.next os hw a).Goes code os hw as

/-- Their trace. -/
def Lone.trace (os : Os) (hw : SHw) : Lone → List LoneAct → STrace
  | _, [] => []
  | l, a :: as => (l.event a).toList.map (l.state os, ·) ++ (l.next os hw a).trace os hw as

/-- They are a run of S. -/
theorem Lone.run {img : SImage} : ∀ {as : List LoneAct} {l : Lone}, l.Goes img.code os hw as →
    SRun img os hw (l.state os) (l.trace os hw as) ((l.after os hw as).state os)
  | [], _, _ => .nil _
  | a :: as, l, h => by
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 h2
    have h4 : l.trace os hw (a :: as) = (l.state os, e) :: (l.next os hw a).trace os hw as := by
      rw [Lone.trace, he]
      rfl
    rw [h4]
    exact .cons (l.step h1 he) (Lone.run h3)

/-- The outside writes and reads nothing in it. -/
theorem Lone.quiet : ∀ {as : List LoneAct} {l : Lone} {s : SState} {e : SEv}, (s, e) ∈ l.trace os hw as →
    (∀ p a v, e ≠ .outside p a v) ∧ ∀ p a, e ≠ .outsideRead p a
  | [], _, _, _, h => by cases h
  | a :: as, l, s, e, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨e', h1, h2⟩ := List.mem_map.1 h
      cases h2
      cases a <;> (first | cases h1; done | (cases List.mem_singleton.1 h1; exact ⟨nofun, nofun⟩))
    · exact Lone.quiet h

end Gabbro.Core.S
