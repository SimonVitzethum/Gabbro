module

public import Core.Trusted.Proofs.Platform.S.Whole.Apart.Poll
import all Core.Trusted.Proofs.Platform.S.Satisfiable.SatisfiableSteps

/-
  Two contexts of an image on S, and the race of the two for a word: determinism on S is false of it.
-/

@[expose] public section

namespace Gabbro.Core.S.Apart

/-- Two contexts: the first starts the second at `8`, does `a`, stops the second and ends; the second does `b`. -/
def duoImg (a b : SInstr) : SImage :=
  { pollImg with
    code := fun n => match n with
      | 0 => some .syscall
      | 1 => some a
      | 2 => some (.movRI .rax 8)
      | 3 => some (.movRI .rdi 1)
      | 4 => some .syscall
      | 5 => some (.movRI .rax 4)
      | 6 => some .syscall
      | 8 => some b
      | _ => none
    decl := { pollImg.decl with
      ctxOf := fun e => if e = (0, 0) then some 0 else if e = (8, 0) then some 1 else none
      outside := fun _ => false } }

/-- The first call starts a thread at `8` with the stack at `64`. -/
def duoReg : GReg → Nat
  | .rax => 3
  | .rdi => 8
  | .rsi => 64
  | _ => 0

def duoOs : Os := { pollOs with startRegs := duoReg }

/-- A run in which nobody outside the image writes or reads. -/
theorem never_out (img : SImage) (hw : SHw) {tr : STrace}
    (h : tr.all (fun p => match p.2 with | .outside .. | .outsideRead .. => false | _ => true) = true) :
    OutsideKeeps tr img hw hw.confined := by
  have h := List.all_eq_true.mp h
  exact ⟨fun i s p a v he => (nomatch h _ (List.mem_of_getElem? he)),
    fun i s p a he => (nomatch h _ (List.mem_of_getElem? he))⟩

def r0 : SState := SState.start duoOs
def u0 : Thread := Thread.start duoReg ⟨false, false, false, false, false, false⟩
def r1 : SState := callState duoOs quietHw r0 0 u0 1 []

/-- The state after thread `k` did an instruction that leaves it as `t'` and the memory as `m`. -/
def ranTo (s : SState) (k : Nat) (t' : Thread) (m : Bytes) : SState :=
  ⟨fun j => if j = k then some t' else s.threads j, m, s.durable, s.stale, s.starts, s.quot, s.flushing, s.mapped,
    s.offer, s.hist, s.stopping, s.aliases⟩

/-- An instruction that asks nothing of the buffer. -/
def easyInstr : SInstr → Bool
  | .locked .. | .lfence | .div _ | .mfence => false
  | _ => true

theorem does {img : SImage} {s : SState} {k rip : Nat} {t t' : Thread} {i : SInstr} {m' : Bytes}
    (h1 : s.threads k = some t) (h2 : t.rip = rip) (h3 : t.done = false) (h4 : t.blocked = false)
    (h5 : img.code rip = some i) (h6 : i.encodable = true) (h7 : easyInstr i = true)
    (h8 : Exec quietHw s.starts s.mem t i t' m') (h9 : t'.buf.length ≤ 8) (h10 : s.stopping = []) :
    SStep img.code duoOs quietHw s (.exec k rip) (ranTo s k t' m') := by
  subst h2
  have := SStep.exec (os := duoOs) h1 h3 h4 h5 h6 h8 (fun n hn => by cases hn; exact h9)
    (fun h => by subst h; cases h7) (fun _ _ _ h => by subst h; cases h7)
    (by rw [h10]; exact List.not_mem_nil)
  cases i <;> first | exact this | cases h7

/-- The state after the oldest buffered store of thread `k`, then `t`, reached memory. -/
def drained (s : SState) (k : Nat) (t : Thread) (p : Pending) (rest : List Pending) : SState :=
  ⟨fun j => if j = k then some { t with buf := rest } else s.threads j, p.apply s.mem, s.durable,
    staleOf k p s.mem ++ s.stale, s.starts, s.quot, s.flushing, s.mapped, s.offer, s.hist, s.stopping, s.aliases⟩

/-- The two threads behind the first call. -/
def u1 : Thread := (r1.threads 0).getD u0
def v1 : Thread := (r1.threads 1).getD u0

theorem spawns_ {a b : SInstr} : SStep (duoImg a b).code duoOs quietHw r0 (.call 0 3 u0.args 1 []) r1 :=
  .call (t := u0) rfl rfl rfl nofun (fun _ => ⟨rfl, fun j h h' => by
      match j with
      | 0 => cases h
      | 1 => exact ⟨rfl, Nat.lt_of_sub_eq_succ rfl⟩
      | j + 2 => cases h' 1 (by omega)⟩)
    (fun _ _ => Nat.zero_le _) nofun (Nat.lt_of_sub_eq_succ rfl) nofun ⟨rfl, Nat.lt_of_sub_eq_succ rfl⟩ nofun nofun

/-- Without a crash, a fault and a write of a party nothing in memory comes from outside. -/
theorem all_inside {img : SImage} {tr : STrace} {i x : Nat} (h0 : tr.startBegin i = 0)
    (h : tr.all (fun p => match p.2 with | .outside .. | .fault .. => false | _ => true) = true) :
    ¬ tr.ByteFromOutside img i x := by
  have h := List.all_eq_true.mp h
  rintro (⟨h1, _⟩ | ⟨m, s, e, _, _, he, h1, _⟩)
  · rw [h0] at h1; exact Nat.lt_irrefl 0 h1
  · rcases h1 with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> exact nomatch h _ (List.mem_of_getElem? he)

/-- An image that marks no creation makes no key. -/
theorem keys_agree_of {img : SImage} (h : ∀ a, img.ann a = none) (tr tr' : STrace) (k k' : Nat → Nat → Nat)
    (n : Nat) : KeysAgree img tr tr' k k' n := fun i b size l p ly _ g => by rw [no_op h] at g; cases g

/-- The race: the first thread loads the word `0`, the second stores its stack pointer there. -/
abbrev raceImg : SImage := duoImg (.load .rax ⟨.rbx, 0⟩) (.store ⟨.rbx, 0⟩ .rsp)

def p2 : Pending := ⟨v1.addr ⟨.rbx, 0⟩, bytesOf (v1.reg .rsp)⟩
def v2 : Thread := { v1.next with buf := [p2] }
def r2 : SState := ranTo r1 1 v2 r1.mem
def r3 : SState := drained r2 1 v2 p2 []

def loadFirst : STrace := [(r0, .call 0 3 u0.args 1 []), (r1, .exec 0 1)]
def storeFirst : STrace := [(r0, .call 0 3 u0.args 1 []), (r1, .exec 1 8), (r2, .drain 1 p2), (r3, .exec 0 1)]

theorem load_step {s : SState} (h : s.threads 0 = some u1) (h' : s.stopping = []) :
    ∃ s', SStep raceImg.code duoOs quietHw s (.exec 0 1) s' :=
  ⟨_, does (img := raceImg) h rfl rfl rfl rfl rfl rfl (.load .rax ⟨.rbx, 0⟩) (Nat.zero_le _) h'⟩

theorem runs_load : RunsWithin raceImg duoOs quietHw loadFirst := by
  obtain ⟨s', h⟩ := load_step (s := r1) rfl rfl
  exact ⟨⟨⟨s', .cons spawns_ (.cons h (.nil _))⟩, never_out _ _ rfl⟩, fun _ _ h => nomatch h⟩

theorem runs_store : RunsWithin raceImg duoOs quietHw storeFirst := by
  obtain ⟨s', h⟩ := load_step (s := r3) rfl rfl
  have h1 : SStep raceImg.code duoOs quietHw r1 (.exec 1 8) r2 :=
    does (img := raceImg) (t := v1) rfl rfl rfl rfl rfl rfl rfl (.store ⟨.rbx, 0⟩ .rsp) (Nat.le_add_left 1 7) rfl
  have h2 : SStep raceImg.code duoOs quietHw r2 (.drain 1 p2) r3 := .drain (t := v2) rfl rfl
  exact ⟨⟨⟨s', .cons spawns_ (.cons h1 (.cons h2 (.cons h (.nil _))))⟩, never_out _ _ rfl⟩, fun _ _ h => nomatch h⟩

/-- A load that reads no byte from outside tells nothing. -/
theorem load_silent {img : SImage} {tr tr' : STrace} {c n i k rip : Nat} {s : SState} {t : Thread} {d : GReg} {o : Mem}
    (h1 : tr[i]? = some (s, .exec k rip)) (h2 : s.threads k = some t) (h3 : img.code rip = some (.load d o))
    (h0 : tr.startBegin i = 0)
    (h : tr.all (fun p => match p.2 with | .outside .. | .fault .. => false | _ => true) = true) :
    inputIn img tr tr' c n i = none := by
  unfold inputIn
  split
  · rw [h1]
    dsimp only
    rw [h2, h3]
    exact if_neg fun g => g.2.elim fun x g => all_inside h0 h g.2.2.2
  · rfl

/-- So does a locked instruction. -/
theorem locked_silent {img : SImage} {tr tr' : STrace} {c n i k rip : Nat} {s : SState} {t : Thread} {l : LockOp}
    {o : Mem} {r : GReg} (h1 : tr[i]? = some (s, .exec k rip)) (h2 : s.threads k = some t)
    (h3 : img.code rip = some (.locked l o r)) (h0 : tr.startBegin i = 0)
    (h : tr.all (fun p => match p.2 with | .outside .. | .fault .. => false | _ => true) = true) :
    inputIn img tr tr' c n i = none := by
  unfold inputIn
  split
  · rw [h1]
    dsimp only
    rw [h2, h3]
    exact if_neg fun g => g.2.elim fun x g => all_inside h0 h g.2.2
  · rfl

section
variable (tr' : STrace)

theorem duo_own {tr : STrace} {i x : Nat} : ¬ OwnWord raceImg tr i x := no_own (fun _ => rfl) rfl

theorem told_load : toldIn raceImg loadFirst tr' 0 0 = [some (0, [], 1, []), none] := by
  show toldAt _ _ _ _ [0, 1] = _
  exact tells ((if_pos rfl).trans (if_pos rfl)) (blanks (load_silent rfl rfl rfl rfl rfl)
    ((if_pos rfl).trans ((if_pos rfl).trans (if_neg duo_own))) rfl)

theorem told_store : toldIn raceImg storeFirst tr' 0 0 = [some (0, [], 1, []), none] := by
  show toldAt _ _ _ _ [0, 1, 2, 3] = _
  exact tells ((if_pos rfl).trans (if_pos rfl)) (skips rfl ((if_pos rfl).trans (if_neg nofun)) (skips rfl rfl
    (blanks (load_silent rfl rfl rfl rfl rfl)
      ((if_pos rfl).trans ((if_pos rfl).trans (if_neg duo_own))) rfl)))

theorem told_load_other {c : Nat} (h : c ≠ 0) : toldIn raceImg loadFirst tr' c 0 = [] := by
  show toldAt _ _ _ _ [0, 1] = _
  exact skips ((if_pos rfl).trans (if_neg (hn h))) ((if_pos rfl).trans (if_neg (hn h)))
    (skips (load_silent rfl rfl rfl rfl rfl) ((if_pos rfl).trans (if_neg (hn h))) rfl)

theorem course_load : ∃ a b, behaviourIn raceImg loadFirst tr' 0 0 = [a, b] ∧ b.2.2.2.1 = 0 := by
  unfold behaviourIn
  show ∃ a b, List.filterMap _ [0, 1] = _ ∧ _
  exact ⟨_, _, keep_some rfl (keep_some ((if_pos rfl).trans ((if_pos rfl).trans (if_neg duo_own))) rfl), rfl⟩

theorem course_store : ∃ a b, behaviourIn raceImg storeFirst tr' 0 0 = [a, b] ∧ b.2.2.2.1 = 64 := by
  unfold behaviourIn
  show ∃ a b, List.filterMap _ [0, 1, 2, 3] = _ ∧ _
  exact ⟨_, _, keep_some rfl (keep_none ((if_pos rfl).trans (if_neg nofun)) (keep_none rfl
    (keep_some ((if_pos rfl).trans ((if_pos rfl).trans (if_neg duo_own))) rfl))), rfl⟩

end

/-- **Two contexts that race for a word break the leg**, on hardware on which every row holds: which of them comes
    first is told to none. -/
theorem race_breaks : ¬ Deterministic raceImg duoOs duoOs quietHw quietHw := by
  intro h
  have h1 := (h rfl rfl rfl rfl rfl _ _ runs_load runs_store 0 (keys_agree_of (fun _ => rfl) _ _ _ _ _) (fun c => by
    by_cases hc : c = 0
    · subst hc
      rw [told_load, told_store]
      exact .inl ⟨[], rfl⟩
    · rw [told_load_other _ hc]
      exact .inl ⟨_, rfl⟩) 0).1
  obtain ⟨a, b, e, hb⟩ := course_load storeFirst
  obtain ⟨a', b', e', hb'⟩ := course_store storeFirst
  exact second_apart (f := fun p => p.2.2.2.1) h1 e e' (by rw [hb, hb']; exact nofun)

end Gabbro.Core.S.Apart
