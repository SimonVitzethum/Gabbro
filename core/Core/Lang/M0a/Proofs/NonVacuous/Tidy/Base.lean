module

public import Core.Lang.M0a.Proofs.NonVacuous.Steer.Calls
public import Core.Lang.M0a.Proofs.Image.Several.Next

/-
  Runs of machine S on hardware that does nothing of its own: no fault, no undeclared access, no restore, an intact
  image. The program alone steers them, from its first instruction, so a guarantee that fails in one fails by the text.
  A run of the first thread that starts no thread and stops none is computed (`walkC`): each store drains at once, and
  a call gets the answer of `answerI`. `Stance.walk` gives the run with the marks of its steps.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- Hardware on which nothing happens but what the program does, and crashes. -/
def tidyHw : S.SHw := { someHw true false false false false with imageIntact := true }

/-- What the host answers to the calls that send (`1`), take (`9`: here `v`) and ask for memory (`13`). -/
def answerI (v : Nat) (t : S.Thread) : Option Nat :=
  if t.reg .rax = 13 then some 0 else if t.reg .rax = 9 then some v else
    if t.reg .rax = 1 ∧ t.reg .r8 = 0 then some ((t.reg .rdi + t.reg .rsi) % 2 ^ 64) else none

/-- The thread behind a call answered with `r`. -/
def asked (t : S.Thread) (r : Nat) : S.Thread :=
  { ((({ t with reg := fun q => S.word (t.reg q) } : S.Thread).set .rax r).set .rcx (tidyHw.retAddr (t.rip + 1))).set
      .r11 (tidyHw.rflags t.flags) |>.next with buf := [], done := false, blocked := false }

/-- Words of memory that differ from zero, the last written first: the number of the word and what it holds. -/
abbrev Cells := List (Nat × Nat)

/-- The word `l`. -/
def Cells.look : Cells → Nat → Nat
  | [], _ => 0
  | (l', v) :: m, l => if l = l' then v % 2 ^ 64 else Cells.look m l

/-- The memory they stand for. -/
def Cells.bytes : Cells → S.Bytes
  | [] => fun _ => 0
  | (l, v) :: m => S.storeWord (Cells.bytes m) l v

theorem memory_zero (a : Nat) : S.read64 (fun _ => 0) a = 0 := by
  unfold S.read64
  simp only [Nat.zero_mod, Nat.zero_mul]
  rfl

theorem Cells.reads : ∀ (m : Cells) (l : Nat), S.read64 (Cells.bytes m) (8 * l) = Cells.look m l
  | [], _ => memory_zero _
  | (l', v) :: m, l => by
    show S.wordOf (S.storeWord (Cells.bytes m) l' v) l = if l = l' then v % 2 ^ 64 else Cells.look m l
    split
    · rename_i h
      rw [h]
      exact S.wordOf_stored
    · rename_i h
      rw [S.wordOf_other h]
      exact Cells.reads m l

theorem Cells.writes (m : Cells) (l v : Nat) : S.write64 (Cells.bytes m) (8 * l) v = Cells.bytes ((l, v) :: m) :=
  S.Ledger.write_word _ _ _

/-- A step of the first thread: what it shows, and its mark. -/
abbrev Foot := S.SEv × Option S.SOpV

/-- One instruction of a thread whose buffer is empty: the thread and the memory behind it, and its steps with the mark
    `o` (a store drains at once). -/
def paceI (v : Nat) (m : Cells) (o : Option S.SOpV) : S.SInstr → S.Thread → Option (S.Thread × Cells × List Foot)
  | .movRI d w, t => some ((t.set d w).next, m, [(.exec 0 t.rip, o)])
  | .movRR d q, t => some ((t.set d (t.reg q)).next, m, [(.exec 0 t.rip, o)])
  | .alu f d q, t => some ({ (t.set d (f.eval (t.reg d) (t.reg q))).next with
      flags := S.aluFlags flat f (t.reg d) (t.reg q) }, m, [(.exec 0 t.rip, o)])
  | .cmp a b, t => some ({ t.next with flags := S.cmpFlags (t.reg a) (t.reg b) }, m, [(.exec 0 t.rip, o)])
  | .setcc d cc, t => some ((t.set d (S.word (t.reg d / 256 * 256 + if cc.holds t.flags then 1 else 0))).next, m,
      [(.exec 0 t.rip, o)])
  | .jmp k, t => some ({ t with rip := k }, m, [(.exec 0 t.rip, o)])
  | .jcc cc k, t => some (if cc.holds t.flags then { t with rip := k } else t.next, m, [(.exec 0 t.rip, o)])
  | .load d w, t => some ((t.set d (Cells.look m (t.addr w / 8))).next, m, [(.exec 0 t.rip, o)])
  | .store w r, t => some ({ t.next with buf := [] }, (t.addr w / 8, t.reg r) :: m,
      [(.exec 0 t.rip, o), (.drain 0 ⟨t.addr w, S.bytesOf (t.reg r)⟩, none)])
  | .locked l w r, t => some (t.locked l r (Cells.look m (t.addr w / 8)) flat,
      (t.addr w / 8, l.put (Cells.look m (t.addr w / 8)) (t.reg r) (t.reg .rax)) :: m, [(.exec 0 t.rip, o)])
  | .mfence, t => some (t.next, m, [(.exec 0 t.rip, o)])
  | .syscall, t => (answerI v t).map fun r => (asked t r, m, [(.call 0 (t.reg .rax) t.args r [], o)])
  | _, _ => none

/-- An access to memory of the instruction is to a whole word. -/
def squareI : S.SInstr → S.Thread → Bool
  | .load _ w, t | .store w _, t | .locked _ w _, t => Nat.beq (t.addr w % 8) 0
  | _, _ => true

/-- The thread, the memory and the steps after `n` instructions, and whether each access was to a whole word. -/
def walkC (v : Nat) (c : SCode) : Nat → Cells → S.Thread → Option (S.Thread × Cells × List Foot × Bool)
  | 0, m, t => some (t, m, [], true)
  | n + 1, m, t => match c[t.rip]? with
    | some (i, o) => if i.encodable then (paceI v m (o.map (S.SOp.read t)) i t).bind fun u =>
        (walkC v c n u.2.1 u.1).map fun w => (w.1, w.2.1, u.2.2 ++ w.2.2.1, squareI i t && w.2.2.2) else none
    | _ => none

/-- A step of the first thread that is an instruction, a call or the drain of a store. -/
def plainEv : S.SEv → Bool
  | .exec 0 _ | .call 0 .. | .drain 0 _ => true
  | _ => false

/-- The steps of a run of the first thread with their marks. -/
structure Trodden (img : S.SImage) (tr : S.STrace) (ms : List Foot) : Prop where
  marks : tr.map (fun q => (q.2, S.STrace.op [q] img 0)) = ms
  plain : ∀ q ∈ tr, plainEv q.2 = true
  told : ∀ q ∈ tr, ∃ t, q.1.threads 0 = some t ∧ t.entry = (0, 0)

/-- The first thread stands in `s` with nothing buffered and the memory `m`, after the run `tr` of the text's image from
    the state `o`. -/
structure StanceFrom (o : S.SState) (p : String) (tr : S.STrace) (s : S.SState) (m : Cells) (t : S.Thread) : Prop where
  run : S.SRun (stage.simage p) (textHost p) tidyHw o tr s
  first : s.threads 0 = some t
  runs : t.done = false
  awake : t.blocked = false
  quiet : s.stopping = []
  dry : t.buf = []
  home : t.entry = (0, 0)
  mem : s.mem = (Cells.bytes m)
  still : s.flushing = []
  alone : ∀ j, s.threads (j + 1) = none

/-- The same after a run from the start. -/
abbrev Stance (p : String) : S.STrace → S.SState → Cells → S.Thread → Prop :=
  StanceFrom (S.SState.start (textHost p)) p

theorem Trodden.append {img : S.SImage} {tr tr' : S.STrace} {ms ms' : List Foot} (h : Trodden img tr ms)
    (h' : Trodden img tr' ms') : Trodden img (tr ++ tr') (ms ++ ms') :=
  ⟨by rw [List.map_append, h.marks, h'.marks], fun q hq => (List.mem_append.mp hq).elim (h.plain q) (h'.plain q),
    fun q hq => (List.mem_append.mp hq).elim (h.told q) (h'.told q)⟩

theorem Trodden.one {img : S.SImage} {q : S.SState × S.SEv} {m : Option S.SOpV} (h : S.STrace.op [q] img 0 = m)
    (hq : plainEv q.2 = true) {t : S.Thread} (ht : q.1.threads 0 = some t) (he : t.entry = (0, 0)) :
    Trodden img [q] [(q.2, m)] :=
  ⟨congrArg (fun o => [(q.2, o)]) h, fun r hr => by rw [List.mem_singleton.mp hr]; exact hq,
    fun r hr => by rw [List.mem_singleton.mp hr]; exact ⟨t, ht, he⟩⟩

section walk

variable {ds : List DeclLine} {k : KCode} {p : String} {tr : S.STrace} {s : S.SState} {m m' : Cells}
  {t u : S.Thread} {v : Nat} {s₀ : S.SState}

/-- The first thread at the start. -/
def begun : S.Thread := S.Thread.start (fun _ => 0) ⟨false, false, false, false, false, false⟩

/-- The memory at the start. -/
def blankM : Cells := []

theorem start_mem (p : String) : (S.SState.start (textHost p)).mem = (Cells.bytes blankM) := by
  funext a
  show (if (textHost p).persistent a then (textHost p).startDurable a % 256 else 0) = 0
  split <;> rfl

theorem stance_start (p : String) : Stance p [] (S.SState.start (textHost p)) blankM begun :=
  ⟨.nil _, rfl, rfl, rfl, rfl, rfl, rfl, start_mem p, rfl, fun _ => rfl⟩

theorem StanceFrom.on (H : StanceFrom s₀ p tr s m t) : On s t t.rip :=
  ⟨H.first, H.runs, H.awake, rfl, H.quiet, by rw [H.dry]; exact Nat.zero_le _⟩

/-- One instruction, with at most one store left to drain. -/
theorem StanceFrom.exec (H : StanceFrom s₀ p tr s m t) {i : S.SInstr} (hc : (stage.simage p).code t.rip = some i)
    (he : i.encodable = true) (hx : S.Exec tidyHw s.starts s.mem t i u (Cells.bytes m')) (h1 : u.done = t.done)
    (h2 : u.blocked = t.blocked) (h3 : u.buf.length ≤ 1) (h4 : u.entry = t.entry) :
    ∃ s', S.SStep (stage.simage p).code (textHost p) tidyHw s (.exec 0 t.rip) s' ∧ s'.threads 0 = some u ∧
      s'.stopping = [] ∧ s'.mem = (Cells.bytes m') ∧ s'.flushing = [] ∧ (∀ j, s'.threads (j + 1) = none) := by
  have hs := S.SStep.exec (os := textHost p) H.first H.runs H.awake hc he hx
    (fun n hn => room_fits (Nat.le_trans h3 (Nat.succ_le_succ (Nat.zero_le _))) rfl hn)
    (fun _ a => by rw [H.still]; exact List.not_mem_nil) (fun _ _ _ _ => .inl rfl)
    (by rw [H.quiet]; exact List.not_mem_nil)
  exact ⟨_, hs, rfl, H.quiet, rfl, H.still, fun j => by dsimp only; rw [if_neg (Nat.succ_ne_zero j)]; exact H.alone j⟩

theorem op_exec_one {img : S.SImage} {a : Nat} (h : s.threads 0 = some t) :
    S.STrace.op [(s, .exec 0 a)] img 0 = (img.ann a).map (S.SOp.read t) := by
  show (img.ann a).bind (fun o => (s.threads 0).map fun t => o.read t) = _
  rw [h]
  cases img.ann a <;> rfl

theorem op_call_one {img : S.SImage} {n r : Nat} {as : List Nat} {ps : List S.Pending} (h : s.threads 0 = some t) :
    S.STrace.op [(s, .call 0 n as r ps)] img 0 = (img.ann t.rip).map (S.SOp.read t) := by
  show (s.threads 0).bind _ = _
  rw [h]
  rfl

/-- One instruction that leaves the buffer empty. -/
theorem StanceFrom.goes (H : StanceFrom s₀ p tr s m t) {i : S.SInstr} (hc : (stage.simage p).code t.rip = some i)
    (he : i.encodable = true) (hx : S.Exec tidyHw s.starts s.mem t i u (Cells.bytes m')) (h1 : u.done = t.done)
    (h2 : u.blocked = t.blocked) (h3 : u.buf = []) (h4 : u.entry = t.entry) :
    ∃ s', Trodden (stage.simage p) [(s, .exec 0 t.rip)]
        [(.exec 0 t.rip, ((stage.simage p).ann t.rip).map (S.SOp.read t))] ∧
      StanceFrom s₀ p (tr ++ [(s, .exec 0 t.rip)]) s' m' u := by
  obtain ⟨s', hs, h5, h6, h7, h8, h9⟩ := H.exec hc he hx h1 h2 (by rw [h3]; exact Nat.zero_le _) h4
  exact ⟨s', .one (op_exec_one H.first) rfl H.first H.home, ⟨H.run.append (.cons hs (.nil _)), h5,
    h1.trans H.runs, h2.trans H.awake,
    h6, h3, h4.trans H.home, h7, h8, h9⟩⟩

/-- A store with its drain. -/
theorem StanceFrom.stores (H : StanceFrom s₀ p tr s m t) {o : S.Mem} {r : S.GReg}
    (hc : (stage.simage p).code t.rip = some (.store o r)) (he : (S.SInstr.store o r).encodable = true)
    (h8 : t.addr o % 8 = 0) :
    ∃ s' s'', Trodden (stage.simage p) [(s, .exec 0 t.rip), (s', .drain 0 ⟨t.addr o, S.bytesOf (t.reg r)⟩)]
        [(.exec 0 t.rip, ((stage.simage p).ann t.rip).map (S.SOp.read t)),
          (.drain 0 ⟨t.addr o, S.bytesOf (t.reg r)⟩, none)] ∧
      StanceFrom s₀ p (tr ++ [(s, .exec 0 t.rip), (s', .drain 0 ⟨t.addr o, S.bytesOf (t.reg r)⟩)]) s''
        ((t.addr o / 8, t.reg r) :: m) { t.next with buf := [] } := by
  have hb : t.buf ++ [(⟨t.addr o, S.bytesOf (t.reg r)⟩ : S.Pending)] = [⟨t.addr o, S.bytesOf (t.reg r)⟩] := by
    rw [H.dry, List.nil_append]
  have hx : S.Exec tidyHw s.starts s.mem t (.store o r)
      { t.next with buf := t.buf ++ [⟨t.addr o, S.bytesOf (t.reg r)⟩] } (Cells.bytes m) := by
    rw [H.mem]
    exact .store o r
  obtain ⟨s', hs, h5, h6, h7, h10, h9⟩ := H.exec hc he hx rfl rfl (by
    show (t.buf ++ _).length ≤ 1
    rw [hb]
    exact Nat.le_refl _) rfl
  have hd := S.SStep.drain (code := (stage.simage p).code) (os := textHost p) (hw := tidyHw) h5 hb
  refine ⟨s', _, (Trodden.one (op_exec_one H.first) rfl H.first H.home).append (.one rfl rfl h5 H.home),
    ⟨H.run.append (.cons hs (.cons hd (.nil _))), rfl, H.runs, H.awake, h6, rfl, H.home, ?_, h10,
      fun j => by dsimp only; rw [if_neg (Nat.succ_ne_zero j)]; exact h9 j⟩⟩
  show S.Pending.apply _ s'.mem = S.storeWord (Cells.bytes m) (t.addr o / 8) (t.reg r)
  rw [h7, S.storeWord, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h8)]

section calls

variable {os : S.Os} {hw : S.SHw} {r : Nat}

theorem call_first (e1 : os.maps (t.reg .rax) t.args r = none) (e2 : os.unmaps (t.reg .rax) t.args = none)
    (hb : t.buf = []) : (S.callState os hw s 0 t r []).threads 0 =
    some { ((((({ t with reg := fun q => S.word (os.callRegs (t.reg .rax) t.args t.reg t.flags q),
                         flags := os.callFlags (t.reg .rax) t.args t.reg t.flags } : S.Thread).set .rax r).set .rcx
        (hw.retAddr (t.rip + 1))).set .r11 (hw.rflags t.flags)).next) with
      buf := [], done := os.exits (t.reg .rax), blocked := false } := by
  unfold S.callState
  dsimp only
  rw [if_pos rfl, e1, e2, hb]
  rfl

theorem call_rest (e1 : os.maps (t.reg .rax) t.args r = none) (e2 : os.unmaps (t.reg .rax) t.args = none)
    (e6 : s.stopped os 0 t = none) : (S.callState os hw s 0 t r []).stopping = s.stopping ∧
      (S.callState os hw s 0 t r []).mem = s.mem ∧ (S.callState os hw s 0 t r []).flushing = s.flushing := by
  unfold S.callState
  dsimp only
  rw [e1, e2, e6]
  exact ⟨rfl, rfl, rfl⟩

theorem call_others (e3 : os.spawn s.hist (t.reg .rax) t.args = none) (j : Nat) :
    (S.callState os hw s 0 t r []).threads (j + 1) = s.threads (j + 1) := by
  unfold S.callState
  dsimp only
  rw [if_neg (Nat.succ_ne_zero j), e3]

end calls

theorem answers_host {r : Nat} {h : S.HostHist} {w : S.Bytes} {l : List (Nat × Nat)} (hv : v < 2 ^ 64)
    (ha : answerI v t = some r) :
    (t.reg .rax = 13 ∨ t.reg .rax = 9 ∨ t.reg .rax = 1) ∧
      (textHost p).answer h (t.reg .rax) t.args (w) l r [] := by
  unfold answerI at ha
  split at ha
  · rename_i g
    cases ha
    rw [g]
    exact ⟨.inl rfl, rfl, rfl⟩
  · split at ha
    · rename_i g
      cases ha
      rw [g]
      exact ⟨.inr (.inl rfl), rfl, hv⟩
    · split at ha
      · rename_i g
        cases ha
        rw [g.1]
        refine ⟨.inr (.inr rfl), rfl, ?_⟩
        show _ = if S.covered l (t.reg .r10) (t.reg .r8) then (t.reg .rdi + t.reg .rsi +
          ((List.range (t.reg .r8)).map fun i => w (t.reg .r10 + i)).sum) % 2 ^ 64 else 2 ^ 64 - 14
        rw [g.2]
        rfl
      · cases ha

/-- A call the host answers at once. -/
theorem StanceFrom.asks (H : StanceFrom s₀ p tr s m t) (hc : (stage.simage p).code t.rip = some .syscall) {r : Nat}
    (hv : v < 2 ^ 64) (ha : answerI v t = some r) :
    ∃ s', Trodden (stage.simage p) [(s, .call 0 (t.reg .rax) t.args r [])]
        [(.call 0 (t.reg .rax) t.args r [], ((stage.simage p).ann t.rip).map (S.SOp.read t))] ∧
      StanceFrom s₀ p (tr ++ [(s, .call 0 (t.reg .rax) t.args r [])]) s' m (asked t r) := by
  obtain ⟨h1, h2⟩ := answers_host (p := p) (h := s.hist) (w := t.view s.mem) (l := s.mapped) hv ha
  have hs := H.on.answered hc (hw := tidyHw) rfl (by omega) (by omega) (by omega) (by omega) h2
  have e1 : (textHost p).maps (t.reg .rax) t.args r = none := if_neg (by omega)
  have e2 : (textHost p).unmaps (t.reg .rax) t.args = none := if_neg (by omega)
  have e3 : (textHost p).spawn s.hist (t.reg .rax) t.args = none := if_neg (by omega)
  have e4 : (textHost p).stops (t.reg .rax) t.args = none := if_neg (by omega)
  have e5 : (textHost p).exits (t.reg .rax) = false := decide_eq_false (by omega)
  have e6 : s.stopped (textHost p) 0 t = none := by
    unfold S.SState.stopped
    rw [e4]
  obtain ⟨r1, r2, r3⟩ := call_rest (hw := tidyHw) e1 e2 e6
  have r4 := call_first (s := s) (hw := tidyHw) e1 e2 H.dry
  rw [e5] at r4
  replace r4 : (S.callState (textHost p) tidyHw s 0 t r []).threads 0 = some (asked t r) := r4
  have r5 := fun j => (call_others (hw := tidyHw) (r := r) e3 j).trans (H.alone j)
  generalize S.callState (textHost p) tidyHw s 0 t r [] = s' at hs r1 r2 r3 r4 r5
  exact ⟨s', .one (op_call_one H.first) rfl H.first H.home, ⟨H.run.append (.cons hs (.nil _)), r4, rfl, rfl,
    r1.trans H.quiet, rfl, H.home, r2.trans H.mem, r3.trans H.still, r5⟩⟩

/-- The call that ends the thread. -/
theorem StanceFrom.leaves (H : StanceFrom s₀ p tr s m t) (hc : (stage.simage p).code t.rip = some .syscall)
    (hn : t.reg .rax = 4) :
    ∃ s' u, Trodden (stage.simage p) [(s, .call 0 4 t.args 0 [])]
        [(.call 0 4 t.args 0 [], ((stage.simage p).ann t.rip).map (S.SOp.read t))] ∧
      S.SRun (stage.simage p) (textHost p) tidyHw s₀ (tr ++ [(s, .call 0 4 t.args 0 [])])
        s' ∧
      s'.threads 0 = some u ∧ u.done = true := by
  have hs := H.on.answered hc (hw := tidyHw) hn (by omega) (by omega) (by omega) (by omega) (r := 0) (ps := [])
    ⟨rfl, rfl⟩
  have e1 : (textHost p).maps (t.reg .rax) t.args 0 = none := by rw [hn]; rfl
  have e2 : (textHost p).unmaps (t.reg .rax) t.args = none := by rw [hn]; rfl
  have r4 := call_first (s := s) (hw := tidyHw) e1 e2 H.dry
  exact ⟨_, _, .one (op_call_one H.first) rfl H.first H.home, H.run.append (.cons hs (.nil _)), r4,
    show decide (t.reg .rax = 4) = true from by rw [hn]; rfl⟩

theorem StanceFrom.pace (H : StanceFrom s₀ p tr s m t) {i : S.SInstr} (hc : (stage.simage p).code t.rip = some i)
    (he : i.encodable = true) (hv : v < 2 ^ 64) {x : List Foot}
    (hx : paceI v m (((stage.simage p).ann t.rip).map (S.SOp.read t)) i t = some (u, m', x))
    (h8 : squareI i t = true) : ∃ tr' s', Trodden (stage.simage p) tr' x ∧
      StanceFrom s₀ p (tr ++ tr') s' m' u := by
  generalize hm : ((stage.simage p).ann t.rip).map (S.SOp.read t) = o at hx
  have go : x = [(.exec 0 t.rip, o)] → S.Exec tidyHw s.starts s.mem t i u (Cells.bytes m') →
      u.done = t.done → u.blocked = t.blocked → u.buf = t.buf →
      u.entry = t.entry → ∃ tr' s', Trodden (stage.simage p) tr' x ∧
        StanceFrom s₀ p (tr ++ tr') s' m' u := fun h0 h h1 h2 h3 h4 => by
    subst h0
    obtain ⟨s', T, G⟩ := H.goes hc he h h1 h2 (h3.trans H.dry) h4
    rw [hm] at T
    exact ⟨_, s', T, G⟩
  have hm' := H.mem
  cases i with
  | movRI d w => cases hx; exact go rfl (by rw [hm']; exact .movRI _ _) rfl rfl rfl rfl
  | movRR d q => cases hx; exact go rfl (by rw [hm']; exact .movRR _ _) rfl rfl rfl rfl
  | alu f d q => cases hx; exact go rfl (by rw [hm']; exact .alu _ _ _ _) rfl rfl rfl rfl
  | cmp a b => cases hx; exact go rfl (by rw [hm']; exact .cmp _ _) rfl rfl rfl rfl
  | setcc d cc =>
    cases hx
    exact go rfl (by rw [hm']; exact .setcc _ _ _ (by split <;> omega) fun _ => rfl) rfl rfl rfl rfl
  | jmp k => cases hx; exact go rfl (by rw [hm']; exact .jmp _) rfl rfl rfl rfl
  | load d w =>
    replace h8 := Nat.eq_of_beq_eq_true h8
    cases hx
    refine go rfl ?_ rfl rfl rfl rfl
    have h := S.Exec.load (hw := tidyHw) (start := s.starts) (m := s.mem) (t := t) d w
    rw [show t.view s.mem = s.mem by unfold S.Thread.view; rw [H.dry]; rfl, hm',
      ← Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h8), Cells.reads] at h
    rw [hm']
    exact h
  | mfence => cases hx; exact go rfl (by rw [hm']; exact .mfence H.dry) rfl rfl rfl rfl
  | locked l w r =>
    replace h8 := Nat.eq_of_beq_eq_true h8
    cases hx
    have h := S.Exec.locked (hw := tidyHw) (start := s.starts) (m := s.mem) l w r flat H.dry
    rw [hm', ← Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h8), Cells.reads, Cells.writes] at h
    rw [← hm'] at h
    cases l <;> exact go rfl h rfl rfl rfl rfl
  | jcc cc k =>
    by_cases h : cc.holds t.flags = true
    · have h1 : some ({ t with rip := k }, m, [(S.SEv.exec 0 t.rip, o)]) = some (u, m', x) := by
        rw [← hx]
        show _ = some (if _ then _ else _, _, _)
        rw [if_pos h]
      cases h1
      exact go rfl (by rw [hm']; exact .jccTaken _ _ h) rfl rfl rfl rfl
    · have h1 : some (t.next, m, [(S.SEv.exec 0 t.rip, o)]) = some (u, m', x) := by
        rw [← hx]
        show _ = some (if _ then _ else _, _, _)
        rw [if_neg h]
      cases h1
      exact go rfl (by rw [hm']; exact .jccNext _ _ (Bool.eq_false_iff.mpr h)) rfl rfl rfl rfl
  | store w r =>
    replace h8 := Nat.eq_of_beq_eq_true h8
    cases hx
    obtain ⟨_, s', T, G⟩ := H.stores hc he h8
    rw [hm] at T
    exact ⟨_, s', T, G⟩
  | syscall =>
    obtain ⟨r, h1, h2⟩ := Option.map_eq_some_iff.mp hx
    cases h2
    obtain ⟨s', T, G⟩ := H.asks hc hv h1
    rw [hm] at T
    exact ⟨_, s', T, G⟩
  | _ => cases hx

/-- The image of the text begins with the instructions of the tree. -/
def Leads (k : KCode) (p : String) : Prop := ∀ (a : Nat) (i : S.SInstr) (o : Option S.SOp),
  (KCode.whole.image k)[a]? = some (i, o) → (stage.simage p).code a = some i ∧ (stage.simage p).ann a = o

/-- The run the walk computes. -/
theorem StanceFrom.walk (T : Leads k p) (hv : v < 2 ^ 64) (n : Nat) (H : StanceFrom s₀ p tr s m t) {x : List Foot}
    (h : walkC v (KCode.whole.image k) n m t = some (u, m', x, true)) :
    ∃ tr' s', Trodden (stage.simage p) tr' x ∧ StanceFrom s₀ p (tr ++ tr') s' m' u := by
  induction n generalizing tr s m t x with
  | zero =>
    cases h
    exact ⟨[], s, ⟨rfl, nofun, nofun⟩, by rw [List.append_nil]; exact H⟩
  | succ n ih =>
    unfold walkC at h
    split at h
    · rename_i i o hc
      split at h
      · rename_i he
        obtain ⟨⟨u₁, m₁, x₁⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨u₂, m₂, x₂, y₂⟩, h3, h4⟩ := Option.map_eq_some_iff.mp h2
        obtain ⟨h7, h8⟩ := Prod.mk.inj h4
        obtain ⟨h9, h10⟩ := Prod.mk.inj h8
        obtain ⟨h11, h12⟩ := Prod.mk.inj h10
        obtain ⟨h13, h14⟩ := Bool.and_eq_true_iff.mp h12
        dsimp only at h7 h9 h11 h14
        subst h7 h9 h11 h14
        obtain ⟨h5, h6⟩ := T _ _ _ hc
        rw [← h6] at h1
        obtain ⟨tr₁, s₁, T₁, H₁⟩ := H.pace h5 he hv h1 h13
        obtain ⟨tr₂, s₂, T₂, H₂⟩ := ih H₁ h3
        exact ⟨tr₁ ++ tr₂, s₂, T₁.append T₂, by rw [← List.append_assoc]; exact H₂⟩
      · cases h
    · cases h

/-- The walk of `n` instructions of the tree from the start of the first thread: every access is to a whole word, and
    `F` of the thread and the steps is `y`. -/
def Sees {α : Type} (k : KCode) (n : Nat) (F : S.Thread → List Foot → α) (y : α) : Prop :=
  (walkC 1 (KCode.whole.image k) n blankM begun).map (fun w => (w.2.2.2, F w.1 w.2.2.1)) = some (true, y)

/-- The run a text makes from its start. -/
theorem Leads.sees {α : Type} (T : Leads k p) {n : Nat} {F : S.Thread → List Foot → α} {y : α}
    (h : Sees k n F y) :
    ∃ tr s u m x, Trodden (stage.simage p) tr x ∧ Stance p tr s m u ∧ F u x = y := by
  obtain ⟨⟨u, m, x, b⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨h3, h4⟩ := Prod.mk.inj h2
  dsimp only at h3
  subst h3
  obtain ⟨tr, s, h5, h6⟩ := (stance_start p).walk T (small_word (Nat.le_of_ble_eq_true rfl)) n h1
  exact ⟨tr, s, u, m, x, h5, h6, h4⟩

theorem Speaks.sees {α : Type} (T : Speaks ds k p) {n : Nat} {F : S.Thread → List Foot → α} {y : α} (h : Sees k n F y) :
    ∃ tr s u m x, Trodden (stage.simage p) tr x ∧ Stance p tr s m u ∧ F u x = y :=
  Leads.sees (fun _ _ _ => T.at_line) h

end walk

end Gabbro.Core.Lang.M0a
