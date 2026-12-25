module

public import Core.Lang.M0a.Proofs.Image.Sim.Start

/-
  A thread of machine S as the image sees it, and what an instruction and an answered call do to it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core

/-- A thread of S and the memory it reads. -/
def ptOf (t : S.Thread) (s : S.SState) : Pt := ⟨t.rip, t.reg, t.flags, t.view s.mem, s.mapped⟩

/-- An instruction does to a thread what the image says it does. -/
theorem exec_pt {hw : S.SHw} {n : Nat} {m m' : S.Bytes} {t t' : S.Thread} {i : S.SInstr} {mp : List (Nat × Nat)}
    (hf : hw.freeTold = fun _ _ => false) (h : S.Exec hw n m t i t' m') (hi : simple i = true) :
    m' = m ∧ t'.done = t.done ∧ t'.blocked = t.blocked ∧ t'.entry = t.entry ∧
      ∃ fr, (⟨t'.rip, t'.reg, t'.flags, t'.view m, mp⟩ : Pt) =
        Pt.after ⟨t.rip, t.reg, t.flags, t.view m, mp⟩ fr i := by
  cases h with
  | movRI | movRR | load | cmp | jmp => exact ⟨rfl, rfl, rfl, rfl, t.flags, rfl⟩
  | store o g =>
    refine ⟨rfl, rfl, rfl, rfl, t.flags, ?_⟩
    show Pt.mk _ _ _ (List.foldl _ _ (_ ++ [_])) _ = _
    rw [List.foldl_append]
    rfl
  | alu _ _ _ fr => exact ⟨rfl, rfl, rfl, rfl, fr, rfl⟩
  | div _ fr => exact ⟨rfl, rfl, rfl, rfl, fr, rfl⟩
  | jccTaken cc k h => exact ⟨rfl, rfl, rfl, rfl, t.flags, (if_pos h).symm⟩
  | jccNext cc k h => exact ⟨rfl, rfl, rfl, rfl, t.flags, (if_neg (ne_true_of_eq_false h)).symm⟩
  | setcc d cc v _ hv =>
    have hv := hv (by rw [hf])
    subst hv
    exact ⟨rfl, rfl, rfl, rfl, t.flags, rfl⟩
  | locked | mfence | hash | mac | lfence => cases hi

theorem word_lt (n : Nat) : S.word n < 2 ^ 64 := Nat.mod_lt _ (Nat.two_pow_pos 64)

theorem set_small {p : Pt} (h : ∀ g, p.reg g < 2 ^ 64) (g : S.GReg) (v : Nat) : ∀ g', (p.set g v).reg g' < 2 ^ 64 := by
  intro g'
  show (if g' = g then S.word v else p.reg g') < 2 ^ 64
  split
  · exact word_lt v
  · exact h g'

/-- Registers hold words. -/
theorem after_small {p : Pt} (h : ∀ g, p.reg g < 2 ^ 64) (fr : S.Flags) (i : S.SInstr) :
    ∀ g, (p.after fr i).reg g < 2 ^ 64 := by
  cases i with
  | movRI | movRR | load | alu | setcc => exact set_small h _ _
  | div => exact set_small (set_small h _ _) _ _
  | jcc cc k =>
    show ∀ g, (if cc.holds p.flags then { p with rip := k } else p.next).reg g < 2 ^ 64
    split <;> exact h
  | _ => exact h

theorem answer_small {p : Pt} (h : ∀ g, p.reg g < 2 ^ 64) (r c e : Nat) : ∀ g, (p.answer r c e).reg g < 2 ^ 64 :=
  set_small (set_small (set_small h _ _) _ _) _ _

theorem drainAll_fst (k : Nat) : ∀ (bs : List S.Pending) (m : S.Bytes) st,
    (S.drainAll k bs m st).1 = bs.foldl (fun m p => p.apply m) m
  | [], _, _ => rfl
  | b :: bs, m, st => drainAll_fst k bs (b.apply m) (S.staleOf k b m ++ st)

/-- What an image of any number of contexts needs of its host, and of the machine for what a flag leaves of a
    register. -/
structure Hosted (img : S.SImage) (os : S.Os) (hw : S.SHw) : Prop where
  io : img.io = S.genericContract.io
  keeps : ∃ c, S.OsOk c os ∧ c.io = S.genericContract.io ∧ c.spawnCall = 3 ∧ c.exitCall = 4
  persistent : ∀ x, os.persistent x = false
  zeroes : os.zeroesMaps = true
  told : hw.freeTold = fun _ _ => false

/-- What the image needs of the machine it runs on and of its host. -/
structure Host (I : Img) (img : S.SImage) (os : S.Os) (hw : S.SHw) : Prop extends Hosted img os hw where
  code : ∀ l, img.code l = (I.code l).map Prod.fst
  ann : ∀ l, img.ann l = (I.code l).bind Prod.snd
  encodes : ∀ l i, img.code l = some i → i.encodable = true
  ctx : img.decl.ctxOf 0 = some 0
  few : I.own ≤ 2 ^ 28
  own : I.own ≠ 0 → ∃ n, 8 * I.own ≤ n ∧ (8 * ownWord, n) ∈ os.loaded
  parties : ∀ c, (img.decl.outside c = true ∨ img.decl.device c = true) → hw.confined c = true
  faults : hw.faults = false
  cpuFaults : hw.cpuFaults = false
  stableHw : hw.stableHw = true
  noPartialReset : hw.noPartialReset = true
  imageIntact : hw.imageIntact = true
  noUndeclaredAccess : hw.noUndeclaredAccess = true
  residentPrivate : hw.residentPrivate = true
  noPhysicalObservation : hw.noPhysicalObservation = true
  noRestore : hw.noRestore = true
  alone : I.Alone

/-- Whether an answered call brings the stores of its thread to memory. -/
def drained (os : S.Os) (t : S.Thread) (r : Nat) : Bool :=
  (os.maps (t.reg .rax) t.args r).isSome || ((os.unmaps (t.reg .rax) t.args).isSome && r == 0)

/-- The thread after an answered call. -/
def answered (os : S.Os) (hw : S.SHw) (t : S.Thread) (r : Nat) : S.Thread :=
  let u : S.Thread := { t with
    reg := fun q => S.word (os.callRegs (t.reg .rax) t.args t.reg t.flags q),
    flags := os.callFlags (t.reg .rax) t.args t.reg t.flags }
  { (((u.set .rax r).set .rcx (hw.retAddr (t.rip + 1))).set .r11 (hw.rflags t.flags)).next with
    buf := (if drained os t r = true then [] else t.buf ++ S.wordPendings []),
    done := os.exits (t.reg .rax), blocked := false }

/-- The memory a thread reads after an answered call. -/
def viewAfter (os : S.Os) (t : S.Thread) (r : Nat) (m : S.Bytes) : S.Bytes :=
  match os.maps (t.reg .rax) t.args r with
  | some (a, n) => S.zeroed m a n
  | none => m

/-- The ranges mapped after an answered call. -/
def mappedAfter (os : S.Os) (t : S.Thread) (r : Nat) (mp : List (Nat × Nat)) : List (Nat × Nat) :=
  match os.maps (t.reg .rax) t.args r with
  | some (a, n) => (a, n) :: mp
  | none => ((os.unmaps (t.reg .rax) t.args).filter fun _ => r = 0 ∧ os.leavesMapped (t.reg .rax) t.args = false).elim
      mp mp.erase

variable {I : Img} {img : S.SImage} {os : S.Os} {hw : S.SHw}

/-- The memory after an answered call. -/
def memAfter (os : S.Os) (t : S.Thread) (r : Nat) (m : S.Bytes) : S.Bytes :=
  match os.maps (t.reg .rax) t.args r with
  | some (a, n) => S.zeroed (t.view m) a n
  | none => if drained os t r = true then t.view m else m

/-- What a call that stops no thread leaves of the machine, on any processor. -/
theorem call_after (H : Hosted img os hw) (hw' : S.SHw) {s : S.SState} {k r : Nat} {t : S.Thread}
    (h2 : os.stops (t.reg .rax) t.args = none) :
    (S.callState os hw' s k t r []).stopping = s.stopping ∧
      (S.callState os hw' s k t r []).mapped = mappedAfter os t r s.mapped ∧
      (S.callState os hw' s k t r []).mem = memAfter os t r s.mem := by
  refine ⟨?_, rfl, ?_⟩
  · simp only [S.callState, S.SState.stopped, h2]
  · have hd : ∀ b : Bool, (if b = true then (let d1 := S.drainAll k t.buf s.mem s.stale; S.drainAll k [] d1.1 d1.2)
        else (s.mem, s.stale)).1 = if b = true then t.view s.mem else s.mem := by
      intro b
      cases b with
      | false => rfl
      | true => exact drainAll_fst k t.buf s.mem s.stale
    cases hm : os.maps (t.reg .rax) t.args r with
    | none =>
      simp only [S.callState, memAfter, hm]
      exact (hd _).trans (by rw [drained, hm])
    | some x =>
      simp only [S.callState, memAfter, hm, H.persistent, H.zeroes, and_true]
      exact congrArg (fun m : S.Bytes => S.zeroed m x.1 x.2) (hd true)

/-- What a call that starts and stops no thread leaves of the machine. -/
theorem call_state (H : Hosted img os hw) {s : S.SState} {k r : Nat} {t : S.Thread} (h3 : t.reg .rax ≠ 3)
    (h8 : t.reg .rax ≠ 8) :
    (S.callState os hw s k t r []).threads = (fun j => if j = k then some (answered os hw t r) else s.threads j) ∧
      (S.callState os hw s k t r []).stopping = s.stopping ∧
      (S.callState os hw s k t r []).mapped = mappedAfter os t r s.mapped ∧
      (S.callState os hw s k t r []).mem = memAfter os t r s.mem := by
  obtain ⟨c, hc, hio, hsp, _⟩ := id H.keeps
  have h1 : os.spawn s.hist (t.reg .rax) t.args = none := by
    cases h : os.spawn s.hist (t.reg .rax) t.args with
    | none => rfl
    | some x => exact absurd ((hc.spawns _ _ _ x.1 x.2 h).1.trans hsp) h3
  have h2 : os.stops (t.reg .rax) t.args = none := by
    cases h : os.stops (t.reg .rax) t.args with
    | none => rfl
    | some x =>
      have h := ((hc.stops _ _ _).mp h).1
      rw [hio] at h
      exact absurd ((decide_eq_true_iff (p := t.reg .rax = 8)).mp h) h8
  refine ⟨funext fun j => ?_, call_after H hw h2⟩
  simp only [S.callState, h1]
  rfl

/-- An answered call as the image sees it. -/
theorem call_pt (H : Hosted img os hw) {s : S.SState} {k r : Nat} {t : S.Thread} (h3 : t.reg .rax ≠ 3)
    (h8 : t.reg .rax ≠ 8) (hs : ∀ g, t.reg g < 2 ^ 64) :
    ∃ c e, ptOf (answered os hw t r) (S.callState os hw s k t r []) =
      { (ptOf t s).answer r c e with
        view := viewAfter os t r (t.view s.mem), mapped := mappedAfter os t r s.mapped } := by
  obtain ⟨c, hc, hio, _, _⟩ := H.keeps
  obtain ⟨_, _, h5, h6⟩ := call_state H (s := s) (k := k) (r := r) h3 h8
  have h7 : (fun q => S.word (os.callRegs (t.reg .rax) t.args t.reg t.flags q)) = t.reg := funext fun q => by
    rw [hc.keepsRegs _ _ _ _ _ (by rw [hio]; rfl)]
    exact word_small (hs q)
  have h9 : os.callFlags (t.reg .rax) t.args t.reg t.flags = t.flags := hc.keepsFlags _ _ _ _ (by rw [hio]; rfl)
  refine ⟨hw.retAddr (t.rip + 1), hw.rflags t.flags, ?_⟩
  have h10 : (answered os hw t r).view (S.callState os hw s k t r []).mem = viewAfter os t r (t.view s.mem) := by
    rw [h6, viewAfter, memAfter]
    show List.foldl _ _ (if drained os t r = true then [] else t.buf ++ S.wordPendings []) = _
    cases hm : os.maps (t.reg .rax) t.args r with
    | some x =>
      have hd : drained os t r = true := by rw [drained, hm]; rfl
      obtain ⟨a, n⟩ := x
      rw [hd]
      rfl
    | none =>
      cases drained os t r with
      | true => rfl
      | false =>
        show List.foldl _ _ (t.buf ++ []) = _
        rw [List.append_nil]
        rfl
  rw [ptOf, h5, h10]
  show Pt.mk _ _ _ _ _ = Pt.mk _ _ _ _ _
  refine congr (congr (congrArg (Pt.mk _) ?_) ?_) rfl |> fun h => congrFun h _
  · show (fun q => if q = S.GReg.r11 then _ else if q = .rcx then _ else if q = .rax then _ else
      (fun q => S.word (os.callRegs (t.reg .rax) t.args t.reg t.flags q)) q) = _
    rw [h7]
    rfl
  · exact h9

end Gabbro.Core.Lang.M0a.OnS
