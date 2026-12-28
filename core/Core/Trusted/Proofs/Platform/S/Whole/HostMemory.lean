module

public import Core.Trusted.Platform.S.Contract
public import Core.Trusted.Platform.S.Legs

/-
  Three images the memory limit on S refuses because it counts what the host gave away, although the regions they mark
  as allocated stay within the limit: one maps memory and marks nothing, one ends every region and never gives its
  pages back, one takes the pages and goes on as if the host had refused them. Each has a run under the generic
  contract that breaks `MemoryWithin` through its first half alone.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- The half of `MemoryWithin` that counts the marked regions only. -/
def RegionsWithin (tr : STrace) (img : SImage) : Prop :=
  ∀ i d lim, img.decl.memLimit d = some lim → ∀ cs : List Nat, cs.Nodup →
    (∀ c ∈ cs, ∃ base size label k, Allocates tr img c base size label ∧ tr.thread c = some k ∧
      DomainAt tr img k c d ∧ LiveAt tr img c i) →
    (cs.map fun c => match tr.op img c with
      | some (.alloc _ size ..) => (size + 7) / 8
      | _ => 0).sum ≤ lim

/-- The memory limit is the count of what the host gave away and the count of the marked regions. -/
theorem memoryWithin_split {tr : STrace} {img : SImage} (h : MemoryWithin tr img) : RegionsWithin tr img := h.2

/-- Held mappings above the limit break the leg, whatever the image marks. -/
theorem not_memoryWithin {tr : STrace} {img : SImage} {i d lim : Nat} (hl : img.decl.memLimit d = some lim)
    {ms : List (Nat × Nat × Nat)} (hn : ms.Nodup) (hm : ∀ m ∈ ms, HeldMap tr img m.1 i m.2.1 m.2.2 ∧
      ∃ k, tr.thread m.1 = some k ∧ DomainAt tr img k m.1 d)
    (h : lim < (ms.map fun m => img.io.mappedWords m.2.2).sum) : ¬ MemoryWithin tr img := fun hw =>
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_left _ _) (hw.1 i d lim hl ms hn hm)))

/-- An image of one context in domain `0`, whose limit is one page of 512 words. -/
def pageImage (code : List SInstr) (ann : Nat → Option SOp) : SImage where
  code := fun a => code[a]?
  ann := ann
  decl :=
    { ctxOf := fun _ => some 0, outside := fun _ => false, domain0 := fun _ => 0, level := fun _ => 0,
      clearance := fun _ => 0, memLimit := fun _ => some 512, budget := fun _ => none, share := fun _ => none,
      holdLimit := fun _ => none, reach := fun _ => none, release := fun _ _ => false,
      protocol := fun _ => none, session := fun _ => none, ctDuration := none, recover := fun _ => false,
      deterministic := false, faults := none, items := fun _ => false, random := fun _ => [], ends := [],
      terminates := fun _ => false, expected := fun _ => none, privacy := fun _ => none,
      guess := fun _ => none, qlabel := fun _ => 0, durable := none }
  io := genericContract.io

/-- Thread `0` of `s` goes on as `t`; nothing else changes. -/
def SState.moved (s : SState) (t : Thread) : SState :=
  { s with threads := fun j => if j = 0 then some t else s.threads j }

/-- Thread `0` stands at `rip` in `s`, runs, and has nothing buffered; nobody was asked to stop. -/
structure SState.Ready (s : SState) (t : Thread) (rip : Nat) : Prop where
  thread : s.threads 0 = some t
  runs : t.done = false
  free : t.blocked = false
  empty : t.buf = []
  here : t.rip = rip
  calm : s.stopping = []

theorem Ready.start : (SState.start genericOs).Ready (Thread.start genericOs.startRegs genericOs.startFlags) 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A constant, a copy or a jump is a step of the thread. -/
theorem move_step {code : Nat → Option SInstr} {s : SState} {t t' : Thread} {rip : Nat} {i : SInstr}
    (h : s.Ready t rip) (hc : code rip = some i) (hi : (∃ d n, n < 2 ^ 64 ∧ i = .movRI d n ∧ t' = (t.set d n).next) ∨
      (∃ d r, i = .movRR d r ∧ t' = (t.set d (t.reg r)).next) ∨ ∃ k, i = .jmp k ∧ t' = { t with rip := k }) :
    SStep code genericOs shwZero s (.exec 0 rip) (s.moved t') ∧ (s.moved t').Ready t' t'.rip := by
  obtain ⟨h1, h2, h3, h4, rfl, h6⟩ := h
  have hstop : 0 ∉ s.stopping.map Prod.fst := by rw [h6]; exact List.not_mem_nil
  obtain ⟨d, n, hn, rfl, rfl⟩ | ⟨d, r, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ := hi
  · refine ⟨SStep.exec h1 h2 h3 hc (decide_eq_true hn) (.movRI d n) (fun _ h => nomatch h) (fun h => nomatch h) ?_
      hstop, ⟨rfl, h2, h3, h4, rfl, h6⟩⟩
    rintro _ _ _ h; cases h
  · refine ⟨SStep.exec h1 h2 h3 hc rfl (.movRR d r) (fun _ h => nomatch h) (fun h => nomatch h) ?_ hstop,
      ⟨rfl, h2, h3, h4, rfl, h6⟩⟩
    rintro _ _ _ h; cases h
  · refine ⟨SStep.exec h1 h2 h3 hc rfl (.jmp k) (fun _ h => nomatch h) (fun h => nomatch h) ?_ hstop,
      ⟨rfl, h2, h3, h4, rfl, h6⟩⟩
    rintro _ _ _ h; cases h

/-- The generic contract gives the range `[a, a + len)` to a call that asks for `len` bytes. -/
theorem maps_given {args : List Nat} {a len : Nat} (hl : args.getD 0 0 = len) (h1 : 2 ^ 32 ≤ a) (h2 : a % 4096 = 0)
    (h3 : a + len ≤ 2 ^ 47) : genericContract.io.maps 2 args a = some (a, len) := by
  subst hl
  exact if_pos ⟨Or.inl rfl, h1, h2, h3⟩

/-- A call for `len` bytes may be answered with any page start whose range is free. -/
theorem map_step {code : Nat → Option SInstr} {s : SState} {t : Thread} {rip a len : Nat} (h : s.Ready t rip)
    (hc : code rip = some .syscall) (hn : t.reg .rax = 2) (hl : t.reg .rdi = len) (h1 : 2 ^ 32 ≤ a)
    (h2 : a % 4096 = 0) (h3 : a + len ≤ 2 ^ 47)
    (hd : ∀ a' len', (a', len') ∈ s.mapped → a + len ≤ a' ∨ a' + len' ≤ a) :
    SStep code genericOs shwZero s (.call 0 2 t.args a []) (callState genericOs shwZero s 0 t a []) := by
  obtain ⟨g1, g2, g3, g4, rfl, g6⟩ := h
  subst hl
  have small : a < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) h3)
    (Nat.pow_lt_pow_right (Nat.lt_succ_self 1) (by omega))
  have step := SStep.call (os := genericOs) (hw := shwZero) (r := a) (ps := []) g1 g2 hc
    (by rw [hn]; exact nofun) (by rw [hn]; exact nofun) (fun _ h => nomatch h) (by rw [hn]; exact nofun) small
    (fun _ h => nomatch h) (by rw [hn]; exact ⟨rfl, Or.inl ⟨a, h1, h2, h3, hd, rfl⟩⟩)
    (by rw [g6]; exact List.not_mem_nil) (by rw [hn]; exact nofun)
  rwa [hn] at step

/-- What a call that maps `a` leaves of the calling thread. -/
def Thread.given (t : Thread) (a : Nat) : Thread :=
  { ((({ t with reg := fun q => word (t.reg q) } : Thread).set .rax a).set .rcx 0).set .r11
      (Flags.rflagsWord t.flags) |>.next with buf := [], done := false, blocked := false }

/-- Behind the call the thread goes on with the address, and the range is mapped on top of those that were. -/
theorem map_ready {s : SState} {t : Thread} {rip a len : Nat} (h : s.Ready t rip) (hn : t.reg .rax = 2)
    (hl : t.reg .rdi = len) (h1 : 2 ^ 32 ≤ a) (h2 : a % 4096 = 0) (h3 : a + len ≤ 2 ^ 47) :
    (callState genericOs shwZero s 0 t a []).Ready (t.given a) (rip + 1) ∧
      (callState genericOs shwZero s 0 t a []).mapped = (a, len) :: s.mapped := by
  obtain ⟨g1, g2, g3, g4, rfl, g6⟩ := h
  subst hl
  have hm : genericOs.maps (t.reg .rax) t.args a = some (a, t.reg .rdi) := by
    rw [hn]
    exact if_pos ⟨Or.inl rfl, h1, h2, h3⟩
  have hs : s.stopped genericOs 0 t = none := by
    rw [SState.stopped, hn]
    rfl
  have he : genericOs.exits (t.reg .rax) = false := by rw [hn]; rfl
  refine ⟨⟨?_, rfl, rfl, rfl, rfl, ?_⟩, ?_⟩
  · simp only [callState, hm, he, Option.isSome_some, Bool.true_or, ↓reduceIte]
    rfl
  · simp only [callState, hs]
    exact g6
  · simp only [callState, hm]

/-- No operation of a run is marked where the image marks nothing. -/
theorem op_unmarked {tr : STrace} {img : SImage} (h : ∀ a, img.ann a = none) (i : Nat) : tr.op img i = none := by
  unfold STrace.op
  split
  · rw [h]; rfl
  · rename_i s k _ _ _ _ _
    cases s.threads k with
    | none => rfl
    | some t => exact congrArg (Option.map _) (h t.rip)
  · rename_i s k _
    cases s.threads k with
    | none => rfl
    | some t => exact congrArg (Option.map _) (h t.rip)
  · rename_i s k _
    cases s.threads k with
    | none => rfl
    | some t => exact congrArg (Option.map _) (h t.rip)
  · rfl

/-- A run without a marked allocation stays within every limit of the marked regions. -/
theorem regionsWithin_none {tr : STrace} {img : SImage}
    (h : ∀ i b s l k p ly, tr.op img i ≠ some (.alloc b s l k p ly)) : RegionsWithin tr img := by
  intro i d lim _ cs _ hc
  cases cs with
  | nil => exact Nat.zero_le _
  | cons c cs =>
    obtain ⟨b, s, l, _, ⟨k, p, ly, ha⟩, _⟩ := hc c List.mem_cons_self
    exact absurd ha (h c b s l k p ly)

/-- The domain of a thread that never entered another one. -/
theorem domainAt_first {tr : STrace} {code : List SInstr} {ann : Nat → Option SOp} {i k : Nat} {t : Thread}
    (h : ∀ i d, tr.op (pageImage code ann) i ≠ some (.switchDomain d)) (ht : tr.threadAt i k = some t) :
    DomainAt tr (pageImage code ann) k i 0 := by
  refine Or.inr ⟨fun s d' _ _ hs => absurd hs (h s d'), 0, ?_, rfl⟩
  rw [STrace.ctx, ht]; rfl

end Gabbro.Core.S
