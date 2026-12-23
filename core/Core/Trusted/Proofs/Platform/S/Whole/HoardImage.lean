module

public import Core.Trusted.Proofs.Platform.S.Whole.HostImages
import Core.Trusted.Proofs.Platform.S.Contract
import Mathlib.Tactic.IntervalCases

/-
  The image that ends every region it marks and never gives the pages back: in a loop it asks for a page, marks it,
  and ends the region. After the second call the host has given two pages away, although one region is live at most.
-/

@[expose] public section

namespace Gabbro.Core.S

def hoardCode : List SInstr :=
  [.movRI .rax 2, .movRI .rdi 4096, .syscall, .movRR .rbx .rax, .movRR .rbx .rbx, .jmp 0]

/-- The copy at `3` is marked as the allocation, the one at `4` as the end of the region. -/
def hoardMarks (a : Nat) : Option SOp :=
  if a = 3 then some (.alloc .rax .rdi 0 0 0) else if a = 4 then some (.finishRegion .rbx true) else none

def hoardImage : SImage := pageImage hoardCode hoardMarks

/-- The thread at the call of a round that begins with `t`. -/
def Thread.round (t : Thread) : Thread := t.asks 2 4096

/-- The thread behind the call that was answered with `a`, behind the mark of the allocation, and behind that of the
    end. -/
def Thread.marked (t : Thread) (a : Nat) : Thread := ((t.round.given a).set .rbx ((t.round.given a).reg .rax)).next
def Thread.ended (t : Thread) (a : Nat) : Thread := ((t.marked a).set .rbx ((t.marked a).reg .rbx)).next

/-- The thread at the start of the next round. -/
def Thread.again (t : Thread) (a : Nat) : Thread := { t.ended a with rip := 0 }

/-- The states of a round that begins in `s` with the thread `t`, before each of its steps. -/
def SState.round1 (s : SState) (t : Thread) : SState := s.moved (t.set .rax 2).next
def SState.round2 (s : SState) (t : Thread) : SState := (s.round1 t).moved t.round
def SState.round3 (s : SState) (t : Thread) (a : Nat) : SState := callState genericOs shwZero (s.round2 t) 0 t.round a
    []
def SState.round4 (s : SState) (t : Thread) (a : Nat) : SState := (s.round3 t a).moved (t.marked a)
def SState.round5 (s : SState) (t : Thread) (a : Nat) : SState := (s.round4 t a).moved (t.ended a)

/-- The steps of a round up to the end of its region. -/
def SState.round (s : SState) (t : Thread) (a : Nat) : STrace :=
  [(s, .exec 0 0), (s.round1 t, .exec 0 1), (s.round2 t, .call 0 2 t.round.args a []), (s.round3 t a, .exec 0 3),
    (s.round4 t a, .exec 0 4)]

/-- Every round is a run of the image, if the page it gets is free. -/
theorem round_run {s : SState} {t : Thread} {a : Nat} (h : s.Ready t 0) (h1 : 2 ^ 32 ≤ a) (h2 : a % 4096 = 0)
    (h3 : a + 4096 ≤ 2 ^ 47) (hd : ∀ a' len', (a', len') ∈ s.mapped → a + 4096 ≤ a' ∨ a' + len' ≤ a) :
    SRun hoardImage genericOs shwZero s (s.round t a) (s.round5 t a) ∧ (s.round5 t a).Ready (t.ended a) 5 ∧
      (s.round5 t a).mapped = (a, 4096) :: s.mapped := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h
  have r1 : (s.round1 t).Ready (t.set .rax 2).next 1 := ⟨rfl, g2, g3, g4, congrArg Nat.succ g5, g6⟩
  have r2 : (s.round2 t).Ready t.round 2 := ⟨rfl, g2, g3, g4, congrArg (· + 2) g5, g6⟩
  obtain ⟨r3, hm⟩ : (s.round3 t a).Ready (t.round.given a) 3 ∧ (s.round3 t a).mapped = (a, 4096) :: s.mapped :=
    map_ready r2 rfl rfl h1 h2 h3
  have r4 : (s.round4 t a).Ready (t.marked a) 4 := ⟨rfl, rfl, rfl, rfl, congrArg (· + 4) g5, r3.calm⟩
  have r5 : (s.round5 t a).Ready (t.ended a) 5 := ⟨rfl, rfl, rfl, rfl, congrArg (· + 5) g5, r3.calm⟩
  exact ⟨.cons (move_step ⟨g1, g2, g3, g4, g5, g6⟩ rfl (.inl ⟨.rax, 2, by omega, rfl, rfl⟩)).1
    (.cons (move_step r1 rfl (.inl ⟨.rdi, 4096, by omega, rfl, rfl⟩)).1
    (.cons (map_step r2 rfl rfl rfl h1 h2 h3 hd)
    (.cons (move_step r3 rfl (.inr (.inl ⟨.rbx, .rax, rfl, rfl⟩))).1
    (.cons (move_step r4 rfl (.inr (.inl ⟨.rbx, .rbx, rfl, rfl⟩))).1 (.nil _))))), r5, hm⟩

/-- The second round begins behind the first, with its page still mapped. -/
def hoard5 : SState := (SState.start genericOs).round5 firstThread (2 ^ 32)
def hoard6 : SState := hoard5.moved (firstThread.again (2 ^ 32))

/-- Two rounds. -/
def hoardTrace : STrace := (SState.start genericOs).round firstThread (2 ^ 32) ++
  ((hoard5, .exec 0 5) :: hoard6.round (firstThread.again (2 ^ 32)) (2 ^ 32 + 4096))

theorem hoard_run : SRun hoardImage genericOs shwZero (SState.start genericOs) hoardTrace
    (hoard6.round5 (firstThread.again (2 ^ 32)) (2 ^ 32 + 4096)) := by
  have h := round_run (a := 2 ^ 32) Ready.start (Nat.le_refl _) rfl (by omega) (fun _ _ h => nomatch h)
  have j := move_step (code := hoardImage.code) (t' := firstThread.again (2 ^ 32)) h.2.1 (i := .jmp 0) rfl
    (.inr (.inr ⟨0, rfl, rfl⟩))
  refine run_append h.1 (.cons j.1 ?_)
  refine (round_run (a := 2 ^ 32 + 4096) j.2 (by omega) (by omega) (by omega) fun a' len' hm => ?_).1
  have hm' : (a', len') ∈ ((2 ^ 32, 4096) :: (SState.start genericOs).mapped) := by
    rw [← h.2.2]; exact hm
  obtain h | h := List.mem_cons.mp hm'
  · injection h with h4 h5
    omega
  · exact nomatch h

/-- The operations of the run: the two pages are marked and their regions ended, at `3`, `4`, `9` and `10`. -/
theorem hoard_op (i : Nat) : hoardTrace.op hoardImage i =
    if i = 3 then some (.alloc (2 ^ 32) 4096 0 0 0 (layoutBytes 4096)) else
    if i = 4 then some (.finishRegion (2 ^ 32) true) else
    if i = 9 then some (.alloc (2 ^ 32 + 4096) 4096 0 0 0 (layoutBytes 4096)) else
    if i = 10 then some (.finishRegion (2 ^ 32 + 4096) true) else none := by
  by_cases h : i < 11
  · interval_cases i <;> rfl
  · have hn : hoardTrace[i]? = none := List.getElem?_eq_none (Nat.not_lt.mp h)
    rw [STrace.op, hn, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem hoard_alloc {c b s l : Nat} (h : Allocates hoardTrace hoardImage c b s l) :
    (c = 3 ∧ b = 2 ^ 32 ∨ c = 9 ∧ b = 2 ^ 32 + 4096) ∧ s = 4096 := by
  obtain ⟨k, p, ly, h⟩ := h
  rw [hoard_op] at h
  by_cases h3 : c = 3
  · rw [if_pos h3] at h
    injection h with h
    injection h with h1 h2
    exact ⟨.inl ⟨h3, h1.symm⟩, h2.symm⟩
  rw [if_neg h3] at h
  by_cases h4 : c = 4
  · rw [if_pos h4] at h
    cases h
  rw [if_neg h4] at h
  by_cases h9 : c = 9
  · rw [if_pos h9] at h
    injection h with h
    injection h with h1 h2
    exact ⟨.inr ⟨h9, h1.symm⟩, h2.symm⟩
  rw [if_neg h9] at h
  split at h <;> cases h

/-- Happens-before goes forward. -/
theorem hb_lt {tr : STrace} {img : SImage} {a b : Nat} (h : SHb tr img a b) : a < b := by
  induction h with
  | po hlt _ _ _ => exact hlt
  | sync hs => exact hs.1
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

/-- At no step both regions are live. -/
theorem hoard_live {c i : Nat} (h : LiveAt hoardTrace hoardImage c i) : c = 3 ∧ i ≤ 4 ∨ c = 9 ∧ 9 < i := by
  obtain ⟨b, s, l, ha, hb, _, he⟩ := h
  obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ := hoard_alloc ha
  · refine .inl ⟨rfl, ?_⟩
    obtain h | h := he 4 (by omega) (.inl ⟨true, hoard_op 4⟩) fun m _ _ h1 h2 _ => absurd h2 (by omega)
    · exact Nat.le_of_eq h.symm
    · exact Nat.le_of_lt (hb_lt h)
  · exact .inr ⟨rfl, hb_lt hb⟩

theorem hoard_regions : RegionsWithin hoardTrace hoardImage := by
  intro i d lim hl cs hn hc
  obtain rfl : 512 = lim := Option.some.inj hl
  have one : ∀ c ∈ cs, (match hoardTrace.op hoardImage c with
      | some (.alloc _ size ..) => (size + 7) / 8
      | _ => 0) = 512 := by
    intro c h
    obtain ⟨b, s, l, _, ha, _⟩ := hc c h
    obtain ⟨_, rfl⟩ := hoard_alloc ha
    obtain ⟨k, p, ly, ha⟩ := ha
    rw [ha]
  cases cs with
  | nil => exact Nat.zero_le _
  | cons c cs => cases cs with
  | nil =>
    rw [List.map_singleton, List.sum_singleton]
    exact Nat.le_of_eq (one c List.mem_cons_self)
  | cons c' cs =>
    obtain ⟨_, _, _, _, _, _, _, h1⟩ := hc c List.mem_cons_self
    obtain ⟨_, _, _, _, _, _, _, h2⟩ := hc c' (List.mem_cons_of_mem _ List.mem_cons_self)
    refine absurd (show c = c' from ?_) fun h => (List.nodup_cons.mp hn).1 (h ▸ List.mem_cons_self)
    have h1 := hoard_live h1
    have h2 := hoard_live h2
    omega

/-- The steps behind the first call that are calls ask for a page and give none back. -/
theorem hoard_call {u k n r : Nat} {s : SState} {args : List Nat} {ps : List Pending}
    (h : hoardTrace[u]? = some (s, .call k n args r ps)) : n = 2 := by
  have hu : u < 11 := (List.getElem?_eq_some_iff.mp h).1
  have no : ∀ {s' : SState} {k' a : Nat}, some (s', SEv.exec k' a) = some (s, .call k n args r ps) → n = 2 := nofun
  have yes : ∀ {s' : SState} {k' r' : Nat} {args' : List Nat} {ps' : List Pending},
      some (s', SEv.call k' 2 args' r' ps') = some (s, .call k n args r ps) → n = 2 := fun h => by
    cases h
    rfl
  interval_cases u <;> first | exact no h | exact yes h

theorem hoard_held {j a : Nat} {s : SState} {args : List Nat} (hj : j < 9)
    (h : hoardTrace[j]? = some (s, .call 0 2 args a [])) (hm : hoardImage.io.maps 2 args a = some (a, 4096)) :
    HeldMap hoardTrace hoardImage j 9 a 4096 := by
  refine ⟨⟨s, 0, 2, args, a, [], h, hm⟩, hj, ?_, ?_⟩
  · rintro ⟨u, s, _, h2, h3⟩
    interval_cases u <;> exact nomatch (Prod.mk.inj (Option.some.inj h3)).2
  · intro u s k n args r ps _ _ h3
    obtain rfl := hoard_call h3
    exact nofun

/-- An image that ends its regions and keeps their pages from the host keeps the count of its marked regions, and
    breaks the memory limit. -/
theorem hoard_breaks : OsOk genericContract genericOs ∧
    SRun hoardImage genericOs shwZero (SState.start genericOs) hoardTrace
      (hoard6.round5 (firstThread.again (2 ^ 32)) (2 ^ 32 + 4096)) ∧
    RegionsWithin hoardTrace hoardImage ∧ ¬ MemoryWithin hoardTrace hoardImage := by
  refine ⟨osOk_genericOs.1, hoard_run, hoard_regions, not_memoryWithin (i := 9) (d := 0) (lim := 512) rfl
    (ms := [(2, 2 ^ 32, 4096), (8, 2 ^ 32 + 4096, 4096)]) ?_ ?_ ?_⟩
  · refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
    exact absurd (Prod.mk.inj (List.mem_singleton.mp h)).1 (by omega)
  · have ho : ∀ i d, hoardTrace.op hoardImage i ≠ some (.switchDomain d) := by
      intro i d h
      rw [hoard_op] at h
      repeat' split at h
      all_goals cases h
    intro m hm
    obtain rfl | hm := List.mem_cons.mp hm
    · exact ⟨hoard_held (j := 2) (by omega) rfl (maps_given (a := 2 ^ 32) (len := 4096) rfl (Nat.le_refl _) rfl
        (by omega)), 0, rfl,
        domainAt_first ho (t := firstThread.round) rfl⟩
    · obtain rfl := List.mem_singleton.mp hm
      exact ⟨hoard_held (j := 8) (a := 2 ^ 32 + 4096) (by omega) rfl (maps_given (len := 4096) rfl (by omega) (by omega)
        (by omega)), 0, rfl,
        domainAt_first ho (t := (firstThread.again (2 ^ 32)).round) rfl⟩
  · have h : hoardImage.io.mappedWords 4096 = 512 := by
      rw [SysIO.mappedWords, show hoardImage.io.pageBytes = 4096 from rfl]
    rw [List.map_cons, List.map_singleton, List.sum_cons, List.sum_singleton, h]
    omega

end Gabbro.Core.S
