module

public import Core.Lang.M0a.Proofs.Front.Header
public import Core.Lang.M0a.Proofs.Front.Held
public import Core.Lang.M0a.Proofs.Front.Words
public import Core.Lang.M0a.Proofs.Decls.Taken
public import Core.Lang.M0a.Proofs.Image.Lines
public import Core.Lang.M0a.Proofs.Image.Sim.Start

/-
  The locks the lines of a context take have the numbers of the locks of the program, and `0`, the gate; and context `0`
  makes the place of every lock, so its lines take each. So the numbers its lines name are all there are
  (`Prog.Ok.latchEnd_le`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref
open Gabbro.Core.Lang.M0a.OnS (foldl_regs)

variable {k m : KCode} {l n N : Nat} {p : Prog} {c : Ctx}

/-- What stands in blocks of the same length `n` has a place of its own. -/
theorem times_one {a b i j : Nat} (hi : i < n) (hj : j < n) (h : n * a + i = n * b + j) : a = b ∧ i = j := by
  have h0 : 0 < n := Nat.zero_lt_of_lt hi
  have h1 : (n * a + i) / n = (n * b + j) / n := congrArg (· / n) h
  rw [Nat.mul_add_div h0, Nat.mul_add_div h0, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj] at h1
  cases (h1 : a = b)
  exact ⟨rfl, Nat.add_left_cancel h⟩

theorem times_lt {a e i : Nat} (h : a < e) (hi : i < n) : n * a + i < n * e :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) (Nat.mul_le_mul_left n h)

theorem KCode.mem_latched : l ∈ k.latched ↔ ∃ r on, KLine.atom (.more (.lock l r) on) ∈ k.lines := by
  rw [KCode.latched, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    unfold KLine.latch at h
    split at h
    · cases h
      exact ⟨_, _, hx⟩
    · cases h
  · rintro ⟨r, on, h⟩
    exact ⟨_, h, rfl⟩

theorem KCode.lt_latchEnd (h : l ∈ k.latched) : l < k.latchEnd := (foldl_regs k.latched 0).2 l h

theorem KCode.latchEnd_le (h : ∀ l ∈ k.latched, l < n) : k.latchEnd ≤ n := foldl_regs_le _ 0 (Nat.zero_le _) h

theorem KCode.mem_takes : l ∈ k.takes ↔ l ∈ k.latched := by
  rw [KCode.takes, List.mem_filter, List.mem_range, List.contains_iff_mem]
  exact ⟨And.right, fun h => ⟨KCode.lt_latchEnd h, h⟩⟩

theorem KCode.takes_length (k : KCode) : k.takes.length ≤ k.latchEnd :=
  (List.length_filter_le _ _).trans (Nat.le_of_eq List.length_range)

theorem KCode.slots_filled (k : KCode) : k.slots ≤ k.filled :=
  ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)

/-- A lock the line takes or gives back has a number below `N`. -/
def Atom.LockUnder (N : Nat) : Atom → Prop
  | .more (.lock l _) _ | .more (.unlock l) _ => l < N
  | _ => True

theorem Atom.Plain.lockUnder : ∀ a : Atom, a.Plain → a.LockUnder N
  | .more _ _, h => h.elim
  | .load .., _ | .store .., _ | .allocS .., _ | .free _, _ | .send .., _ | .ask _, _ | .take .., _ | .present .., _
  | .payload .., _ | .assert _, _ | .stop, _ => trivial

theorem KCode.latchEnd_under (h : k.All (Atom.LockUnder N)) : k.latchEnd ≤ N := KCode.latchEnd_le fun _ hl =>
  let ⟨_, _, h1⟩ := KCode.mem_latched.mp hl
  h.lines h1

section lines

variable {num : Numbers} {b : Body}

theorem low_lockUnder (h : b.Names num N) (h0 : 0 < N) (vs : Homes) (n : Nat) :
    (b.low num vs n).1.All (Atom.LockUnder N) :=
  low_all Atom.Plain.lockUnder num (T := b.takes) b vs n (.inr ⟨⟨fun _ _ _ _ => trivial, fun _ _ => trivial,
    fun x hx _ => h.1 x hx, fun x hx _ => h.1 x hx, fun _ _ _ => h0, fun _ _ _ => h0, fun _ _ _ _ _ => trivial,
    fun l hl _ => h.2.drops l hl, fun l hl => ⟨trivial, fun _ => h.2.drops l hl⟩, fun _ _ _ _ => trivial⟩,
      fun _ h => h⟩)

theorem close_lockUnder (h : ∀ l ∈ num.drops, l < N) (n : Nat) : (num.close n).All (Atom.LockUnder N) :=
  close_ind (Q := KCode.All (Atom.LockUnder N)) ⟨trivial, trivial⟩ (fun _ _ hk => hk)
    (fun l hl _ hk => ⟨h l hl, trivial, h l hl, hk⟩) fun _ _ _ hk => ⟨trivial, hk⟩

theorem placeAll_lockUnder (hk : k.All (Atom.LockUnder N)) : ∀ (ls : List (Nat × Nat)) (d : List Nat),
    (∀ x ∈ ls, x.1 < N) → (∀ l ∈ d, l < N) → (placeAll n ls d k).All (Atom.LockUnder N)
  | [], _, _, _ => hk
  | (l, v) :: ls, d, h, hd => by
    have hl : l < N := h _ List.mem_cons_self
    refine ⟨hl, lineOf_all (x := .allocL l (n + 1) n 0 0 l) (k := .set _ _ (.cond _ _ _)) (fun _ => trivial)
      ⟨⟨hl, close_lockUnder (num := madeOf d) hd _⟩, trivial, hl,
        placeAll_lockUnder hk ls _ (fun x hx => h x (List.mem_cons_of_mem _ hx)) fun i hi => ?_⟩⟩
    rcases List.mem_append.mp hi with hi | hi
    · exact hd i hi
    · rw [List.mem_singleton.mp hi]
      exact hl

theorem pickAll_lockUnder (hk : k.All (Atom.LockUnder N)) : ∀ (ls : List Nat) (i : Nat),
    (pickAll n i ls k).All (Atom.LockUnder N)
  | [], _ => hk
  | _ :: ls, i => ⟨trivial, pickAll_lockUnder hk ls (i + 1)⟩

theorem lineOf_inside {x : Extra} (hx : ∀ r ∈ x.writes ++ x.reads, r < N) (hk : k.Inside N) : (lineOf x k).Inside N
    := by
  unfold lineOf
  split
  · exact ⟨hx, hk⟩
  · exact hk

theorem requireAll_inside (hk : k.Inside N) : ∀ ps : List Nat, (requireAll ps k).Inside N
  | [] => hk
  | p :: ps => lineOf_inside (x := .require p) below_nil (requireAll_inside hk ps)

theorem openLines_inside {point : Name → Nat} (hk : k.Inside N) : ∀ (n : Nat) (l : List Static),
    (openLines point n l k).Inside N
  | _, [] => hk
  | n, _ :: l => requireAll_inside (lineOf_inside (x := .mark n) below_nil (openLines_inside hk (n + 1) l)) _

theorem placeAll_inside (hn : n + 2 < N) (hk : k.Inside N) : ∀ (ls : List (Nat × Nat)) (d : List Nat),
    (∀ x ∈ ls, x.1 < N) → (∀ l ∈ d, l < N) → (placeAll n ls d k).Inside N
  | [], _, _, _ => hk
  | (l, v) :: ls, d, h, hd => by
    have hl : l < N := h _ List.mem_cons_self
    have h1 : n + 1 < N := Nat.lt_of_succ_lt hn
    have h0 : n < N := Nat.lt_of_succ_lt h1
    have hc : ((madeOf d).close n).Inside N := close_ind (Q := KCode.Inside N) ⟨below_nil, trivial⟩
      (fun h => absurd rfl h) (fun i hi _ hk => ⟨below_nil, below_cons (hd i hi) below_nil, below_nil, hk⟩)
      fun _ h => nomatch h
    have hr := placeAll_inside hn hk ls (d ++ [l]) (fun x hx => h x (List.mem_cons_of_mem _ hx)) fun i hi => by
      rcases List.mem_append.mp hi with hi | hi
      · exact hd i hi
      · rw [List.mem_singleton.mp hi]
        exact hl
    exact ⟨below_nil, h0, below_nil, lineOf_inside (below_cons hl (below_cons h1 (below_cons h0 below_nil)))
      ⟨hn, below_cons h1 below_nil, hn, ⟨below_nil, hc⟩, h0, below_nil, hn, below_nil,
        below_cons hl (below_cons h0 (below_cons hn below_nil)), below_nil, hr⟩⟩

theorem lineOf_sub (x : Extra) (k : KCode) : k.lines ⊆ (lineOf x k).lines := by
  unfold lineOf
  split
  · exact fun _ h => List.mem_cons_of_mem _ h
  · exact fun _ h => h

theorem requireAll_sub (k : KCode) : ∀ ps : List Nat, k.lines ⊆ (requireAll ps k).lines
  | [] => fun _ h => h
  | p :: ps => fun _ h => lineOf_sub (.require p) _ (requireAll_sub k ps h)

theorem openLines_sub (point : Name → Nat) (k : KCode) : ∀ (n : Nat) (l : List Static),
    k.lines ⊆ (openLines point n l k).lines
  | _, [] => fun _ h => h
  | n, _ :: l => fun _ h => requireAll_sub _ _ (lineOf_sub (.mark n) _ (openLines_sub point k (n + 1) l h))

/-- The lines that make the places take each lock. -/
theorem placeAll_takes (n : Nat) (k : KCode) : ∀ (ls : List (Nat × Nat)) (d : List Nat), ∀ x ∈ ls,
    KLine.atom (.more (.lock x.1 x.1) rfl) ∈ (placeAll n ls d k).lines
  | (l, v) :: ls, d, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · have h1 := placeAll_takes n k ls (d ++ [l]) x hx
      refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (lineOf_sub _ _ (List.mem_cons_of_mem _ ?_)))
      refine List.mem_append_right (_ :: _) (List.mem_cons_of_mem _ ?_)
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1)))

end lines

theorem Prog.Ok.takes_at (hp : p.Ok) (c : Ctx) {x : Name} (hx : x ∈ (p.bodyOf c).takes) :
    x ∈ p.locks.map LockDecl.name := by
  by_cases h0 : c = 0
  · subst h0
    exact hp.takes_locks p.zero_context hx
  · rw [Prog.bodyOf, if_neg h0] at hx
    cases hb : p.crew[c - p.firstStarted]? with
    | none =>
      rw [hb] at hx
      exact absurd hx List.not_mem_nil
    | some b =>
      rw [hb] at hx
      exact hp.takes_locks (p.mem_contexts.mpr (.inr ⟨_, b, hb, rfl⟩)) (by rw [p.bodyOf_started hb]; exact hx)

/-- The lines of a context name the locks by their numbers. -/
theorem Prog.Ok.names_at (hp : p.Ok) (c : Ctx) :
    (p.bodyOf c).Names (p.numberAt c) (p.locks.length + 1) := by
  have h1 : ∀ {l}, l ∈ p.latches.map Prod.snd → l < p.locks.length + 1 := fun h =>
    Nat.lt_succ_of_le (Prog.lock_bounds h).2
  refine ⟨fun x hx => ?_, ?_⟩
  · have h2 : p.numberAt c x = p.numberOf x := by
      rw [Prog.numberAt]
      split <;> rfl
    rw [h2]
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (hp.takes_at c hx)
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (show y ∈ (numbered 1 p.locks).map Prod.fst by rw [numbered_fst]; exact hy)
    rw [hp.lock_number hz]
    exact h1 (List.mem_map_of_mem hz)
  · rw [Prog.numberAt]
    split
    · exact ⟨fun c _ hl => h1 (p.giftsTo_sub c hl), fun _ hl => h1 hl, nofun⟩
    · exact ⟨nofun, nofun, fun _ hl => h1 (p.gifts_sub _ hl)⟩

/-- The registers of context `0`. -/
theorem Prog.Ok.code_inside (hp : p.Ok) : p.code.Inside (max (p.locks.length + 4) p.lowBody.2) := by
  have h0 := hp.names_at 0
  rw [p.numberAt_zero, p.bodyOf_zero] at h0
  have h1 : (p.linesOf p.number p.main).Inside (max (p.locks.length + 4) p.lowBody.2) :=
    KCode.Inside.app (by exact ⟨below_nil, trivial⟩) ((names_inside p.number (Nat.le_add_left 1 _) p.main h0 [] p.base
      nofun).mono (Nat.max_le.mpr ⟨Nat.le_trans (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl : 1 ≤ 4) _)
          (Nat.le_max_left _ _),
        Nat.le_max_right _ _⟩))
  refine openLines_inside (placeAll_inside (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)) h1 _ _
    (fun x hx => ?_) fun _ h => (by cases h)) _ _
  have h2 := (Prog.lock_bounds (p.places_fst ▸ List.mem_map_of_mem hx)).2
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_trans h2 (Nat.le_add_right _ 3))) (Nat.le_max_left _ _)

/-- The locks the lines of a context take are those of the program and the gate. -/
theorem Prog.Ok.code_lockUnder (hp : p.Ok) (c : Ctx) :
    (p.codeOf c).All (Atom.LockUnder (p.locks.length + 1)) := by
  have h1 : (p.linesOf (p.numberAt c) (p.bodyOf c)).All (Atom.LockUnder (p.locks.length + 1)) :=
    KCode.All.app (m := .atom .stop .done) ⟨trivial, trivial⟩ (low_lockUnder (hp.names_at c) (Nat.succ_pos _) _ _)
  rw [Prog.codeOf]
  rw [Prog.numberAt] at h1
  split at h1
  · rename_i h0
    rw [if_pos h0]
    rw [Prog.bodyOf, if_pos h0] at h1
    refine openLines_all (fun _ _ => trivial) (fun _ _ => trivial) (placeAll_lockUnder h1 _ _ (fun x hx => ?_)
      fun _ h => (by cases h)) _ _
    exact Nat.lt_succ_of_le (Prog.lock_bounds (p.places_fst ▸ List.mem_map_of_mem hx)).2
  · rename_i h0
    rw [if_neg h0, Prog.crewCode, pickLines]
    split
    · exact requireAll_all (fun _ _ => trivial) h1 _
    · exact ⟨Nat.succ_pos _, pickAll_lockUnder (k := .atom (.more (.unlock 0) rfl) _)
        ⟨Nat.succ_pos _, requireAll_all (fun _ _ => trivial) h1 _⟩ _ _⟩

theorem Prog.Ok.latchEnd_short (hp : p.Ok) (c : Ctx) : (p.codeOf c).latchEnd ≤ p.locks.length + 1 :=
  KCode.latchEnd_under (hp.code_lockUnder c)

theorem numbered_snd : ∀ (n : Nat) (l : List LockDecl), (numbered n l).map Prod.snd = List.range' n l.length
  | _, [] => rfl
  | n, _ :: l => congrArg (n :: ·) (numbered_snd (n + 1) l)

/-- The lines of context `0` take every lock. -/
theorem Prog.latchEnd_main (h : p.locks ≠ []) : p.locks.length + 1 ≤ p.code.latchEnd := by
  have h1 : p.locks.length ∈ p.places.map Prod.fst := by
    rw [p.places_fst, Prog.latches, numbered_snd]
    exact List.mem_range'_1.mpr ⟨List.length_pos_iff.mpr h, Nat.lt_add_of_pos_left Nat.one_pos⟩
  obtain ⟨x, hx, h4⟩ := List.mem_map.mp h1
  have h5 : KLine.atom (.more (.lock x.1 x.1) rfl) ∈ p.code.lines := openLines_sub _ _ _ _ (placeAll_takes _ _ _ _ x hx)
  exact h4 ▸ KCode.lt_latchEnd (KCode.mem_latched.mpr ⟨_, _, h5⟩)

/-- **The lines of context `0` name every lock another context takes.** -/
theorem Prog.Ok.latchEnd_le (hp : p.Ok) (hc : c ∈ p.contexts) : (p.codeOf c).latchEnd ≤ p.code.latchEnd := by
  by_cases h : p.locks = []
  · have h1 : (p.codeOf c).latchEnd = 0 := KCode.latchEnd_none (by
      obtain ⟨m, hw, _⟩ := p.entry_at hc
      have h1 : p.whole.All Atom.Tame := Prog.whole_tame (hp.lockless h)
      rw [hw] at h1
      refine h1.of_app.2.of_app.1.mono fun a ha => ?_
      cases a with
      | more x => cases x <;> first | rfl | exact ha.elim
      | _ => rfl)
    rw [h1]
    exact Nat.zero_le _
  · exact (hp.latchEnd_short c).trans (Prog.latchEnd_main h)

end Gabbro.Core.Lang.M0a
