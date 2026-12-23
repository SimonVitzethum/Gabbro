module

public import Core.Trusted.Proofs.Platform.S.Whole.Units
public import Core.Trusted.Proofs.Ideal.Rearrange

/-
  States of S that differ in nothing the program can read: the words memory held before an update and the last
  quotient, which only transient runs and samples see (`LikeS`). Such states make the same steps, but for what a
  transient run did and what a party sampled.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {img : SImage} {os : Os} {hw : SHw}

/-- The states agree in the threads with their registers and buffers, memory, durable memory and all the host and the
    hardware keep, but for the stale words and the last quotient. -/
structure LikeS (s s' : SState) : Prop where
  threads : s'.threads = s.threads
  mem : s'.mem = s.mem
  durable : s'.durable = s.durable
  starts : s'.starts = s.starts
  flushing : s'.flushing = s.flushing
  mapped : s'.mapped = s.mapped
  offer : s'.offer = s.offer
  hist : s'.hist = s.hist
  stopping : s'.stopping = s.stopping
  aliases : s'.aliases = s.aliases

theorem LikeS.refl (s : SState) : LikeS s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem LikeS.trans {a b c : SState} (h : LikeS a b) (h' : LikeS b c) : LikeS a c :=
  ⟨h'.threads.trans h.threads, h'.mem.trans h.mem, h'.durable.trans h.durable, h'.starts.trans h.starts,
    h'.flushing.trans h.flushing, h'.mapped.trans h.mapped, h'.offer.trans h.offer, h'.hist.trans h.hist,
    h'.stopping.trans h.stopping, h'.aliases.trans h.aliases⟩

/-- The state with other stale words and another last quotient. -/
def SState.shade (s : SState) (st : List (Option Nat × Nat × Nat × List Nat)) (q : Nat × Nat) : SState :=
  { s with stale := st, quot := q }

theorem LikeS.shade {s s' : SState} (h : LikeS s s') : s' = s.shade s'.stale s'.quot := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  cases s; cases s'
  cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases h7; cases h8; cases h9; cases h10
  rfl

/-- The same event, but for what a transient run did or a party sampled. -/
def SameEv (e e' : SEv) : Prop :=
  e' = e ∨ (∃ k sc obs sc' obs', e = .spec k sc obs ∧ e' = .spec k sc' obs') ∨
    ∃ src v src' v', e = .sampled src v ∧ e' = .sampled src' v' ∧
      SEv.visibleB img (.sampled src' v') = SEv.visibleB img (.sampled src v)

theorem SameEv.trans {e e' e'' : SEv} (h : SameEv (img := img) e e') (h' : SameEv (img := img) e' e'') :
    SameEv (img := img) e e'' := by
  rcases h with rfl | ⟨k, a, b, a', b', rfl, rfl⟩ | ⟨a, b, a', b', rfl, rfl, hv⟩
  · exact h'
  · rcases h' with rfl | ⟨k', c, d, c', d', h1, rfl⟩ | ⟨c, d, c', d', h1, -⟩
    · exact Or.inr (Or.inl ⟨k, a, b, a', b', rfl, rfl⟩)
    · cases h1; exact Or.inr (Or.inl ⟨k, a, b, c', d', rfl, rfl⟩)
    · cases h1
  · rcases h' with rfl | ⟨k', c, d, c', d', h1, -⟩ | ⟨c, d, c', d', h1, rfl, hv'⟩
    · exact Or.inr (Or.inr ⟨a, b, a', b', rfl, rfl, hv⟩)
    · cases h1
    · cases h1; exact Or.inr (Or.inr ⟨a, b, c', d', rfl, rfl, hv'.trans hv⟩)

/-- The stores of `bs` in memory `m`, in order. -/
def applyAll (bs : List Pending) (m : Bytes) : Bytes := bs.foldl (fun m p => p.apply m) m

theorem drainAll_mem (j : Nat) : ∀ (bs : List Pending) (m : Bytes) (st : List (Option Nat × Nat × Nat × List Nat)),
    (drainAll j bs m st).1 = applyAll bs m
  | [], _, _ => rfl
  | p :: bs, m, st => drainAll_mem j bs (p.apply m) (staleOf j p m ++ st)

theorem callState_mem (s : SState) (k : Nat) (t : Thread) (r : Nat) (ps : List Pending) :
    (callState os hw s k t r ps).mem = match os.maps (t.reg .rax) t.args r with
      | some (a, len) => fun x => if a ≤ x ∧ x < a + len ∧ os.persistent x = false ∧ os.zeroesMaps = true then 0
          else applyAll ps (applyAll t.buf s.mem) x
      | none => if os.drains (t.reg .rax) t.args r = true then applyAll ps (applyAll t.buf s.mem) else s.mem := by
  unfold callState
  cases h : os.maps (t.reg .rax) t.args r with
  | none =>
      unfold Os.drains
      rw [h]
      show (if ((none : Option (Nat × Nat)).isSome || ((os.unmaps (t.reg .rax) t.args).isSome && r == 0)) = true then
          drainAll k ps (drainAll k t.buf s.mem s.stale).1 (drainAll k t.buf s.mem s.stale).2
        else (s.mem, s.stale)).1 = _
      split
      · rw [drainAll_mem, drainAll_mem]
      · rfl
  | some q =>
      obtain ⟨a, len⟩ := q
      funext x
      show (if a ≤ x ∧ x < a + len ∧ os.persistent x = false ∧ os.zeroesMaps = true then 0
        else (drainAll k ps (drainAll k t.buf s.mem s.stale).1 (drainAll k t.buf s.mem s.stale).2).1 x) = _
      rw [drainAll_mem, drainAll_mem]

theorem read64_lt (m : Bytes) (a : Nat) : read64 m a < 2 ^ 64 := by
  have h : ∀ n, ((List.range n).map fun k => m (a + k) % 256 * 256 ^ k).sum < 256 ^ n := by
    intro n
    induction n with
    | zero => exact Nat.one_pos
    | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append]
        show _ + (m (a + n) % 256 * 256 ^ n + 0) < _
        rw [Nat.add_zero]
        have h1 : m (a + n) % 256 * 256 ^ n ≤ 255 * 256 ^ n :=
          Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
        exact (Nat.add_lt_add_of_lt_of_le ih h1).trans_le (Nat.le_of_eq
          ((Nat.add_comm _ _).trans ((Nat.succ_mul 255 _).symm.trans (Nat.mul_comm _ _))))
  exact (h 8).trans_le (Nat.le_of_eq (Nat.pow_mul 2 8 8).symm)

/-- A party samples a word of a state alike, or of one where other registers stand. -/
theorem sampled_again {s s' : SState} {src : Src} {v : Nat} {w : SState} (h29 : hw.stableHw = true)
    (h : SStep img.code os hw s (.sampled src v) w) :
    ∃ src' v', SStep img.code os hw s' (.sampled src' v') s' ∧
      SEv.visibleB img (.sampled src' v') = SEv.visibleB img (.sampled src v) := by
  cases h with
  | sampled hg _ _ hv =>
      have gate : hw.sampling = true ∨ hw.specFollowsCode = false := by
        rcases hg with h | h | h
        · exact Or.inl h
        · rw [h29] at h; cases h
        · exact Or.inr h.1
      have mem : ∃ v', SStep img.code os hw s' (.sampled (.mem 0) v') s' :=
        ⟨read64 s'.mem 0, .sampled (gate.imp id fun h => Or.inr ⟨h, Or.inl ⟨0, rfl⟩⟩)
          ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩ (read64_lt _ _) (if_pos gate)⟩
      have zero : hw.sampling = true → SStep img.code os hw s' (.sampled .zero 0) s' := fun h =>
        .sampled (Or.inl h) ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩ (Nat.two_pow_pos 64) rfl
      have only : (∀ a, src ≠ .mem a) → (∀ j r, src ≠ .reg j r) → (∀ j, src ≠ .flags j) → hw.sampling = true := by
        intro h1 h2 h3
        rcases hg with h | h | ⟨-, ⟨a, h⟩ | ⟨j, r, h⟩ | ⟨j, h⟩⟩
        · exact h
        · rw [h29] at h; cases h
        · exact absurd h (h1 a)
        · exact absurd h (h2 j r)
        · exact absurd h (h3 j)
      obtain ⟨vm, hm⟩ := mem
      cases src with
      | key a st => exact ⟨.zero, 0, zero (only (fun _ h => by cases h) (fun _ _ h => by cases h) fun _ h => by
          cases h), rfl⟩
      | env a => exact ⟨.zero, 0, zero (only (fun _ h => by cases h) (fun _ _ h => by cases h) fun _ h => by
          cases h), rfl⟩
      | zero => exact ⟨.zero, 0, zero (only (fun _ h => by cases h) (fun _ _ h => by cases h) fun _ h => by
          cases h), rfl⟩
      | quot => exact ⟨.zero, 0, zero (only (fun _ h => by cases h) (fun _ _ h => by cases h) fun _ h => by
          cases h), rfl⟩
      | rem => exact ⟨.zero, 0, zero (only (fun _ h => by cases h) (fun _ _ h => by cases h) fun _ h => by
          cases h), rfl⟩
      | _ => exact ⟨.mem 0, vm, hm, rfl⟩

/-- A state alike makes the same step, to a state alike. -/
theorem SStep.follow {s s' v : SState} {e : SEv} (h29 : hw.stableHw = true) (hl : LikeS s s')
    (h : SStep img.code os hw s e v) :
    ∃ e' v', SStep img.code os hw s' e' v' ∧ LikeS v v' ∧ SameEv (img := img) e e' := by
  rw [hl.shade]
  generalize s'.stale = st
  generalize s'.quot = q
  have like : ∀ {v v' : SState}, SStep img.code os hw (s.shade st q) e v' → LikeS v v' →
      ∃ e' v', SStep img.code os hw (s.shade st q) e' v' ∧ LikeS v v' ∧ SameEv (img := img) e e' :=
    fun h1 h2 => ⟨e, _, h1, h2, Or.inl rfl⟩
  have dead : ∀ {t : Thread} {k : Nat}, (drainAll k t.buf s.mem st).1 = (drainAll k t.buf s.mem s.stale).1 :=
    fun {t k} => (drainAll_mem _ _ _ _).trans (drainAll_mem _ _ _ _).symm
  cases h with
  | exec h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact like (.exec h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | drain h1 h2 => exact like (.drain h1 h2) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | @call k r t ps h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      refine like (.call h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12) ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [callState_mem, callState_mem]; rfl
  | flush h1 h2 h3 h4 h5 h6 =>
      exact like (.flush h1 h2 h3 h4 h5 h6) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | evict => exact like .evict ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | crash h1 => exact like (.crash h1) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | crashWarm h1 => exact like (.crashWarm h1) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | fault h1 h2 => exact like (.fault h1 h2) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | glitch h1 h2 h3 h4 h5 h6 =>
      exact like (.glitch h1 h2 h3 h4 h5 h6) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | @spec k t sc obs h1 h2 h3 h4 h5 =>
      exact ⟨.spec k [] [], _, .spec h1 h2 h3 (Or.inl (.stop _ _)) h5,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inr (Or.inl ⟨k, sc, obs, [], [], rfl, rfl⟩)⟩
  | outside h1 => exact like (.outside h1) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | outsideRead => exact like .outsideRead ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | sampled h1 h2 h3 h4 =>
      obtain ⟨src', v', h5, h6⟩ := sampled_again (s' := s.shade st q) h29
        (SStep.sampled (code := img.code) (os := os) h1 h2 h3 h4)
      exact ⟨_, _, h5, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        Or.inr (Or.inr ⟨_, _, src', v', rfl, rfl, h6⟩)⟩
  | trap h1 h2 h3 h4 h5 h6 =>
      exact like (.trap h1 h2 h3 h4 h5 h6) ⟨rfl, dead, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | flushDone h1 => exact like (.flushDone h1) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | evictTorn h1 => exact like (.evictTorn h1) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | flushTorn h1 h2 => exact like (.flushTorn h1 h2) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | wait h1 h2 h3 h4 h5 h6 =>
      exact like (.wait h1 h2 h3 h4 h5 h6) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | splitTrap h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact like (.splitTrap h1 h2 h3 h4 h5 h6 h7 h8) ⟨rfl, dead, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | outsideOffer h1 h2 h3 h4 h5 =>
      exact like (.outsideOffer h1 h2 h3 h4 h5) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | udTrap h1 h2 h3 h4 h5 =>
      exact like (.udTrap h1 h2 h3 h4 h5) ⟨rfl, dead, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | stopNow h1 h2 h3 h4 h5 =>
      exact like (.stopNow h1 h2 h3 h4 h5) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | clockJump h1 => exact like (.clockJump h1) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | resetDev h1 h2 => exact like (.resetDev h1 h2) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | undWrite h1 h2 => exact like (.undWrite h1 h2) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | undRead h1 => exact like (.undRead h1) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | undSet h1 h2 h3 h4 h5 =>
      exact like (.undSet h1 h2 h3 h4 h5) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | undRip h1 h2 h3 h4 => exact like (.undRip h1 h2 h3 h4) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | copyOut h1 h2 => exact like (.copyOut h1 h2) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | physObs h1 h2 => exact like (.physObs h1 h2) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | restore h1 => exact like (.restore h1) (.refl _)
  | giveWin => exact like .giveWin ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | undRegRead h1 h2 h3 h4 =>
      exact like (.undRegRead h1 h2 h3 h4) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | undFlagsRead h1 h2 h3 h4 =>
      exact like (.undFlagsRead h1 h2 h3 h4) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | undFlagsSet h1 h2 h3 => exact like (.undFlagsSet h1 h2 h3) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | aliasPage h1 h2 h3 h4 h5 =>
      exact like (.aliasPage h1 h2 h3 h4 h5) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | physObsCF h1 h2 h3 => exact like (.physObsCF h1 h2 h3) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | memTrap h1 h2 h3 h4 h5 h6 h7 =>
      exact like (.memTrap h1 h2 h3 h4 h5 h6 h7) ⟨rfl, dead, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | miss h1 h2 h3 h4 h5 => exact like (.miss h1 h2 h3 h4 h5) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | intr h1 h2 h3 h4 h5 h6 h7 =>
      exact like (.intr h1 h2 h3 h4 h5 h6 h7) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | hwFlip h1 => exact like (.hwFlip h1) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | fork h1 => exact like (.fork h1) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | glitchPc h1 h2 h3 h4 h5 h6 h7 =>
      exact like (.glitchPc h1 h2 h3 h4 h5 h6 h7) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Gabbro.Core.S
