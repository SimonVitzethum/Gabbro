module

public import Core.Lang.M0a.Proofs.Image.Several.Crew.Legs
public import Core.Lang.M0a.Proofs.Image.Run.Step

/-
  What the lines of a text exclude under every host and party the image admits (`Crew.tame`): no step traps, no party
  reaches the memory, and the host writes nothing into it. What is left is what a text describes, and a crash.
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

open Gabbro.Core.Lang.M0a.OnS (window_call)

/-- What the text demands of the machine and of its host: its rows exclude faults of the hardware, a reset that leaves
    memory as it is (`noPartialReset`), and undeclared accesses; the contract of the host fills no memory. A crash, and
    a party that does what a window lets it do, stay. -/
structure Firm (img : SImage) (os : Os) (hw : SHw) : Prop where
  answers : ∀ {hist n args view mapped r ps}, os.answer hist n args view mapped r ps → ps = []
  stops : ∀ n args k, os.stops n args = some k → img.io.stops n = true
  encodes : ∀ l i, img.code l = some i → i.encodable = true
  loaded : ∀ q ∈ os.loaded, Whole q
  persistent : ∀ x, os.persistent x = false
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

/-- What stays through the run beside the books: no call opened a window, no stop is under way, and each mapped range is
    one of whole words. -/
structure Lasting (tr : STrace) (img : SImage) (n : Nat) (s : SState) : Prop where
  calls : ∀ g < n, ∀ s k nn args r ps, tr[g]? = some (s, SEv.call k nn args r ps) → img.io.grants nn args = none
  still : s.stopping = []
  whole : ∀ q ∈ s.mapped, Whole q

/-- The instruction accesses the word its operand `o` names. -/
def Names (i : SInstr) (o : Mem) : Prop :=
  (∃ d, i = .load d o) ∨ (∃ r, i = .store o r) ∨ (∃ r, i = .xchg o r) ∨ (∃ r, i = .cmpxchg o r) ∨ i = .clflush o

variable {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {B : Book} {D : Nat → Deal}
  {a k n : Nat} {s s' : SState} {t : Thread} {e : SEv} {P : Nat → Sight → Prop} {σ : Sight} {i : SInstr} {o : Mem}
  {x : Nat → Option Nat} {m : List (Nat × Nat)}

/-- What a call of the text asks of the host. -/
theorem Case.asks (h : Case img os hw W P k σ) (hc : img.code σ.t.rip = some .syscall) :
    img.io.grants (σ.t.reg .rax) σ.t.args = none ∧ img.io.stops (σ.t.reg .rax) = false ∧
      ∀ r q, os.maps (σ.t.reg .rax) σ.t.args r = some q → Whole q := by
  have none : (∀ r, os.maps (σ.t.reg .rax) σ.t.args r = none) →
      ∀ r q, os.maps (σ.t.reg .rax) σ.t.args r = some q → Whole q := fun h r q h1 => by cases (h r).symm.trans h1
  cases h with
  | step h1 h2 | take h1 h2 =>
    cases hc.symm.trans h1
    exact absurd rfl h2.2.1
  | look h1 | enter h1 | leave h1 | share _ _ h1 => cases hc.symm.trans h1
  | call _ _ _ h1 _ h2 | exit _ _ _ h1 _ h2 | spawn _ _ _ _ h1 _ h2 | join _ _ _ h1 _ h2 | unmap _ _ _ h1 _ _ _ _ h2 =>
    exact ⟨h2.grants, h2.stops, none h1⟩
  | map _ _ _ _ _ h2 _ h1 => exact ⟨h2.grants, h2.stops, h1⟩

/-- The code of a place is there, and a division of the text has a quotient. -/
theorem Case.runs (h : Case img os hw W P k σ) : ∃ i, img.code σ.t.rip = some i ∧ ∀ r, i = .div r →
    σ.t.reg r ≠ 0 ∧ (σ.t.reg .rdx * wordMod + σ.t.reg .rax) / σ.t.reg r < wordMod := by
  cases h with
  | step h1 _ h2 | take h1 _ h2 => exact ⟨_, h1, h2.1⟩
  | look h1 | enter h1 | leave h1 | share _ _ h1 | call h1 | exit h1 | spawn _ _ h1 | join h1 | map h1 | unmap h1 =>
    exact ⟨_, h1, nofun⟩

theorem Land.mine (h : Land tr img os W n B s) {b : Nat} (hb : B.own b = some k) : Covered s.mapped b :=
  (h.idle b).resolve_right fun h1 => by cases hb.symm.trans h1.own

theorem Land.locked (h : Land tr img os W n B s) {b : Nat} (hb : Locked W B b) : Covered s.mapped b :=
  (h.idle b).resolve_right fun h1 => h1.locks hb

/-- **Each word an instruction of the text accesses is mapped**: the thread owns it, or it is one of a shared lock. -/
theorem Case.lands (h : Case img os hw W P k σ) (hs' : Sees tr img n B s k t σ) (hl : Land tr img os W n B s)
    (hi : img.code σ.t.rip = some i) (hN : Names i o) :
    8 ∣ σ.t.addr o ∧ ∀ b, σ.t.addr o ≤ b → b < σ.t.addr o + 8 → Covered s.mapped b := by
  have near : ∀ {j}, Local j → Sure σ.t j → img.code σ.t.rip = some j →
      (∀ a, reach σ.t j = some a → ∀ b, a ≤ b → b < a + 8 → σ.own b) →
      8 ∣ σ.t.addr o ∧ ∀ b, σ.t.addr o ≤ b → b < σ.t.addr o + 8 → Covered s.mapped b := fun {j} h1 h2 h3 h4 => by
    cases hi.symm.trans h3
    rcases hN with ⟨d, rfl⟩ | ⟨d, rfl⟩ | ⟨d, rfl⟩ | ⟨d, rfl⟩ | rfl
    · exact ⟨h2.2 _ rfl, fun b h5 h6 => hl.mine ((hs'.own b).mp (h4 _ rfl b h5 h6))⟩
    · exact ⟨h2.2 _ rfl, fun b h5 h6 => hl.mine ((hs'.own b).mp (h4 _ rfl b h5 h6))⟩
    · exact absurd rfl (h1.1 _ _).1
    · exact absurd rfl (h1.1 _ _).2
    · exact absurd rfl (h1.2.2 _)
  have lock : ∀ {l w}, σ.t.addr o = 8 * w → (B.ring l).shared = true → (w = W.tail l ∨ w ∈ (B.ring l).nodes) →
      8 ∣ σ.t.addr o ∧ ∀ b, σ.t.addr o ≤ b → b < σ.t.addr o + 8 → Covered s.mapped b := fun {l w} h1 h2 h3 => by
    rw [h1]
    refine ⟨Nat.dvd_mul_right 8 w, fun b h4 h5 => hl.locked ⟨l, h2, h3.elim (fun h6 => ?_) fun h6 => ?_⟩⟩
    · exact .inr (.inl (h6 ▸ ⟨h4, h5⟩))
    · exact .inl ⟨w, h6, h4, h5⟩
  have none : ∀ {j}, img.code σ.t.rip = some j → (∀ o, ¬ Names j o) →
      8 ∣ σ.t.addr o ∧ ∀ b, σ.t.addr o ≤ b → b < σ.t.addr o + 8 → Covered s.mapped b := fun {j} h1 h2 => by
    cases hi.symm.trans h1
    exact absurd hN (h2 o)
  cases h with
  | step h1 h2 h0 h3 => exact near h2 h0 h1 h3
  | take h1 h2 h0 h3 => exact near h2 h0 h1 fun a h4 => by cases h3.symm.trans h4
  | @look l m p _ _ h1 h2 _ _ h3 =>
    have h4 := hs'.stand l
    rw [h3] at h4
    obtain ⟨h5, _, l₁, l₂, h6, h7⟩ := h4
    cases hi.symm.trans h1
    rcases hN with ⟨d, h8⟩ | ⟨d, h8⟩ | ⟨d, h8⟩ | ⟨d, h8⟩ | h8 <;> cases h8
    exact lock h2 h5 (.inr (Ring.Behind.node ⟨l₁, m, l₂, h6, h7⟩))
  | @enter l _ _ _ h1 h2 _ _ h3 =>
    have h4 := hs'.stand l
    rw [h3] at h4
    cases hi.symm.trans h1
    rcases hN with ⟨d, h8⟩ | ⟨d, h8⟩ | ⟨d, h8⟩ | ⟨d, h8⟩ | h8 <;> cases h8
    exact lock h2 h4.1 (.inl rfl)
  | @leave l _ _ _ _ h1 h2 _ _ h3 =>
    have h4 := hs'.stand l
    rw [h3] at h4
    cases hi.symm.trans h1
    rcases hN with ⟨d, h8⟩ | ⟨d, h8⟩ | ⟨d, h8⟩ | ⟨d, h8⟩ | h8 <;> cases h8
    exact lock h2 h4.1 (.inr (First_node h4.2.1))
  | share _ _ h1 | call h1 | exit h1 | spawn _ _ h1 | join h1 | map h1 | unmap h1 =>
    refine none h1 fun o h => ?_
    rcases h with ⟨d, h8⟩ | ⟨d, h8⟩ | ⟨d, h8⟩ | ⟨d, h8⟩ | h8 <;> cases h8

/-- A word all of whose bytes lie in ranges of whole words lies in one of them. -/
theorem word_present (hm : ∀ q ∈ m, Whole q) (ha : 8 ∣ a) (h : Covered m a) :
    a < 2 ^ 47 ∧ ∃ b len, (b, len) ∈ m ∧ b ≤ a ∧ a + 8 ≤ b + len := by
  obtain ⟨⟨b, len⟩, h1, h2, h3⟩ := h
  obtain ⟨h4, h5, h6⟩ := hm _ h1
  refine ⟨Nat.lt_of_lt_of_le h3 h6, b, len, h1, h2, ?_⟩
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, h7⟩ := Nat.dvd_add h4 h5
  dsimp only at h3 h7 ⊢
  rw [h7] at h3 ⊢
  exact Nat.mul_le_mul_left 8 (Nat.lt_of_mul_lt_mul_left h3 : x + 1 ≤ y)

theorem word_line (ha : 8 ∣ a) : ¬ 56 < a % 64 := by
  obtain ⟨w, rfl⟩ := ha
  rw [show (64 : Nat) = 8 * 8 from rfl, Nat.mul_mod_mul_left]
  exact Nat.not_lt_of_le (Nat.mul_le_mul_left 8 (Nat.le_of_lt_succ (Nat.mod_lt w (Nat.succ_pos 7))) : 8 * _ ≤ 8 * 7)

/-- **A step of a text is one the text describes, or a crash**: nothing the image's rows, host and parties allow makes a
    thread trap, writes into its memory, or stops it. -/
theorem Crew.tame (hF : Firm img os hw) (hI : Crew tr img os W P D n B s) (hR : Lasting tr img n s)
    (hout : OutsideKeeps tr img hw hw.confined) (hcase : ∀ k σ, P k σ → σ.t.done = false → Case img os hw W P k σ)
    (hn : tr[n]? = some (s, e)) (hs : SStep img.code os hw s e s') : Tame e ∨ e = .crash := by
  have no {p : Prop} {b : Bool} (h1 : b = true) (h2 : b = false) : p := by rw [h1] at h2; cases h2
  have shut : ∀ {q a w}, ¬ WindowOpen tr img hw q a n w := fun h => by
    obtain ⟨g, s₁, k, nn, args, r, ps, h1, h2, h3⟩ := window_call h
    rw [hR.calls g h1 _ _ _ _ _ _ h2] at h3
    cases h3
  have place : ∀ {k t}, s.threads k = some t → t.done = false → ∃ σ, Sees tr img n B s k t σ ∧
      Case img os hw W P k σ ∧ σ.t.rip = t.rip ∧ σ.t.reg = t.reg := fun {k t} h1 h2 => by
    obtain ⟨σ, h3, h4, _⟩ := hI.each k t h1 h2
    exact ⟨σ, h3, hcase k σ h4 (by rw [h3.self]; exact h2), by rw [h3.self]; rfl, by rw [h3.self]; rfl⟩
  have hland := hI.land e hn
  have there : ∀ {k t i o}, s.threads k = some t → t.done = false → img.code t.rip = some i → Names i o →
      8 ∣ t.addr o ∧ ∀ b, t.addr o ≤ b → b < t.addr o + 8 → Covered s.mapped b := fun {k t i o} h1 h2 h3 h4 => by
    obtain ⟨σ, h5, h6, h7, h8⟩ := place h1 h2
    have h9 := h6.lands h5 hland (h7 ▸ h3) h4
    rwa [show σ.t.addr o = t.addr o by rw [Thread.addr, Thread.addr, h8]] at h9
  cases hs with
  | call _ _ _ _ _ _ _ _ _ ha => exact .inl (hF.answers ha)
  | crash => exact .inr rfl
  | crashWarm hg => exact no hF.noPartialReset hg.2
  | fault hg => exact hg.elim (fun h => no h hF.faults) (no hF.stableHw)
  | glitch hg | glitchPc hg => exact hg.elim (fun h => no h hF.cpuFaults) (no hF.stableHw)
  | outside =>
    have h1 := hout.1 n _ _ _ _ hn
    exact absurd (h1.2 (hF.parties _ h1.1)) shut
  | outsideRead =>
    have h1 := hout.2 n _ _ _ hn
    exact absurd (h1.2 (hF.parties _ h1.1)) shut
  | trap hk hd _ hc hq =>
    obtain ⟨σ, _, h6, h7, h8⟩ := place hk hd
    obtain ⟨i, h1, h2⟩ := h6.runs
    rw [h7] at h1
    cases h1.symm.trans hc
    have h3 := h2 _ rfl
    rw [h8] at h3
    exact absurd h3 hq
  | splitTrap hk hd _ _ _ hc ha =>
    rcases hc with hc | hc
    · exact absurd ha (word_line (there hk hd hc (.inr (.inr (.inl ⟨_, rfl⟩)))).1)
    · exact absurd ha (word_line (there hk hd hc (.inr (.inr (.inr (.inl ⟨_, rfl⟩))))).1)
  | udTrap hk hd _ hc =>
    obtain ⟨σ, _, h6, h7, _⟩ := place hk hd
    obtain ⟨i, h1, _⟩ := h6.runs
    rw [h7] at h1
    rcases hc with hc | ⟨j, hc, h3⟩
    · cases h1.symm.trans hc
    · exact no (hF.encodes _ _ hc) h3
  | @memTrap k t o hk hd _ _ hc hb =>
    have h1 : ∃ i, img.code t.rip = some i ∧ Names i o := by
      rcases hc with ⟨g, hc⟩ | ⟨g, hc⟩ | ⟨g, hc⟩ | ⟨g, hc⟩ | hc
      · exact ⟨_, hc, .inl ⟨g, rfl⟩⟩
      · exact ⟨_, hc, .inr (.inl ⟨g, rfl⟩)⟩
      · exact ⟨_, hc, .inr (.inr (.inl ⟨g, rfl⟩))⟩
      · exact ⟨_, hc, .inr (.inr (.inr (.inl ⟨g, rfl⟩)))⟩
      · exact ⟨_, hc, .inr (.inr (.inr (.inr rfl)))⟩
    obtain ⟨i, h2, h3⟩ := h1
    obtain ⟨h4, h5⟩ := there hk hd h2 h3
    obtain ⟨h6, h7⟩ := word_present hR.whole h4 (h5 _ (Nat.le_refl _) (Nat.lt_add_of_pos_right (Nat.succ_pos 7)))
    exact hb.elim (fun h => absurd (.inl h6) h) fun h => absurd h7 h
  | stopNow _ _ hm =>
    rw [hR.still] at hm
    cases hm
  | resetDev hg => exact no hF.noPartialReset hg
  | undWrite hg | undRead hg | undSet hg | undRip hg | undRegRead hg | undFlagsRead hg | undFlagsSet hg =>
    exact no hF.noUndeclaredAccess hg
  | copyOut hg | aliasPage hg => exact no hF.residentPrivate hg
  | physObs hg | physObsCF hg => exact no hF.noPhysicalObservation hg
  | restore hg | fork hg => exact no hF.noRestore hg
  | hwFlip hg => exact hg.elim (no hF.stableHw) fun h => no hF.imageIntact h.2
  | exec | drain | flush | evict | wait | intr | miss | spec | sampled | flushDone | evictTorn | flushTorn |
  outsideOffer
    | clockJump | giveWin => exact .inl trivial

/-- What stays, stays through a step of the text. -/
theorem Lasting.goes (h : Lasting tr img n s) (hF : Firm img os hw) (hI : Crew tr img os W P D n B s)
    (hcase : ∀ k σ, P k σ → σ.t.done = false → Case img os hw W P k σ) (hn : tr[n]? = some (s, e))
    (hs : SStep img.code os hw s e s') (he : Tame e) : Lasting tr img (n + 1) s' := by
  have hs2 := hs
  have asks : ∀ {k t}, s.threads k = some t → t.done = false → img.code t.rip = some .syscall →
      img.io.grants (t.reg .rax) t.args = none ∧ img.io.stops (t.reg .rax) = false ∧
        ∀ r q, os.maps (t.reg .rax) t.args r = some q → Whole q := fun {k t} h1 h2 h3 => by
    obtain ⟨σ, h4, h5, _⟩ := hI.each k t h1 h2
    obtain ⟨u, own, val, st, cl, al, de⟩ := σ
    cases h4.self
    exact (hcase k _ h5 h2).asks h3
  refine ⟨fun g hg u k nn args r ps h1 => ?_, ?_, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hg with h2 | rfl
    · exact h.calls g h2 _ _ _ _ _ _ h1
    · cases hn.symm.trans h1
      cases hs with
      | call h2 h3 h4 => exact (asks h2 h3 h4).1
  · cases hs with
    | @call k r t ps h1 h2 h3 =>
      have h4 : os.stops (t.reg .rax) t.args = none := by
        cases h5 : os.stops (t.reg .rax) t.args with
        | none => rfl
        | some j => cases (asks h1 h2 h3).2.1.symm.trans (hF.stops _ _ _ h5)
      have h5 : s.stopped os k t = none := by
        rw [SState.stopped, h4]
      show (match s.stopped os k t with | some (j, _) => (j, k) :: s.stopping | none => s.stopping) = []
      rw [h5]
      exact h.still
    | _ => first | exact he.elim | exact h.still
  · cases hs with
    | @call k r t ps h1 h2 h3 =>
      intro q hq
      cases h4 : os.maps (t.reg .rax) t.args r with
      | some p =>
        rw [callState, h4] at hq
        exact (List.mem_cons.mp hq).elim (fun h5 => h5 ▸ (asks h1 h2 h3).2.2 r p h4) (h.whole q)
      | none =>
        rw [callState, h4] at hq
        change q ∈ ((os.unmaps (t.reg .rax) t.args).filter fun _ =>
          decide (r = 0 ∧ os.leavesMapped (t.reg .rax) t.args = false)).elim s.mapped s.mapped.erase at hq
        cases h5 : (os.unmaps (t.reg .rax) t.args).filter fun _ =>
            decide (r = 0 ∧ os.leavesMapped (t.reg .rax) t.args = false) with
        | none =>
          rw [h5] at hq
          exact h.whole q hq
        | some p =>
          rw [h5] at hq
          exact h.whole q (List.mem_of_mem_erase hq)
    | _ => first | exact he.elim | exact h.whole

end Gabbro.Core.S.Ledger
