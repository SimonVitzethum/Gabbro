module

public import Core.Lang.M0a.Proofs.Image.Live.Crew.Ripe
public import Mathlib.Data.Finset.Max

/-
  Some thread can always go on: while one runs, one is ripe (`Rated.someone`), since the locks a thread waits for have
  a higher rank than those it holds and the thread another one waits for waits for none; and a ripe thread whose buffer
  is empty has a step (`Rated.able`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {Γ : Type} {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {G : Trail Γ} {tag : Γ → Nat}
  {R : Rates Γ} {S : Nat → Sight} {D : Nat → Deal} {B : Book} {s : SState} {k : Nat} {t : Thread} {σ : Sight} {L : Lap}
  {T : How → Nat → Sight → Prop}

/-- The host answers every call, a call that starts a thread with every word. -/
structure Obliging (os : Os) : Prop where
  total : ∀ hist n args view mapped, ∃ r, os.answer hist n args view mapped r []
  small : ∀ {hist n args view mapped r}, os.answer hist n args view mapped r [] → r < 2 ^ 64
  any : ∀ hist n args view mapped r, (os.spawn hist n args).isSome = true → r < 2 ^ 64 →
    os.answer hist n args view mapped r []

theorem Lap.Here.stand (h : L.Here σ) : σ.stand = L.at_.stand := by
  rcases h with ⟨_, h⟩ | h | ⟨_, _, _, h⟩ <;> exact h.stand

/-- Where the thread waits for another one, it knows its entry. -/
theorem Case.awaited (h : Case img os hw W T k σ) {g : GReg} (hc : img.code σ.t.rip = some .syscall)
    (h1 : img.ann σ.t.rip = some (.join g)) {j : Nat} (h2 : os.awaits (σ.t.reg .rax) σ.t.args = some j) :
    ∃ K, σ.deal.kids j = some K ∧ img.decl.ctxOf K.entry = some (σ.t.reg g) := by
  have no : ¬ Quiet (img.ann σ.t.rip) := fun h3 => (h3 _ h1).2.2.2 g rfl
  cases h with
  | join _ _ _ _ _ _ h3 h4 h5 h6 =>
    cases h2.symm.trans h4
    obtain ⟨h7, rfl⟩ := h3
    cases h1.symm.trans h7
    exact ⟨_, h5, h6⟩
  | step h3 h4 | take h3 h4 =>
    cases hc.symm.trans h3
    exact absurd rfl h4.2.1
  | look h3 | enter h3 | leave h3 => cases hc.symm.trans h3
  | call | exit | spawn | map | unmap => exact absurd (by assumption) no

/-- **While a thread runs, one is ripe.** -/
theorem Rated.someone (T : Tagged img os hw W G tag) (h : Rated tr img os hw W G tag R S D B s) (hk : Up s k) :
    ∃ k, Ripe img os W R s S k := by
  classical
  obtain ⟨tr', hon⟩ := Onward.some_ (s := s) (s' := s) (e := .crash) h.kept.cold nofun
  have hw' := h.kept.world _ hon.back.1
  have ho := h.kept.ordered _ hon.back.1
  have sees := h.kept.sees _ hon.back.1
  have goes : ∀ {j}, Up s j → R.lap j = none → ∃ P, Goes img os hw W G P ⟨R.tale j, j⟩ (S j) := fun {j} h1 h2 =>
    ⟨_, (h2 ▸ h.near j h1).next⟩
  -- A thread outside every loop that is not ripe waits for another one.
  have waits : ∀ {j}, Up s j → R.lap j = none → Ripe img os W R s S j ∨ ∃ i, tag (R.tale j) = 0 ∧
      (∀ l, (S j).stand l = .out) ∧ (∃ K c, (S j).deal.kids i = some K ∧ img.decl.ctxOf K.entry = some c ∧ c ≠ 0) ∧
      ¬ ∃ u, s.threads i = some u ∧ u.done = true := fun {j} h1 h2 => by
    by_cases h3 : Served img os W (R.lap j) s (S j)
    · exact .inl ⟨h1, h3⟩
    rw [h2] at h3
    obtain ⟨h4, h5⟩ := Classical.not_imp.mp h3
    obtain ⟨i, h6⟩ := not_forall.mp h5
    obtain ⟨h7, h8⟩ := Classical.not_imp.mp h6
    obtain ⟨P, h9⟩ := goes h1 h2
    obtain ⟨h10, h11, g, h12, h13⟩ := T.waits (h9.waits h4 i h7)
    obtain ⟨K, h14, h15⟩ := h9.case.awaited h4 h12 h7
    exact .inr ⟨i, h10, h11, ⟨K, _, h14, h15, h13⟩, h8⟩
  by_cases hl : ∃ j L, Up s j ∧ R.lap j = some L
  · have lt : ∀ {j}, Up s j → j < 2 ^ 64 - 1 := fun {j} ⟨t, h1, _⟩ => Nat.lt_of_not_le fun h2 => by
      cases (h.kept.few j h2).symm.trans h1
    have top : ∃ j L, Up s j ∧ R.lap j = some L ∧ ∀ j' L', Up s j' → R.lap j' = some L' → W.rank L'.l ≤ W.rank L.l := by
      generalize 2 ^ 64 - 1 = N at lt
      let A := (Finset.range N).filter fun j => ∃ L, Up s j ∧ R.lap j = some L
      have hA : A.Nonempty := by
        obtain ⟨j, L, h1, h2⟩ := hl
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt h1), L, h1, h2⟩⟩
      obtain ⟨j, h1, h2⟩ := A.exists_max_image (fun j => (R.lap j).elim 0 fun L => W.rank L.l) hA
      obtain ⟨_, L, h3, h4⟩ := Finset.mem_filter.mp h1
      refine ⟨j, L, h3, h4, fun j' L' h5 h6 => ?_⟩
      have h7 := h2 j' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt h5), L', h5, h6⟩)
      rw [h4, h6] at h7
      exact h7
    obtain ⟨j, L, h1, h2, h3⟩ := top
    obtain ⟨t, h4, h5⟩ := id h1
    obtain ⟨h6, h7⟩ := (h2 ▸ h.near j h1).lap
    have h8 := (sees j t h4 h5).stand L.l
    rw [h7.stand, h6.stand] at h8
    obtain ⟨_, l₁, l₂, h9, h10⟩ := h8
    -- The number of the first in the queue is the one the lock serves.
    have first : ∀ {i L' m₁ m₂}, Up s i → R.lap i = some L' → L'.l = L.l → (B.ring L.l).line = m₁ ++ i :: m₂ → m₁ = [] →
        Ripe img os W R s S i := fun {i L' m₁ m₂} g1 g2 g3 g4 g5 => by
      refine ⟨g1, ?_⟩
      rw [g2]
      obtain ⟨u, g6, g7⟩ := id g1
      obtain ⟨g8, g9⟩ := (g2 ▸ h.near i g1).lap
      have g10 := (sees i u g6 g7).stand L'.l
      rw [g9.stand, g8.stand, g3] at g10
      obtain ⟨_, n₁, n₂, g11, g12⟩ := g10
      have g13 : n₁ = [] := by
        subst g5
        cases n₁ with
        | nil => rfl
        | cons x n₁ =>
          have g14 := (ho.ring L.l).one
          rw [g11] at g14
          cases g4.symm.trans g11
          exact absurd (List.mem_append_right n₁ List.mem_cons_self) (List.nodup_cons.mp g14).1
      show wordOf s.mem (W.turn L'.l) = L'.v
      rw [g3, (hw'.words L.l).turn, g12, g13]
      rfl
    cases l₁ with
    | nil => exact ⟨j, first h1 h2 rfl h9 rfl⟩
    | cons i l₁ =>
      have g1 : i ∈ (B.ring L.l).line := by rw [h9]; exact List.mem_cons_self
      have g2 : Up s i := (hw'.runs i).mp ((ho.ring L.l).live i g1)
      obtain ⟨u, g3, g4⟩ := id g2
      have g5 := (sees i u g3 g4).stand L.l
      cases g6 : R.lap i with
      | none =>
        rcases waits g2 g6 with g7 | ⟨_, _, g7, _⟩
        · exact ⟨i, g7⟩
        · rw [g7 L.l] at g5
          exact absurd g1 g5
      | some L' =>
        by_cases g7 : L'.l = L.l
        · exact ⟨i, first (m₁ := []) g2 g6 g7 h9 rfl⟩
        · obtain ⟨g8, g9⟩ := (g6 ▸ h.near i g2).lap
          rw [g9.stand] at g5
          rcases g8.others L.l (Ne.symm g7) with g10 | ⟨_, g10⟩
          · rw [g10] at g5
            exact absurd g1 g5
          · exact absurd g10 (Nat.not_lt_of_le (h3 i L' g2 g6))
  · have none_ : ∀ {j}, Up s j → R.lap j = none := fun {j} h1 => by
      cases h2 : R.lap j with
      | none => rfl
      | some L => exact absurd ⟨j, L, h1, h2⟩ hl
    rcases waits hk (none_ hk) with h1 | ⟨i, _, _, ⟨K, c, h2, h3, h4⟩, h5⟩
    · exact ⟨k, h1⟩
    obtain ⟨t, h6, h7⟩ := id hk
    rw [h.kept.deal k t h6 h7] at h2
    obtain ⟨u, h8, h9, _⟩ := h.kept.bound.kids k t h6 h7 i K h2
    have h10 : u.done = false := Bool.eq_false_iff.mpr fun h10 => h5 ⟨u, h8, h10⟩
    have h11 : tag (R.tale i) = c := Option.some.inj ((h.tags i u h8 h10).symm.trans (h9 ▸ h3))
    rcases waits ⟨u, h8, h10⟩ (none_ ⟨u, h8, h10⟩) with h12 | ⟨_, h12, _⟩
    · exact ⟨i, h12⟩
    · exact absurd (h11.symm.trans h12) h4

/-- An instruction that is no call and no flush has an outcome where the buffer is empty. -/
theorem exec_able {i : SInstr} {n : Nat} {m : Bytes} (hb : t.buf = []) (h1 : i ≠ .syscall) (h2 : ∀ o, i ≠ .clflush o)
    (hz : ∀ g, i = .div g → t.reg g ≠ 0 ∧ (t.reg .rdx * wordMod + t.reg .rax) / t.reg g < wordMod) :
    ∃ t₁ m₁, Exec hw n m t i t₁ m₁ ∧ t₁.buf.length ≤ 1 := by
  have none_ : t.buf.length ≤ 1 := by rw [hb]; exact Nat.zero_le _
  cases i with
  | movRI => exact ⟨_, _, .movRI _ _, none_⟩
  | movRR => exact ⟨_, _, .movRR _ _, none_⟩
  | load => exact ⟨_, _, .load _ _, none_⟩
  | store => exact ⟨_, _, .store _ _, by rw [hb]; exact Nat.le_refl _⟩
  | alu => exact ⟨_, _, .alu _ _ _ t.flags, none_⟩
  | div g => exact ⟨_, _, .div g t.flags (hz g rfl).1 (hz g rfl).2, none_⟩
  | cmp => exact ⟨_, _, .cmp _ _, none_⟩
  | jmp => exact ⟨_, _, .jmp _, none_⟩
  | jcc c k =>
    cases h : c.holds t.flags with
    | true => exact ⟨_, _, .jccTaken c k h, none_⟩
    | false => exact ⟨_, _, .jccNext c k h, none_⟩
  | locked => exact ⟨_, _, .locked _ _ _ t.flags hb, by rw [Thread.locked_buf]; exact none_⟩
  | mfence => exact ⟨_, _, .mfence hb, none_⟩
  | syscall => exact absurd rfl h1
  | clflush o => exact absurd rfl (h2 o)
  | hash => exact ⟨_, _, .hash _ _ _ t.free, none_⟩
  | setcc d c =>
    refine ⟨_, _, .setcc d c (if c.holds t.flags then 1 else 0) ?_ fun _ => rfl, none_⟩
    split <;> exact Nat.le_of_ble_eq_true rfl
  | mac => exact ⟨_, _, .mac _ _ _ t.free, none_⟩
  | lfence => exact ⟨_, _, .lfence, none_⟩

/-- No place of a text is at a flush, and its calls stop no thread. -/
theorem Case.calm (h : Case img os hw W T k σ) : (∀ o, img.code σ.t.rip ≠ some (.clflush o)) ∧
    (img.code σ.t.rip = some .syscall → img.io.stops (σ.t.reg .rax) = false) := by
  refine ⟨fun o h1 => ?_, fun h1 => (h.asks h1).2.1⟩
  cases h with
  | step h2 h3 | take h2 h3 =>
    cases h1.symm.trans h2
    exact absurd rfl (h3.2.2 o)
  | look h2 | enter h2 | leave h2 | call h2 | exit h2 | spawn _ _ h2 | join h2 | map h2 | unmap h2 =>
    cases h1.symm.trans h2

/-- **What a ripe thread whose buffer is empty can do.** An instruction that is no call has an outcome; a call that
    starts no thread takes every answer of the host, one that starts a thread the first free number, and a look may also
    find nothing. -/
theorem Rated.may (E : Home img os hw W) (T : Tagged img os hw W G tag) (O : Obliging os)
    (h : Rated tr img os hw W G tag R S D B s) (hroom : ∃ j < 2 ^ 64 - 1, s.threads j = none)
    (hk : Ripe img os W R s S k) (hb : bufOf s k = []) :
    (img.code (S k).t.rip ≠ some .syscall ∧ ∃ i s', SStep img.code os hw s (.exec k i) s') ∨
    img.code (S k).t.rip = some .syscall ∧ ∃ t, s.threads k = some t ∧ t.done = false ∧ (S k).t.reg = t.reg ∧
      (∀ r, os.answer s.hist (t.reg .rax) t.args (t.view s.mem) s.mapped r [] →
        (os.spawn s.hist (t.reg .rax) t.args).isSome = false → ∃ s', SStep img.code os hw s
          (.call k (t.reg .rax) t.args r []) s') ∧
      ((os.spawn s.hist (t.reg .rax) t.args).isSome = true → ∃ j s', j < 2 ^ 64 - 1 ∧ SStep img.code os hw s
        (.call k (t.reg .rax) t.args j []) s') ∧
      (os.looks (t.reg .rax) t.args = true → ∃ s', SStep img.code os hw s (.miss k) s') := by
  obtain ⟨tr', hon⟩ := Onward.some_ (s := s) (s' := s) (e := .crash) h.kept.cold nofun
  obtain ⟨hup, hserved⟩ := hk
  obtain ⟨t, h1, h2⟩ := id hup
  have hself := h.kept.sees _ hon.back.1 k t h1 h2
  obtain ⟨hcase, hawake⟩ := h.fates T hup
  rw [bufOf_some h1] at hb
  have hs' := hself.self
  have hstill : k ∉ s.stopping.map Prod.fst := by rw [h.kept.lasting.still]; exact List.not_mem_nil
  obtain ⟨i, h3, hz⟩ := hcase.runs
  have hrip : (S k).t.rip = t.rip := by rw [hs']; rfl
  have hreg : (S k).t.reg = t.reg := by rw [hs']; rfl
  have hargs : (S k).t.args = t.args := by rw [Thread.args, Thread.args, hreg]
  have hflush := hcase.calm.1
  have hnostop := hcase.calm.2
  by_cases hi : i = .syscall
  · subst hi
    refine .inr ⟨h3, t, h1, h2, hreg, ?_⟩
    have hblocks := hawake h3
    rw [hreg, hargs] at hblocks
    have hstop := hnostop h3
    rw [hreg] at hstop
    have hdone : ∀ j, os.awaits (t.reg .rax) t.args = some j → (s.threads j).all Thread.done = true := fun j h4 => by
      cases h5 : R.lap k with
      | none =>
        rw [h5] at hserved
        obtain ⟨u, h6, h7⟩ := hserved h3 j (by rw [hreg, hargs]; exact h4)
        rw [h6]
        exact h7
      | some L =>
        obtain ⟨h6, h7⟩ := (h5 ▸ h.near k hup).lap
        rcases h6.code h7 with h8 | h8 | h8 <;> cases h3.symm.trans h8
    rw [hrip] at h3
    have go : ∀ r, os.answer s.hist (t.reg .rax) t.args (t.view s.mem) s.mapped r [] →
        ((os.spawn s.hist (t.reg .rax) t.args).isSome → t.buf = [] ∧
          ∀ j, (s.threads j).isNone → (∀ j', j' < j → (s.threads j').isSome) → r = j ∧ j < 2 ^ 64 - 1) →
        ∃ s', SStep img.code os hw s (.call k (t.reg .rax) t.args r []) s' := fun r h4 h5 =>
      ⟨_, .call h1 h2 h3 (fun h6 => by cases hstop.symm.trans (E.firm.stops _ _ _ h6)) h5
        (fun n _ => by rw [hb]; exact Nat.zero_le _) (fun h6 => by cases hblocks.symm.trans h6) (O.small h4)
        (fun _ h6 => by cases h6) h4 hstill hdone⟩
    refine ⟨fun r h4 h5 => go r h4 fun h6 => (nomatch h5.symm.trans h6), fun hsp => ?_, fun h4 =>
      ⟨_, .miss h1 h2 h3 h4 hstill⟩⟩
    · obtain ⟨j, h4, h5⟩ := h.kept.few.first
      have h6 : j < 2 ^ 64 - 1 := by
        obtain ⟨j', h6, h7⟩ := hroom
        refine Nat.lt_of_not_le fun h8 => ?_
        have h9 := h5 j' (Nat.lt_of_lt_of_le h6 h8)
        rw [h7] at h9
        cases h9
      refine ⟨j, (go j (O.any _ _ _ _ _ _ hsp (Nat.lt_of_lt_of_le h6 (Nat.sub_le _ _)))
        fun _ => ⟨hb, fun j' h7 h8 => ?_⟩).imp fun _ h => ⟨h6, h⟩⟩
      have h9 : j = j' := by
        rcases Nat.lt_trichotomy j j' with h9 | h9 | h9
        · have h10 := h8 j h9
          rw [h4] at h10
          cases h10
        · exact h9
        · have h10 := h5 j' h9
          rw [Option.isNone_iff_eq_none.mp h7] at h10
          cases h10
      exact ⟨h9, h9 ▸ h6⟩
  · obtain ⟨t₁, m₁, h4, h5⟩ := exec_able (hw := hw) (n := s.starts) (m := s.mem) hb hi
      (fun o h4 => hflush o (h4 ▸ h3)) (fun g h4 => by
        have h5 := hz g h4
        rwa [hreg] at h5)
    refine .inl ⟨fun h => hi (Option.some.inj (h3.symm.trans h)), _, _, .exec h1 h2 (h.kept.awake k t h1) (hrip ▸ h3)
      (E.firm.encodes _ _ h3) h4 (fun n _ => Nat.le_trans h5 (Nat.succ_le_succ (Nat.zero_le n))) (fun _ a => by
        rw [h.kept.flushed]; exact List.not_mem_nil)
      (fun l o r h6 => .inr ?_) hstill⟩
    have h7 := (hcase.lands hself (h.kept.land _ hon.back.1) h3 (.inr (.inr (.inl ⟨l, r, h6⟩)))).1
    rw [show (S k).t.addr o = t.addr o by rw [Thread.addr, hreg]; rfl] at h7
    exact Nat.le_of_not_lt (word_line h7)

/-- **A ripe thread whose buffer is empty can step.** -/
theorem Rated.able (E : Home img os hw W) (T : Tagged img os hw W G tag) (O : Obliging os)
    (h : Rated tr img os hw W G tag R S D B s) (hroom : ∃ j < 2 ^ 64 - 1, s.threads j = none)
    (hk : Ripe img os W R s S k) (hb : bufOf s k = []) : ∃ e s', SStep img.code os hw s e s' ∧ e.thread = some k ∧
      Tame e ∧ ∃ w, howOf os e = some (k, w) := by
  rcases h.may E T O hroom hk hb with ⟨_, i, s', h1⟩ | ⟨_, t, _, _, _, h1, h2, _⟩
  · exact ⟨_, s', h1, rfl, trivial, _, rfl⟩
  · cases h3 : (os.spawn s.hist (t.reg .rax) t.args).isSome with
    | true => exact let ⟨_, s', _, h4⟩ := h2 h3; ⟨_, s', h4, rfl, rfl, _, rfl⟩
    | false =>
      obtain ⟨r, h4⟩ := O.total s.hist (t.reg .rax) t.args (t.view s.mem) s.mapped
      exact let ⟨s', h5⟩ := h1 r h4 h3; ⟨_, s', h5, rfl, rfl, _, rfl⟩

end Gabbro.Core.S.Ledger
