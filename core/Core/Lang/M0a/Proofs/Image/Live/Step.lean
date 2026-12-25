module

public import Core.Lang.M0a.Proofs.Image.Live.Moves
public import Core.Lang.M0a.Proofs.Image.Compare.Twin

/-
  What the machine does while its thread is on a finite way: a step of the thread goes along the way or ends it, every
  other step leaves the thread where it is, and a thread without stores under way can always step.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {I : Img} {T' : Mid → Due → Pt → Prop} {o u v : Mid} {d d₀ : Due} {t : S.Thread} {s s' : S.SState}
  {img : S.SImage} {os : S.Os} {hw : S.SHw} {e : S.SEv}

theorem only_set {th : Nat → Option S.Thread} (h : th = fun j => if j = 0 then some t else none) (u : S.Thread) :
    (fun j => if j = 0 then some u else th j) = fun j => if j = 0 then some u else none := by
  subst h
  funext j
  show (if j = 0 then some u else if j = 0 then some t else none) = _
  by_cases h0 : j = 0
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0, if_neg h0, if_neg h0]

theorem Alive.lines (h : Bound I u d t s) {e' : Option Deed} (hs : u.Step e' v) (hq : Quiet e')
    (hl : Leads I Nowhere v d (ptOf t s))
    (hd : t.done = false) : Bound I v d t s :=
  ⟨h.only, h.entry, h.awake, h.still, h.small, h.kept.same (hq.rooms hs), fun _ => hl,
    fun h => (by rw [hd] at h; cases h), fun h => (by rw [hd] at h; cases h)⟩

/-- The calls of the image but call `0` wait for nothing; none starts or stops anything. -/
theorem Host.asks (H : Host I img os hw) {n : Nat} {args : List Nat} (h : Asked n args) (hn : n ≠ 0) :
    os.blocks n args = false ∧ os.stops n args = none ∧ (∀ hist, os.spawn hist n args = none) ∧
      os.awaits n args = none := by
  obtain ⟨c, hc, hio, hsp, _⟩ := H.keeps
  have h0 : n ≠ 0 ∧ n ≠ 3 ∧ n ≠ 8 ∧ n ≠ 11 := by
    rcases h with rfl | rfl | rfl | ⟨rfl, _⟩ | rfl | rfl <;>
      first | exact absurd rfl hn | exact ⟨nofun, nofun, nofun, nofun⟩
  refine ⟨?_, ?_, fun hist => ?_, ?_⟩
  · rw [hc.blocksAgree, hio]
    exact beq_eq_false_iff_ne.mpr h0.1
  · cases h1 : os.stops n args with
    | none => rfl
    | some x =>
      have h2 := ((hc.stops _ _ _).mp h1).1
      rw [hio] at h2
      exact absurd ((decide_eq_true_iff (p := n = 8)).mp h2) h0.2.2.1
  · cases h1 : os.spawn hist n args with
    | none => rfl
    | some x => exact absurd ((hc.spawns _ _ _ x.1 x.2 h1).1.trans hsp) h0.2.1
  · rw [hc.awaitsAgree, hio]
    exact if_neg h0.2.2.2

/-- Where the lines wait for nothing no thread sleeps. -/
theorem Quits.awake (R : Quits I o d₀) (h : Alive I T' u d t s) : t.blocked = false :=
  Bool.eq_false_iff.mpr fun hb => R.never (h.awake hb)

/-- And no call of it is call `0`. -/
theorem Quits.calls (R : Quits I o d₀) (H : Host I img os hw) (h : Bound I u d t s) (hd : t.done = false)
    (hi : img.code t.rip = some .syscall) : t.reg .rax ≠ 0 := fun h0 => by
  obtain ⟨c, hc, hio, _⟩ := H.keeps
  obtain ⟨_, _, _, _, _, hw, _⟩ := h.waiting R.toRuns H hd hi (by rw [hc.blocksAgree, hio]; exact beq_iff_eq.mpr h0)
  exact R.never hw

/-- A step of the thread. -/
theorem Alive.moves (R : Quits I o d₀) (H : Host I img os hw) (h : Bound I u d t s) (hd : t.done = false)
    (ht : Takes I T' u d (ptOf t s)) (hT : ∀ u d p, T' u d p → Leads I Nowhere u d p)
    (hs : S.SStep img.code os hw s e s') (ho : Own e) (hth : e.thread = some 0) :
    Speaks img os e ∨ (e = .miss 0 ∧ S.WaitsOutside img s 0) ∨ At I T' s' := by
  cases hs with
  | exec hk _ _ hi _ he =>
    obtain ⟨rfl, rfl⟩ := h.unique hk
    exact .inr (.inr (h.goes_on H hd ht hT hi he rfl rfl rfl rfl))
  | call hk _ hi _ _ _ _ hr _ ha =>
    obtain ⟨rfl, rfl⟩ := h.unique hk
    obtain rfl := H.stores ha
    exact (h.calls_on H ht hT hi hr ha).imp id .inr
  | wait hk _ hi hb =>
    obtain ⟨rfl, rfl⟩ := h.unique hk
    rw [(H.asks (h.asked R.toRuns H hd hi) (R.calls H h hd hi)).1] at hb
    cases hb
  | miss hk _ hi hl =>
    obtain ⟨rfl, rfl⟩ := h.unique hk
    obtain ⟨c, hc, hio, _⟩ := H.keeps
    refine .inr (.inl ⟨rfl, _, hk, hd, hi, .inr (.inr ?_)⟩)
    rw [H.io, ← hio, ← (hc.looksAgree _ _).1]
    exact hl
  | _ => first | exact ho.elim | cases hth

/-- The thread stands where it stood; what it buffers grew no longer. -/
def Stays (I : Img) (u : Mid) (d : Due) (t : S.Thread) (s s' : S.SState) : Prop :=
  ∃ t', Bound I u d t' s' ∧ t'.done = t.done ∧ ptOf t' s' = ptOf t s ∧ t'.buf.length ≤ t.buf.length

theorem Alive.drains (h : Bound I u d t s) {p : S.Pending} {rest : List S.Pending} (hb : t.buf = p :: rest)
    (h1 : s'.threads = fun j => if j = 0 then some { t with buf := rest } else s.threads j)
    (h2 : s'.mem = p.apply s.mem) (h3 : s'.mapped = s.mapped) (h4 : s'.stopping = s.stopping) :
    Bound I u d { t with buf := rest } s' ∧ ptOf { t with buf := rest } s' = ptOf t s := by
  have hp : ptOf { t with buf := rest } s' = ptOf t s := by
    rw [ptOf, ptOf, h2, h3, S.Thread.view, S.Thread.view, hb]
    rfl
  exact ⟨⟨h1.trans (only_set h.only _), h.entry, h.awake, h4.trans h.still, h.small, by rw [h3]; exact h.kept,
    fun hd => by rw [hp]; exact h.on hd, h.over, h.last⟩, hp⟩

/-- A step that is none of the thread, and no crash; no signal comes where the lines wait for nothing. -/
theorem Alive.rests (hn : ¬ I.waits) (h : Bound I u d t s) (hs : S.SStep img.code os hw s e s') (ho : Own e)
    (hth : e.thread ≠ some 0) (hc : e ≠ .crash) : Stays I u d t s s' ∧
      ∀ p, e = .drain 0 p → ∃ t', s'.threads 0 = some t' ∧ t'.buf.length < t.buf.length := by
  have idle : s'.threads = s.threads → s'.mem = s.mem → s'.mapped = s.mapped → s'.stopping = s.stopping →
      Stays I u d t s s' := fun h1 h2 h3 h4 =>
    ⟨t, h.idle h1 h2 h3 h4, rfl, by rw [ptOf, ptOf, h2, h3], Nat.le_refl _⟩
  cases hs with
  | intr hk _ hb =>
    obtain ⟨rfl, rfl⟩ := h.unique hk
    exact absurd (h.awake hb) hn
  | exec | call | miss | wait => exact absurd (congrArg some (show _ = 0 from ho)) hth
  | @drain _ t₁ p rest hk hb =>
    obtain ⟨rfl, rfl⟩ := h.unique hk
    have hlt : rest.length < t₁.buf.length := by rw [hb]; exact Nat.lt_succ_self _
    refine ⟨⟨{ t₁ with buf := rest }, ?_, rfl, ?_, Nat.le_of_lt hlt⟩, fun _ _ => ⟨_, rfl, hlt⟩⟩
    · exact And.left (h.drains hb rfl rfl rfl rfl)
    · exact And.right (h.drains hb rfl rfl rfl rfl)
  | crash => exact absurd rfl hc
  | evict | spec | sampled | flushDone | evictTorn | flushTorn | clockJump | giveWin | outsideOffer =>
    exact ⟨idle rfl rfl rfl rfl, nofun⟩
  | _ => exact ho.elim

/-- An instruction of the image has an outcome. -/
theorem exec_there {i : S.SInstr} {n : Nat} {m : S.Bytes} (hi : simple i = true)
    (hz : ∀ g, i = .div g → t.reg g ≠ 0 ∧ (t.reg .rdx * S.wordMod + t.reg .rax) / t.reg g < S.wordMod) :
    ∃ t₁ m₁, S.Exec hw n m t i t₁ m₁ ∧ t₁.buf.length ≤ t.buf.length + 1 := by
  cases i with
  | movRI => exact ⟨_, _, .movRI _ _, Nat.le_succ _⟩
  | movRR => exact ⟨_, _, .movRR _ _, Nat.le_succ _⟩
  | load => exact ⟨_, _, .load _ _, Nat.le_succ _⟩
  | store => exact ⟨_, _, .store _ _, Nat.le_of_eq List.length_append⟩
  | alu => exact ⟨_, _, .alu _ _ _ t.flags, Nat.le_succ _⟩
  | div g => exact ⟨_, _, .div g t.flags (hz g rfl).1 (hz g rfl).2, Nat.le_succ _⟩
  | cmp => exact ⟨_, _, .cmp _ _, Nat.le_succ _⟩
  | jmp => exact ⟨_, _, .jmp _, Nat.le_succ _⟩
  | jcc c k =>
    cases h : c.holds t.flags with
    | true => exact ⟨_, _, .jccTaken c k h, Nat.le_succ _⟩
    | false => exact ⟨_, _, .jccNext c k h, Nat.le_succ _⟩
  | setcc d c =>
    refine ⟨_, _, .setcc d c (if c.holds t.flags then 1 else 0) ?_ fun _ => rfl, Nat.le_succ _⟩
    split <;> exact Nat.le_of_ble_eq_true rfl
  | _ => cases hi

/-- The steps the program itself takes. -/
def Plain (e : S.SEv) : Prop :=
  (∃ p, e = .drain 0 p) ∨ (∃ r, e = .exec 0 r) ∨ ∃ n args r, e = .call 0 n args r []

/-- A thread without stores under way can step. -/
theorem Alive.steps (R : Quits I o d₀) (H : Host I img os hw) (h : Bound I u d t s) (hd : t.done = false)
    (hb : t.buf = []) : ∃ e s', S.SStep img.code os hw s e s' ∧ e.thread = some 0 ∧ Plain e ∧
      ∀ n args r ps, e = .call 0 n args r ps → Asked n args := by
  obtain ⟨i, hi, hen, hz, _, hf⟩ := h.safe R.toRuns H hd
  have h0 : 0 ∉ s.stopping.map Prod.fst := by rw [h.still]; exact List.not_mem_nil
  have run : simple i = true → ∃ e s', S.SStep img.code os hw s e s' ∧ e.thread = some 0 ∧ Plain e ∧
      ∀ n args r ps, e = .call 0 n args r ps → Asked n args := fun hs => by
    obtain ⟨t₁, m₁, he, hl⟩ := exec_there (hw := hw) (n := s.starts) (m := s.mem) hs hz
    rw [hb] at hl
    exact ⟨_, _, .exec h.zero hd (R.awake h) hi hen he (fun n _ => Nat.le_trans hl (Nat.succ_le_succ (Nat.zero_le n)))
      (fun h _ => by rw [h] at hs; cases hs) (fun _ _ _ h => by rw [h] at hs; cases hs) h0,
      rfl, .inr (.inl ⟨_, rfl⟩), nofun⟩
  rcases hf with ⟨g, n, rfl⟩ | hs | rfl
  · exact run rfl
  · exact run hs
  · have hq := h.asked R.toRuns H hd hi
    obtain ⟨h1, h2, h3, h4⟩ := H.asks hq (R.calls H h hd hi)
    obtain ⟨c, hc, _⟩ := H.keeps
    obtain ⟨r, ps, ha⟩ := hc.total s.hist (t.reg .rax) t.args (t.view s.mem) s.mapped
    obtain rfl := H.stores ha
    exact ⟨_, _, .call h.zero hd hi (by rw [h2]; exact nofun) (fun h => by rw [h3] at h; cases h)
      (fun n _ => by rw [hb]; exact Nat.zero_le _) (fun h => by rw [h1] at h; cases h) (hc.answerWord _ _ _ _ _ _ _ ha)
      (fun _ h => by cases h) ha h0 (fun j h => by rw [h4] at h; cases h), rfl, .inr (.inr ⟨_, _, _, rfl⟩),
      fun _ _ _ _ h => by cases h; exact hq⟩

end Gabbro.Core.Lang.M0a.OnS
