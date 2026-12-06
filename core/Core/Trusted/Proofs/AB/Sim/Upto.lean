module

public import Core.Trusted.Proofs.AB.Inv.Domain

/-
  B's `Thread` consumes a context's events from the first on; a run of A produces them one after another.
  `Upto` is the same derivation built forward along the indices of the run: silent steps at a point see the
  context's next event from that point on, an event of the context is emitted, the tick of its instruction
  follows and then its touch, a transient run comes, an answer arrives, a fault or a touch of the outside
  comes (context `0`), or another context acts, or a crash starts the context again from its entry. A
  context's events include every crash. After a stop only answers, crashes, faults, touches of the outside
  and other contexts follow (`Stopped`). Both convert into `Thread`.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The events context `c` follows from index `τ` on, with their indices: its own and the crashes. -/
def evsFrom (x : Execution) (c : Ctx) (τ : Nat) : List (Nat × Ev) :=
  if τ < x.size then
    match x.event τ with
    | some e => if Mine c e then (τ, e) :: evsFrom x c (τ + 1) else evsFrom x c (τ + 1)
    | none => evsFrom x c (τ + 1)
  else []
termination_by x.size - τ

theorem evsFrom_ge {x : Execution} {c : Ctx} {τ : Nat} (h : x.size ≤ τ) : evsFrom x c τ = [] := by
  rw [evsFrom, if_neg (by omega)]

theorem evsFrom_cons {x : Execution} {c : Ctx} {τ : Nat} {e : Ev} (hτ : τ < x.size) (he : x.event τ = some e)
    (hc : Mine c e) : evsFrom x c τ = (τ, e) :: evsFrom x c (τ + 1) := by
  rw [evsFrom, if_pos hτ, he]
  dsimp only
  rw [if_pos hc]

theorem evsFrom_mine {x : Execution} {c : Ctx} {τ : Nat} {e : Ev} (hτ : τ < x.size) (he : x.event τ = some e)
    (hc : e.ctx = c) : evsFrom x c τ = (τ, e) :: evsFrom x c (τ + 1) :=
  evsFrom_cons hτ he (Or.inl hc)

theorem evsFrom_crash {x : Execution} {c : Ctx} {τ : Nat} (hτ : τ < x.size) (he : x.event τ = some .crash) :
    evsFrom x c τ = (τ, .crash) :: evsFrom x c (τ + 1) :=
  evsFrom_cons hτ he (Or.inr rfl)

theorem evsFrom_other {x : Execution} {c : Ctx} {τ : Nat} (h : ∀ e, x.event τ = some e → ¬ Mine c e) :
    evsFrom x c τ = evsFrom x c (τ + 1) := by
  by_cases hτ : τ < x.size
  · rw [evsFrom, if_pos hτ]
    cases he : x.event τ with
    | none => rfl
    | some e =>
      dsimp only
      rw [if_neg (h e he)]
  · rw [evsFrom_ge (by omega), evsFrom_ge (by omega)]

/-- The events from `τ` on are the events of `c` and the crashes at indices from `τ` on. -/
theorem mem_evsFrom {x : Execution} {c : Ctx} (hdom : ∀ i, (x.event i).isSome = true ↔ i < x.size) :
    ∀ d τ, x.size - τ = d → ∀ p, p ∈ evsFrom x c τ ↔ τ ≤ p.1 ∧ x.event p.1 = some p.2 ∧ Mine c p.2 := by
  intro d
  induction d with
  | zero =>
    intro τ hd p
    rw [evsFrom_ge (by omega)]
    constructor
    · intro h
      exact absurd h List.not_mem_nil
    · rintro ⟨h1, h2, _⟩
      have := (hdom p.1).mp (by rw [h2]; rfl)
      omega
  | succ d ih =>
    intro τ hd p
    have hτ : τ < x.size := by omega
    have ih' := ih (τ + 1) (by omega) p
    cases he : x.event τ with
    | none =>
      rw [evsFrom_other (fun e h => by rw [he] at h; cases h), ih']
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨by omega, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨?_, h2, h3⟩
        rcases Nat.eq_or_lt_of_le h1 with heq | hlt
        · rw [← heq, he] at h2
          cases h2
        · exact hlt
    | some e =>
      by_cases hc : Mine c e
      · rw [evsFrom_cons hτ he hc, List.mem_cons, ih']
        constructor
        · rintro (rfl | ⟨h1, h2, h3⟩)
          · exact ⟨Nat.le_refl _, he, hc⟩
          · exact ⟨by omega, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          rcases Nat.eq_or_lt_of_le h1 with heq | hlt
          · left
            obtain ⟨p1, p2⟩ := p
            dsimp only at heq h2
            subst heq
            rw [he] at h2
            cases h2
            rfl
          · exact Or.inr ⟨hlt, h2, h3⟩
      · rw [evsFrom_other (fun e' h => by rw [he] at h; cases h; exact hc), ih']
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨by omega, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨?_, h2, h3⟩
          rcases Nat.eq_or_lt_of_le h1 with heq | hlt
          · rw [← heq, he] at h2
            cases h2
            exact absurd h3 hc
          · exact hlt

/-- The events from `τ` on come in increasing index order. -/
theorem evsFrom_sorted (x : Execution) (c : Ctx) :
    ∀ d τ, x.size - τ = d → (evsFrom x c τ).Pairwise (fun p q => p.1 < q.1) ∧ ∀ p ∈ evsFrom x c τ, τ ≤ p.1 := by
  intro d
  induction d with
  | zero =>
    intro τ hd
    rw [evsFrom_ge (by omega)]
    exact ⟨List.Pairwise.nil, fun p h => absurd h List.not_mem_nil⟩
  | succ d ih =>
    intro τ hd
    have hτ : τ < x.size := by omega
    obtain ⟨hp, hge⟩ := ih (τ + 1) (by omega)
    cases he : x.event τ with
    | none =>
      rw [evsFrom_other (fun e h => by rw [he] at h; cases h)]
      exact ⟨hp, fun p h => by have := hge p h; omega⟩
    | some e =>
      by_cases hc : Mine c e
      · rw [evsFrom_cons hτ he hc]
        refine ⟨List.Pairwise.cons (fun q hq => by have := hge q hq; dsimp only; omega) hp, fun p h => ?_⟩
        rcases List.mem_cons.mp h with rfl | hm
        · exact Nat.le_refl _
        · have := hge p hm
          omega
      · rw [evsFrom_other (fun e' h => by rw [he] at h; cases h; exact hc)]
        exact ⟨hp, fun p h => by have := hge p h; omega⟩

/-- Context `c` follows the code in B from `t₀` through its events before `τ`, reaching `t`. -/
inductive Upto (x : Execution) (code : Code) (hw : Hw) (c : Ctx) (t₀ : TCtl) : Nat → TCtl → Prop where
  | start : Upto x code hw c t₀ 0 t₀
  | silent {τ : Nat} {t t' : TCtl} {ins : Instr} (dm w : Nat) : Upto x code hw c t₀ τ t → t.owed = none →
      code.instr t.pc = some ins → Silent x hw.hash c (nextIndex x (evsFrom x c τ)) t ins t' →
      x.DomainAt c (nextIndex x (evsFrom x c τ)) dm →
      Upto x code hw c t₀ τ { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm, w, false⟩ }
  | emit {τ : Nat} {t t' : TCtl} {ins : Instr} {e : Ev} (dm w : Nat) : Upto x code hw c t₀ τ t →
      t.owed = none → code.instr t.pc = some ins →
      Emits x hw (fun i => hw.dur i w (t.view i)) c τ t ins e t' → x.DomainAt c τ dm → τ < x.size →
      x.event τ = some e → e.ctx = c →
      Upto x code hw c t₀ (τ + 1) { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm, w, false⟩ }
  | tick {τ : Nat} {t : TCtl} {p : Pending} : Upto x code hw c t₀ τ t → t.owed = some p → p.ticked = false →
      x.uarchAt τ p.cell = p.w → τ < x.size → x.event τ = some (.tick c (hw.dur p.ins p.w p.view)) →
      Upto x code hw c t₀ (τ + 1) { t with owed := some { p with ticked := true } }
  | touch {τ : Nat} {t : TCtl} {p : Pending} : Upto x code hw c t₀ τ t → t.owed = some p → p.ticked = true →
      τ < x.size → x.event τ = some (.touch c p.cell (hw.touch (x.uarchAt τ p.cell) p.ins p.touch)) →
      Upto x code hw c t₀ (τ + 1) { t with owed := none }
  | spec {τ : Nat} {t : TCtl} {pc n w : Nat} (dm : Nat) : Upto x code hw c t₀ τ t → t.owed = none →
      x.DomainAt c τ dm → TransientB x code hw c τ n { t with pc := pc } (x.uarchAt τ (hw.timingCell dm)) w →
      τ < x.size → x.event τ = some (.spec c pc n (hw.timingCell dm) w) → Upto x code hw c t₀ (τ + 1) t
  | answer {τ : Nat} {t : TCtl} {m : Message} : Upto x code hw c t₀ τ t → τ < x.size →
      x.event τ = some (.recv c m) → Upto x code hw c t₀ (τ + 1) t
  | other {τ : Nat} {t : TCtl} : Upto x code hw c t₀ τ t → (∀ e, x.event τ = some e → ¬ Mine c e) →
      Upto x code hw c t₀ (τ + 1) t
  | crash {τ : Nat} {t : TCtl} : Upto x code hw c t₀ τ t → τ < x.size → x.event τ = some .crash →
      Upto x code hw c t₀ (τ + 1) (TCtl.init code c)
  | fault {τ : Nat} {t : TCtl} {l v : Nat} : Upto x code hw c t₀ τ t → τ < x.size →
      x.event τ = some (.fault l v) → 0 = c → Upto x code hw c t₀ (τ + 1) t
  | noise {τ : Nat} {t : TCtl} {cell w : Nat} : Upto x code hw c t₀ τ t → τ < x.size →
      x.event τ = some (.noise cell w) → 0 = c → Upto x code hw c t₀ (τ + 1) t
  | writeBack {τ : Nat} {t : TCtl} {l : Nat} : Upto x code hw c t₀ τ t → τ < x.size →
      x.event τ = some (.writeBack l) → 0 = c → Upto x code hw c t₀ (τ + 1) t
  | glitch {τ : Nat} {t : TCtl} {r : Reg} {v : Nat} {h : Handle} : Upto x code hw c t₀ τ t →
      hw.cpuFaults = true →
      Upto x code hw c t₀ τ { t.put r v (t.lab r) with cap := fun q => if q = r then h else t.cap q }
  /-- The context stopped at `τs`; after the tick and touch of its stop only answers, faults and touches of
      the outside follow (`L`) up to a crash at `τ`, after which it starts again. -/
  | restart {τs τ : Nat} {t : TCtl} {L : List (Nat × Ev)} (dm : Nat) : Upto x code hw c t₀ τs t →
      t.owed = none → code.instr t.pc = some .stop → x.DomainAt c τs dm → τs + 2 < x.size →
      x.event τs = some (.endCtx c) →
      x.event (τs + 1) = some (.tick c (hw.dur .stop (x.uarchAt (τs + 1) (hw.timingCell dm)) (t.view .stop))) →
      x.event (τs + 1 + 1) =
        some (.touch c (hw.timingCell dm) (hw.touch (x.uarchAt (τs + 1 + 1) (hw.timingCell dm)) .stop (t.touchOf t .stop))) →
      evsFrom x c (τs + 1 + 1 + 1) = L ++ evsFrom x c τ →
      (∀ p ∈ L, (∃ m, p.2 = .recv c m) ∨ (∃ l v, p.2 = .fault l v) ∨ (∃ cl w, p.2 = .noise cl w) ∨
        ∃ l, p.2 = .writeBack l) →
      τ < x.size → x.event τ = some .crash → Upto x code hw c t₀ (τ + 1) (TCtl.init code c)

/-- The tail after a stop: its tick and touch, then answers, faults and touches of the outside. -/
theorem stopTail_build {x : Execution} {hw : Hw} {c : Ctx} {dm τs : Nat} {t : TCtl} {L : List (Nat × Ev)}
    (hL : ∀ p ∈ L, (∃ m, p.2 = .recv c m) ∨ (∃ l v, p.2 = .fault l v) ∨ (∃ cl w, p.2 = .noise cl w) ∨
      ∃ l, p.2 = .writeBack l) :
    StopTail x hw c dm t
      ((τs + 1, .tick c (hw.dur .stop (x.uarchAt (τs + 1) (hw.timingCell dm)) (t.view .stop))) ::
        (τs + 1 + 1, .touch c (hw.timingCell dm)
          (hw.touch (x.uarchAt (τs + 1 + 1) (hw.timingCell dm)) .stop (t.touchOf t .stop))) :: L) := by
  have hnt : ∀ p ∈ L, ¬ ∃ d, p.2 = .tick c d := by
    rintro p hp ⟨d, hd⟩
    rcases hL p hp with ⟨m, hm⟩ | ⟨l, v, hm⟩ | ⟨l, v, hm⟩ | ⟨l, hm⟩ <;> rw [hm] at hd <;> cases hd
  have hno : ∀ p ∈ L, ¬ ∃ a b, p.2 = .touch c a b := by
    rintro p hp ⟨a, b, hd⟩
    rcases hL p hp with ⟨m, hm⟩ | ⟨l, v, hm⟩ | ⟨l, v, hm⟩ | ⟨l, hm⟩ <;> rw [hm] at hd <;> cases hd
  refine ⟨fun p hp => ?_, fun p hp q hq hpt hqt => ?_, fun p hp q hq hpt hqt => ?_⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · rcases hL p hp with h1 | h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))
  · rcases List.mem_cons.mp hp with rfl | hp'
    · rcases List.mem_cons.mp hq with rfl | hq'
      · rfl
      · rcases List.mem_cons.mp hq' with rfl | hq''
        · obtain ⟨d, hd⟩ := hqt
          cases hd
        · exact absurd hqt (hnt q hq'')
    · rcases List.mem_cons.mp hp' with rfl | hp''
      · obtain ⟨d, hd⟩ := hpt
        cases hd
      · exact absurd hpt (hnt p hp'')
  · rcases List.mem_cons.mp hp with rfl | hp'
    · obtain ⟨a, b, hd⟩ := hpt
      cases hd
    · rcases List.mem_cons.mp hp' with rfl | hp''
      · rcases List.mem_cons.mp hq with rfl | hq'
        · obtain ⟨a, b, hd⟩ := hqt
          cases hd
        · rcases List.mem_cons.mp hq' with rfl | hq''
          · rfl
          · exact absurd hqt (hno q hq'')
      · exact absurd hpt (hno p hp'')

/-- From `τ₀` to `τ` context `c` only receives answers, faults and touches of the outside while others act. -/
inductive Stopped (x : Execution) (c : Ctx) (τ₀ : Nat) : Nat → Prop where
  | refl : Stopped x c τ₀ τ₀
  | answer {τ : Nat} {m : Message} : Stopped x c τ₀ τ → x.event τ = some (.recv c m) → Stopped x c τ₀ (τ + 1)
  | other {τ : Nat} : Stopped x c τ₀ τ → (∀ e, x.event τ = some e → ¬ Mine c e) → Stopped x c τ₀ (τ + 1)
  | fault {τ l v : Nat} : Stopped x c τ₀ τ → x.event τ = some (.fault l v) → Stopped x c τ₀ (τ + 1)
  | noise {τ cell w : Nat} : Stopped x c τ₀ τ → x.event τ = some (.noise cell w) → Stopped x c τ₀ (τ + 1)
  | writeBack {τ l : Nat} : Stopped x c τ₀ τ → x.event τ = some (.writeBack l) → Stopped x c τ₀ (τ + 1)

/-- A forward derivation and a thread for the rest give a thread from the start. -/
theorem upto_thread {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {t₀ t : TCtl} {τ : Nat}
    (h : Upto x code hw c t₀ τ t) :
    Thread x code hw c t (evsFrom x c τ) → Thread x code hw c t₀ (evsFrom x c 0) := by
  induction h with
  | start => exact id
  | silent dm w _ hown hins hs hdm ih => exact fun ht => ih (Thread.silent dm w hown hins hs hdm ht)
  | emit dm w _ hown hins hem hdm hτ he hc ih =>
    intro ht
    apply ih
    rw [evsFrom_mine hτ he hc]
    exact Thread.emit dm w hown hins hem hdm ht
  | tick _ hown htk hw' hτ he ih =>
    intro ht
    apply ih
    rw [evsFrom_mine (c := c) hτ he rfl]
    exact Thread.tick hown htk hw' ht
  | touch _ hown htk hτ he ih =>
    intro ht
    apply ih
    rw [evsFrom_mine (c := c) hτ he rfl]
    exact Thread.touch hown htk ht
  | spec dm _ hown hdm htr hτ he ih =>
    intro ht
    apply ih
    rw [evsFrom_mine (c := c) hτ he rfl]
    exact Thread.spec dm hown hdm htr ht
  | answer _ hτ he ih =>
    intro ht
    apply ih
    rw [evsFrom_mine (c := c) hτ he rfl]
    exact Thread.answer ht
  | other _ hno ih =>
    intro ht
    apply ih
    rw [evsFrom_other hno]
    exact ht
  | crash _ hτ he ih =>
    intro ht
    apply ih
    rw [evsFrom_crash hτ he]
    exact Thread.crash ht
  | fault _ hτ he hc ih =>
    intro ht
    apply ih
    rw [evsFrom_mine hτ he hc]
    exact Thread.fault ht
  | noise _ hτ he hc ih =>
    intro ht
    apply ih
    rw [evsFrom_mine hτ he hc]
    exact Thread.noise ht
  | writeBack _ hτ he hc ih =>
    intro ht
    apply ih
    rw [evsFrom_mine hτ he hc]
    exact Thread.writeBack ht
  | glitch _ hg ih => exact fun ht => ih (Thread.glitch hg ht)
  | restart dm _ hown hins hdm hsz hend htick htouch hsplit hL hτ hev ih =>
    intro ht
    apply ih
    rw [evsFrom_mine (c := c) (by omega) hend rfl, evsFrom_mine (c := c) (by omega) htick rfl,
      evsFrom_mine (c := c) hsz htouch rfl, hsplit, evsFrom_crash hτ hev]
    exact Thread.stopCrash dm hown hins hdm (stopTail_build hL) ht

/-- After a stop only answers of the context, faults and touches of the outside follow. -/
theorem stopped_recv {x : Execution} {c : Ctx} (hdom : ∀ i, (x.event i).isSome = true ↔ i < x.size)
    {τ₀ τ : Nat} (h : Stopped x c τ₀ τ) :
    ∀ p ∈ evsFrom x c τ₀, p.1 < τ → (∃ m, p.2 = .recv c m) ∨ (∃ l v, p.2 = .fault l v) ∨
      (∃ cell w, p.2 = .noise cell w) ∨ ∃ l, p.2 = .writeBack l := by
  induction h with
  | refl =>
    intro p hp hlt
    have := ((mem_evsFrom hdom _ τ₀ rfl p).mp hp).1
    omega
  | @answer τ m _ he ih =>
    intro p hp hlt
    by_cases hpt : p.1 < τ
    · exact ih p hp hpt
    · have hpe : p.1 = τ := by omega
      obtain ⟨_, h2, _⟩ := (mem_evsFrom hdom _ τ₀ rfl p).mp hp
      rw [hpe, he] at h2
      exact Or.inl ⟨m, (Option.some.inj h2).symm⟩
  | @other τ _ hno ih =>
    intro p hp hlt
    by_cases hpt : p.1 < τ
    · exact ih p hp hpt
    · have hpe : p.1 = τ := by omega
      obtain ⟨_, h2, h3⟩ := (mem_evsFrom hdom _ τ₀ rfl p).mp hp
      rw [hpe] at h2
      exact absurd h3 (hno p.2 h2)
  | @fault τ l v _ he ih =>
    intro p hp hlt
    by_cases hpt : p.1 < τ
    · exact ih p hp hpt
    · have hpe : p.1 = τ := by omega
      obtain ⟨_, h2, _⟩ := (mem_evsFrom hdom _ τ₀ rfl p).mp hp
      rw [hpe, he] at h2
      exact Or.inr (Or.inl ⟨l, v, (Option.some.inj h2).symm⟩)
  | @noise τ cell w _ he ih =>
    intro p hp hlt
    by_cases hpt : p.1 < τ
    · exact ih p hp hpt
    · have hpe : p.1 = τ := by omega
      obtain ⟨_, h2, _⟩ := (mem_evsFrom hdom _ τ₀ rfl p).mp hp
      rw [hpe, he] at h2
      exact Or.inr (Or.inr (Or.inl ⟨cell, w, (Option.some.inj h2).symm⟩))
  | @writeBack τ l _ he ih =>
    intro p hp hlt
    by_cases hpt : p.1 < τ
    · exact ih p hp hpt
    · have hpe : p.1 = τ := by omega
      obtain ⟨_, h2, _⟩ := (mem_evsFrom hdom _ τ₀ rfl p).mp hp
      rw [hpe, he] at h2
      exact Or.inr (Or.inr (Or.inr ⟨l, (Option.some.inj h2).symm⟩))

/-- The events after a stop, up to a later point of the stop, split off before it. -/
theorem stopped_split {x : Execution} {c : Ctx} (hdom : ∀ i, (x.event i).isSome = true ↔ i < x.size)
    {τ₀ τ : Nat} (h : Stopped x c τ₀ τ) :
    ∃ L, evsFrom x c τ₀ = L ++ evsFrom x c τ ∧
      ∀ p ∈ L, (∃ m, p.2 = .recv c m) ∨ (∃ l v, p.2 = .fault l v) ∨ (∃ cl w, p.2 = .noise cl w) ∨
        ∃ l, p.2 = .writeBack l := by
  induction h with
  | refl => exact ⟨[], rfl, fun p hp => absurd hp List.not_mem_nil⟩
  | @answer τ m _ he ih =>
    obtain ⟨L, hL, hp⟩ := ih
    have hτ : τ < x.size := (hdom τ).mp (by rw [he]; rfl)
    refine ⟨L ++ [(τ, .recv c m)], ?_, fun p hm => ?_⟩
    · rw [hL, evsFrom_mine (c := c) hτ he rfl, List.append_assoc]
      rfl
    · rcases List.mem_append.mp hm with h1 | h1
      · exact hp p h1
      · rw [List.mem_singleton.mp h1]
        exact Or.inl ⟨m, rfl⟩
  | @other τ _ hno ih =>
    obtain ⟨L, hL, hp⟩ := ih
    exact ⟨L, by rw [hL, evsFrom_other hno], hp⟩
  | @fault τ l v _ he ih =>
    obtain ⟨L, hL, hp⟩ := ih
    have hτ : τ < x.size := (hdom τ).mp (by rw [he]; rfl)
    by_cases hm : Mine c (.fault l v)
    · refine ⟨L ++ [(τ, .fault l v)], ?_, fun p hq => ?_⟩
      · rw [hL, evsFrom_cons hτ he hm, List.append_assoc]
        rfl
      · rcases List.mem_append.mp hq with h1 | h1
        · exact hp p h1
        · rw [List.mem_singleton.mp h1]
          exact Or.inr (Or.inl ⟨l, v, rfl⟩)
    · exact ⟨L, by rw [hL, evsFrom_other (fun e he' => by rw [he] at he'; cases he'; exact hm)], hp⟩
  | @noise τ cell w _ he ih =>
    obtain ⟨L, hL, hp⟩ := ih
    have hτ : τ < x.size := (hdom τ).mp (by rw [he]; rfl)
    by_cases hm : Mine c (.noise cell w)
    · refine ⟨L ++ [(τ, .noise cell w)], ?_, fun p hq => ?_⟩
      · rw [hL, evsFrom_cons hτ he hm, List.append_assoc]
        rfl
      · rcases List.mem_append.mp hq with h1 | h1
        · exact hp p h1
        · rw [List.mem_singleton.mp h1]
          exact Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))
    · exact ⟨L, by rw [hL, evsFrom_other (fun e he' => by rw [he] at he'; cases he'; exact hm)], hp⟩
  | @writeBack τ l _ he ih =>
    obtain ⟨L, hL, hp⟩ := ih
    have hτ : τ < x.size := (hdom τ).mp (by rw [he]; rfl)
    by_cases hm : Mine c (.writeBack l)
    · refine ⟨L ++ [(τ, .writeBack l)], ?_, fun p hq => ?_⟩
      · rw [hL, evsFrom_cons hτ he hm, List.append_assoc]
        rfl
      · rcases List.mem_append.mp hq with h1 | h1
        · exact hp p h1
        · rw [List.mem_singleton.mp h1]
          exact Or.inr (Or.inr (Or.inr ⟨l, rfl⟩))
    · exact ⟨L, by rw [hL, evsFrom_other (fun e he' => by rw [he] at he'; cases he'; exact hm)], hp⟩

end Gabbro.Core.AB
