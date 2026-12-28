module

public import Core.Lang.M0a.Proofs.Image.Taint.Held
public import Core.Lang.M0a.Proofs.Image.Taint.Walked
public import Core.Lang.M0a.Proofs.Image.Regions.Spoken

/-
  Every answer a step of an image depends on is the last one to its question: a text asks a question once and takes one
  answer to it, so between two answers to a question the machine began again, and a start leaves no answer.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {I : Img} {T : Mid → Due → Pt → Prop} {o u v : Mid} {d d' d₀ : Due} {t t' : S.Thread} {s s' : S.SState}
  {img : S.SImage} {os : S.Os} {hw : S.SHw} {e : S.SEv} {tr : S.STrace} {fin : S.SState} {f : Nat → Place} {i : Nat}
  {τ : S.Taint} {p : Prog}

/-- The answer is the last one the thread took to its question. -/
def Last (τ : S.Taint) (a : Nat × Nat) : Prop := τ.taken 0 a.1 = some a.2

/-- An input is a step of the thread that receives it. -/
theorem input_thread {j k q l r : Nat} (h : tr.input img j k q l r) : tr.thread j = some k := by
  rcases h with ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ <;> (rw [S.STrace.thread, h]; rfl)

/-- One step of the walk, where a call takes no second answer to a question. -/
theorem Does.last (hd : Does I os o d₀ s t e s' t' u d v d') (H : Host I img os hw) (ht : s.threads 0 = some t)
    (hD : img.decl.durable = none) (hw' : ¬ I.waits) (h : Held (Last τ) τ)
    (h1 : ∀ n args r ps q, e = .call 0 n args r ps → img.io.input n args = some q → τ.taken 0 q = none) :
    Held (Last (S.Taint.step0 img τ (s, e))) (S.Taint.step0 img τ (s, e)) ∧
      ∀ q j, (S.Taint.step0 img τ (s, e)).taken 0 q = some j → (τ.taken 0 q = some j ∧ e ≠ .crash) ∨
        j = τ.now ∧ ∃ n args r ps, e = .call 0 n args r ps ∧ img.io.input n args = some q := by
  have same : e ≠ .crash → Held (Last τ) (S.Taint.step0 img τ (s, e)) ∧
      (S.Taint.step0 img τ (s, e)).taken = τ.taken → Held (Last (S.Taint.step0 img τ (s, e)))
        (S.Taint.step0 img τ (s, e)) ∧ ∀ q j, (S.Taint.step0 img τ (s, e)).taken 0 q = some j →
        (τ.taken 0 q = some j ∧ e ≠ .crash) ∨
        j = τ.now ∧ ∃ n args r ps, e = .call 0 n args r ps ∧ img.io.input n args = some q := fun hc ⟨h2, h3⟩ =>
    ⟨h2.mono fun a ha => (congrFun (congrFun h3 0) a.1).trans ha,
      fun q j hj => .inl ⟨(congrFun (congrFun h3 0) q).symm.trans hj, hc⟩⟩
  rcases hd.kind with (he | rfl) | ⟨j, m, rfl, hc, hs⟩ | ⟨⟨r, rfl⟩ | rfl | ⟨_, h⟩, _⟩
  · exact same (fun h => by rw [h] at he; exact he) (h.still he)
  · exact ⟨held_begin hD, nofun⟩
  · exact same nofun (h.exec ht (by rw [H.code, hc]; rfl) hs)
  · generalize t.reg .rax = n at *
    generalize t.args = args at *
    have ht' : ∀ q, (S.Taint.step0 img τ (s, .call 0 n args r [])).taken 0 q =
        if img.io.input n args = some q then some τ.now else τ.taken 0 q := fun q => by
      show (if 0 = 0 ∧ _ then _ else if (s.threads 0).isNone = true then _ else _) = _
      rw [ht]
      by_cases hq : img.io.input n args = some q
      · rw [if_pos hq, if_pos ⟨rfl, hq⟩]
      · rw [if_neg hq, if_neg fun h => hq h.2]
        rfl
    refine ⟨Held.called (h.mono fun a ha => ?_) ht n r args fun q hq => ?_, fun q j hj => ?_⟩
    · rw [Last, ht']
      split
      · next hq => exact absurd ((h1 n args r [] a.1 rfl hq).symm.trans ha) nofun
      · exact ha
    · rw [Last, ht', if_pos hq]
    · rw [ht'] at hj
      split at hj
      · next hq => exact .inr ⟨(Option.some.inj hj).symm, _, _, _, _, rfl, hq⟩
      · exact .inl ⟨hj, nofun⟩
  · exact same nofun ⟨h.missed, rfl⟩
  · exact absurd h hw'

section traced

variable (K : Traced I T (.first p.code) d₀ img os hw tr fin f) (hp : p.Lone) (hD : img.decl.durable = none)
  (hw' : ¬ I.waits)

include K hp hD hw'

/-- The answers at every place, and where each was taken. -/
theorem Traced.lasts : ∀ i, i ≤ tr.length → Held (Last (tr.taint img i)) (tr.taint img i) ∧
    (tr.taint img i).now = i ∧ ∀ q j, (tr.taint img i).taken 0 q = some j →
      (∃ l r, tr.input img j 0 q l r) ∧ j < i ∧ ¬ S.CrashBetween tr j i := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨⟨fun _ => of_nil, of_nil, nofun, nofun, fun _ => of_nil, of_nil⟩, rfl, nofun⟩
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2, h3⟩ := ih (Nat.le_of_lt hi)
    have hq : tr[i]? = some (tr[i].1, tr[i].2) := List.getElem?_eq_getElem hi
    generalize tr[i].1 = s at hq
    generalize tr[i].2 = e at hq
    obtain ⟨ha, _, hd⟩ := K.at_ hq
    have asked : ∀ {n args r ps q}, e = .call 0 n args r ps → img.io.input n args = some q →
        ∃ l r, tr.input img i 0 q l r := fun {n args r ps q} he hn =>
      ⟨_, _, .inl ⟨s, n, args, r, ps, by rw [hq, he], rfl, hn, rfl⟩⟩
    obtain ⟨h4, h5⟩ := hd.last K.host ha.zero hD hw' h1 fun n args r ps q he hn => by
      cases hx : (tr.taint img i).taken 0 q with
      | none => rfl
      | some j =>
        obtain ⟨⟨_, _, h6⟩, h7, h8⟩ := h3 q j hx
        exact absurd (K.answered_once hp hw' h6 (.inl (asked he hn)) h7) h8
    rw [taint_succ hq]
    refine ⟨⟨h4.ans, h4.flag, h4.pcs, h4.buf, h4.mem, h4.shape⟩, congrArg (· + 1) h2, fun q j hj => ?_⟩
    rcases h5 q j hj with ⟨h6, hc⟩ | ⟨rfl, n, args, r, ps, he, hn⟩
    · obtain ⟨h7, h8, h9⟩ := h3 q j h6
      refine ⟨h7, Nat.lt_succ_of_lt h8, fun ⟨k, s', h10, h11, h12⟩ => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h11) with h11 | rfl
      · exact h9 ⟨k, s', h10, h11, h12⟩
      · rw [hq] at h12
        cases h12
        exact hc rfl
    · rw [h2]
      exact ⟨asked he hn, Nat.lt_succ_self i, fun ⟨k, _, h10, h11, _⟩ =>
        absurd (Nat.le_of_lt_succ h11) (Nat.not_le_of_lt h10)⟩

/-- **Every answer an effect depends on is the last to its question of the thread that received it.** -/
theorem Traced.answersCurrent : S.AnswersCurrent tr img := by
  intro i k hk q j hm
  cases hq : tr[i]? with
  | none =>
    rw [S.STrace.thread, hq] at hk
    cases hk
  | some x =>
    obtain ⟨s, e⟩ := x
    obtain ⟨ha, _, hd⟩ := K.at_ hq
    obtain ⟨h, _, hin⟩ := K.lasts hp hD hw' i (Nat.le_of_lt (place_inside hq))
    have hc := pc_held h.pcs
    have hk' := hk
    rw [S.STrace.thread, hq] at hk'
    rw [hq] at hm
    have goal : ∀ {l : List (Nat × Nat)}, (q, j) ∈ l → Of (Last (tr.taint img i)) l →
        ∃ k', tr.thread j = some k' ∧ (tr.taint img i).taken k' q = some j := fun h1 h2 => by
      obtain ⟨⟨_, _, h3⟩, _⟩ := hin q j (h2 _ h1)
      exact ⟨0, input_thread h3, h2 _ h1⟩
    rcases hd.kind with (he | rfl) | ⟨i', m, rfl, hi, hs⟩ | ⟨⟨r, rfl⟩ | rfl | ⟨_, h⟩, hi⟩
    · cases e <;> first | (cases hk'; done) | exact he.elim | cases hm
    · cases hk'
    · obtain rfl : 0 = k := Option.some.inj hk'
      refine .inl (goal hm ?_)
      dsimp only [Option.bind_some]
      rw [K.host.code, hi, ha.zero]
      cases i' <;> first | cases hs | skip
      all_goals
        dsimp only [Option.map_some]
        repeat' first
          | exact hc
          | exact h.ans _
          | exact h.word _
          | exact of_nil
          | exact of_flat fun _ _ => h.ans _
          | refine of_app ?_ ?_
          | split
    · obtain rfl : 0 = k := Option.some.inj hk'
      refine .inl (goal hm ?_)
      dsimp only
      repeat' first
        | exact h.args
        | exact h.range _ _
        | exact of_nil
        | exact of_flat fun _ _ => h.ans _
        | refine of_app ?_ ?_
        | split
    · cases hm
    · exact absurd h hw'

end traced

end Gabbro.Core.Lang.M0a.OnS
