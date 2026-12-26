module

public import Core.Lang.M0a.Proofs.Image.Live.Program
public import Core.Lang.M0a.Proofs.Image.OnA.Track

/-
  The thread of the image of an accepted text ends on every fair run of S that stops crashing: whatever the host
  answers, each step goes along a way that is finite. So no thread stands still for ever, and the leg that lets one
  stand still only where the context of A may holds of every accepted text.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {I : Img} {T' : Mid → Due → Pt → Prop} {o u : Mid} {d d₀ : Due} {t : S.Thread} {s s' : S.SState}
  {img : S.SImage} {os : S.Os} {hw : S.SHw} {e : S.SEv} {r : Nat}

/-- The thread has ended. -/
def Ended (s : S.SState) : Prop := ∃ t, s.threads 0 = some t ∧ t.done = true

/-- An answered call ends the thread or goes along its way. -/
theorem Alive.calls_far (H : Host I img os hw) (h : Bound I u d t s) (ht : Takes I T' u d (ptOf t s))
    (hT : ∀ u d p, T' u d p → Leads I Nowhere u d p) (hi : img.code t.rip = some .syscall) (hr : r < 2 ^ 64)
    (ha : os.answer s.hist (t.reg .rax) t.args (t.view s.mem) s.mapped r []) :
    Ended (S.callState os hw s 0 t r []) ∨ At I T' (S.callState os hw s 0 t r []) := by
  have hcode : ∀ {i m}, I.code (ptOf t s).rip = some (i, m) → i = .syscall := fun {i m} hc => by
    rw [H.code, show I.code t.rip = some (i, m) from hc] at hi
    exact Option.some.inj hi
  have move : ∀ {g n m}, I.code (ptOf t s).rip = some (.movRI g n, m) → False := fun hc => by cases hcode hc
  -- a call that says nothing goes along the way
  have mute : ∀ {n}, t.reg .rax = n → S.genericContract.io.output n t.args = none →
      S.genericContract.io.input n t.args = none → n ≠ 4 → Takes I T' u d (ptOf t s) →
      At I T' (S.callState os hw s 0 t r []) := fun {n} hx h1 h2 h4 ht => by
    refine (h.calls_on H ht hT hi hr ha).resolve_left fun hs => ?_
    obtain ⟨n', args, r', ps, he, hs⟩ := hs
    cases he
    rw [H.io, hx, h1, h2] at hs
    rcases hs with hs | hs | hs
    · cases hs
    · cases hs
    · exact h4 ((H.exits _).mp hs)
  cases ht with
  | lent hy | noted hy | asked hy => exact absurd H.alone.yard hy
  | go hc hs => rw [hcode hc] at hs; cases hs
  | held hc | drop hc | given hc | enter hc | leave hc => exact (move hc).elim
  | map hc hx h1 h2 h3 h4 h5 => exact .inr (mute hx rfl rfl nofun (.map hc hx h1 h2 h3 h4 h5))
  | unmap hc hx h1 h2 h3 h4 => exact .inr (mute hx rfl rfl nofun (.unmap hc hx h1 h2 h3 h4))
  | @send w _ c x hc hx h1 h2 h3 h10 h8 hs hl =>
    have hx : t.reg .rax = 1 := hx
    obtain ⟨hv, hmp⟩ := plain_call (r := r) H (by rw [hx]; exact nofun) (by rw [hx]; exact nofun)
      (by rw [hx]; exact nofun) (t.view s.mem) s.mapped
    refine .inr (h.answered H (by rw [hx]; exact nofun) (by rw [hx]; exact nofun) (by rw [hx]; exact nofun)
      (v := w) (d' := .no) ?_ hT fun c e => ?_)
    · rw [hmp]
      exact h.kept.same hs.rooms_eq
    · rw [hv, hmp]
      exact hl r c e hr
  | @look _ q hc hx h1 h3 hy _ =>
    have hx : t.reg .rax = 9 := hx
    obtain ⟨hv, hmp⟩ := plain_call (r := r) H (by rw [hx]; exact nofun) (by rw [hx]; exact nofun)
      (by rw [hx]; exact nofun) (t.view s.mem) s.mapped
    obtain ⟨w, hs, hl⟩ := hy r hr
    refine .inr (h.answered H (by rw [hx]; exact nofun) (by rw [hx]; exact nofun) (by rw [hx]; exact nofun)
      (v := w) (d' := .no) ?_ hT fun c e => ?_)
    · rw [hmp]
      exact h.kept.same hs.rooms_eq
    · rw [hv, hmp]
      exact hl c e
  | @wait _ q hc _ hx h1 hy _ =>
    have hx : t.reg .rax = 0 := hx
    obtain ⟨hv, hmp⟩ := plain_call (r := r) H (by rw [hx]; exact nofun) (by rw [hx]; exact nofun)
      (by rw [hx]; exact nofun) (t.view s.mem) s.mapped
    obtain ⟨w, hs, hl⟩ := hy r hr
    refine .inr (h.answered H (by rw [hx]; exact nofun) (by rw [hx]; exact nofun) (by rw [hx]; exact nofun)
      (v := w) (d' := .no) ?_ hT fun c e => ?_)
    · rw [hmp]
      exact h.kept.same hs.rooms_eq
    · rw [hv, hmp]
      exact hl c e
  | exit hc hx =>
    have hx : t.reg .rax = 4 := hx
    refine .inl ⟨OnS.answered os hw t r, ?_, (H.exits _).mpr hx⟩
    rw [(call_state H.toHosted (s := s) (k := 0) (r := r) (by rw [hx]; exact nofun) (by rw [hx]; exact nofun)).1]
    exact if_pos rfl

/-- A look that finds nothing goes along the way. -/
theorem Alive.misses_far (H : Host I img os hw) (h : Bound I u d t s) (hd : t.done = false)
    (ht : Takes I T' u d (ptOf t s)) (hT : ∀ u d p, T' u d p → Leads I Nowhere u d p)
    (hi : img.code t.rip = some .syscall) (hlk : os.looks (t.reg .rax) t.args = true) {c e : Nat}
    (h1 : s'.threads = fun j => if j = 0 then some ((((t.set .rax 0).set .rdx 0).set .rcx c).set .r11 e).next
      else s.threads j) (h2 : s'.mem = s.mem) (h3 : s'.mapped = s.mapped) (h4 : s'.stopping = s.stopping) :
    At I T' s' := by
  have hcode : ∀ {i m}, I.code (ptOf t s).rip = some (i, m) → i = .syscall := fun {i m} hc => by
    rw [H.code, show I.code t.rip = some (i, m) from hc] at hi
    exact Option.some.inj hi
  have move : ∀ {g n m}, I.code (ptOf t s).rip = some (.movRI g n, m) → False := fun hc => by cases hcode hc
  have h9 : t.reg .rax = 9 := by
    obtain ⟨c, hc, hio, _⟩ := H.keeps
    rw [(hc.looksAgree _ _).1, hio] at hlk
    exact ((decide_eq_true_iff (p := t.reg .rax = 9 ∧ _)).mp hlk).1
  have other : ∀ {n : Nat}, (ptOf t s).reg .rax = n → n = 9 := fun hx => (show t.reg .rax = _ from hx) ▸ h9
  cases ht with
  | lent hy | noted hy | asked hy => exact absurd H.alone.yard hy
  | go hc hs => rw [hcode hc] at hs; cases hs
  | held hc | drop hc | given hc | enter hc | leave hc => exact (move hc).elim
  | map _ hx | unmap _ hx | send _ hx | wait _ _ hx | exit _ hx => exact absurd (other hx) nofun
  | look _ _ _ _ _ hz =>
    obtain ⟨w, hs, hl⟩ := hz
    have hp : ptOf ((((t.set .rax 0).set .rdx 0).set .rcx c).set .r11 e).next s' =
        ((((ptOf t s).set .rax 0).set .rdx 0).set .rcx c |>.set .r11 e).next := by
      rw [ptOf, h2, h3]
      rfl
    have h0 : ∀ g, (ptOf t s).reg g < 2 ^ 64 := h.small
    refine ⟨w, .no, ((((t.set .rax 0).set .rdx 0).set .rcx c).set .r11 e).next,
      ⟨h1.trans (only_set h.only _), h.entry, h.awake, h4.trans h.still,
        set_small (set_small (set_small (set_small h0 .rax 0) .rdx 0) .rcx c) .r11 e, ?_, fun _ => ?_,
        fun h => ?_, fun _ _ => nofun⟩, hd, ?_⟩
    · rw [h3]
      exact h.kept.same hs.rooms_eq
    · rw [hp]
      exact hT _ _ _ (hl c e)
    · rw [show t.done = true from h] at hd
      cases hd
    · rw [hp]
      exact hl c e

/-- Every step of the thread ends it or goes along its way. -/
theorem Alive.strides (R : Quits I o d₀) (H : Host I img os hw) (h : Bound I u d t s) (hd : t.done = false)
    (ht : Takes I T' u d (ptOf t s)) (hT : ∀ u d p, T' u d p → Leads I Nowhere u d p)
    (hs : S.SStep img.code os hw s e s') (ho : Own e) (hth : e.thread = some 0) : Ended s' ∨ At I T' s' := by
  cases hs with
  | exec hk _ _ hi _ he =>
    obtain ⟨rfl, rfl⟩ := h.unique hk
    exact .inr (h.goes_on H hd ht hT hi he rfl rfl rfl rfl)
  | call hk _ hi _ _ _ _ hr _ ha =>
    obtain ⟨rfl, rfl⟩ := h.unique hk
    obtain rfl := H.stores ha
    exact h.calls_far H ht hT hi hr ha
  | wait hk _ hi hb =>
    obtain ⟨rfl, rfl⟩ := h.unique hk
    rw [(H.asks (h.asked R.toRuns H hd hi) (R.calls H h hd hi)).1] at hb
    cases hb
  | miss hk _ hi hl =>
    obtain ⟨rfl, rfl⟩ := h.unique hk
    exact .inr (h.misses_far H hd ht hT hi hl rfl rfl rfl rfl)
  | _ => first | exact ho.elim | cases hth

/-- On a fair run that crashes no more the thread ends. -/
theorem Lone.ends {st : Nat → S.SState} {lb : Nat → S.SEv} {n : Nat} (L : Lone img os hw st lb n)
    (F : S.Fair img os hw st lb) (R : Quits I o d₀) (H : Host I img os hw) {p : Pt}
    (hl : Leads I Nowhere u d p) : ∀ {m t}, n ≤ m → Bound I u d t (st m) → t.done = false →
      ptOf t (st m) = p → ∃ i, n ≤ i ∧ Ended (st i) := by
  induction hl with
  | here h => exact h.elim
  | quiet hs hq hl ih =>
    intro m t hn h hd hp
    exact ih hn (h.lines hs hq (hp ▸ hl) hd) hd hp
  | move T' ht hT ih =>
    intro m t hn h hd hp
    obtain ⟨i, h1, h2, t₁, h3, h4, h5, _⟩ := L.next F R H hn h hd
    have hi := Nat.le_succ_of_le (Nat.le_trans hn h1)
    rcases h3.strides R H (h4.trans hd) (by rw [h5, hp]; exact ht) hT (L.steps i) (L.own i) h2 with
      hx | ⟨u', d', t', ha, hd', hx⟩
    · exact ⟨i + 1, hi, hx⟩
    · exact ih _ _ _ hx hi ha hd' rfl

/-- A crash shows in context `0`. -/
theorem crash_new {tr : S.STrace} (h : sShown img (tr ++ [(s, .crash)]) 0 = sShown img tr 0) : False := by
  have h1 := congrArg (fun x => x.2.length) h
  dsimp only [sShown] at h1
  rw [exchanges_snoc, List.filter_append, List.length_append] at h1
  exact absurd h1 (Nat.ne_of_gt (Nat.lt_succ_self _))

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory)
include ha hr ho

/-- **The thread of an accepted text ends** on every fair run of its image that crashes no more from some step on,
    whatever the host answers and however often a look finds nothing. -/
theorem image_ends {t : String} (ht : M.accepts t) {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M.scontract t) os)
    (hh : M.hwOkS t hw) {st : Nat → S.SState} {lb : Nat → S.SEv} {n : Nat} (h : S.InfRun (M.simage t) os hw st lb)
    (hf : S.Fair (M.simage t) os hw st lb) (hc : ∀ m, n ≤ m → lb m ≠ .crash) : ∃ i, n ≤ i ∧ Ended (st i) := by
  rw [ha] at ht
  obtain ⟨p, hp, rfl⟩ := accepts_program ht
  have H := prog_host M hr ho hp hos hh
  have R := prog_ends hp
  have run : ∀ m, S.SRun (M.simage p.text) os hw (S.SState.start os) (S.prefixOf st lb m) (st m) := fun m => by
    induction m with
    | zero => rw [h.1]; exact .nil _
    | succ m ih => rw [S.prefixOf_succ]; exact ih.snoc (h.2.1 m)
  obtain ⟨u, d, t, hb, _⟩ := (tells_run R.toRuns H (run n) (tells_start R.toRuns H) (h.2.2 n)).1.on
  by_cases hd : t.done = true
  · exact ⟨n, Nat.le_refl _, t, hb.zero, hd⟩
  have L : Lone (M.simage p.text) os hw st lb n := by
    refine ⟨h.2.1, fun m => ?_, hc⟩
    refine (prog_seen M hr ho hp hos hh (run (m + 1)) (h.2.2 _)).own (st m, lb m) ?_
    rw [S.prefixOf_succ]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hd := Bool.eq_false_iff.mpr hd
  exact L.ends hf R H (hb.on hd) (Nat.le_refl _) hb hd rfl

/-- No thread of an accepted text stands still for ever. -/
theorem never_still {t : String} (ht : M.accepts t) {os : S.Os} {hw : S.SHw} {st : Nat → S.SState}
    {lb : Nat → S.SEv} {k c n : Nat} : ¬ M.StandsStillS t os hw st lb k c n := by
  rintro ⟨hos, hh, h, _, hf, hs⟩
  -- one thread runs, and its context is `0`
  have only : ∀ m, n ≤ m → k = 0 ∧ c = 0 := fun m hm => by
    have ht := ht
    rw [ha] at ht
    obtain ⟨p, hp, rfl⟩ := accepts_program ht
    have H := prog_host M hr ho hp hos hh
    have run : S.SRun (M.simage p.text) os hw (S.SState.start os) (S.prefixOf st lb m) (st m) := by
      clear hm
      induction m with
      | zero => rw [h.1]; exact .nil _
      | succ m ih => rw [S.prefixOf_succ]; exact ih.snoc (h.2.1 m)
    obtain ⟨t₀, h1, h2, _⟩ := (prog_seen M hr ho hp hos hh run (h.2.2 m)).last
    obtain ⟨⟨t₁, h3, _, _, h4⟩, _⟩ := hs m hm
    rw [h1] at h3
    replace h3 : (if k = 0 then some t₀ else none) = some t₁ := h3
    by_cases h0 : k = 0
    · rw [if_pos h0] at h3
      obtain rfl := Option.some.inj h3
      rw [h2, H.ctx] at h4
      exact ⟨h0, (Option.some.inj h4).symm⟩
    · rw [if_neg h0] at h3
      cases h3
  obtain ⟨rfl, rfl⟩ := only n (Nat.le_refl _)
  obtain ⟨i, h1, t₁, h2, h3⟩ := image_ends M ha hr ho ht hos hh h hf fun m hm hc => by
    have h1 := (hs (m + 1) (Nat.le_succ_of_le hm)).2.trans (hs m hm).2.symm
    rw [S.prefixOf_succ, hc] at h1
    exact crash_new h1
  obtain ⟨⟨t₂, h4, h5, _⟩, _⟩ := hs i h1
  rw [h2] at h4
  cases h4
  rw [h3] at h5
  cases h5

/-- **A thread of S stands still for ever only where the context of A may.** -/
theorem stalls_as_a {t : String} (ht : M.accepts t) : M.StallsAsA t :=
  fun _ _ _ _ _ _ _ h => (never_still M ha hr ho ht h).elim

end Gabbro.Core.Lang.M0a.OnS
