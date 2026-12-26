module

public import Core.Lang.M0a.Proofs.Image.Run.Call
public import Core.Trusted.Platform.S.Regions

/-
  Every step of machine S on the image, and every run: the thread goes along the lines, no step traps, no window onto
  its memory is ever open, and the trace shows what the story of the lines shows.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {I : Img} {T : Mid → Due → Pt → Prop} {o u v : Mid} {d d₀ : Due} {t : S.Thread} {s s' : S.SState}
  {img : S.SImage} {os : S.Os} {hw : S.SHw} {X : List Shown} {N : List (Nat × Nat)}
  {l₀ : List (Option Deed)} {e : S.SEv}

/-- The calls the image makes: a message, a room, the end, a look, a room that goes back and a wait. -/
def Asked (n : Nat) (args : List Nat) : Prop :=
  n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 9 ∧ args.getD 2 0 ≠ 0 ∨ n = 10 ∨ n = 0

theorem Alive.asked (R : Runs I T o d₀) (H : Host I img os hw) (h : Alive I T u d t s) (hd : t.done = false)
    (hi : img.code t.rip = some .syscall) : Asked (t.reg .rax) t.args := by
  obtain ⟨v, _, ht⟩ := R.on _ _ _ (h.on hd)
  have hcode : ∀ {i m}, I.code (ptOf t s).rip = some (i, m) → i = .syscall := fun {i m} hc => by
    rw [H.code, show I.code t.rip = some (i, m) from hc] at hi
    exact Option.some.inj hi
  have move : ∀ {g n m}, I.code (ptOf t s).rip = some (.movRI g n, m) → False := fun hc => by cases hcode hc
  cases ht with
  | lent hy | noted hy | asked hy => exact absurd H.alone.yard hy
  | go hc hs => rw [hcode hc] at hs; cases hs
  | held hc | drop hc | given hc | enter hc | leave hc => exact (move hc).elim
  | send _ hx => exact .inl hx
  | map _ hx => exact .inr (.inl hx)
  | exit _ hx => exact .inr (.inr (.inl hx))
  | look _ hx _ h1 =>
    exact .inr (.inr (.inr (.inl ⟨hx, by show t.reg .rdx ≠ 0; rw [show t.reg .rdx = 1 from h1]; exact nofun⟩)))
  | unmap _ hx => exact .inr (.inr (.inr (.inr (.inl hx))))
  | wait _ _ hx => exact .inr (.inr (.inr (.inr (.inr hx))))

theorem behind_self (h : ∀ b n, d ≠ .room b n) : Behind d u u := by
  cases d with
  | room b n => exact absurd rfl (h b n)
  | _ => exact rfl

/-- What is known of one step, and of the story from the deeds `l₀` on. -/
structure StepsFrom (l₀ : List (Option Deed)) (I : Img) (T : Mid → Due → Pt → Prop) (o : Mid) (img : S.SImage)
    (s : S.SState) (e : S.SEv) (s' : S.SState) (X : List Shown) (N : List (Nat × Nat)) : Prop where
  whole : ∀ k, e ≠ .trap k
  calls : ∀ k n args r ps, e = .call k n args r ps → Asked n args
  on : OnwardFrom l₀ I T o s' (X ++ (shownBy img (s, e)).toList) (N ++ (markBy img 0 (s, e)).toList)

theorem StepsFrom.idle (h : Alive I T u d t s') (hp : PastFrom l₀ o d u X N) (h1 : shownBy img (s, e) = none)
    (h2 : markBy img 0 (s, e) = none) (h3 : ∀ k, e ≠ .trap k) (h4 : ∀ k n args r ps, e ≠ .call k n args r ps) :
    StepsFrom l₀ I T o img s e s' X N := by
  refine ⟨h3, fun k n args r ps h => absurd h (h4 k n args r ps), ?_⟩
  rw [h1, h2, append_none, append_none]
  exact ⟨u, d, t, h, hp⟩

/-- Every step but a write of a party into the memory of the program. -/
theorem Alive.step (R : Runs I T o d₀) (H : Host I img os hw) (h : Alive I T u d t s) (hp : PastFrom l₀ o d u X N)
    (hs : S.SStep img.code os hw s e s') (ho : ∀ q a v, e ≠ .outside q a v) : StepsFrom l₀ I T o img s e s' X N := by
  have no {p : Prop} {b : Bool} (h1 : b = true) (h2 : b = false) : p := by rw [h1] at h2; cases h2
  have run : ∀ {k t₁}, s.threads k = some t₁ → t₁.done = false → ∀ i, img.code t₁.rip = some i →
      (∃ g n, i = .movRI g n) ∨ simple i = true ∨ i = .syscall := fun hk hd i hi => by
    obtain ⟨rfl, rfl⟩ := h.unique hk
    obtain ⟨j, h1, _, _, _, h2⟩ := h.safe R H hd
    rw [hi] at h1
    cases h1
    exact h2
  cases hs with
  | exec hk hd _ hc _ he =>
    obtain ⟨rfl, rfl⟩ := h.unique hk
    refine ⟨nofun, nofun, ?_⟩
    rw [show shownBy img (s, .exec 0 _) = none from rfl, append_none]
    exact h.runs R H hp hd hc he rfl rfl rfl rfl
  | @drain k t₁ p rest hk hb =>
    obtain ⟨rfl, rfl⟩ := h.unique hk
    have hv : (⟨t₁.rip, t₁.reg, t₁.flags, rest, t₁.done, t₁.entry, t₁.blocked⟩ : S.Thread).view (p.apply s.mem) =
        t₁.view s.mem := by
      rw [S.Thread.view, S.Thread.view, hb]
      rfl
    refine .idle (t := ⟨t₁.rip, t₁.reg, t₁.flags, rest, t₁.done, t₁.entry, t₁.blocked⟩)
      ⟨funext fun j => ?_, h.entry, h.awake, h.still, h.small, h.kept, fun hd => ?_, h.over, h.last⟩ hp rfl rfl
      nofun nofun
    · show (if j = 0 then some _ else s.threads j) = _
      rw [h.only]
      by_cases h0 : j = 0
      · rw [if_pos h0, if_pos h0]
      · rw [if_neg h0]
        show (if j = 0 then some t₁ else none) = _
        rw [if_neg h0, if_neg h0]
    · rw [ptOf, hv]
      exact h.on hd
  | call hk hd hc _ _ _ _ hr _ ha =>
    obtain ⟨rfl, rfl⟩ := h.unique hk
    obtain ⟨h1, h2⟩ := h.calls R H hp hd hc hr ha
    refine ⟨nofun, fun k n args r ps he => ?_, by rw [h1, append_none]; exact h2⟩
    cases he
    exact h.asked R H hd hc
  | flush hk hd _ hc =>
    rcases run hk hd _ hc with ⟨_, _, h1⟩ | h1 | h1 <;> cases h1
  | crash =>
    refine ⟨nofun, nofun, o, d₀, _, .first R H (r := os.restartRegs (s.starts + 1))
      (f := os.restartFlags (s.starts + 1)) rfl (fun x => ?_) rfl rfl, ?_⟩
    · show (if os.persistent x = true then s.durable x else 0) = 0
      rw [H.persistent]
      rfl
    · obtain ⟨w, h1, _⟩ := hp
      rw [show markBy img 0 (s, .crash) = none from rfl, append_none]
      exact ⟨o, h1.crash, behind_self fun b n => (R.plain b n).1⟩
  | crashWarm hg => exact no H.noPartialReset hg.2
  | fault hg => exact hg.elim (fun h => no h H.faults) (no H.stableHw)
  | glitch hg | glitchPc hg => exact hg.elim (fun h => no h H.cpuFaults) (no H.stableHw)
  | outside => exact absurd rfl (ho _ _ _)
  | trap hk hd _ hc hn =>
    obtain ⟨rfl, rfl⟩ := h.unique hk
    obtain ⟨j, h1, _, h2, _⟩ := h.safe R H hd
    rw [hc] at h1
    exact absurd (h2 _ (Option.some.inj h1).symm) hn
  | splitTrap hk hd _ _ _ hc =>
    rcases run hk hd _ hc with ⟨_, _, h1⟩ | h1 | h1 <;> cases h1
  | udTrap hk hd _ hc =>
    obtain ⟨rfl, rfl⟩ := h.unique hk
    obtain ⟨j, h1, h2, _⟩ := h.safe R H hd
    rcases hc with hc | ⟨i, hc, h3⟩ <;> rw [h1] at hc
    · cases hc
    · cases hc
      exact no h2 h3
  | memTrap hk hd _ _ hc hb =>
    obtain ⟨rfl, rfl⟩ := h.unique hk
    obtain ⟨j, h1, _, _, h2, _⟩ := h.safe R H hd
    rcases hc with ⟨g, hc⟩ | ⟨g, hc⟩ | ⟨l, g, hc⟩ | hc
    · rw [h1] at hc
      exact absurd hb (h2 _ g (.inl (Option.some.inj hc)))
    · rw [h1] at hc
      exact absurd hb (h2 _ g (.inr (Option.some.inj hc)))
    all_goals rcases run hk hd _ hc with ⟨_, _, h1⟩ | h1 | h1 <;> cases h1
  | @wait k t₁ hk hd hc hb =>
    obtain ⟨rfl, rfl⟩ := h.unique hk
    obtain ⟨_, _, _, _, _, hw, _⟩ := h.waiting R H hd hc hb
    have h1 : markBy img 0 (s, .wait 0) = none := wait_mark
    refine .idle (t := { t₁ with blocked := true }) ⟨funext fun j => ?_, h.entry, fun _ => hw, h.still, h.small, h.kept,
      h.on, h.over, h.last⟩ hp rfl h1 nofun nofun
    show (if j = 0 then some _ else s.threads j) = _
    rw [h.only]
    show (if j = 0 then some _ else if j = 0 then some t₁ else none) = if j = 0 then some _ else none
    by_cases h0 : j = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0, if_neg h0]
  | @intr k t₁ hk hd _ hc hb =>
    obtain ⟨rfl, rfl⟩ := h.unique hk
    let t₂ : S.Thread := { (((t₁.set .rax (2 ^ 64 - 4)).set .rcx (hw.retAddr (t₁.rip + 1))).set .r11
      (hw.rflags t₁.flags)).next with blocked := false }
    obtain ⟨h1, h2⟩ := h.signalled (s' := ⟨fun j => if j = 0 then some t₂ else s.threads j, s.mem, s.durable, s.stale,
      s.starts, s.quot, s.flushing, s.mapped, s.offer.erase (0, t₁.reg .rax), s.hist, s.stopping, s.aliases⟩)
      R H hp hd hc hb rfl rfl rfl rfl
    refine ⟨nofun, nofun, ?_⟩
    rw [h1, show shownBy img (s, .intr 0) = none from rfl, append_none, append_none]
    exact h2
  | @miss k t₁ hk hd hc hl =>
    obtain ⟨rfl, rfl⟩ := h.unique hk
    have h1 : markBy img 0 (s, .miss 0) = none := by
      let t₂ : S.Thread := (((t₁.set .rax 0).set .rdx 0).set .rcx 0).set .r11 0
      exact (h.misses (s' := { s with threads := fun j => if j = 0 then some t₂.next else s.threads j })
        R H hp hd hc hl rfl rfl rfl rfl).1
    refine ⟨nofun, nofun, ?_⟩
    rw [h1, show shownBy img (s, .miss 0) = none from rfl, append_none, append_none]
    refine And.right (a := markBy img 0 (s, .miss 0) = none) ?_
    exact h.misses R H hp hd hc hl rfl rfl rfl rfl
  | stopNow _ _ hm =>
    rw [h.still] at hm
    cases hm
  | resetDev hg => exact no H.noPartialReset hg
  | undWrite hg | undRead hg | undSet hg | undRip hg | undRegRead hg | undFlagsRead hg | undFlagsSet hg =>
    exact no H.noUndeclaredAccess hg
  | copyOut hg | aliasPage hg => exact no H.residentPrivate hg
  | physObs hg | physObsCF hg => exact no H.noPhysicalObservation hg
  | restore hg | fork hg => exact no H.noRestore hg
  | hwFlip hg => exact hg.elim (no H.stableHw) fun h => no H.imageIntact h.2
  | evict | spec | outsideRead | sampled | flushDone | evictTorn | flushTorn | outsideOffer | clockJump | giveWin =>
    exact .idle (h.idle rfl rfl rfl rfl) hp rfl rfl nofun nofun

/-- A window is open only where a call opened one. -/
theorem window_call {tr : S.STrace} {q a i : Nat} {w : Bool} (h : S.WindowOpen tr img hw q a i w) :
    ∃ (g : Nat) (s : S.SState) (k n : Nat) (args : List Nat) (r : Nat) (ps : List S.Pending), g < i ∧
      tr[g]? = some (s, .call k n args r ps) ∧ (img.io.grants n args).isSome = true := by
  induction h with
  | program h1 h2 h3 => exact ⟨_, _, _, _, _, _, _, h1, h2, by rw [h3]; rfl⟩
  | transfer _ h1 _ _ _ _ _ _ _ ih =>
    obtain ⟨g', s, k, n, args, r, ps, h2, h3⟩ := ih _ (Nat.le_refl _) (Nat.le_of_lt h1)
    exact ⟨g', s, k, n, args, r, ps, Nat.lt_trans h2 h1, h3⟩

theorem asked_grants (H : Host I img os hw) {n : Nat} {args : List Nat} (h : Asked n args) :
    img.io.grants n args = none := by
  rw [H.io]
  rcases h with rfl | rfl | rfl | ⟨rfl, _⟩ | rfl | rfl <;> rfl

/-- What a run shows at each place. -/
structure Tells (I : Img) (T : Mid → Due → Pt → Prop) (o : Mid) (img : S.SImage) (tr : S.STrace)
    (s : S.SState) : Prop where
  whole : ∀ q ∈ tr, ∀ k, q.2 ≠ .trap k
  quiet : ∀ q ∈ tr, ∀ c a v, q.2 ≠ .outside c a v
  calls : ∀ q ∈ tr, ∀ k n args r ps, q.2 = .call k n args r ps → Asked n args
  on : Onward I T o s (S.exchangesAll img tr) (sMarksOf img tr 0)

theorem Tells.next (R : Runs I T o d₀) (H : Host I img os hw) {tr : S.STrace} (h : Tells I T o img tr s)
    (hs : S.SStep img.code os hw s e s') {rest : S.STrace}
    (ho : S.OutsideKeeps (tr ++ (s, e) :: rest) img hw hw.confined) : Tells I T o img (tr ++ [(s, e)]) s' := by
  have hq : ∀ c a v, e ≠ .outside c a v := fun c a v he => by
    have h1 := ho.1 tr.length s c a v (by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, he]; rfl)
    obtain ⟨g, s₁, k, n, args, r, ps, h2, h3, h4⟩ := window_call (h1.2 (H.parties c h1.1))
    rw [List.getElem?_append_left h2] at h3
    rw [asked_grants H (h.calls _ (List.mem_of_getElem? h3) k n args r ps rfl)] at h4
    cases h4
  obtain ⟨u, d, t, h1, h2⟩ := h.on
  have h3 := h1.step R H h2 hs hq
  have all : ∀ {P : S.SState × S.SEv → Prop}, (∀ q ∈ tr, P q) → P (s, e) → ∀ q ∈ tr ++ [(s, e)], P q :=
    fun h4 h5 q hq => (List.mem_append.mp hq).elim (h4 q) fun hq => List.mem_singleton.mp hq ▸ h5
  refine ⟨all h.whole h3.whole, all h.quiet hq, all h.calls h3.calls, ?_⟩
  have h4 := h3.on
  rw [exchangesAll_eq, sMarksOf_eq] at h4 ⊢
  rw [List.filterMap_append, List.filterMap_append]
  have one : ∀ {β : Type} (f : S.SState × S.SEv → Option β), [(s, e)].filterMap f = (f (s, e)).toList := fun f => by
    rw [List.filterMap_cons]
    cases f (s, e) <;> rfl
  rw [one, one]
  exact h4

/-- Every run of the image, however it is cut. -/
theorem tells_run (R : Runs I T o d₀) (H : Host I img os hw) {rest : S.STrace} (hr : S.SRun img os hw s rest s') :
    ∀ {tr : S.STrace}, Tells I T o img tr s → S.OutsideKeeps (tr ++ rest) img hw hw.confined →
      Tells I T o img (tr ++ rest) s' ∧
        ∀ a q b, rest = a ++ q :: b → Tells I T o img (tr ++ a) q.1 := by
  induction hr with
  | nil s =>
    intro tr h _
    rw [List.append_nil]
    exact ⟨h, fun a q b he => absurd he.symm (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))⟩
  | @cons s s₁ s₂ e rest hs _ ih =>
    intro tr h ho
    have hcut : tr ++ (s, e) :: rest = (tr ++ [(s, e)]) ++ rest := by rw [List.append_assoc]; rfl
    have h1 : Tells I T o img (tr ++ [(s, e)]) s₁ := h.next R H hs ho
    rw [hcut] at ho ⊢
    obtain ⟨h2, h3⟩ := ih h1 ho
    refine ⟨h2, fun a q b he => ?_⟩
    cases a with
    | nil =>
      cases he
      rw [List.append_nil]
      exact h
    | cons x a =>
      cases he
      have := h3 a q b rfl
      rwa [List.append_assoc] at this

end Gabbro.Core.Lang.M0a.OnS
