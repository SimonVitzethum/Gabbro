module

public import Core.Lang.M0a.Proofs.Image.Regions.Walk

/-
  The calls of the thread as steps of a walk, and the walk of a whole run.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {I : Img} {T : Mid → Due → Pt → Prop} {o u v : Mid} {d d₀ : Due} {t : S.Thread} {s s' : S.SState}
  {img : S.SImage} {os : S.Os} {hw : S.SHw} {e : S.SEv} {tr : S.STrace} {fin : S.SState} {r : Nat}

/-- An answered call. -/
theorem Alive.call_does (R : Runs I T o d₀) (H : Host I img os hw) (h : Alive I T u d t s) (hd : t.done = false)
    (hi : img.code t.rip = some .syscall) (hr : r < 2 ^ 64)
    (ha : os.answer s.hist (t.reg .rax) t.args (t.view s.mem) s.mapped r []) :
    ∃ u' d' t', Alive I T u' d' t' (S.callState os hw s 0 t r []) ∧
      Does I os o d₀ s t (.call 0 (t.reg .rax) t.args r []) (S.callState os hw s 0 t r []) t' u d u' d' := by
  obtain ⟨v, hq, ht⟩ := R.on _ _ _ (h.on hd)
  have hk := h.kept.same (quiets_rooms hq)
  have hcode : ∀ {i m}, I.code (ptOf t s).rip = some (i, m) → i = .syscall := fun {i m} hc => by
    rw [H.code, show I.code t.rip = some (i, m) from hc] at hi
    exact Option.some.inj hi
  have move : ∀ {g n m}, I.code (ptOf t s).rip = some (.movRI g n, m) → False := fun hc => by cases hcode hc
  -- the machine after the call, and the step of the walk
  have go : ∀ {w d d'} (_ : I.code t.rip = some (.syscall, none)) (_ : t.reg .rax ≠ 3) (_ : t.reg .rax ≠ 8)
      (_ : Mapped I w d' (mappedAfter os t r s.mapped)) (_ : os.exits (t.reg .rax) = false → ∀ c e, Leads I T w d'
        { (ptOf t s).answer r c e with view := viewAfter os t r (t.view s.mem), mapped := mappedAfter os t r s.mapped })
      (_ : os.exits (t.reg .rax) = true → w.over = true ∧ ∀ b n, d' ≠ .room b n) (_ : Calls I t s.mapped r v d w d'),
      ∃ u' d' t', Alive I T u' d' t' (S.callState os hw s 0 t r []) ∧
        Does I os o d₀ s t (.call 0 (t.reg .rax) t.args r []) (S.callState os hw s 0 t r []) t' u d u' d' :=
    fun hc h3 h8 hm hl ho hcs => ⟨_, _, _, h.called H h3 h8 hm hl ho,
      .call rfl hd rfl hc hr hq hcs (call_pt H.toHosted h3 h8 h.small)⟩
  cases ht with
  | lent hy | noted hy | asked hy => exact absurd H.alone.yard hy
  | go hc hs => rw [hcode hc] at hs; cases hs
  | held hc | drop hc | given hc | enter hc | leave hc => exact (move hc).elim
  | @map _ n hc hx hn hn0 hnm hy hz =>
    have hx : t.reg .rax = 2 := hx
    have hn : t.reg .rdi = 8 * n := hn
    have hsz : t.args.getD 0 0 = 8 * n := hn
    have hum : os.unmaps (t.reg .rax) t.args = none := H.unmaps_other (by rw [hx]; exact nofun) _
    have hex : os.exits (t.reg .rax) = false := H.not_exits (by rw [hx]; exact nofun)
    by_cases hf : Fits r (8 * n)
    · obtain ⟨b, rfl⟩ := fits_word hf
      have hm : os.maps (t.reg .rax) t.args (8 * b) = some (8 * b, 8 * n) := by
        rw [hx, (H.maps_two t.args (8 * b)).1 (by rw [hsz]; exact hf), hsz]
      have hM := fits_maps.mp hf
      have hv : viewAfter os t (8 * b) (t.view s.mem) = S.zeroed (t.view s.mem) (8 * b) (8 * n) := by
        rw [viewAfter, hm]
      have hmp : mappedAfter os t (8 * b) s.mapped = (8 * b, 8 * n) :: s.mapped := by rw [mappedAfter, hm]
      have hoff : ∀ q ∈ s.mapped, 8 * b + 8 * n ≤ q.1 ∨ q.1 + q.2 ≤ 8 * b := fun q hq => by
        obtain ⟨c, hc, hio, _⟩ := H.keeps
        refine (hc.disjointMaps _ _ _ _ _ _ _ _ _ q.1 q.2 ha hm hq).resolve_left fun hfx => ?_
        rw [hc.fixedAgree, hio, hx] at hfx
        cases hfx
      obtain ⟨w, hs, _⟩ := hy b 0 0 hM hoff
      refine go hc (by rw [hx]; exact nofun) (by rw [hx]; exact nofun) ?_ (fun _ c e => ?_)
        (fun he => by rw [hex] at he; cases he) (.map hx hn rfl hn0 hM hoff hs)
      · rw [hmp]
        refine ⟨fun q hq => ?_, fun h0 => ?_, nofun⟩
        · rw [hs.rooms_eq] at hq
          rcases List.mem_cons.mp hq with rfl | hq
          · refine ⟨hn0, hM.2.2, List.mem_cons_self, fun h0 hb => ?_⟩
            obtain ⟨l, h6, h7⟩ := hk.own h0
            have hb : b = ownWord := hb
            rcases hoff _ h7 with h8 | h8
            · rw [hb] at h8
              exact absurd h8 (Nat.not_le_of_lt (Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos 7) hn0)))
            · rw [hb] at h8
              exact absurd h8 (Nat.not_le_of_lt (Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le
                (Nat.mul_pos (Nat.succ_pos 7) (Nat.pos_of_ne_zero h0)) h6)))
          · obtain ⟨h6, h7, h8, h9⟩ := hk.rooms q hq
            exact ⟨h6, h7, List.mem_cons_of_mem _ h8, h9⟩
        · obtain ⟨l, h6, h7⟩ := hk.own h0
          exact ⟨l, h6, List.mem_cons_of_mem _ h7⟩
      · obtain ⟨w', hs', hl⟩ := hy b c e hM hoff
        have : w' = w := by cases hs; cases hs'; rfl
        rw [hv, hmp, ← this]
        exact hl
    · obtain ⟨w, hs, hl⟩ := hz
      have hm : os.maps (t.reg .rax) t.args r = none := by
        rw [hx]
        exact (H.maps_two t.args r).2 (by rw [hsz]; exact hf)
      have hv : viewAfter os t r (t.view s.mem) = t.view s.mem := by rw [viewAfter, hm]
      have hmp : mappedAfter os t r s.mapped = s.mapped := by rw [mappedAfter, hm, hum]; rfl
      refine go hc (by rw [hx]; exact nofun) (by rw [hx]; exact nofun) ?_ (fun _ c e => ?_)
        (fun he => by rw [hex] at he; cases he) (.noMap hx hn hf hs)
      · rw [hmp]
        exact hk.same hs.rooms_eq
      · rw [hv, hmp]
        exact hl r c e hr fun b hb hM => hf (hb ▸ fits_maps.mpr hM)
  | @unmap _ b n hc hx hb hn hy hz =>
    have hx : t.reg .rax = 10 := hx
    have hb : t.reg .rdi = 8 * b := hb
    have hn : t.reg .rsi = 8 * n := hn
    have hex : os.exits (t.reg .rax) = false := H.not_exits (by rw [hx]; exact nofun)
    have hm : os.maps (t.reg .rax) t.args r = none := H.maps_other (by rw [hx]; exact nofun)
      (by rw [hx]; exact nofun) _ _
    have hum : os.unmaps (t.reg .rax) t.args = some (8 * b, 8 * n) := by
      rw [hx, H.unmaps_ten, ← hb, ← hn]
      rfl
    have hv : viewAfter os t r (t.view s.mem) = t.view s.mem := by rw [viewAfter, hm]
    by_cases h0 : r = 0 ∧ os.leavesMapped (t.reg .rax) t.args = false
    · have hmp : mappedAfter os t r s.mapped = s.mapped.erase (8 * b, 8 * n) := by
        rw [mappedAfter, hm, hum]
        show Option.elim (Option.filter _ (some _)) _ _ = _
        rw [Option.filter_some, if_pos ((decide_eq_true_iff (p := r = 0 ∧ _)).mpr h0)]
        rfl
      have hg := hk.gone b n rfl
      refine go hc (by rw [hx]; exact nofun) (by rw [hx]; exact nofun) ?_ (fun _ c e => ?_)
        (fun he => by rw [hex] at he; cases he) (.unmap hx hb hn)
      · rw [hmp]
        refine ⟨fun q hq => ?_, fun h1 => ?_, nofun⟩
        · obtain ⟨h6, h7, h8, h9⟩ := hk.rooms q hq
          refine ⟨h6, h7, (List.mem_erase_of_ne fun he => hg.2 q hq ?_).mpr h8, h9⟩
          exact Prod.ext (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) (congrArg Prod.fst he))
            (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) (congrArg Prod.snd he))
        · obtain ⟨l, h6, h7⟩ := hk.own h1
          refine ⟨l, h6, (List.mem_erase_of_ne fun he => hg.1 h1 ?_).mpr h7⟩
          exact (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) (congrArg Prod.fst he)).symm
      · rw [hv, hmp, h0.1]
        exact hz c e
    · have hmp : mappedAfter os t r s.mapped = s.mapped := by
        rw [mappedAfter, hm, hum]
        show Option.elim (Option.filter _ (some _)) _ _ = _
        rw [Option.filter_some, if_neg fun h => h0 ((decide_eq_true_iff (p := r = 0 ∧ _)).mp h)]
        rfl
      refine go hc (by rw [hx]; exact nofun) (by rw [hx]; exact nofun) ?_ (fun _ c e => ?_)
        (fun he => by rw [hex] at he; cases he) (.unmap hx hb hn)
      · rw [hmp]
        exact hk.due nofun
      · rw [hv, hmp]
        exact hy r c e hr
  | @send w _ c x hc hx h1 _ _ _ h8 hs hl =>
    have hx : t.reg .rax = 1 := hx
    obtain ⟨hv, hmp⟩ := plain_call (r := r) H (by rw [hx]; exact nofun) (by rw [hx]; exact nofun)
      (by rw [hx]; exact nofun) (t.view s.mem) s.mapped
    refine go hc (by rw [hx]; exact nofun) (by rw [hx]; exact nofun) ?_ (fun _ c e => ?_)
      (fun he => by rw [H.not_exits (by rw [hx]; exact nofun)] at he; cases he) (.send hx h1 h8 hs)
    · rw [hmp]
      exact hk.same hs.rooms_eq
    · rw [hv, hmp]
      exact hl r c e hr
  | @look _ q hc hx h1 h3 hy _ =>
    have hx : t.reg .rax = 9 := hx
    obtain ⟨hv, hmp⟩ := plain_call (r := r) H (by rw [hx]; exact nofun) (by rw [hx]; exact nofun)
      (by rw [hx]; exact nofun) (t.view s.mem) s.mapped
    obtain ⟨w, hs, hl⟩ := hy r hr
    refine go hc (by rw [hx]; exact nofun) (by rw [hx]; exact nofun) ?_ (fun _ c e => ?_)
      (fun he => by rw [H.not_exits (by rw [hx]; exact nofun)] at he; cases he) (.look hx h1 h3 hs)
    · rw [hmp]
      exact hk.same hs.rooms_eq
    · rw [hv, hmp]
      exact hl c e
  | @wait _ q hc _ hx h1 hy _ =>
    have hx : t.reg .rax = 0 := hx
    obtain ⟨hv, hmp⟩ := plain_call (r := r) H (by rw [hx]; exact nofun) (by rw [hx]; exact nofun)
      (by rw [hx]; exact nofun) (t.view s.mem) s.mapped
    obtain ⟨w, hs, hl⟩ := hy r hr
    refine go hc (by rw [hx]; exact nofun) (by rw [hx]; exact nofun) ?_ (fun _ c e => ?_)
      (fun he => by rw [H.not_exits (by rw [hx]; exact nofun)] at he; cases he) (.wait hx h1 hs)
    · rw [hmp]
      exact hk.same hs.rooms_eq
    · rw [hv, hmp]
      exact hl c e
  | exit hc hx hdue hrooms hs hov =>
    have hx : t.reg .rax = 4 := hx
    obtain ⟨_, hmp⟩ := plain_call (r := r) H (by rw [hx]; exact nofun) (by rw [hx]; exact nofun)
      (by rw [hx]; exact nofun) (t.view s.mem) s.mapped
    refine go hc (by rw [hx]; exact nofun) (by rw [hx]; exact nofun) ?_ (fun he => ?_)
      (fun _ => ⟨hov, fun b n he => by rw [he] at hdue; exact hdue.elim nofun fun h => nomatch h.1⟩)
      (.exit hx (H.alone.marked ▸ hdue) hrooms hs)
    · rw [hmp]
      exact hk.same hs.rooms_eq
    · rw [(H.exits _).mpr hx] at he
      cases he

/-- A look that finds nothing. -/
theorem Alive.miss_does (R : Runs I T o d₀) (H : Host I img os hw) (h : Alive I T u d t s) (hd : t.done = false)
    (hi : img.code t.rip = some .syscall) (hlk : os.looks (t.reg .rax) t.args = true) {c e : Nat}
    (h1 : s'.threads = fun j => if j = 0 then
      some ((((t.set .rax 0).set .rdx 0).set .rcx c).set .r11 e).next else s.threads j)
    (h2 : s'.mem = s.mem) (h3 : s'.mapped = s.mapped) (h4 : s'.stopping = s.stopping) :
    ∃ u' d' t', Alive I T u' d' t' s' ∧ Does I os o d₀ s t (.miss 0) s' t' u d u' d' := by
  obtain ⟨v, hq, ht⟩ := R.on _ _ _ (h.on hd)
  have hk := h.kept.same (quiets_rooms hq)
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
  | @look _ q hc _ hq1 hq2 _ hz =>
    obtain ⟨w, hs, hl⟩ := hz
    refine ⟨w, .no, ((((t.set .rax 0).set .rdx 0).set .rcx c).set .r11 e).next,
      ⟨h1.trans (funext fun j => ?_), h.entry, h.awake, h4.trans h.still, ?_, ?_, fun _ => ?_, ?_, fun _ _ _ => nofun⟩,
      .miss rfl hd hd hc h9 hq1 hq2 hq hs h3 (by rw [ptOf, ptOf, h2]; rfl)⟩
    · rw [h.only]
      show (if j = 0 then some _ else if j = 0 then some t else none) = if j = 0 then some _ else none
      by_cases h0 : j = 0
      · rw [if_pos h0, if_pos h0]
      · rw [if_neg h0, if_neg h0, if_neg h0]
    · have h0 : ∀ g, (ptOf t s).reg g < 2 ^ 64 := h.small
      exact set_small (set_small (set_small (set_small h0 .rax 0) .rdx 0) .rcx c) .r11 e
    · rw [h3]
      exact hk.same hs.rooms_eq
    · rw [ptOf, h2, h3]
      exact hl c e
    · intro h
      rw [show t.done = true from h] at hd
      cases hd

/-- A signal that ends a wait. -/
theorem Alive.intr_does (R : Runs I T o d₀) (H : Host I img os hw) (h : Alive I T u d t s) (hd : t.done = false)
    (hi : img.code t.rip = some .syscall) (hb : os.blocks (t.reg .rax) t.args = true) {c e : Nat}
    (h1 : s'.threads = fun j => if j = 0 then
      some { (((t.set .rax (2 ^ 64 - 4)).set .rcx c).set .r11 e).next with blocked := false } else s.threads j)
    (h2 : s'.mem = s.mem) (h3 : s'.mapped = s.mapped) (h4 : s'.stopping = s.stopping) :
    ∃ u' d' t', Alive I T u' d' t' s' ∧ Does I os o d₀ s t (.intr 0) s' t' u d u' d' := by
  obtain ⟨v, w, q, rfl, hq, hw', hc, h5, hs, hl⟩ := h.waiting R H hd hi hb
  have h0 : t.reg .rax = 0 := by
    obtain ⟨c, hc, hio, _⟩ := H.keeps
    rw [hc.blocksAgree, hio] at hb
    exact beq_iff_eq.mp hb
  refine ⟨w, .no, { (((t.set .rax (2 ^ 64 - 4)).set .rcx c).set .r11 e).next with blocked := false },
    ⟨h1.trans (funext fun j => ?_), h.entry, nofun, h4.trans h.still, ?_, ?_, fun _ => ?_, ?_, fun _ _ _ => nofun⟩,
    .intr hw' rfl hd hd hc h0 h5 hq hs h3 (by rw [ptOf, ptOf, h2]; rfl)⟩
  · rw [h.only]
    show (if j = 0 then some _ else if j = 0 then some t else none) = if j = 0 then some _ else none
    by_cases h0 : j = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0, if_neg h0]
  · exact answer_small (p := ptOf t s) h.small (2 ^ 64 - 4) c e
  · rw [h3]
    exact (h.kept.same (quiets_rooms hq)).same hs.rooms_eq
  · rw [ptOf, h2, h3]
    exact hl c e
  · intro h
    rw [show t.done = true from h] at hd
    cases hd

/-- Every step of a run. -/
theorem Alive.does (R : Runs I T o d₀) (H : Host I img os hw) (h : Alive I T u d t s)
    (hs : S.SStep img.code os hw s e s') (ho : Own e) :
    ∃ u' d' t', Alive I T u' d' t' s' ∧ Does I os o d₀ s t e s' t' u d u' d' := by
  cases hs with
  | exec hk hd _ hc _ he =>
    obtain ⟨rfl, rfl⟩ := h.unique hk
    obtain ⟨u', d', h1, h2⟩ := h.exec_does (s' := ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩) R H hd hc he rfl rfl rfl rfl
    exact ⟨u', d', _, h1, h2⟩
  | @drain k t₁ p rest hk hb =>
    obtain ⟨rfl, rfl⟩ := h.unique hk
    have hv : (⟨t₁.rip, t₁.reg, t₁.flags, rest, t₁.done, t₁.entry, t₁.blocked⟩ : S.Thread).view (p.apply s.mem) =
        t₁.view s.mem := by
      rw [S.Thread.view, S.Thread.view, hb]
      rfl
    refine ⟨u, d, ⟨t₁.rip, t₁.reg, t₁.flags, rest, t₁.done, t₁.entry, t₁.blocked⟩,
      ⟨funext fun j => ?_, h.entry, h.awake, h.still, h.small, h.kept, fun hd => ?_, h.over, h.last⟩,
      .still ho (by rw [ptOf, hv]; rfl) rfl⟩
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
    cases H.stores ha
    exact h.call_does R H hd hc hr ha
  | crash =>
    have hb : ∀ x, (if os.persistent x = true then s.durable x else 0) = 0 := fun x => by
      rw [H.persistent]
      rfl
    exact ⟨o, d₀, _, .first R H (r := os.restartRegs (s.starts + 1)) (f := os.restartFlags (s.starts + 1)) rfl hb rfl
      rfl, .crash rfl ⟨⟨_, _, rfl⟩, hb, rfl⟩⟩
  | @wait k t₁ hk hd hc hb =>
    obtain ⟨rfl, rfl⟩ := h.unique hk
    obtain ⟨_, _, _, _, _, hw, _⟩ := h.waiting R H hd hc hb
    refine ⟨u, d, { t₁ with blocked := true }, ⟨funext fun j => ?_, h.entry, fun _ => hw, h.still, h.small, h.kept,
      h.on, h.over, h.last⟩, .still ho rfl rfl⟩
    show (if j = 0 then some _ else s.threads j) = _
    rw [h.only]
    show (if j = 0 then some _ else if j = 0 then some t₁ else none) = if j = 0 then some _ else none
    by_cases h0 : j = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0, if_neg h0]
  | @intr k t₁ hk hd _ hc hb =>
    obtain ⟨rfl, rfl⟩ := h.unique hk
    exact h.intr_does (s' := { s with threads := _, offer := _ }) R H hd hc hb rfl rfl rfl rfl
  | @miss k t₁ hk hd hc hl =>
    obtain ⟨rfl, rfl⟩ := h.unique hk
    exact h.miss_does (s' := { s with threads := _ }) R H hd hc hl rfl rfl rfl rfl
  | evict | spec | sampled | flushDone | evictTorn | flushTorn | outsideOffer | clockJump | giveWin =>
    exact ⟨u, d, t, h.idle rfl rfl rfl rfl, .still ho rfl rfl⟩
  | _ => exact ho.elim

end Gabbro.Core.Lang.M0a.OnS
