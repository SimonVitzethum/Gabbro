module

public import Core.Lang.M0a.Proofs.Image.Forward.Moves.Drive

/-
  A line on machine S: the thread does the step that was chosen, whatever it is: the place a room gets, a refusal, the
  answer to a question or none (`act`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Goal

variable {I : Img} {P : Plan I} {M : Nat} {T : Mid → Due → Pt → Prop} {img : S.SImage} {os : S.Os} {hw : S.SHw}
  {u v w : Mid} {d d' : Due} {p : Pt} {t : S.Thread} {s : S.SState} {e e' : Option Deed}

/-- The machine stands at the line `u`. -/
def Stood (P : Plan I) (M : Nat) (os : S.Os) (u : Mid) (s : S.SState) : Prop :=
  ∃ t, At os u .no t s ∧ Rel P M u .no (ptOf t s)

/-- The machine does the step `e`, and may be before the next line still. -/
theorem act (H : Host I img os hw) (W : Willing I os) (hu : u.over = false) (hv : v.over = false) (A : At os u d t s)
    (ho : owe d = []) (h : Act P M u d (ptOf t s)) (hs : u.Step e v) (hcan : Can s.mapped e) :
    ∃ tr t' s' d' N, Went img os hw s tr s' (seen e) N ∧ marked e = N ++ owe d' ∧ At os v d' t' s' ∧
      Arrives P M v d' (ptOf t' s') := by
  -- a step without a choice is that of the image
  have same : ∀ {e' w}, u.Step e' w → (∀ n, e' ≠ some (.noRoom n)) → (∀ b n, e' ≠ some (.room b n)) →
      (∀ q x, e' ≠ some (.look q x)) → e = e' ∧ v = w := fun h h1 h2 h3 => by
    rcases step_det hs h with h | ⟨n, _, h | ⟨b, h⟩, _⟩ | ⟨q, x, y, _, h, _⟩
    · exact h
    · exact absurd h (h1 n)
    · exact absurd h (h2 b n)
    · exact absurd h (h3 q y)
  rcases h with ⟨e', w, h1, h2, h3⟩ | h
  · have h4 : e = e' ∧ v = w := by
      cases e' with
      | none => exact same h1 nofun nofun nofun
      | some f =>
        cases f with
        | ask => exact same h1 nofun nofun nofun
        | noRoom n =>
          have h2 : mapWords < n := h2
          rcases step_det hs h1 with h | ⟨m, h, h' | ⟨_, h'⟩, h5⟩ | ⟨q, x, y, _, h, _⟩
          · exact h
          · cases h'
            rcases h with h | ⟨b, h⟩
            · exact absurd h h5
            · subst h
              exact absurd (Nat.le_trans (Nat.le_add_left _ _) hcan.1.2.2) (Nat.not_le_of_lt h2)
          · cases h'
          · cases h
        | _ => exact absurd h2 id
    obtain ⟨rfl, rfl⟩ := h4
    have h5 : seen e = [] ∧ marked e = [] ∧ v.rooms = u.rooms := by
      refine ⟨?_, ?_, Quiet.rooms h1 h2⟩ <;> cases e with
      | none => rfl
      | some f => cases f <;> first | rfl | exact absurd h2 id
    have hd : d = .no := h3.due
    subst hd
    refine ⟨[], t, s, .no, [], Went.nil.cast h5.1.symm rfl, h5.2.1, ⟨A.only, A.entry, A.awake, A.still, A.small,
      A.live, A.buf, ?_⟩, .here h3⟩
    show _ = _
    rw [h5.2.2]
    exact A.maps
  -- a marked instruction
  have go : ∀ {i m w e' d₁}, I.code t.rip = some (i, m) → simple i = true →
      (∀ g, i = .div g → t.reg g ≠ 0 ∧ (t.reg .rdx * S.wordMod + t.reg .rax) / t.reg g < S.wordMod) →
      e = e' ∧ v = w → (∀ fr, Comes P M u w d₁ ((ptOf t s).after fr i)) → seen e' = [] →
      marked e' = (readMark t m).toList ++ owe d₁ → Ranges os w d₁ s.mapped →
      ∃ tr t' s' d' N, Went img os hw s tr s' (seen e) N ∧ marked e = N ++ owe d' ∧ At os v d' t' s' ∧
        Arrives P M v d' (ptOf t' s') := by
    rintro i m w e' d₁ hc hi hd ⟨rfl, rfl⟩ ht h1 h2 hr
    obtain ⟨fr, tr, t', s', h3, h4, h5⟩ := A.exec H hc hi hd
    exact ⟨tr, t', s', d₁, _, h3.cast h1.symm rfl, h2, h5 _ _ hr, h4 ▸ (ht fr).2⟩
  have rooms : ∀ {w}, w.rooms = u.rooms → Ranges os u .no s.mapped → Ranges os w .no s.mapped := fun h h' => by
    show _ = _
    rw [h]
    exact h'
  -- a call that maps nothing
  have call : ∀ {n r}, I.code t.rip = some (.syscall, none) → t.reg .rax = n → n ≠ 0 → n ≠ 2 → n ≠ 3 → n ≠ 4 → n ≠ 5 →
      n ≠ 8 → n ≠ 10 → n ≠ 11 → r < 2 ^ 64 → os.answer s.hist n t.args (t.view s.mem) s.mapped r [] →
      Ranges os v .no s.mapped → (∀ c e, Comes P M u v .no ((ptOf t s).answer r c e)) →
      (shownBy img (s, .call 0 n t.args r [])).toList = seen e → marked e = [] →
      ∃ tr t' s' d' N, Went img os hw s tr s' (seen e) N ∧ marked e = N ++ owe d' ∧ At os v d' t' s' ∧
        Arrives P M v d' (ptOf t' s') := by
    intro n r hc hx n0 n2 n3 n4 n5 n8 n10 n11 hr ha hR ht hsh hmk
    subst hx
    obtain ⟨h1, h2⟩ := plain_call H (t := t) (r := r) n2 n5 n10 (t.view s.mem) s.mapped
    obtain ⟨h3, c, e, h4⟩ := A.answered H (v := v) (d' := .no) (r := r) ⟨n3, n8, n4⟩ (by rw [h2]; exact hR)
    refine ⟨_, _, _, .no, _, (A.call H hc ⟨n0, n3, n8, n11⟩ hr ha).cast hsh rfl, hmk, h3, ?_⟩
    rw [h4, h1, h2]
    exact (ht c e).2
  have stay : ∀ {q d₁}, Comes P M u u d₁ q → False := fun h => step_moves h.1.choose_spec rfl
  have hall : ∀ {n : Nat}, d = .no → (∀ b, 0 = 8 * b → ¬ Maps b n) := fun _ b hb hm => by
    have : b = 0 := (Nat.mul_eq_zero.mp hb.symm).resolve_left nofun
    subst this
    exact absurd hm.1 (Nat.not_le_of_lt (Nat.two_pow_pos 29))
  cases h with
  | lent hy | noted hy | asked hy => exact absurd H.alone.yard hy
  | go _ _ _ h => exact (stay (h ⟨false, false, false, false, false, false⟩)).elim
  | given _ _ _ h | enter _ _ _ _ h | leave _ _ _ h => exact (stay h).elim
  | unmap _ _ _ _ _ h => exact (stay (h 0 0)).elim
  | exit _ _ _ _ h hw =>
    obtain ⟨rfl, rfl⟩ := same h nofun nofun nofun
    rw [hv] at hw
    cases hw
  | @held w _ r _ _ hc hr h ht =>
    refine go hc rfl nofun (same h nofun nofun nofun) (fun _ => ht) rfl ?_ (rooms h.rooms_eq A.maps)
    show [(7, 1)] = Option.toList (some (7, if (t.reg r != 0) = true then 1 else 0)) ++ []
    rw [if_pos (bne_iff_ne.mpr (show t.reg r ≠ 0 from hr))]
    rfl
  | drop hc _ h _ hin _ ht =>
    exact go hc rfl nofun (same h nofun nofun nofun) (fun _ => ht) rfl rfl ⟨_, hin, h.rooms_eq, A.maps⟩
  | @send w _ c x hc hx h1 h2 h3 _ h8 h ht =>
    obtain ⟨rfl, rfl⟩ := same h nofun nofun nofun
    obtain ⟨r, hr, ha⟩ := W.sends s.hist t.args (t.view s.mem) s.mapped
    refine call hc hx nofun nofun nofun nofun nofun nofun nofun nofun hr ha (rooms h.rooms_eq A.maps)
      (fun c e => ht r c e hr) ?_ rfl
    rw [shown_call H (A.alive H) (n := 1) nofun]
    show [(0, true, t.reg .rdi, t.reg .rsi, t.reg .rdx, S.sentBytes img s 0 1 t.args)] = _
    have : S.sentBytes img s 0 1 t.args = [] := by
      rw [S.sentBytes, A.zero, H.io]
      show (List.range (t.reg .r8)).map _ = _
      rw [show t.reg .r8 = 0 from h8]
      rfl
    rw [this, show t.reg .rdi = c from h1, show t.reg .rsi = c from h2, show t.reg .rdx = x from h3]
    rfl
  | @wait _ q hc hw' hx h1 hy hz =>
    have h0 : t.reg .rax = 0 := hx
    have word : ∀ r, r < 2 ^ 64 → e = some (.look q (some r)) → ∃ tr t' s' d' N, Went img os hw s tr s' (seen e) N ∧
        marked e = N ++ owe d' ∧ At os v d' t' s' ∧ Arrives P M v d' (ptOf t' s') := by
      rintro r hr rfl
      obtain ⟨w, h, ht⟩ := hy r hr
      have : v = w := by
        rcases step_det hs h with h | ⟨n, h | ⟨_, h⟩, _⟩ | ⟨_, x, y, h5, h6, h7⟩
        · exact h.2
        · cases h
        · cases h
        · cases h5; cases h6; exact absurd rfl h7
      subst this
      obtain ⟨tr, t', s', c, e, h2, h3, h4⟩ := A.woken H hc hw' h0 hr (W.wakes _ _ _ _ _ hr)
        (rooms h.rooms_eq A.maps)
      refine ⟨tr, t', s', .no, [], h2.cast ?_ rfl, rfl, h3, h4 ▸ (ht c e).2⟩
      rw [show t.reg .rdi = q from h1]
      rfl
    obtain ⟨w, h, ht⟩ := hz
    rcases step_det hs h with ⟨rfl, rfl⟩ | ⟨n, _, h | ⟨_, h⟩, _⟩ | ⟨q', x, y, h2, h3, h4⟩
    · obtain ⟨tr, t', s', c, e, h2, h3, h4, _⟩ := A.broken H hc hw' h0 (W.breaks hw') (rooms h.rooms_eq A.maps)
      exact ⟨tr, t', s', .no, [], h2, rfl, h3, h4 ▸ (ht c e).2⟩
    · cases h
    · cases h
    · cases h3
      cases x with
      | none => exact absurd rfl h4
      | some r =>
        subst h2
        refine word r ?_ rfl
        cases hs with
        | take h => exact h r rfl
  | @look _ q hc hx h1 h3 hy hz =>
    have h4 : t.reg .rdx ≠ 0 := by rw [show t.reg .rdx = 1 from h3]; exact nofun
    -- the answer chosen, or none
    have say : ∀ r, r < 2 ^ 64 → e = some (.look q (some r)) → ∃ tr t' s' d' N, Went img os hw s tr s' (seen e) N ∧
        marked e = N ++ owe d' ∧ At os v d' t' s' ∧ Arrives P M v d' (ptOf t' s') := by
      rintro r hr rfl
      obtain ⟨w, h, ht⟩ := hy r hr
      have : v = w := by
        rcases step_det hs h with h | ⟨n, h | ⟨_, h⟩, _⟩ | ⟨_, x, y, h5, h6, h7⟩
        · exact h.2
        · cases h
        · cases h
        · cases h5; cases h6; exact absurd rfl h7
      subst this
      refine call hc hx nofun nofun nofun nofun nofun nofun nofun nofun hr (W.looks _ _ _ _ _ hr h4)
        (rooms h.rooms_eq A.maps) ht ?_ rfl
      rw [shown_call H (A.alive H) (n := 9) nofun, show S.genericContract.io.input 9 t.args = some (t.reg .rdi) from
        if_pos ⟨rfl, h4⟩]
      show [(0, false, 0, t.reg .rdi, S.word r, [])] = _
      rw [word_small hr, show t.reg .rdi = q from h1]
      rfl
    obtain ⟨w, h, ht⟩ := hz
    rcases step_det hs h with ⟨rfl, rfl⟩ | ⟨n, _, h | ⟨_, h⟩, _⟩ | ⟨q', x, y, h5, h6, h7⟩
    · obtain ⟨t', s', c, e, g1, g2, g3⟩ := A.miss H hc hx h4 (v := v) (d' := .no) (rooms h.rooms_eq A.maps)
      exact ⟨_, t', s', .no, _, g1, rfl, g2, by rw [g3]; exact (ht c e).2⟩
    · cases h
    · cases h
    · cases h6
      cases x with
      | none => exact absurd rfl h7
      | some r =>
        subst h5
        refine say r ?_ rfl
        cases hs with
        | take h => exact h r rfl
  | @map _ n hc hx hn h0 hle hy hz =>
    have hx : t.reg .rax = 2 := hx
    have hn : t.args.getD 0 0 = 8 * n := hn
    have hnn : t.reg .rax ≠ 0 ∧ t.reg .rax ≠ 3 ∧ t.reg .rax ≠ 8 ∧ t.reg .rax ≠ 11 := by
      rw [hx]; exact ⟨nofun, nofun, nofun, nofun⟩
    have hn' : t.reg .rax ≠ 3 ∧ t.reg .rax ≠ 8 ∧ t.reg .rax ≠ 4 := by rw [hx]; exact ⟨nofun, nofun, nofun⟩
    have hsh : ∀ r, shownBy img (s, .call 0 (t.reg .rax) t.args r []) = none := fun r => by
      rw [shown_call H (A.alive H) (by rw [hx]; exact nofun), hx]
      rfl
    have hum : os.unmaps (t.reg .rax) t.args = none := H.unmaps_other (by rw [hx]; exact nofun) _
    obtain ⟨w, h, ht⟩ := hz
    -- a place is chosen
    have place : ∀ b, e = some (.room b n) → ∃ tr t' s' d' N, Went img os hw s tr s' (seen e) N ∧
        marked e = N ++ owe d' ∧ At os v d' t' s' ∧ Arrives P M v d' (ptOf t' s') := by
      rintro b rfl
      obtain ⟨hM, hoff⟩ := hcan
      have hf := fits_maps.mpr hM
      have hb : 8 * b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hf.2.2)
        (Nat.le_of_ble_eq_true rfl)
      have hm : os.maps (t.reg .rax) t.args (8 * b) = some (8 * b, 8 * n) := by
        rw [hx, (H.maps_two t.args (8 * b)).1 (by rw [hn]; exact hf), hn]
      have h1 : viewAfter os t (8 * b) (t.view s.mem) = S.zeroed (t.view s.mem) (8 * b) (8 * n) := by
        rw [viewAfter, hm]
      have h2 : mappedAfter os t (8 * b) s.mapped = (8 * b, 8 * n) :: s.mapped := by rw [mappedAfter, hm]
      have hR : Ranges os v (.room b n) (mappedAfter os t (8 * b) s.mapped) := by
        show _ = _
        rw [h2, show v.rooms = (b, n) :: u.rooms from hs.rooms_eq]
        exact congrArg ((8 * b, 8 * n) :: ·) A.maps
      obtain ⟨h3, c, e, h4⟩ := A.answered H (v := v) (d' := .room b n) (r := 8 * b) hn' hR
      have h5 := (A.call H hc hnn hb (by rw [hx]; exact W.maps _ _ _ _ _ _ hn hM hoff)).cast
        (by rw [hsh]; rfl : _ = seen (some (.room b n))) rfl
      refine ⟨_, _, _, _, _, h5, rfl, h3, ?_⟩
      rw [h4, h1, h2]
      obtain ⟨w', h6, h7⟩ := hy b c e hM hoff
      have : v = w' := by
        rcases step_det hs h6 with h | ⟨n, _, _, h⟩ | ⟨_, _, _, h, _⟩
        · exact h.2
        · exact absurd rfl h
        · cases h
      subst this
      exact h7.2
    -- a refusal
    have refuse : e = some (.noRoom n) → v = w → ∃ tr t' s' d' N, Went img os hw s tr s' (seen e) N ∧
        marked e = N ++ owe d' ∧ At os v d' t' s' ∧ Arrives P M v d' (ptOf t' s') := by
      rintro rfl rfl
      have hf : ¬ Fits 0 (8 * n) := fun h => absurd h.2.1 (Nat.not_le_of_lt (Nat.two_pow_pos 32))
      have hm : os.maps (t.reg .rax) t.args 0 = none := by
        rw [hx]
        exact (H.maps_two t.args 0).2 (by rw [hn]; exact hf)
      have h1 : viewAfter os t 0 (t.view s.mem) = t.view s.mem := by rw [viewAfter, hm]
      have h2 : mappedAfter os t 0 s.mapped = s.mapped := by rw [mappedAfter, hm, hum]; rfl
      obtain ⟨h3, c, e, h4⟩ := A.answered H (v := v) (d' := .no) (r := 0) hn'
        (by rw [h2]; exact rooms h.rooms_eq A.maps)
      have h5 := (A.call H hc hnn (Nat.two_pow_pos 64) (by rw [hx]; exact W.refuses _ _ _ _)).cast
        (by rw [hsh]; rfl : _ = seen (some (.noRoom n))) rfl
      refine ⟨_, _, _, .no, _, h5, rfl, h3, ?_⟩
      rw [h4, h1, h2]
      exact (ht 0 c e (Nat.two_pow_pos 64) (hall rfl)).2
    rcases step_det hs h with ⟨h5, h6⟩ | ⟨m, h5 | ⟨b, h5⟩, h6 | ⟨_, h6⟩, h7⟩ | ⟨_, _, _, _, h6, _⟩
    · exact refuse h5 h6
    · exact absurd (h5.trans h6.symm) h7
    · cases h6
    · cases h6; exact place b h5
    · cases h6
    · cases h6

end Gabbro.Core.Lang.M0a.OnS.Forward
