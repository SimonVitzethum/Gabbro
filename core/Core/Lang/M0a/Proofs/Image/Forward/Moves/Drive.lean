module

public import Core.Lang.M0a.Proofs.Image.Forward.Moves.Waits

/-
  The steps of the lines from one state differ only in the answers of the host (`step_det`), and each comes to another
  line; and the instructions between two lines run on machine S, with the marks and the memory they owe (`drive`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Goal

variable {I : Img} {P : Plan I} {M : Nat} {T : Mid → Due → Pt → Prop} {img : S.SImage} {os : S.Os} {hw : S.SHw}
  {u v w : Mid} {d d' : Due} {p : Pt} {t : S.Thread} {s : S.SState} {e e' : Option Deed}

/-- The mark that is due. -/
def owe : Due → List (Nat × Nat)
  | .room _ n => [roomMark n]
  | _ => []

/-- What a step of the lines exchanges. -/
def seen : Option Deed → List Shown
  | some e => (Deed.shown (some e)).toList
  | none => []

/-- What a step of the lines marks. -/
def marked (e : Option Deed) : List (Nat × Nat) := (Deed.mark e).toList

/-- Two steps from one state: the same, or the answers of the host differ. -/
theorem step_det (h : u.Step e v) (h' : u.Step e' w) : (e = e' ∧ v = w) ∨
    (∃ n, (e = some (.noRoom n) ∨ ∃ b, e = some (.room b n)) ∧ (e' = some (.noRoom n) ∨ ∃ b, e' = some (.room b n)) ∧
      e ≠ e') ∨ ∃ q x y, e = some (.look q x) ∧ e' = some (.look q y) ∧ x ≠ y := by
  cases h with
  | pop | set | present | payload | ask | stop => cases h'; exact .inl ⟨rfl, rfl⟩
  | load h1 h2 =>
    cases h' with
    | load h3 h4 => cases h1.symm.trans h3; cases h2.symm.trans h4; exact .inl ⟨rfl, rfl⟩
  | store h1 h2 => cases h' with | store h3 h4 => cases h1.symm.trans h3; exact .inl ⟨rfl, rfl⟩
  | drop h1 => cases h' with | drop h3 => cases h1.symm.trans h3; exact .inl ⟨rfl, rfl⟩
  | send h1 => cases h'; exact .inl ⟨rfl, rfl⟩
  | held h1 => cases h'; exact .inl ⟨rfl, rfl⟩
  | @room _ _ _ _ _ _ _ _ b h1 h2 =>
    cases h' with
    | @room _ _ _ _ _ _ _ _ b' h3 h4 =>
      by_cases hb : b = b'
      · subst hb; exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inl ⟨_, .inr ⟨_, rfl⟩, .inr ⟨_, rfl⟩, fun h => by cases h; exact hb rfl⟩)
    | noRoom h3 => exact .inr (.inl ⟨_, .inr ⟨_, rfl⟩, .inl rfl, nofun⟩)
  | noRoom h1 =>
    cases h' with
    | noRoom => exact .inl ⟨rfl, rfl⟩
    | room => exact .inr (.inl ⟨_, .inl rfl, .inr ⟨_, rfl⟩, nofun⟩)
  | @take _ _ _ _ _ _ _ x h1 =>
    cases h' with
    | @take _ _ _ _ _ _ _ y h2 =>
      by_cases hb : x = y
      · subst hb; exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inr ⟨_, x, y, rfl, rfl, hb⟩)
  | skip h1 => cases h' with | skip => exact .inl ⟨rfl, rfl⟩ | enter h2 => exact absurd h1 h2
  | leave h1 => cases h' with | leave => exact .inl ⟨rfl, rfl⟩ | again h2 => exact absurd h1 h2
  | other h1 => cases h' with | other => exact .inl ⟨rfl, rfl⟩ | one h2 => exact absurd h1 h2
  | enter h1 => cases h' with | enter => exact .inl ⟨rfl, rfl⟩ | skip h2 => exact absurd h2 h1
  | again h1 => cases h' with | again => exact .inl ⟨rfl, rfl⟩ | leave h2 => exact absurd h2 h1
  | one h1 => cases h' with | one => exact .inl ⟨rfl, rfl⟩ | other h2 => exact absurd h2 h1

/-- The lines from here to the end of the block. -/
def weight : KCode → Nat
  | .done => 1
  | .set _ _ k | .atom _ k | .cond _ _ k | .loop _ _ k | .alt _ _ _ k => weight k + 1

/-- A step comes to another line. -/
theorem step_moves (h : u.Step e v) : u ≠ v := by
  have now : ∀ {k m : KCode}, k = m → weight k = weight m := fun h => congrArg weight h
  have rest : ∀ {k m : List KCode}, k = m → k.length = m.length := fun h => congrArg List.length h
  intro hv
  cases h with
  | pop | enter | other | one | again =>
    have h := rest (congrArg Mid.rest hv)
    simp only [List.length_cons] at h
    omega
  | stop => cases hv
  | _ =>
    have h := now (congrArg Mid.now hv)
    simp only [weight] at h
    omega

/-- The host may answer as the step says. -/
def Can (mp : List (Nat × Nat)) : Option Deed → Prop
  | some (.room b n) => Maps b n ∧ ∀ q ∈ mp, 8 * b + 8 * n ≤ q.1 ∨ q.1 + q.2 ≤ 8 * b
  | _ => True

/-- Instructions that are no line lead on. -/
theorem drive (H : Host I img os hw) (W : Willing I os) (h : Leads I T u d p) : u.over = true →
    ∀ {t : S.Thread} {s : S.SState}, ptOf t s = p → At os u d t s →
      ∃ tr t' s' d' N, Went img os hw s tr s' [] N ∧ owe d = N ++ owe d' ∧ At os u d' t' s' ∧ T u d' (ptOf t' s') ∧
        ((∀ b n, d ≠ .gone b n) → ∀ b n, d' ≠ .gone b n) := by
  induction h with
  | here h => exact fun _ {t s} hp A => ⟨_, t, s, _, _, .nil, rfl, A, hp ▸ h, id⟩
  | quiet h1 => intro hu; exact absurd h1.source (by rw [hu]; exact nofun)
  | @move u d p T' h _ ih =>
    intro hu t s hp A
    subst hp
    have no : ∀ {e v}, ¬ u.Step e v := fun h => absurd h.source (by rw [hu]; exact nofun)
    -- an instruction with the mark `m`, and `d₁` due behind it
    have go : ∀ {i m d₁}, I.code t.rip = some (i, m) → simple i = true →
        (∀ g, i = .div g → t.reg g ≠ 0 ∧ (t.reg .rdx * S.wordMod + t.reg .rax) / t.reg g < S.wordMod) →
        (∀ fr, T' u d₁ ((ptOf t s).after fr i)) → owe d = (readMark t m).toList ++ owe d₁ → Ranges os u d₁ s.mapped →
        ((∀ b n, d ≠ .gone b n) → ∀ b n, d₁ ≠ .gone b n) →
        ∃ tr t' s' d' N, Went img os hw s tr s' [] N ∧ owe d = N ++ owe d' ∧ At os u d' t' s' ∧
          T u d' (ptOf t' s') ∧ ((∀ b n, d ≠ .gone b n) → ∀ b n, d' ≠ .gone b n) := by
      intro i m d₁ hc hi hd ht ho hr hg
      obtain ⟨fr, tr, t', s', h1, h2, h3⟩ := A.exec H hc hi hd
      obtain ⟨tr', t'', s'', d', N, h4, h5, h6, h7, h8⟩ := ih _ _ _ (ht fr) hu h2 (h3 _ _ hr)
      exact ⟨_, t'', s'', d', _, h1.trans h4, by rw [ho, h5, List.append_assoc], h6, h7, h8 ∘ hg⟩
    cases h with
    | lent hy | noted hy | asked hy => exact absurd H.alone.yard hy
    | go hc hi ha ht => exact go hc hi (fun g h => by subst h; exact ha) ht rfl A.maps id
    | held _ _ h | drop _ _ h | send _ _ _ _ _ _ _ h | exit _ _ _ _ h => exact absurd h no
    | map _ _ _ _ _ _ h | look _ _ _ _ _ h | wait _ _ _ _ _ h => exact absurd h.choose_spec.1 no
    | given hc _ hl ht =>
      exact go hc rfl nofun (fun _ => ht) (by rw [room_mark hl]; rfl) A.maps (fun _ => nofun)
    | enter hc _ _ _ ht =>
      exact go hc rfl nofun (fun _ => ht) rfl A.maps (fun _ => nofun)
    | leave hc _ _ ht =>
      exact go hc rfl nofun (fun _ => ht) rfl A.maps (fun _ => nofun)
    | @unmap _ b n hc hx hb hn _ ht =>
      have hx : t.reg .rax = 10 := hx
      have hb : t.args.getD 0 0 = 8 * b := hb
      have hn : t.args.getD 1 0 = 8 * n := hn
      have hum : os.unmaps (t.reg .rax) t.args = some (8 * b, 8 * n) := by rw [hx, H.unmaps_ten, hb, hn]
      have hm : os.maps (t.reg .rax) t.args 0 = none := by rw [hx]; exact H.maps_other (n := 10) nofun nofun _ _
      have hmp : mappedAfter os t 0 s.mapped = s.mapped.erase (8 * b, 8 * n) := by
        rw [mappedAfter, hm, hum, hx]
        dsimp only
        rw [Option.filter_some, if_pos (decide_eq_true ⟨rfl, W.leaves _⟩)]
        rfl
      have hv : viewAfter os t 0 (t.view s.mem) = t.view s.mem := by rw [viewAfter, hm]
      have h1 := A.call H hc (r := 0) (by rw [hx]; exact ⟨nofun, nofun, nofun, nofun⟩) (Nat.two_pow_pos 64)
        (by rw [hx]; exact W.gives _ _ _ _)
      rw [shown_call H (A.alive H) (by rw [hx]; exact nofun), hx] at h1
      have hr : Ranges os u .no (mappedAfter os t 0 s.mapped) := by
        obtain ⟨l, h2, h3, h4⟩ := A.maps
        show _ = _
        rw [hmp, h4, List.erase_append_left _ (show (8 * b, 8 * n) ∈ bytes l from
          List.mem_map.mpr ⟨_, h2, rfl⟩), h3]
        exact congrArg (· ++ _) (bytes_erase (b, n) l)
      obtain ⟨h2, c, e, h3⟩ := A.answered H (v := u) (d' := .no) (r := 0) (by rw [hx]; exact ⟨nofun, nofun, nofun⟩) hr
      rw [hv, hmp] at h3
      obtain ⟨tr', t'', s'', d', N, h4, h5, h6, h7, h8⟩ := ih _ _ _ (ht c e) hu h3 h2
      exact ⟨_, t'', s'', d', _, h1.trans h4, h5, h6, h7, fun h => absurd rfl (h b n)⟩

end Gabbro.Core.Lang.M0a.OnS.Forward
