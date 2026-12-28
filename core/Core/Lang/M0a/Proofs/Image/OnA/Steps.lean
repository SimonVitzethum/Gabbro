module

import Core.Trusted.Proofs.Code
public import Core.Lang.M0a.Proofs.A.Begin
public import Core.Lang.M0a.Proofs.Image.OnA.Line

/-
  Every step of the lines is a run of machine A, and so is every story of a program, crash by crash.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {D : Domain} {u v : Mid}
  {A : Tale} {a b : CSys} {R : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {K : List KCode} {k : KCode}
  {d : Option Deed}

theorem says_ask {z : Nat} : Says [Step.ask 0 z] [some (.ask z)] := by
  refine says_one rfl rfl rfl (fun q n => ?_) rfl
  show (if 0 = 0 ∧ z = q then n + 1 else n) = if z = q then n + 1 else n
  by_cases h : z = q
  · rw [if_pos ⟨rfl, h⟩, if_pos h]
  · rw [if_neg fun h' => h h'.2, if_neg h]

theorem says_send {c l w : Nat} : Says [Step.send 0 ⟨c, l, w⟩ c false none] [some (.send c w)] :=
  says_one rfl rfl rfl (fun _ _ => rfl) rfl

theorem says_drop {via : Cap} {d b n : Nat} {sh : Label} : Says [Step.free 0 via d sh] [some (.drop b n)] :=
  says_one rfl rfl rfl (fun _ _ => rfl) rfl

/-- The outside gives a room at the place it has on S. -/
theorem room_come {g s w c : Nat} (hc : Calm decl hw) (hn : Names ρ t W) (hpw : hw.pageWords = 512)
    (h : On code decl hw ρ t W D ⟨R, B, L, .atom (.allocS g s w) k, K, false⟩ A a) (h0 : R.num w ≠ 0)
    (h1 : ∀ e ∈ L, Off (c, R.num w) e) (h2 : Maps c (R.num w)) :
    Comes code decl hw ρ t W D a [some (.room c (R.num w))]
      ⟨(R.setArr g (some (List.replicate (R.num w) 0))).set s 1, upd B g c, (c, R.num w) :: L, k, K, false⟩ A := by
  obtain ⟨_, hr, _⟩ := h.lies.atom
  have hg : g ∈ W := hr g (.head _)
  have hw' : (a.ctl 0).reg (ρ w) = R.num w := h.carries.num w (hr w (.tail _ (.tail _ (.head _))))
  have hnew : ∀ x, a.ref.cells c = some x → x.state = .freed := fun x hx => by
    by_cases hs : x.state = .freed
    · exact hs
    · obtain ⟨h3, h4⟩ := h.rooms c x hx hs
      rcases h1 _ h4 with h5 | h5
      · exact absurd (Nat.le_antisymm (Nat.le_of_add_le_add_left h5) (Nat.zero_le _)) h0
      · exact absurd (Nat.le_antisymm (Nat.le_of_add_le_add_left h5) (Nat.zero_le _)) h3
  have hmax : mapWords ≤ 2 ^ 64 := Nat.pow_le_pow_right Nat.two_pos (by omega)
  refine line_run (ev := [.room (R.num w) true]) (r := fun d => some (.alloc 0 c ((a.ctl 0).reg (ρ w)) 0 (kindOf 0) 0 d
    (fun _ => some (0, 1)) false _)) hc hn h (.granted h0) (fun d tl =>
    .allocS (ρ g) (ρ s) (ρ w) 0 0 0 (fun _ => some (0, 1)) false c
      (by show 0 < (a.ctl 0).reg (ρ w); rw [hw']; exact Nat.pos_of_ne_zero h0) (fun _ _ => by rw [hpw]; exact h2.2.1)
      (fun e x hx hs => ?_) hnew
      (by show _ + (a.ctl 0).reg (ρ w) ≤ _; rw [hw']; exact Nat.le_trans h2.2.2 hmax)
      (fun _ _ h' => by rw [h.carries.world.durable] at h'; cases h')
      (Hw.inPool_none hc.pool)) (fun d => ?_) (fun d => ?_)
      fun d rd b hb hl hS hk => ⟨hS, h.past.same (by rw [hb]; rfl) (by rw [hb]; rfl), fun e x hx hs => ?_,
        fun r hr hne => ?_, by rw [hb]; exact h.dom, hk⟩
  · show e + x.size ≤ c ∨ c + (a.ctl 0).reg (ρ w) ≤ e
    rw [hw']
    exact (h1 _ (h.rooms e x hx hs).2).symm
  · show [Exchange.room ((a.ctl 0).reg (ρ w)) true] = _
    rw [hw']
  · rw [hw']
    exact says_room
  · rw [hb] at hx
    by_cases he : e = c
    · have hx := (if_pos he).symm.trans hx
      cases hx
      rw [he, hw']
      exact ⟨h0, List.mem_cons_self⟩
    · obtain ⟨h3, h4⟩ := h.rooms e x ((if_neg he).symm.trans hx) hs
      exact ⟨h3, List.mem_cons_of_mem _ h4⟩
  · rw [hl]
    show (upd (a.ctl 0).cap (ρ g) _ (ρ r)).loc = upd B g c r
    rw [upd, upd]
    by_cases he : r = g
    · rw [if_pos he, if_pos (congrArg ρ he)]
    · rw [if_neg he, if_neg fun h => he (hn.inj r hr g hg h)]
      exact h.base r hr fun h' => hne ((if_neg he).trans h')

theorem noRoom_come {g s w : Nat} (hc : Calm decl hw) (hn : Names ρ t W)
    (h : On code decl hw ρ t W D ⟨R, B, L, .atom (.allocS g s w) k, K, false⟩ A a) (h0 : R.num w ≠ 0) :
    Comes code decl hw ρ t W D a [some (.noRoom (R.num w))] ⟨(R.setArr g none).set s 0, B, L, k, K, false⟩ A := by
  obtain ⟨_, hr, _⟩ := h.lies.atom
  have hg : g ∈ W := hr g (.head _)
  have hw' : (a.ctl 0).reg (ρ w) = R.num w := h.carries.num w (hr w (.tail _ (.tail _ (.head _))))
  refine line_run (ev := [.room (R.num w) false]) (r := fun d => some (.allocFail 0 _ 0 (kindOf 0) 0 d
    (fun _ => some (0, 1)) false _ _)) hc hn h (.refused h0) (fun d tl => .allocSFail _ _ _ _ _ _ _ _ (Hw.refuses_none
        hc.pool)) (fun d => ?_)
    (fun d => says_one rfl rfl rfl (fun _ _ => rfl) rfl) fun d rd b hb hl hS hk =>
      ⟨hS, h.past.same (by rw [hb]; rfl) (by rw [hb]; rfl), by rw [hb]; exact h.rooms,
        fun r hr hne => ?_, by rw [hb]; exact h.dom, hk⟩
  · show [Exchange.room ((a.ctl 0).reg (ρ w)) false] = _
    rw [hw']
  · rw [hl]
    show (upd (a.ctl 0).cap (ρ g) _ (ρ r)).loc = B r
    have he : r ≠ g := fun he => hne (if_pos he)
    rw [upd, if_neg fun h => he (hn.inj r hr g hg h)]
    exact h.base r hr fun h' => hne ((if_neg he).trans h')

theorem drop_come {g : Nat} {ws : List Nat} (hc : Calm decl hw) (hn : Names ρ t W)
    (h : On code decl hw ρ t W D ⟨R, B, L, .atom (.free g) k, K, false⟩ A a) (h0 : R.arr g = some ws) :
    Comes code decl hw ρ t W D a [some (.drop (B g) ws.length)]
      ⟨R.setArr g none, B, L.erase (B g, ws.length), k, K, false⟩ A := by
  have hg : g ∈ W := h.lies.atom.2.1 g (.head _)
  have hb' : ((a.ctl 0).cap (ρ g)).loc = B g := h.base g hg (by rw [h0]; exact nofun)
  refine line_run (ev := []) (r := fun d => some (.free 0 _ d _)) hc hn h (.free h0) (fun d tl => .free _)
    (fun _ => rfl) (fun _ => says_drop) fun d rd b hb hl hS hk =>
      ⟨hS, h.past.same (by rw [hb]; rfl) (by rw [hb]; rfl), fun e x hx hs => ?_,
        fun r hr hne => ?_, by rw [hb]; exact h.dom, hk⟩
  · rw [hb] at hx
    replace hx : upd a.ref.cells ((a.ctl 0).cap (ρ g)).loc ((a.ref.cells ((a.ctl 0).cap (ρ g)).loc).map
      fun (c : Ref.Cell) => { c with state := .freed }) e = some x := hx
    rw [upd] at hx
    split at hx
    · obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact absurd rfl hs
    · next he =>
      obtain ⟨h3, h4⟩ := h.rooms e x hx hs
      exact ⟨h3, (List.mem_erase_of_ne fun h' => he ((congrArg Prod.fst h').trans hb'.symm)).mpr h4⟩
  · have he : r ≠ g := fun he => hne (if_pos he)
    rw [hl]
    exact h.base r hr fun h' => hne ((if_neg he).trans h')

/-- Every step of the lines is a run of machine A that shows its deed; a look that finds nothing asks what is not
    answered, and an ask is the first of its question. -/
theorem step_onA (hc : Calm decl hw) (hn : Names ρ t W) (hpw : hw.pageWords = 512) (hs : u.Step d v)
    (h : Stands code decl hw ρ t W D u A a) (hq : ∀ q, d = some (.look q none) → q ∉ A.answered)
    (hz : ∀ q, d = some (.ask q) → q ∉ A.asked) :
    Comes code decl hw ρ t W D a (lineOf d) v (A.after (exOf d)) := by
  have hs' := hs
  have num : ∀ {R B L s k K} r, On code decl hw ρ t W D ⟨R, B, L, .atom s k, K, false⟩ A a → r ∈ s.writes ++ s.reads →
      (a.ctl 0).reg (ρ r) = R.num r := fun r h hr => h.carries.num r (h.lies.atom.2.1 r hr)
  have same : A.answered ⊆ A.answered ∧ A.asked ⊆ A.asked := ⟨List.Subset.refl _, List.Subset.refl _⟩
  cases hs with
  | pop | set | skip | enter | other | one | leave | again => exact quiet_onA hc hn hs' h nofun
  | load h1 h2 =>
    exact line_same (r := fun d => some (.access 0 _ _ none d)) hc hn (h.on rfl) (.load h1 h2) (fun d tl => .load ..)
      (fun _ => rfl) (fun _ => says_still rfl rfl rfl (fun _ _ => rfl) rfl) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) rfl
      (fun _ => id) same
  | @store R B L g i w k K ws h1 h2 =>
    refine line_same (r := fun d => some (.access 0 _ _ _ d)) hc hn (h.on rfl) (.store h1 h2) (fun d tl => .store ..)
      (fun _ => rfl) (fun _ => says_still rfl rfl rfl (fun _ _ => rfl) rfl) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) rfl
      (fun r hr => ?_) same
    by_cases he : r = g
    · rw [he, h1]
      exact nofun
    · exact fun h' => hr ((if_neg he).trans h')
  | room h1 h2 h3 => exact room_come hc hn hpw (h.on rfl) h1 h2 h3
  | noRoom h1 => exact noRoom_come hc hn (h.on rfl) h1
  | drop h1 => exact drop_come hc hn (h.on rfl) h1
  | @send R B L z w c k K h1 =>
    have hz := (num z (h.on rfl) (.head _)).trans h1
    have hw := num w (h.on rfl) (.tail _ (.head _))
    refine line_same (r := fun _ => some (.send 0 _ c _ _)) hc hn (h.on rfl) (.send h1) (fun d tl => .send ..)
      (fun _ => ?_) (fun _ => ?_) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) rfl (fun _ => id) same
    · show [Exchange.send c ((a.ctl 0).reg (ρ w))] = _
      rw [hw]
      rfl
    · show Says [Step.send 0 ⟨(a.ctl 0).reg (ρ z), _, (a.ctl 0).reg (ρ w)⟩ c false none] _
      rw [hz, hw]
      exact says_send
  | @ask R B L z k K =>
    have h0 := h.on rfl
    have hq := num z h0 (.head _)
    refine line_run (r := fun _ => some (.ask 0 _)) hc hn h0 .ask (fun d tl => .ask _) (fun _ => ?_) (fun _ => ?_)
      fun d rd b hb hl hS hk => ⟨hS, h0.past.ask (hz _ rfl) (by rw [hb]; rfl) (by rw [hb, ← hq]; rfl),
        by rw [hb]; exact h0.rooms, by rw [hl]; exact h0.base, by rw [hb]; exact h0.dom, hk⟩
    · show [Exchange.ask ((a.ctl 0).reg (ρ z))] = _
      rw [hq]
      rfl
    · show Says [Step.ask 0 ((a.ctl 0).reg (ρ z))] _
      rw [hq]
      exact says_ask
  | take h1 => exact take_run hc hn (h.on rfl) h1 fun hw => hq _ (by rw [hw])
  | present =>
    exact line_same (r := fun _ => none) hc hn (h.on rfl) .present (fun d tl => .msgPresent ..) (fun _ => rfl)
      (fun _ => .nil) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) rfl (fun _ => id) same
  | payload =>
    exact line_same (r := fun _ => none) hc hn (h.on rfl) .payload (fun d tl => .msgPayload ..) (fun _ => rfl)
      (fun _ => .nil) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) rfl (fun _ => id) same
  | @held R B L r k K h1 =>
    have hr := num r (h.on rfl) (.head _)
    refine line_same (r := fun _ => some (.clause 0 _)) hc hn (h.on rfl) (.assert h1) (fun d tl => .assert _)
      (fun _ => rfl) (fun _ => ?_) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) rfl (fun _ => id) same
    show Says [Step.clause 0 (decide ((a.ctl 0).reg (ρ r) ≠ 0))] _
    rw [hr, decide_eq_true h1]
    exact says_one rfl rfl rfl (fun _ _ => rfl) rfl
  | stop => exact stop_come hc (h.on rfl)

/-- A crash takes the program back to its beginning. -/
theorem crash_onA {o : Mid} (h : Stands code decl hw ρ t W D u A a) (hr : hw.crashes = true)
    (ho : o = .first k) (hl : Lies code ρ t W (code.entry 0) k []) :
    Comes code decl hw ρ t W D a [none] o ⟨[], []⟩ := by
  subst ho
  have hs : CStep code decl hw a (some (.env .crash)) ⟨Step.apply a.ref .crash, Ctl.init code, a.uarch, a.timeline⟩ :=
    .env (.inl hr) ⟨fun _ _ => .inr rfl, fun h => absurd rfl h.1⟩
  have h1 : Begins code decl hw ⟨Step.apply a.ref .crash, Ctl.init code, a.uarch, a.timeline⟩ :=
    .crash h.world fun _ => .inr rfl
  refine ⟨_, _, .cons _ hs (.refl _), voice_env says_crash, On.stands (hu := rfl)
    ⟨(h1.whole ρ W 0).1, ⟨nofun, nofun, fun _ => Nat.zero_le _⟩, fun b x hx hs => ?_, fun _ _ h => absurd rfl h,
      ⟨h.dom.2, h.dom.2⟩, hl⟩⟩
  obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp hx
  exact absurd rfl hs

/-- Every story of the lines is a run of machine A. -/
theorem story_onA {o : Mid} {l : List (Option Deed)} (hc : Calm decl hw) (hn : Names ρ t W) (hpw : hw.pageWords = 512)
    (ho : o = .first k) (hl : Lies code ρ t W (code.entry 0) k []) (h0 : Stands code decl hw ρ t W D o ⟨[], []⟩ a)
    (h : Story o l u) : (none ∈ l → hw.crashes = true) →
    (∀ l₁ u v q, l₁ <+: l → Story o l₁ u → u.Step (some (.look q none)) v → q ∉ Lang.M0a.answered [] (exs l₁)) →
    (∀ l₁ u v q, l₁ <+: l → Story o l₁ u → u.Step (some (.ask q)) v → q ∉ asksOf (exs l₁)) →
    ∃ es b, ReachesBy (CStep code decl hw) a es b ∧ Voice es l ∧
      Stands code decl hw ρ t W D u (Tale.after ⟨[], []⟩ (exs l)) b ∧
      ∀ l₁, l₁ <+: l → ∃ es₁ es₂, es = es₁ ++ es₂ ∧ Voice es₁ l₁ := by
  have more : ∀ {l l' : List (Option Deed)} {es es' : List (Option CEv)}, Voice (es ++ es') (l ++ l') →
      (∀ l₁, l₁ <+: l → ∃ es₁ es₂, es = es₁ ++ es₂ ∧ Voice es₁ l₁) → ∀ x, l' = [x] →
      ∀ l₁, l₁ <+: l ++ l' → ∃ es₁ es₂, es ++ es' = es₁ ++ es₂ ∧ Voice es₁ l₁ := by
    intro l l' es es' hv h x hx l₁ hp
    subst hx
    rcases List.prefix_concat_iff.mp hp with rfl | hp
    · exact ⟨es ++ es', [], (List.append_nil _).symm, hv⟩
    · obtain ⟨es₁, es₂, rfl, h1⟩ := h l₁ hp
      exact ⟨es₁, es₂ ++ es', List.append_assoc .., h1⟩
  induction h with
  | nil =>
    refine fun _ _ _ => ⟨[], a, .refl a, .nil, h0, fun l₁ hp => ?_⟩
    rw [List.prefix_nil.mp hp]
    exact ⟨[], [], rfl, .nil⟩
  | step _ hs ih =>
    intro h1 h2 h0
    obtain ⟨es, b, h3, h4, h5, h6⟩ := ih h1 h2 h0
    obtain ⟨es', c, h7, h8, h9⟩ := step_onA hc hn hpw hs h5 nofun nofun
    have h10 := h4.append h8
    rw [show ∀ l : List (Option Deed), l ++ lineOf none = l from List.append_nil] at h10
    refine ⟨es ++ es', c, reaches_trans h3 h7, h10, h9, fun l₁ hp => ?_⟩
    obtain ⟨es₁, es₂, rfl, h11⟩ := h6 l₁ hp
    exact ⟨es₁, es₂ ++ es', List.append_assoc .., h11⟩
  | @deed l u v e hu hs ih =>
    intro h1 h2 h0
    obtain ⟨es, b, h3, h4, h5, h6⟩ := ih (fun h => h1 (List.mem_append_left _ h))
      (fun l₁ u v q hp => h2 l₁ u v q (hp.trans (List.prefix_append _ _)))
      fun l₁ u v q hp => h0 l₁ u v q (hp.trans (List.prefix_append _ _))
    obtain ⟨es', c, h7, h8, h9⟩ := step_onA hc hn hpw hs h5
      (fun q he => by rw [Tale.after_answered]; exact h2 l u v q (List.prefix_append _ _) hu (he ▸ hs))
      fun q he hm => h0 l u v q (List.prefix_append _ _) hu (he ▸ hs) ((Tale.after_asked hm).elim id nofun)
    have h10 := h4.append h8
    refine ⟨es ++ es', c, reaches_trans h3 h7, h10, ?_, more h10 h6 _ rfl⟩
    rw [exs_snoc]
    show Stands code decl hw ρ t W D v (Tale.after ⟨[], []⟩ (exs l ++ exOf (some e))) c
    rw [Tale.after_append]
    exact h9
  | @crash l u hu ih =>
    intro h1 h2 h0
    obtain ⟨es, b, h3, h4, h5, h6⟩ := ih (fun h => h1 (List.mem_append_left _ h))
      (fun l₁ u v q hp => h2 l₁ u v q (hp.trans (List.prefix_append _ _)))
      fun l₁ u v q hp => h0 l₁ u v q (hp.trans (List.prefix_append _ _))
    obtain ⟨es', c, h7, h8, h9⟩ := crash_onA h5 (h1 (List.mem_append_right _ (.head _))) ho hl
    have h10 := h4.append h8
    refine ⟨es ++ es', c, reaches_trans h3 h7, h10, ?_, more h10 h6 _ rfl⟩
    rw [exs_snoc]
    exact h9

end Gabbro.Core.Lang.M0a.OnS
