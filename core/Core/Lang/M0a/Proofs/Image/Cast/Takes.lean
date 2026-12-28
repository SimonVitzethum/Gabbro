module

public import Core.Lang.M0a.Proofs.Image.Cast.Moves

/-
  Every move of the lines that is the context's alone is one step of the books, and the context is on the way of its
  lines again behind it (`Cast.At.takes`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref
open Gabbro.Core.S.Ledger (Case Sites Sight)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {W : Sites} {c k : Nat} {J : List Nat} {d d' : Due}
  {S' : S.Ledger.Walk Tale → Sight → Prop} {p q : Pt} {σ σ' : Sight} {u u₀ v : Mid} {i : S.SInstr} {m : Option S.SOp}

theorem quiet_some {x : S.SOp} (h1 : x ≠ .atomic) (h2 : ∀ l r, x ≠ .acquire l r) (h3 : ∀ l, x ≠ .release l)
    (h4 : ∀ c, x ≠ .join c) : S.Ledger.Quiet (some x) := fun _ h => by
  cases h
  exact ⟨h1, h2, h3, h4⟩

theorem Notes.quiet {I : Img} {o : S.SOp} (h : Notes I p u o v) : S.Ledger.Quiet (some o) := by
  cases h with
  | more _ hs => cases hs <;> exact quiet_some nofun nofun nofun nofun
  | free => exact quiet_some nofun nofun nofun nofun

theorem allowed_reaches {a : Nat} (h : Allowed (Z.img c) u d p i) (ha : p.touches i = some a) :
    Reaches (Z.img c) u d a := by
  cases i with
  | load | store => cases ha; exact h
  | _ => cases ha

/-- An instruction the lines allow reaches what the tale lets it. -/
theorem allowed_may (O : Z.Ok img os hw W) (hc : Z.mem c) (hT : Z.Tends os c (d.rooms u.rooms) p σ)
    (h1 : (Z.img c).code p.rip = some (i, m)) (h : Allowed (Z.img c) u d p i)
    (hu : Relation.ReflTransGen Hush u₀ u) {x : S.SInstr} {a : Nat} (hx : img.code σ.t.rip = some x)
    (ha : S.Ledger.reach σ.t x = some a) : Z.May ⟨c, J, u₀, d⟩ a := by
  cases (hT.shows O hc h1).1.symm.trans hx
  rw [reach_pt hT.reg] at ha
  exact .inl ⟨u, hu, allowed_reaches h ha⟩

/-- An instruction the lines allow touches what they have. -/
theorem allowed_mine {a : Nat} (h : Allowed (Z.img c) u d p i) (ha : p.touches i = some a) :
    Z.Mine c u.regs.mine (d.rooms u.rooms) a := by
  obtain ⟨rfl, l, h2, h3⟩ := allowed_reaches h ha
  exact ⟨l, h2, .inl h3⟩

theorem lends_reaches {a : Nat} (h : LendsBy (Z.img c) u d p i) (ha : p.touches i = some a) :
    Lends (Z.img c) u d a := by
  cases i with
  | load | store => cases ha; exact h
  | _ => cases ha

theorem lends_mine {a : Nat} (h : LendsBy (Z.img c) u d p i) (ha : p.touches i = some a) :
    Z.Mine c u.regs.mine (d.rooms u.rooms) a := by
  obtain ⟨rfl, x, l, h2, h3, _, h4⟩ := lends_reaches h ha
  exact ⟨l, h4, .inr ⟨x, h2, h3⟩⟩

/-- An access to shared memory reaches the place of a lock. -/
theorem lends_lends (O : Z.Ok img os hw W) (hc : Z.mem c) (hT : Z.Tends os c (d.rooms u.rooms) p σ)
    (h1 : (Z.img c).code p.rip = some (i, m)) (h : LendsBy (Z.img c) u d p i) {x : S.SInstr} {a : Nat}
    (hx : img.code σ.t.rip = some x) (ha : S.Ledger.reach σ.t x = some a) : Lends (Z.img c) u d a := by
  cases (hT.shows O hc h1).1.symm.trans hx
  rw [reach_pt hT.reg] at ha
  exact lends_reaches h ha

/-- The answer of a call is in `rax`. -/
theorem answer_rax {L : List (Nat × Nat)} {r c' e : Nat} (h : Z.Tends os c L q σ) (hq : q.reg = (p.answer r c' e).reg)
    (hr : r < 2 ^ 64) : σ.t.reg .rax = r :=
  ((congrFun h.reg _).trans (congrFun hq _)).trans (word_small hr)

/-- No move of the lines waits for a thread. -/
theorem Cast.At.waitless {T : Mid → Due → Pt → Prop} {g : Tale} (O : Z.Ok img os hw W) (h : Z.At W os c J u d p σ)
    (ht : Takes (Z.img c) T u d p) : (Z.trail img os W).Waits img os g σ := fun h1 j h2 => by
  have h3 : p.reg .rax = 11 := (congrFun h.tends.reg _).symm.trans (O.host.waits h2)
  have go : ∀ {i m}, (Z.img c).code p.rip = some (i, m) → simple i = true → False := fun h4 h5 => by
    cases (h.tends.shows O h.mem h4).1.symm.trans h1
    cases h5
  cases ht with
  | go h1 h2 | lent _ h1 h2 => exact (go h1 h2).elim
  | held h1 | drop h1 | given h1 | enter h1 | leave h1 | noted _ h1 => exact (go h1 rfl).elim
  | map _ h1 | unmap _ h1 | send _ h1 | look _ h1 | wait _ _ h1 | exit _ h1
    | asked _ _ h1 => exact nomatch h1.symm.trans h3

/-- **A move of the lines** of context `c` is a step of the books, and of what the thread tells. -/
theorem Cast.At.takes (O : Z.Ok img os hw W) (h : Z.At W os c J u d p σ) (hu : Relation.ReflTransGen Hush u₀ u)
    (ht : Takes (Z.img c) (Z.Fed os W S' c) u d p) : Z.Goes img os hw W S' ⟨c, J, u₀, d⟩ k σ := by
  refine ⟨?_, h.waitless O ht⟩
  have hc := h.mem
  have hT := h.tends
  have hK := h.keeps
  have hN := h.knows
  have small : 2 ^ 64 - 4 < 2 ^ 64 := Nat.sub_lt (Nat.two_pow_pos 64) (Nat.succ_pos 3)
  cases ht with
  | @go _ _ i h1 h2 h3 h4 =>
    have hs : (Z.trail img os W).Rests img ⟨c, J, u₀, d⟩ σ := by
      refine ⟨?_, fun x a => allowed_may O hc hT h1 h3 hu⟩
      exact let ⟨g1, g2⟩ := hT.shows O hc h1
      ⟨g2, by rw [g1]; exact fun h => by cases Option.some.inj h; cases h2⟩
    exact hT.step O hc hK h1 h2 S.Ledger.quiet_none (fun a ha => allowed_mine h3 ha) (fun g hg => by
      subst hg
      exact h3) fun fr σ' hT' hK' => Cast.Fed.stay (h4 fr) hs hu hN hc hT' hK'
  | held h1 h2 h3 h4 =>
    have e := h3
    cases e
    exact hT.step O hc hK h1 rfl (quiet_some nofun nofun nofun nofun) nofun nofun fun fr σ' hT' hK' =>
      Cast.Fed.past hK.unhurried h4 hu (.held (hT.bears O hc h1 nofun) (by rw [hT.reg]; exact h2) h3)
        (hN.step h3) hc hT' (h3.mine ▸ hK')
  | @drop v _ r g n b s h1 h2 h3 h4 h5 h6 h7 h8 =>
    have e := h3
    cases e
    obtain ⟨x, _, hx⟩ := hT.rooms
    have hT₁ := hT.fewer (L' := (_, _) :: _) (List.forall_mem_cons.mpr ⟨h5, fun c hc => List.mem_of_mem_erase hc⟩)
      (List.pairwise_cons.mpr ⟨h6, hx.off.sublist List.erase_sublist⟩)
    exact hT₁.step O hc hK h1 rfl (quiet_some nofun nofun nofun nofun) nofun nofun fun fr σ' hT' hK' =>
      Cast.Fed.past hK.unhurried h7 hu (.drop (hT.bears O hc h1 nofun) (by rw [hT.reg]; exact h2) h5 h3 h8)
        (hN.step h3) hc hT' (h3.mine ▸ hK')
  | given h1 h2 h3 h4 =>
    exact hT.step O hc hK h1 rfl (quiet_some nofun nofun nofun nofun) nofun nofun fun fr σ' hT' hK' =>
      Cast.Fed.past hK.unhurried h4 hu (.given (hT.bears O hc h1 nofun) (by rw [hT.reg]; exact h2)
        (by rw [hT.reg]; exact h3)) hN hc hT' hK'
  | enter h1 h2 h3 h4 h5 =>
    exact hT.step O hc hK h1 rfl (quiet_some nofun nofun nofun nofun) nofun nofun fun fr σ' hT' hK' =>
      Cast.Fed.past hK.unhurried h5 hu (.enter (hT.bears O hc h1 nofun) (by rw [hT.reg]; exact h2)
        (by rw [hT.reg]; exact h3) h4) hN hc hT' hK'
  | leave h1 h2 h3 h4 =>
    exact hT.step O hc hK h1 rfl (quiet_some nofun nofun nofun nofun) nofun nofun fun fr σ' hT' hK' =>
      Cast.Fed.past hK.unhurried h4 hu (.leave (hT.bears O hc h1 nofun) (by rw [hT.reg]; exact h2) h3) hN hc hT' hK'
  | map h1 h2 h3 h4 h5 h6 h7 =>
    have a := hT.asks O hc h1 h2 h3
    refine hT.maps O hc hK h1 h2 h3 h4 (fun b c' e σ' h8 h9 hT' hK' => ?_) fun r c' e σ' h8 h9 hT' hK' => ?_
    · obtain ⟨v, h10, h11⟩ := h6 b c' e h8 h9
      have h12 := h10
      cases h12
      exact Cast.Fed.past hK.unhurried h11 hu (.map a h4 h10 (answer_rax hT' rfl (word_addr (Nat.lt_of_lt_of_le
          (Nat.lt_add_of_pos_right h4) h8.2.2)))) (hN.step h10) hc hT'
        (h10.mine ▸ hK')
    · obtain ⟨v, h10, h11⟩ := h7
      have h12 := h10
      cases h12
      exact Cast.Fed.past hK.unhurried (h11 r c' e h8 h9) hu (.noRoom a h4 h10 fun b hb =>
          h9 b ((answer_rax hT' rfl h8).symm.trans hb))
        (hN.step h10) hc hT' (h10.mine ▸ hK')
  | unmap h1 h2 h3 h4 h5 h6 =>
    exact hT.unmaps O hc hK h1 h2 h3 h4 (fun r c' e σ' h8 hT' hK' => Cast.Fed.past hK.unhurried (h5 r c' e h8) hu
      (.unmap (hT.asks O hc h1 h2 h3) ((congrFun hT.reg _).trans h4)) hN hc hT' hK')
      fun c' e σ' hT' hK' => Cast.Fed.past hK.unhurried (h6 c' e) hu
        (.unmap (hT.asks O hc h1 h2 h3) ((congrFun hT.reg _).trans h4)) hN hc hT' hK'
  | send h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    have a := hT.asks O hc h1 h2 h3
    have e := h8
    cases e
    exact hT.calls O hc hK h1 (.inr (.inl h2)) (fun _ => h7)
      (fun r c' e σ' h10 hT' hK' => Cast.Fed.past hK.unhurried (h9 r c' e h10)
          hu (.send a ((congrFun hT.reg _).trans h4)
        ((congrFun hT.reg _).trans h5) ((congrFun hT.reg _).trans h6) ((congrFun hT.reg _).trans h7) h8) (hN.step h8) hc
          hT' (h8.mine ▸ hK'))
      (fun h10 => nomatch h2.symm.trans h10) fun h10 => nomatch h2.symm.trans h10
  | look h1 h2 h3 h4 h5 h6 =>
    have a := hT.asks O hc h1 h2 h3
    refine hT.calls O hc hK h1 (.inr (.inr (.inl h2))) (fun h10 => nomatch h2.symm.trans h10)
      (fun r c' e σ' h10 hT' hK' => ?_) (fun _ c' e σ' hT' hK' => ?_) fun h10 => nomatch h2.symm.trans h10
    · obtain ⟨v, h11, h12⟩ := h5 r h10
      have h13 := h11
      cases h13
      exact Cast.Fed.past hK.unhurried (h12 c' e) hu (.look a ((congrFun hT.reg _).trans h4)
        ((answer_rax hT' rfl h10).symm ▸ h11))
        (hN.step h11) hc hT' (h11.mine ▸ hK')
    · obtain ⟨v, h11, h12⟩ := h6
      have h13 := h11
      cases h13
      exact Cast.Fed.past hK.unhurried (h12 c' e) hu (.miss a ((congrFun hT.reg _).trans h4) h11) (hN.step h11) hc hT'
        (h11.mine ▸ hK')
  | wait h1 h2 h3 h4 h5 h6 =>
    have a := hT.asks O hc h1 h3 h4
    refine hT.calls O hc hK h1 (.inl h3) (fun h10 => nomatch h3.symm.trans h10)
      (fun r c' e σ' h10 hT' hK' => ?_) (fun h10 => nomatch h3.symm.trans h10) fun _ c' e σ' hT' hK' => ?_
    · obtain ⟨v, h11, h12⟩ := h5 r h10
      have h13 := h11
      cases h13
      exact Cast.Fed.past hK.unhurried (h12 c' e) hu (.wait a ((answer_rax hT' rfl h10).symm ▸ h11) h2) (hN.step h11)
        hc hT' (h11.mine ▸ hK')
    · obtain ⟨v, h11, h12⟩ := h6
      have h13 := h11
      cases h13
      exact Cast.Fed.past hK.unhurried (h12 c' e) hu (.intr a h11 h2) (hN.step h11) hc hT' (h11.mine ▸ hK')
  | exit h1 h2 h3 h4 h5 h6 h7 => exact nomatch h7.symm.trans (O.yard c hc)
  | @lent _ _ i _ h1 h2 h3 h4 =>
    exact hT.step O hc hK h1 h2 (quiet_some nofun nofun nofun nofun) (fun a ha => lends_mine h3 ha) (fun g hg => by
      subst hg
      exact h3.elim) fun fr σ' hT' hK' =>
      Cast.Fed.past hK.unhurried (h4 fr) hu (.lent (hT.bears O hc h1 fun h => by cases h; cases h2)
        fun x a => lends_lends O hc hT h1 h3) hN hc hT' hK'
  | noted _ h1 h2 h7 h3 =>
    obtain ⟨_, h4, h5⟩ := h2.keeps
    have h6 : S.Ledger.Quiet (some _) := h2.quiet
    have h8 : d.rooms u.rooms = _ := (h7 ▸ dueAt_rooms _ _ : d.rooms u.rooms = u.rooms).trans h5.symm
    exact hT.step O hc hK h1 rfl h6 nofun nofun fun fr σ' hT' hK' =>
      Cast.Fed.past hK.unhurried h3 hu (.noted (hT.bears O hc h1 nofun) hT.reg.symm h2 h7) (hN.noted h2) hc (h8 ▸ hT')
          (h4 ▸ hK')
  | asked _ h1 h2 h3 h4 =>
    have a := hT.asks O hc h1 h2 rfl
    refine hT.calls O hc hK h1 (.inr (.inr (.inr h2))) (fun h => nomatch h2.symm.trans h)
      (fun r c' e σ' h5 hT' hK' => ?_) (fun h => nomatch h2.symm.trans h) fun h => nomatch h2.symm.trans h
    have h6 := answer_rax hT' rfl h5
    by_cases h7 : r = committed
    · subst h7
      exact Cast.Fed.past hK.unhurried (h3 c' e) hu (.asked a h6 (h4.imp fun _ => And.left)) hN hc hT' hK'
    · obtain ⟨v, h8, h9⟩ := h4
      obtain ⟨_, _, h10, h11⟩ := h8.keeps
      exact Cast.Fed.past hK.unhurried (h9 r c' e h5 h7) hu (.denied a (h6 ▸ h7) h8) (hN.denied h8) hc (h11 ▸ hT')
        (h10 ▸ hK')

end Gabbro.Core.Lang.M0a.OnS
