module

public import Core.Lang.M0a.Proofs.Image.Cast.Back.Kept

/-
  Machine A keeps up with every event of machine S (`Kept.turn`, `Kept.idle`, `Kept.crash`), and with its start
  (`Kept.start`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.ByA

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Book Few Ordered Act howOf norm)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hs : S.SHw} {Q : Sites} {G : Rig} {code : Code} {decl : Decl}
  {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {P : Nat → Nat} {w a a₀ b : CSys} {X : Ctx → List Exchange}
  {L L' : Ctx → Mid} {σ : Shelf} {μ ν : Sight} {o : How} {γ γ' : Nat → Tale} {tr : S.STrace} {n N k c d : Nat}
  {s s' : S.SState} {B B' : Book} {es : List (Option CEv)} {v : Mid} {e : S.SEv} {T T' : S.Thread}

/-- **A step of a thread.** -/
theorem Kept.turn (O : Z.Ok img os hs Q) (hG : G.Ok code decl hw ρ t W) (hO : G.Once) (hP : Far W P)
    (hpw : hw.pageWords = 512) (F : Z.Fits G) (hap : S.Ledger.Apart os) (hf : Few s)
    (K : Kept Z img G code decl hw ρ t W P a₀ tr n γ B s)
    (hB : Booking tr img os Q n B s e B' s' k o μ ν T T') (hT : Z.Turn img os hs Q s e s' γ γ' k o μ ν T T') :
    Kept Z img G code decl hw ρ t W P a₀ tr (n + 1) γ' B' s' := by
  have hn := hB.here
  obtain ⟨w, X, L, σ, es, a, M, hb, hL⟩ := K.met
  have old := hT.stepped.before
  refine ⟨K.housed.turn O hf hap hT, K.keyed.turn hT hB, ?_⟩
  rcases hT.tale with ⟨v, hv, ha⟩ | ⟨hx, rfl, hg⟩
  · have hl := (hb k T old hT.runs).near O.host hT.sees hv ha
    by_cases hq : ∃ c q, sAsks img tr n c q
    · obtain ⟨c, q, hq⟩ := hq
      obtain ⟨_, h2, h3⟩ := hT.stepped.asks hn hq
      obtain ⟨h5, x, y, h4⟩ := ha.asks O.host (by rw [hT.sees]; exact h2) (by rw [hT.sees]; exact h3)
      have h5 : (γ k).due = .no := h5
      rw [h5] at hl
      obtain ⟨X', σ', es', a', _, k1, M'⟩ := M.ahead hG hO hP hpw (M.begun k T old) hl h4.source
      have M' := M'.heed hO fun c' q' h => by
        obtain ⟨b1, b2, b3⟩ := hT.stepped.asks hn h
        cases (M.mem k T old).2.symm.trans b1
        cases h3.symm.trans b3
        exact ⟨M'.begun k T old, by rw [upd_at]; exact h4.looks⟩
      exact M'.link O hG hO hP hpw F hn hf K.housed hT (fun j u hj hu hd => by
        rw [upd, if_neg fun hc => hj (M.one j k u T hu old hc)]
        exact hb j u hu hd) (by rw [upd_at, h5]; exact .refl) ha (hushes_rooms hv)
        (hushes_mine hv) K.keyed (fun l v h1 h2 => hL l v h1 (k1 ▸ h2)) hB
    · exact (M.heed hO fun c q h => absurd ⟨c, q, h⟩ hq).link O hG hO hP hpw F hn hf K.housed hT
        (fun j u _ hu hd => hb j u hu hd) hl ha (hushes_rooms hv) (hushes_mine hv) K.keyed hL hB
  · have M' := M.heed hO fun c q h => absurd (hT.stepped.asks hn h).2.1 fun h1 => hx.1.2 (by rw [hT.sees]; exact h1)
    have h0 : (L (γ k).ctx).over = true ↔ How.on = How.gone := by
      rw [← M.over k T old, hT.runs]
      exact ⟨nofun, nofun⟩
    obtain ⟨w', X', L', σ', es', a', b1, b2, b3⟩ := M'.past O hG F hn hf hT (fun j u _ hu hd => hb j u hu hd)
      (M.stage.rests (γ k).ctx) h0 (by rw [hg]) (by rw [hg, List.append_nil])
      (by rw [hg]; exact (hb k T old hT.runs).silent hT.sees hx.1)
      (silent_reveals hx.1)
    exact ⟨w', X', L', σ', es', a', b1, b2, hL.turn O.latched hT hB fun l v h =>
      ⟨fun h1 => (by cases hx.1.1.symm.trans h1), fun _ => b3 ▸ h⟩⟩

/-- What an event of no thread leaves as it was. -/
theorem Meet.idle (M : Meet Z img G code decl hw ρ t W P a₀ tr n (n + 1) γ s w X L σ es a) (hb : Near img γ s L)
    (hn : tr[n]? = some (s, e)) (he : S.Ledger.Tame e) (h1 : howOf os e = none)
    (h : ∀ j, (s.threads j = none → s'.threads j = none) ∧
      ∀ u, s.threads j = some u → ∃ u', s'.threads j = some u' ∧ norm u' = norm u) :
    Meet Z img G code decl hw ρ t W P a₀ tr (n + 1) (n + 1) γ s' w X L σ es a ∧ Near img γ s' L := by
  obtain ⟨a1, a2⟩ := idle_shown (img := img) (s := s) he h1
  have hE : ∀ {u u' : S.Thread}, norm u' = norm u → u'.entry = u.entry := fun {u u'} hx =>
    show (norm u').entry = (norm u).entry from hx ▸ rfl
  have hD : ∀ {u u' : S.Thread}, norm u' = norm u → u'.done = u.done := fun {u u'} hx =>
    show (norm u').done = (norm u).done from hx ▸ rfl
  refine ⟨⟨?_, M.stage, M.asks, fun k u hu => ?_, fun k u hu => ?_, fun k u hu => ?_, fun i j u u' hu hu' => ?_,
    fun c hc => ?_, fun k u hu => ?_⟩, fun k u hu hd => ?_⟩
  · have h3 : sMarksOf img (tr.take (n + 1)) = sMarksOf img (tr.take n) := by
      funext d
      rw [taken hn, marks_snoc, a2]
      exact List.append_nil _
    rw [h3, taken hn, exchanges_snoc, a1]
    exact (List.append_nil _).symm ▸ M.since
  · obtain ⟨u₀, h3, h4⟩ := idle_back h hu
    rw [hE h4]
    exact M.mem k u₀ h3
  · obtain ⟨u₀, h3, _⟩ := idle_back h hu
    exact M.begun k u₀ h3
  · obtain ⟨u₀, h3, h4⟩ := idle_back h hu
    rw [hD h4]
    exact M.over k u₀ h3
  · obtain ⟨u₀, h3, _⟩ := idle_back h hu
    obtain ⟨u₁, h4, _⟩ := idle_back h hu'
    exact M.one i j u₀ u₁ h3 h4
  · obtain ⟨k, u, h3, h4⟩ := M.each c hc
    obtain ⟨u', h5, _⟩ := (h k).2 u h3
    exact ⟨k, u', h5, h4⟩
  · obtain ⟨u₀, h3, _⟩ := idle_back h hu
    exact M.kids k u₀ h3
  · obtain ⟨u₀, h3, h4⟩ := idle_back h hu
    exact (hb k u₀ h3 ((hD h4).symm.trans hd)).same h4

/-- **An event of no thread**; where a thread waits for an answer, machine A goes to the look for it. -/
theorem Kept.idle (H : Hosted img os hs) (hG : G.Ok code decl hw ρ t W) (hO : G.Once) (hP : Far W P)
    (hpw : hw.pageWords = 512) (hL : Z.Latched Q)
    (K : Kept Z img G code decl hw ρ t W P a₀ tr n γ B s) (hn : tr[n]? = some (s, e))
    (hw' : S.Ledger.World tr img Q n B s) (ho : Ordered tr img Q n B) (ha : Act tr img os Q n B s e s' B')
    (hI : ∀ k u, s.threads k = some u → u.done = false →
      ∃ μ, μ.t = norm u ∧ S.Ledger.Safe img os hs Q (Z.trail img os Q).shut ⟨γ k, k⟩ μ)
    (hx : S.SStep img.code os hs s e s') (he : S.Ledger.Tame e) (h1 : howOf os e = none)
    (h2 : ∀ k a, e ≠ .flush k a) :
    Kept Z img G code decl hw ρ t W P a₀ tr (n + 1) γ B' s' := by
  obtain ⟨w, X, L, σ, es, a, M, hb, hl⟩ := K.met
  obtain ⟨m1, _, m3⟩ := idle_step hx he h1 h2
  obtain ⟨k1, k2⟩ := K.keyed.idle hw' ho ha hn hx he h1 (idle_back m3)
  have hl' := k2 hL hl
  refine ⟨K.housed.idle m1 (idle_back m3), k1, ?_⟩
  by_cases hq : ∃ c q, sAsks img tr n c q
  · obtain ⟨c, q, s₁, e₁, k, T, a1, a2, a3, a4⟩ := hq
    cases hn.symm.trans a1
    rcases a4 with ⟨_, _, _, _, rfl, _⟩ | ⟨rfl | rfl | rfl, a5⟩
    · cases h1
    · cases h1
    · obtain ⟨b1, b2, b3⟩ : T.done = false ∧ img.code T.rip = some .syscall ∧ T.reg .rax = 0 := by
        cases hx with
        | wait b1 b2 b3 b4 =>
          cases a2.symm.trans b1
          exact ⟨b2, b3, H.blocks_only b4⟩
      obtain ⟨μ, c1, c2⟩ := hI k T a2 b1
      have c0 : img.code μ.t.rip = some .syscall := by rw [c1]; exact b2
      obtain ⟨v, o, ν, g', c3, c4⟩ := Cast.asking H c2 (by rw [c1]; exact b1) c0 (by rw [c1]; exact b3)
      have hl := (hb k T a2 b1).near H c1 c3 c4
      obtain ⟨c5, x, y, c6⟩ := c4.asks H c0 (by rw [c1]; exact a5)
      have c5 : (γ k).due = .no := c5
      rw [c5] at hl
      obtain ⟨X', σ', es', a', _, k3, M'⟩ := M.ahead hG hO hP hpw (M.begun k T a2) hl c6.source
      have M' := M'.heed hO fun c' q' ⟨s₂, e₂, k', T₂, d1, d2, d3, d4⟩ => by
        cases hn.symm.trans d1
        rcases d4 with ⟨_, _, _, _, d4, _⟩ | ⟨d4 | d4 | d4, d5⟩
        · cases d4
        · cases d4
        · cases d4
          cases a2.symm.trans d2
          cases (M.mem k T a2).2.symm.trans d3
          cases a5.symm.trans d5
          exact ⟨M'.begun k T a2, by rw [upd_at]; exact c6.looks⟩
        · cases d4
      have hb' : Near img γ s (upd L (γ k).ctx _) := fun j u hu hd => by
        by_cases hj : j = k
        · subst hj
          cases a2.symm.trans hu
          rw [upd_at]
          exact .inr ⟨c5, c3, ⟨q, c6.looks⟩, b2, b3⟩
        · rw [upd, if_neg fun hc => hj (M.one j k u T hu a2 hc)]
          exact hb j u hu hd
      obtain ⟨b4, b5⟩ := M'.idle hb' hn he h1 m3
      exact ⟨_, _, _, _, _, _, b4, b5, fun l v h1 h2 => hl' l v h1 (k3 ▸ h2)⟩
    · cases h1
  · obtain ⟨b4, b5⟩ := (M.heed hO fun c q h => absurd ⟨c, q, h⟩ hq).idle hb hn he h1 m3
    exact ⟨_, _, _, _, _, _, b4, b5, hl'⟩

/-- At a start only context 0 runs, and both machines are at its first line. -/
theorem Meet.begin (hm : Z.mem 0) (h0 : img.decl.ctxOf (0, 0) = some 0) (F : Z.Fits G) {r : S.GReg → Nat} {f : S.Flags}
    (hS : Since code decl hw a₀ (fun _ => []) (S.exchangesAll img (tr.take n)) (sMarksOf img (tr.take n)) es a)
    (hst : Stage G code decl hw ρ t W P w (fun _ => []) (fun c => Mid.first (G.tree c) (Regs.begin (G.gifts c)))
      Shelf.new a)
    (ht : s.threads = fun k => if k = 0 then some (S.Thread.start r f) else none)
    (ha : ∀ i < n, ∀ c q, sAsks img tr i c q → ∃ es₁, es₁ <+: es ∧
      aExchangesAll (emitted CEv.emit es₁) = S.exchangesAll img (tr.take i) ∧
        answersIn (S.exchangesAll img (tr.take i)) c q < asksOpen (emitted CEv.emit es₁) c q) :
    Kept Z img G code decl hw ρ t W P a₀ tr n (fun _ => Z.start 0) B s := by
  have only : ∀ {k u}, s.threads k = some u → k = 0 ∧ u = S.Thread.start r f := fun {k u} h => by
    rw [ht] at h
    change (if k = 0 then some _ else none) = _ at h
    split at h
    · cases h
      exact ⟨by assumption, rfl⟩
    · cases h
  have hs0 : ∀ c, a.ref.started c = true ↔ c = 0 := fun c => by
    rw [hst.started]
    exact or_iff_left fun ⟨_, h⟩ => nomatch h
  have hl : Mid.first (G.tree 0) (Regs.begin (G.gifts 0)) = (Z.start 0).line := by
    rw [F.tree, F.gifts]
    rfl
  refine ⟨.start fun _ => Z.start_rooms 0, fun _ _ _ _ _ h => absurd rfl h, _, _, _, _, _, _,
    ⟨hS, hst, ha, fun k u h => ?_,
    fun k u _ => (hs0 0).mpr rfl, fun k u h => ?_, fun j k u v h h' _ => (only h).1.trans (only h').1.symm,
    fun c h => ?_, fun k u _ _ c => ?_⟩, fun k u _ _ => ?_, fun _ _ _ h => nomatch h⟩
  · obtain ⟨_, rfl⟩ := only h
    exact ⟨hm, h0⟩
  · obtain ⟨_, rfl⟩ := only h
    rfl
  · cases (hs0 c).mp h
    exact ⟨0, S.Thread.start r f, by rw [ht]; rfl, rfl⟩
  · exact (hs0 c).trans (or_iff_left List.not_mem_nil).symm
  · refine .inl ?_
    show Lags (Due.first _) (Mid.first (G.tree 0) (Regs.begin (G.gifts 0))) _
    rw [hl, Due.first]
    split <;> exact .refl

/-- **A crash.** -/
theorem Kept.crash (hm : Z.mem 0) (h0 : img.decl.ctxOf (0, 0) = some 0) (F : Z.Fits G)
    (hG : G.Ok code decl hw ρ t W) (hc : hw.crashes = hs.crashes)
    (K : Kept Z img G code decl hw ρ t W P a₀ tr n γ B s) (hn : tr[n]? = some (s, .crash))
    (hx : S.SStep img.code os hs s .crash s') :
    Kept Z img G code decl hw ρ t W P a₀ tr (n + 1) (fun _ => Z.start 0) B' s' := by
  obtain ⟨w, X, L, σ, es, a, M, _⟩ := K.met
  cases hx with
  | crash hr =>
    obtain ⟨es', b, w', h1, h2, h3⟩ := M.since.crash hG M.stage (hc.trans hr)
    have h4 : sMarksOf img (tr.take (n + 1)) = sMarksOf img (tr.take n) := by
      funext d
      rw [taken hn, marks_snoc]
      exact List.append_nil _
    refine Meet.begin (w := w') (es := es') hm h0 F ?_ h3 rfl fun i hi c q hq => ?_
    · rw [h4, taken hn, exchanges_snoc]
      exact h2
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · obtain ⟨es₁, h6, h7⟩ := M.asks i hi c q hq
        exact ⟨es₁, h6.trans h1, h7⟩
      · obtain ⟨s₁, e₁, k, T, a1, _, _, a4⟩ := hq
        cases hn.symm.trans a1
        rcases a4 with ⟨_, _, _, _, a4, _⟩ | ⟨a4 | a4 | a4, _⟩ <;> cases a4

/-- **The start.** -/
theorem Kept.start (hm : Z.mem 0) (h0 : img.decl.ctxOf (0, 0) = some 0) (F : Z.Fits G)
    (hst : Stage G code decl hw ρ t W P w (fun _ => []) (fun c => Mid.first (G.tree c) (Regs.begin (G.gifts c)))
      Shelf.new a₀) : Kept Z img G code decl hw ρ t W P a₀ tr 0 (fun _ => Z.start 0) B (S.SState.start os) :=
  Meet.begin (es := []) hm h0 F .nil hst rfl fun i hi => absurd hi (Nat.not_lt_zero i)

end Gabbro.Core.Lang.M0a.OnS.ByA
