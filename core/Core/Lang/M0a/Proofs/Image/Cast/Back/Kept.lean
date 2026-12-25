module

public import Core.Lang.M0a.Proofs.Image.Cast.Back.Behind
public import Core.Lang.M0a.Proofs.Image.OnA.Track

/-
  What machine A keeps up with, step by step of machine S (`ByA.Kept`): it met the state S is in, it is near every
  thread that runs, and the rooms of the threads lie apart. A step of a thread, an event of no thread, a crash and the
  start keep it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Book Few howOf norm)

theorem Hosted.blocks_only {img : S.SImage} {os : S.Os} {hw : S.SHw} (H : Hosted img os hw) {n : Nat} {args : List Nat}
    (h : os.blocks n args = true) : n = 0 := by
  obtain ⟨c, hk, hio, _⟩ := H.keeps
  rw [hk.blocksAgree, hio] at h
  exact beq_iff_eq.mp h

theorem Lags.has {m u : Mid} {b n : Nat} (h : Lags (.room b n) m u) : (b, n) ∈ u.rooms := by
  obtain ⟨x, y, _, h3, h4⟩ := h
  rw [hushes_rooms h4, h3.rooms_eq]
  exact .head _

/-- A call that waits for the end of a thread goes on. -/
theorem Cast.Acts.joins {Z : Cast} {img : S.SImage} {Q : Sites} {μ ν : Sight} {o : How} {g g' : Tale} {j : Nat}
    (h : Z.Acts img Q μ ν o g g') (hx : Asks img μ (some (.join .rcx)) 11 j) : o = .on := by
  cases h with
  | exit h1 | miss h1 | intr h1 => cases h1.ann.symm.trans hx.ann
  | _ => rfl

namespace ByA

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hs : S.SHw} {Q : Sites} {G : Rig} {code : Code} {decl : Decl}
  {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {P : Nat → Nat} {w a a₀ b : CSys} {X : Ctx → List Exchange}
  {L L' : Ctx → Mid} {σ : Shelf} {μ ν : Sight} {o : How} {γ γ' : Nat → Tale} {tr : S.STrace} {n N k c d : Nat}
  {s s' : S.SState} {es : List (Option CEv)} {v : Mid} {e : S.SEv} {T T' : S.Thread} {sh : List Shown}
  {mk : List (Nat × Nat)} {st : List Nat} {E : Shelf → Prop} {B B' : Book}

/-- Machine A, with the contexts at the lines `L`, is near what every thread that runs told. -/
def Near (img : S.SImage) (γ : Nat → Tale) (s : S.SState) (L : Ctx → Mid) : Prop :=
  ∀ k u, s.threads k = some u → u.done = false → Cast.Behind img (γ k) u (L (γ k).ctx)

/-- What machine A keeps up with. -/
structure Kept (Z : Cast) (img : S.SImage) (G : Rig) (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (t : Reg)
    (W : List Nat) (P : Nat → Nat) (a₀ : CSys) (tr : S.STrace) (n : Nat) (γ : Nat → Tale) (B : Book)
    (s : S.SState) : Prop where
  housed : Housed γ s
  keyed : Keyed γ B s
  met : ∃ w X L σ es a, Meet Z img G code decl hw ρ t W P a₀ tr n n γ s w X L σ es a ∧ Near img γ s L ∧
    Left Z B s σ

/-- Where every context that asks in step `n` is at a look for the answer, what it asks is heeded. -/
theorem Meet.heed (hO : G.Once) (M : Meet Z img G code decl hw ρ t W P a₀ tr n n γ s w X L σ es a)
    (h : ∀ c q, sAsks img tr n c q → a.ref.started c = true ∧ (L c).Looks q) :
    Meet Z img G code decl hw ρ t W P a₀ tr n (n + 1) γ s w X L σ es a := by
  refine ⟨M.since, M.stage, fun i hi c q hq => ?_, M.mem, M.begun, M.over, M.one, M.each, M.kids⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · exact M.asks i hi c q hq
  · obtain ⟨h1, h2⟩ := h c q hq
    exact ⟨es, List.prefix_refl _, M.since.shown, M.since.looks hO M.stage h1 h2⟩

theorem taken (hn : tr[n]? = some (s, e)) : tr.take (n + 1) = tr.take n ++ [(s, e)] := by
  rw [List.take_add_one, hn]
  rfl

theorem marks_taken (hn : tr[n]? = some (s, e))
    (h : ∀ d, (markBy img d (s, e)).toList = if d = c then mk else []) :
    sMarksOf img (tr.take (n + 1)) = upd (sMarksOf img (tr.take n)) c (sMarksOf img (tr.take n) c ++ mk) := by
  funext d
  rw [taken hn, marks_snoc, h, upd]
  split
  · rename_i hd
    rw [hd]
  · exact List.append_nil _

/-- **The step of a thread, followed by machine A**: what shows is what the lines of its context show. -/
theorem Meet.past (O : Z.Ok img os hs Q) (hG : G.Ok code decl hw ρ t W) (F : Z.Fits G)
    (M : Meet Z img G code decl hw ρ t W P a₀ tr n (n + 1) γ s w X L σ es a) (hn : tr[n]? = some (s, e)) (hf : Few s)
    (hT : Z.Turn img os hs Q s e s' γ γ' k o μ ν T T')
    (hb : ∀ j u, j ≠ k → s.threads j = some u → u.done = false → Cast.Behind img (γ j) u (L (γ j).ctx))
    (h3 : Follows G code decl hw ρ t W P w X L (γ k).ctx a sh mk st v E) (h4 : v.over = true ↔ o = .gone)
    (h5 : (γ' k).ctx = (γ k).ctx) (h6 : (γ' k).kids = (γ k).kids ++ st) (h7 : Lags (γ' k).due v (γ' k).line)
    (h8 : Reveals img os hs μ ν o (γ k).ctx sh mk) : ∃ w X L σ es a,
      Meet Z img G code decl hw ρ t W P a₀ tr (n + 1) (n + 1) γ' s' w X L σ es a ∧ Near img γ' s' L ∧ E σ := by
  obtain ⟨a1, a2⟩ := h8 hT.stepped hT.sees hT.saw (M.mem k T hT.stepped.before).2
  obtain ⟨X', σ', es', a', _, a5, a3, a4⟩ := M.turn O hG F hf hT (by rw [taken hn, exchanges_snoc, a1])
    (marks_taken hn a2) h3 h4 h5 h6
  refine ⟨_, _, _, _, _, _, a3, fun j u h hd => ?_, a5⟩
  by_cases hj : j = k
  · subst hj
    rw [h5, upd_at]
    exact .inl h7
  · cases h' : s.threads j with
    | some u' =>
      obtain ⟨b1, b2⟩ := hT.others j hj u' h'
      cases h.symm.trans b1
      rw [b2, upd, if_neg fun hc => hj (M.one j k u T h' hT.stepped.before hc)]
      exact hb j u hj h' hd
    | none =>
      obtain ⟨b1, b2⟩ := a4 j u h' h
      rw [b1]
      refine .inl ?_
      rw [b2]
      show Lags (Due.first _) _ _
      rw [Due.first]
      split <;> exact .refl

/-- **An instruction of a thread that shows something, or a call.** -/
theorem Meet.link (O : Z.Ok img os hs Q) (hG : G.Ok code decl hw ρ t W) (hO : G.Once) (hP : Far W P)
    (hpw : hw.pageWords = 512) (F : Z.Fits G)
    (M : Meet Z img G code decl hw ρ t W P a₀ tr n (n + 1) γ s w X L σ es a) (hn : tr[n]? = some (s, e)) (hf : Few s)
    (hh : Housed γ s) (hT : Z.Turn img os hs Q s e s' γ γ' k o μ ν T T')
    (hb : ∀ j u, j ≠ k → s.threads j = some u → u.done = false → Cast.Behind img (γ j) u (L (γ j).ctx))
    (hl : Lags (γ k).due (L (γ k).ctx) v) (ha : Z.Acts img Q μ ν o { γ k with line := v } (γ' k))
    (hv : v.rooms = (γ k).line.rooms) (hm : v.regs.mine = (γ k).line.regs.mine) (hK : Keyed γ B s)
    (hL : Left Z B s σ) (hB : Booking tr img os Q n B s e B' s' k o μ ν T T') : ∃ w X L σ es a,
      Meet Z img G code decl hw ρ t W P a₀ tr (n + 1) (n + 1) γ' s' w X L σ es a ∧ Near img γ' s' L ∧
        Left Z B' s' σ := by
  have old := hT.stepped.before
  have who : ∀ c, a.ref.started c = true → (L c).over = false → ∃ j u, s.threads j = some u ∧ u.done = false ∧
      (γ j).ctx = c ∧ (∀ r ∈ (L c).rooms, r ∈ (γ j).rooms) ∧ (γ j).line.regs.mine = (L c).regs.mine :=
      fun c hc ho => by
    obtain ⟨j, u, h1, rfl⟩ := M.each c hc
    have hd := (M.over j u h1).trans ho
    refine ⟨j, u, h1, hd, rfl, fun r hr => ?_, ?_⟩
    rotate_left
    · by_cases hj : j = k
      · subst hj
        exact hm.symm.trans hl.mine
      · exact (hb j u hj h1 hd).mine
    by_cases hj : j = k
    · subst hj
      have := hl.rooms r hr
      rw [hv] at this
      exact this
    · exact (hb j u hj h1 hd).rooms r hr
  obtain ⟨sh, mk, v', st, a1, a2, a3, a4, a5, a6⟩ := ha.goes (g := { γ k with line := v }) hG hO hP hpw F O.host
    M.stage (M.begun k T old)
    ((M.over k T old).symm.trans hT.runs) hl
    (fun c hc ho r hr => by
      obtain ⟨j, u, h1, h2, _, h3, _⟩ := who c hc ho
      exact (hh.room h1 h2 r (h3 r hr)).2.2)
    (fun b m hd c hc ho r hr => by
      have hd : (γ k).due = .room b m := hd
      have h4 : (γ k).rooms = v.rooms := by
        rw [Tale.rooms, hd, hv]
        rfl
      rw [hd] at hl
      obtain ⟨j, u, h1, h2, h5, h3, _⟩ := who c hc ho
      by_cases hj : j = k
      · subst hj
        rw [← h5] at hr
        exact hl.off (h4 ▸ hh.off old hT.runs) r hr
      · exact hh.across old hT.runs h1 h2 (Ne.symm hj) (b, m) (h4 ▸ hl.has) r (h3 r hr))
    (fun x j K hx hk hK hm h0 => by
      cases ha.joins hx
      obtain ⟨u, h1, h2⟩ := hT.kin j K hk
      obtain ⟨r, hr, _, _, h3, h4, _⟩ := hx.answer hT.stepped hT.sees (hT.saw nofun)
      have h5 : os.awaits 11 T.args = some j := by
        obtain ⟨c, hc, hio, _⟩ := O.host.keeps
        rw [hc.awaitsAgree, hio, ← h4]
        rfl
      have h6 := S.Ledger.step_await (hr ▸ hT.stepped.step) h5 h1
      have h7 := (M.mem j u h1).2
      rw [h2, hK, O.context x hm h0] at h7
      cases h7
      exact ⟨M.begun j u h1, (M.over j u h1).symm.trans h6⟩)
    (fun l hx hl => by
      obtain ⟨h1, h2⟩ := hB.takes hT.stepped hT.sees hx
      refine ⟨fun c hc ho _ => ?_, fun x hx' => (h2 _ fun a ha => (O.latched.keeps l a).mpr ⟨hl, ha⟩).trans
        (hL l x h1 hx').2⟩
      obtain ⟨j, u, h3, h4, _, _, h5⟩ := who c hc ho
      cases h6 : (L c).regs.mine l with
      | none => rfl
      | some r =>
        have h7 := (hK j u h3 h4 l (by rw [h5, h6]; exact nofun)).2
        cases h1.symm.trans h7)
  obtain ⟨w', X', L', σ', es', a', b1, b2, b3⟩ := M.past O hG F hn hf hT hb a1 a2 a4 a5 a3 a6
  exact ⟨w', X', L', σ', es', a', b1, b2, hL.turn O.latched hT hB b3⟩

end ByA

end Gabbro.Core.Lang.M0a.OnS
