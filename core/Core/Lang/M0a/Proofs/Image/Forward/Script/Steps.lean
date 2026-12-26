module

public import Core.Lang.M0a.Proofs.Image.Forward.Script.Said
public import Core.Lang.M0a.Proofs.Image.Regions.Spoken

/-
  An instruction of one context is one of the script (`Runs.did`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Script

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal Forward

variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {r : Ref.Run}
  {w u v : CSys} {X Y : Ctx → List Exchange} {Z : Posture} {c d : Ctx} {i : Instr} {x : Option Step} {e : Option CEv}
  {cr : Bool} {R V : Regs} {a : Atom} {k : KCode} {K : List KCode} {ev : List Exchange}

/-- The exchanges of a line fit to where the others are. -/
theorem free_of (h1 : ∀ l w, ev = [.lock l w] → (∀ d, d ≠ c → Z.live d = true → (Z.lines d).over = false →
      (Z.lines d).regs.mine l = none) ∧ ∀ v ∈ w, Z.left l = some v)
    (h2 : ∀ d, ev = [.wait d] → Z.live d = true ∧ (Z.lines d).over = true)
    (h3 : ∀ d, ev = [.start d true] → Z.live d = false) : Z.Free c ev := by
  unfold Posture.Free
  split
  · exact h1 _ _ rfl
  · exact h2 _ rfl
  · exact h3 _ rfl
  · trivial

theorem silent_shown {s : State} {l l' : Ctl} {n : Nat} {tl : List (Ctx × Nat)} (hq : Silent i)
    (h : Exec hw s d l n tl i x l') : shown s l x i d = [] := by
  cases h <;> first | rfl | exact hq.elim

/-- A look finds nothing where no answer to its question came. -/
theorem Runs.unseen (A : Able G code decl hw ρ t W) (h : Runs G code decl hw ρ t W r w X Y Z u)
    (hs : u.ref.started d = true) {n p : Nat} (hl : Strolls (Z.lines d) (bare R (.atom (.take n p) k) K)) :
    shownAnswer u.ref d (R.num p) = none := by
  have h1 := (A.once d (h.member hs) (h.spot hs hl)).2
  have h2 : newestReceived u.ref d (R.num p) = none := by
    unfold newestReceived
    rw [List.filter_eq_nil_iff.mpr fun g hg he => ?_]
    · rfl
    · obtain ⟨h3, h4⟩ := decide_eq_true_iff.mp he
      have := h.took g hg
      rw [h3, h4] at this
      exact h1 this
  exact (shown_missing h2).trans h2

/-- The write handle of the place a context hands on. -/
theorem line_handle {M : Nat} (h : Line code decl hw ρ t W (bare R (.atom a k) K) u d .many M) (hb : ¬ a.Breaks R) :
    ∀ l g, ((∃ on, a = .more (.share l g) on) ∨ ∃ on, a = .more (.grant l g) on) →
      ((u.ctl d).cap (ρ l)).write = true := by
  obtain ⟨_, hl, S, N, hcar, _, hsame, _⟩ := h
  have key : ∀ l, R.key l = true → ((u.ctl d).cap (ρ l)).write = true := fun l hk =>
    ((hcar.locks rfl).key l (by rw [hsame.key]; exact hk)).2.2.1
  rintro l g (⟨on, rfl⟩ | ⟨on, rfl⟩)
  · exact key l (Bool.not_eq_false _ ▸ hb)
  · exact key l (Bool.not_eq_false _ ▸ (not_or.mp hb).1)

/-- A context that is waited for is over in the script. -/
theorem Runs.over (A : Able G code decl hw ρ t W) (h : Runs G code decl hw ρ t W r w X Y Z u)
    (hs : u.ref.started c = true) (he : u.ref.ended c = true) : (Z.lines c).over = true := by
  by_cases hg : G.AtGate X c
  · obtain ⟨see, hc⟩ := h.crew
    rw [((hc.idle c (.inr hg)).2 (hc.member c hs)).1.ended] at he
    cases he
  · exact (h.here c hs hg).ended.symm.trans he

/-- The exchanges of a line fit to where the others are. -/
theorem Runs.free (A : Able G code decl hw ρ t W) (h : Runs G code decl hw ρ t W r w X Y Z u)
    (hd : Forward.Did code hw u i x e v d) (hx : ¬ Waits x) (hs : u.ref.started d = true) {m : Mid}
    (hev : shown u.ref (u.ctl d) x i d = ev)
    (hl : ∀ l w, ev = [.lock l w] → u.ref.locks l = none ∧ ∀ v ∈ w, Z.left l = some v) :
    ({ Z with lines := upd Z.lines d m } : Posture).Free d ev := by
  obtain ⟨see, hc⟩ := h.crew
  have ha := hd.acts' hx
  rw [hev] at ha
  obtain ⟨_, _, g3, g4, _⟩ := hc.act A.ok.ok A.ok.calm hs hd.ended hd.instr ha
  refine free_of (fun l w he => ⟨fun c hcd hv ho => ?_, (hl l w he).2⟩) (fun c he => ?_) fun c he => ?_
  · have hu : upd Z.lines d m c = Z.lines c := if_neg hcd
    show (upd Z.lines d m c).regs.mine l = none
    replace ho : (upd Z.lines d m c).over = false := ho
    rw [hu] at ho ⊢
    refine Classical.byContradiction fun hn => ?_
    obtain ⟨n, h1⟩ := h.holds c l ((h.live c).symm.trans hv) hn ho
    rw [(hl l w he).1] at h1
    cases h1
  · obtain ⟨h1, h2⟩ := g4 c (by rw [he]; exact .head _)
    have hcd : c ≠ d := fun hcd => by rw [hcd, hd.ended] at h2; cases h2
    show Z.live c = true ∧ (upd Z.lines d m c).over = true
    rw [show upd Z.lines d m c = Z.lines c from if_neg hcd]
    exact ⟨(h.live c).trans h1, h.over A h1 h2⟩
  · exact (h.live c).trans (g3 c (by rw [he]; exact .head _)).2.1

/-- **An instruction of one context** is one of the script, or lies between two of its lines. -/
theorem Runs.did (A : Able G code decl hw ρ t W) (h : Runs G code decl hw ρ t W r w X Y Z u)
    (hS : Said G decl cr r Z) (hd : Forward.Did code hw u i x e v d) (hx : ¬ Waits x) (hs : u.ref.started d = true)
    (hctl : ∀ c, c ≠ d → v.ctl c = u.ctl c) :
    ∃ X' Y' Z', Runs G code decl hw ρ t W (r ++ CEv.emit e) w X' Y' Z' v ∧ Said G decl cr (r ++ CEv.emit e) Z' := by
  obtain ⟨h1, h0⟩ := h.stands A hd hx hs
  have hm := h.member hs
  have hlive := (h.live d).trans hs
  have hout := A.ok.ok.inside d hm
  obtain ⟨f, hsh⟩ := h.shows
  obtain ⟨g, tl, rd, k1, k2, b, cell, w', he⟩ := hd.acts
  have hover : (Z.lines d).over = false := h1.ended.symm.trans hd.ended
  obtain ⟨hshut, hobey⟩ := h.told d hm hover
  have tick : x = none → v.ref.locks = u.ref.locks ∧ ∃ f, (⟨f, Z.left⟩ : Shelf).Shows v.ref := fun hn => by
    rw [k2, hn]
    exact ⟨rfl, f, hsh.tick (s' := Step.apply u.ref (.tick d g rd)) rfl⟩
  have speaks : ∀ {ex mk}, Speaks decl x.toList d ex mk → Speaks decl (CEv.emit e) d ex mk := fun hp => by
    rw [he]; exact hp.act
  have grows : ∀ {ev}, ∀ q ∈ Lang.M0a.answered [] (Y d), q ∈ Lang.M0a.answered [] (Y d ++ ev) := fun q hq => by
    rw [answered_append]; exact answered_sub hq
  cases h1.acts A.ok.calm A.ok.ok.names hshut hout h.world hx hd fun _ _ _ _ _ hl =>
      (h.law A hs hl).1 with
  | @quiet S k K g1 g2 g3 g4 g5 =>
    have hev := silent_shown g2 k1
    have h2 := h.turn (m := bare S k K) (y := Y d) (L := Z.left) A hd hx hs hctl hev (fun hg => absurd hev (h0 hg))
      (.going rfl g5 (by rw [List.append_nil]; exact g3)) (fun _ => ⟨hshut.strolls g4, g4.told rfl hobey⟩) (fun _ => id)
      (tick g1).2 fun l hl _ => by rw [(tick g1).1]; exact h.holds d l hs (by rw [← g4.mine]; exact hl) hover
    refine ⟨_, _, _, h2, ?_⟩
    show Said G decl cr _ (Z.next d [] (bare S k K))
    rw [next_nil]
    refine (hS.stroll hlive g4).rest fun c => ?_
    have := speaks (ex := []) (mk := []) (by rw [g1]; exact .of .nil)
    exact ⟨this.ex, fun c' hc' => by rw [this.marks c' hc', ite_self, ite_self]⟩
  | @line R V a k K g1 g2 g3 g4 g5 g6 g7 g8 =>
    subst g1
    have hL := h.law A hs g4
    have hleft := line_left A.ok.calm g5 hL.1 (hd.acts' hx) g6 hsh
    have h2 := h.turn (m := bare V k K) (y := Y d ++ shown u.ref (u.ctl d) x (a.instr ρ) d)
      (L := leaves Z.left (shown u.ref (u.ctl d) x (a.instr ρ) d)) A hd hx hs hctl rfl h0
      (.going rfl (.here g8) (by rw [g2])) (fun _ => ⟨(hshut.strolls g4).act g3, (g4.told rfl hobey).act g6⟩) grows
      hleft.2 fun l hl _ => by
        obtain ⟨_, _, S, N, hcar, _, hsame, _⟩ := g8
        obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hl
        exact ⟨n, ((hcar.locks rfl).mine l n).mpr ((congrFun hsame.mine l).trans hn)⟩
    refine ⟨_, _, _, h2, ?_⟩
    refine hS.does hlive g4 g3 hL g6 (h.free A hd hx hs rfl hleft.1) (speaks ?_)
    by_cases ht : ∃ m p, a = .take m p
    · obtain ⟨n, p, rfl⟩ := ht
      have h3 := h.unseen A hs g4
      have h4 := g7 p (.head _)
      revert g6
      generalize v.ctl d = l at k1
      cases k1
      show (Atom.take n p).Does R [.look ((u.ctl d).reg (ρ p)) ((shownAnswer u.ref d ((u.ctl d).reg (ρ p))).map
        Msg.payload)] V → Speaks decl [] d (saidBy d [.look ((u.ctl d).reg (ρ p)) ((shownAnswer u.ref d
          ((u.ctl d).reg (ρ p))).map Msg.payload)]) []
      rw [h4, h3]
      exact fun _ => .of .nil
    · exact line_speaks k1 hx A.ok.calm.zeroes g7 g6 rfl (fun m p h => ht ⟨m, p, h⟩) (line_handle g5 hL.1.1.1)
  | @stop R k K g1 g2 g3 g6 g4 g5 =>
    subst g1
    have hL := h.law A hs g3
    have h2 := h.turn (m := bare R k K true) (y := Y d) (L := Z.left) A hd hx hs hctl g4 (fun hg => absurd g4 (h0 hg))
      (.over g5 rfl (by rw [List.append_nil]; exact g2)) nofun (fun _ => id) ?_ nofun
    · refine ⟨_, _, _, h2, ?_⟩
      refine (hS.stop hlive g3 hL).rest fun c => ?_
      have := speaks (ex := []) (mk := []) (by
        generalize v.ctl d = l at k1
        cases k1
        exact .of (.plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl))
      exact ⟨this.ex, fun c' hc' => by rw [this.marks c' hc', ite_self, ite_self]⟩
    · exact line_stop A.ok.calm g6 hL.1 (hd.acts' hx) g4 hsh
  | @took R k K q z g1 g2 g3 g4 g5 =>
    have h2 := h.turn (m := Z.lines d) (y := Y d) (L := Z.left) A hd hx hs hctl g3 (fun _ => nofun)
      (.going g1 (.here g4) (by rw [← g3]; exact g5)) (fun _ => ⟨hshut, hobey⟩) (fun _ => id)
      (tick g2).2 fun l hl _ => by rw [(tick g2).1]; exact h.holds d l hs hl hover
    refine ⟨_, _, _, h2, ?_⟩
    show Said G decl cr _ (Z.next d [.look q (some z)] (Z.lines d))
    rw [next_same Z d rfl fun _ => rfl]
    refine hS.rest fun c => ?_
    have := speaks (ex := []) (mk := []) (by rw [g2]; exact .of .nil)
    exact ⟨this.ex, fun c' hc' => by rw [this.marks c' hc', ite_self, ite_self]⟩

end Gabbro.Core.Lang.M0a.OnS.Script
