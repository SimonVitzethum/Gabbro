module

public import Core.Lang.M0a.Proofs.Image.Forward.Script.Steps
public import Core.Lang.M0a.Proofs.Image.Cast.OnA.Turns

/-
  An event that is no instruction leaves the script where it is (`Runs.still`), or an answer arrives and the script
  looks at it (`Runs.hears`); and a start of the program, from its first run on and after a crash (`Runs.begin`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Script

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal Forward

variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {r r' : Ref.Run}
  {w u v : CSys} {X Y : Ctx → List Exchange} {Z : Posture} {c d : Ctx} {e : Option CEv} {cr : Bool} {m : Mid}
  {y : List Exchange}

/-- Every context rests, and the script goes on with looks of context `d` at most. -/
theorem Runs.goes (A : Able G code decl hw ρ t W) (h : Runs G code decl hw ρ t W r w X Y Z u) (hr : Rests decl hw u v)
    (h1 : u.ref.started d = true → ¬ G.AtGate X d → Where code decl hw ρ t W (G.room d) (r ++ r') d m (X d) y v)
    (h2 : u.ref.started d = false ∨ G.AtGate X d → m = firstOf G d ∧ y = [])
    (h3 : d ∈ G.crew → m.over = false → Shut m ∧ Obeys (Spot (.begin (G.gifts d)) (G.tree d)) m.rest y m.regs m.now)
    (h4 : ∀ p ∈ v.ref.received, p.2.qid ∈ Lang.M0a.answered [] (upd Y d y p.1))
    (h5 : ∀ c q, c ≠ d → shownAnswer v.ref c q = shownAnswer u.ref c q)
    (h6 : ∀ c q, c ≠ d → Opened c q r = false → Opened c q (r ++ r') = false)
    (h7 : ∀ c q, Step.ask c q ∉ r') (h8 : m.regs.mine = (Z.lines d).regs.mine) (h9 : m.over = (Z.lines d).over) :
    Runs G code decl hw ρ t W (r ++ r') w X (upd Y d y) { Z with lines := upd Z.lines d m } v := by
  obtain ⟨see, hc⟩ := h.crew
  have hG := A.ok.ok
  have firm : ∀ c, decl.outside c = false → Firm u.ref v.ref c := fun c hx => (hr.near c .many hx hc.world).firm
  have hX : ∀ {α : Type} {f : Ctx → α} {z : α} {c}, c ≠ d → upd f d z c = f c := fun hcd => if_neg hcd
  refine ⟨⟨see, hc.rest hG A.ok.calm hr.near hr.pc hr.started hr.askedBy hr.places⟩, fun c hv => ?_, fun c hv hg => ?_,
    fun c => (h.live c).trans (by rw [hr.started]), fun c hm ho => ?_, h4, fun c q hq => ?_, fun c q => ?_, ?_,
    fun c l hv hl ho => ?_⟩
  · rw [hr.started] at hv
    show upd Z.lines d m c = _ ∧ _
    by_cases hcd : c = d
    · subst hcd
      simp only [upd, if_true]
      exact h2 hv
    · rw [hX hcd, hX hcd]
      exact h.first c hv
  · rw [hr.started] at hv
    show Where code decl hw ρ t W _ _ _ (upd Z.lines d m c) _ _ _
    by_cases hcd : c = d
    · subst hcd
      simp only [upd, if_true]
      exact h1 hv hg
    · rw [hX hcd, hX hcd]
      exact (h.here c hv hg).near hG.names (hr.near c .many (hG.inside c (hc.member c hv)) hc.world) (hr.pc c)
        (fun q => h5 c q hcd) fun q => h6 c q hcd
  · replace ho : (upd Z.lines d m c).over = false := ho
    show Shut (upd Z.lines d m c) ∧ Obeys _ (upd Z.lines d m c).rest _ (upd Z.lines d m c).regs (upd Z.lines d m c).now
    by_cases hcd : c = d
    · subst hcd
      simp only [upd, if_true] at ho ⊢
      exact h3 hm ho
    · rw [hX hcd] at ho ⊢
      rw [hX hcd]
      exact h.told c hm ho
  · rw [Opened, List.foldl_append] at hq
    exact h.opened c q (open_keep h7 hq)
  · rw [hr.askedBy]
    exact h.asked c q
  · obtain ⟨f, hs⟩ := h.shows
    exact ⟨f, hs.rest h.world (hr.near 0 .many (hG.inside 0 hG.main) hc.world).world firm hr.places⟩
  · rw [hr.started] at hv
    have hz : (Z.lines c).regs.mine l ≠ none ∧ (Z.lines c).over = false := by
      replace hl : (upd Z.lines d m c).regs.mine l ≠ none := hl
      replace ho : (upd Z.lines d m c).over = false := ho
      by_cases hcd : c = d
      · subst hcd
        simp only [upd, if_true] at hl ho
        exact ⟨by rw [← h8]; exact hl, by rw [← h9]; exact ho⟩
      · rw [hX hcd] at hl ho
        exact ⟨hl, ho⟩
    obtain ⟨n, hn⟩ := h.holds c l hv hz.1 hz.2
    exact ⟨n, ((firm c (hG.inside c (hc.member c hv))).locks l n).mpr hn⟩

/-- An event no context notices. -/
theorem Runs.still (A : Able G code decl hw ρ t W) (h : Runs G code decl hw ρ t W r w X Y Z u)
    (hr : Rests decl hw u v) (h1 : v.ref.received = u.ref.received) (h2 : ∀ c q, Step.ask c q ∉ r') :
    Runs G code decl hw ρ t W (r ++ r') w X Y Z v := by
  have hq : ∀ c q, shownAnswer v.ref c q = shownAnswer u.ref c q := fun c q => shown_congr h1 hr.askedBy
  have := h.goes A hr (d := 0) (m := Z.lines 0) (y := Y 0) (r' := r') (fun h3 h4 => (h.here 0 h3 h4).near A.ok.ok.names
    (hr.near 0 .many (A.ok.ok.inside 0 A.ok.ok.main) h.world) (hr.pc 0) (hq 0) fun q hq => opened_shut hq h2)
    (h.first 0) (h.told 0) (by rw [h1, ByA.upd_same]; exact h.took) (fun c q _ => hq c q)
    (fun c q _ hq => opened_shut hq h2) h2 rfl rfl
  rwa [ByA.upd_same, ByA.upd_same] at this

/-- **An answer arrives** at the context that looks for it, and the script looks. -/
theorem Runs.hears (A : Able G code decl hw ρ t W) (h : Runs G code decl hw ρ t W r w X Y Z u)
    (hS : Said G decl cr r Z) (hr : Rests decl hw u v) {g : Msg} (h1 : g.payload < wordBound)
    (h2 : v.ref.received = u.ref.received ++ [(c, g)]) (h3 : Opened c g.qid r = true) {b q : Reg}
    (h4 : code.instr (u.ctl c).pc = some (.take b q)) (h5 : (u.ctl c).reg q = g.qid) (h6 : u.ref.ended c = false) :
    ∃ Y' Z', Runs G code decl hw ρ t W (r ++ [.recv c g]) w X Y' Z' v ∧ Said G decl cr (r ++ [.recv c g]) Z' := by
  obtain ⟨see, hc⟩ := h.crew
  have hq := h.opened c _ h3
  have hX : X c ≠ [] := fun hn => by rw [hn] at hq; cases hq
  obtain ⟨hs, hm, hnew, o, ho⟩ := hc.lined A.ok.ok A.ok.calm hX
  have hg : ¬ G.AtGate X c := fun hg => hX hg.2
  have hnone : ∀ c' q', Step.ask c' q' ∉ [Step.recv c g] := fun c' q' hx => nomatch List.mem_singleton.mp hx
  -- the question was asked once and is answered now
  have hshown : shownAnswer v.ref c g.qid = some g := by
    have g1 : ¬ openAsk v.ref c g.qid := by
      unfold openAsk
      rw [h2, hr.askedBy, List.countP_append]
      refine Nat.not_lt.mpr (Nat.le_trans (Nat.le_trans (h.asked c g.qid)
        (List.nodup_iff_count_le_one.mp (A.ok.uses c hm hnew ho).2.2 g.qid)) ?_)
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_add_left _ _)
      rw [List.countP_cons_of_pos (by rw [Bool.and_eq_true]; exact ⟨beq_self_eq_true c, beq_self_eq_true g.qid⟩)]
      rfl
    rw [shown_closed g1]
    unfold newestReceived
    rw [h2, List.filter_append, show List.filter (fun p => decide (p.1 = c ∧ p.2.qid = g.qid)) [(c, g)] =
      [(c, g)] from List.filter_cons_of_pos (decide_eq_true ⟨rfl, rfl⟩), List.getLast?_append]
    rfl
  have hw := h.here c hs hg
  obtain ⟨hshut, hobey⟩ := h.told c hm (hw.ended.symm.trans h6)
  obtain ⟨R, k, K, n, p, g1, g2, g3, g4⟩ := hw.hears A.ok.ok.names hshut
    (hr.near c .many (A.ok.ok.inside c hm) hc.world) (hr.pc c) hshown h3 h4 h5 h6
  have hL := h.law A hs g1
  have hd : (Atom.take n p).Does R [.look g.qid (some g.payload)] (R.setMsg n (some g.payload)) := by
    rw [← g2]
    exact .take fun x hx => by cases hx; exact h1
  have h7 := h.goes A hr (d := c) (m := bare (R.setMsg n (some g.payload)) k K)
    (y := Y c ++ [.look g.qid (some g.payload)]) (r' := [.recv c g]) (fun _ _ => g4)
    (fun hn => (hn.elim (fun hn => by rw [hs] at hn; cases hn) hg).elim)
    (fun _ _ => ⟨(hshut.strolls g1).act nofun, (g1.told rfl hobey).act hd⟩) (fun p hp => ?_) (fun c' q' hc' => ?_)
    (fun c' q' hc' hq' => ?_) hnone g1.mine (hw.ended.symm.trans h6).symm
  · refine ⟨_, _, h7, ?_⟩
    have h8 := hS.does (r' := [.recv c g]) ((h.live c).trans hs) g1 nofun hL hd trivial
      ⟨rfl, fun c' _ => by
        rw [show toldBy R (Atom.take n p) _ = [] from rfl, ite_self]
        show (if _ then ([] : List (Nat × Nat)) else []) ++ [] = []
        rw [ite_self]
        rfl⟩
    have h9 : Z.next c [.look g.qid (some g.payload)] (bare (R.setMsg n (some g.payload)) k K) =
        { Z with lines := upd Z.lines c (bare (R.setMsg n (some g.payload)) k K) } := next_nil Z c _
    rwa [h9] at h8
  · rw [h2] at hp
    rcases List.mem_append.mp hp with hp | hp
    · have := h.took p hp
      by_cases hcd : p.1 = c
      · rw [hcd] at this ⊢
        rw [upd, if_pos rfl, answered_append]
        exact answered_sub this
      · rw [show upd Y c _ p.1 = Y p.1 from if_neg hcd]
        exact this
    · cases List.mem_singleton.mp hp
      show g.qid ∈ Lang.M0a.answered [] (upd Y c _ c)
      rw [upd, if_pos rfl]
      exact answered_mem (List.mem_append_right _ (.head _))
  · unfold shownAnswer openAsk newestReceived
    rw [h2, hr.askedBy, List.countP_append, List.filter_append, List.countP_cons_of_neg
      (by rw [Bool.and_eq_true]; exact fun hx => hc' (beq_iff_eq.mp hx.1).symm), List.filter_cons_of_neg
      (fun hx => hc' (decide_eq_true_iff.mp hx).1.symm), List.filter_nil, List.append_nil]
    rfl
  · rw [Opened, List.foldl_append, show r.foldl _ _ = _ from hq']
    exact ite_self _

/-- The program starts: nothing is there yet. -/
theorem Runs.begin (A : Able G code decl hw ρ t W) (h1 : World decl hw.pageWords u.ref .many)
    (h2 : ∀ c, u.ref.started c = decide (c = 0)) (h3 : ∀ c ∈ G.crew, M0a.Fresh code u c [])
    (h4 : u.ref.askedBy = []) (h5 : u.ref.received = []) (h6 : ∀ l b x, ¬ LockPlace u.ref l b x)
    (h7 : ∀ l, u.ref.locks l = none) (h8 : ∀ c q, Opened c q r = false) :
    Runs G code decl hw ρ t W r u (fun _ => []) (fun _ => []) (dawnOf G) u where
  crew := ⟨_, .start h1 h2 A.ok.ok h3 h4⟩
  first _ _ := ⟨rfl, rfl⟩
  here c hs hg := by
    have hc : c = 0 := decide_eq_true_iff.mp ((h2 c).symm.trans hs)
    subst hc
    exact first_where A A.ok.ok.main (by rw [A.ok.ok.empty]; exact h3 0 A.ok.ok.main) hs h1
  live c := (h2 c).symm
  told c hm _ := by
    exact ⟨.inl (A.closes c hm), id, fun _ => trivial⟩
  took := by rw [h5]; exact nofun
  opened c q hq := by rw [h8] at hq; cases hq
  asked := by rw [h4]; exact fun _ _ => Nat.zero_le _
  shows := ⟨fun _ => none, fun l => by rw [h7]; rfl, fun l b x hp _ => (h6 l b x hp).elim⟩
  holds _ _ _ hl _ := absurd rfl hl

end Gabbro.Core.Lang.M0a.OnS.Script
