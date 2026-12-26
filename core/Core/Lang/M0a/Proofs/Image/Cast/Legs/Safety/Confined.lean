module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Safety.Private
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Safety.Runs
public import Core.Lang.M0a.Proofs.Image.Run.Step

/-
  **Confinement on machine S for a text that starts contexts** (`Cast.confined`): what a context gives is the place of a
  lock, live and held with the right to write, and it gives it to a context that runs. No call grants a window, and
  none stops a thread.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S (LiveAt HoldsWith)
open Gabbro.Core.S.Ledger (How Sites Sight Book Annals)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {a b d i j k n : Nat} {r : Nat}
  {s s' : S.SState} {t t' : S.Thread} {δ γ' : Nat → Tale} {o : How} {μ ν : Sight} {args : List Nat}
  {ps : List S.Pending} {keep w : Bool} {tr : S.STrace} {needs : Nat → List Nat} {ls : List (Nat × Nat × Nat)}

/-- No thread stops another, and none grants a window. -/
theorem Cast.Turn.meek (O : Z.Ok img os hw Q)
    (h : Z.Turn img os hw Q s (.call j n args r ps) s' δ γ' k o μ ν t t') : img.io.stops n = false ∧
      img.io.grants n args = none := by
  obtain ⟨_, h1, _, h3⟩ := h.called
  have key : n ≠ 8 ∧ n ≠ 6 := by
    rcases h.tale with ⟨v, hv, ha⟩ | ⟨h7, _⟩
    · generalize ({ δ k with line := v } : Tale) = g at ha
      generalize γ' k = g' at ha
      cases ha with
      | held h1 | drop h1 | given h1 | enter h1 | leave h1 | lent h1 | noted h1 | lock _ h1 | unlock _ h1 =>
        exact absurd h3 h1.code
      | map h4 | noRoom h4 | asked h4 | denied h4 | unmap h4 | send h4 | look h4 | miss h4 | wait h4
        | intr h4 | exit h4 | joined _ _ _ h4
        | started _ _ _ h4 | refused _ _ _ h4 => cases h1.symm.trans h4.num; decide
    · exact absurd h3 h7.1.2
  rw [O.host.io]
  exact ⟨decide_eq_false key.1, if_neg key.2⟩

section run

variable {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState} (O : Z.Ok img os hw Q) (R : Z.Orders needs)
  (P : Z.Plots ls) (N : Z.Racked) (G : Z.Gives) (hap : S.Ledger.Apart os) (h0 : Z.entry 0 = 0)
  (hz : img.decl.ctxOf (0, 0) = some 0) (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V)
  (hp : ∀ i b, tr.op img i ≠ some (.protect b)) (hw' : ∀ i d, tr.op img i ≠ some (.switchDomain d))
  (hE : S.LockExclusive tr img)

include O R P N G hap h0 hz h hp hw' hE

/-- **What a give gives** is a live region its thread holds with the right to write, and it goes to a context of the
    image that runs. -/
theorem Cast.giving (hk : tr.thread i = some k) (hop : tr.op img i = some (.give d b keep w)) :
    HoldsWith tr img k b i true ∧ (∃ c s l, S.Allocates tr img c b s l ∧ LiveAt tr img c i) ∧
      Z.mem d ∧ ∃ j u, (V i).threads j = some u ∧ u.done = false ∧ img.decl.ctxOf u.entry = some d := by
  have hi := S.Ledger.op_lt hop
  obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[i]? = some q := ⟨_, List.getElem?_eq_getElem hi⟩
  obtain ⟨rfl, k', o, μ, ν, t, t', _, T, hc, _⟩ := Cast.at_turn O R h hq (op_how hq hop)
  cases hk.symm.trans (thread_how hq T.stepped.how)
  obtain ⟨x, L⟩ := Cast.logged O R h G N i (Nat.le_of_lt hi) k t T.stepped.before
  have small : ∀ {l}, l ∈ Z.locks → S.word (8 * Z.latch (.cell l)) = 8 * (Z.seat l).1 := fun {l} h1 =>
    Nat.mod_eq_of_lt (O.latched.under (.cell l) h1).2.2
  have named : ∀ {j u c}, (V i).threads j = some u → (γ i j).ctx = c → img.decl.ctxOf u.entry = some c :=
    fun {j u c} h1 h2 => by
      rw [Cast.entries h h0 i (Nat.le_of_lt hi) j u h1, h2]
      by_cases h3 : c = 0
      · subst h3
        rw [h0]
        exact hz
      · exact O.context _ (h2 ▸ (Cast.pointed O R h i (Nat.le_of_lt hi) j u h1).1) h3
  obtain ⟨y, l, a1, rfl, ⟨a2, a3, a4, a5, _, a6⟩ | ⟨a2, rfl, a4, a5, v, z, a6⟩⟩ :=
    T.gives O G N hc hq L.tells L.keyed hop
  · obtain ⟨_, b1, b2⟩ := Cast.lead h i (Nat.le_of_lt hi)
    cases (Cast.fates O R P N hap h i (Nat.le_of_lt hi)).1.one b1 T.stepped.before (b2.trans a2.symm)
    obtain ⟨m, b3, b4, b5⟩ := Cast.own_region O R P N G hap h hp hw' hk T.stepped.before T.runs a6
    obtain ⟨j, u, b6, b7, b8⟩ := Cast.receiver O R P N G hap h hE (Nat.le_of_lt hi) L a1 a5 a4
    rw [small (G.seat a3 l a4).1]
    exact ⟨b5, ⟨m, _, _, b3.alloc, b4⟩, a3, j, u, b6, b7, named b6 b8⟩
  · obtain ⟨z', b1⟩ := gate_first a1 a6
    obtain ⟨m, b3, b4, b5⟩ := Cast.lent_region O R P N G hap h0 hz h hp hw' hE hk T.stepped.before T.runs a2 L a4
      (fun h9 => a5 (List.mem_append_left _ h9)) b1
    obtain ⟨u, b6, b7⟩ := Cast.maker_runs O R P N hap h b3 (Nat.le_of_lt hi)
    obtain ⟨_, b8, b9⟩ := Cast.lead h i (Nat.le_of_lt hi)
    rw [small (G.seat hc l a4).1]
    exact ⟨b5, ⟨m, _, _, b3.alloc, b4⟩, O.main, 0, u, b6, b7, named b6 b9⟩

omit P N G hap h0 hz hp hw' hE in
/-- No call of a run stops a thread or grants a window. -/
theorem Cast.meek (hq : tr[i]? = some (s, .call k n args r ps)) : img.io.stops n = false ∧
    img.io.grants n args = none :=
  let ⟨_, _, _, _, _, _, _, _, T, _⟩ := Cast.at_turn O R h hq nofun
  T.meek O

/-- **Confinement.** No context of today's text shares memory with a party outside (`hout`). -/
theorem Cast.confined (hdur : img.decl.durable = none) (hv : ∀ i b, tr.op img i ≠ some (.revoke b))
    (hout : ∀ c, Z.mem c → img.decl.outside c = false ∧ img.decl.device c = false) : S.Confined tr img hw := by
  refine ⟨Cast.privateKept O R P N hap h G hdur hp hv, fun i k q b keep w hk hop => ?_,
    fun i s k n args r ps _ _ _ _ hq hg => (nomatch (Cast.meek O R h hq).2.symm.trans hg), fun _ _ _ _ h1 => ?_,
    fun i k q b keep w hk hop _ _ => ?_, fun i j h1 => ?_⟩
  · obtain ⟨h1, h2, h3, _⟩ := Cast.giving O R P N G hap h0 hz h hp hw' hE hk hop
    obtain ⟨h4, h5⟩ := hout q h3
    exact ⟨holds_less h1 w, h2, fun h6 =>
      (h6.elim (fun h7 => nomatch h4.symm.trans h7) fun h7 => nomatch h5.symm.trans h7)⟩
  · obtain ⟨g, s, k, n, args, r, ps, _, h2, h3⟩ := window_call h1
    rw [(Cast.meek O R h h2).2] at h3
    cases h3
  · obtain ⟨_, _, _, j, u, h3, h4, h5⟩ := Cast.giving O R P N G hap h0 hz h hp hw' hE hk hop
    have hi := S.Ledger.op_lt hop
    obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[i]? = some q := ⟨_, List.getElem?_eq_getElem hi⟩
    obtain ⟨rfl, _⟩ := h.passed i hi _ _ hq
    exact ⟨_, e, j, u, hq, h3, h4, h5⟩
  · obtain ⟨_, _, n, _, _, _, _, h2, h3, _⟩ := h1
    cases (Cast.meek O R h h2).1.symm.trans h3

end run

end Gabbro.Core.Lang.M0a.OnS
