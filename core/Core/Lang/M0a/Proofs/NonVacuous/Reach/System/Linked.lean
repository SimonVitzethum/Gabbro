module

public import Core.Lang.M0a.Proofs.NonVacuous.Single.Flow

/-
  Two programs linked by a session that allows no message, one of which sends on the link all the same: the wiring, that
  the two declare the session dually, and the system run on machine A in which the message leaves.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

/-- A header with both ends of a session without a step: messages on channel `0` as side `false`, on `1` as side
    `true`. -/
def linkHead : List DeclLine := fullHead [.session 0 7 false [], .session 1 8 true []]

/-- It sends on channel `0`. -/
def breachText : List Stmt := [.send (.num 0) (.num 0) 0 0 false none, .stop]

/-- Channel `0` of the first program is linked with channel `1` of the second. -/
def oneLink : Wiring := [⟨0, 1, 0, 0, 7, 1, 0, 8⟩]

theorem link_full : Full linkHead breachText := full_of rfl

/-- Two copies of a text. -/
abbrev pairOf (p : String) : List String := [p, p]

theorem pair_get {p : String} : ∀ {k}, k < 2 → (pairOf p).getD k "" = p
  | 0, _ | 1, _ => rfl
  | _ + 2, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 _))

theorem pair_all {P : String → Prop} {p : String} (h : P p) : ∀ q ∈ pairOf p, P q := fun _ hq => by
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h
  · exact List.mem_singleton.mp hq ▸ h

theorem link_wire {k : Nat} {x : Wire} (h : x ∈ oneLink.out k) :
    k = 0 ∧ x = ⟨0, 1, 0, 8⟩ ∨ k = 1 ∧ x = ⟨1, 0, 0, 7⟩ := by
  match k, h with
  | 0, h => exact .inl ⟨rfl, List.mem_singleton.mp h⟩
  | 1, h => exact .inr ⟨rfl, List.mem_singleton.mp h⟩
  | _ + 2, h => exact absurd h List.not_mem_nil

section link

variable {ss : List Stmt} (S : Solo linkHead ss)

include S

theorem link_near : (stage.decl (refText linkHead ss)).session 0 = some (7, false, []) := by
  unfold CodeModel.decl Decl.ofText
  dsimp only
  rw [S.lines]
  rfl

theorem link_far : (stage.decl (refText linkHead ss)).session 1 = some (8, true, []) := by
  unfold CodeModel.decl Decl.ofText
  dsimp only
  rw [S.lines]
  rfl

theorem link_public (ch : Nat) : (stage.decl (refText linkHead ss)).channelLevel ch = 0 := by
  show (channelOfText _ ch).elim 0 Prod.snd = 0
  unfold channelOfText
  rw [S.lines]
  rfl

/-- The two copies declare the session of the link dually. -/
theorem link_dual :
    DualSessions (fun k => stage.decl ((pairOf (refText linkHead ss)).getD k "")) 2 oneLink := by
  refine ⟨fun l hl => ?_, fun k x y hx hy _ => ?_, fun l hl ts h t ht => ?_, fun k k' x y hx hy h _ _ => ?_,
    fun l hl => ?_⟩
  · cases List.mem_singleton.mp hl
    exact ⟨Nat.two_pos, Nat.one_lt_two, nofun, S.inside, S.inside, [], link_near S, link_far S⟩
  · rcases link_wire hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases link_wire hy with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
      first | rfl | cases h
  · cases List.mem_singleton.mp hl
    cases (link_near S).symm.trans h
    exact absurd ht List.not_mem_nil
  · rcases link_wire hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases link_wire hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact ⟨rfl, rfl⟩ | cases h
  · cases List.mem_singleton.mp hl
    refine ⟨?_, ?_⟩
    · show (stage.decl (refText linkHead ss)).channelLevel 0 &&& _ = (stage.decl (refText linkHead ss)).channelLevel 0
      rw [link_public S, Nat.zero_and]
    · show (stage.decl (refText linkHead ss)).channelLevel 1 &&& _ = (stage.decl (refText linkHead ss)).channelLevel 1
      rw [link_public S, Nat.zero_and]

end link

/-- The first step of the text is its message. -/
theorem breach_step {h : Hw} (H : PlainHw h) (S : Solo linkHead breachText) :
    ∃ e v m, stage.step (refText linkHead breachText) h (stage.init (refText linkHead breachText)) (some e) v ∧
      deliver (oneLink.out 0) (some e) = some (1, 0, m) ∧ (∀ f : Nat → Option CEv, f 0 = some e → f 1 = none →
        linkStep ⟨0, 1, 0, 0, 7, 1, 0, 8⟩ f = [(false, 0)]) ∧ ¬ CrashLabel (some e) := by
  rw [S.init]
  refine ⟨_, _, _, S.act H rfl rfl rfl rfl (.send 0 0 0 0 false none), rfl, fun f h0 h1 => ?_, ?_⟩
  · unfold linkStep
    dsimp only
    rw [h0, h1]
    rfl
  · rintro (h | h) <;> cases h

/-- **Two linked programs whose session breaks**: they declare it dually, one is refused, and it sends where the session
    has no step. -/
theorem open_linkA : ∃ (ps : List String) (hs : Nat → Hw) (w : Wiring), (∃ p ∈ ps, ¬ stage.accepts p) ∧
    (∀ p ∈ ps, WellFormedText p ∧ Selects stage p) ∧ (∀ k, k < ps.length → stage.rowsHold (ps.getD k "") (hs k)) ∧
    (∀ k, k < ps.length → (hs k).faults = false) ∧ DualSessions (fun k => stage.decl (ps.getD k "")) ps.length w ∧
    ¬ SystemKept (fun k => stage.code (ps.getD k "")) (fun k => stage.decl (ps.getD k "")) hs ps.length w
      (fun k => stage.init (ps.getD k "")) := by
  have F := link_full
  have R := F.refused false
  refine ⟨pairOf (refText linkHead breachText), fun _ => refHw (refText linkHead breachText) false, oneLink,
    ⟨_, .head _, R.1⟩, pair_all ⟨R.2.1, R.2.2.1⟩, fun k hk => by rw [pair_get hk]; exact R.2.2.2.1, fun _ _ => rfl,
    link_dual F.solo, fun h => ?_⟩
  obtain ⟨e, v, m, h1, h2, h3, h4⟩ := breach_step (refHw_steady (refText linkHead breachText) false) F.solo
  let u₀ : Nat → CSys := fun k => stage.init ((pairOf (refText linkHead breachText)).getD k "")
  have h5 := (h (fun t => if t = 0 then (u₀, []) else (upd u₀ 0 v, [] ++ [(0, 1, 0, m)]))
    (fun t => if t = 0 then only 0 (some e) else fun _ => none) rfl fun t => by
      match t with
      | 0 => exact .sendIns Nat.two_pos Nat.one_lt_two h1 h2
      | _ + 1 => exact .wait).2.1 _ (.head _) rfl rfl 7 [] (fun _ => 0) 1 (link_near F.solo)
    (.fresh (fun _ => ⟨Nat.zero_le _, .inl rfl⟩) fun _ _ _ _ _ =>
      ⟨fun h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.not_lt_zero _)⟩) fun d s _ hs => ?_
  · unfold linkStretch at h5
    rw [show List.range 1 = [0] from rfl, List.flatMap_singleton, h3 _ rfl rfl] at h5
    cases h5
  · cases Nat.lt_one_iff.mp hs
    match d with
    | false => exact h4
    | true => rintro (h | h) <;> cases h

end Gabbro.Core.Lang.M0a
