module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Safety.Held

/-
  **The private memory of a context stays its own** (`Cast.privateKept`): only its first mark makes it and only its last
  one ends it, and no other mark speaks of it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S (PrivateAt)
open Gabbro.Core.S.Ledger (How Sites Sight Book Annals)

/-- Private memory of a context begins at byte `b`. -/
def Cast.Own (Z : Cast) (b : Nat) : Prop := ∃ c, Z.mem c ∧ (Z.img c).marked ≠ 0 ∧ b = 8 * (Z.img c).base

/-- What the operation says of private memory: it makes it as such, ends it as such, or speaks of other memory. -/
def Cast.Seals (Z : Cast) : S.SOpV → Prop
  | .alloc b _ _ kind _ _ => Z.Own b ↔ kind = S.privateKind
  | .finishPrivate b => Z.Own b
  | .finishRegion b _ => ¬ Z.Own b
  | _ => True

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {a b i l n : Nat} {g g' : Tale} {o : How}
  {μ ν : Sight} {tr : S.STrace} {needs : Nat → List Nat} {ls : List (Nat × Nat × Nat)} {op : S.SOp} {q : S.SOpV}

/-- No place of a lock is private memory. -/
theorem Cast.Plots.not_own (P : Z.Plots ls) (hl : l ∈ Z.locks) : ¬ Z.Own (8 * Z.latch (.cell l)) :=
  fun ⟨c, h1, _, h2⟩ => Nat.lt_irrefl _ (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) h2 ▸ P.first (.cell l) hl c h1)

/-- No room is private memory. -/
theorem Cast.Plots.not_room (P : Z.Plots ls) (h : Z.top ≤ b) : ¬ Z.Own (8 * b) := fun ⟨c, h1, h2, h3⟩ => by
  cases Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) h3
  exact Nat.not_lt_of_le (Nat.le_trans (P.under c h1) h) (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero h2))

theorem Cast.Acts.seals (L : Z.Latched Q) (P : Z.Plots ls) (E : Z.Settled g) (ha : Z.Acts img Q μ ν o g g')
    (h : img.ann μ.t.rip = some op) : Z.Seals (op.read μ.t) := by
  have plain : (0 = S.privateKind) → False := by decide
  cases ha with
  | held d1 | lent d1 | lock _ d1 | unlock _ d1 | joined _ _ _ d1 => cases h.symm.trans d1.ann; trivial
  | drop d1 d2 d3 =>
    cases h.symm.trans d1.ann
    show ¬ Z.Own (μ.t.reg _)
    rw [d2]
    exact P.not_room (E.high _ d3)
  | given d1 d2 =>
    cases h.symm.trans d1.ann
    show Z.Own (μ.t.reg _) ↔ _
    rw [d2]
    have h3 := E.high (_, _) (by
      obtain ⟨T, h1⟩ := E.due _ _ rfl
      show _ ∈ Mid.rooms _
      rw [h1]
      exact List.mem_cons_self)
    exact ⟨fun h2 => (P.not_room h3 h2).elim, fun h2 => (plain h2).elim⟩
  | @enter c J u r l d1 d2 _ d3 =>
    cases h.symm.trans d1.ann
    exact ⟨fun _ => rfl, fun _ => ⟨c, E.mem, d3, d2⟩⟩
  | @leave c J u r d1 d2 d3 =>
    cases h.symm.trans d1.ann
    exact ⟨c, E.mem, d3, d2⟩
  | map d1 | noRoom d1 | asked d1 | denied d1 | unmap d1 | send d1 | look d1 | miss d1 | wait d1 | intr d1
    | exit d1 | started _ _ _ d1
    | refused _ _ _ d1 => cases h.symm.trans d1.ann
  | noted d1 d2 d3 =>
    cases h.symm.trans d1.ann
    cases d3 with
    | free e1 _ e2 =>
      obtain ⟨e3, rfl⟩ := L.cells _ E.mem _ _ e1
      rw [d2] at e2
      show ¬ Z.Own (μ.t.reg _)
      rw [e2]
      exact P.not_own e3
    | more _ hx =>
      cases hx with
      | place e1 e2 =>
        obtain ⟨e3, rfl⟩ := L.cells _ E.mem _ _ e1
        rw [d2] at e2
        show Z.Own (μ.t.reg _) ↔ _
        rw [e2]
        exact ⟨fun h2 => (P.not_own e3 h2).elim, fun h2 => (plain h2).elim⟩
      | _ => trivial

section run

variable {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState} (O : Z.Ok img os hw Q) (R : Z.Orders needs)
  (P : Z.Plots ls) (N : Z.Racked) (hap : S.Ledger.Apart os)
  (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V)

include O R P N hap h

/-- What each mark of a run says of private memory. -/
theorem Cast.seals (hop : tr.op img i = some q) : Z.Seals q := by
  have hi := S.Ledger.op_lt hop
  obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[i]? = some q := ⟨_, List.getElem?_eq_getElem hi⟩
  obtain ⟨rfl, k, o, μ, ν, t, t', _, T, _, _⟩ := Cast.at_turn O R h hq (op_how hq hop)
  have E := (Cast.fates O R P N hap h i (Nat.le_of_lt hi)).1
  rw [S.Ledger.op_read hq T.stepped.step T.stepped.before T.stepped.how] at hop
  obtain ⟨op, h1, h2⟩ := Option.map_eq_some_iff.mp hop
  have hr : μ.t.rip = t.rip := by rw [T.sees]; rfl
  have h3 : op.read μ.t = q := by rw [← h2, T.sees]; cases op <;> rfl
  rw [← hr] at h1
  rcases T.tale with ⟨v, hv, ha⟩ | ⟨h4, _⟩
  · exact h3 ▸ ha.seals O.latched P (E.settled T.stepped.before T.runs hv) h1
  · cases h4.1.1.symm.trans h1

/-- **Private memory stays its own.** -/
theorem Cast.privateKept (G : Z.Gives) (hdur : img.decl.durable = none)
    (hp : ∀ i b, tr.op img i ≠ some (.protect b)) (hv : ∀ i b, tr.op img i ≠ some (.revoke b)) :
    S.PrivateKept tr img := by
  have own : ∀ {c b i}, PrivateAt tr img c b i → Z.Own b := fun ⟨⟨_, _, _, _, h1⟩, _⟩ =>
    (Cast.seals O R P N hap h h1 : Z.Own _ ↔ _).mpr rfl
  refine ⟨fun _ _ _ _ _ _ _ _ _ h1 => (nomatch hdur.symm.trans h1), fun i b h1 => ?_, fun i c b h1 =>
    ⟨fun d keep w h2 => ?_, hp _ _, hv _ _, fun r h2 => (Cast.seals O R P N hap h h2 : ¬ Z.Own _) (own h1)⟩⟩
  · have hi := S.Ledger.op_lt h1
    obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[i]? = some q := ⟨_, List.getElem?_eq_getElem hi⟩
    obtain ⟨rfl, k, o, μ, ν, t, t', _, T, _, ht⟩ := Cast.at_turn O R h hq (op_how hq h1)
    obtain ⟨_, r, rfl, h2, _⟩ := T.finishes O.latched P O.main N
      (Cast.fates O R P N hap h i (Nat.le_of_lt hi)).1 ht hq (.inr (.inr h1))
    obtain ⟨m, M⟩ := Cast.opened O R P N hap h i (Nat.le_of_lt hi) k t r T.stepped.before T.runs h2
    obtain ⟨kind, p, ly, h3⟩ := M.alloc
    cases (Cast.seals O R P N hap h h3 : Z.Own _ ↔ _).mp (Cast.seals O R P N hap h h1)
    exact ⟨m, ⟨_, _, _, _, h3⟩, M.lt, fun c a l h4 h5 => M.last c a l h4 h5⟩
  · have hi := S.Ledger.op_lt h2
    obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[i]? = some q := ⟨_, List.getElem?_eq_getElem hi⟩
    obtain ⟨rfl, k, o, μ, ν, t, t', _, T, hc, _⟩ := Cast.at_turn O R h hq (op_how hq h2)
    obtain ⟨_, L⟩ := Cast.logged O R h G N i (Nat.le_of_lt hi) k t T.stepped.before
    obtain ⟨_, l, _, rfl, h3⟩ := T.gives O G N hc hq L.tells L.keyed h2
    have h4 : l ∈ Z.locks := h3.elim (fun h3 => (G.seat h3.2.1 l h3.2.2.1).1) fun h3 => (G.seat hc l h3.2.2.1).1
    rw [show S.word (8 * Z.latch (.cell l)) = 8 * Z.latch (.cell l) from
      Nat.mod_eq_of_lt (O.latched.under (.cell l) h4).2.2] at h1
    exact P.not_own h4 (own h1)

end run

end Gabbro.Core.Lang.M0a.OnS
