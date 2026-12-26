module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Regions.Estate

/-
  What the instructions of a thread mark of its regions (`Cast.Acts.marking`): each makes one region it had not made,
  or ends one it had, or marks none. Steps of the lines nobody sees change nothing (`Cast.Hand.hush`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.Ref (upd)
open Gabbro.Core.S.Ledger (How Sites Sight)

/-- The mark is of no region. -/
def Dull : S.SOp → Prop
  | .alloc .. | .finishRegion .. | .finishPrivate _ | .revoke _ => False
  | _ => True

/-- The tale `g` of a running thread as its estate says. -/
structure Cast.Settled (Z : Cast) (g : Tale) : Prop where
  mem : Z.mem g.ctx
  pos : ∀ r ∈ g.rooms, 0 < r.2
  off : g.rooms.Pairwise Off
  high : ∀ r ∈ g.rooms, Z.top ≤ r.1
  due : ∀ b n, g.due = .room b n → ∃ L, g.line.rooms = (b, n) :: L

/-- What the thread that sees `μ` marks of its regions on its way from the tale `g` to `g'`. -/
inductive Cast.Marking (Z : Cast) (img : S.SImage) (μ : Sight) (g g' : Tale) : Prop where
  | same : (∀ r, Z.Hand g' r ↔ Z.Hand g r) → (∀ o, img.ann μ.t.rip = some o → Dull o) → Marking Z img μ g g'
  | made {r : Nat × Nat} {a l : S.GReg} {kind p : Nat} : img.ann μ.t.rip = some (.alloc a l 0 kind p) →
      μ.t.reg a = 8 * r.1 → μ.t.reg l = 8 * r.2 → Z.Owns g r → ¬ Z.Hand g r →
      (∀ q, Z.Hand g' q ↔ q = r ∨ Z.Hand g q) → Marking Z img μ g g'
  | done {r : Nat × Nat} {a : S.GReg} : img.ann μ.t.rip = some (.finishRegion a true) ∨
      img.ann μ.t.rip = some (.finishPrivate a) → μ.t.reg a = 8 * r.1 → Z.Hand g r →
      (∀ q, Z.Hand g' q ↔ Z.Hand g q ∧ q ≠ r) → Z.Fixed g.ctx r ∨ g'.due = .gone r.1 r.2 → Marking Z img μ g g'

/-- The registers of context `0` name the same places. -/
def Cast.Alike (Z : Cast) (c : Nat) (R V : Regs) : Prop := c = 0 → ∀ a, (Z.img 0).cell a ≠ none → V.key a = R.key a

variable {Z : Cast} {img : S.SImage} {Q : Sites} {g g' : Tale} {o : How} {μ ν : Sight} {r q : Nat × Nat}
  {ls : List (Nat × Nat × Nat)} {x : List Exchange} {u v : Mid} {A : Nat → Prop} {d : Option Deed} {c : Nat}
  {J : List Nat} {e : Due}

/-- Lines that neither allocate nor free one of the registers `A` leave what they name. -/
theorem Mid.Step.keys (h : u.Step d v) (h1 : ∀ a s w m, u.now = .atom (.allocS a s w) m → ¬ A a)
    (h2 : ∀ a m, u.now = .atom (.free a) m → ¬ A a) (a : Nat) (ha : A a) : v.regs.key a = u.regs.key a := by
  cases h with
  | @noRoom R _ _ b =>
    have h3 : a ≠ b := fun he => h1 _ _ _ _ rfl (he ▸ ha)
    exact key_else (R := R) (ws := none) h3
  | @drop R _ _ b =>
    have h3 : a ≠ b := fun he => h2 _ _ rfl (he ▸ ha)
    exact key_else (R := R) (ws := none) h3
  | _ => rfl

theorem Cast.Racked.alike (N : Z.Racked) (h : u.Step d v) (hc : Z.mem c) (ht : Z.Tells ⟨c, J, u, e⟩ x)
    (h2 : ∀ a m, u.now = .atom (.free a) m → (Z.img c).cell a = none) : Z.Alike c u.regs v.regs := fun h0 => by
  subst h0
  refine Mid.Step.keys (A := fun a => (Z.img 0).cell a ≠ none) h (fun a s w m hn ha => ?_) fun a m hn ha =>
    ha (h2 a m hn)
  have h3 := ht h.source
  obtain ⟨R, B, L, now, rest, over⟩ := u
  cases hn
  exact ha (N.room hc h3.here)

/-- Where nothing a tale says of its regions changes. -/
theorem Cast.Hand.alike (hr : v.rooms = u.rooms) (hk : Z.Alike c u.regs v.regs) {J' : List Nat} (r : Nat × Nat) :
    Z.Hand ⟨c, J', v, e⟩ r ↔ Z.Hand ⟨c, J, u, e⟩ r := by
  have hu : v.used e = u.used e := by
    cases e <;> first | exact hr | exact congrArg List.tail hr
  unfold Cast.Hand
  dsimp only
  rw [hu]
  refine or_congr_right (or_congr_right (and_congr_right fun h0 => and_congr_right fun _ => exists_congr fun a =>
    and_congr_right fun ha => ?_))
  rw [hk h0 a (by rw [ha]; exact nofun)]

/-- A place that is refused is no register that names one. -/
theorem Refuses.alike {I : Img} {u v : Mid} (h : Refuses I u v) : Z.Alike c u.regs v.regs := by
  cases h with
  | place _ hd =>
    cases hd with
    | notPlaced _ _ _ h1 => exact fun _ b _ => key_kept h1 b

/-- What nobody sees makes and ends nothing. -/
theorem Cast.Hand.hush (N : Z.Racked) (hc : Z.mem g.ctx) (ht : Z.Tells g x)
    (hu : Relation.ReflTransGen Hush g.line v) (r : Nat × Nat) : Z.Hand { g with line := v } r ↔ Z.Hand g r := by
  induction hu with
  | refl => exact Iff.rfl
  | tail hu hs ih =>
    refine Iff.trans ?_ ih
    obtain ⟨y, _, h1⟩ := ht.hush hu
    cases hs with
    | quiet hs hq =>
      refine Cast.Hand.alike (Quiet.rooms hs hq) (N.alike hs hc h1 fun a m hn => ?_) r
      cases hs <;> first | exact absurd hq id | cases hn
    | @pick R V B L a i on k K ev hd =>
      refine Cast.Hand.alike (J := g.kids) (J' := g.kids) (u := ⟨R, B, L, _, _, _⟩) (v := ⟨V, B, L, _, _, _⟩) rfl
        (fun h0 => ?_) r
      cases hd with
      | pick h2 =>
        have h3 := (h1 rfl).here
        change Spot (Z.regs g.ctx) (Z.tree g.ctx) _ _ _ at h3
        rw [h0] at h3
        rw [N.bare h3] at h2
        cases h2

section acts

variable (L : Z.Latched Q) (P : Z.Plots ls) (E : Z.Settled g)

include L P E

/-- No room lies at a fixed place. -/
theorem Cast.Settled.not_room (h : Z.Fixed g.ctx r) : r ∉ g.rooms := fun h1 =>
  Nat.not_lt_of_le (Nat.le_trans (h.below L P E.mem) (E.high r h1)) (Nat.lt_add_of_pos_right h.pos)

omit E in
/-- No place of a lock lies in private memory. -/
theorem Cast.Plots.no_cell (h0 : Z.mem 0) (hc : Z.mem c) {a : Nat} : (Z.img 0).cell a ≠ some (Z.img c).base :=
    fun h => by
  obtain ⟨h1, h2⟩ := L.at_cell h0 h
  exact Nat.lt_irrefl _ (h2 ▸ P.first _ h1 c hc)

/-- **What an instruction marks of the regions of its thread.** -/
theorem Cast.Acts.marking (h0 : Z.mem 0) (N : Z.Racked) (ht : Z.Tells g x) (ha : Z.Acts img Q μ ν o g g') :
    Z.Marking img μ g g' := by
  -- a line that marks no region
  have step : ∀ {c J J' u v} {d : Option Deed}, Z.mem c → Z.Tells ⟨c, J, u, .no⟩ x → u.Step d v →
      (∀ a m, u.now = .atom (.free a) m → (Z.img c).cell a = none) → v.rooms = u.rooms →
        ∀ r, Z.Hand ⟨c, J', v, .no⟩ r ↔ Z.Hand ⟨c, J, u, .no⟩ r :=
    fun hc ht hs h1 h2 => Cast.Hand.alike h2 (N.alike hs hc ht h1)
  have dull : ∀ {m : S.SOp}, Bears img μ m → Dull m → ∀ o, img.ann μ.t.rip = some o → Dull o := fun h h1 o h2 => by
    cases h.ann.symm.trans h2
    exact h1
  have none : ∀ {n a}, Asks img μ none n a → ∀ o, img.ann μ.t.rip = some o → Dull o := fun h o h2 => by
    cases h.ann.symm.trans h2
  cases ha with
  | held h1 _ hu => exact .same (step E.mem ht hu (fun a m hn => by cases hu; cases hn) hu.rooms_eq) (dull h1 trivial)
  | lent h1 => exact .same (fun _ => Iff.rfl) (dull h1 trivial)
  | noRoom h1 _ hu => exact .same (step E.mem ht hu (fun a m hn => by cases hu; cases hn) hu.rooms_eq) (none h1)
  | asked h1 =>
    exact .same (fun r => or_congr_left ⟨fun h => ⟨h.1, h.2.1, nofun, nofun⟩, fun h => ⟨h.1, h.2.1, nofun, nofun⟩⟩)
      (none h1)
  | @denied _ _ J _ _ h1 _ hu => exact .same (Cast.Hand.alike (J := J) hu.keeps.2.2.2 hu.alike) (none h1)
  | send h1 _ _ _ _ hu =>
    exact .same (step E.mem ht hu (fun a m hn => by cases hu; cases hn) hu.rooms_eq) (none h1)
  | look h1 _ hu | miss h1 _ hu =>
    exact .same (step E.mem ht hu (fun a m hn => by cases hu; cases hn) hu.rooms_eq) (none h1)
  | wait h1 hu | intr h1 hu =>
    exact .same (step E.mem ht hu (fun a m hn => by cases hu; cases hn) hu.rooms_eq) (none h1)
  | @lock _ J _ _ _ _ _ _ _ _ _ _ h1 hd | @unlock _ J _ _ _ _ _ _ _ _ _ _ h1 hd =>
    cases hd
    exact .same (Cast.Hand.alike (J := J) (u := ⟨_, _, _, _, _, _⟩) (v := ⟨_, _, _, _, _, _⟩) rfl
      fun _ _ _ => rfl) (dull h1 trivial)
  | @started J _ _ _ _ _ _ _ _ _ _ _ _ h1 | @refused J _ _ _ _ _ _ _ _ _ _ _ _ h1 =>
    exact .same (Cast.Hand.alike (J := J) (u := ⟨_, _, _, _, _, _⟩) (v := ⟨_, _, _, _, _, _⟩) rfl fun _ _ _ => rfl)
      (none h1)
  | @joined J _ _ _ _ _ _ _ _ _ _ _ _ h1 =>
    refine .same (Cast.Hand.alike (J := J) (u := ⟨_, _, _, _, _, _⟩) (v := ⟨_, _, _, _, _, _⟩) rfl
      fun _ _ _ => rfl) fun o h2 => ?_
    cases h1.ann.symm.trans h2
    trivial
  | @exit c J u v d h1 _ _ _ hu hv =>
    refine .same (Cast.Hand.alike (J := J) hu.rooms_eq ?_) (none h1)
    cases hu <;> first | exact fun _ _ _ => rfl | cases hv
  | @map c J u v b n h1 _ hu =>
    refine .same (fun r => ?_) (none h1)
    have h2 := N.alike hu E.mem ht fun a m hn => by cases hu; cases hn
    have h3 := Cast.Hand.alike (Z := Z) (c := c) (J := J) (J' := J) (e := .no) (u := u)
      (v := { v with rooms := u.rooms }) rfl h2 r
    refine Iff.trans ?_ h3
    have h4 : v.used (.room b n) = u.rooms := by cases hu; rfl
    unfold Cast.Hand
    dsimp only
    rw [h4]
    exact or_congr_left ⟨fun h => ⟨h.1, h.2.1, nofun, nofun⟩, fun h => ⟨h.1, h.2.1, nofun, nofun⟩⟩
  | unmap h1 =>
    exact .same (fun r => or_congr_left ⟨fun h => ⟨h.1, h.2.1, nofun, nofun⟩, fun h => ⟨h.1, h.2.1, nofun, nofun⟩⟩)
      (none h1)
  | @given c J u a l b s h1 h2 h3 =>
    obtain ⟨M, h4⟩ := E.due b s rfl
    have h5 : (b, s) ∈ u.rooms := h4 ▸ List.mem_cons_self
    have h6 : u.used (.room b s) = M := congrArg List.tail h4
    have h7 := E.off
    replace h7 : u.rooms.Pairwise Off := h7
    rw [h4] at h7
    refine .made h1.ann h2 h3 (.inr h5) (fun h => ?_) fun q => ?_
    · rcases h with ⟨h, h', _⟩ | h | h
      · exact E.not_room L P (.inl ⟨h, h'⟩) h5
      · rw [h6] at h
        exact Off.not_self ((List.pairwise_cons.mp h7).1 _ h) (E.pos _ h5)
      · exact E.not_room L P (.inr ⟨h.1, h.2.1, h.2.2.imp fun _ => And.left⟩) h5
    · unfold Cast.Hand
      dsimp only
      rw [h6, show u.used .no = (b, s) :: M from h4, List.mem_cons]
      refine ⟨?_, ?_⟩
      · rintro (h | (h | h) | h)
        · exact .inr (.inl ⟨h.1, h.2.1, nofun, nofun⟩)
        · exact .inl h
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h))
      · rintro (h | h | h | h)
        · exact .inr (.inl (.inl h))
        · exact .inl ⟨h.1, h.2.1, nofun, nofun⟩
        · exact .inr (.inl (.inr h))
        · exact .inr (.inr h)
  | @enter c J u a l h1 h2 h3 h4 =>
    have hf : Z.Fixed c ((Z.img c).base, (Z.img c).marked) := .inl ⟨rfl, h4⟩
    refine .made h1.ann h2 h3 (.inl hf) (fun h => ?_) fun q => ⟨?_, ?_⟩
    · rcases h with ⟨_, _, h, _⟩ | h | ⟨_, _, a, h, _⟩
      · exact h rfl
      · exact E.not_room L P hf h
      · exact P.no_cell L h0 E.mem h
    · rintro (h | h)
      · exact .inl h.1
      · exact .inr (.inr h)
    · rintro (h | h | h)
      · exact .inl ⟨h, h4, nofun, nofun⟩
      · exact absurd rfl h.2.2.1
      · exact .inr h
  | @leave c J u a h1 h2 h4 =>
    have hf : Z.Fixed c ((Z.img c).base, (Z.img c).marked) := .inl ⟨rfl, h4⟩
    refine .done (.inr h1.ann) h2 (.inl ⟨rfl, h4, nofun, nofun⟩) (fun q => ⟨?_, ?_⟩) (.inl hf)
    · rintro (h | h)
      · exact absurd rfl h.2.2.2
      · refine ⟨.inr h, fun he => ?_⟩
        subst he
        rcases h with h | ⟨_, _, a, h, _⟩
        · exact E.not_room L P hf h
        · exact P.no_cell L h0 E.mem h
    · rintro ⟨h | h, h'⟩
      · exact absurd h.1 h'
      · exact .inr h
  | @drop c J u v a b s h1 h2 h3 hu h4 =>
    have h5 := N.alike hu E.mem ht h4
    have h6 : v.rooms = u.rooms.erase (b, s) := by cases hu; rfl
    have h7 : u.rooms.Nodup := (List.Pairwise.imp_of_mem (S := (· ≠ ·)) fun {x y} hx _ h he => by
      subst he
      exact h.not_self (E.pos _ hx)) E.off
    have h8 := Cast.Hand.alike (Z := Z) (c := c) (J := J) (J' := J) (e := .no) (u := u)
      (v := { v with rooms := u.rooms }) rfl h5
    refine .done (.inl h1.ann) h2 (.inr (.inl h3)) (fun q => ?_) (.inr rfl)
    rw [← h8]
    unfold Cast.Hand
    dsimp only
    rw [show v.used (.gone b s) = u.rooms.erase (b, s) from h6, h7.mem_erase_iff]
    refine ⟨?_, ?_⟩
    · rintro (h | h | h)
      · exact ⟨.inl ⟨h.1, h.2.1, nofun, nofun⟩, fun he => E.not_room L P (.inl ⟨h.1, h.2.1⟩) (he ▸ h3)⟩
      · exact ⟨.inr (.inl h.2), h.1⟩
      · exact ⟨.inr (.inr h), fun he => E.not_room L P (.inr ⟨h.1, h.2.1, h.2.2.imp fun _ => And.left⟩) (he ▸ h3)⟩
    · rintro ⟨h | h | h, h'⟩
      · exact .inl ⟨h.1, h.2.1, nofun, nofun⟩
      · exact .inr (.inl ⟨h', h⟩)
      · exact .inr (.inr h)
  | @noted c J u v d p o h1 h2 hn hdue =>
    subst hdue
    cases hn with
    | @more R V B M y on k K ev _ hd hs =>
      have h3 := (ht rfl).here
      cases hs with
      | mark | require =>
        cases hd
        exact .same (fun _ => Iff.rfl) (dull h1 trivial)
      | share =>
        cases hd
        exact .same (fun _ => Iff.rfl) (dull h1 trivial)
      | grant =>
        exact .same (Cast.Hand.alike (J := J) (c := c) (u := ⟨R, B, M, _, _, _⟩) (v := ⟨V, B, M, _, _, _⟩) rfl
          fun hc => absurd hc (N.grant E.mem h3)) (dull h1 trivial)
      | @place a s w l r z hl hr hz =>
        cases N.place E.mem h3
        cases hd with
        | placed _ _ _ hk =>
          have hf : Z.Fixed 0 (l, 1) := .inr ⟨rfl, rfl, a, hl⟩
          refine .made (r := (l, 1)) h1.ann (h2 ▸ hr) (h2 ▸ hz) (.inl hf) (fun h => ?_) fun q => ⟨?_, ?_⟩
          · rcases h with h | h | ⟨_, _, b, h, h'⟩
            · exact P.no_cell L h0 h0 (hl.trans (congrArg (some ·.1) h.1))
            · exact E.not_room L P hf h
            · cases L.cell_one h0 hl h
              cases hk.symm.trans h'
          · rintro (h | h | ⟨h4, h5, b, h, h'⟩)
            · exact .inr (.inl ⟨h.1, h.2.1, nofun, nofun⟩)
            · exact .inr (.inr (.inl h))
            · by_cases hb : b = a
              · subst hb
                refine .inl (Prod.ext ?_ h5)
                exact (Option.some.inj (hl.symm.trans h)).symm
              · exact .inr (.inr (.inr ⟨h4, h5, b, h, (if_neg hb).symm.trans h'⟩))
          · rintro (rfl | h | h | ⟨h4, h5, b, h, h'⟩)
            · exact .inr (.inr ⟨rfl, rfl, a, hl, if_pos rfl⟩)
            · exact .inl ⟨h.1, h.2.1, nofun, nofun⟩
            · exact .inr (.inl h)
            · refine .inr (.inr ⟨h4, h5, b, h, ?_⟩)
              by_cases hb : b = a
              · exact if_pos hb
              · exact (if_neg hb).trans h'
    | @free R B M a l ws k K r hl ha hr =>
      have h3 := (ht rfl).here
      have hk := N.names E.mem h3 (l := a) (by rw [hl]; exact nofun) (by rw [ha]; exact nofun)
      cases N.free E.mem h3 hk
      have hf : Z.Fixed 0 (l, 1) := .inr ⟨rfl, rfl, a, hl⟩
      have hkey : (R.setArr a Option.none).key = upd R.key a false := if_pos (by rw [ha]; rfl)
      refine .done (r := (l, 1)) (.inl h1.ann) (h2 ▸ hr) (.inr (.inr ⟨rfl, rfl, a, hl, hk⟩)) (fun q => ⟨?_, ?_⟩)
        (.inl hf)
      · rintro (h | h | ⟨h4, h5, b, h, h'⟩)
        · refine ⟨.inl h, fun he => ?_⟩
          exact P.no_cell L h0 h0 (hl.trans (congrArg (some ·.1) (he.symm.trans h.1)))
        · exact ⟨.inr (.inl h), fun he => E.not_room L P hf (he ▸ h)⟩
        · replace h' : upd R.key a false b = true := hkey ▸ h'
          by_cases hb : b = a
          · cases ((if_pos hb).symm.trans h' : false = true)
          · refine ⟨.inr (.inr ⟨h4, h5, b, h, (if_neg hb).symm.trans h'⟩), fun he => hb ?_⟩
            subst he
            exact L.cell_one h0 h hl
      · rintro ⟨h | h | ⟨h4, h5, b, h, h'⟩, he⟩
        · exact .inl h
        · exact .inr (.inl h)
        · refine .inr (.inr ⟨h4, h5, b, h, ?_⟩)
          have hb : b ≠ a := fun hb => he (Prod.ext (by subst hb; exact Option.some.inj (h.symm.trans hl)) h5)
          show (R.setArr a Option.none).key b = true
          rw [hkey]
          exact (if_neg hb).trans h'

end acts

end Gabbro.Core.Lang.M0a.OnS
