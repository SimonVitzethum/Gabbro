module

public import Core.Lang.M0a.Proofs.Crew.Given
public import Core.Lang.M0a.Proofs.Front.Held

/-
  Context `0` makes the place of each lock once, right behind the take of its lock, which is its first take of it
  (`Prog.Ok.place_once`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {R S : Regs} {k : KCode} {t tr : List Exchange} {a s w l m q n : Nat} {p : Prog} {c : Ctx}
  {on : (Extra.allocL a s w l m q).on = true}

/-- The lines come to no end of theirs. -/
def KCode.Endless (k : KCode) : Prop := ∀ R tr S, ¬ Lines R k tr (.fin S)

theorem KCode.Endless.atom (h : k.Endless) (a : Atom) : (KCode.atom a k).Endless := fun _ _ _ hl => by
  cases hl with
  | atom _ hl => exact h _ _ _ hl

theorem KCode.Endless.set (h : k.Endless) (r : Nat) (e : KExpr) : (KCode.set r e k).Endless := fun _ _ _ hl => by
  cases hl with
  | set hl => exact h _ _ _ hl

theorem close_endless (num : Numbers) (n : Nat) : (num.close n).Endless :=
  close_ind (Q := KCode.Endless) (fun _ _ _ hl => by cases hl with | atom hd _ => cases hd) (fun _ _ h => h.set _ _)
    (fun _ _ _ h => ((h.atom _).atom _).atom _) fun _ _ _ h => h.atom _

/-- Lines that take up no place and make none come to none. -/
theorem no_place (h : k.All (Atom.Held [])) : ¬ Spot R k t (.more (.allocL a s w l m q) on) S := fun hs =>
  nomatch (show q ∈ [] from hs.all h)

/-- The place of lock `a` is made here for the first time, right behind the first take of the lock. -/
def FirstTake (a : Nat) (t : List Exchange) : Prop := ∃ v t', t = t' ++ [.lock a v] ∧ ∀ v, .lock a v ∉ t'

theorem FirstTake.past {ev : List Exchange} (h : FirstTake a t) (he : ∀ v, .lock a v ∉ ev) : FirstTake a (ev ++ t) := by
  obtain ⟨v, t', rfl, h⟩ := h
  exact ⟨v, ev ++ t', (List.append_assoc _ _ _).symm, fun v hm => (List.mem_append.mp hm).elim (he v) (h v)⟩

/-- The lines behind the line that makes a place come to a place of a later lock. -/
theorem placed_once {b v : Nat} {d : List Nat} {ls : List (Nat × Nat)}
    (ih : ∀ {R t}, Spot R (placeAll n ls (d ++ [b]) k) t (.more (.allocL a s w l m q) on) S →
      a ∈ ls.map Prod.fst ∧ FirstTake a t) (hn : b ∉ ls.map Prod.fst)
    (hs : Spot R (.set (n + 2) (KExpr.reg (n + 1)).isZero (.cond (n + 2) (.atom (.more (.unlock b) rfl)
      ((madeOf d).close n)) (.set n (.lit 0) (.set (n + 2) (.lit v) (.atom (.store b n (n + 2))
        (.atom (.more (.unlock b) rfl) (placeAll n ls (d ++ [b]) k))))))) t (.more (.allocL a s w l m q) on) S) :
    a ∈ ls.map Prod.fst ∧ FirstTake a t := by
  have h0 : (KCode.atom (.more (.unlock b) rfl) ((madeOf d).close n)).All (Atom.Held []) := ⟨trivial, close_held _ _⟩
  cases hs with
  | set hs =>
    cases hs with
    | condIn hs => exact (no_place (KCode.All.branch (e := .done) h0 trivial) hs).elim
    | condPast h1 hs =>
      split at h1
      · cases h1
        cases hs with
        | set hs =>
          cases hs with
          | set hs =>
            cases hs with
            | atom hd hs =>
              cases hd
              cases hs with
              | atom hd hs =>
                cases hd with
                | more hd =>
                  cases hd with
                  | unlock =>
                    obtain ⟨h2, h3⟩ := ih hs
                    exact ⟨h2, h3.past fun v hm => by cases List.mem_singleton.mp hm⟩
      · exact ((close_endless _ _).atom _ _ _ _ h1).elim

/-- Each place is made right behind the first take of its lock. -/
theorem placeAll_once (hk : k.All (Atom.Held [])) : ∀ (ls : List (Nat × Nat)) (d : List Nat) {R : Regs}
    {t : List Exchange}, (ls.map Prod.fst).Nodup → Spot R (placeAll n ls d k) t (.more (.allocL a s w l m q) on) S →
    a ∈ ls.map Prod.fst ∧ FirstTake a t
  | [], _, _, _, _, hs => (no_place hk hs).elim
  | (b, v) :: ls, d, R, t, hn, hs => by
    obtain ⟨hb, hn⟩ := List.nodup_cons.mp hn
    have ih : ∀ {R t}, Spot R (placeAll n ls (d ++ [b]) k) t (.more (.allocL a s w l m q) on) S →
      a ∈ ls.map Prod.fst ∧ FirstTake a t := fun h => placeAll_once hk ls (d ++ [b]) hn h
    -- the take of an earlier lock stands before
    have past : ∀ {x t}, a ∈ ls.map Prod.fst ∧ FirstTake a t → a ∈ b :: ls.map Prod.fst ∧ FirstTake a ([.lock b x] ++ t) :=
      fun h => ⟨List.mem_cons_of_mem _ h.1, h.2.past fun v hm => by
        cases List.mem_singleton.mp hm
        exact hb h.1⟩
    cases hs with
    | atom hd hs =>
      cases hd with
      | more hd =>
        cases hd with
        | lock =>
          cases hs with
          | set hs =>
            unfold lineOf at hs
            split at hs
            · cases hs with
              | here => exact ⟨.head _, _, [], rfl, fun _ => List.not_mem_nil⟩
              | atom hd hs =>
                refine past ?_
                obtain ⟨h1, h2⟩ := placed_once ih hb hs
                refine ⟨h1, h2.past fun v hm => ?_⟩
                cases hd with
                | more hd => cases hd <;> cases List.mem_singleton.mp hm
            · exact past (placed_once ih hb hs)

/-- The points of the order come before the places. -/
theorem lineOf_once {x : Extra} (hx : ∀ {R ev T}, x.Does R ev T → ∀ v, .lock a v ∉ ev)
    (hy : x ≠ .allocL a s w l m q) (h : ∀ {R t}, Spot R k t (.more (.allocL a s w l m q) on) S → FirstTake a t)
    (hs : Spot R (lineOf x k) t (.more (.allocL a s w l m q) on) S) : FirstTake a t := by
  unfold lineOf at hs
  split at hs
  · cases hs with
    | here => exact absurd rfl hy
    | atom hd hs =>
      cases hd with
      | more hd => exact (h hs).past (hx hd)
  · exact h hs

theorem requireAll_once (h : ∀ {R t}, Spot R k t (.more (.allocL a s w l m q) on) S → FirstTake a t) :
    ∀ (ps : List Nat) {R : Regs} {t : List Exchange}, Spot R (requireAll ps k) t (.more (.allocL a s w l m q) on) S →
      FirstTake a t
  | [], _, _, hs => h hs
  | b :: ps, _, _, hs => lineOf_once (x := .require b) (fun hd v hm => by cases hd; cases List.mem_singleton.mp hm) nofun
      (requireAll_once h ps) hs

theorem openLines_once {point : Name → Nat} (h : ∀ {R t}, Spot R k t (.more (.allocL a s w l m q) on) S → FirstTake a t) :
    ∀ (n : Nat) (ls : List Static) {R : Regs} {t : List Exchange},
      Spot R (openLines point n ls k) t (.more (.allocL a s w l m q) on) S → FirstTake a t
  | _, [], _, _, hs => h hs
  | n, _ :: ls, _, _, hs => requireAll_once (fun hs => lineOf_once (x := .mark n) (fun hd v hm => by
      cases hd; cases List.mem_singleton.mp hm) nofun (openLines_once h (n + 1) ls) hs) _ hs

/-- **Context `0` makes the place of each lock once**: right behind its first take of the lock. -/
theorem Prog.place_once (hs : Spot R (p.codeOf 0) t (.more (.allocL a s w l m q) on) S) : FirstTake a t := by
  rw [p.codeOf_zero] at hs
  refine openLines_once (fun hs => (placeAll_once ?_ p.places [] ?_ hs).2) 1 p.statics hs
  · exact KCode.All.app (m := .atom .stop .done) ⟨trivial, trivial⟩ (low_held _ _ _ _)
  · exact p.places_fst ▸ p.latches_nodup

end Gabbro.Core.Lang.M0a
