module

public import Core.Lang.M0a.Proofs.Decls.Accepted
public import Core.Lang.M0a.Proofs.Together.Runs

/-
  The runs of all contexts together are not empty of more than one context: there is one in which context `0` starts
  another, both take the same lock, and all come to their end (`Prog.together_erfuellbar`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {G1 G2 A B : List (Ctx × Exchange)} {c d e : Ctx} {x : Exchange}

/-- What context `0` does up to a start, and then what it and the started context do, is in order. -/
theorem begun_of (hA : ∀ y ∈ A, y.1 = 0) (hs : (d, .start e true) ∈ A) (hB : ∀ y ∈ B, y.1 = 0 ∨ y.1 = e)
    (h : A ++ B = G1 ++ (c, x) :: G2) : c = 0 ∨ ∃ d, (d, .start c true) ∈ G1 := by
  rcases List.append_eq_append_iff.mp h with ⟨D, rfl, h1⟩ | ⟨D, rfl, h1⟩
  · refine (hB (c, x) (h1 ▸ List.mem_append_right _ (.head _))).imp id fun h2 => ⟨d, ?_⟩
    rw [show c = e from h2]
    exact List.mem_append_left _ hs
  · cases D with
    | nil =>
      refine (hB (c, x) ((show _ = B from h1) ▸ .head _)).imp id fun h2 => ⟨d, ?_⟩
      rw [show c = e from h2]
      rwa [List.append_nil] at hs
    | cons y D =>
      cases h1
      exact .inl (hA (c, x) (List.mem_append_right _ (.head _)))

/-- The place of an exchange that is made once. -/
theorem once_at {α : Type} {A B G1 G2 : List α} {y z : α} (hA : z ∉ A) (hB : z ∉ B) (h : A ++ y :: B = G1 ++ z :: G2) :
    A = G1 ∧ y = z ∧ B = G2 := by
  rcases List.append_eq_append_iff.mp h with ⟨D, rfl, h1⟩ | ⟨D, rfl, h1⟩
  · cases D with
    | nil =>
      cases h1
      exact ⟨(List.append_nil _).symm, rfl, rfl⟩
    | cons u D =>
      cases h1
      exact absurd (List.mem_append_right _ (.head _)) hB
  · cases D with
    | nil =>
      cases h1
      exact ⟨List.append_nil _, rfl, rfl⟩
    | cons u D =>
      cases h1
      exact absurd (List.mem_append_right _ (.head _)) hA

namespace Prog

/-- Up to the start: context `0` makes the place of the lock, sends, and starts context `2`, which gets the place. -/
def lockerFirst : List (Ctx × Exchange) :=
  [(0, .lock 1 none), (0, .room 1 true), (0, .unlock 1 (some 7)), (0, .send 1 1), (0, .lock 0 none),
    (0, .start 2 true), (0, .hand 1 2), (0, .unlock 0 none)]

/-- Context `2` counts up what is in the lock, then context `0` takes it. -/
def lockerNext : List (Ctx × Exchange) :=
  [(2, .lock 0 none), (2, .unlock 0 none), (2, .lock 1 (some 7)), (2, .unlock 1 (some 8)), (2, .back 1),
    (0, .lock 1 (some 8)), (0, .unlock 1 (some 1))]

/-- Context `0` gives up the place of the lock. -/
def lockerLast : List (Ctx × Exchange) := [(0, .lock 1 (some 1)), (0, .unlock 1 none)]

theorem locker_start : (0, .start 2 true) ∈ lockerFirst := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

theorem lockerFirst_main : ∀ y ∈ lockerFirst, y.1 = 0 := fun y hy =>
  beq_iff_eq.mp (List.all_eq_true.mp (rfl : lockerFirst.all (·.1 == 0) = true) y hy)

theorem lockerRest_both : ∀ y ∈ lockerNext ++ (0, .wait 2) :: lockerLast, y.1 = 0 ∨ y.1 = 2 := fun y hy =>
  (Bool.or_eq_true_iff.mp (List.all_eq_true.mp (rfl : (lockerNext ++ (0, .wait 2) :: lockerLast).all
    (fun y => y.1 == 0 || y.1 == 2) = true) y hy)).imp beq_iff_eq.mp beq_iff_eq.mp

theorem locker_together : locker.Together (lockerFirst ++ (lockerNext ++ (0, .wait 2) :: lockerLast))
    fun _ => .ret where
  runs c hc := by
    have hw : ∀ n l, n < 9 → (fun _ : Nat => n) l < wordBound := fun n _ h => Nat.lt_trans h (Nat.le_of_ble_eq_true rfl)
    rcases List.mem_cons.mp hc with rfl | hc
    · refine .inr ⟨gotPlace 1 7, _, rfl, ?_, .send rfl (.started (.locked (w := 8) (hw 8 0 (by omega))
        (.setNum rfl rfl (.done _)) rfl (.waited rfl (.ret (w := fun _ => 1) _ fun l => hw 1 l (by omega)))))⟩
      exact .inr ⟨gotPlace 1 7, rfl, .placed (.over _)⟩
    · cases List.mem_singleton.mp hc
      exact .inr ⟨gateOf [1], _, rfl, .inr ⟨rfl, rfl⟩, .locked (w := 7) (hw 7 0 (by omega)) (.setNum rfl rfl (.done _))
        rfl (.ret (w := fun _ => 1) _ fun l => hw 1 l (by omega))⟩
  own y hy := ((List.mem_append.mp hy).elim (fun h => .inl (lockerFirst_main y h)) (lockerRest_both y)).elim
    (fun h : y.1 = 0 => h ▸ .head _) fun h : y.1 = 2 => h ▸ .tail _ (.head _)
  locks := by
    have none_ : ∀ {l : Option Nat}, ∀ v ∈ (none : Option Nat), l = some v := nofun
    have some_ : ∀ {n : Nat}, ∀ v ∈ some n, some n = some v := fun v h => h
    exact ⟨⟨rfl, none_⟩, trivial, rfl, trivial, ⟨rfl, none_⟩, trivial, trivial, rfl, ⟨rfl, none_⟩, rfl, ⟨rfl, some_⟩,
      rfl, trivial, ⟨rfl, some_⟩, rfl, trivial, ⟨rfl, some_⟩, rfl, trivial⟩
  begun h := begun_of lockerFirst_main locker_start lockerRest_both h
  live c hc _ := (List.mem_cons.mp hc).imp id fun hc => ⟨0, by
    rw [List.mem_singleton.mp hc]
    exact List.mem_append_left _ locker_start⟩
  waited {G1 d c G2} h := by
    rw [← List.append_assoc] at h
    have no : ∀ {A : List (Ctx × Exchange)}, A.all (fun y => match y.2 with | .wait _ => false | _ => true) = true →
        (d, .wait c) ∉ A := fun h1 h2 => nomatch List.all_eq_true.mp h1 _ h2
    obtain ⟨rfl, h1, rfl⟩ := once_at (no rfl) (no rfl) h
    cases h1
    exact ⟨nofun, .inr ⟨0, List.mem_append_left _ locker_start⟩, trivial, rfl⟩

theorem locker_space (pw : Nat) : space pw ((lockerFirst ++ (lockerNext ++ (0, .wait 2) :: lockerLast)).map Prod.snd) =
    1 + pw := by
  show 0 + (1 + pw + (0 + (0 + 0))) = _
  omega

/-- **What the preservation of all contexts together asks holds of a run of more than one context**, in which the
    started context runs, finds in the lock what context `0` left there, and is waited for. -/
theorem together_erfuellbar (hw : Hw) (hp : hw.pageWords < 2 ^ 64) : ∃ p : Prog, p.Ok ∧ p.crew ≠ [] ∧ ∃ G o,
    p.Together G o ∧ (∃ c l w, c ≠ 0 ∧ (c, .lock l (some w)) ∈ G ∧ (0, .wait c) ∈ G) ∧
      (∀ c ∈ p.contexts, (o c).over) ∧ space hw.pageWords (G.map Prod.snd) ≤ 2 ^ 64 :=
  ⟨locker, locker_ok, List.cons_ne_nil _ _, _, _, locker_together, ⟨2, 1, 7, nofun,
    List.mem_append_right _ (.tail _ (.tail _ (.head _))), List.mem_append_right _ (List.mem_append_right _ (.head _))⟩,
    fun _ _ => trivial, by
      rw [locker_space]
      omega⟩

end Prog

end Gabbro.Core.Lang.M0a
