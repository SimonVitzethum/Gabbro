module

public import Core.Lang.M0a.Proofs.Image.Several.Goes
public import Core.Lang.M0a.Proofs.Image.Several.Text.History

/-
  The books of a history are the books of its run (`Annals.books`), so two holds of one lock are ordered in it, and a
  thread that ends stands in no queue (`Annals.unlocked`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {img : SImage} {os : Os} {hw : SHw} {W : Sites} {i j k l n r : Nat} {tr : STrace} {s s' : SState}
  {B B' : Book} {Γ : Type} {G : Trail Γ} {g : Γ} {e : SEv} {γ : Nat → Nat → Γ} {K : Nat → Book} {V : Nat → SState}

/-- A crash touches nothing. -/
theorem uses_crash (hn : tr[n]? = some (s, .crash)) : Uses tr img W B n := by
  have hop : tr.op img n = none := by rw [STrace.op, hn]
  refine ⟨fun y hy => ?_, fun k hk => ?_, fun u k p h1 => ?_, fun l r h1 => ?_, fun l h1 => ?_⟩
  · rw [STrace.touches, hn] at hy
    change y ∈ (tr.access img n).toList.map _ at hy
    rw [STrace.access, hn] at hy
    cases hy
  · rw [STrace.thread, hn] at hk
    cases hk
  · cases hn.symm.trans h1
  · cases hop.symm.trans h1
  · cases hop.symm.trans h1

/-- A thread that ends does so outside every queue. -/
theorem Act.gone (h : Act tr img os W n B s e s' B') (he : howOf os e = some (k, .gone)) (l : Nat) :
    k ∉ (B.ring l).line := by
  have key : ∀ {j nn args r ps}, e = .call j nn args r ps → j = k ∧ os.exits nn = true := fun {j nn args r ps} h1 => by
    subst h1
    rw [howOf] at he
    have h2 := Option.some.inj he
    refine ⟨congrArg Prod.fst h2, ?_⟩
    have h3 := congrArg Prod.snd h2
    change (if os.exits nn = true then How.gone else How.on) = How.gone at h3
    split at h3
    · assumption
    · cases h3
  have call : ∃ j nn args r ps, e = .call j nn args r ps := by
    cases e with
    | call j nn args r ps => exact ⟨_, _, _, _, _, rfl⟩
    | _ => cases he
  obtain ⟨j, nn, args, r, ps, rfl⟩ := call
  obtain ⟨rfl, hx⟩ := key rfl
  have free : ¬ Free img os s (.call j nn args r ps) := fun h1 => by cases hx.symm.trans h1.1
  cases h with
  | run _ _ h1 | take _ _ h1 | join _ _ h1 => exact absurd h1 free
  | drain h1 | look h1 | enter h1 | leave h1 | crash h1 => cases h1
  | start _ h1 h2 | gain h1 h2 | lose h1 h2 =>
    cases h1
    cases hx.symm.trans h2
  | finish h1 _ _ _ _ _ _ h2 =>
    cases h1
    exact h2 l

variable (h : Annals G tr img os hw W g tr.length γ K V) (hcold : tr.Cold)
  (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
  (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args)

include h hcold hmap hun

/-- **The books of a history are those of its run.** -/
theorem Annals.books : Books tr img W K := by
  refine ⟨h.book ▸ first_book, fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[n]? = some q := ⟨_, List.getElem?_eq_getElem hn⟩
    obtain ⟨rfl, h2⟩ := h.passed n hn _ _ hq
    rcases h2.goes with ⟨rfl, _⟩ | ⟨_, h3, h4, _⟩
    · exact uses_crash hq
    · exact h4.uses hcold h3 h2.world hq h2.step
  · have hn' := Nat.lt_of_succ_lt hn
    obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[n]? = some q := ⟨_, List.getElem?_eq_getElem hn'⟩
    obtain ⟨⟨s', e'⟩, hq1⟩ : ∃ q, tr[n + 1]? = some q := ⟨_, List.getElem?_eq_getElem hn⟩
    obtain ⟨rfl, h2⟩ := h.passed n hn' _ _ hq
    obtain ⟨rfl, _⟩ := h.passed (n + 1) hn _ _ hq1
    rcases h2.goes with ⟨rfl, _, h4⟩ | ⟨_, h3, h4, _⟩
    · rw [h4]
      refine ⟨.crash _ hq first_book, fun k x hx => ?_⟩
      cases hx
    · obtain ⟨h5, h6, _⟩ := h4.goes hmap hun h3 h2.world hq hq1 h2.step
      exact ⟨h5, h6⟩

/-- **A thread that ends holds no lock.** -/
theorem Annals.unlocked (hq : tr[i]? = some (s, e)) (he : howOf os e = some (k, .gone)) :
    ¬ HoldsLock tr img k l i j r := fun h1 => by
  have hi := (List.getElem?_eq_some_iff.mp hq).1
  obtain ⟨_, _, h2⟩ := (h.books hcold hmap hun).holder hi h1
  obtain ⟨_, h3⟩ := h.passed i hi _ _ hq
  rcases h3.goes with ⟨rfl, _⟩ | ⟨_, _, h4, _⟩
  · cases he
  · exact h4.gone he l h2.mem

end Gabbro.Core.S.Ledger
