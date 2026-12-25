module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Leaks.Leaks
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Leaks.Places
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Latched
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Numbers

/-
  What the contexts of an accepted program do with the places of its locks on their way through the image
  (`Prog.Ok.gives`): context 0 hands them on, each other takes the gate first and gives all of them back at its end.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable {p : Prog} {c : Ctx} {l x : Nat} {t t₁ : List Exchange} {e : End} {R S : Regs}

/-- The lines of a started context make and take up only places it was given. -/
theorem crew_keys (h0 : c ≠ 0) (hc : c ∈ p.contexts) : (p.codeOf c).All (Atom.Held (p.giftsTo c)) := by
  have h1 : p.giftsTo c = p.giftsOf (p.bodyOf c) := by
    rw [Prog.giftsTo_locks hc h0, Prog.numberAt, if_neg h0]
    rfl
  have stop : ∀ (num : Numbers) (b : Body), (p.linesOf num b).All (Atom.Held (p.giftsTo c)) := fun num b =>
    KCode.All.app (m := .atom .stop .done) ⟨trivial, trivial⟩ (low_held _ b _ _)
  rw [Prog.codeOf, if_neg h0, Prog.crewCode, ← h1, pickLines]
  split
  · exact requireAll_all (fun _ _ => trivial) (stop _ _) _
  · exact ⟨rfl, pickAll_held (k := .atom (.more (.unlock 0) rfl) _)
      ⟨trivial, requireAll_all (fun _ _ => trivial) (stop _ _) _⟩ _ _ fun _ => id⟩

/-- A place a started context names is one it was given. -/
theorem key_gift (h0 : c ≠ 0) (hc : c ∈ p.contexts) {a : Atom} (hR : R.New (p.giftsTo c))
    (hs : Spot R (p.codeOf c) t a S) (hk : S.key l = true) : l ∈ p.giftsTo c :=
  hs.keysIn ((crew_keys h0 hc).mono fun a ha => by
    cases a with
    | more x => cases x <;> first | exact ha | trivial
    | _ => trivial) (fun l hl => nomatch (hR.key l).symm.trans hl) l hk

/-- Whom context 0 handed a place, it handed it. -/
theorem hands_mem (h : l ∈ handsTo x t) : .hand l x ∈ t := by
  obtain ⟨e, he, h1⟩ := List.mem_filterMap.mp (List.mem_reverse.mp h)
  cases e with
  | hand a d =>
    replace h1 : (if d = x then some a else none) = some l := h1
    split at h1
    · rename_i hd
      cases h1
      exact hd ▸ he
    · cases h1
  | _ => cases h1

/-- What begins with a lock shows it first. -/
theorem lock_first {k : KCode} {n : Nat} {on : (Extra.lock 0 n).on = true}
    (h : Lines R (.atom (.more (.lock 0 n) on) k) t e) : t = [] ∨ ∃ w t', t = .lock 0 w :: t' := by
  cases h with
  | cut => exact .inl rfl
  | breaks => exact .inl rfl
  | atom hd _ =>
    cases hd with
    | more hd =>
      cases hd
      exact .inr ⟨_, _, rfl⟩

/-- A context that is handed a place was started before. -/
theorem Prog.Ok.handed_on (hp : p.Ok) (hc : c ∈ p.contexts) (hR : R.New (p.giftsTo c)) (h : Lines R (p.codeOf c) t e)
    {t' : List Exchange} (ht : t = t₁ ++ .hand l x :: t') : x ∈ startsOf t₁ := by
  obtain ⟨u, u', o, rfl, h2, h3⟩ := hp.parts hc hR h
  rcases List.append_eq_append_iff.mp ht with ⟨a, rfl, h4⟩ | ⟨a, h1, h4⟩
  · rcases h3 with rfl | ⟨_, h3⟩
    · cases (List.append_eq_nil_iff.mp h4.symm).2
    · exact ((h3.woven.hand h4).2.after u).started
  · cases a with
    | nil =>
      rcases h3 with rfl | ⟨_, h3⟩
      · cases h4
      · exact absurd (h3.woven.hand (t := []) h4.symm).2.started List.not_mem_nil
    | cons z a =>
      obtain ⟨rfl, _⟩ := List.cons.inj h4
      exact absurd (h1 ▸ List.mem_append_right _ (.head _)) (h2.handless l x)

/-- A context that is given places is started while the gate is held. -/
theorem Prog.Ok.start_gated (hp : p.Ok) (hc : c ∈ p.contexts) (hR : R.New (p.giftsTo c)) {s d : Nat}
    {on : (Extra.spawn s x d).on = true} (hs : Spot R (p.codeOf c) t (.more (.spawn s x d) on) S)
    (hg : p.giftsTo (S.num x) ≠ []) : Gated t := by_contra fun hn => by
  have h1 := hs.cut (.more (h := on) .started)
  have h2 : ¬ Gated (t ++ [.start (S.num x) true]) := fun h => h.append.elim (fun h => hn h.1) fun ⟨_, h⟩ => by
    cases List.mem_singleton.mp h
  have h3 : S.num x ∈ startsOf (t ++ [.start (S.num x) true]) := by
    rw [startsOf_append]
    exact List.mem_append_right _ (.head _)
  have h4 := hp.handed hc hR h1 h2 _ h3
  obtain ⟨l, h5⟩ := handsTo_mem (h4 ▸ hg)
  have h6 := (List.mem_append.mp h5).resolve_right fun h => by cases List.mem_singleton.mp h
  obtain ⟨t₁, t₂, rfl⟩ := List.append_of_mem h6
  have h7 := Prog.Ok.handed_on hp hc hR h1 (by rw [List.append_assoc]; rfl)
  obtain ⟨rfl, _⟩ := hp.spawned hc hR h1 h3
  have h8 := (hp.startsLines hc hR h1).nodup (by
    rw [if_pos rfl]
    exact (List.nodup_cons.mp p.nodup_contexts).2)
  rw [startsOf_append] at h8
  refine (List.nodup_append.mp h8).2.2 _ ?_ _ (.head _) rfl
  rw [startsOf_append]
  exact List.mem_append_left _ h7

/-- Where the gate goes back, each context that was started has its places. -/
theorem Prog.Ok.open_handed (hp : p.Ok) (hc : c ∈ p.contexts) (hR : R.New (p.giftsTo c))
    {on : (Extra.unlock 0).on = true} (hs : Spot R (p.codeOf c) t (.more (.unlock 0) on) S) (hx : x ∈ startsOf t)
    (hl : l ∈ p.giftsTo x) : .hand l x ∈ t := by
  have h0 := (hp.spot hc hR hs).1
  obtain ⟨h1, h2⟩ := not_or.mp h0
  obtain ⟨w, h2⟩ := not_forall_not.mp h2
  have h3 := hs.cut (.more (h := on) (.unlock h1 h2))
  have h4 : ¬ Gated (t ++ [.unlock 0 w]) := fun h => h.append.elim (fun h => h.2 w (.head _)) fun ⟨_, h⟩ => by
    cases List.mem_singleton.mp h
  have h5 := hp.handed hc hR h3 h4 x (by
    rw [startsOf_append]
    exact List.mem_append_left _ hx)
  exact (List.mem_append.mp (hands_mem (h5 ▸ hl))).resolve_right fun h => by cases List.mem_singleton.mp h

/-- The place of a lock a context is given is a word of the locks. -/
theorem gift_cell (hp : p.Ok) (hc : c ∈ p.contexts) (h : l ∈ p.giftsTo c) :
    l ∈ List.range p.code.latchEnd ∧ (p.part 0).cell l = some (lockWord l + 2) := by
  have h0 : c ≠ 0 := fun h0 => by
    rw [h0, p.giftsTo_zero] at h
    cases h
  rw [Prog.giftsTo_locks hc h0] at h
  obtain ⟨h1, h2⟩ := Prog.lock_bounds (p.numberAt_sub c h)
  have h3 : p.locks ≠ [] := fun h => by
    rw [h] at h2
    exact Nat.not_succ_le_zero 0 (h1.trans h2)
  have h4 : l < p.code.latchEnd := Nat.lt_of_le_of_lt h2 (Prog.latchEnd_main h3)
  exact ⟨List.mem_range.mpr h4, part_cell h1 (p.codeOf_zero.symm ▸ h4)⟩

/-- **What an accepted program does with the places of its locks.** -/
theorem Prog.Ok.gives (hp : p.Ok) : (p.cast hp).Gives where
  home _ _ := rfl
  main := p.giftsTo_zero
  seat hc _ h := gift_cell hp hc h
  hands hc hs := by
    obtain ⟨h1, h2, h3, h4⟩ := hp.hands hc (Regs.begin_new _) hs
    have h5 := (hp.spot hc (Regs.begin_new _) hs).1
    exact ⟨h4, h1, h2, h3, Bool.not_eq_false _ ▸ h5⟩
  back hc hs := by
    obtain ⟨h1, h2⟩ := hp.spot hc (Regs.begin_new _) hs
    exact ⟨h2.2, h2.1, key_gift h2.2 hc (Regs.begin_new _) hs
      (Bool.not_eq_false _ ▸ fun h => h1 (.inl h))⟩
  gate {c t e} hc h hl := by
    have h0 : c ≠ 0 := fun h0 => h (h0 ▸ p.giftsTo_zero)
    replace h : p.giftsTo c ≠ [] := h
    replace hl : Lines _ (p.codeOf c) t e := hl
    rw [Prog.giftsTo_locks hc h0, Prog.numberAt, if_neg h0] at h
    replace h : p.giftsOf (p.bodyOf c) ≠ [] := h
    rw [Prog.codeOf, if_neg h0, Prog.crewCode, pickLines, if_neg fun he => h (List.isEmpty_iff.mp he)] at hl
    exact lock_first hl
  stop {c t S} hc hs := by
    refine ⟨hp.backs hc (Regs.begin_new _) hs, fun hg x hx l hl => hands_mem ?_⟩
    have h1 := hs.on (ev := []) (e := .ret) trivial fun _ => .stop ..
    rw [List.append_nil] at h1
    rw [hp.handed hc (Regs.begin_new _) h1 hg x hx]
    exact hl
  gated hc hs h := Prog.Ok.start_gated hp hc (Regs.begin_new _) hs h
  handed hc hs _ hx _ hl := Prog.Ok.open_handed hp hc (Regs.begin_new _) hs hx hl
  closes hc hs h := (hp.closes hc (Regs.begin_new _) hs h).2
  picks {c t l i on S} hc h hs := by
    have h0 : c ≠ 0 := fun h0 => h (h0 ▸ p.giftsTo_zero)
    replace h : p.giftsTo c ≠ [] := h
    replace hs : Spot _ (p.codeOf c) t _ S := hs
    rw [Prog.giftsTo_locks hc h0, Prog.numberAt, if_neg h0] at h
    replace h : p.giftsOf (p.bodyOf c) ≠ [] := h
    rw [Prog.codeOf, if_neg h0, Prog.crewCode, pickLines, if_neg fun he => h (List.isEmpty_iff.mp he)] at hs
    cases hs with
    | atom hd _ =>
      cases hd with
      | more hd =>
        cases hd
        exact List.cons_ne_nil _ _
  once hc hs := by
    cases (hp.spot hc (Regs.begin_new _) hs).2.2
    exact Prog.place_once hs

end Gabbro.Core.Lang.M0a.OnS
