module

public import Core.Lang.M0a.Proofs.Front.Held
public import Core.Lang.M0a.Proofs.Crew.Order
public import Core.Lang.M0a.Proofs.Crew.Shut
public import Core.Lang.M0a.Proofs.Crew.Waited

/-
  What the contexts of a program do with the places of its locks:
    each started one gets those its body names at the gate,
  from context `0`, which gives up a place only when it has waited for all; and who stops gave its handles back.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {p : Prog} {c : Ctx} {R S : Regs} {tr t : List Exchange} {e : End} {o : Outcome}

theorem last_split {α : Type} {t s u : List α} {x : α} (h : t ++ [x] = s ++ u) :
    (u = [] ∧ x ∈ s) ∨ ∃ v, u = v ++ [x] ∧ t = s ++ v := by
  rcases List.eq_nil_or_concat u with rfl | ⟨v, y, rfl⟩
  · rw [List.append_nil] at h
    exact .inl ⟨rfl, h ▸ List.mem_append_right _ (.head _)⟩
  · rw [List.concat_eq_append] at h ⊢
    rw [← List.append_assoc] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    cases h2
    exact .inr ⟨v, rfl, h1⟩

theorem Prog.numberAt_ne (p : Prog) (c : Ctx) (x : Name) : p.numberAt c x ≠ 0 := by
  show (p.numberAt c).of x ≠ 0
  rw [p.numberAt_of, Prog.numberOf]
  split
  · exact Nat.succ_ne_zero _
  · split
    · rename_i l h
      exact Nat.ne_of_gt (Prog.lock_bounds (List.mem_map_of_mem (List.mem_of_find?_eq_some h))).1
    · exact p.started_ne _

theorem Prog.numberAt_drops (p : Prog) (c : Ctx) : 0 ∉ (p.numberAt c).drops := by
  rw [Prog.numberAt]
  split
  · exact fun h => absurd (Prog.lock_bounds h).1 (Nat.lt_irrefl 0)
  · exact List.not_mem_nil

theorem Prog.Lead.handless (h : p.Lead c tr o) (l x : Nat) : .hand l x ∉ tr := fun hm => by
  rcases h.mem _ hm with h | h <;> exact h

theorem Prog.Does.woven (h : p.Does c tr e) : Woven (p.numberAt c) true tr :=
  let ⟨_, h, _⟩ := h
  woven_of_run (p.numberAt_ne c) (p.numberAt_drops c) h true nofun

section shut

variable {L : List Nat} {k : KCode} {n : Nat}

theorem lineOf_shut {x : Extra} (h : k.Shut L) : (lineOf x k).Shut L := by
  unfold lineOf
  split
  · exact ⟨nofun, h⟩
  · exact h

theorem placeAll_shut (hk : k.Shut L) : ∀ (ls : List (Nat × Nat)) (d : List Nat), (placeAll n ls d k).Shut L
  | [], _ => hk
  | (l, v) :: ls, d => ⟨nofun, lineOf_shut (x := .allocL l (n + 1) n 0 0 l) (k := .set _ _ (.cond _ _ _))
      ⟨⟨nofun, close_shut _ _⟩, nofun, nofun, placeAll_shut hk ls _⟩⟩

theorem requireAll_shut (h : k.Shut L) : ∀ ps : List Nat, (requireAll ps k).Shut L
  | [] => h
  | p :: ps => lineOf_shut (x := .require p) (requireAll_shut h ps)

theorem openLines_shut {point : Name → Nat} (h : k.Shut L) : ∀ (n : Nat) (l : List Static),
    (openLines point n l k).Shut L
  | _, [] => h
  | n, _ :: l => requireAll_shut (lineOf_shut (x := .mark n) (openLines_shut h (n + 1) l)) _

/-- Where context `0` gives up the place of a lock, it leaves the lock next. -/
theorem Prog.code_shut (p : Prog) : p.code.Shut (p.number.locks) := by
  have h : ∀ {l}, l ∈ p.number.locks → l ∈ (p.numberAt 0).locks := fun h => p.numberAt_zero ▸ h
  refine openLines_shut (placeAll_shut (KCode.Shut.app (m := .atom .stop .done) ⟨nofun, trivial⟩ (low_shut _ (fun h0 =>
    Prog.numberAt_pos (h h0) rfl) _ _ _ ⟨fun x hx => Prog.numberAt_pos (h hx) rfl, fun l hl =>
      Prog.numberAt_base (h hl)⟩))
      _ _) _ _

end shut

variable (hp : p.Ok) (hc : c ∈ p.contexts) (hR : R.New (p.giftsTo c))

include hp hc hR

/-- The place of a lock goes only to a context context `0` just started, which relies on it. -/
theorem Prog.Ok.hands {l x : Nat} {on : (Extra.share l x).on = true}
    (h : Spot R (p.codeOf c) tr (.more (.share l x) on) S) :
    S.num x ∈ p.contexts ∧ l ∈ p.giftsTo (S.num x) ∧ Enclosed tr (S.num x) ∧ c = 0 := by
  have h0 : S.key l = true := by
    have := (hp.spot hc hR h).1
    exact Bool.not_eq_false _ ▸ this
  have h1 := h.cut (.more (.share (c := x) h0))
  obtain ⟨t, t', o, he, h2, h3⟩ := hp.parts hc hR h1
  rcases last_split he with ⟨_, hm⟩ | ⟨v, rfl, rfl⟩
  · exact (h2.handless _ _ hm).elim
  · rcases h3 with h3 | ⟨_, h3⟩
    · exact absurd h3 (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    · obtain ⟨h4, h5⟩ := h3.woven.hand rfl
      have h6 := h5.after t
      obtain ⟨rfl, _, h7⟩ := hp.spawned hc hR h1 (d := S.num x) (by
        rw [startsOf_append]
        exact List.mem_append_left _ h6.started)
      exact ⟨h7, by rwa [p.numberAt_zero] at h4, h6, rfl⟩

/-- Context `0` gives up the place of a lock where it has waited for every context it started. -/
theorem Prog.Ok.closes {a : Nat} (h : Spot R (p.codeOf c) tr (.free a) S) (hk : S.key a = true) :
    c = 0 ∧ ∀ x ∈ startsOf tr, .wait x ∈ tr := by
  obtain ⟨hb, hi⟩ := hp.spot hc hR h
  obtain ⟨rfl, hm⟩ := hi hk
  refine ⟨rfl, fun x hx => ?_⟩
  have hl : a ∈ p.number.locks := h.keysIn ((Prog.code_held hc).mono fun a ha => by
    cases a with
    | more x => cases x <;> first | exact ha | trivial
    | _ => trivial) (fun l hl => nomatch (hR.key l).symm.trans hl) a hk
  have h0 : a ≠ 0 := Prog.numberAt_pos (c := 0) (p.numberAt_zero.symm ▸ hl)
  obtain ⟨t, t', o, he, h2, h3⟩ := hp.parts hc hR (h.shut (p.codeOf_zero.symm ▸ p.code_shut) rfl hl ⟨hk, hb, hm⟩)
  rcases last_split he with ⟨rfl, _⟩ | ⟨v, rfl, rfl⟩
  · have h4 := h2.quiet.1
    rw [← List.append_nil t, ← he, startsOf_append] at h4
    rw [(List.append_eq_nil_iff.mp h4).1] at hx
    cases hx
  · rcases h3 with h3 | ⟨_, o, h3, _⟩
    · exact absurd h3 (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    · obtain ⟨u, hu, h4⟩ := (ends_on h3).2 ⟨a, h0, List.mem_append_right _ (.head _)⟩
      rw [startsOf_append, h2.quiet.1] at hx
      obtain ⟨_, ways, h5, h6, rfl⟩ := hp.contextChecked hc
      have h7 := started_waited h5 rfl (List.all_eq_true.mp h6) h4 (.inr rfl) (c := x) (by
        rw [startsOf_append, startsOf_append]
        exact List.mem_append_left _ (List.mem_append_left _ hx))
      rcases List.mem_append.mp h7 with h7 | h7
      · rcases List.mem_append.mp h7 with h7 | h7
        · exact List.mem_append_right _ h7
        · cases List.mem_singleton.mp h7
      · exact (hu _ h7).elim

/-- Who stops gave back the handles it was given. -/
theorem Prog.Ok.backs (h : Spot R (p.codeOf c) tr .stop S) : ∀ l ∈ p.giftsTo c, .back l ∈ tr := by
  intro l hl
  have h0 : c ≠ 0 := fun h0 => by
    rw [h0, p.giftsTo_zero] at hl
    cases hl
  rw [Prog.giftsTo_locks hc h0] at hl
  have h1 := h.on (ev := []) (e := .ret) trivial fun _ => .stop ..
  rw [List.append_nil] at h1
  rcases hp.bodyRuns hc hR h1 with ⟨h2, _⟩ | ⟨_, h2⟩ | ⟨t, t', rfl, _, o, h2, h3, h4, _⟩
  · cases h2
  · rw [Prog.Lead, if_neg h0] at h2
    rcases h2 with ⟨h2, _⟩ | ⟨h2, _⟩ <;> cases h2
  · have h5 : o = .ret := by
      cases o with
      | ret => rfl
      | fin =>
        rw [Prog.stays hc h2] at hl
        cases hl
      | wrong => exact absurd rfl h3
      | cut => exact (h4 rfl).elim
    refine List.mem_append_right _ (backs_of_run h2 h5 l ?_)
    rwa [Prog.numberAt, if_neg h0] at hl ⊢

/-- While the gate is open each started context has the places it relies on. -/
theorem Prog.Ok.handed (h : Lines R (p.codeOf c) tr e) (hg : ¬ Gated tr) : ∀ x ∈ startsOf tr,
    handsTo x tr = p.giftsTo x := by
  intro x hx
  obtain ⟨rfl, _⟩ := hp.spawned hc hR h hx
  have hn := (hp.startsLines hc hR h).nodup (by
    rw [if_pos rfl]
    exact (List.nodup_cons.mp p.nodup_contexts).2)
  obtain ⟨t, t', o, rfl, h2, h3⟩ := hp.parts hc hR h
  rw [startsOf_append, h2.quiet.1] at hx hn
  rw [handsTo_append, handsTo_none fun l => h2.handless l x, List.append_nil]
  rcases h3 with rfl | ⟨_, h3⟩
  · cases hx
  · have := h3.woven.handed hn (fun h => hg (h.after t)) x hx
    rwa [p.numberAt_zero] at this

end Gabbro.Core.Lang.M0a
