module

public import Core.Lang.M0a.Proofs.Crew.Starts

/-
  Which places of locks a body hands to the contexts it starts: each gets them at its start, behind the gate, and
  nowhere else. And a context that ends gives all its handles back.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {num : Numbers} {s : Vals} {b : Body} {t t' tr : List Exchange} {o : Outcome} {c d l : Nat} {ok i : Bool}

/-- The exchange is neither one of a start that is not refused nor one with the gate. -/
def Exchange.Aside : Exchange → Prop
  | .start _ ok => ok = false
  | .hand _ _ => False
  | .lock l _ | .unlock l _ => l ≠ 0
  | _ => True

/-- The exchanges of whole starts and others between them; if `i`, the last start may be cut. -/
inductive Woven (num : Numbers) : Bool → List Exchange → Prop where
  | nil {i : Bool} : Woven num i []
  | one {i : Bool} {x : Exchange} {t : List Exchange} : x.Aside → Woven num i t → Woven num i (x :: t)
  | began {i ok : Bool} {c : Nat} {t : List Exchange} : Woven num i t → Woven num i (num.began c ok ++ t)
  | cut {c : Nat} {ok : Bool} {t : List Exchange} : t <+: num.began c ok → Woven num true t

namespace Woven

theorem app (h : Woven num i t) (hi : i = false) (h' : Woven num ok t') : Woven num ok (t ++ t') := by
  induction h with
  | nil => exact h'
  | one hx _ ih => exact .one hx (ih hi)
  | began _ ih => rw [List.append_assoc]; exact .began (ih hi)
  | cut => cases hi

theorem quiet : ∀ {t : List Exchange}, (∀ x ∈ t, x.Aside) → Woven num i t' → Woven num i (t ++ t')
  | [], _, h => h
  | x :: _, ht, h => .one (ht x List.mem_cons_self) (quiet (fun y hy => ht y (List.mem_cons_of_mem _ hy)) h)

end Woven

/-- What a start with places does in front of the last exchange. -/
theorem began_places {g : Nat} {gs : List Nat} (hg : num.gifts c = g :: gs) : num.began c ok = (.lock 0 none ::
    .start c ok :: if ok then (num.gifts c).reverse.map (Exchange.hand · c) else []) ++ [.unlock 0 none] := by
  rw [Numbers.began, hg]
  rfl

theorem began_bare (hg : num.gifts c = []) : num.began c ok = [.start c ok] := by rw [Numbers.began, hg]

theorem hands_only {H : List Nat} {x : Exchange} (h : x ∈ (if ok then H.map (Exchange.hand · c) else [])) :
    ok = true ∧ ∃ l ∈ H, x = .hand l c := by
  split at h
  · rename_i ho
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
    exact ⟨ho, l, hl, rfl⟩
  · cases h

/-- A place a start hands over goes to the new context, which is behind the gate. -/
theorem hand_began (h : num.began c ok = t ++ .hand l d :: t') : d = c ∧ l ∈ num.gifts c ∧ Enclosed t c := by
  cases hg : num.gifts c with
  | nil =>
    rw [began_bare hg] at h
    have h1 : Exchange.hand l d ∈ [Exchange.start c ok] := by
      rw [h]
      exact List.mem_append_right _ List.mem_cons_self
    cases List.mem_singleton.mp h1
  | cons g gs =>
    rw [began_places hg] at h
    match t, h with
    | [], h => cases (List.cons.inj h).1
    | [_], h => cases (List.cons.inj (List.cons.inj h).2).1
    | x :: y :: t, h =>
      obtain ⟨hx, h3⟩ := List.cons.inj h
      obtain ⟨hy, h4⟩ := List.cons.inj h3
      subst hx hy
      rcases List.append_eq_append_iff.mp h4 with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
      · match a, h2 with
        | [], h2 => cases (List.cons.inj h2).1
        | _ :: [], h2 => cases (List.cons.inj h2).2
        | _ :: _ :: _, h2 => cases (List.cons.inj h2).2
      · match a, h2 with
        | [], h2 => cases (List.cons.inj h2).1
        | z :: a, h2 =>
          obtain ⟨rfl, _⟩ := List.cons.inj h2
          obtain ⟨rfl, k, hk, he⟩ := hands_only (h1 ▸ List.mem_append_right _ List.mem_cons_self :
            Exchange.hand l d ∈ _)
          cases he
          refine ⟨rfl, hg ▸ List.mem_reverse.mp hk, [], none, _, rfl, fun w hw => ?_, List.mem_cons_self⟩
          rcases List.mem_cons.mp hw with hw | hw
          · cases hw
          · obtain ⟨_, _, _, he⟩ := hands_only (ok := true) (h1 ▸ List.mem_append_left _ hw)
            cases he

theorem Enclosed.after (h : Enclosed t c) (a : List Exchange) : Enclosed (a ++ t) c := by
  obtain ⟨t1, w, t2, rfl, h1, h2⟩ := h
  exact ⟨a ++ t1, w, t2, (List.append_assoc _ _ _).symm, h1, h2⟩

theorem Gated.after (h : Gated t) (a : List Exchange) : Gated (a ++ t) := by
  obtain ⟨t1, w, t2, rfl, h1⟩ := h
  exact ⟨a ++ t1, w, t2, (List.append_assoc _ _ _).symm, h1⟩

/-- Each place that is handed over goes to a context that was just started, and is one it relies on. -/
theorem Woven.hand (h : Woven num i tr) : ∀ {t t'}, tr = t ++ .hand l c :: t' → l ∈ num.gifts c ∧ Enclosed t c := by
  induction h with
  | nil => exact fun h => by cases List.append_eq_nil_iff.mp h.symm |>.2
  | @one _ x t0 hx _ ih =>
    intro t t' h
    cases t with
    | nil => rw [(List.cons.inj h).1] at hx; exact hx.elim
    | cons y t =>
      obtain ⟨h1, h2⟩ := ih (List.cons.inj h).2
      exact ⟨h1, h2.after [y]⟩
  | @began _ ok e t0 _ ih =>
    intro t t' h
    rcases List.append_eq_append_iff.mp h with ⟨a, rfl, h2⟩ | ⟨a, h1, h2⟩
    · obtain ⟨h3, h4⟩ := ih h2
      exact ⟨h3, h4.after _⟩
    · cases a with
      | nil =>
        obtain ⟨_, h4⟩ := ih (t := []) h2.symm
        exact absurd h4.started List.not_mem_nil
      | cons z a =>
        obtain ⟨rfl, _⟩ := List.cons.inj h2
        obtain ⟨rfl, h3⟩ := hand_began h1
        exact h3
  | cut hp =>
    intro t t' h
    obtain ⟨u, hu⟩ := hp
    rw [h, List.append_assoc] at hu
    obtain ⟨rfl, h3⟩ := hand_began hu.symm
    exact h3

theorem handsTo_map (c : Ctx) : ∀ H : List Nat, handsTo c (H.map (Exchange.hand · c)) = H.reverse
  | [] => rfl
  | l :: H => by
    rw [List.map_cons, ← List.singleton_append, handsTo_append, handsTo_map c H, handsTo_hand, List.reverse_cons]

/-- A start hands over all the places the new context relies on. -/
theorem handsTo_began : handsTo c (num.began c true) = num.gifts c := by
  cases hg : num.gifts c with
  | nil => rw [began_bare hg]; rfl
  | cons g gs =>
    have h : ∀ H : List Nat, handsTo c (.lock 0 none :: .start c true :: H.map (Exchange.hand · c)) = H.reverse :=
      fun H => handsTo_map c H
    rw [began_places hg, handsTo_append, if_pos rfl, h, List.reverse_reverse, hg]
    rfl

theorem handsTo_other (h : ok = true → d ≠ c) : handsTo d (num.began c ok) = [] := by
  cases ok with
  | true =>
    refine handsTo_none fun l hl => ?_
    rcases mem_began hl with h1 | h1 | h1 | ⟨_, h1⟩ <;> cases h1
    exact h rfl rfl
  | false =>
    cases hg : num.gifts c with
    | nil => rw [began_bare hg]; rfl
    | cons g gs => rw [began_places hg]; rfl

/-- The exchanges of a start that is not over hold the gate, or there are none. -/
theorem began_cut (h : t <+: num.began c ok) (hg : ¬ Gated t) : t = [] ∨ t = num.began c ok := by
  cases hn : num.gifts c with
  | nil =>
    rw [began_bare hn] at h ⊢
    rcases List.prefix_cons_iff.mp h with h | ⟨t', rfl, h1⟩
    · exact .inl h
    · cases List.prefix_nil.mp h1
      exact .inr rfl
  | cons g gs =>
    rw [began_places hn] at h ⊢
    rcases List.prefix_concat_iff.mp h with h | h
    · exact .inr h
    · rcases List.prefix_cons_iff.mp h with h | ⟨t', rfl, h1⟩
      · exact .inl h
      · refine absurd ⟨[], none, t', rfl, fun w hw => ?_⟩ hg
        have hw := h1.subset hw
        rcases List.mem_cons.mp hw with hw | hw
        · cases hw
        · obtain ⟨_, _, _, he⟩ := hands_only hw
          cases he

/-- While the gate is open, each context that was started has the places it relies on. -/
theorem Woven.handed (h : Woven num i tr) : (startsOf tr).Nodup → ¬ Gated tr → ∀ x ∈ startsOf tr,
    handsTo x tr = num.gifts x := by
  induction h with
  | nil => exact fun _ _ _ h => by cases h
  | @one _ x t hx _ ih =>
    intro hn hg y hy
    have h1 : startsOf [x] = [] := by
      cases x with
      | start c ok => rw [show ok = false from hx]; rfl
      | _ => rfl
    have h2 : handsTo y [x] = [] := by
      cases x with
      | hand => exact hx.elim
      | _ => rfl
    rw [← List.singleton_append, startsOf_append, h1] at hn hy
    rw [← List.singleton_append, handsTo_append, h2, List.append_nil]
    exact ih hn (fun h => hg (h.after [x])) y hy
  | @began _ ok c t h ih =>
    intro hn hg y hy
    rw [startsOf_append, startsOf_began] at hn hy
    rw [handsTo_append]
    obtain ⟨_, h2, h3⟩ := List.nodup_append.mp hn
    rcases List.mem_append.mp hy with hy | hy
    · cases ok with
      | true =>
        cases List.mem_singleton.mp (show y ∈ [c] from hy)
        rw [handsTo_none (tr := t) fun l hl => ?_, List.nil_append]
        · exact handsTo_began
        · obtain ⟨t1, t2, rfl⟩ := List.append_of_mem hl
          have h4 := (h.hand rfl).2.started
          refine h3 _ (by rw [if_pos rfl]; exact List.mem_singleton_self _) _ ?_ rfl
          rw [startsOf_append]
          exact List.mem_append_left _ h4
      | false => cases hy
    · rw [ih h2 (fun h => hg (h.after _)) y hy, handsTo_other, List.append_nil]
      rintro ho rfl
      subst ho
      exact h3 _ (List.mem_singleton_self _) _ ‹_› rfl
  | @cut c ok t hp =>
    intro _ hg y hy
    rcases began_cut hp hg with rfl | rfl
    · cases hy
    · rw [startsOf_began] at hy
      split at hy
      · rename_i ho
        subst ho
        cases List.mem_singleton.mp hy
        exact handsTo_began
      · cases hy

/-- The exchanges of the end of a context without the gate. -/
theorem closing_aside {w : Nat → Nat} (h0 : 0 ∉ num.drops) (h : t <+: num.closing w) : ∀ x ∈ t, x.Aside := by
  intro x hx
  rcases List.mem_append.mp (h.subset hx) with hx | hx
  · obtain ⟨l, hl, hx⟩ := List.mem_flatMap.mp hx
    have hl : l ≠ 0 := fun he => h0 (he ▸ hl)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hl
    · rw [List.mem_singleton.mp hx]
      exact hl
  · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
    trivial

/-- The exchanges of a run are whole starts and others between them; only a run that is cut may end in a start. -/
theorem woven_of_run (hn : ∀ x, num x ≠ 0) (h0 : 0 ∉ num.drops) (h : Run num s b tr o) :
    ∀ i : Bool, (i = false → ∃ s', o = .fin s') → Woven num i tr := by
  have looks : ∀ {q n : Nat}, ∀ x ∈ missed q n, x.Aside := fun x hx => by
    rw [List.eq_of_mem_replicate hx]
    trivial
  induction h with
  | cut | wrong | startHeld | lockWrong | done => exact fun _ _ => .nil
  | ret => exact fun _ _ => List.append_nil (num.closing _) ▸ .quiet (closing_aside h0 (List.prefix_refl _)) .nil
  | @retCut _ t _ _ hp => exact fun _ _ => List.append_nil t ▸ .quiet (closing_aside h0 hp) .nil
  | askSent => exact fun _ _ => .one trivial .nil
  | looking => exact fun _ _ => List.append_nil (missed _ _) ▸ .quiet looks .nil
  | letNum _ _ ih | letLoad _ _ _ _ ih | assert _ _ ih | setNum _ _ _ ih | setLoad _ _ _ _ _ ih | free _ _ ih
  | store _ _ _ _ _ ih | iteStop _ _ _ ih | altStop _ _ _ ih | loopEnd _ _ _ ih | loopStop _ _ _ _ _ ih => exact ih
  | send _ _ ih | granted _ _ ih | refused _ _ _ ih | waited _ _ ih => exact fun i hi => .one trivial (ih i hi)
  | ask _ _ ih => exact fun i hi => .one trivial (.one trivial (ih i hi))
  | refusedOn _ _ ih => exact fun i _ => .one trivial (ih i fun _ => ⟨_, rfl⟩)
  | answered _ _ _ _ ih => exact fun i hi => .quiet looks (.one trivial (ih i hi))
  | late _ _ _ ih => exact fun i hi => .quiet looks (ih i hi)
  | lateOn _ _ ih => exact fun i _ => .quiet looks (ih i fun _ => ⟨_, rfl⟩)
  | ite _ _ _ ih1 ih2 | alt _ _ _ ih1 ih2 | loopPass _ _ _ _ _ _ _ _ ih1 ih2 =>
    exact fun i hi => (ih1 false fun _ => ⟨_, rfl⟩).app rfl (ih2 i hi)
  | loopWrong _ _ _ _ _ ih => exact fun i _ => ih i fun _ => ⟨_, rfl⟩
  | started _ ih | startRefused _ _ ih => exact fun i hi => .began (ih i hi)
  | startRefusedOn _ ih => exact fun i _ => .began (ih i fun _ => ⟨_, rfl⟩)
  | startCut hp =>
    intro i hi
    cases i with
    | true => exact .cut hp
    | false => obtain ⟨_, h⟩ := hi rfl; cases h
  | locked _ _ _ _ ih1 ih2 =>
    exact fun i hi => .one (hn _) ((ih1 false fun _ => ⟨_, rfl⟩).app rfl (.one (hn _) (ih2 i hi)))
  | lockedStop _ _ _ ih => exact fun i hi => .one (hn _) (ih i hi)
  | lockedCut _ _ ih => exact fun i _ => .one (hn _) (ih i fun _ => ⟨_, rfl⟩)

/-- A context that ended gave all its handles back. -/
theorem backs_of_run (h : Run num s b tr o) : o = .ret → ∀ l ∈ num.backs, .back l ∈ tr := by
  induction h with
  | cut | wrong | startHeld | lockWrong | done | askSent | looking | retCut | refusedOn | lateOn | loopWrong
  | startRefusedOn | startCut | lockedCut => exact nofun
  | ret => exact fun _ l hl => List.mem_append_right _ (List.mem_map_of_mem hl)
  | letNum _ _ ih | letLoad _ _ _ _ ih | assert _ _ ih | setNum _ _ _ ih | setLoad _ _ _ _ _ ih | free _ _ ih
  | store _ _ _ _ _ ih | iteStop _ _ _ ih | altStop _ _ _ ih | loopEnd _ _ _ ih | loopStop _ _ _ _ _ ih => exact ih
  | send _ _ ih | granted _ _ ih | refused _ _ _ ih | waited _ _ ih | lockedStop _ _ _ ih =>
    exact fun ho l hl => List.mem_cons_of_mem _ (ih ho l hl)
  | ask _ _ ih => exact fun ho l hl => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih ho l hl))
  | answered _ _ _ _ ih => exact fun ho l hl => List.mem_append_right _ (List.mem_cons_of_mem _ (ih ho l hl))
  | late _ _ _ ih => exact fun ho l hl => List.mem_append_right _ (ih ho l hl)
  | ite _ _ _ _ ih | alt _ _ _ _ ih | loopPass _ _ _ _ _ _ _ _ _ ih | started _ ih | startRefused _ _ ih =>
    exact fun ho l hl => List.mem_append_right _ (ih ho l hl)
  | locked _ _ _ _ _ ih =>
    exact fun ho l hl => List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (ih ho l hl)))

end Gabbro.Core.Lang.M0a
