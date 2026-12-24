module

public import Core.Lang.M0a.Proofs.Run.Ready

/-
  An answer is used up by the look that finds it, and a question is asked once in a run: no look for it comes after the
  answer was found.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

variable {num : Numbers} {s s' : Vals} {A L L' N N' : List Nat} {t tr : List Exchange} {q : Nat} {b : Body}

/-- The question whose answer a value waits for. -/
def Val.waits : Val → List Nat
  | .ans q => [q]
  | _ => []

/-- The questions whose answers the variables wait for. -/
def Vals.waits : Vals → List Nat
  | [] => []
  | v :: s => v.2.waits ++ Vals.waits s

/-- `A` are the questions answered, `L` those waited for and `N` those still to ask: no two have one in common. -/
structure Clean (A L N : List Nat) : Prop where
  waits : L.Nodup
  asks : N.Nodup
  apart : ∀ q ∈ L, q ∉ N
  waitsNew : ∀ q ∈ L, q ∉ A
  asksNew : ∀ q ∈ N, q ∉ A

/-- What the exchanges `tr` of a block leave: `L` was waited for before, and `N` are its own questions. -/
structure Leaves (A L N : List Nat) (tr : List Exchange) (s : Vals) : Prop where
  waits : s.waits.Nodup
  among : ∀ q ∈ s.waits, q ∈ L ∨ q ∈ N
  fresh : ∀ q ∈ s.waits, q ∉ answered A tr
  answered : ∀ q ∈ answered A tr, q ∈ A ∨ q ∈ L ∨ q ∈ N

theorem Clean.sub (h : Clean A L N) (hl : L'.Sublist L) (hn : N'.Sublist N) : Clean A L' N' :=
  ⟨h.waits.sublist hl, h.asks.sublist hn, fun q hq hq' => h.apart q (hl.subset hq) (hn.subset hq'),
    fun q hq => h.waitsNew q (hl.subset hq), fun q hq => h.asksNew q (hn.subset hq)⟩

theorem Leaves.mono (h : Leaves A L N tr s) (hl : L ⊆ L') (hn : N ⊆ N') : Leaves A L' N' tr s :=
  ⟨h.waits, fun q hq => (h.among q hq).imp (hl ·) (hn ·), h.fresh,
    fun q hq => (h.answered q hq).imp_right fun h => h.imp (hl ·) (hn ·)⟩

theorem steady_join : ∀ {A : List Nat} {t : List Exchange}, Steady A t → Steady (answered A t) tr → Steady A (t ++ tr)
  | _, [], _, h => h
  | _, .look _ (some _) :: t, h, h' => steady_join (t := t) h h'
  | _, .look _ none :: t, h, h' => ⟨h.1, steady_join (t := t) h.2 h'⟩
  | _, .send .. :: t, h, h' | _, .ask _ :: t, h, h' | _, .room .. :: t, h, h'
  | _, .start .. :: t, h, h' | _, .wait _ :: t, h, h' | _, .mark _ :: t, h, h' | _, .require _ :: t, h, h'
  | _, .hand .. :: t, h, h'
  | _, .back _ :: t, h, h'
  | _, .lock .. :: t, h, h' | _, .unlock .. :: t, h, h' =>
    steady_join (t := t) h h'

/-- None of the exchanges looks for an answer. -/
def Still (l : List Exchange) : Prop := ∀ x ∈ l, ∀ q a, x ≠ .look q a

theorem Still.steady : ∀ {l : List Exchange}, Still l → ∀ A, Steady A l ∧ answered A l = A
  | [], _, _ => ⟨trivial, rfl⟩
  | x :: l, h, A => by
    have ih := Still.steady (l := l) (fun y hy => h y (List.mem_cons_of_mem _ hy)) A
    cases x with
    | look q a => exact absurd rfl (h _ List.mem_cons_self q a)
    | _ => exact ih

/-- The exchanges of a start. -/
theorem mem_began {num : Numbers} {c : Nat} {ok : Bool} {x : Exchange} (h : x ∈ num.began c ok) :
    x = .start c ok ∨ x = .lock 0 none ∨ x = .unlock 0 none ∨ ∃ l, x = .hand l c := by
  unfold Numbers.began at h
  split at h
  · exact .inl (List.mem_singleton.mp h)
  · rcases List.mem_cons.mp h with h | h
    · exact .inr (.inl h)
    · rcases List.mem_cons.mp h with h | h
      · exact .inl h
      · rcases List.mem_append.mp h with h | h
        · split at h
          · obtain ⟨l, _, h⟩ := List.mem_map.mp h
            exact .inr (.inr (.inr ⟨l, h.symm⟩))
          · cases h
        · exact .inr (.inr (.inl (List.mem_singleton.mp h)))

theorem began_still (num : Numbers) (c : Nat) (ok : Bool) : Still (num.began c ok) := fun _ hx _ _ he => by
  rcases mem_began hx with h | h | h | ⟨_, h⟩ <;> cases he.symm.trans h

theorem missed_steady (h : q ∉ A) : ∀ n, Steady A (missed q n)
  | 0 => trivial
  | n + 1 => ⟨h, missed_steady h n⟩

theorem missed_answered : ∀ n, answered A (missed q n) = A
  | 0 => rfl
  | n + 1 => missed_answered n

theorem waits_drop : ∀ (n : Nat) (s : Vals), (Vals.waits (s.drop n)).Sublist s.waits
  | 0, _ => .refl _
  | _ + 1, [] => .refl _
  | n + 1, _ :: s => (waits_drop n s).trans (List.sublist_append_right _ _)

theorem waits_leave (n : Nat) (s : Vals) : (s.leave n).waits.Sublist s.waits := waits_drop _ s

/-- A new value that waits for nothing. -/
theorem waits_put {x : Name} {v : Val} : ∀ (s : Vals) (_ : v.waits = [] := by rfl), (s.put x v).waits.Sublist s.waits
  | [], _ => .refl _
  | y :: s, hv => by
    rw [Vals.put]
    split
    · rw [Vals.waits, Vals.waits, hv]
      exact List.sublist_append_right _ _
    · exact (List.Sublist.refl _).append (waits_put s hv)

theorem quest_ans {x : Name} (h : s.quest x = some q) : s.find x = some (.ans q) := by
  rw [Vals.quest] at h
  split at h
  · rename_i r h1
    cases h
    exact h1
  · cases h

theorem find_waits {x : Name} : ∀ {s : Vals}, s.find x = some (.ans q) → q ∈ s.waits
  | [], h => by cases h
  | y :: s, h => by
    rw [Vals.find, List.find?_cons] at h
    split at h
    · have h2 : y.2 = .ans q := Option.some.inj h
      rw [Vals.waits, h2]
      exact List.mem_append_left _ List.mem_cons_self
    · exact List.mem_append_right _ (find_waits (x := x) h)

theorem quest_waits {x : Name} (h : s.quest x = some q) : q ∈ s.waits := find_waits (quest_ans h)

/-- A taken answer is waited for no more. -/
theorem waits_gone {x : Name} : ∀ {s : Vals}, s.find x = some (.ans q) → s.waits.Nodup → q ∉ (s.put x .gone).waits
  | [], h, _ => by cases h
  | y :: s, h, hn => by
    rw [Vals.find, List.find?_cons] at h
    rw [Vals.put]
    split at h
    · rename_i hx
      have h2 : y.2 = .ans q := Option.some.inj h
      rw [if_pos hx]
      rw [Vals.waits, h2] at hn
      exact (List.nodup_cons.mp hn).1
    · rename_i hx
      rw [if_neg (by rw [hx]; exact nofun)]
      have hd := List.nodup_append.mp hn
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hd.2.2 q hm q (find_waits (x := x) h) rfl
      · exact waits_gone (x := x) h hd.2.1 hm

theorem placesOk_asked : ∀ {b : Body}, b.placesOk true = true → b.asked = []
  | .done, _ | .ret, _ => rfl
  | .alloc _ _ _ _ _, h | .ask _ _ _ _, h => by cases h
  | .more f _ _ _ b e k, h => by
    have h := Bool.and_eq_true_iff.mp h
    have h' := Bool.and_eq_true_iff.mp h.1
    have h'' := Bool.and_eq_true_iff.mp h'.1
    rw [Body.asked, placesOk_asked (b := b) h''.2, placesOk_asked (b := e) h'.2, placesOk_asked (b := k) h.2]
    rfl
  | .letNum _ _ _ _ k, h | .letLoad _ _ _ _ k, h | .store _ _ _ k, h | .free _ k, h | .setNum _ _ k, h
  | .setLoad _ _ _ k, h | .assert _ k, h | .send _ _ k, h => placesOk_asked (b := k) h
  | .poll _ _ _ _ a k, h | .ite _ a k, h | .loop _ _ _ a k, h => by
    have h := Bool.and_eq_true_iff.mp h
    rw [Body.asked, placesOk_asked (b := a) h.1, placesOk_asked (b := k) h.2]
    rfl
  | .alt _ t e k, h => by
    have h := Bool.and_eq_true_iff.mp h
    have h' := Bool.and_eq_true_iff.mp h.1
    rw [Body.asked, placesOk_asked (b := t) h'.1, placesOk_asked (b := e) h'.2, placesOk_asked (b := k) h.2]
    rfl

/-- After a block with the questions `N`, those of the next are new again. -/
theorem Leaves.clean (h : Leaves A L N tr s) (hc : Clean A L N) (hc' : Clean A L N') (hn : ∀ q ∈ N, q ∉ N') (n : Nat) :
    Clean (M0a.answered A tr) (s.leave n).waits N' :=
  Clean.sub ⟨h.waits, hc'.asks, fun q hq hq' => (h.among q hq).elim (hc'.apart q · hq') (hn q · hq'), h.fresh,
    fun q hq hq' => (h.answered q hq').elim (hc'.asksNew q hq) fun h => h.elim (hc'.apart q · hq) (hn q · hq)⟩
    (waits_leave n s) (.refl _)

theorem Leaves.append {n : Nat} (h : Leaves A L N t s)
    (h' : Leaves (M0a.answered A t) (s.leave n).waits N' tr s') :
    Leaves A L (N ++ N') (t ++ tr) s' := by
  have back : ∀ q ∈ (s.leave n).waits, q ∈ L ∨ q ∈ N ++ N' := fun q hq =>
    (h.among q ((waits_leave n s).subset hq)).imp_right (List.mem_append_left _)
  refine ⟨h'.waits, fun q hq => (h'.among q hq).elim (back q) fun h => .inr (List.mem_append_right _ h),
    by rw [answered_append]; exact h'.fresh, fun q hq => ?_⟩
  rw [answered_append] at hq
  rcases h'.answered q hq with h1 | h1 | h1
  · exact (h.answered q h1).imp_right fun h => h.imp_right (List.mem_append_left _)
  · exact .inr (back q h1)
  · exact .inr (.inr (List.mem_append_right _ h1))

theorem steady_ends {A : List Nat} {t : List Exchange} (h : ∀ x ∈ t, x.OfEnd) : Steady A t :=
  ends_ind (P := Steady A) trivial (fun x t hx ih => by cases x <;> first | exact ih | exact hx.elim) h

theorem answered_ends {A : List Nat} {t : List Exchange} (h : ∀ x ∈ t, x.OfEnd) : answered A t = A :=
  ends_ind (P := fun t => answered A t = A) rfl (fun x t hx ih => by cases x <;> first | exact ih | exact hx.elim) h

/-- The looks of a run that began with nothing in common between the questions answered, waited for and to ask. -/
theorem run_steady {tr : List Exchange} {o : Outcome} (h : Run num s b tr o) : ∀ {A : List Nat} {i : Bool},
    b.placesOk i = true → Clean A s.waits (b.asked.map num) →
    Steady A tr ∧ ∀ s', o = .fin s' → Leaves A s.waits (b.asked.map num) tr s' := by
  -- a form that finds no answer and leaves no more to wait for
  have pass : ∀ {s1 s : Vals} {k : Body} {tr tr' : List Exchange} {o : Outcome} {A : List Nat} {i : Bool}
      {N : List Nat},
      (∀ {A : List Nat} {i : Bool}, k.placesOk i = true → Clean A s1.waits (k.asked.map num) →
        Steady A tr ∧ ∀ s', o = .fin s' → Leaves A s1.waits (k.asked.map num) tr s') →
      k.placesOk i = true → s1.waits.Sublist s.waits → (k.asked.map num).Sublist N → Clean A s.waits N →
      (Steady A tr → Steady A tr') → answered A tr' = answered A tr →
      Steady A tr' ∧ ∀ s', o = .fin s' → Leaves A s.waits N tr' s' := by
    intro s1 s k tr tr' o A i N ih hp hs hk hc ht ha
    obtain ⟨h1, h2⟩ := ih hp (hc.sub hs hk)
    refine ⟨ht h1, fun s' he => ?_⟩
    obtain ⟨h3, h4, h5, h6⟩ := (h2 s' he).mono hs.subset hk.subset
    exact ⟨h3, h4, by rw [ha]; exact h5, by rw [ha]; exact h6⟩
  -- a block and what comes after it
  have seq : ∀ {s s' : Vals} {k : Body} {t tr : List Exchange} {o : Outcome} {A : List Nat} {i : Bool} {N : List Nat},
      Steady A t → Leaves A s.waits N t s' →
      (∀ {A : List Nat} {i : Bool}, k.placesOk i = true → Clean A (s'.leave s.length).waits (k.asked.map num) →
        Steady A tr ∧ ∀ u, o = .fin u → Leaves A (s'.leave s.length).waits (k.asked.map num) tr u) →
      k.placesOk i = true → Clean A s.waits (N ++ k.asked.map num) →
      Steady A (t ++ tr) ∧ ∀ u, o = .fin u → Leaves A s.waits (N ++ k.asked.map num) (t ++ tr) u := by
    intro s s' k t tr o A i N h1 h2 ih hp hc
    have hd := List.nodup_append.mp hc.asks
    obtain ⟨h3, h4⟩ := ih hp (h2.clean (hc.sub (.refl _) (List.sublist_append_left _ _))
      (hc.sub (.refl _) (List.sublist_append_right _ _)) (fun q hq hq' => hd.2.2 q hq q hq' rfl) s.length)
    exact ⟨steady_join h1 h3, fun u he => h2.append (h4 u he)⟩
  have stops : ∀ {o : Outcome} {P : Vals → Prop}, o.stops → ∀ s', o = .fin s' → P s' := fun ho s' he => by
    rw [he] at ho
    exact ho.elim
  induction h with
  | cut | wrong | askSent | startHeld | lockWrong => exact fun _ _ => ⟨trivial, nofun⟩
  | ret => exact fun _ _ => ⟨steady_ends (closing_end (List.prefix_refl _)), nofun⟩
  | retCut _ _ hp => exact fun _ _ => ⟨steady_ends (closing_end hp), nofun⟩
  | done =>
    intro A i _ hc
    exact ⟨trivial, fun s' he => by
      cases he
      exact ⟨hc.waits, fun q hq => .inl hq, hc.waitsNew, fun q hq => .inl hq⟩⟩
  | letNum _ _ ih | letLoad _ _ _ _ ih | assert _ _ ih | send _ _ ih =>
    exact fun hp hc => pass ih hp (.refl _) (.refl _) hc id rfl
  | setNum _ _ _ ih | setLoad _ _ _ _ _ ih | store _ _ _ _ _ ih | free _ _ ih =>
    exact fun hp hc => pass ih hp (waits_put _) (.refl _) hc id rfl
  | granted _ _ ih =>
    intro A i hp hc
    rw [Body.asked, List.map_append] at hc ⊢
    exact pass ih (Bool.and_eq_true_iff.mp hp).2 (.refl _) (List.sublist_append_right _ _) hc id rfl
  | started _ ih =>
    intro A i hp hc
    rw [Body.asked, List.map_append] at hc ⊢
    obtain ⟨h1, h2⟩ := (began_still num _ true).steady A
    exact pass ih (Bool.and_eq_true_iff.mp hp).2 (.refl _) (List.sublist_append_right _ _) hc
      (fun h => steady_join h1 (h2.symm ▸ h)) (by rw [answered_append, h2])
  | startCut hp => exact fun _ _ => ⟨(Still.steady (fun x hx => began_still num _ _ x (hp.subset hx)) _).1, nofun⟩
  | waited _ _ ih =>
    intro A i hp hc
    rw [Body.asked, List.map_append] at hc ⊢
    exact pass ih (Bool.and_eq_true_iff.mp hp).2 (waits_put _) (List.sublist_append_right _ _) hc id rfl
  | startRefused _ ho ih | startRefusedOn _ ih =>
    intro A i hp hc
    rw [Body.asked, List.map_append, List.map_append] at hc
    have h1 := (ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1).2 (hc.sub (.refl _)
      ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _)))).1
    obtain ⟨h2, h3⟩ := (began_still num _ false).steady A
    have h1 := steady_join h2 (h3.symm ▸ h1)
    first
      | exact ⟨h1, stops ho⟩
      | exact ⟨h1, nofun⟩
  | @locked s s' _ _ x _ _ b e k _ v _ _ tr' _ _ _ _ _ ih1 ih2 =>
    intro A i hp hc
    obtain ⟨hp, hk⟩ := Bool.and_eq_true_iff.mp hp
    rw [Body.asked, List.map_append] at hc ⊢
    have hb : (b.asked.map num).Sublist ((b.asked ++ e.asked).map num) := (List.sublist_append_left _ _).map _
    obtain ⟨h1, h2⟩ := ih1 (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1).2
      (hc.sub (.refl _) (hb.trans (List.sublist_append_left _ _)))
    obtain ⟨h3, h4⟩ := seq (s := s) (tr := .unlock (num x) (some v) :: tr')
      h1 ((h2 s' rfl).mono (List.Subset.refl _) hb.subset) (fun hp hc =>
      let ⟨h1, h2⟩ := ih2 hp hc
      ⟨h1, fun u he => let ⟨a, b, c, d⟩ := h2 u he; ⟨a, b, c, d⟩⟩) hk hc
    exact ⟨h3, fun u he => let ⟨a, b, c, d⟩ := h4 u he; ⟨a, b, c, d⟩⟩
  | lockedStop _ _ ho ih | lockedCut _ _ ih =>
    intro A i hp hc
    rw [Body.asked, List.map_append, List.map_append] at hc
    have h1 := (ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1).1).2
      (hc.sub (.refl _) ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))).1
    first
      | exact ⟨h1, stops ho⟩
      | exact ⟨h1, nofun⟩
  | refused _ _ ho ih | refusedOn _ _ ih =>
    intro A i hp hc
    rw [Body.asked, List.map_append] at hc
    have h1 := (ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1).2
      (hc.sub (.refl _) (List.sublist_append_left _ _))).1
    first
      | exact ⟨h1, stops ho⟩
      | exact ⟨h1, nofun⟩
  | @ask s x q _ k _ tr o _ _ ih =>
    intro A i hp hc
    have hn := List.nodup_cons.mp hc.asks
    have h1 : Clean A (num q :: s.waits) (k.asked.map num) :=
      ⟨List.nodup_cons.mpr ⟨fun h => hc.apart _ h List.mem_cons_self, hc.waits⟩, hn.2,
        fun r hr => (List.mem_cons.mp hr).elim (fun he => he ▸ hn.1) fun hr hr' =>
          hc.apart r hr (List.mem_cons_of_mem _ hr'),
        fun r hr => (List.mem_cons.mp hr).elim (fun he => he ▸ hc.asksNew _ List.mem_cons_self) (hc.waitsNew r),
        fun r hr => hc.asksNew r (List.mem_cons_of_mem _ hr)⟩
    obtain ⟨h2, h3⟩ := ih (Bool.and_eq_true_iff.mp hp).2 h1
    refine ⟨h2, fun s' he => ?_⟩
    have h4 := h3 s' he
    have turn : ∀ {r}, r ∈ num q :: s.waits ∨ r ∈ k.asked.map num → r ∈ s.waits ∨ r ∈ num q :: k.asked.map num :=
      fun h => h.elim (fun h => (List.mem_cons.mp h).elim (fun h => .inr (h ▸ List.mem_cons_self)) .inl)
        fun h => .inr (List.mem_cons_of_mem _ h)
    exact ⟨h4.waits, fun r hr => turn (h4.among r hr), h4.fresh, fun r hr => (h4.answered r hr).imp_right turn⟩
  | @answered s x p _ n q j w h k tr o hq _ _ _ ih =>
    intro A i hp hc
    rw [Body.asked, List.map_append] at hc ⊢
    have hw := quest_waits hq
    have hs : (s.put p .gone).waits.Sublist s.waits := waits_put s
    have hk : (k.asked.map num).Sublist (h.asked.map num ++ k.asked.map num) := List.sublist_append_right _ _
    have h1 := hc.sub hs hk
    have h2 : Clean (q :: A) (s.put p .gone).waits (k.asked.map num) :=
      ⟨h1.waits, h1.asks, h1.apart,
        fun r hr hr' => (List.mem_cons.mp hr').elim (fun he => waits_gone (quest_ans hq) hc.waits (he ▸ hr))
            (h1.waitsNew r hr),
        fun r hr hr' => (List.mem_cons.mp hr').elim (fun he => hc.apart q hw (hk.subset (he ▸ hr))) (h1.asksNew r hr)⟩
    obtain ⟨h3, h4⟩ := ih (Bool.and_eq_true_iff.mp hp).2 h2
    refine ⟨steady_join (missed_steady (hc.waitsNew q hw) j) (by rw [missed_answered]; exact h3), fun s' he => ?_⟩
    have h5 : answered A (missed q j ++ .look q (some w) :: tr) = answered (q :: A) tr := by
      rw [answered_append, missed_answered]
      rfl
    obtain ⟨h6, h7, h8, h9⟩ := (h4 s' he).mono hs.subset hk.subset
    refine ⟨h6, h7, by rw [h5]; exact h8, fun r hr => ?_⟩
    rw [h5] at hr
    rcases h9 r hr with h | h
    · exact (List.mem_cons.mp h).elim (fun he => .inr (.inl (he ▸ hw))) .inl
    · exact .inr h
  | @late s x p _ n q h k tr o hq _ ho ih =>
    intro A i hp hc
    rw [Body.asked, List.map_append] at hc
    have h1 := (ih (Bool.and_eq_true_iff.mp hp).1 (hc.sub (waits_put s) (List.sublist_append_left _ _))).1
    exact ⟨steady_join (missed_steady (hc.waitsNew q (quest_waits hq)) n) (by rw [missed_answered]; exact h1), stops ho⟩
  | @lateOn s _ x p _ n q h k tr hq _ ih =>
    intro A i hp hc
    rw [Body.asked, List.map_append] at hc
    have h1 := (ih (Bool.and_eq_true_iff.mp hp).1 (hc.sub (waits_put s) (List.sublist_append_left _ _))).1
    exact ⟨steady_join (missed_steady (hc.waitsNew q (quest_waits hq)) n) (by rw [missed_answered]; exact h1), nofun⟩
  | looking hq _ => exact fun _ hc => ⟨missed_steady (hc.waitsNew _ (quest_waits hq)) _, nofun⟩
  | @ite s s' _ b t k _ _ _ _ _ _ ih1 ih2 =>
    intro A i hp hc
    have hp := Bool.and_eq_true_iff.mp hp
    rw [Body.asked, List.map_append] at hc ⊢
    have hl := List.sublist_append_left (t.asked.map num) (k.asked.map num)
    cases b with
    | true =>
      obtain ⟨h1, h2⟩ := ih1 hp.1 (hc.sub (.refl _) hl)
      exact seq h1 (h2 s' rfl) ih2 hp.2 hc
    | false =>
      obtain ⟨h1, h2⟩ := ih1 (i := i) rfl (hc.sub (.refl _) (List.nil_sublist _))
      exact seq h1 ((h2 s' rfl).mono (List.Subset.refl _) (List.nil_subset _)) ih2 hp.2 hc
  | @iteStop s _ b t k _ _ _ _ ho ih =>
    intro A i hp hc
    rw [Body.asked, List.map_append] at hc
    cases b with
    | true => exact ⟨(ih (Bool.and_eq_true_iff.mp hp).1 (hc.sub (.refl _) (List.sublist_append_left _ _))).1, stops ho⟩
    | false => exact ⟨(ih (i := i) rfl (hc.sub (.refl _) (List.nil_sublist _))).1, stops ho⟩
  | @alt s s' _ b t e k _ _ _ _ _ _ ih1 ih2 =>
    intro A i hp hc
    have hp := Bool.and_eq_true_iff.mp hp
    have hp1 := Bool.and_eq_true_iff.mp hp.1
    rw [Body.asked, List.map_append] at hc ⊢
    have hl := List.sublist_append_left ((t.asked ++ e.asked).map num) (k.asked.map num)
    cases b with
    | true =>
      have ht : (t.asked.map num).Sublist ((t.asked ++ e.asked).map num) := (List.sublist_append_left _ _).map _
      obtain ⟨h1, h2⟩ := ih1 hp1.1 (hc.sub (.refl _) (ht.trans hl))
      exact seq h1 ((h2 s' rfl).mono (List.Subset.refl _) ht.subset) ih2 hp.2 hc
    | false =>
      have ht : (e.asked.map num).Sublist ((t.asked ++ e.asked).map num) := (List.sublist_append_right _ _).map _
      obtain ⟨h1, h2⟩ := ih1 hp1.2 (hc.sub (.refl _) (ht.trans hl))
      exact seq h1 ((h2 s' rfl).mono (List.Subset.refl _) ht.subset) ih2 hp.2 hc
  | @altStop s _ b t e k _ _ _ _ ho ih =>
    intro A i hp hc
    have hp1 := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1
    rw [Body.asked, List.map_append] at hc
    have hl := List.sublist_append_left ((t.asked ++ e.asked).map num) (k.asked.map num)
    cases b with
    | true => exact ⟨(ih hp1.1 (hc.sub (.refl _) (((List.sublist_append_left _ _).map _).trans hl))).1, stops ho⟩
    | false => exact ⟨(ih hp1.2 (hc.sub (.refl _) (((List.sublist_append_right _ _).map _).trans hl))).1, stops ho⟩
  | loopEnd _ _ _ ih =>
    intro A i hp hc
    rw [Body.asked, List.map_append] at hc ⊢
    exact pass ih (Bool.and_eq_true_iff.mp hp).2 (.refl _) (List.sublist_append_right _ _) hc id rfl
  | @loopPass s s' _ _ _ b _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
    intro A i hp hc
    have hb := (Bool.and_eq_true_iff.mp hp).1
    rw [placesOk_asked hb] at ih1
    obtain ⟨h1, h2⟩ := ih1 hb (hc.sub (.refl _) (List.nil_sublist _))
    exact seq h1 (h2 s' rfl) ih2 hp hc
  | loopStop _ _ _ _ ho ih =>
    intro A i hp hc
    rw [Body.asked, List.map_append] at hc
    exact ⟨(ih (Bool.and_eq_true_iff.mp hp).1 (hc.sub (.refl _) (List.sublist_append_left _ _))).1, stops ho⟩
  | loopWrong _ _ _ _ _ ih =>
    intro A i hp hc
    rw [Body.asked, List.map_append] at hc
    exact ⟨(ih (Bool.and_eq_true_iff.mp hp).1 (hc.sub (.refl _) (List.sublist_append_left _ _))).1, nofun⟩

end Gabbro.Core.Lang.M0a
