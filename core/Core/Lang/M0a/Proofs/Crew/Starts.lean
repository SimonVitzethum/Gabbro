module

public import Core.Lang.M0a.Proofs.Crew.Team

/-
  The order of what a context does: it waits only for contexts it started, requires only points it marked or relies on,
  and starts a context only where it may rely on the points that one relies on.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

variable {num : Numbers} {s s' : Vals} {b : Body} {tr a t : List Exchange} {o : Outcome} {e : Exchange}
  {N : Nat → List Nat} {M M' S S' A B : List Nat}

/-- The points of the order the exchanges marked. -/
def marksOf (tr : List Exchange) : List Nat := tr.filterMap fun e => match e with
  | .mark p => some p
  | _ => none

theorem marksOf_append (t tr : List Exchange) : marksOf (t ++ tr) = marksOf t ++ marksOf tr := List.filterMap_append

theorem mem_marksOf {p : Nat} (h : p ∈ marksOf tr) : .mark p ∈ tr := by
  obtain ⟨e, he, h⟩ := List.mem_filterMap.mp h
  cases e <;> cases h
  exact he

/-- The exchange is in order where the points `M` are marked and the contexts `S` were started; context `c` relies on
    the points `N c`. -/
def Exchange.Due (N : Nat → List Nat) (M S : List Nat) : Exchange → Prop
  | .require p => p ∈ M
  | .wait c => c ∈ S
  | .start c _ => N c ⊆ M
  | _ => True

/-- So are the exchanges one after another. -/
def Due (N : Nat → List Nat) : List Nat → List Nat → List Exchange → Prop
  | _, _, [] => True
  | M, S, e :: t => e.Due N M S ∧ Due N (marksOf [e] ++ M) (startsOf [e] ++ S) t

theorem sub_right (h : M ⊆ M') : A ++ M ⊆ A ++ M' := fun _ hx =>
  (List.mem_append.mp hx).elim (List.mem_append_left _) fun hx => List.mem_append_right _ (h hx)

theorem sub_swap : (A ++ B) ++ M ⊆ B ++ (A ++ M) := fun x hx => by
  simp only [List.mem_append] at hx ⊢
  rcases hx with (h | h) | h
  exacts [.inr (.inl h), .inl h, .inr (.inr h)]

theorem sub_back : B ++ (A ++ M) ⊆ (A ++ B) ++ M := fun x hx => by
  simp only [List.mem_append] at hx ⊢
  rcases hx with h | h | h
  exacts [.inl (.inr h), .inl (.inl h), .inr h]

theorem Exchange.Due.mono (h : e.Due N M S) (hM : M ⊆ M') (hS : S ⊆ S') : e.Due N M' S' := by
  cases e <;> first | exact trivial | exact hM h | exact hS h | exact List.Subset.trans h hM

theorem Due.mono : ∀ {t : List Exchange} {M M' S S' : List Nat}, Due N M S t → M ⊆ M' → S ⊆ S' → Due N M' S' t
  | [], _, _, _, _, _, _, _ => trivial
  | _ :: _, _, _, _, _, h, hM, hS => ⟨h.1.mono hM hS, h.2.mono (sub_right hM) (sub_right hS)⟩

theorem Due.app : ∀ {a : List Exchange} {M S : List Nat}, Due N M S a → Due N (marksOf a ++ M) (startsOf a ++ S) t →
    Due N M S (a ++ t)
  | [], _, _, _, h => h
  | e :: a, M, S, h, h' => ⟨h.1, h.2.app (h'.mono (marksOf_append [e] a ▸ sub_swap) (startsOf_append [e] a ▸ sub_swap))⟩

theorem Due.left : ∀ {a : List Exchange} {M S : List Nat}, Due N M S (a ++ t) → Due N M S a
  | [], _, _, _ => trivial
  | _ :: _, _, _, h => ⟨h.1, h.2.left⟩

/-- What holds at an exchange of the list. -/
theorem Due.at : ∀ {a : List Exchange} {M S : List Nat}, Due N M S (a ++ e :: t) →
    e.Due N (marksOf a ++ M) (startsOf a ++ S)
  | [], _, _, h => h.1
  | x :: a, _, _, h =>
    h.2.at.mono (marksOf_append [x] a ▸ sub_back) (startsOf_append [x] a ▸ sub_back)

theorem due_missed (q : Nat) : ∀ n, Due N M S (missed q n)
  | 0 => trivial
  | n + 1 => ⟨trivial, due_missed q n⟩

theorem startsOf_missed (q : Nat) : ∀ n, startsOf (missed q n) = []
  | 0 => rfl
  | n + 1 => startsOf_missed q n

/-- Every variable for a context stands for one of `S`. -/
def Vals.Known (s : Vals) (S : List Nat) : Prop := ∀ v ∈ s, ∀ c, v.2 = .ctx c → c ∈ S

namespace Vals.Known

theorem mono (h : s.Known S) (hS : S ⊆ S') : s.Known S' := fun v hv c hc => hS (h v hv c hc)

theorem cons {x : Name} {v : Val} (h : s.Known S) (hv : ∀ c, v = .ctx c → c ∈ S) : Vals.Known ((x, v) :: s) S :=
  fun u hu => (List.mem_cons.mp hu).elim (fun he => he ▸ hv) (h u)

theorem guard {y z : Name} {w l : Nat} (h : s.Known S) : Vals.Known ((y, .word w) :: (z, .cell l) :: s) S :=
  (h.cons fun _ h => by cases h).cons fun _ h => by cases h

theorem put {x : Name} {v : Val} (hv : ∀ c, v = .ctx c → c ∈ S) : ∀ {s : Vals}, s.Known S → (s.put x v).Known S
  | [], h => h
  | y :: s, h => by
    have hs : Vals.Known s S := fun u hu => h u (List.mem_cons_of_mem _ hu)
    rw [Vals.put]
    split
    · exact hs.cons hv
    · exact fun u hu => (List.mem_cons.mp hu).elim (fun he => he ▸ h y List.mem_cons_self) (put hv hs u)

theorem set {x : Name} {v : Val} (h : s.Known S) (hv : ∀ c, v = .ctx c → c ∈ S := by nofun) : (s.put x v).Known S :=
  put hv h

theorem leave (h : s.Known S) (n : Nat) : (s.leave n).Known S := fun v hv => h v (List.mem_of_mem_drop hv)

theorem context {j : Name} {c : Nat} (h : s.Known S) (hj : s.context j = some c) : c ∈ S := by
  rw [Vals.context] at hj
  split at hj
  · rename_i hf
    cases hj
    rw [Vals.find] at hf
    obtain ⟨v, hv, he⟩ := Option.map_eq_some_iff.mp hf
    exact h v (List.mem_of_find?_eq_some hv) _ he
  · cases hj

end Vals.Known

theorem startsOf_once : ∀ tr : List Exchange, startsOf (onceOf tr) = startsOf tr
  | [] => rfl
  | e :: tr => by
    have h := startsOf_once tr
    rcases e with _ | _ | _ | _ | ⟨_, _ | _⟩ | _ | _ | _ <;> first | exact h | exact congrArg (_ :: ·) h

theorem startsOf_began (c : Nat) (ok : Bool) : startsOf (num.began c ok) = if ok then [c] else [] := by
  rw [← startsOf_once, onceOf_began]
  cases ok <;> rfl

/-- A start is in order where its points are marked, up to each of its exchanges. -/
theorem due_began {c : Nat} {ok : Bool} (hN : ∀ c, N c ⊆ M) (h : t <+: num.began c ok) : Due N M S t := by
  have key : ∀ (l : List Exchange) {M S : List Nat}, (∀ c, N c ⊆ M) → (∀ x ∈ l, x ∈ num.began c ok) → Due N M S l := by
    intro l
    induction l with
    | nil => exact fun _ _ => trivial
    | cons x l ih =>
      intro M S hN h
      refine ⟨?_, ih (fun c => List.Subset.trans (hN c) (List.subset_append_right _ _))
        fun y hy => h y (List.mem_cons_of_mem _ hy)⟩
      rcases mem_began (h x List.mem_cons_self) with rfl | rfl | rfl | ⟨_, rfl⟩
      exacts [hN _, trivial, trivial, trivial]
  exact key t hN fun x hx => h.subset hx

/-- What a context does at its end is in order. -/
theorem due_ends (h : ∀ x ∈ t, x.OfEnd) : ∀ {M S : List Nat}, Due N M S t :=
  ends_ind (P := fun t => ∀ {M S : List Nat}, Due N M S t) trivial (fun x t hx ih => ⟨by
    cases x <;> first | exact trivial | exact hx.elim, ih⟩) h

/-- What a body does is in order where all points are marked, and its variables stand for contexts it started. -/
theorem due_of_run (hN : ∀ c, N c ⊆ M) (h : Run num s b tr o) : ∀ {S : List Nat}, s.Known S →
    Due N M S tr ∧ ∀ s', o = .fin s' → s'.Known (startsOf tr ++ S) := by
  have seq : ∀ {t t' : List Exchange} {S : List Nat} {o : Outcome}, Due N M S t →
      (Due N M (startsOf t ++ S) t' ∧ ∀ s', o = .fin s' → s'.Known (startsOf t' ++ (startsOf t ++ S))) →
      Due N M S (t ++ t') ∧ ∀ s', o = .fin s' → s'.Known (startsOf (t ++ t') ++ S) := fun h h' =>
    ⟨h.app (h'.1.mono (List.subset_append_right _ _) fun _ => id), fun s' he => (h'.2 s' he).mono
      (startsOf_append _ _ ▸ sub_back)⟩
  have looks : ∀ {t : List Exchange} {S : List Nat} {o : Outcome} (q n : Nat),
      (Due N M S t ∧ ∀ s', o = .fin s' → s'.Known (startsOf t ++ S)) →
      Due N M S (missed q n ++ t) ∧ ∀ s', o = .fin s' → s'.Known (startsOf (missed q n ++ t) ++ S) := fun q n h =>
    seq (due_missed q n) (by rw [startsOf_missed]; exact h)
  have began : ∀ {c : Nat} {ok : Bool} {t : List Exchange} {S : List Nat} {o : Outcome},
      (Due N M ((if ok then [c] else []) ++ S) t ∧
        ∀ s', o = .fin s' → s'.Known (startsOf t ++ ((if ok then [c] else []) ++ S))) →
      Due N M S (num.began c ok ++ t) ∧ ∀ s', o = .fin s' → s'.Known (startsOf (num.began c ok ++ t) ++ S) :=
    fun h => seq (due_began hN (List.prefix_refl _)) (by rw [startsOf_began]; exact h)
  induction h with
  | cut | wrong => exact fun _ => ⟨trivial, nofun⟩
  | ret => exact fun _ => ⟨due_ends (closing_end (List.prefix_refl _)), nofun⟩
  | retCut _ _ hp => exact fun _ => ⟨due_ends (closing_end hp), nofun⟩
  | done => exact fun hs => ⟨trivial, fun _ h => by cases h; exact hs⟩
  | askSent => exact fun _ => ⟨⟨trivial, trivial⟩, nofun⟩
  | looking => exact fun _ => ⟨due_missed _ _, nofun⟩
  | letNum _ _ ih | letLoad _ _ _ _ ih => exact fun hs => ih (hs.cons nofun)
  | assert _ _ ih => exact fun hs => ih hs
  | setNum _ _ _ ih | setLoad _ _ _ _ _ ih | free _ _ ih
  | store _ _ _ _ _ ih => exact fun hs => ih hs.set
  | send _ _ ih => exact fun hs => ⟨⟨trivial, (ih hs).1⟩, (ih hs).2⟩
  | ask _ _ ih => exact fun hs => ⟨⟨trivial, trivial, (ih (hs.cons nofun)).1⟩, (ih (hs.cons nofun)).2⟩
  | granted _ _ ih => exact fun hs => ⟨⟨trivial, (ih (hs.cons nofun)).1⟩, (ih (hs.cons nofun)).2⟩
  | refused _ _ _ ih => exact fun hs => ⟨⟨trivial, (ih hs).1⟩, (ih hs).2⟩
  | refusedOn _ _ ih => exact fun hs => ⟨⟨trivial, (ih hs).1⟩, nofun⟩
  | answered _ _ _ _ ih =>
    exact fun hs => looks _ _ ⟨⟨trivial, (ih (hs.set.cons nofun)).1⟩, (ih (hs.set.cons nofun)).2⟩
  | late _ _ _ ih => exact fun hs => looks _ _ (ih hs.set)
  | lateOn _ _ ih => exact fun hs => looks _ _ ⟨(ih hs.set).1, nofun⟩
  | ite _ _ _ ih1 ih2 | alt _ _ _ ih1 ih2 | loopPass _ _ _ _ _ _ _ _ ih1 ih2 =>
    exact fun hs => seq (ih1 hs).1 (ih2 (((ih1 hs).2 _ rfl).leave _))
  | iteStop _ _ _ ih | altStop _ _ _ ih | loopEnd _ _ _ ih | loopStop _ _ _ _ _ ih => exact fun hs => ih hs
  | loopWrong _ _ _ _ _ ih => exact fun hs => ⟨(ih hs).1, nofun⟩
  | started _ ih =>
    intro S hs
    have h := ih ((hs.mono (List.subset_cons_self _ S)).cons fun c h => by cases h; exact List.mem_cons_self)
    exact began (ok := true) h
  | startRefused _ _ ih => exact fun hs => began (ok := false) (ih hs)
  | startRefusedOn _ ih => exact fun hs => began (ok := false) ⟨(ih hs).1, nofun⟩
  | startCut hp => exact fun _ => ⟨due_began hN hp, nofun⟩
  | startHeld | lockWrong => exact fun _ => ⟨trivial, nofun⟩
  | @locked _ _ _ _ x _ _ _ _ _ _ v _ _ _ _ _ _ _ _ ih1 ih2 =>
    intro S hs
    have h1 := ih1 hs.guard
    have h2 := ih2 ((h1.2 _ rfl).leave _)
    have h3 := seq (t' := .unlock (num x) (some v) :: _) h1.1 ⟨⟨trivial, h2.1⟩, h2.2⟩
    exact ⟨⟨trivial, h3.1⟩, h3.2⟩
  | lockedStop _ _ _ ih =>
    exact fun hs => ⟨⟨trivial, (ih hs.guard).1⟩, (ih hs.guard).2⟩
  | lockedCut _ _ ih => exact fun hs => ⟨⟨trivial, (ih hs.guard).1⟩, nofun⟩
  | waited hc _ ih => exact fun hs => ⟨⟨hs.context hc, (ih hs.set).1⟩, (ih hs.set).2⟩

theorem Body.started_more {f : Form} {on : f.on = true} {xs : List Name} {es : List Num} {b e k : Body} :
    startsOf (f.once num xs) ++ ((b.started ++ e.started ++ k.started).map Prod.fst).map num =
      ((Body.more f on xs es b e k).started.map Prod.fst).map num := by
  cases f <;> rcases xs with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl

theorem once_started : ∀ b : Body, startsOf (b.once num) = (b.started.map Prod.fst).map num
  | .done | .ret => rfl
  | .letNum _ _ _ _ k | .setNum _ _ k | .letLoad _ _ _ _ k | .setLoad _ _ _ k | .store _ _ _ k | .free _ k
  | .assert _ k | .send _ _ k | .ask _ _ _ k => once_started k
  | .alloc _ _ _ a k | .poll _ _ _ _ a k | .ite _ a k | .loop _ _ _ a k => by
    simp only [Body.once, Body.started, startsOf_append, List.map_append, once_started a, once_started k]
  | .alt _ t e k => by
    simp only [Body.once, Body.started, startsOf_append, List.map_append, once_started t, once_started e,
      once_started k]
  | .more f _ xs _ b e k => by
    rw [← Body.started_more]
    simp only [Body.once, startsOf_append, List.map_append, once_started b, once_started e, once_started k,
      List.append_assoc]

/-- A run starts its contexts in the order of the block, each at its place once. -/
theorem starts_of_run (h : Run num s b tr o) {i : Bool} (hp : b.placesOk i = true) :
    (startsOf tr).Sublist ((b.started.map Prod.fst).map num) := by
  rw [← startsOf_once, ← once_started]
  exact (once_of_run h hp).filterMap _

/-- The requirements of the points `ps`, all marked. -/
theorem due_requires : ∀ {ps M : List Nat}, ps ⊆ M → Due N M S (ps.map .require)
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨h List.mem_cons_self, due_requires fun _ hx => h (List.mem_cons_of_mem _ hx)⟩

/-- The initialisation of static variables that name only earlier ones. -/
theorem due_opening {point : Name → Nat} : ∀ {l : List Static} {n : Nat} {M S : List Nat} {xs : List Name},
    (∀ x ∈ xs, point x ∈ M) → (∀ i s, l[i]? = some s → 0 < point s.name ∧ point s.name ≤ n + i) →
    (∀ i, 0 < i → i < n → i ∈ M) → staticsOrdered xs l = true → Due N M S (openingFrom point n l)
  | [], _, _, _, _, _, _, _, _ => trivial
  | s :: l, n, M, S, xs, hx, hl, hn, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rw [openingFrom, show s.after.map (fun x => Exchange.require (point x)) = (s.after.map point).map .require from
      List.map_map.symm]
    refine Due.app (due_requires fun p hp => ?_) ⟨trivial, due_opening (xs := s.name :: xs) (fun x h => ?_)
        (fun i u hu => ?_)
      (fun i h0 hi => ?_) h2⟩
    · obtain ⟨x, h, rfl⟩ := List.mem_map.mp hp
      exact hx x (List.contains_iff_mem.mp (List.all_eq_true.mp h1 x h))
    · rcases List.mem_cons.mp h with rfl | h
      · have := hl 0 s rfl
        rcases Nat.lt_or_eq_of_le this.2 with h | h
        · exact List.mem_append_right _ (List.mem_append_right _ (hn _ this.1 h))
        · rw [h]
          exact List.mem_cons_self
      · exact List.mem_append_right _ (List.mem_append_right _ (hx x h))
    · have := hl (i + 1) u hu
      exact ⟨this.1, by omega⟩
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | h
      · exact List.mem_append_right _ (List.mem_append_right _ (hn _ h0 h))
      · rw [h]
        exact List.mem_cons_self

theorem marks_opening {point : Name → Nat} : ∀ {l : List Static} {n i : Nat}, n ≤ i → i < n + l.length →
    i ∈ marksOf (openingFrom point n l)
  | [], _, _, h, h' => absurd h' (Nat.not_lt.mpr h)
  | s :: l, n, i, h, h' => by
    rw [openingFrom, marksOf_append]
    refine List.mem_append_right _ ?_
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact List.mem_cons_of_mem _ (marks_opening h (by rw [List.length_cons] at h'; omega))
    · rw [h]
      exact List.mem_cons_self

end Gabbro.Core.Lang.M0a
