module

public import Core.Lang.M0a.Proofs.Front.Latches
public import Core.Lang.M0a.Header
public import Core.Lang.M0a.Proofs.Place.Closed
public import Core.Lang.M0a.Proofs.Text.Ruled
public import Core.Lang.M0a.Proofs.Decls.Ends
public import Core.Lang.M0a.Proofs.Decls.Forms

/-
  No line of a translated program stops another context, so each of its instructions is one of those the runs of
  several contexts are proved for.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The instruction line stops no other context, and is of no lock: a program without locks has only such lines. -/
def Atom.Tame : Atom → Prop
  | .more (.preempt _) _ | .more (.lock ..) _ | .more (.unlock _) _ | .more (.allocL ..) _ | .more (.share ..) _
  | .more (.pick ..) _ | .more (.grant ..) _ => False
  | _ => True

/-- No line of the tree stops another context or is of a lock. -/
def KCode.Tame (k : KCode) : Prop := k.All Atom.Tame

section all

variable {P : Atom → Prop} {vs : Homes} {k : KCode}

theorem KCode.All.app {m : KCode} (h : m.All P) : ∀ {k : KCode}, k.All P → (k.app m).All P
  | .done, _ => h
  | .set _ _ k, h' => h.app (k := k) h'
  | .atom _ _, h' | .cond _ _ _, h' | .loop _ _ _, h' => ⟨h'.1, h.app h'.2⟩
  | .alt _ _ _ _, h' => ⟨h'.1, h'.2.1, h.app h'.2.2⟩

theorem KCode.All.of_app {m : KCode} : ∀ {k : KCode}, (k.app m).All P → k.All P ∧ m.All P
  | .done, h => ⟨trivial, h⟩
  | .set _ _ k, h => KCode.All.of_app (k := k) h
  | .atom _ _, h => ⟨⟨h.1, (KCode.All.of_app h.2).1⟩, (KCode.All.of_app h.2).2⟩
  | .cond _ _ _, h | .loop _ _ _, h => ⟨⟨h.1, (KCode.All.of_app h.2).1⟩, (KCode.All.of_app h.2).2⟩
  | .alt _ _ _ _, h => ⟨⟨h.1, h.2.1, (KCode.All.of_app h.2.2).1⟩, (KCode.All.of_app h.2.2).2⟩

theorem KCode.All.mono {Q : Atom → Prop} (h : ∀ a, P a → Q a) : ∀ {k : KCode}, k.All P → k.All Q
  | .done, _ => trivial
  | .set _ _ k, h' => KCode.All.mono h (k := k) h'
  | .atom _ _, h' => ⟨h _ h'.1, h'.2.mono h⟩
  | .cond _ _ _, h' | .loop _ _ _, h' => ⟨h'.1.mono h, h'.2.mono h⟩
  | .alt _ _ _ _, h' => ⟨h'.1.mono h, h'.2.1.mono h, h'.2.2.mono h⟩

theorem test_all {r : Nat} (h : k.All P) (c : Cond) : (c.test vs r k).All P := by
  have more : ∀ cs : List Cmp, (testMore vs r k cs).All P := by
    intro cs
    induction cs with
    | nil => exact h
    | cons c cs ih => exact ⟨trivial, ih⟩
  exact more c.more

variable (hP : ∀ a : Atom, a.Plain → P a)

include hP

theorem assertAll_all (h : k.All P) : ∀ (n : Nat) (cs : List Cond), (assertAll vs n cs k).All P
  | _, [] => h
  | n, c :: cs => test_all (k := .atom (.assert n) _) ⟨hP _ trivial, assertAll_all h (n + 1) cs⟩ c

theorem measureEnd_all {m : Num} {x n : Nat} (h : k.All P) : (measureEnd vs m x n k).All P := by
  rw [measureEnd]
  split
  · exact ⟨hP _ trivial, h⟩
  · exact ⟨hP _ trivial, hP _ trivial, h⟩

omit hP in
theorem measureStart_all {m : Num} {x : Nat} (h : k.All P) : (measureStart vs m x k).All P := by
  rw [measureStart]
  split
  · exact h
  · exact h

omit hP in
/-- `P` holds of every line of a thin form of a body whose locks are among `T`. -/
structure ThinLines (P : Atom → Prop) (num : Numbers) (T : List Name) : Prop where
  spawn : ∀ s c d h, P (.more (.spawn s c d) h)
  join : ∀ c h, P (.more (.join c) h)
  lock : ∀ x ∈ T, ∀ h, P (.more (.lock (num x) (num x)) h)
  unlock : ∀ x ∈ T, ∀ h, P (.more (.unlock (num x)) h)
  gate : ∀ c, num.gifts c ≠ [] → ∀ h, P (.more (.lock 0 0) h)
  leave : ∀ c, num.gifts c ≠ [] → ∀ h, P (.more (.unlock 0) h)
  share : ∀ c, ∀ l ∈ num.gifts c, ∀ n h, P (.more (.share l n) h)
  take : ∀ l ∈ num.drops, ∀ h, P (.more (.lock l l) h)
  drop : ∀ l ∈ num.drops, P (.free l) ∧ ∀ h, P (.more (.unlock l) h)
  give : ∀ l ∈ num.backs, ∀ n h, P (.more (.grant l n) h)

omit hP in
theorem spawnLines_all {num : Numbers} {T : List Name} (hT : ThinLines P num T) (hk : k.All P) (c n : Nat)
    (h : (Extra.spawn (n + 1) n 0).on = true) : (spawnLines num c n h k).All P := by
  unfold spawnLines
  split
  · exact ⟨hT.spawn .., hk⟩
  · rename_i l ls he
    have hne : num.gifts c ≠ [] := fun h => nomatch he.symm.trans h
    have shares : ∀ ls : List Nat, (∀ l ∈ ls, l ∈ num.gifts c) → (shareAll n ls).All P := by
      intro ls
      induction ls with
      | nil => exact fun _ => trivial
      | cons l ls ih =>
        exact fun h => ⟨hT.share c l (h l List.mem_cons_self) _ _, ih fun i hi => h i (List.mem_cons_of_mem _ hi)⟩
    exact ⟨hT.gate c hne _, hT.spawn .., shares _ fun i hi => he ▸ List.mem_reverse.mp hi, hT.leave c hne _, hk⟩

omit hP in
theorem ThinLines.two {num : Numbers} {T : List Name} {m b k : Body} (h : m.plain = true ∧ num.Bare ∨
    ThinLines P num T ∧ m.takes ⊆ T)
    (h1 : m.plain = (b.plain && k.plain)) (h2 : m.takes = b.takes ++ k.takes) :
    (b.plain = true ∧ num.Bare ∨ ThinLines P num T ∧ b.takes ⊆ T) ∧
      (k.plain = true ∧ num.Bare ∨ ThinLines P num T ∧ k.takes ⊆ T) := by
  rcases h with ⟨h, h0⟩ | ⟨h, hs⟩
  · rw [h1] at h
    exact ⟨.inl ⟨(Bool.and_eq_true_iff.mp h).1, h0⟩, .inl ⟨(Bool.and_eq_true_iff.mp h).2, h0⟩⟩
  · rw [h2] at hs
    exact ⟨.inr ⟨h, (List.append_subset.mp hs).1⟩, .inr ⟨h, (List.append_subset.mp hs).2⟩⟩

/-- What holds of every plain line, and of the lines of the thin forms where the body has them, holds of the code. -/
theorem low_all (num : Numbers) {T : List Name} : ∀ (b : Body) (vs : Homes) (n : Nat),
    b.plain = true ∧ num.Bare ∨ ThinLines P num T ∧ b.takes ⊆ T → (b.low num vs n).1.All P
  | .done, _, _, _ => trivial
  | .ret, _, _, h => by
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · show (num.close _).All P
      rw [h.close]
      exact ⟨hP _ trivial, trivial⟩
    · exact close_ind (Q := KCode.All P) ⟨hP _ trivial, trivial⟩ (fun _ _ hk => hk)
        (fun l hl _ hk => ⟨h.take l hl _, (h.drop l hl).1, (h.drop l hl).2 _, hk⟩) fun l hl _ hk =>
          ⟨h.give l hl _ _, hk⟩
  | .letNum _ _ _ _ k, _, _, h | .setNum _ _ k, _, _, h => low_all num k _ _ h
  | .letLoad _ _ _ _ k, _, _, h | .setLoad _ _ _ k, _, _, h | .store _ _ _ k, _, _, h | .free _ k, _, _, h
  | .send _ _ k, _, _, h => ⟨hP _ trivial, low_all num k _ _ h⟩
  | .ask _ _ _ k, _, _, h => ⟨hP _ trivial, hP _ trivial, low_all num k _ _ h⟩
  | .alloc _ _ _ e k, _, _, h => by
    obtain ⟨h1, h2⟩ := ThinLines.two h rfl rfl
    exact ⟨hP _ trivial, low_all num e _ _ h1, low_all num k _ _ h2⟩
  | .poll _ _ _ _ e k, _, _, h => by
    obtain ⟨h1, h2⟩ := ThinLines.two h rfl rfl
    exact ⟨⟨hP _ trivial, hP _ trivial, trivial⟩, low_all num e _ _ h1, hP _ trivial, low_all num k _ _ h2⟩
  | .ite c t k, _, _, h => by
    obtain ⟨h1, h2⟩ := ThinLines.two h rfl rfl
    exact test_all (k := .cond _ _ _) ⟨low_all num t _ _ h1, low_all num k _ _ h2⟩ c
  | .alt c t e k, _, _, h => by
    have h1 : t.plain = true ∧ num.Bare ∨ ThinLines P num T ∧ t.takes ⊆ T := h.imp
      (fun h => ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.1).1).1, h.2⟩)
      fun h => ⟨h.1, (List.append_subset.mp (List.append_subset.mp h.2).1).1⟩
    have h2 : e.plain = true ∧ num.Bare ∨ ThinLines P num T ∧ e.takes ⊆ T := h.imp
      (fun h => ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.1).1).2, h.2⟩)
      fun h => ⟨h.1, (List.append_subset.mp (List.append_subset.mp h.2).1).2⟩
    have h3 : k.plain = true ∧ num.Bare ∨ ThinLines P num T ∧ k.takes ⊆ T := h.imp
      (fun h => ⟨(Bool.and_eq_true_iff.mp h.1).2, h.2⟩)
      fun h => ⟨h.1, (List.append_subset.mp h.2).2⟩
    exact test_all (k := .alt _ _ _ _) ⟨low_all num t _ _ h1, low_all num e _ _ h2, low_all num k _ _ h3⟩ c
  | .loop c invs m b k, vs, n, h => by
    obtain ⟨h1, h2⟩ := ThinLines.two h rfl rfl
    refine assertAll_all hP (test_all (k := .loop _ _ _) ⟨measureStart_all (KCode.All.app ?_ (low_all num b _ _ h1)),
      low_all num k _ _ h2⟩ c) n invs
    split
    · exact trivial
    · exact assertAll_all hP (measureEnd_all hP (test_all (k := .done) trivial c)) _ _
  | .assert c k, _, _, h => test_all (k := .atom (.assert _) _) ⟨hP _ trivial, low_all num k _ _ h⟩ c
  | .more f _ xs _ b e k, _, _, h => by
    rcases h with ⟨h, _⟩ | ⟨h, hs⟩
    · cases h
    · obtain ⟨hs, h3⟩ := List.append_subset.mp hs
      obtain ⟨hs, h2⟩ := List.append_subset.mp hs
      obtain ⟨h0, h1⟩ := List.append_subset.mp hs
      unfold Body.low
      split
      · exact spawnLines_all h (k := .set _ _ (.cond _ _ _))
          ⟨low_all num e _ _ (.inr ⟨h, h2⟩), low_all num k _ _ (.inr ⟨h, h3⟩)⟩ _ _ _
      · exact ⟨h.join .., low_all num k _ _ (.inr ⟨h, h3⟩)⟩
      · refine ⟨h.lock _ (h0 List.mem_cons_self) _, hP _ trivial, KCode.All.app ?_ (low_all num b _ _ (.inr ⟨h, h1⟩))⟩
        exact ⟨hP _ trivial, h.unlock _ (h0 List.mem_cons_self) _, low_all num k _ _ (.inr ⟨h, h3⟩)⟩
      · exact ⟨hP _ trivial, trivial⟩

end all

theorem Atom.Plain.tame : ∀ a : Atom, a.Plain → a.Tame
  | .more _ _, h => h.elim
  | .load .., _ | .store .., _ | .allocS .., _ | .free _, _ | .send .., _ | .ask _, _ | .take .., _ | .present .., _
  | .payload .., _ | .assert _, _ | .stop, _ => trivial

/-- The body takes no lock, and its context has no place of one. -/
def Body.NoLock (num : Numbers) (b : Body) : Prop := b.takes = [] ∧ num.Bare

theorem Body.NoLock.two {num : Numbers} {m b k : Body} (h : m.NoLock num)
    (h2 : m.takes = b.takes ++ k.takes := by rfl) :
    b.NoLock num ∧ k.NoLock num :=
  let h3 := List.append_eq_nil_iff.mp (h2.symm.trans h.1)
  ⟨⟨h3.1, h.2⟩, h3.2, h.2⟩

theorem Body.NoLock.three {num : Numbers} {m t e k : Body} (h : m.NoLock num)
    (h2 : m.takes = t.takes ++ e.takes ++ k.takes := by rfl) : t.NoLock num ∧ e.NoLock num ∧ k.NoLock num :=
  let h3 := List.append_eq_nil_iff.mp (h2.symm.trans h.1)
  let h4 := List.append_eq_nil_iff.mp h3.1
  ⟨⟨h4.1, h.2⟩, ⟨h4.2, h.2⟩, h3.2, h.2⟩

/-- The locks a context gets, makes or gives back have numbers below `K`. -/
structure Numbers.Under (num : Numbers) (K : Nat) : Prop where
  gifts : ∀ c, ∀ l ∈ num.gifts c, l < K
  drops : ∀ l ∈ num.drops, l < K
  backs : ∀ l ∈ num.backs, l < K

/-- Every lock the lines of the body name has a number below `K`, and so its handle register. -/
def Body.Names (num : Numbers) (K : Nat) (b : Body) : Prop := (∀ x ∈ b.takes, num x < K) ∧ num.Under K

theorem Body.Names.two {num : Numbers} {K : Nat} {m b k : Body} (h : m.Names num K)
    (h2 : m.takes = b.takes ++ k.takes := by rfl) : b.Names num K ∧ k.Names num K :=
  ⟨⟨fun x hx => h.1 x (h2 ▸ List.mem_append_left _ hx), h.2⟩, fun x hx => h.1 x (h2 ▸ List.mem_append_right _ hx), h.2⟩

theorem Body.Names.three {num : Numbers} {K : Nat} {m t e k : Body} (h : m.Names num K)
    (h2 : m.takes = t.takes ++ e.takes ++ k.takes := by rfl) : t.Names num K ∧ e.Names num K ∧ k.Names num K :=
  ⟨⟨fun x hx => h.1 x (h2 ▸ List.mem_append_left _ (List.mem_append_left _ hx)), h.2⟩,
    ⟨fun x hx => h.1 x (h2 ▸ List.mem_append_left _ (List.mem_append_right _ hx)), h.2⟩,
    fun x hx => h.1 x (h2 ▸ List.mem_append_right _ hx), h.2⟩

theorem Body.NoLock.names {num : Numbers} {b : Body} (h : b.NoLock num) (K : Nat) : b.Names num K :=
  ⟨fun x hx => (by rw [h.1] at hx; cases hx), fun c l hl => (by rw [h.2.gifts c] at hl; cases hl),
    fun l hl => (by rw [h.2.drops] at hl; cases hl), fun l hl => (by rw [h.2.backs] at hl; cases hl)⟩

theorem spawnLines_bare {num : Numbers} {c n : Nat} {k : KCode} {h : (Extra.spawn (n + 1) n 0).on = true}
    (hg : num.gifts c = []) : spawnLines num c n h k = .atom (.more (.spawn (n + 1) n 0) h) k := by
  rw [spawnLines, hg]

/-- A body that takes no lock, of a context without a place of one, has no line of a lock. -/
theorem low_tame (num : Numbers) (b : Body) (vs : Homes) (n : Nat) (h : b.takes = []) (hg : num.Bare) :
    (b.low num vs n).1.Tame :=
  low_all Atom.Plain.tame num (T := []) b vs n (.inr ⟨⟨fun _ _ _ _ => trivial, fun _ _ => trivial, nofun, nofun,
    fun c h => absurd (hg.gifts c) h, fun c h => absurd (hg.gifts c) h, fun c l h => (by rw [hg.gifts c] at h; cases h),
    fun l h => (by rw [hg.drops] at h; cases h), fun l h => (by rw [hg.drops] at h; cases h),
    fun l h => (by rw [hg.backs] at h; cases h)⟩, h ▸ fun _ h => h⟩)

/-- The code of a body without a statement of a thin form has no line of one. -/
theorem low_plain (num : Numbers) (b : Body) (vs : Homes) (n : Nat) (h : b.plain = true) (hb : num.Bare) :
    (b.low num vs n).1.All Atom.Plain := low_all (T := []) (fun _ h => h) num b vs n (.inl ⟨h, hb⟩)

section lines

variable {P : Atom → Prop} {k : KCode}

theorem lineOf_all {x : Extra} (hx : ∀ on, P (.more x on)) (h : k.All P) : (lineOf x k).All P := by
  unfold lineOf
  split
  · exact ⟨hx _, h⟩
  · exact h

theorem requireAll_all (hr : ∀ p on, P (.more (.require p) on)) (h : k.All P) : ∀ ps : List Nat, (requireAll ps k).All P
  | [] => h
  | p :: ps => lineOf_all (x := .require p) (hr p) (requireAll_all hr h ps)

theorem openLines_all (hr : ∀ p on, P (.more (.require p) on)) (hm : ∀ n on, P (.more (.mark n) on))
    {point : Name → Nat} (h : k.All P) : ∀ (n : Nat) (l : List Static), (openLines point n l k).All P
  | _, [] => h
  | n, _ :: l => requireAll_all hr (lineOf_all (x := .mark n) (hm n) (openLines_all hr hm h (n + 1) l)) _

end lines

/-- No context of the program takes a lock. -/
structure Prog.Lockless (p : Prog) : Prop where
  locks : p.locks = []
  entry : p.main.takes = []
  crew : ∀ b ∈ p.crew, b.takes = []

theorem Prog.Lockless.main {p : Prog} (hl : p.Lockless) : p.main.NoLock p.number := ⟨hl.entry, p.number_bare hl.locks⟩

theorem Prog.whole_tame {p : Prog} (hl : p.Lockless) : p.whole.Tame := by
  have stop : ∀ b : Body, b.takes = [] → (p.linesOf p.number b).Tame := fun b h =>
    KCode.All.app (m := .atom .stop .done) ⟨trivial, trivial⟩ (low_tame _ b _ _ h (p.number_bare hl.locks))
  refine KCode.All.app ?_ (openLines_all (fun _ _ => trivial) (fun _ _ => trivial)
    (by rw [p.places_none hl.locks]; exact stop _ hl.entry) _ _)
  have h2 := hl.crew
  revert h2
  induction p.crew with
  | nil => exact fun _ => trivial
  | cons b l ih =>
    exact fun h => KCode.All.app (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
      (by
        rw [Prog.crewCode, p.gifts_none hl.locks, p.crewNumber_none hl.locks]
        exact requireAll_all (fun _ _ => trivial) (stop b (h b List.mem_cons_self)) _)

theorem crewForm_atom (ρ : Nat → Reg) {a : Atom} (h : a.Tame) : CrewForm (a.instr ρ) := by
  cases a with
  | more x hx => rcases Extra.ruled hx with ⟨s, c, d, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ |
      ⟨l, n, rfl⟩ | ⟨l, rfl⟩ | ⟨a, c, rfl⟩ | ⟨a, i, rfl⟩ | ⟨a, c, rfl⟩ | ⟨a, s, w, p, rfl⟩ <;> first
    | exact h.elim
    | exact trivial
  | _ => exact InstrForm.crew (instrForm_atom ρ _ fun _ _ h => by cases h)

/-- What holds of the instruction of each line of the tree, and of every one without an exchange, holds of its code. -/
theorem instrs_all {P : Atom → Prop} {Q : Instr → Prop} (ρ : Nat → Reg) (t : Reg) (plain : ∀ {i}, InstrForm i → Q i)
    (ha : ∀ {a}, P a → Q (a.instr ρ)) (k : KCode) : k.All P → ∀ j a, ∀ x ∈ k.instrs ρ t j a, Q x.1 := by
  induction k with
  | done => intro _ j a x hx; cases hx
  | set r e k ih =>
    intro h j a x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact plain (instrForm_expr ρ e _ _ i hi)
    · exact ih h _ _ x hx
  | atom s k ih =>
    intro h j a x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha h.1
    · exact ih h.2 _ _ x hx
  | cond r b k ihb ihk | loop r b k ihb ihk =>
    intro h j a x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact plain trivial
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact plain trivial
        · exact ihb h.1 _ _ x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact plain trivial
      · exact ihk h.2 _ _ x hx
  | alt r b e k ihb ihe ihk =>
    intro h j a x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact plain trivial
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact plain trivial
          · exact ihb h.1 _ _ x hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact plain trivial
        · exact ihe h.2.1 _ _ x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact plain trivial
      · exact ihk h.2.2 _ _ x hx

end Gabbro.Core.Lang.M0a
