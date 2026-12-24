module

public import Core.Lang.M0a.Proofs.Crew.Handed
public import Core.Lang.M0a.Proofs.B.Lock.Closing

/-
  Where the lowered code gives up the place of a lock the body is at its end: the line after it leaves the lock without
  a value, and a run with that exchange goes on to the end.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {num : Numbers} {s : Vals} {b : Body} {t t' tr : List Exchange} {o : Outcome} {L : List Nat} {k m : KCode}
  {R S : Regs} {vs : Homes} {l n r : Nat} {a : Atom}

/-- After each line that gives up the place of a lock of `L` comes the line that gives back the lock. -/
def KCode.Shut (L : List Nat) : KCode → Prop
  | .done => True
  | .set _ _ k => k.Shut L
  | .atom a k => (∀ l ∈ L, a = .free l → ∃ k', k = .atom (.more (.unlock l) rfl) k') ∧ k.Shut L
  | .cond _ x k | .loop _ x k => x.Shut L ∧ k.Shut L
  | .alt _ x e k => x.Shut L ∧ e.Shut L ∧ k.Shut L

theorem KCode.Shut.app (h : m.Shut L) : ∀ {k : KCode}, k.Shut L → (k.app m).Shut L
  | .done, _ => h
  | .set _ _ k, h' => KCode.Shut.app h (k := k) h'
  | .atom _ _, h' => ⟨fun l hl he => by
      obtain ⟨k', rfl⟩ := h'.1 l hl he
      exact ⟨k'.app m, rfl⟩, KCode.Shut.app h h'.2⟩
  | .cond _ _ _, h' | .loop _ _ _, h' => ⟨h'.1, KCode.Shut.app h h'.2⟩
  | .alt _ _ _ _, h' => ⟨h'.1, h'.2.1, KCode.Shut.app h h'.2.2⟩

/-- A tree without a line that gives up a place of `L`. -/
theorem KCode.Shut.of_all : ∀ {k : KCode}, (k.All fun a => ∀ l ∈ L, a ≠ .free l) → k.Shut L
  | .done, _ => trivial
  | .set _ _ k, h => KCode.Shut.of_all (k := k) h
  | .atom _ _, h => ⟨fun l hl he => absurd he (h.1 l hl), .of_all h.2⟩
  | .cond _ _ _, h | .loop _ _ _, h => ⟨.of_all h.1, .of_all h.2⟩
  | .alt _ _ _ _, h => ⟨.of_all h.1, .of_all h.2.1, .of_all h.2.2⟩

/-- A line that gives up no place. -/
theorem no {P : Nat → Prop} (h : ∀ l, a ≠ .free l := by exact nofun) : ∀ l ∈ L, a = .free l → P l :=
  fun l _ he => absurd he (h l)

theorem test_shut (h : k.Shut L) (c : Cond) : (c.test vs r k).Shut L := by
  have more : ∀ cs : List Cmp, (testMore vs r k cs).Shut L := by
    intro cs
    induction cs with
    | nil => exact h
    | cons c cs ih => exact ⟨trivial, ih⟩
  exact more c.more

theorem assertAll_shut (h : k.Shut L) : ∀ (n : Nat) (cs : List Cond), (assertAll vs n cs k).Shut L
  | _, [] => h
  | n, c :: cs => test_shut (k := .atom (.assert n) _) ⟨nofun, assertAll_shut h (n + 1) cs⟩ c

theorem measureEnd_shut {m : Num} {x : Nat} (h : k.Shut L) : (measureEnd vs m x n k).Shut L := by
  rw [measureEnd]
  split
  · exact ⟨nofun, h⟩
  · exact ⟨nofun, nofun, h⟩

theorem measureStart_shut {m : Num} {x : Nat} (h : k.Shut L) : (measureStart vs m x k).Shut L := by
  rw [measureStart]
  split
  · exact h
  · exact h

theorem spawnLines_shut {c : Nat} {h : (Extra.spawn (n + 1) n 0).on = true} (hk : k.Shut L) :
    (spawnLines num c n h k).Shut L := by
  have shares : ∀ ls : List Nat, (shareAll n ls).Shut L := fun ls => by
    induction ls with
    | nil => trivial
    | cons l ls ih => exact ⟨nofun, ih⟩
  unfold spawnLines
  split
  · exact ⟨nofun, hk⟩
  · exact ⟨nofun, nofun, shares _, nofun, hk⟩

theorem close_shut (num : Numbers) (n : Nat) : (num.close n).Shut L :=
  close_ind (Q := KCode.Shut L) ⟨nofun, trivial⟩ (fun _ _ hk => hk)
    (fun _ _ k hk => ⟨nofun, fun _ _ he => (by cases he; exact ⟨k, rfl⟩), nofun, hk⟩) fun _ _ _ hk => ⟨nofun, hk⟩

/-- No name of a block stands for a place of `L`, nor does a register from `n` on. -/
def Homes.Off (L : List Nat) (vs : Homes) (n : Nat) : Prop := (∀ x, vs.handle x ∉ L) ∧ ∀ l ∈ L, l < n

theorem Homes.Off.le (h : vs.Off L n) (hn : n ≤ r) : vs.Off L r := ⟨h.1, fun l hl => Nat.lt_of_lt_of_le (h.2 l hl) hn⟩

theorem Homes.Off.cons (h : vs.Off L n) (hn : n ≤ r) {x : Name} {y : Home} (hy : ∀ i j, y = .arr i j → n ≤ i)
    (h0 : 0 ∉ L) : Homes.Off L ((x, y) :: vs) r := by
  refine ⟨fun z hz => ?_, (h.le hn).2⟩
  unfold Homes.handle Homes.find at hz
  rw [List.find?_cons] at hz
  split at hz
  · rename_i hf
    split at hf
    · cases y with
      | arr i j =>
        cases hf
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (h.2 _ hz) (hy _ _ rfl))
      | _ => cases hf
    · refine h.1 z ?_
      unfold Homes.handle Homes.find
      rw [hf]
      exact hz
  · exact h0 hz

/-- The code of a block gives up the places of locks only at its end. -/
theorem low_shut (num : Numbers) (h0 : 0 ∉ L) : ∀ (b : Body) (vs : Homes) (n : Nat), vs.Off L n →
    (b.low num vs n).1.Shut L
  | .done, _, _, _ => trivial
  | .ret, _, _, _ => close_shut num _
  | .letNum _ _ _ _ k, _, n, h => low_shut num h0 k _ _ (h.cons (Nat.le_succ n) (fun _ _ he => by cases he) h0)
  | .setNum _ _ k, _, _, h => low_shut num h0 k _ _ h
  | .letLoad _ _ _ _ k, _, n, h => ⟨no, low_shut num h0 k _ _ (h.cons (Nat.le_add_right n 2)
    (fun _ _ he => by cases he) h0)⟩
  | .setLoad _ _ _ k, _, n, h => ⟨no, low_shut num h0 k _ _ (h.le (Nat.le_succ n))⟩
  | .store _ _ _ k, _, n, h => ⟨no, low_shut num h0 k _ _ (h.le (Nat.le_add_right n 2))⟩
  | .free x k, _, _, h => ⟨fun l hl he => (by cases he; exact absurd hl (h.1 x)), low_shut num h0 k _ _ h⟩
  | .send _ _ k, _, n, h => ⟨no, low_shut num h0 k _ _ (h.le (Nat.le_add_right n 2))⟩
  | .ask _ _ _ k, _, n, h => ⟨no, no, low_shut num h0 k _ _ (h.cons (Nat.le_add_right n 2) (fun _ _ he => by cases he)
    h0)⟩
  | .alloc _ _ _ e k, _, n, h =>
    have h1 := low_le num e _ (n + 5)
    ⟨no, low_shut num h0 e _ _ (h.le (Nat.le_add_right n 5)), low_shut num h0 k _ _
      (h.cons (Nat.le_trans (Nat.le_add_right n 5) h1) (fun i j he => (by cases he; exact Nat.le_add_right n 2)) h0)⟩
  | .poll _ _ _ _ e k, _, n, h =>
    have h1 := Nat.le_trans (Nat.le_add_right n 5) (low_le num e _ (n + 5))
    ⟨⟨no, no, trivial⟩, low_shut num h0 e _ _ (h.le (Nat.le_add_right n 5)), no,
      low_shut num h0 k _ _ (h.cons (Nat.le_succ_of_le h1) (fun _ _ he => by cases he) h0)⟩
  | .ite c t k, _, n, h => test_shut (k := .cond _ _ _) ⟨low_shut num h0 t _ _ (h.le (Nat.le_succ n)),
      low_shut num h0 k _ _ (h.le (Nat.le_trans (Nat.le_succ n) (low_le num t _ _)))⟩ c
  | .alt c t e k, vs, n, h =>
    have h1 := Nat.le_trans (Nat.le_succ n) (low_le num t vs (n + 1))
    have h2 := Nat.le_trans h1 (low_le num e vs _)
    test_shut (k := .alt _ _ _ _) ⟨low_shut num h0 t _ _ (h.le (Nat.le_succ n)), low_shut num h0 e _ _ (h.le h1),
      low_shut num h0 k _ _ (h.le h2)⟩ c
  | .loop c invs m b k, vs, n, h => by
    have h1 : n ≤ n + invs.length + 1 + m.measureRegs := by
      rw [Nat.add_assoc, Nat.add_assoc]
      exact Nat.le_add_right _ _
    have h2 := Nat.le_trans h1 (low_le num b vs _)
    refine assertAll_shut (test_shut (k := .loop _ _ _) ⟨measureStart_shut (KCode.Shut.app ?_
      (low_shut num h0 b _ _ (h.le h1))), low_shut num h0 k _ _ (h.le (Nat.le_trans h2 ?_))⟩ c) n invs
    · split
      · trivial
      · exact assertAll_shut (measureEnd_shut (test_shut (k := .done) trivial c)) _ _
    · split
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  | .assert c k, _, n, h => test_shut (k := .atom (.assert _) _) ⟨no, low_shut num h0 k _ _ (h.le (Nat.le_succ n))⟩ c
  | .more f _ xs _ b e k, vs, n, h => by
    unfold Body.low
    split
    · exact spawnLines_shut (k := .set _ _ (.cond _ _ _)) ⟨low_shut num h0 e _ _ (h.le (Nat.le_add_right n 3)),
        low_shut num h0 k _ _ (h.cons (Nat.le_trans (Nat.le_add_right n 3) (low_le num e _ _))
          (fun _ _ he => by cases he) h0)⟩
    · exact ⟨no, low_shut num h0 k _ _ h⟩
    · have h1 := Nat.le_add_right n 2
      refine ⟨no, no, KCode.Shut.app ?_ (low_shut num h0 b _ _ ((h.cons (Nat.le_refl n) (fun _ _ he => by cases he)
        h0).cons h1 (fun _ _ he => by cases he) h0))⟩
      exact ⟨no, no, low_shut num h0 k _ _ (h.le (Nat.le_succ_of_le (Nat.le_trans h1 (low_le num b _ _))))⟩
    · exact ⟨no, trivial⟩

/-- The line makes or picks up a place only of a lock of `L`. -/
def Atom.KeysOf (L : List Nat) : Atom → Prop
  | .more (.allocL _ _ _ _ _ l) _ | .more (.pick l _) _ => l ∈ L
  | _ => True

/-- The handle registers name only places of locks of `L`. -/
def Regs.KeysIn (L : List Nat) (R : Regs) : Prop := ∀ l, R.key l = true → l ∈ L

theorem Regs.KeysIn.arr (h : R.KeysIn L) (b : Nat) : ∀ ws : Option (List Nat), (R.setArr b ws).KeysIn L
  | some _ => h
  | none => fun l hl => by
    replace hl : (if (R.arr b).isSome = true then upd R.key b false else R.key) l = true := hl
    split at hl
    · rw [upd] at hl
      split at hl
      · cases hl
      · exact h l hl
    · exact h l hl

theorem does_keysIn {ev : List Exchange} (ht : a.KeysOf L) (hd : a.Does R ev S) (h : R.KeysIn L) : S.KeysIn L := by
  -- one more place
  have one : ∀ {l}, l ∈ L → ∀ i, upd R.key l true i = true → i ∈ L := fun hl i hi => by
    rw [upd] at hi
    split at hi
    · rename_i he
      exact he ▸ hl
    · exact h i hi
  have less : ∀ {l}, ∀ i, upd R.key l false i = true → i ∈ L := fun i hi => by
    rw [upd] at hi
    split at hi
    · cases hi
    · exact h i hi
  cases hd with
  | refused => exact h.arr _ none
  | free => exact h.arr _ none
  | @more _ _ on _ hd =>
    cases hd with
    | placed => exact one ht
    | pick => exact one ht
    | give => exact less
    | notPlaced => exact h.arr _ none
    | _ => exact h
  | _ => exact h

theorem KCode.All.branch {P : Atom → Prop} {x e : KCode} {n : Nat} (hx : x.All P) (he : e.All P) :
    (if n = 0 then e else x).All P := by
  split
  · exact he
  · exact hx

theorem lines_keysIn {e : End} (hl : Lines R k tr e) : k.All (Atom.KeysOf L) → R.KeysIn L → ∀ S, e = .fin S →
    S.KeysIn L := by
  induction hl with
  | cut | stop | breaks => exact fun _ _ => nofun
  | done => exact fun _ h _ he => by cases he; exact h
  | set _ ih => exact ih
  | atom hd _ ih => exact fun ht h => ih ht.2 (does_keysIn ht.1 hd h)
  | cond _ _ ih1 ih2 => exact fun ht h => ih2 ht.2 (ih1 (.branch ht.1 trivial) h _ rfl)
  | alt _ _ ih1 ih2 => exact fun ht h => ih2 ht.2.2 (ih1 (.branch ht.1 ht.2.1) h _ rfl)
  | loopPass _ _ _ ih1 ih2 => exact fun ht h => ih2 ht (ih1 ht.1 h _ rfl)
  | condStop _ hs _ | altStop _ hs _ | loopStop _ _ hs _ => exact fun _ _ _ he => by rw [he] at hs; exact hs.elim
  | loopEnd _ _ ih => exact fun ht h => ih ht.2 h

/-- Where all lines are of locks of `L`, so are the places the registers name. -/
theorem Spot.keysIn (hs : Spot R k tr a S) : k.All (Atom.KeysOf L) → R.KeysIn L → S.KeysIn L := by
  induction hs with
  | here => exact fun _ h => h
  | set _ ih => exact ih
  | atom hd _ ih => exact fun ht h => ih ht.2 (does_keysIn ht.1 hd h)
  | condIn _ ih => exact fun ht h => ih (.branch ht.1 trivial) h
  | altIn _ ih => exact fun ht h => ih (.branch ht.1 ht.2.1) h
  | loopPast _ _ ih => exact fun ht h => ih ht.2 h
  | loopIn _ _ ih => exact fun ht h => ih ht.1 h
  | condPast h1 _ ih => exact fun ht h => ih ht.2 (lines_keysIn h1 (.branch ht.1 trivial) h _ rfl)
  | altPast h1 _ ih => exact fun ht h => ih ht.2.2 (lines_keysIn h1 (.branch ht.1 ht.2.1) h _ rfl)
  | loopPass _ h1 _ ih => exact fun ht h => ih ht (lines_keysIn h1 ht.1 h _ rfl)

/-- The lines of a body make and pick up no place. -/
theorem low_keysOf (num : Numbers) (b : Body) (vs : Homes) (n : Nat) : (b.low num vs n).1.All (Atom.KeysOf L) := by
  refine low_all (fun a h => ?_) num (T := b.takes)
    b vs n (.inr ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ h => h⟩)
  · cases a with
    | more => exact h.elim
    | _ => trivial
  · exact fun _ _ _ _ => trivial
  · exact fun _ _ => trivial
  · exact fun _ _ _ => trivial
  · exact fun _ _ _ => trivial
  · exact fun _ _ _ => trivial
  · exact fun _ _ _ => trivial
  · exact fun _ _ _ _ _ => trivial
  · exact fun _ _ _ => trivial
  · exact fun _ _ => ⟨trivial, fun _ => trivial⟩
  · exact fun _ _ _ _ => trivial

/-- Where the lines give up the place of a lock of `L`, the lock is given back next, without a value. -/
theorem Spot.shut (h : Spot R k tr a S) : k.Shut L → a = .free l → l ∈ L → S.key l = true ∧ S.arr l ≠ none ∧
    S.mine l ≠ none →
    Lines R k (tr ++ [.unlock l none]) .cut := by
  induction h with
  | here R a k =>
    intro hk ha hl hs
    subst ha
    obtain ⟨k', rfl⟩ := hk.1 l hl rfl
    cases hw : R.arr l with
    | none => exact absurd hw hs.2.1
    | some ws =>
      have hu : (R.setArr l none).Leaves l none :=
        (congrFun (if_pos (by rw [hw]; rfl)) l).trans (if_pos rfl)
      exact .atom (.free hw) (.atom (.more (.unlock (R := R.setArr l none) hs.2.2 hu)) (.cut _ _))
  | set _ ih => exact fun hk ha hl hs => .set (ih hk ha hl hs)
  | atom hd _ ih => exact fun hk ha hl hs => List.append_assoc _ _ _ ▸ .atom hd (ih hk.2 ha hl hs)
  | condIn _ ih =>
    refine fun hk ha hl hs => .condStop (ih ?_ ha hl hs) trivial
    split
    · trivial
    · exact hk.1
  | condPast h1 _ ih => exact fun hk ha hl hs => List.append_assoc _ _ _ ▸ .cond h1 (ih hk.2 ha hl hs)
  | altIn _ ih =>
    refine fun hk ha hl hs => .altStop (ih ?_ ha hl hs) trivial
    split
    · exact hk.2.1
    · exact hk.1
  | altPast h1 _ ih => exact fun hk ha hl hs => List.append_assoc _ _ _ ▸ .alt h1 (ih hk.2.2 ha hl hs)
  | loopPast h0 _ ih => exact fun hk ha hl hs => .loopEnd h0 (ih hk.2 ha hl hs)
  | loopIn h0 _ ih => exact fun hk ha hl hs => .loopStop h0 (ih hk.1 ha hl hs) trivial
  | loopPass h0 h1 _ ih => exact fun hk ha hl hs => List.append_assoc _ _ _ ▸ .loopPass h0 h1 (ih hk ha hl hs)

/-- An exchange that leaves a lock without a value is one of the end: a run with one goes on to the end. -/
theorem ends_on (h : Run num s b tr o) : (∀ s', o = .fin s' → ∀ l ≠ 0, .unlock l none ∉ tr) ∧
    ((∃ l ≠ 0, .unlock l none ∈ tr) → ∃ u, (∀ x ∈ u, x.OfEnd) ∧ Run num s b (tr ++ u) .ret) := by
  -- the exchanges `t` of a step leave no lock without a value
  have on : ∀ {t tr : List Exchange} {s s1 : Vals} {b b1 : Body}, (∀ l ≠ 0, .unlock l none ∉ t) →
      (∀ {u}, Run num s1 b1 (tr ++ u) .ret → Run num s b (t ++ (tr ++ u)) .ret) →
      ((∃ l ≠ 0, .unlock l none ∈ tr) → ∃ u, (∀ x ∈ u, x.OfEnd) ∧ Run num s1 b1 (tr ++ u) .ret) →
      (∃ l ≠ 0, .unlock l none ∈ t ++ tr) → ∃ u, (∀ x ∈ u, x.OfEnd) ∧ Run num s b ((t ++ tr) ++ u) .ret := by
    intro t tr s s1 b b1 ht hr ih ⟨l, h0, h1⟩
    obtain ⟨u, h2, h3⟩ := ih ⟨l, h0, (List.mem_append.mp h1).resolve_left (ht l h0)⟩
    exact ⟨u, h2, List.append_assoc _ _ _ ▸ hr h3⟩
  have both : ∀ {t tr : List Exchange}, (∀ l ≠ 0, .unlock l none ∉ t) → (∀ l ≠ 0, .unlock l none ∉ tr) →
      ∀ l ≠ 0, .unlock l none ∉ t ++ tr := fun h h' l h0 h1 => (List.mem_append.mp h1).elim (h l h0) (h' l h0)
  have one : ∀ {x : Exchange}, (∀ l ≠ 0, x ≠ .unlock l none) → ∀ l ≠ 0, .unlock l none ∉ [x] :=
    fun h l h0 h1 => h l h0 (List.mem_singleton.mp h1).symm
  have looks : ∀ {q n : Nat}, ∀ l ≠ 0, .unlock l none ∉ missed q n := fun l _ h => by
    cases List.eq_of_mem_replicate h
  have starts : ∀ {c : Nat} {ok : Bool}, ∀ l ≠ 0, .unlock l none ∉ num.began c ok := fun l h0 h => by
    rcases mem_began h with h | h | h | ⟨_, h⟩ <;> cases h
    exact h0 rfl
  induction h with
  | cut | wrong | startHeld | lockWrong | done => exact ⟨fun _ _ _ _ => nofun, fun ⟨_, _, h⟩ => by cases h⟩
  | ret s hw => exact ⟨nofun, fun _ => ⟨[], nofun, (List.append_nil _).symm ▸ .ret s hw⟩⟩
  | retCut s hw hp =>
    obtain ⟨u, hu⟩ := hp
    exact ⟨nofun, fun _ => ⟨u, fun x hx => closing_end (List.prefix_refl _) x (hu ▸ List.mem_append_right _ hx),
      hu.symm ▸ .ret s hw⟩⟩
  | askSent => exact ⟨nofun, fun ⟨_, _, h⟩ => by cases List.mem_singleton.mp h⟩
  | looking => exact ⟨nofun, fun ⟨l, h0, h⟩ => absurd h (looks l h0)⟩
  | startCut hp => exact ⟨nofun, fun ⟨l, h0, h⟩ => absurd (hp.subset h) (starts l h0)⟩
  | letNum h1 _ ih => exact ⟨ih.1, on (t := []) nofun (.letNum h1) ih.2⟩
  | setNum h1 h2 _ ih => exact ⟨ih.1, on (t := []) nofun (.setNum h1 h2) ih.2⟩
  | letLoad h1 h2 h3 _ ih => exact ⟨ih.1, on (t := []) nofun (.letLoad h1 h2 h3) ih.2⟩
  | setLoad h1 h2 h3 h4 _ ih => exact ⟨ih.1, on (t := []) nofun (.setLoad h1 h2 h3 h4) ih.2⟩
  | store h1 h2 h3 h4 _ ih => exact ⟨ih.1, on (t := []) nofun (.store h1 h2 h3 h4) ih.2⟩
  | free h1 _ ih => exact ⟨ih.1, on (t := []) nofun (.free h1) ih.2⟩
  | assert h1 _ ih => exact ⟨ih.1, on (t := []) nofun (.assert h1) ih.2⟩
  | iteStop h1 _ h2 ih => exact ⟨ih.1, on (t := []) nofun (.iteStop h1 · trivial) ih.2⟩
  | altStop h1 _ h2 ih => exact ⟨ih.1, on (t := []) nofun (.altStop h1 · trivial) ih.2⟩
  | loopEnd h1 h2 _ ih => exact ⟨ih.1, on (t := []) nofun (.loopEnd h1 h2) ih.2⟩
  | loopStop h1 h2 h3 _ _ ih => exact ⟨ih.1, on (t := []) nofun (.loopStop h1 h2 h3 · trivial) ih.2⟩
  | loopWrong _ _ _ _ _ ih => exact ⟨nofun, fun ⟨l, h0, h⟩ => absurd h (ih.1 _ rfl l h0)⟩
  | granted h1 _ ih => exact ⟨fun s h => both (one fun _ _ h => by cases h) (ih.1 s h),
    on (one fun _ _ h => by cases h) (.granted h1) ih.2⟩
  | refused h1 _ _ ih => exact ⟨fun s h => both (one fun _ _ h => by cases h) (ih.1 s h),
    on (one fun _ _ h => by cases h) (.refused h1 · trivial) ih.2⟩
  | refusedOn _ _ ih => exact ⟨nofun, fun ⟨l, h0, h⟩ => absurd h (both (one fun _ _ h => by cases h) (ih.1 _ rfl) l h0)⟩
  | send h1 _ ih => exact ⟨fun s h => both (one fun _ _ h => by cases h) (ih.1 s h), on (one fun _ _ h => by cases h)
    (.send h1) ih.2⟩
  | ask h1 _ ih =>
    exact ⟨fun s h => both (one fun _ _ h => by cases h) (both (one fun _ _ h => by cases h) (ih.1 s h)),
      on (both (one fun _ _ h => by cases h) (one fun _ _ h => by cases h)) (.ask h1) ih.2⟩
  | waited h1 _ ih => exact ⟨fun s h => both (one fun _ _ h => by cases h) (ih.1 s h), on (one fun _ _ h => by cases h)
    (.waited h1) ih.2⟩
  | answered h1 h2 h3 _ ih =>
    refine ⟨fun s h => both looks (both (one fun _ _ h => by cases h) (ih.1 s h)), ?_⟩
    rw [List.append_cons]
    exact on (both looks (one fun _ _ h => by cases h))
      (fun h => by rw [List.append_assoc]; exact .answered h1 h2 h3 h) ih.2
  | late h1 _ _ ih => exact ⟨fun s h => both looks (ih.1 s h), on looks (.late h1 · trivial) ih.2⟩
  | lateOn _ _ ih => exact ⟨nofun, fun ⟨l, h0, h⟩ => absurd h (both looks (ih.1 _ rfl) l h0)⟩
  | ite h1 h2 _ ih1 ih2 => exact ⟨fun s h => both (ih1.1 _ rfl) (ih2.1 s h), on (ih1.1 _ rfl) (.ite h1 h2) ih2.2⟩
  | alt h1 h2 _ ih1 ih2 => exact ⟨fun s h => both (ih1.1 _ rfl) (ih2.1 s h), on (ih1.1 _ rfl) (.alt h1 h2) ih2.2⟩
  | loopPass h1 h2 h3 h4 h5 h6 h7 _ ih1 ih2 =>
    exact ⟨fun s h => both (ih1.1 _ rfl) (ih2.1 s h), on (ih1.1 _ rfl) (.loopPass h1 h2 h3 h4 h5 h6 h7) ih2.2⟩
  | started _ ih => exact ⟨fun s h => both starts (ih.1 s h), on starts .started ih.2⟩
  | startRefused _ _ ih => exact ⟨fun s h => both starts (ih.1 s h), on starts (.startRefused · trivial) ih.2⟩
  | startRefusedOn _ ih => exact ⟨nofun, fun ⟨l, h0, h⟩ => absurd h (both starts (ih.1 _ rfl) l h0)⟩
  | locked h1 h2 h3 _ ih1 ih2 =>
    refine ⟨fun s h => both (one fun _ _ h => by cases h)
      (both (ih1.1 _ rfl) (both (one fun _ _ h => by cases h) (ih2.1 s h))), ?_⟩
    rw [List.append_cons, ← List.cons_append]
    refine on (both (one fun _ _ h => by cases h) (both (ih1.1 _ rfl) (one fun _ _ h => by cases h))) (fun h => ?_)
      ih2.2
    rw [List.cons_append, List.append_assoc]
    exact .locked h1 h2 h3 h
  | lockedStop h1 _ _ ih => exact ⟨fun s h => both (one fun _ _ h => by cases h) (ih.1 s h),
    on (one fun _ _ h => by cases h) (.lockedStop h1 · trivial) ih.2⟩
  | lockedCut _ _ ih => exact ⟨nofun, fun ⟨l, h0, h⟩ => absurd h (both (one fun _ _ h => by cases h) (ih.1 _ rfl) l h0)⟩

end Gabbro.Core.Lang.M0a
