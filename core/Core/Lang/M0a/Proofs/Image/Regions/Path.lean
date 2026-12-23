module

public import Core.Lang.M0a.Proofs.Image.Regions.Calls

/-
  A run of an image as one walk through its lines: the line, what is due and the thread at every place of the trace, and
  the marks and calls the trace shows there.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {I : Img} {T : Mid → Due → Pt → Prop} {o u u' v : Mid} {d d' d₀ : Due} {t t' : S.Thread} {s s' : S.SState}
  {img : S.SImage} {os : S.Os} {hw : S.SHw} {e : S.SEv} {tr : S.STrace} {fin : S.SState} {i : Nat}

/-- Where a walk is. -/
structure Place where
  mid : Mid
  due : Due
  thr : S.Thread

/-- The state before the step at `i`, or the last one. -/
def stateAt (tr : S.STrace) (fin : S.SState) (i : Nat) : S.SState := (tr[i]?).elim fin Prod.fst

theorem state_at (h : tr[i]? = some (s, e)) : stateAt tr fin i = s := by rw [stateAt, h]; rfl

theorem state_last : stateAt tr fin tr.length = fin := by
  rw [stateAt, List.getElem?_eq_none (Nat.le_refl _)]
  rfl

/-- The step at a place leads to the state at the next one. -/
theorem step_on (h : S.SRun img os hw s tr fin) : stateAt tr fin 0 = s ∧ ∀ {i : Nat} {u : S.SState} {e : S.SEv},
    tr[i]? = some (u, e) → S.SStep img.code os hw u e (stateAt tr fin (i + 1)) := by
  induction h with
  | nil => exact ⟨rfl, nofun⟩
  | @cons a b c e rest h1 _ ih =>
    refine ⟨rfl, fun {i u e'} hi => ?_⟩
    cases i with
    | zero =>
      cases hi
      have h2 : stateAt ((a, e) :: rest) c (0 + 1) = stateAt rest c 0 := rfl
      rw [h2, ih.1]
      exact h1
    | succ i => exact ih.2 hi

/-- From a place to the next, as long as there is one. -/
theorem choose_path {α : Type} {n : Nat} {P : Nat → α → Prop} {R : Nat → α → α → Prop} {x : α} (h0 : P 0 x)
    (h : ∀ i, i < n → ∀ x, P i x → ∃ y, P (i + 1) y ∧ R i x y) :
    ∃ f : Nat → α, f 0 = x ∧ (∀ i, i ≤ n → P i (f i)) ∧ ∀ i, i < n → R i (f i) (f (i + 1)) := by
  classical
  let g : Nat → α → α := fun i x => if h : ∃ y, P (i + 1) y ∧ R i x y then h.choose else x
  let f : Nat → α := fun i => Nat.rec x (fun i y => g i y) i
  have hf : ∀ i, f (i + 1) = g i (f i) := fun _ => rfl
  have key : ∀ i, i < n → P i (f i) → P (i + 1) (f (i + 1)) ∧ R i (f i) (f (i + 1)) := fun i hi hp => by
    have h1 := h i hi _ hp
    rw [hf, show g i (f i) = h1.choose from dif_pos h1]
    exact h1.choose_spec
  have all : ∀ i, i ≤ n → P i (f i) := fun i => by
    induction i with
    | zero => exact fun _ => h0
    | succ i ih => exact fun hi => (key i hi (ih (Nat.le_of_succ_le hi))).1
  exact ⟨f, rfl, all, fun i hi => (key i hi (all i (Nat.le_of_lt hi))).2⟩

/-- The places of a run. -/
structure Walk (I : Img) (T : Mid → Due → Pt → Prop) (o : Mid) (d₀ : Due) (os : S.Os) (tr : S.STrace) (fin : S.SState)
    (f : Nat → Place) : Prop where
  mid : (f 0).mid = o
  due : (f 0).due = d₀
  begun : Begun os (stateAt tr fin 0) (f 0).thr
  alive : ∀ i, i ≤ tr.length → Alive I T (f i).mid (f i).due (f i).thr (stateAt tr fin i)
  does : ∀ {i : Nat} {s : S.SState} {e : S.SEv}, tr[i]? = some (s, e) → Does I os o d₀ s (f i).thr e
    (stateAt tr fin (i + 1)) (f (i + 1)).thr (f i).mid (f i).due (f (i + 1)).mid (f (i + 1)).due

/-- Every run of an image is a walk through its lines. -/
theorem walk_of (R : Runs I T o d₀) (H : Host I img os hw) (hr : S.SRun img os hw (S.SState.start os) tr fin)
    (ho : ∀ q ∈ tr, Own q.2) : ∃ f, Walk I T o d₀ os tr fin f := by
  obtain ⟨h0, h1⟩ := step_on hr
  have hm : ∀ x, (S.SState.start os).mem x = 0 := fun x => by
    show (if os.persistent x = true then os.startDurable x % 256 else 0) = 0
    rw [H.persistent]
    rfl
  have ha : Alive I T o d₀ (S.Thread.start os.startRegs os.startFlags) (S.SState.start os) :=
    .first R H rfl hm rfl rfl
  obtain ⟨f, h2, h3, h4⟩ := choose_path (n := tr.length) (x := (⟨o, d₀, S.Thread.start os.startRegs os.startFlags⟩ : Place))
    (P := fun i p => Alive I T p.mid p.due p.thr (stateAt tr fin i))
    (R := fun i p q => ∀ {s : S.SState} {e : S.SEv}, tr[i]? = some (s, e) → Does I os o d₀ s p.thr e
      (stateAt tr fin (i + 1)) q.thr p.mid p.due q.mid q.due) (by rw [h0]; exact ha) fun i hi p hp => by
        have hq : tr[i]? = some (tr[i].1, tr[i].2) := List.getElem?_eq_getElem hi
        rw [state_at hq] at hp
        obtain ⟨u', d', t', h5, h6⟩ := hp.does R H (h1 hq) (ho _ (List.mem_of_getElem? hq))
        refine ⟨⟨u', d', t'⟩, h5, fun {s e} hs => ?_⟩
        cases hq.symm.trans hs
        exact h6
  refine ⟨f, by rw [h2], by rw [h2], ?_, h3, fun {i s e} hs => h4 i (place_inside hs) hs⟩
  rw [h0, h2]
  exact ⟨⟨_, _, rfl⟩, hm, rfl⟩

section shown

variable (H : Host I img os hw) (h : Alive I T u d t s)

include H h

/-- The operation of an instruction. -/
theorem shown_exec {j : S.SInstr} {m : Option S.SOp} (hq : tr[i]? = some (s, .exec 0 t.rip))
    (hc : I.code t.rip = some (j, m)) : tr.op img i = m.map fun o => o.read t := by
  rw [S.STrace.op, hq]
  show (img.ann t.rip).bind (fun o => (s.threads 0).map fun t => o.read t) = _
  rw [H.ann, hc, h.zero]
  cases m <;> rfl

theorem shown_called {n r : Nat} {args : List Nat} {ps : List S.Pending} (hq : tr[i]? = some (s, .call 0 n args r ps))
    (hc : I.code t.rip = some (.syscall, none)) : tr.op img i = none := by
  rw [S.STrace.op, hq]
  show (s.threads 0).bind (fun t => (img.ann t.rip).map fun o => o.read t) = _
  rw [h.zero]
  show (img.ann t.rip).map _ = _
  rw [H.ann, hc]
  rfl

theorem shown_miss (hq : tr[i]? = some (s, .miss 0)) (hc : I.code t.rip = some (.syscall, none)) :
    tr.op img i = none := by
  rw [S.STrace.op, hq]
  show (s.threads 0).bind (fun t => (img.ann t.rip).map fun o => o.read t) = _
  rw [h.zero]
  show (img.ann t.rip).map _ = _
  rw [H.ann, hc]
  rfl

theorem shown_intr (hq : tr[i]? = some (s, .intr 0)) (hc : I.code t.rip = some (.syscall, none)) :
    tr.op img i = none := by
  rw [S.STrace.op, hq]
  show (s.threads 0).bind (fun t => (img.ann t.rip).map fun o => o.read t) = _
  rw [h.zero]
  show (img.ann t.rip).map _ = _
  rw [H.ann, hc]
  rfl

/-- Only a marked instruction shows an operation. -/
theorem Does.op (hq : tr[i]? = some (s, e)) (hd : Does I os o d₀ s t e s' t' u d u' d') {x : S.SOpV}
    (hx : tr.op img i = some x) : ∃ (g : S.GReg) (n : Nat) (m : S.SOp) (v : Mid), Quiets u v ∧
      Marks I t s.mapped m v d u' d' ∧ x = m.read t ∧ ptOf t' s' = ((ptOf t s).set g n).next := by
  have no {p : Prop} (h : tr.op img i = none) : p := by rw [h] at hx; cases hx
  cases hd with
  | still hs =>
    refine no ?_
    rw [S.STrace.op, hq]
    cases e <;> first | rfl | exact hs.elim
  | crash he => subst he; exact no (by rw [S.STrace.op, hq])
  | go he _ _ hc => subst he; exact no (shown_exec H h hq hc)
  | mark he _ _ hc hv hm hp =>
    subst he
    rw [shown_exec H h hq hc] at hx
    exact ⟨_, _, _, _, hv, hm, (Option.some.inj hx).symm, hp⟩
  | call he _ _ hc => subst he; exact no (shown_called H h hq hc)
  | miss he _ _ hc => subst he; exact no (shown_miss H h hq hc)
  | intr _ he _ _ hc => subst he; exact no (shown_intr H h hq hc)

end shown

end Gabbro.Core.Lang.M0a.OnS
