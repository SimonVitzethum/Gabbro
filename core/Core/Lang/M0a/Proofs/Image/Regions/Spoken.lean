module

public import Core.Lang.M0a.Proofs.B.Header
public import Core.Lang.M0a.Proofs.Image.OnA.Path
public import Core.Lang.M0a.Proofs.Image.Regions.Traced

/-
  What a run of the image of a program says, along its walk: it sends on declared channels, it looks for answers to
  declared questions, and no look comes after the one that found the answer, until a crash.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal Gabbro.Core.Ref

variable {I : Img} {T : Mid → Due → Pt → Prop} {o u u' v w : Mid} {d d' d₀ : Due} {t t' : S.Thread} {s s' : S.SState}
  {img : S.SImage} {os : S.Os} {hw : S.SHw} {e : S.SEv} {tr : S.STrace} {fin : S.SState} {f : Nat → Place}
  {i j k k' q n r c : Nat} {args : List Nat} {ps : List S.Pending} {l l' m : List (Option Deed)} {p : Prog}

/-- Steps nobody sees go on with a story, without a crash. -/
theorem Story.quiets (h : Story o l u) (hq : Quiets u v) : ∃ m, Story o (l ++ m) v ∧ none ∉ m := by
  induction hq with
  | refl => exact ⟨[], by rw [List.append_nil]; exact h, List.not_mem_nil⟩
  | tail _ hs ih =>
    obtain ⟨m, h1, h2⟩ := ih
    obtain ⟨d, hs, _⟩ := hs
    cases d with
    | none => exact ⟨m, .step h1 hs, h2⟩
    | some d =>
      refine ⟨m ++ [some d], by rw [← List.append_assoc]; exact .deed h1 hs, fun h => ?_⟩
      rcases List.mem_append.mp h with h | h
      · exact h2 h
      · cases List.mem_singleton.mp h

/-- What a step of the machine adds to the deeds: a crash, or deeds with the answer an answered look finds. -/
def Adds (e : S.SEv) (l l' : List (Option Deed)) : Prop :=
  e = .crash ∧ l' = l ++ [none] ∨ e ≠ .crash ∧ ∃ m, l' = l ++ m ∧ none ∉ m ∧
    ∀ n args r ps, (n = 0 ∨ n = 9) → e = .call 0 n args r ps → some (Deed.look (args.getD 0 0) (some r)) ∈ m

/-- The line of a message. -/
theorem Does.sends (hd : Does I os o d₀ s t e s' t' u d u' d') (he : e = .call 0 1 args r ps) :
    ∃ v w x, Quiets u v ∧ v.Step (some (.send (args.getD 0 0) x)) w := by
  subst he
  cases hd with
  | still hs => exact hs.elim
  | crash he | go he | mark he | miss he | intr _ he => cases he
  | call he _ _ _ _ hv hc =>
    generalize ha : t.reg .rax = a at he
    cases he
    cases hc with
    | send _ h1 _ hs => exact ⟨_, _, _, hv, by rw [show t.args.getD 0 0 = _ from h1]; exact hs⟩
    | map h | noMap h | unmap h | look h | exit h | wait h => rw [ha] at h; cases h

/-- The line of an answered look. -/
theorem Does.looks (hd : Does I os o d₀ s t e s' t' u d u' d') (hn : n = 0 ∨ n = 9)
    (he : e = .call 0 n args r ps) :
    ∃ v, Quiets u v ∧ v.Step (some (.look (args.getD 0 0) (some r))) u' := by
  subst he
  cases hd with
  | still hs => exact hs.elim
  | crash he | go he | mark he | miss he | intr _ he => cases he
  | call he _ _ _ _ hv hc =>
    generalize ha : t.reg .rax = a at he
    cases he
    cases hc with
    | look _ h1 _ hs | wait _ h1 hs => exact ⟨_, hv, by rw [show t.args.getD 0 0 = _ from h1]; exact hs⟩
    | map h | noMap h | unmap h | send h | exit h => rw [ha] at h; rcases hn with rfl | rfl <;> cases h

/-- The line of a look that finds nothing. -/
theorem Does.misses (hd : Does I os o d₀ s t e s' t' u d u' d') (he : e = .miss k) :
    t.reg .rax = 9 ∧ ∃ v, Quiets u v ∧ v.Step (some (.look (t.reg .rdi) none)) u' := by
  subst he
  cases hd with
  | still hs => exact hs.elim
  | crash he | go he | mark he | call he | intr _ he => cases he
  | miss _ _ _ _ h9 h1 _ hv hs => exact ⟨h9, _, hv, by rw [h1]; exact hs⟩

/-- The line of a wait that a signal ends. -/
theorem Does.signals (hd : Does I os o d₀ s t e s' t' u d u' d') (he : e = .intr k) :
    I.waits ∧ t.reg .rax = 0 ∧ ∃ v, Quiets u v ∧ v.Step (some (.look (t.reg .rdi) none)) u' := by
  subst he
  cases hd with
  | still hs => exact hs.elim
  | crash he | go he | mark he | call he | miss he => cases he
  | intr hw _ _ _ _ h0 h1 hv hs => exact ⟨hw, h0, _, hv, by rw [h1]; exact hs⟩

/-- A step goes on with the story of its walk. -/
theorem Does.story (hd : Does I os o d₀ s t e s' t' u d u' d') (h : Story o l u) :
    ∃ l', Story o l' u' ∧ Adds e l l' := by
  by_cases hc : ∃ n args r ps, (n = 0 ∨ n = 9) ∧ e = .call 0 n args r ps
  · obtain ⟨n, args, r, ps, hn, rfl⟩ := hc
    obtain ⟨v, hv, hs⟩ := hd.looks hn rfl
    obtain ⟨m, h1, h2⟩ := h.quiets hv
    refine ⟨_, .deed h1 hs, .inr ⟨nofun, m ++ [_], List.append_assoc _ _ _, fun h => ?_, fun _ _ _ _ _ he => ?_⟩⟩
    · rcases List.mem_append.mp h with h | h
      · exact h2 h
      · cases List.mem_singleton.mp h
    · cases he
      exact List.mem_append_right _ List.mem_cons_self
  · -- no answer: the deeds of the step
    have plain : ∀ {v w : Mid} {a : Option Deed}, e ≠ .crash → Quiets u v → (v = w ∨ v.Step a w) →
        ∃ l', Story o l' w ∧ Adds e l l' := by
      intro v w a he hv hw
      obtain ⟨m, h1, h2⟩ := h.quiets hv
      have ha : ∀ n args r ps, (n = 0 ∨ n = 9) → e = .call 0 n args r ps → ∀ {P : Prop}, P :=
        fun _ _ _ _ hn he => (hc ⟨_, _, _, _, hn, he⟩).elim
      rcases hw with rfl | hw
      · exact ⟨_, h1, .inr ⟨he, m, rfl, h2, fun _ _ _ _ hn he => ha _ _ _ _ hn he⟩⟩
      · cases a with
        | none => exact ⟨_, .step h1 hw, .inr ⟨he, m, rfl, h2, fun _ _ _ _ hn he => ha _ _ _ _ hn he⟩⟩
        | some a =>
          refine ⟨_, .deed h1 hw, .inr ⟨he, m ++ [some a], List.append_assoc _ _ _, fun h => ?_,
            fun _ _ _ _ hn he => ha _ _ _ _ hn he⟩⟩
          rcases List.mem_append.mp h with h | h
          · exact h2 h
          · cases List.mem_singleton.mp h
    cases hd with
    | still hs => exact plain (a := none) (fun he => by rw [he] at hs; exact hs) .refl (.inl rfl)
    | crash he => exact ⟨_, .crash h, .inl ⟨he, rfl⟩⟩
    | go he _ _ _ _ hv => exact plain (a := none) (by rw [he]; exact nofun) hv (.inl rfl)
    | mark he _ _ _ hv hm =>
      have he : e ≠ .crash := by rw [he]; exact nofun
      cases hm with
      | held h | drop _ h => exact plain he hv (.inr h)
      | given | enter | leave => exact plain (a := none) he hv (.inl rfl)
    | call he _ _ _ _ hv hc =>
      have he : e ≠ .crash := by rw [he]; exact nofun
      cases hc with
      | map _ _ _ _ _ _ h | noMap _ _ _ h | send _ _ _ h | look _ _ _ h | exit _ _ _ h | wait _ _ h =>
        exact plain he hv (.inr h)
      | unmap => exact plain (a := none) he hv (.inl rfl)
    | miss he _ _ _ _ _ _ hv h | intr _ he _ _ _ _ _ hv h =>
      exact plain (by rw [he]; exact nofun) hv (.inr h)

/-- The deeds along a walk. -/
theorem Walk.story (W : Walk I T o d₀ os tr fin f) : ∃ l : Nat → List (Option Deed), l 0 = [] ∧
    (∀ i, i ≤ tr.length → Story o (l i) (f i).mid) ∧ ∀ {i : Nat} {s : S.SState} {e : S.SEv}, tr[i]? = some (s, e) →
      Adds e (l i) (l (i + 1)) := by
  obtain ⟨l, h1, h2, h3⟩ := choose_path (n := tr.length) (x := ([] : List (Option Deed)))
    (P := fun i l => Story o l (f i).mid)
    (R := fun i l l' => ∀ {s : S.SState} {e : S.SEv}, tr[i]? = some (s, e) → Adds e l l') (by rw [W.mid]; exact .nil)
    fun i hi l h => by
      have hq : tr[i]? = some (tr[i].1, tr[i].2) := List.getElem?_eq_getElem hi
      obtain ⟨l', h1, h2⟩ := (W.does hq).story h
      refine ⟨l', h1, fun {s e} hs => ?_⟩
      cases hq.symm.trans hs
      exact h2
  exact ⟨l, h1, h2, fun {i s e} hq => h3 i (List.getElem?_eq_some_iff.mp hq).1 hq⟩

/-- Without a crash the exchanges go on. -/
theorem exs_more : ∀ {m l : List (Option Deed)}, none ∉ m → exs (l ++ m) = exs l ++ m.flatMap exOf
  | [], l, _ => by rw [List.append_nil, List.flatMap_nil, List.append_nil]
  | none :: _, _, h => absurd List.mem_cons_self h
  | some d :: m, l, h => by
    rw [List.append_cons, exs_more fun h' => h (List.mem_cons_of_mem _ h'), exs_snoc, List.flatMap_cons,
      ← List.append_assoc]
    rfl

/-- A look may find nothing. -/
theorem look_none {a : Option Nat} (h : u.Step (some (.look q a)) v) : ∃ w, u.Step (some (.look q none)) w := by
  cases h
  exact ⟨_, .take nofun⟩

/-- An answer found is one of the answers. -/
theorem answered_mem {w : Nat} : ∀ {A : List Nat} {t : List Exchange}, .look q (some w) ∈ t → q ∈ Lang.M0a.answered A t
  | A, t, h => by
    obtain ⟨a, b, rfl⟩ := List.append_of_mem h
    rw [answered_append]
    exact answered_sub (t := b) List.mem_cons_self

namespace Traced

section any

variable (K : Traced I T o d₀ img os hw tr fin f)

include K

/-- The step of an input is an answered look, or a signal that ends a wait. -/
theorem input_at {l r : Nat} (h : tr.input img i k q l r) :
    (∃ s n args r' ps, (n = 0 ∨ n = 9) ∧ tr[i]? = some (s, .call 0 n args r' ps) ∧ q = args.getD 0 0) ∨
      ∃ s, tr[i]? = some (s, .intr k) ∧ I.waits ∧ (f i).thr.reg .rax = 0 ∧ q = (f i).thr.reg .rdi := by
  rcases h with ⟨s, n, args, r', ps, hq, _, h1, _⟩ | ⟨s, t, hq, ht, h1, _⟩
  · left
    cases (show k = 0 from K.seen.own_at hq)
    rw [K.seen.io] at h1
    have h1 : (if n = 0 then some (args.getD 0 0) else if n = 9 ∧ args.getD 2 0 ≠ 0 then some (args.getD 0 0)
      else none) = some q := h1
    rcases K.seen.calls _ (List.mem_of_getElem? hq) _ _ _ _ _ rfl with rfl | rfl | rfl | ⟨rfl, h2⟩ | rfl | rfl
    · cases h1
    · cases h1
    · cases h1
    · rw [if_neg nofun, if_pos ⟨rfl, h2⟩] at h1
      exact ⟨s, 9, args, r', ps, .inr rfl, hq, (Option.some.inj h1).symm⟩
    · cases h1
    · rw [if_pos rfl] at h1
      exact ⟨s, 0, args, r', ps, .inl rfl, hq, (Option.some.inj h1).symm⟩
  · obtain ⟨h2, _, h3⟩ := K.at_ hq
    obtain ⟨h4, h0, _⟩ := h3.signals rfl
    obtain ⟨_, rfl⟩ := h2.unique ht
    rw [K.seen.io, h0] at h1
    exact .inr ⟨s, hq, h4, h0, (Option.some.inj h1).symm⟩

/-- The line of a step that looks for an answer. -/
theorem look_line (h : (∃ l r, tr.input img i k q l r) ∨ tr.missed img i k q) :
    i < tr.length ∧ ∃ v w a, Quiets (f i).mid v ∧ v.Step (some (.look q a)) w := by
  rcases h with ⟨l, r, h⟩ | ⟨s, t, hq, ht, h⟩
  · rcases K.input_at h with ⟨s, n, args, r', ps, hn, hq, rfl⟩ | ⟨s, hq, _, _, rfl⟩
    · obtain ⟨v, hv, hs⟩ := (K.at_ hq).2.2.looks hn rfl
      exact ⟨(List.getElem?_eq_some_iff.mp hq).1, v, _, _, hv, hs⟩
    · obtain ⟨_, _, v, hv, hs⟩ := (K.at_ hq).2.2.signals rfl
      exact ⟨(List.getElem?_eq_some_iff.mp hq).1, v, _, _, hv, hs⟩
  · obtain ⟨h1, _, h2⟩ := K.at_ hq
    obtain ⟨_, rfl⟩ := h1.unique ht
    obtain ⟨h9, v, hv, hs⟩ := h2.misses rfl
    rw [K.seen.io, h9] at h
    have h : (if 9 = 9 ∧ (f i).thr.args.getD 2 0 ≠ 0 then some ((f i).thr.reg .rdi) else none) = some q := h
    split at h
    · cases h
      exact ⟨(List.getElem?_eq_some_iff.mp hq).1, v, _, _, hv, hs⟩
    · cases h

/-- The line of an output. -/
theorem send_line {x : Nat} (h : tr.output img i k c q x) :
    i < tr.length ∧ ∃ v w y, Quiets (f i).mid v ∧ v.Step (some (.send c y)) w := by
  obtain ⟨s, n, args, r, ps, hq, h1⟩ := h
  cases (show k = 0 from K.seen.own_at hq)
  rw [K.seen.io] at h1
  have h1 : (if n = 1 then some (args.getD 0 0, args.getD 1 0, args.getD 2 0) else none) = some (c, q, x) := h1
  split at h1
  · rename_i hn
    subst hn
    cases h1
    obtain ⟨v, w, y, hv, hs⟩ := (K.at_ hq).2.2.sends rfl
    exact ⟨(List.getElem?_eq_some_iff.mp hq).1, v, w, y, hv, hs⟩
  · cases h1

end any

variable (K : Traced I T (.first p.code) d₀ img os hw tr fin f) (hp : p.Accepted)

include K hp

/-- **Messages go to declared channels.** -/
theorem sent {x : Nat} (h : tr.output img i k c q x) :
    (channelOfText p.text c).isSome = true ∧ c ∈ (List.range p.links.length).map (· + 1) := by
  obtain ⟨hi, v, w, y, hv, hs⟩ := K.send_line h
  obtain ⟨l, _, h1, _⟩ := K.walk.story
  obtain ⟨m, h2, _⟩ := (h1 i (Nat.le_of_lt hi)).quiets hv
  have hw : w.over = false := by cases hs; rfl
  obtain ⟨o, h3⟩ := hp.traceNew Regs.new_zero (h2.went rfl (step_source hs) (hs.went hw went_cut))
  have hm : Exchange.send c y ∈ exs (l i ++ m) ++ (exOf (some (.send c y)) ++ []) :=
    List.mem_append_right _ List.mem_cons_self
  exact ⟨hp.declared h3 hm rfl, hp.spoken h3 hm rfl⟩

/-- **Looks are for the answers to declared questions.** -/
theorem looked (h : (∃ l r, tr.input img i k q l r) ∨ tr.missed img i k q) :
    (channelOfText p.text q).isSome = true ∧ q ∈ p.questionNumbers := by
  obtain ⟨hi, v, w, a, hv, hs⟩ := K.look_line h
  obtain ⟨l, _, h1, _⟩ := K.walk.story
  obtain ⟨m, h2, _⟩ := (h1 i (Nat.le_of_lt hi)).quiets hv
  obtain ⟨o, h3⟩ := h2.source hp hs (by cases hs; rfl)
  obtain ⟨x, hx, he⟩ := List.mem_filterMap.mp (Prog.asked_before h3)
  have hx' : Exchange.ask q ∈ exs (l i ++ m) := by
    cases x <;> cases he
    exact hx
  have hm := List.mem_append_left [Exchange.look q a] hx'
  exact ⟨hp.declared h3 hm rfl, hp.question h3 hm⟩

/-- **No look comes after the answer**, until a crash: so an answer is the last its question got. (A signal that ends a
    wait is an answer of S, and no question of a wait is asked twice; the lines of today wait for nothing.) -/
theorem answered_once (hn : ¬ I.waits) {l r : Nat} (h : tr.input img i k q l r)
    (h' : (∃ l r, tr.input img j k' q l r) ∨ tr.missed img j k' q) (hij : i < j) : S.CrashBetween tr i j := by
  refine Classical.byContradiction fun hc => ?_
  obtain ⟨s, n₀, args, r', ps, hn₀, hq, rfl⟩ := (K.input_at h).resolve_right fun ⟨_, _, h, _⟩ => hn h
  obtain ⟨hj, v, w, a, hv, hs⟩ := K.look_line h'
  obtain ⟨g, _, h1, h2⟩ := K.walk.story
  -- the answer stays one of the answers
  have key : ∀ n, i + n < j → args.getD 0 0 ∈ Lang.M0a.answered [] (exs (g (i + n + 1))) := fun n => by
    induction n with
    | zero =>
      intro _
      rcases h2 hq with ⟨h3, _⟩ | ⟨_, m, h3, h4, h5⟩
      · cases h3
      · rw [Nat.add_zero, h3, exs_more h4, answered_append]
        exact answered_mem (List.mem_flatMap.mpr ⟨_, h5 _ _ _ _ hn₀ rfl, List.mem_cons_self⟩)
    | succ n ih =>
      intro hn
      have hq' : tr[i + (n + 1)]? = some (tr[i + (n + 1)].1, tr[i + (n + 1)].2) :=
        List.getElem?_eq_getElem (Nat.lt_trans hn hj)
      rcases h2 hq' with ⟨h3, _⟩ | ⟨_, m, h3, h4, _⟩
      · exact absurd ⟨_, _, Nat.lt_add_of_pos_right (Nat.succ_pos n), hn, hq'.trans (by rw [h3])⟩ hc
      · rw [h3, exs_more h4, answered_append]
        exact answered_sub (ih (Nat.lt_of_succ_lt hn))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hij
  obtain ⟨m, h3, h4⟩ := (h1 _ (Nat.le_of_lt hj)).quiets hv
  obtain ⟨w', hs'⟩ : ∃ w', v.Step (some (.look (args.getD 0 0) none)) w' := look_none hs
  refine (h3.look hp hs').1 ?_
  rw [exs_more h4, answered_append]
  exact answered_sub (key n (Nat.lt_succ_self _))

end Traced

end Gabbro.Core.Lang.M0a.OnS
