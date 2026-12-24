module

public import Core.Lang.M0a.Proofs.Image.Legs.Seen

/-
  The guarantees of a run on machine S that rest on what an image does not have: a second thread, a lock, a key, a
  point, an answer acted on, a release, a flush, a window.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {img : S.SImage} {os : S.Os} {hw : S.SHw} {s : S.SState} {tr : S.STrace} {i j k : Nat}

/-- The operations an image marks. -/
def few : S.SOpV → Bool
  | .alloc _ _ label kind _ _ => label == 0 && (kind == 0 || kind == S.privateKind)
  | .finishRegion _ r => r
  | .clause _ | .finishPrivate _ => true
  | _ => false

theorem few_read {o : S.SOp} (h : Marking (some o)) (t : S.Thread) : few (o.read t) = true := by
  rcases h with h | h | h | h | h | h <;> cases h <;> rfl

theorem Seen.op (h : Seen img tr s) {o : S.SOpV} (ho : tr.op img i = some o) : few o = true := by
  rw [S.STrace.op] at ho
  have one : ∀ {a : Nat} {x : Option S.Thread}, ((img.ann a).bind fun o => x.map fun t => o.read t) = some o →
      few o = true := fun {a x} hx => by
    obtain ⟨o', h1, h2⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨t, _, rfl⟩ := Option.map_eq_some_iff.mp h2
    exact few_read (h1 ▸ h.ann a) t
  have two : ∀ {x : Option S.Thread}, (x.bind fun t => (img.ann t.rip).map fun o => o.read t) = some o →
      few o = true := fun {x} hx => by
    obtain ⟨t, _, h2⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.mp h2
    exact few_read (h1 ▸ h.ann t.rip) t
  split at ho
  · exact one ho
  · exact two ho
  · exact two ho
  · exact two ho
  · cases ho

theorem Seen.not_op (h : Seen img tr s) {o : S.SOpV} (hf : few o = false) : tr.op img i ≠ some o := fun ho => by
  have := h.op ho
  rw [hf] at this
  cases this

theorem Seen.own_at (h : Seen img tr s) {q : S.SState × S.SEv} (hq : tr[i]? = some q) : Own q.2 :=
  h.own q (List.mem_of_getElem? hq)

theorem Seen.thread (h : Seen img tr s) (hk : tr.thread i = some k) : k = 0 := by
  obtain ⟨⟨s₁, e⟩, hq, he⟩ := Option.bind_eq_some_iff.mp hk
  have ho := h.own_at hq
  cases e <;> first | exact ho.elim | cases he <;> exact ho | cases he

theorem Alone.unique (h : Alone s) {t : S.Thread} (hk : s.threads k = some t) : k = 0 ∧ t.entry = 0 := by
  obtain ⟨t₁, h1, h2, _⟩ := h
  rw [h1] at hk
  replace hk : (if k = 0 then some t₁ else none) = some t := hk
  by_cases h0 : k = 0
  · rw [if_pos h0] at hk
    cases hk
    exact ⟨h0, h2⟩
  · rw [if_neg h0] at hk
    cases hk

theorem Seen.threadAt (h : Seen img tr s) {t : S.Thread} (hk : tr.threadAt i k = some t) : k = 0 ∧ t.entry = 0 := by
  obtain ⟨q, hq, he⟩ := Option.bind_eq_some_iff.mp hk
  exact (h.alone q (List.mem_of_getElem? hq)).unique he

theorem Seen.access (h : Seen img tr s) {a : S.SAccess} (ha : tr.access img i = some a) : a.thread = 0 := by
  rw [S.STrace.access] at ha
  split at ha
  · rename_i s₁ k rip hq
    have hk : k = 0 := h.own_at hq
    obtain ⟨t, _, ht⟩ := Option.bind_eq_some_iff.mp ha
    split at ht <;> cases ht <;> exact hk
  · cases ha

theorem Seen.touches (h : Seen img tr s) {x : S.STouch} (hx : x ∈ tr.touches img i) :
    x.who = 0 ∧ x.outside = false := by
  rw [S.STrace.touches] at hx
  split at hx
  · rename_i s₁ k n args r ps hq
    have hk : k = 0 := h.own_at hq
    subst hk
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx <;>
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
        exact ⟨rfl, rfl⟩
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      exact ⟨rfl, rfl⟩
  · rename_i hq
    rw [List.mem_singleton.mp hx]
    exact ⟨h.own_at hq, rfl⟩
  · rename_i hq
    exact (h.own_at hq).elim
  · rename_i hq
    exact (h.own_at hq).elim
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact ⟨h.access (Option.mem_toList.mp ha), rfl⟩

theorem Seen.no_grant (h : Seen img tr s) {q : S.SState × S.SEv} (hq : q ∈ tr) {n : Nat} {args : List Nat} {r : Nat}
    {ps : List S.Pending} (he : q.2 = .call k n args r ps) : img.io.grants n args = none := by
  rw [h.io]
  rcases h.calls q hq k n args r ps he with rfl | rfl | rfl | ⟨rfl, _⟩ | rfl | rfl <;> rfl

theorem Seen.no_window (h : Seen img tr s) {q a : Nat} {w : Bool} : ¬ S.WindowOpen tr img hw q a i w := fun hw' => by
  obtain ⟨g, s₁, k, n, args, r, ps, _, h3, h4⟩ := window_call hw'
  rw [h.no_grant (List.mem_of_getElem? h3) rfl] at h4
  cases h4

theorem Seen.no_key (h : Seen img tr s) {c a : Nat} : ¬ S.LiveKindAt tr img c i 1 a :=
  fun ⟨_, _, label, _, _, ho, _⟩ => h.not_op (o := .alloc _ _ label 1 _ _) (Bool.and_false (label == 0)) ho

section legs

variable (h : Seen img tr s)

include h

theorem Seen.lockDiscipline : S.LockDiscipline tr img :=
  ⟨fun _ _ _ _ _ ho => absurd ho (h.not_op rfl), fun _ _ _ _ ho => absurd ho (h.not_op rfl),
    fun _ _ _ _ _ ho => absurd ho (h.not_op rfl)⟩

theorem Seen.lockExclusive : S.LockExclusive tr img := fun _ _ _ _ _ _ _ _ _ ho => absurd ho (h.not_op rfl)

theorem Seen.required : S.Required tr img := fun _ _ ho => absurd ho (h.not_op rfl)

theorem Seen.askProvenance : S.AskProvenance tr img := fun _ _ _ _ _ ho => absurd ho (h.not_op rfl)

theorem Seen.current : S.Current tr img := fun _ _ _ _ _ ho => absurd ho (h.not_op rfl)

theorem Seen.constTime : S.ConstTime tr img := fun _ _ _ _ _ _ ho => absurd ho (h.not_op rfl)

theorem Seen.holdWithin : S.HoldWithin tr img :=
  ⟨fun _ _ _ _ _ _ ho => absurd ho (h.not_op rfl), fun _ _ _ _ _ _ _ _ ho => absurd ho (h.not_op rfl)⟩

theorem Seen.switchesDeclared : S.SwitchesDeclared tr img := fun _ _ _ _ ho => absurd ho (h.not_op rfl)

theorem Seen.ctxKnown : S.CtxKnown tr img := fun _ _ _ ht => ⟨0, by rw [(h.threadAt ht).2]; exact h.ctx⟩

theorem Seen.raceFree : S.RaceFree tr img := fun _ _ x y _ hx hy hn => by
  obtain ⟨h1, h2⟩ := h.touches hx
  obtain ⟨h3, h4⟩ := h.touches hy
  exact absurd (by rw [h1, h2, h3, h4]) hn

theorem Seen.clausesKept : S.ClausesKept tr img := fun i b ho => by
  cases b with
  | true => rfl
  | false =>
    obtain ⟨q, hq, hop⟩ : ∃ q, tr[i]? = some q ∧ S.STrace.op [q] img 0 = some (.clause false) := by
      rw [S.STrace.op] at ho
      cases hq : tr[i]? with
      | none => rw [hq] at ho; cases ho
      | some q => rw [hq] at ho; exact ⟨q, rfl, ho⟩
    have hown := h.own_at hq
    have ht : S.STrace.thread [q] 0 = some 0 := by
      obtain ⟨s₁, e⟩ := q
      cases e <;> first | exact hown.elim | exact congrArg some hown | cases hop
    have hc : S.STrace.ctx [q] img 0 0 = some 0 := by
      obtain ⟨t, h1, h2, _⟩ := h.alone q (List.mem_of_getElem? hq)
      show (q.1.threads 0).bind _ = _
      rw [h1]
      show img.decl.ctxOf t.entry = some 0
      rw [h2]
      exact h.ctx
    have hm : markBy img 0 q = some (7, 0) := by
      simp only [markBy, ht, hc, hop]
      rfl
    obtain ⟨d, hd⟩ := h.marks (7, 0) (by
      rw [sMarksOf_eq]
      exact List.mem_filterMap.mpr ⟨q, List.mem_of_getElem? hq, hm⟩)
    rcases d with _ | d
    · cases hd
    · cases d <;> cases hd

theorem Seen.oncePerStart : S.OncePerStart tr img := by
  have none_starts : ∀ i t, ¬ tr.starts i t := fun i t ⟨s₁, k, n, args, r, ps, hq, h1, h2⟩ => by
    obtain ⟨t₁, h3, _⟩ := h.alone _ (List.mem_of_getElem? hq)
    by_cases h0 : t = 0
    · rw [show s₁.threads = _ from h3, h0] at h1
      cases h1
    · obtain ⟨t₂, ht⟩ := Option.isSome_iff_exists.mp h2
      obtain ⟨q, hq', ht⟩ := Option.bind_eq_some_iff.mp ht
      exact h0 ((h.alone q (List.mem_of_getElem? hq')).unique ht).1
  exact ⟨fun i _ t _ _ _ h1 => absurd h1 (none_starts i t), fun i t h1 => absurd h1 (none_starts i t)⟩

end legs

end Gabbro.Core.Lang.M0a.OnS
