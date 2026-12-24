module

public import Core.Lang.M0a.Proofs.Run.Places
public import Core.Lang.M0a.Proofs.Sound.Loop

/-
  The runs of an accepted program find every answer once: its questions have different numbers, and each is asked at one
  place outside of loops.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

variable {d : Decls} {p : Prog}

/-- What a checker does after its first step. -/
theorem bind_then {α β : Type} {x : Res α} {f : α → Res β} {y : β} {P : Prop} (h : x.bind f = .ok y)
    (hf : ∀ a, f a = .ok y → P) : P := let ⟨a, _, h⟩ := bind_ok h; hf a h

/-- A checked block asks declared questions only. -/
theorem asked_known : ∀ {b : Body} {p : Place} {ps : List Place}, b.check d p = .ok ps → b.asked ⊆ d.questions
  | .done, _, _, _ | .ret, _, _, _ => List.nil_subset _
  | .letNum _ _ _ _ k, _, _, h =>
    bind_then h fun _ h => bind_then h fun _ h => bind_then h fun _ h => asked_known (b := k) h
  | .setNum _ _ k, _, _, h => bind_then h fun _ h => bind_then h fun _ h => bind_then h fun _ h => asked_known (b := k)
    h
  | .letLoad _ _ _ _ k, _, _, h =>
    bind_then h fun _ h => bind_then h fun _ h => bind_then h fun _ h => asked_known (b := k) h
  | .setLoad _ _ _ k, _, _, h =>
    bind_then h fun _ h => bind_then h fun _ h => bind_then h fun _ h => bind_then h fun _ h => asked_known (b := k) h
  | .store _ _ _ k, _, _, h => bind_then h fun _ h => bind_then h fun _ h => bind_then h fun _ h =>
    bind_then h fun _ h => bind_then h fun _ h => asked_known (b := k) h
  | .alloc _ _ _ r k, _, _, h => by
    rw [Body.check] at h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    exact List.append_subset.mpr ⟨asked_known (b := r) h1, asked_known (b := k) h⟩
  | .free _ k, _, _, h => bind_then h fun _ h => asked_known (b := k) h
  | .send _ _ k, _, _, h => bind_then h fun _ h => bind_then h fun _ h => bind_then h fun _ h => asked_known (b := k) h
  | .ask _ _ _ k, _, _, h => by
    rw [Body.check] at h
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    exact List.cons_subset.mpr ⟨List.contains_iff_mem.mp (need_ok h1), asked_known (b := k) h⟩
  | .poll _ _ _ _ r k, _, _, h => by
    rw [Body.check] at h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨_, h1, h⟩ := bind_ok h
      obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨_, _, h⟩ := bind_ok h
      exact List.append_subset.mpr ⟨asked_known (b := r) h1, asked_known (b := k) h⟩
    · cases h
    · cases h
  | .ite _ r k, _, _, h => by
    rw [Body.check] at h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    refine List.append_subset.mpr ⟨asked_known (b := r) h1, ?_⟩
    split at h
    · rename_i hk
      rw [isDone_eq hk]
      exact List.nil_subset _
    · exact asked_known (b := k) h
  | .alt _ r e k, _, _, h => by
    rw [Body.check] at h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h2, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    refine List.append_subset.mpr ⟨List.append_subset.mpr ⟨asked_known (b := r) h1, asked_known (b := e) h2⟩, ?_⟩
    have done : k.isDone = true → k.asked ⊆ d.questions := fun hk => by
      rw [isDone_eq hk]
      exact List.nil_subset _
    split at h
    · split at h
      · rename_i hk
        exact done hk
      · cases h
    · obtain ⟨_, _, h⟩ := bind_ok h
      split at h
      · rename_i hk
        exact done hk
      · exact asked_known (b := k) h
  | .loop _ _ _ r k, _, _, h => by
    rw [Body.check] at h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    exact List.append_subset.mpr ⟨asked_known (b := r) h1, asked_known (b := k) h⟩
  | .more .., _, _, h => by
    cases more_ok h with
    | start hb _ he _ _ hk =>
      rw [Body.asked, isDone_eq hb]
      exact List.append_subset.mpr ⟨asked_known he, asked_known hk⟩
    | wait hb he _ _ hk =>
      rw [Body.asked, isDone_eq hb, isDone_eq he]
      exact asked_known hk
    | lock he _ _ _ _ hb _ _ hk =>
      rw [Body.asked, isDone_eq he, show Body.asked .done = [] from rfl, List.append_nil]
      refine List.append_subset.mpr ⟨asked_known hb, ?_⟩
      split at hk
      · rename_i hd
        rw [isDone_eq hd]
        exact List.nil_subset _
      · exact asked_known hk
  | .assert _ k, _, _, h => bind_then h fun _ h => bind_then h fun _ h => asked_known (b := k) h

theorem nodup_map {α β : Type} {f : α → β} : ∀ {l : List α}, (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup →
    (l.map f).Nodup
  | [], _, _ => .nil
  | a :: l, hf, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_map (fun x hx y hy =>
      hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) h2⟩
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
    exact h1 (hf y (List.mem_cons_of_mem _ hy) a List.mem_cons_self he ▸ hy)

theorem number_link {x : Name} (hx : x ∈ p.links.map Link.name) :
    p.number x = (p.links.map Link.name).findIdx (· == x) + 1 := if_pos (List.contains_iff_mem.mpr hx)

/-- Links have different numbers. -/
theorem number_inj {x y : Name} (hx : x ∈ p.links.map Link.name) (hy : y ∈ p.links.map Link.name)
    (h : p.number x = p.number y) : x = y := by
  rw [number_link hx, number_link hy] at h
  have h := Nat.add_right_cancel h
  have h1 := List.findIdx_lt_length_of_exists (p := (· == x)) ⟨x, hx, beq_self_eq_true x⟩
  have h2 := List.findIdx_lt_length_of_exists (p := (· == y)) ⟨y, hy, beq_self_eq_true y⟩
  have h3 := eq_of_beq (List.findIdx_getElem (w := h1))
  have h4 := eq_of_beq (List.findIdx_getElem (w := h2))
  rw [← h3, ← h4]
  exact getElem_congr_idx h

/-- What the header says of the bodies: each asks a question at one place, which no loop repeats, as no loop repeats a
    start. -/
theorem Prog.Ok.placedOnce (hp : p.Ok) {c : Ref.Ctx} (hc : c ∈ p.contexts) :
    (p.bodyOf c).asked.Nodup ∧ (p.bodyOf c).placesOk false = true := by
  obtain ⟨_, _, h1⟩ := bind_ok hp.checked.1
  obtain ⟨_, _, h1⟩ := bind_ok h1
  obtain ⟨_, _, h1⟩ := bind_ok h1
  obtain ⟨_, _, h1⟩ := bind_ok h1
  obtain ⟨_, _, h1⟩ := bind_ok h1
  obtain ⟨_, _, h1⟩ := bind_ok h1
  obtain ⟨_, _, h1⟩ := bind_ok h1
  obtain ⟨_, h1, _⟩ := bind_ok h1
  obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp (need_ok h1)
  have h4 : (decide (p.bodyOf c).asked.Nodup && (p.bodyOf c).placesOk false) = true := by
    rcases p.mem_contexts.mp hc with rfl | ⟨i, b, hb, rfl⟩
    · rw [p.bodyOf_zero]
      exact h2
    · rw [p.bodyOf_started hb]
      exact List.all_eq_true.mp h3 b (List.mem_of_getElem? hb)
  obtain ⟨h5, h6⟩ := Bool.and_eq_true_iff.mp h4
  exact ⟨decide_eq_true_eq.mp h5, h6⟩

theorem Prog.link_name {x : Name} (h : x ∈ p.decls.channels ++ p.decls.questions) : x ∈ p.links.map Link.name := by
  rcases List.mem_append.mp h with h | h <;> obtain ⟨l, hl, he⟩ := List.mem_map.mp h <;>
    exact List.mem_map.mpr ⟨l, (List.mem_filter.mp hl).1, he⟩

theorem Prog.Ok.asked_link (hp : p.Ok) {c : Ref.Ctx} (hc : c ∈ p.contexts) : ∀ x ∈ (p.bodyOf c).asked,
    x ∈ p.decls.questions := fun x hx => by
  obtain ⟨_, _, h, _, rfl⟩ := hp.contextChecked hc
  exact asked_known h hx

/-- The questions of a body have different numbers. -/
theorem Prog.Ok.asked_nodup (hp : p.Ok) {c : Ref.Ctx} (hc : c ∈ p.contexts) :
    ((p.bodyOf c).asked.map p.number).Nodup := by
  have known : ∀ q ∈ (p.bodyOf c).asked, q ∈ p.links.map Link.name := fun q hq =>
    p.link_name (List.mem_append_right _ (hp.asked_link hc q hq))
  exact nodup_map (fun x hx y hy => number_inj (known x hx) (known y hy)) (hp.placedOnce hc).1

/-- No context of an accepted program looks for an answer it has found. -/
theorem Prog.Ok.steadyAt (hp : p.Ok) {c : Ref.Ctx} (hc : c ∈ p.contexts) {tr : List Exchange} {o : Outcome}
    (h : Run (p.numberAt c) [] (p.bodyOf c) tr o) : Steady [] tr :=
  (run_steady h (hp.placedOnce hc).2 ⟨.nil, (congrArg (fun f => ((p.bodyOf c).asked.map f).Nodup)
    (p.numberAt_of c)).mpr (hp.asked_nodup hc), fun _ h => (by cases h), fun _ h => (by cases h),
    fun _ _ h => (by cases h)⟩).1

theorem steady_requires {A : List Nat} : ∀ ps : List Nat, Steady A (ps.map .require) ∧ answered A (ps.map .require) = A
  | [] => ⟨trivial, rfl⟩
  | _ :: ps => steady_requires ps

theorem steady_opening {A : List Nat} (point : Name → Nat) : ∀ (l : List Static) (n : Nat),
    Steady A (openingFrom point n l) ∧
    answered A (openingFrom point n l) = A
  | [], _ => ⟨trivial, rfl⟩
  | s :: l, n => by
    have h := steady_requires (A := A) (s.after.map point)
    have h' := steady_opening (A := A) point l (n + 1)
    rw [openingFrom, show s.after.map (fun x => Exchange.require (point x)) = (s.after.map point).map .require from
      List.map_map.symm, answered_append, h.2]
    exact ⟨steady_join h.1 (by rw [h.2]; exact h'.1), h'.2⟩

/-- No run of an accepted program looks for an answer it has found. -/
theorem Prog.Ok.steady (hp : p.Ok) {tr : List Exchange} {o : Outcome} (h : p.Runs p.number tr o) : Steady [] tr := by
  have h1 := steady_opening (A := []) p.point p.statics 1
  rcases h with ⟨_, _, h⟩ | ⟨tr', rfl, h⟩
  · rw [show openingFrom p.point 1 p.statics = tr ++ _ from h.symm] at h1
    exact (steady_append h1.1).1
  · refine steady_join h1.1 ?_
    rw [Prog.opening, h1.2]
    rcases h with ⟨_, h⟩ | ⟨t, t', rfl, h, h'⟩
    · exact steady_ends h.ofEnd
    · refine steady_join (steady_ends h.ofEnd) ?_
      rw [answered_ends h.ofEnd]
      exact hp.steadyAt p.zero_context (by rw [p.bodyOf_zero, p.numberAt_zero]; exact h')

theorem asksOf_ends {t : List Exchange} (h : ∀ x ∈ t, x.OfEnd) : asksOf t = [] :=
  List.filterMap_eq_nil_iff.mpr fun x hx => by
    have := h x hx
    cases x <;> first | rfl | exact this.elim

theorem asksOf_requires : ∀ ps : List Nat, asksOf (ps.map .require) = []
  | [] => rfl
  | _ :: ps => asksOf_requires ps

theorem asksOf_opening (point : Name → Nat) : ∀ (l : List Static) (n : Nat), asksOf (openingFrom point n l) = []
  | [], _ => rfl
  | s :: l, n => by
    have h := asksOf_opening point l (n + 1)
    rw [openingFrom, show s.after.map (fun x => Exchange.require (point x)) = (s.after.map point).map .require from
      List.map_map.symm, asksOf_append, asksOf_requires]
    exact h

/-- Nor does it ask a question again. -/
theorem Prog.Ok.asks_nodup (hp : p.Ok) {tr : List Exchange} {o : Outcome} (h : p.Runs p.number tr o) :
    (asksOf tr).Nodup := by
  have h1 := asksOf_opening p.point p.statics 1
  rcases h with ⟨_, _, h⟩ | ⟨tr', rfl, h⟩
  · rw [show openingFrom p.point 1 p.statics = tr ++ _ from h.symm, asksOf_append] at h1
    rw [(List.append_eq_nil_iff.mp h1).1]
    exact .nil
  · rw [asksOf_append, Prog.opening, h1]
    rcases h with ⟨_, h⟩ | ⟨t, t', rfl, h, h'⟩
    · rw [asksOf_ends h.ofEnd]
      exact .nil
    · rw [asksOf_append, asksOf_ends h.ofEnd]
      have h' := p.bodyOf_zero.symm ▸ h'
      exact (hp.asked_nodup p.zero_context).sublist (asks_of_run h' (hp.placedOnce p.zero_context).2)

theorem Prog.Ok.fits (hp : p.Ok) {tr : List Exchange} {o : Outcome} (h : p.Runs p.number tr o) :
    Tale.Fits ⟨[], []⟩ tr := Tale.fits (hp.steady h) (hp.asks_nodup h) fun _ _ => List.not_mem_nil

end Gabbro.Core.Lang.M0a
