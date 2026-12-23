module

public import Core.Lang.M0a.Proofs.Run.Once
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
  | .setNum _ _ k, _, _, h => bind_then h fun _ h => bind_then h fun _ h => bind_then h fun _ h => asked_known (b := k) h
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
  | .more f on _ _ _ _ _, _, _, _ => (f.off on).elim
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

/-- Links have different numbers. -/
theorem number_inj {x y : Name} (hx : x ∈ p.links.map Link.name) (hy : y ∈ p.links.map Link.name)
    (h : p.number x = p.number y) : x = y := by
  have h := Nat.add_right_cancel h
  have h1 := List.findIdx_lt_length_of_exists (p := (· == x)) ⟨x, hx, beq_self_eq_true x⟩
  have h2 := List.findIdx_lt_length_of_exists (p := (· == y)) ⟨y, hy, beq_self_eq_true y⟩
  have h3 := eq_of_beq (List.findIdx_getElem (w := h1))
  have h4 := eq_of_beq (List.findIdx_getElem (w := h2))
  rw [← h3, ← h4]
  exact getElem_congr_idx h

/-- No run of an accepted program looks for an answer it has found. -/
theorem Prog.Ok.steady (hp : p.Ok) {tr : List Exchange} {o : Outcome} (h : p.Runs p.number tr o) : Steady [] tr := by
  obtain ⟨h1, ways, h2, _⟩ := hp.checked
  obtain ⟨_, _, h1⟩ := bind_ok h1
  obtain ⟨_, _, h1⟩ := bind_ok h1
  obtain ⟨_, _, h1⟩ := bind_ok h1
  obtain ⟨_, _, h1⟩ := bind_ok h1
  obtain ⟨_, _, h1⟩ := bind_ok h1
  obtain ⟨_, _, h1⟩ := bind_ok h1
  obtain ⟨_, _, h1⟩ := bind_ok h1
  obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp (need_ok h1)
  have known : ∀ q ∈ p.body.asked, q ∈ p.links.map Link.name := fun q hq => by
    obtain ⟨l, hl, he⟩ := List.mem_map.mp (asked_known h2 hq)
    exact List.mem_map.mpr ⟨l, (List.mem_filter.mp hl).1, he⟩
  exact (run_steady h h4 ⟨.nil, nodup_map (fun x hx y hy => number_inj (known x hx) (known y hy))
    (decide_eq_true_eq.mp h3), fun _ h => (by cases h),
    fun _ h => (by cases h), fun _ _ h => (by cases h)⟩).1

end Gabbro.Core.Lang.M0a
