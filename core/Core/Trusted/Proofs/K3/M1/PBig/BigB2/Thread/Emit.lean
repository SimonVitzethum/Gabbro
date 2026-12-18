module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.Dist

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The emitting step of the thread classification for `p_big` over machine B,
  with the generation facts indexed by the execution index: at the emitting
  index `i` the step keeps `GenB` at `i + 1`. A created handle is labelled `0`
  by `hall0`; a handle unchanged by the step and live at `i` stays live at
  `i + 1` unless the event at `i` ends it: an allocation at its base is
  excluded by disjointness (the free or crash between the overlapping cells
  would be an event of this thread before `i`, hence in its event list), a free
  at its base by the distinctness of active live bases (the freed register is
  active and live at the free address) or, for the freed register itself, by
  the successor address leaving its range; a freshly allocated handle is live
  at `i + 1` by its allocation over the top label. The full step to the next
  thread index is in `EmitB`.
-/

/-- The successor address of an emitting step of `p_big` advances by one, or stays
    (a waiting lock). -/
theorem emit_pc_big {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    {dur : Instr → Nat} {c : Ctx} {i : Nat} {e : Ev} {t t' : TCtl} {ins : Instr}
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t') :
    t'.pc = t.pc + 1 ∨ t'.pc = t.pc := by
  cases hem <;> first
    | exact Or.inl rfl
    | exact Or.inr rfl

/-- A free event in classified form acts for context `0`. -/
theorem ctx_eq_zero_of_free_form {pw : Nat} {c : Nat} {h : Handle} {d shp : Nat}
    (hform : BEventFormBig pw (.free c h d shp)) : c = 0 := by
  rcases hform with ⟨_, _, _, _, _, _, _, hh, _, _, _⟩ | ⟨_, _, _, _, _, hh, _, _⟩ | ⟨_, _, _, _, hh, _⟩
    | ⟨_, hh⟩ | ⟨_, _, _, _, hh, _⟩ | ⟨_, _, _, _, _, _, hh, _⟩ | ⟨_, _, _, _, _, hh, _⟩
    | ⟨_, _, _, hh, _⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩
    | ⟨_, _, _, _, _, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, _, _, _, hh⟩ | hh | hh | hh | hh
    | hh | hh | hh | ⟨_, hh, _⟩ | hh | ⟨_, hh, _⟩ | ⟨_, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, hh⟩
    | ⟨_, hh, _, _⟩ | hh | ⟨_, _, _, _, _, _, hh, _, _⟩ | hh | ⟨_, hh, _⟩ | ⟨_, _, hh⟩ | ⟨_, hh⟩
  <;> cases hh
  rfl

/-- No allocation at the base of a cell created earlier can stand at index `i`
    when every event of this thread up to `i` is in its list: disjointness puts
    a free or a crash between the two creations, and each lies before `i`. -/
theorem alloc_base_live_false {x : Execution} {pw : Nat} (hdisj : Disjoint x)
    (hwf : x.WellFormed) {i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    (hev2 : ∀ f e0, x.event f = some e0 →
      ((e0.ctx = 0 ∧ e0.ofHw = false) ∨ e0 = .crash) → (f, e0) ∈ (i, e) :: evs)
    (hincr : ((i, e) :: evs).Pairwise (fun p q => p.1 < q.1))
    (hbform : ∀ f e0, f ≤ i → x.event f = some e0 → BEventFormBig pw e0)
    {a base sz g sz2 gn2 ow1 ow2 l1 l2 pu1 pu2 : Nat} {kd1 kd2 : CellKind}
    (ha : a < i) (hcrA : x.Created a base sz g ow1 l1 kd1 pu1)
    (hcri : x.Created i base sz2 gn2 ow2 l2 kd2 pu2) : False := by
  have hmemge : ∀ {f : Nat} {e0 : Ev}, (f, e0) ∈ (i, e) :: evs → i ≤ f := by
    intro f e0 hm
    rcases List.mem_cons.mp hm with hEq | hm
    · have hfi : f = i := congrArg Prod.fst hEq
      omega
    · exact Nat.le_of_lt ((List.pairwise_cons.mp hincr).1 (f, e0) hm)
  have hsz1 : 0 < sz := (hdisj.1 a base sz g ow1 l1 kd1 pu1 hcrA).1
  have hsz2 : 0 < sz2 := (hdisj.1 i base sz2 gn2 ow2 l2 kd2 pu2 hcri).1
  obtain ⟨-, -, hc⟩ := hdisj.2 a i base sz g ow1 l1 kd1 pu1 base sz2 gn2 ow2 l2 kd2 pu2
    hcrA hcri (by omega) (by omega) (by omega)
  rcases hc with ⟨f, hfree, hHb⟩ | ⟨f, hfree, hHb⟩ | hcr | hcr
  · obtain ⟨cf, hh, df, shpf, hfev, -, -⟩ := hfree
    have hfi : f < i := hwf.hbForward f i hHb
    have hcf0 : cf = 0 := ctx_eq_zero_of_free_form
      (hbform f (.free cf hh df shpf) (by omega) hfev)
    have hmem := hev2 f (.free cf hh df shpf) hfev (Or.inl ⟨hcf0, rfl⟩)
    have hle := hmemge hmem
    omega
  · obtain ⟨cf, hh, df, shpf, hfev, -, -⟩ := hfree
    have hfa : f < a := hwf.hbForward f a hHb
    have hcf0 : cf = 0 := ctx_eq_zero_of_free_form
      (hbform f (.free cf hh df shpf) (by omega) hfev)
    have hmem := hev2 f (.free cf hh df shpf) hfev (Or.inl ⟨hcf0, rfl⟩)
    have hle := hmemge hmem
    omega
  · obtain ⟨k, hk, hHb1, hHb2⟩ := hcr
    have hak : a < k := hwf.hbForward a k hHb1
    have hki : k < i := hwf.hbForward k i hHb2
    have hmem := hev2 k .crash hk (Or.inr rfl)
    have hle := hmemge hmem
    omega
  · obtain ⟨k, -, hHb1, hHb2⟩ := hcr
    have hik : i < k := hwf.hbForward i k hHb1
    have hka : k < a := hwf.hbForward k a hHb2
    omega

end Gabbro.Core.Goal.M1.BigB
