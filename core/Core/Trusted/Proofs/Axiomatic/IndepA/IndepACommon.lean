module

public import Core.Trusted.Proofs.Memory.Order.Forward
public import Core.Trusted.Axiomatic.Consistent
public import Core.Trusted.Axiomatic.OfEvents
public import Core.Trusted.Proofs.Axiomatic.IndepA.Owed
public import Core.Trusted.Proofs.Axiomatic.Required

/-
  Shared tools for the independence proofs of machine B. A run built by `Execution.ofList`
  from an event list has program order exactly along the list; happens-before goes forward in
  the index as soon as every synchronises-with edge does. From that, well-formedness follows
  generically; each independence run only proves the synchronises-with part for its own list.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {dur0 : Option (Nat × Nat)}

/-- Happens-before goes forward in the index when program order and synchronisation do. -/
theorem hb_forward_of {x : Execution} (hpo : ∀ i j, x.po i j → i < j)
    (hsw : ∀ i j, Sw x i j → i < j) {i j : Nat} (h : Hb x i j) : i < j := by
  induction h with
  | po h => exact hpo _ _ h
  | sw h => exact hsw _ _ h
  | trans _ _ ih1 ih2 => omega

/-- Program order of an event-list run goes forward in the index. -/
theorem ofList_po_mk {ua : Nat → Nat} (evs : List Ev) (dom0 : Ctx → Nat)
    (i j : Nat) (e1 e2 : Ev) (hlt : i < j)
    (e1eq : evs[i]? = some e1) (e2eq : evs[j]? = some e2) (hctx : e1.ctx = e2.ctx) (hf1 : e1.ofHw = false)
    (hf2 : e2.ofHw = false) : (Execution.ofList evs dom0 dur0 (ua0 := ua)).po i j :=
  ⟨hlt, e1, e2, e1eq, e2eq, hctx, hf1, hf2⟩

/-- Program order of an event-list run goes forward in the index. -/
theorem ofList_po_forward {ua : Nat → Nat} (evs : List Ev) (dom0 : Ctx → Nat)
    (i j : Nat) (h : (Execution.ofList evs dom0 dur0 (ua0 := ua)).po i j) : i < j :=
  h.1

/-- A grant hands its handle to the receiving context. -/
theorem gives_grant_of {x : Execution} {c : Ctx} {h : Handle} {s d shp : Nat} {a : Option Nat}
    (hev : x.event s = some (.grant d c h a shp)) : x.Gives c h s :=
  Or.inr (Or.inr (Or.inl (Exists.intro d (Exists.intro a (Exists.intro shp hev)))))

/-- An allocation hands a writable handle of its cell to the allocating context. -/
theorem gives_alloc_of {x : Execution} {c : Ctx} {h : Handle} {s : Nat}
    {size owner label shp : Nat} {kind : CellKind} {purpose dur : Nat} {ly : Nat → Option (Nat × Nat)}
    (hev : x.event s = some (.alloc c h.base size h.gen owner label kind purpose dur ly shp))
    (hw : h.write = true) : x.Gives c h s :=
  Or.inl (Exists.intro size (Exists.intro owner (Exists.intro label (Exists.intro kind
    (Exists.intro purpose (Exists.intro dur (Exists.intro ly (Exists.intro shp (And.intro hev hw)))))))))

/-- An allocation event creates its cell. -/
theorem created_of {x : Execution} {a base size gen owner label : Nat} {kind : CellKind}
    {purpose shp : Nat} {c dur : Nat} {ly : Nat → Option (Nat × Nat)}
    (hev : x.event a = some (.alloc c base size gen owner label kind purpose dur ly shp)) :
    x.Created a base size gen owner label kind purpose :=
  Or.inl (Exists.intro c (Exists.intro dur (Exists.intro ly (Exists.intro shp hev))))

/-- A spawn synchronises with every later non-hardware event of the spawned context. -/
theorem sw_spawn_of {x : Execution} {i j c c' d : Nat} {e : Ev} (hij : i < j)
    (hi : x.event i = some (.spawn c c' d)) (hj : x.event j = some e)
    (hctx : e.ctx = c') (hof : e.ofHw = false) : Sw x i j :=
  Or.inr (Or.inr (Or.inl ⟨c, c', d, e, hij, hi, hj, hctx, hof⟩))

/-- An event that occurs in an event-list run lies below the length of the list. -/
theorem ofList_some_bound {ua : Nat → Nat} {evs : List Ev} {dom0 : Ctx → Nat}
    {i : Nat} {v : Ev} (h : (Execution.ofList evs dom0 dur0 (ua0 := ua)).event i = some v) :
    i < evs.length := by
  have he : evs[i]? = some v := h
  exact (List.getElem_of_getElem? he).1

/-- An event-list run is well formed as soon as every synchronises-with edge goes forward. -/
theorem ofList_wf {ua : Nat → Nat} (evs : List Ev) (dom0 : Ctx → Nat)
    (hsw : ∀ i j, Sw (Execution.ofList evs dom0 dur0 (ua0 := ua)) i j → i < j) :
    (Execution.ofList evs dom0 dur0 (ua0 := ua)).WellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    constructor
    · intro h
      match he : (Execution.ofList evs dom0 dur0 (ua0 := ua)).event i with
      | some v => exact ofList_some_bound he
      | none =>
        rw [he] at h
        cases h
    · intro h
      have hlen : i < evs.length := h
      cases hev : evs[i]? with
      | some v =>
        have e : (Execution.ofList evs dom0 dur0 (ua0 := ua)).event i = some v := hev
        rw [e]
        rfl
      | none =>
        have hsome : evs[i]? = some evs[i] :=
          (List.getElem?_eq_some_getElem_iff hlen).mpr trivial
        rw [hev] at hsome
        cases hsome
  · intro i j e1 e2 h h1 h2
    obtain ⟨_, a, b, ha, hb, hctx, _, _⟩ := h
    have e1eq : evs[i]? = some e1 := h1
    have e2eq : evs[j]? = some e2 := h2
    rw [ha] at e1eq
    rw [hb] at e2eq
    cases e1eq
    cases e2eq
    exact hctx
  · intro i h
    exact absurd h.1 (by omega)
  · intro i j k h1 h2
    obtain ⟨hlt1, a, b, ha, hb1, hc1, hfa, _⟩ := h1
    obtain ⟨hlt2, b', c, hb2, hc2, hc3, _, hfc⟩ := h2
    have bb : b = b' := by
      have e : evs[j]? = some b := hb1
      rw [hb2] at e
      exact (Option.some.inj e).symm
    subst bb
    exact ⟨by omega, _, _, ha, hc2, hc1.trans hc3, hfa, hfc⟩
  · intro i j e1 e2 hne h1 h2 hctx hf1 hf2
    have e1eq : evs[i]? = some e1 := h1
    have e2eq : evs[j]? = some e2 := h2
    have hi : i < evs.length := (List.getElem_of_getElem? e1eq).1
    have hj : j < evs.length := (List.getElem_of_getElem? e2eq).1
    by_cases hlt : i < j
    · have hpo : (Execution.ofList evs dom0 dur0 (ua0 := ua)).po i j :=
        ofList_po_mk _ _ _ _ _ _ hlt e1eq e2eq hctx hf1 hf2
      exact Or.inl hpo
    · have hgt : j < i := by omega
      have hpo : (Execution.ofList evs dom0 dur0 (ua0 := ua)).po j i :=
        ofList_po_mk _ _ _ _ _ _ hgt e2eq e1eq hctx.symm hf2 hf1
      exact Or.inr hpo
  · intro i j e1 e2 h h1 h2
    obtain ⟨_, a, b, ha, hb, _, hfa, hfb⟩ := h
    have e1eq : evs[i]? = some e1 := h1
    have e2eq : evs[j]? = some e2 := h2
    rw [ha] at e1eq
    rw [hb] at e2eq
    cases e1eq
    cases e2eq
    exact ⟨hfa, hfb⟩
  · intro i j h
    rcases h with ⟨_, ⟨c, c', l, rank, hi, hj, _⟩ | ⟨c, d, h, a, e, hi, hj, he⟩ | ⟨⟨e, hi⟩, hj⟩ | ⟨c, d, h, e, hi, hj, he⟩ |
      ⟨c, h, d, sz, a, shf, c2, b, s, g, o, l, k, p, du, ly, hi, _, ⟨_, _, _, _, _, _, _, _, _, _⟩, sha, hj, _, _⟩ | ⟨c, q, m, hi, hj, hq⟩ | ⟨hi, e, hj⟩ | ⟨c, c', lw, hi, hj⟩⟩
    · exact Or.inl ⟨c, c', l, rank, hi, hj⟩
    · exact Or.inr (Or.inl ⟨c, d, h, a, e, hi, hj, he⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨e, hi⟩, hj⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, d, h, e, hi, hj, he⟩)))
    · rcases hj with hev | ⟨cv, hev⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨c, h, d, shf, hi⟩, c2, b, s, g, o, l, k, p, du, ly, sha, Or.inl hev⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨c, h, d, shf, hi⟩, c2, b, s, g, o, l, k, p, du, ly, sha, Or.inr ⟨c2, b, s, g, o, l, k, p, du, ly, sha, cv, hev⟩⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, q, m, hi, hj, hq⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, e, hj⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, c', lw, hi, hj⟩))))))
  · intro k i hk hik
    have hk' : evs[k]? = some .crash ∨ evs[k]? = some .crashWarm := hk
    have hkl : k < evs.length := by rcases hk' with h1 | h1 <;> exact (List.getElem_of_getElem? h1).1
    cases he : evs[i]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at he
      omega
    | some e =>
      exact Hb.sw (Or.inr (Or.inl ⟨hik, Or.inr (Or.inr (Or.inl ⟨⟨e, he⟩, hk'⟩))⟩))
  · intro k j hk hj hkj
    obtain ⟨e, he⟩ := hj
    have hk' : evs[k]? = some .crash ∨ evs[k]? = some .crashWarm := hk
    have he' : evs[j]? = some e := he
    exact Hb.sw (Or.inr (Or.inl ⟨hkj, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk', e, he'⟩))))))⟩))
  · intro i j h
    exact hb_forward_of (ofList_po_forward evs dom0) hsw h
  · intro i j h
    obtain ⟨_, _, _, h1, h2, _⟩ := h
    exact ⟨(List.getElem?_eq_some_iff.mp h1).1, (List.getElem?_eq_some_iff.mp h2).1⟩

end Gabbro.Core.Axiomatic
