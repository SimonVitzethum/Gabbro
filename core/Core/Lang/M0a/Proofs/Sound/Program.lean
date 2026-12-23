module

public import Core.Lang.M0a.Proofs.Keep.Program
public import Core.Lang.M0a.Proofs.Sound.Forget
public import Core.Lang.M0a.Proofs.Sound.Forms

/-
  A checked block never goes wrong: `if` and `while`, and the whole program.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

variable {num : Name → Nat} {f g : Facts} {σ τ : Nat → Int} {vars : List Slot} {s : Vals} {ms : List Int} {p q : Place}
  {d : Decls} {b e h k t : Body} {ps : List Place} {tr : List Exchange} {o : Outcome}

theorem mapM_there {α β : Type} {f : α → Res β} : ∀ {l : List α} {r : List β}, l.mapM f = .ok r →
    ∀ x ∈ l, ∃ y ∈ r, f x = .ok y
  | [], _, _, _, hx => by cases hx
  | a :: l, r, h, x, hx => by
    rw [List.mapM_cons] at h
    obtain ⟨y, h1, h⟩ := bind_ok h
    obtain ⟨r', h2, h⟩ := bind_ok h
    cases h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨y, List.mem_cons_self, h1⟩
    · obtain ⟨z, hz, h3⟩ := mapM_there h2 x hx
      exact ⟨z, List.mem_cons_of_mem _ hz, h3⟩

/-- The statements after a block of an `if`, from one of the ways `ws` to them. -/
theorem after_ways {ws : List Place} {m : Place} (ih : Good d num k)
    (hc : (if k.isDone then .ok ws else k.check d m : Res (List Place)) = .ok ps)
    (hm : ∀ q ∈ ws, q.Of d.memory num s ms → m.Of d.memory num s ms) (hq : ∃ q ∈ ws, q.Of d.memory num s ms) (hr : Run num s k tr o) :
    o.Fine d.memory ∧ ∀ s', o = .fin s' → ∃ q ∈ ps, q.Of d.memory num s' ms := by
  obtain ⟨q, hq, hs⟩ := hq
  split at hc
  · rename_i hd
    cases hc
    rw [isDone_eq hd] at hr
    cases hr with
    | cut => exact ⟨hs.elim fun _ hs => hs.fine, nofun⟩
    | wrong hb => exact hb.elim
    | done => exact ⟨trivial, fun s' he => by cases he; exact ⟨q, hq, hs⟩⟩
  · exact ih hc (hm q hq hs) hr

theorem Place.Of.length (h : p.Of d.memory num s ms) : p.vars.length = s.length := let ⟨_, h⟩ := h; h.vars.length

/-- A block that is left. -/
theorem good_leave {ws ws' : List Place} {u : Vals} (ih : Good d num b) (hc : b.check d q = .ok ws) (hq : q.Of d.memory num s ms)
    (hl : ws.mapM (Place.leave s.length) = .ok ws') (hr : Run num s b tr (.fin u)) :
    ∃ w ∈ ws', w.Of d.memory num (u.leave s.length) ms := by
  obtain ⟨w, hw, h1⟩ := (ih hc hq hr).2 u rfl
  obtain ⟨w', hw', h2⟩ := mapM_there hl w hw
  exact ⟨w', hw', leave_sound h1 h2⟩

theorem good_ite {c : Cond} (iht : Good d num t) (ih : Good d num k) : Good d num (.ite c t k) := by
  intro p ps s ms tr o hc hof hr
  have hlen := hof.length
  obtain ⟨σ, hp⟩ := hof
  rw [Body.check, hlen] at hc
  obtain ⟨_, h1, hc⟩ := bind_ok hc
  obtain ⟨f, h2, hc⟩ := bind_ok hc
  obtain ⟨ws, h3, hc⟩ := bind_ok hc
  obtain ⟨ws', h4, hc⟩ := bind_ok hc
  obtain ⟨f', h5, hc⟩ := bind_ok hc
  obtain ⟨m, h6, hc⟩ := bind_ok hc
  have hn := cond_named hp.vars h1
  obtain ⟨x, h7, _, h8⟩ := assumeAll_sound hp.sat hp.base hp.vars hn h2
  have into : c.run s = some true → ({ p with facts := f } : Place).Of d.memory num s ms := fun he => by
    obtain ⟨τ, h9⟩ := h8 (Option.some.inj (h7.symm.trans he))
    exact ⟨τ, hp.grows h9⟩
  cases hr with
  | cut => exact ⟨hp.fine, nofun⟩
  | wrong hb => exact absurd (h7.symm.trans hb) nofun
  | @ite s s' _ b _ _ tr tr' o he hr hk =>
    refine after_ways ih (ws := { p with facts := f' } :: ws') hc (fun q hq hs => merge_sound h6 (List.mem_cons.mp hq) hs)
      ?_ hk
    cases b with
    | true =>
      obtain ⟨w, hw, h9⟩ := good_leave iht h3 (into he) h4 hr
      exact ⟨w, List.mem_cons_of_mem _ hw, h9⟩
    | false =>
      obtain ⟨τ, h9⟩ := unless_sound hp.sat hp.base hp.vars hn he h5
      refine ⟨_, List.mem_cons_self, τ, ?_⟩
      cases hr
      rw [leave_self]
      exact hp.grows h9
  | @iteStop s _ b _ _ tr o he hr ho =>
    refine ⟨?_, fun s' he => by rw [he] at ho; exact ho.elim⟩
    cases b with
    | true => exact (iht h3 (into he) hr).1
    | false =>
      cases hr with
      | cut => exact hp.fine
      | wrong hb => exact hb.elim
      | done => exact ho.elim

theorem good_alt {c : Cond} (iht : Good d num t) (ihe : Good d num e) (ih : Good d num k) :
    Good d num (.alt c t e k) := by
  intro p ps s ms tr o hc hof hr
  have hlen := hof.length
  obtain ⟨σ, hp⟩ := hof
  rw [Body.check, hlen] at hc
  obtain ⟨_, h1, hc⟩ := bind_ok hc
  obtain ⟨f, h2, hc⟩ := bind_ok hc
  obtain ⟨ws, h3, hc⟩ := bind_ok hc
  obtain ⟨ws', h4, hc⟩ := bind_ok hc
  obtain ⟨f', h5, hc⟩ := bind_ok hc
  obtain ⟨vs, h6, hc⟩ := bind_ok hc
  obtain ⟨vs', h7, hc⟩ := bind_ok hc
  have hn := cond_named hp.vars h1
  obtain ⟨x, h8, _, h9⟩ := assumeAll_sound hp.sat hp.base hp.vars hn h2
  have into : c.run s = some true → ({ p with facts := f } : Place).Of d.memory num s ms := fun he => by
    obtain ⟨τ, h10⟩ := h9 (Option.some.inj (h8.symm.trans he))
    exact ⟨τ, hp.grows h10⟩
  have other : c.run s = some false → ({ p with facts := f' } : Place).Of d.memory num s ms := fun he => by
    obtain ⟨τ, h10⟩ := unless_sound hp.sat hp.base hp.vars hn he h5
    exact ⟨τ, hp.grows h10⟩
  cases hr with
  | cut => exact ⟨hp.fine, nofun⟩
  | wrong hb => exact absurd (h8.symm.trans hb) nofun
  | @alt s s' _ b _ _ _ tr tr' o he hr hk =>
    have hw : ∃ w ∈ ws' ++ vs', w.Of d.memory num (s'.leave s.length) ms := by
      cases b with
      | true =>
        obtain ⟨w, hw, h9⟩ := good_leave iht h3 (into he) h4 hr
        exact ⟨w, List.mem_append_left _ hw, h9⟩
      | false =>
        obtain ⟨w, hw, h9⟩ := good_leave ihe h6 (other he) h7 hr
        exact ⟨w, List.mem_append_right _ hw, h9⟩
    split at hc
    · rename_i hnil
      obtain ⟨w, hw, _⟩ := hw
      rw [hnil] at hw
      cases hw
    · rename_i w r hcons
      obtain ⟨m, h10, hc⟩ := bind_ok hc
      rw [hcons] at hw
      exact after_ways ih (ws := w :: r) hc (fun q hq hs => merge_sound h10 (List.mem_cons.mp hq) hs) hw hk
  | @altStop s _ b _ _ _ tr o he hr ho =>
    refine ⟨?_, fun s' he => by rw [he] at ho; exact ho.elim⟩
    cases b with
    | true => exact (iht h3 (into he) hr).1
    | false => exact (ihe h6 (other he) hr).1

end Gabbro.Core.Lang.M0a
