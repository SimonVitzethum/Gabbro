module

public import Core.Trusted.Proofs.Platform.Blank

/-
  A started device that holds nothing runs from its entry to its first memory access and breaks memory safety there
  (`first_access`); so no text whose runs keep outside clearance and memory safety starts such a device
  (`device_unsafe`, `device_never_started`).
-/

@[expose] public section

namespace Gabbro.Core.Ref

open Gabbro.Core.AB (upd_self)

variable {code : Code} {decl : Decl} {hw : Hw} {d : Ctx}

/-- The instruction works on registers alone and goes on to the next address. -/
def Instr.plain : Instr → Bool
  | .const .. | .arith .. | .pick .. | .clock .. => true
  | _ => false

/-- The instruction accesses memory through a handle. -/
def Instr.touches : Instr → Bool
  | .load .. | .store .. | .swap .. => true
  | _ => false

/-- The program goes from its first instruction to a memory access over instructions on registers only. -/
def opens : List Instr → Bool
  | [] => false
  | i :: is => i.touches || (i.plain && opens is)

/-- Context `d` runs its next instruction alone. -/
theorem solo {u : CSys} {i : Instr} (ho : decl.outside d = false)
    (hs : u.ref.started d = true) (he : u.ref.ended d = false) (hi : code.instr (u.ctl d).pc = some i)
    (h : ∀ n, ∃ r l, Exec hw u.ref d ((u.ctl d).atJoin code) n u.wallTimeline i r l ∧
      (r = none ∨ ∃ v, r = some (.clockRead d v)) ∧ l.pc = (u.ctl d).pc + 1) :
    ∃ e v, CStep code decl hw u e v ∧ v.ref = u.ref.after (CEv.emit e) ∧ v.ref.held d = u.ref.held d ∧
      v.ref.started d = true ∧ v.ref.ended d = false ∧ (v.ctl d).pc = (u.ctl d).pc + 1 := by
  obtain ⟨r, l, h1, h2, h3⟩ := h _
  have h4 := CStep.act (decl := decl) (fun hf => by
    have := hf d hs ho
    rw [he] at this
    cases this) ho hs he hi h1
  have h5 : (upd u.ctl d l d).pc = (u.ctl d).pc + 1 := by
    rw [upd_self]
    exact h3
  rcases h2 with rfl | ⟨w, rfl⟩
  · exact ⟨_, _, h4, rfl, rfl, hs, he, h5⟩
  · exact ⟨_, _, h4, rfl, rfl, hs, he, h5⟩

theorem first_access (b : Nat) (ho : decl.outside d = false) : ∀ (is : List Instr) {u : CSys},
    u.ref.started d = true → u.ref.ended d = false → u.ref.held d = [] →
    (∀ k i, is[k]? = some i → code.instr ((u.ctl d).pc + k) = some (LibAB.Instr.shift b i)) → opens is = true →
    ∃ es v, ReachesBy (CStep code decl hw) u es v ∧ Breaks decl hw u.ref (emitted CEv.emit es)
  | [], _, _, _, _, _, h => by cases h
  | i :: is, u, hs, he, hh, hc, h => by
    have hi : code.instr (u.ctl d).pc = some (LibAB.Instr.shift b i) := hc 0 i rfl
    have hplain : i.plain = true → opens is = true → LibAB.Instr.shift b i = i →
        (∀ n, ∃ r l, Exec hw u.ref d ((u.ctl d).atJoin code) n u.wallTimeline i r l ∧
          (r = none ∨ ∃ v, r = some (.clockRead d v)) ∧ l.pc = (u.ctl d).pc + 1) →
        ∃ es v, ReachesBy (CStep code decl hw) u es v ∧ Breaks decl hw u.ref (emitted CEv.emit es) :=
      fun _ h2 h3 h4 => by
        rw [h3] at hi
        obtain ⟨e, v, h5, h6, h7, h8, h9, h10⟩ := solo (decl := decl) ho hs he hi h4
        obtain ⟨es, w, h11, h12⟩ := first_access b ho is h8 h9 (h7.trans hh) (fun k j hk => by
          rw [h10, Nat.add_assoc, Nat.add_comm 1 k]
          exact hc (k + 1) j hk) h2
        rw [h6] at h12
        exact ⟨e :: es, w, .cons e h5 h11, .tail h12⟩
    have htouch : (∀ n, ∃ cap ev a m l, Exec hw u.ref d ((u.ctl d).atJoin code) n u.wallTimeline
          (LibAB.Instr.shift b i) (some (.access d cap ev a m)) l) →
        ∃ es v, ReachesBy (CStep code decl hw) u es v ∧ Breaks decl hw u.ref (emitted CEv.emit es) := fun h1 => by
      obtain ⟨cap, ev, a, m, l, h2⟩ := h1 _
      have h3 := CStep.act (decl := decl) (fun hf => by
        have := hf d hs ho
        rw [he] at this
        cases this) ho hs he hi h2
      refine ⟨_, _, .cons _ h3 (.refl _), Breaks.head (r := .access d cap ev a m) fun h4 => ?_⟩
      have h5 : cap ∈ u.ref.held d := h4.2.1.1
      rw [hh] at h5
      cases h5
    cases i with
    | const r n => exact hplain rfl h rfl fun _ => ⟨_, _, .const r n, .inl rfl, rfl⟩
    | arith o r x y => exact hplain rfl h rfl fun _ => ⟨_, _, .arith o r x y, .inl rfl, rfl⟩
    | pick k x => exact hplain rfl h rfl fun _ => ⟨_, _, .pick k x, .inl rfl, rfl⟩
    | clock r =>
      refine hplain rfl h rfl fun _ => ?_
      cases hx : hw.isolated (u.ref.dom d) with
      | true =>
        exact ⟨_, _, .clock r _ ⟨fun _ => rfl, fun h => by rw [hx] at h; cases h⟩, .inr ⟨_, rfl⟩, rfl⟩
      | false =>
        exact ⟨_, _, .clock r _ ⟨fun h => (by rw [hx] at h; cases h), fun _ => rfl⟩, .inr ⟨_, rfl⟩, rfl⟩
    | load r k off o t w => exact htouch fun _ => ⟨_, _, _, _, _, .load r k off o t w⟩
    | store k off v o t w a => exact htouch fun _ => ⟨_, _, _, _, _, .store k off v o t w a⟩
    | swap r k off v o t w => exact htouch fun _ => ⟨_, _, _, _, _, .swap r k off v o t w⟩
    | _ => cases h

/-- From a state in which the device `d` has not begun, a run that has `d` started gives a run that breaks outside
    clearance or memory safety, where the program of `d` goes straight to a memory access. -/
theorem device_unsafe (hd : decl.device d = true) (ho : decl.outside d = false)
    (hb : decl.outside (busSide d) = true) (hr : hw.noRestore = true) {b : Nat} {is : List Instr}
    (hc : ∀ k i, is[k]? = some i → code.instr (code.entry d + k) = some (LibAB.Instr.shift b i))
    (hp : opens is = true) {u v : CSys} {es : List (Option CEv)} (h : ReachesBy (CStep code decl hw) u es v)
    (hu : Blank code d u) (hs : u.ref.started d = false) (hv : v.ref.started d = true) :
    ∃ es' w, ReachesBy (CStep code decl hw) u es' w ∧ Breaks decl hw u.ref (emitted CEv.emit es') := by
  induction h with
  | refl =>
    rw [hs] at hv
    cases hv
  | @cons s t w e es hst _ ih =>
    rcases blank_step hd ho hb hr hu hs hst with h1 | ⟨h1, h2⟩
    · refine ⟨[e], t, .cons e hst (.refl t), ?_⟩
      show Breaks decl hw s.ref (CEv.emit e ++ [])
      rw [List.append_nil]
      exact h1
    · have h3 : ∃ es' w, ReachesBy (CStep code decl hw) t es' w ∧
          Breaks decl hw t.ref (emitted CEv.emit es') := by
        cases h4 : t.ref.started d with
        | false => exact ih h1 h4 hv
        | true => exact first_access b ho is h4 h1.ended h1.held (fun k i hk => by rw [h1.pc]; exact hc k i hk) hp
      obtain ⟨es', w', h4, h5⟩ := h3
      rw [h2] at h5
      exact ⟨e :: es', w', .cons e hst h4, .tail h5⟩

/-- Where every run keeps outside clearance and memory safety, as the legs of A ask of an accepted text, no run starts
    such a device; so none has the step that takes a device over, which needs the device started. -/
theorem device_never_started (hd : decl.device d = true) (ho : decl.outside d = false)
    (hb : decl.outside (busSide d) = true) (hr : hw.noRestore = true) {b : Nat} {is : List Instr}
    (hc : ∀ k i, is[k]? = some i → code.instr (code.entry d + k) = some (LibAB.Instr.shift b i))
    (hp : opens is = true) {u : CSys} (hu : Blank code d u) (hs : u.ref.started d = false)
    (hl : ∀ es w, ReachesBy (CStep code decl hw) u es w →
      OutsideCleared decl hw u.ref (emitted CEv.emit es) ∧ MemorySafe u.ref (emitted CEv.emit es))
    {es : List (Option CEv)} {v : CSys} (h : ReachesBy (CStep code decl hw) u es v) : v.ref.started d = false := by
  cases hv : v.ref.started d with
  | false => rfl
  | true =>
    obtain ⟨es', w, h1, h2⟩ := device_unsafe hd ho hb hr hc hp h hu hs hv
    exact absurd (hl es' w h1) h2.not_both

end Gabbro.Core.Ref
