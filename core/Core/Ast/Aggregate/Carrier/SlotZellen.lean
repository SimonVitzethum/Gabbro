/-
  File:      core/Core/Ast/Aggregate/Carrier/SlotZellen.lean
  Subject:   SLOTS AS REF CELLS I: HANDLES, STANDS AND STEPS (PERFECT-MODEL §8.3 items 1, 2, 10).

  Every releasable slot is its own `Ref` allocation: `SlotStand.schritt` maps `alloc` to
  `Ref.Step.alloc` (fresh generation), `free` to `Ref.Step.free`, every index/pointer access
  to `Ref.Step.access`. Indices and pointers carry their slot generation (ghost field
  `Slotpfad.generation`); a stale use takes no slot step. The discipline, its decidable
  check and the safety bridge live in `SlotDisziplin`; zero-initialised contents in
  `SlotNull`. Without touching the `Ref` vocabulary (`Core/Trusted` unchanged) and without
  new `Ast` constructors.
-/
module

public import Core.Ast.Aggregate.Carrier.TabellenSubstrat
public import Core.Trusted.Machine
public import Core.Trusted.Properties
public import Mathlib.Logic.Function.Basic

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Gabbro.Core.Ref


/-- A ghost handle of one slot allocation: the carrier, the slot, and the generation the slot
    had when the handle was produced. Never a run-time word. -/
structure SlotHandle where
  traeger : Nat
  slot : Nat
  generation : Nat
  deriving DecidableEq

/-- The handle as a `Ref` capability: the slot's machine object in its generation, with write.
    The object comes from the machine layer's allocator (`SlotObjekte`). -/
def SlotHandle.cap (h : SlotHandle) (obj : Nat) : Cap :=
  { loc := obj, gen := h.generation, write := true }

/-- The slot layer over one carrier: the arena plus, per slot, the next generation to hand out
    and the liveness mark. `gen s` starts at `0`; each `alloc` of `s` hands out `gen s` and
    bumps it, so it stays in lockstep with the `Ref` generation of the slot cell. -/
structure SlotStand where
  traeger : Nat
  arena : Arena
  gen : Nat → Nat
  lebend : Nat → Bool

/-- The empty slot layer over a carrier: nothing allocated, every generation at zero. -/
def SlotStand.leer (traeger kapazitaet : Nat) (offen : Bool) : SlotStand :=
  ⟨traeger, ⟨kapazitaet, 0, offen, List.replicate kapazitaet 0, List.replicate kapazitaet false⟩,
    fun _ => 0, fun _ => false⟩

/-- The slot invariant: the arena invariant holds, and every slot at or above the allocation
    counter is dead (a slot is handed out at most once per epoch). -/
def SlotInvariante (st : SlotStand) : Prop :=
  Tabelleninvariante st.arena ∧ ∀ s, st.arena.belegt ≤ s → st.lebend s = false

/-- The empty layer satisfies the invariant. -/
theorem slotInvariante_leer (traeger kapazitaet : Nat) (offen : Bool) :
    SlotInvariante (SlotStand.leer traeger kapazitaet offen) := by
  refine ⟨?_, fun s _ => ?_⟩
  · exact ⟨fun _ => Nat.zero_le _, List.length_replicate, List.length_replicate⟩
  · simp only [SlotStand.leer]

/-- A handle is usable in a stand: same carrier, live slot, the generation the stand
    tracks (the handed generation plus one — the bump at `alloc`). Boolean so the `if` in
    `schritt` needs no unfolding decision procedure; `gueltigIn_iff` exposes the meaning. -/
def SlotHandle.gueltigIn (h : SlotHandle) (st : SlotStand) : Bool :=
  h.traeger == st.traeger && st.lebend h.slot && st.gen h.slot == h.generation + 1

/-- The meaning of the usability test. -/
theorem gueltigIn_iff (h : SlotHandle) (st : SlotStand) :
    h.gueltigIn st = true ↔
      h.traeger = st.traeger ∧ st.lebend h.slot = true ∧ st.gen h.slot = h.generation + 1 := by
  simp only [SlotHandle.gueltigIn, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- The three slot steps the realization reports to `Ref`, each with the slot's machine object.
    `reset` is not a step: it is one `free` per live slot of the ending generation (each
    reported), then the invisible counter reset `SlotStand.beendeReset`. -/
inductive SlotEreignis where
  | alloc (ctx : Ctx) (obj : Nat) (dur : Nat)
  | free (ctx : Ctx) (handle : SlotHandle) (obj : Nat) (dur : Nat)
  | zugriff (ctx : Ctx) (handle : SlotHandle) (obj : Nat) (ev : Event) (dur : Nat)

/-- The trivial one-word layout: offset `0` holds a word of type `0` and width `1`.
    Point 5 (typed widths) will generalise this; until then every slot cell carries it. -/
def SlotWortLayout : Nat → Option (Nat × Nat) :=
  fun off => if off = 0 then some (0, 1) else none

/-- One slot step and the `Ref` step it reports. A slot holds one word, so every allocation
    has size `1` (typed widths are a later item, §8.3 point 5, and stay out of this module).
    `none` is the refusal the checker excludes: a full table, a dead or stale handle, a
    location outside the slot's object, or an access whose type or width is not the slot
    word's (`0`, `1`) takes no step. The last refusal is the typed-memory leg (§8.3 item 5):
    only the slot word's own access shape reaches the image. -/
def SlotStand.schritt (st : SlotStand) : SlotEreignis → Option (SlotStand × Step)
  | .alloc ctx obj dur =>
    match st.arena.alloc with
    | .weiter slot a' =>
        some ({ st with arena := a', gen := Function.update st.gen slot (st.gen slot + 1), lebend := Function.update st.lebend slot true }, .alloc ctx obj 1 0 .data 0 dur SlotWortLayout false)
    | .halt _ => none
  | .free ctx h obj dur =>
    if h.gueltigIn st then
      some ({ st with lebend := Function.update st.lebend h.slot false },
        .free ctx (h.cap obj) dur)
    else none
  | .zugriff ctx h obj ev dur =>
    if h.gueltigIn st ∧ ev.loc = obj ∧ ev.ty = 0 ∧ ev.width = 1 then
      some (st, .access ctx (h.cap obj) ev none dur)
    else none

/-- Equation lemmas by `rfl`: each arm reduces definitionally on a constructor event,
    independent of generated equation lemmas. -/
theorem schritt_alloc_eq (st : SlotStand) (ctx obj dur : Nat) :
    st.schritt (.alloc ctx obj dur) =
      match st.arena.alloc with
      | .weiter slot a' =>
        some ({ st with arena := a', gen := Function.update st.gen slot (st.gen slot + 1), lebend := Function.update st.lebend slot true }, .alloc ctx obj 1 0 .data 0 dur SlotWortLayout false)
      | .halt _ => none := rfl

theorem schritt_free_eq (st : SlotStand) (ctx : Ctx) (h : SlotHandle) (obj dur : Nat) :
    st.schritt (.free ctx h obj dur) =
      (if h.gueltigIn st then
        some ({ st with lebend := Function.update st.lebend h.slot false },
          .free ctx (h.cap obj) dur) else none) := rfl

theorem schritt_zugriff_eq (st : SlotStand) (ctx : Ctx) (h : SlotHandle) (obj : Nat)
    (ev : Event) (dur : Nat) :
    st.schritt (.zugriff ctx h obj ev dur) =
      (if h.gueltigIn st ∧ ev.loc = obj ∧ ev.ty = 0 ∧ ev.width = 1 then
        some (st, .access ctx (h.cap obj) ev none dur) else none) := rfl

/-- The invisible counter reset after the per-slot frees of a `reset`: the table is empty and
    every slot is dead; generations are untouched, so every pre-reset handle stays stale. -/
def SlotStand.beendeReset (st : SlotStand) : SlotStand :=
  { st with arena := st.arena.reset, lebend := fun _ => false }

/-- Growth extends a closed table; generations and liveness are untouched. -/
def SlotStand.wachse (st : SlotStand) (mehr : Nat) : SlotStand :=
  { st with arena := st.arena.grow mehr }

/-- A slot trace and the `Ref` run it reports. `none` is a refused trace. -/
def SlotStand.lauf (st : SlotStand) : List SlotEreignis → Option (SlotStand × List Step)
  | [] => some (st, [])
  | e :: rest =>
    match st.schritt e with
    | none => none
    | some (st', r) =>
      match st'.lauf rest with
      | none => none
      | some (st'', rs) => some (st'', r :: rs)

theorem lauf_nil_eq (st : SlotStand) : st.lauf [] = some (st, []) := rfl

theorem lauf_cons_eq (st : SlotStand) (e : SlotEreignis) (rest : List SlotEreignis) :
    st.lauf (e :: rest) =
      match st.schritt e with
      | none => none
      | some (st', r) =>
        match st'.lauf rest with
        | none => none
        | some (st'', rs) => some (st'', r :: rs) := rfl

/-- The static discipline the checker decides: the trace takes no refused step. Every access
    names a live slot of the handle's generation at its object with the slot word's shape;
    `alloc` never hits a full closed table. -/
def SlotSpurGueltig (st : SlotStand) (spur : List SlotEreignis) : Prop :=
  ∃ st' rs, st.lauf spur = some (st', rs)

/-- An allocation hands out the allocation counter. -/
theorem arenaWeiter_belegt (a : Arena) (slot : Nat) (a' : Arena)
    (h : a.alloc = .weiter slot a') : slot = a.belegt := by
  unfold Arena.alloc at h
  by_cases heng : a.belegt < a.kapazitaet
  · rw [dif_pos heng] at h
    exact (ArenaSchritt.weiter.inj h).1.symm
  · rw [dif_neg heng] at h
    by_cases hopen : a.offen = true
    · rw [dif_pos hopen] at h
      exact (ArenaSchritt.weiter.inj h).1.symm
    · rw [dif_neg hopen] at h
      cases h

/-- An allocation advances the counter by exactly one. -/
theorem arenaBelegt_succ (a : Arena) (slot : Nat) (a' : Arena)
    (h : a.alloc = .weiter slot a') : a'.belegt = a.belegt + 1 := by
  unfold Arena.alloc at h
  by_cases heng : a.belegt < a.kapazitaet
  · rw [dif_pos heng] at h
    cases h
    rfl
  · rw [dif_neg heng] at h
    by_cases hopen : a.offen = true
    · rw [dif_pos hopen] at h
      cases h
      rfl
    · rw [dif_neg hopen] at h
      cases h

/-- The handed slot of an `alloc` step is the allocation counter. -/
theorem schritt_alloc_slot (st : SlotStand) (ctx obj dur : Nat)
    (st' : SlotStand) (r : Step) (h : st.schritt (.alloc ctx obj dur) = some (st', r)) :
    ∃ (slot : Nat) (a' : Arena), st.arena.alloc = .weiter slot a' ∧ slot = st.arena.belegt := by
  simp only [schritt_alloc_eq] at h
  cases hall : st.arena.alloc with
  | halt _ =>
    simp only [hall] at h
    cases h
  | weiter slot a' =>
    simp only [hall] at h
    cases h
    exact ⟨slot, a', rfl, arenaWeiter_belegt _ _ _ hall⟩

/-- Every slot step preserves the slot invariant. -/
theorem slotSchritt_erhaelt (st : SlotStand) (e : SlotEreignis) (st' : SlotStand) (r : Step)
    (h : st.schritt e = some (st', r)) (hinv : SlotInvariante st) : SlotInvariante st' := by
  cases e with
  | alloc ctx obj dur =>
    simp only [schritt_alloc_eq] at h
    cases hall : st.arena.alloc with
    | halt _ =>
      simp only [hall] at h
      cases h
    | weiter slot a' =>
      simp only [hall] at h
      cases h
      have hslot : slot = st.arena.belegt := arenaWeiter_belegt _ _ _ hall
      have hbelegt : a'.belegt = st.arena.belegt + 1 := arenaBelegt_succ _ _ _ hall
      have hproj : ({ st with arena := a', gen := Function.update st.gen slot (st.gen slot + 1), lebend := Function.update st.lebend slot true } : SlotStand).arena.belegt = a'.belegt := rfl
      refine ⟨arenaAlloc_erhaelt st.arena slot a' hall hinv.1, fun s hs => ?_⟩
      have hle : st.arena.belegt ≤ s := by
        have hs' : a'.belegt ≤ s := hs
        omega
      by_cases heq : s = slot
      · subst heq
        omega
      · simp only [Function.update_of_ne heq]
        exact hinv.2 s hle
  | free ctx handle obj dur =>
    simp only [schritt_alloc_eq, schritt_free_eq, schritt_zugriff_eq] at h
    split at h
    · next hg =>
      cases h
      refine ⟨hinv.1, fun s hs => ?_⟩
      by_cases heq : s = handle.slot
      · subst heq
        simp only [Function.update_self]
      · simp only [Function.update_of_ne heq]
        exact hinv.2 s hs
    · next _ =>
      cases h
  | zugriff ctx handle obj ev dur =>
    simp only [schritt_alloc_eq, schritt_free_eq, schritt_zugriff_eq] at h
    split at h
    · next _ =>
      cases h
      exact hinv
    · next _ =>
      cases h

/-- The counter reset preserves the invariant. -/
theorem slotReset_erhaelt (st : SlotStand) (hinv : SlotInvariante st) :
    SlotInvariante (st.beendeReset) := by
  refine ⟨?_, fun s _ => rfl⟩
  unfold SlotStand.beendeReset Arena.reset
  obtain ⟨_, baum, besetzt⟩ := hinv.1
  refine ⟨?_, by simp only [List.length_map]; exact baum,
    by simp only [List.length_map]; exact besetzt⟩
  intro _
  show 0 ≤ _
  exact Nat.zero_le _

/-- Growth preserves the invariant. -/
theorem slotWachse_erhaelt (st : SlotStand) (mehr : Nat) (hinv : SlotInvariante st) :
    SlotInvariante (st.wachse mehr) := by
  refine ⟨?_, fun s hs => ?_⟩
  · unfold SlotStand.wachse Arena.grow
    obtain ⟨hcap, baum, besetzt⟩ := hinv.1
    refine ⟨?_, by simp only [List.length_append, List.length_replicate, baum],
      by simp only [List.length_append, List.length_replicate, besetzt]⟩
    intro hclosed
    exact Nat.le_trans (hcap hclosed) (Nat.le_add_right _ _)
  · have hle : st.arena.belegt ≤ s := hs
    exact hinv.2 s hle

/-- A stale, dead or foreign handle takes no slot step: the discipline refuses it. -/
theorem slotSchritt_free_verweigert (st : SlotStand) (ctx : Ctx) (h : SlotHandle)
    (obj : Nat) (dur : Nat) (hstale : ¬ h.gueltigIn st) :
    st.schritt (.free ctx h obj dur) = none := by
  unfold SlotStand.schritt
  dsimp only
  rw [if_neg hstale]

theorem slotSchritt_zugriff_verweigert (st : SlotStand) (ctx : Ctx) (h : SlotHandle)
    (obj : Nat) (ev : Event) (dur : Nat) (hstale : ¬ h.gueltigIn st) :
    st.schritt (.zugriff ctx h obj ev dur) = none := by
  unfold SlotStand.schritt
  dsimp only
  rw [if_neg (fun hcon : h.gueltigIn st ∧ ev.loc = obj ∧ ev.ty = 0 ∧ ev.width = 1 =>
    hstale hcon.1)]

/-- **The emission carries the slot word's shape (lemma, no premise).** Every access step
    the slot run emits names the slot word's type and width (`0`, `1`): the step rule
    refuses anything else. The memory-safety bridge reads this off the successful step,
    never from a premise over all events. -/
theorem schritt_zugriff_bedingung (st : SlotStand) (ctx : Ctx) (h : SlotHandle)
    (obj : Nat) (ev : Event) (dur : Nat) (st' : SlotStand) (r : Step)
    (hsch : st.schritt (.zugriff ctx h obj ev dur) = some (st', r)) :
    h.gueltigIn st ∧ ev.loc = obj ∧ ev.ty = 0 ∧ ev.width = 1 := by
  simp only [schritt_zugriff_eq] at hsch
  split at hsch
  · next hcon => exact hcon
  · next _ => cases hsch

/-- **A successful `free` step names a usable handle (lemma, no premise).** -/
theorem schritt_free_bedingung (st : SlotStand) (ctx : Ctx) (h : SlotHandle)
    (obj : Nat) (dur : Nat) (st' : SlotStand) (r : Step)
    (hsch : st.schritt (.free ctx h obj dur) = some (st', r)) :
    h.gueltigIn st := by
  simp only [schritt_free_eq] at hsch
  split at hsch
  · next hcon => exact hcon
  · next _ => cases hsch

end Gabbro.Core.Ast.Semantik
