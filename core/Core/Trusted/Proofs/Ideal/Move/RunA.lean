module

public import Core.Trusted.Proofs.Ideal.Move.Earlier
public import Core.Trusted.Proofs.Ideal.Rearrange

/-
  Machine A as the rearrangement reads it (`implOpen`): the machine of the refinement, with the two acts of the hardware
  on a word that the refinement leaves to other legs counted: a fault as an act on the word, a write-back as an act on
  its durable image, which a write of the word is too (`Step.marks`). The acts of the hardware on the registers of one
  context (a transient run, a register fault) are filed under that context, since they stand where its control stands.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref Gabbro.Core.IdealRun

/-- The machine of `implOf` under every clock and with shared timing cells: the machine of the rearranged runs,
    which take other times and whose clocks show the same numbers as before (`path_any`). -/
abbrev implAny (code : Code) (decl : Decl) (hw : Hw) : Impl :=
  { implOf code decl hw with
    step := fun u e v => ∃ e' w, CStep code decl (hw.under w) u e' v ∧ e = e'.map fun x => (x, readsOthers code u x) }

/-- The step stores to the words it acts on. -/
def Step.stores? : Step → Bool
  | .access _ _ ev _ _ => ev.kind.writes
  | .erase .. => true
  | _ => false

/-- What a step acts on, a word `a` as `2 * a` and its durable image as `2 * a + 1`: a write-back acts on the image
    only, a step that stores on word and image, every other step on the word. -/
def Step.marks (s : State) (r : Step) (a : Nat) : Bool :=
  match r with
  | .writeBack l => 2 * l + 1 == a
  | r => r.actsAt s (a / 2) && (a % 2 == 0 || Step.stores? r)

theorem marks_eq (s : State) {r : Step} (hr : ∀ l, r ≠ .writeBack l) (a : Nat) :
    Step.marks s r a = (r.actsAt s (a / 2) && (a % 2 == 0 || Step.stores? r)) := by
  cases r <;> first | rfl | exact absurd rfl (hr _)

theorem stores_plain (r : Step) : Step.stores? r.plain = Step.stores? r := by cases r <;> rfl

theorem plain_back {r : Step} {l : Loc} (h : Step.writeBack l = r.plain) : r = .writeBack l := by
  cases r <;> first | (cases h; done) | (cases h; rfl)

theorem marks_congr {s s' : State} {r r' : Step} (h : r.actsAt s = r'.actsAt s') (hp : r.plain = r'.plain) :
    Step.marks s r = Step.marks s' r' := by
  funext a
  by_cases h1 : ∃ l, r = .writeBack l
  · obtain ⟨l, rfl⟩ := h1
    rw [plain_back hp]; rfl
  · have h2 : ∀ l, r' ≠ .writeBack l := fun l h2 => h1 ⟨l, plain_back (by rw [hp, h2]; rfl)⟩
    rw [marks_eq s (fun l h3 => h1 ⟨l, h3⟩), marks_eq s' h2, h, ← stores_plain r, hp, stores_plain]

theorem marks_word {s : State} {r : Step} (hr : ∀ l, r ≠ .writeBack l) (a : Nat) :
    Step.marks s r (2 * a) = r.actsAt s a := by
  have h1 : 2 * a / 2 = a := Nat.mul_div_cancel_left a (Nat.succ_pos 1)
  have h2 : (2 * a % 2 == 0) = true := beq_iff_eq.mpr (Nat.mul_mod_right 2 a)
  rw [marks_eq s hr, h1, h2, Bool.true_or, Bool.and_true]

theorem marks_image {s : State} {r : Step} {a : Nat} (h : r.actsAt s a = true) (hr : Step.stores? r = true) :
    Step.marks s r (2 * a + 1) = true := by
  have h1 : (2 * a + 1) / 2 = a := Nat.mul_add_div (Nat.succ_pos 1) a 1
  rw [marks_eq s (fun l h2 => by rw [h2] at hr; cases hr), h1, h, hr, Bool.or_true]; rfl

/-- The machine of `implAny` with a fault acting on its word and a write-back on the image of its word, and a transient
    run and a register fault of a context standing inside its unit. -/
abbrev implOpen (code : Code) (decl : Decl) (hw : Hw) : Impl :=
  { implAny code decl hw with
    completes := fun e => match e with
      | some (.spec c .., _) | some (.glitch c .., _) | some (.glitchPc c .., _) => some c
      | _ => none
    touches := fun u e a => match e with
      | some (.act _ (some r) .., _) | some (.env r, _) => Step.marks u.ref r a
      | _ => false }

/-- A label without durations, without the state of the timing cell, without the script and the length of a transient
    run and without the position of the write a read names in the list of events. -/
def plainLabel : Option (CEv × Bool) → Option (CEv × Bool)
  | some (.act c r v _ cell _ rd, b) => some (.act c (r.map Step.plain) v 0 cell 0 rd, b)
  | some (.spec c pc _ cell _ _ _, b) => some (.spec c pc 0 cell 0 [] 0, b)
  | e => e

/-- The step stays inside the cell it names and starts no context that runs, and it is no access of an undeclared party
    to a register (rows 24 and 26), which `MemorySafe` refuses. -/
def Stays (x : CSys × Option (CEv × Bool)) : Prop :=
  match x.2 with
  | some (.act _ (some r) .., _) | some (.env r, _) => r.Inside x.1.ref
  | some (.undSet .., _) | some (.undRegRead .., _) | some (.physObsCF .., _) => False
  | _ => True

/-- The same memory, durable memory, cells, handles, locks, contexts, messages and controls, and the same bookkeeping
    in some order. Left out are the list of events, the measured times, the timing cells and the timeline. -/
def SameButTime (u v : CSys) : Prop := Alike u.ref v.ref ∧ u.ctl = v.ctl

/-- The same step but for time: the labels agree, the steps act on the same words. -/
structure SameStep (code : Code) (decl : Decl) (hw : Hw) (x y : CSys × Option (CEv × Bool)) : Prop where
  label : plainLabel x.2 = plainLabel y.2
  touches : (implOpen code decl hw).touches x.1 x.2 = (implOpen code decl hw).touches y.1 y.2
  stays : Stays x → Stays y

theorem visible_plain (s : State) (r : Option Step) : visibleTo s (r.map Step.plain) = visibleTo s r := by
  cases r with
  | none => rfl
  | some r => cases r <;> rfl

theorem reads_plain (code : Code) (u : CSys) (c : Ctx) (r : Option Step) (v v' rd rd' : Bool)
    (d d' cell cell' w w' : Nat) : readsOthers code u (.act c (r.map Step.plain) v d cell w rd) =
      readsOthers code u (.act c r v' d' cell' w' rd') := by
  cases r with
  | none => rfl
  | some r =>
      cases r with
      | access c via ev auth dur => cases auth <;> rfl
      | crypto c key nonce purpose auth dur => cases auth <;> rfl
      | _ => rfl

theorem inside_plain (s : State) (r : Step) : r.plain.Inside s = r.Inside s := by cases r <;> rfl

theorem framed_inside {s s' : State} (h : Framed s s') (r : Step) : r.Inside s' = r.Inside s := by cases h; rfl

theorem framed_visible {s s' : State} (h : Framed s s') (r : Option Step) : visibleTo s' r = visibleTo s r := by
  cases h; rfl

theorem framed_reads {code : Code} {u v : CSys} (h : Framed u.ref v.ref) (c : Ctx) (r : Step) (vis rd : Bool)
    (d cell w : Nat) : readsOthers code v (.act c (some r) vis d cell w rd) =
      readsOthers code u (.act c (some r) vis d cell w rd) := by
  have hd : v.ref.durRegion = u.ref.durRegion := by
    generalize u.ref = s at h
    generalize v.ref = s' at h
    cases h; rfl
  cases r with
  | access c via ev auth dur =>
      cases auth with
      | some q => rfl
      | none =>
          change (ev.kind.writes && v.ref.inDurable ev.loc) = (ev.kind.writes && u.ref.inDurable ev.loc)
          unfold State.inDurable
          rw [hd]
  | crypto c key nonce purpose auth dur => cases auth <;> rfl
  | erase c via =>
      change v.ref.revoked.contains (via.loc, via.gen) = u.ref.revoked.contains (via.loc, via.gen)
      generalize u.ref = s at h
      generalize v.ref = s' at h
      cases h; rfl
  | _ => rfl

/-- What equal steps but for time have in common in states of one frame. -/
theorem same_act {code : Code} {decl : Decl} {hw : Hw} {u v : CSys} (h : Framed u.ref v.ref) {c : Ctx}
    (hc : v.ctl c = u.ctl c) {r r' : Option Step} (hr : r.map Step.plain = r'.map Step.plain) {d d' cell w w' : Nat}
    {rd : Bool} :
    SameStep code decl hw
      (u, some (.act c r (visibleTo u.ref r) d cell w rd, readsOthers code u (.act c r (visibleTo u.ref r) d cell w
          rd)))
      (v, some (.act c r' (visibleTo v.ref r') d' cell w' rd,
        readsOthers code v (.act c r' (visibleTo v.ref r') d' cell w' rd))) := by
  have hvis : visibleTo u.ref r = visibleTo v.ref r' := by
    rw [← visible_plain u.ref r, hr, visible_plain, framed_visible h]
  have hread : readsOthers code u (.act c r (visibleTo u.ref r) d cell w rd) =
      readsOthers code v (.act c r' (visibleTo v.ref r') d' cell w' rd) := by
    rw [← reads_plain code u c r true (visibleTo u.ref r) rd rd 0 d 0 cell 0 w, hr,
      reads_plain code u c r' true (visibleTo v.ref r') rd rd 0 d' 0 cell 0 w']
    cases r' with
    | none =>
        change (match code.instr (u.ctl c).pc with | some (.take ..) | some (.pick ..) => true | _ => false) =
          match code.instr (v.ctl c).pc with | some (.take ..) | some (.pick ..) => true | _ => false
        rw [hc]
    | some r' => exact (framed_reads h c r' _ rd _ _ _).symm
  refine ⟨?_, ?_, ?_⟩
  · change some (CEv.act c (r.map Step.plain) _ 0 cell 0 rd, _) = some (CEv.act c (r'.map Step.plain) _ 0 cell 0 rd, _)
    rw [hr, hread, hvis]
  · cases r with
    | none =>
        cases r' with
        | none => rfl
        | some r' => cases hr
    | some r =>
        cases r' with
        | none => cases hr
        | some r' =>
            have h1 : r.plain = r'.plain := Option.some.inj hr
            change Step.marks u.ref r = Step.marks v.ref r'
            exact marks_congr (by rw [← acts_plain u.ref r, h1, acts_plain, h.acts]) h1
  · cases r with
    | none =>
        cases r' with
        | none => exact fun h => h
        | some r' => cases hr
    | some r =>
        cases r' with
        | none => cases hr
        | some r' =>
            have h1 : r.plain = r'.plain := Option.some.inj hr
            change r.Inside u.ref → r'.Inside v.ref
            rw [← inside_plain u.ref r, h1, inside_plain, framed_inside h]
            exact fun h => h

theorem alike_tick (s : State) (c : Ctx) (d : Nat) (rd : Bool) : Alike s (Step.apply s (.tick c d rd)) :=
  ⟨.mk .., rfl, rfl, ⟨.refl _, .refl _, .refl _, .refl _, .refl _, .refl _, .refl _, .refl _⟩⟩

theorem alike_opt {s s' : State} (h : Alike s s') {r r' : Option Step} (hr : r.map Step.plain = r'.map Step.plain) :
    Alike (applyOpt s r) (applyOpt s' r') := by
  cases r with
  | none =>
      cases r' with
      | none => exact h
      | some r' => cases hr
  | some r =>
      cases r' with
      | none => cases hr
      | some r' =>
          have h1 : r.plain = r'.plain := Option.some.inj hr
          have h2 := (Alike.plain s r).trans (h.apply r.plain)
          rw [h1] at h2
          exact h2.trans (Alike.plain s' r').symm

end Gabbro.Core.Goal
