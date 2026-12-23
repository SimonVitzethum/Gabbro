module

public import Core.Trusted.Goal.Statement

/- What the observation rows and the image, write and restore rows are worth on machine A, for a goal that holds.
   A party that only looks (reads a word or a register, copies a page out, measures physically) changes no state, so
   on hardware without rows 24 to 26 every guarantee still holds for the run without its looks: only secrets need
   those rows. And a step that breaks a row costs no guarantee before it: they hold for every part of the run up to
   the first undeclared write, foreign mapping, changed image, restore or fork. -/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The hardware `h` with rows 18 and 24 to 27 in force. -/
def Hw.unbroken (h : Hw) : Hw :=
  { h with imageIntact := true, noUndeclaredAccess := true, residentPrivate := true, noPhysicalObservation := true,
           noRestore := true }

/-- The step only looks: it reads a word, a register or the control flow, or copies a word out. -/
def looks : Option CEv → Bool
  | some (.env (.undRead _)) | some (.env (.copyOut _)) | some (.env (.physObs _)) => true
  | some (.env (.undRegRead ..)) | some (.env (.physObsCF ..)) => true
  | some (.undRegRead ..) | some (.physObsCF ..) => true
  | _ => false

/-- The step breaks row 18, 24, 25 or 27 by changing something: an undeclared write of a word or a register, a foreign
    mapping, a changed image, a restore or a fork. -/
def breaksRow : Option CEv → Bool
  | some (.env (.undWrite ..)) | some (.env (.aliasPage ..)) | some (.env (.fork _)) => true
  | some (.env (.hwFlip k _)) => k == 18
  | some (.undSet ..) | some (.restore _) => true
  | _ => false

/-- An instruction executes alike with the rows in force: none of its rules reads their fields. -/
theorem exec_unbroken {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr}
    {r : Option Step} {l' : Ctl} (hx : Exec hw s c l d tl i r l') : Exec hw.unbroken s c l d tl i r l' := by
  cases hx <;> constructor <;> assumption

/-- A transient choice fits alike with the rows in force. -/
theorem fits_unbroken {code : Code} {hw : Hw} {s : State} {c : Ctx} {fw : List (Loc × Nat)} {l : Ctl} {ch : TChoice}
    (h : ch.Fits code hw.unbroken s c fw l) : ch.Fits code hw s c fw l := by
  cases ch <;> exact h

/-- A transient run runs alike with the rows in force. -/
theorem transient_unbroken {code : Code} {hw : Hw} {s : State} {c : Ctx} {tl done : List (Ctx × Nat)}
    {fw : List (Loc × Nat)} {n : Nat} {l : Ctl} {w w' ds : Nat} {sc : List TChoice}
    (h : Transient code hw s c tl done fw n l w w' ds sc) :
    Transient code hw.unbroken s c tl done fw n l w w' ds sc := by
  induction h with
  | stop => exact .stop
  | step h1 h2 h3 h4 hns hx _ ih => exact .step h1 h2 h3 h4 hns (exec_unbroken hx) ih
  | clock h1 h2 h3 h4 _ ih => exact .clock h1 h2 h3 h4 ih
  | stale i h1 h2 h3 _ ih => exact .stale i h1 h2 h3 ih
  | redirect pc' h1 _ ih => exact .redirect pc' h1 ih
  | forward i h1 h2 h3 _ ih => exact .forward i h1 h2 h3 ih
  | pass h1 h2 _ ih => exact .pass h1 h2 ih
  | alloc b h1 _ ih => exact .alloc b h1 ih
  | allocS b h1 _ ih => exact .allocS b h1 ih
  | squash h1 => exact .squash fun h => h1 (fits_unbroken h)
  | current a h1 h2 _ ih => exact .current a h1 h2 ih
  | allocP b h1 _ ih => exact .allocP b h1 ih
  | regSample c' rr h1 h2 h3 h4 _ ih => exact .regSample c' rr h1 h2 h3 h4 ih
  | divStale c' rr h1 h2 h3 h4 h5 _ ih => exact .divStale c' rr h1 h2 h3 h4 h5 ih

/-- An outside step that neither looks nor breaks a row is allowed with the rows in force. -/
theorem outsideStep_unbroken {decl : Decl} {hw : Hw} {s : State} {r : Step}
    (h : OutsideStep decl hw hw.confined hw.faults hw.crashes s r) (hl : looks (some (.env r)) = false)
    (hb : breaksRow (some (.env r)) = false) :
    OutsideStep decl hw.unbroken hw.unbroken.confined hw.unbroken.faults hw.unbroken.crashes s r := by
  cases r with
  | hwFlip k v =>
    refine h.elim .inl fun hk => ?_
    simp only [breaksRow, hk.1, beq_self_eq_true, Bool.true_eq_false] at hb
  | undRead | copyOut | physObs | undRegRead | physObsCF => cases hl
  | undWrite | aliasPage | fork => cases hb
  | _ => exact h

/-- A step that neither looks nor breaks a row is a step with the rows in force. -/
theorem cStep_unbroken {code : Code} {decl : Decl} {hw : Hw} {u v : CSys} {e : Option CEv}
    (h : CStep code decl hw u e v) (hl : looks e = false) (hb : breaksRow e = false) :
    CStep code decl hw.unbroken u e v := by
  cases h with
  | act h1 h2 h3 h4 h5 hx => exact .act h1 h2 h3 h4 h5 (exec_unbroken hx)
  | env h1 h2 => exact .env (outsideStep_unbroken h1 hl hb) h2
  | spec h1 h2 h3 h4 h5 h6 h7 =>
    exact .spec h1 h2 h3 h4 h5 h6 (h7.imp transient_unbroken fun h => ⟨h.1, transient_unbroken h.2⟩)
  | noise h1 => exact .noise h1
  | glitch h1 h2 h3 h4 h5 => exact .glitch h1 h2 h3 h4 h5
  | clockJump h1 => exact .clockJump h1
  | glitchPc h1 h2 h3 h4 h5 h6 => exact .glitchPc h1 h2 h3 h4 h5 h6
  | undSet | restore => cases hb
  | undRegRead | physObsCF => cases hl

/-- A step that only looks changes nothing. -/
theorem cStep_looks {code : Code} {decl : Decl} {hw : Hw} {u v : CSys} {e : Option CEv}
    (h : CStep code decl hw u e v) (hl : looks e = true) : v = u := by
  cases h with
  | @env r ctl' h1 h2 =>
    cases r with
    | undRead | copyOut | physObs | undRegRead | physObsCF =>
      rw [h2.2 ⟨Step.noConfusion, Step.noConfusion⟩]; rfl
    | _ => cases hl
  | undRegRead | physObsCF => rfl
  | _ => cases hl

/-- A run without a row-breaking step, its looks left out, is a run with the rows in force. -/
theorem reaches_unbroken {code : Code} {decl : Decl} {hw : Hw} {u v : CSys} {es : List (Option CEv)}
    (h : ReachesBy (CStep code decl hw) u es v) (hb : ∀ e ∈ es, breaksRow e = false) :
    ReachesBy (CStep code decl hw.unbroken) u (es.filter fun e => !looks e) v := by
  induction h with
  | refl => exact .refl _
  | @cons s t u e es hst _ ih =>
    have ih := ih fun e he => hb e (List.mem_cons_of_mem _ he)
    cases hl : looks e with
    | true =>
      rw [List.filter_cons_of_neg (by rw [hl]; exact Bool.false_ne_true)]
      exact cStep_looks hst hl ▸ ih
    | false =>
      rw [List.filter_cons_of_pos (by rw [hl]; rfl)]
      exact .cons e (cStep_unbroken hst hl (hb e List.mem_cons_self)) ih

/-- A prefix of a run is a run. -/
theorem reachesBy_prefix {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop} :
    ∀ (pre : List (Option Ev)) {post : List (Option Ev)} {u v : Sys}, ReachesBy step u (pre ++ post) v →
      ∃ w, ReachesBy step u pre w
  | [], _, u, _, _ => ⟨u, .refl u⟩
  | _ :: pre, _, _, _, .cons _ h hs => (reachesBy_prefix pre hs).imp fun _ hw => .cons _ h hw

end Gabbro.Core.Ref

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref

/-- Where every leg of the goal holds: on hardware that need not have rows 18 and 24 to 27, the guarantees of machine A hold for
    every part `pre` of a run up to the first step that breaks one of them, whatever anyone looked at (the looks
    themselves left out). A secret-free program so loses nothing to a debugger that reads, a page swapped out or a
    physical measurement. -/
theorem guarantees_until_row_break {M : CodeModel} (hG : GabbroLegs M) {p : String} {h : Hw} (ha : M.accepts p)
    (hrows : M.rowsHold p h.unbroken) (hcpu : h.cpuFaults = false) {pre post : List (Option CEv)} {u : CSys}
    (hreach : ReachesBy (M.step p h) (M.init p) (pre ++ post) u) (hb : ∀ e ∈ pre, breaksRow e = false)
    (henv : WithinEnvelope (M.decl p) pre) :
    M.AGuarantees p h.unbroken (pre.filter fun e => !looks e) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hA, -⟩ := hG
  obtain ⟨w, hw⟩ := reachesBy_prefix pre hreach
  refine hA p h.unbroken ha hrows hcpu (reaches_unbroken hw hb) fun k pt hk => ?_
  obtain ⟨ls, hls, hin⟩ := henv k pt hk
  exact ⟨ls, hls, fun l v hm => hin l v (List.mem_filter.mp hm).1⟩

end Gabbro.Core.Goal
