module

public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Fit
public import Core.Lang.M0a.Proofs.NonVacuous.Tidy.Told
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Layout
public import Core.Lang.M0a.Proofs.Decls.Accepted

/-
  Runs of accepted texts from their first instruction to a chosen one, on hardware that shows whatever it holds. The
  walk is the one computed for hardware that does nothing of its own: its steps are steps of every hardware that agrees
  on the return address, the flags and the buffer.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

section change

variable {img : S.SImage} {os : S.Os} {p : String}

theorem exec_open {n : Nat} {m m' : S.Bytes} {t u : S.Thread} {i : S.SInstr} (h : S.Exec tidyHw n m t i u m') :
    S.Exec (openHw p) n m t i u m' := by
  cases h <;> constructor <;> assumption

theorem step_open {code : Nat → Option S.SInstr} {s s' : S.SState} {e : S.SEv} (h : S.SStep code os tidyHw s e s')
    (he : plainEv e = true) : S.SStep code os (openHw p) s e s' := by
  cases h with
  | exec h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact .exec h1 h2 h3 h4 h5 (exec_open h6) h7 h8 (fun _ _ _ _ => .inl rfl) h10
  | drain h1 h2 => exact .drain h1 h2
  | call h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => exact .call h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  | _ => cases he

theorem run_open {tr : S.STrace} {s s' : S.SState} (h : S.SRun img os tidyHw s tr s')
    (he : ∀ q ∈ tr, plainEv q.2 = true) : S.SRun img os (openHw p) s tr s' := by
  induction h with
  | nil => exact .nil _
  | cons h1 _ ih =>
    exact .cons (step_open h1 (he _ (.head _))) (ih fun q hq => he q (.tail _ hq))

end change

/-- A run of an accepted text on that hardware ends with a step of which `P` holds. -/
def Reached (P : (p : String) → S.STrace → Nat → S.SState → S.SEv → Prop) : Prop :=
  ∃ p tr i s e, stage.accepts p ∧ S.Runs (stage.simage p) (textHost p) (openHw p) tr ∧ tr[i]? = some (s, e) ∧
    P p tr i s e

/-- The walk leads to the state from which the last step goes. -/
theorem Leads.reached {k : KCode} {p : String} (L : Leads k p) (ha : stage.accepts p) {α : Type} {n : Nat}
    {F : S.Thread → List Foot → α} {y : α} (h : Sees k n F y)
    {P : (p : String) → S.STrace → Nat → S.SState → S.SEv → Prop}
    (hP : ∀ tr s u m x, Trodden (stage.simage p) tr x → Stance p tr s m u → F u x = y →
      ∃ e s', innerEv e = true ∧ S.SStep (stage.simage p).code (textHost p) (openHw p) s e s' ∧
        P p (tr ++ [(s, e)]) tr.length s e) : Reached P := by
  obtain ⟨tr, s, u, m, x, M, H, h1⟩ := L.sees h
  obtain ⟨e, s', h2, h3, h4⟩ := hP tr s u m x M H h1
  refine ⟨p, _, tr.length, s, e, ha, ⟨⟨s', (run_open H.run M.plain).append (.cons h3 (.nil _))⟩, inner_keeps ?_⟩,
    List.getElem?_concat_length .., h4⟩
  rw [List.all_append, M.inner]
  show (true && (innerEv e && true)) = true
  rw [h2]
  rfl

/-- The code of a program of one context. -/
theorem lone_leads {p : Prog} (hp : p.Lone) {k : KCode} (hk : k.whole = p.code) : Leads k p.text := fun a i o h => by
  rw [KCode.whole.image, hk, hp.alone, if_pos rfl] at h
  obtain ⟨h1, h2⟩ := image_of hp.code_text a
  rw [h] at h1 h2
  exact ⟨h1, h2⟩

/-- The lines of `Prog.asker` without the last. -/
def askerTree : KCode :=
  .set 0 (.lit 1) <| .set 1 (.lit 1) <| .atom (.send 1 0 1) <| .atom (.ask 1) <| .set 2 (.lit 1) <| .set 3 (.lit 0) <|
  .set 4 (.lit 1) <| .loop 4 (.atom (.take 5 1) <| .atom (.present 3 5) <| .set 2 (.bin .sub (.reg 2) (.lit 1)) <|
    .set 4 (.bin .land (.bin .eq (.reg 3) (.lit 0)) (.bin .lt (.lit 0) (.reg 2))) .done) <|
  .set 6 (.bin .eq (.reg 3) (.lit 0)) <| .cond 6 (.atom .stop .done) <| .atom (.payload 7 5) <| .set 8 (.reg 7) <|
  .set 9 (.lit 2) <| .atom (.send 9 8 2) .done

theorem asker_leads : Leads askerTree Prog.asker.text := lone_leads Prog.asker_ok rfl

/-- The code of context `0` of a program of several. -/
theorem leads_of {p : Prog} (hp : p.Ok) {k : KCode} (hk : k.whole = p.code) (hc : k.whole.alone = false) :
    Leads k p.text := fun a i o h => by
  rw [KCode.whole.image, hc, if_neg Bool.false_ne_true, hk] at h
  have h3 := hp.code_main (hk ▸ hc) h
  obtain ⟨h1, h2⟩ := image_of (rfl : srules.code p.text = _) a
  rw [h3] at h1 h2
  exact ⟨h1, h2⟩

/-- Sets a variable to one word or to another, and sends. -/
def Prog.chooser : Prog :=
  ⟨[(['d'], 0)], [['p']], [⟨['c'], false, ['p']⟩], ['m'], ['d'],
    .letNum ['n'] true (some .u64) (.lit 1) <|
    .alt ⟨⟨.lt, .var ['n'], .lit 2⟩, []⟩ (.setNum ['n'] (.lit 2) .done) (.setNum ['n'] (.lit 3) .done) <|
    .send ['c'] (.lit 1) .done, []⟩

theorem chooser_ok : Prog.chooser.Lone := ⟨Prog.ok_of rfl (Nat.le_of_ble_eq_true rfl), rfl⟩

/-- The lines of `Prog.chooser` without the last. -/
def chooserTree : KCode :=
  .set 0 (.lit 1) <| .set 1 (.bin .lt (.reg 0) (.lit 2)) <|
  .alt 1 (.set 0 (.lit 2) .done) (.set 0 (.lit 3) .done) <| .set 2 (.lit 1) <| .set 3 (.lit 1) <|
  .atom (.send 3 2 1) .done

theorem chooser_leads : Leads chooserTree Prog.chooser.text := lone_leads chooser_ok rfl

/-- Starts a context, which computes, waits for its end and sends. -/
def Prog.mother : Prog :=
  ⟨[(['d'], 512)], [['p']], [⟨['c'], false, ['p']⟩], ['m'], ['d'],
    .more .start rfl [['j'], ['w']] [] .done .ret <| .more .wait rfl [['j']] [] .done .done <|
      .send ['c'] (.lit 1) .done,
    [⟨.worker, rfl, [['w'], ['d']], [1], .letNum ['a'] false (some .u64) (.lit 1) .done⟩]⟩

theorem mother_ok : Prog.mother.Ok := Prog.ok_of rfl (Nat.le_of_ble_eq_true rfl)

/-- The lines of `Prog.mother` without the last. -/
def motherTree : KCode :=
  .set 0 (.lit 2) <| .atom (.more (.spawn 1 0 0) rfl) <| .set 2 (.bin .eq (.reg 1) (.lit 0)) <|
  .cond 2 (.atom .stop .done) <| .atom (.more (.join 0) rfl) <| .set 3 (.lit 1) <| .set 4 (.lit 1) <|
  .atom (.send 4 3 1) .done

theorem mother_leads : Leads motherTree Prog.mother.text := leads_of mother_ok rfl rfl

/-- The first lines of `Prog.locker`, and all of them. -/
def lockerTree : KCode :=
  .atom (.more (.lock 1 1) rfl) <| .set 2 (.lit 1) <| .atom (.more (.allocL 1 3 2 0 0 1) rfl) <|
  .set 4 (.bin .eq (.reg 3) (.lit 0)) <| .cond 4 (.atom (.more (.unlock 1) rfl) (.atom .stop .done)) <|
  .set 2 (.lit 0) <| .set 4 (.lit 7) <| .atom (.store 1 2 4) <| .atom (.more (.unlock 1) rfl) <| .set 5 (.lit 1) <|
  .set 6 (.lit 1) <| .atom (.send 6 5 1) <| .set 7 (.lit 2) <| .atom (.more (.lock 0 0) rfl) <|
  .atom (.more (.spawn 8 7 0) rfl) <| .cond 8 (.atom (.more (.share 1 7) rfl) .done) <|
  .atom (.more (.unlock 0) rfl) <| .set 9 (.bin .eq (.reg 8) (.lit 0)) <|
  .cond 9 (.atom (.more (.lock 1 1) rfl) <| .atom (.free 1) <| .atom (.more (.unlock 1) rfl) <| .atom .stop .done) <|
  .atom (.more (.lock 1 1) rfl) <| .set 10 (.lit 0) <| .atom (.load 11 1 10) <| .set 11 (.lit 1) <| .set 12 (.lit 0) <|
  .atom (.store 1 12 11) <| .atom (.more (.unlock 1) rfl) <| .atom (.more (.join 7) rfl) <|
  .atom (.more (.lock 1 1) rfl) <| .atom (.free 1) <| .atom (.more (.unlock 1) rfl) <| .atom .stop .done

theorem locker_leads : Leads lockerTree Prog.locker.text := leads_of Prog.locker_ok rfl rfl

end Gabbro.Core.Lang.M0a
