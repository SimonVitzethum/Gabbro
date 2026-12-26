module

public import Core.Lang.M0a.Proofs.Image.Sim.Ready
public import Core.Lang.M0a.Proofs.Crew.Team

/-
  What holds at every line of a context together with the exchanges before it (`Obeys`): the lines go on and keep it,
  and no step an instruction shows but a start is one of the exchanges of a start.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref

/-- What a deed is among the exchanges of the source. -/
def Deed.ex : Deed → List Exchange
  | .room _ n => [.room n true]
  | .noRoom n => [.room n false]
  | .send c v => [.send c v]
  | .ask q => [.ask q]
  | .look q w => [.look q w]
  | .drop .. | .held => []

/-- The exchanges of a line. -/
def exOf (d : Option Deed) : List Exchange := d.elim [] Deed.ex

/-- After the exchanges `t` the lines `k` run from `R`: `G` holds at every line they come to, and `E` at their end. -/
structure Obey (G : List Exchange → Atom → Regs → Prop) (E : List Exchange → Regs → Prop) (t : List Exchange) (R : Regs)
    (k : KCode) : Prop where
  at_ : ∀ {tr a S}, Spot R k tr a S → G (t ++ tr) a S
  fin : ∀ {tr S}, Lines R k tr (.fin S) → E (t ++ tr) S

/-- The same of the lines `k` and of those behind them. -/
def Obeys (G : List Exchange → Atom → Regs → Prop) : List KCode → List Exchange → Regs → KCode → Prop
  | [], t, R, k => Obey G (fun _ _ => True) t R k
  | m :: K, t, R, k => Obey G (fun t S => Obeys G K t S m) t R k

variable {G : List Exchange → Atom → Regs → Prop} {t : List Exchange} {R S : Regs} {k m x : KCode} {K : List KCode}
  {u v : Mid}

theorem Obeys.one (h : Obeys G K t R k) : ∃ E, Obey G E t R k := by
  cases K <;> exact ⟨_, h⟩

/-- The line the program comes to. -/
theorem Obeys.here {a : Atom} (h : Obeys G K t R (.atom a k)) : G t a R := by
  obtain ⟨_, h⟩ := h.one
  have := h.at_ (.here _ _ _)
  rwa [List.append_nil] at this

theorem Obeys.past {t' : List Exchange} (h : Obeys G K t R m) (hf : ∀ E, Obey G E t R m → Obey G E t' S k) :
    Obeys G K t' S k := by
  cases K <;> exact hf _ h

theorem Obeys.into (h : Obeys G K t R m) (hf : ∀ E, Obey G E t R m → Obey G (fun t S => Obey G E t S k) t R x) :
    Obeys G (k :: K) t R x := by
  cases K <;> exact hf _ h

/-- A line does its exchanges. -/
theorem Obeys.act {a : Atom} {ev : List Exchange} (hd : a.Does R ev S) (h : Obeys G K t R (.atom a k)) :
    Obeys G K (t ++ ev) S k :=
  h.past fun _ h => ⟨fun hl => by rw [List.append_assoc]; exact h.at_ (.atom hd hl),
    fun hl => by rw [List.append_assoc]; exact h.fin (.atom hd hl)⟩

/-- **What is told of the lines stays told** after a step of them, with its exchanges. -/
theorem Mid.Step.told {d : Option Deed} (h : u.Step d v) (hf : Obeys G u.rest t u.regs u.now) (hv : v.over = false) :
    Obeys G v.rest (t ++ exOf d) v.regs v.now := by
  have act : ∀ {R S : Regs} {a : Atom} {k : KCode} {K : List KCode} {ev : List Exchange}, a.Does R ev S →
      Obeys G K t R (.atom a k) → Obeys G K (t ++ ev) S k := fun hd h => h.act hd
  have nil : t ++ exOf none = t := List.append_nil t
  cases h with
  | @pop R B L k K =>
    rw [nil]
    have := Obey.fin hf (.done _)
    rwa [List.append_nil] at this
  | set =>
    rw [nil]
    exact hf.past fun _ h => ⟨fun hl => h.at_ (.set hl), fun hl => h.fin (.set hl)⟩
  | load h1 h2 => exact act (.load h1 h2) hf
  | store h1 h2 => exact act (.store h1 h2) hf
  | room h1 _ _ => exact act (.granted h1) hf
  | noRoom h1 => exact act (.refused h1) hf
  | drop h1 => exact act (.free h1) hf
  | send h1 => exact act (.send h1) hf
  | ask => exact act .ask hf
  | take h1 => exact act (.take h1) hf
  | present => exact act .present hf
  | payload => exact act .payload hf
  | held h1 => exact act (.assert h1) hf
  | stop => cases hv
  | skip h =>
    rw [nil]
    exact hf.past fun _ hf => ⟨fun hl => hf.at_ (.condPast (tr := []) (by rw [if_pos h]; exact .done _) hl),
      fun hl => hf.fin (.cond (tr := []) (by rw [if_pos h]; exact .done _) hl)⟩
  | enter h =>
    rw [nil]
    exact hf.into fun _ hf => ⟨fun hl => hf.at_ (.condIn (by rw [if_neg h]; exact hl)),
      fun h1 => ⟨fun hl => by rw [List.append_assoc]; exact hf.at_ (.condPast (by rw [if_neg h]; exact h1) hl),
        fun hl => by rw [List.append_assoc]; exact hf.fin (.cond (by rw [if_neg h]; exact h1) hl)⟩⟩
  | other h =>
    rw [nil]
    exact hf.into fun _ hf => ⟨fun hl => hf.at_ (.altIn (by rw [if_pos h]; exact hl)),
      fun h1 => ⟨fun hl => by rw [List.append_assoc]; exact hf.at_ (.altPast (by rw [if_pos h]; exact h1) hl),
        fun hl => by rw [List.append_assoc]; exact hf.fin (.alt (by rw [if_pos h]; exact h1) hl)⟩⟩
  | one h =>
    rw [nil]
    exact hf.into fun _ hf => ⟨fun hl => hf.at_ (.altIn (by rw [if_neg h]; exact hl)),
      fun h1 => ⟨fun hl => by rw [List.append_assoc]; exact hf.at_ (.altPast (by rw [if_neg h]; exact h1) hl),
        fun hl => by rw [List.append_assoc]; exact hf.fin (.alt (by rw [if_neg h]; exact h1) hl)⟩⟩
  | leave h =>
    rw [nil]
    exact hf.past fun _ hf => ⟨fun hl => hf.at_ (.loopPast h hl), fun hl => hf.fin (.loopEnd h hl)⟩
  | again h =>
    rw [nil]
    exact hf.into fun _ hf => ⟨fun hl => hf.at_ (.loopIn h hl),
      fun h1 => ⟨fun hl => by rw [List.append_assoc]; exact hf.at_ (.loopPass h h1 hl),
        fun hl => by rw [List.append_assoc]; exact hf.fin (.loopPass h h1 hl)⟩⟩

/-- A step of the lines starts no context. -/
theorem ex_starts (d : Option Deed) : startsOf (exOf d) = [] := by
  cases d with
  | none => rfl
  | some d => cases d <;> rfl

theorem Mid.Step.obeys {d : Option Deed} (h : u.Step d v) (hf : Obeys G u.rest t u.regs u.now) (hv : v.over = false) :
    ∃ t', startsOf t' = startsOf t ∧ Obeys G v.rest t' v.regs v.now :=
  ⟨_, by rw [startsOf_append, ex_starts, List.append_nil], h.told hf hv⟩

theorem Hush.obeys (h : Hush u v) (hf : Obeys G u.rest t u.regs u.now) (hv : v.over = false) :
    ∃ t', startsOf t' = startsOf t ∧ Obeys G v.rest t' v.regs v.now := by
  cases h with
  | quiet h1 _ => exact h1.obeys hf hv
  | pick hd =>
    obtain ⟨rfl, -⟩ := pick_same hd
    exact ⟨_, by rw [List.append_nil], hf.act (.more hd)⟩

/-- A mark starts no context. -/
theorem Notes.obeys {I : Img} {p : Pt} {o : Gabbro.Core.S.SOp} (h : Notes I p u o v)
    (hf : Obeys G u.rest t u.regs u.now) :
    ∃ t', startsOf t' = startsOf t ∧ Obeys G v.rest t' v.regs v.now := by
  cases h with
  | more hd hs =>
    refine ⟨_, ?_, hf.act (.more hd)⟩
    rw [startsOf_append]
    cases hs <;> exact List.append_nil _
  | free _ h1 _ => exact ⟨_, by rw [startsOf_append]; exact List.append_nil _, hf.act (.free h1)⟩

/-- A refused room starts none either. -/
theorem Refuses.obeys {I : Img} (h : Refuses I u v) (hf : Obeys G u.rest t u.regs u.now) :
    ∃ t', startsOf t' = startsOf t ∧ Obeys G v.rest t' v.regs v.now := by
  cases h with
  | place _ hd => exact ⟨_, by rw [startsOf_append]; exact List.append_nil _, hf.act (.more hd)⟩

end Gabbro.Core.Lang.M0a.OnS
