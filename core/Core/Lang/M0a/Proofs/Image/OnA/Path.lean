module

public import Core.Lang.M0a.Proofs.A.Shadow.Current
public import Core.Lang.M0a.Proofs.Image.OnA.Voiced
public import Core.Lang.M0a.Proofs.Image.Run.Story

/-
  The deeds of a story since its last crash are the exchanges of a run of the source: so a look comes after its
  question, and before no other answer to it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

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

/-- One more deed; a crash begins anew. -/
def exNext (t : List Exchange) (d : Option Deed) : List Exchange := d.elim [] fun d => t ++ d.ex

/-- The exchanges since the last crash. -/
def exs (l : List (Option Deed)) : List Exchange := l.foldl exNext []

theorem exs_snoc (l : List (Option Deed)) (d : Option Deed) : exs (l ++ [d]) = exNext (exs l) d := by
  rw [exs, List.foldl_append]
  rfl

/-- The runs of the lines `k` and of those behind the blocks around them. -/
def Went : List KCode → Regs → KCode → List Exchange → End → Prop
  | [], R, k, tr, o => Lines R k tr o
  | m :: K, R, k, tr, o =>
    (∃ S t t', tr = t ++ t' ∧ Lines R k t (.fin S) ∧ Went K S m t' o) ∨ o.stops ∧ Lines R k tr o

variable {K : List KCode} {R S : Regs} {k m x : KCode} {tr ev : List Exchange} {o : End}

theorem went_cut : Went K R k [] .cut := by
  cases K with
  | nil => exact .cut _ _
  | cons => exact .inr ⟨trivial, .cut _ _⟩

/-- A line before the rest of a block. -/
theorem Went.past (h : Went K S k tr o) (hf : ∀ tr o, Lines S k tr o → Lines R m (ev ++ tr) o) :
    Went K R m (ev ++ tr) o := by
  cases K with
  | nil => exact hf _ _ h
  | cons =>
    rcases h with ⟨T, t, t', rfl, h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨T, ev ++ t, t', (List.append_assoc ..).symm, hf _ _ h1, h2⟩
    · exact .inr ⟨h1, hf _ _ h2⟩

/-- A block and the lines behind it. -/
theorem Went.into (h : Went (k :: K) R x tr o) (h1 : ∀ tr o, Lines R x tr o → o.stops → Lines R m tr o)
    (h2 : ∀ T t t' o, Lines R x t (.fin T) → Lines T k t' o → Lines R m (t ++ t') o) : Went K R m tr o := by
  rcases h with ⟨T, t, t', rfl, h3, h4⟩ | ⟨h3, h4⟩
  · exact h4.past fun _ _ h => h2 _ _ _ _ h3 h
  · cases K with
    | nil => exact h1 _ _ h4 h3
    | cons => exact .inr ⟨h3, h1 _ _ h4 h3⟩

/-- A step and then the lines after it are the lines before it. -/
theorem Mid.Step.went {u v : Mid} {d : Option Deed} (h : u.Step d v) (hv : v.over = false)
    (hw : Went v.rest v.regs v.now tr o) : Went u.rest u.regs u.now (exOf d ++ tr) o := by
  have act : ∀ {R S : Regs} {a : Atom} {k : KCode} {K : List KCode} {ev : List Exchange}, a.Does R ev S →
      Went K S k tr o → Went K R (.atom a k) (ev ++ tr) o := fun hd h => h.past fun _ _ h => .atom hd h
  cases h with
  | pop => exact .inl ⟨_, [], tr, rfl, .done _, hw⟩
  | set => exact hw.past (ev := []) fun _ _ h => .set h
  | load h1 h2 => exact act (.load h1 h2) hw
  | store h1 h2 => exact act (.store h1 h2) hw
  | room h1 _ _ => exact act (.granted h1) hw
  | noRoom h1 => exact act (.refused h1) hw
  | drop h1 => exact act (.free h1) hw
  | send h1 => exact act (.send h1) hw
  | ask => exact act .ask hw
  | take h1 => exact act (.take h1) hw
  | present => exact act .present hw
  | payload => exact act .payload hw
  | held h1 => exact act (.assert h1) hw
  | stop => cases hv
  | skip h => exact hw.past (ev := []) fun _ _ hl => .cond (tr := []) (by rw [if_pos h]; exact .done _) hl
  | enter h =>
    exact hw.into (fun _ _ hl ho => .condStop (by rw [if_neg h]; exact hl) ho) fun _ _ _ _ h1 h2 =>
      .cond (by rw [if_neg h]; exact h1) h2
  | other h =>
    exact hw.into (fun _ _ hl ho => .altStop (by rw [if_pos h]; exact hl) ho) fun _ _ _ _ h1 h2 =>
      .alt (by rw [if_pos h]; exact h1) h2
  | one h =>
    exact hw.into (fun _ _ hl ho => .altStop (by rw [if_neg h]; exact hl) ho) fun _ _ _ _ h1 h2 =>
      .alt (by rw [if_neg h]; exact h1) h2
  | leave h => exact hw.past (ev := []) fun _ _ hl => .loopEnd h hl
  | again h => exact hw.into (fun _ _ hl ho => .loopStop h hl ho) fun _ _ _ _ h1 h2 => .loopPass h h1 h2

theorem step_source {u v : Mid} {d : Option Deed} (h : u.Step d v) : u.over = false := by cases h <;> rfl

/-- What comes after a story goes on with its exchanges since the last crash. -/
theorem Story.went {o u : Mid} {l : List (Option Deed)} (ho : o.rest = []) (h : Story o l u) : u.over = false →
    ∀ {tr : List Exchange} {e : End}, Went u.rest u.regs u.now tr e → Lines o.regs o.now (exs l ++ tr) e := by
  induction h with
  | nil => intro _ tr e hw; rwa [ho] at hw
  | @step l u v _ hs ih => exact fun hv tr e hw => ih (step_source hs) (hs.went hv hw)
  | @deed l u v d _ hs ih =>
    intro hv tr e hw
    rw [exs_snoc, show exNext (exs l) (some d) = exs l ++ exOf (some d) from rfl, List.append_assoc]
    exact ih (step_source hs) (hs.went hv hw)
  | crash =>
    intro _ tr e hw
    rw [exs_snoc]
    rwa [ho] at hw

/-- Induction over the last line. -/
theorem snoc_ind {α : Type} {P : List α → Prop} (l : List α) (nil : P [])
    (snoc : ∀ l d, P l → P (l ++ [d])) : P l := by
  have : ∀ m : List α, P m.reverse := fun m => by
    induction m with
    | nil => exact nil
    | cons d m ih => rw [List.reverse_cons]; exact snoc _ _ ih
  exact List.reverse_reverse l ▸ this l.reverse

/-- The number of times a question was asked since the last crash. -/
def askNum (q n : Nat) : Option Deed → Nat
  | none => 0
  | some (.ask q') => if q' = q then n + 1 else n
  | _ => n

theorem ask_num {q : Nat} {l : List (Option Deed)} : q ∈ asksOf (exs l) → 0 < l.foldl (askNum q) 0 := by
  induction l using snoc_ind with
  | nil => exact nofun
  | snoc l d ih =>
    intro h
    rw [exs_snoc] at h
    rw [List.foldl_append]
    show 0 < askNum q (l.foldl (askNum q) 0) d
    cases d with
    | none => cases h
    | some d =>
      replace h : q ∈ asksOf (exs l ++ d.ex) := h
      rw [asksOf_append] at h
      cases d with
      | ask q' =>
        show 0 < if q' = q then _ else _
        split
        · exact Nat.succ_pos _
        · next hn =>
          exact (List.mem_append.mp h).elim ih fun h => absurd (List.mem_singleton.mp h).symm hn
      | _ => exact (List.mem_append.mp h).elim ih nofun

theorem answersIn_snoc {X : List Shown} {e : Shown} {q : Nat} : answersIn (X ++ [e]) 0 q =
    if e = crashExchange then 0 else if (e.1, e.2.1, e.2.2.1, e.2.2.2.1) = (0, false, 0, q) then
      answersIn X 0 q + 1 else answersIn X 0 q := by
  rw [answersIn, List.foldl_append]
  rfl

theorem answers_none {q : Nat} {l : List (Option Deed)} : q ∉ Lang.M0a.answered [] (exs l) →
    answersIn (l.filterMap Deed.shown) 0 q = 0 := by
  induction l using snoc_ind with
  | nil => exact fun _ => rfl
  | snoc l d ih =>
    intro h
    rw [exs_snoc] at h
    rw [List.filterMap_append]
    cases d with
    | none =>
      show answersIn (_ ++ [crashExchange]) 0 q = 0
      rw [answersIn_snoc, if_pos rfl]
    | some d =>
      replace h : q ∉ Lang.M0a.answered [] (exs l ++ d.ex) := h
      rw [answered_append] at h
      have quiet : answersIn (l.filterMap Deed.shown ++ []) 0 q = answersIn (l.filterMap Deed.shown) 0 q := by
        rw [List.append_nil]
      cases d with
      | send c v =>
        show answersIn (_ ++ [(0, true, c, c, v, [])]) 0 q = 0
        rw [answersIn_snoc, if_neg (by unfold crashExchange; exact nofun), if_neg nofun]
        exact ih h
      | look q' w =>
        cases w with
        | none => exact quiet.trans (ih h)
        | some w =>
          have h' : ¬ (q = q' ∨ q ∈ Lang.M0a.answered [] (exs l)) := fun hn => h (List.mem_cons.mpr hn)
          show answersIn (_ ++ [(0, false, 0, q', w, [])]) 0 q = 0
          rw [answersIn_snoc, if_neg (by unfold crashExchange; exact nofun), if_neg fun he => ?_]
          · exact ih fun hn => h' (.inr hn)
          · cases he
            exact h' (.inl rfl)
      | _ => exact quiet.trans (ih h)

variable {p : Prog} {u v : Mid} {l : List (Option Deed)} {q : Nat} {w : Option Nat}

/-- Where a story looks for an answer, the source does. -/
theorem Story.source (hp : p.Ok) (h : Story (.first p.code) l u) (hs : u.Step (some (.look q w)) v)
    (hv : v.over = false) : ∃ o, p.Runs p.number (exs l ++ [.look q w]) o := by
  have := h.went rfl (step_source hs) (hs.went hv went_cut)
  exact hp.traceNew Regs.new_zero (R := Regs.zero) this

theorem Story.look (hp : p.Ok) (h : Story (.first p.code) l u) (hs : u.Step (some (.look q none)) v) :
    q ∉ Lang.M0a.answered [] (exs l) ∧ answersIn (l.filterMap Deed.shown) 0 q < l.foldl (askNum q) 0 := by
  have hv : v.over = false := by cases hs; rfl
  obtain ⟨o, h1⟩ := h.source hp hs hv
  have h2 := steady_look (hp.steady h1)
  refine ⟨h2, ?_⟩
  rw [answers_none h2]
  exact ask_num (Prog.asked_before h1)

/-- Where a story asks a question, it has not asked it since the last crash. -/
theorem Story.first (hp : p.Ok) (h : Story (.first p.code) l u) (hs : u.Step (some (.ask q)) v) :
    q ∉ asksOf (exs l) := by
  have hv : v.over = false := by cases hs; rfl
  obtain ⟨o, h1⟩ : ∃ o, p.Runs p.number (exs l ++ [.ask q]) o :=
    hp.traceNew Regs.new_zero (R := Regs.zero) (h.went rfl (step_source hs) (hs.went hv went_cut))
  have h2 := hp.asks_nodup h1
  rw [asksOf_append] at h2
  exact fun hq => (List.nodup_append.mp h2).2.2 q hq q List.mem_cons_self rfl

end Gabbro.Core.Lang.M0a.OnS
