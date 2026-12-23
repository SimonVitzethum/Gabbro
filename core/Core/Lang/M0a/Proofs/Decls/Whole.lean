module

public import Core.Lang.M0a.Meaning
public import Core.Lang.M0a.Proofs.Decls.Tame
public import Core.Lang.M0a.Proofs.Decls.Entries

/-
  The code of all contexts of a program as one tree: it ends with a `stop`, and the lines the header names are those at
  which the code of each context begins.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- A tree whose last line is a `stop`. -/
def KCode.Ending (k : KCode) : Prop := ∃ b, k = KCode.whole b

theorem KCode.Ending.after {k : KCode} (h : k.Ending) (a : KCode) : (a.app k).Ending := by
  obtain ⟨b, rfl⟩ := h
  exact ⟨a.app b, (KCode.app_app b _ a).symm⟩

/-- A line for the order in which the contexts begin. -/
def Extra.Point : Extra → Prop
  | .mark _ | .require _ => True
  | _ => False

/-- A tree of such lines alone. -/
def KCode.Points : KCode → Prop
  | .done => True
  | .atom (.more x _) k => x.Point ∧ k.Points
  | _ => False

/-- The exchanges of such lines. -/
def KCode.said : KCode → List Exchange
  | .atom (.more (.mark n) _) k => .mark n :: k.said
  | .atom (.more (.require n) _) k => .require n :: k.said
  | _ => []

theorem KCode.Points.app {b : KCode} (hb : b.Points) : ∀ {a : KCode}, a.Points →
    (a.app b).Points ∧ (a.app b).said = a.said ++ b.said
  | .done, _ => ⟨hb, rfl⟩
  | .atom (.more (.mark n) _) _, h =>
    ⟨⟨h.1, (KCode.Points.app hb h.2).1⟩, by
      simp only [KCode.app, KCode.said, (KCode.Points.app hb h.2).2, List.cons_append]⟩
  | .atom (.more (.require n) _) _, h =>
    ⟨⟨h.1, (KCode.Points.app hb h.2).1⟩, by
      simp only [KCode.app, KCode.said, (KCode.Points.app hb h.2).2, List.cons_append]⟩

theorem markLine_eq (ho : Thin.order.on = true) (n : Nat) (k : KCode) :
    ∃ a : KCode, (a.Points ∧ a.said = [.mark n]) ∧ lineOf (.mark n) k = a.app k := by
  have h : (Extra.mark n).on = true := Bool.and_eq_true_iff.mpr ⟨ho, rfl⟩
  rw [lineOf, dif_pos h]
  exact ⟨.atom (.more _ h) .done, ⟨⟨trivial, trivial⟩, rfl⟩, rfl⟩

theorem requireAll_eq (k : KCode) : ∀ ps : List Nat, (ps ≠ [] → Thin.order.on = true) →
    ∃ a : KCode, (a.Points ∧ a.said = ps.map .require) ∧ requireAll ps k = a.app k
  | [], _ => ⟨.done, ⟨trivial, rfl⟩, rfl⟩
  | p :: ps, ho => by
    have ho := ho (List.cons_ne_nil _ _)
    obtain ⟨a, ⟨pa, sa⟩, ha⟩ := requireAll_eq k ps fun _ => ho
    have h : (Extra.require p).on = true := Bool.and_eq_true_iff.mpr ⟨ho, rfl⟩
    refine ⟨.atom (.more _ h) a, ⟨⟨trivial, pa⟩, by simp only [KCode.said, sa, List.map_cons]⟩, ?_⟩
    show lineOf (.require p) (requireAll ps k) = _
    rw [lineOf, dif_pos h, ha]
    rfl

theorem openLines_eq (point : Name → Nat) (k : KCode) : ∀ (n : Nat) (l : List Static), (l ≠ [] → Thin.order.on = true) →
    ∃ a : KCode, (a.Points ∧ a.said = openingFrom point n l) ∧ openLines point n l k = a.app k
  | _, [], _ => ⟨.done, ⟨trivial, rfl⟩, rfl⟩
  | n, s :: l, ho => by
    have ho := ho (List.cons_ne_nil _ _)
    obtain ⟨a, ⟨pa, sa⟩, ha⟩ := openLines_eq point k (n + 1) l fun _ => ho
    obtain ⟨b, ⟨pb, sb⟩, hb⟩ := markLine_eq ho n (openLines point (n + 1) l k)
    obtain ⟨c, ⟨pc, sc⟩, hc⟩ := requireAll_eq (lineOf (.mark n) (openLines point (n + 1) l k)) (s.after.map point)
        fun _ => ho
    have h1 := pa.app pb
    have h2 := h1.1.app pc
    refine ⟨c.app (b.app a), ⟨h2.1, ?_⟩, ?_⟩
    · rw [h2.2, h1.2, sa, sb, sc, List.map_map]
      rfl
    · rw [KCode.app_app, KCode.app_app, ← ha, ← hb]
      exact hc

/-- A program with a static variable has the thin form for the order of start. -/
theorem Prog.statics_on (p : Prog) (h : p.statics ≠ []) : Thin.order.on = true := by
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hs
  have := i.on
  unfold Item.static? at hi
  split at hi
  · rename_i hk _ _
    rw [hk] at this
    exact this
  · cases hi

theorem Prog.points_on (p : Prog) (h : (List.range p.statics.length).map (· + 1) ≠ []) : Thin.order.on = true :=
  p.statics_on fun h' => h (by rw [h']; rfl)

theorem Prog.linesOf_ending (p : Prog) (b : Body) : (p.linesOf b).Ending := ⟨_, rfl⟩

theorem Prog.crewCode_ending (p : Prog) (b : Body) : (p.crewCode b).Ending := by
  obtain ⟨a, _, ha⟩ := requireAll_eq (p.linesOf b) ((List.range p.statics.length).map (· + 1)) p.points_on
  rw [Prog.crewCode, ha]
  exact (p.linesOf_ending b).after a

theorem Prog.code_ending (p : Prog) : p.code.Ending := by
  obtain ⟨a, _, ha⟩ := openLines_eq p.point (p.linesOf p.main) 1 p.statics p.statics_on
  rw [Prog.code, ha]
  exact (p.linesOf_ending _).after a

theorem KCode.app_done : ∀ k : KCode, k.app .done = k
  | .done => rfl
  | .set _ _ k | .atom _ k | .cond _ _ k | .loop _ _ k | .alt _ _ _ k => by rw [KCode.app, KCode.app_done k]

/-- The code of all contexts ends with a `stop`. -/
theorem Prog.whole_ending (p : Prog) : p.whole.Ending := by
  have h : ∀ (l : List Body) (k : KCode), k.Ending → (k.app ((l.map p.crewCode).foldr KCode.app .done)).Ending := by
    intro l
    induction l with
    | nil => intro k h; rw [List.map_nil, List.foldr_nil, KCode.app_done]; exact h
    | cons b l ih =>
      intro k _
      exact KCode.Ending.after (ih _ (p.crewCode_ending b)) k
  exact h _ _ p.code_ending

theorem KCode.Ending.lines_ne {k : KCode} (h : k.Ending) : 0 < k.lines.length := by
  obtain ⟨b, rfl⟩ := h
  rw [KCode.whole, lines_append, List.length_append]
  exact Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_add_left 1 _)

/-- The number of lines of the code of all contexts. -/
theorem Prog.whole_length (p : Prog) :
    p.whole.lines.length = p.code.lines.length + (p.crew.map fun b => (p.crewCode b).lines.length).sum := by
  rw [Prog.whole, lines_append, List.length_append]
  congr 1
  induction p.crew with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, List.foldr_cons, lines_append, List.length_append, ih, List.map_cons,
        List.sum_cons]

theorem linesFrom_length : ∀ (ns : List Nat) (l : Nat), (linesFrom l ns).length = ns.length
  | [], _ => rfl
  | n :: ns, l => congrArg (· + 1) (linesFrom_length ns (l + n))

theorem mem_linesFrom {e : Nat} : ∀ {ns : List Nat} {l : Nat}, (∀ n ∈ ns, 0 < n) → e ∈ linesFrom l ns →
    l ≤ e ∧ e < l + ns.sum
  | n :: ns, l, hn, h => by
    have h1 := hn n List.mem_cons_self
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := mem_linesFrom (fun m hm => hn m (List.mem_cons_of_mem _ hm)) h
      omega

theorem nodup_linesFrom : ∀ (ns : List Nat) (l : Nat), (∀ n ∈ ns, 0 < n) → (linesFrom l ns).Nodup
  | [], _, _ => List.nodup_nil
  | n :: ns, l, hn => by
    have hn' : ∀ m ∈ ns, 0 < m := fun m hm => hn m (List.mem_cons_of_mem _ hm)
    refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_linesFrom ns (l + n) hn'⟩
    have := mem_linesFrom hn' h
    have := hn n List.mem_cons_self
    omega

/-- The length of the header does not depend on the lines it names. -/
theorem Prog.headAt_length (p : Prog) (l l' : Nat) : (p.headAt l).length = (p.headAt l').length := by
  simp only [Prog.headAt, headerWith, List.length_append, crewLines_length, Prog.entries, linesFrom_length]

theorem Prog.crew_pos (p : Prog) : ∀ n ∈ p.crew.map (fun b => (p.crewCode b).lines.length), 0 < n := by
  intro n hn
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hn
  exact (p.crewCode_ending b).lines_ne

/-- The lines the header names. -/
abbrev Prog.starts (p : Prog) : List Nat := p.entries (p.headAt 0).length

/-- The code of each started context begins behind the header and before the end of the text. -/
theorem Prog.starts_in (p : Prog) : ∀ e ∈ p.starts, p.headLines.length ≤ e ∧
    e < p.headLines.length + p.whole.lines.length := by
  intro e he
  have h := mem_linesFrom p.crew_pos he
  rw [Prog.headLines, p.headAt_length _ 0, p.whole_length]
  omega

theorem Prog.starts_length (p : Prog) : p.starts.length = p.crew.length := by
  rw [Prog.starts, Prog.entries, linesFrom_length, List.length_map]

end Gabbro.Core.Lang.M0a
