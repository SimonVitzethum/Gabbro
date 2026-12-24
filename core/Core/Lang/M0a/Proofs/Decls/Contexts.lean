module

public import Core.Lang.M0a.Proofs.Decls.Rows
public import Core.Lang.M0a.Proofs.Decls.Whole

/-
  The contexts of a program, each with its body and its code: context `0`, which runs the entry, and those it starts,
  after the parties. The code of each lies in the text as one piece, and the context begins at its first instruction.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The address of the line at which the lines of a part begin. -/
theorem addrOfText_mid {h : List HLine} (hh : h ≠ []) (a b : KCode) :
    addrOfText (coreText h (a.app b)) (h.length + a.lines.length) = h.length + a.size := by
  generalize ht : coreText h (a.app b) = text
  have hf : lineForms text = (h.map (fun _ => LineForm.bad) ++ a.forms) ++ b.forms := by
    rw [← ht, lineForms_core hh, List.append_assoc]
    congr 1
    show (a.app b).forms = _
    rw [KCode.forms, lines_append, List.map_append]
    rfl
  have h1 := addrIn_at text hf (n := h.length + a.lines.length) (by
    rw [List.length_append, List.length_map, KCode.forms, List.length_map])
  rw [List.map_append, List.sum_append, sum_bad, sum_sizes] at h1
  exact h1

variable {p : Prog}

/-- The contexts of a program. -/
def Prog.contexts (p : Prog) : List Ctx := 0 :: (List.range p.crew.length).map (p.firstStarted + ·)

/-- The body a context runs. -/
def Prog.bodyOf (p : Prog) (c : Ctx) : Body := if c = 0 then p.main else (p.crew[c - p.firstStarted]?).getD .done

theorem Prog.Lockless.body (hl : p.Lockless) (c : Ctx) : (p.bodyOf c).NoLock p.number := by
  refine ⟨?_, p.number_bare hl.locks⟩
  unfold Prog.bodyOf
  split
  · exact hl.entry
  · cases h : p.crew[c - p.firstStarted]? with
    | none => rfl
    | some b => exact hl.crew b (List.mem_of_getElem? h)

/-- The code of a context. -/
def Prog.codeOf (p : Prog) (c : Ctx) : KCode := if c = 0 then p.code else p.crewCode (p.bodyOf c)

/-- The words a context may take. -/
def Prog.roomAt (p : Prog) (c : Ctx) : Nat := if c = 0 then p.memory - p.crewRoom else p.roomOf (p.bodyOf c)

/-- The locks whose places a context has, with their numbers. -/
def Prog.heldAt (p : Prog) (c : Ctx) : List (LockDecl × Nat) := if c = 0 then p.latches else p.heldBy (p.bodyOf c)

/-- The numbers of the names of a program, as a context needs them. -/
def Prog.numberAt (p : Prog) (c : Ctx) : Numbers := if c = 0 then p.number else p.crewNumber (p.bodyOf c)

/-- The declarations as the statements of a context need them. -/
def Prog.declsAt (p : Prog) (c : Ctx) : Decls := p.declsOf (p.heldAt c) (p.roomAt c)

theorem Prog.mem_contexts {c : Ctx} :
    c ∈ p.contexts ↔ c = 0 ∨ ∃ i b, p.crew[i]? = some b ∧ c = p.firstStarted + i := by
  rw [Prog.contexts, List.mem_cons, List.mem_map]
  refine or_congr Iff.rfl ⟨fun ⟨i, hi, h⟩ => ?_, fun ⟨i, b, hb, h⟩ => ?_⟩
  · exact ⟨i, _, List.getElem?_eq_getElem (List.mem_range.mp hi), h.symm⟩
  · exact ⟨i, List.mem_range.mpr (List.getElem?_eq_some_iff.mp hb).1, h.symm⟩

theorem Prog.started_ne (p : Prog) (i : Nat) : p.firstStarted + i ≠ 0 := by
  rw [Prog.firstStarted]
  omega

theorem Prog.bodyOf_zero (p : Prog) : p.bodyOf 0 = p.main := if_pos rfl

theorem Prog.codeOf_zero (p : Prog) : p.codeOf 0 = p.code := if_pos rfl

theorem Prog.bodyOf_started {i : Nat} {b : Body} (h : p.crew[i]? = some b) : p.bodyOf (p.firstStarted + i) = b := by
  rw [Prog.bodyOf, if_neg (p.started_ne i), Nat.add_sub_cancel_left, h]
  rfl

theorem Prog.codeOf_started {i : Nat} {b : Body} (h : p.crew[i]? = some b) :
    p.codeOf (p.firstStarted + i) = p.crewCode b := by
  rw [Prog.codeOf, if_neg (p.started_ne i), p.bodyOf_started h]

theorem Prog.declsAt_zero (p : Prog) : p.declsAt 0 = p.decls := by
  rw [Prog.declsAt, Prog.roomAt, Prog.heldAt, if_pos rfl, if_pos rfl]
  rfl

theorem Prog.declsAt_started {i : Nat} {b : Body} (h : p.crew[i]? = some b) :
    p.declsAt (p.firstStarted + i) = p.declsOf (p.heldBy b) (p.roomOf b) := by
  rw [Prog.declsAt, Prog.roomAt, Prog.heldAt, if_neg (p.started_ne i), if_neg (p.started_ne i), p.bodyOf_started h]

theorem Prog.numberAt_zero (p : Prog) : p.numberAt 0 = p.number := if_pos rfl

theorem Prog.numberAt_started {i : Nat} {b : Body} (h : p.crew[i]? = some b) :
    p.numberAt (p.firstStarted + i) = p.crewNumber b := by
  rw [Prog.numberAt, if_neg (p.started_ne i), p.bodyOf_started h]

theorem Prog.numberAt_none (h : p.locks = []) (c : Ctx) : p.numberAt c = p.number := by
  rw [Prog.numberAt]
  split
  · rfl
  · exact p.crewNumber_none h _

theorem sum_add {α : Type} (f g : α → Nat) : ∀ l : List α, (l.map fun a =>
    f a + g a).sum = (l.map f).sum + (l.map g).sum
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons, sum_add f g l]
    omega

theorem sum_offset {f : Ctx → Nat} {h : Body → Nat} (n : Nat) : ∀ (l : List Body), (∀ i b, l[i]? = some b → f (n + i)
    = h b) →
    (((List.range l.length).map (n + ·)).map f).sum = (l.map h).sum := by
  intro l
  induction l generalizing n with
  | nil => exact fun _ => rfl
  | cons b l ih =>
    intro hf
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_cons, List.sum_cons, List.map_cons,
        List.sum_cons,
      hf 0 b rfl, ← ih (n + 1) fun i b' hb => by
        rw [Nat.add_assoc, Nat.add_comm 1 i]
        exact hf (i + 1) b' hb]
    simp only [List.map_map]
    refine congrArg (h b + ·) (congrArg List.sum (List.map_congr_left fun i _ => congrArg f ?_))
    show n + (i + 1) = n + 1 + i
    omega

/-- The words context `c` keeps its registers in. -/
def Prog.frameAt (p : Prog) (c : Ctx) : Nat := if c = 0 then p.frame else workerWords

theorem sum_same (n : Nat) (l : List α) : (l.map fun _ => n).sum = n * l.length := by
  induction l with
  | nil => rfl
  | cons _ l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.mul_succ]
    omega

/-- The words of all contexts, with those each keeps its registers in. -/
theorem Prog.sum_contexts (p : Prog) : (p.contexts.map fun c => p.roomAt c + p.frameAt c).sum =
    p.memory - p.crewRoom + p.frame + (p.crewRoom + workerWords * p.crew.length) := by
  rw [Prog.contexts, List.map_cons, List.sum_cons, sum_offset (h := fun b => p.roomOf b + workerWords) _ _
    fun i b hb => by rw [Prog.roomAt, Prog.frameAt, if_neg (p.started_ne i), if_neg (p.started_ne i),
      p.bodyOf_started hb], sum_add (g := fun _ => workerWords), sum_same]
  rfl

theorem Prog.zero_context (p : Prog) : 0 ∈ p.contexts := List.mem_cons_self

theorem Prog.nodup_contexts (p : Prog) : p.contexts.Nodup := by
  refine List.nodup_cons.mpr ⟨fun h => ?_, ?_⟩
  · obtain ⟨i, _, h⟩ := List.mem_map.mp h
    exact p.started_ne i h
  · exact List.Pairwise.map _ (fun _ _ h he => h (Nat.add_left_cancel he)) List.nodup_range

/-- What the first lines of a context do: context `0` initialises the static variables, and each other relies on all of
    them. -/
def Prog.preface (p : Prog) (c : Ctx) : List Exchange :=
  if c = 0 then p.opening else ((List.range p.statics.length).map (· + 1)).map .require

/-- The exchange is for the order of start alone. -/
def Exchange.OfOrder : Exchange → Prop
  | .mark _ | .require _ => True
  | _ => False

theorem openingFrom_order (point : Name → Nat) : ∀ (l : List Static) (n : Nat), ∀ x ∈ openingFrom point n l, x.OfOrder
  | [], _, _, h => by cases h
  | s :: l, n, x, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      trivial
    · rcases List.mem_cons.mp h with rfl | h
      · trivial
      · exact openingFrom_order point l _ x h

theorem Prog.preface_order (p : Prog) (c : Ctx) : ∀ x ∈ p.preface c, x.OfOrder := by
  rw [Prog.preface]
  split
  · exact openingFrom_order _ _ _
  · intro x h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    trivial

/-- The first lines of a context. -/
def Prog.leadOf (p : Prog) (c : Ctx) : KCode := if c = 0 then p.mainLead else p.crewLead (p.bodyOf c)

/-- A program without a lock begins with its entry. -/
theorem Prog.runs_none (h : p.locks = []) {num : Numbers} {tr : List Exchange} {o : Outcome} : p.Runs num tr o ↔
    (o = .cut [] ∧ tr <+: p.opening) ∨ ∃ tr', tr = p.opening ++ tr' ∧ Run num [] p.main tr' o := by
  refine or_congr Iff.rfl (exists_congr fun t => and_congr Iff.rfl ?_)
  rw [Prog.Begun, p.places_none h]
  constructor
  · rintro (⟨h, h'⟩ | ⟨_, _, rfl, h, h'⟩)
    · cases h'
      exact h.elim
    · cases h
      exact h'
  · exact fun h => .inr ⟨[], t, rfl, .over [], h⟩

/-- The code of a context: its first lines, then the lines of its body. -/
theorem Prog.codeOf_eq (p : Prog) (c : Ctx) :
    p.codeOf c = (p.leadOf c).app (p.linesOf (p.numberAt c) (p.bodyOf c)) := by
  by_cases hc : c = 0
  · subst hc
    rw [p.codeOf_zero, p.bodyOf_zero, p.numberAt_zero, Prog.leadOf, if_pos rfl, p.code_lead]
  · rw [Prog.codeOf, if_neg hc, Prog.leadOf, if_neg hc, Prog.numberAt, if_neg hc, p.crewCode_lead]

/-- In a program without a lock the first lines of a context are for the order alone. -/
theorem Prog.lead_points (h : p.locks = []) (c : Ctx) : (p.leadOf c).Points ∧ (p.leadOf c).said = p.preface c := by
  rw [Prog.leadOf, Prog.preface]
  split
  · obtain ⟨a, ha, he⟩ := openLines_eq p.point .done 1 p.statics p.statics_on
    rw [KCode.app_done] at he
    rw [Prog.mainLead, p.places_none h, show placeAll _ [] [] KCode.done = .done from rfl, he]
    exact ha
  · obtain ⟨a, ha, he⟩ := requireAll_eq .done ((List.range p.statics.length).map (· + 1)) p.points_on
    rw [KCode.app_done] at he
    rw [Prog.crewLead, p.gifts_none h]
    show (requireAll _ _).Points ∧ (requireAll _ _).said = _
    rw [he]
    exact ha

/-- The code of a context of a program without a lock. -/
theorem Prog.codeOf_none (h : p.locks = []) (c : Ctx) : ∃ a : KCode, (a.Points ∧ a.said = p.preface c) ∧
    p.codeOf c = a.app (p.linesOf p.number (p.bodyOf c)) :=
  ⟨_, p.lead_points h c, by rw [p.codeOf_eq, p.numberAt_none h]⟩

/-- The trees of the list, one after the other. -/
def chain (ks : List KCode) : KCode := ks.foldr KCode.app .done

theorem chain_size : ∀ ks : List KCode, (chain ks).size = (ks.map KCode.size).sum
  | [] => rfl
  | k :: ks => by
    rw [show chain (k :: ks) = k.app (chain ks) from rfl, size_app, chain_size ks]
    rfl

/-- A piece of a list of trees after `k`, with the lines the chain begin at. -/
theorem piece_at {f : Body → KCode} : ∀ {l : List Body} {i : Nat} {b : Body} (k : KCode) (n : Nat), l[i]? = some b →
    ∃ m : KCode, k.app (chain (l.map f)) = (k.app (chain ((l.take i).map f))).app ((f b).app m) ∧
      (linesFrom (n + k.lines.length) (l.map fun b => (f b).lines.length))[i]? =
        some (n + (k.app (chain ((l.take i).map f))).lines.length)
  | b' :: l, 0, b, k, n, h => by
    cases h
    rw [List.take_zero, List.map_nil, show chain [] = .done from rfl, KCode.app_done]
    exact ⟨chain (l.map f), rfl, rfl⟩
  | b' :: l, i + 1, b, k, n, h => by
    obtain ⟨m, h1, h2⟩ := piece_at (f := f) (k.app (f b')) n (l := l) (i := i) h
    have h3 : k.app (chain (((b' :: l).take (i + 1)).map f)) = (k.app (f b')).app (chain ((l.take i).map f)) := by
      rw [KCode.app_app]
      rfl
    rw [h3]
    refine ⟨m, ?_, ?_⟩
    · rw [← h1, KCode.app_app]
      rfl
    · rw [← h2, lines_append, List.length_append, ← Nat.add_assoc]
      rfl

/-- The text holds the code of the contexts, one after the other. -/
theorem Prog.whole_eq (p : Prog) : p.whole = chain (p.contexts.map p.codeOf) := by
  have h : ∀ (n : Nat) (l : List Body), (∀ i b, l[i]? = some b → p.codeOf (n + i) = p.crewCode b) →
      ((List.range l.length).map (n + ·)).map p.codeOf = l.map p.crewCode := fun n l hl => by
    rw [List.map_map]
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map, List.getElem?_map]
    cases hi : l[i]? with
    | none =>
      rw [List.getElem?_eq_none (by rw [List.length_range]; exact List.getElem?_eq_none_iff.mp hi)]
      rfl
    | some b =>
      rw [List.getElem?_range (List.getElem?_eq_some_iff.mp hi).1]
      exact congrArg some (hl i b hi)
  rw [Prog.contexts, List.map_cons, p.codeOf_zero, h _ _ fun i b hb => p.codeOf_started hb]
  rfl

/-- The lines before the code of the `i`-th context the entry starts. -/
def Prog.before (p : Prog) (i : Nat) : KCode := p.code.app (chain ((p.crew.take i).map p.crewCode))

/-- The code of a started context lies behind some lines; the header names the line after them. -/
theorem Prog.crew_at {i : Nat} {b : Body} (h : p.crew[i]? = some b) : ∃ m : KCode,
    p.whole = (p.before i).app ((p.crewCode b).app m) ∧
    p.starts[i]? = some (p.headLines.length + (p.before i).lines.length) := by
  obtain ⟨m, h1, h2⟩ := piece_at (f := p.crewCode) p.code p.headLines.length h
  refine ⟨m, h1, ?_⟩
  rw [Prog.starts, Prog.entries, p.headAt_length 0 (p.headAt 0).length]
  exact h2

/-- The entry of each context the header names, and the code there. -/
theorem Prog.entry_line {c l : Nat} (h : (c, l) ∈ entriesOfText p.text) : ∃ i b, p.crew[i]? = some b ∧
    c = p.firstStarted + i ∧ p.starts[i]? = some l := by
  obtain ⟨f, hf, he⟩ := List.mem_map.mp h
  obtain ⟨d, hd, hc⟩ := List.mem_filterMap.mp hf
  rw [show p.text = coreText (headerWith _ _ _ _ _) p.whole from rfl, declLines_core] at hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  have hs := shape_with hx
  generalize x.toDecl = d at hs hc
  cases d with
  | entry c' l' n =>
    cases hc
    cases he
    obtain ⟨_, h1, h2⟩ := hs
    have h3 := (List.getElem?_eq_some_iff.mp h2).1
    rw [p.starts_length] at h3
    refine ⟨_, _, List.getElem?_eq_getElem h3, ?_, h2⟩
    rw [Prog.firstStarted]
    omega
  | _ => cases hc

theorem headLines_ne : p.headLines ≠ [] := headerWith_ne

theorem Prog.started_address {i l : Nat} (h : p.starts[i]? = some l) {a b : KCode} (hw : p.whole = a.app b)
    (hl : p.starts[i]? = some (p.headLines.length + a.lines.length))
        : addrOfText p.text l = p.headLines.length + a.size := by
  cases h.symm.trans hl
  rw [show p.text = coreText p.headLines p.whole from rfl, hw]
  exact addrOfText_mid headLines_ne a b

theorem app_ne {α} {a b : List α} (h : a ++ b ≠ []) : a ≠ [] ∨ b ≠ [] := by
  cases a with
  | nil => exact .inr h
  | cons => exact .inl (List.cons_ne_nil _ _)

/-- Only a stage with contexts has a program that starts one. -/
theorem Body.started_on (b : Body) : b.started ≠ [] → Thin.contexts.on = true := by
  induction b with
  | done | ret => exact fun h => absurd rfl h
  | letNum _ _ _ _ _ ih | letLoad _ _ _ _ _ ih | store _ _ _ _ ih | free _ _ ih | setNum _ _ _ ih | setLoad _ _ _ _ ih
  | assert _ _ ih | send _ _ _ ih | ask _ _ _ _ ih => exact ih
  | alloc _ _ _ _ _ ih ih' | poll _ _ _ _ _ _ ih ih' | ite _ _ _ ih ih' | loop _ _ _ _ _ ih ih' =>
    exact fun h => (app_ne h).elim ih ih'
  | alt _ _ _ _ ih ih' ih'' => exact fun h => (app_ne h).elim (fun h => (app_ne h).elim ih ih') ih''
  | more f on _ _ _ _ _ ih ih' ih'' =>
    refine fun h => (app_ne h).elim (fun h => (app_ne h).elim (fun h => (app_ne h).elim (fun h => ?_) ih) ih') ih''
    split at h
    · exact (by assumption : Form.on .start = true)
    · exact absurd rfl h

/-- In a text whose families have one context each, every context stands for itself. -/
theorem headOfText_ones {t : String} (h : ∀ f ∈ familiesOfText t, f.2.2 = 1) (c : Ctx) : headOfText t c = c := by
  rw [headOfText]
  cases hf : (familiesOfText t).find? fun f => decide (f.1 ≤ c ∧ c < f.1 + f.2.2) with
  | none => rfl
  | some f =>
    have h1 : f.1 ≤ c ∧ c < f.1 + f.2.2 := by
      simpa only [decide_eq_true_eq] using List.find?_some hf
    rw [h f (List.mem_of_find?_eq_some hf)] at h1
    exact Nat.le_antisymm h1.1 (Nat.le_of_lt_succ h1.2)

/-- Each family of the text of a program has one context. -/
theorem Prog.families_one : ∀ f ∈ familiesOfText p.text, f.2.2 = 1 := by
  intro f hf
  obtain ⟨d, hd, hc⟩ := List.mem_filterMap.mp hf
  rw [show p.text = coreText (headerWith _ _ _ _ _) p.whole from rfl, declLines_core] at hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  have hs := shape_with hx
  generalize x.toDecl = d at hs hc
  cases d with
  | entry c' l' n => cases hc; exact hs.1
  | _ => cases hc

theorem Prog.head_self (p : Prog) (c : Ctx) : headOfText p.text c = c := headOfText_ones p.families_one c

/-- The entry a text without a line for the context gives it: its first instruction. -/
theorem entry_none {t : String} {c : Ctx} (h : (entriesOfText t).find? (fun e => e.1 == headOfText t c) = none) :
    (elaborateText t).entry c = addrOfText t (headerLen t) := by
  show addrOfText t _ = _
  rw [h]
  rfl

theorem entry_some {t : String} {c : Ctx} {e : Nat × Nat}
    (h : (entriesOfText t).find? (fun e => e.1 == headOfText t c) = some e) :
    (elaborateText t).entry c = addrOfText t e.2 := by
  show addrOfText t _ = _
  rw [h]
  rfl

theorem mem_entries {t : String} {c l n : Nat} (h : DeclLine.entry c l n ∈ declLines t) : (c, l) ∈ entriesOfText t :=
  List.mem_map.mpr ⟨(c, l, n), List.mem_filterMap.mpr ⟨_, h, rfl⟩, rfl⟩

/-- A context the entry starts begins at the first instruction of its code. -/
theorem Prog.entry_crew {i : Nat} {b : Body} (hb : p.crew[i]? = some b) :
    (elaborateText p.text).entry (p.firstStarted + i) = p.headLines.length + (p.before i).size := by
  cases hf : (entriesOfText p.text).find? (fun e => e.1 == p.firstStarted + i) with
  | none =>
    exfalso
    obtain ⟨m, _, hl⟩ := p.crew_at hb
    have hon : Thin.contexts.on = true := Body.started_on p.body fun h => by
      rw [Prog.crew, h] at hb
      cases hb
    have h1 := crewLines_entry hon (links := (List.range (p.links.map fun l =>
        p.partyNumber l.party).length).map (· + 1))
      (questions := p.questionNumbers) (c := p.parties.length + 1) hl
    have h2 : DeclLine.entry (p.firstStarted + i) (p.headLines.length + (p.before i).lines.length) ∈
        declLines p.text := by
      rw [show p.text = coreText (headerWith _ _ _ _ _) p.whole from rfl, declLines_core, headerWith, List.map_append]
      exact List.mem_append_right _ h1
    exact List.find?_eq_none.mp hf _ (mem_entries h2) (beq_self_eq_true _)
  | some e =>
    obtain ⟨c', l⟩ := e
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    obtain ⟨i', b', hb', rfl, hl⟩ := p.entry_line h1
    obtain rfl : i' = i := Nat.add_left_cancel (beq_iff_eq.mp h2)
    obtain ⟨m, hw, hl'⟩ := p.crew_at hb
    rw [entry_some (by rw [p.head_self]; exact hf)]
    exact Prog.started_address hl hw hl'

/-- A context the header does not name begins at the first instruction, as context `0` does. -/
theorem Prog.entry_other {c : Ctx} (hc : c = 0 ∨ c ∉ p.contexts)
    : (elaborateText p.text).entry c = p.headLines.length := by
  cases hf : (entriesOfText p.text).find? (fun e => e.1 == c) with
  | none =>
    rw [entry_none (by rw [p.head_self]; exact hf), Prog.text, headerLen_core headLines_ne]
    exact addrOfText_core headLines_ne _
  | some e =>
    exfalso
    obtain ⟨c', l⟩ := e
    have h2 := List.find?_some hf
    obtain rfl : c' = c := beq_iff_eq.mp h2
    obtain ⟨i, b, hb, rfl, _⟩ := p.entry_line (List.mem_of_find?_eq_some hf)
    exact hc.elim (p.started_ne i) fun h => h (p.mem_contexts.mpr (.inr ⟨i, b, hb, rfl⟩))

/-- What stands before the lines of context `c`. -/
def Prog.front (p : Prog) (c : Ctx) : KCode := if c = 0 then .done else p.before (c - p.firstStarted)

/-- The entry of a context is the first of its lines. -/
theorem Prog.entry_at {c : Ctx} (hc : c ∈ p.contexts) : ∃ m : KCode, p.whole = (p.front c).app ((p.codeOf c).app m) ∧
    (elaborateText p.text).entry c = p.headLines.length + (p.front c).size := by
  rcases p.mem_contexts.mp hc with rfl | ⟨i, b, hb, rfl⟩
  · exact ⟨chain (p.crew.map p.crewCode), by rw [p.codeOf_zero]; rfl, p.entry_other (.inl rfl)⟩
  · obtain ⟨m, hw, _⟩ := p.crew_at hb
    rw [Prog.front, if_neg (p.started_ne i), Nat.add_sub_cancel_left]
    exact ⟨m, by rw [p.codeOf_started hb]; exact hw, p.entry_crew hb⟩

theorem KCode.Ending.pos {k : KCode} (h : k.Ending) : 0 < k.size := by
  obtain ⟨b, rfl⟩ := h
  rw [KCode.whole, size_app]
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_left _ _)

/-- At the first instruction of a context there is one. -/
theorem Prog.entry_instr {c l : Nat} (h : (c, l) ∈ entriesOfText p.text) :
    ((elaborateText p.text).instr (addrOfText p.text l)).isSome := by
  obtain ⟨i, b, hb, _, hl⟩ := p.entry_line h
  obtain ⟨m, hw, hl'⟩ := p.crew_at hb
  rw [Prog.started_address hl hw hl', Prog.text, instr_core headLines_ne,
      if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _)),
    Nat.add_sub_cancel_left, Option.isSome_map, List.getElem?_eq_getElem]
  · rfl
  · have h1 := (p.crewCode_ending b).pos
    rw [length_instrs_code, hw, size_app, size_app]
    omega

end Gabbro.Core.Lang.M0a
