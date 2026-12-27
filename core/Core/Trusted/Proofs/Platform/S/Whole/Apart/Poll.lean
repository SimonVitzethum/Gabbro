module

public import Core.Trusted.Proofs.Platform.S.Whole.Told
import all Core.Trusted.Proofs.Platform.S.Satisfiable.SatisfiableSteps

/-
  Determinism on S under other readings of what a context is told, shows and ends by, and a text that polls a word of
  its party: read without the places of its inputs, the leg is false of it.
-/

@[expose] public section

namespace Gabbro.Core.S.Apart

/-- The leg `Deterministic` in the first start of two runs under one host and one processor, for another reading of
    what a context is told (`told`), of what it shows (`does`) and of an end behind which nothing follows (`ends`). -/
def DeterministicAs {α β : Type} (told : STrace → STrace → Nat → List α) (does : STrace → STrace → Nat → List β)
    (ends : STrace → Nat → Prop) (img : SImage) (os : Os) (hw : SHw) : Prop :=
  ∀ tr₁ tr₂, RunsWithin img os hw tr₁ → RunsWithin img os hw tr₂ →
    (∀ c, told tr₁ tr₂ c <+: told tr₂ tr₂ c ∨ told tr₂ tr₂ c <+: told tr₁ tr₂ c) →
    ∀ c, (does tr₁ tr₂ c <+: does tr₂ tr₂ c ∨ does tr₂ tr₂ c <+: does tr₁ tr₂ c) ∧
      (ends tr₁ c → does tr₂ tr₂ c <+: does tr₁ tr₂ c)

/-- What context `c` is told, without the steps that tell nothing. -/
noncomputable def toldBare (img : SImage) (tr tr' : STrace) (c : Nat) : List (Nat × List Nat × Nat × List Pending) :=
  (List.range tr.length).filterMap (inputIn img tr tr' c 0)

/-- Opens the page at `0` to party `1` (call 6), then loads its first word. -/
def pollImg : SImage :=
  { witImg with
    code := fun a => match a with
      | 0 => some .syscall
      | 1 => some (.load .rax ⟨.rbx, 0⟩)
      | _ => none
    ann := fun _ => none
    io := genericContract.io, loaded := [(0, 4096)]
    decl := { witImg.decl with
      ctxOf := fun e => if e = (0, 0) then some 0 else none
      outside := fun c => c == 1, faults := none, deterministic := true, locks := [] } }

/-- What the registers hold at the start: the call that opens the window. -/
def pollReg : GReg → Nat
  | .rax => 6
  | .rdi => 1
  | .rdx => 4096
  | .r10 => 1
  | _ => 0

def pollOs : Os := { genericOs with startRegs := pollReg, loaded := [(0, 4096)] }

/-- Every row the goal forces holds, the row of the party among them. -/
def quietHw : SHw :=
  { shwZero with bufLimit := some 7, faults := false, cpuFaults := false, imageIntact := true,
                 noUndeclaredAccess := true, residentPrivate := true, noPhysicalObservation := true, noRestore := true,
                 stableHw := true, noPartialReset := true, confined := fun c => c == 1 }

def s0 : SState := SState.start pollOs
def t0 : Thread := Thread.start pollReg ⟨false, false, false, false, false, false⟩
def s1 : SState := callState pollOs quietHw s0 0 t0 0 []
def s2 : SState := ⟨s1.threads, setByte s1.mem 0 1, s1.durable,
  (none, 0 / 8 * 8, read64 s1.mem (0 / 8 * 8), []) :: s1.stale, s1.starts, s1.quot, s1.flushing, s1.mapped, s1.offer,
  s1.hist, s1.stopping, s1.aliases⟩

def e0 : SEv := .call 0 6 t0.args 0 []

/-- The load comes first. -/
def before : STrace := [(s0, e0), (s1, .exec 0 1)]

/-- The write comes first. -/
def after : STrace := [(s0, e0), (s1, .outside 1 0 1), (s2, .exec 0 1)]

def t1 : Thread := { ((({ t0 with reg := fun q => word (t0.reg q) } : Thread).set .rax 0).set .rcx
  (quietHw.retAddr 1)).set .r11 (quietHw.rflags t0.flags) |>.next with buf := [], done := false, blocked := false }

theorem opens : SStep pollImg.code pollOs quietHw s0 e0 s1 :=
  .call (t := t0) rfl rfl rfl nofun nofun (fun _ _ => Nat.zero_le _) nofun (Nat.two_pow_pos 64) nofun ⟨rfl, rfl⟩
    nofun nofun

theorem loads {s : SState} (h : s.threads 0 = some t1) (h1 : s.stopping = []) :
    ∃ s', SStep pollImg.code pollOs quietHw s (.exec 0 1) s' :=
  ⟨_, .exec (i := .load .rax ⟨.rbx, 0⟩) h rfl rfl rfl rfl (.load ..) (fun _ _ => Nat.zero_le _) nofun nofun
    (by rw [h1]; exact List.not_mem_nil)⟩

theorem bound_none {α β γ : Type} (o : Option α) (g : α → β → γ) :
    (o.bind fun t => (none : Option β).map (g t)) = none := by cases o <;> rfl

/-- An image without marks shows no marked operation. -/
theorem no_op {img : SImage} (h : ∀ a, img.ann a = none) (tr : STrace) (i : Nat) : tr.op img i = none := by
  unfold STrace.op
  rcases tr[i]? with _ | ⟨s, e⟩
  · rfl
  · cases e <;> first | rfl | (simp only [h]; first | rfl | exact bound_none _ _)

theorem no_own {img : SImage} (h : ∀ a, img.ann a = none) (hl : img.decl.locks = []) {tr : STrace} {i a : Nat} :
    ¬ OwnWord img tr i a := by
  rintro (⟨_, _, _, _, _, _, g, _⟩ | ⟨_, g, _⟩)
  · rw [no_op h] at g; cases g
  · rw [hl] at g; cases g

theorem keep_some {α β : Type} {f : α → Option β} {a : α} {l : List α} {b : β} {r : List β} (h : f a = some b)
    (h' : l.filterMap f = r) : (a :: l).filterMap f = b :: r := (List.filterMap_cons_some h).trans (congrArg _ h')

theorem keep_none {α β : Type} {f : α → Option β} {a : α} {l : List α} {r : List β} (h : f a = none)
    (h' : l.filterMap f = r) : (a :: l).filterMap f = r := (List.filterMap_cons_none h).trans h'

/-- What the steps `l` tell the context `c` in the first start. -/
noncomputable def toldAt (img : SImage) (tr tr' : STrace) (c : Nat) (l : List Nat) :
    List (Option (Nat × List Nat × Nat × List Pending)) :=
  l.filterMap fun i => match inputIn img tr tr' c 0 i with
    | some v => some (some v)
    | none => (recordIn img tr tr' c 0 i).map fun _ => none

section told

variable {img : SImage} {tr tr' : STrace} {c i : Nat} {l : List Nat}
  {r : List (Option (Nat × List Nat × Nat × List Pending))}

theorem tells {v} (h : inputIn img tr tr' c 0 i = some v) (h' : toldAt img tr tr' c l = r) :
    toldAt img tr tr' c (i :: l) = some v :: r := keep_some (told_some h) h'

theorem blanks {v} (h : inputIn img tr tr' c 0 i = none) (h1 : recordIn img tr tr' c 0 i = some v)
    (h' : toldAt img tr tr' c l = r) : toldAt img tr tr' c (i :: l) = none :: r := keep_some (told_blank h h1) h'

theorem skips (h : inputIn img tr tr' c 0 i = none) (h1 : recordIn img tr tr' c 0 i = none)
    (h' : toldAt img tr tr' c l = r) : toldAt img tr tr' c (i :: l) = r := keep_none (told_none h h1) h'

end told

theorem before_out : ∀ x, ¬ before.ByteFromOutside pollImg 1 x := by
  rintro x (⟨h, _⟩ | ⟨m, s, e, _, hm, he, h, _⟩)
  · exact Nat.lt_irrefl 0 h
  · match m, hm with
    | 0, _ => cases he; rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

theorem after_out : after.ByteFromOutside pollImg 2 0 :=
  .inr ⟨1, s1, .outside 1 0 1, Nat.zero_le _, Nat.one_lt_two, rfl, .inr ⟨1, 1, rfl⟩,
    fun _ h h' => absurd (Nat.lt_of_lt_of_le h' h) (Nat.lt_irrefl _)⟩

theorem plain_call : ¬ ((pollImg.io.input 6 t0.args).isNone = true ∧ pollImg.io.mapsKind 6 t0.args) := by
  rintro ⟨_, h | h⟩ <;> cases h

/-- What the call that opens the window tells. -/
theorem open_told {tr' tr : STrace} (h : tr[0]? = some (s0, e0)) :
    inputIn pollImg tr tr' 0 0 0 = some (0, [], 0, []) := by
  unfold inputIn
  rw [h]
  exact (if_pos rfl).trans ((if_pos rfl).trans (congrArg (fun v => some (0, [], v, []))
    ((if_neg nofun).trans (if_neg plain_call))))

theorem told_before (tr' : STrace) : toldBare pollImg before tr' 0 = [(0, [], 0, [])] := by
  unfold toldBare
  show List.filterMap _ [0, 1] = _
  exact keep_some (open_told rfl) (keep_none
    ((if_pos rfl).trans (if_neg fun h => h.2.elim fun x h => before_out x h.2.2.2)) rfl)

theorem told_after (tr' : STrace) : ∃ a, toldBare pollImg after tr' 0 = [(0, [], 0, []), a] := by
  unfold toldBare
  show ∃ a, List.filterMap _ [0, 1, 2] = _
  exact ⟨_, keep_some (open_told rfl) (keep_none rfl (keep_some ((if_pos rfl).trans (if_pos
    ⟨rfl, 0, Nat.zero_le _, Nat.zero_lt_succ _, fun p h => (nomatch (show p ∈ ([] : List Pending) from h)),
      after_out⟩)) rfl))⟩

theorem does_before (tr' : STrace) : ∃ a b, behaviourIn pollImg before tr' 0 0 = [a, b] ∧ b.2.2.2.1 = 0 := by
  unfold behaviourIn
  show ∃ a b, List.filterMap _ [0, 1] = _ ∧ _
  exact ⟨_, _, keep_some rfl (keep_some ((if_pos rfl).trans ((if_pos rfl).trans (if_neg (no_own (fun _ => rfl) rfl))))
    rfl), rfl⟩

theorem does_after (tr' : STrace) : ∃ a b, behaviourIn pollImg after tr' 0 0 = [a, b] ∧ b.2.2.2.1 = 1 := by
  unfold behaviourIn
  show ∃ a b, List.filterMap _ [0, 1, 2] = _ ∧ _
  exact ⟨_, _, keep_some rfl (keep_none rfl (keep_some ((if_pos rfl).trans ((if_pos rfl).trans
    (if_neg (no_own (fun _ => rfl) rfl)))) rfl)), rfl⟩

theorem hn {c d : Nat} (h : c ≠ d) : ¬ some d = some c := fun e => h (Option.some.inj e).symm

/-- No step of the run belongs to another context. -/
theorem others_before (tr' : STrace) {c : Nat} (hc : c ≠ 0) : toldBare pollImg before tr' c = [] := by
  unfold toldBare
  show List.filterMap _ [0, 1] = _
  exact keep_none ((if_pos rfl).trans (if_neg (hn hc))) (keep_none ((if_pos rfl).trans (if_neg fun h => hn hc h.1)) rfl)

theorem keeps_before : OutsideKeeps before pollImg quietHw quietHw.confined := by
  constructor
  · intro i s party a v h
    match i, h with
    | 0, h => cases h
    | 1, h => cases h
  · intro i s party a h
    match i, h with
    | 0, h => cases h
    | 1, h => cases h

theorem keeps_after : OutsideKeeps after pollImg quietHw quietHw.confined := by
  constructor
  · intro i s party a v h
    match i, h with
    | 0, h => cases h
    | 1, h =>
      cases h
      refine ⟨.inl rfl, fun _ => .program (g := 0) (base := 0) (size := 4096) (w' := true) Nat.zero_lt_one rfl rfl ?_ ?_
        (fun _ => rfl) ?_ ?_⟩
      · exact Nat.le_of_eq rfl
      · exact Nat.lt_of_sub_eq_succ rfl
      · rintro ⟨k, _, h, h', _⟩
        exact Nat.lt_irrefl k (Nat.lt_of_lt_of_le h' h)
      · intro j s' k' n' args' r' ps' h h' he
        cases Nat.le_antisymm h' h
        cases he
    | 2, h => cases h
  · intro i s party a h
    match i, h with
    | 0, h => cases h
    | 1, h => cases h
    | 2, h => cases h

theorem runs_before : RunsWithin pollImg pollOs quietHw before := by
  obtain ⟨s', h⟩ := loads (s := s1) rfl rfl
  exact ⟨⟨⟨s', .cons opens (.cons h (.nil _))⟩, keeps_before⟩, fun _ _ h => nomatch h⟩

theorem runs_after : RunsWithin pollImg pollOs quietHw after := by
  obtain ⟨s', h⟩ := loads (s := s2) rfl rfl
  exact ⟨⟨⟨s', .cons opens (.cons (.outside (Nat.lt_of_sub_eq_succ rfl)) (.cons h (.nil _)))⟩, keeps_after⟩,
    fun _ _ h => nomatch h⟩

/-- Two lists of two whose second entries differ are no beginnings of each other. -/
theorem second_apart {α β : Type} {f : α → β} {l l' : List α} {a b a' b' : α} (h : l <+: l' ∨ l' <+: l) (e : l = [a, b])
    (e' : l' = [a', b']) (hf : f b ≠ f b') : False :=
  hf (congrArg f (prefix_at (n := 1) h (by rw [e]; rfl) (by rw [e']; rfl)))

/-- **Without the places of what is told the leg is false**: the word of the party comes before the load in one run and
    after it in the other, and the first of them was told less. -/
theorem bare_breaks (ends : STrace → Nat → Prop) : ¬ DeterministicAs (toldBare pollImg)
    (fun tr tr' c => behaviourIn pollImg tr tr' c 0) ends pollImg pollOs quietHw := by
  intro h
  have h1 := (h before after runs_before runs_after (fun c => by
    by_cases hc : c = 0
    · subst hc
      obtain ⟨a, ha⟩ := told_after after
      rw [told_before, ha]
      exact .inl ⟨[a], rfl⟩
    · rw [others_before _ hc]
      exact .inl ⟨_, rfl⟩) 0).1
  obtain ⟨a, b, e, hb⟩ := does_before after
  obtain ⟨a', b', e', hb'⟩ := does_after after
  exact second_apart (f := fun p => p.2.2.2.1) h1 e e' (by rw [hb, hb']; exact nofun)

/-- The host is the generic one: only what its registers hold at the start differs. -/
theorem os_ok : OsOk { genericContract with loaded := [(0, 4096)] } pollOs := by
  have h := osOk_genericOs.1
  cases h
  constructor <;> first | rfl | assumption

end Gabbro.Core.S.Apart
