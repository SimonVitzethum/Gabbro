module

public import Core.Trusted.Proofs.Platform.S.Whole.Apart.Duo
import all Core.Trusted.Proofs.Platform.S.Satisfiable.SatisfiableSteps

/-
  A contended lock word: how often a thread looks at it before it is free is the scheduler's. A leg whose behaviour has
  a place for every step a context takes is false of it.
-/

@[expose] public section

namespace Gabbro.Core.S.Apart

open Classical in
/-- Every step context `c` takes in the first start, with what it shows. -/
noncomputable def allSteps (img : SImage) (tr tr' : STrace) (c : Nat) :
    List (Option (Option SOpV × Nat × List Nat × Nat × List Nat)) :=
  (List.range tr.length).filterMap fun i => match tr.thread i with
    | some k => if tr.ctx img i k = some c then some (recordIn img tr tr' c 0 i) else none
    | none => none

/-- A lock word of the image: the first context makes the private memory at `8`, starts the second, and writes its lock
    word; the second looks at that word until it is set, and goes on. -/
def waitImg : SImage :=
  { pollImg with
    code := fun n => match n with
      | 0 => some (.movRI .rbx 0)
      | 1 => some .syscall
      | 2 => some (.store ⟨.rbx, 8⟩ .rsi)
      | 8 => some (.load .rax ⟨.rbx, 8⟩)
      | 9 => some (.cmp .rax .rbx)
      | 10 => some (.jcc .e 8)
      | 11 => some (.movRI .rcx 0)
      | _ => none
    ann := fun n => match n with
      | 0 => some (.alloc .rdi .rsi 0 privateKind 0)
      | 11 => some (.mark 7)
      | _ => none
    decl := (duoImg (.jmp 0) (.jmp 0)).decl }

def w1 : Thread := (u0.set .rbx 0).next
def o1 : SState := ranTo r0 0 w1 r0.mem
def o2 : SState := callState duoOs quietHw o1 0 w1 1 []
def w2 : Thread := (o2.threads 0).getD u0
def y0 : Thread := (o2.threads 1).getD u0

/-- The looks of the second thread at the word, from a state `s` whose word at `8` is `v`. -/
def y1 (v : Nat) : Thread := (y0.set .rax v).next
def y2 (v : Nat) : Thread := { (y1 v).next with flags := cmpFlags ((y1 v).reg .rax) ((y1 v).reg .rbx) }

def look1 (s : SState) (v : Nat) : SState := ranTo s 1 (y1 v) s.mem
def look2 (s : SState) (v : Nat) : SState := ranTo (look1 s v) 1 (y2 v) s.mem

/-- The word is not set yet. -/
def y3 : Thread := { y2 0 with rip := 8 }
def o5 : SState := ranTo (look2 o2 0) 1 y3 o2.mem
def waits : STrace := [(r0, .exec 0 0), (o1, .call 0 3 w1.args 1 []), (o2, .exec 1 8), (look1 o2 0, .exec 1 9),
  (look2 o2 0, .exec 1 10), (o5, .exec 1 8)]

/-- It is set. -/
def w3 : Thread := { w2.next with buf := [⟨w2.addr ⟨.rbx, 8⟩, bytesOf (w2.reg .rsi)⟩] }
def pw : Pending := ⟨w2.addr ⟨.rbx, 8⟩, bytesOf (w2.reg .rsi)⟩
def o3 : SState := ranTo o2 0 w3 o2.mem
def o4 : SState := drained o3 0 w3 pw []
def y4 : Thread := (y2 64).next
def o6 : SState := ranTo (look2 o4 64) 1 y4 o4.mem
def passes : STrace := [(r0, .exec 0 0), (o1, .call 0 3 w1.args 1 []), (o2, .exec 0 2), (o3, .drain 0 pw),
  (o4, .exec 1 8), (look1 o4 64, .exec 1 9), (look2 o4 64, .exec 1 10), (o6, .exec 1 11)]

theorem o_start : SStep waitImg.code duoOs quietHw r0 (.exec 0 0) o1 :=
  does (img := waitImg) (t := u0) rfl rfl rfl rfl rfl rfl rfl (.movRI .rbx 0) (Nat.zero_le _) rfl

theorem o_spawn : SStep waitImg.code duoOs quietHw o1 (.call 0 3 w1.args 1 []) o2 :=
  .call (t := w1) rfl rfl rfl nofun (fun _ => ⟨rfl, fun j h h' => by
      match j with
      | 0 => cases h
      | 1 => exact ⟨rfl, Nat.lt_of_sub_eq_succ rfl⟩
      | j + 2 => cases h' 1 (by omega)⟩)
    (fun _ _ => Nat.zero_le _) nofun (Nat.lt_of_sub_eq_succ rfl) nofun ⟨rfl, Nat.lt_of_sub_eq_succ rfl⟩ nofun nofun

theorem runs_waits : RunsWithin waitImg duoOs quietHw waits := by
  refine ⟨⟨⟨_, .cons o_start <| .cons o_spawn <|
    .cons (does (img := waitImg) (t := y0) rfl rfl rfl rfl rfl rfl rfl (.load .rax ⟨.rbx, 8⟩) (Nat.zero_le _) rfl) <|
    .cons (does (img := waitImg) (t := y1 0) rfl rfl rfl rfl rfl rfl rfl (.cmp .rax .rbx) (Nat.zero_le _) rfl) <|
    .cons (does (img := waitImg) (t := y2 0) rfl rfl rfl rfl rfl rfl rfl (.jccTaken .e 8 rfl) (Nat.zero_le _) rfl) <|
    .cons (does (img := waitImg) (t := y3) rfl rfl rfl rfl rfl rfl rfl (.load .rax ⟨.rbx, 8⟩) (Nat.zero_le _) rfl)
    (.nil _)⟩, never_out _ _ rfl⟩, fun _ _ h => nomatch h⟩

theorem runs_passes : RunsWithin waitImg duoOs quietHw passes := by
  refine ⟨⟨⟨_, .cons o_start <| .cons o_spawn <|
    .cons (does (img := waitImg) (t := w2) rfl rfl rfl rfl rfl rfl rfl (.store ⟨.rbx, 8⟩ .rsi) (Nat.le_add_left 1 7)
      rfl) <|
    .cons (.drain (t := w3) rfl rfl) <|
    .cons (does (img := waitImg) (t := y0) rfl rfl rfl rfl rfl rfl rfl (.load .rax ⟨.rbx, 8⟩) (Nat.zero_le _) rfl) <|
    .cons (does (img := waitImg) (t := y1 64) rfl rfl rfl rfl rfl rfl rfl (.cmp .rax .rbx) (Nat.zero_le _) rfl) <|
    .cons (does (img := waitImg) (t := y2 64) rfl rfl rfl rfl rfl rfl rfl (.jccNext .e 8 rfl) (Nat.zero_le _) rfl) <|
    .cons (does (img := waitImg) (t := y4) rfl rfl rfl rfl rfl rfl rfl (.movRI .rcx 0) (Nat.zero_le _) rfl)
    (.nil _)⟩, never_out _ _ rfl⟩, fun _ _ h => nomatch h⟩

theorem wait_private {tr : STrace} {i : Nat} (h0 : tr.op waitImg 0 = some (.alloc 8 64 0 privateKind 0 (layoutBytes
    64)))
    (h : SHb tr waitImg 0 i) (hc : ¬ CrashBetween tr 0 i)
    (he : ∀ f b, ¬ EndsRegion tr waitImg f b) : InPrivate waitImg tr i 8 :=
  ⟨0, 8, 64, 0, 0, _, h0, ⟨8, 64, 0, ⟨_, _, _, h0⟩, h, hc, fun f _ hf => absurd hf (he f _)⟩, Nat.le_refl _,
    Nat.lt_of_sub_eq_succ rfl⟩

theorem no_crash {tr : STrace} (h : tr.all (fun p => match p.2 with | .crash => false | _ => true) = true) (a b : Nat) :
    ¬ CrashBetween tr a b := by
  rintro ⟨k, s, _, _, hk⟩
  exact nomatch List.all_eq_true.mp h _ (List.mem_of_getElem? hk)

theorem ann_cases (n : Nat) : waitImg.ann n = none ∨ waitImg.ann n = some (.alloc .rdi .rsi 0 privateKind 0) ∨
    waitImg.ann n = some (.mark 7) := by
  match n with
  | 0 => exact .inr (.inl rfl)
  | 11 => exact .inr (.inr rfl)
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => exact .inl rfl
  | n + 12 => exact .inl rfl

theorem bind_cases {P : SOpV → Prop} (ha : ∀ n o t, waitImg.ann n = some o → P (SOp.read t o))
    {tr : STrace} {i : Nat} {v : SOpV} (h : tr.op waitImg i = some v) : P v := by
  unfold STrace.op at h
  split at h
  · obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ha _ _ _ ho
  · obtain ⟨t, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ha _ _ _ ho
  · obtain ⟨t, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ha _ _ _ ho
  · obtain ⟨t, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ha _ _ _ ho
  · cases h

theorem no_end {tr : STrace} (f b : Nat) : ¬ EndsRegion tr waitImg f b := by
  have key : ∀ v, (∃ r, v = .finishRegion b r) ∨ v = .revoke b ∨ v = .finishPrivate b → tr.op waitImg f ≠ some v := by
    intro v hv h
    refine bind_cases (P := fun v => ¬ ((∃ r, v = .finishRegion b r) ∨ v = .revoke b ∨ v = .finishPrivate b)) ?_ h hv
    intro n o t ho
    rcases ann_cases n with e | e | e <;> rw [e] at ho <;> cases ho <;> rintro (⟨_, h⟩ | h | h) <;> cases h
  rintro (⟨r, h⟩ | h | h)
  · exact key _ (.inl ⟨r, rfl⟩) h
  · exact key _ (.inr (.inl rfl)) h
  · exact key _ (.inr (.inr rfl)) h

theorem spawned {tr : STrace} {i : Nat} (h0 : tr.thread 0 = some 0) (h1 : tr.thread 1 = some 0)
    (hc : ∀ a b, ¬ CrashBetween tr a b) (h2 : ∃ th, tr.threadAt 2 0 = some th ∧ th.buf = []) (h3 : tr.starts 1 1)
    (h4 : tr.thread i = some 1) (h5 : 1 < i) : SHb tr waitImg 0 i :=
  .trans (.po Nat.zero_lt_one h0 h1 (hc _ _)) (.sync ⟨h5, .inr (.inr (.inr (.inr (.inl
    (h2.elim fun th h => ⟨0, 1, th, h1, h.1, h.2, h3, h4, hc _ _⟩)))))⟩)

theorem starts_ {tr : STrace} (h : tr[1]? = some (o1, .call 0 3 w1.args 1 []))
    (h' : ((tr[1 + 1]?).bind fun p => p.1.threads 1).isSome) : tr.starts 1 1 := ⟨_, _, _, _, _, _, h, rfl, h'⟩

theorem waits_private {i : Nat} (h : waits.thread i = some 1) (h' : 1 < i) : InPrivate waitImg waits i 8 :=
  wait_private rfl (spawned rfl rfl (no_crash rfl) ⟨_, rfl, rfl⟩ (starts_ rfl rfl) h h') (no_crash rfl _ _) no_end

theorem passes_private {i : Nat} (h : passes.thread i = some 1) (h' : 1 < i) : InPrivate waitImg passes i 8 :=
  wait_private rfl (spawned rfl rfl (no_crash rfl) ⟨_, rfl, rfl⟩ (starts_ rfl rfl) h h') (no_crash rfl _ _) no_end

section
variable (tr' : STrace)

theorem told_waits : toldIn waitImg waits tr' 0 0 = [none, some (0, [], 1, [])] := by
  show toldAt _ _ _ _ [0, 1, 2, 3, 4, 5] = _
  exact blanks rfl rfl <| tells rfl <| skips (load_silent rfl rfl rfl rfl rfl) ((if_pos rfl).trans (if_neg nofun)) <|
    skips rfl ((if_pos rfl).trans (if_neg nofun)) <| skips rfl ((if_pos rfl).trans (if_neg nofun)) <|
    skips (load_silent rfl rfl rfl rfl rfl) ((if_pos rfl).trans (if_neg nofun)) rfl

theorem told_passes : toldIn waitImg passes tr' 0 0 = [none, some (0, [], 1, [])] := by
  show toldAt _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7] = _
  exact blanks rfl rfl <| tells rfl <| skips rfl rfl <| skips rfl rfl <|
    skips (load_silent rfl rfl rfl rfl rfl) ((if_pos rfl).trans (if_neg nofun)) <|
    skips rfl ((if_pos rfl).trans (if_neg nofun)) <| skips rfl ((if_pos rfl).trans (if_neg nofun)) <|
    skips rfl ((if_pos rfl).trans (if_neg nofun)) rfl

/-- A look at the word shows nothing: the word is private memory. -/
theorem look_hidden {i : Nat} (h : waits.thread i = some 1) (h' : 1 < i) (h2 : i = 2 ∨ i = 5) :
    recordIn waitImg waits tr' 1 0 i = none := by
  rcases h2 with rfl | rfl <;>
  exact (if_pos rfl).trans ((if_pos rfl).trans (if_pos (.inl (waits_private h h'))))

theorem told_waits_other {c : Nat} (h : c ≠ 0) : toldIn waitImg waits tr' c 0 = [] := by
  show toldAt _ _ _ _ [0, 1, 2, 3, 4, 5] = _
  by_cases h1 : c = 1
  · subst h1
    exact skips rfl ((if_pos rfl).trans (if_neg nofun)) <| skips ((if_pos rfl).trans (if_neg nofun))
      ((if_pos rfl).trans (if_neg nofun)) <|
      skips (load_silent rfl rfl rfl rfl rfl) (look_hidden _ rfl (Nat.lt_of_sub_eq_succ rfl) (.inl rfl)) <|
      skips rfl rfl <| skips rfl rfl <|
      skips (load_silent rfl rfl rfl rfl rfl) (look_hidden _ rfl (Nat.lt_of_sub_eq_succ rfl) (.inr rfl)) rfl
  · exact skips rfl ((if_pos rfl).trans (if_neg (hn h))) <| skips ((if_pos rfl).trans (if_neg (hn h)))
      ((if_pos rfl).trans (if_neg (hn h))) <|
      skips (load_silent rfl rfl rfl rfl rfl) ((if_pos rfl).trans (if_neg (hn h1))) <|
      skips rfl ((if_pos rfl).trans (if_neg (hn h1))) <| skips rfl ((if_pos rfl).trans (if_neg (hn h1))) <|
      skips (load_silent rfl rfl rfl rfl rfl) ((if_pos rfl).trans (if_neg (hn h1))) rfl

theorem steps_waits : allSteps waitImg waits tr' 1 = [none, none, none, none] := by
  unfold allSteps
  show List.filterMap _ [0, 1, 2, 3, 4, 5] = _
  exact keep_none (if_neg nofun) <| keep_none (if_neg nofun) <|
    keep_some ((if_pos rfl).trans (congrArg some (look_hidden _ rfl (Nat.lt_of_sub_eq_succ rfl) (.inl rfl)))) <|
    keep_some (if_pos rfl) <| keep_some (if_pos rfl) <|
    keep_some ((if_pos rfl).trans (congrArg some (look_hidden _ rfl (Nat.lt_of_sub_eq_succ rfl) (.inr rfl)))) rfl

theorem steps_passes : ∃ a b, allSteps waitImg passes tr' 1 = [a, none, none, some b] := by
  unfold allSteps
  show ∃ a b, List.filterMap _ [0, 1, 2, 3, 4, 5, 6, 7] = _
  exact ⟨_, _, keep_none (if_neg nofun) <| keep_none (if_neg nofun) <| keep_none (if_neg nofun) <| keep_none rfl <|
    keep_some (if_pos rfl) <| keep_some (if_pos rfl) <| keep_some (if_pos rfl) <| keep_some (if_pos rfl) rfl⟩

end

/-- **A leg that shows every step is false of a contended lock word**: one run looks at the word twice, the other once
    and goes on. -/
theorem look_breaks (ends : STrace → Nat → Prop) : ¬ DeterministicAs (fun tr tr' c => toldIn waitImg tr tr' c 0)
    (allSteps waitImg) ends waitImg duoOs quietHw := by
  intro h
  have h1 := (h _ _ runs_waits runs_passes (fun c => by
    by_cases hc : c = 0
    · subst hc
      show toldIn _ _ _ _ _ <+: toldIn _ _ _ _ _ ∨ _
      rw [told_waits, told_passes]
      exact .inl ⟨[], rfl⟩
    · show toldIn _ _ _ _ _ <+: _ ∨ _
      rw [told_waits_other _ hc]
      exact .inl ⟨_, rfl⟩) 1).1
  obtain ⟨a, b, e⟩ := steps_passes passes
  exact nomatch (prefix_at (n := 3) (a := none) (b := some b) h1 (by rw [steps_waits]; rfl) (by rw [e]; rfl) :)

end Gabbro.Core.S.Apart
