module

public import Core.Trusted.Proofs.Platform.S.Whole.Told
import all Core.Trusted.Proofs.Platform.S.Satisfiable.SatisfiableSteps

/-
  The key a context makes is input: a key store that differs shows another tag, and two key stores that keep the same
  keys meet the premise of determinism.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- Maps a page, makes a key there, tags a word under it and sends the tag. -/
def tagImg : SImage := lineImg [(.movRI .rdi 4096, none), (.movRI .rax 2, none), (.syscall, none),
  (.movRI .rdx 0, some (.alloc .rax .rdi 0 1 0)), (.mac .rdx .rax .rdx, none), (.movRI .rax 1, none), (.syscall, none)]

theorem other (t : Thread) {d q : GReg} {v : Nat} (h : q ≠ d) : (t.set d v).next.reg q = t.reg q := if_neg h

def seven {α : Type} (a b c d e f g : α) : Nat → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | _ => g

/-- The run of `tagImg` whose page lies at `b`. -/
def tagRun (hw : SHw) (b : Nat) (tr : STrace) : Prop := ∃ (s : Nat → SState) (t : Nat → Thread) (args : List Nat) (e
    : SState),
  tr = [(s 0, .exec 0 0), (s 1, .exec 0 1), (s 2, .call 0 2 [4096, 0, 0, 0, 0, 0] b []), (s 3, .exec 0 3),
    (s 4, .exec 0 4), (s 5, .exec 0 5), (s 6, .call 0 1 args 4096 [])] ∧
  SRun tagImg genericOs hw (SState.start genericOs) tr e ∧ (∀ i, i < 7 → (s i).threads 0 = some (t i)) ∧
  (∀ i, (t i).entry = (0, 0)) ∧ (t 2).rip = 2 ∧ (t 6).rip = 6 ∧ (t 3).rip = 3 ∧ (t 3).reg .rax = word b ∧ (t 3).reg
      .rdi = 4096 ∧
  args = [4096, 0, word (hw.mac (hw.keyOf (word b) 0) 0), 0, 0, 0]

theorem tag_runs (hw : SHw) (hb : hw.bufLimit = none) (b : Nat) (h1 : 2 ^ 32 ≤ b) (h2 : b % 4096 = 0)
    (h3 : b + 4096 ≤ 2 ^ 47) : ∃ tr, tagRun hw b tr := by
  obtain ⟨s1, S1, E1, n1, m1, -, -⟩ := easy_start.set (img := tagImg) (hw := hw) hb (d := .rdi) (v := 4096) rfl rfl
  obtain ⟨s2, S2, E2, n2, m2, -, -⟩ := E1.set (img := tagImg) hb (d := .rax) (v := 2) rfl rfl
  obtain ⟨s3, t3, S3, E3, n3, m3, r3, e3, a3, q3⟩ := E2.map (img := tagImg) hb rfl rfl (n := 4096) (b := b) rfl h1 h2 h3
    (fun _ _ h => by rw [m2, m1] at h; cases h)
  obtain ⟨s4, S4, E4, n4, -⟩ := E3.set (img := tagImg) hb (d := .rdx) (v := 0) (by rw [r3]; rfl) rfl
  have r4 : (t3.set .rdx 0).next.rip = 4 := congrArg (· + 1) r3
  obtain ⟨s5, t5, S5, E5, -, r5, e5, a5, q5⟩ := E4.tag (img := tagImg) hb (d := .rdx) (k := .rax) (a := .rdx)
    (by rw [r4]; rfl) rfl
  rw [r4] at r5
  obtain ⟨s6, S6, E6, -⟩ := E5.set (img := tagImg) hb (d := .rax) (v := 1) (by rw [r5]; rfl) rfl
  have g : ∀ {q v}, t3.reg q = v → q ≠ .rax → q ≠ .rcx → q ≠ .r11 → q ≠ .rdx → (t5.set .rax 1).next.reg q = v :=
    fun h c1 c2 c3 c4 => (if_neg c1).trans ((q5 _ c4 c2 c3).trans ((if_neg c4).trans h))
  have g1 := g ((q3 .rdi nofun nofun nofun).trans rfl) nofun nofun nofun nofun
  have g2 := g ((q3 .rsi nofun nofun nofun).trans rfl) nofun nofun nofun nofun
  have g3 := g ((q3 .r10 nofun nofun nofun).trans rfl) nofun nofun nofun nofun
  have g4 := g ((q3 .r8 nofun nofun nofun).trans rfl) nofun nofun nofun nofun
  have g5 := g ((q3 .r9 nofun nofun nofun).trans rfl) nofun nofun nofun nofun
  obtain ⟨s7, S7⟩ := E6.send (img := tagImg) hb
    ((congrArg tagImg.code (show (t5.set .rax 1).next.rip = 6 from congrArg (· + 1) r5)).trans rfl)
    rfl g4
  rw [g1, g2] at S7
  rw [r3] at S4
  rw [r4] at S5
  rw [r5] at S6
  have z : s4.starts = 0 := n4.trans (n3.trans (n2.trans n1))
  have A : (t5.set .rax 1).next.args = [4096, 0, word (hw.mac (hw.keyOf (word b) 0) 0), 0, 0, 0] := by
    show [_, _, _, _, _, _] = _
    rw [g1, g2, g3, g4, g5]
    have : (t5.set .rax 1).next.reg .rdx = word (hw.mac (hw.keyOf (word b) 0) 0) := by
      refine (other t5 (d := .rax) (q := .rdx) nofun).trans (a5.trans ?_)
      rw [z, show (t3.set .rdx 0).next.reg .rax = word b from (other t3 (d := .rdx) (q := .rax) nofun).trans a3]
      rfl
    rw [this]
    rfl
  rw [A] at S7
  refine ⟨_, seven (SState.start genericOs) s1 s2 s3 s4 s5 s6, seven (Thread.start genericOs.startRegs
      genericOs.startFlags)
      ((Thread.start genericOs.startRegs genericOs.startFlags).set .rdi 4096).next
      (((Thread.start genericOs.startRegs genericOs.startFlags).set .rdi 4096).next.set .rax 2).next t3
      (t3.set .rdx 0).next t5 (t5.set .rax 1).next, _, _, rfl,
    .cons S1 (.cons S2 (.cons S3 (.cons S4 (.cons S5 (.cons S6 (.cons S7 (.nil _))))))), fun i hi => ?_, fun i => ?_,
    rfl, congrArg (· + 1) r5, r3, a3, (q3 .rdi nofun nofun nofun).trans rfl, rfl⟩
  · match i, hi with
    | 0, _ => exact easy_start.first
    | 1, _ => exact E1.first
    | 2, _ => exact E2.first
    | 3, _ => exact E3.first
    | 4, _ => exact E4.first
    | 5, _ => exact E5.first
    | 6, _ => exact E6.first
  · match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => exact e3
    | 4 => exact e3
    | 5 => exact e5.trans e3
    | _ + 6 => exact e5.trans e3

variable {hw : SHw} {b : Nat} {tr tr' : STrace}

theorem filterMap_seven {α : Type} (f : Nat → Option α) {a b c : α} (h0 : f 0 = none) (h1 : f 1 = none)
    (h2 : f 2 = some a) (h3 : f 3 = some b) (h4 : f 4 = none) (h5 : f 5 = none) (h6 : f 6 = some c) :
    (List.range 7).filterMap f = [a, b, c] := by
  rw [show List.range 7 = [0, 1, 2, 3, 4, 5, 6] from rfl, List.filterMap_cons_none h0, List.filterMap_cons_none h1,
    List.filterMap_cons_some h2, List.filterMap_cons_some h3, List.filterMap_cons_none h4, List.filterMap_cons_none h5,
    List.filterMap_cons_some h6]
  rfl

theorem tag_acts (h : tagRun hw b tr) : ∃ r r' o v l, behaviourIn tagImg tr tr' 0 0 =
    [r, r', (o, 1, [4096, 0, word (hw.mac (hw.keyOf (word b) 0) 0), l, 0, 0], v)] := by
  obtain ⟨s, t, args, e, rfl, -, H, E, r2, r6, r3, a3, d3, rfl⟩ := h
  have x : ∀ i, tagImg.decl.ctxOf (t i).entry = some 0 := fun i => rfl
  obtain ⟨v, hv⟩ := record_call (img := tagImg) (tr' := tr') (c := 0) (n := 0) (i := 2)
    (tr := [(s 0, .exec 0 0), (s 1, .exec 0 1), (s 2, .call 0 2 [4096, 0, 0, 0, 0, 0] b []), (s 3, .exec 0 3),
    (s 4, .exec 0 4), (s 5, .exec 0 5), (s 6, .call 0 1 [4096, 0, word (hw.mac (hw.keyOf (word b) 0) 0), 0, 0, 0] 4096
      [])]) rfl rfl (H 2 (by omega)) rfl
  obtain ⟨o, r', l, hs⟩ := record_send (img := tagImg) (tr' := tr') (c := 0) (n := 0) (i := 6)
    (tr := [(s 0, .exec 0 0), (s 1, .exec 0 1), (s 2, .call 0 2 [4096, 0, 0, 0, 0, 0] b []), (s 3, .exec 0 3),
    (s 4, .exec 0 4), (s 5, .exec 0 5), (s 6, .call 0 1 [4096, 0, word (hw.mac (hw.keyOf (word b) 0) 0), 0, 0, 0] 4096
      [])]) rfl rfl (H 6 (by omega)) rfl
  have hr : ∃ w, recordIn tagImg [(s 0, .exec 0 0), (s 1, .exec 0 1), (s 2, .call 0 2 [4096, 0, 0, 0, 0, 0] b []),
      (s 3, .exec 0 3), (s 4, .exec 0 4), (s 5, .exec 0 5),
      (s 6, .call 0 1 [4096, 0, word (hw.mac (hw.keyOf (word b) 0) 0), 0, 0, 0] 4096 [])] tr' 0 0 3 = some w := by
    exact record_mark rfl rfl (H 3 (by omega)) rfl rfl rfl
  obtain ⟨w, hw'⟩ := hr
  refine ⟨v, w, o, (r', l), _, filterMap_seven _ ?_ ?_ hv hw' ?_ ?_ hs⟩
  · exact record_set rfl rfl (H 0 (by omega)) rfl rfl
  · exact record_set rfl rfl (H 1 (by omega)) rfl rfl
  · exact record_plain rfl rfl (H 4 (by omega)) (fun o h => ⟨_, _, _, (Option.some.inj h).symm⟩) rfl rfl
  · exact record_set rfl rfl (H 5 (by omega)) rfl rfl

theorem tag_told (h : tagRun hw b tr) (h1 : 2 ^ 32 ≤ b) (h2 : b % 4096 = 0) (h3 : b + 4096 ≤ 2 ^ 47) (c : Nat) :
    toldIn tagImg tr tr' c 0 = if c = 0 then [some (0, [], 1, []), none, some (0, [], 4096, [])] else [] := by
  obtain ⟨s, t, args, e, rfl, -, H, E, r2, r6, r3, a3, d3, rfl⟩ := h
  have m : (genericContract.io.maps 2 [4096, 0, 0, 0, 0, 0] b).isSome := by
    show (if _ then some (b, 4096) else none).isSome = true
    rw [if_pos ⟨.inl rfl, h1, h2, h3⟩]
    rfl
  unfold toldIn
  by_cases hc : c = 0
  · subst hc
    rw [if_pos rfl]
    refine filterMap_seven _ (told_none ?_ ?_) (told_none ?_ ?_) ?_ ?_ (told_none ?_ ?_) (told_none ?_ ?_) ?_
    · exact input_set rfl (H 0 (by omega)) rfl
    · exact record_set rfl rfl (H 0 (by omega)) rfl rfl
    · exact input_set rfl (H 1 (by omega)) rfl
    · exact record_set rfl rfl (H 1 (by omega)) rfl rfl
    · exact told_some (input_map rfl rfl (H 2 (by omega)) rfl rfl m)
    · obtain ⟨w, hw'⟩ := record_mark (img := tagImg) (tr' := tr') (c := 0) (n := 0) (i := 3)
        (tr := [(s 0, .exec 0 0), (s 1, .exec 0 1), (s 2, .call 0 2 [4096, 0, 0, 0, 0, 0] b []), (s 3, .exec 0 3),
        (s 4, .exec 0 4), (s 5, .exec 0 5), (s 6, .call 0 1 [4096, 0, word (hw.mac (hw.keyOf (word b) 0) 0), 0, 0, 0]
          4096 [])]) rfl rfl (H 3 (by omega)) rfl rfl rfl
      exact told_blank (input_set rfl (H 3 (by omega)) rfl) hw'
    · exact input_plain rfl (H 4 (by omega)) rfl
    · exact record_plain rfl rfl (H 4 (by omega)) (fun o h => ⟨_, _, _, (Option.some.inj h).symm⟩) rfl rfl
    · exact input_set rfl (H 5 (by omega)) rfl
    · exact record_set rfl rfl (H 5 (by omega)) rfl rfl
    · exact told_some (input_send rfl rfl (H 6 (by omega)) rfl rfl)
  · have z : ∀ t : Thread, tagImg.decl.ctxOf t.entry ≠ some c := fun t h => hc (Option.some.inj h).symm
    rw [if_neg hc]
    refine List.filterMap_eq_nil_iff.mpr fun i hi => ?_
    have hi : i < 7 := List.mem_range.mp hi
    match i, hi with
    | 0, _ => exact told_none (input_set rfl (H 0 (by omega)) rfl) (record_other rfl rfl (H 0 (by omega)) (z _))
    | 1, _ => exact told_none (input_set rfl (H 1 (by omega)) rfl) (record_other rfl rfl (H 1 (by omega)) (z _))
    | 2, _ => exact told_none (input_other rfl (H 2 (by omega)) (z _)) (record_other rfl rfl (H 2 (by omega)) (z _))
    | 3, _ => exact told_none (input_set rfl (H 3 (by omega)) rfl) (record_other rfl rfl (H 3 (by omega)) (z _))
    | 4, _ => exact told_none (input_plain rfl (H 4 (by omega)) rfl) (record_other rfl rfl (H 4 (by omega)) (z _))
    | 5, _ => exact told_none (input_set rfl (H 5 (by omega)) rfl) (record_other rfl rfl (H 5 (by omega)) (z _))
    | 6, _ => exact told_none (input_other rfl (H 6 (by omega)) (z _)) (record_other rfl rfl (H 6 (by omega)) (z _))

theorem tag_within (h : tagRun hw b tr) : RunsWithin tagImg genericOs hw tr := by
  obtain ⟨s, t, args, e, rfl, R, -⟩ := h
  refine ⟨⟨⟨_, R⟩, fun i s p a v he => ?_, fun i s p a he => ?_⟩, nofun⟩
  all_goals
    have := List.mem_of_getElem? he
    simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, List.not_mem_nil, _root_.or_false] at this

/-- **One machine, one host, the key at two places**: told the same, the program sends two tags. So the leg needs
    what it
    says of the keys. -/
theorem key_apart (hw : SHw) (hb : hw.bufLimit = none) (hk : ∀ b g, hw.keyOf b g = b) (hm : ∀ k, hw.mac k 0 = k) :
    ∃ tr tr', RunsWithin tagImg genericOs hw tr ∧ RunsWithin tagImg genericOs hw tr' ∧
      (∀ c, toldIn tagImg tr tr' c 0 = toldIn tagImg tr' tr' c 0) ∧
      ¬ (behaviourIn tagImg tr tr' 0 0 <+: behaviourIn tagImg tr' tr' 0 0 ∨
        behaviourIn tagImg tr' tr' 0 0 <+: behaviourIn tagImg tr tr' 0 0) := by
  obtain ⟨tr, h⟩ := tag_runs hw hb (2 ^ 32) (Nat.le_refl _) (by omega) (by omega)
  obtain ⟨tr', h'⟩ := tag_runs hw hb (2 ^ 33) (by omega) (by omega) (by omega)
  refine ⟨tr, tr', tag_within h, tag_within h', fun c => ?_, fun x => ?_⟩
  · rw [tag_told h (Nat.le_refl _) (by omega) (by omega), tag_told h' (by omega) (by omega) (by omega)]
  obtain ⟨_, _, _, _, _, e⟩ := tag_acts (tr' := tr') h
  obtain ⟨_, _, _, _, _, e'⟩ := tag_acts (tr' := tr') h'
  rw [e, e'] at x
  have y := congrArg (fun p => p.2.2.1[2]?) (prefix_at x (n := 2) rfl rfl)
  have z := Option.some.inj y
  rw [hk, hk, hm, hm] at z
  have w : (2 ^ 32 % 2 ^ 64) % 2 ^ 64 = (2 ^ 33 % 2 ^ 64) % 2 ^ 64 := z
  rw [Nat.mod_mod, Nat.mod_mod] at w
  exact two_places w

/-- The page is the one range mapped, in every run of `tagImg`. -/
theorem tag_ranges (h : tagRun hw b tr) (h1 : 2 ^ 32 ≤ b) (h2 : b % 4096 = 0) (h3 : b + 4096 ≤ 2 ^ 47) :
    mappedRanges tagImg tr 0 3 = [(some 0, b, 4096)] ∧ mappedRanges tagImg tr 0 tr.length = [(some 0, b, 4096)] ∧
      tr.op tagImg 3 = some (.alloc (word b) 4096 0 1 0 (layoutBytes 4096)) := by
  obtain ⟨s, t, args, e, rfl, -, H, E, r2, r6, r3, a3, d3, rfl⟩ := h
  have m : (genericContract.io.maps 2 [4096, 0, 0, 0, 0, 0] b) = some (b, 4096) := by
    show (if _ then some (b, 4096) else none) = _
    exact if_pos ⟨.inl rfl, h1, h2, h3⟩
  have m1 : ∀ args r, genericContract.io.maps 1 args r = none := fun args r => by
    exact if_neg (c := (1 = 2 ∨ 1 = 5 ∧ r = args.getD 0 0) ∧ 2 ^ 32 ≤ r ∧ r % 4096 = 0 ∧
      r + args.getD (if 1 = 2 then 0 else 1) 0 ≤ 2 ^ 47)
      (t := some (r, args.getD (if 1 = 2 then 0 else 1) 0)) fun h => h.1.elim nofun fun h => nomatch h.1
  have g : ∀ f : Nat → Option (Option Nat × Nat × Nat), f 0 = none → f 1 = none → f 2 = some (some 0, b, 4096) →
      f 3 = none → f 4 = none → f 5 = none → f 6 = none → (List.range 3).filterMap f = [(some 0, b, 4096)] ∧
        (List.range 7).filterMap f = [(some 0, b, 4096)] := by
    intro f f0 f1 f2 f3 f4 f5 f6
    rw [show List.range 3 = [0, 1, 2] from rfl, show List.range 7 = [0, 1, 2, 3, 4, 5, 6] from rfl]
    constructor
    · rw [List.filterMap_cons_none f0, List.filterMap_cons_none f1, List.filterMap_cons_some f2]; rfl
    · rw [List.filterMap_cons_none f0, List.filterMap_cons_none f1, List.filterMap_cons_some f2,
        List.filterMap_cons_none f3, List.filterMap_cons_none f4, List.filterMap_cons_none f5,
        List.filterMap_cons_none f6]; rfl
  have w := g (fun j => if STrace.startOf [(s 0, SEv.exec 0 0), (s 1, .exec 0 1), (s 2, .call 0 2 [4096, 0, 0, 0, 0,
      0] b
      []), (s 3, .exec 0 3), (s 4, .exec 0 4), (s 5, .exec 0 5), (s 6, .call 0 1 [4096, 0, word (hw.mac (hw.keyOf
          (word b)
      0) 0), 0, 0, 0] 4096 [])] j = 0 then match ([(s 0, SEv.exec 0 0), (s 1, .exec 0 1), (s 2, .call 0 2 [4096, 0,
          0, 0,
      0, 0] b []), (s 3, .exec 0 3), (s 4, .exec 0 4), (s 5, .exec 0 5), (s 6, .call 0 1 [4096, 0, word (hw.mac
          (hw.keyOf
      (word b) 0) 0), 0, 0, 0] 4096 [])] : STrace)[j]? with
    | some (s, SEv.call k m args r _) =>
      (tagImg.io.maps m args r).map fun p => ((s.threads k).bind fun t => tagImg.decl.ctxOf t.entry, p)
    | _ => none
    else none) rfl rfl (by
      show Option.map _ (genericContract.io.maps 2 [4096, 0, 0, 0, 0, 0] b) = _
      rw [m]
      show some (((s 2).threads 0).bind _, _) = _
      rw [H 2 (by omega)]
      rfl) rfl rfl rfl (congrArg (Option.map fun p => (((s 6).threads 0).bind fun t =>
        tagImg.decl.ctxOf t.entry, p)) (m1 [4096, 0, word (hw.mac (hw.keyOf (word b) 0) 0), 0, 0, 0] 4096))
  refine ⟨w.1, w.2, ?_⟩
  unfold STrace.op
  show ((s 3).threads 0).map (fun t => SOp.read t _) = _
  rw [H 3 (by omega)]
  show some (SOpV.alloc ((t 3).reg .rax) ((t 3).reg .rdi) 0 1 0 (layoutBytes ((t 3).reg .rdi))) = _
  rw [a3, d3]

/-- **The premise can be met with a key made**: two processors that differ in their key stores, and two places. -/
theorem keys_agree {b b' : Nat} {hw hw' : SHw} {tr tr' : STrace} (h : tagRun hw b tr) (h' : tagRun hw' b' tr')
    (h1 : 2 ^ 32 ≤ b) (h2 : b % 4096 = 0) (h3 : b + 4096 ≤ 2 ^ 47)
    (h1' : 2 ^ 32 ≤ b') (h2' : b' % 4096 = 0) (h3' : b' + 4096 ≤ 2 ^ 47) {k k' : Nat → Nat → Nat}
    (hk : k b 0 = k' b' 0) : KeysAgree tagImg tr tr' k k' 0 := by
  obtain ⟨r, -, o⟩ := tag_ranges h h1 h2 h3
  obtain ⟨-, r', -⟩ := tag_ranges h' h1' h2' h3'
  have wb : word b = b := Nat.mod_eq_of_lt (half_word h3)
  have p : placed tagImg tr tr' 0 3 b = b' := by
    unfold placed
    rw [r, r']
    have c : b ≤ b ∧ b < b + max 1 4096 := ⟨Nat.le_refl _,
      Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _))⟩
    show ((List.reverse [0]).findSome? _).getD b = b'
    rw [show List.reverse [0] = [0] from rfl, List.findSome?_cons]
    simp only [List.getElem?_cons_zero, Option.bind_some, if_pos c, List.take_zero, List.filter_nil, List.length_nil,
      List.filter_cons, beq_self_eq_true, if_true, Option.elim_some, Nat.sub_self, Nat.add_zero, Option.getD_some]
  intro i a size l q ly _ hop
  have i3 : i = 3 := by
    obtain ⟨s, t, args, e, rfl, -, H, -, r2, r6, -⟩ := h
    unfold STrace.op at hop
    match i with
    | 0 => cases hop
    | 1 => cases hop
    | 2 => exact absurd hop (by
        show ¬ ((s 2).threads 0).bind (fun t => (tagImg.ann t.rip).map _) = _
        rw [H 2 (by omega)]
        show ¬ (tagImg.ann (t 2).rip).map _ = _
        rw [r2]
        exact nofun)
    | 3 => rfl
    | 4 => cases hop
    | 5 => cases hop
    | 6 => exact absurd hop (by
        show ¬ ((s 6).threads 0).bind (fun t => (tagImg.ann t.rip).map _) = _
        rw [H 6 (by omega)]
        show ¬ (tagImg.ann (t 6).rip).map _ = _
        rw [r6]
        exact nofun)
    | _ + 7 => cases hop
  subst i3
  rw [o] at hop
  have e := (SOpV.alloc.inj (Option.some.inj hop)).1
  rw [← e, wb, p, hk]

/-- A processor whose key store holds `f a` at the address `a`. -/
def storeHw (f : Nat → Nat) : SHw := { shwZero with keyOf := fun a _ => f a, mac := fun k _ => k }

/-- **What the leg asks can be met**: two processors with other key stores, one key made at two places, all told
    alike. -/
theorem keys_agree_satisfiable : ∃ (hw hw' : SHw) (tr tr' : STrace), hw.keyOf ≠ hw'.keyOf ∧ hw.hash = hw'.hash ∧
    hw.mac = hw'.mac ∧ hw.cpuFaults = false ∧ hw'.cpuFaults = false ∧ RunsWithin tagImg genericOs hw tr ∧
    RunsWithin tagImg genericOs hw' tr' ∧ KeysAgree tagImg tr tr' hw.keyOf hw'.keyOf 0 ∧
    (∃ i b size l p ly, tr.op tagImg i = some (.alloc b size l 1 p ly)) ∧
    ∀ c, toldIn tagImg tr tr' c 0 = toldIn tagImg tr' tr' c 0 := by
  obtain ⟨tr, h⟩ := tag_runs (storeHw id) rfl (2 ^ 32) (Nat.le_refl _)
    (by omega) (by omega)
  obtain ⟨tr', h'⟩ := tag_runs (storeHw (· / 2)) rfl (2 ^ 33)
    (by omega) (by omega) (by omega)
  refine ⟨storeHw id, storeHw (· / 2), tr, tr', fun e => ?_, rfl, rfl, rfl, rfl, tag_within h, tag_within h',
    keys_agree h h' (Nat.le_refl _) (by omega) (by omega) (by omega) (by omega) (by omega) ?_,
    ⟨3, _, _, _, _, _, (tag_ranges h (Nat.le_refl _) (by omega) (by omega)).2.2⟩, fun c => ?_⟩
  · have e1 : 1 = 1 / 2 := congrFun (congrFun e 1) 0
    omega
  · show 2 ^ 32 = 2 ^ 33 / 2
    omega
  · rw [tag_told h (Nat.le_refl _) (by omega) (by omega), tag_told h' (by omega) (by omega) (by omega)]

end Gabbro.Core.S
