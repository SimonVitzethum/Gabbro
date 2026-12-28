module

public import Core.Lang.M0a.Proofs.NonVacuous.Tidy.Calls

/-
  Legs of the list of a run on S that fail by a load of the first thread alone or with a party outside, by a crash, or
  by a thread the text gives no context.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

local macro "rows" T:term : tactic => `(tactic| (unfold rowsOfText; rw [Speaks.lines $T]; rfl))
local macro "said" T:term : tactic => `(tactic| (unfold Decl.ofText; dsimp only; rw [Speaks.lines $T]; rfl))
local macro "tidied" T:term : tactic => `(tactic|
  exact Speaks.tidied $T (by rows $T) (Nat.le_of_ble_eq_true rfl) (by said $T))

section outside

variable {tr : S.STrace} {img : S.SImage} {n party a v : Nat} {s : S.SState}

/-- The write of a party outside that ends a run waits for nothing. -/
theorem unsynced (h : tr[n]? = some (s, .outside party a v)) (hl : tr.length = n + 1)
    (hq : ∀ (i : Nat) (s : S.SState), tr[i]? ≠ some (s, S.SEv.crash) ∧ tr[i]? ≠ some (s, S.SEv.crashWarm))
    (i : Nat) : ¬ tr.Sync img i n ∧
      ¬ tr.Sync img n i := by
  have no : ∀ {q : S.SState × S.SEv}, tr[n]? = some q → q.2 = .outside party a v := fun h' => by
    rw [h] at h'
    cases h'
    rfl
  have na : tr.access img n = none := by
    unfold S.STrace.access
    rw [h]
  have nt : tr.thread n = none := by
    unfold S.STrace.thread
    rw [h]
    rfl
  have nd : ∀ u w, tr.DrainOf img u w → u ≠ n ∧ w ≠ n := by
    rintro u w ⟨k, _, _, _, _, _, _, h1, _, _, _, _, _, _, h2⟩
    refine ⟨?_, ?_⟩ <;> rintro rfl
    · cases no h1
    · rcases h2 with ⟨_, _, h2, _⟩ | ⟨_, _, _, _, _, h2, _⟩ <;> cases no h2
  constructor
  · rintro ⟨-, h1 | ⟨_, _, _, _, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, _, ⟨_, _, h1⟩ | ⟨_, h1, _⟩⟩ |
      ⟨_, _, _, _, _, _, _, h1, _⟩ | ⟨_, _, _, _, _, _, _, _, _, h1, _⟩ | ⟨_, _, _, ⟨_, h1, _⟩, _⟩ | ⟨_, h1 | h1⟩ |
      ⟨_, h1 | h1⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩⟩
    · exact (nd _ _ h1).2 rfl
    · rw [na] at h1
      cases h1
    · rw [na] at h1
      cases h1
    · cases no h1
    · rw [nt] at h1
      cases h1
    · rw [nt] at h1
      cases h1
    · rw [op_local, h] at h1
      cases h1
    · cases no h1
    · cases no h1
    · cases no h1
    · exact (hq _ _).1 h1
    · exact (hq _ _).2 h1
    · cases no h1
  · rintro ⟨h0, h1 | ⟨_, _, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, h1, _⟩ | ⟨_, _, _, h1, _⟩ |
      ⟨_, _, _, _, ⟨_, _, _, _, _, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩, _⟩ | ⟨_, _, _, ⟨_, h1, _⟩, _⟩ |
      ⟨_, h1 | h1⟩ | ⟨_, h1 | h1⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩⟩
    · exact (nd _ _ h1).1 rfl
    · exact (nd _ _ h1).2 rfl
    · rw [na] at h1
      cases h1
    · cases no h1
    · rw [nt] at h1
      cases h1
    · cases no h1
    · cases no h1
    · cases no h1
    · have := (List.getElem?_eq_some_iff.mp h1).1
      omega
    · exact (hq _ _).1 h1
    · exact (hq _ _).2 h1
    · cases no h1
    · cases no h1
    · cases no h1

/-- No step is ordered with it. -/
theorem unordered (h : tr[n]? = some (s, .outside party a v)) (hl : tr.length = n + 1)
    (hq : ∀ (i : Nat) (s : S.SState), tr[i]? ≠ some (s, S.SEv.crash) ∧ tr[i]? ≠ some (s, S.SEv.crashWarm))
    {i j : Nat} (hb : S.SHb tr img i j) :
    i ≠ n ∧ j ≠ n := by
  have nt : tr.thread n = none := by
    unfold S.STrace.thread
    rw [h]
    rfl
  induction hb with
  | po _ h1 h2 _ =>
    refine ⟨?_, ?_⟩ <;> rintro rfl
    · rw [nt] at h1
      cases h1
    · rw [nt] at h2
      cases h2
  | sync h1 =>
    refine ⟨?_, ?_⟩ <;> rintro rfl
    · exact (unsynced h hl hq _).2 h1
    · exact (unsynced h hl hq _).1 h1
  | trans _ _ i1 i2 => exact ⟨i1.1, i2.2⟩

end outside

/-- A load outside every region. -/
def loadTree : KCode := .atom (.load 0 0 0) .done

theorem load_named : namedOk idleDecls loadTree = true := rfl

theorem load_walk : Sees loadTree 23 (fun _ ms => (marksAt 0 ms, ms[22]?, ms.length))
    ([], some (.exec 0 22, none), 23) := rfl

theorem load_runs {p : String} (T : Speaks idleDecls loadTree p) : TidyRefuted 0 ∧ TidyRefuted 27 := by
  obtain ⟨tr, s, u, m, ms, M, H, h2⟩ := T.sees load_walk
  obtain ⟨h2, h3⟩ := Prod.mk.inj h2
  obtain ⟨h3, hl⟩ := Prod.mk.inj h3
  obtain ⟨s1, t1, g1, f1⟩ := M.at h3
  have ha := access_load g1 f1 (T.at_line (a := 22) rfl).1 (T.at_line (a := 22) rfl).2
  have hq : ∀ {i x}, tr.op (stage.simage p) i ≠ some x := fun h => by
    have h4 := M.only h
    rw [h2] at h4
    cases h4
  refine ⟨.of_inner (by tidied T) H M fun h => ?_, .of_inner (by tidied T) H M fun h => ?_⟩
  · rcases (show S.MemSafe _ _ from h).2.2.2.2.2.2.1 _ _ ha with ⟨c, _, _, _, ⟨_, _, _, h4⟩, _⟩ | h4 | h4
    · exact hq h4
    · cases h4.1
    · cases h4.1
  · rcases (show S.Typed _ _ from h) _ _ ha with ⟨c, _, _, _, _, _, _, h4, _⟩ | h4 | h4
    · exact hq h4
    · cases h4.1
    · cases h4.1

/-- A load of a word a party outside writes. -/
def meetDecls : List DeclLine := [.outside 1 0]

/-- A channel the text declares as one of the outside is one in the image. -/
theorem image_outside {p : String} {c : Nat} (hc : c < 2 ^ 64) (h : (Decl.ofText p).outside c = true) :
    (stage.simage p).decl.outside c = true :=
  Bool.and_eq_true_iff.mpr ⟨h, decide_eq_true hc⟩

theorem meet_named : namedOk meetDecls loadTree = true := rfl

theorem meet_runs {p : String} (T : Speaks meetDecls loadTree p) : TidyRefuted 2 ∧ TidyRefuted 28 := by
  obtain ⟨tr, s, u, m, ms, M, H, h2⟩ := T.sees load_walk
  obtain ⟨h2, h3⟩ := Prod.mk.inj h2
  obtain ⟨h3, hl⟩ := Prod.mk.inj h3
  obtain ⟨s1, t1, g1, f1⟩ := M.at h3
  obtain ⟨hc, hm⟩ := T.at_line (a := 22) rfl
  have hn : tr.length = 23 := M.length.trans hl
  have ho : (stage.simage p).decl.outside 1 = true :=
    image_outside (small_word (Nat.le_of_ble_eq_true rfl)) (by said T)
  let x : Nat := t1.addr ⟨.rax, 0⟩
  have hs : S.SStep (stage.simage p).code (textHost p) tidyHw s (.outside 1 x 0) _ := .outside (Nat.succ_pos 255)
  have R := H.run.append (.cons hs (.nil _))
  generalize hy : tr ++ [(s, S.SEv.outside 1 x 0)] = tr' at R
  have e1 : tr'[22]? = some (s1, .exec 0 22) := by
    rw [← hy, List.getElem?_append_left (by omega)]
    exact g1
  have e2 : tr'[23]? = some (s, .outside 1 x 0) := by
    rw [← hy, ← hn]
    exact List.getElem?_concat_length ..
  have e3 : tr'.length = 23 + 1 := by
    rw [← hy, List.length_append, hn]
    rfl
  have hq : ∀ i s, tr'[i]? ≠ some (s, S.SEv.crash) ∧ tr'[i]? ≠ some (s, S.SEv.crashWarm) := fun i s2 => by
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      rw [← hy] at h <;> rcases List.mem_append.mp (List.mem_of_getElem? h) with h | h
    · cases M.plain _ h
    · cases List.mem_singleton.mp h
    · cases M.plain _ h
    · cases List.mem_singleton.mp h
  have ha : tr'.access (stage.simage p) 22 = some ⟨0, x, false, 0, false, false⟩ := access_load e1 f1 hc hm
  have hk : S.OutsideKeeps tr' (stage.simage p) tidyHw tidyHw.confined := by
    refine ⟨fun i s2 q b v h => ⟨?_, fun h => Bool.noConfusion h⟩, fun i s2 q b h => ?_⟩ <;>
      rw [← hy] at h <;> rcases List.mem_append.mp (List.mem_of_getElem? h) with h | h
    · cases M.plain _ h
    · cases List.mem_singleton.mp h
      exact .inl ho
    · cases M.plain _ h
    · cases List.mem_singleton.mp h
  have ht : ⟨0, false, x, 8, false, false⟩ ∈ tr'.touches (stage.simage p) 22 := by
    unfold S.STrace.touches
    rw [e1]
    dsimp only
    rw [ha]
    exact .head _
  have ht' : ⟨1, true, x, 1, true, true⟩ ∈ tr'.touches (stage.simage p) 23 := by
    unfold S.STrace.touches
    rw [e2]
    exact .head _
  refine ⟨.of_run (by tidied T) R hk fun h => ?_, .of_run (by tidied T) R hk fun h => ?_⟩
  · rcases (show S.RaceFree _ _ from h) 22 23 _ _ x ht ht' nofun
      ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos 7)⟩
      ⟨Nat.le_refl _, Nat.lt_succ_self _⟩ (.inr rfl) (fun h => nomatch h.1) with h4 | h4
    · exact (unordered e2 e3 hq h4).2 rfl
    · exact (unordered e2 e3 hq h4).1 rfl
  · have h4 := (show S.SharedMarked _ _ _ from h) 22 _ _ 0 22 ha e1 rfl (.inl ⟨23, _, ht', .inl rfl,
      Nat.lt_succ_self _, Nat.lt_add_of_pos_right (Nat.succ_pos 7), ?_⟩)
    · rw [hm] at h4
      exact h4.elim nofun nofun
    · rintro ⟨-, c, _, _, _, -, ⟨_, _, _, h5⟩, -⟩
      have h6 : c < 24 := by
        rw [op_local] at h5
        obtain ⟨_, h6, -⟩ := Option.bind_eq_some_iff.mp h5
        have := (List.getElem?_eq_some_iff.mp h6).1
        omega
      rw [op_local] at h5
      rcases Nat.lt_succ_iff_lt_or_eq.mp h6 with h7 | rfl
      · rw [← hy, List.getElem?_append_left (by omega), ← op_local] at h5
        have h8 := M.only h5
        rw [h2] at h8
        cases h8
      · rw [e2] at h5
        cases h5

/-- A crash while durable memory is not what the text says of it. -/
def crashDecls : List DeclLine := [.durable 1 1, .recover [.eq 1 1]]

theorem crash_named : namedOk crashDecls loadTree = true := rfl

theorem crash_run {p : String} (T : Speaks crashDecls loadTree p) : TidyRefuted 18 := by
  have h0 : (S.SState.start (textHost p)).durable = fun _ => 0 := by
    funext y
    show (if _ then 0 % 256 else 0) = 0
    split <;> rfl
  have hr : (stage.simage p).decl.recover (fun _ => 0) = false := by
    have hd : durableOfText p = some (1, 1) := by
      unfold durableOfText
      rw [T.lines]
      rfl
    show (Decl.ofText p).recover _ = _
    unfold Decl.ofText
    dsimp only
    rw [T.lines, hd]
    rfl
  refine .of_run (by tidied T) (tr := [(S.SState.start (textHost p), .crash)]) (.cons (.crash rfl) (.nil _))
    (inner_keeps rfl) fun h => ?_
  have h1 := (show S.CrashConsistent _ _ from h) 0 _ _ _ (.inl rfl) rfl (.inl h0)
  rw [h0, hr] at h1
  cases h1

/-- A thread started that has no lines. -/
def loneTree : KCode := .atom (.more (.spawn 0 0 0) rfl) .done

theorem lone_named : namedOk idleDecls loneTree = true := rfl

theorem lone_walk : Sees loneTree 23 (fun u _ => (u.rip, u.reg .rax, u.args.getD 0 0, u.args.getD 2 0))
    (23, 3, 38, 0) := rfl

theorem lone_run {p : String} (T : Speaks idleDecls loneTree p) : TidyRefuted 23 := by
  obtain ⟨tr, s, u, m, ms, M, H, h2⟩ := T.sees lone_walk
  obtain ⟨hr, h3⟩ := Prod.mk.inj h2
  obtain ⟨hx, h3⟩ := Prod.mk.inj h3
  obtain ⟨ha, hb⟩ := Prod.mk.inj h3
  have hc := (T.at_line (a := 23) (i := .syscall) (o := none) rfl).1
  rw [← hr] at hc
  have hs := H.on.spawn hc hx H.dry H.alone (hw := tidyHw)
  obtain ⟨w, hw, h2, -⟩ := H.on.second (hw := tidyHw) hx H.alone
  generalize S.callState (textHost p) tidyHw s 0 u 1 [] = s' at hs hw
  refine .of_run (by tidied T) (H.run.append (.cons hs (.cons (.evict (w := 0)) (.nil _)))) (inner_keeps ?_) fun h => ?_
  · rw [List.all_append, M.inner]
    rfl
  · obtain ⟨c, h3⟩ := (show S.CtxKnown _ _ from h) (tr.length + 1) 1 w (by
      unfold S.STrace.threadAt
      rw [List.getElem?_append_right (Nat.le_succ _), Nat.succ_sub (Nat.le_refl _), Nat.sub_self]
      exact hw)
    rw [h2, ha, hb, show (stage.simage p).decl.ctxOf (38, 0) = none from T.none_at 37] at h3
    cases h3

end Gabbro.Core.Lang.M0a
