module

public import Core.Lang.M0a.Proofs.Image.Run.Thread
public import Core.Trusted.Platform.S.System
public import Core.Trusted.Runs.OnS

/-
  What a trace of S shows, step by step, and the story behind it: the deeds of the lines and the crashes, each of which
  begins the lines again. A room counts in the story from the mark on, which comes after the call that made it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

/-- An exchange with the outside, as S and A list it. -/
abbrev Shown := Nat × Bool × Nat × Nat × Nat × List Nat

/-- What a step of S exchanges. -/
def shownBy (img : S.SImage) (q : S.SState × S.SEv) : Option Shown :=
  match q with
  | (s, .call k n args r ps) => match (s.threads k).bind (fun t => img.decl.ctxOf t.entry) with
    | some c =>
      if img.io.stops n = true ∧ args.getD 0 0 ≠ k ∧ args.getD 0 0 ∉ s.stopping.map Prod.fst ∧
          ((s.threads (args.getD 0 0)).map S.Thread.done = some false) then
        ((s.threads (args.getD 0 0)).bind fun u => img.decl.ctxOf u.entry).map fun c' => (c, false, 2, c', 0, [])
      else match img.io.output n args, img.io.input n args with
      | some (ch, q, v), _ => some (c, true, ch, q, v, S.sentBytes img s k n args)
      | none, some q => some (c, false, 0, q, S.word r, ps.flatMap fun p => p.addr :: p.bytes.length :: p.bytes)
      | none, none => none
    | none => none
  | (_, .crash) => some crashExchange
  | (_, .crashWarm) => some crashExchange
  | (_, .trap _) => some (0, false, 3, 0, 0, [])
  | _ => none

theorem range_filterMap {α β : Type} (f : Option α → Option β) (l : List α) :
    (List.range l.length).filterMap (fun i => f l[i]?) = l.filterMap fun a => f (some a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_cons, List.filterMap_map]
    exact congrArg (fun r => match f (some a) with | none => r | some b => b :: r) ih

theorem exchangesAll_eq (img : S.SImage) (tr : S.STrace) : S.exchangesAll img tr = tr.filterMap (shownBy img) := by
  refine Eq.trans ?_ ((range_filterMap (fun o => o.bind (shownBy img)) tr).trans rfl)
  refine List.filterMap_congr fun i _ => ?_
  cases tr[i]? with
  | none => rfl
  | some q =>
    obtain ⟨s, e⟩ := q
    cases e <;> rfl

/-- The mark a step of S makes for context `c`. -/
def markBy (img : S.SImage) (c : Nat) (q : S.SState × S.SEv) : Option (Nat × Nat) :=
  match S.STrace.thread [q] 0 with
  | some k => if S.STrace.ctx [q] img 0 k = some c then (S.STrace.op [q] img 0).bind sMarkOf else none
  | none => none

theorem sMarksOf_eq (img : S.SImage) (tr : S.STrace) (c : Nat) : sMarksOf img tr c = tr.filterMap (markBy img c) := by
  refine Eq.trans ?_ ((range_filterMap (fun o => o.bind (markBy img c)) tr).trans rfl)
  refine List.filterMap_congr fun i _ => ?_
  have h1 : tr.thread i = (tr[i]?).bind fun q => S.STrace.thread [q] 0 := rfl
  have h2 : ∀ k, tr.ctx img i k = (tr[i]?).bind fun q => S.STrace.ctx [q] img 0 k := by
    intro k
    rw [S.STrace.ctx, S.STrace.threadAt]
    cases tr[i]? <;> rfl
  have h3 : tr.op img i = (tr[i]?).bind fun q => S.STrace.op [q] img 0 := by
    rw [S.STrace.op]
    cases tr[i]? <;> rfl
  rw [h1, h3]
  simp only [h2]
  cases tr[i]? <;> rfl

/-- What a deed exchanges; `none` is a crash. -/
def Deed.shown : Option Deed → Option Shown
  | none => some crashExchange
  | some (.send c v) => some (0, true, c, c, v, [])
  | some (.look q (some w)) => some (0, false, 0, q, w, [])
  | _ => none

/-- The mark of a new room of `n` words. -/
def roomMark (n : Nat) : Nat × Nat :=
  (0, Nat.pair 0 (Nat.pair 0 (Nat.pair n (Nat.pair 0 (slotCode (List.replicate n true))))))

/-- What the mark of a new room of `n` words for the purpose `a` reads. -/
theorem room_read {t : S.Thread} {b n : S.GReg} {k a : Nat} (h : t.reg n = 8 * k) :
    sMarkOf ((S.SOp.alloc b n 0 0 a).read t) =
      some (0, Nat.pair 0 (Nat.pair 0 (Nat.pair k (Nat.pair a (slotCode (List.replicate k true)))))) := by
  have h1 : 8 * k / 8 = k := Nat.mul_div_cancel_left k (Nat.succ_pos 7)
  have h2 : (List.range k).map (fun w => decide ((8 * w, 8) ∈ S.layoutBytes (8 * k))) = List.replicate k true := by
    refine List.eq_replicate_iff.mpr ⟨by rw [List.length_map, List.length_range], fun b hb => ?_⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
    refine (decide_eq_true_iff (p := (8 * w, 8) ∈ S.layoutBytes (8 * k))).mpr ?_
    rw [S.layoutBytes, h1]
    exact List.mem_map.mpr ⟨w, hw, rfl⟩
  show (if (0 : Nat) = S.privateKind then none else some (0, _)) = _
  rw [if_neg nofun, h, h1, h2]

/-- The mark of a deed. -/
def Deed.mark : Option Deed → Option (Nat × Nat)
  | some (.room _ n) => some (roomMark n)
  | some (.drop _ _) => some (1, 1)
  | some .held => some (7, 1)
  | _ => none

/-- The deeds of a program that begins at `o`, over its crashes, and the line it comes to. -/
inductive Story (o : Mid) : List (Option Deed) → Mid → Prop where
  | nil : Story o [] o
  | step {l : List (Option Deed)} {u v : Mid} : Story o l u → u.Step none v → Story o l v
  | deed {l : List (Option Deed)} {u v : Mid} {e : Deed} : Story o l u → u.Step (some e) v → Story o (l ++ [some e]) v
  | crash {l : List (Option Deed)} {u : Mid} : Story o l u → Story o (l ++ [none]) o

/-- A story that begins with the deeds `l₀` and then shows the exchanges `X` and the marks `N`. -/
def ToldFrom (l₀ : List (Option Deed)) (o : Mid) (X : List Shown) (N : List (Nat × Nat)) (u : Mid) : Prop :=
  ∃ l, Story o (l₀ ++ l) u ∧ l.filterMap Deed.shown = X ∧ l.filterMap Deed.mark = N

/-- A story that shows the exchanges `X` and the marks `N`. -/
abbrev Told (o : Mid) (X : List Shown) (N : List (Nat × Nat)) (u : Mid) : Prop := ToldFrom [] o X N u

variable {o u v w : Mid} {X : List Shown} {N : List (Nat × Nat)} {d : Due} {l₀ : List (Option Deed)}

theorem Told.nil : Told o [] [] o := ⟨[], .nil, rfl, rfl⟩

theorem ToldFrom.start (h : Story o l₀ u) : ToldFrom l₀ o [] [] u := ⟨[], by rw [List.append_nil]; exact h, rfl, rfl⟩

theorem ToldFrom.deed (h : ToldFrom l₀ o X N u) {e : Deed} (hs : u.Step (some e) v) :
    ToldFrom l₀ o (X ++ (Deed.shown (some e)).toList) (N ++ (Deed.mark (some e)).toList) v := by
  obtain ⟨l, h1, rfl, rfl⟩ := h
  refine ⟨l ++ [some e], by rw [← List.append_assoc]; exact .deed h1 hs, ?_, ?_⟩ <;>
    rw [List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  · cases Deed.shown (some e) <;> rfl
  · cases Deed.mark (some e) <;> rfl

theorem ToldFrom.quiet {e : Option Deed} (h : ToldFrom l₀ o X N u) (hs : u.Step e v) (he : Quiet e) :
    ToldFrom l₀ o X N v := by
  cases e with
  | none => exact let ⟨l, h1, h2⟩ := h; ⟨l, .step h1 hs, h2⟩
  | some e =>
    have h' := h.deed hs
    cases e with
    | ask | noRoom => rwa [show (Deed.shown _).toList = [] from rfl, show (Deed.mark _).toList = [] from rfl,
        List.append_nil, List.append_nil] at h'
    | _ => exact absurd he id

theorem ToldFrom.quiets (h : ToldFrom l₀ o X N u) (hs : Quiets u v) : ToldFrom l₀ o X N v := by
  induction hs with
  | refl => exact h
  | tail _ hs ih => exact ih.quiet hs.choose_spec.1 hs.choose_spec.2

theorem ToldFrom.crash (h : ToldFrom l₀ o X N u) : ToldFrom l₀ o (X ++ [crashExchange]) N o := by
  obtain ⟨l, h1, rfl, rfl⟩ := h
  refine ⟨l ++ [none], by rw [← List.append_assoc]; exact .crash h1, ?_, ?_⟩ <;> rw [List.filterMap_append]
  · rfl
  · exact List.append_nil _

/-- The story has come to `u`, but for a room whose mark is due. -/
def Behind : Due → Mid → Mid → Prop
  | .room b n, w, u => ∃ v, w.Step (some (.room b n)) v ∧ Quiets v u
  | _, w, u => w = u

/-- The story of a machine at `u`, from the deeds `l₀` on. -/
def PastFrom (l₀ : List (Option Deed)) (o : Mid) (d : Due) (u : Mid) (X : List Shown) (N : List (Nat × Nat)) : Prop :=
  ∃ w, ToldFrom l₀ o X N w ∧ Behind d w u

/-- The story so far of a machine at `u`. -/
abbrev Past (o : Mid) (d : Due) (u : Mid) (X : List Shown) (N : List (Nat × Nat)) : Prop := PastFrom [] o d u X N

theorem PastFrom.quiets (h : PastFrom l₀ o d u X N) (hs : Quiets u v) : PastFrom l₀ o d v X N := by
  obtain ⟨w, h1, h2⟩ := h
  cases d with
  | room => exact let ⟨x, h3, h4⟩ := h2; ⟨w, h1, x, h3, h4.trans hs⟩
  | _ => exact ⟨v, (h2 ▸ h1 : ToldFrom l₀ o X N u).quiets hs, rfl⟩

end Gabbro.Core.Lang.M0a.OnS
