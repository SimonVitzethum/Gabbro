module

public import Core.Trusted.Proofs.Code
public import Core.Lang.M0a.Proofs.Run.Ready

/-
  Every run of the lines of a tree is a run of machine A over their instructions, with the same exchanges.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {R S : Regs} {u : CSys}
  {ev : List Exchange} {b : Nat} {A : Tale}

/-- A new room of `n` words at the next page. -/
theorem room_run {a s w : Nat} (hc : Calm decl hw) (hn : Names ρ t W)
    (hr : ∀ r ∈ (Atom.allocS a s w).writes ++ (Atom.allocS a s w).reads, r ∈ W) (hu : Carries decl hw ρ W R u)
    (hi : code.instr (u.ctl 0).pc = some ((Atom.allocS a s w).instr ρ)) (h0 : R.num w ≠ 0) (hb : Ready b A u.ref)
    (hle : b + (R.num w + hw.pageWords) ≤ 2 ^ 64) :
    Done code decl hw ρ W u [.room (R.num w) true] ((R.setArr a (some (List.replicate (R.num w) 0))).set s 1) b A := by
  have hw' : (u.ctl 0).reg (ρ w) = R.num w := hu.num w (hr w (.tail _ (.tail _ (.head _))))
  have h1 := le_pageUp hc.pages b
  have h2 := pageUp_le hw.pageWords b
  have hnone : u.ref.cells (pageUp hw.pageWords b) = none := by
    cases h : u.ref.cells (pageUp hw.pageWords b) with
    | none => rfl
    | some x => exact absurd (hb.cells _ x h).1 (Nat.not_lt.mpr h1)
  have h3 : pageUp hw.pageWords b + R.num w ≤ b + (R.num w + hw.pageWords) := by omega
  refine can (b' := pageUp hw.pageWords b + R.num w) (r := fun d => some (.alloc 0 (pageUp hw.pageWords b)
    ((u.ctl 0).reg (ρ w)) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false _)) hc hn hr hu hi (.granted h0) (fun d tl =>
    .allocS (ρ a) (ρ s) (ρ w) 0 0 0 (fun _ => some (0, 1)) false (pageUp hw.pageWords b)
      (by show 0 < (u.ctl 0).reg (ρ w); rw [hw']; exact Nat.pos_of_ne_zero h0) (fun _ _ => pageUp_mod _ _)
      (fun d x hx _ => .inl (Nat.le_trans (hb.cells d x hx).2 h1)) (fun x hx => by rw [hnone] at hx; cases hx)
      (by show _ + (u.ctl 0).reg (ρ w) ≤ _; rw [hw']; exact Nat.le_trans h3 hle)
      (fun _ _ h => by rw [hu.world.durable] at h; cases h) (Hw.inPool_none hc.pool)) (fun d => ?_)
      (fun d => ⟨fun e x hx => ?_, hb.past.same rfl rfl⟩) h3
  · show [Exchange.room ((u.ctl 0).reg (ρ w)) true] = _
    rw [hw']
  · by_cases he : e = pageUp hw.pageWords b
    · have hx := (if_pos he).symm.trans hx
      cases hx
      rw [he, hw']
      exact ⟨Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero h0), Nat.le_refl _⟩
    · obtain ⟨h4, h5⟩ := hb.cells e x ((if_neg he).symm.trans hx)
      exact ⟨Nat.lt_of_lt_of_le h4 (Nat.le_trans h1 (Nat.le_add_right _ _)),
        Nat.le_trans h5 (Nat.le_trans h1 (Nat.le_add_right _ _))⟩

/-- A line on machine A, with the outside doing its part. -/
theorem atom_run {a : Atom} (hc : Calm decl hw) (hn : Names ρ t W) (hr : ∀ r ∈ a.writes ++ a.reads, r ∈ W)
    (hu : Carries decl hw ρ W R u) (hi : code.instr (u.ctl 0).pc = some (a.instr ρ)) (hd : a.Does R ev S)
    (hb : Ready b A u.ref) (hle : b + space hw.pageWords ev ≤ 2 ^ 64) (hs : A.Fits ev)
    (hpl : a.Plain) :
    Done code decl hw ρ W u ev S b A := by
  have hd' := hd
  cases hd with
  | more => exact hpl.elim
  | @load x a i w ws h1 h2 =>
    exact can (r := fun d => some (.access 0 _ _ none d)) hc hn hr hu hi hd' (fun d tl => .load ..) (fun _ => rfl)
      (fun _ => hb.same rfl rfl rfl) (Nat.le_refl b)
  | @store a i w ws h1 h2 =>
    exact can (r := fun d => some (.access 0 _ _ _ d)) hc hn hr hu hi hd' (fun d tl => .store ..) (fun _ => rfl)
      (fun _ => hb.same rfl rfl rfl) (Nat.le_refl b)
  | @granted a s w h1 =>
    rw [space, List.map_cons, List.map_nil, List.sum_singleton] at hle
    exact room_run hc hn hr hu hi h1 hb hle
  | @refused a s w h1 =>
    refine can (r := fun d => some (.allocFail 0 _ 0 (kindOf 0) 0 d
        (fun _ => some (0, 1)) false _ _)) hc hn hr hu hi hd'
      (fun d tl => .allocSFail _ _ _ _ _ _ _ _ (Hw.refuses_none hc.pool)) (fun _ => ?_) (fun _ => hb) (Nat.le_refl b)
    show [Exchange.room ((u.ctl 0).reg (ρ w)) false] = _
    rw [hu.num w (hr w (.tail _ (.tail _ (.head _))))]
  | @free a ws h1 =>
    refine can (r := fun d => some (.free 0 _ d _)) hc hn hr hu hi hd' (fun d tl => .free _) (fun _ => rfl)
      (fun _ => ⟨fun e x hx => ?_, hb.past.same rfl rfl⟩) (Nat.le_refl b)
    replace hx : upd u.ref.cells _ ((u.ref.cells _).map fun (c : Ref.Cell) =>
        { c with state := .freed }) e = some x := hx
    rw [upd] at hx
    split at hx
    · rename_i he
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact he ▸ hb.cells _ y hy
    · exact hb.cells e x hx
  | @send z v c h1 =>
    refine can (r := fun _ => some (.send 0 _ c _ _)) hc hn hr hu hi hd' (fun d tl => .send ..) (fun _ => ?_)
      (fun _ => hb) (Nat.le_refl b)
    show [Exchange.send c ((u.ctl 0).reg (ρ v))] = _
    rw [hu.num v (hr v (.tail _ (.head _)))]
  | @ask z =>
    refine can (r := fun _ => some (.ask 0 _)) hc hn hr hu hi hd' (fun d tl => .ask _) (fun _ => ?_)
      (fun _ => ⟨hb.cells, hb.past.ask hs.1 rfl
        (congrArg (fun q => u.ref.askedBy ++ [((0 : Ctx), q)]) (hu.num z (hr z (.head _))))⟩) (Nat.le_refl b)
    show [Exchange.ask ((u.ctl 0).reg (ρ z))] = _
    rw [hu.num z (hr z (.head _))]
  | @take m p w h1 =>
    have hp := hu.num p (hr p (.tail _ (.head _)))
    cases w with
    | none =>
      refine can (r := fun _ => none) hc hn hr hu hi hd' (fun d tl => .take ..) (fun _ => ?_) (fun _ => hb)
        (Nat.le_refl b)
      show [Exchange.look ((u.ctl 0).reg (ρ p)) _] = _
      rw [hp, hb.past.none hs.1]
      rfl
    | some x =>
      obtain ⟨v, h2, h2', h3, h4, h5, h6⟩ := hear (q := R.num p) hc hn hu hb (h1 x rfl) hi hp
      have hc' : v.ctl 0 = u.ctl 0 := congrFun h4 0
      obtain ⟨m, w, b', h7, h8, h9, h10⟩ := can_do (b := b) (A := A)
        (r := fun _ => none) hc hn hr h3 (by rw [hc']; exact hi)
        hd' (fun d tl => .take ..) (fun _ => by
          show [Exchange.look ((v.ctl 0).reg (ρ p)) _] = _
          rw [hc', hp, h6]) (fun _ => h5) (Nat.le_refl b)
      obtain ⟨k, h11⟩ := h2.trans h7.1
      exact ⟨k, w, b', ⟨h11, h2'.trans h7.2⟩, h8, by rw [h9, hc'], h10⟩
  | @present h m =>
    exact can (r := fun _ => none) hc hn hr hu hi hd' (fun d tl => .msgPresent ..) (fun _ => rfl) (fun _ => hb)
      (Nat.le_refl b)
  | @payload x m =>
    exact can (r := fun _ => none) hc hn hr hu hi hd' (fun d tl => .msgPayload ..) (fun _ => rfl) (fun _ => hb)
      (Nat.le_refl b)
  | @assert r h1 =>
    exact can (r := fun _ => some (.clause 0 _)) hc hn hr hu hi hd' (fun d tl => .assert _) (fun _ => rfl) (fun _ => hb)
      (Nat.le_refl b)

/-- Where a run of a tree has come to on machine A: behind the tree at address `e`, at the end of the program, or
    anywhere. -/
def Come (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (W : List Nat) (e b : Nat) (A : Tale) (v : CSys) : End → Prop
  | .fin S => Carries decl hw ρ W S v ∧ (v.ctl 0).pc = e ∧ Ready b A v.ref
  | .ret => v.ref.ended 0 = true
  | _ => True

/-- Machine A comes from `u` to where a run with exchanges `tr` and end `o` comes to. -/
def Gets (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (W : List Nat) (u : CSys) (tr : List Exchange) (o : End)
    (e b : Nat) (A : Tale) : Prop :=
  ∃ m v b', Plays code decl hw m u tr v ∧ b' ≤ b + space hw.pageWords tr ∧ Come decl hw ρ W e b' (A.after tr) v o

theorem Gets.after {o : End} {e b' : Nat} {A' : Tale} {tr tr' : List Exchange} {w : CSys} {m : Nat}
    (h : Plays code decl hw m u tr w) (hb : b' ≤ b + space hw.pageWords tr) (hA : A' = A.after tr)
    (h' : Gets code decl hw ρ W w tr' o e b' A') : Gets code decl hw ρ W u (tr ++ tr') o e b A := by
  obtain ⟨k, v, c, h1, h2, h3⟩ := h'
  obtain ⟨l, h4⟩ := h.trans h1
  refine ⟨l, v, c, h4, ?_, ?_⟩
  · rw [space_append, ← Nat.add_assoc]
    exact Nat.le_trans h2 (Nat.add_le_add_right hb _)
  · rw [Tale.after_append, ← hA]
    exact h3

theorem Come.stop {o : End} {e e' : Nat} {v : CSys} (h : Come decl hw ρ W e b A v o) (ho : o.stops) :
    Come decl hw ρ W e' b A v o := by
  cases o with
  | fin => exact ho.elim
  | _ => exact h

theorem Gets.stop {o : End} {e e' : Nat} {tr : List Exchange} (h : Gets code decl hw ρ W u tr o e b A)
    (ho : o.stops) : Gets code decl hw ρ W u tr o e' b A :=
  let ⟨m, v, b', h1, h2, h3⟩ := h
  ⟨m, v, b', h1, h2, h3.stop ho⟩

/-- Instructions that show nothing come first. -/
theorem Gets.via {P Q : CSys → Prop} {o : End} {e : Nat} {tr : List Exchange} (h : Thru code decl hw Q u P)
    (hb : Ready b A u.ref) (h' : ∀ w, P w → Ready b A w.ref → Gets code decl hw ρ W w tr o e b A) :
    Gets code decl hw ρ W u tr o e b A := by
  obtain ⟨m, w, h1, h2, h3⟩ := h.1 rfl rfl
  exact .after h1 (Nat.le_refl b) rfl (h' w h3 (hb.same h2.1 h2.2.1 h2.2.2))

theorem fits_append {pw : Nat} {tr tr' : List Exchange} (h : b + space pw (tr ++ tr') ≤ 2 ^ 64) :
    b + space pw tr ≤ 2 ^ 64 ∧ ∀ b', b' ≤ b + space pw tr → b' + space pw tr' ≤ 2 ^ 64 := by
  rw [space_append, ← Nat.add_assoc] at h
  exact ⟨Nat.le_trans (Nat.le_add_right _ _) h, fun b' hb => Nat.le_trans (Nat.add_le_add_right hb _) h⟩

theorem stop_run (hc : Calm decl hw) (hu : Carries decl hw ρ W R u) (hi : code.instr (u.ctl 0).pc = some .stop) :
    ∃ v, Plays code decl hw 1 u [] v ∧ v.ref.ended 0 = true := by
  obtain ⟨v, d, rd, h1, h1', _, h2⟩ := act_step (r := fun _ => some (.endCtx 0 _)) hc hu.world hu.ended hi fun _ _ =>
      .stop
  exact ⟨v, ⟨h1, h1'⟩, by rw [h2]; show upd u.ref.ended 0 true 0 = true; exact if_pos rfl⟩

end Gabbro.Core.Lang.M0a
