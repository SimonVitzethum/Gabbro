module

public import Core.Lang.M0a.Proofs.Keep.Steps

/-
  Trees one after the other, and blocks whose last statement never lets the control pass.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

theorem app_fin {R S : Regs} {a : KCode} {t : List Exchange} {e : End} (h : Lines R a t e) (he : e = .fin S)
    {m : KCode} {t' : List Exchange} {o : End} (hm : Lines S m t' o) : Lines R (a.app m) (t ++ t') o := by
  induction h with
  | cut | stop | breaks => cases he
  | done => cases he; exact hm
  | set _ ih => exact .set (ih he)
  | atom hd _ ih => rw [List.append_assoc]; exact .atom hd (ih he)
  | cond h1 _ _ ih => rw [List.append_assoc]; exact .cond h1 (ih he)
  | condStop _ hs | altStop _ hs => rw [he] at hs; exact hs.elim
  | alt h1 _ _ ih => rw [List.append_assoc]; exact .alt h1 (ih he)
  | loopEnd h0 _ ih => exact .loopEnd h0 (ih he)
  | loopPass h0 h1 _ _ ih => rw [List.append_assoc]; exact .loopPass h0 h1 (ih he)
  | loopStop _ _ hs => rw [he] at hs; exact hs.elim

theorem app_stops {R : Regs} {a : KCode} {t : List Exchange} {e : End} (h : Lines R a t e) (he : e.stops)
    (m : KCode) : Lines R (a.app m) t e := by
  induction h with
  | cut => exact .cut _ _
  | stop => exact .stop _ _
  | breaks hb => exact .breaks hb
  | done => exact he.elim
  | set _ ih => exact .set (ih he)
  | atom hd _ ih => exact .atom hd (ih he)
  | cond h1 _ _ ih => exact .cond h1 (ih he)
  | condStop h1 hs => exact .condStop h1 hs
  | alt h1 _ _ ih => exact .alt h1 (ih he)
  | altStop h1 hs => exact .altStop h1 hs
  | loopEnd h0 _ ih => exact .loopEnd h0 (ih he)
  | loopPass h0 h1 _ _ ih => exact .loopPass h0 h1 (ih he)
  | loopStop h0 h1 hs => exact .loopStop h0 h1 hs

/-- A run that begins with `t` and goes on as a run of `a` and then `m`. -/
theorem seq_more {R S : Regs} {a a' m : KCode} {t t' : List Exchange} {o : End}
    (h : Seqt (Lines S a') (fun T => Lines T m) t' o) (hf : ∀ u T, Lines S a' u (.fin T) → Lines R a (t ++ u) (.fin T))
    (hs : ∀ u e, Lines S a' u e → e.stops → Lines R a (t ++ u) e) :
    Seqt (Lines R a) (fun T => Lines T m) (t ++ t') o := by
  rcases h with ⟨u, u', T, rfl, h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨t ++ u, u', T, (List.append_assoc _ _ _).symm, hf u T h1, h2⟩
  · exact .inr ⟨hs t' o h1 h2, h2⟩

theorem app_split {R : Regs} {b : KCode} {t : List Exchange} {o : End} (h : Lines R b t o) :
    ∀ {a m : KCode}, b = a.app m → Seqt (Lines R a) (fun S => Lines S m) t o := by
  induction h with
  | cut R b => exact fun _ => .inr ⟨.cut _ _, trivial⟩
  | done R =>
    intro a m h
    cases a with
    | done => exact .inl ⟨[], [], R, rfl, .done R, by rw [show m = .done from h.symm]; exact .done R⟩
    | _ => cases h
  | stop R k =>
    intro a m h
    cases a with
    | done => exact .inl ⟨[], [], R, rfl, .done R, by rw [show m = _ from h.symm]; exact .stop _ _⟩
    | atom => cases h; exact .inr ⟨.stop _ _, trivial⟩
    | _ => cases h
  | @breaks R b k hb =>
    intro a m h
    cases a with
    | done => exact .inl ⟨[], [], R, rfl, .done R, by rw [show m = _ from h.symm]; exact .breaks hb⟩
    | atom => cases h; exact .inr ⟨.breaks hb, trivial⟩
    | _ => cases h
  | @set R r e k tr o hl ih =>
    intro a m h
    cases a with
    | done => exact .inl ⟨[], tr, R, rfl, .done R, by rw [show m = _ from h.symm]; exact .set hl⟩
    | set => cases h; exact seq_more (t := []) (ih rfl) (fun _ _ h => .set h) fun _ _ h _ => .set h
    | _ => cases h
  | @atom R S b k ev tr o hd hl ih =>
    intro a m h
    cases a with
    | done => exact .inl ⟨[], _, R, rfl, .done R, by rw [show m = _ from h.symm]; exact .atom hd hl⟩
    | atom => cases h; exact seq_more (ih rfl) (fun _ _ h => .atom hd h) fun _ _ h _ => .atom hd h
    | _ => cases h
  | @cond R S r x k tr tr' o h1 h2 _ ih =>
    intro a m h
    cases a with
    | done => exact .inl ⟨[], _, R, rfl, .done R, by rw [show m = _ from h.symm]; exact .cond h1 h2⟩
    | cond => cases h; exact seq_more (ih rfl) (fun _ _ h => .cond h1 h) fun _ _ h _ => .cond h1 h
    | _ => cases h
  | @condStop R r x k tr o h1 hs _ =>
    intro a m h
    cases a with
    | done => exact .inl ⟨[], _, R, rfl, .done R, by rw [show m = _ from h.symm]; exact .condStop h1 hs⟩
    | cond => cases h; exact .inr ⟨.condStop h1 hs, hs⟩
    | _ => cases h
  | @alt R S r x e k tr tr' o h1 h2 _ ih =>
    intro a m h
    cases a with
    | done => exact .inl ⟨[], _, R, rfl, .done R, by rw [show m = _ from h.symm]; exact .alt h1 h2⟩
    | alt => cases h; exact seq_more (ih rfl) (fun _ _ h => .alt h1 h) fun _ _ h _ => .alt h1 h
    | _ => cases h
  | @altStop R r x e k tr o h1 hs _ =>
    intro a m h
    cases a with
    | done => exact .inl ⟨[], _, R, rfl, .done R, by rw [show m = _ from h.symm]; exact .altStop h1 hs⟩
    | alt => cases h; exact .inr ⟨.altStop h1 hs, hs⟩
    | _ => cases h
  | @loopEnd R r x k tr o h0 hl ih =>
    intro a m h
    cases a with
    | done => exact .inl ⟨[], _, R, rfl, .done R, by rw [show m = _ from h.symm]; exact .loopEnd h0 hl⟩
    | loop => cases h; exact seq_more (t := []) (ih rfl) (fun _ _ h => .loopEnd h0 h) fun _ _ h _ => .loopEnd h0 h
    | _ => cases h
  | @loopPass R S r x k tr tr' o h0 h1 h2 _ ih =>
    intro a m h
    cases a with
    | done => exact .inl ⟨[], _, R, rfl, .done R, by rw [show m = _ from h.symm]; exact .loopPass h0 h1 h2⟩
    | loop => cases h; exact seq_more (ih rfl) (fun _ _ h => .loopPass h0 h1 h) fun _ _ h _ => .loopPass h0 h1 h
    | _ => cases h
  | @loopStop R r x k tr o h0 h1 hs _ =>
    intro a m h
    cases a with
    | done => exact .inl ⟨[], _, R, rfl, .done R, by rw [show m = _ from h.symm]; exact .loopStop h0 h1 hs⟩
    | loop => cases h; exact .inr ⟨.loopStop h0 h1 hs, hs⟩
    | _ => cases h

/-- The runs of two trees one after the other. -/
theorem lines_app (R : Regs) (a m : KCode) (tr : List Exchange) (o : End) :
    Lines R (a.app m) tr o ↔ Seqt (Lines R a) (fun S => Lines S m) tr o := by
  constructor
  · exact fun h => app_split h rfl
  · rintro (⟨t, t', S, rfl, h1, h2⟩ | ⟨h1, h2⟩)
    · exact app_fin h1 rfl h2
    · exact app_stops h1 h2 m

theorem ends_cont {t e k : Body} {c : Cond} (h : (Body.alt c t e k).ends = true) :
    (k = .done ∧ t.ends = true ∧ e.ends = true) ∨ k.ends = true := by
  cases k with
  | done => exact .inl ⟨rfl, Bool.and_eq_true_iff.mp h⟩
  | _ => exact .inr h

/-- A block that ends by its last statement never comes to its end. -/
theorem ends_stops {num : Numbers} {s : Vals} {b : Body} {tr : List Exchange} {o : Outcome}
    (h : Run num s b tr o) (hb : b.ends = true) : o.stops := by
  induction h with
  | cut | wrong | ret | retCut | startRefusedOn _ _ | refusedOn | lateOn | askSent | looking | loopWrong | startCut |
    startHeld
  | lockWrong | lockedCut => trivial
  | done => cases hb
  | letNum _ _ ih | setNum _ _ _ ih | letLoad _ _ _ _ ih | setLoad _ _ _ _ _ ih | store _ _ _ _ _ ih
  | granted _ _ ih | free _ _ ih | send _ _ ih | ask _ _ ih | answered _ _ _ _ ih | ite _ _ _ _ ih
  | loopEnd _ _ _ ih | assert _ _ ih | started _ ih | waited _ _ ih | locked _ _ _ _ _ ih => exact ih hb
  | startRefused _ hs | lockedStop _ _ hs | refused _ _ hs | late _ _ hs | iteStop _ _ hs | altStop _ _ hs
  | loopStop _ _ _ _ hs => exact hs
  | loopPass _ _ _ _ _ _ _ _ _ ih => exact ih hb
  | @alt _ _ _ b _ _ _ _ _ _ _ _ _ ih1 ih2 =>
    rcases ends_cont hb with ⟨_, h1, h2⟩ | h
    · cases b
      · exact (ih1 h2).elim
      · exact (ih1 h1).elim
    · exact ih2 h

end Gabbro.Core.Lang.M0a
