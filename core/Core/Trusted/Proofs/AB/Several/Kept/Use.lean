module

public import Core.Trusted.Proofs.AB.Several.Kept.Life

/-
  What an event of an execution with several contexts meets: the state of A before it (`Watch.step`), and for an
  access the cell it goes to, inside its extent and at a slot of its layout (`Watch.reach`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {x : Execution} {k₀ n : Nat} {R : Root}
  {u : CSys} {run : Run} {ix : List Nat} {L : List Ev} {t0 : Ctx → TCtl} {img ua : Nat → Nat}

/-- The creation of a cell in use in the reading is the creation of the cell in the execution. -/
theorem Footing.cell (H : Footing code decl hw dom x k₀ n R u run ix L) (hK : RunOk decl hw dom none (R.run ++ run))
    (S : Several code decl hw dom x) {j i b g : Nat} {e' : Ev} (hj : ix[j]? = some i)
    (he : (mirror dom R run).event (R.run.length + j) = some e') (hp : ¬ e'.Paces)
    (hl : (mirror dom R run).LiveAt (R.run.length + j) b g) : ∃ a c m o l k pu d ly shp,
      x.event a = some (.alloc c b m g o l k pu d ly shp) ∧ Hb x a i ∧ k₀ ≤ a ∧
      ∀ p c' m' o' l' k' pu' d' ly' shp',
        (mirror dom R run).event p = some (.alloc c' b m' g o' l' k' pu' d' ly' shp') →
          R.run.length ≤ p ∧ c = c' ∧ m = m' ∧ l = l' ∧ k = k' ∧ pu = pu' ∧ ly = ly' := by
  obtain ⟨j₀, c, m, o, l, k, pu, d, ly, shp, h1, h2, h3, -⟩ := H.live hK (Nat.le_add_right _ _) he hl
  obtain ⟨a, h4⟩ := H.at h1
  obtain ⟨_, h5, h6⟩ := H.back h4 h1 id
  cases h6
  refine ⟨a, c, m, _, l, k, pu, _, ly, shp, h5, H.order hK S h4 hj he hp h2,
    H.track.above a (List.mem_of_getElem? h4), fun p _ _ _ _ _ _ _ _ _ h7 => ?_⟩
  cases h3 p _ _ _ _ _ (.inl ⟨_, _, _, _, h7⟩)
  cases h1.symm.trans h7
  exact ⟨Nat.le_add_right _ _, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable (W : Watch code decl hw dom t0 img ua x)
include W

/-- An event that is more than time is one step of A, from a state that stands where the execution does. -/
theorem Watch.step {i : Nat} {e : Ev} (he : x.event i = some e) (hh : e.ofHw = false) (hi : e.idle = false) :
    ∃ k R u run ix L st, Standing code decl hw dom x (fun _ => none) k i R u run ix L ∧
      Does st e ∧ StepFits u.ref st e ∧
      (Lending st e → decl.outside e.ctx = true) ∧ st.Low decl.outside ∧ ∀ P : State → Step → Prop,
        (∀ r, RunOk decl hw dom none r → ReachKept decl (State.empty dom none) r →
          AllSteps (State.empty dom none) r P) → P u.ref st := by
  have S := W.several
  obtain ⟨k, R, u, run, ix, L, H⟩ := W.exec.beside S W.start (Nat.le_of_lt (S.wf.lt_size he))
  obtain ⟨u', run', ix', L', H', -, h1⟩ := H.next S (fun _ => S.wf.lt_size he) he hh
  obtain ⟨st, ps, rfl, h2, h3, h4⟩ := h1 hi
  obtain ⟨es, h5, h6, h7⟩ := H'.reached.by_
  obtain ⟨hK, hr, hL⟩ := W.keeps R H'.root es u' h5 h6
  rw [← h7] at hK hr hL
  have h8 : (run ++ st :: ps)[run.length]? = some st := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  refine ⟨k, R, u, run, ix, L, st, H, h3, h4, (H'.fits run.length st i e h8 h2 he h3).2,
    hL st (List.mem_append_right _ List.mem_cons_self), fun P hP => ?_⟩
  have h9 := hP _ hK hr (R.run.length + run.length) st (by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact h8)
  have h10 : (State.empty dom none).after ((R.run ++ (run ++ st :: ps)).take (R.run.length + run.length)) =
      u.ref := by
    rw [List.take_length_add_append, List.take_left, H.reached.ref, H.root.ref, State.after, List.foldl_append]
  rw [h10] at h9
  exact h9

/-- What an access of an outside party reads, and the slot it goes to. -/
theorem Watch.loose {i : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (he : x.event i = some (.access h e a d)) (hc : decl.outside e.ctx = true) : e.label = 0 ∧
      (e.kind = .read → ReadValue x e.loc e.rf e.value) ∧ (hw.confined e.ctx = true → ¬ x.EndedBefore h.base h.gen i →
        h.base ≤ e.loc → ∃ n c' size o lb k pu du ly shp,
          x.event n = some (.alloc c' h.base size h.gen o lb k pu du ly shp) ∧ (e.loc < h.base + size →
            ly (e.loc - h.base) = none ∨ ly (e.loc - h.base) = some (e.ty, e.width))) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ht, -⟩ := W.exec
  obtain ⟨evs, h1, -, h2⟩ := ht e.ctx
  rcases h2 hc (i, _) (h1.1 i _ he (.inl ⟨rfl, rfl⟩)) with ⟨_, h⟩ | ⟨h', ev, h3, h4, h5, h6, -, -, h7, -, -, h8⟩ |
    ⟨_, _, h, -⟩ | h | h | ⟨_, _, _, _, _, _, _, -, h, -⟩ | ⟨_, _, _, _, _, _, _, _, -, h, -⟩ | ⟨_, _, _, h, -⟩ |
    ⟨_, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, h⟩ | ⟨_, h⟩
  · cases h
  · cases h3
    refine ⟨h6, h7, fun h9 h10 h11 => ?_⟩
    obtain ⟨-, -, -, n, c', m, o, lb, k, pu, du, ly, shp, h12, -, -, h13⟩ := h8 h9
    refine ⟨n, c', m, o, lb, k, pu, du, ly, shp, h12.resolve_right ?_, h13 h10 h11⟩
    rintro ⟨_, h14⟩
    exact W.several.plain _ _ h14
  all_goals cases h

/-- What an access of a context of the program reads. -/
theorem Watch.exact {i : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (he : x.event i = some (.access h e a d)) (hc : decl.outside e.ctx = false) :
    e.exch = none ∧ (e.kind = .read → ReadValue x e.loc e.rf e.value) := by
  have S := W.several
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ht, -⟩ := W.exec
  obtain ⟨evs, h1, h2, -⟩ := ht e.ctx
  obtain ⟨s, s', -, h3⟩ := (h2 hc).1.walk (P := fun _ _ => True) S.wf (fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial) h1 trivial he (.inl ⟨rfl, rfl⟩)
  generalize e.ctx = c at h1 h2 h3 hc
  generalize hx : Ev.access h e a d = e' at h3
  cases h3 with
  | emit t t' ins _ dm h5 h6 h7 =>
    have hi := S.threaded _ _ h6
    cases h7 <;> first | exact hi.elim | cases hx
    · obtain ⟨rfl, rfl⟩ := hi
      refine ⟨rfl, fun _ => ?_⟩
      show ReadValue x _ _ (({} : Bytes).keep _)
      rw [Bytes.keep_whole]
      assumption
    · exact ⟨rfl, nofun⟩
  | _ => cases hx

/-- An access goes to a slot of a cell made before it, with the right to write where it writes. -/
theorem Watch.reach (hcf : ∀ c, decl.outside c = true → hw.confined c = true) {i : Nat} {h : Handle} {e : Event}
    {a : Option Nat} {d : Nat} (he : x.event i = some (.access h e a d)) :
    ∃ n c m o l k pu du ly shp, x.event n = some (.alloc c h.base m h.gen o l k pu du ly shp) ∧ Hb x n i ∧
      h.base ≤ e.loc ∧ e.loc < h.base + m ∧ ly (e.loc - h.base) = some (e.ty, e.width) ∧ 0 < e.width ∧
      e.loc - h.base + e.width ≤ m ∧ (e.kind.writes = true ∨ e.exch.isSome = true → h.write = true ∧ k ≠ .code) ∧
      k ≠ .key ∧ e.part.Ok := by
  have S := W.several
  have hx : e.exch = none := by
    cases hc : decl.outside e.ctx with
    | false => exact (W.exact he hc).1
    | true =>
      rcases S.foreign _ _ he rfl hc rfl with ⟨_, _, h1, -, -, -, ⟨-, h1'⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, h1, -⟩ |
        ⟨_, _, _, _, h1 | h1, -⟩ | ⟨_, _, _, h1⟩ <;> cases h1
      exact h1'
  have hn : (Ev.access h e a d).Needs e.ctx h := .inl ⟨rfl, rfl⟩
  obtain ⟨k, R, u, run, ix, L, H, h1, -, hK, -⟩ := W.seen he rfl
  have hr := fun snap => not_mem_restore_of_cryptoHygienic hK.guar.cryptoHygienic snap
  obtain ⟨j, _, h2, h3, h4⟩ := H.mirrored h1 (Nat.lt_succ_self i) he rfl
  have hl := (H.needs hK h3 (h4.needs hn)).2
  obtain ⟨n, c, m, o, l, kd, pu, du, ly, shp, h5, h6, -, h7⟩ := H.cell hK S h2 h3 (h4.needs hn).paces hl
  cases h4 with
  | @access _ _ e' _ a' _ d' g1 g2 g3 g4 g5 g6 =>
  obtain ⟨p, _, _, _, _, _, _, _, _, _, h8 | ⟨_, h8⟩, -, h9, h10, h11, h12, h13⟩ :=
    (agree_typed (ua := fun _ => 0) hK hr).1 _ _ _ _ _ h3
  swap
  · exact H.never h8 rfl
  obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h7 _ _ _ _ _ _ _ _ _ _ h8
  obtain ⟨⟨h14, -, _, _, _, _, _, _, h15, -, h16, -, -, h17, h18⟩, -⟩ :=
    (agree_spatial (ua := fun _ => 0) hK.guar.memorySafe hr).1.imp_left fun h => h _ _ _ _ _ h3
  have h19 := (agree_cryptoHygiene (ua := fun _ => 0) hK).1 _ _ _ _ _ h3
  obtain ⟨_, _, _, _, h20⟩ := H.created h15
  obtain ⟨-, -, rfl, rfl, rfl, rfl, -⟩ := h7 _ _ _ _ _ _ _ _ _ _ h20
  rw [← g3] at h9 h10 h12 h16
  have hs : ly (e.loc - h.base) = some (e.ty, e.width) := by
    cases hc : decl.outside e.ctx with
    | false =>
      obtain ⟨-, g7, g8, -⟩ := g6 (S.own _ _ _ _ _ he hc)
      rw [g7, g8]
      exact h10
    | true =>
      obtain ⟨n', _, _, _, _, _, _, _, _, _, g7, g8⟩ := (W.loose he hc).2.2 (hcf _ hc) (fun ⟨r, g7, g8⟩ => by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, g9⟩ := W.live he hn
        rcases g9 r (W.ends.mp g8) with rfl | g9
        · exact Nat.lt_irrefl _ g7
        · exact Nat.lt_asymm g7 (S.wf.hbForward _ _ g9)) h9
      cases W.once h5 g7
      cases h5.symm.trans g7
      exact (g8 h16).resolve_left fun h => by rw [h10] at h; cases h
  have h21 := (Prod.mk.inj (Option.some.inj (h10.symm.trans hs))).2
  rw [h21] at h11 h12
  refine ⟨n, _, _, o, _, _, _, du, _, shp, h5, h6, h9, h16, hs, h11, h12, fun h => ?_, fun h => ?_,
    by rw [g5]; exact h18⟩
  · have h := h.resolve_right fun h => by rw [hx] at h; cases h
    rw [g2] at h
    exact ⟨h14 (.inl h), h17 (.inl h)⟩
  · subst h
    exact h19 _ _ _ _ _ h15

end Gabbro.Core.Axiomatic
