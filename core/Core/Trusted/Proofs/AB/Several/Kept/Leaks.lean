module

public import Core.Trusted.Proofs.AB.Several.Kept.Locks

/-
  Nothing leaks in an execution with several contexts (`Watch.noLeak`): what a context owes when it ends it owes in the
  run of A beside, which has ended it.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {x : Execution} {k₀ n : Nat} {R : Root}
  {u : CSys} {run : Run} {ix : List Nat} {L : List Ev} {t0 : Ctx → TCtl} {img ua : Nat → Nat}

/-- What a memory safe step uses or passes on for an event, its context can use. -/
theorem Does.usable {s : State} {st : Step} {e : Ev} {c : Ctx} {h : Handle} (hd : Does st e) (hn : e.Needs c h)
    (hm : memorySafeAt s st) (hr : s.revoked = []) : ∃ cap, toHandle cap = h ∧ Usable s c cap := by
  rcases hn with hn | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · cases hd with
    | access h1 h2 =>
      obtain ⟨rfl, h3⟩ := hn
      cases h2.symm.trans h3
      exact ⟨_, rfl, hm.1⟩
    | free =>
      obtain ⟨rfl, rfl⟩ := hn
      rcases hm with hm | ⟨-, hm, -⟩
      · exact ⟨_, rfl, hm.1⟩
      · rw [hr] at hm; cases hm
    | _ => exact hn.elim
  · cases hd with
    | grant => exact ⟨_, rfl, hm⟩
    | lend => exact ⟨_, rfl, hm⟩
  · cases hd
    exact ⟨_, rfl, hm⟩

section reading

variable (H : Footing code decl hw dom x k₀ n R u run ix L) (hK : RunOk decl hw dom none (R.run ++ run))
  (S : Several code decl hw dom x)
include H hK S

/-- A context that runs in the execution runs in the reading. -/
theorem Footing.running {j i d : Nat} (hj : ix[j]? = some i) (h : x.StartedAt d i) :
    (mirror dom R run).StartedAt d (R.run.length + j) := by
  rcases h with h | ⟨s, c₀, d', h1, h2, h3⟩
  · exact .inl h
  have hi := List.mem_of_getElem? hj
  have h4 : k₀ ≤ s := Nat.le_of_not_lt fun h => by
    rcases H.base with rfl | ⟨q, rfl, h5⟩
    · exact Nat.not_lt_zero _ h
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h with h6 | rfl
      · exact (h3 q h6 (H.track.above i hi)).1 h5
      · cases h1.symm.trans h5
  obtain ⟨a, _, h5, h6, h7⟩ := H.mirrored h4 (Nat.lt_trans h2 (H.track.below i hi)) h1 rfl
  cases h7
  refine .inr ⟨_, c₀, d', h6, Nat.add_lt_add_left (H.track.lt h5 hj h2) _, fun k h7 _ => ?_⟩
  have h8 := H.lasts (p := k) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_lt h7))
  exact ⟨fun h => h8 (.inl h), fun h => h8 (.inr h)⟩

/-- What gives a handle in the execution gives it in the reading. -/
theorem Footing.givesUp {c : Ctx} {h : Handle} {s : Nat} (h1 : k₀ ≤ s) (h2 : s < n) (hg : x.Gives c h s) :
    ∃ j, ix[j]? = some s ∧ (mirror dom R run).Gives c h (R.run.length + j) := by
  rcases hg with ⟨_, _, _, _, _, _, _, _, h3, h4⟩ | ⟨_, _, _, _, _, _, _, _, _, h3, -⟩ | ⟨_, _, _, h3⟩ | ⟨_, _, h3⟩ |
    ⟨_, _, h3, -⟩ | ⟨_, _, _, h3, -⟩
  · obtain ⟨j, _, h5, h6, h7⟩ := H.mirrored h1 h2 h3 rfl
    cases h7
    exact ⟨j, h5, .inl ⟨_, _, _, _, _, _, _, _, h6, h4⟩⟩
  · exact (S.plain _ _ h3).elim
  · obtain ⟨j, _, h5, h6, h7⟩ := H.mirrored h1 h2 h3 rfl
    cases h7 with
    | grant => exact ⟨j, h5, .inr (.inr (.inl ⟨_, _, _, h6⟩))⟩
    | lend => exact ⟨j, h5, .inr (.inr (.inr (.inl ⟨_, _, h6⟩)))⟩
  · obtain ⟨j, _, h5, h6, h7⟩ := H.mirrored h1 h2 h3 rfl
    cases h7
    exact ⟨j, h5, .inr (.inr (.inr (.inl ⟨_, _, h6⟩)))⟩
  · exact (S.plain _ _ h3).elim
  · exact (S.plain _ _ h3).elim

/-- What takes a handle in the reading takes it in the execution. -/
theorem Footing.losesDown {c : Ctx} {h : Handle} {j l : Nat} (hj : ix[j]? = some l)
    (hl : (mirror dom R run).Loses c h (R.run.length + j)) : x.Loses c h l := by
  rcases hl with ⟨_, _, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, h3⟩ | ⟨_, h3⟩ | ⟨_, _, h3, -⟩ | ⟨_, h3⟩ | h3 | h3 | h3 |
    ⟨_, _, _, h3⟩ | ⟨_, _, h3⟩
  · obtain ⟨_, h4, h5⟩ := H.back hj h3 id
    cases h5
    exact .inl ⟨_, _, _, h4⟩
  · obtain ⟨_, h4, h5⟩ := H.back hj h3 id
    cases h5
    exact .inr (.inl ⟨_, _, h4⟩)
  · exact H.never h3 rfl
  · exact H.never h3 rfl
  · exact H.never h3 rfl
  · obtain ⟨_, h4, h5⟩ := H.back hj h3 id
    cases h5
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, h4⟩)))))
  · exact (H.lasts (Nat.le_add_right _ _) (.inl h3)).elim
  · exact (H.lasts (Nat.le_add_right _ _) (.inr h3)).elim
  · exact H.never h3 rfl
  · exact H.never h3 rfl
  · exact H.never h3 rfl

/-- What a context keeps to its end in the execution it keeps in the reading. -/
theorem Footing.keeps {c : Ctx} {h : Handle} {a s j i shp : Nat} (hs : ix[a]? = some s) (hj : ix[j]? = some i)
    (he : (mirror dom R run).event (R.run.length + j) = some (.endCtx c shp))
    (h1 : Hb (mirror dom R run) (R.run.length + a) (R.run.length + j)) (hk : x.Keeps c h s i) :
    (mirror dom R run).Keeps c h (R.run.length + a) (R.run.length + j) := by
  have hw' : (mirror dom R run).WellFormed := hK.wf
  refine ⟨h1, fun l h2 h3 h4 => ?_⟩
  have h5 := hw'.hbForward _ _ h2
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_lt h5))
  obtain ⟨e₁, h6⟩ := Option.isSome_iff_exists.mp ((hw'.domain _).mpr (Nat.lt_trans (hw'.hbForward _ _ h3)
    (hw'.lt_size he)))
  obtain ⟨l, h7⟩ := H.at h6
  have h8 : ¬ e₁.Paces := by
    intro h
    rcases h4 with ⟨_, _, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, h3⟩ | ⟨_, h3⟩ | ⟨_, _, h3, -⟩ | ⟨_, h3⟩ | h3 | h3 | h3 |
      ⟨_, _, _, h3⟩ | ⟨_, _, h3⟩ <;> (cases h6.symm.trans h3; exact h)
  exact hk.2 l (H.order hK S hs h7 h6 h8 h2) (H.order hK S h7 hj he id h3) (H.losesDown hK S h7 h4)

/-- What a context keeps came since the last start. -/
theorem Footing.after {c : Ctx} {h : Handle} {s i : Nat} {e : Ev} (hi : k₀ ≤ i) (he : x.event i = some e)
    (hg : x.Gives c h s) (hk : x.Keeps c h s i) : k₀ ≤ s := Nat.le_of_not_lt fun h1 => by
  rcases H.base.cut S.wf he hi h1 with ⟨q, h2, h3, h4⟩ | ⟨e', h2, h3⟩
  · refine hk.2 q h3 h4 ?_
    rcases h2 with h2 | h2
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h2))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h2)))))))
  · rcases hg with ⟨_, _, _, _, _, _, _, _, h4, -⟩ | ⟨_, _, _, _, _, _, _, _, _, h4, -⟩ | ⟨_, _, _, h4⟩ |
      ⟨_, _, h4⟩ | ⟨_, _, h4, -⟩ | ⟨_, _, _, h4, -⟩ <;> (cases h2.symm.trans h4; cases h3)

/-- The program made the cell in the reading where it did in the execution. -/
theorem Footing.byProgram {h : Handle} {j i : Nat} (hj : ix[j]? = some i) (hb : x.ByProgram h i)
    (hl : ∀ p c m o l k pu d ly shp, (mirror dom R run).event p = some (.alloc c h.base m h.gen o l k pu d ly shp) →
      R.run.length ≤ p) : (mirror dom R run).ByProgram h (R.run.length + j) := by
  intro p c m o l k pu d ly shp h1
  rcases h1 with h1 | ⟨_, h1⟩
  · obtain ⟨a, q, rfl, h2⟩ := H.origin (hl _ _ _ _ _ _ _ _ _ _ h1) h1
    obtain ⟨_, h3, h4⟩ := H.back h2 h1 id
    cases h4
    exact H.running hK S hj (hb q _ _ _ _ _ _ _ _ _ (.inl h3))
  · exact H.never h1 rfl

/-- An event that touches a cell finds it current in the reading. -/
theorem Footing.touched {i : Nat} {e : Ev} {c : Ctx} {h : Handle} (h1 : k₀ ≤ i) (h2 : i < n)
    (he : x.event i = some e) (hn : e.Needs c h) : ∃ j e' m, ix[j]? = some i ∧
      (mirror dom R run).event (R.run.length + j) = some e' ∧ Same e e' ∧
        (mirror dom R run).cellsAt (R.run.length + j) h.base = some (m, h.gen, .live) := by
  obtain ⟨j, st, h3, h4, h5⟩ := H.track.event i e h1 h2 he (hn.facts (S.plain _ _ he)).2.1
  obtain ⟨evs, h6⟩ := H.read h3
  have hj : j < run.length := (List.getElem?_eq_some_iff.mp h3).1
  have h7 : (R.run ++ run)[R.run.length + j]? = some st := by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact h3
  have h8 : (State.empty dom none).after ((R.run ++ run).take (R.run.length + j)) = Before R.sys.ref run j := by
    rw [List.take_length_add_append, Before, H.root.ref, State.after, State.after, List.foldl_append]
  have h9 := hK.guar.memorySafe _ _ h7
  rw [h8] at h9
  obtain ⟨cap, rfl, -, cell, h10, h11, h12⟩ := h5.usable hn h9
    (revoked_none (fun _ _ => H.track.tracked) H.root.fallow.revoked j (Nat.le_of_lt hj))
  refine ⟨j, _, cell.size, h4, h6, h5.same (H.fits j st i e h3 h4 he h5).1 evs, ?_⟩
  have h13 := cellsAt_after (dR := none) (ua := fun _ => 0) dom dom (R.run ++ run) (fun snap =>
    not_mem_restore_of_cryptoHygienic hK.guar.cryptoHygienic snap) (R.run.length + j)
    (by rw [List.length_append]; exact Nat.add_le_add_left (Nat.le_of_lt hj) _) cap.loc
  rw [h8, h10] at h13
  refine h13.trans ?_
  show some (cell.size, cell.gen, cell.state) = some (cell.size, cap.gen, _)
  rw [h11, h12]

end reading

variable (W : Watch code decl hw dom t0 img ua x)
include W

/-- An event that touches a cell finds it current. -/
theorem Watch.touched {s : Nat} {e : Ev} {c : Ctx} {h : Handle} (he : x.event s = some e) (hn : e.Needs c h) :
    ∃ m, x.cellsAt s h.base = some (m, h.gen, .live) := by
  obtain ⟨-, h2, h3⟩ := hn.facts (W.several.plain _ _ he)
  obtain ⟨_, _, u, _, _, _, st, H, h4, -, -, -, h5⟩ := W.step he h3 h2
  obtain ⟨cap, rfl, -, cell, g1, g2, g3⟩ := h4.usable hn (h5 _ fun _ hK _ => hK.guar.memorySafe) H.revoked
  refine ⟨cell.size, ?_⟩
  show x.cellsAt s cap.loc = some (cell.size, cap.gen, _)
  rw [H.even.recorded g1, g2, g3]

end Gabbro.Core.Axiomatic
