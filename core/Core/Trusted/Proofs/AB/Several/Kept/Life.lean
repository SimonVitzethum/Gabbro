module

public import Core.Trusted.Proofs.AB.Several.Kept.Order

/-
  What a context uses or passes on in an execution with several contexts it holds there, and the cell is in use: made
  since the last start, and freed only after (`Watch.live`, `Watch.holds`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

/-- The event uses the handle `h` of the context `c`, or passes it on. -/
def Ev.Needs (e : Ev) (c : Ctx) (h : Handle) : Prop :=
  e.Uses c h ∨ (∃ d a shp, e = .grant c d h a shp) ∨ ∃ d shp, e = .share c d h shp

theorem Ev.Needs.facts {e : Ev} {c : Ctx} {h : Handle} (hn : e.Needs c h) (hs : e.Shared) :
    e.ctx = c ∧ e.idle = false ∧ e.ofHw = false := by
  rcases hn with hn | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · cases e with
    | access => exact ⟨hn.2, rfl, rfl⟩
    | free => exact ⟨hn.1.symm, rfl, rfl⟩
    | _ => first | exact hn.elim | exact hs.elim
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem Same.needs {e e' : Ev} {c : Ctx} {h : Handle} (hs : Same e e') (hn : e.Needs c h) : e'.Needs c h := by
  rcases hn with hn | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · cases hs with
    | access h1 => exact .inl ⟨hn.1, h1.symm.trans hn.2⟩
    | free => exact .inl hn
    | _ => exact hn.elim
  · cases hs with
    | grant => exact .inr (.inl ⟨_, _, _, rfl⟩)
    | lend => exact .inr (.inr ⟨_, _, rfl⟩)
  · cases hs
    exact .inr (.inr ⟨_, _, rfl⟩)

theorem Ev.Needs.paces {e : Ev} {c : Ctx} {h : Handle} (hn : e.Needs c h) : ¬ e.Paces := by
  rcases hn with hn | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · cases e <;> first | exact id | exact hn.elim
  · exact id
  · exact id

/-- What a context is given is ordered before what it does later. -/
theorem Execution.Gives.reaches {x : Execution} (hw : x.WellFormed) (hh : x.handoff = canonicalHandoff x.event)
    {c : Ctx} {h : Handle} {s l : Nat} {e : Ev} (hg : x.Gives c h s) (he : x.event l = some e) (hc : e.ctx = c)
    (ho : e.ofHw = false) (hl : s < l) : Hb x s l := by
  rcases hg with ⟨_, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, h1⟩ |
    ⟨_, _, h1, -⟩ | ⟨_, _, _, h1, -⟩
  · exact hw.hbSame h1 he hc.symm rfl ho hl
  · exact hw.hbSame h1 he hc.symm rfl ho hl
  · exact .sw (.inr (.inl (by rw [hh]; exact ⟨hl, .inr (.inl ⟨_, _, _, _, _, e, h1, he, hc, ho⟩)⟩)))
  · exact .sw (.inr (.inl (by rw [hh]; exact ⟨hl, .inr (.inr (.inr (.inl ⟨_, _, _, _, e, h1, he, hc, ho⟩)))⟩)))
  · exact hw.hbSame h1 he hc.symm rfl ho hl
  · exact hw.hbSame h1 he hc.symm rfl ho hl

variable {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {x : Execution} {k₀ n : Nat} {R : Root}
  {u : CSys} {run : Run} {ix : List Nat} {L : List Ev}

section reading

variable (H : Footing code decl hw dom x k₀ n R u run ix L)
include H

/-- The step of an event of the reading that is more than time is the first of its event. -/
theorem Footing.strict {i j a b : Nat} {e' : Ev} (hi : ix[i]? = some a) (hj : ix[j]? = some b)
    (he : (mirror dom R run).event (R.run.length + j) = some e') (hp : ¬ e'.Paces) (hij : i < j) : a < b := by
  refine Nat.lt_of_le_of_ne (H.track.le hi hj hij) fun h => ?_
  subst h
  have h : j < run.length := by rw [← H.track.length]; exact (List.getElem?_eq_some_iff.mp hj).1
  have h1 := List.getElem?_eq_getElem h
  obtain ⟨evs, h2⟩ := H.read h1
  refine H.lone j _ a h1 (fun h3 => hp ?_) hj i hij hi
  cases h2.symm.trans he
  revert h3
  generalize run[j] = st
  intro h3
  cases st <;> first | exact h3.elim | trivial

/-- A grant of a context of the program is a grant in the reading. -/
theorem Footing.granted {a : Nat} {c d : Ctx} {h : Handle} {a' : Option Nat} {shp : Nat} (h1 : k₀ ≤ a) (h2 : a < n)
    (he : x.event a = some (.grant c d h a' shp)) (hc : decl.outside c = false) : ∃ j a'', ix[j]? = some a ∧
      (mirror dom R run).event (R.run.length + j) = some (.grant c d h a'' shp) := by
  obtain ⟨j, st, h3, h4, h5⟩ := H.track.event a _ h1 h2 he rfl
  obtain ⟨evs, h6⟩ := H.read h3
  have h7 := (H.fits j st a _ h3 h4 he h5).2
  cases h5 with
  | grant => exact ⟨j, _, h4, h6⟩
  | lend => cases hc.symm.trans (h7 ⟨_, _, _, _, _, rfl, rfl⟩)

/-- What the reading gives, the execution gives. -/
theorem Footing.gives {c : Ctx} {h : Handle} {s σ : Nat} (hs : ix[s]? = some σ)
    (hg : (mirror dom R run).Gives c h (R.run.length + s)) : x.Gives c h σ := by
  rcases hg with ⟨_, _, _, _, _, _, _, _, h1, h2⟩ | ⟨_, _, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, h1⟩ |
    ⟨_, _, h1, -⟩ | ⟨_, _, _, h1, -⟩
  · obtain ⟨_, h3, h4⟩ := H.back hs h1 id
    cases h4
    exact .inl ⟨_, _, _, _, _, _, _, _, h3, h2⟩
  · exact H.never h1 rfl
  · obtain ⟨_, h3, h4⟩ := H.back hs h1 id
    cases h4
    exact .inr (.inr (.inl ⟨_, _, _, h3⟩))
  · obtain ⟨_, h3, h4⟩ := H.back hs h1 id
    cases h4 with
    | share => exact .inr (.inr (.inr (.inl ⟨_, _, h3⟩)))
    | lend => exact .inr (.inr (.inl ⟨_, _, _, h3⟩))
  · exact H.never h1 rfl
  · exact H.never h1 rfl

/-- What takes a handle from a context of the program in the execution takes it in the reading. -/
theorem Footing.loses (hP : ∀ i e, x.event i = some e → e.Shared) {c : Ctx} {h : Handle} {l : Nat} (h1 : k₀ ≤ l)
    (h2 : l < n) (hc : decl.outside c = false) (hl : x.Loses c h l) : ∃ j e', ix[j]? = some l ∧
      (mirror dom R run).event (R.run.length + j) = some e' ∧ e'.ctx = c ∧ e'.ofHw = false ∧
        (mirror dom R run).Loses c h (R.run.length + j) := by
  rcases hl with ⟨_, _, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, h3⟩ | ⟨_, h3⟩ | ⟨_, _, h3, -⟩ | ⟨_, h3⟩ | h3 | h3 | h3 |
    ⟨_, _, _, h3⟩ | ⟨_, _, h3⟩
  · obtain ⟨j, _, h4, h5⟩ := H.granted h1 h2 h3 hc
    exact ⟨j, _, h4, h5, rfl, rfl, .inl ⟨_, _, _, h5⟩⟩
  · obtain ⟨j, _, h4, h5, h6⟩ := H.mirrored h1 h2 h3 rfl
    cases h6
    exact ⟨j, _, h4, h5, rfl, rfl, .inr (.inl ⟨_, _, h5⟩)⟩
  · exact (hP _ _ h3).elim
  · exact (hP _ _ h3).elim
  · exact (hP _ _ h3).elim
  · obtain ⟨j, _, h4, h5, h6⟩ := H.mirrored h1 h2 h3 rfl
    cases h6
    exact ⟨j, _, h4, h5, rfl, rfl, .inr (.inr (.inr (.inr (.inr (.inl ⟨_, h5⟩)))))⟩
  · exact (H.up l h1 h2 (.inl h3)).elim
  · exact (H.up l h1 h2 (.inr h3)).elim
  · exact (hP _ _ h3).elim
  · exact (hP _ _ h3).elim
  · exact (hP _ _ h3).elim

variable (hK : RunOk decl hw dom none (R.run ++ run))
include hK

theorem Footing.needs {q : Nat} {e' : Ev} {c : Ctx} {h : Handle} (he : (mirror dom R run).event q = some e')
    (hu : e'.Needs c h) : (mirror dom R run).Holds c h q ∧ (mirror dom R run).LiveAt q h.base h.gen := by
  rcases hu with hu | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact H.uses hK he hu
  · exact agree_confined hK _ _ _ _ _ _ he
  · exact agree_sharesConfined hK _ _ _ _ _ he

/-- What the reading orders before an event that is more than time, the execution orders. -/
theorem Footing.order (S : Several code decl hw dom x) {i j a b : Nat} {e' : Ev} (hi : ix[i]? = some a)
    (hj : ix[j]? = some b) (he : (mirror dom R run).event (R.run.length + j) = some e') (hp : ¬ e'.Paces)
    (h : Hb (mirror dom R run) (R.run.length + i) (R.run.length + j)) : Hb x a b :=
  (H.hb hK S h rfl rfl hi hj).resolve_left fun h1 => Nat.lt_irrefl a (Nat.lt_of_lt_of_eq (H.strict hi hj he hp
    (Nat.lt_of_add_lt_add_left (hK.wf.hbForward _ _ h))) h1.symm)

/-- What gave a handle held in the reading came since the last start. -/
theorem Footing.since {q s : Nat} {e' : Ev} {c : Ctx} {h : Handle} (hq : R.run.length ≤ q)
    (he : (mirror dom R run).event q = some e') (hg : (mirror dom R run).Gives c h s)
    (hl : ∀ l, Hb (mirror dom R run) s l → Hb (mirror dom R run) l q → ¬ (mirror dom R run).Loses c h l) :
    ∃ s', s = R.run.length + s' := by
  refine Nat.exists_eq_add_of_le (Nat.le_of_not_lt fun h1 => ?_)
  obtain ⟨r, h2, h3, h4⟩ := H.apart hK h1 hq he (fun h => by
    rcases hg with ⟨_, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, h1⟩ |
      ⟨_, _, h1, -⟩ | ⟨_, _, _, h1, -⟩ <;> cases h.symm.trans h1)
  refine hl r h3 h4 ?_
  rcases h2 with h2 | h2
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h2))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h2)))))))

/-- What a context of the program holds in the reading it holds in the execution. -/
theorem Footing.holds (S : Several code decl hw dom x) {j b : Nat} {e' : Ev} {c : Ctx} {h : Handle}
    (hj : ix[j]? = some b) (he : (mirror dom R run).event (R.run.length + j) = some e') (hp : ¬ e'.Paces)
    (hx : e'.ctx = c) (hc : decl.outside c = false) (hh : (mirror dom R run).Holds c h (R.run.length + j)) :
    x.Holds c h b := by
  have hw' : (mirror dom R run).WellFormed := hK.wf
  obtain ⟨s, h1, h2, h3⟩ := hh
  obtain ⟨s, rfl⟩ := H.since hK (Nat.le_add_right _ _) he h2 h3
  obtain ⟨e₀, h4⟩ : ∃ e₀, (mirror dom R run).event (R.run.length + s) = some e₀ :=
    Option.isSome_iff_exists.mp ((hw'.domain _).mpr (Nat.lt_trans (hw'.hbForward _ _ h1) (hw'.lt_size he)))
  obtain ⟨σ, hs⟩ := H.at h4
  have ho : e'.ofHw = false := by
    obtain ⟨_, _, -, h5, -, -, h6, -⟩ := H.twin hj
    cases h5.symm.trans he
    exact h6
  refine ⟨σ, H.order hK S hs hj he hp h1, H.gives hs h2, fun l h5 h6 h7 => ?_⟩
  have h5 := S.wf.hbForward _ _ h5
  have h6 := S.wf.hbForward _ _ h6
  obtain ⟨l', e₁, h8, h9, h10, h11, h12⟩ := H.loses S.plain (Nat.le_trans (H.track.above σ (List.mem_of_getElem? hs))
    (Nat.le_of_lt h5)) (Nat.lt_trans h6 (H.track.below b (List.mem_of_getElem? hj))) hc h7
  exact h3 _ (h2.reaches hw' rfl h9 h10 h11 (Nat.add_lt_add_left (H.track.lt hs h8 h5) _))
    (hw'.hbSame h9 he (h10.trans hx.symm) h11 ho (Nat.add_lt_add_left (H.track.lt h8 hj h6) _)) h12

end reading

variable {t0 : Ctx → TCtl} {img ua : Nat → Nat}

/-- The step handles no secret, not even in the shape of the memory, and no context of the program passes a handle to an
    outside party. -/
def _root_.Gabbro.Core.Ref.Step.Low (outside : Ctx → Bool) (st : Step) : Prop :=
  st.shapeContrib = 0 ∧ match st with
    | .access _ _ ev _ _ => ev.label = 0
    | .alloc _ _ _ lb .. => lb = 0
    | .grant c d .. | .share c d .. => outside c = false → outside d = false
    | _ => True

/-- An execution of a program with several contexts whose runs on A keep the guarantees and handle no secret, from every
    start. -/
structure Watch (code : Code) (decl : Decl) (hw : Hw) (dom : Ctx → Domain) (t0 : Ctx → TCtl) (img ua : Nat → Nat)
    (x : Execution) : Prop where
  exec : ExecutionOfFrom code hw decl.outside decl.device decl.clearance dom t0 img ua x
  several : Several code decl hw dom x
  start : ∀ c, RestartTCtlOk code c (t0 c)
  keeps : ∀ R, Rooted code decl hw dom R → ∀ es u, ReachesBy (CStep code decl hw) R.sys es u →
    (∀ o ∈ es, CEv.Acts o) →
    RunOk decl hw dom none (R.run ++ emitted CEv.emit es) ∧
      ReachKept decl (State.empty dom none) (R.run ++ emitted CEv.emit es) ∧
        ∀ st ∈ emitted CEv.emit es, st.Low decl.outside

variable (W : Watch code decl hw dom t0 img ua x)
include W

/-- A run of A stands beside the execution up to an event, and its reading keeps the guarantees. -/
theorem Watch.seen {i : Nat} {e : Ev} (he : x.event i = some e) (hh : e.ofHw = false) :
    ∃ k R u run ix L, Footing code decl hw dom x k (i + 1) R u run ix L ∧ k ≤ i ∧
      (∀ a e', x.event a = some e' → e'.ofHw = false → a < k → x.CrashBetween a i) ∧
      RunOk decl hw dom none (R.run ++ run) ∧ ReachKept decl (State.empty dom none) (R.run ++ run) := by
  obtain ⟨k, R, u, run, ix, L, H, h1, h2⟩ := W.exec.upTo W.several W.start he hh
  obtain ⟨es, h3, h4, rfl⟩ := H.reached.by_
  obtain ⟨h5, h6, -⟩ := W.keeps R H.root es u h3 h4
  exact ⟨k, R, u, _, ix, L, H.toFooting, h1, h2, h5, h6⟩

/-- The creation of a cell is one event. -/
theorem Watch.once {a a' c c' b m m' g o o' l l' pu pu' d d' shp shp' : Nat} {k k' : CellKind}
    {ly ly' : Nat → Option (Nat × Nat)} (h : x.event a = some (.alloc c b m g o l k pu d ly shp))
    (h' : x.event a' = some (.alloc c' b m' g o' l' k' pu' d' ly' shp')) : a = a' :=
  Classical.byContradiction fun hn => W.several.rt.freshGen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn h h'

/-- A context of the program holds what it uses or passes on. -/
theorem Watch.holds {i : Nat} {e : Ev} {c : Ctx} {h : Handle} (he : x.event i = some e) (hn : e.Needs c h)
    (hc : decl.outside c = false) : x.Holds c h i := by
  obtain ⟨h1, h2, h3⟩ := hn.facts (W.several.plain _ _ he)
  obtain ⟨k, R, u, run, ix, L, H, h4, -, hK, -⟩ := W.seen he h3
  obtain ⟨j, e', h5, h6, h7⟩ := H.mirrored h4 (Nat.lt_succ_self i) he h2
  have h8 := h7.needs hn
  exact H.holds hK W.several h5 h6 h8.paces (h7.ctx.symm.trans h1) hc (H.needs hK h6 h8).1

/-- The cell of a handle a context uses or passes on is in use: made since the last start, and freed only after. -/
theorem Watch.live {i : Nat} {e : Ev} {c : Ctx} {h : Handle} (he : x.event i = some e) (hn : e.Needs c h) :
    ∃ a c' m o l k pu d ly shp, x.event a = some (.alloc c' h.base m h.gen o l k pu d ly shp) ∧ Hb x a i ∧
      ¬ x.CrashBetween a i ∧ ∀ f, x.Frees f h.base h.gen → f = i ∨ Hb x i f := by
  have S := W.several
  -- the creation the reading up to the event names
  have made : ∀ {i : Nat} {e : Ev} {c : Ctx} {h : Handle}, x.event i = some e → e.Needs c h →
      ∃ k R u run ix L, Footing code decl hw dom x k (i + 1) R u run ix L ∧ k ≤ i ∧ RunOk decl hw dom none
        (R.run ++ run) ∧ ∃ a c' m o l kd pu d ly shp, x.event a = some (.alloc c' h.base m h.gen o l kd pu d ly shp) ∧
          Hb x a i ∧ ¬ x.CrashBetween a i ∧ k ≤ a := by
    intro i e c h he hn
    obtain ⟨h1, h2, h3⟩ := hn.facts (S.plain _ _ he)
    obtain ⟨k, R, u, run, ix, L, H, h4, -, hK, -⟩ := W.seen he h3
    obtain ⟨j, e', h5, h6, h7⟩ := H.mirrored h4 (Nat.lt_succ_self i) he h2
    have h8 := h7.needs hn
    obtain ⟨j₀, _, _, _, _, _, _, _, _, _, h9, h10, -, -⟩ := H.live hK (Nat.le_add_right _ _) h6 (H.needs hK h6 h8).2
    obtain ⟨a, h11⟩ := H.at h9
    obtain ⟨_, h12, h13⟩ := H.back h11 h9 id
    cases h13
    have h14 := H.track.above a (List.mem_of_getElem? h11)
    exact ⟨k, R, u, run, ix, L, H, h4, hK, a, _, _, _, _, _, _, _, _, _, h12, H.order hK S h11 h5 h6 h8.paces h10,
      H.up.none S.wf h14 (Nat.le_succ i), h14⟩
  obtain ⟨k, R, u, run, ix, L, H, h1, hK, a, c', m, o, l, kd, pu, d, ly, shp, h2, h3, h4, h5⟩ := made he hn
  refine ⟨a, c', m, o, l, kd, pu, d, ly, shp, h2, h3, h4, fun f hf => ?_⟩
  obtain ⟨c₁, h₁, d₁, shp₁, h6, h7, h8⟩ := hf
  have hn' : (Ev.free c₁ h₁ d₁ shp₁).Needs c₁ h₁ := .inl ⟨rfl, rfl⟩
  obtain ⟨k₂, R₂, u₂, run₂, ix₂, L₂, H₂, g1, hK₂, a₂, _, _, _, _, _, _, _, _, _, g2, g3, -, g4⟩ := made h6 hn'
  rw [h7, h8] at g2
  cases W.once h2 g2
  have hai := S.wf.hbForward _ _ h3
  have haf := S.wf.hbForward _ _ g3
  rcases Nat.lt_trichotomy f i with g5 | g5 | g5
  · -- a free before the event would have ended the cell
    obtain ⟨-, q2, q3⟩ := hn.facts (S.plain _ _ he)
    obtain ⟨j, e', p1, p2, p3⟩ := H.mirrored h1 (Nat.lt_succ_self i) he q2
    obtain ⟨j₁, _, p4, p5, p6⟩ := H.mirrored (Nat.le_trans h5 (Nat.le_of_lt haf)) (Nat.lt_succ_of_lt g5) h6 rfl
    cases p6
    obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, p7⟩ := H.live hK (Nat.le_add_right _ _) p2
      (H.needs hK p2 (p3.needs hn)).2
    have p8 := H.track.lt p4 p1 g5
    rcases p7 _ ⟨_, _, _, _, p5, h7, h8⟩ with p7 | p7
    · exact absurd (Nat.add_left_cancel p7) (Nat.ne_of_lt p8)
    · exact absurd (hK.wf.hbForward _ _ p7) (Nat.lt_asymm (Nat.add_lt_add_left p8 _))
  · exact .inl g5
  · obtain ⟨-, q2, -⟩ := hn.facts (S.plain _ _ he)
    obtain ⟨j, e', p1, p2, p3⟩ := H₂.mirrored (Nat.le_trans g4 (Nat.le_of_lt hai)) (Nat.lt_succ_of_lt g5) he q2
    obtain ⟨j₁, _, p4, p5, p6⟩ := H₂.mirrored g1 (Nat.lt_succ_self f) h6 rfl
    cases p6
    obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, p7⟩ := H₂.live hK₂ (Nat.le_add_right _ _) p2
      (H₂.needs hK₂ p2 (p3.needs hn)).2
    have p8 := H₂.track.lt p1 p4 g5
    rcases p7 _ ⟨_, _, _, _, p5, h7, h8⟩ with p7 | p7
    · exact absurd (Nat.add_left_cancel p7) (Nat.ne_of_gt p8)
    · exact .inr (H₂.order hK₂ S p1 p4 p5 id p7)

theorem Watch.ends {f b g : Nat} : x.Ends f b g ↔ x.Frees f b g := by
  have S := W.several
  constructor
  · rintro (⟨c, h, d, shp, h1, h2, h3, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, _, h, -⟩)
    · exact ⟨c, h, d, shp, h1, h2, h3⟩
    · exact (S.plain _ _ h).elim
    · exact (S.plain _ _ h).elim
  · rintro ⟨c, h, d, shp, h1, h2, h3⟩
    exact .inl ⟨c, h, d, shp, h1, h2, h3, fun ⟨_, _, _, _, _, h4, _⟩ => (S.plain _ _ h4).elim⟩

theorem Watch.liveAt {i : Nat} {e : Ev} {c : Ctx} {h : Handle} (he : x.event i = some e) (hn : e.Needs c h) :
    x.LiveAt i h.base h.gen := by
  obtain ⟨a, _, _, _, _, _, _, _, _, _, h1, h2, h3, h4⟩ := W.live he hn
  exact ⟨a, _, _, _, _, _, .inl ⟨_, _, _, _, h1⟩, h2, h3, fun f hf => h4 f (W.ends.mp hf)⟩

/-- Every party holds what it uses or passes on, where the outside parties are confined. -/
theorem Watch.held (hcf : ∀ c, decl.outside c = true → hw.confined c = true) {i : Nat} {e : Ev} {c : Ctx} {h : Handle}
    (he : x.event i = some e) (hn : e.Needs c h) : x.Holds c h i := by
  have S := W.several
  cases hc : decl.outside c with
  | false => exact W.holds he hn hc
  | true =>
    obtain ⟨h1, h2, h3⟩ := hn.facts (S.plain _ _ he)
    rcases S.foreign _ _ he h3 (by rw [h1]; exact hc) h2 with ⟨h', ev, rfl, -, -, -, -, -, h4⟩ |
      ⟨_, _, _, _, _, _, _, _, rfl, -⟩ | ⟨_, _, h', _, h4, -, -, h5, -⟩ | ⟨_, _, _, rfl⟩
    · rcases hn with hn | ⟨_, _, _, h⟩ | ⟨_, _, h⟩
      · obtain ⟨rfl, rfl⟩ := hn
        obtain ⟨h5 | h5, -⟩ := h4 (hcf _ hc)
        · exact h5
        · obtain ⟨k, R, u, run, ix, L, H⟩ := W.exec.beside S W.start (Nat.le_of_lt (S.wf.lt_size he))
          exact (H.beyond.fresh S.plain S.wf H.base H.le H.even H.neat he H.revoked (S.pages _ hc).1 hc h5).elim
      · cases h
      · cases h
    · rcases hn with hn | ⟨_, _, _, h⟩ | ⟨_, _, h⟩
      · exact hn.elim
      · cases h
      · cases h
    · rcases h4 with rfl | rfl <;> rcases hn with hn | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> first | exact hn.elim | cases h
      · exact h5
      · exact h5
    · cases h2

end Gabbro.Core.Axiomatic
