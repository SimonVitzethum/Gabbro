module

public import Core.Lang.M0a.Exchanges
public import Core.Trusted.Proofs.Code.Time
public import Core.Trusted.Proofs.Ideal.Move.Replay

/-
  Runs of machine A in which the outside does nothing but answer, each time where the program is about to look for the
  answer. In such a run the outside answers only what was asked, if the exchanges say so (`Served.split`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- An answer was found. -/
def Exchange.found : Exchange → Bool
  | .look _ (some _) => true
  | _ => false

/-- The exchanges without the answers found. -/
def unfound (tr : List Exchange) : List Exchange := tr.filter fun x => !x.found

/-- The step of an instruction of context 0: neither a crash nor an answer. -/
def ByMain (r : Option Step) : Prop :=
  ∀ x, r = some x → x.ctx = 0 ∧ x ≠ .crash ∧ x ≠ .crashWarm ∧ ∀ c m, x ≠ .recv c m

/-- Runs of machine A made of steps of the program and of answers it is about to look for. An answer counts among the
    exchanges where it comes. -/
inductive Served (code : Code) (decl : Decl) (hw : Hw) : CSys → List Exchange → CSys → Prop where
  | refl (u : CSys) : Served code decl hw u [] u
  | act {u v w : CSys} {r : Option Step} {a : Bool} {d cell x : Nat} {rd : Bool} {ev tr : List Exchange} :
      CStep code decl hw u (some (.act 0 r a d cell x rd)) v → ByMain r →
      (∀ q, Exchange.ask q ∈ ev → r = some (.ask 0 q)) → (∀ q w, Exchange.look q (some w) ∉ ev) →
      Served code decl hw v tr w → Served code decl hw u (ev ++ tr) w
  | answer {u v w : CSys} {m : Msg} {x p : Reg} {tr : List Exchange} :
      CStep code decl hw u (some (.env (.recv 0 m))) v → code.instr (u.ctl 0).pc = some (.take x p) →
      (u.ctl 0).reg p = m.qid → u.ref.ended 0 = false → Served code decl hw v tr w →
      Served code decl hw u (.look m.qid (some m.payload) :: tr) w

variable {code : Code} {decl : Decl} {hw : Hw}

theorem Served.trans {u v w : CSys} {tr tr' : List Exchange} (h : Served code decl hw u tr v)
    (h' : Served code decl hw v tr' w) : Served code decl hw u (tr ++ tr') w := by
  induction h with
  | refl => exact h'
  | act h1 h2 h3 h4 _ ih => rw [List.append_assoc]; exact .act h1 h2 h3 h4 (ih h')
  | answer h1 h2 h3 h4 _ ih => exact .answer h1 h2 h3 h4 (ih h')

theorem exec_byMain {s : State} {l l' : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Option Step}
    (h : Exec hw s 0 l d tl i r l') : ByMain r := by
  intro x hx
  subst hx
  refine ⟨(exec_ctx h).1, (exec_ctx h).2, (Goal.exec_keeps h).2.1, ?_⟩
  cases h <;> exact nofun

theorem exec_ask {s s' : State} {l l' k : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Option Step} {q : Nat}
    (h : Exec hw s 0 l d tl i r l') (hl : l.reg = k.reg) (hq : Exchange.ask q ∈ unfound (shown s' k r i)) :
    r = some (.ask 0 q) := by
  have hq := (List.mem_filter.mp hq).1
  unfold shown at hq
  split at hq
  · cases List.mem_singleton.mp hq
  · cases List.mem_singleton.mp hq
    cases h
    rw [hl]
  · cases List.mem_singleton.mp hq
  · cases List.mem_singleton.mp hq
  · cases List.mem_singleton.mp hq
  · cases List.mem_singleton.mp hq
  · cases List.mem_singleton.mp hq
  · cases List.mem_singleton.mp hq
  · split at hq
    · cases List.mem_singleton.mp hq
    · cases hq
  · cases List.mem_singleton.mp hq
  · cases List.mem_singleton.mp hq
  · cases List.mem_singleton.mp hq
  · cases hq

theorem look_unfound {tr : List Exchange} {q w : Nat} : Exchange.look q (some w) ∉ unfound tr :=
  fun h => by cases (List.mem_filter.mp h).2

/-- What the outside does in a run of steps `es` from `u` to `w`, split at an answer. -/
def AnswerAt (code : Code) (decl : Decl) (hw : Hw) (u w : CSys) (es₁ : List (Option CEv)) (c : Ctx) (m : Msg)
    (es₂ : List (Option CEv)) (tr : List Exchange) : Prop :=
  c = 0 ∧ ∃ t₁ t₂ v x p, tr = t₁ ++ .look m.qid (some m.payload) :: t₂ ∧
    (∀ q, .ask q ∈ t₁ → Step.ask 0 q ∈ emitted CEv.emit es₁) ∧
    (∀ c' m', Step.recv c' m' ∈ emitted CEv.emit es₁ → .look m'.qid (some m'.payload) ∈ t₁) ∧
    ReachesBy (CStep code decl hw) u es₁ v ∧
    ReachesBy (CStep code decl hw) v (some (.env (.recv c m)) :: es₂) w ∧
    code.instr (v.ctl 0).pc = some (.take x p) ∧ (v.ctl 0).reg p = m.qid ∧ v.ref.ended 0 = false

/-- The step is one of the program or an answer to it. -/
def Tame (st : Step) : Prop :=
  st ≠ .crash ∧ st ≠ .crashWarm ∧ (∀ c d cap a shp, c ≠ 0 → st ≠ .grant c d cap a shp) ∧
    ∀ c d cap shp, c ≠ 0 → st ≠ .share c d cap shp

theorem emit_act {r : Option Step} {a : Bool} {d cell x : Nat} {rd : Bool} {st : Step} (hr : ByMain r)
    (h : st ∈ CEv.emit (some (.act 0 r a d cell x rd))) : Tame st ∧ ∀ c m, st ≠ .recv c m := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨h1, h2, h3, h4⟩ := hr st (Option.mem_toList.mp h)
    exact ⟨⟨h2, h3, fun c _ _ _ _ hc he => hc (by rw [he] at h1; exact h1),
      fun c _ _ _ hc he => hc (by rw [he] at h1; exact h1)⟩, h4⟩
  · rcases List.mem_cons.mp h with rfl | h
    · exact ⟨⟨nofun, nofun, nofun, nofun⟩, nofun⟩
    · cases List.mem_singleton.mp h
      exact ⟨⟨nofun, nofun, nofun, nofun⟩, nofun⟩

/-- The events of a run in which the outside does nothing but answer: every answer comes where the program looks for it,
    and it stands among the exchanges behind what was asked and found before it. -/
theorem Served.split {u w : CSys} {tr : List Exchange} (h : Served code decl hw u tr w) :
    ∃ es, ReachesBy (CStep code decl hw) u es w ∧ (∀ st ∈ emitted CEv.emit es, Tame st) ∧
      (∀ q x, .look q (some x) ∈ tr → ∃ m, m.qid = q ∧ m.payload = x ∧ Step.recv 0 m ∈ emitted CEv.emit es) ∧
      ∀ es₁ c m es₂, es = es₁ ++ some (.env (.recv c m)) :: es₂ → AnswerAt code decl hw u w es₁ c m es₂ tr := by
  induction h with
  | refl u =>
    refine ⟨[], .refl u, fun _ h => (by cases h), fun _ _ h => (by cases h), fun es₁ c m es₂ h => ?_⟩
    cases es₁ <;> cases h
  | @act u v w r a d cell x rd ev tr h1 h2 h3 h4 _ ih =>
    obtain ⟨es, h5, h6, h7, h8⟩ := ih
    refine ⟨_ :: es, .cons _ h1 h5, fun st hs => ?_, fun q x hx => ?_, fun es₁ c m es₂ he => ?_⟩
    · rcases List.mem_append.mp hs with hs | hs
      · exact (emit_act h2 hs).1
      · exact h6 st hs
    · rcases List.mem_append.mp hx with hx | hx
      · exact absurd hx (h4 q x)
      · obtain ⟨m, h9, h10, h11⟩ := h7 q x hx
        exact ⟨m, h9, h10, List.mem_append_right _ h11⟩
    · cases es₁ with
      | nil => cases he
      | cons e es₁ =>
        obtain ⟨he, he'⟩ := List.cons.inj he
        subst he
        obtain ⟨hc, t₁, t₂, v', y, p, h9, h10, h11, h12, h13, h14⟩ := h8 es₁ c m es₂ he'
        refine ⟨hc, ev ++ t₁, t₂, v', y, p, by rw [h9, List.append_assoc], fun q hq => ?_, fun c' m' hm => ?_,
          .cons _ h1 h12, h13, h14⟩
        · rcases List.mem_append.mp hq with hq | hq
          · refine List.mem_append_left _ (List.mem_append_left _ ?_)
            rw [h3 q hq]
            exact List.mem_singleton_self _
          · exact List.mem_append_right _ (h10 q hq)
        · rcases List.mem_append.mp hm with hm | hm
          · exact absurd rfl ((emit_act h2 hm).2 c' m')
          · exact List.mem_append_right _ (h11 c' m' hm)
  | @answer u v w m x p tr h1 h2 h3 h4 _ ih =>
    obtain ⟨es, h5, h6, h7, h8⟩ := ih
    refine ⟨_ :: es, .cons _ h1 h5, fun st hs => ?_, fun q y hy => ?_, fun es₁ c m' es₂ he => ?_⟩
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨nofun, nofun, nofun, nofun⟩
      · exact h6 st hs
    · rcases List.mem_cons.mp hy with hy | hy
      · cases hy
        exact ⟨m, rfl, rfl, List.mem_cons_self⟩
      · obtain ⟨m', h9, h10, h11⟩ := h7 q y hy
        exact ⟨m', h9, h10, List.mem_cons_of_mem _ h11⟩
    · cases es₁ with
      | nil =>
        obtain ⟨he, rfl⟩ := List.cons.inj he
        cases he
        exact ⟨rfl, [], tr, u, x, p, rfl, fun _ h => (by cases h), fun _ _ h => (by cases h), .refl u, .cons _ h1 h5,
          h2, h3, h4⟩
      | cons e es₁ =>
        obtain ⟨he, he'⟩ := List.cons.inj he
        subst he
        obtain ⟨hc, t₁, t₂, v', y, p', h9, h10, h11, h12, h13, h14⟩ := h8 es₁ c m' es₂ he'
        refine ⟨hc, _ :: t₁, t₂, v', y, p', by rw [h9]; rfl, fun q hq => ?_, fun c' m'' hm => ?_,
          .cons _ h1 h12, h13, h14⟩
        · rcases List.mem_cons.mp hq with hq | hq
          · cases hq
          · exact List.mem_cons_of_mem _ (h10 q hq)
        · rcases List.mem_cons.mp hm with hm | hm
          · cases hm
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (h11 c' m'' hm)

end Gabbro.Core.Lang.M0a
