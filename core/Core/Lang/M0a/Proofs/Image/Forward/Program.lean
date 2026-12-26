module

public import Core.Lang.M0a.Proofs.Front.Fed
public import Core.Lang.M0a.Proofs.Image.Forward.Along
public import Core.Lang.M0a.Proofs.Image.Forward.Books
public import Core.Lang.M0a.Proofs.Image.Forward.Shadow
public import Core.Lang.M0a.Proofs.Image.Live.Goes

/-
  Every run of machine A of an accepted text whose answers are asked for is one of its image on machine S: with a host
  that answers as the outside of A did, and with the same exchanges, marks and end (`prog_forth`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable {r : Ref.Run} {q : Nat} {b : Bool}

theorem open_stays (h : ∀ x ∈ r, x ≠ .crash ∧ x ≠ .crashWarm ∧ ∀ m, x = .recv 0 m → m.qid ≠ q) :
    r.foldl (openStep q) true = true := by
  induction r with
  | nil => rfl
  | cons x r ih =>
    obtain ⟨h1, h2, h3⟩ := h x (.head _)
    have h4 : openStep q true x = true := by
      cases x with
      | crash => exact absurd rfl h1
      | crashWarm => exact absurd rfl h2
      | ask c q' =>
        show (if _ then true else true) = true
        split <;> rfl
      | recv c m => exact if_neg fun h => h3 m (by rw [h.1]) h.2
      | _ => rfl
    rw [List.foldl_cons, h4]
    exact ih fun x hx => h x (.tail _ hx)

/-- A question asked, and since then no crash and no answer to it: it is open. -/
theorem opened_of : ∀ {r : Ref.Run} {j : Nat} {b : Bool}, r[j]? = some (.ask 0 q) →
    (∀ k x, j < k → r[k]? = some x → x ≠ .crash ∧ x ≠ .crashWarm ∧ ∀ m, x = .recv 0 m → m.qid ≠ q) →
    r.foldl (openStep q) b = true
  | [], _, _, h, _ => by cases h
  | x :: r, 0, b, h, h' => by
    cases h
    rw [List.foldl_cons, show openStep q b (.ask 0 q) = true from if_pos ⟨rfl, rfl⟩]
    refine open_stays fun x hx => ?_
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
    exact h' (k + 1) x (Nat.succ_pos k) hk
  | x :: r, j + 1, b, h, h' => by
    rw [List.foldl_cons]
    exact opened_of (r := r) (j := j) h fun k y hk hy => h' (k + 1) y (Nat.succ_lt_succ hk) hy

/-- What the outside answers as the goal says, it answers as the lines need it. -/
theorem asked_of {M : CodeModel} {t : String} {h : Hw} {u₀ u : CSys} {es : List (Option CEv)}
    (ha : M.AnswersAsked t h u₀ es u) : Asked (M.code t) (M.decl t) h u₀ es := by
  intro es₁ m es₂ he
  obtain ⟨j, h1, h2, v, i, q, h3, _, h4, h5, h6, _⟩ := ha es₁ 0 m es₂ he
  exact ⟨opened_of h1 h2, v, i, q, h3, h4, h5, h6⟩

variable {p : Prog}

/-- The text writes a register before it reads it. -/
theorem prog_fed (hp : p.Accepted) : p.code.Fed [] := by
  have := hp.toOk.codeFed p.zero_context
  rwa [p.codeOf_zero] at this

/-- Every start of the text is before its first line. -/
theorem prog_fits (hp : p.Accepted) {h : Hw} (hs : Selected p.text h) : Fits (elaborateText p.text)
    (Decl.ofText p.text) h
    (wordReg p.text) (tempBase p.text) p.code.regs (Mid.first p.code) where
  calm := hp.calm hs
  names := Prog.Ok.names
  form := fun _ _ h => hp.instrForm h
  first := hp.writesFirst
  begins := fun v hb => by
    refine ⟨rfl, ?_, found (wordReg p.text) v, [], (hb.whole _ _ 0).left, nofun,
        ⟨rfl, rfl, nofun, rfl, rfl, rfl⟩, prog_fed hp,
        nofun⟩
    rw [hb.pc]
    exact prog_lies hp

/-- Every question has a number. -/
theorem story_asks (hp : p.Accepted) {l : List (Option Deed)} {u v : Mid} (h : Story (.first p.code) l u)
    (hs : u.Step (some (.ask q)) v) : q ≠ 0 := by
  have h1 := h.went rfl (step_source hs) (hs.went (deed_over hs) went_cut)
  obtain ⟨o, h2⟩ := hp.traceNew Regs.new_zero (R := Regs.zero) h1
  have h3 := ((hp.said h2).2.1 q (by
    rw [asksOf_append]
    exact List.mem_append_right _ (.head _))).2
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp h3
  exact Nat.succ_ne_zero _

theorem own_low : ownBase + (8 * 2 ^ 28 + 4095) ≤ 2 ^ 42 := by
  rw [ownBase]
  exact Nat.le_of_ble_eq_true rfl

variable (M : CodeModel) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory)

include ho in
/-- What the loader maps lies below the first place of a room. -/
theorem loaded_low (hp : p.Accepted) : ∀ q ∈ M.loaded p.text, q.1 + q.2 ≤ 2 ^ 42 := by
  intro q hq
  rw [loaded_text M ho hp] at hq
  split at hq
  · cases hq
  · have h3 : (8 * p.code.slots + 4095) / 4096 * 4096 ≤ 8 * 2 ^ 28 + 4095 :=
      Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hp.small.2.1) _)
    rw [List.mem_singleton.mp hq]
    exact Nat.le_trans (Nat.add_le_add_left h3 _) own_low

include hr ho in
/-- The machine follows the lines of the text. -/
theorem prog_shadow (hp : p.Accepted) {hw : S.SHw} (hh : M.hwOkS p.text hw) : ∃ ro hl, Follower hw.crashes
    (Mid.first p.code)
    (Shadows p.code (treePlan p.code ro hl) p.decls.memory (M.simage p.text) (hostOf M p.text) hw) := by
  have hos := hostOf_ok M hp
  obtain ⟨ro, hro, h1⟩ := typed_low p.number p.main hp.lockless.main [] 0 (fun _ => .num) nofun ⟨rfl, nofun⟩
  have ht : By ro .no p.code := by
    rw [p.code_split hp.no_locks, p.lowBody_main hp.no_locks]
    exact Typed.app (t := .atom .stop .done) ⟨.no, ⟨rfl, rfl⟩, rfl⟩ h1
  have hf : Fine (Sound none p.decls.memory) (fun _ => True) Regs.zero p.code :=
    ⟨fun h => hp.spotSound h, fun _ => trivial⟩
  have hc : Closes p.code := by
    rw [p.code_split hp.no_locks]
    exact closes_app (.atom .stop .done) (Or.inl rfl) p.lowBody.1
  have hs : p.code.slots ≤ 2 ^ 28 := hp.small.2.1
  have hreg : p.code.regCount < 2 ^ 30 := by
    rw [KCode.slots, KCode.tmp, cellRegs] at hs
    omega
  have hl : Slack p.code ro := fun r h => absurd h (hro.2 (fun _ => nofun) r)
  refine ⟨ro, hl, shadow (prog_host M hr ho hp hos hh) (willing _ fun h => absurd h (prog_awake hp.lockless))
    hs ht hf hc
    hl ?_ hreg ?_ id
    (fun h h1 => (h.look hp h1).1) (fun h h1 => h.first hp h1) fun h h1 => story_asks hp h h1⟩
  · have := hp.mapped
    rw [hp.limit_eq, hostWords] at this
    exact Nat.le_trans (Nat.le_add_right _ _) this
  · rw [hos.loads]
    exact loaded_low M ho hp

/-- A step of the one thread, or a crash, is a step of nobody else. -/
theorem mine_own {q : S.SState × S.SEv} (h : Mine q) : Own q.2 := by
  obtain ⟨s, e⟩ := q
  obtain ⟨_, h⟩ := h
  cases e <;> first | exact h | exact trivial | exact h.elim

/-- No party writes a byte. -/
theorem mine_bytes {tr : S.STrace} (h : ∀ q ∈ tr, Mine q) (c : Nat) : sOutsideBytes tr c = [] :=
  List.filterMap_eq_nil_iff.mpr fun q hq => by
    have := (h q hq).2
    obtain ⟨s, e⟩ := q
    cases e <;> first | rfl | exact this.elim

/-- What holds of the state of A after a run. -/
theorem books_run {code : Code} {decl : Decl} {hw : Hw} {D : Domain} {u₀ : CSys} (hc : Calm decl hw)
    (hf : ∀ pc i, code.instr pc = some i → InstrForm i) (h0 : Booked decl D [] u₀.ref) {es : List (Option CEv)}
    (hw' : ∀ es₁ es₂ u, es = es₁ ++ es₂ → ReachesBy (CStep code decl hw) u₀ es₁ u → World decl hw.pageWords u.ref)
    (hg : ∀ c d cap a shp, decl.outside c = true → Step.grant c d cap a shp ∉ emitted CEv.emit es)
    (hs : ∀ c d cap shp, decl.outside c = true → Step.share c d cap shp ∉ emitted CEv.emit es) :
    ∀ u, ReachesBy (CStep code decl hw) u₀ es u → Booked decl D (emitted CEv.emit es) u.ref := by
  induction es using snoc_ind with
  | nil =>
    intro u h
    cases h
    exact h0
  | snoc es e ih =>
    intro v hv
    have he : emitted CEv.emit (es ++ [e]) = emitted CEv.emit es ++ CEv.emit e := by
      rw [emitted_append]
      exact congrArg _ (List.append_nil _)
    rw [he] at hg hs ⊢
    obtain ⟨u, hu, h1⟩ := reaches_snoc hv
    refine event_booked hc hf (hw' es [e] u rfl hu) (ih (fun es₁ es₂ u h => hw' es₁ (es₂ ++ [e]) u (by
      rw [h, List.append_assoc])) (fun c d cap a shp ho hm => hg c d cap a shp ho (List.mem_append_left _ hm))
      (fun c d cap shp ho hm => hs c d cap shp ho (List.mem_append_left _ hm)) u hu) h1
      (fun c d cap a shp ho hm => hg c d cap a shp ho (List.mem_append_right _ hm))
      fun c d cap shp ho hm => hs c d cap shp ho (List.mem_append_right _ hm)

end Gabbro.Core.Lang.M0a.OnS.Forward
