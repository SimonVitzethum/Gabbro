module

public import Core.Trusted.Proofs.Ref.Satisfiable.Base

/-
  What the steps of a run of machine A over a text of the stage look like in the reference state, and what holds of that
  state between them. The guarantees of A follow from this alone.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- A cell as the program and the outside make them: public words, one slot at each. -/
structure Neat (b : Loc) (x : Ref.Cell) : Prop where
  pos : 0 < x.size
  fits : b + x.size ≤ 2 ^ 64
  label : x.label = 0
  kind : x.kind = .data ∨ x.kind = .device
  exec : x.exec = false
  slot : ∀ o, o < x.size → x.layout o = some (0, 1)
  state : x.state = .live ∨ x.state = .freed

/-- The parts of a state the steps of the stage leave alone. -/
def rigid (s : State) := (s.startDom, s.dom, s.durRegion, s.aliases, s.devPending, s.revoked, s.locks,
  s.ticket, s.secretWrites, s.freshFree, s.shapeLab)

/-- What holds of the reference state in every run, with the crashes. -/
structure Tidy (outside : Ctx → Bool) (s : State) : Prop where
  cell : ∀ b x, s.cells b = some x → Neat b x
  owner : ∀ b x, s.cells b = some x → x.owner = s.dom (s.creator b x.gen)
  maker : ∀ b x, s.cells b = some x → x.state = .live →
    s.started (s.creator b x.gen) = true ∨ outside (s.creator b x.gen) = true
  apart : ∀ b d x y, s.cells b = some x → s.cells d = some y → x.state ≠ .freed → y.state ≠ .freed → b ≠ d →
    b + x.size ≤ d ∨ d + y.size ≤ b
  since : ∀ b x, s.cells b = some x → x.state = .live → b ∈ s.sinceStart
  main : s.started 0 = true
  hired : ∀ c, s.started c = true → outside c = false
  rigid : ∃ D, rigid s = (D, D, none, [], [], [], fun _ => none, fun _ _ => none, [], [], 0)
  told : ∀ m ∈ s.received, m.2.label = 0

/-- What a step of the stage does in the state before it; `cs` are the channels and `qs` the questions of the
    program. -/
def Mild (outside : Ctx → Bool) (cs qs : List Nat) (s : State) : Step → Prop
  | .alloc c b n lb kd _ _ ly ex sh =>
      (∀ d x, s.cells d = some x → x.state ≠ .freed → d + x.size ≤ b ∨ b + n ≤ d) ∧
        (∀ x, s.cells b = some x → x.state = .freed) ∧ 0 < n ∧ b + n ≤ 2 ^ 64 ∧ lb = 0 ∧
        (kd = .data ∨ kd = .device) ∧ ex = false ∧ (∀ o, o < n → ly o = some (0, 1)) ∧ (s.started c = true ∨
        outside c = true) ∧ sh = 0
  | .access c via ev a _ =>
      Usable s c via ∧ (∃ x, s.cells via.loc = some x ∧ via.loc ≤ ev.loc ∧ ev.loc < via.loc + x.size) ∧
        (ev.kind.writes = true → via.write = true) ∧ ev.ty = 0 ∧ ev.width = 1 ∧ ev.label = 0 ∧ a = none ∧
        faithfulAt s (.access c via ev a 0) ∧
        (ev.part = {} ∧ (outside c = false → ev.kind ≠ .rmw)) ∧ (outside c = false ∧ s.creator via.loc via.gen = c ∨
          outside c = true ∧ outside (s.creator via.loc via.gen) = true ∧ ev.order = .rlx)
  | .free c via _ sh =>
      outside c = false ∧ Usable s c via ∧ via.write = true ∧ s.creator via.loc via.gen = c ∧ sh = 0
  | .send c m ch rel a => outside c = false ∧ m.label = 0 ∧ rel = false ∧ a = none ∧ ch ∈ cs
  | .ask c q => outside c = false ∧ q ∈ qs ∧ (c, q) ∉ s.askedBy
  | .grant c _ cap a sh =>
      outside c = true ∧ Usable s c cap ∧ outside (s.creator cap.loc cap.gen) = true ∧ a = none ∧ sh = 0
  | .share c _ cap sh => outside c = true ∧ Usable s c cap ∧ outside (s.creator cap.loc cap.gen) = true ∧ sh = 0
  | .endCtx c sh =>
      outside c = false ∧ (∀ b x, s.cells b = some x → x.state = .live → s.creator b x.gen ≠ c) ∧ sh = 0
  | .spawn _ c d => s.started c = false ∧ outside c = false ∧ d = s.dom c
  | .join _ c => s.ended c = true
  | .require _ p => p ∈ s.marked
  | .clause _ h => h = true
  | .recv _ m => m.label = 0
  | .spawnFail .. | .mark .. | .allocFail .. | .tick .. | .touch .. | .flushDev .. | .writeBack _ | .crash | .spec ..
    | .noise .. | .clockJump .. => True
  | _ => False

variable {outside : Ctx → Bool} {cs qs : List Nat} {s t : State} {r : Step}

theorem Tidy.same (h : Tidy outside s) (h1 : t.cells = s.cells) (h2 : t.creator = s.creator)
    (h3 : t.sinceStart = s.sinceStart) (h4 : M0a.rigid t = M0a.rigid s) (h5 : ∀ m ∈ t.received, m.2.label = 0)
    (h6 : ∀ c, s.started c = true → t.started c = true) (h7 : ∀ c, t.started c = true → outside c = false) :
    Tidy outside t := by
  have hd : t.dom = s.dom := congrArg (·.2.1) h4
  exact ⟨by rw [h1]; exact h.cell, by rw [h1, h2, hd]; exact h.owner, by
      rw [h1, h2]; exact fun b x hx hl => (h.maker b x hx hl).imp_left (h6 _),
    by rw [h1]; exact h.apart, by rw [h1, h3]; exact h.since, h6 0 h.main, h7, by rw [h4]; exact h.rigid, h5⟩

theorem Tidy.dom (h : Tidy outside s) : s.startDom = s.dom := by
  obtain ⟨D, h⟩ := h.rigid
  exact (congrArg (·.1) h).trans (congrArg (·.2.1) h).symm
theorem Tidy.own (h : Tidy outside s) : outside 0 = false := h.hired 0 h.main
theorem Tidy.region (h : Tidy outside s) : s.durRegion = none := by
  obtain ⟨D, h⟩ := h.rigid
  exact congrArg (·.2.2.1) h
theorem Tidy.aliases (h : Tidy outside s) : s.aliases = [] := by
  obtain ⟨D, h⟩ := h.rigid
  exact congrArg (·.2.2.2.1) h
theorem Tidy.pending (h : Tidy outside s) : s.devPending = [] := by
  obtain ⟨D, h⟩ := h.rigid
  exact congrArg (·.2.2.2.2.1) h
theorem Tidy.locks (h : Tidy outside s) (l : Lock) : s.locks l = none := by
  obtain ⟨D, h⟩ := h.rigid
  exact congrFun (congrArg (·.2.2.2.2.2.2.1) h) l
theorem Tidy.ticket (h : Tidy outside s) (c : Ctx) (l : Lock) : s.ticket c l = none := by
  obtain ⟨D, h⟩ := h.rigid
  exact congrFun (congrFun (congrArg (·.2.2.2.2.2.2.2.1) h) c) l
theorem Tidy.secrets (h : Tidy outside s) : s.secretWrites = [] := by
  obtain ⟨D, h⟩ := h.rigid
  exact congrArg (·.2.2.2.2.2.2.2.2.1) h
theorem Tidy.fresh (h : Tidy outside s) : s.freshFree = [] := by
  obtain ⟨D, h⟩ := h.rigid
  exact congrArg (·.2.2.2.2.2.2.2.2.2.1) h
theorem Tidy.shape (h : Tidy outside s) : s.shapeLab = 0 := by
  obtain ⟨D, h⟩ := h.rigid
  exact congrArg (·.2.2.2.2.2.2.2.2.2.2) h

/-- A step of public shape leaves the label of the memory shape. -/
theorem Tidy.shaped {sh : Label} (h : Tidy outside s) (hs : sh = 0) :
    M0a.rigid { s with shapeLab := s.shapeLab ||| sh } = M0a.rigid s := by
  rw [M0a.rigid, M0a.rigid, hs, h.shape]
  rfl

/-- A new cell leaves the others as they are. -/
theorem Tidy.alloc {c : Ctx} {b n lb pu k : Nat} {kd : Kind} {ly : Nat → Option (Nat × Nat)} {ex : Bool} {sh : Label}
    (h : Tidy outside s) (hm : Mild outside cs qs s (.alloc c b n lb kd pu k ly ex sh)) :
    Tidy outside (Step.apply s (.alloc c b n lb kd pu k ly ex sh)) := by
  obtain ⟨h1, h2, h3, h4, rfl, hd, rfl, h5, h6, rfl⟩ := hm
  have hk : s.keeps c b n 0 kd false = false := by rw [State.keeps, h.region]
  have hx : ∀ {d x}, (Step.apply s (.alloc c b n 0 kd pu k ly false 0)).cells d = some x →
      (d = b ∧ x = ⟨n, s.dom c, (s.cells b).elim 0 fun cell => cell.gen + 1, 0, kd, pu, .live, ly, false⟩) ∨
        (d ≠ b ∧ s.cells d = some x) := by
    intro d x hx
    by_cases he : d = b
    · exact .inl ⟨he, (Option.some.inj ((if_pos he).symm.trans hx)).symm⟩
    · exact .inr ⟨he, (if_neg he).symm.trans hx⟩
  have hc : ∀ {d g}, d ≠ b → (Step.apply s (.alloc c b n 0 kd pu k ly false 0)).creator d g = s.creator d g :=
    fun he => if_neg fun h => he h.1
  refine ⟨fun d x h7 => ?_, fun d x h7 => ?_, fun d x h7 h8 => ?_, fun d e x y h7 h8 h9 h10 hde => ?_,
    fun d x h7 h8 => ?_, h.main, h.hired, ?_, h.told⟩
  · rcases hx h7 with ⟨rfl, rfl⟩ | ⟨_, h7⟩
    · exact ⟨h3, h4, rfl, hd, rfl, h5, .inl rfl⟩
    · exact h.cell d x h7
  · rcases hx h7 with ⟨rfl, rfl⟩ | ⟨he, h7⟩
    · exact congrArg s.dom (if_pos ⟨rfl, rfl⟩).symm
    · exact (h.owner d x h7).trans (congrArg s.dom (hc he).symm)
  · rcases hx h7 with ⟨rfl, rfl⟩ | ⟨he, h7⟩
    · rw [show (Step.apply s (.alloc c d n 0 kd pu k ly false 0)).creator d _ = c from if_pos ⟨rfl, rfl⟩]
      exact h6
    · rw [show (Step.apply s (.alloc c b n 0 kd pu k ly false 0)).creator d x.gen = _ from hc he]
      exact h.maker d x h7 h8
  · rcases hx h7 with ⟨rfl, rfl⟩ | ⟨he, h7⟩
    · rcases hx h8 with ⟨rfl, rfl⟩ | ⟨_, h8⟩
      · exact absurd rfl hde
      · exact (h1 e y h8 h10).symm
    · rcases hx h8 with ⟨rfl, rfl⟩ | ⟨_, h8⟩
      · exact h1 d x ‹_› h9
      · exact h.apart d e x y h7 h8 h9 h10 hde
  · rcases hx h7 with ⟨rfl, rfl⟩ | ⟨_, h7⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.since d x h7 h8)
  · obtain ⟨D, hD⟩ := h.rigid
    refine ⟨D, Eq.trans ?_ hD⟩
    show (_, _, _, _, _, _, _, _, s.secretWrites.filter _, s.freshFree.filter _, s.shapeLab ||| 0) = _
    rw [h.secrets, h.fresh, M0a.rigid, h.secrets, h.fresh, Nat.or_zero]
    rfl

/-- Cells that end keep all but their state. -/
theorem Tidy.ended {F : Loc → Prop} [DecidablePred F] (h : Tidy outside s)
    (h1 : ∀ b, t.cells b = if F b then (s.cells b).map fun x => { x with state := .freed } else s.cells b)
    (h2 : t.creator = s.creator) (h3 : ∀ b, ¬ F b → b ∈ s.sinceStart → b ∈ t.sinceStart)
    (h4 : M0a.rigid t = M0a.rigid s) (h5 : ∀ m ∈ t.received, m.2.label = 0) (h6 : t.started 0 = true)
    (h7 : ∀ c, t.started c = true → s.started c = true) (h8 : t.started = s.started ∨ ∀ b, F b) :
    Tidy outside t := by
  have hd : t.dom = s.dom := congrArg (·.2.1) h4
  have hx : ∀ {b x}, t.cells b = some x → ∃ y, s.cells b = some y ∧ x.size = y.size ∧ x.gen = y.gen ∧
    x.owner = y.owner ∧
      (x.state = .freed ∨ (¬ F b ∧ x = y)) ∧ (Neat b y → Neat b x) := by
    intro b x hx
    rw [h1] at hx
    split at hx
    · obtain ⟨y, h5, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact ⟨y, h5, rfl, rfl, rfl, .inl rfl, fun h => ⟨h.pos, h.fits, h.label, h.kind, h.exec, h.slot, .inr rfl⟩⟩
    · rename_i hF
      exact ⟨x, hx, rfl, rfl, rfl, .inr ⟨hF, rfl⟩, id⟩
  refine ⟨fun b x h5 => ?_, fun b x h5 => ?_, fun b x h5 hl => ?_, fun b d x y h5 h6 h7 h8 hbd => ?_,
    fun b x h5 h6 => ?_, h6, fun c hc => h.hired c (h7 c hc), by rw [h4]; exact h.rigid, ‹_›⟩
  · obtain ⟨y, h6, _, _, _, _, h7⟩ := hx h5
    exact h7 (h.cell b y h6)
  · obtain ⟨y, h6, _, h7, h8, _⟩ := hx h5
    rw [h8, h7, hd, h2]
    exact h.owner b y h6
  · obtain ⟨y, h6, _, _, _, h7, _⟩ := hx h5
    rcases h7 with h7 | ⟨h7, rfl⟩
    · rw [hl] at h7
      cases h7
    · rcases h8 with h8 | h8
      · rw [h2, h8]
        exact h.maker b x h6 hl
      · exact absurd (h8 b) h7
  · obtain ⟨z, h9, _, _, _, h10, _⟩ := hx h5
    obtain ⟨w, h11, _, _, _, h12, _⟩ := hx h6
    rcases h10 with h10 | ⟨_, rfl⟩
    · exact absurd h10 h7
    · rcases h12 with h12 | ⟨_, rfl⟩
      · exact absurd h12 h8
      · exact h.apart b d x y h9 h11 h7 h8 hbd
  · obtain ⟨y, h7, _, _, _, h8, _⟩ := hx h5
    rcases h8 with h8 | ⟨h8, rfl⟩
    · rw [h6] at h8
      cases h8
    · exact h3 b h8 (h.since b x h7 h6)

/-- The state stays as it should through every step of the stage. -/
theorem Mild.tidy (h : Tidy outside s) (hm : Mild outside cs qs s r) : Tidy outside (r.apply s) := by
  cases r with
  | alloc => exact h.alloc hm
  | access c via ev a d =>
    refine h.same rfl rfl rfl ?_ h.told (fun _ => id) h.hired
    have h1 : ev.label = 0 := hm.2.2.2.2.2.1
    show (_, _, _, _, _, _, _, _, (if (ev.kind.writes && decide (0 < ev.label)) = true then _ else s.secretWrites),
      if ev.kind.writes = true then s.freshFree.filter _ else s.freshFree, s.shapeLab) = _
    rw [h1, if_neg (by rw [decide_eq_false (Nat.lt_irrefl 0), Bool.and_false]; exact Bool.false_ne_true), h.fresh,
    M0a.rigid,
      h.fresh]
    split <;> rfl
  | free c via d sh =>
    exact h.ended (F := (· = via.loc)) (fun b => by
      by_cases hb : b = via.loc
      · rw [if_pos hb, hb]
        exact if_pos rfl
      · rw [if_neg hb]
        exact if_neg hb) rfl (fun _ _ => id) (h.shaped hm.2.2.2.2) h.told h.main (fun _ => id)
        (.inl rfl)
  | crash =>
    refine h.ended (F := fun _ => True) (fun b => by rw [if_pos trivial]; rfl) rfl (fun _ h =>
      absurd trivial h) ?_ nofun rfl (fun c hc => by rw [decide_eq_true_eq.mp hc]; exact h.main)
        (.inr fun _ => trivial)
    obtain ⟨D, hD⟩ := h.rigid
    have h1 : s.ownedSecrets = [] := by rw [State.ownedSecrets, h.secrets]; rfl
    show (s.startDom, s.startDom, s.durRegion, _, _, s.revoked, _, _, s.ownedSecrets, _, s.shapeLab) = _
    rw [h1, hD, ← show s.startDom = D from congrArg (·.1) hD, h.region,
      show s.revoked = [] from congrArg (·.2.2.2.2.2.1) hD, h.shape]
    rfl
  | recv c m =>
    refine h.same rfl rfl rfl rfl (fun x hx => ?_) (fun _ => id) h.hired
    rcases List.mem_append.mp hx with hx | hx
    · exact h.told x hx
    · rw [List.mem_singleton.mp hx]
      exact hm
  | endCtx => exact h.same rfl rfl rfl (h.shaped hm.2.2) h.told (fun _ => id) h.hired
  | grant => exact h.same rfl rfl rfl (h.shaped hm.2.2.2.2) h.told (fun _ => id) h.hired
  | share => exact h.same rfl rfl rfl (h.shaped hm.2.2.2) h.told (fun _ => id) h.hired
  | spawn a c d =>
    obtain ⟨_, h1, rfl⟩ := hm
    have hs : ∀ (f : Ctx → Domain) c, upd f c (f c) = f := fun f c => funext fun x => by
      rw [upd]
      split
      · rename_i h
        rw [h]
      · rfl
    refine h.same rfl rfl rfl ?_ h.told (fun e he => ?_) fun e he => ?_
    · show (upd s.startDom c (s.dom c), upd s.dom c (s.dom c), _) = _
      rw [hs, ← h.dom, hs, h.dom, M0a.rigid, h.dom]
      rfl
    · show upd s.started c true e = true
      rw [upd]
      split
      · rfl
      · exact he
    · replace he : upd s.started c true e = true := he
      rw [upd] at he
      split at he
      · rename_i hec
        rw [hec]
        exact h1
      · exact h.hired e he
  | spawnFail | join | mark | require | send | ask | clause | allocFail | tick | touch | flushDev | writeBack | spec |
      noise | clockJump =>
    exact h.same rfl rfl rfl rfl h.told (fun _ => id) h.hired
  | _ => exact hm.elim

/-- The runs of the stage: a state as it should be, and only its steps from there. -/
structure Mildly (outside : Ctx → Bool) (cs qs : List Nat) (init : State) (run : Run) : Prop where
  first : Tidy outside init
  steps : AllSteps init run (Mild outside cs qs)

theorem Mildly.at_ {init : State} {run : Run} (h : Mildly outside cs qs init run) : ∀ n, Tidy outside
    (init.after (run.take n))
  | 0 => h.first
  | n + 1 => by
    cases hr : run[n]? with
    | none =>
      rw [List.take_succ, hr]
      show Tidy outside (init.after (run.take n ++ []))
      rw [List.append_nil]
      exact h.at_ n
    | some r =>
      rw [← after_take_succ hr]
      exact (h.steps n r hr).tidy (h.at_ n)

end Gabbro.Core.Lang.M0a
