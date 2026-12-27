module

public import Core.Trusted.Platform.S.Live
public import Core.Trusted.Proofs.Platform.S.Satisfiable.SatisfiableSteps
public import Core.Trusted.Proofs.Platform.S.Contract
import all Core.Trusted.Proofs.Platform.S.Satisfiable.SatisfiableSteps

/-
  Steps of an image of one context on S and what each of them shows and tells.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- An image of one context that says it acts in one way. -/
def lineImg (l : List (SInstr × Option SOp)) : SImage := { witImg with
  code := fun a => l[a]?.map Prod.fst
  ann := fun a => l[a]?.bind Prod.snd
  decl := { witImg.decl with deterministic := true } }

theorem prefix_at {α : Type} {l l' : List α} (h : l <+: l' ∨ l' <+: l) {n : Nat} {a b : α} (h1 : l[n]? = some a)
    (h2 : l'[n]? = some b) : a = b := by
  rcases h with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1, h1] at h2; exact Option.some.inj h2
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h2).1, h2] at h1; exact (Option.some.inj h1).symm

/-- Two places a page may be mapped at. -/
theorem two_places : 2 ^ 32 % 2 ^ 64 ≠ 2 ^ 33 % 2 ^ 64 := by
  have p {a : Nat} (h : a < 64) : 2 ^ a % 2 ^ 64 = 2 ^ a := Nat.mod_eq_of_lt (Nat.pow_lt_pow_right Nat.one_lt_two h)
  rw [p (Nat.lt_of_sub_eq_succ rfl), p (Nat.lt_of_sub_eq_succ rfl)]
  exact fun h => nomatch (Nat.pow_right_injective (Nat.le_refl 2) h : 32 = 33)

/-- What a host maps lies below the end of the addresses. -/
theorem half_word {b n : Nat} (h : b + n ≤ 2 ^ 47) : b < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) h)
    (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_of_sub_eq_succ rfl))

theorem mapsKind_two (args : List Nat) : genericContract.io.mapsKind 2 args := .inl rfl

/-- The host may answer a mapping of `n` bytes, the first of its start, with every page it lies on. -/
theorem maps_answer {hist : HostHist} {args : List Nat} {view : Bytes} {mapped : List (Nat × Nat)} {a n : Nat}
    (ha : args.getD 0 0 = n) (h1 : 2 ^ 32 ≤ a) (h2 : a % 4096 = 0) (h3 : a + n ≤ 2 ^ 47)
    (h4 : ∀ a' len', (a', len') ∈ mapped → a + n ≤ a' ∨ a' + len' ≤ a) :
    genericOs.answer hist 2 args view mapped a [] := by
  subst ha
  exact ⟨rfl, .inl ⟨a, h1, h2, h3, h4, rfl⟩⟩

/-- A state whose first thread runs, with nothing on its way. -/
structure Easy (s : SState) (t : Thread) : Prop where
  first : s.threads 0 = some t
  runs : t.done = false
  open' : t.blocked = false
  buf : t.buf = []
  calm : s.stopping = []

section steps

variable {img : SImage} {hw : SHw} {s : SState} {t : Thread}

theorem Easy.set (E : Easy s t) (hb : hw.bufLimit = none) {d : GReg} {v : Nat}
    (hc : img.code t.rip = some (.movRI d v)) (he : (SInstr.movRI d v).encodable = true) :
    ∃ s', SStep img.code genericOs hw s (.exec 0 t.rip) s' ∧ Easy s' (t.set d v).next ∧ s'.starts = s.starts ∧
      s'.mapped = s.mapped ∧ s'.hist = s.hist ∧ s'.offer = s.offer :=
  ⟨_, .exec E.first E.runs E.open' hc he (.movRI d v) (fun n h => by rw [hb] at h; cases h) (fun h => by cases h)
    (fun _ _ _ h => by cases h) (by rw [E.calm]; exact List.not_mem_nil),
    ⟨rfl, E.runs, E.open', E.buf, E.calm⟩, rfl, rfl, rfl, rfl⟩

theorem Easy.map (E : Easy s t) (hb : hw.bufLimit = none) (hc : img.code t.rip = some .syscall)
    (ha : t.reg .rax = 2) {n b : Nat} (hn : t.args.getD 0 0 = n) (h1 : 2 ^ 32 ≤ b) (h2 : b % 4096 = 0)
    (h3 : b + n ≤ 2 ^ 47) (h4 : ∀ a' len', (a', len') ∈ s.mapped → b + n ≤ a' ∨ a' + len' ≤ b) :
    ∃ s' t', SStep img.code genericOs hw s (.call 0 2 t.args b []) s' ∧ Easy s' t' ∧ s'.starts = s.starts ∧
      s'.mapped = (b, n) :: s.mapped ∧ t'.rip = t.rip + 1 ∧ t'.entry = t.entry ∧ t'.reg .rax = word b ∧
      ∀ q, q ≠ .rax → q ≠ .rcx → q ≠ .r11 → t'.reg q = word (t.reg q) := by
  have m : genericOs.maps 2 t.args b = some (b, n) := by
    show (if _ then some (b, t.args.getD 0 0) else none) = _
    rw [← hn]
    exact if_pos ⟨.inl rfl, h1, h2, by rw [if_pos rfl, hn]; exact h3⟩
  have S := SStep.call (code := img.code) (os := genericOs) (hw := hw) (r := b) (ps := []) E.first E.runs hc
    (by rw [ha]; exact nofun) (by rw [ha]; exact nofun) (fun n h => by rw [hb] at h; cases h)
    (by rw [ha]; exact nofun) (half_word h3)
    (fun _ h => by cases h) (by rw [ha]; exact maps_answer hn h1 h2 h3 h4)
    (by rw [E.calm]; exact List.not_mem_nil) (by rw [ha]; exact nofun)
  rw [ha] at S
  have hx : genericOs.exits 2 = false := rfl
  refine ⟨_, _, S, ⟨rfl, ?_, rfl, ?_, ?_⟩, rfl, ?_, rfl, rfl, ?_, fun q q1 q2 q3 => ?_⟩
  · show genericOs.exits (t.reg .rax) = false
    rw [ha]; rfl
  · show (if _ then [] else t.buf ++ []) = []
    rw [E.buf]; split <;> rfl
  · unfold callState SState.stopped
    dsimp only
    rw [ha]; exact E.calm
  · unfold callState
    dsimp only
    rw [ha, m]
  · rfl
  · exact (if_neg q3).trans ((if_neg q2).trans ((if_neg q1)))

theorem Easy.tag (E : Easy s t) (hb : hw.bufLimit = none) {d k a : GReg}
    (hc : img.code t.rip = some (.mac d k a)) (he : (SInstr.mac d k a).encodable = true) :
    ∃ s' t', SStep img.code genericOs hw s (.exec 0 t.rip) s' ∧ Easy s' t' ∧ s'.mapped = s.mapped ∧
      t'.rip = t.rip + 1 ∧ t'.entry = t.entry ∧ t'.reg d = word (hw.mac (hw.keyOf (t.reg k) s.starts) (t.reg a)) ∧
      ∀ q, q ≠ d → q ≠ .rcx → q ≠ .r11 → t'.reg q = t.reg q :=
  ⟨_, _, .exec E.first E.runs E.open' hc he (.mac d k a (0, 0, t.flags)) (fun n h => by rw [hb] at h; cases h)
    (fun h => by cases h) (fun _ _ _ h => by cases h) (by rw [E.calm]; exact List.not_mem_nil),
    ⟨rfl, E.runs, E.open', E.buf, E.calm⟩, rfl, rfl, rfl, if_pos rfl,
    fun q h1 h2 h3 => (if_neg h1).trans ((if_neg h3).trans (if_neg h2))⟩

theorem Easy.send (E : Easy s t) (hb : hw.bufLimit = none) (hc : img.code t.rip = some .syscall)
    (ha : t.reg .rax = 1) (h8 : t.reg .r8 = 0) :
    ∃ s', SStep img.code genericOs hw s (.call 0 1 t.args ((t.reg .rdi + t.reg .rsi) % 2 ^ 64) []) s' := by
  have S := SStep.call (code := img.code) (os := genericOs) (hw := hw) (r := (t.reg .rdi + t.reg .rsi) % 2 ^ 64)
    (ps := []) E.first E.runs hc (by rw [ha]; exact nofun) (by rw [ha]; exact nofun)
    (fun n h => by rw [hb] at h; cases h) (by rw [ha]; exact nofun) (Nat.mod_lt _ (Nat.two_pow_pos 64))
    (fun _ h => by cases h) (by
      rw [ha]
      refine ⟨rfl, ?_⟩
      show _ = if covered s.mapped (t.reg .r10) (t.reg .r8) = true then (t.reg .rdi + t.reg .rsi +
        ((List.range (t.reg .r8)).map _).sum) % 2 ^ 64 else _
      rw [h8]
      rfl)
    (by rw [E.calm]; exact List.not_mem_nil) (by rw [ha]; exact nofun)
  rw [ha] at S
  exact ⟨_, S⟩

end steps

/-- The start of a run under the generic host. -/
theorem easy_start : Easy (SState.start genericOs) (Thread.start genericOs.startRegs genericOs.startFlags) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

section record

variable {img : SImage} {tr tr' : STrace} {i k rip c n v : Nat} {s : SState} {t : Thread} {d : GReg}

theorem ctx_at {e : SEv} (h : tr[i]? = some (s, e)) (ht : s.threads k = some t) :
    tr.ctx img i k = img.decl.ctxOf t.entry := by
  unfold STrace.ctx STrace.threadAt
  rw [h]
  show (s.threads k).bind _ = _
  rw [ht]
  rfl

/-- A move of a number shows its mark alone. -/
theorem record_set (h : tr[i]? = some (s, .exec k rip)) (hn : tr.startOf i = n) (ht : s.threads k = some t)
    (hc : img.code rip = some (.movRI d v)) (hx : img.decl.ctxOf t.entry = some c) :
    recordIn img tr tr' c n i = (opIn img tr tr' n i).map fun o => (some o, 0, [], 0, []) := by
  unfold recordIn
  rw [if_pos hn, show tr.thread i = some k by unfold STrace.thread; rw [h]; rfl]
  dsimp only
  rw [ctx_at h ht, if_pos hx, h]
  dsimp only
  rw [ht, hc]

theorem record_mark {o : SOp} (h : tr[i]? = some (s, .exec k rip)) (hn : tr.startOf i = n) (ht : s.threads k = some t)
    (hc : img.code rip = some (.movRI d v)) (ha : img.ann rip = some o) (hx : img.decl.ctxOf t.entry = some c) :
    ∃ w, recordIn img tr tr' c n i = some w := by
  refine ⟨(some ((o.read t).told (placed img tr tr' n i)), 0, [], 0, []), (record_set h hn ht hc hx).trans ?_⟩
  unfold opIn STrace.op
  rw [h]
  dsimp only
  rw [ha]
  show Option.map _ (Option.map _ ((s.threads k).map fun t => o.read t)) = _
  rw [ht]
  rfl

theorem record_call {m r : Nat} {args : List Nat} {ps : List Pending} (h : tr[i]? = some (s, .call k m args r ps))
    (hn : tr.startOf i = n) (ht : s.threads k = some t) (hx : img.decl.ctxOf t.entry = some c) :
    ∃ v, recordIn img tr tr' c n i = some v := by
  unfold recordIn
  rw [if_pos hn, show tr.thread i = some k by unfold STrace.thread; rw [h]; rfl]
  dsimp only
  rw [ctx_at h ht, if_pos hx, h]
  exact ⟨_, rfl⟩

/-- A move of a number tells nothing. -/
theorem input_set (h : tr[i]? = some (s, .exec k rip)) (ht : s.threads k = some t)
    (hc : img.code rip = some (.movRI d v)) : inputIn img tr tr' c n i = none := by
  unfold inputIn
  split
  · rw [h]
    dsimp only
    rw [ht, hc]
  · rfl

/-- A mapping of memory tells that it succeeded. -/
theorem input_map {r : Nat} {args : List Nat} (h : tr[i]? = some (s, .call k 2 args r []))
    (hn : tr.startOf i = n) (ht : s.threads k = some t) (hx : img.decl.ctxOf t.entry = some c)
    (hio : img.io = genericContract.io) (hm : (genericContract.io.maps 2 args r).isSome) :
    inputIn img tr tr' c n i = some (0, [], 1, []) := by
  unfold inputIn
  rw [if_pos hn, h]
  dsimp only
  rw [ht, if_pos (show ((some t).bind fun t => img.decl.ctxOf t.entry) = some c from hx), hio, if_neg (show ¬
      genericContract.io.spawns 2 = true from nofun),
    if_pos (show (genericContract.io.input 2 args).isNone ∧ genericContract.io.mapsKind 2 args from ⟨rfl, .inl rfl⟩),
    if_pos hm]
  rfl

theorem record_plain (h : tr[i]? = some (s, .exec k rip)) (hn : tr.startOf i = n) (ht : s.threads k = some t)
    (hc : ∀ o, img.code rip = some o → (∃ d k a, o = .mac d k a)) (ha : img.ann rip = none)
    (hx : (img.code rip).isSome) : recordIn img tr tr' c n i = none := by
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨d, q, a, rfl⟩ := hc o ho
  have z : opIn img tr tr' n i = none := by
    unfold opIn STrace.op
    rw [h]
    dsimp only
    rw [ha]
    rfl
  unfold recordIn
  rw [if_pos hn, show tr.thread i = some k by unfold STrace.thread; rw [h]; rfl]
  dsimp only
  split
  · rw [h]
    dsimp only
    rw [ht, ho, z]
    rfl
  · rfl

theorem input_plain (h : tr[i]? = some (s, .exec k rip)) (ht : s.threads k = some t) {d q a : GReg}
    (hc : img.code rip = some (.mac d q a)) : inputIn img tr tr' c n i = none := by
  unfold inputIn
  split
  · rw [h]
    dsimp only
    rw [ht, hc]
  · rfl

/-- A call that sends shows its words; it tells its answer. -/
theorem record_send {r : Nat} {args : List Nat} {ps : List Pending} (h : tr[i]? = some (s, .call k 1 args r ps))
    (hn : tr.startOf i = n) (ht : s.threads k = some t) (hx : img.decl.ctxOf t.entry = some c) :
    ∃ o r' l, recordIn img tr tr' c n i = some (o, 1, argsIn img tr tr' n i 1 args, r', l) := by
  unfold recordIn
  rw [if_pos hn, show tr.thread i = some k by unfold STrace.thread; rw [h]; rfl]
  dsimp only
  rw [ctx_at h ht, if_pos hx, h]
  exact ⟨_, _, _, rfl⟩

theorem input_send {r : Nat} {args : List Nat} (h : tr[i]? = some (s, .call k 1 args r []))
    (hn : tr.startOf i = n) (ht : s.threads k = some t) (hx : img.decl.ctxOf t.entry = some c)
    (hio : img.io = genericContract.io) : inputIn img tr tr' c n i = some (0, [], r, []) := by
  unfold inputIn
  rw [if_pos hn, h]
  dsimp only
  rw [ht, if_pos (show ((some t).bind fun t => img.decl.ctxOf t.entry) = some c from hx), hio,
    if_neg (show ¬ genericContract.io.spawns 1 = true from nofun),
    if_neg (show ¬ ((genericContract.io.input 1 args).isNone ∧ genericContract.io.mapsKind 1 args) from
      fun h => h.2.elim nofun nofun)]
  rfl

theorem record_other {e : SEv} (h : tr[i]? = some (s, e)) (hk : tr.thread i = some k) (ht : s.threads k = some t)
    (hx : img.decl.ctxOf t.entry ≠ some c) : recordIn img tr tr' c n i = none := by
  unfold recordIn
  split
  · rw [hk]
    dsimp only
    rw [ctx_at h ht, if_neg hx]
  · rfl

theorem input_other {m r : Nat} {args : List Nat} {ps : List Pending} (h : tr[i]? = some (s, .call k m args r ps))
    (ht : s.threads k = some t) (hx : img.decl.ctxOf t.entry ≠ some c) : inputIn img tr tr' c n i = none := by
  unfold inputIn
  split
  · rw [h]
    dsimp only
    rw [ht, if_neg (show ¬ ((some t).bind fun t => img.decl.ctxOf t.entry) = some c from hx)]
  · rfl

theorem told_none (h : inputIn img tr tr' c n i = none) (h' : recordIn img tr tr' c n i = none) :
    (match inputIn img tr tr' c n i with
      | some v => some (some v)
      | none => (recordIn img tr tr' c n i).map fun _ => none) = none := by
  rw [h, h']; rfl

theorem told_some {v} (h : inputIn img tr tr' c n i = some v) :
    (match inputIn img tr tr' c n i with
      | some v => some (some v)
      | none => (recordIn img tr tr' c n i).map fun _ => none) = some (some v) := by
  rw [h]

theorem told_blank {v} (h : inputIn img tr tr' c n i = none) (h' : recordIn img tr tr' c n i = some v) :
    (match inputIn img tr tr' c n i with
      | some v => some (some v)
      | none => (recordIn img tr tr' c n i).map fun _ => none) = some none := by
  rw [h, h']; rfl

end record

end Gabbro.Core.S
