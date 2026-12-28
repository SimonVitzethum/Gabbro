module

public import Core.Trusted.Axiomatic.Reach
public import Core.Trusted.Axiomatic.Secrecy
public import Core.Trusted.Decl.WellFormed
public import Core.Trusted.Platform.S.Legs2
public import Core.Trusted.Properties2

/-
  Channels have an identity apart from their level: the number of a channel names it, the text declares its party and its
  level, and the legs read the level from there. What a channel carries its party may see, its party sees every send on
  it, a channel the text does not declare hides nothing and no context of the program may use it, and two channels of one
  level stay two. Who answers a question is no part of the model: every answer the outside may give it may give with any
  word, whatever party the text declares for the question.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Reading the last entry that matches a key out of a list gives a matching entry of the list. -/
theorem foldl_last_mem {α β : Type} (f : α → Option β) :
    ∀ (ls : List α) (o : Option β) (b : β), ls.foldl (fun o d => (f d).or o) o = some b →
      o = some b ∨ ∃ d ∈ ls, f d = some b
  | [], _, _, h => Or.inl h
  | d :: ls, o, b, h => by
    rcases foldl_last_mem f ls _ b h with h' | ⟨d', hm, hf⟩
    · change (f d).or o = some b at h'
      cases hd : f d with
      | none => rw [hd] at h'; exact Or.inl h'
      | some x => rw [hd] at h'; exact Or.inr ⟨d, List.mem_cons_self, hd.trans h'⟩
    · exact Or.inr ⟨d', List.mem_cons_of_mem _ hm, hf⟩

/-- An entry in the list makes the read succeed. -/
theorem foldl_last_isSome {α β : Type} (f : α → Option β) :
    ∀ (ls : List α) (o : Option β), (o.isSome = true ∨ ∃ d ∈ ls, (f d).isSome = true) →
      (ls.foldl (fun o d => (f d).or o) o).isSome = true
  | [], _, h => h.elim id fun ⟨_, hm, _⟩ => absurd hm List.not_mem_nil
  | d :: ls, o, h => by
    refine foldl_last_isSome f ls _ ?_
    rcases h with h | ⟨d', hm, hf⟩
    · exact Or.inl (by rw [Option.isSome_or, h, Bool.or_true])
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact Or.inl (by rw [Option.isSome_or, hf, Bool.true_or])
      · exact Or.inr ⟨d', hm, hf⟩

/-- The party and level a declaration gives channel `n`. -/
def DeclLine.channelOf (n : Nat) : DeclLine → Option (Ctx × Nat)
  | .channel n' p l => if n' = n then some (p, l) else none
  | _ => none

/-- The channel map of a text reads the text's `declare channel` lines. -/
theorem channel_ofText (text : String) (n : Nat) :
    (Decl.ofText text).channel n = (declLines text).foldl (fun o d => (d.channelOf n).or o) none := by
  show (declLines text).foldl _ none = _
  congr 1
  funext o d
  cases d with
  | channel n' p l =>
    show (if n' = n then some (p, l) else o) = (if n' = n then some (p, l) else none).or o
    split <;> rfl
  | _ => rfl

/-- A declaration is in the list of declarations of a text when its line is read. -/
theorem mem_declLines {text : String} {d : DeclLine} : d ∈ declLines text ↔ some d ∈ declsOf text := by
  constructor
  · intro h
    obtain ⟨o, ho, hd⟩ := List.mem_filterMap.mp h
    have : o = some d := hd
    exact this ▸ ho
  · exact fun h => List.mem_filterMap.mpr ⟨_, h, rfl⟩

/-- What the channel map says stands in the text. -/
theorem declared_of_channel {text : String} {n l : Nat} {p : Ctx} (h : (Decl.ofText text).channel n = some (p, l)) :
    some (DeclLine.channel n p l) ∈ declsOf text := by
  rw [channel_ofText] at h
  rcases foldl_last_mem _ _ _ _ h with h | ⟨d, hm, hd⟩
  · cases h
  · cases d with
    | channel n' p' l' =>
      change (if n' = n then some (p', l') else none) = some (p, l) at hd
      split at hd
      · next hn => cases hd; cases hn; exact mem_declLines.mp hm
      · cases hd
    | _ => cases hd

/-- A declared channel has a party and a level. -/
theorem channel_isSome {text : String} {n l : Nat} {p : Ctx} (h : some (DeclLine.channel n p l) ∈ declsOf text) :
    ((Decl.ofText text).channel n).isSome = true := by
  rw [channel_ofText]
  refine foldl_last_isSome _ _ _ (Or.inr ⟨_, mem_declLines.mpr h, ?_⟩)
  show (if n = n then some (p, l) else none).isSome = true
  rw [if_pos rfl]
  rfl

/-- In a well-formed text the party of a declared channel may read what the channel carries: an outside party by its
    clearance, a declared device by the level of the domain it runs in. -/
theorem channel_party_reads {text : String} (hwf : DeclsWellFormed text) {n l : Nat} {p : Ctx}
    (h : (Decl.ofText text).channel n = some (p, l)) :
    (∃ k, some (DeclLine.outside p k) ∈ declsOf text ∧ Flows l k) ∨
      ∃ dv ps, some (DeclLine.device dv p ps) ∈ declsOf text ∧ Flows l (levelOfText text (domainsOfText text p)) := by
  have hc := declared_of_channel h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hch, -⟩ := hwf
  exact (hch n p l hc).2.2.2

/-- The level of a declared channel. -/
theorem channelLevel_of {d : Decl} {n l : Nat} {p : Ctx} (h : d.channel n = some (p, l)) : d.channelLevel n = l := by
  show (d.channel n).elim 0 Prod.snd = l
  rw [h]
  rfl

/-- A label within the level of a channel is within every level its party reads. -/
theorem Flows.within {a b c : Nat} (h₁ : Flows a b) (h₂ : Flows b c) : Flows a c := by
  show a &&& c = a
  rw [← h₁, Nat.and_assoc, h₂]

/-- In a run of A without downward flow, a send on a declared channel carries only what every level that contains the
    channel's level may read, whatever number the channel has. -/
theorem send_within_channel {d : Decl} {init : State} {run : Run} (h : NoDownFlow d.channelLevel init run) {k : Nat}
    {c : Ctx} {m : Msg} {ch : Nat} {r : Bool} {a : Option Msg} (hk : run[k]? = some (.send c m ch r a)) {p : Ctx}
    {l κ : Nat} (hch : d.channel ch = some (p, l)) (hκ : Flows l κ) : Flows m.label κ := by
  have := h k _ hk
  exact Flows.within (channelLevel_of hch ▸ this) hκ

/-- A channel the text does not declare is public: what is sent on it carries no secret. -/
theorem send_undeclared_public {d : Decl} {init : State} {run : Run} (h : NoDownFlow d.channelLevel init run) {k : Nat}
    {c : Ctx} {m : Msg} {ch : Nat} {r : Bool} {a : Option Msg} (hk : run[k]? = some (.send c m ch r a))
    (hch : d.channel ch = none) : m.label = 0 := by
  have h' : Flows m.label ((d.channel ch).elim 0 Prod.snd) := h k _ hk
  rw [hch] at h'
  exact h'.symm.trans (Nat.and_zero _)

/-- A run of A in which a context of the program sends on a channel the text does not declare breaks the reach leg. -/
theorem undeclared_send_refused {d : Decl} {init : State} {run : Run} {k : Nat} {c : Ctx} {m : Msg} {ch : Nat} {r : Bool}
    {a : Option Msg} (hk : run[k]? = some (.send c m ch r a)) (ho : d.outside c = false) (hch : d.channel ch = none) :
    ¬ ReachKept d init run := fun h => by
  have := (h k _ hk).1 ho
  rw [hch] at this
  cases this

/-- A run of A in which a context of the program asks a question that is not random and that no declared party answers
    breaks the reach leg. -/
theorem undeclared_ask_refused {d : Decl} {init : State} {run : Run} {k : Nat} {c : Ctx} {q : Nat}
    (hk : run[k]? = some (.ask c q)) (ho : d.outside c = false) (hr : d.random q = []) (hch : d.channel q = none) :
    ¬ ReachKept d init run := fun h => by
  have := (h k _ hk).1 hr ho
  rw [hch] at this
  cases this

/-- Two channels of one level stay two: a release declared on channel `1` allows none on channel `2`, though both are
    public. -/
theorem channels_of_one_level_differ (d : Decl) (h : d.release = fun _ ch => ch == 1)
    (hc : d.channel = fun n => if n = 1 then some (5, 0) else if n = 2 then some (6, 0) else none) (init : State)
    (m : Msg) : d.channelLevel 1 = d.channelLevel 2 ∧ ReleasesDeclared d init [.send 0 m 1 true none] ∧
      ¬ ReleasesDeclared d init [.send 0 m 2 true none] := by
  refine ⟨?_, ⟨fun k st hk => ?_, fun c i j _ => ?_⟩, fun hr => ?_⟩
  · show (d.channel 1).elim 0 Prod.snd = (d.channel 2).elim 0 Prod.snd
    rw [hc]
    rfl
  · cases k with
    | zero =>
      cases hk
      intro _
      rw [h]
      rfl
    | succ k => cases hk
  · refine Nat.le_trans (Nat.le_of_eq (List.countP_eq_zero.mpr fun k hk => ?_)) (Nat.zero_le _)
    cases k with
    | zero =>
      show ¬ ((decide (i ≤ 0 ∧ 0 < j) && false) = true)
      rw [Bool.and_false]
      exact Bool.false_ne_true
    | succ k => exact absurd (List.mem_range.mp hk) (Nat.not_lt.mpr (Nat.le_add_left 1 k))
  · have := hr.1 0 _ rfl rfl
    rw [h] at this
    cases this

/-- An answer the outside may give it may give with any other word too, whatever party the question is declared for. -/
theorem any_answer_whoever_is_declared {decl : Decl} {hw : Hw} {conf : Ctx → Bool} {faults crashes : Bool} {s : State}
    {c : Ctx} {m : Msg} (h : OutsideStep decl hw conf faults crashes s (.recv c m)) {w : Nat} (hw' : w < 2 ^ 64)
    (channel : Nat → Option (Ctx × Nat)) :
    OutsideStep { decl with channel := channel } hw conf faults crashes s (.recv c { m with payload := w }) :=
  ⟨h.1, h.2.1, hw', h.2.2.2⟩

/-- What arrives on a channel is at least as secret as the declared level of the channel, whether the text labels the
    question or not: an answer from a party of level `1` never leaves by a channel of level `0` unmarked. -/
theorem answer_level (text : String) (q : Nat) :
    (Decl.ofText text).channelLevel q &&& (Decl.ofText text).qlabel q = (Decl.ofText text).channelLevel q := by
  show ((channelOfText text q).elim 0 Prod.snd) &&& (_ ||| (channelOfText text q).elim 0 Prod.snd) =
    (channelOfText text q).elim 0 Prod.snd
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, Nat.testBit_or]
  cases Nat.testBit ((channelOfText text q).elim 0 Prod.snd) i
  · exact Bool.false_and _
  · rw [Bool.or_true, Bool.and_true]

end Gabbro.Core.Ref

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- As over A: a send in an execution without downward flow carries only what every level that contains the level of its
    channel may read. -/
theorem send_within_channelB {x : Execution} {d : Decl} (h : NoDownFlow x d.channelLevel) {i : Nat} {c : Ctx}
    {m : Message} {ch : Nat} {r : Bool} {a : Option Nat} (hi : x.event i = some (.send c m ch r a)) {p : Ctx}
    {l κ : Nat} (hch : d.channel ch = some (p, l)) (hκ : Flows l κ) : Flows m.label κ :=
  Ref.Flows.within (channelLevel_of hch ▸ h i c m ch r a hi) hκ

/-- The party of a channel sees every send of the program on it: an observer whose level contains a level `κ` that the
    channel's level flows to (the clearance of its party, `channel_party_reads`) observes the send. -/
theorem party_sees_send (x : Execution) (hw : Hw) (outside conf : Ctx → Bool) (clearance : Ctx → Nat)
    (release : Ctx → Nat → Bool) (d : Decl) (ℓ i c : Nat) (m : Message) (ch : Nat) (r : Bool) (a : Option Nat)
    (ho : outside c = false) {p : Ctx} {l κ : Nat} (hch : d.channel ch = some (p, l)) (hκ : Flows l κ)
    (hℓ : Flows κ ℓ) : x.obsOf hw outside conf clearance release d.channelLevel ℓ i (some (.send c m ch r a)) =
      some (.sent c ch m.qid (if r = true ∧ release c ch = true then 0 else m.payload)) := by
  show ite _ _ _ = _
  exact if_pos ⟨ho, channelLevel_of hch ▸ Ref.Flows.within hκ hℓ⟩

/-- A send on a channel the text does not declare is seen at every level: nothing hides there. -/
theorem undeclared_send_seen (x : Execution) (hw : Hw) (outside conf : Ctx → Bool) (clearance : Ctx → Nat)
    (release : Ctx → Nat → Bool) (d : Decl) (ℓ i c : Nat) (m : Message) (ch : Nat) (r : Bool) (a : Option Nat)
    (ho : outside c = false) (hch : d.channel ch = none) :
    x.obsOf hw outside conf clearance release d.channelLevel ℓ i (some (.send c m ch r a)) =
      some (.sent c ch m.qid (if r = true ∧ release c ch = true then 0 else m.payload)) := by
  show ite _ _ _ = _
  refine if_pos ⟨ho, ?_⟩
  show Flows ((d.channel ch).elim 0 Prod.snd) ℓ
  rw [hch]
  exact Nat.zero_and ℓ

/-- As over A: an execution in which a context of the program sends on an undeclared channel breaks the reach leg. -/
theorem undeclared_send_refusedB {x : Execution} {reach : Ctx → Option (List Nat × List Nat)} {outside : Ctx → Bool}
    {channel : Nat → Option (Ctx × Nat)} {random : Nat → List Nat} {i : Nat} {c : Ctx} {m : Message} {ch : Nat}
    {r : Bool} {a : Option Nat} (hi : x.event i = some (.send c m ch r a)) (ho : outside c = false)
    (hch : channel ch = none) : ¬ x.ReachKept reach outside channel random := fun h => by
  have := (h i _ hi).1 ho
  rw [hch] at this
  cases this

end Gabbro.Core.Axiomatic

namespace Gabbro.Core.S

/-- As over A and B: an image that outputs on a channel its text does not declare breaks the reach leg of S. -/
theorem undeclared_output_refused {tr : STrace} {img : SImage} {i k ch q v : Nat} (ho : tr.output img i k ch q v)
    (hch : img.decl.channel ch = none) : ¬ ReachKept tr img := fun h => by
  have := h.1 i k ch q v ho
  rw [hch] at this
  cases this

/-- As over A: an input the host may answer it may answer with any other word, and its contract knows no channel. -/
theorem any_word_answered {c : OsContract} {os : Os} (h : OsOk c os) {hist : HostHist} {n : Nat} {args : List Nat}
    {view : Bytes} {mapped : List (Nat × Nat)} {r w : Nat} {ps : List Pending} (hi : (c.io.input n args).isSome)
    (ha : os.answer hist n args view mapped r ps)
    (hr : ∀ a len, c.io.reads n args = some (a, len) → covered mapped a len = true) (hw : w < 2 ^ 64) :
    os.answer hist n args view mapped w [] :=
  h.inputsFree hist n args view view mapped r w ps [] hi ha hr hw (fun _ hp => absurd hp List.not_mem_nil) (.inr rfl)

end Gabbro.Core.S
