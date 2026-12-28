module

public import Core.Lang.M0a.Proofs.Image.Compare.Veil.Known
public import Core.Trusted.Proofs.Platform.S.Whole.Buffered

/-
  What `VeiledSecure` asks of an image can be met by one that receives a secret: a program that asks a question above
  the level of the observer and ends keeps all of it, under every host of the contract.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- Ask the question `1` without a word sent along, and end. -/
def askCode (a : Nat) : Option SInstr :=
  [SInstr.movRI .rax 0, .movRI .rdi 1, .syscall, .movRI .rax 4, .syscall][a]?

/-- The levels of `askCode`: the answer is above the observer until the next word stands in its register. -/
def askLevel (a : Nat) : Level where
  pub r := !(a == 3 && r == .rax) && decide (a < 5)
  flags := decide (a < 5)
  val r := if a = 1 ∨ a = 2 then if r = .rax then some 0 else none else
    if a = 4 then if r = .rax then some 4 else none else none

/-- The image of `askCode` with the declarations `D`. -/
def askImage (D : SDecl) : SImage := { code := askCode, ann := fun _ => none, decl := D, io := blindContract.io }

variable {D : SDecl} {os : Os} {hw : SHw} {c : OsContract} {ℓ : Nat}

theorem askCode_cases {a : Nat} {i : SInstr} (h : askCode a = some i) :
    (a = 0 ∧ i = .movRI .rax 0) ∨ (a = 1 ∧ i = .movRI .rdi 1) ∨ (a = 2 ∧ i = .syscall) ∨
      (a = 3 ∧ i = .movRI .rax 4) ∨ (a = 4 ∧ i = .syscall) := by
  match a, h with
  | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  | 1, h => exact .inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)
  | 2, h => exact .inr (.inr (.inl ⟨rfl, (Option.some.inj h).symm⟩))
  | 3, h => exact .inr (.inr (.inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)))
  | 4, h => exact .inr (.inr (.inr (.inr ⟨rfl, (Option.some.inj h).symm⟩)))
  | _ + 5, h => cases h

theorem ask_calls {a : Nat} (h : askCode a = some .syscall) : a = 2 ∨ a = 4 := by
  rcases askCode_cases h with ⟨_, h⟩ | ⟨_, h⟩ | h | ⟨_, h⟩ | h
  · cases h
  · cases h
  · exact .inl h.1
  · cases h
  · exact .inr h.1

theorem ask_veil : Veil (askImage D) (fun _ => true) askLevel := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a i h
    rcases askCode_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact trivial
  · intro a i h _
    rcases askCode_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨fun r h => ?_, fun _ => rfl, fun r v h => ?_⟩ <;> cases r <;>
        first | rfl | (cases h; done) | (cases h; rfl)
  · intro a k h
    rcases askCode_cases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · intro a cc k h
    rcases askCode_cases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · intro a i h hw
    rcases askCode_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hw
  · intro a i h hw
    rcases askCode_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hw
  · exact fun _ => rfl
  · exact fun _ _ => rfl
  · intro a h
    rcases ask_calls h with rfl | rfl <;> exact fun _ => rfl
  · intro a h r _
    rcases ask_calls h with rfl | rfl <;> cases r <;> rfl
  · intro a h
    rcases ask_calls h with rfl | rfl <;> exact .inl rfl
  · intro a h r _
    rcases ask_calls h with rfl | rfl <;> cases r <;> rfl

/-- Every call of a run asks or ends. -/
theorem ask_number {s s' : SState} {k n r : Nat} {args : List Nat} {ps : List Pending} (h : Known askLevel s)
    (hx : SStep askCode os hw s (.call k n args r ps) s') : n = 0 ∨ n = 4 := by
  cases hx with
  | call h1 h2 h3 =>
    have h4 := h _ _ h1 h2
    rcases ask_calls h3 with h5 | h5 <;> rw [h5] at h4
    · exact .inl (h4 .rax 0 rfl).1
    · exact .inr (h4 .rax 4 rfl).1

/-- Every run of `askCode` keeps to its levels, where the text declares no party outside. -/
theorem ask_veiled (hp : ∀ p, D.outside p = false ∧ D.device p = false) (hc : c.io = blindContract.io)
    (hs : c.spawnCall = 3) (ho : OsOk c os) (hq : Quiet hw) {tr : STrace} (h : Runs (askImage D) os hw tr) :
    Veiled (askImage D) ℓ (fun _ => true) askLevel tr := by
  obtain ⟨⟨f, hr⟩, hk⟩ := h
  have hst : ∀ s e, Known askLevel s → (s, e) ∈ tr → (∃ s', SStep askCode os hw s e s') →
      Starts (askImage D) askLevel e := by
    rintro s e h - ⟨s', h1⟩ k n args r ps rfl h2
    rcases ask_number h h1 with rfl | rfl <;> cases h2
  have hn := run_known (ask_veil (D := D)) ho rfl hc hs hq hr (known_start (ask_veil (D := D)) os) hst
  have call : ∀ {i : Nat} {s : SState} {k n r : Nat} {args : List Nat} {ps : List Pending},
      tr[i]? = some (s, .call k n args r ps) → n = 0 ∨ n = 4 := fun h => by
    obtain ⟨s', h1, -⟩ := hr.at_ h
    exact ask_number (hn _ (List.mem_of_getElem? h)) h1
  have line : ∀ {i : Nat} {s : SState} {k n r : Nat} {args : List Nat} {ps : List Pending} {t : Thread},
      tr[i]? = some (s, .call k n args r ps) → s.threads k = some t →
      t.rip = 2 ∨ t.rip = 4 := fun h h1 => by
    obtain ⟨s', h2, -⟩ := hr.at_ h
    cases h2 with
    | call h3 h4 h5 => cases h3.symm.trans h1; exact ask_calls h5
  constructor
  · intro i s k rip t d o _ _ h
    rcases askCode_cases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · intro i s k n r q args ps t h h1 _ h2
    rcases line h h1 with h3 | h3 <;> rw [h3] at h2 <;> cases h2
  · intro i s k n r ch q v args ps t h h1 _ _
    rcases line h h1 with h3 | h3 <;> rw [h3] <;> rfl
  · intro i s k n r a len args ps h h1
    rcases call h with rfl | rfl <;> cases h1
  · intro i s k n r p b size w args ps h h1
    rcases call h with rfl | rfl <;> cases h1
  · intro i s k n r args ps h h1
    rcases call h with rfl | rfl <;> cases h1
  · exact fun _ _ _ _ _ _ _ => rfl
  · intro i s p a h h1
    have h2 := (hk.2 i s p a h).1
    rw [show (askImage D).decl = D from rfl, (hp p).1, (hp p).2] at h2
    rcases h2 with h2 | h2 <;> cases h2

/-- **The premises of `VeiledSecure` hold together** for a program that receives a secret, on every hardware and under
    every host they speak of, where the text declares no party outside. -/
theorem veiled_erfuellbar (hp : ∀ p, D.outside p = false ∧ D.device p = false) (hc : c.io = blindContract.io)
    (hs : c.spawnCall = 3) (ho : OsOk c os) (hq : Quiet hw) :
    ∃ hid Γ, Veil (askImage D) hid Γ ∧ ∀ tr, Runs (askImage D) os hw tr → Veiled (askImage D) ℓ hid Γ tr :=
  ⟨_, _, ask_veil, fun _ h => ask_veiled hp hc hs ho hq h⟩

end Gabbro.Core.S
