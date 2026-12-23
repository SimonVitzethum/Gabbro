module

public import Core.Trusted.Platform.S.Taint
public import Core.Trusted.Platform.S.Legs

/-
  Whether an answer came is public on S, as over A and B (`Proofs.Runs.Flow.Clock.Login`): a thread that asks for a
  secret, looks until the answer is there, asks again and exits shows the operating system no secret, whatever the
  label of the answer. The answer stands in `rax`; the register that tells whether one came (`rdx`) carries the label
  of the call's arguments, so a branch on it leaves the control public.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {img : SImage}

/-- No register of thread `k` but `rax` carries a label, nor do its flags or its control. -/
def Shows (τ : Taint) (k : Nat) : Prop :=
  (∀ e ∈ τ.pcs k, e.1 = 0) ∧ τ.flag k = 0 ∧ ∀ q, q ≠ GReg.rax → τ.reg k q = 0

theorem foldl_labels {β : Type} (f : β → Nat) : ∀ (es : List β) (a : Nat), a = 0 → (∀ e ∈ es, f e = 0) →
    es.foldl (fun a e => a ||| f e) a = 0
  | [], _, ha, _ => ha
  | e :: es, a, ha, h => foldl_labels f es _ (by change a ||| f e = 0; rw [ha, h e List.mem_cons_self]; rfl)
      fun x hx => h x (List.mem_cons_of_mem e hx)

theorem Taint.pc_zero {τ : Taint} {k : Nat} (h : ∀ e ∈ τ.pcs k, e.1 = 0) : τ.pc k = 0 := foldl_labels Prod.fst _ 0 rfl h

theorem Taint.pc_filtered {τ τ' : Taint} {k : Nat} (h : ∀ e ∈ τ.pcs k, e.1 = 0)
    {f : Nat × List (Nat × Nat) × Option Nat × Nat → Bool} (h' : τ'.pcs k = (τ.pcs k).filter f) : τ'.pc k = 0 :=
  Taint.pc_zero fun e he => h e (List.mem_filter.mp (h' ▸ he)).1

/-- Where `rax` is public too, a system call shows the operating system no secret. -/
theorem Shows.args {τ : Taint} {k : Nat} (h : Shows τ k) (h0 : τ.reg k .rax = 0) : τ.args k = 0 := by
  refine foldl_labels (τ.reg k) _ _ (by rw [Taint.pc_zero h.1, h0]; rfl) fun q hq => h.2.2 q ?_
  rintro rfl
  simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, or_self] at hq

/-- The steps of a login as thread `k` takes them, `pub` telling whether `rax` is public: it sets registers, compares
    registers other than `rax`, branches on the flags, and calls the system with a public `rax`; what the others do
    between leaves its labels alone. -/
inductive LoginSteps (img : SImage) (k : Nat) : Bool → List (SState × SEv) → Prop where
  | nil {pub : Bool} : LoginSteps img k pub []
  | set {pub : Bool} {s : SState} {t : Thread} {rip v : Nat} {d : GReg} {l : List (SState × SEv)} :
      s.threads k = some t → img.code rip = some (.movRI d v) → img.ann rip = none →
      LoginSteps img k (pub || d == .rax) l → LoginSteps img k pub ((s, .exec k rip) :: l)
  | cmp {pub : Bool} {s : SState} {t : Thread} {rip : Nat} {a b : GReg} {l : List (SState × SEv)} :
      s.threads k = some t → img.code rip = some (.cmp a b) → img.ann rip = none → a ≠ .rax → b ≠ .rax →
      LoginSteps img k pub l → LoginSteps img k pub ((s, .exec k rip) :: l)
  | jcc {pub : Bool} {s : SState} {t : Thread} {rip : Nat} {c : Cond} {o : Nat} {l : List (SState × SEv)} :
      s.threads k = some t → img.code rip = some (.jcc c o) → img.ann rip = none →
      LoginSteps img k pub l → LoginSteps img k pub ((s, .exec k rip) :: l)
  /-- A look finds nothing: `rax` and `rdx` say so. -/
  | miss {s : SState} {l : List (SState × SEv)} : LoginSteps img k true l → LoginSteps img k true ((s, .miss k) :: l)
  /-- A call, an answered look among them: its answer, of any label, is in `rax`. -/
  | call {s : SState} {t : Thread} {n r : Nat} {args : List Nat} {ps : List Pending} {l : List (SState × SEv)} :
      s.threads k = some t → LoginSteps img k false l → LoginSteps img k true ((s, .call k n args r ps) :: l)
  | other {pub : Bool} {p : SState × SEv} {l : List (SState × SEv)} :
      (∀ n args r ps, p.2 ≠ .call k n args r ps) → (∀ τ, (Taint.step img τ p).pcs k = τ.pcs k ∧ (Taint.step img τ p).flag k = τ.flag k ∧
        ∀ q, (Taint.step img τ p).reg k q = τ.reg k q) →
      LoginSteps img k pub l → LoginSteps img k pub (p :: l)

/-- One step of a login keeps the registers but `rax`, the flags and the control public. -/
theorem Shows.set {τ : Taint} {k rip v : Nat} {s : SState} {t : Thread} {d : GReg} (h : Shows τ k)
    (h1 : s.threads k = some t) (h2 : img.code rip = some (.movRI d v)) (h3 : img.ann rip = none) :
    Shows (Taint.step img τ (s, .exec k rip)) k ∧ (Taint.step img τ (s, .exec k rip)).reg k d = 0 ∧
      ∀ q, q ≠ d → (Taint.step img τ (s, .exec k rip)).reg k q = τ.reg k q := by
  have hp : ∀ e ∈ (τ.pcs k).filter (fun e => e.2.2.1 != some rip), e.1 = 0 :=
    fun e he => h.1 e (List.mem_filter.mp he).1
  simp only [Shows, Taint.step, Taint.step0, h1, h2, h3, true_and, if_true]
  refine ⟨⟨hp, h.2.1, fun q hq => ?_⟩, Taint.pc_filtered h.1 (if_pos rfl), fun q hq => if_neg hq⟩
  split
  · exact Taint.pc_filtered h.1 (if_pos rfl)
  · exact h.2.2 q hq

theorem Shows.cmp {τ : Taint} {k rip : Nat} {s : SState} {t : Thread} {a b : GReg} (h : Shows τ k)
    (h1 : s.threads k = some t) (h2 : img.code rip = some (.cmp a b)) (h3 : img.ann rip = none) (ha : a ≠ .rax)
    (hb : b ≠ .rax) : Shows (Taint.step img τ (s, .exec k rip)) k ∧
      ∀ q, (Taint.step img τ (s, .exec k rip)).reg k q = τ.reg k q := by
  have hp : ∀ e ∈ (τ.pcs k).filter (fun e => e.2.2.1 != some rip), e.1 = 0 :=
    fun e he => h.1 e (List.mem_filter.mp he).1
  simp only [Shows, Taint.step, Taint.step0, h1, h2, h3, if_true, h.2.2 a ha, h.2.2 b hb]
  refine ⟨⟨hp, ?_, h.2.2⟩, fun _ => trivial⟩
  rw [Taint.pc_filtered h.1 (if_pos rfl)]
  rfl

theorem Shows.jcc {τ : Taint} {k rip o : Nat} {s : SState} {t : Thread} {c : Cond} (h : Shows τ k)
    (h1 : s.threads k = some t) (h2 : img.code rip = some (.jcc c o)) (h3 : img.ann rip = none) :
    Shows (Taint.step img τ (s, .exec k rip)) k ∧
      ∀ q, (Taint.step img τ (s, .exec k rip)).reg k q = τ.reg k q := by
  have hp : ∀ e ∈ (τ.pcs k).filter (fun e => e.2.2.1 != some rip), e.1 = 0 :=
    fun e he => h.1 e (List.mem_filter.mp he).1
  simp only [Shows, Taint.step, Taint.step0, h1, h2, h3, if_true]
  refine ⟨⟨fun e he => ?_, h.2.1, h.2.2⟩, fun _ => trivial⟩
  rcases List.mem_cons.mp he with rfl | he
  · change τ.flag k ||| _ = 0
    rw [h.2.1, Nat.zero_or]
    cases hf : ((τ.pcs k).filter (fun e => e.2.2.1 != some rip)).find? (fun e => e.2.2.2 == rip) with
    | none => rfl
    | some e => exact hp e (List.mem_of_find?_eq_some hf)
  · exact hp e (List.mem_filter.mp he).1

theorem Shows.miss {τ : Taint} {k : Nat} {s : SState} (h : Shows τ k) (h0 : τ.reg k .rax = 0) :
    Shows (Taint.step img τ (s, .miss k)) k ∧ (Taint.step img τ (s, .miss k)).reg k .rax = 0 := by
  have ha := h.args h0
  have hc := Taint.pc_zero h.1
  simp only [Shows, Taint.step, Taint.step0, true_and, true_or, if_true, ha, hc, h.2.1]
  refine ⟨⟨h.1, fun q hq => ?_⟩, by first | trivial | rfl⟩
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · exact h.2.2 q hq

/-- After an answered look, or any other call, `rax` alone may carry the label of the answer: `rdx`, which tells that
    one came, carries the arguments' only. -/
theorem Shows.call {τ : Taint} {k n r : Nat} {s : SState} {t : Thread} {args : List Nat} {ps : List Pending}
    (hk : ∀ q, q ≠ .rax → q ≠ .rcx → q ≠ .r11 → img.io.keeps q = true) (hf : img.io.keepsFlags = true)
    (h1 : s.threads k = some t) (h : Shows τ k) (h0 : τ.reg k .rax = 0) :
    Shows (Taint.step img τ (s, .call k n args r ps)) k := by
  have ha := h.args h0
  have hc := Taint.pc_zero h.1
  have hs : (s.threads k).isNone = false := by rw [h1]; rfl
  refine ⟨?_, ?_, fun q hq => ?_⟩
  · simp only [Taint.step, Taint.step0, hs, Bool.false_eq_true, if_false]
    exact h.1
  · simp only [Taint.step, Taint.step0, hs, hf, Bool.false_eq_true, Bool.true_eq_false, and_false, or_false, if_false]
    exact h.2.1
  · simp only [Taint.step, Taint.step0, true_and, hs, Bool.false_eq_true, or_false]
    split
    · rename_i h2
      have hq2 : q = .rdx := by
        cases q <;> first | rfl | (exact absurd rfl hq) | (exact absurd h2 (by simp only [reduceCtorEq, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true, false_and, or_false, not_false_eq_true]))
      subst hq2
      rw [if_pos (hk .rdx (by decide) (by decide) (by decide))]
      exact ha
    · split
      · exact hc
      · split
        · rw [h.2.1, hc]; rfl
        · rename_i h3 h4
          rw [if_neg (by rw [hk q hq h3 h4]; exact Bool.noConfusion)]
          exact h.2.2 q hq

/-- **Asking again after a secret answer shows nothing.** Every system call of a login has arguments, and a control, of
    label zero, as the flow leg of S asks of every call that is no output (`FlowsWithin`). -/
theorem LoginSteps.shows {k : Nat} (hk : ∀ q, q ≠ .rax → q ≠ .rcx → q ≠ .r11 → img.io.keeps q = true)
    (hf : img.io.keepsFlags = true) {pub : Bool} {l : List (SState × SEv)} (h : LoginSteps img k pub l) :
    ∀ {τ : Taint}, Shows τ k → (pub = true → τ.reg k .rax = 0) → ∀ l₁ l₂ s n args r ps,
      l = l₁ ++ (s, SEv.call k n args r ps) :: l₂ → (l₁.foldl (Taint.step img) τ).args k = 0 := by
  have next : ∀ {τ : Taint} {p : SState × SEv} {l l₁ l₂ : List (SState × SEv)} {s n args r ps}, (∀ s n args r ps,
      p ≠ (s, SEv.call k n args r ps)) → p :: l = l₁ ++ (s, SEv.call k n args r ps) :: l₂ → (∀ l₁',
        l = l₁' ++ (s, SEv.call k n args r ps) :: l₂ →
          (l₁'.foldl (Taint.step img) (Taint.step img τ p)).args k = 0) →
      (l₁.foldl (Taint.step img) τ).args k = 0 := by
    intro τ p l l₁ l₂ s n args r ps hp h h'
    cases l₁ with
    | nil => exact absurd (List.cons.inj h).1 (hp _ _ _ _ _)
    | cons q l₁ =>
      obtain ⟨rfl, h4⟩ := List.cons.inj h
      exact h' l₁ h4
  induction h with
  | nil => intro τ _ _ l₁ l₂ s n args r ps h; cases l₁ <;> cases h
  | @set pub s t rip v d l h1 h2 h3 _ ih =>
    intro τ hτ h0 l₁ l₂ s' n args r ps h
    obtain ⟨a, b, c⟩ := hτ.set h1 h2 h3
    refine next (fun _ _ _ _ _ h => by cases h) h fun l₁' h => ih (τ := Taint.step img τ _) a (fun hd => ?_) _ _ _ _ _ _ _ h
    by_cases hd' : d = .rax
    · subst hd'; exact b
    · exact (c .rax (Ne.symm hd')).trans (h0 ((Bool.or_eq_true _ _).mp hd |>.resolve_right fun h => hd' (beq_iff_eq.mp h)))
  | cmp h1 h2 h3 h4 h5 _ ih =>
    intro τ hτ h0 l₁ l₂ s' n args r ps h
    obtain ⟨a, b⟩ := hτ.cmp h1 h2 h3 h4 h5
    exact next (fun _ _ _ _ _ h => by cases h) h fun l₁' h =>
      ih (τ := Taint.step img τ _) a (fun hd => (b _).trans (h0 hd)) _ _ _ _ _ _ _ h
  | jcc h1 h2 h3 _ ih =>
    intro τ hτ h0 l₁ l₂ s' n args r ps h
    obtain ⟨a, b⟩ := hτ.jcc h1 h2 h3
    exact next (fun _ _ _ _ _ h => by cases h) h fun l₁' h =>
      ih (τ := Taint.step img τ _) a (fun hd => (b _).trans (h0 hd)) _ _ _ _ _ _ _ h
  | miss _ ih =>
    intro τ hτ h0 l₁ l₂ s' n args r ps h
    obtain ⟨a, b⟩ := hτ.miss (img := img) (h0 rfl)
    exact next (fun _ _ _ _ _ h => by cases h) h fun l₁' h => ih (τ := Taint.step img τ _) a (fun _ => b) _ _ _ _ _ _ _ h
  | call h1 _ ih =>
    intro τ hτ h0 l₁ l₂ s' n args r ps h
    cases l₁ with
    | nil => exact hτ.args (h0 rfl)
    | cons p l₁ =>
      obtain ⟨rfl, h4⟩ := List.cons.inj h
      exact ih (τ := Taint.step img τ _) (hτ.call hk hf h1 (h0 rfl)) (fun h => by cases h) l₁ l₂ s' n args r ps h4
  | @other pub p l hp h1 _ ih =>
    intro τ hτ h0 l₁ l₂ s' n args r ps h
    obtain ⟨a, b, c⟩ := h1 τ
    cases l₁ with
    | nil => exact absurd (congrArg Prod.snd (List.cons.inj h).1) (hp _ _ _ _)
    | cons q l₁ =>
      obtain ⟨rfl, h4⟩ := List.cons.inj h
      exact ih (τ := Taint.step img τ _) ⟨fun e he => hτ.1 e (a ▸ he), b.trans hτ.2.1, fun q hq => (c q).trans (hτ.2.2 q hq)⟩
        (fun hd => (c _).trans (h0 hd)) l₁ l₂ s' n args r ps h4

end Gabbro.Core.S
