module

public import Core.Lang.M0a.Proofs.Image.Compare.Veil.Beside

/-
  Every step that is neither a system call nor a transient run is taken beside.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {hid : Nat → Bool} {img : SImage} {Γ : Nat → Level} {os : Os} {hw : SHw} {c : OsContract} {ℓ : Nat}
  {Z : Prop}

/-- What a thread hands to a system call is the same beside, but for a word it sends and does not call public. -/
theorem Twin.args (V : Veil img hid Γ) {t t' : Thread} (h : Alike hid (Γ t.rip) t t') (hk : (Γ t.rip).Holds t)
    (hc : img.code t.rip = some .syscall) : t.reg .rax = t'.reg .rax ∧ (t'.args = t.args ∨
      (t.reg .rax = 1 ∧ (Γ t.rip).pub .rdx = false ∧ t'.args.length = t.args.length ∧
        ∀ j, j ≠ 2 → t'.args[j]? = t.args[j]?)) := by
  have hr : ∀ r ∈ [GReg.rax, .rdi, .rsi, .r10, .r8, .r9], t.reg r = t'.reg r := fun r hr => h.reg r (V.args _ hc r hr)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hr
  refine ⟨h0, ?_⟩
  cases hp : (Γ t.rip).pub .rdx with
  | true =>
    refine .inl ?_
    unfold Thread.args
    rw [h1, h2, h3, h4, h5, h.reg _ hp]
  | false =>
    refine .inr ⟨?_, rfl, rfl, fun j hj => ?_⟩
    · rcases V.payload _ hc with h6 | h6
      · exact (Bool.false_ne_true (hp.symm.trans h6)).elim
      · exact (hk _ _ h6).1
    · unfold Thread.args
      match j, hj with
      | 0, _ => exact congrArg some h1.symm
      | 1, _ => exact congrArg some h2.symm
      | 2, hj => exact (hj rfl).elim
      | 3, _ => exact congrArg some h3.symm
      | 4, _ => exact congrArg some h4.symm
      | 5, _ => exact congrArg some h5.symm
      | _ + 6, _ => rfl

theorem Alike.holds {A : Level} {t t' : Thread} (h : Alike hid A t t') (hk : A.Holds t) : A.Holds t' :=
  fun r v hv => ⟨(h.val r v hv).2, (hk r v hv).2⟩

/-- Two threads behind a system call are alike, where it brought both the same or a word that is not public. -/
theorem Twin.behind (V : Veil img hid Γ) {t t' u u' : Thread} (h : Alike hid (Γ t.rip) t t') (hk : (Γ t.rip).Holds t)
    (hc : img.code t.rip = some .syscall)
    (hu : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rcx → r ≠ .r11 → u.reg r = word (t.reg r) ∧ u'.reg r = word (t'.reg r) ∨
      u.reg r = t.reg r ∧ u'.reg r = t'.reg r)
    (ha : (Γ (t.rip + 1)).pub .rax = true → u.reg .rax = u'.reg .rax)
    (hd : (Γ t.rip).pub .rdx = true → u.reg .rdx = u'.reg .rdx) (h1 : u.reg .rcx = u'.reg .rcx)
    (h2 : (Γ t.rip).flags = true → u.reg .r11 = u'.reg .r11)
    (hr : u.rip = t.rip + 1) (hr' : u'.rip = t'.rip + 1) (hf : u.flags = t.flags)
    (hf' : u'.flags = t'.flags) (hb : List.Forall₂ (SamePending hid) u.buf u'.buf) :
    Alike hid (Γ u.rip) u u' := by
  have hl := V.levels.next _ _ hc rfl
  have hw : ∀ {x : Nat}, x < 2 ^ 64 → word x = x := fun h => Nat.mod_eq_of_lt h
  have e1 : (Γ (t.rip + 1)).Holds u := hk.called hl (V.back _ hc) fun r a1 a2 a3 a4 a5 => by
    rcases hu r a1 a2 a3 a4 with h3 | h3
    · exact h3.1.trans (hw a5)
    · exact h3.1
  have e2 : (Γ (t.rip + 1)).Holds u' := (h.holds hk).called hl (V.back _ hc) fun r a1 a2 a3 a4 a5 => by
    rcases hu r a1 a2 a3 a4 with h3 | h3
    · exact h3.2.trans (hw a5)
    · exact h3.2
  rw [hr]
  refine ⟨by rw [hr, hr', h.rip], fun r hp => ?_, fun h3 => by rw [hf, hf', h.flags (hl.flags h3)],
    fun r v hv => ⟨(e1 r v hv).1, (e2 r v hv).1⟩, hb⟩
  by_cases a1 : r = .rax
  · subst a1; exact ha hp
  by_cases a2 : r = .rdx
  · subst a2; exact hd (hl.pub _ hp)
  by_cases a3 : r = .rcx
  · subst a3; exact h1
  by_cases a4 : r = .r11
  · subst a4; exact h2 (V.saved _ hc hp)
  have h3 := h.reg r (hl.pub _ hp)
  rcases hu r a1 a2 a3 a4 with h4 | h4 <;> rw [h4.1, h4.2, h3]

theorem Os.blocks_same (ho : OsOk c os) (hio : img.io = blindContract.io) (hc : c.io = img.io) (n : Nat)
    (a b : List Nat) : os.blocks n a = os.blocks n b := by
  rw [ho.blocksAgree, ho.blocksAgree, hc, hio]
  rfl

theorem Beside.of_same {s' u : SState} {e : SEv} {os' : Os} (hx : SStep img.code os' hw s' e u) (he : e.Still img ℓ)
    {v : SState} (hm : Mirror img ℓ hid Γ v u) {w : Nat × Nat × Flags} {z : Nat} :
    ∃ e' u', SStep img.code os' hw s' e' u' ∧ Beside img ℓ Z hid e e' ∧ Mirror img ℓ hid Γ v u' ∧
      Wants img ℓ w z e' u' :=
  ⟨e, u, hx, .same e (by cases e <;> first | exact he | exact he.elim), hm,
    fun _ _ _ _ h => (by subst h; exact he.elim), fun _ _ _ h h' => (by subst h; exact (h' he).elim)⟩

end Gabbro.Core.S
