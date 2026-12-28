module

public import Core.Lang.M0a.Proofs.Image.Compare.Veil.Two
public import Core.Lang.M0a.Proofs.Image.Compare.Veil.Same

/-
  Of two states that differ in secrets alone, the same threads can step.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {hid : Nat → Bool} {img : SImage} {Γ : Nat → Level} {os : Os} {hw : SHw} {c : OsContract} {ℓ : Nat}
  {tr : STrace}

theorem AlikeEntry.symm {e e' : Nat × Nat × List Nat × Nat × List Pending} (h : AlikeEntry img ℓ e e') :
    AlikeEntry img ℓ e' e := by
  rcases h with h | h | ⟨h, q, h1, h2⟩
  · exact .inl h.symm
  · exact .inr (.inl h.symm)
  · obtain ⟨-, h3⟩ := Prod.mk.inj h
    obtain ⟨h3, h4⟩ := Prod.mk.inj h3
    exact .inr (.inr ⟨h.symm, q, by rw [h3, h4]; exact h1, h2⟩)

theorem Mirror.symm {s s' : SState} (h : Mirror img ℓ hid Γ s s') : Mirror img ℓ hid Γ s' s :=
  ⟨h.threads.symm, fun x hx => (h.mem x hx).symm, fun x hx => (h.durable x hx).symm, h.starts.symm, h.quot.symm,
    h.flushing.symm, h.mapped.symm, h.offer.symm, h.hist.flip.imp fun _ _ h => AlikeEntry.symm h, h.stopping.symm,
    h.aliases.symm⟩

theorem Known.beside {s s' : SState} (h : Mirror img ℓ hid Γ s s') (hk : Known Γ s) : Known Γ s' := by
  intro k t' h1 h2
  obtain ⟨t, h3, h4⟩ := h.symm.threads.at_ h1
  have h5 := h4.symm
  exact h4.rip ▸ (h5.alive (h5.done.trans h2)).holds (h5.rip ▸ hk k t h3 (h5.done.trans h2))

/-- **What a thread can do in one of two states that differ in secrets alone, it can do in the other**: some step, not
    always the same. -/
theorem Mirror.able (V : Veil img hid Γ) (ho : OsOk c os) (hio : img.io = blindContract.io) (hc : c.io = img.io)
    (hs : c.spawnCall = 3) (hq : Quiet hw) {s s' : SState} (h : Mirror img ℓ hid Γ s s') (hkn : Known Γ s) {k : Nat}
    (hv : ∀ e u, SStep img.code os hw s e u → e.thread = some k → VeiledAt img ℓ hid Γ s e ∧
      ∀ k n args r ps, e = .call k n args r ps → img.io.spawns n = true → HistBlindEq c s.hist s'.hist)
    (he : Enabled img os hw s k) : Enabled img os hw s' k := by
  obtain ⟨e, u, hx, ht⟩ := he
  obtain ⟨hv, hsp⟩ := hv e u hx ht
  by_cases hcall : ∃ k n args r ps, e = .call k n args r ps
  · obtain ⟨k', n, args, r, ps, rfl⟩ := hcall
    cases ht
    have hx₀ := hx
    cases hx with
    | @call _ _ t _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      obtain ⟨t', g1, g2, g3, g4⟩ := h.runs h1 h2
      have hk := hkn _ _ h1 h2
      have hd : t'.args = t.args ∨ t.reg .rax = 1 := (Twin.args V g4 hk h3).2.imp id (·.1)
      have hS := ho.starts_same hs hd (sp := os.spawn) (h := s.hist) (h' := s'.hist)
        (fun a x b => (ho.spawns _ _ _ x.1 x.2 b).1.trans hs) (ho.spawn_same hio hc hs (hsp _ _ _ _ _ rfl))
      have he : ∀ {h n a v m r ps}, os.answer h n a v m r ps → ps = [] := fun {_ n a _ _ _ ps} hx =>
        List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
          obtain ⟨_, _, _, _, h4, _⟩ := ho.stores _ _ _ _ _ _ _ hx p hp
          rw [hc, hio] at h4
          cases h4
      have ha : ∃ r', r' < 2 ^ 64 ∧ os.answer s'.hist (t.reg .rax) t'.args (t'.view s'.mem) s'.mapped r' [] ∧
          ((os.spawn s.hist (t.reg .rax) t.args).isSome = true → r' = r) := by
        by_cases h13 : (os.spawn s.hist (t.reg .rax) t.args).isSome = true
        · obtain ⟨ps', h14⟩ := ho.spawnAnswers s'.hist (t.reg .rax) t'.args (t'.view s'.mem) s'.mapped r
            (by rw [hS]; exact h13) h8
          exact ⟨r, h8, he h14 ▸ h14, fun _ => rfl⟩
        · obtain ⟨r', ps', h14⟩ := ho.total s'.hist (t.reg .rax) t'.args (t'.view s'.mem) s'.mapped
          exact ⟨r', ho.answerWord _ _ _ _ _ _ _ h14, he h14 ▸ h14, fun a => (h13 a).elim⟩
      obtain ⟨r', a1, a3, hr⟩ := ha
      exact ⟨_, _, h.callable V ho hio hc h1 g1 g2 g4 hk hx₀ hd hr (ans := os.answer) hS a1 a3, rfl⟩
  · obtain ⟨e', v, g1, g2, -, -⟩ := h.other (Z := False) V ho hio hc hq hkn hv hx
      (fun k n a r ps b => hcall ⟨k, n, a, r, ps, b⟩) (fun k sc obs b => by subst b; cases ht) os.answer os.spawn
      (0, 0, cmpFlags 0 0) (Nat.two_pow_pos 8) False.elim
    exact ⟨e', v, g1, g2.thread.trans ht⟩

theorem CrashBetween.before {x : STrace} {a b : Nat} (hb : b ≤ tr.length) (h : CrashBetween (tr ++ x) a b) :
    CrashBetween tr a b := by
  obtain ⟨k, s, h1, h2, h3⟩ := h
  exact ⟨k, s, h1, h2, (List.getElem?_append_left (Nat.lt_of_lt_of_le h2 hb)).symm.trans h3⟩

/-- A window that is open stays open in every run that goes on. -/
theorem WindowOpen.onward {x : STrace} {p a i : Nat} {w : Bool} (h : WindowOpen tr img hw p a i w) :
    i < tr.length → WindowOpen (tr ++ x) img hw p a i w := by
  have old : ∀ {i : Nat} {y : SState × SEv}, i < tr.length → (tr ++ x)[i]? = some y → tr[i]? = some y :=
    fun hi h => (List.getElem?_append_left hi).symm.trans h
  have new : ∀ {i : Nat} {y : SState × SEv}, tr[i]? = some y → (tr ++ x)[i]? = some y := fun h =>
    (List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1).trans h
  induction h with
  | program h1 h2 h3 h4 h5 h6 h7 h8 =>
    intro hi
    exact .program h1 (new h2) h3 h4 h5 h6 (fun a => h7 (a.before (Nat.le_of_lt hi)))
      fun j _ _ _ _ _ _ a b d => h8 j _ _ _ _ _ _ a b (old (Nat.lt_of_le_of_lt b hi) d)
  | transfer h0 h1 h2 h3 h4 h5 _ h7 h8 ih =>
    intro hi
    exact .transfer h0 h1 (new h2) h3 h4 h5 (fun j a b => ih j a b (Nat.lt_of_le_of_lt b hi))
      (fun a => h7 (a.before (Nat.le_of_lt hi)))
      fun j _ _ _ _ _ _ a b d => h8 j _ _ _ _ _ _ a b (old (Nat.lt_of_le_of_lt b hi) d)

/-- The outside keeps to its windows also with one more step of a thread. -/
theorem OutsideKeeps.snoc {conf : Nat → Bool} (h : OutsideKeeps tr img hw conf) {s : SState} {e : SEv}
    (he : e.thread ≠ none) : OutsideKeeps (tr ++ [(s, e)]) img hw conf := by
  have old : ∀ {i : Nat} {s' : SState} {e' : SEv}, (tr ++ [(s, e)])[i]? = some (s', e') → e'.thread = none →
      i < tr.length ∧ tr[i]? = some (s', e') := by
    intro i s' e' h1 h2
    by_cases hi : i < tr.length
    · exact ⟨hi, (List.getElem?_append_left hi).symm.trans h1⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at h1
      have h3 := List.mem_of_getElem? h1
      cases List.mem_singleton.mp h3
      exact (he h2).elim
  constructor
  · intro i s' p a v h1
    obtain ⟨h2, h3⟩ := old h1 rfl
    exact ⟨(h.1 _ _ _ _ _ h3).1, fun b => ((h.1 _ _ _ _ _ h3).2 b).onward h2⟩
  · intro i s' p a h1
    obtain ⟨h2, h3⟩ := old h1 rfl
    exact ⟨(h.2 _ _ _ _ h3).1, fun b => ((h.2 _ _ _ _ h3).2 b).onward h2⟩

end Gabbro.Core.S
