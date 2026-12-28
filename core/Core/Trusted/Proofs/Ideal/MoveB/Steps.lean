module

public import Core.Trusted.Proofs.Ideal.MoveB.Shape
public import Core.Trusted.Proofs.Ideal.Move.Near

/-
  A step of an execution of B is a step after the exchange of two neighbours that leave alone what the other reads: an
  instruction with its event at its new place. A clock shows the number it showed, under some clock.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The control with every answer it holds at its new place. -/
def TCtl.recite (f : Nat → Nat) (t : TCtl) : TCtl :=
  { t with msg := fun r => (t.msg r).map fun p => (f p.1, p.2) }

namespace Exchanged

variable {x y : Execution} {f : Nat → Nat} {m o : Nat} {c : Ctx}

/-- An authorising answer stays named, whether the quiet event moves or not: it names none. -/
theorem auth (K : Exchanged x y f m o c) {d : Ctx} {j : Nat} {t t' : TCtl} (ht : t'.reg = t.reg) {a : Option Reg}
    {ai : Option Nat} (hq : j = m → ai = none) (h : AuthIdx x d j t a ai) :
    AuthIdx y d (f j) t' a (ai.map (cite f j)) := by
  by_cases hj : j = m
  · cases a with
    | none => rw [hq hj]; rfl
    | some q =>
        rcases h with ⟨k, msg, h1, -⟩ | ⟨h1, -⟩
        · rw [hq hj] at h1; cases h1
        · rw [hq hj] at h1; cases h1
  · exact K.authIdx hj ht h

theorem emits (K : Exchanged x y f m o c) (P : Passing x m o) (hs : StartsOnce x) {hw : Hw} {dur : Instr → Nat}
    {d : Ctx} {j : Nat} {t t' : TCtl} {ins : Instr} {e : Ev} (he : x.event j = some e)
    (h : Emits x hw dur d j t ins e t') :
    ∃ v, Emits y (Hw.under hw fun _ _ => v) dur d (f j) (t.recite f) ins (e.recite (cite f j)) (t'.recite f) := by
  have L := K.level
  have dom : ∀ {d'}, j ≠ m → x.DomainAt d j d' → y.DomainAt d (f j) d' := fun hj h => L.domainAt hj h
  have cel : ∀ {h lb}, e.labels h → x.CellLabel j h lb → y.CellLabel (f j) h lb := fun h1 h2 =>
    K.cellLabel (fun hj => P.cell e _ (hj ▸ he) h1) h2
  have dur' : ∀ {P : Nat → Nat → Prop}, (∀ b n, x.durRegion = some (b, n) → P b n) →
      ∀ b n, y.durRegion = some (b, n) → P b n := fun h b n h1 => h b n (by rw [← L.dur]; exact h1)
  have gen : ∀ {b g : Nat}, j ≠ m → g = ((x.cellsAt j b).elim 0 fun c => c.2.1 + 1) →
      g = ((y.cellsAt (f j) b).elim 0 fun c => c.2.1 + 1) := fun hj h => by rw [L.cells hj]; exact h
  have fit : ∀ {b n : Nat}, j ≠ m → hw.InPool x.durRegion (x.sizesAt j) b n →
      hw.InPool y.durRegion (y.sizesAt (f j)) b n := fun hj h => by rw [L.dur, L.sizes hj]; exact h
  have full : ∀ {n : Nat}, j ≠ m → hw.Refuses x.durRegion (x.sizesAt j) n →
      hw.Refuses y.durRegion (y.sizesAt (f j)) n := fun hj h => by rw [L.dur, L.sizes hj]; exact h
  have wl : ∀ {l lb}, e.words l → y.wordLabel (f j) l lb = x.wordLabel j l lb := fun h1 =>
    K.wordLabel P.both _ (fun hj => P.word e _ (hj ▸ he) h1) fun hj => P.back e _ (hj ▸ he) h1
  have rd : ∀ {l rf v}, e.words l → ReadsAt x j l rf v → ReadsAt y (f j) l (rf.map (cite f j)) v := fun h1 h2 =>
    K.readsAt ⟨e, he⟩ (fun hj => (P.word e _ (hj ▸ he) h1).noUpdate) h2
  have old : ∀ {rf : Option Nat}, (∀ w, rf = some w → e.Refers w) → (∀ w, rf = some w → w < j) →
      ∀ w, rf.map (cite f j) = some w → w < f j := fun h1 h2 w h3 => by
    obtain ⟨u, h4, rfl⟩ := map_named h3
    have h5 := h2 u h4
    rw [Swapped.cite_lt f h5]
    exact (K.cites j e u he (h1 u h4)).elim (fun h => h.2) fun h => by omega
  have into : ∀ {b : Option Nat} {l old' : Nat} {p : Bytes}, (∀ w, b = some w → e.Refers w) → x.IntoWord j l p b old' →
      y.IntoWord (f j) l p (b.map (cite f j)) old' := fun h1 h2 => by
    unfold Execution.IntoWord at h2 ⊢
    split at h2
    · next hp => rw [if_pos hp, h2]; rfl
    · next hp => rw [if_neg hp]; exact ⟨L.readValue h2.2 h2.1, old h1 h2.2⟩
  have kept : ∀ {b s g : Nat} {ow : Nat × Nat} {k : CellKind}, j ≠ m → (∀ b' n, x.durRegion = some (b', n) → b = b' →
      s = n →
      ∀ a' o' l' k' p', a' ≠ j → x.Created a' b s (g - 1) o' l' k' p' → ¬ (Flows l' ow.1 ∧ o' = ow.2 ∧ k' = k)) →
      ∀ b' n, y.durRegion = some (b', n) → b = b' → s = n →
      ∀ a' o' l' k' p', a' ≠ f j → y.Created a' b s (g - 1) o' l' k' p' → ¬ (Flows l' ow.1 ∧ o' = ow.2 ∧ k' = k) :=
    fun hj h b' n h1 h2 h3 a' o' l' k' p' h4 h5 =>
      h b' n (by rw [← L.dur]; exact h1) h2 h3 (f a') o' l' k' p' (fun h6 => h4 (by rw [← h6, L.inv]))
        (L.symm.created h5).1
  have ne : e.still = false → j ≠ m := fun h => L.ne he h
  cases h with
  | alloc k size label kind purpose layout exec base gen' owner h1 h2 h3 h4 h5 h6 h7 =>
      have hj := ne rfl
      rw [← L.room hw hj]
      exact ⟨0, .alloc k size label kind purpose layout exec base gen' owner (dom hj h1) h2 h3 h4 (dur' h5)
        (fit hj h6) (gen hj h7)⟩
  | free k lb h1 => exact ⟨0, .free k lb (L.cellLabel (ne rfl) h1)⟩
  | load r k off order ty width rf v lb h1 h2 h3 =>
      rw [← wl rfl]
      exact ⟨0, .load r k off order ty width (rf.map (cite f j)) v lb (L.readValue h2 h1)
        (old (fun w h => Or.inl (Or.inl h)) h2) (cel rfl h3)⟩
  | store k off v order ty width auth ai b old' h1 h4 =>
      refine ⟨0, .store k off v order ty width auth (ai.map (cite f j)) (b.map (cite f j)) old'
        (K.auth rfl (fun hj => ?_) h1) (into (fun w h => Or.inl (Or.inr h)) h4)⟩
      have h2 := K.still_at he hj
      cases ai with
      | none => rfl
      | some _ => cases order <;> cases h2
  | rmw op r k off v order ty width rf old' lb b new n h1 h2 h3 h4 h5 h6 =>
      rw [← wl rfl]
      cases op <;> exact ⟨0, .rmw _ r k off v order ty width (rf.map (cite f j)) old' lb (b.map (cite f j)) new n
        (L.readValue h2 h1) (old (fun w h => Or.inl (Or.inl h)) h2) (cel rfl h3)
        (into (fun w h => Or.inl (Or.inr h)) h4) h5 h6⟩
  | rmwFail op r k off v order ty width rf old' lb g h1 h2 h3 h4 =>
      rw [← wl rfl]
      cases op <;> exact ⟨0, .rmwFail _ r k off v order ty width (rf.map (cite f j)) old' lb g (L.readValue h2 h1)
        (old (fun w h => Or.inl (Or.inl h)) h2) (cel rfl h3) h4⟩
  | fence order => exact ⟨0, .fence order⟩
  | send q p label channel released auth ai h1 =>
      exact ⟨0, .send q p label channel released auth _ (K.authIdx (ne rfl) rfl h1)⟩
  | ask q => exact ⟨0, .ask q⟩
  | grant k dst auth ai h1 =>
      rw [← L.created_label _ (ne rfl)]; exact ⟨0, .grant k dst auth _ (K.authIdx (ne rfl) rfl h1)⟩
  | quarantine k => rw [← L.created_label _ (ne rfl)]; exact ⟨0, .quarantine k⟩
  | revoke k => rw [← L.created_label _ (ne rfl)]; exact ⟨0, .revoke k⟩
  | erase k => exact ⟨0, .erase k⟩
  | persist k => exact ⟨0, .persist k⟩
  | protect k => rw [← L.created_label _ (ne rfl)]; exact ⟨0, .protect k⟩
  | spawn st r d => rw [← L.shape (ne rfl)]; exact ⟨0, .spawn st r d⟩
  | spawnFail st r d => rw [← L.shape (ne rfl)]; exact ⟨0, .spawnFail st r d⟩
  | join r => exact ⟨0, .join r⟩
  | switchDomain d => exact ⟨0, .switchDomain d⟩
  | clock r v h1 =>
      rw [← K.domainAtDet hs d (ne rfl)]
      exact ⟨v, .clock (hw := Hw.under hw fun _ _ => v) r v rfl⟩
  | crypto key nonce purpose algo nv ai nf h1 h2 =>
      refine ⟨0, .crypto key nonce purpose algo nv (ai.map (cite f j)) (nf.map (cite f j))
        (K.auth rfl (fun hj => ?_) h1) ?_⟩
      · have h3 := K.still_at he hj
        cases ai with
        | none => rfl
        | some _ => cases h3
      · cases nonce with
        | none => cases nv with
          | none => rw [show nf = none from h2]; rfl
          | some p => exact h2
        | some r => cases nv with
          | none => exact h2
          | some p => exact ⟨h2.1, rd rfl h2.2⟩
  | wrap key dest => exact ⟨0, .wrap key dest⟩
  | lock l rank => exact ⟨0, .lock l rank⟩
  | lockWait l rank => exact ⟨0, .lockWait l rank⟩
  | unlock l => exact ⟨0, .unlock l⟩
  | ctEq r a b va vb la lb v fa fb h0 h0' h1 h2 h3 h4 =>
      rw [← wl (Or.inl rfl), ← wl (Or.inr rfl)]
      exact ⟨0, .ctEq r a b va vb la lb v _ _ h0 h0' (cel (Or.inl rfl) h1) (cel (Or.inr rfl) h2) (rd (Or.inl rfl) h3)
        (rd (Or.inr rfl) h4)⟩
  | mark p => exact ⟨0, .mark p⟩
  | require p => exact ⟨0, .require p⟩
  | assert r => exact ⟨0, .assert r⟩
  | share k dst => rw [← L.created_label _ (ne rfl)]; exact ⟨0, .share k dst⟩
  | mac r key data purpose => exact ⟨0, .mac r key data purpose⟩
  | preempt r h1 h2 h3 h4 =>
      have hj := ne rfl
      rw [← L.held _ hj, ← L.shape hj, ← K.domainAtDet hs d hj]
      have hc : (fun a h => joinLabel a (x.createdLabelAt h j)) = fun a h => joinLabel a (y.createdLabelAt h (f j)) :=
          by
        funext a h; rw [L.created_label h hj]
      rw [hc]
      refine ⟨0, .preempt (hw := Hw.under hw fun _ _ => 0) r h1 (h2.imp id fun ⟨s, c₀, d', h5, h6, h7⟩ => ?_)
        (fun e' h5 h6 => ?_) (by rw [L.locks hj, L.tickets hj]; exact h4)⟩
      · have back : x.event (f e') = y.event e' ∧ f e' ≠ m := by
          rcases h6 with ⟨shp, h6⟩ | ⟨c₀, hs', shp, h6⟩ <;>
            (obtain ⟨h7, h8⟩ := L.back h6 rfl rfl; exact ⟨h7.trans h6.symm, h8⟩)
        obtain ⟨h7, h8⟩ := back
        rw [← L.inv e'] at h5
        rw [← h7] at h6
        obtain ⟨k, h9, h10, h11⟩ := h3 (f e') ((L.lt_iff h8 hj).mp h5) h6
        obtain ⟨h12, h13⟩ := L.fell (k := k) h11
        refine ⟨f k, ?_, (L.lt_iff h13 hj).mpr h10, h12⟩
        rcases Nat.eq_or_lt_of_le h9 with h14 | h14
        · rw [← h14, L.inv]
        · have h15 := (L.lt_iff h8 h13).mpr h14
          rw [L.inv] at h15
          exact Nat.le_of_lt h15
      · have hs' := L.ne h5 rfl
        exact ⟨f s, c₀, d', L.same rfl h5, (L.lt_iff hs' hj).mpr h6, L.calm hs' hj h7⟩
  | allocFail k size label kind purpose layout exec owner h1 h2 =>
      rw [← L.room hw (ne rfl)]
      exact ⟨0, .allocFail k size label kind purpose layout exec owner (dom (ne rfl) h1)
        (full (ne rfl) h2)⟩
  | allocS k st size label kind purpose layout exec base gen' owner h1 h2 h3 h4 h5 h6 h7 =>
      have hj := ne rfl
      rw [← L.room hw hj]
      exact ⟨0, .allocS k st size label kind purpose layout exec base gen' owner (dom hj h1) h2 h3 h4 (dur' h5)
        (fit hj h6) (gen hj h7)⟩
  | allocSFail k st size label kind purpose layout exec owner h1 h2 =>
      rw [← L.room hw (ne rfl)]
      exact ⟨0, .allocSFail k st size label kind purpose layout exec owner (dom (ne rfl) h1)
        (full (ne rfl) h2)⟩
  | allocP k st pages label purpose base gen' owner h1 h2 h3 h4 h5 h6 h7 =>
      have hj := ne rfl
      rw [← L.shape hj]
      exact ⟨0, .allocP k st pages label purpose base gen' owner (dom hj h1) h2 h3 h4 (dur' h5) h6
        (gen hj h7)⟩
  | allocPFail k st pages label purpose owner h1 =>
      rw [← L.shape (ne rfl)]
      exact ⟨0, .allocPFail k st pages label purpose owner (dom (ne rfl) h1)⟩
  | allocFresh k size label kind purpose layout exec base gen' owner content h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      have hj := ne rfl
      rw [← L.room hw hj]
      exact ⟨0, .allocFresh k size label kind purpose layout exec base gen' owner content h0 (dom hj h1) h2 h3 h4
        (dur' h5) (fit hj h6) (kept (ow := (label, owner)) hj h7) h8 (gen hj h9)⟩
  | allocSFresh k st size label kind purpose layout exec base gen' owner content h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      have hj := ne rfl
      rw [← L.room hw hj]
      exact ⟨0, .allocSFresh k st size label kind purpose layout exec base gen' owner content h0 (dom hj h1) h2 h3 h4
        (dur' h5) (fit hj h6) (kept (ow := (label, owner)) hj h7) h8 (gen hj h9)⟩
  | allocPFresh k st pages label purpose base gen' owner content h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      have hj := ne rfl
      rw [← L.shape hj]
      exact ⟨0, .allocPFresh k st pages label purpose base gen' owner content h0 (dom hj h1) h2 h3 h4 (dur' h5) h6
        (kept (ow := (label, owner)) hj h7) h8 (gen hj h9)⟩

end Exchanged

end Gabbro.Core.Axiomatic
