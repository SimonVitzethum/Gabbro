/-
  File:      core/Core/Ziel/Korrektheit/Beweise/Fortschritt/VerdraengungKonstanz.lean
  Subject:   DISPATCH CONSTANCY FROM THE RETURN PREMISE — no re-dispatch, no displacement,
             one core.

  On an open suffix (`BleibtOffen`, dev form: dispatched once, head/live/undischarged
  throughout) no transition re-dispatches an absent live context (`einheitVon_kein_wiedereinsatz`):
  context steps and answers preserve all cores, an interrupt enters a resting handler, and a
  crash is excluded by crash-freedom. Hence a displacement of a live context from its core
  (`einheitVon_keine_verdraengung`) is impossible under the return premise
  `VerdraengungKehrtZurueckAbsturzfrei`: the demanded strictly later return would start with a
  re-dispatch. The dispatch core therefore never changes on the suffix
  (`einheitVon_dispatch_konstant_neu`), and scheduler fairness applies to it.
-/
module

public import Core.Fortschritt.Beweise.InterruptRueckkehr
public import Core.Ziel.Korrektheit.Beweise.Fortschritt.EinheitDispatch

@[expose] public section

namespace Gabbro.Core.Maschine

variable {L Ort Wert Raum Lok Grund Bedingung Wahl ι : Type} [DecidableEq L]
variable {E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl ι}

/-- Return is required only when no crash is offered from the interrupt cut onwards.
    A restart may erase the saved context on any other suffix. -/
def VerdraengungKehrtZurueckAbsturzfrei (ρ : Lauf E) : Prop :=
  ∀ (c : Kontext) (k : Kern) (t : Nat),
    (∀ i, t ≤ i → ¬ AbsturzAngeboten E.katalog ρ.hw i) →
    (∃ z, ρ.zeit.zustand t = some z ∧ (z.kerne k).laeuft = some c ∧ z.status c = .laeuft) →
    (∃ id spur, ρ.zeit.spur t = some (.interrupt id, spur)) →
    ∃ t', t < t' ∧ ∃ k', ∃ z', ρ.zeit.zustand t' = some z' ∧ (z'.kerne k').laeuft = some c

theorem VerdraengungKehrtZurueck.absturzfrei {ρ : Lauf E}
    (ret : VerdraengungKehrtZurueck E ρ) : VerdraengungKehrtZurueckAbsturzfrei ρ :=
  fun c k t _ dispatch interrupt => ret c k t dispatch interrupt

/-- The handler completion obligation is to reach the old stack depth at a finite
    cut on every future-crash-free suffix where an interrupt displaces a live context.
    The nested stack-pop theorem then supplies the actual return on that core. -/
theorem Lauf.verdraengung_kehrt_zurueck_absturzfrei_bei_abbau {ρ : Lauf E}
    (abbau : ∀ {t s k c id spur irq},
      (∀ i, t ≤ i → ¬ AbsturzAngeboten E.katalog ρ.hw i) →
      ρ.zeit.zustand t = some s → (s.kerne k).laeuft = some c → s.status c = .laeuft →
      ρ.zeit.spur t = some (.interrupt id, spur) → spur.aussen = [.interrupt k irq .handler] →
      ∃ b u, t + 1 ≤ b ∧ ρ.zeit.zustand b = some u ∧
        (u.kerne k).stapel.length ≤ (s.kerne k).stapel.length) :
    VerdraengungKehrtZurueckAbsturzfrei ρ := by
  intro c k t crashfrei ⟨s, vor, laeuft, aktiv⟩ ⟨id, spur, label⟩
  have takt := ρ.zeit.takt t
  rw [vor, label] at takt
  cases takt with
  | wartet h _ _ => cases h
  | schritt h schritt =>
    cases h
    cases next : ρ.zeit.zustand (t + 1) with
    | none => rw [next] at schritt; cases schritt
    | some s' =>
      rw [next] at schritt
      cases schritt with
      | schritt bewegt =>
        cases bewegt with
        | interrupt _ zustellt =>
          obtain ⟨r, irq, handler, nmi, _, _, _, _, ereignis, _, gleich⟩ := zustellt
          have kern : s'.kerne k = Function.update s.kerne r ((s.kerne r).unterbrechen handler nmi) k :=
            congrArg (fun z => z.kerne k) gleich
          by_cases hk : k = r
          · subst r
            rw [Function.update_self] at kern
            obtain ⟨b, u, ordnung, bis, kurz⟩ := abbau crashfrei vor laeuft aktiv label ereignis
            have gespeichert : (s'.kerne k).stapel =
                [] ++ (some c, (s.kerne k).nmiAktiv) :: (s.kerne k).stapel := by
              simp only [kern, KernZustand.unterbrechen, laeuft, List.nil_append]
            obtain ⟨t', v, danach, _, hv, dispatch, _, _⟩ :=
              Lauf.gespeicherter_kontext_kehrt_zurueck (ρ := ρ) next bis ordnung
                (fun i hi _ => crashfrei i ((Nat.le_succ t).trans hi)) ⟨[], gespeichert⟩ kurz
            exact ⟨t', (Nat.lt_succ_self t).trans danach, k, v, hv, dispatch⟩
          · rw [Function.update_of_ne hk] at kern
            exact ⟨t + 1, Nat.lt_succ_self t, k, s', next,
              (congrArg KernZustand.laeuft kern).trans laeuft⟩

end Gabbro.Core.Maschine

namespace Gabbro.Core.Ziel.Korrektheit

open Gabbro.Core
open Gabbro.Core.Maschine

/-- A live context that is nowhere dispatched stays nowhere dispatched across one tick:
    context steps and answers preserve all cores, an interrupt enters a resting handler
    (never the live context), and a crash is excluded on the open suffix. -/
theorem einheitVon_kein_wiedereinsatz (P : Katalog.Plattform) (t : Ast.Unit)
    {H : Katalog.Umgebung} {ρ : Maschine.Lauf (einheitVon P t)}
    (lauf : Maschine.Laeufe (einheitVon P t) H ρ)
    {η : Maschine.I.Lauf (einheitVon P t)} (valid : Maschine.I.Laeufe (einheitVon P t) η)
    (matched : Maschine.I.Laufabgleich ρ η)
    {a : Nat} {c : Maschine.Kontext} {f : Ast.Semantik.Befehl}
    (opened : Maschine.I.BleibtOffen η c f a)
    (crashfrei : ∀ t', a ≤ t' → (ρ.hw.angebot t').crash = false)
    (u : Nat) (hu : a ≤ u) (zminus zplus : Ast.Semantik.Zustand)
    (hzminus : ρ.zeit.zustand u = some zminus) (hzplus : ρ.zeit.zustand (u + 1) = some zplus)
    (weg : ∀ k, (zminus.kerne k).laeuft ≠ some c) (k : Maschine.Kern) :
    (zplus.kerne k).laeuft ≠ some c := by
  have live : zminus.status c = .laeuft := by
    have hlive : (η.zeit.zustand u).status c = .laeuft := (opened.2 u hu).2.1
    have heq : zminus = η.zeit.zustand u :=
      einheitVon_zustand_gleich P t matched u zminus hzminus
    rw [← heq] at hlive
    exact hlive
  cases htakt : ρ.zeit.takt u with
  | schritt label step =>
    rw [hzminus, hzplus] at step
    cases step with
    | schritt trans =>
      cases trans with
      | @kontext _ w plan spur _ _ _ _ regel aus =>
        obtain ⟨kerneEq, _⟩ := einheitVon_kontext_erhaelt_impl P t regel aus
        intro hk
        rw [kerneEq] at hk
        exact weg k hk
      | @antwort _ _ a_ev _ arrives =>
        obtain ⟨_, _, _, hstate⟩ := arrives
        obtain ⟨kerneEq, _⟩ := einheitVon_antwort_erhaelt hstate
        intro hk
        rw [kerneEq] at hk
        exact weg k hk
      | @interrupt _ _ id_ev _ enters =>
        obtain ⟨k', irq, c', nmi, _, _, _, dormant, _, _, hstate⟩ := enters
        have hne : c' ≠ c := by
          intro hcc
          rw [hcc] at dormant
          rw [live] at dormant
          cases dormant
        have skerne : zplus.kerne =
            (Maschine.Zustandseintritt zminus k' id_ev c' nmi).kerne := by
          have h := congrArg (fun (x : Ast.Semantik.Zustand) => x.kerne) hstate
          exact h
        have einkern : ∀ k, (Maschine.Zustandseintritt zminus k' id_ev c' nmi).kerne k =
            if k = k' then (zminus.kerne k').unterbrechen c' nmi else zminus.kerne k := by
          intro k
          by_cases heq : k = k'
          · rw [heq]
            show Function.update _ _ _ _ = _
            rw [Function.update_self, if_pos rfl]
          · show Function.update _ _ _ _ = _
            rw [Function.update_of_ne heq, if_neg heq]
        intro hk
        rw [skerne, einkern] at hk
        by_cases heq : k = k'
        · subst k
          simp only [if_true] at hk
          have hdispatch : ((zminus.kerne k').unterbrechen c' nmi).laeuft
              = some c' := rfl
          rw [hdispatch] at hk
          exact hne (Option.some.inj hk)
        · simp only [if_neg heq] at hk
          exact weg k hk
      | absturz crash =>
        obtain ⟨offer, _, _⟩ := crash
        have hc := crashfrei u hu
        rw [offer.2] at hc
        cases hc
  | wartet label eq _ =>
    rw [hzminus, hzplus] at eq
    have hseq : zplus = zminus := Option.some.inj eq
    intro hk
    rw [hseq] at hk
    exact weg k hk

/-- No interrupt displaces a live dispatched context from its core under the return
    premise: the displacement would vacate the core, while the demanded strictly later
    return starts with a re-dispatch, which the previous lemma excludes. The step data is
    taken unpacked so the caller can name the step core. -/
theorem einheitVon_keine_verdraengung (P : Katalog.Plattform) (t : Ast.Unit)
    {H : Katalog.Umgebung} {ρ : Maschine.Lauf (einheitVon P t)}
    (lauf : Maschine.Laeufe (einheitVon P t) H ρ)
    {η : Maschine.I.Lauf (einheitVon P t)} (valid : Maschine.I.Laeufe (einheitVon P t) η)
    (matched : Maschine.I.Laufabgleich ρ η)
    {a : Nat} {c : Maschine.Kontext} {f : Ast.Semantik.Befehl}
    (opened : Maschine.I.BleibtOffen η c f a)
    (crashfrei : ∀ t', a ≤ t' → (ρ.hw.angebot t').crash = false)
    (ret : Maschine.VerdraengungKehrtZurueckAbsturzfrei ρ)
    (d : Nat) (hd : a ≤ d) (k : Maschine.Kern)
    (s : Ast.Semantik.Zustand) (hs : ρ.zeit.zustand d = some s)
    (hdis : (s.kerne k).laeuft = some c)
    {id : Nat × Nat} {spur : Maschine.SchrittSpur Ast.Semantik.Zelle Int}
    {spost : Ast.Semantik.Zustand}
    (hsplus : ρ.zeit.zustand (d + 1) = some spost)
    (hspur : ρ.zeit.spur d = some (.interrupt id, spur))
    (kstep : Maschine.Kern) (hkk : kstep = k)
    (irq : Katalog.Unterbrechung) (cstep : Maschine.Kontext) (nmi : Bool)
    (dormant : s.status cstep = .ruht)
    (hstate : spost = {Maschine.Zustellzustand s (ρ.hw.angebot d) kstep id irq cstep nmi with
      graph := spost.graph}) :
    False := by
  have live : s.status c = .laeuft := by
    have hlive : (η.zeit.zustand d).status c = .laeuft := (opened.2 d hd).2.1
    have heq : s = η.zeit.zustand d :=
      einheitVon_zustand_gleich P t matched d s hs
    rw [← heq] at hlive
    exact hlive
  obtain ⟨hliveρ, hsingleρ⟩ := einheitVon_dispatch_eindeutig_rho P t lauf valid matched
  have hne : cstep ≠ c := by
    intro hcc
    rw [hcc] at dormant
    rw [live] at dormant
    cases dormant
  -- The post-state vacates the core: the handler runs there, nothing else moved.
  have nowhere : ∀ k'', (spost.kerne k'').laeuft ≠ some c := by
    have skerne : spost.kerne =
        (Maschine.Zustellzustand s (ρ.hw.angebot d) kstep id irq cstep nmi).kerne := by
      have h := congrArg (fun (x : Ast.Semantik.Zustand) => x.kerne) hstate
      exact h
    have einkern : ∀ k, (Maschine.Zustellzustand s (ρ.hw.angebot d) kstep id irq cstep nmi).kerne k =
        if k = kstep then (s.kerne kstep).unterbrechen cstep nmi else s.kerne k := by
      intro k
      by_cases heq : k = kstep
      · rw [heq]
        show Function.update _ _ _ _ = _
        rw [Function.update_self, if_pos rfl]
      · show Function.update _ _ _ _ = _
        rw [Function.update_of_ne heq, if_neg heq]
    intro k'' hk''
    rw [skerne, einkern] at hk''
    by_cases heq : k'' = kstep
    · subst k''
      simp only [if_true] at hk''
      have hdispatch : ((s.kerne kstep).unterbrechen cstep nmi).laeuft
          = some cstep := rfl
      rw [hdispatch] at hk''
      exact hne (Option.some.inj hk'')
    · simp only [if_neg heq] at hk''
      have hkk'' : k'' = k := hsingleρ d s c k'' k hs hk'' hdis
      exact heq (hkk''.trans hkk.symm)
  -- The return premise fires on the displacement; walk the return back to the
  -- vacated post-state. A return at the next tick contradicts the vacancy, and a
  -- later return steps back through a vacated tick by no re-dispatch.
  have crashfrei_ab_d : ∀ i, d ≤ i → ¬ Maschine.AbsturzAngeboten (einheitVon P t).katalog ρ.hw i := by
    intro i hi offer
    have hc := crashfrei i (hd.trans hi)
    rw [offer.2] at hc
    cases hc
  obtain ⟨r, hr, kret, zret, hzret, hret⟩ :=
    ret c k d crashfrei_ab_d ⟨s, hs, hdis, live⟩ ⟨id, spur, hspur⟩
  have key : ∀ u, d < u → ∀ z, ρ.zeit.zustand u = some z →
      ∀ k'', (z.kerne k'').laeuft = some c → False := by
    intro u hu
    obtain ⟨e, rfl⟩ : ∃ e, u = d + 1 + e := ⟨u - (d + 1), by omega⟩
    clear hu
    induction e with
    | zero =>
      intro z hz k'' hk
      simp only [Nat.add_zero] at hz
      have hseq : z = spost := Option.some.inj (hz.symm.trans hsplus)
      rw [hseq] at hk
      exact nowhere k'' hk
    | succ e ih =>
      intro z hz k'' hk
      have hu1 : d < d + 1 + e := by omega
      have hle : a ≤ d + 1 + e := Nat.le_trans hd (Nat.le_of_lt hu1)
      obtain ⟨z', hz', _⟩ := matched.zustand (d + 1 + e)
      have hzplus : ρ.zeit.zustand (d + 1 + e + 1) = some z := by
        have hstep : d + 1 + e + 1 = d + 1 + (e + 1) := by omega
        rw [hstep]
        exact hz
      have stepback : ∃ k''' z', ρ.zeit.zustand (d + 1 + e) = some z' ∧
          (z'.kerne k''').laeuft = some c := by
        by_contra hcon
        push_neg at hcon
        have weg : ∀ k''', (z'.kerne k''').laeuft ≠ some c := by
          intro k''' hk'''
          exact hcon k''' z' hz' hk'''
        exact (einheitVon_kein_wiedereinsatz P t lauf valid matched
          opened crashfrei (d + 1 + e) hle z' z hz' hzplus weg k'') hk
      obtain ⟨k''', z'', hz'', hk'''⟩ := stepback
      exact ih z'' hz'' k''' hk'''
  exact key r hr zret hzret kret hret

/-- On the open suffix the dispatch core never changes: context steps and answers
    preserve all cores, a crash is excluded, and an interrupt on the context's own
    core is excluded by the previous lemma. -/
theorem einheitVon_dispatch_konstant_neu (P : Katalog.Plattform) (t : Ast.Unit)
    {H : Katalog.Umgebung} {ρ : Maschine.Lauf (einheitVon P t)}
    (lauf : Maschine.Laeufe (einheitVon P t) H ρ)
    {η : Maschine.I.Lauf (einheitVon P t)} (valid : Maschine.I.Laeufe (einheitVon P t) η)
    (matched : Maschine.I.Laufabgleich ρ η)
    {a : Nat} {c : Maschine.Kontext} {f : Ast.Semantik.Befehl}
    (opened : Maschine.I.BleibtOffen η c f a)
    (crashfrei : ∀ t', a ≤ t' → (ρ.hw.angebot t').crash = false)
    (ret : Maschine.VerdraengungKehrtZurueckAbsturzfrei ρ) :
    ∃ k, ∀ t' (ht' : a ≤ t') (s : Ast.Semantik.Zustand),
      ρ.zeit.zustand t' = some s → (s.kerne k).laeuft = some c := by
  obtain ⟨hliveρ, hsingleρ⟩ := einheitVon_dispatch_eindeutig_rho P t lauf valid matched
  obtain ⟨sa, hsa, _⟩ := matched.zustand a
  have hseq_a : sa = η.zeit.zustand a :=
    einheitVon_zustand_gleich P t matched a sa hsa
  obtain ⟨k₀, hk₀η⟩ := opened.1
  have hk₀ : (sa.kerne k₀).laeuft = some c := hseq_a ▸ hk₀η
  refine ⟨k₀, fun t' ht' => ?_⟩
  have key : ∀ t', a ≤ t' → ∀ s, ρ.zeit.zustand t' = some s →
      (s.kerne k₀).laeuft = some c := by
    intro t' ht'
    obtain ⟨d, rfl⟩ : ∃ d, t' = a + d := ⟨t' - a, by omega⟩
    clear ht'
    induction d with
    | zero =>
      intro s hs_a
      simp only [Nat.add_zero] at hs_a
      have hsa_eq : sa = s := Option.some.inj (hsa.symm.trans hs_a)
      obtain ⟨k₁, hk₁⟩ := opened.1
      have hk₁ρ : (sa.kerne k₁).laeuft = some c := hseq_a ▸ hk₁
      have hkk : k₁ = k₀ := hsingleρ a sa c k₁ k₀ hsa hk₁ρ hk₀
      subst k₁
      rw [← hsa_eq]
      exact hk₀
    | succ d ih =>
      intro s' hs'
      have hsucc : a + (d + 1) = (a + d) + 1 := by omega
      rw [hsucc] at hs'
      have hm : a ≤ a + d := Nat.le_add_right a d
      cases htakt : ρ.zeit.takt (a + d) with
      | schritt label step =>
        cases hzn : ρ.zeit.zustand (a + d) with
        | none =>
          rw [hzn] at step
          cases step
        | some z =>
          rw [hzn] at step
          have ihz : (z.kerne k₀).laeuft = some c := ih z hzn
          cases hsuc : ρ.zeit.zustand ((a + d) + 1) with
          | none =>
            rw [hsuc] at step
            cases step
          | some s'' =>
            rw [hsuc] at step
            have hseq : s' = s'' := Option.some.inj (hs'.symm.trans hsuc)
            subst hseq
            cases step with
            | schritt trans =>
              cases trans with
              | @kontext _ _w _plan _spur _ _ _ _ regel aus =>
                obtain ⟨kerneEq, _⟩ := einheitVon_kontext_erhaelt_impl P t regel aus
                rw [kerneEq]
                exact ihz
              | @antwort _ _ a_ev _ arrives =>
                obtain ⟨_, _, _, hstate⟩ := arrives
                obtain ⟨kerneEq, _⟩ := einheitVon_antwort_erhaelt hstate
                rw [kerneEq]
                exact ihz
              | @interrupt _ _ id_ev _ enters =>
                obtain ⟨k', irq, c', nmi, _hoffer, _haus, _nimmt, dormant,
                  _haussen, _hmem, hstate⟩ := enters
                by_cases heq : k₀ = k'
                · subst k'
                  have hspur := label
                  exact (einheitVon_keine_verdraengung P t lauf valid matched
                    opened crashfrei ret (a + d) hm k₀ z hzn ihz hs'
                    hspur k₀ rfl irq c' nmi dormant hstate).elim
                · have skerne : s'.kerne =
                      (Maschine.Zustandseintritt z k' id_ev c' nmi).kerne := by
                    have h := congrArg (fun (x : Ast.Semantik.Zustand) => x.kerne) hstate
                    exact h
                  have einkern : ∀ k, (Maschine.Zustandseintritt z k' id_ev c' nmi).kerne k =
                      if k = k' then (z.kerne k').unterbrechen c' nmi else z.kerne k := by
                    intro k
                    by_cases heq : k = k'
                    · rw [heq]
                      show Function.update _ _ _ _ = _
                      rw [Function.update_self, if_pos rfl]
                    · show Function.update _ _ _ _ = _
                      rw [Function.update_of_ne heq, if_neg heq]
                  have hsame : (s'.kerne k₀) = (z.kerne k₀) := by
                    rw [skerne, einkern, if_neg heq]
                  rw [hsame]
                  exact ihz
              | absturz crash =>
                obtain ⟨offer, _, _⟩ := crash
                have hc := crashfrei (a + d) hm
                rw [offer.2] at hc
                cases hc
      | wartet label eq _ =>
        cases hzn : ρ.zeit.zustand (a + d) with
        | none =>
          rw [hzn] at eq
          have hcon := hs'.symm.trans eq
          cases hcon
        | some z =>
          rw [hzn] at eq
          have ihz : (z.kerne k₀).laeuft = some c := ih z hzn
          cases hsuc : ρ.zeit.zustand ((a + d) + 1) with
          | none =>
            have hcon := hs'.symm.trans hsuc
            cases hcon
          | some s'' =>
            rw [hsuc] at eq
            have hzz : s'' = z := Option.some.inj eq
            have hseq : s' = s'' := Option.some.inj (hs'.symm.trans hsuc)
            rw [hseq, hzz]
            exact ihz
  exact key t' ht'

end Gabbro.Core.Ziel.Korrektheit
