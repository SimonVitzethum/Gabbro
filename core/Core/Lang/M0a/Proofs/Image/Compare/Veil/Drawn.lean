module

public import Core.Lang.M0a.Proofs.Image.Compare.Veil.Able
public import Core.Lang.M0a.Proofs.Image.Compare.Veil.Secure
public import Core.Lang.M0a.Proofs.Image.Compare.Veil.Holds
public import Core.Lang.M0a.Proofs.Image.Compare.Draw

/-
  An image with levels tells an observer nothing above it in probability either: two adversaries that pick alike where
  the observer sees alike give it the same chances, whatever secrets they answer.
-/

@[expose] public section

namespace Gabbro.Core.Ref

variable {X : Type} {rnd : List X → X → Option (List Nat)} {fill : List X → X → Nat → X} {A A' : List X → X}

/-- What a step of a drawn run becomes with the draw `d`. -/
def drawnTo (rnd : List X → X → Option (List Nat)) (fill : List X → X → Nat → X) (A : List X → X) (h : List X)
    (d : Nat) : X :=
  match rnd h (A h) with
  | some _ => fill h (A h) d
  | none => A h

/-- Where the two adversaries keep their histories related, and draw with the same weights, a function that does not
    tell related histories apart has the same expectation under both. -/
theorem expOfG_related {R : List X → List X → Prop} {f : List X → ℚ}
    (hs : ∀ h h', ReachedG rnd fill A h → ReachedG rnd fill A' h' → R h h' → rnd h (A h) = rnd h' (A' h') ∧
      ∀ d, Drawable (rnd h (A h)) d → R (h ++ [drawnTo rnd fill A h d]) (h' ++ [drawnTo rnd fill A' h' d]))
    (hf : ∀ h h', ReachedG rnd fill A h → ReachedG rnd fill A' h' → R h h' → f h = f h') (n : Nat) :
    ∀ {h h' : List X}, ReachedG rnd fill A h → ReachedG rnd fill A' h' → R h h' →
      expOfG rnd fill A f n h = expOfG rnd fill A' f n h' := by
  induction n with
  | zero => exact fun h1 h2 h3 => hf _ _ h1 h2 h3
  | succ n ih =>
    intro h h' h1 h2 h3
    obtain ⟨h4, h5⟩ := hs h h' h1 h2 h3
    have go : ∀ d, Drawable (rnd h (A h)) d → expOfG rnd fill A f n (h ++ [drawnTo rnd fill A h d]) =
        expOfG rnd fill A' f n (h' ++ [drawnTo rnd fill A' h' d]) := fun d hd =>
      ih (.step d hd h1) (.step d (h4 ▸ hd) h2) (h5 d hd)
    unfold expOfG
    unfold drawnTo at go
    rw [← h4] at go ⊢
    cases hw : rnd h (A h) with
    | none =>
      rw [hw] at go
      exact go 0 fun _ a => nomatch a
    | some ws =>
      rw [hw] at go
      show (List.map _ _).sum = (List.map _ _).sum
      refine congrArg List.sum (List.map_congr_left fun d hd => ?_)
      by_cases h0 : ws.getD d 0 = 0
      · simp only [h0, Nat.cast_zero, zero_div, zero_mul]
      · refine congrArg _ (go d fun ws' a => ?_)
        cases a
        exact ⟨List.mem_range.1 hd, Nat.pos_of_ne_zero h0⟩

end Gabbro.Core.Ref

namespace Gabbro.Core.S

variable {hid : Nat → Bool} {img : SImage} {Γ : Nat → Level} {os : Os} {hw : SHw} {c : OsContract} {ℓ : Nat}

/-- No call that starts a thread comes after an answer above `ℓ`: whether a host starts a thread may depend on what it
    answered before. -/
def Early (img : SImage) (ℓ : Nat) (tr : STrace) : Prop :=
  ∀ (i j : Nat) (s s' : SState) (k n r q k' n' r' : Nat) (args args' : List Nat) (ps ps' : List Pending), j < i →
    tr[j]? = some (s, .call k n args r ps) → img.io.input n args = some q → ¬ Into (img.decl.qlabel q) ℓ →
    tr[i]? = some (s', .call k' n' args' r' ps') → img.io.spawns n' = false

/-- The text of an image that starts no thread, by its shape: the number of each system call is one the code has just
    set, and none is the call that starts a thread. -/
def Alone (img : SImage) (Γ : Nat → Level) : Prop :=
  ∀ a, img.code a = some .syscall → ∃ v, (Γ a).val .rax = some v ∧ img.io.spawns v = false

/-- An image whose text starts no thread starts none after a secret. -/
theorem Alone.early (ha : Alone img Γ) (V : Veil img hid Γ) (ho : OsOk c os) (hio : img.io = blindContract.io)
    (hc : c.io = img.io) (hs : c.spawnCall = 3) (hq : Quiet hw) {tr : STrace} {f : SState}
    (hr : SRun img os hw (SState.start os) tr f) (hv : Veiled img ℓ hid Γ tr) : Early img ℓ tr := by
  intro i j s s' k n r q k' n' r' args args' ps ps' _ _ _ _ h1
  have hk := run_known V ho hio hc hs hq hr (known_start V os) (fun s e _ h3 _ k n args r ps h4 h5 q => by
    obtain ⟨i, h1⟩ := List.mem_iff_getElem?.mp h3
    exact (((hv.at_ h1).starts k n r args ps h4 h5).2 q).1) _ (List.mem_of_getElem? h1)
  obtain ⟨u, h2, -⟩ := hr.at_ h1
  cases h2 with
  | call h3 h4 h5 =>
    obtain ⟨v, h6, h7⟩ := ha _ h5
    rw [(hk _ _ h3 h4 _ _ h6).1]
    exact h7

/-- An image with levels under a host of the blind contract on a quiet processor, whose runs keep the levels, start
    threads before they learn a secret, and reach no address that is not mapped. -/
structure Secretive (img : SImage) (c : OsContract) (os : Os) (hw : SHw) (hid : Nat → Bool) (Γ : Nat → Level)
    (ℓ : Nat) : Prop where
  io : img.io = blindContract.io
  contract : c.io = img.io
  spawn : c.spawnCall = 3
  host : OsOk c os
  quiet : Quiet hw
  even : Even img hw
  levels : Veil img hid Γ
  runs : ∀ tr f, SRun img os hw (SState.start os) tr f → OutsideKeeps tr img hw hw.confined →
    Veiled img ℓ hid Γ tr ∧ Early img ℓ tr ∧ NoBadAccess img f

/-- Where no secret was told before a call that starts a thread, the two histories are the same to a blind host. -/
theorem Secretive.blind (S : Secretive img c os hw hid Γ ℓ) {tr : STrace} {s s' u : SState} {k n r : Nat}
    {args : List Nat} {ps : List Pending} (hr : SRun img os hw (SState.start os) (tr ++ [(s, .call k n args r ps)]) u)
    (he : Early img ℓ (tr ++ [(s, .call k n args r ps)])) (h : Mirror img ℓ hid Γ s s') (hn : img.io.spawns n = true) :
    HistBlindEq c s.hist s'.hist := by
  have at_ : (tr ++ [(s, SEv.call k n args r ps)])[tr.length]? = some (s, .call k n args r ps) := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have clean : ∀ x ∈ s.hist, ∀ q, img.io.input x.2.1 x.2.2.1 = some q → Into (img.decl.qlabel q) ℓ := by
    intro x hx q hq
    by_cases hl : Into (img.decl.qlabel q) ℓ
    · exact hl
    · exfalso
      rcases run_told S.quiet.onward hr at_ x hx with h1 | h1 | ⟨s₀, h1⟩
      · cases h1
      · rw [h1, S.io] at hq
        cases hq
      · obtain ⟨j, h2⟩ := List.mem_iff_getElem?.mp h1
        by_cases hj : j < tr.length
        · exact Bool.false_ne_true ((he _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj h2 hq hl at_).symm.trans hn)
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hj)] at h2
          have h4 := congrArg Prod.snd (List.mem_singleton.mp (List.mem_of_getElem? h2))
          injection h4 with _ h4
          have h3 : n = 3 := by
            rw [S.io] at hn
            exact decide_eq_true_iff.mp hn
          rw [S.io, h4, h3] at hq
          cases hq
  have go : ∀ {l l' : HostHist}, List.Forall₂ (AlikeEntry img ℓ) l l' →
      (∀ x ∈ l, ∀ q, img.io.input x.2.1 x.2.2.1 = some q → Into (img.decl.qlabel q) ℓ) →
      l.map (blindBlankEntry c.io) = l'.map (blindBlankEntry c.io) := by
    intro l l' hl
    induction hl with
    | nil => exact fun _ => rfl
    | cons h1 _ ih =>
      intro hc
      rw [List.map_cons, List.map_cons, ih fun x hx => hc x (.tail _ hx)]
      refine congrArg (· :: _) ?_
      rcases h1 with h1 | h1 | ⟨h1, q, h2, h3⟩
      · rw [S.contract]; exact h1
      · rw [h1]
      · obtain ⟨-, h4⟩ := Prod.mk.inj h1
        obtain ⟨h4, h5⟩ := Prod.mk.inj h4
        exact (h3 (hc _ (.head _) q (by rw [h4, h5]; exact h2))).elim
  exact go h.hist clean

/-- The same threads can step at the end of two runs side by side. -/
theorem Secretive.able (S : Secretive img c os hw hid Γ ℓ) {tr : STrace} {s s' : SState}
    (hr : SRun img os hw (SState.start os) tr s) (hk : OutsideKeeps tr img hw hw.confined)
    (h : Mirror img ℓ hid Γ s s') (hkn : Known Γ s) (k : Nat) (he : Enabled img os hw s k) :
    Enabled img os hw s' k := by
  refine h.able S.levels S.host S.io S.contract S.spawn S.quiet hkn (fun e u hx ht => ?_) he
  have h1 := hr.snoc hx
  obtain ⟨h2, h3, -⟩ := S.runs _ _ h1 (hk.snoc (s := s) (e := e) (by rw [ht]; exact nofun))
  refine ⟨h2.at_ (i := tr.length) (by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl), ?_⟩
  rintro k n args r ps rfl hn
  exact S.blind h1 h3 h hn

theorem enabledSeenS_snoc (h : List SChoice) (x : SChoice) :
    enabledSeenS img os hw (h ++ [x]) = enabledSeenS img os hw h ++ [fun k => Enabled img os hw x.2 k] := by
  unfold enabledSeenS
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append]
  refine congrArg₂ (· ++ ·) (List.map_congr_left fun j hj => ?_) ?_
  · rw [List.take_append_of_le_length (Nat.le_of_lt_succ (List.mem_range.mp hj))]
  · rw [List.map_singleton, List.take_of_length_le (by rw [List.length_append, List.length_singleton]), lastS_snoc]

/-- Two histories side by side: the observer has seen the same picks and the same threads able to step, and the two
    runs differ in secrets alone. -/
structure Related (img : SImage) (os : Os) (hw : SHw) (ℓ : Nat) (hid : Nat → Bool) (Γ : Nat → Level)
    (h h' : List SChoice) : Prop where
  seen : (h.map fun x => viewS img ℓ x.1) = h'.map fun x => viewS img ℓ x.1
  able : enabledSeenS img os hw h = enabledSeenS img os hw h'
  pair : Paired img ℓ False hid Γ (traceOf os h) (traceOf os h')
  last : Mirror img ℓ hid Γ (lastS os h) (lastS os h')
  known : Known Γ (lastS os h)

theorem viewS_some (e : SEv) : viewS img ℓ (some e) ≠ none := by
  cases e with
  | call k n args r ps =>
    obtain ⟨_, _, h, -⟩ := viewS_call (img := img) (ℓ := ℓ) k n args r ps
    rw [h]
    exact nofun
  | outside p a v =>
    show (if _ then _ else _) ≠ none
    split <;> exact nofun
  | _ => exact nofun

/-- A step both take that the observer sees alike keeps the two histories side by side. -/
theorem Related.step (S : Secretive img c os hw hid Γ ℓ) {A A' : SAdversary} (hA : ValidSF img os hw A)
    (hA' : ValidSF img os hw A') {h h' : List SChoice} (R : Related img os hw ℓ hid Γ h h')
    (hr : ReachedSF img os hw A h) (hr' : ReachedSF img os hw A' h') {d : Nat}
    (hd : Ref.Drawable (drawSF img os (A h)) d) (hd' : Ref.Drawable (drawSF img os (A' h')) d)
    (hv : viewS img ℓ (pickSF img os hw A h d).1 = viewS img ℓ (pickSF img os hw A' h' d).1) :
    Related img os hw ℓ hid Γ (h ++ [pickSF img os hw A h d]) (h' ++ [pickSF img os hw A' h' d]) := by
  have hn : ReachedSF img os hw A (h ++ [pickSF img os hw A h d]) := .step d hd hr
  have hn' : ReachedSF img os hw A' (h' ++ [pickSF img os hw A' h' d]) := .step d hd' hr'
  have h1 := hn.run hA
  have h1' := hn'.run hA'
  have k1 := hA.1 _ hn
  have k1' := hA'.1 _ hn'
  have a1 := hA.2 h d hr hd
  have a1' := hA'.2 h' d hr' hd'
  have b1 := (S.runs _ _ (hr'.run hA') (hA'.1 _ hr')).2.2
  revert hv h1 h1' k1 k1' a1 a1'
  generalize pickSF img os hw A h d = x
  generalize pickSF img os hw A' h' d = x'
  intro hv h1 h1' k1 k1' a1 a1'
  suffices hs : Paired img ℓ False hid Γ (traceOf os (h ++ [x])) (traceOf os (h' ++ [x'])) ∧
      Mirror img ℓ hid Γ x.2 x'.2 ∧ Known Γ x.2 by
    obtain ⟨g1, g2, g3⟩ := hs
    have l : lastS os (h ++ [x]) = x.2 := lastS_snoc h x
    have l' : lastS os (h' ++ [x']) = x'.2 := lastS_snoc h' x'
    refine ⟨?_, ?_, g1, by rw [l, l']; exact g2, by rw [l]; exact g3⟩
    · rw [List.map_append, List.map_append, R.seen, List.map_singleton, List.map_singleton, hv]
    · rw [enabledSeenS_snoc, enabledSeenS_snoc, R.able]
      rw [l] at h1
      rw [l'] at h1'
      refine congrArg (fun p => _ ++ [p]) (funext fun k => propext ⟨?_, ?_⟩)
      · exact S.able h1 k1 g2 g3 k
      · exact S.able h1' k1' g2.symm (g3.beside g2) k
  rw [traceOf_snoc] at h1 k1
  rw [traceOf_snoc, traceOf_snoc]
  obtain ⟨e, u⟩ := x
  obtain ⟨e', u'⟩ := x'
  rcases a1 with ⟨a1, a2⟩ | ⟨e, a1, a2⟩
  · rcases a1' with ⟨a1', a2'⟩ | ⟨e', a1', a2'⟩
    · cases a1
      cases a1'
      cases a2
      cases a2'
      exact ⟨by simp only [Option.map_none, Option.toList_none, List.append_nil]; exact R.pair, R.last,
        R.known⟩
    · cases a1
      cases a1'
      exact (viewS_some _ hv.symm).elim
  · rcases a1' with ⟨a1', a2'⟩ | ⟨e', a1', a2'⟩
    · cases a1
      cases a1'
      exact (viewS_some _ hv).elim
    · cases a1
      cases a1'
      have at_ : (traceOf os h ++ [(lastS os h, e)])[(traceOf os h).length]? = some (lastS os h, e) := by
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      obtain ⟨g1, g2, -⟩ := S.runs _ _ h1 k1
      have g3 := g1.at_ at_
      obtain ⟨g4, g5⟩ := R.last.two S.levels S.host S.io S.contract S.spawn S.quiet R.known g3 b1
        (fun k n args r ps b hn => by subst b; exact S.blind h1 g2 R.last hn) a2 a2' hv
      exact ⟨List.rel_append R.pair (.cons ⟨R.last, g4⟩ .nil), g5, R.known.step S.levels S.host S.io S.contract S.spawn
        S.quiet (fun k n args r ps b hn q => ((g3.starts k n r args ps b hn).2 q).1) a2⟩

/-- The weights of an answer are what the observer sees of its question. -/
theorem drawS_view {x x' : SChoice} (h : viewS img ℓ x.1 = viewS img ℓ x'.1) : drawS img x = drawS img x' := by
  have key : ∀ x : SChoice, drawS img x = (viewS img ℓ x.1).bind fun e => match e with
      | .call _ _ (q :: _) _ _ => if img.decl.random q = [] then none else some (img.decl.random q)
      | _ => none := by
    rintro ⟨e, s⟩
    cases e with
    | none => rfl
    | some e =>
      cases e with
      | call k n args r ps =>
        obtain ⟨y, z, h1, -⟩ := viewS_call (img := img) (ℓ := ℓ) k n args r ps
        rw [h1]
        show (match img.io.input n args with | some q => _ | none => none) =
          (match SEv.call k 0 (img.io.input n args).toList y z with | .call _ _ (q :: _) _ _ => _ | _ => none)
        cases img.io.input n args <;> rfl
      | outside p a v =>
        show none = Option.bind (if _ then _ else _) _
        split <;> rfl
      | _ => rfl
  rw [key, key, h]

/-- Two calls an observer sees alike it sees alike also with the same draw as their answer. -/
theorem viewS_filled {k n r k' n' r' : Nat} {args args' : List Nat} {ps ps' : List Pending}
    (h : viewS img ℓ (some (.call k n args r ps)) = viewS img ℓ (some (.call k' n' args' r' ps'))) (d : Nat) :
    viewS img ℓ (some (.call k n args d ps)) = viewS img ℓ (some (.call k' n' args' d ps')) := by
  have hin : k = k' ∧ img.io.input n args = img.io.input n' args' := by
    obtain ⟨_, _, h1, -⟩ := viewS_call (img := img) (ℓ := ℓ) k n args r ps
    obtain ⟨_, _, h2, -⟩ := viewS_call (img := img) (ℓ := ℓ) k' n' args' r' ps'
    rw [h1, h2] at h
    injection h with h
    injection h with h3 _ h4 _ _
    refine ⟨h3, ?_⟩
    revert h4
    cases img.io.input n args <;> cases img.io.input n' args' <;> intro h4 <;> first | rfl | (cases h4; done) |
      exact congrArg some (List.cons.inj h4).1
  obtain ⟨rfl, hin⟩ := hin
  cases hi : img.io.input n args with
  | none =>
    rw [hi] at hin
    simp only [viewS, hi, ← hin, Option.isNone_none, if_true] at h ⊢
    injection h with h
    injection h with _ _ _ _ h
    rw [h]
  | some q =>
    rw [hi] at hin
    by_cases h1 : img.decl.qlabel q &&& ℓ = img.decl.qlabel q
    · simp only [viewS, hi, ← hin, Option.isNone_some, Bool.false_eq_true, if_false, h1, decide_true, if_true] at h ⊢
      injection h with h
      injection h with _ _ _ _ h
      rw [h]
    · simp only [viewS, hi, ← hin, Option.isNone_some, Bool.false_eq_true, if_false, h1, decide_false] at h ⊢
      exact h

/-- **An image with levels tells an observer at `ℓ` nothing above it in probability.** -/
theorem Secretive.probSecure (S : Secretive img c os hw hid Γ ℓ)
    (hw₀ : ∀ q ws, img.decl.random q = ws → ws ≠ [] → 0 < ws.sum) : ProbSecure img os hw ℓ := by
  refine ⟨hw₀, fun A A' hA hA' _ _ _ _ hb _ n T => ?_⟩
  have obs : ∀ h h', ReachedSF img os hw A h → Related img os hw ℓ hid Γ h h' →
      observe img hw ℓ (traceOf os h) = observe img hw ℓ (traceOf os h') := fun h h' hr R => by
    have h1 := hr.run hA
    exact ((Both.of_run S.levels S.host S.io S.contract S.spawn S.quiet h1 (S.runs _ _ h1 (hA.1 _ hr)).1
      R.pair).observe S.quiet S.even).symm
  refine Ref.expOfG_related (R := Related img os hw ℓ hid Γ) (fun h h' hr hr' R => ?_) (fun h h' hr _ R => ?_) n
    .nil .nil ⟨rfl, rfl, .nil, ?_, known_start S.levels os⟩
  · have hv := (hb h h' hr hr' R.seen R.able (obs h h' hr R)).1
    have hd : drawSF img os (A h) = drawSF img os (A' h') := by
      unfold drawSF
      rw [drawS_view hv]
    refine ⟨hd, fun d hdr => R.step S hA hA' hr hr' hdr (hd ▸ hdr) ?_⟩
    unfold pickSF
    rw [← hd]
    cases hw₁ : drawSF img os (A h) with
    | none => exact hv
    | some ws =>
      have hfr : os.freshRandom = true := by
        cases hfr : os.freshRandom with
        | true => rfl
        | false =>
          unfold drawSF at hw₁
          rw [hfr] at hw₁
          cases hw₁
      have hw₂ := hd.symm.trans hw₁
      unfold drawSF at hw₁ hw₂
      rw [hfr] at hw₁ hw₂
      obtain ⟨k, n, args, r, ps, h3, h4⟩ := fillS_eq (os := os) (hw := hw) A h d hw₁
      obtain ⟨k', n', args', r', ps', h3', h4'⟩ := fillS_eq (os := os) (hw := hw) A' h' d hw₂
      dsimp only
      unfold fillSF
      rw [hfr]
      show viewS img ℓ (fillS os hw h (A h) d).1 = viewS img ℓ (fillS os hw h' (A' h') d).1
      rw [h4, h4']
      rw [h3, h3'] at hv
      exact viewS_filled hv d
  · have h1 : (observe img hw ℓ (traceOf os h), enabledSeenS img os hw h) =
        (observe img hw ℓ (traceOf os h'), enabledSeenS img os hw h') := by rw [obs h h' hr R, R.able]
    have h2 : T (observe img hw ℓ (traceOf os h), enabledSeenS img os hw h) ↔
        T (observe img hw ℓ (traceOf os h'), enabledSeenS img os hw h') := by rw [h1]
    by_cases h3 : T (observe img hw ℓ (traceOf os h'), enabledSeenS img os hw h')
    · exact (if_pos (h2.mpr h3)).trans (if_pos h3).symm
    · exact (if_neg fun h4 => h3 (h2.mp h4)).trans (if_neg h3).symm
  · exact ⟨fun j => (by
      show Option.Rel _ (if j = 0 then _ else _) (if j = 0 then _ else _)
      split
      · exact .some ⟨rfl, rfl, rfl, rfl, .nil, fun _ => ⟨rfl, fun _ _ => rfl, fun _ => rfl,
          fun r v hv => (nomatch (S.levels.start r).symm.trans hv), .nil⟩⟩
      · exact .none), fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, .nil, rfl, rfl⟩

/-- **The premises of `Secretive.probSecure` hold together** for a program that receives a secret, on every even
    hardware and under every host they speak of, where the text declares no party outside. -/
theorem secretive_erfuellbar {D : SDecl} (hp : ∀ p, D.outside p = false ∧ D.device p = false)
    (hc : c.io = blindContract.io) (hs : c.spawnCall = 3) (ho : OsOk c os) (hq : Quiet hw)
    (he : Even (askImage D) hw) : ∃ hid Γ, Secretive (askImage D) c os hw hid Γ ℓ := by
  have ha : Alone (askImage D) askLevel := fun a h => by
    rcases ask_calls h with rfl | rfl
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨4, rfl, rfl⟩
  refine ⟨_, _, rfl, hc, hs, ho, hq, he, ask_veil, fun tr f hr hk => ?_⟩
  have hv := ask_veiled (ℓ := ℓ) hp hc hs ho hq ⟨⟨f, hr⟩, hk⟩
  refine ⟨hv, ha.early ask_veil ho rfl hc hs hq hr hv, ?_⟩
  rintro k t o - - (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | h) <;>
    rcases askCode_cases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

end Gabbro.Core.S
