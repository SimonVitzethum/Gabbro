module

public import Core.Annahme.Klausel.Wirkung.Erhaltung
public import Core.Maschine.Schritte

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Wirkung

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine

/-- A saved continuation restores a good frame: a named function resumes
    inside its recorded body. Top continuations carry no function. -/
def KontGut (code : List Befehl) (tab : List (Identifier × Nat × Nat))
    (k : Fortsetzung) : Prop :=
  ∀ f, k.funktion = some f →
    ∃ start len, (f, start, len) ∈ tab ∧ start ≤ k.pc ∧ k.pc < start + len

/-- A top continuation returns to the final end behind the entry call. -/
def TopKont (code : List Befehl) (k : Fortsetzung) : Prop :=
  k.funktion = none ∧ code[k.pc]? = some .ende

/-- The stack shape of a good frame: top-level frames are empty, the entry
    frame holds one top continuation, other frames hold either one top
    continuation (entered directly) or a call continuation over a top one. -/
def StapelGut (code : List Befehl) (tab : List (Identifier × Nat × Nat))
    (haupt : Identifier) (stack : List Fortsetzung) (f : Option Identifier) : Prop :=
  match f with
  | none => stack = []
  | some g =>
      (g.val = haupt.val ∧ ∃ k, stack = [k] ∧ TopKont code k) ∨
        (g.val ≠ haupt.val ∧ ((∃ k, stack = [k] ∧ TopKont code k) ∨
          (∃ k₁ k₂, stack = [k₁, k₂] ∧ KontGut code tab k₁ ∧
            k₁.funktion = some haupt ∧ TopKont code k₂)))

/-- Fully good frames: body position, matching definitions, shaped stack and
    a parsed top-level position. Every clause proof about runs goes through
    this invariant. -/
def RahmenVollGut (code : List Befehl) (tab : List (Identifier × Nat × Nat))
    (haupt : Identifier) (frame : Rahmen) : Prop :=
  RahmenGut code tab frame ∧
    FunktionenGut tab frame.funktionen ∧
    StapelGut code tab haupt frame.fortsetzungen frame.funktion ∧
    (frame.funktion = none →
      ((∃ fuel rest, parseStruktur code frame.pc fuel = some rest ∧
        ∀ e ∈ rest, e ∈ tab) ∨
        code[frame.pc]? = some .ende))

/-- Every frame of the state is fully good. -/
def ZustandVollGut (code : List Befehl) (tab : List (Identifier × Nat × Nat))
    (haupt : Identifier) (s : Zustand) : Prop :=
  ∀ c, RahmenVollGut code tab haupt (s.lokal c)

/-- Full goodness over an optional state: a failed load holds vacuously. -/
def ZustandVollGutOpt (code : List Befehl) (tab : List (Identifier × Nat × Nat))
    (haupt : Identifier) (s : Option Zustand) : Prop :=
  match s with
  | none => True
  | some s => ZustandVollGut code tab haupt s

/-- A call site of a body slice is recorded with its offset. -/
theorem rufStellenAux_mem {body : List Befehl} {k : Nat} {j : Nat}
    {b : Befehl} {name : Identifier}
    (hpos : body[j]? = some b) (hruf : rufName b = some name) :
    (j + k, name) ∈ rufStellenAux body k := by
  revert k j hpos hruf
  induction body with
  | nil =>
      intro k j hpos hruf
      simp only [List.getElem?_nil] at hpos
      cases hpos
  | cons hd tl ih =>
      intro k j hpos hruf
      cases j with
      | zero =>
          have hhd_eq : hd = b := Option.some.inj hpos
          subst hhd_eq
          simp only [rufStellenAux, hruf, List.mem_cons]
          exact Or.inl (by rw [Nat.zero_add])
      | succ j =>
          have hpos' : tl[j]? = some b := hpos
          have hmem : (j + (k + 1), name) ∈ rufStellenAux tl (k + 1) := ih _ _ hpos' hruf
          have heq : j + (k + 1) = (j + 1) + k := by omega
          rw [heq] at hmem
          simp only [rufStellenAux]
          cases hhd : rufName hd with
          | some n =>
              simp only [hhd, List.mem_cons]
              exact Or.inr hmem
          | none =>
              simp only [hhd]
              exact hmem

theorem rufStellen_mem {body : List Befehl} {j : Nat}
    {b : Befehl} {name : Identifier}
    (hpos : body[j]? = some b) (hruf : rufName b = some name) :
    (j, name) ∈ rufStellen body := by
  have hmem := rufStellenAux_mem (k := 0) hpos hruf
  simpa only [rufStellen, Nat.add_zero] using hmem

/-- The ideal twin of `privatSchritt`: a context step with a local or call
    head over an ideal run is the frame transfer of that instruction. -/
theorem privatSchrittIdeal {p : Fragment} {P : Katalog.Plattform}
    {ρ : Maschine.I.Lauf (Fragment.einheit p P)}
    {t : Nat} {c : Kontext} {w : PUnit} {spur : SchrittSpur Zelle Int}
    {s s' : Zustand} {b : Befehl}
    (hkopf : kopf p.code s c = some b)
    (hkl : b.klasse = .lokal ∨ b.klasse = .ruf)
    (hs : ρ.zeit.zustand t = s)
    (hspur : ρ.zeit.spur t = some (SchrittWahl.kontext c w, spur))
    (hs' : ρ.zeit.zustand (t + 1) = s') :
    PrivatFolge b c s s' := by
  have htakt := ρ.zeit.takt t
  rw [hs, hs'] at htakt
  cases htakt with
  | wartet heq heq2 hpause =>
      rw [hspur] at heq
      exact nomatch heq
  | schritt heq hstep =>
      rw [hspur] at heq
      cases Option.some.inj heq
      cases hstep with
      | kontext hkein hbereit hregel haus =>
          obtain ⟨i, hi, himpl⟩ := hregel
          have hsys : ((Fragment.einheit p P).system.regel b) =
              (b.form.mitStapelgrenze none).regel := rfl
          have hkopf_sys : (Fragment.einheit p P).system.kopf = kopf p.code := rfl
          rw [hkopf_sys] at hi
          have hbi : b = i := Option.some.inj (hkopf.symm.trans hi)
          rw [← hbi] at himpl
          rw [hsys] at himpl
          have hbound : (b.form.mitStapelgrenze none) = b.form := rfl
          rw [hbound] at himpl
          have hpriv : b.Privat := hkl.elim Or.inl (fun h => Or.inr (Or.inl h))
          have key : ∀ (u : Zustand) (plan : Plan),
              b.ideal c s w [plan] u →
              FuehrtSchrittAus (Fragment.einheit p P).einrichtung t c s u plan spur s' →
              PrivatFolge b c s s' := by
            intro u plan himpl haus
            obtain ⟨hplan, hu⟩ := (b.ideal_privat hpriv c s w [plan] u).mp himpl
            have hplanEq := (List.cons.inj hplan).1
            have hakt0 : (b.plan (s.lokal c) 0).aktion = .intern := by
              rw [Befehl.plan_lokal_ruf b hkl]
              rfl
            obtain ⟨hrahmen, hlesen, hsperren, v, fuehrt, hfolge, hnext⟩ := haus
            rw [hplanEq, hakt0] at fuehrt
            generalize spur.aussen = evs at fuehrt
            cases fuehrt with
            | intern =>
                subst hu
                refine ⟨?_, ?_, ?_, ?_⟩
                · rw [hnext]
                  simp only [Befehl.nach, Zustand.lokal, Function.update_self]
                · intro d hd
                  rw [hnext]
                  simp only [Befehl.nach, Zustand.lokal, Function.update_of_ne hd]
                · rw [hnext]
                  rfl
                · rw [hnext]
                  rfl
          exact key _ _ himpl haus


end Gabbro.Core.Annahme.Klausel.Wirkung
