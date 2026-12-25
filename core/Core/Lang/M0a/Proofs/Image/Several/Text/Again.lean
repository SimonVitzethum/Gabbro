module

public import Core.Lang.M0a.Proofs.Image.Several.Text.Runs
public import Core.Lang.M0a.Proofs.Image.Several.Crew.Firm

/-
  The runs of a text that is safe from each start of the machine on, the first and every one after a crash
  (`From.runs`, `Team.legs`): whatever the host answers and the parties do, however often the machine crashes, and with
  every trap
  the machine has.
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {img : SImage} {os : Os} {hw : SHw} {W : Sites} {n : Nat} {tr : STrace} {s s' : SState} {r :
    GReg → Nat}
  {fl : Flags} {P : Nat → Sight → Prop} {D : Nat → Deal} {B : Book}

/-- The place at which the machine starts with the registers `r` and the flags `fl`, and memory is zero: the
    thread owns every byte of the image but those of the locks. -/
def Place.begin (os : Os) (W : Sites) (r : GReg → Nat) (fl : Flags) : Place where
  at_ := 0
  reg q := word (r q)
  flags := (· = fl)
  own b := Covered os.loaded b ∧ ∀ l, ¬ W.Of l b
  val _ := 0
  stand _ := .out
  clean := True
  alone := True
  deal := ⟨fun _ _ => True, fun _ => none⟩

/-- **The machine at a start fits the books of a start**, whatever was accessed before a crash. -/
theorem Crew.begin (h : From img os hw W Never 0 (Place.begin os W r fl))
    (ht : s.threads = fun k => if k = 0 then some (Thread.start r fl) else none) (hm : ∀ b, s.mem b = 0)
    (hw' : ∀ l b, W.Of l b → b < 2 ^ 64 → Covered os.loaded b) (hl : s.mapped = os.loaded)
    (hb : ∀ i < n, ∀ b, Hits tr img i b → CrashBetween tr i n) :
    Crew tr img os W (Safe img os hw W Never) (fun _ => ⟨fun _ _ => True, fun _ => none⟩) n (Book.first os W) s := by
  have only : ∀ {k t}, s.threads k = some t → k = 0 ∧ t = Thread.start r fl := fun {k t} h1 => by
    rw [ht] at h1
    change (if k = 0 then some _ else none) = _ at h1
    split at h1
    · cases h1
      exact ⟨by assumption, rfl⟩
    · cases h1
  refine ⟨fun j hj => ?_, fun k t h1 _ => ?_, ⟨fun _ _ _ _ _ _ h1 => (nomatch h1),
    fun k k' _ _ _ h1 _ h2 _ _ _ => (only h1).1.trans (only h2).1.symm⟩, fun _ _ =>
      ⟨fun _ h1 => hl ▸ h1, fun b hlt => ?_⟩⟩
  · rw [ht]
    refine if_neg fun h1 => ?_
    rw [h1] at hj
    exact absurd hj (Nat.not_le.mpr (Nat.sub_pos_of_lt (small_word (by decide))))
  · obtain ⟨rfl, rfl⟩ := only h1
    refine ⟨⟨_, fun b => Covered os.loaded b ∧ ∀ l, ¬ W.Of l b, mask _ s.mem, fun _ => .out, True, True,
      ⟨fun _ _ => True, fun _ => none⟩⟩, ⟨rfl, fun b => ⟨fun h1 => first_in h1, fun h1 =>
        Classical.byContradiction fun h2 => by cases (first_out h2).symm.trans h1⟩, rfl,
        fun _ h1 => (nomatch h1), fun _ => rfl, fun _ j => Iff.rfl⟩, h _ ?_, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, fun _ => Iff.rfl, fun b h1 => (mask_in h1).trans (hm b), rfl, id, id, rfl⟩
  · by_cases h1 : Covered os.loaded b ∧ ∀ l, ¬ W.Of l b
    · exact .inl (hl ▸ h1.1)
    · by_cases h3 : Covered os.loaded b
      · exact .inl (hl ▸ h3)
      refine .inr ⟨first_out h1, fun l h4 => h3 (hw' l b h4 hlt), fun i hi h2 => .inl (hb i hi b h2),
        fun _ _ h2 => (nomatch h2)⟩

theorem run_cold (hF : Firm img os hw) (hr : SRun img os hw s tr s') : tr.Cold := fun i u h => by
  obtain ⟨v, hs, _⟩ := hr.at_ h
  cases hs with
  | crashWarm hg =>
    have h1 := hg.2
    rw [hF.noPartialReset] at h1
    cases h1

theorem crash_untouched (h : tr[n]? = some (s, .crash)) (b : Nat) : ¬ Hits tr img n b := fun ⟨x, h1, _⟩ => by
  have h2 : tr.access img n = none := by rw [STrace.access, h]
  rw [STrace.touches, h] at h1
  change x ∈ (tr.access img n).toList.map _ at h1
  rw [h2] at h1
  cases h1

/-- **A text whose every start is safe runs with books**, under all the image admits. -/
theorem From.runs (hF : Firm img os hw) (hw' : ∀ l b, W.Of l b → b < 2 ^ 64 → Covered os.loaded b)
    (h : ∀ r fl, From img os hw W Never 0 (Place.begin os W r fl))
    (hr : SRun img os hw (SState.start os) tr s') (hout : OutsideKeeps tr img hw hw.confined)
    (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args) (hdis : Apart os) : ∃ G, Books tr img W G := by
  have hcase : ∀ k σ, Safe img os hw W Never k σ → σ.t.done = false → Case img os hw W (Safe img os hw W Never) k σ :=
    fun _ _ h1 hd => (h1.case hd).resolve_left id
  have zero : ∀ (x : Bytes) b, (if os.persistent b = true then x b else 0) = 0 := fun x b => by
    rw [hF.persistent]
    rfl
  have h0 : Crew tr img os W (Safe img os hw W Never) _ 0 (Book.first os W) (SState.start os) :=
    .begin (h os.startRegs os.startFlags) rfl (fun b => zero (fun b => os.startDurable b % 256) b) hw' rfl fun i hi =>
      absurd hi (Nat.not_lt_zero i)
  have h0m : ∀ b, (SState.start os).mem b = 0 := zero (fun b => os.startDurable b % 256)
  obtain ⟨G, h1, _⟩ := SRun.books hr (run_cold hF hr) hmap hun (first_fresh h0m)
    (I := fun n B s => (∃ D, Crew tr img os W (Safe img os hw W Never) D n B s) ∧ Lasting tr img n s)
    ⟨⟨_, h0⟩, fun g hg => absurd hg (Nat.not_lt_zero g), rfl, hF.loaded⟩ fun n B s e s'' ⟨⟨D, h1⟩, h2⟩ h3 h4 h5 h6 => by
      rcases h1.tame hF h2 hout hcase h5 h6 with h7 | rfl
      · obtain ⟨B', D', h8, h9⟩ := h1.goes hmap hun hdis hcase h3 h4 h5 h6 h7
        exact ⟨B', h8, ⟨D', h9⟩, h2.goes hF h1 hcase h5 h6 h7⟩
      · cases h6 with
        | crash =>
          refine ⟨Book.first os W, .crash rfl first_book (fun _ => Iff.rfl) (first_words (zero s.durable)), ⟨_, .begin
            (h (os.restartRegs (s.starts + 1)) (os.restartFlags (s.starts + 1))) rfl (zero s.durable) hw' rfl
              fun i hi b h7 => ?_⟩, fun g hg u k nn args r ps h7 => ?_, rfl, hF.loaded⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
            · exact ⟨n, s, hi, Nat.lt_succ_self n, h5⟩
            · exact absurd h7 (crash_untouched h5 b)
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hg with hg | rfl
            · exact h2.calls g hg _ _ _ _ _ _ h7
            · cases h5.symm.trans h7
  exact ⟨G, h1⟩

/-- **No run of the text of two contexts has a race, also at what context 1 left; the lock has one holder at a time, and
    the discipline of the locks holds**, whatever the bodies are, under all the image admits. -/
theorem Team.legs {π : Plan} (h : Team img os hw W Never π) (g : π.Sound img os W) (hF : Firm img os hw)
    (hr : SRun img os hw (SState.start os) tr s') (hout : OutsideKeeps tr img hw hw.confined)
    (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args) (hdis : Apart os) :
    RaceFree tr img ∧ LockExclusive tr img ∧ LockDiscipline tr img :=
  let ⟨_, h1⟩ := From.runs hF g.locks (fun r fl => h.first_safe g (p := Place.begin os W r fl) rfl g.loaded
    (fun _ => rfl) rfl) hr hout hmap hun hdis
  ⟨h1.raceFree, h1.lockExclusive, h1.lockDiscipline⟩

end Gabbro.Core.S.Ledger
