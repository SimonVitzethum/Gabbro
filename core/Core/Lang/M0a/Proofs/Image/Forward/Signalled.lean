module

public import Core.Lang.M0a.Proofs.Image.Forward.Host
public import Core.Lang.M0a.Proofs.Image.Forward.Program
public import Core.Lang.M0a.Proofs.Image.Sim.Waits

/-
  A signal ends a wait of the image: wherever the lines wait for an answer, machine S has a run in which a signal comes
  (`Shadows.signalled`), and there are lines, an image and a host for which this is so (`signalled_erfuellbar`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable {k : KCode} {img : S.SImage} {os : S.Os} {hw : S.SHw} {M : Nat}

/-- A machine that stands at a wait comes to a signal. -/
theorem Stood.signalled {I : Img} {P : Plan I} {s : S.SState} (H : Host I img os hw) (W : Willing I os) {R : Regs}
    {B : Nat → Nat} {L : List (Nat × Nat)} {K : List KCode} {m : Nat}
    (h : Stood P M os ⟨R, B, L, .atom (.take m m) k, K, false⟩ s) (hs : os.signals = true) :
    ∃ tr s', Went img os hw s tr s' [] [] ∧ ∃ x, (x, S.SEv.intr 0) ∈ tr := by
  obtain ⟨t, A, hr⟩ := h
  obtain ⟨tr₁, t₁, s₁, d₁, N₁, h1, h2, h3, ⟨hd, hc, hw', h0⟩, _⟩ :=
    drive H W (wait_ready (w := dead ⟨R, B, L, .atom (.take m m) k, K, false⟩) hr) rfl rfl (A.same rfl)
  subst hd
  obtain ⟨rfl, _⟩ := List.append_eq_nil_iff.mp h2.symm
  obtain ⟨tr₂, _, s₂, _, _, g1, _, _, x, hx⟩ := h3.broken H hc hw' h0 hs h3.maps
  exact ⟨_, s₂, h1.trans g1, x, List.mem_append_right _ hx⟩

/-- **Wherever the lines wait for an answer, the image has a run in which a signal ends the wait.** -/
theorem Shadows.signalled {P : Plan (treeImg k)} {l : List (Option Deed)} {u : Mid} (H : Host (treeImg k) img os hw)
    (W : Willing (treeImg k) os) (h : Shadows k P M img os hw l u) {m : Nat} {k' : KCode}
    (hu : u.now = .atom (.take m m) k') (ho : u.over = false) (hs : os.signals = true) :
    ∃ (tr : S.STrace) (i : Nat) (st : S.SState), S.Runs img os hw tr ∧ tr[i]? = some (st, S.SEv.intr 0) := by
  obtain ⟨tr, s, h1, h2, _⟩ := h.run
  obtain ⟨R, B, L, n, K, o⟩ := u
  cases hu
  cases ho
  obtain ⟨tr', s', h3, x, hx⟩ := (h2 rfl).signalled H W hs
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (List.mem_append_right tr hx)
  exact ⟨_, i, x, ⟨⟨s', (h1.trans h3).run⟩, own_keeps fun q hq => mine_own ((h1.trans h3).mine q hq)⟩, hi⟩

/-- One step without a deed more. -/
theorem Shadows.quiet {ro : Nat → Role} {hl : Slack k ro} {l : List (Option Deed)} {u v : Mid}
    (H : Host (treeImg k) img os hw) (W : Willing (treeImg k) os)
    (h : Shadows k (treePlan k ro hl) M img os hw l u) (hs : u.Step none v) (hv : v.over = false) :
    Shadows k (treePlan k ro hl) M img os hw l v := by
  obtain ⟨tr, s, h2, h3⟩ := h.go H W hs hv fun _ _ => trivial
  exact ⟨.step h.story hs, step_placed hs nofun h.placed, tr, s,
    h2.cast (List.append_nil _) (List.append_nil _), fun _ => h3, fun h => by rw [hv] at h; cases h⟩

/-- Lines that wait: question 1, and question 2 where a signal came. -/
def waiting : KCode := awaits 1 2 0 1 (.atom .stop .done)

/-- The roles of their registers. -/
def waitingRole : Nat → Role
  | 1 | 2 | 3 => .loose
  | 7 => .msg
  | _ => .num

/-- A contract with signals, and with memory for the image. -/
def waitingContract : S.OsContract :=
  { S.genericContract with zeroesMaps := true, loaded := [(8 * ownWord, 4096)] }

/-- An image of the lines `k`. -/
def bareImage (k : KCode) : S.SImage where
  code l := ((treeImg k).code l).map Prod.fst
  ann l := ((treeImg k).code l).bind Prod.snd
  io := S.genericContract.io
  decl :=
    { ctxOf := fun a => if a = 0 then some 0 else none, outside := fun _ => false, domain0 := fun _ => 0
      level := fun _ => 0, clearance := fun _ => 0, memLimit := fun _ => none, budget := fun _ => none
      share := fun _ => none, holdLimit := fun _ => none, reach := fun _ => none, release := fun _ _ => false
      protocol := fun _ => none, session := fun _ => none, ctDuration := none, recover := fun _ => true
      deterministic := false, faults := none, items := fun _ => false, random := fun _ => [], ends := [], terminates :=
          fun _ => false
      expected := fun _ => none, privacy := fun _ => none, guess := fun _ => none, qlabel := fun _ => 0
      durable := none }

/-- A machine without faults. -/
def bareHw : S.SHw :=
  { S.shwZero with
    freeTold := fun _ _ => false, stableHw := true, noPartialReset := true, imageIntact := true
    noUndeclaredAccess := true, residentPrivate := true, noPhysicalObservation := true, noRestore := true }

/-- Every instruction of an image of lines is one the processor has. -/
theorem image_encodable (hR : k.regCount ≤ 2 ^ 28) (hD : k.slots ≤ 2 ^ 28) {l : Nat} {x : S.SInstr × Option S.SOp}
    (h : k.fullImage[l]? = some x) : x.1.encodable = true := by
  have hs : ∀ r, InReach (k.sizeReg r) := fun r =>
    sizeReg_lt (Nat.two_pow_pos 28) (inside_regs fun x hx => Nat.lt_of_lt_of_le ((inside_count k).regs x hx) hR) r
  have h1 := sits_image (m := ownEnd k.slots) hR hD hs k (prologue k.slots).length _ (inside_count k)
    (fun x hx => (foldl_max _ 0).2 _ (List.mem_map_of_mem hx)) (Nat.le_refl _) fun a _ => Around.alone rfl a
  have h2 : Sits k.fullImage 0 _ := Sits.append (fun i x hx => ⟨((sits_prologue k.slots) i x hx).1, fun t ht =>
    Nat.le_trans (((sits_prologue k.slots) i x hx).2 t ht) (Nat.le_add_right _ _)⟩) (by rw [Nat.zero_add]; exact h1)
  exact (h2 l x h).1

/-- **There are such lines**: an image with a wait, a host with signals, and a run in which a signal comes. -/
theorem signalled_erfuellbar : ∃ (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i : Nat) (st : S.SState),
    os.signals = true ∧ S.Runs (bareImage waiting) os hw tr ∧ tr[i]? = some (st, S.SEv.intr 0) := by
  have hR : waiting.regCount = 9 := rfl
  have hD : waiting.slots ≤ 2 ^ 28 := Nat.le_of_ble_eq_true rfl
  have H : Host (treeImg waiting) (bareImage waiting) (S.refusingOs waitingContract) bareHw :=
    { code := fun _ => rfl
      ann := fun _ => rfl
      encodes := fun l i h => by
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
        exact image_encodable (by rw [hR]; exact Nat.le_of_ble_eq_true rfl) hD hx
      ctx := rfl
      io := rfl
      keeps := ⟨waitingContract, S.osOk_refusingOs rfl rfl rfl, rfl, rfl, rfl⟩
      persistent := fun _ => rfl
      zeroes := rfl
      few := hD
      own := fun _ => ⟨4096, Nat.le_of_ble_eq_true rfl, List.mem_cons_self⟩
      parties := fun _ h => h.elim nofun nofun
      told := rfl
      faults := rfl
      cpuFaults := rfl
      stableHw := rfl
      noPartialReset := rfl
      imageIntact := rfl
      noUndeclaredAccess := rfl
      residentPrivate := rfl
      noPhysicalObservation := rfl
      noRestore := rfl
      alone := treeImg_alone _ }
  have W : Willing (treeImg waiting) (S.refusingOs waitingContract) := willing _ fun _ => rfl
  have hf : Fine (Sound none 0) (fun _ => True) Regs.zero waiting :=
    awaits_fine (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) fun S hS =>
      fine_atom ⟨id, congrFun hS.1, fun _ => trivial⟩ fun _ _ hd => by cases hd
  have ht : By waitingRole .no waiting :=
    awaits_by rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨.no, ⟨rfl, rfl⟩, rfl⟩
  have hl : Slack waiting waitingRole := awaits_slack
  obtain ⟨tr, s, h1, h2⟩ := starts (M := 0) (s := S.SState.start (S.refusingOs waitingContract)) H W hD ht hf
    (awaits_closes (.inl rfl)) hl rfl (fun x => rfl) rfl rfl
  have h0 : Shadows waiting (treePlan waiting waitingRole hl) 0 _ _ _ [] (Mid.first waiting) :=
    ⟨.nil, .nil, tr, s, h1, fun _ => h2, nofun⟩
  -- the four lines before the wait
  have h3 := h0.quiet H W .set rfl
  have h4 := h3.deed H W (.send rfl) .nil fun _ _ => trivial
  have h5 := h4.deed H W .ask .nil fun _ _ => trivial
  have h6 := h5.quiet H W .set rfl
  obtain ⟨tr, i, st, h7, h8⟩ := h6.signalled H W rfl rfl rfl
  exact ⟨_, _, tr, i, st, rfl, h7, h8⟩

end Gabbro.Core.Lang.M0a.OnS.Forward
