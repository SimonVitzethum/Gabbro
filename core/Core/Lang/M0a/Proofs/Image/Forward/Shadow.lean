module

public import Core.Lang.M0a.Proofs.Image.Forward.Rooms
public import Core.Lang.M0a.Proofs.Image.Forward.Stage

/-
  Machine S follows the lines of the program (`shadow`): whatever a run of A does at a line, a run of the image does it
  too, with a host that answers as the outside of A did and finds a place for every room.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Memory

/-- The machine has done the deeds `l` and is before the line `u`, or its thread has ended with the lines. -/
structure Shadows (k : KCode) (P : Plan (treeImg k)) (M : Nat) (img : S.SImage) (os : S.Os) (hw : S.SHw)
    (l : List (Option Deed)) (u : Mid) : Prop where
  story : Story (Mid.first k) l u
  placed : Memory.Placed 512 29 u.rooms
  run : ∃ tr s, Went img os hw (S.SState.start os) tr s (l.filterMap Deed.shown) (l.filterMap Deed.mark) ∧
    (u.over = false → Stood P M os u s) ∧ (u.over = true → Gone s)

variable {k : KCode} {ro : Nat → Role} {hl : Slack k ro} {M : Nat} {img : S.SImage} {os : S.Os}
  {hw : S.SHw} {l : List (Option Deed)}
  {u v : Mid} {e : Option Deed}

/-- The machine does one more step of the lines. -/
theorem Shadows.go (H : Host (treeImg k) img os hw) (W : Willing (treeImg k) os)
    (h : Shadows k (treePlan k ro hl) M img os hw l u) (hs : u.Step e v) (hv : v.over = false)
    (hcan : ∀ mp, mp = bytes u.rooms ++ os.loaded → Can mp e) :
    ∃ tr s, Went img os hw (S.SState.start os) tr s (l.filterMap Deed.shown ++ seen e)
      (l.filterMap Deed.mark ++ marked e) ∧ Stood (treePlan k ro hl) M os v s := by
  obtain ⟨tr, s, h1, h2, _⟩ := h.run
  have h3 := h2 hs.source
  obtain ⟨tr', s', h4, h5⟩ := h3.goes H W hs hv (hcan _ (let ⟨_, A, _⟩ := h3; A.maps))
  exact ⟨_, s', h1.trans h4, h5⟩

/-- One deed more. -/
theorem Shadows.deed (H : Host (treeImg k) img os hw) (W : Willing (treeImg k) os) {d : Deed}
    (h : Shadows k (treePlan k ro hl) M img os hw l u) (hs : u.Step (some d) v) (hp : Memory.Placed 512 29 v.rooms)
    (hcan : ∀ mp, mp = bytes u.rooms ++ os.loaded → Can mp (some d)) :
    Shadows k (treePlan k ro hl) M img os hw (l ++ [some d]) v := by
  obtain ⟨tr, s, h1, h2⟩ := h.go H W hs (deed_over hs) hcan
  refine ⟨.deed h.story hs, hp, tr, s, h1.cast ?_ ?_, fun _ => h2, fun h => by rw [deed_over hs] at h; cases h⟩
  · rw [List.filterMap_append]
    show _ ++ (Deed.shown (some d)).toList = _ ++ [some d].filterMap Deed.shown
    rw [List.filterMap_cons]
    cases Deed.shown (some d) <;> rfl
  · rw [List.filterMap_append]
    show _ ++ (Deed.mark (some d)).toList = _ ++ [some d].filterMap Deed.mark
    rw [List.filterMap_cons]
    cases Deed.mark (some d) <;> rfl

/-- **Machine S follows the lines.** The memory `M` and the registers are within what the placement of rooms needs, and
    what was loaded lies below the first place of a room. -/
theorem shadow {c : Bool} (H : Host (treeImg k) img os hw) (W : Willing (treeImg k) os) (hs : k.slots ≤ 2 ^ 28)
    (ht : By ro .no k) (hf : Fine (Sound none M) (fun _ => True) Regs.zero k) (hc : Closes k) (hl : Slack k ro)
    (hM : M ≤ 2 ^ 38)
    (hr : k.regCount < 2 ^ 30) (hlo : ∀ q ∈ os.loaded, q.1 + q.2 ≤ 2 ^ 42) (hcr : c = true → hw.crashes = true)
    (hlook : ∀ {l u v q}, Story (Mid.first k) l u → u.Step (some (.look q none)) v → q ∉ Lang.M0a.answered [] (exs l))
    (honce : ∀ {l u v q}, Story (Mid.first k) l u → u.Step (some (.ask q)) v → q ∉ asksOf (exs l))
    (hask : ∀ {l u v q}, Story (Mid.first k) l u → u.Step (some (.ask q)) v → q ≠ 0) :
    Follower c (Mid.first k) (Shadows k (treePlan k ro hl) M img os hw) where
  first := by
    obtain ⟨tr, s, h1, h2⟩ := starts (M := M) (s := S.SState.start os) H W hs ht hf hc hl rfl (fun x => by
      show (if os.persistent x = true then os.startDurable x % 256 else 0) = 0
      rw [H.persistent]
      rfl) rfl rfl
    exact ⟨.nil, .nil, tr, s, h1, fun _ => h2, nofun⟩
  quiet := fun {l u v} h h1 => by
    refine ⟨.step h.story h1, step_placed h1 nofun h.placed, ?_⟩
    cases hv : v.over with
    | false =>
      obtain ⟨tr, s, h2, h3⟩ := h.go H W h1 hv fun _ _ => trivial
      exact ⟨tr, s, h2.cast (List.append_nil _) (List.append_nil _), fun _ => h3, nofun⟩
    | true =>
      obtain ⟨tr, s, h2, h3, _⟩ := h.run
      obtain ⟨tr', s', h4, h5⟩ := (h3 h1.source).ends H W h1 hv
      exact ⟨_, s', (h2.trans h4).cast (List.append_nil _) (List.append_nil _), nofun, fun _ => h5⟩
  deed := fun {l u v e} h h1 h2 => h.deed H W h1 (step_placed h1 (fun b n he => h2 b n (Option.some.inj he)) h.placed)
    fun _ _ => by
      cases e with
      | room b n => exact absurd rfl (h2 b n)
      | _ => trivial
  room := fun {l R B L g s w k K} h h0 => by
    obtain ⟨tr, x, _, h1, _⟩ := h.run
    obtain ⟨t, A, hrel⟩ := h1 rfl
    obtain ⟨h2, h3⟩ := room_fits hrel.holds (show InHand M 0 (.allocS g s w) _ from (FineOn.here hrel.fine).2.1)
    obtain ⟨b, h4, h5, h6⟩ := room_place h.placed (Nat.le_trans h2 hM) (Nat.lt_of_le_of_lt h3 hr) hlo
    exact ⟨b, h.deed H W (.room h0 h4 h5.1) h6 fun mp hm => by rw [hm]; exact h5⟩
  crash := fun {l u} h1 h => by
    obtain ⟨tr, s, h2, h3, h4⟩ := h.run
    have h5 : ∃ t, s.threads = (fun j => if j = 0 then some t else none) ∧ t.entry = 0 := by
      cases hu : u.over with
      | false => obtain ⟨t, A, _⟩ := h3 hu; exact ⟨t, A.only, A.entry⟩
      | true => obtain ⟨t, g1, g2, _⟩ := h4 hu; exact ⟨t, g1, g2⟩
    obtain ⟨tr', s', h6, h7⟩ := crashes (M := M) H W hs ht hf hc hl (hcr h1) h5
    exact ⟨.crash h.story, .nil, _, s', (h2.trans h6).cast (by rw [List.filterMap_append]; rfl)
      (by rw [List.filterMap_append]; rfl),
      fun _ => h7, nofun⟩
  sound := fun h => by
    obtain ⟨_, _, _, h1, _⟩ := h.run
    obtain ⟨_, _, hrel⟩ := h1 rfl
    have h2 := FineOn.here hrel.fine
    exact ⟨h2.1, h2.2.2 rfl⟩
  fresh := fun h h1 => by
    cases h1
    exact hlook h.story (.take nofun)
  once := fun h h1 => honce h.story h1
  asks := fun h => hask h.story .ask
  closes := fun h => by
    obtain ⟨_, _, _, h1, _⟩ := h.run
    obtain ⟨_, _, hrel⟩ := h1 rfl
    obtain ⟨_, h2, _⟩ := hrel.at_
    exact h2.2

end Gabbro.Core.Lang.M0a.OnS.Forward
