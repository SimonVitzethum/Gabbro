/-
  File:      stage0/Stage0/Senke/Anweisung/Tor.lean
  Subject:   The named assumption at a gate (`TorOK`) and the steps of a gate's code: the arguments into the request
             block (`lowR_ok`), zeros into the unused registers (`zero_ok`), the kernel's answer (`sys_step`).

  `TorOK L O` is an explicit binding/user-logic premise: asked a bound gate's request -- the number,
  the arguments' words in the first argument registers, zero in the others -- in a memory that holds
  world `σ`, the service can answer with a word and a memory that holds the oracle's world, having
  changed nothing but the declared bytes. The oracle's raw answer agrees with the service's word
  decoded by `rohW`. This compiler theorem does not discharge software or OS contracts and does not
  classify them as hardware assumptions. Execution belongs to the assembly runner.

-/
module
public import Stage0.Senke.Rueckkehr
public import Stage0.Senke.Tore.Model
public import Stage0.Senke.Welt.Packen
public import Stage0.Senke.Ausdruck.Aggregat.Scalar
@[expose] public section


namespace Gabbro.Stage0.Senke

open Gabbro.Grammatik Runner.IR Runner.Mem BildMehr

set_option linter.unusedSectionVars false

variable [Kern]

variable {D : Deklaration} {L : Lay D}

/-- The kernel changes nothing but the world's bytes. -/
def KernW (L : Lay D) (m m' : Runner.Mem) : Prop :=
  m'.rd = m.rd ∧ m'.wr = m.wr ∧ ∀ y : Runner.W, ¬ (L.lo ≤ y.toNat ∧ y.toNat < L.hi) → m'.b y = m.b y

/-- The kernel's word as the oracle's raw answer, for a gate with `n` reasons: the signed word; with reasons, a
    listed `-errno` is its case `i + 1`, another error the word of no answer, a value `v` is `v * (n + 1)`. -/
def rohW (b : TorB) (n : Nat) (w : Runner.W) : Int :=
  if n = 0 then w.toInt
  else if -4095 ≤ w.toInt ∧ w.toInt ≤ -1 then
    match b.fehler.find? (fun e => e.1 == w.toInt) with
    | some (_, i) => (i : Int) + 1
    | none => -((n : Int) + 1)
  else w.toInt * ((n : Int) + 1)

/-- The world `σ` in memory, apart from column `f` of table `t`. -/
def WeltOhne (m : Runner.Mem) (L : Lay D) (σ : World D) (t : D.Tab) (f : D.Feld t) : Prop :=
  (∀ t' f' (k : Nat), (k : Int) < L.count t' → (∀ k' : Nat, (Zelle.elem t' f' k : Zelle D) ≠ .elem t f k') →
    ValueAt L m (BitVec.ofNat 64 (L.elem t' f' k)) 0 (D.typ t' f') (σ.slots t' k f')) ∧
  (∀ g, ValueAt L m (BitVec.ofNat 64 (L.ga g)) 0 (D.gtyp g) (σ.globs g))

/-- **The named assumption at the gates**: the kernel answers a bound gate's request as the oracle says. -/
class TorOK (L : Lay D) (O : Orakel D) : Prop where
  /-- A gate without a buffer: the kernel changes only the world, which then holds the oracle's. -/
  ans : ∀ (a : D.Ax) (b : TorB), L.tor a = some b → torGut b (D.aparams a).length = true →
    ptrParam (D.aparams a) = none →
    ∀ (σ : World D) (ρ : Env D (D.aparams a)) (q : Runner.Req) (m : Runner.Mem),
    q.nr = BitVec.ofNat 64 b.nr → ArgsW L (reqArg q) ρ → (∀ i, (D.aparams a).length ≤ i → i < 6 → reqArg q i = 0) →
    WeltAt m L σ →
    ∃ w x m', Kern.ans q m (some (w, x)) m' ∧ KernW L m m' ∧ WeltAt m' L (O.wirkt a σ ρ).1 ∧
      (O.wirkt a σ ρ).2 = rohW b (D.agruende a) w
  /-- A gate with a buffer at the address in its pointer's register, holding the table's bytes: the kernel changes
      only the buffer; the oracle's world is the old one apart from the table's byte field, whose elements are the
      buffer's bytes afterwards (a read-only buffer: the old ones). -/
  puf : ∀ (a : D.Ax) (b : TorB), L.tor a = some b → torGut b (D.aparams a).length = true →
    ∀ (j nt : Nat) (rw : Bool) (t : D.Tab) (f : D.Feld t), ptrParam (D.aparams a) = some (j, nt, rw) →
    D.tabNr nt = some t → L.byte t = some f → D.typ t f = .int 0 255 →
    ∀ (σ : World D) (ρ : Env D (D.aparams a)) (q : Runner.Req) (m : Runner.Mem),
    q.nr = BitVec.ofNat 64 b.nr → ArgsW L (reqArg q) ρ → (∀ i, (D.aparams a).length ≤ i → i < 6 → reqArg q i = 0) →
    WeltAt m L σ →
    (∀ i, i < pufW (D.count t).toNat → m.rd64 (reqArg q j + BitVec.ofNat 64 (8 * i)) =
      some (packV (fun k => wAt m (L.elem t f k)) (D.count t).toNat i 8)) →
    ∃ w x m', Kern.ans q m (some (w, x)) m' ∧ m'.rd = m.rd ∧ m'.wr = m.wr ∧
      (∀ y : Runner.W, ¬ ((reqArg q j).toNat ≤ y.toNat ∧
        y.toNat < (reqArg q j).toNat + 8 * pufW (D.count t).toNat) → m'.b y = m.b y) ∧
      WeltOhne m L (O.wirkt a σ ρ).1 t f ∧
      (∀ k, k < (D.count t).toNat → Enc L (D.typ t f) ((O.wirkt a σ ρ).1.slots t k f)
        (if rw then byteOf m' (reqArg q j) k else wAt m (L.elem t f k))) ∧
      (O.wirkt a σ ρ).2 = rohW b (D.agruende a) w

  /-- Provider representation duty: a returned reference names an existing cell
      of its nominal open region. Freshness and disjointness remain the source
      binding's user-logic contract; this is only its checked-layout realization.
      The zero remainder identifies the success payload of a fallible channel. -/
  ref_answer : ∀ (a : D.Ax) (n : Nat), D.aerg a = some (.ref n) →
    L.tor a ≠ none → ∀ (σ : World D) (ρ : Env D (D.aparams a)) (raw : Int),
    ((D.agruende a = 0 ∧ raw = (O.wirkt a σ ρ).2) ∨
      (O.wirkt a σ ρ).2 % ((D.agruende a : Int) + 1) = 0 ∧
        raw = (O.wirkt a σ ρ).2 / ((D.agruende a : Int) + 1)) →
    0 ≤ raw → ValueValid L (.ref n) (Val.vonZelle raw.toNat)
  /-- Explicit software-provider duty for caller-owned multiword results. -/
  area : AreaContract L O

theorem packV_congr {ws ws' : Nat → Runner.W} {c i : Nat} (h : ∀ k, k < c → ws k = ws' k) :
    (J : Nat) → packV ws c i J = packV ws' c i J
  | 0 => rfl
  | J + 1 => by
    simp only [packV]
    split
    · next hc => rw [packV_congr h J, h _ hc]
    · exact packV_congr h J

theorem wAt_of {m : Runner.Mem} {a : Nat} {w : Runner.W} (h : m.rd64 (BitVec.ofNat 64 a) = some w) : wAt m a = w := by
  simp only [wAt, h, Option.getD_some]

theorem enc_byte {τ : Ty} (hτ : τ = .int 0 255) {v : Wert D τ} {w : Runner.W} (h : Enc L τ v w) : w.toNat < 256 := by
  subst hτ
  simp only [Enc] at h
  subst h
  have h1 := v.lo_le
  have h2 := v.le_hi
  rw [BitVec.toNat_ofInt]
  omega

/-- **The named assumption at `awaits`** (A10, the memory model): a publication an acquire read meets is visible --
    the oracle never answers G's `sichtbarkeit` stop. -/
class SichtOK (O : Orakel D) : Prop where
  sicht : ∀ g σ, O.sichtbar g σ = true

theorem argsW_congr {f g : Nat → Runner.W} : {τs : List Ty} → (ρ : Env D τs) →
    (∀ j, j < τs.length → f j = g j) → ArgsW L f ρ → ArgsW L g ρ
  | [], .nil, _, _ => trivial
  | _ :: τs, .cons _ ρ, he, h => by
    simp only [ArgsW] at h ⊢
    exact ⟨by rw [← he 0 (by simp)]; exact h.1, argsW_congr ρ (fun j hj => he (j + 1) (by simp; omega)) h.2⟩

/-- The kernel changes only the world. -/
theorem kernW_agreeW {L : Lay D} {fp : Runner.W} {lo K : Nat} {m m' : Runner.Mem} (h : KernW L m m') :
    AgreeW L fp lo K m m' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact AgreeW.stark h1 h2 fun x _ hx => h3 x hx

/-- The word of slot `i`, zero where none is read. -/
def rdW (m : Runner.Mem) (fp : Runner.W) (i : Nat) : Runner.W := (m.rd64 (slot fp (BitVec.ofNat 64 i))).getD 0

theorem rd64_rdW {m : Runner.Mem} {fp : Runner.W} {K i : Nat} (hF : FrameOK m fp K) (hi : i < K) :
    m.rd64 (slot fp (BitVec.ofNat 64 i)) = some (rdW m fp i) := by
  simp only [rdW, Runner.Mem.rd64, hF.rd i hi, ↓reduceIte, Option.getD_some]

theorem rdW_of {m : Runner.Mem} {fp w : Runner.W} {i : Nat} (h : m.rd64 (slot fp (BitVec.ofNat 64 i)) = some w) :
    rdW m fp i = w := by
  simp only [rdW, h, Option.getD_some]

theorem slot_succ (fp : Runner.W) (s i : Nat) :
    slot fp (BitVec.ofNat 64 s) + BitVec.ofNat 64 (8 * i) = slot fp (BitVec.ofNat 64 (s + i)) := slot_plus fp s i

/-- Decode the gate request from the prepared argument slots, up to
    the point at which the host response is needed. -/
theorem sys_packet {m : Runner.Mem} {pc fp : Runner.W} {s : Nat} {q : Runner.Req}
    (hc : CodeAt m pc [ci 23 s s 0]) (small : s < 2 ^ 31)
    (h0 : m.rd64 (slot fp (BitVec.ofNat 64 s)) = some q.nr)
    (hr : ∀ i, i < 6 → m.rd64 (slot fp (BitVec.ofNat 64 (s + 1 + i))) = some (reqArg q i)) :
    RunP (step ⟨pc, fp⟩) m (.ask (.sys q) fun answer => Runner.opt answer fun result =>
      Runner.wr64 (slot fp (BitVec.ofNat 64 s)) result.1 ⟨pc + 16, fp⟩) m := by
  have hi := hc 0 (by simp)
  simp only [ci, II.o, List.getElem_cons_zero, Nat.mul_zero, BitVec.add_zero] at hi
  have e : ∀ i, i < 6 → slot fp (BitVec.ofNat 64 s) + BitVec.ofNat 64 (8 * (i + 1)) =
      slot fp (BitVec.ofNat 64 (s + 1 + i)) := fun i _ => by
    rw [slot_succ]; congr 2; omega
  have r1 := hr 0 (by decide); rw [← e 0 (by decide)] at r1
  have r2 := hr 1 (by decide); rw [← e 1 (by decide)] at r2
  have r3 := hr 2 (by decide); rw [← e 2 (by decide)] at r3
  have r4 := hr 3 (by decide); rw [← e 3 (by decide)] at r4
  have r5 := hr 4 (by decide); rw [← e 4 (by decide)] at r5
  have r6 := hr 5 (by decide); rw [← e 5 (by decide)] at r6
  have field := sx_nat small
  have pending := RunP.system_instruction (pointer := ⟨pc, fp⟩) (packet := q) hi
    (by rw [field]; exact h0) (by rw [field]; exact r1) (by rw [field]; exact r2)
    (by rw [field]; exact r3) (by rw [field]; exact r4) (by rw [field]; exact r5)
    (by rw [field]; exact r6)
  simpa only [field, nxt] using pending

theorem sys_answer {m m' : Runner.Mem} {pc fp : Runner.W} {K s : Nat} {q : Runner.Req} {w x : Runner.W}
    (packet : RunP (step ⟨pc, fp⟩) m (.ask (.sys q) fun answer => Runner.opt answer fun result =>
      Runner.wr64 (slot fp (BitVec.ofNat 64 s)) result.1 ⟨pc + 16, fp⟩) m)
    (hF : FrameOK m fp K) (hs : s < K)
    (hk : Kern.ans q m (some (w, x)) m') (hwr : m'.wr = m.wr) :
    Run (step ⟨pc, fp⟩) m ⟨pc + 16, fp⟩
      (write m' (slot fp (BitVec.ofNat 64 s)) 8 w.toNat) := by
  refine packet.before_run ?_
  refine Run.sys (a := some (w, x)) (m' := m') hk ?_
  simp only [Runner.opt]
  exact run_wr64 (wr64_some (by rw [hwr]; exact hF.wr s (by omega)))

/-- `sys s s`: the request from the slots `s .. s+6`, the kernel's answer `w` into slot `s`. -/
theorem sys_step {m m' : Runner.Mem} {pc fp : Runner.W} {K s : Nat} {q : Runner.Req} {w x : Runner.W}
    (hc : CodeAt m pc [ci 23 s s 0]) (hF : FrameOK m fp K) (hs : s + 7 ≤ K) (hK : K < 2 ^ 31)
    (h0 : m.rd64 (slot fp (BitVec.ofNat 64 s)) = some q.nr)
    (hr : ∀ i, i < 6 → m.rd64 (slot fp (BitVec.ofNat 64 (s + 1 + i))) = some (reqArg q i))
    (hk : Kern.ans q m (some (w, x)) m') (hwr : m'.wr = m.wr) :
    Star ⟨pc, fp⟩ m ⟨pc + BitVec.ofNat 64 (16 * [ci 23 s s 0].length), fp⟩
      (write m' (slot fp (BitVec.ofNat 64 s)) 8 w.toNat) :=
  .one (sys_answer (sys_packet hc (by omega) h0 hr) hF (by omega) hk hwr)

theorem zeroC_len : (d k : Nat) → (zeroC d k).length = k
  | _, 0 => rfl
  | d, k + 1 => by simp only [zeroC, List.length_cons, zeroC_len (d + 1) k]

/-- Zero into the `k` slots from `d`, nothing else changed. -/
theorem zero_ok {fp : Runner.W} {K : Nat} (hK : K < 2 ^ 31) : (k d : Nat) → (m : Runner.Mem) → (pc : Runner.W) →
    CodeAt m pc (zeroC d k) → CodeFar pc k fp K → FrameOK m fp K → d + k ≤ K →
    ∃ m', Star ⟨pc, fp⟩ m ⟨pc + BitVec.ofNat 64 (16 * k), fp⟩ m' ∧ Agree fp d K m m' ∧
      ∀ i, i < k → m'.rd64 (slot fp (BitVec.ofNat 64 (d + i))) = some 0
  | 0, d, m, pc, _, _, _, _ => ⟨m, by simpa using Star.refl _ m, Agree.refl _ _ _ _, fun _ h => absurd h (by omega)⟩
  | k + 1, d, m, pc, hc, hf, hF, hd => by
    have hroom := hF.room
    have hc' : CodeAt m pc ([ci 1 d 0 0] ++ zeroC (d + 1) k) := hc
    have s1 := const_step (k := 0) (codeAt_left hc') hF (by omega) hK (by decide)
    let m1 := write m (slot fp (BitVec.ofNat 64 d)) 8 (BitVec.ofInt 64 0).toNat
    have a1 : Agree fp d K m m1 := agree_write hroom (Nat.le_refl _) (by omega) _
    have hf1 := codeFar_right (n := 1) (k := k) (by simpa [Nat.add_comm] using hf)
    have hc1 := (codeAt_right hc').agree a1 (by simpa [zeroC_len] using hf1)
    simp only [List.length_singleton] at hc1
    obtain ⟨m2, s2, a2, hz⟩ := zero_ok hK k (d + 1) m1 _ hc1 hf1 (hF.agree a1) (by omega)
    have hr1 : m1.rd64 (slot fp (BitVec.ofNat 64 d)) = some (BitVec.ofInt 64 0) :=
      rd64_write_same (hF.rd d (by omega))
    refine ⟨m2, s1.trans (star_cast s2 (by simp) (by congr 1; rw [addr_norm]; congr 2; omega)),
      a1.trans (a2.mono (by omega)), fun i hi => ?_⟩
    rcases i with _ | i
    · rw [Nat.add_zero, agree_rd_low a2 hroom (by omega) (by omega), hr1]; rfl
    · have := hz i (by omega); rwa [show d + 1 + i = d + (i + 1) by omega] at this

/-- The foreign register profile has exactly one canonical word per scalar parameter. -/
theorem wortTy_spec {τ : Ty} (h : wortTy τ = true) :
    valueWords τ = 1 ∧ WordCompatible τ := by
  cases τ <;> simp_all [wortTy, valueWords, WordCompatible]
  exact of_decide_eq_true h

/-- The arguments of a gate into the slots from `d`, in order; nothing below `d` changed. -/
theorem lowR_ok {reserved : Nat} {Λ : List (Res D)} {L : Lay D} {fp : Runner.W} {K : Nat} {W : Runner.Mem → Prop} (σ₀ σ : World D) {same : σ₀ = σ}
    (hWL : ∀ m, W m → WeltAt m L σ) (hLay : LayIn L) :
    {Γ : Ctx} → {τs : List Ty} → (args : Args D Γ Λ τs) → (d : Nat) → (c : List II) → (top : Nat) →
    lowR L args d reserved = some (c, top) → top ≤ K → d + τs.length ≤ K →
    ∀ (m : Runner.Mem) (pc : Runner.W) (ρ : Env D Γ), Pre L m pc fp K d c ρ W reserved →
    ∃ m', Star ⟨pc, fp⟩ m ⟨pc + BitVec.ofNat 64 (16 * c.length), fp⟩ m' ∧ Agree fp d K m m' ∧
      ArgsW L (fun j => rdW m' fp (d + j)) (evalArgs σ₀ args σ ρ)
  | _, _, .nil, d, c, top, h, _, _, m, pc, ρ, _ => by
    simp only [lowR, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨m, by simpa using Star.refl _ m, Agree.refl _ _ _ _, trivial⟩
  | _, τ :: τs, .cons e rest, d, c, top, h, hK, hL, m, pc, ρ, hp => by
    simp only [lowR] at h
    split at h
    · next hτ =>
      simp only [List.length_cons] at hL
      obtain ⟨m2, s2, a2, hA⟩ := lowR_ok (same := same) σ₀ σ hWL hLay rest (d + 1) c top h hK (by omega) m pc ρ (hp.up (by omega))
      refine ⟨m2, s2, a2.mono (by omega), ?_⟩
      simp only [evalArgs, ArgsW]
      refine ⟨?_, argsW_congr _ (fun j _ => by simp only [show d + 1 + j = d + (j + 1) by omega]) hA⟩
      simp only [if_pos hτ]
    · next hptr =>
      split at h
      · next hwort =>
        simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
        obtain ⟨⟨ce, te⟩, he, ⟨cr, tr⟩, hr, hc⟩ := h
        simp only [Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        simp only [List.length_cons] at hL
        have hroom := hp.frame.room
        obtain ⟨m1, s1, a1, w, hw, hen⟩ := (lowE_ok (same := by intro _; exact same) (fp := fp) (K := K) σ₀ σ hWL hLay e d ce te he (by omega) m pc ρ hp.left).word (wortTy_spec hwort).2
        have hp1 := (hp.next a1 (Nat.le_refl _) (by omega)).up (d' := d + 1) (by omega)
        obtain ⟨m2, s2, a2, hA⟩ := lowR_ok (same := same) σ₀ σ hWL hLay rest (d + 1) cr tr hr (by omega) (by omega) m1 _ ρ hp1
        refine ⟨m2, s1.trans (by rw [pc_add1]; exact s2), a1.trans (a2.mono (by omega)), ?_⟩
        simp only [evalArgs, ArgsW]
        refine ⟨?_, ?_⟩
        · simp only [if_neg hptr]
          rw [Nat.add_zero, rdW_of (by rw [agree_rd_low a2 hroom (by omega) (by omega)]; exact hw)]; exact hen
        · refine argsW_congr _ (fun j _ => ?_) hA
          simp only [show d + 1 + j = d + (j + 1) by omega]
      · cases h

end Gabbro.Stage0.Senke
