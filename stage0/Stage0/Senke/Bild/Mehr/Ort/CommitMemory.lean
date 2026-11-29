module

public import Stage0.Senke.Bild.Mehr.Ort.Segment
public import Grammatik.Zielsatz.Atomar.AtomarZiel
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Gabbro.Stage0.Senke.BildMehr

open Gabbro.Grammatik Gabbro.Stage0.Senke Gabbro.Stage0.Senke.BildLauf Runner Runner.IR
open Gabbro.Grammatik.Zielsatz

variable {D : Deklaration}

/-- The bytes of all allocated cells belonging to the selected carriers. -/
def carrierFootprint (layout : Lay D) (carriers : D.Tab ⊕ D.Glob → Prop) (byte : W) : Prop :=
  ∃ cell : Zelle D, cell.da layout ∧ carriers (Zelle.carrier cell) ∧
    cell.adr layout ≤ byte.toNat ∧ byte.toNat < cell.adr layout + cell.bytes

theorem carrierFootprint_bounds {layout : Lay D} {carriers : D.Tab ⊕ D.Glob → Prop} {byte : W}
    (inside : LayIn layout) (covered : carrierFootprint layout carriers byte) :
    layout.lo ≤ byte.toNat ∧ byte.toNat < layout.hi := by
  obtain ⟨cell, allocated, _, first, last⟩ := covered
  have span : layout.lo ≤ cell.adr layout ∧ cell.adr layout + cell.bytes ≤ layout.hi := by
    cases cell with
    | glob global => exact inside.2.1 global
    | elem table field index => exact inside.1 table field index allocated
  exact ⟨span.1.trans first, last.trans_le span.2⟩

theorem carrierFootprint_iff {layout : Lay D} {carriers : D.Tab ⊕ D.Glob → Prop}
    (separated : LayDis layout) {cell : Zelle D} (allocated : cell.da layout) {byte : W}
    (first : cell.adr layout ≤ byte.toNat) (last : byte.toNat < cell.adr layout + cell.bytes) :
    carrierFootprint layout carriers byte ↔ carriers (Zelle.carrier cell) := by
  constructor
  · rintro ⟨other, present, selected, before, after⟩
    have same : cell = other := by
      by_contra ne
      rcases separated.spans cell other allocated present ne with left | right <;> omega
    exact same.symm ▸ selected
  · intro selected
    exact ⟨cell, allocated, selected, first, last⟩

/-- Unguarded plain cells are private to the declared root whose call
    graph can write their carrier. The assignment is independent of the
    current instruction, so it remains valid across delayed TSO flushes. -/
def plainWriterFootprint [DecidableEq D.Fn] (E : Einheit D) (fs : List D.Fn)
    (layout : Lay D.mitRuhe) (thread : Faden) : W → Prop :=
  carrierFootprint layout fun carrier =>
    (∀ lock, ¬ Bewacht carrier lock) ∧ ¬ AtomarAusgenommen carrier ∧
    ∃ fn, kVon E.P.mitRuhe (fsRuhe fs) (initRuhe E.starts) thread fn = true ∧
      TraegerSchreibt fn carrier = true

/-- The checker excludes access from every other root to a byte reserved
    by a plain writer. This covers both writes and footprint reads, even
    when two declared roots start the same function. -/
theorem plainWriterFootprint_access [DecidableEq D.Fn] {E : Einheit D}
    {fs : Aufzaehlung D.Fn} {ls : Aufzaehlung D.Lock} {cs : Aufzaehlung (D.Tab ⊕ D.Glob)}
    {layout : Lay D.mitRuhe} (hardware : RootNativeFloat.Hardware)
    (accepted : akzeptiertX_pruefer.akzeptiert E fs.1 ls.1 cs.1 = true) (duties : StartPflicht E)
    (separated : LayDis layout) {cell : Zelle D.mitRuhe} (allocated : cell.da layout)
    {byte : W} (first : cell.adr layout ≤ byte.toNat) (last : byte.toNat < cell.adr layout + cell.bytes)
    {writer accessor : Faden} (privateByte : plainWriterFootprint E fs.1 layout writer byte)
    {fn : D.mitRuhe.Fn} (reached : kVon E.P.mitRuhe (fsRuhe fs.1) (initRuhe E.starts) accessor fn = true)
    (access : Zelle.carrier cell ∈ fussOrteG E.P.mitRuhe fn ∨ TraegerSchreibt fn (Zelle.carrier cell) = true) :
    writer = accessor := by
  obtain ⟨unguarded, plain, writes, reachable, modifies⟩ :=
    (carrierFootprint_iff separated allocated first last).mp privateByte
  have valid := (akzeptiertX_pruefer.korrekt E fs ls cs hardware accepted).1
  have validIdle := akzeptiertSpecX_mitRuhe E.P fs.2 valid
  have start := startZulaessig_aus E fs.1 duties (laufzeit_initRuhe E)
  have graphApart := schreibGetrenntK_of start validIdle.einzeln unguarded plain (validIdle.renn _ unguarded plain)
  by_contra different
  obtain ⟨noWrite, noRead⟩ := graphApart writer accessor different writes reachable modifies fn reached
  exact access.elim noRead (fun write => Bool.noConfusion (noWrite.symm.trans write))

/-- A commit publishes the selected bytes and keeps the existing
    access permissions and all bytes outside the chosen carriers. -/
noncomputable def commitBytes (before after : Mem) (selected : W → Prop) : Mem := by
  classical
  exact { before with b := fun byte => if selected byte then after.b byte else before.b byte }

/-- A segment's physical writes can be committed using its carrier set.
    The exact typed values of every other carrier remain those of the
    current committed world, including nested aggregates and pointers. -/
theorem weltAt_commitBytes {layout : Lay D} {before after : Mem}
    {original observed committed : World D} {carriers : D.Tab ⊕ D.Glob → Prop}
    (inside : LayIn layout) (separated : LayDis layout)
    (beforeWorld : WeltAt before layout original)
    (afterWorld : WeltAt after layout observed)
    (reads : ∀ byte, carrierFootprint layout carriers byte → after.rd byte = before.rd byte)
    (changed : OrtGleich carriers observed committed)
    (unchanged : ∀ carrier, ¬ carriers carrier → TraegerGleich committed.speicher original.speicher carrier) :
    WeltAt (commitBytes before after (carrierFootprint layout carriers)) layout committed := by
  classical
  let memory := commitBytes before after (carrierFootprint layout carriers)
  have copy {cell : Zelle D} (allocated : cell.da layout) {ty : Ty} {value : Wert D ty}
      (size : cell.bytes = 8 * valueWords ty)
      (bound : cell.adr layout + cell.bytes < 2 ^ 64) :
      (if carriers (Zelle.carrier cell) then ValueAt layout after (BitVec.ofNat 64 (cell.adr layout)) 0 ty value
        else ValueAt layout before (BitVec.ofNat 64 (cell.adr layout)) 0 ty value) →
      ValueAt layout memory (BitVec.ofNat 64 (cell.adr layout)) 0 ty value := by
    intro encoded
    by_cases chosen : carriers (Zelle.carrier cell)
    · rw [if_pos chosen] at encoded
      apply ValueAt.congr_read_bytes (size ▸ bound) _ encoded
      intro byte first last
      have selected := (carrierFootprint_iff separated allocated first (size.symm ▸ last)).mpr chosen
      exact ⟨by simp only [memory, commitBytes, dif_pos selected, if_pos selected], (reads byte selected).symm⟩
    · rw [if_neg chosen] at encoded
      apply ValueAt.congr_read_bytes (size ▸ bound) _ encoded
      intro byte first last
      have excluded := fun selected => chosen ((carrierFootprint_iff separated allocated first (size.symm ▸ last)).mp selected)
      exact ⟨by simp only [memory, commitBytes, dif_neg excluded, if_neg excluded], rfl⟩
  refine ⟨?_, ?_, beforeWorld.2.2⟩
  · intro table field index allocated
    apply copy (cell := .elem table field index) allocated rfl
      (Nat.lt_of_le_of_lt (inside.1 table field index allocated).2 (Nat.lt_trans inside.2.2 (by decide)))
    change if carriers (.inl table) then _ else _
    split
    · next selected => rw [← changed.slots table selected]; exact afterWorld.1 table field index allocated
    · next excluded =>
      have values := unchanged (.inl table) excluded
      change committed.slots table = original.slots table at values
      rw [values]
      exact beforeWorld.1 table field index allocated
  · intro global
    apply copy (cell := .glob global) trivial rfl
      (Nat.lt_of_le_of_lt (inside.2.1 global).2 (Nat.lt_trans inside.2.2 (by decide)))
    change if carriers (.inr global) then _ else _
    split
    · next selected => rw [← changed.globs global selected]; exact afterWorld.2.1 global
    · next excluded =>
      have value := unchanged (.inr global) excluded
      change committed.globs global = original.globs global at value
      rw [value]
      exact beforeWorld.2.1 global

private def endPosition (position : MLage D) (pc : W) (memory : Mem) (machine : RufMaschineG D)
    {Γ : Ctx} {Λ : List (Res D)} (rest : Endblock D (vertragVon D position.B.f) position.l Γ Λ)
    (world : World D) (env : Env D Γ) : MLage D :=
  MLage.atBoundary position.B position.thr position.stapel position.rho position.s0 position.Agl position.Cg
    rest pc memory (mitSpeicher machine world.speicher) world env

/-- Replace a single physical slot and its source boundary together.
    The remaining snapshots, source heads and readiness are retained. -/
theorem MTRel.reanchorSlot [Kern] {P : Programm D} {O : Orakel D}
    {passes : Nat} {layout : Lay D} {program after : PCfg} {source : FadenMaschine D}
    {snapshots : Nat → Option Solo} {positions : Nat → MLage D} {committed published : Mem}
    {thread : Nat} {snapshot replacement : Solo} {machine : RufMaschineG D} {next : MLage D}
    (matched : MTRel P O passes layout program source snapshots positions committed)
    (registered : snapshots thread = some snapshot)
    (controls : after.ths = program.ths.set thread (some replacement.r))
    (memory : Verschmolzen after.m (setzeS snapshots thread replacement))
    (previous : ∀ other, other ≠ (positions thread).thr → machine.faeden other = source.m.faeden other)
    (world : WeltAt published layout (machine.speicher.welt []))
    (outside : ∀ byte, (∀ i s, setzeS snapshots thread replacement i = some s → ¬ s.Wr byte) →
      GleichAt after.m published byte)
    (valid : next.Ok) (sameProgram : next.B.P = P ∧ next.B.O = O ∧ next.B.passes = passes ∧ next.B.L = layout)
    (sameThread : next.thr = (positions thread).thr)
    (sameHead : machine.faeden next.thr = next.M.faeden next.thr)
    (continued : SlotLauf next.start next.mb replacement) :
    MTRel P O passes layout after { source with m := machine } (setzeS snapshots thread replacement)
      (fun i => if i = thread then next else positions i) published := by
  let reset := fun i => if i = thread then next else positions i
  have identity (i : Nat) : (reset i).thr = (positions i).thr := by
    by_cases current : i = thread
    · subst i
      simpa only [reset, ite_true] using sameThread
    · simp only [reset, ite_eq_right current]
  refine {
    zustand := ?_
    lebend := ?_
    mem := memory
    lage := ?_
    prog := ?_
    solo := ?_
    lebtG := ?_
    inj := ?_
    amRand := ?_
    welt := world
    aussen := outside }
  · intro i s found
    rw [controls]
    rcases setzeS_fall found with ⟨rfl, rfl⟩ | ⟨other, old⟩
    · exact set_selbst (matched.zustand _ _ registered)
    · rw [set_fremd _ _ other]
      exact matched.zustand i s old
  · intro i r found
    by_cases current : i = thread
    · subst i
      exact ⟨replacement, setzeS_self _ _ _⟩
    · rw [controls, set_fremd _ _ current] at found
      obtain ⟨s, present⟩ := matched.lebend i r found
      exact ⟨s, (setzeS_ne snapshots replacement current).trans present⟩
  · intro i s found
    rcases setzeS_fall found with ⟨rfl, rfl⟩ | ⟨other, old⟩
    · simpa only [reset, ite_true] using valid
    · simpa only [reset, ite_eq_right other] using matched.lage i s old
  · intro i s found
    rcases setzeS_fall found with ⟨rfl, rfl⟩ | ⟨other, old⟩
    · simpa only [reset, ite_true] using sameProgram
    · simpa only [reset, ite_eq_right other] using matched.prog i s old
  · intro i s found
    rcases setzeS_fall found with ⟨rfl, rfl⟩ | ⟨other, old⟩
    · simpa only [reset, ite_true] using continued
    · simpa only [reset, ite_eq_right other] using matched.solo i s old
  · intro i s found
    change source.lebt (reset i).thr = true ∧ source.wartet (reset i).thr = []
    rw [identity]
    obtain ⟨old, registeredOld⟩ := setzeS_alt registered found
    exact matched.lebtG i old registeredOld
  · intro i j s t first second same
    change (reset i).thr = (reset j).thr at same
    rw [identity, identity] at same
    obtain ⟨oldFirst, registeredFirst⟩ := setzeS_alt registered first
    obtain ⟨oldSecond, registeredSecond⟩ := setzeS_alt registered second
    exact matched.inj i j oldFirst oldSecond registeredFirst registeredSecond same
  · intro i s found
    change machine.faeden (reset i).thr = (reset i).M.faeden (reset i).thr
    rcases setzeS_fall found with ⟨rfl, rfl⟩ | ⟨other, old⟩
    · simpa only [reset, ite_true] using sameHead
    · simp only [reset, ite_eq_right other]
      have different : (positions i).thr ≠ (positions thread).thr :=
        fun same => other (matched.inj i thread s snapshot old registered same)
      exact (previous _ different).trans (matched.amRand i s old)

/-- Publish a source boundary at an already registered physical control. -/
theorem MTRel.reanchorCommitted [Kern] {P : Programm D} {O : Orakel D}
    {passes : Nat} {layout : Lay D} {program : PCfg} {source : FadenMaschine D}
    {snapshots : Nat → Option Solo} {positions : Nat → MLage D} {committed published : Mem}
    {thread : Nat} {snapshot : Solo} {machine : RufMaschineG D} {next : MLage D}
    (matched : MTRel P O passes layout program source snapshots positions committed)
    (registered : snapshots thread = some snapshot)
    (previous : ∀ other, other ≠ (positions thread).thr → machine.faeden other = source.m.faeden other)
    (world : WeltAt published layout (machine.speicher.welt []))
    (outside : ∀ byte, (∀ i s, snapshots i = some s → ¬ s.Wr byte) → GleichAt program.m published byte)
    (valid : next.Ok) (sameProgram : next.B.P = P ∧ next.B.O = O ∧ next.B.passes = passes ∧ next.B.L = layout)
    (sameThread : next.thr = (positions thread).thr)
    (sameHead : machine.faeden next.thr = next.M.faeden next.thr)
    (continued : SlotLauf next.start next.mb snapshot) :
    MTRel P O passes layout program { source with m := machine } snapshots
      (fun i => if i = thread then next else positions i) published := by
  have controls : program.ths = program.ths.set thread (some snapshot.r) := by
    obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp (matched.zustand thread snapshot registered)
    rw [← same, List.set_getElem_self inside]
  have unchanged : setzeS snapshots thread snapshot = snapshots := by
    funext i
    by_cases current : i = thread
    · subst i
      rw [setzeS_self, registered]
    · exact setzeS_ne snapshots snapshot current
  have memory : Verschmolzen program.m (setzeS snapshots thread snapshot) := by rw [unchanged]; exact matched.mem
  have result := matched.reanchorSlot registered controls memory previous world
    (by rw [unchanged]; exact outside) valid sameProgram sameThread sameHead continued
  rwa [unchanged] at result

/-- Commit a binding's source reads when its IR has already passed the
    binding boundary. Keep the actual IR suffix and the committed memory. -/
theorem MTRel.commit_binding [Kern] {P : Programm D} {O : Orakel D} {passes : Nat}
    {layout : Lay D} {program : PCfg} {source : FadenMaschine D} {shared : D.Tab ⊕ D.Glob → Prop}
    {snapshots : Nat → Option Solo} {positions : Nat → MLage D} {committed : Mem}
    (matched : MTRel P O passes layout program source snapshots positions committed)
    {thread : Nat} {snapshot : Solo} (registered : snapshots thread = some snapshot)
    {B : BodyFrame D} {issuer : Faden} {stapel : List (RufRahmenG D)} {args : Env D (D.params B.f)}
    {entry : World D} {available : D.Lock → Prop} {callees : D.Fn → Prop}
    {l : Bool} {Γ : Ctx} {Λ : List (Res D)} {τ : Ty} {bound : Expr D Γ Λ τ}
    {rest : Endblock D (vertragVon D B.f) l (τ :: Γ) Λ}
    {pc target : W} {before finish : Mem} {view : RufMaschineG D} {world : World D} {env : Env D Γ}
    (position : positions thread = MLage.atBoundary B issuer stapel args entry available callees
      (.bind bound rest) pc before view world env)
    (agrees : OrtGleich (fun cell => cell ∈ bound.orte) world (source.m.speicher.welt world.spur))
    (free : FreiA available source.m issuer) :
    let observed := world.lese Λ bound.orte
    let locals := Env.cons (eval observed bound observed env) env
    B.RandIR rest target finish observed locals →
    ScopedSoloLauf ⟨target, B.fp⟩ finish snapshot →
    ∃ (machine : RufMaschineG D) (next : MLage D),
      FadenErreichbarX P O passes shared source { source with m := machine } ∧
      machine.speicher = source.m.speicher ∧
      (∀ other, other ≠ issuer → machine.faeden other = source.m.faeden other) ∧
      (∀ i, offen (machine.faeden i).spur = offen (source.m.faeden i).spur) ∧
      PrivateSourceTrace source.m.lauf machine.lauf ∧ next.thr = issuer ∧
      MTRel P O passes layout program { source with m := machine } snapshots
        (fun i => if i = thread then next else positions i) committed := by
  intro observed locals boundary suffix
  have beforePosition := matched.lage thread snapshot registered
  have head := matched.amRand thread snapshot registered
  have resident := matched.lebtG thread snapshot registered
  have code := matched.prog thread snapshot registered
  rw [position] at beforePosition head resident code
  have sourceStart := randG_umsetzen (σ' := source.m.speicher.welt world.spur)
    beforePosition.rand.2 rfl head rfl free
  obtain ⟨machine, step, storage, sourceEnd, trace⟩ :=
    randG_bind_step (P := P) (O := O) (passes := passes) sourceStart (fun _ member => member) agrees
  have previous (other : Faden) (different : other ≠ issuer) :=
    rufSchrittG_fremd step other different
  let next := MLage.atBoundary B issuer stapel args entry available callees rest target finish
    (mitSpeicher machine observed.speicher) observed locals
  have holds : ∀ i, offen (machine.faeden i).spur = offen (source.m.faeden i).spur := by
    intro i
    by_cases same : i = issuer
    · subst i
      obtain ⟨_, start⟩ := sourceStart.1
      obtain ⟨_, done⟩ := sourceEnd.1
      have startSpur : (source.m.faeden issuer).spur = world.spur := start.spur
      have endSpur : (machine.faeden issuer).spur =
          ((source.m.speicher.welt world.spur).lese Λ bound.orte).spur := done.spur
      rw [startSpur, endSpur]
      exact (Erw.lese (source.m.speicher.welt world.spur) Λ bound.orte).offen
    · rw [previous i same]
  have valid : next.Ok := MLage.Ok.atBoundary
    ⟨boundary, randG_umsetzen sourceEnd rfl rfl rfl sourceEnd.2.2⟩
    beforePosition.geometry beforePosition.resultOffset beforePosition.calls
  have ready : WeltAt committed layout (machine.speicher.welt []) := storage.symm ▸ matched.welt
  have threadId : (positions thread).thr = issuer := by rw [position]; rfl
  refine ⟨machine, next, .schritt _ _ .start (.lauf source issuer machine resident.1 resident.2 (gx_aus_g step)),
    storage, previous, holds, trace, rfl, ?_⟩
  exact matched.reanchorCommitted registered (fun other different => previous other (by rwa [threadId] at different))
    ready matched.aussen valid code threadId.symm rfl (.inl suffix)

/-- Install the nested callee as the registered position once the solo
    execution has reached its body. Keep the executed suffix and publish
    only the caller's argument reads to GX. -/
theorem MTRel.commit_bindCall [Kern] {P : Programm D} {O : Orakel D} {passes : Nat}
    {layout : Lay D} {program : PCfg} {source : FadenMaschine D} {shared : D.Tab ⊕ D.Glob → Prop}
    {snapshots : Nat → Option Solo} {positions : Nat → MLage D} {committed : Mem}
    (matched : MTRel P O passes layout program source snapshots positions committed)
    {thread : Nat} {snapshot : Solo} (registered : snapshots thread = some snapshot)
    {B callee : BodyFrame D} {issuer : Faden} {stack : List (RufRahmenG D)}
    {params : Env D (D.params B.f)} {entry : World D} {available : D.Lock → Prop} {callees : D.Fn → Prop}
    {Γ : Ctx} {Λ : List (Res D)} {τ : Ty}
    {args : Args D Γ Λ (D.params callee.f)} {he : D.erg callee.f = some τ}
    {hp : RufPasst D (vertragVon D B.f) (D.signatur callee.f) Λ} {hr : D.gruende callee.f = 0}
    {rest : Endblock D (vertragVon D B.f) false (τ :: Γ) (Gabbro.Grammatik.nach D callee.f Λ)}
    {pc target : W} {before finish : Mem} {view : RufMaschineG D} {world : World D} {env : Env D Γ}
    (position : positions thread = MLage.atBoundary B issuer stack params entry available callees
      (.bindCall callee.f args he hp hr rest) pc before view world env)
    (agrees : OrtGleich (fun cell => cell ∈ args.orte) world (source.m.speicher.welt world.spur))
    (free : FreiA available source.m issuer)
    (sameProgram : callee.P = P ∧ callee.O = O ∧ callee.passes = passes ∧ callee.L = layout)
    (geometry : WIn callee.L callee.fp callee.Ks callee.K)
    (resultOffset : callee.lo = (functionFrame callee.P callee.f).internalResult)
    (calls : ∀ f, callees f → FunSpecAt callee.L callee.A callee.C callee.R callee.dv callee.cap f) :
    let observed := world.lese Λ args.orte
    let input := evalArgs observed args observed env
    callee.RandIR (callee.P.rumpf callee.f) target finish observed input →
    ScopedSoloLauf ⟨target, callee.fp⟩ finish snapshot →
    ∃ (machine : RufMaschineG D) (next : MLage D),
      FadenErreichbarX P O passes shared source { source with m := machine } ∧
      machine.speicher = source.m.speicher ∧
      (∀ other, other ≠ issuer → machine.faeden other = source.m.faeden other) ∧
      (∀ i, offen (machine.faeden i).spur = offen (source.m.faeden i).spur) ∧
      PrivateSourceTrace source.m.lauf machine.lauf ∧ next.thr = issuer ∧
      MTRel P O passes layout program { source with m := machine } snapshots
        (fun i => if i = thread then next else positions i) committed := by
  intro observed input boundary suffix
  have beforePosition := matched.lage thread snapshot registered
  have head := matched.amRand thread snapshot registered
  have resident := matched.lebtG thread snapshot registered
  rw [position] at beforePosition head resident
  have sourceStart := randG_umsetzen (σ' := source.m.speicher.welt world.spur)
    beforePosition.rand.2 rfl head rfl free
  obtain ⟨machine, ran, storage, holdings, trace, sourceEnd⟩ :=
    randG_bindCall_enter (P := P) (O := O) (passes := passes) sourceStart agrees
  have previous := rufLaufG_fremd ran
  let actual := (source.m.speicher.welt world.spur).lese Λ args.orte
  let waiting : RufRahmenG D := ⟨B.f, params, entry, ⟨false, Γ, Gabbro.Grammatik.nach D callee.f Λ, env,
    .wartet rest.alsBlock.2 (.abbruch (Λk := Λ) .leer)⟩⟩
  let viewAfter := mitSpeicher machine observed.speicher
  let next := MLage.atBoundary callee issuer (waiting :: stack) input actual available callees
    (callee.P.rumpf callee.f) target finish viewAfter observed input
  have sourceBody : RandG issuer (waiting :: stack) callee.f input actual available
      (callee.P.rumpf callee.f) viewAfter observed input := by
    rw [sameProgram.1]
    exact randG_umsetzen sourceEnd (agrees.lese Λ args.orte).spur.symm rfl rfl sourceEnd.2.2
  have valid : next.Ok := MLage.Ok.atBoundary ⟨boundary, sourceBody⟩ geometry resultOffset calls
  have ready : WeltAt committed layout (machine.speicher.welt []) := storage.symm ▸ matched.welt
  have threadId : (positions thread).thr = issuer := by rw [position]; rfl
  refine ⟨machine, next, fadenErreichbarX_lauf' ran resident.1 resident.2 .start,
    storage, previous, holdings, trace, rfl, ?_⟩
  exact matched.reanchorCommitted registered (fun other different => previous other (by rwa [threadId] at different))
    ready matched.aussen valid sameProgram threadId.symm rfl (.inl suffix)

/-- The source commit and the byte-level commit agree on the same
    reachable GX machine. The committed memory takes the selected bytes
    from the actual IR projection and preserves all other bytes. -/
theorem MTRel.commit_world [Kern] {P : Programm D} {O : Orakel D}
    {passes : Nat} {layout : Lay D} {program : PCfg} {source : FadenMaschine D}
    {snapshots : Nat → Option Solo} {positions : Nat → MLage D} {committed : Mem}
    {thread : Nat} {snapshot : Solo}
    (matched : MTRel P O passes layout program source snapshots positions committed)
    (registered : snapshots thread = some snapshot)
    {shared carriers : D.Tab ⊕ D.Glob → Prop} {pc : W} {Γ : Ctx} {Λ : List (Res D)}
    {first : Endblock D (vertragVon D (positions thread).B.f) (positions thread).l
      (positions thread).Γ (positions thread).Λ}
    {rest : Endblock D (vertragVon D (positions thread).B.f) (positions thread).l Γ Λ}
    {world : World D} {env : Env D Γ}
    (located : (positions thread).code = .endBlock first)
    (quiet : let x := positions thread
      Segment x.B.O x.B.passes x.B.R x.Agl x.Cg carriers first x.σ x.ρ rest world env)
    (control : snapshot.r = .next ⟨pc, (positions thread).B.fp⟩)
    (boundary : let x := positions thread
      x.B.RandIR rest pc snapshot.m world env)
    (agree : let x := positions thread
      OrtGleich carriers x.σ (source.m.speicher.welt x.σ.spur))
    (free : FreiA (positions thread).Agl source.m (positions thread).thr)
    (inside : LayIn layout) (separated : LayDis layout)
    (covers : ∀ byte, carrierFootprint layout carriers byte → snapshot.F byte)
    (permissions : ∀ byte, carrierFootprint layout carriers byte →
      snapshot.m.rd byte = committed.rd byte ∧ snapshot.m.wr byte = committed.wr byte) :
    let position := positions thread
    let selected := carrierFootprint layout carriers
    let published := commitBytes committed snapshot.m selected
    ∃ (machine : RufMaschineG D) (world : World D) (next : MLage D),
      FadenErreichbarX P O passes shared source
        ⟨machine, source.lebt, source.wartet, source.rang, source.uhr⟩ ∧
      RufLaufG P O passes position.thr source.m machine ∧
      program.ths[thread]? = some (some (.next ⟨pc, position.B.fp⟩)) ∧
      RandG position.thr position.stapel position.B.f position.rho position.s0 position.Agl
        rest machine world env ∧
      WeltAt published layout (machine.speicher.welt []) ∧
      (∀ other, other ≠ position.thr → machine.faeden other = source.m.faeden other) ∧
      (∀ thread, offen (machine.faeden thread).spur = offen (source.m.faeden thread).spur) ∧
      PrivateSourceTrace source.m.lauf machine.lauf ∧
      (∀ byte, selected byte → GleichAt published program.m byte) ∧
      (∀ byte, ¬ selected byte → GleichAt published committed byte) ∧
      next.thr = position.thr ∧
      MTRel P O passes layout program { source with m := machine } snapshots
        (fun i => if i = thread then next else positions i) published := by
  classical
  intro position selected published
  obtain ⟨machine, finalWorld, reached, ran, pointer, _, sourceBoundary, changes, preserved, holdings, trace, others⟩ :=
    matched.commit_segment registered (shared := shared) located quiet control boundary agree free
  have exactLayout := (matched.prog thread snapshot registered).2.2.2
  have afterWorld : WeltAt snapshot.m layout world := by
    obtain ⟨_, _, _, _, _, _, _, _, _, memory, _⟩ := boundary
    rwa [exactLayout] at memory
  have bytes : WeltAt published layout finalWorld := weltAt_commitBytes inside separated matched.welt afterWorld
    (fun byte hit => (permissions byte hit).1) changes
    (by intro cell outside; simpa only [speicher_welt_speicher] using others cell outside)
  have store : machine.speicher = finalWorld.speicher := by
    obtain ⟨⟨_, state⟩, _, _⟩ := sourceBoundary
    exact state.2
  have exactBytes : WeltAt published layout (machine.speicher.welt []) := by
    rw [store]
    cases finalWorld
    exact bytes
  have updated : ∀ byte, selected byte → GleichAt published program.m byte := by
    intro byte chosen
    obtain ⟨value, read, write⟩ := matched.mem.gleich thread snapshot registered byte (covers byte chosen)
    exact ⟨by simpa only [published, commitBytes, ite_eq_left chosen] using value.symm,
      (permissions byte chosen).1.symm.trans read.symm, (permissions byte chosen).2.symm.trans write.symm⟩
  have unchanged : ∀ byte, ¬ selected byte → GleichAt published committed byte := fun byte excluded =>
    ⟨by simp only [published, commitBytes, ite_eq_right excluded], rfl, rfl⟩
  let next := endPosition position pc snapshot.m machine rest world env
  have held := (matched.lage thread snapshot registered)
  have valid : next.Ok := by
    refine MLage.Ok.atBoundary ⟨boundary, ?_⟩ held.geometry held.resultOffset held.calls
    exact randG_umsetzen sourceBoundary changes.spur.symm rfl rfl sourceBoundary.2.2
  have outside byte
      (unwritten : ∀ i s, snapshots i = some s → ¬ s.Wr byte) : GleichAt program.m published byte := by
    by_cases chosen : selected byte
    · exact (updated byte chosen).symm
    · exact (matched.aussen byte unwritten).trans (unchanged byte chosen).symm
  have continued := matched.reanchorCommitted registered preserved exactBytes outside valid
    (matched.prog thread snapshot registered) (show next.thr = position.thr from rfl) rfl
    (.inl (ScopedSoloLauf.start control rfl))
  exact ⟨machine, finalWorld, next, reached, ran, pointer, sourceBoundary, exactBytes, preserved, holdings,
    trace, updated, unchanged, rfl, continued⟩

end Gabbro.Stage0.Senke.BildMehr
