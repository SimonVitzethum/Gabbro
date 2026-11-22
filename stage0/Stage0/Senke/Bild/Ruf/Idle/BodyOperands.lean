module

public import Stage0.Senke.Bild.Ruf.Idle.Foreign
public import Stage0.Senke.Bild.Ruf.Idle.Counters
public import Stage0.Senke.Bild.Ruf.Idle.ByteStores
public import Stage0.Senke.Bild.Ruf.Idle.Contracts

@[expose] public section

namespace Gabbro.Stage0.Senke

open Gabbro.Grammatik Runner.IR

variable {D : Deklaration} {V : Vertrag D}

theorem lowS_resources (passes : Nat) (A : D.Fn → Nat) (L : Lay D)
    (frame : FrameLayout) (ens : List II × Nat) (pr : List Nat) (ex : Int × Int)
    {l : Bool} {Γ : Ctx} {Λ Λ₁ Λ₂ : List (Res D)} (same : Λ₁ = Λ₂)
    (s : Stmt D V l Γ Λ Λ₁) (reserved : Nat) (sc : List D.Lock) :
    lowS passes A L frame ens pr ex (s.nachΛ same) reserved sc =
      lowS passes A L frame ens pr ex s reserved sc := by
  cases same
  rfl

theorem lowB_resources (passes : Nat) (A : D.Fn → Nat) (L : Lay D)
    (frame : FrameLayout) (ens : List II × Nat) (pr : List Nat) (ex : Int × Int)
    {l : Bool} {Γ : Ctx} {Λ₁ Λ₂ Λ' : List (Res D)} (same : Λ₁ = Λ₂)
    (b : Block D V l Γ Λ₁ Λ') (reserved : Nat) (sc : List D.Lock) :
    lowB passes A L frame ens pr ex (b.vorΛ same) reserved sc =
      lowB passes A L frame ens pr ex b reserved sc := by
  cases same
  rfl

theorem lowEnd_resources (passes : Nat) (A : D.Fn → Nat) (L : Lay D)
    (frame : FrameLayout) (ens : List II × Nat) (pr : List Nat) (ex : Int × Int)
    {l : Bool} {Γ : Ctx} {Λ₁ Λ₂ : List (Res D)} (same : Λ₁ = Λ₂)
    (e : Endblock D V l Γ Λ₁) (reserved : Nat) (sc : List D.Lock) :
    lowEnd passes A L frame ens pr ex (e.umΛ same) reserved sc =
      lowEnd passes A L frame ens pr ex e reserved sc := by
  cases same
  rfl

theorem slotStoreC_withIdle (L : Lay D) (table : D.Tab) (field : D.Feld table)
    (dest : Nat) (value index : List II × Nat) :
    slotStoreC L.withIdle table field dest value index = slotStoreC L table field dest value index := by
  have width : valueWords (D.mitRuhe.typ table field) = valueWords (D.typ table field) :=
    valueWords_mapNumbers (· + 1) id _
  simp only [slotStoreC, width, cellAddressC_withIdle]

theorem slotWrite_withIdle (L : Lay D) {Γ : Ctx} {Λ : List (Res D)} {indexType : Ty}
    (table : D.Tab) (field : D.Feld table)
    (value : Expr D Γ Λ (D.typ table field)) (index : Expr D Γ Λ indexType) (reserved : Nat) :
    (do
      let v ← lowE L.withIdle (ruE value) (frei (Γ.map tyR) reserved) reserved
      let i ← lowE L.withIdle (ruE index)
        (frei (Γ.map tyR) reserved + valueWords (D.mitRuhe.typ table field)) reserved
      slotStoreC L.withIdle table field (frei (Γ.map tyR) reserved) v i) =
    (do
      let v ← lowE L value (frei Γ reserved) reserved
      let i ← lowE L index (frei Γ reserved + valueWords (D.typ table field)) reserved
      slotStoreC L table field (frei Γ reserved) v i) := by
  have width : valueWords (D.mitRuhe.typ table field) = valueWords (D.typ table field) :=
    valueWords_mapNumbers (· + 1) id _
  have valueCode := lowE_withIdle L reserved true value (frei Γ reserved)
  have indexCode := lowE_withIdle L reserved true index (frei Γ reserved + valueWords (D.typ table field))
  simp only [width, frei_withIdle, valueCode, indexCode, slotStoreC_withIdle]

theorem globalStoreC_withIdle (L : Lay D) (global : D.Glob) (dest : Nat) (value : List II × Nat) :
    globalStoreC L.withIdle global dest value = globalStoreC L global dest value := by
  simp only [globalStoreC, Lay.withIdle, Deklaration.mitRuhe, tyR, valueWords_mapNumbers]

theorem signatur_some (fn : D.Fn) : D.mitRuhe.signatur (some fn) = sigR (D.signatur fn) := rfl

theorem locksCodeT_withIdle (L : Lay D) (address scratch : Nat) (body : List II) (next leave : Int) :
    locksCodeT L.withIdle address scratch body next leave = locksCodeT L address scratch body next leave := rfl

theorem lockAddress_withIdle (L : Lay D) (lock : D.Lock) : L.withIdle.lk lock = L.lk lock := rfl

theorem gate_withIdle (L : Lay D) (routine : D.Ax) :
    L.withIdle.tor routine = L.tor routine := rfl

theorem tagPayloadC_withIdle (d : Nat) (payload : Ty) :
    tagPayloadC d (some (tyR payload)) = tagPayloadC d (some payload) := by
  cases payload <;> rfl

theorem sumSpanPayloadC_withIdle (d : Nat) (payload : Ty) :
    sumSpanPayloadC d (some (tyR payload)) = sumSpanPayloadC d (some payload) := by
  simp only [sumSpanPayloadC, payloadWords, tyR, valueWords_mapNumbers]

theorem sumWords_withIdle (arms : List (Option Ty)) :
    valueWords (.sum (Ty.mapCases (· + 1) id arms)) = valueWords (.sum arms) :=
  valueWords_mapNumbers (· + 1) id (.sum arms)

theorem lowFloatWithIdle (L : Lay D) (reserved : Nat)
    {Γ : Ctx} {Λ : List (Res D)} {lower upper : Int × Int}
    (value : Expr D Γ Λ (.fl lower upper)) (dest : Nat) :
    @lowE D.mitRuhe L.withIdle (Λ.map resR) (Γ.map tyR) (.fl lower upper) (ruE value)
      dest reserved true = lowE L value dest reserved :=
  lowE_withIdle L reserved true value dest

theorem Consuming.lower_withIdle (L : Lay D) (frame : FrameLayout)
    {Γ : Ctx} {Λ : List (Res D)} (table : D.Tab)
    (member : Expr D (.index (D.count table) :: Γ) Λ .bool)
    (edge : Expr D (.index (D.count table) :: .index (D.count table) :: Γ) Λ .bool)
    (invariant : Expr D Γ Λ .bool) (bound : Int)
    (measure : Expr D Γ Λ (.int 0 bound)) (reserved remaining : Nat) (kept : List Nat)
    (shifted original : List Nat → Int × Int → Option (List II × Nat))
    (body : ∀ slots targets, shifted slots targets = original slots targets) :
    @Consuming.lower D.mitRuhe (Γ.map tyR) (Λ.map resR) L.withIdle frame.withIdle table
      (ruE member) (ruE edge) (ruE invariant) bound (ruE measure) reserved remaining kept shifted =
    Consuming.lower L frame table member edge invariant bound measure reserved remaining kept original := by
  let slot := frei Γ reserved + 4
  have hi := lowE_withIdle L reserved true invariant slot
  have hm := lowE_withIdle L reserved true member slot
  have he := lowE_withIdle L reserved true edge slot
  have hmass := lowE_withIdle L reserved true measure slot
  have code : logikCode (D := D.mitRuhe) .schleife = logikCode (D := D) .schleife := rfl
  unfold Consuming.lower
  simp only [FrameLayout.internalResult_withIdle, frei_withIdle]
  change (if _ then do
    let invCode ← lowE L.withIdle (ruE invariant) slot reserved
    let memberCode ← lowE L.withIdle (ruE member) slot reserved
    let edgeCode ← lowE L.withIdle (ruE edge) slot reserved
    let measureCode ← lowE L.withIdle (ruE measure) slot reserved
    Consuming.emit _ _ _ _ (logikCode (D := D.mitRuhe) .schleife) (D.count table) bound
      invCode memberCode edgeCode measureCode (shifted _)
    else none) = _
  rw [hi, hm, he, hmass, code, funext (fun slots => funext (body slots))]

end Gabbro.Stage0.Senke
