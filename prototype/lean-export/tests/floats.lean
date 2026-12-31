import Floats
open Gab'
def rnd (s : UInt64) : UInt64 := let s := s ^^^ (s <<< 13); let s := s ^^^ (s >>> 7); s ^^^ (s <<< 17)
def nanq (b : UInt64) : Bool := (Float.ofBits b).isNaN
def eq (a : F64) (b : Float) : Bool := a.bits == b.toBits.toNat || (b.isNaN && match a.value with | .nan => true | _ => false)
def eq32 (a : F32) (b : Float32) : Bool := a.bits == b.toBits.toNat || (b.isNaN && match a.value with | .nan => true | _ => false)
def main : IO Unit := do
  let mut s : UInt64 := 88172645463325252
  let mut bad := 0
  for i in [0:200000] do
    s := rnd s; let mut x := s; s := rnd s; let mut y := s
    if i % 3 == 0 then y := (y &&& 0x800FFFFFFFFFFFFF) ||| (x &&& 0x7FF0000000000000)
    if i % 7 == 0 then x := x &&& 0x801FFFFFFFFFFFFF
    if i % 11 == 0 then y := y &&& 0x8000000000000003
    let a : F64 := ⟨x.toNat⟩; let b : F64 := ⟨y.toNat⟩; let p := Float.ofBits x; let q := Float.ofBits y
    let c : F32 := ⟨(x >>> 32).toNat⟩; let d : F32 := ⟨(y >>> 32).toNat⟩; let u := Float32.ofBits (x >>> 32).toUInt32; let v := Float32.ofBits (y >>> 32).toUInt32
    let ok := [eq (a + b) (p + q), eq (a - b) (p - q), eq (a * b) (p * q), eq (a / b) (p / q), eq a.sqrt p.sqrt, eq32 (c + d) (u + v), eq32 (c * d) (u * v),
      eq32 (c / d) (u / v), eq32 (toF32 a) p.toFloat32, eq (toF64 c) u.toFloat, decide (a < b) == decide (p < q), decide (same a b) == (p == q), eq32 c.sqrt u.sqrt,
      eq (F64.ofInt x.toNat) (Float.ofNat x.toNat)]
    if ok.any (! ·) then
      bad := bad + 1
      if bad < 5 then IO.println s!"{x} {y} {ok}"
  IO.println s!"bad {bad}; {(0.1 : F64).bits == (0.1 : Float).toBits.toNat} {(1.5e-7 : F32).bits == (1.5e-7 : Float32).toBits.toNat}"
