module

public import Core.Trusted.Platform.IdealA

@[expose] public section

namespace Gabbro.Core.Ref

/-- At a program's code and declarations, `implA` is the goal's `impl`. -/
theorem implA_eq_impl (M : Gabbro.Core.Goal.CodeModel) (p : String) (hw : Hw) :
    implA (M.code p) (M.decl p) hw = Gabbro.Core.Goal.impl M p hw :=
  rfl

theorem implA_actor_act {code : Code} {decl : Decl} {hw : Hw} {u : CSys} {c : Ctx}
    {r : Option Step} {vis : Bool} {d cell w : Nat} {b : Bool} :
    (implA code decl hw).actor u (some (.act c r vis d cell w, b)) = some c :=
  rfl

theorem implA_visible_act {code : Code} {decl : Decl} {hw : Hw} {c : Ctx}
    {r : Option Step} {vis : Bool} {d cell w : Nat} {b : Bool} :
    (implA code decl hw).visible (some (.act c r vis d cell w, b)) = (vis || b) :=
  rfl

theorem implA_error_glitch {code : Code} {decl : Decl} {hw : Hw} {c : Ctx}
    {pc : Nat} {r : Reg} {v : Nat} {cap : Cap} {b : Bool} :
    (implA code decl hw).error (some (.glitch c pc r v cap, b)) = true :=
  rfl

theorem implA_error_fault {code : Code} {decl : Decl} {hw : Hw} {l : Loc} {v : Nat} {b : Bool} :
    (implA code decl hw).error (some (.env (.fault l v), b)) = true :=
  rfl

theorem implA_endsAll_crash {code : Code} {decl : Decl} {hw : Hw} {b : Bool} :
    (implA code decl hw).endsAll (some (.env .crash, b)) = true :=
  rfl

theorem implA_forces_preempt {code : Code} {decl : Decl} {hw : Hw} {c c' : Ctx}
    {vis : Bool} {d cell w : Nat} {b : Bool} :
    (implA code decl hw).forces (some (.act c (some (.preempt c c')) vis d cell w, b)) =
      some c' :=
  rfl

end Gabbro.Core.Ref
