module

public import Core.Ast.Aggregate.InternalState.Lowering

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

theorem directArrayRead : DirectArrayReadAussage := by
  intro frame base element count values index nonnegative inBounds htemp hzahl
  have hneg : ¬ index.zahl.wert < 0 := by omega
  have hwd : ((frame.temp base).bind (wertAls (.array element count)) :
      Option (Vector (Wert element) count)) = some values := by
    exact htemp
  simp only [Befehl.auswerten, lowerArrayRead, hwd, hzahl, hneg, if_false,
    dif_pos inBounds, Option.bind_eq_bind, Option.bind_some]
  rfl

theorem directTextRead : DirectTextReadAussage := by
  intro frame base capacity text index nonnegative inBounds htemp hzahl
  have hneg : ¬ index.zahl.wert < 0 := by omega
  have hbyte : text.bytes[index.zahl.wert.toNat]? = some text.bytes[index.zahl.wert.toNat] :=
    getElem?_pos text.bytes index.zahl.wert.toNat inBounds
  simp only [Befehl.auswerten, lowerTextRead]
  rw [htemp, hzahl]
  simp only [hneg, if_false, Id.run, hbyte, pure, Option.bind_some]
  rfl

theorem directSlice : DirectSliceAussage := by
  intro frame base capacity text first last valid htemp hfirst hlast
  simp only [Befehl.auswerten, lowerSlice]
  rw [htemp, hfirst, hlast]
  simp only [if_pos valid, Id.run, pure]

end Gabbro.Core.Ast.InternalState
