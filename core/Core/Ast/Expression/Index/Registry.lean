/-
  File:      Core/Ast/Expression/Index/Registry.lean
  Subject:   The registry evidence tying each U2 form to its pinned proposition. Every form carries
             a proved packet, so no row is left open in the checker configuration.
-/
module

public import Core.Ast.Expression.Index.Aussage
public import Core.Waechter.Registry

@[expose] public section

namespace Gabbro.Core.Ast.Index

open Gabbro.Core.Waechter

theorem forInPacket : RegistryPacketProof `Gabbro.Core.Ast.Index.Forms.forIn ForInFormAussage :=
  ⟨⟨forIn_satisfiable, forIn_meaning⟩⟩

theorem forEnumeratePacket :
    RegistryPacketProof `Gabbro.Core.Ast.Index.Forms.forEnumerate ForEnumerateFormAussage :=
  ⟨⟨forEnumerate_satisfiable, forEnumerate_meaning⟩⟩

theorem indicesPacket : RegistryPacketProof `Gabbro.Core.Ast.Index.Forms.indices IndicesFormAussage :=
  ⟨⟨indices_satisfiable, indices_meaning⟩⟩

theorem positionPacket : RegistryPacketProof `Gabbro.Core.Ast.Index.Forms.position PositionFormAussage :=
  ⟨⟨position_satisfiable, firstPosition_spec⟩⟩

theorem indexElsePacket :
    RegistryPacketProof `Gabbro.Core.Ast.Index.Forms.indexElse IndexElseFormAussage :=
  ⟨indexElse_satisfiable, indexElse_noHalt⟩

theorem accessPacket : RegistryPacketProof `Gabbro.Core.Ast.Index.Forms.access AccessFormAussage :=
  ⟨access_satisfiable, idx_access_inbounds⟩

theorem splitAtPacket : RegistryPacketProof `Gabbro.Core.Ast.Index.Forms.splitAt SplitAtFormAussage :=
  ⟨⟨splitAt_satisfiable, splitAt_meaning⟩⟩

theorem chunksPacket : RegistryPacketProof `Gabbro.Core.Ast.Index.Forms.chunks ChunksFormAussage :=
  ⟨chunks_satisfiable, chunkLengths_bounded⟩

theorem windowsPacket : RegistryPacketProof `Gabbro.Core.Ast.Index.Forms.windows WindowsFormAussage :=
  ⟨windows_satisfiable, windowLengths_bounded⟩

theorem zipPacket : RegistryPacketProof `Gabbro.Core.Ast.Index.Forms.zip ZipFormAussage :=
  ⟨⟨zip_satisfiable, zip_meaning⟩⟩

theorem prefixPacket : RegistryPacketProof `Gabbro.Core.Ast.Index.Forms.prefix PrefixFormAussage :=
  ⟨⟨prefix_satisfiable, prefix_meaning⟩⟩

theorem resizePacket : RegistryPacketProof `Gabbro.Core.Ast.Index.Forms.resize ResizeFormAussage :=
  ⟨resize_satisfiable, idx_invalid_after_resize⟩

end Gabbro.Core.Ast.Index
