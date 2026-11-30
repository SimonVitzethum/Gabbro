module

public import Core.Ast.Aggregate.Carrier.DevicePart.State

@[expose] public section

namespace Gabbro.Core.Ast.DevicePart

open Gabbro.Core.Text Katalog

/-- Resolution turns a written device-layout declaration into the duty it
    contributes. A name absent from the device layout is refused. Resolution
    is total on the surface tree. -/
def resolveDevicePart (scope : DevicePartScope) :
    DevicePartTree form → Option DevicePartDuty
  | .copy source destination =>
      (scope.part source).bind (fun i => (scope.part destination).map (fun j => .copy i j))
  | .reg name address =>
      (scope.part name).bind (fun i => (scope.part address).map (fun j => .reg i j))
  | .bank name base =>
      (scope.part name).bind (fun i => (scope.part base).map (fun j => .bank i j))
  | .trans name target =>
      (scope.part name).bind (fun i => (scope.part target).map (fun j => .trans i j))
  | .walk name descriptor =>
      (scope.part name).bind (fun i => (scope.part descriptor).map (fun j => .walk i j))

end Gabbro.Core.Ast.DevicePart
