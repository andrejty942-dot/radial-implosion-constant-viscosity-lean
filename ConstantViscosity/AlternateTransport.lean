import ConstantViscosity.AlternateTransportData
import ConstantViscosity.Transport

namespace ConstantViscosity

open RadialImplosion.Numeric

def alternateCenterTransport : ArcTransportInput :=
  (parseArc alternateCenterTransportData).getD ⟨0, 0, #[]⟩

def alternateTailTransport : ArcTransportInput :=
  (parseArc alternateTailTransportData).getD ⟨0, 0, #[]⟩

def alternateTerminalTransport : SchurInput :=
  (parseSchur alternateTerminalTransportData).getD default

def alternateParameterCap : RatState := ![0.0000000000901356, 0.0000000002348090, 0.0000000003761144]

def alternateNodeCap : ℚ := 0.00000000111798

set_option maxHeartbeats 0 in
theorem alternateTransport_checked : TransportInequalities alternateCenterTransport
    alternateTailTransport alternateTerminalTransport 896 4608 alternateParameterCap alternateNodeCap := by
  decide +native

end ConstantViscosity
