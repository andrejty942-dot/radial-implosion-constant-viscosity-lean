import LeanCert.Core.IntervalRat.Basic
import Mathlib.Data.Set.Function

open LeanCert.Core Set

namespace RadialImplosion.Numeric

abbrev State := Fin 3 → ℝ
abbrev Box := Fin 3 → IntervalRat

def boxSet (B : Box) : Set State := univ.pi fun i => (B i).toSet

end RadialImplosion.Numeric
