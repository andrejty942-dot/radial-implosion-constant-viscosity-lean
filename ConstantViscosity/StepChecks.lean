import ConstantViscosity.ShortFlowAffine

open RadialImplosion RadialImplosion.Numeric

namespace ConstantViscosity

def checkStepBatch (k : ArcKind) (check : Fin k.count → Bool) (start count : ℕ) : Bool :=
  (List.range' start count).all fun j =>
    if h : j < k.count then check ⟨j, h⟩
    else false

/-- Batch the independent local computations for native evaluation. -/
def checkMeshUsing (k : ArcKind) (check : Fin k.count → Bool) : Bool :=
  let batches := (List.range (k.count / 32)).map fun j =>
    Task.spawn (fun _ => checkStepBatch k check (32 * j) 32)
  batches.all Task.get

theorem checkMeshUsing_sound (k : ArcKind) {check : Fin k.count → Bool}
    (hcount : k.count % 32 = 0) (h : checkMeshUsing k check = true) (i : Fin k.count) :
    check i = true := by
  have hr : i.val / 32 < k.count / 32 := by
    have hc := Nat.mod_add_div k.count 32
    have hi := Nat.mod_add_div i.val 32
    omega
  have hb := List.all_eq_true.mp h _ (List.mem_map.mpr ⟨_, List.mem_range.mpr hr, rfl⟩)
  change checkStepBatch k check (32 * (i.val / 32)) 32 = true at hb
  have hi : i.val ∈ List.range' (32 * (i.val / 32)) 32 := List.mem_range'_1.mpr (by omega)
  have h := List.all_eq_true.mp hb i.val hi
  simpa only [dif_pos i.isLt] using h

def checkMeshAtOrder (k : ArcKind) (A : ArcTransportInput) (order : ℕ) : Bool :=
  checkMeshUsing k fun i => checkStepAffine k i (A.row i) order

abbrev checkEntireMesh (k : ArcKind) (A : ArcTransportInput) := checkMeshAtOrder k A 14

theorem checkEntireMesh_sound (k : ArcKind) (A : ArcTransportInput)
    (hcount : k.count % 32 = 0) (h : checkEntireMesh k A = true) (i : Fin k.count) :
    checkStepAffine k i (A.row i) 14 = true :=
  checkMeshUsing_sound k hcount h i

end ConstantViscosity
