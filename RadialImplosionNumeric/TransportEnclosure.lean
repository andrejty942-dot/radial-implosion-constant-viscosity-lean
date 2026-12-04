import RadialImplosion.TransportBounds
import RadialImplosionNumeric.JetArrays
import Mathlib.LinearAlgebra.Matrix.ToLin
import Init.Data.Vector.OfFn

open LeanCert.Core

namespace RadialImplosion.Numeric

abbrev RatState := Fin 3 → ℚ
abbrev RatMatrix := Matrix (Fin 3) (Fin 3) ℚ
abbrev MatrixBox := Fin 3 → Fin 3 → IntervalRat

def realVector (x : RatState) : State := fun i => x i
def realMatrix (M : RatMatrix) : StateMatrix := fun i j => M i j
def pointMatrix (M : RatMatrix) : MatrixBox := fun i j => IntervalRat.singleton (M i j)

def intervalDot (X Y : Fin 3 → IntervalRat) : IntervalRat :=
  ((X 0).mul (Y 0)).add (((X 1).mul (Y 1)).add ((X 2).mul (Y 2)))

def intervalProduct (X Y : MatrixBox) : MatrixBox :=
  fun i j => intervalDot (X i) (fun k => Y k j)

theorem mem_intervalDot {X Y : Fin 3 → IntervalRat} {x y : State}
    (hx : ∀ j, x j ∈ X j) (hy : ∀ j, y j ∈ Y j) :
    dotProduct x y ∈ intervalDot X Y := by
  rw [dotProduct, Fin.sum_univ_three, add_assoc]
  exact IntervalRat.mem_add (IntervalRat.mem_mul (hx 0) (hy 0))
    (IntervalRat.mem_add (IntervalRat.mem_mul (hx 1) (hy 1)) (IntervalRat.mem_mul (hx 2) (hy 2)))

theorem mem_intervalProduct {X Y : MatrixBox} {A B : StateMatrix}
    (hA : ∀ i j, A i j ∈ X i j) (hB : ∀ i j, B i j ∈ Y i j) (i j : Fin 3) :
    (A * B) i j ∈ intervalProduct X Y i j := by
  exact mem_intervalDot (hA i) (fun k => hB k j)

structure TransportRow where
  state : RatMatrix
  parameter : RatMatrix
  localError : RatState
  deriving Inhabited

structure ArcTransportInput where
  start : RatMatrix
  startError : RatState
  rows : Array TransportRow

def ArcTransportInput.row (A : ArcTransportInput) (i : ℕ) : TransportRow := A.rows[i]?.getD ⟨0, 0, 0⟩

def ArcTransportInput.M (A : ArcTransportInput) (i : ℕ) : StateMatrix := realMatrix (A.row i).state
def ArcTransportInput.N (A : ArcTransportInput) (i : ℕ) : StateMatrix := realMatrix (A.row i).parameter
def ArcTransportInput.error (A : ArcTransportInput) : ℕ → State
  | 0 => realVector A.startError
  | i + 1 => realVector (A.row i).localError

def ArcTransportInput.sensitivity (A : ArcTransportInput) : ℕ → StateMatrix
  | 0 => realMatrix A.start
  | i + 1 => A.M i * A.sensitivity i + A.N i

theorem ArcTransportInput.sensitivity_toLin (A : ArcTransportInput) (i : ℕ) :
    (A.sensitivity i).toLin' =
      arcSensitivity (realMatrix A.start).toLin' (fun i => (A.M i).toLin') (fun i => (A.N i).toLin') i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [ArcTransportInput.sensitivity, arcSensitivity, map_add, Matrix.toLin'_mul, ih]

structure ArcEnclosure where
  sensitivity : MatrixBox
  error : RatState

def ArcEnclosure.next (P : ArcEnclosure) (r : TransportRow) : ArcEnclosure :=
  let S : Vector (Vector IntervalRat 3) 3 := Vector.ofFn fun i => Vector.ofFn fun j =>
    roundJetInterval ((intervalProduct (pointMatrix r.state) P.sensitivity i j).add
      (IntervalRat.singleton (r.parameter i j)))
  let E : Vector ℚ 3 := Vector.ofFn fun i => (roundJetInterval (IntervalRat.singleton
    (Matrix.mulVec (fun i j => |r.state i j|) P.error i + r.localError i))).hi
  ⟨fun i j => (S.get i).get j, fun i => E.get i⟩

@[simp] theorem ArcEnclosure.next_sensitivity (P : ArcEnclosure) (r : TransportRow) (i j : Fin 3) :
    (P.next r).sensitivity i j = roundJetInterval
      ((intervalProduct (pointMatrix r.state) P.sensitivity i j).add (IntervalRat.singleton (r.parameter i j))) := by
  simp [ArcEnclosure.next, Vector.get, Fin.cast]

@[simp] theorem ArcEnclosure.next_error (P : ArcEnclosure) (r : TransportRow) (i : Fin 3) :
    (P.next r).error i = (roundJetInterval (IntervalRat.singleton
      (Matrix.mulVec (fun i j => |r.state i j|) P.error i + r.localError i))).hi := by
  simp [ArcEnclosure.next, Vector.get, Fin.cast]

def maxCoordinate (x : RatState) : ℚ := max (x 0) (max (x 1) (x 2))

theorem le_maxCoordinate (x : RatState) (i : Fin 3) : x i ≤ maxCoordinate x := by
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

def ArcEnclosure.nodeBound (P : ArcEnclosure) (cap : RatState) : ℚ :=
  maxCoordinate fun i => P.error i +
    Matrix.mulVec (fun i j => (P.sensitivity i j).maxAbs) cap i

/-- Accumulate a dyadic matrix enclosure, positive errors, and the largest
node bound in one pass up to the chosen last node. -/
def ArcTransportInput.compute (A : ArcTransportInput) (cap : RatState) : ℕ → ArcEnclosure × ℚ
  | 0 =>
    let P : ArcEnclosure := ⟨pointMatrix A.start, A.startError⟩
    (P, P.nodeBound cap)
  | i + 1 =>
    let prev := A.compute cap i
    let P := prev.1.next (A.row i)
    (P, max prev.2 (P.nodeBound cap))

theorem transport_enclosure (A : ArcTransportInput) (cap : RatState) (i : ℕ) :
    (∀ j k, A.sensitivity i j k ∈ (A.compute cap i).1.sensitivity j k) ∧
    (∀ j, transportErrorBound A.M A.error i j ≤ ((A.compute cap i).1.error j : ℝ)) := by
  induction i with
  | zero => exact ⟨fun j k => IntervalRat.mem_singleton (A.start j k), fun j => le_rfl⟩
  | succ i ih =>
    constructor
    · intro j k
      simp only [ArcTransportInput.compute, ArcEnclosure.next_sensitivity]
      apply mem_roundJetInterval
      exact IntervalRat.mem_add
        (mem_intervalProduct (fun l m => IntervalRat.mem_singleton ((A.row i).state l m)) ih.1 j k)
        (IntervalRat.mem_singleton ((A.row i).parameter j k))
    · intro j
      let P := (A.compute cap i).1
      let r := A.row i
      let value := Matrix.mulVec (fun l k => |r.state l k|) P.error j + r.localError j
      have hround := (mem_roundJetInterval (IntervalRat.mem_singleton value)).2
      simp only [ArcTransportInput.compute, ArcEnclosure.next_error]
      calc
        _ ≤ (value : ℝ) := by
          change (∑ k, |((r.state j k : ℚ) : ℝ)| * transportErrorBound A.M A.error i k) +
            ((r.localError j : ℚ) : ℝ) ≤ _
          simp only [value, Matrix.mulVec, dotProduct, Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_abs]
          exact add_le_add (Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (ih.2 k) (abs_nonneg _)) le_rfl
        _ ≤ _ := hround

theorem nodeBound_le_running_max (A : ArcTransportInput) (cap : RatState) {i n : ℕ} (hi : i ≤ n) :
    (A.compute cap i).1.nodeBound cap ≤ (A.compute cap n).2 := by
  induction n with
  | zero =>
    have : i = 0 := Nat.eq_zero_of_le_zero hi
    subst i
    exact le_rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · exact le_max_right _ _
    · exact (ih (Nat.le_of_lt_succ hlt)).trans (le_max_left _ _)

end RadialImplosion.Numeric
