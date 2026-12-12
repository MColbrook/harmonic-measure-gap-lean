module

public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true


noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace BigOperators
namespace PalomarHarmonic

/-- The proved numeral-two instance has a fixed public proof name. -/
theorem standardNatTwoAtLeastTwo : Nat.AtLeastTwo 2 := ⟨le_rfl⟩
attribute [instance 1100] standardNatTwoAtLeastTwo
/-- The ordinary scalar-tower law for extended nonnegative reals. -/
theorem standardENNRealScalarTower :
    @IsScalarTower ENNReal ENNReal ENNReal
      (@Algebra.toSMul ENNReal ENNReal ENNReal.instCommSemiring
        (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring)
        (@Algebra.id ENNReal ENNReal.instCommSemiring))
      (@instSMulOfMul ENNReal
        (@Distrib.toMul ENNReal
          (@instDistribOfSemiring ENNReal
            (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring))))
      (@Algebra.toSMul ENNReal ENNReal ENNReal.instCommSemiring
        (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring)
        (@Algebra.id ENNReal ENNReal.instCommSemiring)) := by
  infer_instance
attribute [instance 20000] standardENNRealScalarTower
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The standard Euclidean measurable space, fixed before other library instances. -/
instance (priority := 1100) euclideanMeasurableSpace (d : ℕ) : MeasurableSpace (E d) := inferInstance
/-- The standard Euclidean Borel proof, with a fixed public name. -/
theorem euclideanBorelSpace (d : ℕ) : BorelSpace (E d) := by infer_instance
attribute [instance 1100] euclideanBorelSpace
/-- Finite dimensionality of Euclidean space, with a fixed public proof name. -/
theorem euclideanFiniteDimensional (d : ℕ) : FiniteDimensional ℝ (E d) := by infer_instance
attribute [instance 1100] euclideanFiniteDimensional

/-- Completeness of finite Euclidean space, with a fixed public proof name. -/
theorem euclideanCompleteSpace (d : ℕ) : CompleteSpace (E d) := by infer_instance
attribute [instance 1100] euclideanCompleteSpace


abbrev Path (d : ℕ) := C(NNReal,E d)
instance (priority := 1100) pathMeasurableSpace (d : ℕ) : MeasurableSpace (Path d) := borel _
instance (priority := 1100) pathBorelSpace (d : ℕ) : BorelSpace (Path d) := ⟨rfl⟩
def gaussianIncrement (d : ℕ) (t : NNReal) : Measure (E d) :=
  (stdGaussian (E d)).map (fun z => Real.sqrt (t : ℝ) • z)
def BrownianKernelData (d : ℕ) :=
  {K : Kernel (E d) (Path d) // IsMarkovKernel K ∧
    (∀ x, ∀ᵐ path ∂(K x), path 0 = x) ∧
    ∀ (n : ℕ) (t : Fin (n+1)→NNReal),Monotone t → t 0=0 → ∀ x,
      (K x).map (fun path (i : Fin n) => path (t i.succ)-path (t i.castSucc))=
        Measure.pi (fun i : Fin n => gaussianIncrement d (t i.succ-t i.castSucc))}

end PalomarHarmonic
