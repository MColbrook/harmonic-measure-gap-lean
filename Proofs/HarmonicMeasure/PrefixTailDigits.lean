module

public import HarmonicMeasure.PrefixTailMeasure
public import HarmonicMeasure.SymbolicOneStepEntropy

@[expose] public section


/-! The exact original digit probabilities and actual adjacent-prefix bounds.
All zero weights and zero cylinders are retained; no division by a prefix
mass and no entropy or ergodicity premise is used. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal Topology
namespace HarmonicMeasure.Symbolic
open FractalGeometry
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

def digitWeights (rho : Measure (ℕ → I)) (i : I) : ℝ := rho.real {x | x 0=i}

theorem digitWeights_nonnegative (rho : Measure (ℕ → I)) (i : I) : 0≤digitWeights rho i :=
  ENNReal.toReal_nonneg

theorem digitWeights_sum (rho : Measure (ℕ → I)) [IsProbabilityMeasure rho] :
    ∑ i : I,digitWeights rho i=1 := by
  let ev : (ℕ → I) → I := fun x => x 0
  let τ : Measure I := rho.map ev
  have hev : Measurable ev := measurable_pi_apply 0
  letI : IsProbabilityMeasure τ := by
    constructor
    rw [Measure.map_apply hev MeasurableSet.univ]
    simp
  have hs : (∑ i : I,τ.real {i})=1 := by
    have h := integral_fintype (μ := τ) (f := fun _ : I => (1 : ℝ)) (integrable_const 1)
    simpa using h.symm
  calc
    (∑ i : I,digitWeights rho i)=(∑ i : I,τ.real {i}) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [measureReal_def,Measure.map_apply hev (measurableSet_singleton i)]
      rfl
    _ = 1 := hs

theorem prefix_succ_event (x : ℕ → I) (n : ℕ) :
    {y | PiNat.res y (n+1)=PiNat.res x (n+1)}=
      {y | PiNat.res y n=PiNat.res x n} ∩ shiftPlus^[n] ⁻¹' {z | z 0=x n} := by
  ext y
  simp only [mem_ofPred_eq,mem_inter_iff,mem_preimage,PiNat.res_succ,List.cons.injEq,
    iterate_shiftPlus_apply,zero_add]
  tauto

theorem PrefixTailComparison.one_step_bounds
    {ν rho : Measure (ℕ → I)} [IsProbabilityMeasure ν] [IsProbabilityMeasure rho]
    {a b : ℝ} (hTail : PrefixTailComparison ν rho a b) (ha : 0≤a) (hb : 0≤b) :
    ∀ (x : ℕ → I) (n : ℕ),
      a*digitWeights rho (x n)*(ν {y | PiNat.res y n=PiNat.res x n}).toReal≤
        (ν {y | PiNat.res y (n+1)=PiNat.res x (n+1)}).toReal ∧
      (ν {y | PiNat.res y (n+1)=PiNat.res x (n+1)}).toReal≤
        b*digitWeights rho (x n)*(ν {y | PiNat.res y n=PiNat.res x n}).toReal := by
  intro x n
  let D : Set (ℕ → I) := {z | z 0=x n}
  have hD : MeasurableSet D := measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  have hl := hTail.lower n (futureBlock n x) D hD
  have hu := hTail.upper n (futureBlock n x) D hD
  have hEq : futureCylinder (futureBlock n x) ∩ shiftPlus^[n] ⁻¹' D=
      {y | PiNat.res y (n+1)=PiNat.res x (n+1)} := by
    rw [futureCylinder_eq_prefix]
    exact (prefix_succ_event x n).symm
  rw [hEq,futureCylinder_eq_prefix] at hl hu
  have hlR := ENNReal.toReal_mono (measure_ne_top ν _) hl
  have hTop : ENNReal.ofReal b*ν {y | PiNat.res y n=PiNat.res x n}*rho D≠∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν _)) (measure_ne_top rho D)
  have huR := ENNReal.toReal_mono hTop hu
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal ha] at hlR
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hb] at huR
  constructor
  · convert hlR using 1 <;> dsimp only [digitWeights,measureReal_def,D] <;> ring
  · convert huR using 1 <;> dsimp only [digitWeights,measureReal_def,D] <;> ring

end HarmonicMeasure.Symbolic
