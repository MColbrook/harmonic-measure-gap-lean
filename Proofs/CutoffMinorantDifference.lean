module

public import ActualProfileTrim
public import ExteriorWeightedEnergy

@[expose] public section


/-! True O(1) difference between the minorant numerators for two arbitrary
compact smooth cutoffs agreeing on the unit ball. The full Borel linear-growth
class is retained; actual signed integrability precedes all integral identities. -/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Contact
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

theorem weighted_minorant_abs_le_hessianControl (d : ℕ) (v weight : Ambient d → ℝ)
    (hPos : ∀x,0<v x) (B : ℝ→ℝ) (CB : ℝ) (hCB : 0≤CB)
    (hB : ∀h,|B h|≤CB*(1+|h|)) (x : Ambient d) :
    |(weight x*energyWeight v x)*B (curvature v x)|≤
      (CB*((d : ℝ)+1))*(|weight x| *(energyWeight v x+‖rawHessian v x‖)) := by
  have hW : 0≤energyWeight v x := pointWeight_nonnegative _ _ (hPos x)
  have hP := actual_profile_le_hessianControl d v (fun y => |weight y|) hPos (fun y => abs_nonneg _) x
  calc
    |(weight x*energyWeight v x)*B (curvature v x)|=
        (|weight x| *energyWeight v x)*|B (curvature v x)| := by
      rw [abs_mul,abs_mul,abs_of_nonneg hW]
    _≤CB*((|weight x| *energyWeight v x)*(1+|curvature v x|)) := by
      have h := mul_le_mul_of_nonneg_left (hB (curvature v x)) (mul_nonneg (abs_nonneg (weight x)) hW)
      nlinarith only [h]
    _≤CB*(((d : ℝ)+1)*(|weight x| *(energyWeight v x+‖rawHessian v x‖))) :=
      mul_le_mul_of_nonneg_left hP hCB
    _=(CB*((d : ℝ)+1))*(|weight x| *(energyWeight v x+‖rawHessian v x‖)) := by ring

end HarmonicMeasure.Contact
namespace HarmonicMeasure.Annular
open Potential Contact
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {I : Type*} [Fintype I] [Nonempty I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem actual_cutoff_minorant_difference_bounded (hd : 3≤d)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (ν : Measure (ℕ→I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (ψ φ : Euclidean d → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hψB : ∀x,0≤ψ x ∧ ψ x≤1) (hφB : ∀x,0≤φ x ∧ φ x≤1)
    (hEq : ∀x∈ball (0 : Euclidean d) 1,ψ x=φ x)
    (B : ℝ→ℝ) (hBm : Measurable B) (CB : ℝ) (hCB : 0≤CB)
    (hBlinear : ∀h,|B h|≤CB*(1+|h|)) :
    ∃C : ℝ,0≤C ∧ ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      let v := normalizedHeatVacancy d S ν [] (ρ^2)
      |(∫x,(ψ x*energyWeight v x)*B (curvature v x))-
        (∫x,(φ x*energyWeight v x)*B (curvature v x))|≤C := by
  let weight : Euclidean d → ℝ := fun x => |ψ x-φ x|
  have hwMeas : Measurable weight := (hψ.sub hφ).abs.measurable
  have hwComp : HasCompactSupport weight := (hcψ.sub hcφ).abs
  have hwB : ∀x,0≤weight x ∧ weight x≤1 := by
    intro x
    refine ⟨abs_nonneg _,?_⟩
    exact abs_le.mpr ⟨by linarith [(hψB x).1,(hφB x).2],by linarith [(hψB x).2,(hφB x).1]⟩
  have hwZero : ∀x∈ball (0 : Euclidean d) 1,weight x=0 := by
    intro x hx
    dsimp only [weight]
    rw [hEq x hx,sub_self,abs_zero]
  obtain ⟨M,hM,hBudget⟩ := actual_exterior_weighted_full_energy_budget d S hd hHalf ν hcap hE
    weight hwMeas hwComp hwB hwZero
  let Q : ℝ := CB*((d : ℝ)+1)
  have hQ : 0≤Q := by dsimp only [Q];positivity
  refine ⟨Q*M,mul_nonneg hQ hM,?_⟩
  filter_upwards [hBudget,self_mem_nhdsWithin] with ρ hBρ hρ
  change 0<ρ at hρ
  dsimp only
  let v := normalizedHeatVacancy d S ν [] (ρ^2)
  have hData := Heat.coded_root_heat_source_data d S hd ν hcap hE (sq_pos_of_pos hρ)
  have hv : ContDiff ℝ ∞ v := hData.1
  have hPos : ∀x,0<v x := hData.2.1
  have hiψ := actual_borel_minorant_numerator_integrable d v ψ hv hPos hψ hcψ (fun x => (hψB x).1) B hBm CB hCB hBlinear
  have hiφ := actual_borel_minorant_numerator_integrable d v φ hv hPos hφ hcφ (fun x => (hφB x).1) B hBm CB hCB hBlinear
  let f : Euclidean d → ℝ := fun x => ((ψ x-φ x)*energyWeight v x)*B (curvature v x)
  have hiF : Integrable f := (hiψ.sub hiφ).congr (ae_of_all _ fun x => by dsimp only [f,Pi.sub_apply];ring)
  have hDiff : (∫x,(ψ x*energyWeight v x)*B (curvature v x))-
      (∫x,(φ x*energyWeight v x)*B (curvature v x))=∫x,f x := by
    rw [←integral_sub hiψ hiφ]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp only [f,Pi.sub_apply];ring
  have hDom (x : Euclidean d) : |f x|≤Q*(weight x*(energyWeight v x+‖rawHessian v x‖)) :=
    weighted_minorant_abs_le_hessianControl d v (fun y => ψ y-φ y) hPos B CB hCB hBlinear x
  rw [hDiff]
  calc
    |∫x,f x|≤∫x,|f x| := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
    _≤∫x,Q*(weight x*(energyWeight v x+‖rawHessian v x‖)) :=
      integral_mono hiF.abs (hBρ.1.const_mul Q) hDom
    _=Q*(∫x,weight x*(energyWeight v x+‖rawHessian v x‖)) := integral_const_mul _ _
    _≤Q*M := mul_le_mul_of_nonneg_left hBρ.2 hQ

end HarmonicMeasure.Annular
