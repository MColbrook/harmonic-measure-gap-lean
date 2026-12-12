module

public import HarmonicMeasure.CouplingKernel
public import HarmonicMeasure.BallGrowthBasic
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section


/-! Genuine uniform inverse-distance error away from the singular diagonal.
A positive modulus is constructed from continuity on a compact positive
interval, before all source/target points. The infinite diagonal is never
converted to a finite representative; it is excluded here explicitly and
retained in CouplingKernel for the near-pair comparison. -/
noncomputable section
open Filter Set Function Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MetricSpace X]

 theorem exists_uniform_inverse_distance_error (q : ℕ) (a R ε : ℝ)
    (ha : 0<a) (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ r t : ℝ,a≤r → r≤R → |r-t|<δ →
      0<t ∧ t≤R+1 ∧ |t⁻¹^q-r⁻¹^q|<ε := by
  have hcont : ContinuousOn (fun r : ℝ => r⁻¹^q) (Icc (a/2) (R+1)) := by
    intro r hr
    exact ((continuousAt_inv₀ (ne_of_gt ((half_pos ha).trans_le hr.1))).pow q).continuousWithinAt
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hcont
  obtain ⟨δ,hδ,heps⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  let ρ := min δ (min (a/2) 1)
  have hρ : 0<ρ := lt_min hδ (lt_min (half_pos ha) zero_lt_one)
  have hρδ : ρ≤δ := min_le_left _ _
  have hρa : ρ≤a/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ1 : ρ≤1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ,hρ,?_⟩
  intro r t har hrR hrt
  have habs := abs_lt.mp hrt
  have htlo : a/2≤t := by linarith
  have hthi : t≤R+1 := by linarith
  have hrmem : r∈Icc (a/2) (R+1) := ⟨by linarith,by linarith⟩
  have htmem : t∈Icc (a/2) (R+1) := ⟨htlo,hthi⟩
  have hmetric : dist r t<δ := by simpa only [Real.dist_eq] using hrt.trans_le hρδ
  have he := heps r hrmem t htmem hmetric
  refine ⟨(half_pos ha).trans_le htlo,hthi,?_⟩
  simpa only [Real.dist_eq,abs_sub_comm] using he

 theorem exists_uniform_coupling_riesz_error (q : ℕ) (a R ε : ℝ)
    (ha : 0<a) (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ x y u v : X,a≤dist x y → dist x y≤R →
      dist x u+dist y v<δ →
      rieszKernel q u v≤rieszKernel q x y+ENNReal.ofReal ε := by
  obtain ⟨δ,hδ,heps⟩ := exists_uniform_inverse_distance_error q a R ε ha hε
  refine ⟨δ,hδ,?_⟩
  intro x y u v hxyA hxyR hclose
  have hxy1 := dist_triangle x u y
  have hxy2 := dist_triangle u v y
  have huv1 := dist_triangle u x v
  have huv2 := dist_triangle x y v
  rw [dist_comm v y] at hxy2
  rw [dist_comm u x] at huv1
  have habs : |dist x y-dist u v|≤dist x u+dist y v := abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨huvpos,huvR,herror⟩ := heps (dist x y) (dist u v) hxyA hxyR (habs.trans_lt hclose)
  have hxy : x≠y := dist_pos.mp (ha.trans_le hxyA)
  have huv : u≠v := dist_pos.mp huvpos
  have hreal : (dist u v)⁻¹^q≤(dist x y)⁻¹^q+ε := by
    have hb := (le_abs_self ((dist u v)⁻¹^q-(dist x y)⁻¹^q)).trans herror.le
    linarith
  rw [rieszKernel_eq_ofReal_inverse_dist q huv,rieszKernel_eq_ofReal_inverse_dist q hxy,
    ←ENNReal.ofReal_add (by positivity : 0≤(dist x y)⁻¹^q) hε.le]
  exact ENNReal.ofReal_le_ofReal hreal

end HarmonicMeasure.Approximation
