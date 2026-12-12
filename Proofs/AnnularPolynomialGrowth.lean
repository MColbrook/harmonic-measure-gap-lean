module

public import AnnularGrowthGeometry

@[expose] public section


/-! A common polynomial bound derived from actual geometric stopping and
ancestor growth. The explicit adjacent-cylinder mass lower bound is the
remaining genuine Lemma2.3 dependency; the growth conclusion itself is not
assumed. All exponents and constants are constructed by Archimedean bounds. -/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology ContDiff Laplacian
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10

theorem geometric_stopping_implies_polynomial {E ι : Type*} [NormedAddCommGroup E]
    (U : ι → E → ℝ) (C a r : ℝ) (hC : 0≤C) (ha : 1≤a) (hr₀ : 0≤r) (hr₁ : r<1)
    (hBound : ∀ i y k,r^k*‖y‖≤1/2 → U i y≤a^k*C) :
    ∃ P : ℕ,∃ B : ℝ,0<B ∧ ∀ i y,U i y≤B*(1+‖y‖)^P := by
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁
  have he : ∀ᶠ n : ℕ in atTop,r^n<1/2 := (tendsto_order.mp hlim).2 _ (by norm_num)
  obtain ⟨M,hM⟩ := eventually_atTop.mp he
  let m : ℕ := M+1
  have hm : r^m≤1/2 := (hM m (by dsimp only [m];omega)).le
  have ham : 1≤a^m := one_le_pow₀ ha
  obtain ⟨Q,_hQ,hQup⟩ := exists_nat_pow_near ham (by norm_num : (1 : ℝ)<2)
  let P : ℕ := Q+1
  have hAM : a^m≤(2 : ℝ)^P := hQup.le
  refine ⟨P,(C+1)*(2 : ℝ)^(2*P),by positivity,?_⟩
  intro i y
  obtain ⟨N,hNlow,hNup⟩ := exists_nat_pow_near (by linarith [norm_nonneg y] : 1≤1+‖y‖)
    (by norm_num : (1 : ℝ)<2)
  let k : ℕ := m*(N+2)
  have hk : r^k*‖y‖≤1/2 := by
    have hpow : r^k≤(1/2 : ℝ)^(N+2) := by
      dsimp only [k]
      rw [pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg hr₀ _) hm _
    calc
      r^k*‖y‖≤(1/2 : ℝ)^(N+2)*(2 : ℝ)^(N+1) :=
        mul_le_mul hpow (by linarith) (norm_nonneg y) (by positivity)
      _=1/2 := by
        rw [div_pow,one_pow,show (2 : ℝ)^(N+2)=(2 : ℝ)^(N+1)*2 from pow_succ _ _]
        field_simp
  have hgrowth : a^k≤(2 : ℝ)^(2*P)*(1+‖y‖)^P := by
    calc
      a^k=(a^m)^(N+2) := by rw [←pow_mul]
      _≤((2 : ℝ)^P)^(N+2) := pow_le_pow_left₀ (pow_nonneg (by linarith : 0≤a) _) hAM _
      _=(2 : ℝ)^(2*P)*((2 : ℝ)^N)^P := by
        rw [←pow_mul,←pow_mul,←pow_add]
        congr 1
        ring
      _≤(2 : ℝ)^(2*P)*(1+‖y‖)^P :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hNlow _) (by positivity)
  calc
    U i y≤a^k*C := hBound i y k hk
    _≤((2 : ℝ)^(2*P)*(1+‖y‖)^P)*C := mul_le_mul_of_nonneg_right hgrowth hC
    _≤((2 : ℝ)^(2*P)*(1+‖y‖)^P)*(C+1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _=((C+1)*(2 : ℝ)^(2*P))*(1+‖y‖)^P := by ring

theorem actual_Uw_common_polynomial_bound {I : Type*} [Fintype I]
    [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
    (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d)) (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,MapsTo (S.maps i) (closedBall (0 : Euclidean d) 1) (closedBall 0 1))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (p : ℝ) (hp : 0<p) (hp1 : p≤1)
    (hlower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w))) :
    ∃ P : ℕ,∃ C : ℝ,0<C ∧ ∀ w y,normalizedCylinderVacancy d S ν w y≤C*(1+‖y‖)^P := by
  apply geometric_stopping_implies_polynomial (normalizedCylinderVacancy d S ν)
    ((28 : ℝ)^d*((newtonianCapacityOn d S.attractor)⁻¹).toReal) p⁻¹ (S.maxRatio : ℝ)
    (by positivity) (one_le_inv_iff₀.mpr ⟨hp,hp1⟩) (NNReal.coe_nonneg _)
    (by exact_mod_cast S.maxRatio_lt_one)
  exact fun w y k hk => actual_Uw_bound_after_contraction d S hd hHom hB hHalf hInto ν hcap hE p hp hp1 hlower w y k hk

end HarmonicMeasure.Annular
