module

public import HarmonicMeasure.AffineSystems

@[expose] public section


/-! Actual translated scalar similarity systems from mesh-separated centres.
Ratios are literally mesh/L. The compact carrier, strict separation, open
half-ball attractor and c*L enlarged-ball separation are derived internally. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def meshRatio (m : I → NNReal) (L : NNReal) (i : I) : NNReal := m i/L

 theorem meshRatio_ne_zero (m : I → NNReal) (hm : ∀ i,m i≠0)
    (L : NNReal) (hL : (4 : NNReal)≤L) (i : I) : meshRatio m L i≠0 :=
  div_ne_zero (hm i) (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : NNReal)<4) hL))

 theorem meshRatio_le_mesh (m : I → NNReal) (L : NNReal) (hL : (4 : NNReal)≤L) (i : I) :
    meshRatio m L i≤m i := by
  have hLreal : (4 : ℝ)≤L := by exact_mod_cast hL
  have hLpos : (0 : ℝ)<L := by linarith
  apply NNReal.coe_le_coe.mp
  change (m i : ℝ)/(L : ℝ)≤m i
  apply (div_le_iff₀ hLpos).mpr
  have hmpos : (0 : ℝ)≤m i := (m i).property
  nlinarith only [hLreal,hmpos]

 theorem meshRatio_le_quarter (m : I → NNReal) (hm : ∀ i,m i≤1)
    (L : NNReal) (hL : (4 : NNReal)≤L) (i : I) : meshRatio m L i≤1/4 := by
  have hLreal : (4 : ℝ)≤L := by exact_mod_cast hL
  have hLpos : (0 : ℝ)<L := by linarith
  have hmreal : (m i : ℝ)≤1 := by exact_mod_cast hm i
  apply NNReal.coe_le_coe.mp
  change (m i : ℝ)/(L : ℝ)≤1/4
  apply (div_le_iff₀ hLpos).mpr
  nlinarith only [hLreal,hmreal]

 theorem meshRatio_separation (z : I → X) (m : I → NNReal)
    (hsep : ∀ i j,i≠j → max (m i : ℝ) (m j : ℝ)<dist (z i) (z j))
    (L : NNReal) (hL : (4 : NNReal)≤L) :
    ∀ i j,i≠j → ((meshRatio m L i : ℝ)+(meshRatio m L j : ℝ))/2<dist (z i) (z j) := by
  intro i j hij
  have hi : (meshRatio m L i : ℝ)≤m i := by exact_mod_cast meshRatio_le_mesh m L hL i
  have hj : (meshRatio m L j : ℝ)≤m j := by exact_mod_cast meshRatio_le_mesh m L hL j
  have hmi := le_max_left (m i : ℝ) (m j : ℝ)
  have hmj := le_max_right (m i : ℝ) (m j : ℝ)
  have hs := hsep i j hij
  linarith

def meshAffineSystem [Nontrivial X] [ProperSpace X] [Fintype I]
    (z : I → X) (m : I → NNReal) (hm : ∀ i,m i≠0) (hsmall : ∀ i,m i≤1)
    (hz : ∀ i,‖z i‖≤(1/4 : ℝ))
    (hsep : ∀ i j,i≠j → max (m i : ℝ) (m j : ℝ)<dist (z i) (z j))
    (L : NNReal) (hL : (4 : NNReal)≤L) : HarmonicMeasure.SelfSimilar.SimilaritySystem I X :=
  affineSystem z (meshRatio m L) (meshRatio_ne_zero m hm L hL) hz
    (meshRatio_le_quarter m hsmall L hL) (meshRatio_separation z m hsep L hL)

 theorem meshAffineSystem_ratio [Nontrivial X] [ProperSpace X] [Fintype I]
    (z : I → X) (m : I → NNReal) (hm : ∀ i,m i≠0) (hsmall : ∀ i,m i≤1)
    (hz : ∀ i,‖z i‖≤(1/4 : ℝ))
    (hsep : ∀ i j,i≠j → max (m i : ℝ) (m j : ℝ)<dist (z i) (z j))
    (L : NNReal) (hL : (4 : NNReal)≤L) (i : I) :
    Dilation.ratio ((meshAffineSystem z m hm hsmall hz hsep L hL).maps i)=m i/L :=
  affineSystem_ratio z (meshRatio m L) _ _ _ _ i

 theorem meshAffineSystem_attractor_halfBall [Nontrivial X] [ProperSpace X] [Fintype I]
    (z : I → X) (m : I → NNReal) (hm : ∀ i,m i≠0) (hsmall : ∀ i,m i≤1)
    (hz : ∀ i,‖z i‖≤(1/4 : ℝ))
    (hsep : ∀ i j,i≠j → max (m i : ℝ) (m j : ℝ)<dist (z i) (z j))
    (L : NNReal) (hL : (4 : NNReal)≤L) :
    (meshAffineSystem z m hm hsmall hz hsep L hL).attractor⊆Metric.ball 0 (1/2 : ℝ) :=
  affineSystem_attractor_subset_halfBall z (meshRatio m L) _ _ _ _

end HarmonicMeasure.Approximation
