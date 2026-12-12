module

public import HarmonicMeasure.CoarseSites
public import HarmonicMeasure.AffineSystems

@[expose] public section


/-! Literal coarse affine pieces lie at least delta-k from every point of F.
The estimate is derived from actual selected centres and half-ball base sets. -/
noncomputable section
open Set Function Metric
open scoped NNReal Classical
namespace HarmonicMeasure.Approximation
variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem affine_coarse_piece_distance_lower
    (E F K : Set X) (hKball : K⊆Metric.closedBall 0 (1/2 : ℝ))
    (δ : ℝ) (k L : NNReal) (hk : k≠0) (hL : (2 : NNReal) ≤ L)
    (z : X) (hz : z∈coarseAvailable E F δ) :
    ∀ x∈affineDilation z (k/L)
        (div_ne_zero hk (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : NNReal) < 2) hL))) '' K,
      ∀ y∈F,δ-(k : ℝ) ≤ dist x y := by
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := hx
  have hLne : L≠0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : NNReal) < 2) hL)
  have hb := affineDilation_ball_bound z (k/L) (div_ne_zero hk hLne) (hKball hu)
  have hb' : dist (affineDilation z (k/L) (div_ne_zero hk hLne) u) z ≤
      (k : ℝ)/(2*(L : ℝ)) := by
    simpa only [NNReal.coe_div,div_div,mul_comm (L : ℝ) 2] using hb
  have hLreal : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hOff : dist (affineDilation z (k/L) (div_ne_zero hk hLne) u) z ≤ (k : ℝ) := by
    apply hb'.trans
    apply (div_le_iff₀ (by linarith only [hLreal] : (0 : ℝ) < 2*(L : ℝ))).mpr
    nlinarith only [hLreal,k.coe_nonneg]
  have hzy : δ ≤ dist z y := hz.2.trans (Metric.infDist_le_dist_of_mem hy)
  have ht := dist_triangle z (affineDilation z (k/L) (div_ne_zero hk hLne) u) y
  rw [dist_comm z (affineDilation z (k/L) (div_ne_zero hk hLne) u)] at ht
  linarith only [hOff,hzy,ht]

theorem coarse_site_piece_union_distance_lower
    (E F K : Set X) (hKball : K⊆Metric.closedBall 0 (1/2 : ℝ))
    (δ : ℝ) (k L : NNReal) (hk : k≠0) (hL : (2 : NNReal) ≤ L)
    (z : I → X) (hz : ∀ i,z i∈coarseSites E F δ k) :
    ∀ x∈(⋃ i,affineDilation (z i) (k/L)
        (div_ne_zero hk (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : NNReal) < 2) hL))) '' K),
      ∀ y∈F,δ-(k : ℝ) ≤ dist x y := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact affine_coarse_piece_distance_lower E F K hKball δ k L hk hL (z i)
    (coarseSites_subset_available E F δ k (hz i)) x hi

end HarmonicMeasure.Approximation
