module

public import AnnularParentRecurrence

@[expose] public section


/-! Genuine geometric contraction and actual normalized-ancestor bounds.
The adjacent mass lower bound remains the explicit source Lemma2.3 input.
No common polynomial bound or heat regularity conclusion is postulated. -/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology ContDiff Laplacian
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem actual_cylinder_mass_positive_of_adjacent_lower
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν] (p : ℝ) (hp : 0<p)
    (hlower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w))) :
    ∀ w : List I,0<(S.codedMeasure ν).real (S.attractorCylinder w) := by
  intro w
  induction w with
  | nil => rw [actual_cylinder_mass_eq_prefix S ν []];simp [symbolicCylinder]
  | cons i w ih => exact (mul_pos hp ih).trans_le (hlower i w)

theorem actual_prefix_mass_ne_zero_of_real_pos (ν : Measure (ℕ → I)) (w : List I)
    (hp : 0<(S.codedMeasure ν).real (S.attractorCylinder w)) : ν (symbolicCylinder w)≠0 := by
  intro hz
  rw [actual_cylinder_mass_eq_prefix S ν w] at hp
  change 0<(ν (symbolicCylinder w)).toReal at hp
  rw [hz,ENNReal.toReal_zero] at hp
  exact lt_irrefl _ hp

theorem wordMap_into_unit_ball
    (hInto : ∀ i,MapsTo (S.maps i) (closedBall (0 : Euclidean d) 1) (closedBall 0 1))
    (w : List I) : MapsTo (S.wordMap w) (closedBall (0 : Euclidean d) 1) (closedBall 0 1) := by
  induction w with
  | nil => exact fun _ hx => hx
  | cons i w ih => exact fun _ hx => ih (hInto i hx)

theorem wordMap_norm_le_one_add
    (hInto : ∀ i,MapsTo (S.maps i) (closedBall (0 : Euclidean d) 1) (closedBall 0 1))
    (w : List I) (y : Euclidean d) : ‖S.wordMap w y‖≤1+(S.wordRatio w : ℝ)*‖y‖ := by
  have hc : ‖S.wordMap w 0‖≤1 := by
    have h := wordMap_into_unit_ball d S hInto w (show (0 : Euclidean d)∈closedBall 0 1 by simp)
    simpa only [mem_closedBall,dist_zero_right] using h
  calc
    ‖S.wordMap w y‖≤dist (S.wordMap w y) (S.wordMap w 0)+‖S.wordMap w 0‖ := by
      simpa only [dist_zero_right] using dist_triangle (S.wordMap w y) (S.wordMap w 0) 0
    _=(S.wordRatio w : ℝ)*‖y‖+‖S.wordMap w 0‖ := by
      rw [Dilation.dist_eq,S.wordMap_ratio,dist_zero_right]
    _≤1+(S.wordRatio w : ℝ)*‖y‖ := by linarith

theorem actual_Uw_bound_after_contraction (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,MapsTo (S.maps i) (closedBall (0 : Euclidean d) 1) (closedBall 0 1))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (p : ℝ) (hp : 0<p) (hp1 : p≤1)
    (hlower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w)))
    (w : List I) (y : Euclidean d) (k : ℕ) (hk : (S.maxRatio : ℝ)^k*‖y‖≤1/2) :
    normalizedCylinderVacancy d S ν w y≤(p⁻¹)^k*((28 : ℝ)^d*((newtonianCapacityOn d S.attractor)⁻¹).toReal) := by
  let C : ℝ := (28 : ℝ)^d*((newtonianCapacityOn d S.attractor)⁻¹).toReal
  have hC : 0≤C := mul_nonneg (pow_nonneg (by norm_num) _) ENNReal.toReal_nonneg
  have hIC : ((newtonianCapacityOn d S.attractor)⁻¹).toReal≤C := by
    change _≤(28 : ℝ)^d*((newtonianCapacityOn d S.attractor)⁻¹).toReal
    exact le_mul_of_one_le_left ENNReal.toReal_nonneg (one_le_pow₀ (by norm_num))
  have hmass := actual_cylinder_mass_positive_of_adjacent_lower d S ν p hp hlower
  have ha : 1≤p⁻¹ := one_le_inv_iff₀.mpr ⟨hp,hp1⟩
  by_cases hkw : k≤w.length
  · let u := w.take k
    let v := w.drop k
    have hu : u.length=k := by simp only [u,List.length_take,Nat.min_eq_left hkw]
    have he : u++v=w := List.take_append_drop k w
    have hr : (S.wordRatio u : ℝ)≤(S.maxRatio : ℝ)^k := by
      have h := S.wordRatio_le_max_pow u
      rw [hu] at h
      exact_mod_cast h
    have hy : S.wordMap u y∈closedBall (0 : Euclidean d) (3/2) := by
      rw [mem_closedBall,dist_zero_right]
      have hn := wordMap_norm_le_one_add d S hInto u y
      have hm := mul_le_mul_of_nonneg_right hr (norm_nonneg y)
      linarith
    have hloc := actual_Uw_uniform_upper d S hd hHom hB hHalf ν hcap hE v
      (actual_prefix_mass_ne_zero_of_real_pos d S ν v (hmass v)) _ hy
    have hanc := actual_Uw_ancestor_le d S hd ν hcap hE p hp hmass hlower u v y
    rw [he,hu] at hanc
    exact hanc.trans (mul_le_mul_of_nonneg_left hloc (pow_nonneg (inv_nonneg.mpr hp.le) _))
  · have hlen : w.length≤k := (lt_of_not_ge hkw).le
    have hanc := actual_Uw_ancestor_le d S hd ν hcap hE p hp hmass hlower w [] y
    simp only [List.append_nil] at hanc
    have hroot : normalizedCylinderVacancy d S ν [] (S.wordMap w y)≤C := by
      rw [actual_Uw_root]
      exact (sub_le_self _ ENNReal.toReal_nonneg).trans hIC
    have hpow : (p⁻¹)^w.length≤(p⁻¹)^k := pow_le_pow_right₀ ha hlen
    exact hanc.trans ((mul_le_mul_of_nonneg_left hroot (pow_nonneg (inv_nonneg.mpr hp.le) _)).trans
      (mul_le_mul_of_nonneg_right hpow hC))

end HarmonicMeasure.Annular
