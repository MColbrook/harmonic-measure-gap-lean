module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import HarmonicMeasure.ObstructionMeasure
public import HarmonicMeasure.ScalarMoments
public import HarmonicMeasure.Algebra

@[expose] public section


/-!
Formalization of the actual scalar relaxation in Theorem 6.3.
All admissibility requirements are mathematical predicates, not axioms.
The finite closed interval cover below expresses piecewise C1 on [0,2].
-/

noncomputable section
open Set MeasureTheory intervalIntegral
open scoped Topology
set_option autoImplicit false

namespace HarmonicMeasure.Relaxation

/-- A finite cover by closed subintervals on each of which G is C1. -/
def PiecewiseC1 (G : ℝ → ℝ) : Prop :=
  ∃ pieces : Finset (ℝ × ℝ),
    (∀ I ∈ pieces, Icc I.1 I.2 ⊆ Icc (0 : ℝ) 2) ∧
    (∀ z ∈ Icc (0 : ℝ) 2, ∃ I ∈ pieces, z ∈ Icc I.1 I.2) ∧
    ∀ I ∈ pieces, ContDiffOn ℝ 1 G (Icc I.1 I.2)

/-- The entire weight class preceding Proposition 5.1, on its relevant domain. -/
structure IsWeight (G : ℝ → ℝ) : Prop where
  nonnegative : ∀ z ∈ Icc (0 : ℝ) 2, 0 ≤ G z
  lipschitz : ∃ K : NNReal, LipschitzOnWith K G (Icc (0 : ℝ) 2)
  piecewise_c1 : PiecewiseC1 G
  gamma_monotone : MonotoneOn (fun z => z * G z) (Icc (0 : ℝ) 2)

/-- The paper's admissible endpoint, including the possibly zero determinant. -/
def EndpointAdmissible (m : ℕ) (h t : ℝ) : Prop :=
  0 < t ∧ t ≤ 2 ∧ -(m : ℝ) ≤ h*t

/-- The actual scalar endpoint functional (5.1), with an actual integral. -/
def endpoint (m : ℕ) (G : ℝ → ℝ) (h t : ℝ) : ℝ :=
  (1 + h*t/(m : ℝ))^m * (1/t+h-1) * G t +
  h*(1-(1-1/(m : ℝ))*h) *
    (∫ z in (0 : ℝ)..t, (1+h*z/(m : ℝ))^(m-1)*G z)

/-- The continuous piecewise affine cutoff used in Proposition 5.1. -/
def cutoff (ε z : ℝ) : ℝ := max 0 (min 1 ((z-ε)/ε))

def cutoffWeight (G : ℝ → ℝ) (ε z : ℝ) : ℝ := G z * cutoff ε z

/-- All the minorant hypotheses of Proposition 5.1, with continuity as required
in the definition of E_m. One common growth constant is used for both bounds. -/
structure IsMinorant (m : ℕ) (G B : ℝ → ℝ) : Prop where
  weight : IsWeight G
  continuous : Continuous B
  lower : ∀ h t, EndpointAdmissible m h t → B h ≤ endpoint m G h t
  uniform_bound : ∃ C : ℝ, 0 ≤ C ∧
    (∀ h, |B h| ≤ C*(1+|h|)) ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ →
      ∀ h t, EndpointAdmissible m h t →
        -C*(1+|h|) ≤ endpoint m (cutoffWeight G ε) h t

/-- The parameter set in Theorem 6.3, using probability measures and actual
Bochner first moments, and every genuine admissible continuous minorant. -/
def feasibleParameters (m : ℕ) : Set ℝ :=
  {u | 0 ≤ u ∧ ∃ ν : Measure ℝ,
    IsProbabilityMeasure ν ∧ Integrable (fun h : ℝ => h) ν ∧
    u/(1+u) ≤ ∫ h : ℝ, h ∂ν ∧
    ∀ G B, IsMinorant m G B → (∫ h, B h ∂ν) ≤ 0}

/-- The scalar optimization value E_m of Theorem 6.3. -/
def value (m : ℕ) : ℝ := sSup (feasibleParameters m)

theorem cutoff_nonnegative (ε z : ℝ) : 0 ≤ cutoff ε z := le_max_left _ _

theorem cutoff_le_one (ε z : ℝ) : cutoff ε z ≤ 1 := by
  exact max_le (by norm_num) (min_le_left _ _)

theorem cutoff_monotone {ε : ℝ} (hε : 0 < ε) : Monotone (cutoff ε) := by
  intro x y hxy
  unfold cutoff
  apply max_le_max le_rfl
  apply min_le_min le_rfl
  exact div_le_div_of_nonneg_right (sub_le_sub_right hxy ε) hε.le

theorem cutoff_eq_zero {ε z : ℝ} (hε : 0 < ε) (hz : z ≤ ε) :
    cutoff ε z = 0 := by
  unfold cutoff
  apply max_eq_left
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)

theorem cutoff_eq_one {ε z : ℝ} (hε : 0 < ε) (hz : 2*ε ≤ z) :
    cutoff ε z = 1 := by
  have hdiv : (1 : ℝ) ≤ (z-ε)/ε := (le_div_iff₀ hε).mpr (by linarith)
  simp [cutoff, min_eq_left hdiv]

theorem endpoint_at_two (m : ℕ) (G : ℝ → ℝ) (h : ℝ) :
    endpoint m G h 2 = Obstruction.endpoint m h (G 2)
      (∫ z in (0 : ℝ)..2, (1+h*z/(m : ℝ))^(m-1)*G z) := by
  unfold endpoint Obstruction.endpoint
  simp only [mul_comm h 2]

/-- Linear growth and finite first moment make every admissible minorant
integrable; the relaxation never relies on the default integral value of a
nonintegrable function. -/
theorem IsMinorant.integrable {m : ℕ} {G B : ℝ → ℝ} (hB : IsMinorant m G B)
    {ν : Measure ℝ} (hν : IsProbabilityMeasure ν)
    (hfirst : Integrable (fun h : ℝ => h) ν) : Integrable B ν := by
  letI : IsProbabilityMeasure ν := hν
  obtain ⟨C, hC, hbound, _⟩ := hB.uniform_bound
  have habs : Integrable (fun h : ℝ => |h|) ν := by
    simpa only [Real.norm_eq_abs] using hfirst.norm
  have hdom : Integrable (fun h : ℝ => C*(1+|h|)) ν :=
    ((integrable_const (1 : ℝ)).add habs).const_mul C
  apply hdom.mono' hB.continuous.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun h => by simpa only [Real.norm_eq_abs] using hbound h)

/-- The two-atom law satisfies every pair of actual Proposition 5.1 hypotheses;
the minorant is not supplied as an assumed law constraint. -/
theorem obstruction_parameter_feasible {m : ℕ} (hm : 2 ≤ m) :
    Obstruction.lowerBound m ∈ feasibleParameters m := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hH : 0 ≤ Obstruction.highPoint m := by
    unfold Obstruction.highPoint
    exact div_nonneg (by linarith) (by linarith)
  refine ⟨(Obstruction.lowerBound_pos hm).le, Obstruction.law m,
    Obstruction.law_isProbabilityMeasure hm, Obstruction.law_integrable m _, ?_, ?_⟩
  · exact (Obstruction.law_ratio hm).le
  · intro G B hB
    apply Obstruction.law_minorant_integral_nonpos hm B (G 2)
    · have h := hB.lower 0 2 ⟨by norm_num, le_rfl, by nlinarith⟩
      rw [endpoint_at_two, Obstruction.endpoint_at_zero] at h
      exact h
    · have h := hB.lower (Obstruction.highPoint m) 2
        ⟨by norm_num, le_rfl, by nlinarith⟩
      rw [endpoint_at_two, Obstruction.endpoint_at_high hm] at h
      exact h

theorem feasible_nonempty {m : ℕ} (hm : 2 ≤ m) :
    (feasibleParameters m).Nonempty :=
  ⟨_, obstruction_parameter_feasible hm⟩


end HarmonicMeasure.Relaxation

