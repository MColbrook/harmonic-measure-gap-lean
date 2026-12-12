module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
A Vitali covering estimate for Hausdorff measure. Mathlib's fivefold covering theorem gives disjoint balls whose enlargements cover the set. The diameter of a fivefold enlargement is ten times the original radius.
-/

open Set MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace HarmonicMeasure
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [SecondCountableTopology X]

theorem exists_countable_ball_mass_cover (μ : Measure X) (S : Set X)
    (d : ℝ≥0) (ε : ℝ) (hε : 0 < ε)
    (hb : ∀ x ∈ S, ∃ r : ℝ, 0 < r ∧ r < ε ∧
      ENNReal.ofReal r ^ (d : ℝ) ≤ μ (ball x r)) :
    ∃ (t : Set S) (r : S → ℝ), t.Countable ∧
      (∀ i ∈ t, 0 < r i ∧ r i < ε ∧
        ENNReal.ofReal (r i) ^ (d : ℝ) ≤ μ (ball (i : X) (r i))) ∧
      (S ⊆ ⋃ i : t, ball (i.val : X) (5 * r i.val)) ∧
      (∑' i : t, μ (ball (i.val : X) (r i.val))) ≤ μ univ := by
  classical
  choose r hr using fun x : S => hb x x.property
  obtain ⟨t, _htu, hdisj, hcov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball (univ : Set S)
      (fun x : S => (x : X)) r ε (fun x _ => (hr x).2.1.le) 5 (by norm_num)
  have hc : t.Countable := hdisj.countable_of_nonempty_interior fun x _ => by
    rw [isOpen_ball.interior_eq]
    exact ⟨x, mem_ball_self (hr x).1⟩
  letI := hc.toEncodable
  refine ⟨t, r, hc, fun x _ => hr x, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hsub⟩ := hcov (⟨x, hx⟩ : S) (mem_univ _)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hsub (mem_ball_self (hr ⟨x, hx⟩).1)⟩
  · have hp : Pairwise (fun i j : t => Disjoint
        (ball (i.val : X) (r i.val)) (ball (j.val : X) (r j.val))) := by
      intro i j hij
      exact hdisj i.property j.property (fun h => hij (Subtype.ext h))
    rw [← measure_iUnion hp (fun _ => isOpen_ball.measurableSet)]
    exact measure_mono (subset_univ _)


theorem ediam_five_ball_le (x : X) (r : ℝ) :
    ediam (ball x (5*r)) ≤ ENNReal.ofReal (10*r) := by
  apply ediam_le_of_forall_dist_le
  intro y hy z hz
  have hy' := mem_ball.mp hy
  have hz' := mem_ball.mp hz
  have ht := dist_triangle y x z
  rw [dist_comm x z] at ht
  linarith

theorem enlarged_ball_cost_bound (x : X) (r : ℝ) (d : ℝ≥0) :
    ediam (ball x (5*r)) ^ (d : ℝ) ≤
      (10 : ℝ≥0∞) ^ (d : ℝ) * ENNReal.ofReal r ^ (d : ℝ) := by
  calc
    ediam (ball x (5*r)) ^ (d : ℝ) ≤ ENNReal.ofReal (10*r) ^ (d : ℝ) :=
      ENNReal.rpow_le_rpow (ediam_five_ball_le x r) d.coe_nonneg
    _ = _ := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ d.coe_nonneg]
      norm_num

theorem exists_small_cost_cover (μ : Measure X) (S : Set X)
    (d : ℝ≥0) (ε : ℝ) (hε : 0 < ε)
    (hb : ∀ x ∈ S, ∃ r : ℝ, 0 < r ∧ r < ε ∧
      ENNReal.ofReal r ^ (d : ℝ) ≤ μ (ball x r)) :
    ∃ (t : Set S) (r : S → ℝ), t.Countable ∧
      (S ⊆ ⋃ i : t, ball (i.val : X) (5 * r i.val)) ∧
      (∀ i : t, ediam (ball (i.val : X) (5*r i.val)) ≤ ENNReal.ofReal (10*ε)) ∧
      (∑' i : t, ediam (ball (i.val : X) (5*r i.val)) ^ (d : ℝ)) ≤
        (10 : ℝ≥0∞) ^ (d : ℝ) * μ univ := by
  obtain ⟨t, r, hc, hvalid, hcov, hmass⟩ := exists_countable_ball_mass_cover μ S d ε hε hb
  letI := hc.toEncodable
  refine ⟨t, r, hc, hcov, ?_, ?_⟩
  · intro i
    exact (ediam_five_ball_le (i.val : X) (r i.val)).trans
      (ENNReal.ofReal_le_ofReal (by linarith [(hvalid i.val i.property).2.1]))
  · calc
      (∑' i : t, ediam (ball (i.val : X) (5*r i.val)) ^ (d : ℝ)) ≤
          ∑' i : t, (10 : ℝ≥0∞) ^ (d : ℝ) * μ (ball (i.val : X) (r i.val)) := by
        apply ENNReal.tsum_le_tsum
        intro i
        apply (enlarged_ball_cost_bound (i.val : X) (r i.val) d).trans
        gcongr
        exact (hvalid i.val i.property).2.2
      _ = (10 : ℝ≥0∞) ^ (d : ℝ) * ∑' i : t, μ (ball (i.val : X) (r i.val)) := ENNReal.tsum_mul_left
      _ ≤ _ := by
        gcongr
        all_goals exact hmass


theorem hausdorffMeasure_le_of_small_ball_mass (μ : Measure X) (S : Set X)
    (d : ℝ≥0)
    (hb : ∀ x ∈ S, ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < δ ∧
      ENNReal.ofReal r ^ (d : ℝ) ≤ μ (ball x r)) :
    Measure.hausdorffMeasure (d : ℝ) S ≤ (10 : ℝ≥0∞) ^ (d : ℝ) * μ univ := by
  classical
  let ε : ℕ → ℝ := fun n => 1/((n : ℝ)+1)
  have heps : ∀ n, 0 < ε n := by intro n; dsimp [ε]; positivity
  have hex := fun n => exists_small_cost_cover μ S d (ε n) (heps n)
    (fun x hx => hb x hx (ε n) (heps n))
  choose t r hc hcov hdiam hcost using hex
  letI (n : ℕ) : Encodable (t n) := (hc n).toEncodable
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ))
  have hdiv : Tendsto (fun n : ℕ => (10 : ℝ)/((n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnat
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (10*ε n)) atTop (𝓝 0) := by
    simpa only [ε, mul_one_div, ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hdiv
  have hH := Measure.hausdorffMeasure_le_liminf_tsum (d : ℝ) S
    (fun n : ℕ => ENNReal.ofReal (10*ε n)) hlim
    (fun (n : ℕ) (i : t n) => ball (i.val : X) (5*r n i.val))
    (Filter.Eventually.of_forall hdiam) (Filter.Eventually.of_forall hcov)
  exact hH.trans (liminf_le_of_frequently_le (Filter.Eventually.of_forall hcost).frequently)

theorem dimH_le_of_small_ball_mass (μ : Measure X) [IsFiniteMeasure μ]
    (S : Set X) (d : ℝ≥0)
    (hb : ∀ x ∈ S, ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < δ ∧
      ENNReal.ofReal r ^ (d : ℝ) ≤ μ (ball x r)) : dimH S ≤ (d : ℝ≥0∞) := by
  apply dimH_le_of_hausdorffMeasure_ne_top
  apply ne_top_of_le_ne_top _ (hausdorffMeasure_le_of_small_ball_mass μ S d hb)
  exact ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg d.coe_nonneg (by norm_num)) (measure_ne_top μ univ)


end HarmonicMeasure
