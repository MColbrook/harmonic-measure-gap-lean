module

public import HarmonicMeasure.CompactCapacityContinuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section


/-! Upper semicontinuity of the actual compact-source capacity under moving
closed balls, as used for the manuscript's Borel capacity-rich set. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Potential

 theorem iInter_inter_closedBall_add_inv_nat {X : Type*} [MetricSpace X]
    (E : Set X) (x : X) (R : ℝ) :
    (⋂ n : ℕ,E∩Metric.closedBall x (R+1/((n : ℝ)+1)))=E∩Metric.closedBall x R := by
  ext z
  constructor
  · intro hz
    refine ⟨(mem_iInter.mp hz 0).1,?_⟩
    have hlim : Tendsto (fun n : ℕ => R+1/((n : ℝ)+1)) atTop (𝓝 R) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := R)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    change dist z x≤R
    apply ge_of_tendsto hlim
    exact Eventually.of_forall (fun n => (mem_iInter.mp hz n).2)
  · intro hz
    apply mem_iInter.mpr
    intro n
    exact ⟨hz.1,Metric.closedBall_subset_closedBall (le_add_of_nonneg_right (by positivity)) hz.2⟩

 theorem newtonianCapacityOn_inter_closedBall_eq_iInf (d : ℕ) (hd : 3≤d)
    (E : Set (Euclidean d)) (hE : IsCompact E) (x : Euclidean d) (R : ℝ) :
    newtonianCapacityOn d (E∩Metric.closedBall x R)=
      ⨅ n : ℕ,newtonianCapacityOn d (E∩Metric.closedBall x (R+1/((n : ℝ)+1))) := by
  let K : ℕ → Set (Euclidean d) := fun n => E∩Metric.closedBall x (R+1/((n : ℝ)+1))
  have hK (n : ℕ) : IsCompact (K n) := hE.inter_right Metric.isClosed_closedBall
  have hKE (n : ℕ) : K n⊆E := inter_subset_left
  have hm : Antitone K := by
    intro n m hnm
    have hinv : (1 : ℝ)/((m : ℝ)+1)≤1/((n : ℝ)+1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
    intro z hz
    exact ⟨hz.1,Metric.closedBall_subset_closedBall (by linarith only [hinv]) hz.2⟩
  have hh := newtonianCapacityOn_iInter_eq_iInf d hd E hE K hK hKE hm
  change newtonianCapacityOn d (⋂ n : ℕ,E∩Metric.closedBall x (R+1/((n : ℝ)+1)))=_ at hh
  rw [iInter_inter_closedBall_add_inv_nat] at hh
  exact hh

 theorem upperSemicontinuous_newtonianCapacityOn_inter_closedBall (d : ℕ) (hd : 3≤d)
    (E : Set (Euclidean d)) (hE : IsCompact E) (R : ℝ) :
    UpperSemicontinuous (fun x => newtonianCapacityOn d (E∩Metric.closedBall x R)) := by
  intro x b hb
  change newtonianCapacityOn d (E∩Metric.closedBall x R)<b at hb
  change ∀ᶠ y in 𝓝 x,newtonianCapacityOn d (E∩Metric.closedBall y R)<b
  rw [newtonianCapacityOn_inter_closedBall_eq_iInf d hd E hE x R] at hb
  obtain ⟨n,hn⟩ := iInf_lt_iff.mp hb
  filter_upwards [Metric.ball_mem_nhds x (by positivity : (0 : ℝ)<1/((n : ℝ)+1))] with y hy
  have hdist : dist y x<1/((n : ℝ)+1) := hy
  have hsub : E∩Metric.closedBall y R⊆E∩Metric.closedBall x (R+1/((n : ℝ)+1)) := by
    intro z hz
    refine ⟨hz.1,?_⟩
    have hzr : dist z y≤R := hz.2
    calc
      dist z x≤dist z y+dist y x := dist_triangle _ _ _
      _≤R+1/((n : ℝ)+1) := add_le_add hzr hdist.le
  exact (newtonianCapacityOn_mono d hsub).trans_lt hn

 theorem measurable_newtonianCapacityOn_inter_closedBall (d : ℕ) (hd : 3≤d)
    (E : Set (Euclidean d)) (hE : IsCompact E) (R : ℝ) :
    Measurable (fun x => newtonianCapacityOn d (E∩Metric.closedBall x R)) :=
  (upperSemicontinuous_newtonianCapacityOn_inter_closedBall d hd E hE R).measurable

end HarmonicMeasure.Potential
