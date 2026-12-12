module

public import HarmonicMeasure.FiniteMeshCapacitaryConvergence

@[expose] public section


/-! Slow scales and actual self-similar capacities/charges are constructed
from the genuine finite mesh assignments of the original canonical source.
Gamma decay, target finite energy, the sharp energy limsup and all capacity
and weak limits are derived. A cofinal tail removes invalid initial stages;
no dummy compact set or arbitrary initial similarity system is introduced. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Symbolic
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation

set_option backward.isDefEq.respectTransparency false in
theorem exists_finite_mesh_capacitary_approximation (d : ℕ) [NeZero d] (hd : 3 ≤ d)
    (E : Set (Euclidean d)) (hE : IsCompact E) (hcapE : newtonianCapacityOn d E≠0)
    (hz : ∀ x∈E,‖x‖ ≤ (1/4 : ℝ))
    (D : ℕ → Set (Euclidean d)) (hDE : ∀ n,D n⊆E)
    (k : ℕ → NNReal) (hk : ∀ n,k n ≤ 1)
    (Q : ∀ n,FiniteMeshAssignment E (D n) (k n))
    (hmass : ∀ n,(canonicalEquilibriumProbability d hd E hE hcapE : Measure (Euclidean d)) (D n)≠0)
    (hmasslimit : Tendsto (fun n =>
      (canonicalEquilibriumProbability d hd E hE hcapE : Measure (Euclidean d)) (D n)) atTop (𝓝 1))
    (hkzero : Tendsto (fun n => (k n : ℝ)) atTop (𝓝 0))
    (w : ℕ → ℝ) (hw : Tendsto w atTop atTop) :
    ∃ L : ℕ → NNReal,∃ hL : ∀ n,(4 : NNReal) ≤ L n,
      Monotone L ∧ Tendsto (fun n => (L n : ℝ)) atTop atTop ∧
      Tendsto (fun n => (L n : ENNReal)^(d-2)*localRieszEnergy (d-2)
        (canonicalEquilibriumProbability d hd E hE hcapE : Measure (Euclidean d)) (k n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => w n/(L n : ℝ)^(d-2)) atTop atTop ∧
      Tendsto (fun n => Real.log (L n : ℝ)/(n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => (Real.log (L n : ℝ)/Real.log 2)/(n : ℝ)) atTop (𝓝 0) ∧
      ∃ n1 : ℕ,
      let K := fun j => ((Q (j+n1)).system (hk (j+n1)) hz (L (j+n1)) (hL (j+n1))).attractor
      ∃ hcap : ∀ j,newtonianCapacityOn d (K j)≠0,
        Tendsto (fun j => newtonianCapacityOn d (K j)) atTop (𝓝 (newtonianCapacityOn d E)) ∧
        Tendsto (fun j => canonicalEquilibriumProbability d hd (K j)
          (((Q (j+n1)).system (hk (j+n1)) hz (L (j+n1)) (hL (j+n1))).attractor_compact) (hcap j)) atTop
          (𝓝 (canonicalEquilibriumProbability d hd E hE hcapE)) ∧
        Tendsto (fun j => canonicalCapacitaryFiniteMeasure d hd (K j)
          (((Q (j+n1)).system (hk (j+n1)) hz (L (j+n1)) (hL (j+n1))).attractor_compact)) atTop
          (𝓝 (canonicalCapacitaryFiniteMeasure d hd E hE)) := by
  letI : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  let μ := canonicalEquilibriumProbability d hd E hE hcapE
  have hμI : newtonianEnergy d (μ : Measure (Euclidean d))≠∞ := by
    rw [canonicalEquilibriumProbability_energy]
    exact ENNReal.inv_ne_top.mpr hcapE
  have hμR := rieszEnergy_ne_top_of_newtonianEnergy_ne_top d hd μ hμI
  obtain ⟨L,hL,hmono,hLlim,hprod,hquot,hlog,hlog2,hdata⟩ :=
    exists_finite_mesh_energy_approximation (μ : Measure (Euclidean d)) (d-2) (by omega) hμR
      E hz D hDE k hk Q hmass hmasslimit hkzero w hw
  have hΓ := hdata.1
  have hvalid : ∀ᶠ n in atTop,
      ((Q n).system (hk n) hz (L n) (hL n)).bernoulliEnergyRatio (d-2)
        ((Q n).probability μ (hmass n) : Measure (Fin (Q n).card)) < 1 :=
    hΓ.eventually (gt_mem_nhds (zero_lt_one : (0 : ENNReal) < 1))
  obtain ⟨n1,hall⟩ := eventually_atTop.mp hvalid
  have hΓtail (j : ℕ) := hall (j+n1) (by omega : n1 ≤ j+n1)
  have hRiesz : limsup (fun n => rieszEnergy (d-2)
      ((Q n).bernoulliProbability (hk n) hz (L n) (hL n) μ (hmass n) : Measure (Euclidean d))) atTop ≤
      rieszEnergy (d-2) (μ : Measure (Euclidean d)) := hdata.2.2.2
  have hRiesztail : limsup (fun j => rieszEnergy (d-2)
      ((Q (j+n1)).bernoulliProbability (hk (j+n1)) hz (L (j+n1)) (hL (j+n1)) μ (hmass (j+n1)) :
        Measure (Euclidean d))) atTop ≤ rieszEnergy (d-2) (μ : Measure (Euclidean d)) := by
    apply le_trans ?_ hRiesz
    simpa only [Function.comp_def] using (tendsto_add_atTop_nat n1).limsup_comp_le_limsup
      (u := fun n => rieszEnergy (d-2)
        ((Q n).bernoulliProbability (hk n) hz (L n) (hL n) μ (hmass n) : Measure (Euclidean d)))
  have hktail : Tendsto (fun j => (k (j+n1) : ℝ)) atTop (𝓝 0) :=
    hkzero.comp (tendsto_add_atTop_nat n1)
  have hconv := finite_mesh_capacitary_convergence d hd E hE hcapE hz
    (fun j => D (j+n1)) (fun j => k (j+n1)) (fun j => hk (j+n1)) (fun j => Q (j+n1))
    (fun j => hmass (j+n1)) hktail (fun j => L (j+n1)) (fun j => hL (j+n1)) hΓtail hRiesztail
  exact ⟨L,hL,hmono,hLlim,hprod,hquot,hlog,hlog2,n1,hconv⟩

end HarmonicMeasure.Approximation
