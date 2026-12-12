module

public import NewtonianBasic
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section


/-! The exact positive finite Newtonian coefficient transfers the actual
Riesz energy limsup. The exponent is literally q=d-2, with no rounding and
with the singular infinite diagonal retained. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Potential

theorem rieszEnergy_ne_top_of_newtonianEnergy_ne_top (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Euclidean d)) (h : newtonianEnergy d μ≠∞) :
    rieszEnergy (d-2) μ≠∞ := by
  intro he
  apply h
  rw [newtonianEnergy,weightedRieszEnergy_eq,he,
    ENNReal.mul_top (newtonianCoefficient_pos d).ne']

theorem newtonianEnergy_limsup_le_of_rieszEnergy_limsup (d : ℕ) (hd : 3 ≤ d)
    (β : ℕ → Measure (Euclidean d)) (μ : Measure (Euclidean d))
    (h : limsup (fun n => rieszEnergy (d-2) (β n)) atTop ≤ rieszEnergy (d-2) μ) :
    limsup (fun n => newtonianEnergy d (β n)) atTop ≤ newtonianEnergy d μ := by
  let c := newtonianCoefficient d
  have hc0 : c≠0 := (newtonianCoefficient_pos d).ne'
  have hcTop : c≠∞ := newtonianCoefficient_ne_top d hd
  have hzero : limsup (fun _ : ℕ => c) atTop≠0 := by simpa only [limsup_const] using hc0
  have htop : limsup (fun _ : ℕ => c) atTop≠∞ := by simpa only [limsup_const] using hcTop
  have hm := ENNReal.limsup_mul_le' (u := fun _ : ℕ => c)
    (v := fun n => rieszEnergy (d-2) (β n)) (Or.inl hzero) (Or.inl htop)
  have heq : ((fun _ : ℕ => c)*(fun n => rieszEnergy (d-2) (β n)))=
      (fun n => c*rieszEnergy (d-2) (β n)) := by ext n;rfl
  rw [heq,limsup_const] at hm
  simp_rw [newtonianEnergy,weightedRieszEnergy_eq]
  calc
    _ ≤ c*limsup (fun n => rieszEnergy (d-2) (β n)) atTop := by
      simpa only [c] using hm
    _ ≤ c*rieszEnergy (d-2) μ := mul_le_mul' le_rfl h

end HarmonicMeasure.Potential
