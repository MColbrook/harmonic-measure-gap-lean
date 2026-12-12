module

public import HarmonicMeasure.DyadicCubes

@[expose] public section


/-! Actual nested dyadic atoms and the consequence that any two nested-level
cubes which intersect are contained one in the other. Boundaries remain
assigned by the literal floor convention. -/
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation

 theorem own_dyadicCube_antitone (d : ℕ) (x : GridSpace d) :
    Antitone (fun j => dyadicCube d j (dyadicIndex d j x)) := by
  apply antitone_nat_of_succ_le
  intro j
  have hp : (fun i => dyadicIndex d (j+1) x i/2)=dyadicIndex d j x :=
    funext (dyadicIndex_parent d j x)
  simpa only [hp] using dyadicCube_subset_parent d j (dyadicIndex d (j+1) x)

 theorem dyadicCube_subset_of_inter (d j k : ℕ) (hjk : j≤k)
    (a b : Fin d → ℤ) (hinter : (dyadicCube d j a∩dyadicCube d k b).Nonempty) :
    dyadicCube d k b⊆dyadicCube d j a := by
  obtain ⟨y,hyj,hyk⟩ := hinter
  change dyadicIndex d j y=a at hyj
  change dyadicIndex d k y=b at hyk
  have h := own_dyadicCube_antitone d y hjk
  change dyadicCube d k (dyadicIndex d k y)⊆dyadicCube d j (dyadicIndex d j y) at h
  rwa [hyj,hyk] at h

 theorem dyadicIndex_eq_of_same_fine_cube (d j k : ℕ) (hjk : j≤k)
    (a : Fin d → ℤ) {x y : GridSpace d}
    (hx : x∈dyadicCube d k a) (hy : y∈dyadicCube d k a) :
    dyadicIndex d j x=dyadicIndex d j y := by
  have hsub := dyadicCube_subset_of_inter d j k hjk (dyadicIndex d j y) a ⟨y,rfl,hy⟩
  exact hsub hx

 theorem dyadicMass_antitone (d : ℕ) (μ : Measure (GridSpace d)) (x : GridSpace d) :
    Antitone (fun j => μ (dyadicCube d j (dyadicIndex d j x))) := by
  intro j k hjk
  exact measure_mono (own_dyadicCube_antitone d x hjk)

end HarmonicMeasure.Approximation
