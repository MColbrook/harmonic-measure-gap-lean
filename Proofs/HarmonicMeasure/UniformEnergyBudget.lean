module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section


/-! One finite uniform energy bound is chosen from the already proved
finite energy limsup, before all subsequent local source sets and mesh
covers. The budget is constructed, not an extra approximation premise. -/
noncomputable section
open Filter
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation

theorem exists_uniform_finite_energy_budget (f : ℕ → ENNReal) (E : ENNReal)
    (hE : E≠⊤) (hlim : limsup f atTop ≤ E) :
    ∃ B : NNReal,0 < B ∧ ∀ᶠ n in atTop,f n ≤ (B : ENNReal) := by
  obtain ⟨B,hB,_hTop⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_top_iff_ne_top.mpr hE)
  refine ⟨B,?_,?_⟩
  · exact_mod_cast (lt_of_le_of_lt (show (0 : ENNReal) ≤ E from bot_le) hB)
  · exact (eventually_lt_of_limsup_lt (hlim.trans_lt hB)).mono (fun n hn => hn.le)

end HarmonicMeasure.Approximation
