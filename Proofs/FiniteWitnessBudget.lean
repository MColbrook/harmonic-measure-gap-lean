module

public import FineWitnessEntropy
public import FineMeshComparison

@[expose] public section


/-! Full finite entropy/mesh budget for the reweighted Section7 witness.
No entropy lower estimate, matching event or dimension conclusion is assumed.
Reference/digit/witness weights, their literal fine error and scale bounds
are the only finite inputs. All zero reference weights are retained. -/
noncomputable section
open scoped BigOperators
namespace HarmonicMeasure.WitnessEntropy
open SelfSimilar
set_option maxHeartbeats 600000
variable {I : Type*} [Fintype I]

theorem crossEntropy_fine_witness_budget
    (p q w ell scale : I → ℝ) (fine : Finset I) (s b C T k bandwidth : ℝ)
    (hp : ∀i,0≤p i) (hq : ∀i,0≤q i) (hw : ∀i,0≤w i) (hwp : ∀i,w i≤p i)
    (hpsum : ∑i,p i=1) (hqsum : ∑i,q i=1)
    (hUpper : ∀i,q i≤b*p i) (hs : 0≤s) (hb : 0<b) (hC : 0<C)
    (hT : 0≤T) (hk : 0≤k) (hBand : 0≤bandwidth)
    (hFineEll : ∀i∈fine,ell i≤T) (hCoarseEll : ∀i∉fine,ell i≤k)
    (hScale : ∀i∈fine,0<scale i) (hFineMass : ∀i∈fine,w i≤C*(scale i)^s)
    (hScaleLog : ∀i∈fine,ell i-bandwidth≤-Real.log (scale i)) :
    s*(∑i,q i*ell i)-s*k-s*T*b*(fine.sum (fun i => p i-w i))-
      s*bandwidth-|Real.log (b*C)|-Real.log 2≤crossEntropyFinite q p := by
  let w' := reweightedWitness p q w
  have hw' : ∀i,0≤w' i := reweightedWitness_nonnegative p q w hp hq hw
  have hw'q : ∀i,w' i≤q i := reweightedWitness_le_digit p q w hp hq hw hwp
  have hw'Sum : ∑i,w' i≤1 := (Finset.sum_le_sum (fun i _ => hw'q i)).trans_eq hqsum
  have hSupport : ∀i,p i=0 → q i=0 := by
    intro i hi
    exact le_antisymm (by simpa only [hi,mul_zero] using hUpper i) (hq i)
  have hCross := witness_entropy_lower_crossEntropy p q w' hp hq hw' hpsum hqsum hSupport hw'q
  have hPower (i : I) (hi : i∈fine) : w' i≤(b*C)*(scale i)^s :=
    reweightedWitness_fine_power_bound p q w scale b C s hp hw hwp hb.le hUpper i (hFineMass i hi)
  have hFine := entropyNatural_lower_of_fine_bounds w' scale ell fine s (b*C) bandwidth
    hw' hw'Sum hs (mul_pos hb hC) hBand hScale hPower hScaleLog
  have hMesh := fine_mesh_weight_comparison q w' ell fine T k hq hqsum hw'q hk hFineEll hCoarseEll
  have hGap := reweightedWitness_fine_gap p q w b hp hq hw hwp hUpper fine
  have hGapW := mul_le_mul_of_nonneg_left hGap hT
  have hMesh' : (∑i,q i*ell i)≤fine.sum (fun i => w' i*ell i)+
      T*b*(fine.sum (fun i => p i-w i))+k := by
    nlinarith only [hMesh,hGapW]
  have hScaleW := mul_le_mul_of_nonneg_left hMesh' hs
  nlinarith only [hCross,hFine,hScaleW]

theorem mesh_lower_of_reweighted_witness
    (p q w ell : I → ℝ) (fine : Finset I) (a n : ℝ)
    (hp : ∀i,0≤p i) (hq : ∀i,0≤q i) (hw : ∀i,0≤w i) (hwp : ∀i,w i≤p i)
    (hLower : ∀i,a*p i≤q i) (hEll : ∀i,0≤ell i) (hn : 0≤n)
    (hFine : ∀i∈fine,n≤ell i) (hOutside : ∀i∉fine,w i=0) :
    a*n*(∑i,w i)≤∑i,q i*ell i := by
  let w' := reweightedWitness p q w
  have hw' : ∀i,0≤w' i := reweightedWitness_nonnegative p q w hp hq hw
  have hw'q : ∀i,w' i≤q i := reweightedWitness_le_digit p q w hp hq hw hwp
  have hOutside' (i : I) (hi : i∉fine) : w' i=0 := by
    dsimp only [w',reweightedWitness]
    rw [hOutside i hi,mul_zero]
  have hMesh := weighted_mesh_lower_of_fine_mass q w' ell fine n hq hw' hw'q hEll hn hFine hOutside'
  have hMass := reweightedWitness_sum_lower p q w a hp hw hwp hLower
  have hScaled := mul_le_mul_of_nonneg_left hMass hn
  nlinarith only [hMesh,hScaled]

end HarmonicMeasure.WitnessEntropy
