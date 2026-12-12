module

public import PalomarEquilibriumValue
public import PalomarBrownianExitBridge

@[expose] public section

set_option backward.proofsInPublic true


noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace BigOperators
namespace PalomarHarmonic

def upperHD {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) : ENNReal :=
  ⨅ (S : Set X) (_h : MeasurableSet S) (_hfull : μ Sᶜ=0),dimH S
def dimensionSupENNReal (d : ℕ) : ENNReal :=
  ⨆ (U : Set (E d)) (_ho : IsOpen U) (_hc : IsConnected U) (_hp : U≠univ)
    (x : E d) (_hx : x∈U) (_hm : exitLaw d U x≠0),upperHD (exitLaw d U x)
def D (d : ℕ) : ℝ := (dimensionSupENNReal d).toReal

def mu (d : ℕ) (hd : 3≤d) (K : Set (E d)) (hK : IsCompact K) (hcap : capacity d K≠0) :
    ProbabilityMeasure (E d) := (equilibrium d hd K hK hcap).val.map (fun x : K => (x : E d))
def charge (d : ℕ) (hd : 3≤d) (K : Set (E d)) (hK : IsCompact K) (hcap : capacity d K≠0) :
    Measure (E d) := capacity d K • (mu d hd K hK hcap : Measure (E d))
def potential (d : ℕ) (μ : Measure (E d)) (x : E d) : ENNReal :=
  ∫⁻ y,coefficient d*rieszKernel (d-2) x y ∂μ

def heatKernel (d : ℕ) (t : ℝ) (x : E d) : ℝ :=
  (4*Real.pi*t)^(-(d : ℝ)/2)*Real.exp (-‖x‖^2/(4*t))
def heat (d : ℕ) (f : E d→ℝ) (t : ℝ) (x : E d) : ℝ :=
  ∫ y,heatKernel d t (x-y)*f y
def density (d : ℕ) (μ : Measure (E d)) (t : ℝ) (x : E d) : ℝ :=
  ∫ y,heatKernel d t (x-y) ∂μ
def vacancy (d : ℕ) (μ : Measure (E d)) (t : ℝ) : E d→ℝ :=
  heat d (fun x => 1-(potential d μ x).toReal) t
def probabilityVacancy (d : ℕ) (π : Measure (E d)) (t : ℝ) : E d→ℝ :=
  heat d (fun x => (energy d π).toReal-(potential d π x).toReal) t
def H {d : ℕ} (v : E d→ℝ) (x : E d) : E d→L[ℝ] E d := fderiv ℝ (gradient v) x
def traceH {d : ℕ} (v : E d→ℝ) (x : E d) : ℝ := LinearMap.trace ℝ (E d) (H v x).toLinearMap
def W {d : ℕ} (v : E d→ℝ) (x : E d) : ℝ := ‖gradient v x‖^2/v x
def unitGradient {d : ℕ} (g : E d) : E d := ‖g‖⁻¹ • g
def Hnn {d : ℕ} (v : E d→ℝ) (x : E d) : ℝ :=
  inner ℝ (unitGradient (gradient v x)) (H v x (unitGradient (gradient v x)))
def curvature {d : ℕ} (v : E d→ℝ) (x : E d) : ℝ := (Hnn v x-traceH v x)/W v x
def ell (ρ : ℝ) : ℝ := Real.log (1/ρ)
def localLogRatio {d : ℕ} (μ : Measure (E d)) (x : E d) (r : ℝ) : ℝ :=
  Real.log (μ (ball x r)).toReal/Real.log r
def ExactDim {d : ℕ} (μ : Measure (E d)) (s : NNReal) : Prop :=
  μ≠0 ∧ ∀ᵐ x ∂μ,Tendsto (localLogRatio μ x) (𝓝[>] (0 : ℝ)) (𝓝 (s : ℝ))
def Test {d : ℕ} (ψ : E d→ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ∀ x,0≤ψ x ∧ ψ x≤1

/-- Actual compact invariant attractor of finitely many positive homotheties.
Compactness, nonemptiness and invariance completely characterize its fixed set. -/
structure IFS (d : ℕ) where
  card : ℕ
  center : Fin card→E d
  ratio : Fin card→ℝ
  ratio_pos : ∀ i,0<ratio i
  ratio_lt_one : ∀ i,ratio i<1
  K : Set (E d)
  compact : IsCompact K
  nonempty : K.Nonempty
  invariant : K=⋃ i : Fin card,(fun x => center i+ratio i • x) '' K

def affine {d : ℕ} (S : IFS d) (i : Fin S.card) (x : E d) := S.center i+S.ratio i • x
def wordMap {d : ℕ} (S : IFS d) : List (Fin S.card)→E d→E d
  | [],x => x
  | i::w,x => wordMap S w (affine S i x)
def wordRatio {d : ℕ} (S : IFS d) (w : List (Fin S.card)) : ℝ := (w.map S.ratio).prod
def cylinder {d : ℕ} (S : IFS d) (w : List (Fin S.card)) := wordMap S w '' S.K
def Geometry {d : ℕ} (S : IFS d) (R A : ℝ) : Prop :=
  0<R ∧ S.K⊆ball (0 : E d) (R/2) ∧
    (∀ i,affine S i '' closedBall (0 : E d) (A*R)⊆ball 0 R) ∧
    Pairwise (fun i j => Disjoint (affine S i '' closedBall (0 : E d) (A*R))
      (affine S j '' closedBall (0 : E d) (A*R)))
def annulus {d : ℕ} (S : IFS d) := ball (0 : E d) 1 \ ⋃ i,affine S i '' closedBall 0 1

def quadraticCoefficient (m a : ℝ) : ℝ := 1+a+2*a/m
def positiveRoot (m a : ℝ) : ℝ :=
  (Real.sqrt (1+4*quadraticCoefficient m a*a)-1)/(2*quadraticCoefficient m a)
def tau : ℝ := 99/500
def cubicWeight (z : ℝ) : ℝ := if z≤tau then 1 else tau/z
def J0 (t : ℝ) : ℝ := ∫ w in (0 : ℝ)..1,cubicWeight (t*w)
def J1 (t : ℝ) : ℝ := ∫ w in (0 : ℝ)..1,w*cubicWeight (t*w)
def cubic (t p : ℝ) : ℝ :=
  (1+p/2)^2*(1-t+p)*cubicWeight t+p*(2*t-p)/2*(J0 t+p*J1 t/2)
def PiecewiseC1 (G : ℝ→ℝ) : Prop := ∃ pieces : Finset (ℝ×ℝ),
  (∀ I∈pieces,Icc I.1 I.2⊆Icc (0 : ℝ) 2) ∧
  (∀ z∈Icc (0 : ℝ) 2,∃ I∈pieces,z∈Icc I.1 I.2) ∧
  ∀ I∈pieces,ContDiffOn ℝ 1 G (Icc I.1 I.2)
def IsWeight (G : ℝ→ℝ) : Prop :=
  (∀ z∈Icc (0 : ℝ) 2,0≤G z) ∧ (∃ K : NNReal,LipschitzOnWith K G (Icc 0 2)) ∧
    PiecewiseC1 G ∧ MonotoneOn (fun z => z*G z) (Icc 0 2)
def admissible (m : ℕ) (h t : ℝ) : Prop := 0<t ∧ t≤2 ∧ -(m : ℝ)≤h*t
def endpoint (m : ℕ) (G : ℝ→ℝ) (h t : ℝ) : ℝ :=
  (1+h*t/(m : ℝ))^m*(1/t+h-1)*G t+
    h*(1-(1-1/(m : ℝ))*h)*(∫ z in (0 : ℝ)..t,(1+h*z/(m : ℝ))^(m-1)*G z)
def cutoff (ε z : ℝ) : ℝ := max 0 (min 1 ((z-ε)/ε))
def cutoffWeight (G : ℝ→ℝ) (ε z : ℝ) : ℝ := G z*cutoff ε z
def IsMinorant (m : ℕ) (G B : ℝ→ℝ) : Prop := IsWeight G ∧ Continuous B ∧
  (∀ h t,admissible m h t → B h≤endpoint m G h t) ∧
  ∃ C : ℝ,0≤C ∧ (∀ h,|B h|≤C*(1+|h|)) ∧
    ∃ ε0 : ℝ,0<ε0 ∧ ∀ ε : ℝ,0<ε → ε<ε0 → ∀ h t,
      admissible m h t → -C*(1+|h|)≤endpoint m (cutoffWeight G ε) h t
def feasible (m : ℕ) := {u : ℝ | 0≤u ∧ ∃ ν : Measure ℝ,IsProbabilityMeasure ν ∧
  Integrable (fun h : ℝ => h) ν ∧ u/(1+u)≤∫ h : ℝ,h ∂ν ∧
  ∀ G B,IsMinorant m G B → (∫ h,B h ∂ν)≤0}
def scalarValue (m : ℕ) : ℝ := sSup (feasible m)
def obstruction (m : ℕ) : ℝ :=
  (m : ℝ)/(((m : ℝ)-1)*(((m : ℝ)+1)/((m : ℝ)-1))^(m+1)-1)

end PalomarHarmonic
