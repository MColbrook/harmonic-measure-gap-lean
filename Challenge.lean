module

public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true


/-!
# A dimension-independent gap for harmonic measure

Matthew J. Colbrook and Siavash Sadeghi

For each Euclidean dimension `d`, `D d` is the supremum of the upper Hausdorff
dimension of Brownian exit measures over domains and interior poles with nonzero
exit measure. Theorem 1.1 bounds this supremum by `d − 2/3` for `d ≥ 3`,
strictly improving Bishop's conjectured upper bound. Theorem 1.2 gives sharper
bounds in dimension three and in higher dimensions. Theorem 1.3 approximates
a compact nonpolar set by separated self-similar sets while controlling both
capacity and the dimension of the equilibrium measure.

The definitions below use a Brownian kernel on continuous paths and a probability
measure minimising Newtonian energy. Their characterisations are part of this
statement. The companion module `Solution` constructs both objects and proves
the declarations numbered as in the paper.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace BigOperators
namespace PalomarHarmonic

/-- The proved numeral-two instance has a fixed public proof name. -/
theorem standardNatTwoAtLeastTwo : Nat.AtLeastTwo 2 := ⟨le_rfl⟩
attribute [instance 1100] standardNatTwoAtLeastTwo
/-- The ordinary scalar-tower law for extended nonnegative reals. -/
theorem standardENNRealScalarTower :
    @IsScalarTower ENNReal ENNReal ENNReal
      (@Algebra.toSMul ENNReal ENNReal ENNReal.instCommSemiring
        (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring)
        (@Algebra.id ENNReal ENNReal.instCommSemiring))
      (@instSMulOfMul ENNReal
        (@Distrib.toMul ENNReal
          (@instDistribOfSemiring ENNReal
            (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring))))
      (@Algebra.toSMul ENNReal ENNReal ENNReal.instCommSemiring
        (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring)
        (@Algebra.id ENNReal ENNReal.instCommSemiring)) := by
  infer_instance
attribute [instance 20000] standardENNRealScalarTower

/-- Euclidean d-space with its standard norm and Lebesgue measure. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The standard Euclidean measurable space, fixed before other library instances. -/
instance (priority := 1100) euclideanMeasurableSpace (d : ℕ) : MeasurableSpace (E d) := inferInstance
/-- The standard Euclidean Borel proof, with a fixed public name. -/
theorem euclideanBorelSpace (d : ℕ) : BorelSpace (E d) := by infer_instance
attribute [instance 1100] euclideanBorelSpace
/-- Finite dimensionality of Euclidean space, with a fixed public proof name. -/
theorem euclideanFiniteDimensional (d : ℕ) : FiniteDimensional ℝ (E d) := by infer_instance
attribute [instance 1100] euclideanFiniteDimensional

/-- Completeness of finite Euclidean space, with a fixed public proof name. -/
theorem euclideanCompleteSpace (d : ℕ) : CompleteSpace (E d) := by infer_instance
attribute [instance 1100] euclideanCompleteSpace


/-- Continuous paths on nonnegative real time, with uniform convergence on compact time sets. -/
abbrev Path (d : ℕ) := C(NNReal,E d)
/-- The Borel sigma algebra of the continuous path topology. -/
instance (priority := 1100) pathMeasurableSpace (d : ℕ) : MeasurableSpace (Path d) := borel _
/-- Identification of the path sigma algebra with its Borel sigma algebra. -/
instance (priority := 1100) pathBorelSpace (d : ℕ) : BorelSpace (Path d) := ⟨rfl⟩
/-- Centered isotropic Gaussian displacement with covariance t times the identity. -/
def gaussianIncrement (d : ℕ) (t : NNReal) : Measure (E d) :=
  (stdGaussian (E d)).map (fun z => Real.sqrt (t : ℝ) • z)
/-- Probability kernels on continuous paths, starting at each pole, with the full joint independent Gaussian increment laws. -/
def BrownianKernelData (d : ℕ) :=
  {K : Kernel (E d) (Path d) // IsMarkovKernel K ∧
    (∀ x, ∀ᵐ path ∂(K x), path 0 = x) ∧
    ∀ (n : ℕ) (t : Fin (n+1)→NNReal),Monotone t → t 0=0 → ∀ x,
      (K x).map (fun path (i : Fin n) => path (t i.succ)-path (t i.castSucc))=
        Measure.pi (fun i : Fin n => gaussianIncrement d (t i.succ-t i.castSucc))}
/-- Brownian motion with the initial position and joint Gaussian increments specified above. -/
abbrev brownian : (d : ℕ)→BrownianKernelData d := by sorry

/-- The specified Brownian probability law started at a fixed pole. -/
def pathLaw (d : ℕ) (x : E d) : Measure (Path d) := (brownian d).val x
/-- The Brownian path law averaged over the given initial measure. -/
def pathMixture (d : ℕ) (μ : Measure (E d)) : Measure (Path d) := μ.bind (brownian d).val
/-- First time outside U, as an extended nonnegative infimum; infinity means no exit. -/
def firstExit (d : ℕ) (U : Set (E d)) (path : Path d) : ENNReal :=
  sInf {s | ∃ t : NNReal,s=(t : ENNReal) ∧ path t∉U}
/-- Path evaluation at the first exit; used in exit measures only when the time is finite. -/
def exitLocation (d : ℕ) (U : Set (E d)) (path : Path d) : E d :=
  path ((firstExit d U path).toNNReal)
/-- Pushforward of the path law restricted to finite exit, evaluated at that exit. -/
def exitLaw (d : ℕ) (U : Set (E d)) (x : E d) : Measure (E d) :=
  (pathLaw d x).restrict {path | firstExit d U path<⊤} |>.map (exitLocation d U)
/-- Upper Hausdorff dimension of a measure: infimum of dimH over Borel full carriers. -/
def upperHD {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) : ENNReal :=
  ⨅ (S : Set X) (_h : MeasurableSet S) (_hfull : μ Sᶜ=0),dimH S
/-- Supremum over all proper connected open domains, interior poles, and nonzero exit laws. -/
def dimensionSupENNReal (d : ℕ) : ENNReal :=
  ⨆ (U : Set (E d)) (_ho : IsOpen U) (_hc : IsConnected U) (_hp : U≠univ)
    (x : E d) (_hx : x∈U) (_hm : exitLaw d U x≠0),upperHD (exitLaw d U x)
/-- The real-valued harmonic-measure dimension supremum D_d. -/
def D (d : ℕ) : ℝ := (dimensionSupENNReal d).toReal

/-- Newtonian factor 1/((d-2)*d*volume(unit ball)), used for d at least three. -/
def coefficient (d : ℕ) : ENNReal :=
  ((((d-2 : ℕ) : ENNReal)*(d : ENNReal)*volume (ball (0 : E d) 1)))⁻¹
/-- Inverse q-th power of distance, retaining the infinite diagonal when q is positive. -/
def rieszKernel {X : Type*} [MetricSpace X] (q : ℕ) (x y : X) : ENNReal :=
  (edist x y^q)⁻¹
/-- The actual product-measure integral of c times the singular Riesz kernel. -/
def weightedEnergy {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (c : ENNReal) (q : ℕ) (μ : Measure X) : ENNReal :=
  ∫⁻ z : X×X,c*rieszKernel q z.1 z.2 ∂(μ.prod μ)
/-- Reciprocal infimum of Newtonian energy over all probability measures on the actual set. -/
def capacity (d : ℕ) (K : Set (E d)) : ENNReal :=
  (⨅ π : ProbabilityMeasure K,weightedEnergy (coefficient d) (d-2) (π : Measure K))⁻¹
/-- Newtonian product energy in ambient Euclidean space. -/
def energy (d : ℕ) (μ : Measure (E d)) : ENNReal := weightedEnergy (coefficient d) (d-2) μ
/-- A probability on K with reciprocal-capacity energy, minimal among every probability on K. -/
def EquilibriumData (d : ℕ) (K : Set (E d)) :=
  {π : ProbabilityMeasure K //
    weightedEnergy (coefficient d) (d-2) (π : Measure K)=(capacity d K)⁻¹ ∧
    ∀ ν : ProbabilityMeasure K,weightedEnergy (coefficient d) (d-2) (π : Measure K)≤
      weightedEnergy (coefficient d) (d-2) (ν : Measure K)}
/-- The equilibrium probability of a compact set of positive capacity.
It minimises Newtonian energy among probability measures on the set. -/
abbrev equilibrium : (d : ℕ)→(hd : 3≤d)→(K : Set (E d))→IsCompact K→capacity d K≠0→
    EquilibriumData d K := by sorry

/-- The minimizing probability pushed from K into ambient Euclidean space. -/
def mu (d : ℕ) (hd : 3≤d) (K : Set (E d)) (hK : IsCompact K) (hcap : capacity d K≠0) :
    ProbabilityMeasure (E d) := (equilibrium d hd K hK hcap).val.map (fun x : K => (x : E d))
/-- Capacitary charge: capacity times the normalized equilibrium probability. -/
def charge (d : ℕ) (hd : 3≤d) (K : Set (E d)) (hK : IsCompact K) (hcap : capacity d K≠0) :
    Measure (E d) := capacity d K • (mu d hd K hK hcap : Measure (E d))
/-- The actual Newtonian kernel integral against the given measure. -/
def potential (d : ℕ) (μ : Measure (E d)) (x : E d) : ENNReal :=
  ∫⁻ y,coefficient d*rieszKernel (d-2) x y ∂μ

/-- Gaussian kernel for the heat equation with time t and covariance 2t times the identity. -/
def heatKernel (d : ℕ) (t : ℝ) (x : E d) : ℝ :=
  (4*Real.pi*t)^(-(d : ℝ)/2)*Real.exp (-‖x‖^2/(4*t))
/-- Lebesgue convolution with the heat kernel, used at positive times. -/
def heat (d : ℕ) (f : E d→ℝ) (t : ℝ) (x : E d) : ℝ :=
  ∫ y,heatKernel d t (x-y)*f y
/-- Heat convolution of a measure, used at positive times. -/
def density (d : ℕ) (μ : Measure (E d)) (t : ℝ) (x : E d) : ℝ :=
  ∫ y,heatKernel d t (x-y) ∂μ
/-- Heat evolution of the capacitary vacancy 1 minus the Newtonian potential. -/
def vacancy (d : ℕ) (μ : Measure (E d)) (t : ℝ) : E d→ℝ :=
  heat d (fun x => 1-(potential d μ x).toReal) t
/-- Heat evolution of I(mu) minus the potential, with the paper's mass-one normalization. -/
def probabilityVacancy (d : ℕ) (π : Measure (E d)) (t : ℝ) : E d→ℝ :=
  heat d (fun x => (energy d π).toReal-(potential d π x).toReal) t
/-- Actual Frechet derivative of the gradient, regarded as the Hessian operator. -/
def H {d : ℕ} (v : E d→ℝ) (x : E d) : E d→L[ℝ] E d := fderiv ℝ (gradient v) x
/-- Trace of the actual Hessian operator. -/
def traceH {d : ℕ} (v : E d→ℝ) (x : E d) : ℝ := LinearMap.trace ℝ (E d) (H v x).toLinearMap
/-- The energy weight: squared gradient norm divided by v. -/
def W {d : ℕ} (v : E d→ℝ) (x : E d) : ℝ := ‖gradient v x‖^2/v x
/-- Unit vector in the gradient direction; zero when the gradient is zero. -/
def unitGradient {d : ℕ} (g : E d) : E d := ‖g‖⁻¹ • g
/-- Hessian component in the unit gradient direction. -/
def Hnn {d : ℕ} (v : E d→ℝ) (x : E d) : ℝ :=
  inner ℝ (unitGradient (gradient v x)) (H v x (unitGradient (gradient v x)))
/-- The normalized curvature parameter (Hnn minus the Hessian trace) divided by W. -/
def curvature {d : ℕ} (v : E d→ℝ) (x : E d) : ℝ := (Hnn v x-traceH v x)/W v x
/-- The logarithmic small-scale factor log(1/rho). -/
def ell (ρ : ℝ) : ℝ := Real.log (1/ρ)
/-- Logarithm of ball mass divided by logarithm of radius. -/
def localLogRatio {d : ℕ} (μ : Measure (E d)) (x : E d) (r : ℝ) : ℝ :=
  Real.log (μ (ball x r)).toReal/Real.log r
/-- A nonzero measure with almost-everywhere local logarithmic dimension s. -/
def ExactDim {d : ℕ} (μ : Measure (E d)) (s : NNReal) : Prop :=
  μ≠0 ∧ ∀ᵐ x ∂μ,Tendsto (localLogRatio μ x) (𝓝[>] (0 : ℝ)) (𝓝 (s : ℝ))
/-- A smooth compactly supported test function taking values in [0,1]. -/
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

/-- One of the stated positive contracting homotheties x maps to center plus ratio times x. -/
def affine {d : ℕ} (S : IFS d) (i : Fin S.card) (x : E d) := S.center i+S.ratio i • x
/-- Reversed-prefix composition: the last list entry is outermost. -/
def wordMap {d : ℕ} (S : IFS d) : List (Fin S.card)→E d→E d
  | [],x => x
  | i::w,x => wordMap S w (affine S i x)
/-- Product of the contraction ratios along a finite word. -/
def wordRatio {d : ℕ} (S : IFS d) (w : List (Fin S.card)) : ℝ := (w.map S.ratio).prod
/-- Actual image of the invariant set under a finite word map. -/
def cylinder {d : ℕ} (S : IFS d) (w : List (Fin S.card)) := wordMap S w '' S.K
/-- Positive common radius, open half-ball containment, and disjoint closed A-ball images inside the open parent ball. -/
def Geometry {d : ℕ} (S : IFS d) (R A : ℝ) : Prop :=
  0<R ∧ S.K⊆ball (0 : E d) (R/2) ∧
    (∀ i,affine S i '' closedBall (0 : E d) (A*R)⊆ball 0 R) ∧
    Pairwise (fun i j => Disjoint (affine S i '' closedBall (0 : E d) (A*R))
      (affine S j '' closedBall (0 : E d) (A*R)))
/-- The source open unit ball with all closed first-generation unit-ball images removed. -/
def annulus {d : ℕ} (S : IFS d) := ball (0 : E d) 1 \ ⋃ i,affine S i '' closedBall 0 1

/-- The coefficient 1+a+2a/m in the finite-dimensional root bound. -/
def quadraticCoefficient (m a : ℝ) : ℝ := 1+a+2*a/m
/-- The displayed positive-root formula; its domain and root properties are proved in Theorem 1.2. -/
def positiveRoot (m a : ℝ) : ℝ :=
  (Real.sqrt (1+4*quadraticCoefficient m a*a)-1)/(2*quadraticCoefficient m a)
/-- The exact cubic-weight breakpoint 99/500. -/
def tau : ℝ := 99/500
/-- The paper's weight: one up to tau, and tau divided by z afterwards. -/
def cubicWeight (z : ℝ) : ℝ := if z≤tau then 1 else tau/z
/-- The actual zeroth integral moment of the rescaled cubic weight. -/
def J0 (t : ℝ) : ℝ := ∫ w in (0 : ℝ)..1,cubicWeight (t*w)
/-- The actual first integral moment of the rescaled cubic weight. -/
def J1 (t : ℝ) : ℝ := ∫ w in (0 : ℝ)..1,w*cubicWeight (t*w)
/-- The full cubic expression with the literal integral moments, including its value at t=0. -/
def cubic (t p : ℝ) : ℝ :=
  (1+p/2)^2*(1-t+p)*cubicWeight t+p*(2*t-p)/2*(J0 t+p*J1 t/2)
/-- C1 regularity on finitely many closed intervals covering [0,2]. -/
def PiecewiseC1 (G : ℝ→ℝ) : Prop := ∃ pieces : Finset (ℝ×ℝ),
  (∀ I∈pieces,Icc I.1 I.2⊆Icc (0 : ℝ) 2) ∧
  (∀ z∈Icc (0 : ℝ) 2,∃ I∈pieces,z∈Icc I.1 I.2) ∧
  ∀ I∈pieces,ContDiffOn ℝ 1 G (Icc I.1 I.2)
/-- Nonnegative Lipschitz piecewise-C1 weight with nondecreasing z times G(z). -/
def IsWeight (G : ℝ→ℝ) : Prop :=
  (∀ z∈Icc (0 : ℝ) 2,0≤G z) ∧ (∃ K : NNReal,LipschitzOnWith K G (Icc 0 2)) ∧
    PiecewiseC1 G ∧ MonotoneOn (fun z => z*G z) (Icc 0 2)
/-- The endpoint domain 0<t<=2 and h*t>=-m. -/
def admissible (m : ℕ) (h t : ℝ) : Prop := 0<t ∧ t≤2 ∧ -(m : ℝ)≤h*t
/-- The paper's endpoint functional for a weight and curvature/opening parameters. -/
def endpoint (m : ℕ) (G : ℝ→ℝ) (h t : ℝ) : ℝ :=
  (1+h*t/(m : ℝ))^m*(1/t+h-1)*G t+
    h*(1-(1-1/(m : ℝ))*h)*(∫ z in (0 : ℝ)..t,(1+h*z/(m : ℝ))^(m-1)*G z)
/-- The linear cutoff from zero at epsilon to one at twice epsilon. -/
def cutoff (ε z : ℝ) : ℝ := max 0 (min 1 ((z-ε)/ε))
/-- The weight multiplied by the small-opening cutoff. -/
def cutoffWeight (G : ℝ→ℝ) (ε z : ℝ) : ℝ := G z*cutoff ε z
/-- A continuous endpoint minorant with global linear growth and one uniform small-cutoff lower bound. -/
def IsMinorant (m : ℕ) (G B : ℝ→ℝ) : Prop := IsWeight G ∧ Continuous B ∧
  (∀ h t,admissible m h t → B h≤endpoint m G h t) ∧
  ∃ C : ℝ,0≤C ∧ (∀ h,|B h|≤C*(1+|h|)) ∧
    ∃ ε0 : ℝ,0<ε0 ∧ ∀ ε : ℝ,0<ε → ε<ε0 → ∀ h t,
      admissible m h t → -C*(1+|h|)≤endpoint m (cutoffWeight G ε) h t
/-- Nonnegative scalar parameters with a genuine probability law satisfying the mean and all minorant constraints. -/
def feasible (m : ℕ) := {u : ℝ | 0≤u ∧ ∃ ν : Measure ℝ,IsProbabilityMeasure ν ∧
  Integrable (fun h : ℝ => h) ν ∧ u/(1+u)≤∫ h : ℝ,h ∂ν ∧
  ∀ G B,IsMinorant m G B → (∫ h,B h ∂ν)≤0}
/-- The scalar relaxation E_m: supremum of its actual feasible parameter set. -/
def scalarValue (m : ℕ) : ℝ := sSup (feasible m)
/-- The exact finite-dimensional two-point-law lower bound from Theorem 6.3. -/
def obstruction (m : ℕ) : ℝ :=
  (m : ℝ)/(((m : ℝ)-1)*(((m : ℝ)+1)/((m : ℝ)-1))^(m+1)-1)


/-- Ordinary uniform surface law, from the actual Haar-to-sphere measure. -/
def sphereLaw (d : ℕ) (R : ℝ) : Measure (E d) :=
  (((volume : Measure (E d)).toSphere) univ)⁻¹ •
    (((volume : Measure (E d)).toSphere).map
      (fun z : sphere (0 : E d) 1 =>  R • (z : E d)))
/-- Finite first hit of K with landing point in B, for the same continuous path. -/
def hitEvent (d : ℕ) (K B : Set (E d)) : Set (Path d) :=
  {path | firstExit d Kᶜ path  <  ⊤ ∧ exitLocation d Kᶜ path ∈ B}
/-- The actual capacitary charge as a finite measure with its weak topology. -/
def finiteCharge (d : ℕ) (hd : 3 ≤ d) (K : Set (E d)) (hK : IsCompact K)
    (hcap : capacity d K ≠ 0) : FiniteMeasure (E d) :=
  (capacity d K).toNNReal • (mu d hd K hK hcap).toFiniteMeasure
/-- Output data: one common ball, actual IFSs, capacities, weak laws/charges, energy, exact dimensions and both lower limits. -/
structure ApproximationData (d : ℕ) (hd : 3 ≤ d) (K : Set (E d)) (hK : IsCompact K)
    (hcap : capacity d K ≠ 0) (A : ℕ→ℝ) where
  radius : ℝ
  radius_pos : 0 < radius
  system : ℕ→IFS d
  two_geometry : ∀ j, Geometry (system j) radius 2
  prescribed_geometry : ∀ j, Geometry (system j) radius (A j)
  nonpolar : ∀ j, capacity d (system j).K ≠ 0
  capacity_limit : Tendsto (fun j =>  capacity d (system j).K) atTop (𝓝 (capacity d K))
  probability_limit : Tendsto (fun j =>  mu d hd (system j).K (system j).compact (nonpolar j))
    atTop (𝓝 (mu d hd K hK hcap))
  charge_limit : Tendsto (fun j =>  finiteCharge d hd (system j).K (system j).compact (nonpolar j))
    atTop (𝓝 (finiteCharge d hd K hK hcap))
  energy_limit : Tendsto (fun j =>  energy d (mu d hd (system j).K (system j).compact (nonpolar j)))
    atTop (𝓝 (energy d (mu d hd K hK hcap)))
  dimension : ℕ→NNReal
  exact : ∀ j, ExactDim (mu d hd (system j).K (system j).compact (nonpolar j) : Measure (E d)) (dimension j) ∧
    upperHD (mu d hd (system j).K (system j).compact (nonpolar j) : Measure (E d))=(dimension j : ENNReal)
  real_liminf : (upperHD (mu d hd K hK hcap : Measure (E d))).toReal ≤ liminf (fun j =>  (dimension j : ℝ)) atTop
  ennreal_liminf : upperHD (mu d hd K hK hcap : Measure (E d)) ≤ liminf (fun j =>  (dimension j : ENNReal)) atTop
/-- Dimensions of the actual nonpolar exact-dimensional equilibrium laws in the full separated-IFS class. -/
def selfSimilarValues (d : ℕ) (hd : 3 ≤ d) (A : ℝ) : Set ENNReal :=
  {u | ∃ (S : IFS d) (R : ℝ), Geometry S R A ∧ ∃ hcap : capacity d S.K ≠ 0,
    ∃ s : NNReal, ExactDim (mu d hd S.K S.compact hcap : Measure (E d)) s ∧
      u=upperHD (mu d hd S.K S.compact hcap : Measure (E d))}
/-- Real mass of an actual word cylinder. -/
def wordMass {d : ℕ} (S : IFS d) (μ : Measure (E d)) (w : List (Fin S.card)) : ℝ :=
  (μ (cylinder S w)).toReal
/-- Heat evolution of the word-rescaled mass-one initial vacancy. -/
def wordHeat {d : ℕ} (S : IFS d) (μ : Measure (E d))
    (w : List (Fin S.card)) (t : ℝ) : E d→ℝ :=
  heat d (fun x =>  (wordRatio S w)^(d-2)/wordMass S μ w *
    ((energy d μ).toReal-(potential d μ (wordMap S w x)).toReal)) t
/-- Union of the source open word annuli satisfying the word-gradient threshold and scale condition. -/
def goodRegion {d : ℕ} (S : IFS d) (μ : Measure (E d)) (ρ β : ℝ) : Set (E d) :=
  ⋃ w : List (Fin S.card), ⋃ (_h : ρ < wordRatio S w), wordMap S w ''
    (annulus S ∩ {y | β ≤ ‖gradient (wordHeat S μ w (ρ^2/(wordRatio S w)^2)) y‖})
/-- The logarithmically normalized W plus Hessian energy outside the literal good region. -/
def badEnergyRatio {d : ℕ} (S : IFS d) (μ : Measure (E d)) (ψ : E d→ℝ) (β ρ : ℝ) :=
  (∫ x in (goodRegion S μ ρ β)ᶜ,
    ψ x*(W (probabilityVacancy d μ (ρ^2)) x+‖H (probabilityVacancy d μ (ρ^2)) x‖))/ell ρ
/-- Positive internally tangent ball on which v has its maximum at x. -/
def ContactRadius {d : ℕ} (v : E d→ℝ) (x : E d) (r : ℝ) : Prop :=
  0 < r ∧ x∈closedBall (x-r • unitGradient (gradient v x)) r ∧
    IsMaxOn v (closedBall (x-r • unitGradient (gradient v x)) r) x

/-! Section7's construction data retain actual radius/energy certificates and
maximal separated nets. No Brownian crossing or matching estimate is an input. -/
/-- The exact dyadic radius 2 to the power minus n. -/
def dyadicRadius (n : ℕ) : ℝ := (1/2 : ℝ)^n
theorem dyadicRadius_pos (n : ℕ) : 0 < dyadicRadius n := by unfold dyadicRadius; positivity
/-- The exact coarse radius 2 to the power minus the real square root of n. -/
def coarseMesh (n : ℕ) : NNReal :=
  ⟨(2 : ℝ)^(-Real.sqrt (n : ℝ)),Real.rpow_nonneg (by norm_num) _⟩
/-- The dyadically normalized capacity of K intersected with the specified closed ball. -/
def normalizedCapacityTerm (d : ℕ) (K : Set (E d)) (x : E d) (a : ℝ) (j : ℕ) :=
  (2 : ENNReal)^((d-2)*j)*capacity d (K∩closedBall x (a*dyadicRadius j))
/-- The dimensional bound on a normalized unit-radius capacity summand. -/
def capacityWeightBound (d : ℕ) : ℝ :=
  ((coefficient d)⁻¹*(2 : ENNReal)^(d-2)).toReal
/-- The source number of radius triples: floor of n to the power one tenth. -/
def bufferCount (n : ℕ) : ℕ := ⌊(n : ℝ)^(1/10 : ℝ)⌋₊
/-- The retained capacity threshold w_n=c*n/(10*J*N*(log base two n)^3). -/
def bufferWeight (c : ℝ) (J n : ℕ) : ℝ :=
  c*(n : ℝ)/(10*(J : ℝ)*(bufferCount n : ℝ)*(Real.log (n : ℝ)/Real.log 2)^3)
/-- First dyadic level of a band, corresponding to its largest radius. -/
def bandStart {J : ℕ} (n b : ℕ) (i : Fin J) := n+i.val*b
/-- Last clipped dyadic level of a band, corresponding to its smallest radius. -/
def bandLast {J : ℕ} (n M b : ℕ) (i : Fin J) := min M (n+(i.val+1)*b-1)
/-- Largest radius b_l in a band, used in the matching distance. -/
def bandOuterRadius {J : ℕ} (n b : ℕ) (i : Fin J) := dyadicRadius (bandStart n b i)
/-- The actual finite interval of dyadic levels in the band. -/
def bandLevels {J : ℕ} (n M b : ℕ) (i : Fin J) := Finset.Icc (bandStart n b i) (bandLast n M b i)
/-- Smallest band radius h_l as a nonnegative real mesh size. -/
def bandMesh {J : ℕ} (n M b : ℕ) (i : Fin J) : NNReal := ⟨dyadicRadius (bandLast n M b i),(dyadicRadius_pos _).le⟩
/-- The chosen radius sequence extended past its last index by the last radius. -/
def clippedRadius (N : ℕ) (r : Fin (3*N+1)→ℝ) (a : ℕ) : ℝ :=
  r ⟨min a (3*N),Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
/-- Union of the chosen open balls centered at every point of the class. -/
def ballUnion {d : ℕ} (Z : Set (E d)) (r : Z→ℕ→ℝ) (a : ℕ) :=
  ⋃ z : Z,ball (z : E d) (r z a)
/-- Actual dyadic offsets, capacity intervals, radius gaps and a thin triple; no hitting estimate is assumed. -/
structure RadiusCertificate (d : ℕ) (σ : Measure (E d)) (K Z : Set (E d))
    (p L N : ℕ) (w : ℝ) where
  offset : Z→Fin (3*N+1)→ℕ
  offset_le : ∀ z i,offset z i ≤ L
  offset_strict : ∀ z,StrictMono (offset z)
  radius_strict : ∀ z,StrictMono (fun i =>  dyadicRadius (p+L-offset z i))
  radius_bounds : ∀ z i,0 < dyadicRadius (p+L-offset z i) ∧
    dyadicRadius (p+L) ≤ dyadicRadius (p+L-offset z i) ∧ dyadicRadius (p+L-offset z i) ≤ dyadicRadius p
  radius_gap : ∀ z i j,i  <  j → (2 : ℝ)^(w/capacityWeightBound d)*
    dyadicRadius (p+L-offset z i) ≤ dyadicRadius (p+L-offset z j)
  capacity_interval : ∀ z i j,i  <  j → ENNReal.ofReal w ≤ 
    ∑ r∈Finset.Icc (p+L-offset z j) (p+L-offset z i),normalizedCapacityTerm d K z 1 r
  triple : ℕ
  triple_lt : triple+2 < 3*N
  annulus_mass : σ (ballUnion Z (fun z =>  clippedRadius N
    (fun i =>  dyadicRadius (p+L-offset z i))) (triple+2)\
    ballUnion Z (fun z =>  clippedRadius N (fun i =>  dyadicRadius (p+L-offset z i))) triple) ≤ 
      ENNReal.ofReal (2/(N : ℝ))
/-- The literal chosen dyadic radius sequence. -/
def RadiusCertificate.radius {d p L N} {σ : Measure (E d)} {K Z} {w}
    (C : RadiusCertificate d σ K Z p L N w) (z : Z) :=
  clippedRadius N (fun i =>  dyadicRadius (p+L-C.offset z i))
/-- The innermost open union U_l in the chosen triple. -/
def RadiusCertificate.inner {d p L N} {σ : Measure (E d)} {K Z} {w}
    (C : RadiusCertificate d σ K Z p L N w) := ballUnion Z C.radius C.triple
/-- The middle open union V_l in the chosen triple. -/
def RadiusCertificate.middle {d p L N} {σ : Measure (E d)} {K Z} {w}
    (C : RadiusCertificate d σ K Z p L N w) := ballUnion Z C.radius (C.triple+1)
/-- The outermost open union W_l in the chosen triple. -/
def RadiusCertificate.outer {d p L N} {σ : Measure (E d)} {K Z} {w}
    (C : RadiusCertificate d σ K Z p L N w) := ballUnion Z C.radius (C.triple+2)
/-- Partition into first qualifying capacity bands with genuine radius certificates. -/
structure PhysicalCertificate (d : ℕ) (σ : Measure (E d)) (K G : Set (E d))
    (n M b J N : ℕ) (w : ℝ) where
  classes : Fin J→Set (E d)
  measurable_subset : ∀ i,MeasurableSet (classes i) ∧ classes i⊆G
  disjoint : Pairwise (fun i j =>  Disjoint (classes i) (classes j))
  union_eq : (⋃ i,classes i)=G
  threshold : ∀ i x,x∈classes i → ENNReal.ofReal (10*(N : ℝ)*w) ≤ 
    ∑ j∈bandLevels n M b i,normalizedCapacityTerm d K x 1 j
  earlier : ∀ i x,x∈classes i → ∀ k : Fin J,k  <  i →
    (∑ j∈bandLevels n M b k,normalizedCapacityTerm d K x 1 j) < ENNReal.ofReal (10*(N : ℝ)*w)
  nonempty_order : ∀ i,(classes i).Nonempty → bandStart n b i ≤ bandLast n M b i
  radii : ∀ i,RadiusCertificate d σ K (classes i) (bandStart n b i)
    (bandLast n M b i-bandStart n b i) N w
/-- The inner union for each band. -/
def PhysicalCertificate.inner {d n M b J N} {σ : Measure (E d)} {K G} {w}
    (C : PhysicalCertificate d σ K G n M b J N w) (i : Fin J) := (C.radii i).inner
/-- The middle union for each band. -/
def PhysicalCertificate.middle {d n M b J N} {σ : Measure (E d)} {K G} {w}
    (C : PhysicalCertificate d σ K G n M b J N w) (i : Fin J) := (C.radii i).middle
/-- The outer union for each band. -/
def PhysicalCertificate.outer {d n M b J N} {σ : Measure (E d)} {K G} {w}
    (C : PhysicalCertificate d σ K G n M b J N w) (i : Fin J) := (C.radii i).outer
/-- Retained source set inside some inner union and outside every outer-minus-inner buffer. -/
def bufferTrim {d : ℕ} (J : ℕ) (F : Set (E d)) (U W : Fin J→Set (E d)) :=
  (F∩⋃ i,U i)\⋃ i,W i\U i
/-- Band/radius construction and retained-mass context; contains no crossing or matching conclusion. -/
structure CertifiedSequence (d : ℕ) (σ : Measure (E d)) (K F : Set (E d))
    (c : ℝ) (G : ℕ→Set (E d)) (C0 : ℕ) (η : ℝ) where
  bands : ℕ
  bands_pos : 0 < bands
  bandwidth : ℕ→ℕ
  bands_bound : (bands : ℝ) ≤ ((C0 : ℝ)+1)/η+2
  bandwidth_bound : ∀ n,0 < bandwidth n ∧ (bandwidth n : ℝ) ≤ η*(n : ℝ)+2
  bands_cover : ∀ n : ℕ,0 < n → C0*n < n+bands*bandwidth n
  shift : ℕ
  stage : ∀ j,PhysicalCertificate d σ K (G (j+shift)) (j+shift) (C0*(j+shift))
    (bandwidth (j+shift)) bands (bufferCount (j+shift)) (bufferWeight c bands (j+shift))
  admissible : ∀ j,2 ≤ j+shift ∧ 0 < bufferCount (j+shift) ∧ capacityWeightBound d ≤ bufferWeight c bands (j+shift)
  trim_measurable : ∀ j,MeasurableSet (bufferTrim bands F (stage j).inner (stage j).outer)
  trim_mass_bound : ∀ j,σ (F\bufferTrim bands F (stage j).inner (stage j).outer) ≤ 
    σ (F\G (j+shift))+ENNReal.ofReal (2*(bands : ℝ)/(bufferCount (j+shift) : ℝ))
  missing_tendsto_zero : Tendsto (fun j =>  σ (F\bufferTrim bands F (stage j).inner (stage j).outer)) atTop (𝓝 0)
/-- Extend a finite band family by empty sets. -/
def extendSets {d J} (V : Fin J→Set (E d)) (n : ℕ) := if hn : n < J then V ⟨n,hn⟩ else ∅
/-- Extend a finite mesh family by unit mesh values. -/
def extendMesh {J} (h : Fin J→NNReal) (n : ℕ) := if hn : n < J then h ⟨n,hn⟩ else 1
/-- Actual maximal separated nets, after deleting earlier bands and their closed three-mesh neighborhoods. -/
def fineSites {d : ℕ} (K : Set (E d)) (V : ℕ→Set (E d)) (h : ℕ→NNReal) (n : ℕ) : Set (E d) :=
  Metric.maximalSeparatedSet (h n) ((K∩V n)\(⋃ j : Fin n,V j ∪
    ⋃ z∈fineSites K V h j,closedBall z (3*(h j : ℝ))))
termination_by n
/-- An actual maximal separated net in K at distance at least delta from F. -/
def coarseSites {d : ℕ} (K F : Set (E d)) (δ : ℝ) (k : NNReal) :=
  Metric.maximalSeparatedSet k (K∩{x | δ ≤ Metric.infDist x F})
/-- The actual fine centers in a band, using its smallest-radius mesh. -/
def PhysicalCertificate.fine {d n M b J N} {σ : Measure (E d)} {K G} {w}
    (C : PhysicalCertificate d σ K G n M b J N w) (i : Fin J) :=
  fineSites K (extendSets C.middle) (extendMesh (J:=J) (bandMesh n M b)) i.val
/-- Union of the actual fine homothetic pieces with ratio mesh/L. -/
def PhysicalCertificate.fineUnion {d n M b J N} {σ : Measure (E d)} {K G} {w}
    (C : PhysicalCertificate d σ K G n M b J N w) (L : NNReal) (T : Set (E d)) :=
  ⋃ i : Fin J,⋃ z∈C.fine i,(fun x =>  z+((bandMesh n M b i/L : NNReal) : ℝ) • x) '' T
/-- Union of all fine and coarse homothetic pieces of the proposed invariant set. -/
def PhysicalCertificate.pieceUnion {d n M b J N} {σ : Measure (E d)} {K G} {w}
    (C : PhysicalCertificate d σ K G n M b J N w) (F : Set (E d)) (δ : ℝ) (L : NNReal) (T : Set (E d)) :=
  C.fineUnion L T ∪ ⋃ z∈coarseSites K F δ (coarseMesh n),
    (fun x =>  z+((coarseMesh n/L : NNReal) : ℝ) • x) '' T
/-- Both finite hits on the same path, with retained source landing and fine-piece center within 3*b_l. -/
def PhysicalCertificate.matchingEvent {d n M b J N} {σ : Measure (E d)} {K G} {w}
    (C : PhysicalCertificate d σ K G n M b J N w) (F : Set (E d)) (L : NNReal)
    (T : Set (E d)) : Set (Path d) :=
  {path | firstExit d Kᶜ path < ⊤ ∧ exitLocation d Kᶜ path∈bufferTrim J F C.inner C.outer ∧
    firstExit d Tᶜ path < ⊤ ∧ ∃ (i : Fin J) (z : E d),z∈C.fine i ∧
      exitLocation d Tᶜ path∈(fun x =>  z+((bandMesh n M b i/L : NNReal) : ℝ) • x) '' T ∧
      dist (exitLocation d Kᶜ path) z ≤ 3*bandOuterRadius n b i}


/-- Theorem 1.1. The dimension gap for harmonic measure is at least two thirds in every dimension at least three. -/
theorem theorem_1_1 (d : ℕ) (hd : 3 ≤ d) : D d ≤ (d : ℝ)-2/3 := by sorry
/-- Theorem 1.2. The supremum is less than 102/49 in dimension three and less than d − 1 + exp(−2) in dimensions d ≥ 4. The positive root gives the finite-dimensional refinement. -/
theorem theorem_1_2 : D 3 < 102/49 ∧ ∀ d : ℕ,4 ≤ d →
  let m := (d-1 : ℕ); let a := Real.exp (-2); let t := positiveRoot (m : ℝ) a
  D d < (d : ℝ)-1+a ∧ 0 < t ∧ t < 1 ∧ quadraticCoefficient (m : ℝ) a*t^2+t-a=0 ∧
    D d ≤ (d : ℝ)-2+(1-t)⁻¹ := by sorry
/-- Theorem 1.3. A compact nonpolar set admits separated self-similar approximations in a common ball, with convergence of capacities and equilibrium measures and a lower bound on the limiting dimensions. -/
theorem theorem_1_3 (d : ℕ) (hd : 3 ≤ d) (K : Set (E d)) (hK : IsCompact K)
    (hcap : capacity d K ≠ 0) (A : ℕ→ℝ) (hA : ∀ j,2 ≤ A j) :
    Nonempty (ApproximationData d hd K hK hcap A) := by sorry
/-- Theorem 1.3, first supremum identity. Separated self-similar sets with exact-dimensional equilibrium measure suffice to compute the dimension supremum. -/
theorem theorem_1_3_sup_two (d : ℕ) (hd : 3 ≤ d) :
  dimensionSupENNReal d=sSup (selfSimilarValues d hd 2) ∧
    D d=(sSup (selfSimilarValues d hd 2)).toReal := by sorry
/-- Theorem 1.3, second supremum identity. The same supremum is obtained with any prescribed separation factor A ≥ 2. -/
theorem theorem_1_3_sup_any (d : ℕ) (hd : 3 ≤ d) (A : ℝ) (hA : 2 ≤ A) :
  dimensionSupENNReal d=sSup (selfSimilarValues d hd A) ∧
    D d=(sSup (selfSimilarValues d hd A)).toReal := by sorry
/-- Lemma 2.1. An upper dimension bound for equilibrium measures on all compact nonpolar sets gives the same bound for harmonic measure on domains. -/
theorem lemma_2_1 (d : ℕ) (hd : 3 ≤ d) (a : ℝ)
    (h : ∀ (K : Set (E d)) (hK : IsCompact K) (hcap : capacity d K ≠ 0),
      (upperHD (mu d hd K hK hcap : Measure (E d))).toReal ≤ a) : D d ≤ a := by sorry
/-- Lemma 2.2. Local growth of the capacitary measure gives two lower bounds for the regularised vacancy and an upper bound for the entropy of its Laplacian. -/
theorem lemma_2_2 (d : ℕ) (hd : 3 ≤ d) (K : Set (E d)) (hK : IsCompact K)
    (hcap : capacity d K ≠ 0) :
  let μ := charge d hd K hK hcap
  ∀ (F : Set (E d)), IsCompact F → F⊆K → 0 < μ F → ∀ s : ℝ,(d : ℝ)-1 < s → s < (d : ℝ) →
  (∀ y∈F,potential d μ y=1) →
  (∀ y∈F,∃ C r : ℝ,0 ≤ C ∧ 0 < r ∧ ∀ a : ℝ,0 < a → a < r → μ (ball y a) ≤ ENNReal.ofReal (C*a^s)) →
  ∀ ψ : E d→ℝ, Test ψ → (∀ y∈F,∀ᶠ x in 𝓝 y,ψ x=1) →
  ∀ (U : Set (E d)) (ε : ℝ), tsupport ψ⊆U → (μ (closure U\F)).toReal ≤ ε →
  ∀ η : ℝ,0 < η → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
    (s-(d : ℝ)+2)*(μ F).toReal-η ≤ (∫ x,ψ x*W (vacancy d μ (ρ^2)) x)/ell ρ ∧
    (s-(d : ℝ)+1)*(μ F).toReal-ε-η ≤ (∫ x,ψ x*Hnn (vacancy d μ (ρ^2)) x)/ell ρ ∧
    (∫ x,ψ x*density d μ (ρ^2) x*Real.log (density d μ (ρ^2) x))/ell ρ ≤ 
      ((d : ℝ)-s)*(μ F).toReal+(d : ℝ)*ε+η := by sorry
/-- Lemma 3.1. A localised gradient integral is bounded by the entropy of the regularised density up to an error of order smaller than log(1/ρ). -/
theorem lemma_3_1 (d : ℕ) (hd : 3 ≤ d) (K : Set (E d)) (hK : IsCompact K)
    (hcap : capacity d K ≠ 0) (ψ : E d→ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hcψ : HasCompactSupport ψ) (hψn : ∀ x,0 ≤ ψ x) :
  let μ := charge d hd K hK hcap
  ∃ R : ℝ→ℝ, Tendsto (fun ρ =>  R ρ/ell ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    ∀ ρ : ℝ,0 < ρ → 0 ≤ R ρ ∧
      (1/2 : ℝ)*(∫ x,ψ x*W (vacancy d μ (ρ^2)) x) ≤ 
        (∫ x,ψ x*density d μ (ρ^2) x*Real.log (density d μ (ρ^2) x))+R ρ := by sorry
/-- Proposition 3.2. The dimension estimate with parameter 0 < u < 1 gives the bound 25/11 in dimension three. -/
theorem proposition_3_2 (d : ℕ) (hd : 3 ≤ d) (u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
  let m := (d-1 : ℕ); let A := (1+u/(m : ℝ))^m
  let C := ((m : ℝ)+1)/(m : ℝ)*(A-1); let θ := (1-u)*A
  D d ≤ (d : ℝ)-(C+θ)/(1+C+θ/2) ∧ D 3 ≤ 25/11 := by sorry
/-- Lemma 4.1. Normalised equilibrium measures on cylinders agree with the parent law up to a relative error tending to zero with increasing separation. The conditional child masses are bounded below. -/
theorem lemma_4_1 (d : ℕ) (hd : 3 ≤ d) : ∃ C : ℝ,1 ≤ C ∧
  Tendsto (fun L : ℝ =>  C*(L^(-1/3 : ℝ)+L^(-((d-2 : ℕ) : ℝ)/3))) atTop (𝓝 0) ∧
  ∃ L0 : ℝ,64 < L0 ∧ ∀ L : ℝ,L0 ≤ L →
    let ε := C*(L^(-1/3 : ℝ)+L^(-((d-2 : ℕ) : ℝ)/3))
    0 ≤ ε ∧ ε < 1 ∧ ∀ (S : IFS d),Geometry S 1 L → ∀ hcap : capacity d S.K ≠ 0,
      let μ : Measure (E d) := mu d hd S.K S.compact hcap
      (∀ w : List (Fin S.card),0 < wordMass S μ w ∧ ∀ B : Set (E d),MeasurableSet B → B⊆S.K →
        (1-ε)*(μ B).toReal ≤ (μ (wordMap S w '' B)).toReal/wordMass S μ w ∧
        (μ (wordMap S w '' B)).toReal/wordMass S μ w ≤ (1+ε)*(μ B).toReal) ∧
      ∃ p : ℝ,0 < p ∧ ∀ (i : Fin S.card) w,p ≤ wordMass S μ (i::w)/wordMass S μ w := by sorry
/-- Lemma 4.2. Exact dimension gives the limit of the weighted gradient integral and a lower bound for the weighted normal Hessian integral. -/
theorem lemma_4_2 (d : ℕ) (hd : 3 ≤ d) (S : IFS d) (hg : Geometry S 1 2)
    (hcap : capacity d S.K ≠ 0) (s : NNReal)
    (he : ExactDim (mu d hd S.K S.compact hcap : Measure (E d)) s) (hs : (d : ℝ)-1 < (s : ℝ))
    (ψ : E d→ℝ) (hψ : Test ψ) (hone : ∀ y∈S.K,∀ᶠ x in 𝓝 y,ψ x=1) :
  let μ : Measure (E d) := mu d hd S.K S.compact hcap
  Tendsto (fun ρ : ℝ =>  (∫ x,ψ x*W (probabilityVacancy d μ (ρ^2)) x)/ell ρ)
    (𝓝[>] (0 : ℝ)) (𝓝 ((s : ℝ)-(d : ℝ)+2)) ∧
  (∀ ε : ℝ,0 < ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
    (s : ℝ)-(d : ℝ)+1-ε ≤ (∫ x,ψ x*Hnn (probabilityVacancy d μ (ρ^2)) x)/ell ρ) := by sorry
/-- Lemma 4.3. The contribution from the discarded annular region vanishes in the iterated limit. On each retained word annulus the Hessian is controlled and an interior tangent ball has radius proportional to the word scale. -/
theorem lemma_4_3 (d : ℕ) (hd : 3 ≤ d) (S : IFS d) (hg : Geometry S 1 2)
    (hcap : capacity d S.K ≠ 0) :
  let μ : Measure (E d) := mu d hd S.K S.compact hcap
  (∀ ψ : E d→ℝ,Measurable ψ → (∀ x,0 ≤ ψ x ∧ ψ x ≤ 1) → HasCompactSupport ψ →
    Tendsto (fun β : ℝ =>  limsup (badEnergyRatio S μ ψ β) (𝓝[>] (0 : ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
  (∀ β : ℝ,0 < β → ∃ L κ c : ℝ,0 ≤ L ∧ 0 < κ ∧ κ ≤ 1 ∧ 0 < c ∧
    ∀ ρ : ℝ,0 < ρ → ∀ (w : List (Fin S.card)) (x : E d),
    x∈goodRegion S μ ρ β → x∈wordMap S w '' annulus S →
      let v := probabilityVacancy d μ (ρ^2)
      ‖H v x‖ ≤ L*W v x ∧ ‖H v x‖/W v x ≤ L ∧ c ≤ wordRatio S w*‖gradient v x‖/v x ∧
        ContactRadius v x (wordRatio S w*κ) ∧ wordRatio S w*κ ≤ 1) := by sorry
/-- Proposition 5.1. Every Borel minorant satisfying the growth, endpoint and cutoff hypotheses gives a nonpositive upper limit for the weighted curvature integral. -/
theorem proposition_5_1 (d : ℕ) (hd : 3 ≤ d) (S : IFS d) (hg : Geometry S 1 2)
    (hcap : capacity d S.K ≠ 0) (s : NNReal)
    (he : ExactDim (mu d hd S.K S.compact hcap : Measure (E d)) s) (hs : (d : ℝ)-1 < (s : ℝ))
    (ψ : E d→ℝ) (hψ : Test ψ) (hone : ∀ y∈closedBall (0 : E d) 1,∀ᶠ x in 𝓝 y,ψ x=1)
    (G B : ℝ→ℝ) (hG : IsWeight G) (hB : Measurable B) (C : ℝ) (hC : 0 ≤ C)
    (hlinear : ∀ h,|B h| ≤ C*(1+|h|))
    (hlower : ∀ h t,admissible (d-1) h t → B h ≤ endpoint (d-1) G h t)
    (hcutoff : ∃ ε0 : ℝ,0 < ε0 ∧ ∀ ε : ℝ,0 < ε → ε < ε0 → ∀ h t,
      admissible (d-1) h t → -C*(1+|h|) ≤ endpoint (d-1) (cutoffWeight G ε) h t) :
  let μ : Measure (E d) := mu d hd S.K S.compact hcap
  let N := fun ρ : ℝ =>  (∫ x,(ψ x*W (probabilityVacancy d μ (ρ^2)) x)*
    B (curvature (probabilityVacancy d μ (ρ^2)) x))/ell ρ
  (∀ δ : ℝ,0 < δ → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),N ρ ≤ δ) ∧
    limsup (fun ρ : ℝ =>  (N ρ : EReal)) (𝓝[>] (0 : ℝ)) ≤ 0 := by sorry
/-- Lemma 6.1. A single positive margin separates the cubic from its affine lower bound throughout the strip 0 ≤ t ≤ 2, p ≥ −2. -/
theorem lemma_6_1 : ∃ Δ : ℝ,0 < Δ ∧ ∀ t p : ℝ,0 ≤ t → t ≤ 2 → -2 ≤ p →
  (329/500 : ℝ)*(p-(4/53 : ℝ)*t)+Δ ≤ cubic t p := by sorry
/-- Corollary 6.2. The upper Hausdorff dimension supremum in dimension three is strictly less than 102/49. -/
theorem corollary_6_2 : D 3 < 102/49 := by sorry
/-- Theorem 6.3. The two-point obstruction bounds the scalar optimum from below. The optimum tends to exp(−2), and its value at m = 2 lies in [1/13, 4/49). -/
theorem theorem_6_3 :
  (∀ m : ℕ,2  ≤  m → obstruction m ≤ scalarValue m) ∧
  Tendsto scalarValue atTop (𝓝 (Real.exp (-2))) ∧
  (1/13 : ℝ) ≤ scalarValue 2 ∧ scalarValue 2 < (4/49 : ℝ) := by sorry

/-- Lemma 7.1. Finite capacity and mesh data give invariant approximating sets with convergent charges. The two first-hit events can be matched on the same Brownian path, with errors tending to zero. -/
theorem lemma_7_1 (d C0 : ℕ) (hd : 3 ≤ d)
    (K F : Set (E d)) (hK : IsCompact K) (hcap : capacity d K ≠ 0)
    (hz : ∀ x∈K,‖x‖ ≤ (1/4 : ℝ)) (hF : IsCompact F) (hFK : F⊆K)
    (hFmass : (mu d hd K hK hcap : Measure (E d)) F ≠ 0)
    (c η : ℝ) (hc : 0 < c) (hη : 0 < η) (G : ℕ→Set (E d))
    (hGF : ∀ n,G n⊆F) (hC0 : 1 ≤ C0)
    (C : CertifiedSequence d (ProbabilityTheory.cond (mu d hd K hK hcap : Measure (E d)) F)
      K F c G C0 η) :
  ∃ tail : ℕ, ∃ δ : ℕ→ℝ, ∃ L : ℕ→NNReal,
    (∀ j,0 < δ j) ∧ Antitone δ ∧ Tendsto δ atTop (𝓝 0) ∧ Monotone L ∧
    Tendsto (fun j =>  (L j : ℝ)) atTop atTop ∧
    (∀ j,(4 : NNReal) ≤ L j ∧ 4*(coarseMesh (j+tail+C.shift) : ℝ) ≤ δ j ∧
      5 ≤ (2 : ℝ)^(bufferWeight c C.bands (j+tail+C.shift)/capacityWeightBound d)) ∧
    Tendsto (fun j =>  bufferWeight c C.bands (j+tail+C.shift)/(L j : ℝ)^(d-2)) atTop atTop ∧
    Tendsto (fun j =>  Real.log (L j : ℝ)/(j+tail+C.shift : ℕ)) atTop (𝓝 0) ∧
    ∃ T : ℕ→Set (E d), ∃ ht : ∀ j,IsCompact (T j),
    ∃ hct : ∀ j,capacity d (T j) ≠ 0,
      (∀ j,(T j).Nonempty ∧ T j⊆ball (0 : E d) (1/2) ∧
        T j=(C.stage (j+tail)).pieceUnion F (δ j) (L j) (T j)) ∧
      Tendsto (fun j =>  capacity d (T j)) atTop (𝓝 (capacity d K)) ∧
      Tendsto (fun j =>  mu d hd (T j) (ht j) (hct j)) atTop (𝓝 (mu d hd K hK hcap)) ∧
      Tendsto (fun j =>  finiteCharge d hd (T j) (ht j) (hct j)) atTop
        (𝓝 (finiteCharge d hd K hK hcap)) ∧
      let ν := pathMixture d (sphereLaw d 2)
      ∃ j0 : ℕ,
        let A := fun j =>  (C.stage (j+j0+tail)).matchingEvent F (L (j+j0)) (T (j+j0))
        let Hn := fun j =>  hitEvent d (T (j+j0))
          ((C.stage (j+j0+tail)).fineUnion (L (j+j0)) (T (j+j0)))
        Tendsto (fun j =>  ν (hitEvent d K F\A j)+ν (Hn j\A j)) atTop (𝓝 0) ∧
        Tendsto (fun j =>  ν (A j)) atTop (𝓝 (ν (hitEvent d K F))) ∧
        Tendsto (fun j =>  ν (Hn j)) atTop (𝓝 (ν (hitEvent d K F))) := by sorry

end PalomarHarmonic
