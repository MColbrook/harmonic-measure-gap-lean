module

public import PalomarStatementDefinitions

@[expose] public section

set_option backward.proofsInPublic true


noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace BigOperators
namespace PalomarHarmonic

/-- Ordinary uniform surface law, from the actual Haar-to-sphere measure. -/
def sphereLaw (d : ℕ) (R : ℝ) : Measure (E d) :=
  (((volume : Measure (E d)).toSphere) univ)⁻¹ •
    (((volume : Measure (E d)).toSphere).map
      (fun z : sphere (0 : E d) 1 =>  R • (z : E d)))
def hitEvent (d : ℕ) (K B : Set (E d)) : Set (Path d) :=
  {path | firstExit d Kᶜ path  <  ⊤ ∧ exitLocation d Kᶜ path ∈ B}
def finiteCharge (d : ℕ) (hd : 3 ≤ d) (K : Set (E d)) (hK : IsCompact K)
    (hcap : capacity d K ≠ 0) : FiniteMeasure (E d) :=
  (capacity d K).toNNReal • (mu d hd K hK hcap).toFiniteMeasure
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
def selfSimilarValues (d : ℕ) (hd : 3 ≤ d) (A : ℝ) : Set ENNReal :=
  {u | ∃ (S : IFS d) (R : ℝ), Geometry S R A ∧ ∃ hcap : capacity d S.K ≠ 0,
    ∃ s : NNReal, ExactDim (mu d hd S.K S.compact hcap : Measure (E d)) s ∧
      u=upperHD (mu d hd S.K S.compact hcap : Measure (E d))}
def wordMass {d : ℕ} (S : IFS d) (μ : Measure (E d)) (w : List (Fin S.card)) : ℝ :=
  (μ (cylinder S w)).toReal
def wordHeat {d : ℕ} (S : IFS d) (μ : Measure (E d))
    (w : List (Fin S.card)) (t : ℝ) : E d→ℝ :=
  heat d (fun x =>  (wordRatio S w)^(d-2)/wordMass S μ w *
    ((energy d μ).toReal-(potential d μ (wordMap S w x)).toReal)) t
def goodRegion {d : ℕ} (S : IFS d) (μ : Measure (E d)) (ρ β : ℝ) : Set (E d) :=
  ⋃ w : List (Fin S.card), ⋃ (_h : ρ < wordRatio S w), wordMap S w ''
    (annulus S ∩ {y | β ≤ ‖gradient (wordHeat S μ w (ρ^2/(wordRatio S w)^2)) y‖})
def badEnergyRatio {d : ℕ} (S : IFS d) (μ : Measure (E d)) (ψ : E d→ℝ) (β ρ : ℝ) :=
  (∫ x in (goodRegion S μ ρ β)ᶜ,
    ψ x*(W (probabilityVacancy d μ (ρ^2)) x+‖H (probabilityVacancy d μ (ρ^2)) x‖))/ell ρ
def ContactRadius {d : ℕ} (v : E d→ℝ) (x : E d) (r : ℝ) : Prop :=
  0 < r ∧ x∈closedBall (x-r • unitGradient (gradient v x)) r ∧
    IsMaxOn v (closedBall (x-r • unitGradient (gradient v x)) r) x

/-! Section7's construction data retain actual radius/energy certificates and
maximal separated nets. No Brownian crossing or matching estimate is an input. -/
def dyadicRadius (n : ℕ) : ℝ := (1/2 : ℝ)^n
theorem dyadicRadius_pos (n : ℕ) : 0 < dyadicRadius n := by unfold dyadicRadius; positivity
def coarseMesh (n : ℕ) : NNReal :=
  ⟨(2 : ℝ)^(-Real.sqrt (n : ℝ)),Real.rpow_nonneg (by norm_num) _⟩
def normalizedCapacityTerm (d : ℕ) (K : Set (E d)) (x : E d) (a : ℝ) (j : ℕ) :=
  (2 : ENNReal)^((d-2)*j)*capacity d (K∩closedBall x (a*dyadicRadius j))
def capacityWeightBound (d : ℕ) : ℝ :=
  ((coefficient d)⁻¹*(2 : ENNReal)^(d-2)).toReal
def bufferCount (n : ℕ) : ℕ := ⌊(n : ℝ)^(1/10 : ℝ)⌋₊
def bufferWeight (c : ℝ) (J n : ℕ) : ℝ :=
  c*(n : ℝ)/(10*(J : ℝ)*(bufferCount n : ℝ)*(Real.log (n : ℝ)/Real.log 2)^3)
def bandStart {J : ℕ} (n b : ℕ) (i : Fin J) := n+i.val*b
def bandLast {J : ℕ} (n M b : ℕ) (i : Fin J) := min M (n+(i.val+1)*b-1)
def bandOuterRadius {J : ℕ} (n b : ℕ) (i : Fin J) := dyadicRadius (bandStart n b i)
def bandLevels {J : ℕ} (n M b : ℕ) (i : Fin J) := Finset.Icc (bandStart n b i) (bandLast n M b i)
def bandMesh {J : ℕ} (n M b : ℕ) (i : Fin J) : NNReal := ⟨dyadicRadius (bandLast n M b i),(dyadicRadius_pos _).le⟩
def clippedRadius (N : ℕ) (r : Fin (3*N+1)→ℝ) (a : ℕ) : ℝ :=
  r ⟨min a (3*N),Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
def ballUnion {d : ℕ} (Z : Set (E d)) (r : Z→ℕ→ℝ) (a : ℕ) :=
  ⋃ z : Z,ball (z : E d) (r z a)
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
def RadiusCertificate.radius {d p L N} {σ : Measure (E d)} {K Z} {w}
    (C : RadiusCertificate d σ K Z p L N w) (z : Z) :=
  clippedRadius N (fun i =>  dyadicRadius (p+L-C.offset z i))
def RadiusCertificate.inner {d p L N} {σ : Measure (E d)} {K Z} {w}
    (C : RadiusCertificate d σ K Z p L N w) := ballUnion Z C.radius C.triple
def RadiusCertificate.middle {d p L N} {σ : Measure (E d)} {K Z} {w}
    (C : RadiusCertificate d σ K Z p L N w) := ballUnion Z C.radius (C.triple+1)
def RadiusCertificate.outer {d p L N} {σ : Measure (E d)} {K Z} {w}
    (C : RadiusCertificate d σ K Z p L N w) := ballUnion Z C.radius (C.triple+2)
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
def PhysicalCertificate.inner {d n M b J N} {σ : Measure (E d)} {K G} {w}
    (C : PhysicalCertificate d σ K G n M b J N w) (i : Fin J) := (C.radii i).inner
def PhysicalCertificate.middle {d n M b J N} {σ : Measure (E d)} {K G} {w}
    (C : PhysicalCertificate d σ K G n M b J N w) (i : Fin J) := (C.radii i).middle
def PhysicalCertificate.outer {d n M b J N} {σ : Measure (E d)} {K G} {w}
    (C : PhysicalCertificate d σ K G n M b J N w) (i : Fin J) := (C.radii i).outer
def bufferTrim {d : ℕ} (J : ℕ) (F : Set (E d)) (U W : Fin J→Set (E d)) :=
  (F∩⋃ i,U i)\⋃ i,W i\U i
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
def extendSets {d J} (V : Fin J→Set (E d)) (n : ℕ) := if hn : n < J then V ⟨n,hn⟩ else ∅
def extendMesh {J} (h : Fin J→NNReal) (n : ℕ) := if hn : n < J then h ⟨n,hn⟩ else 1
def fineSites {d : ℕ} (K : Set (E d)) (V : ℕ→Set (E d)) (h : ℕ→NNReal) (n : ℕ) : Set (E d) :=
  Metric.maximalSeparatedSet (h n) ((K∩V n)\(⋃ j : Fin n,V j ∪
    ⋃ z∈fineSites K V h j,closedBall z (3*(h j : ℝ))))
termination_by n
def coarseSites {d : ℕ} (K F : Set (E d)) (δ : ℝ) (k : NNReal) :=
  Metric.maximalSeparatedSet k (K∩{x | δ ≤ Metric.infDist x F})
def PhysicalCertificate.fine {d n M b J N} {σ : Measure (E d)} {K G} {w}
    (C : PhysicalCertificate d σ K G n M b J N w) (i : Fin J) :=
  fineSites K (extendSets C.middle) (extendMesh (J:=J) (bandMesh n M b)) i.val
def PhysicalCertificate.fineUnion {d n M b J N} {σ : Measure (E d)} {K G} {w}
    (C : PhysicalCertificate d σ K G n M b J N w) (L : NNReal) (T : Set (E d)) :=
  ⋃ i : Fin J,⋃ z∈C.fine i,(fun x =>  z+((bandMesh n M b i/L : NNReal) : ℝ) • x) '' T
def PhysicalCertificate.pieceUnion {d n M b J N} {σ : Measure (E d)} {K G} {w}
    (C : PhysicalCertificate d σ K G n M b J N w) (F : Set (E d)) (δ : ℝ) (L : NNReal) (T : Set (E d)) :=
  C.fineUnion L T ∪ ⋃ z∈coarseSites K F δ (coarseMesh n),
    (fun x =>  z+((coarseMesh n/L : NNReal) : ℝ) • x) '' T
def PhysicalCertificate.matchingEvent {d n M b J N} {σ : Measure (E d)} {K G} {w}
    (C : PhysicalCertificate d σ K G n M b J N w) (F : Set (E d)) (L : NNReal)
    (T : Set (E d)) : Set (Path d) :=
  {path | firstExit d Kᶜ path < ⊤ ∧ exitLocation d Kᶜ path∈bufferTrim J F C.inner C.outer ∧
    firstExit d Tᶜ path < ⊤ ∧ ∃ (i : Fin J) (z : E d),z∈C.fine i ∧
      exitLocation d Tᶜ path∈(fun x =>  z+((bandMesh n M b i/L : NNReal) : ℝ) • x) '' T ∧
      dist (exitLocation d Kᶜ path) z ≤ 3*bandOuterRadius n b i}

end PalomarHarmonic
