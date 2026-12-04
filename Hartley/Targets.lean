import Hartley.FrequencyCompression
import Hartley.Applications

/-!
Open manuscript specifications. These are propositions, NOT proved theorems.
They are not assumed in any proof in this project. Do not count them as verified.
-/
open scoped BigOperators ENNReal Topology
open MeasureTheory Filter
namespace Hartley.Targets

noncomputable def conjExp (p : ℝ≥0∞) : ℝ≥0∞ := (1 - p⁻¹)⁻¹

def YoungAdmissible (p q r : ℝ≥0∞) : Prop :=
  1 ≤ p ∧ 1 ≤ q ∧ 1 ≤ r ∧ p⁻¹ + q⁻¹ = 1 + r⁻¹

noncomputable def reciprocal (p : ℝ≥0∞) : ℝ := (p⁻¹).toReal
noncomputable def beta (p : ℝ≥0∞) : ℝ := Real.rpow 2 (reciprocal p - 1/2)
noncomputable def theta (p q r : ℝ≥0∞) : ℝ :=
  |reciprocal p - 1/2| + |reciprocal q - 1/2| + |reciprocal r - 1/2|

abbrev Transform (d : ℕ) := ℝ → Seq d → Frequency d → ℂ
abbrev Product (d : ℕ) := ℝ → Seq d → Seq d → Seq d

noncomputable def C {d : ℕ} (T : Transform d) (h : ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ f : {f : FinSeq d // f ≠ 0},
    freqNorm h (conjExp p) (T h f.val) / seqNorm h p f.val

noncomputable def K {d : ℕ} (B : Product d) (h : ℝ) (p q r : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (f : {f : FinSeq d // f ≠ 0}) (g : {g : FinSeq d // g ≠ 0}),
    seqNorm h r (B h f.val g.val) / (seqNorm h p f.val * seqNorm h q g.val)

noncomputable def KFull {d : ℕ} (B : Product d) (h : ℝ) (p q r : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (f : {f : Seq d // f ≠ 0 ∧ SeqMem h p f}) (g : {g : Seq d // g ≠ 0 ∧ SeqMem h q g}),
    seqNorm h r (B h f.val g.val) / (seqNorm h p f.val * seqNorm h q g.val)

/-- lem:embedding: inequality, sharpness witness and equality characterization. -/
def Embedding : Prop := ∀ (d : ℕ) (h : ℝ) (p q : ℝ≥0∞),
  0 < d → 0 < h → 1 ≤ p → p ≤ q →
  let c := ENNReal.ofReal (Real.rpow h (-(d : ℝ)*(reciprocal p-reciprocal q)))
  (∀ f : Seq d, SeqMem h p f → seqNorm h q f ≤ c * seqNorm h p f) ∧
  (∃ f : Seq d, f ≠ 0 ∧ SeqMem h p f ∧ seqNorm h q f = c * seqNorm h p f) ∧
  (∀ f : Seq d, p < q → f ≠ 0 → SeqMem h p f →
    (seqNorm h q f = c * seqNorm h p f ↔
      ∃ (z : ℂ) (m : Lattice d), z ≠ 0 ∧ f = (fun n => z * delta h m n)))

/-- prop:F-basic: summability, uniform convergence, continuity and bound. -/
def FourierBasic : Prop := ∀ (d : ℕ) (h : ℝ) (f : Seq d), 0 < h → SeqMem h 1 f →
  (∀ y, Summable (fun n => f n * fourierKernel (phase h n y))) ∧
  TendstoUniformly (fun s : Finset (Lattice d) => fourierPartial h s f) (fourier h f) atTop ∧
  Continuous (fourier h f) ∧
  (∀ y, ENNReal.ofReal ‖fourier h f y‖ ≤ seqNorm h 1 f)

/-- thm:plancherel-F: an L² extension, identified by finite partial sums. -/
def FourierL2 : Prop := ∀ (d : ℕ) (h : ℝ), 0 < h → ∃ T : Seq d → Frequency d → ℂ,
  (∀ f, SeqMem h 2 f → MemLp (T f) 2 (freqMeasure d h) ∧
    seqNorm h 2 f = freqNorm h 2 (T f) ∧
    Tendsto (fun s : Finset (Lattice d) => freqNorm h 2 (fourierPartial h s f - T f)) atTop (𝓝 0) ∧
    inverseFourier h (T f) = f) ∧
  (∀ f, SeqMem h 1 f → SeqMem h 2 f → T f =ᵐ[freqMeasure d h] fourier h f) ∧
  (∀ G, MemLp G 2 (freqMeasure d h) → ∃ f, SeqMem h 2 f ∧ T f =ᵐ[freqMeasure d h] G)

/-- thm:young, the bound and sharp constant. -/
def FourierYoung : Prop := ∀ (d : ℕ) (h : ℝ) (p q r : ℝ≥0∞),
  0 < d → 0 < h → YoungAdmissible p q r →
  K (@convF d) h p q r = 1 ∧ KFull (@convF d) h p q r = 1 ∧
  ∀ (f g : Seq d), SeqMem h p f → SeqMem h q g →
    (∀ (n : Lattice d), Summable (fun (m : Lattice d) => f m * g (n-m))) ∧ SeqMem h r (convF h f g) ∧
    seqNorm h r (convF h f g) ≤ seqNorm h p f * seqNorm h q g

def FourierFactorization : Prop := ∀ (d : ℕ) (h : ℝ) (f g : Seq d),
  0 < h → SeqMem h 1 f → SeqMem h 1 g →
  ∀ y, fourier h (convF h f g) y = fourier h f y * fourier h g y

/-- thm:operator-form: series representations. -/
def OperatorRepresentation : Prop := ∀ (d : ℕ) (h : ℝ) (f : Seq d),
  0 < h → SeqMem h 1 f →
  jointHartley h f = fourier h (phi f) ∧ sepHartley h f = fourier h (tensorPhi f)

noncomputable def PhiNorm {d : ℕ} (A : Seq d → Seq d) (h : ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ f : {f : Seq d // f ≠ 0 ∧ SeqMem h p f}, seqNorm h p (A f.val) / seqNorm h p f.val

def SharpPhiNorms : Prop := ∀ (d : ℕ) (h : ℝ) (p : ℝ≥0∞),
  0 < d → 0 < h → 1 ≤ p →
  let u := ENNReal.ofReal (Real.rpow 2 (|reciprocal p - 1/2|))
  PhiNorm (@phi d) h p = u ∧ PhiNorm (@phiInv d) h p = u ∧
  PhiNorm (@tensorPhi d) h p = u^d ∧ PhiNorm (@tensorPhiInv d) h p = u^d

/-- lem:scaling, all three transform constants. -/
def Scaling : Prop := ∀ (d : ℕ) (h : ℝ) (p : ℝ≥0∞), 0 < d → 0 < h → 1 ≤ p → p ≤ 2 →
  C (@fourier d) h p = C (@fourier d) 1 p ∧
  C (@jointHartley d) h p = C (@jointHartley d) 1 p ∧
  C (@sepHartley d) h p = C (@sepHartley d) 1 p

def FourierHY : Prop := ∀ (d : ℕ) (h : ℝ) (p : ℝ≥0∞),
  0 < d → 0 < h → 1 ≤ p → p ≤ 2 → C (@fourier d) h p = 1

/-- lem:compression: probability-normalized torus average convergence.
    Continuous periodic functions are expressed on the covering real space. -/
def TorusCompression : Prop := ∀ (d : ℕ) (G : Frequency d → ℂ),
  0 < d → Continuous G → (∀ y (j : Fin d), G (y + (fun k => if k = j then 2*Real.pi else 0)) = G y) →
  Tendsto (fun N : ℕ => ∫ t : ℝ, G (curve (N : ℤ) t) ∂(ENNReal.ofReal ((2*Real.pi)⁻¹) • volume.restrict (Set.Icc (-Real.pi) Real.pi)))
    atTop (𝓝 (∫ y, G y ∂freqMeasure d 1))

/-- thm:HY-Hd, thm:HY-Ht: exact sharp constants on the original normalized measures. -/
def JointDimensionInvariance : Prop := ∀ (d : ℕ) (h : ℝ) (p : ℝ≥0∞),
  0 < d → 0 < h → 1 ≤ p → p ≤ 2 → C (@jointHartley d) h p = C (@jointHartley 1) 1 p

def ExactTensorization : Prop := ∀ (d : ℕ) (h : ℝ) (p : ℝ≥0∞),
  0 < d → 0 < h → 1 ≤ p → p ≤ 2 → C (@sepHartley d) h p = (C (@jointHartley 1) 1 p)^d

def StrictSeparation : Prop := ∀ (d : ℕ) (h : ℝ) (p : ℝ≥0∞),
  2 ≤ d → 0 < h → 1 ≤ p → p < 2 → C (@jointHartley d) h p < C (@sepHartley d) h p

def ImprovedFourThirds : Prop := (15107/9826 : ℝ≥0∞) ≤ (C (@jointHartley 1) 1 (4/3))^4

/-- thm:conv-H: direct-series/transport equality and factorization. -/
def ConvRepresentation : Prop := ∀ (d : ℕ) (h : ℝ) (f g : Seq d),
  0 < h → SeqMem h 1 f → SeqMem h 1 g →
  convH h f g = convHTransport h f g ∧ convHF h f g = convHFTransport h f g ∧
  (∀ y, jointHartley h (convH h f g) y = jointHartley h f y * jointHartley h g y) ∧
  (∀ y, jointHartley h (convHF h f g) y = fourier h f y * jointHartley h g y) ∧
  (∀ y, sepHartley h (convSep h f g) y = sepHartley h f y * sepHartley h g y)

def ConvYoung : Prop := ∀ (d : ℕ) (h : ℝ) (p q r : ℝ≥0∞),
  0 < d → 0 < h → YoungAdmissible p q r →
  KFull (@convH d) h p q r ≤ min 2 (ENNReal.ofReal (Real.rpow 2 (theta p q r))) ∧
  KFull (@convHF d) h p q r ≤ min 2 (ENNReal.ofReal (Real.rpow 2 (|reciprocal q-1/2|+|reciprocal r-1/2|))) ∧
  KFull (@convSep d) h p q r ≤ ENNReal.ofReal (Real.rpow 2 ((d : ℝ)*theta p q r))

def InterpolatedYoung : Prop := ∀ (d : ℕ) (h : ℝ) (p q r : ℝ≥0∞),
  0 < d → 0 < h → YoungAdmissible p q r → p ≤ 2 → q ≤ 2 →
  KFull (@convH d) h p q r ≤ ENNReal.ofReal (if r ≤ 2 then Real.rpow 2 (reciprocal r) else Real.sqrt 2)

/-- thm:dimension-free-Young: finite-support AND full-space identities. -/
def DimensionFreeYoung : Prop := ∀ (d : ℕ) (h : ℝ) (p q r : ℝ≥0∞),
  0 < d → 0 < h → YoungAdmissible p q r →
  K (@convH d) h p q r = K (@convH 1) h p q r ∧
  K (@convHF d) h p q r = K (@convHF 1) h p q r ∧
  KFull (@convH d) h p q r = K (@convH 1) h p q r ∧
  KFull (@convHF d) h p q r = K (@convHF 1) h p q r

def SharpEndpoints : Prop := ∀ (d : ℕ) (h : ℝ), 0 < d → 0 < h →
  let s := ENNReal.ofReal (Real.sqrt 2)
  K (@convH d) h 1 1 1 = 2 ∧ K (@convHF d) h 1 1 1 = 2 ∧
  K (@convSep d) h 1 1 1 = 2^d ∧
  K (@convH d) h 1 ⊤ ⊤ = 2 ∧ K (@convHF d) h 1 ⊤ ⊤ = 2 ∧
  K (@convH d) h 1 2 2 = s ∧ K (@convHF d) h 1 2 2 = 1 ∧
  K (@convH d) h 2 1 2 = s ∧ K (@convHF d) h 2 1 2 = s ∧
  K (@convH d) h 2 2 ⊤ = s ∧ K (@convHF d) h 2 2 ⊤ = s

def HYConvolution : Prop := ∀ (d : ℕ) (h : ℝ) (p q r : ℝ≥0∞),
  0 < d → 0 < h → YoungAdmissible p q r → p ≤ 2 → q ≤ 2 → 2 ≤ r →
  KFull (@convHF d) h p q r ≤ ENNReal.ofReal (Real.rpow 2 (1-reciprocal p)) ∧
  KFull (@convH d) h p q r ≤ ENNReal.ofReal (Real.sqrt 2)

def EvenKernel : Prop := ∀ (d : ℕ) (h : ℝ) (p : ℝ≥0∞) (k f : Seq d),
  0 < h → 1 ≤ p → SeqMem h 1 k → SeqMem h p f → reflect k = k →
  convH h k f = convF h k f ∧ convHF h k f = convF h k f

/-- prop:algebra, Wiener invertibility on the actual ℓ¹ space. -/
def Wiener : Prop := ∀ (d : ℕ) (h : ℝ) (f : Seq d), 0 < d → 0 < h → SeqMem h 1 f →
  ((∃ g : Seq d, SeqMem h 1 g ∧ convH h f g = delta h 0 ∧ convH h g f = delta h 0) ↔
   ∀ y ∈ box d h, jointHartley h f y ≠ 0)

/-- thm:symbol: ℓ¹ symbol identity; extension to ℓ² and spectrum remain separate. -/
def LaplacianSymbol : Prop := ∀ (d : ℕ) (h : ℝ) (f : Seq d), 0 < h → SeqMem h 1 f →
  ∀ y, fourier h (laplacian h f) y = -(omega h y : ℂ) * fourier h f y

def HeatBesselIdentity : Prop := ∀ (d : ℕ) (h t : ℝ), 0 < d → 0 < h → 0 < t →
  heatKernel (d := d) h t = heatBessel h t

def HeatKernelProperties : Prop := ∀ (d : ℕ) (h t : ℝ), 0 < h → 0 < t →
  SeqMem h 1 (heatKernel (d := d) h t) ∧ seqNorm h 1 (heatKernel (d := d) h t) = 1 ∧
  (∀ n, 0 < (heatKernel (d := d) h t n).re ∧ (heatKernel (d := d) h t n).im = 0) ∧
  fourier h (heatKernel (d := d) h t) = heatSymbol h t

def HeatSemigroup : Prop := ∀ (d : ℕ) (h s t : ℝ), 0 < h → 0 ≤ s → 0 ≤ t →
  convF h (heatKernel (d := d) h s) (heatKernel h t) = heatKernel h (s+t)

def HeatContraction : Prop := ∀ (d : ℕ) (h κ t : ℝ) (p : ℝ≥0∞) (f : Seq d),
  0 < h → 0 < κ → 0 ≤ t → 1 ≤ p → SeqMem h p f →
  SeqMem h p (heatSolution h κ f t) ∧ seqNorm h p (heatSolution h κ f t) ≤ seqNorm h p f

def WaveBounds : Prop := ∀ (d : ℕ) (h c t : ℝ) (p : ℝ≥0∞) (f g : Seq d),
  0 < d → 0 < h → 0 < c → 0 ≤ t → 1 ≤ p → SeqMem h p f → SeqMem h p g →
  let β := 2*c*Real.sqrt d/h
  seqNorm h p (waveSolution h c f g t) ≤
    ENNReal.ofReal (Real.cosh (β*t)) * seqNorm h p f +
    ENNReal.ofReal (Real.sinh (β*t)/β) * seqNorm h p g

def WaveBesselIdentity : Prop := ∀ (h c t : ℝ) (n : Lattice 1), 0 < h → 0 < c →
  waveCosKernel h c t n = ((h⁻¹ * besselJEven (n 0) (2*c*t/h)) : ℝ)

/-- Finite-periodic norms, using counting measure and its normalized version. -/
noncomputable def finiteC {X : Type*} [Fintype X] [MeasurableSpace X]
    (A : X → X → ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ f : {f : X → ℂ // f ≠ 0},
    eLpNorm (finiteTransform A f.val) (conjExp p) ((Fintype.card X : ℝ≥0∞)⁻¹ • Measure.count) /
      eLpNorm f.val p Measure.count

/-- The matrix identity needed for finite Hartley inversion. -/
def FiniteInversion : Prop := ∀ (m d : ℕ) [NeZero m], 0 < d →
  ∀ f : Grid m d → ℂ,
  finiteInverse finiteJointKernel (finiteTransform finiteJointKernel f) = f ∧
  finiteInverse finiteSepKernel (finiteTransform finiteSepKernel f) = f

/-- Finite transform norm statements, with the discrete sigma algebra. -/
def FiniteSharp : Prop := ∀ (m d : ℕ) [NeZero m] (p : ℝ≥0∞),
  8 ∣ m → 0 < d → 1 ≤ p → p ≤ 2 →
  letI : MeasurableSpace (Grid m d) := ⊤
  finiteC (finiteJointKernel (m := m) (d := d)) p = ENNReal.ofReal (beta p) ∧
  finiteC (finiteSepKernel (m := m) (d := d)) p = ENNReal.ofReal ((beta p)^d)

/-- Additional Hartley L² inversion target for both kernels. -/
def HartleyL2 : Prop := ∀ (d : ℕ) (h : ℝ), 0 < h →
  ∃ (T S : Seq d → Frequency d → ℂ),
    (∀ f, SeqMem h 2 f → MemLp (T f) 2 (freqMeasure d h) ∧
      MemLp (S f) 2 (freqMeasure d h) ∧
      freqNorm h 2 (T f) = seqNorm h 2 f ∧ freqNorm h 2 (S f) = seqNorm h 2 f ∧
      inverseHartley h (T f) = f ∧ inverseSep h (S f) = f) ∧
    (∀ f, SeqMem h 1 f → SeqMem h 2 f → T f =ᵐ[freqMeasure d h] jointHartley h f ∧
       S f =ᵐ[freqMeasure d h] sepHartley h f) ∧
    (∀ G, MemLp G 2 (freqMeasure d h) →
      ∃ f g, SeqMem h 2 f ∧ SeqMem h 2 g ∧ T f =ᵐ[freqMeasure d h] G ∧ S g =ᵐ[freqMeasure d h] G)

/-- Fourier convolution algebra laws on ℓ¹ (the topological algebra packaging is open). -/
def FourierAlgebraLaws : Prop := ∀ (d : ℕ) (h : ℝ), 0 < h →
  (∀ f g k : Seq d, SeqMem h 1 f → SeqMem h 1 g → SeqMem h 1 k →
    convF h (convF h f g) k = convF h f (convF h g k)) ∧
  (∀ f g : Seq d, SeqMem h 1 f → SeqMem h 1 g → convF h f g = convF h g f) ∧
  (∀ f : Seq d, SeqMem h 1 f → convF h (delta h 0) f = f ∧ convF h f (delta h 0) = f)

/-- Actual transform Bracewell formula on ℓ¹, prior to the Laurent-domain converse. -/
def BracewellFormula : Prop := ∀ (d : ℕ) (h : ℝ) (f g : Seq d), 0 < h →
  SeqMem h 1 f → SeqMem h 1 g → ∀ y,
  jointHartley h (convF h f g) y = bracewell
    (jointHartley h f y) (jointHartley h f (-y))
    (jointHartley h g y) (jointHartley h g (-y))

end Hartley.Targets
