-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform ContDiff
namespace Stein

def pairs (A : Finset ℝ) (B : Finset (ℝ × ℝ)) := A ×ˢ B

def parabolaSum (p : ℝ × ℝ × ℝ) : ℝ × ℝ := (p.1 + p.2.1, p.1 ^ 2 + p.2.2)

def collisions (A : Finset ℝ) (B : Finset (ℝ × ℝ)) :=
  (pairs A B ×ˢ pairs A B).filter (fun t => parabolaSum t.1 = parabolaSum t.2)

def energy (A : Finset ℝ) (B : Finset (ℝ × ℝ)) : ℝ := (collisions A B).card

def StripBound (B : Finset (ℝ × ℝ)) (H L : ℝ) : Prop :=
  ∀ s u : ℝ, ((B.filter fun p => p.2 - 2*s*p.1 ∈ Icc u (u + H⁻¹)).card : ℝ) ≤ L

structure Configuration (C c₀ : ℝ) (k : ℕ) where
  A : Finset ℝ
  B : Finset (ℝ × ℝ)
  L : ℝ
  neA : A.Nonempty
  neB : B.Nonempty
  boxA : ∀ a ∈ A, |a| ≤ 1
  boxB : ∀ b ∈ B, |b.1| ≤ 1 ∧ |b.2| ≤ 1
  lower : 1 ≤ L
  upper : L ≤ Real.exp (c₀ * k)
  sep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (C ^ k)⁻¹ ≤ |a - b|
  strip : StripBound B (C ^ k) L
  gain : (2 : ℝ) ^ k * (L * A.card * B.card) ≤ energy A B

/-- The arithmetic input from Cairo et al., Proposition 4.1, with constants fixed. -/
def CFKOZZ (C c₀ : ℝ) : Prop :=
  1 < C ∧ 0 < c₀ ∧ ∀ j : ℕ, 1 ≤ j → Nonempty (Configuration C c₀ (2 ^ j))

def alpha (C : ℝ) := Real.log 2 / Real.log C

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- With positive side lengths and a in the unit cube, this averages over the oriented box containing x. -/
def boxAvg (w : Space n → ℝ) (x : Space n) (e : OrthonormalBasis (Fin n) ℝ (Space n))
    (l a : Fin n → ℝ) : ℝ :=
  ∫ t in Icc (0 : Fin n → ℝ) 1, w (x + ∑ i, (l i * (t i - a i)) • e i)

def rectMax (w : Space n → ℝ) (x : Space n) : ℝ :=
  sSup {v | ∃ (e : OrthonormalBasis (Fin n) ℝ (Space n)) (l a : Fin n → ℝ),
    (∀ i, 0 < l i) ∧ a ∈ Icc 0 1 ∧ v = boxAvg w x e l a}

/-- For a unit vector u and positive r, the interval parametrizes a centered segment of length 2r. -/
def lineAvg (w : Space n → ℝ) (x u : Space n) (r : ℝ) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, w (x + (2 * r * (t - 1/2)) • u)

def lineMax (w : Space n → ℝ) (x : Space n) : ℝ :=
  sSup {v | ∃ (u : Space n) (r : ℝ), ‖u‖ = 1 ∧ 0 < r ∧ v = lineAvg w x u r}

def XBound (w : Space n → ℝ) (X : ℝ) : Prop :=
  ∀ x u : Space n, ‖u‖ = 1 → (∫ t : ℝ, w (x + t • u)) ≤ X

def multiplier (m : Space n → ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  𝓕⁻ (fun ξ : Space n => (m ξ : ℂ) * 𝓕 f ξ)

/-- The zero-order symbol vanishes on the sphere and outside the open ball. -/
def ballSymbol (n : ℕ) (δ : ℝ) (ξ : Space n) : ℝ :=
  if 0 < 1 - ‖ξ‖ ^ 2 then (1 - ‖ξ‖ ^ 2) ^ δ else 0

def domainSymbol (Ω : Set (Space n)) := Ω.indicator (fun _ => (1 : ℝ))

def bodySymbol (K : Set (Space n)) (sq : Bool) (δ : ℝ) (ξ : Space n) : ℝ :=
  let gap := if sq then 1 - gauge K ξ ^ 2 else 1 - gauge K ξ
  if 0 < gap then gap ^ δ else 0

/-- A patch in orthogonal coordinates, with the origin of the chart at p.
For finite regularity the second derivative satisfies a Hölder bound in operator norm. -/
def CurvedPatch (Ω : Set (Space n)) (β : ℝ) (smooth : Bool) : Prop :=
  ∃ (p : Space n) (e : (Space (n-1) × ℝ) ≃L[ℝ] Space n)
    (φ : Space (n-1) → ℝ) (r a : ℝ),
    p ∈ frontier Ω ∧ (∀ z, ‖e z‖ ^ 2 = ‖z.1‖ ^ 2 + z.2 ^ 2) ∧
    0 < r ∧ 0 < a ∧ φ 0 = 0 ∧ fderiv ℝ φ 0 = 0 ∧
    fderiv ℝ (fderiv ℝ φ) 0 ≠ 0 ∧
    (∀ x t, ‖x‖ < r → |t| < a → (p + e (x,t) ∈ Ω ↔ φ x < t)) ∧
    ContDiffOn ℝ 2 φ (Metric.ball 0 r) ∧
    (if smooth then ContDiffOn ℝ ∞ φ (Metric.ball 0 r) else
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x y, ‖x‖ < r → ‖y‖ < r →
        ‖fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y‖ ≤ M * ‖x-y‖ ^ β)

abbrev Maximal (n : ℕ) := (Space n → ℝ) → Space n → ℝ

def output (m : Space n → ℝ) (f : Space n → ℂ) (w : Space n → ℝ) :=
  ∫ x, ‖multiplier m f x‖ ^ 2 * w x

def charge (M : Maximal n) (s : ℝ) (f : Space n → ℂ) (w : Space n → ℝ) :=
  ∫ x, ‖f x‖ ^ 2 * (M (fun y => w y ^ s) x) ^ (1 / s)

structure TestPair (R : ℝ) (f : Space n → ℂ) (w : Space n → ℝ) : Prop where
  smoothF : ContDiff ℝ ∞ f
  smoothW : ContDiff ℝ ∞ w
  compactF : HasCompactSupport f
  compactW : HasCompactSupport w
  insideF : tsupport f ⊆ Metric.ball 0 R
  insideW : tsupport w ⊆ Metric.ball 0 R
  positive : ∀ x, 0 ≤ w x
  nonzeroF : f ≠ 0
  nonzeroW : w ≠ 0

/-- Both functions are nonzero. The strict output condition also rules out a divergent output integral under the convention for Bochner integrals. -/
def Witness (m : Space n → ℝ) (M : Maximal n) (s R factor : ℝ) : Prop :=
  ∃ (f : Space n → ℂ) (w : Space n → ℝ), TestPair R f w ∧
    0 < output m f w ∧
    Integrable (fun x => ‖f x‖ ^ 2 * (M (fun y => w y ^ s) x) ^ (1/s)) ∧
    factor * charge M s f w ≤ output m f w

def gainExponent (C p δ s : ℝ) : ℝ := alpha C - 2*p*δ - (1 - 1/s)

def radius (C p κ : ℝ) (j : ℕ) := κ * (C ^ (2 ^ j : ℕ)) ^ p

/-- Both constants and the starting index are uniform in the admissible power s. -/
def Loss (m : Space n → ℝ) (M : Maximal n) (C p κ δ : ℝ) : Prop :=
  ∃ (R₀ c : ℝ) (j₀ : ℕ), 1 ≤ R₀ ∧ 0 < c ∧ 1 ≤ j₀ ∧
    ∀ s : ℝ, 1 ≤ s → 2*p*δ + (1 - 1/s) < alpha C →
      (∀ R : ℝ, R₀ ≤ R → Witness m M s R (c * R ^ (gainExponent C p δ s / (2*p)))) ∧
      (∀ j : ℕ, j₀ ≤ j → Witness m M s (radius C p κ j)
        (c * radius C p κ j ^ (gainExponent C p δ s / p)))

def BallClaim (C : ℝ) (n : ℕ) (δ : ℝ) : Prop :=
  Loss (ballSymbol n δ) rectMax C 3 336 δ

def SteinClaim (C : ℝ) (n : ℕ) (δ : ℝ) : Prop :=
  Loss (ballSymbol n δ) lineMax C 3 336 δ

def patchDegree (β : ℝ) (smooth : Bool) := if smooth then (3 : ℝ) else 1 + 4/β

def DomainClaim (C β : ℝ) (smooth : Bool) (Ω : Set (Space n)) : Prop :=
  ∃ κ : ℝ, 1 ≤ κ ∧ Loss (domainSymbol Ω) rectMax C (patchDegree β smooth) κ 0

def ConvexClaim (C β δ : ℝ) (smooth : Bool) (K : Set (Space n)) : Prop :=
  ∀ sq : Bool, ∃ κ : ℝ, 1 ≤ κ ∧ Loss (bodySymbol K sq δ) rectMax C (patchDegree β smooth) κ δ

/-- Theorem 1.1. Given the configurations of Proposition 2.3 for fixed C > 1
and c₀ > 0, put α = log 2 / log C. For n ≥ 2, δ ≥ 0 and s ≥ 1 satisfying
6δ + (1 − 1/s) < α, there are smooth nonzero tests for the Euclidean multiplier
with loss against oriented boxes at every sufficiently large radius R.
The power (α − 6δ − (1 − 1/s))/6 doubles along 336 C^(3k) for all sufficiently
large k = 2^j, j ≥ 1. The constants and thresholds are uniform in s. -/
theorem theorem_1_1 :
    ∀ {C c₀ : ℝ}, CFKOZZ C c₀ → ∀ (n : ℕ), 2 ≤ n → ∀ δ : ℝ, 0 ≤ δ →
      Loss (ballSymbol n δ) rectMax C 3 336 δ := by sorry

/-- Corollary 1.2. Given Proposition 2.3 for fixed C > 1 and c₀ > 0,
put α = log 2 / log C. For n ≥ 2, δ ≥ 0 and s ≥ 1 with 6δ + (1 − 1/s) < α,
the centered-line loss holds at every sufficiently large R with the power
of Theorem 1.1 and its doubled power on the same sequence. For each proposed
upper constant there is a strict counterexample. Theorem 1.1 gives the box
assertion. The last comparison holds for continuous nonnegative compactly
supported weights in dimension at least two. -/
theorem corollary_1_2 :
    ∀ {C c₀ : ℝ}, CFKOZZ C c₀ → 0 < alpha C ∧ alpha C ≤ 1/2 ∧
      1 < (1 - alpha C)⁻¹ ∧ (1 - alpha C)⁻¹ ≤ 2 ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ δ : ℝ, 0 ≤ δ →
        Loss (ballSymbol n δ) lineMax C 3 336 δ ∧
        (∀ s : ℝ, 1 ≤ s → 6*δ + (1-1/s) < alpha C → ∀ K : ℝ,
          ∃ (R : ℝ) (f : Space n → ℂ) (w : Space n → ℝ),
            TestPair R f w ∧ K * charge lineMax s f w < output (ballSymbol n δ) f w) ∧
        (∀ w : Space n → ℝ, Continuous w → HasCompactSupport w → (∀ x, 0 ≤ w x) →
          ∀ x, lineMax w x ≤ rectMax w x ∧ rectMax w x ≤ 2*n*lineMax w x) := by sorry

/-- Theorem 1.3(a). Given Proposition 2.3 for fixed C > 1 and c₀ > 0,
put α = log 2 / log C. Let n ≥ 2 and 0 < β ≤ 1. The Lebesgue measurable
set must agree locally in rigid coordinates with the strict epigraph t > φ(x)
at a boundary point, with horizontal tangent and nonzero Hessian there.
For a C² graph with β-Hölder Hessian use p = 1 + 4/β, and for a smooth
graph use p = 3. For s ≥ 1 with 1 − 1/s < α, the indicator gives power loss
for both maximal operators at all sufficiently large radii, with twice the
power along a sequence. -/
theorem theorem_1_3a :
    ∀ {C c₀ : ℝ}, CFKOZZ C c₀ → ∀ (n : ℕ), 2 ≤ n → ∀ β : ℝ, 0 < β → β ≤ 1 →
      ∀ (smooth : Bool) (Ω : Set (Space n)), NullMeasurableSet Ω volume →
        CurvedPatch Ω β smooth → ∃ κ : ℝ, 1 ≤ κ ∧
          Loss (domainSymbol Ω) rectMax C (patchDegree β smooth) κ 0 ∧
          Loss (domainSymbol Ω) lineMax C (patchDegree β smooth) κ 0 := by sorry

/-- Theorem 1.3(b). Given Proposition 2.3 for fixed C > 1 and c₀ > 0,
put α = log 2 / log C. Let n ≥ 2 and 0 < β ≤ 1. Assume a compact convex body
containing zero in its interior. In rigid coordinates its interior locally agrees
with the strict epigraph t > φ(x) at a boundary point with horizontal tangent
and nonzero Hessian. Take p = 1 + 4/β for a C² graph with β-Hölder Hessian
or p = 3 for a smooth graph. For δ ≥ 0 and s ≥ 1 with 2pδ + (1 − 1/s) < α,
both gauge powers give loss at every sufficiently large radius, with twice the
power along a sequence, for both maximal operators. -/
theorem theorem_1_3b :
    ∀ {C c₀ : ℝ}, CFKOZZ C c₀ → ∀ (n : ℕ), 2 ≤ n → ∀ β : ℝ, 0 < β → β ≤ 1 →
      ∀ (smooth : Bool) (K : Set (Space n)), IsCompact K → Convex ℝ K → 0 ∈ interior K →
        CurvedPatch (interior K) β smooth → ∀ δ : ℝ, 0 ≤ δ → ∀ sq : Bool,
          ∃ κ : ℝ, 1 ≤ κ ∧
            Loss (bodySymbol K sq δ) rectMax C (patchDegree β smooth) κ δ ∧
            Loss (bodySymbol K sq δ) lineMax C (patchDegree β smooth) κ δ := by sorry

end Stein
