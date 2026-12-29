-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Definitions
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

/-- Theorem 1.1, for every admissible pair of arithmetic constants. -/
def EuclideanTheorem : Prop :=
  ∀ {C c₀ : ℝ}, CFKOZZ C c₀ → ∀ (n : ℕ), 2 ≤ n → ∀ δ : ℝ, 0 ≤ δ → BallClaim C n δ

/-- Corollary 1.2, including the full admissible interval in s at order zero. -/
def SteinCorollary : Prop :=
  ∀ {C c₀ : ℝ}, CFKOZZ C c₀ → 0 < alpha C ∧ alpha C ≤ 1/2 ∧
    1 < (1 - alpha C)⁻¹ ∧ (1 - alpha C)⁻¹ ≤ 2 ∧
    ∀ (n : ℕ), 2 ≤ n → ∀ δ : ℝ, 0 ≤ δ → SteinClaim C n δ

/-- Theorem 1.3(a). The Boolean parameter selects the smooth or Hölder hypothesis. -/
def DomainTheorem : Prop :=
  ∀ {C c₀ : ℝ}, CFKOZZ C c₀ → ∀ (n : ℕ), 2 ≤ n → ∀ β : ℝ, 0 < β → β ≤ 1 →
    ∀ (smooth : Bool) (Ω : Set (Space n)), NullMeasurableSet Ω volume →
      CurvedPatch Ω β smooth → DomainClaim C β smooth Ω

/-- Theorem 1.3(b), with both the gauge and its square. -/
def BodyTheorem : Prop :=
  ∀ {C c₀ : ℝ}, CFKOZZ C c₀ → ∀ (n : ℕ), 2 ≤ n → ∀ β : ℝ, 0 < β → β ≤ 1 →
    ∀ (smooth : Bool) (K : Set (Space n)), IsCompact K → Convex ℝ K → 0 ∈ interior K →
      CurvedPatch (interior K) β smooth → ∀ δ : ℝ, 0 ≤ δ → ConvexClaim C β δ smooth K

end Stein
