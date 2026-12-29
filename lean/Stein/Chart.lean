-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Model
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

open scoped ContDiff
variable {d : ℕ} [NeZero d]

def regularity (β : ℝ) (smooth : Bool) : ℝ := if smooth then 1 else β

/-- A local epigraph after rotation of its tangent coordinates, with a
globally defined first-order extension of the height function. -/
structure Chart (Ω : Set (Space (d+1))) (γ : ℝ) where
  p : Space (d+1)
  e : (Space d × ℝ) ≃L[ℝ] Space (d+1)
  θ : Space d → ℝ
  μ : ℝ
  D : ℝ
  r : ℝ
  a : ℝ
  iso : ∀ z, ‖e z‖ ^ 2 = ‖z.1‖ ^ 2 + z.2 ^ 2
  curved : μ ≠ 0
  bound : 1 ≤ D
  hr : 0 < r
  ha : 0 < a
  zero : θ 0 = 0
  flat : fderiv ℝ θ 0 = 0
  graph : ∀ x t, ‖x‖ < r → |t| < a → (p + e (x,t) ∈ Ω ↔ θ x < t)
  regular : ContDiff ℝ 1 θ
  localRegular : ContDiffOn ℝ 2 θ (Metric.ball 0 r)
  slope : ∀ u, ‖u‖ ≤ r → ‖fderiv ℝ θ u‖ ≤ D * ‖u‖
  axis : ∀ t : ℝ, |t| ≤ r →
    |θ (t • EuclideanSpace.single (0 : Fin d) (1:ℝ)) - θ 0 - μ/2*t^2| ≤ D * |t| ^ (2+γ)

end Stein
