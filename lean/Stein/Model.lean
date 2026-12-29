-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Packet
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

variable {d : ℕ} [NeZero d]

/-- A graph symbol with one prescribed bent direction. Only a first derivative
is needed on the whole chart. The higher order expansion is along one axis. -/
structure LocalModel (m : Space (d+1) → ℝ) (δ γ : ℝ) where
  θ : Space d → ℝ
  μ : ℝ
  D : ℝ
  r : ℝ
  a : ℝ
  c : ℝ
  curved : μ ≠ 0
  bound : 1 ≤ D
  hr : 0 < r
  ha : 0 < a
  hc : 0 < c
  regular : ContDiff ℝ 1 θ
  slope : ∀ u, ‖u‖ ≤ r → ‖fderiv ℝ θ u‖ ≤ D * ‖u‖
  axis : ∀ t : ℝ, |t| ≤ r →
    |θ (t • EuclideanSpace.single (0 : Fin d) (1:ℝ)) - θ 0 - μ/2*t^2| ≤ D * |t| ^ (2+γ)
  symbol : SymbolEstimate m θ δ c D r a

end Stein
