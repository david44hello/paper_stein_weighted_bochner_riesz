-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Definitions
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

open scoped ContDiff RealInnerProductSpace

variable {d : ℕ}

def hor (x : Space (d+1)) : Space d := WithLp.toLp 2 (fun j : Fin d => x j.castSucc)

def vert (x : Space (d+1)) : ℝ := x (Fin.last d)

def joinCoord (u : Space d) (t : ℝ) : Space (d+1) :=
  WithLp.toLp 2 (Fin.snoc (fun i => u i) t)

def osc (t : ℝ) : ℂ := Real.fourierChar t

def wave (θ g : Space d → ℝ) (x : Space d) (t : ℝ) : ℂ :=
  ∫ u : Space d, (g u : ℂ) * osc (inner ℝ x u + t * θ u)

def phys (θ g : Space d → ℝ) (ψ : ℝ → ℝ) (T : ℝ) (x : Space (d+1)) : ℂ :=
  ((10 / T * ψ (10 / T * vert x) : ℝ) : ℂ) * wave θ g (hor x) (vert x - 10*T)

def freq (θ g : Space d → ℝ) (ψ : ℝ → ℝ) (T : ℝ) (ξ : Space (d+1)) : ℂ :=
  osc (-(10*T) * θ (hor ξ)) * (g (hor ξ) : ℂ) *
    𝓕 (fun u => (ψ u : ℂ)) (T / 10 * (vert ξ - θ (hor ξ)))

def verticalIntegral (m : Space (d+1) → ℝ) (θ : Space d → ℝ) (ψ : ℝ → ℝ)
    (T : ℝ) (u : Space d) (t : ℝ) : ℂ :=
  ∫ σ : ℝ, (m (joinCoord u (θ u + σ)) : ℂ) * osc ((10*T+t) * σ) *
    𝓕 (fun r => (ψ r : ℂ)) (T / 10 * σ)

def waveOut (m : Space (d+1) → ℝ) (θ g : Space d → ℝ) (ψ : ℝ → ℝ)
    (T : ℝ) (x : Space d) (t : ℝ) : ℂ :=
  ∫ u : Space d, (g u : ℂ) * osc (inner ℝ x u + t * θ u) * verticalIntegral m θ ψ T u t

def freqOut (m : Space (d+1) → ℝ) (θ g : Space d → ℝ) (ψ : ℝ → ℝ)
    (T : ℝ) : Space (d+1) → ℂ :=
  𝓕⁻ (fun ξ => (m ξ : ℂ) * freq θ g ψ T ξ)

def trunc (f : Space (d+1) → ℂ) (ρ : Space d → ℝ) (T : ℝ) (x : Space (d+1)) : ℂ :=
  (ρ (T⁻¹ • hor x) : ℂ) * f x

def tile (b : Space d → ℝ) (v : Space d) (h Y a : ℝ) (u : Space d) :=
  b (Y • (u - (h*a) • v))

def profile (A : Finset ℝ) (b : Space d → ℝ) (v : Space d) (h Y : ℝ) (u : Space d) :=
  ∑ a ∈ A, tile b v h Y a u

structure PacketBump (b : Space d → ℝ) (z : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ b
  inside : tsupport b ⊆ Metric.closedBall 0 (z/2)
  nonneg : ∀ x, 0 ≤ b x
  mass : 0 < ∫ x, b x

structure Pulse (ψ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  inside : tsupport ψ ⊆ Icc (-1 : ℝ) 1
  nonneg : ∀ x, 0 ≤ ψ x
  mass : ∫ x in Icc (-1 : ℝ) 1, ψ x = 1

structure Cutoff (ρ : Space d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  inside : tsupport ρ ⊆ Metric.closedBall 0 20
  range : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ 1
  flat : ∀ x, ‖x‖ ≤ 15 → ρ x = 1

/-- Vertical symbol bounds in graph coordinates. The size of the first order
coefficient is absorbed into c. -/
structure SymbolEstimate (m : Space (d+1) → ℝ) (θ : Space d → ℝ)
    (δ c D r a : ℝ) : Prop where
  measurable : Measurable m
  range : ∀ x, 0 ≤ m x ∧ m x ≤ 1
  below : ∀ u, ‖u‖ ≤ r → ∀ σ : ℝ, -a ≤ σ → σ < 0 → m (joinCoord u (θ u + σ)) = 0
  above : ∀ u, ‖u‖ ≤ r → ∀ σ : ℝ, 0 < σ → σ ≤ a →
    |m (joinCoord u (θ u + σ)) - c * σ ^ δ| ≤ D * (‖u‖ + σ) * σ ^ δ

end Stein
