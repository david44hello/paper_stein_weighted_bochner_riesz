-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Definitions
import Stein.Theorems
import Stein.Reverse

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform ContDiff
namespace Stein

/-- Theorem 1.1. Given the configurations of Proposition 2.3 for fixed C > 1
and c₀ > 0, put α = log 2 / log C. For n ≥ 2, δ ≥ 0 and s ≥ 1 satisfying
6δ + (1 − 1/s) < α, there are smooth nonzero tests for the Euclidean multiplier
with loss against oriented boxes at every sufficiently large radius R.
The power (α − 6δ − (1 − 1/s))/6 doubles along 336 C^(3k) for all sufficiently
large k = 2^j, j ≥ 1. The constants and thresholds are uniform in s. -/
theorem theorem_1_1 :
    ∀ {C c₀ : ℝ}, CFKOZZ C c₀ → ∀ (n : ℕ), 2 ≤ n → ∀ δ : ℝ, 0 ≤ δ →
      Loss (ballSymbol n δ) rectMax C 3 336 δ :=
  euclidean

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
          ∀ x, lineMax w x ≤ rectMax w x ∧ rectMax w x ≤ 2*n*lineMax w x) :=
  by
    intro C c₀ h
    obtain ⟨ha,hb,hc,hd,hl⟩ := stein h
    refine ⟨ha,hb,hc,hd,fun n hn δ hδ => ⟨hl n hn δ hδ,?_,?_⟩⟩
    · intro s hs he K
      exact Loss.failure (hl n hn δ hδ) (fun _ hw => lineMax_nonneg hw)
        (by norm_num) hs (by linarith) K
    · exact fun _ hw hk hp x =>
        ⟨lineMax_le_rectMax hn hw hk hp x, rectMax_le_lineMax hn hw hk hp x⟩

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
          Loss (domainSymbol Ω) lineMax C (patchDegree β smooth) κ 0 :=
  by
    intro C c₀ hc n hn β hb hb₁ smooth Ω hΩ hpatch
    obtain ⟨κ,hκ,h⟩ := domains hc n hn β hb hb₁ smooth Ω hΩ hpatch
    exact ⟨κ,hκ,h,line_loss hn h (zero_lt_one.trans hc.1) (zero_lt_one.trans_le hκ)⟩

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
            Loss (bodySymbol K sq δ) lineMax C (patchDegree β smooth) κ δ :=
  by
    intro C c₀ hc n hn β hb hb₁ smooth K hK hcv ho hpatch δ hδ sq
    obtain ⟨κ,hκ,h⟩ := convex_bodies hc n hn β hb hb₁ smooth K hK hcv ho hpatch δ hδ sq
    exact ⟨κ,hκ,h,line_loss hn h (zero_lt_one.trans hc.1) (zero_lt_one.trans_le hκ)⟩

end Stein
