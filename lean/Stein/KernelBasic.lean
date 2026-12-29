-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Definitions
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform ComplexConjugate
namespace Stein

/-! ## Real parts of weighted packet correlations

Only entrywise nonnegativity is used to discard noncolliding pairs. Positive
semidefiniteness of the Gram matrix alone would not license that step. -/

variable {X ι : Type*} [MeasurableSpace X]

/-- Real cross term in a weighted square. -/
def packetPair (w : X → ℝ) (f g : X → ℂ) (x : X) : ℝ :=
  w x * (f x * conj (g x)).re

/-- Integrated cross term, with the real part taken before integration. -/
def packetKernel (μ : Measure X) (w : X → ℝ) (f g : X → ℂ) : ℝ :=
  ∫ x, packetPair w f g x ∂μ

omit [MeasurableSpace X] in
theorem weighted_sq_eq_sum (s : Finset ι) (w : X → ℝ) (F : ι → X → ℂ) (x : X) :
    w x * ‖∑ p ∈ s, F p x‖ ^ 2 =
      ∑ t ∈ s ×ˢ s, packetPair w (F t.1) (F t.2) x := by
  have h (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [h, map_sum, Finset.sum_mul, Finset.sum_product]
  simp only [Finset.mul_sum, Complex.re_sum, packetPair]

variable {μ : Measure X} {w : X → ℝ}

theorem integrable_weighted_sq (s : Finset ι) (F : ι → X → ℂ)
    (h : ∀ p ∈ s, ∀ q ∈ s, Integrable (packetPair w (F p) (F q)) μ) :
    Integrable (fun x => w x * ‖∑ p ∈ s, F p x‖ ^ 2) μ := by
  simp_rw [weighted_sq_eq_sum]
  exact integrable_finsetSum _ fun t ht =>
    h _ (Finset.mem_product.mp ht).1 _ (Finset.mem_product.mp ht).2

/-- Expand the weighted square into ordered pairs of packets. -/
theorem weighted_sq_expand (s : Finset ι) (F : ι → X → ℂ)
    (h : ∀ p ∈ s, ∀ q ∈ s, Integrable (packetPair w (F p) (F q)) μ) :
    (∫ x, w x * ‖∑ p ∈ s, F p x‖ ^ 2 ∂μ) =
      ∑ t ∈ s ×ˢ s, packetKernel μ w (F t.1) (F t.2) := by
  simp_rw [weighted_sq_eq_sum]
  exact integral_finsetSum _ fun t ht =>
    h _ (Finset.mem_product.mp ht).1 _ (Finset.mem_product.mp ht).2

/-- Keep an arbitrary family of good pairs. Only the discarded terms
need to be nonnegative. -/
theorem card_mul_le_weighted_sq (s : Finset ι) (F : ι → X → ℂ)
    {D : Finset (ι × ι)} (hD : D ⊆ s ×ˢ s) {C : ℝ}
    (h : ∀ p ∈ s, ∀ q ∈ s, Integrable (packetPair w (F p) (F q)) μ)
    (hn : ∀ t ∈ s ×ˢ s, t ∉ D → 0 ≤ packetKernel μ w (F t.1) (F t.2))
    (hl : ∀ t ∈ D, C ≤ packetKernel μ w (F t.1) (F t.2)) :
    D.card * C ≤ ∫ x, w x * ‖∑ p ∈ s, F p x‖ ^ 2 ∂μ := by
  rw [weighted_sq_expand s F h]
  calc
    _ = ∑ _t ∈ D, C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ D, packetKernel μ w (F t.1) (F t.2) := Finset.sum_le_sum hl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hD hn

/-- The energy bound for the packets indexed by the arithmetic configuration. -/
theorem energy_le_weighted_sq (A : Finset ℝ) (B : Finset (ℝ × ℝ))
    (F : ℝ × ℝ × ℝ → X → ℂ) {C : ℝ}
    (h : ∀ p ∈ pairs A B, ∀ q ∈ pairs A B, Integrable (packetPair w (F p) (F q)) μ)
    (hn : ∀ p ∈ pairs A B, ∀ q ∈ pairs A B, 0 ≤ packetKernel μ w (F p) (F q))
    (hl : ∀ p ∈ pairs A B, ∀ q ∈ pairs A B, parabolaSum p = parabolaSum q →
      C ≤ packetKernel μ w (F p) (F q)) :
    energy A B * C ≤ ∫ x, w x * ‖∑ p ∈ pairs A B, F p x‖ ^ 2 ∂μ := by
  apply card_mul_le_weighted_sq (pairs A B) F (D := collisions A B) (Finset.filter_subset _ _) h
  · intro t ht _
    exact hn _ (Finset.mem_product.mp ht).1 _ (Finset.mem_product.mp ht).2
  · intro t ht
    obtain ⟨ht, he⟩ := Finset.mem_filter.mp ht
    exact hl _ (Finset.mem_product.mp ht).1 _ (Finset.mem_product.mp ht).2 he

/-- Restore a varying multiplier bounded below on the nonzero weight. -/
theorem weighted_sq_mul_lower {f a : X → ℂ} {c : ℝ}
    (hw : ∀ x, 0 ≤ w x) (hc : 0 ≤ c) (ha : ∀ x, w x ≠ 0 → c ≤ ‖a x‖ ^ 2)
    (hi : Integrable (fun x => w x * ‖a x * f x‖ ^ 2) μ) :
    c * (∫ x, w x * ‖f x‖ ^ 2 ∂μ) ≤ ∫ x, w x * ‖a x * f x‖ ^ 2 ∂μ := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg ?_ hi ?_
  · exact Eventually.of_forall fun x => mul_nonneg hc (mul_nonneg (hw x) (sq_nonneg _))
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : w x = 0
    · simp [hx]
    · simp only [norm_mul, mul_pow]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ha x hx) (sq_nonneg _)) (hw x)

end Stein
