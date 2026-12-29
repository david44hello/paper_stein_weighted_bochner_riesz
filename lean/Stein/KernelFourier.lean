-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.KernelPackets
public import Mathlib.MeasureTheory.Integral.Pi
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform ComplexConjugate
namespace Stein

/-! ## Product Fourier kernels

Coordinates are ordinary functions on a finite index type, equipped with
product Lebesgue measure. The physical wave has the positive sign. -/

/-- A plane wave in the convention `exp(2 π i x · ξ)`. -/
def planeWave {ι : Type*} [Fintype ι] (ξ x : ι → ℝ) : ℂ :=
  Real.fourierChar (∑ j, x j * ξ j)

variable {ι U : Type*} [Fintype ι] [MeasurableSpace U]

theorem planeWave_norm (ξ x : ι → ℝ) : ‖planeWave ξ x‖ = 1 :=
  Circle.norm_coe _

theorem planeWave_add (ξ ζ x : ι → ℝ) :
    planeWave (ξ + ζ) x = planeWave ξ x * planeWave ζ x := by
  simp only [planeWave, Pi.add_apply, mul_add, Finset.sum_add_distrib,
    AddChar.map_add_eq_mul, Circle.coe_mul]

theorem planeWave_sub (ξ ζ x : ι → ℝ) :
    planeWave (ξ - ζ) x = planeWave ξ x * conj (planeWave ζ x) := by
  simp only [planeWave, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
    AddChar.map_sub_eq_div, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]

theorem planeWave_eq_prod (ξ x : ι → ℝ) :
    planeWave ξ x = ∏ j, (Real.fourierChar (x j * ξ j) : ℂ) := by
  simp only [planeWave, Real.fourierChar_apply, Finset.mul_sum, Complex.ofReal_sum,
    Finset.sum_mul, Complex.exp_sum]

theorem isPacketPhase_planeWave {f : U → ι → ℝ} (hf : Measurable f) :
    IsPacketPhase (fun u => planeWave (f u)) where
  measurable := by
    change Measurable (fun z : U × (ι → ℝ) => planeWave (f z.1) z.2)
    simp only [planeWave, Real.fourierChar_apply]
    fun_prop
  norm u := planeWave_norm (f u)

/-- Scaling the one-dimensional bump contributes one Jacobian factor.
Conjugating the standard Fourier integral handles the positive wave sign
whenever the transform is real. -/
theorem integral_scaled_fourierChar {χ η : ℝ → ℝ}
    (hF : ∀ y, 𝓕 (fun x : ℝ => (χ x : ℂ)) y = (η y : ℂ)) {Z : ℝ} (hZ : 0 < Z) (b : ℝ) :
    (∫ x : ℝ, (χ (x / Z) : ℂ) * (Real.fourierChar (x * b) : ℂ)) = ↑(Z * η (Z * b)) := by
  have hs : (∫ x : ℝ, (Real.fourierChar (-(x * b)) : ℂ) * (χ (x / Z) : ℂ)) =
      ↑(Z * η (Z * b)) := by
    rw [Complex.ofReal_mul, ← hF, Real.fourier_real_eq_integral_exp_smul,
      ← Complex.real_smul, ← abs_of_pos hZ, ← Measure.integral_comp_div]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only
    rw [Real.fourierChar_apply, smul_eq_mul, abs_of_pos hZ]
    have hx : 2 * π * -(x * b) = -2 * π * (x / Z) * (Z * b) := by
      field_simp
    rw [hx]
  have h := congrArg (starRingEnd ℂ) hs
  rw [← integral_conj, Complex.conj_ofReal] at h
  simpa only [map_mul, Complex.conj_ofReal, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj,
    starRingEnd_self_apply, mul_comm] using h

/-- A tensor product of copies of the same window at independent scales. -/
def packetWindow (χ : ℝ → ℝ) (Z x : ι → ℝ) : ℝ :=
  ∏ j, χ (x j / Z j)

/-- Product kernel for η. The Fourier identity below assumes η is the transform of χ and all scales are positive. -/
def windowKernel (η : ℝ → ℝ) (Z ξ ζ : ι → ℝ) : ℝ :=
  (∏ j, Z j) * ∏ j, η (Z j * (ξ j - ζ j))

variable {χ η : ℝ → ℝ} {Z : ι → ℝ}

theorem integrable_packetWindow (hχ : Integrable χ) (hZ : ∀ j, 0 < Z j) :
    Integrable (packetWindow χ Z) :=
  Integrable.fintype_prod (μ := fun _ => volume) (f := fun j x => χ (x / Z j))
    (fun j => (integrable_comp_div_iff χ (hZ j).ne').2 hχ)

theorem integral_packetWindow_planeWave
    (hF : ∀ y, 𝓕 (fun x : ℝ => (χ x : ℂ)) y = (η y : ℂ))
    (hZ : ∀ j, 0 < Z j) (ξ ζ : ι → ℝ) :
    (∫ x, (packetWindow χ Z x : ℂ) * planeWave (ξ - ζ) x) =
      (windowKernel η Z ξ ζ : ℂ) := by
  simp_rw [packetWindow, Complex.ofReal_prod, planeWave_eq_prod, Pi.sub_apply,
    ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : ι => ℝ)
    (fun j x => (χ (x / Z j) : ℂ) * (Real.fourierChar (x * (ξ j - ζ j)) : ℂ))]
  unfold windowKernel
  rw [← Finset.prod_mul_distrib, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun j _ => integral_scaled_fourierChar hF (hZ j) _

/-- The real integral kernel evaluates exactly to the product of Fourier factors. -/
theorem packetKernel_planeWave (hχ : Integrable χ)
    (hF : ∀ y, 𝓕 (fun x : ℝ => (χ x : ℂ)) y = (η y : ℂ))
    (hZ : ∀ j, 0 < Z j) (ξ ζ : ι → ℝ) :
    packetKernel volume (packetWindow χ Z) (planeWave ξ) (planeWave ζ) =
      windowKernel η Z ξ ζ := by
  have hm : Continuous (planeWave (ξ - ζ)) := by
    unfold planeWave
    exact continuous_subtypeVal.comp (Real.continuous_fourierChar.comp (by fun_prop))
  have hi := ((integrable_packetWindow hχ hZ).ofReal (𝕜 := ℂ)).mul_bdd
    hm.aestronglyMeasurable (Eventually.of_forall fun x => (planeWave_norm (ξ - ζ) x).le)
  have hr : (∫ x, ((packetWindow χ Z x : ℂ) * planeWave (ξ - ζ) x).re) =
      (∫ x, (packetWindow χ Z x : ℂ) * planeWave (ξ - ζ) x).re := integral_re hi
  rw [integral_packetWindow_planeWave hF hZ, Complex.ofReal_re] at hr
  simpa only [packetKernel, packetPair, Complex.re_ofReal_mul, planeWave_sub] using hr


theorem windowKernel_nonneg (hη : ∀ y, 0 ≤ η y) (hZ : ∀ j, 0 ≤ Z j) (ξ ζ : ι → ℝ) :
    0 ≤ windowKernel η Z ξ ζ :=
  mul_nonneg (Finset.prod_nonneg fun j _ => hZ j) (Finset.prod_nonneg fun _ _ => hη _)

theorem windowKernel_lower {κ r : ℝ} (hκ : 0 ≤ κ) (hη : ∀ y, |y| ≤ r → κ ≤ η y)
    (hZ : ∀ j, 0 ≤ Z j) {ξ ζ : ι → ℝ} (h : ∀ j, |Z j * (ξ j - ζ j)| ≤ r) :
    (∏ j, Z j) * κ ^ Fintype.card ι ≤ windowKernel η Z ξ ζ := by
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun j _ => hZ j)
  simpa only [Finset.prod_const, Finset.card_univ] using
    Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : ι => κ)
      (fun _ _ => hκ) (fun j _ => hη _ (h j))

variable {ν : Measure U} [SFinite ν]

/-- Exact expansion with the tensor product of Fourier factors inside
the frequency integrals. The input densities may have either sign. -/
theorem weighted_fourier_expand {P : Type*} (s : Finset P)
    (g : P → U → ℝ) (f : P → U → ι → ℝ) (hχ : Integrable χ)
    (hF : ∀ y, 𝓕 (fun x : ℝ => (χ x : ℂ)) y = (η y : ℂ))
    (hZ : ∀ j, 0 < Z j) (hg : ∀ p ∈ s, Integrable (g p) ν)
    (hf : ∀ p ∈ s, Measurable (f p)) :
    (∫ x, packetWindow χ Z x *
      ‖∑ p ∈ s, wavePacket ν (g p) (fun u => planeWave (f p u)) x‖ ^ 2) =
      ∑ t ∈ s ×ˢ s, ∫ z, g t.1 z.1 * g t.2 z.2 *
        windowKernel η Z (f t.1 z.1) (f t.2 z.2) ∂ν.prod ν := by
  rw [weighted_wavePacket_expand s g (fun p u => planeWave (f p u))
    (integrable_packetWindow hχ hZ) hg (fun p hp => isPacketPhase_planeWave (hf p hp))]
  simp_rw [packetKernel_planeWave hχ hF hZ]

/-- Energy bound for arbitrary measurable frequency maps satisfying
the scaled difference estimates on colliding supports. -/
theorem energy_le_fourier (A : Finset ℝ) (B : Finset (ℝ × ℝ))
    (g : ℝ × ℝ × ℝ → U → ℝ) (f : ℝ × ℝ × ℝ → U → ι → ℝ)
    (hχ : Integrable χ) (hF : ∀ y, 𝓕 (fun x : ℝ => (χ x : ℂ)) y = (η y : ℂ))
    (hZ : ∀ j, 0 < Z j) (hη : ∀ y, 0 ≤ η y) {m κ r : ℝ}
    (hκ : 0 ≤ κ) (hη₀ : ∀ y, |y| ≤ r → κ ≤ η y)
    (hg : ∀ p ∈ pairs A B, Integrable (g p) ν)
    (hf : ∀ p ∈ pairs A B, Measurable (f p))
    (hg₀ : ∀ p ∈ pairs A B, ∀ u, 0 ≤ g p u)
    (hm : 0 ≤ m) (hmass : ∀ p ∈ pairs A B, m ≤ ∫ u, g p u ∂ν)
    (hclose : ∀ p ∈ pairs A B, ∀ q ∈ pairs A B, parabolaSum p = parabolaSum q →
      ∀ u, g p u ≠ 0 → ∀ v, g q v ≠ 0 →
        ∀ j, |Z j * (f p u j - f q v j)| ≤ r) :
    energy A B * ((∏ j, Z j) * κ ^ Fintype.card ι * m ^ 2) ≤
      ∫ x, packetWindow χ Z x *
        ‖∑ p ∈ pairs A B, wavePacket ν (g p) (fun u => planeWave (f p u)) x‖ ^ 2 := by
  have hZ₀ : ∀ j, 0 ≤ Z j := fun j => (hZ j).le
  refine energy_le_wavePacket A B g (fun p u => planeWave (f p u))
    (integrable_packetWindow hχ hZ) hg (fun p hp => isPacketPhase_planeWave (hf p hp))
    hg₀ hm (mul_nonneg (Finset.prod_nonneg fun j _ => hZ₀ j) (pow_nonneg hκ _)) hmass ?_ ?_
  · intro p _ q _ u _ v _
    rw [packetKernel_planeWave hχ hF hZ]
    exact windowKernel_nonneg hη hZ₀ _ _
  · intro p hp q hq he u hu v hv
    rw [packetKernel_planeWave hχ hF hZ]
    exact windowKernel_lower hκ hη₀ hZ₀ (hclose p hp q hq he u hu v hv)

end Stein
