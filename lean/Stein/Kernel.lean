-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.KernelFourier
public import Stein.KernelBump
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform ComplexConjugate
namespace Stein

/-! ## The oscillatory weight

A translation of the frequency map factors out as a plane wave.
This turns the sum over `B` into the exponential sum in the weight. -/

variable {ι U : Type*} [Fintype ι] [MeasurableSpace U] {ν : Measure U}

/-- A graph extension integral with general frequency map `ξ`. -/
def packetExtension (ν : Measure U) (g : U → ℝ) (ξ : U → ι → ℝ) :=
  wavePacket ν g (fun u => planeWave (ξ u))

/-- The window times the squared modulus of a finite exponential sum. -/
def packetWeight (B : Finset (ℝ × ℝ)) (χ : ℝ → ℝ) (Z : ι → ℝ)
    (ζ : ℝ × ℝ → ι → ℝ) (x : ι → ℝ) : ℝ :=
  packetWindow χ Z x * ‖∑ b ∈ B, planeWave (ζ b) x‖ ^ 2

theorem packetWeight_nonneg (B : Finset (ℝ × ℝ)) {χ : ℝ → ℝ} (hχ : ∀ y, 0 ≤ χ y)
    (Z : ι → ℝ) (ζ : ℝ × ℝ → ι → ℝ) (x : ι → ℝ) :
    0 ≤ packetWeight B χ Z ζ x :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => hχ _) (sq_nonneg _)

theorem packetExtension_add (ν : Measure U) (g : U → ℝ) (ξ : U → ι → ℝ)
    (z x : ι → ℝ) :
    packetExtension ν g (fun u => ξ u + z) x =
      packetExtension ν g ξ x * planeWave z x := by
  simp only [packetExtension, wavePacket, planeWave_add, ← mul_assoc, integral_mul_const]

theorem packetExtension_sum (A : Finset ℝ) (g : ℝ → U → ℝ) (ξ : U → ι → ℝ)
    (hg : ∀ a ∈ A, Integrable (g a) ν) (hξ : Measurable ξ) (x : ι → ℝ) :
    packetExtension ν (fun u => ∑ a ∈ A, g a u) ξ x =
      ∑ a ∈ A, packetExtension ν (g a) ξ x := by
  simp only [packetExtension, wavePacket, Complex.ofReal_sum, Finset.sum_mul]
  exact integral_finsetSum _ fun a ha => (isPacketPhase_planeWave hξ).integrable (hg a ha) x

theorem packetWeight_mul_sq (B : Finset (ℝ × ℝ)) (χ : ℝ → ℝ) (Z : ι → ℝ)
    (ζ : ℝ × ℝ → ι → ℝ) (ν : Measure U) (g : U → ℝ) (ξ : U → ι → ℝ) (x : ι → ℝ) :
    packetWeight B χ Z ζ x * ‖packetExtension ν g ξ x‖ ^ 2 =
      packetWindow χ Z x * ‖∑ b ∈ B, packetExtension ν g (fun u => ξ u + ζ b) x‖ ^ 2 := by
  simp_rw [packetExtension_add, ← Finset.mul_sum, norm_mul, mul_pow, packetWeight]
  ring

theorem packetWeight_mul_sum_sq (A : Finset ℝ) (B : Finset (ℝ × ℝ))
    (χ : ℝ → ℝ) (Z : ι → ℝ) (ζ : ℝ × ℝ → ι → ℝ) (g : ℝ → U → ℝ) (ξ : U → ι → ℝ)
    (hg : ∀ a ∈ A, Integrable (g a) ν) (hξ : Measurable ξ) (x : ι → ℝ) :
    packetWeight B χ Z ζ x * ‖packetExtension ν (fun u => ∑ a ∈ A, g a u) ξ x‖ ^ 2 =
      packetWindow χ Z x *
        ‖∑ p ∈ pairs A B, packetExtension ν (g p.1) (fun u => ξ u + ζ p.2) x‖ ^ 2 := by
  rw [packetWeight, packetExtension_sum A g ξ hg hξ, pairs, Finset.sum_product]
  simp_rw [packetExtension_add, ← Finset.mul_sum, ← Finset.sum_mul, norm_mul, mul_pow]
  ring

variable [SFinite ν] {χ η : ℝ → ℝ} {Z : ι → ℝ}

/-- Equation (kernel-expand) for a general extension, prior to decomposing
the frequency density into bumps. The outer sum runs over ordered pairs in B. -/
theorem kernel_expand (B : Finset (ℝ × ℝ)) (ζ : ℝ × ℝ → ι → ℝ)
    (g : U → ℝ) (ξ : U → ι → ℝ) (hχ : Integrable χ)
    (hF : ∀ y, 𝓕 (fun x : ℝ => (χ x : ℂ)) y = (η y : ℂ))
    (hZ : ∀ j, 0 < Z j) (hg : Integrable g ν) (hξ : Measurable ξ) :
    (∫ x, packetWeight B χ Z ζ x * ‖packetExtension ν g ξ x‖ ^ 2) =
      ∑ t ∈ B ×ˢ B, ∫ z, g z.1 * g z.2 *
        windowKernel η Z (ξ z.1 + ζ t.1) (ξ z.2 + ζ t.2) ∂ν.prod ν := by
  simp_rw [packetWeight_mul_sq]
  exact weighted_fourier_expand B (fun _ => g) (fun b u => ξ u + ζ b) hχ hF hZ
    (fun _ _ => hg) (fun _ _ => hξ.add measurable_const)

theorem integrable_weighted_extension_sq (B : Finset (ℝ × ℝ)) (ζ : ℝ × ℝ → ι → ℝ)
    {g : U → ℝ} {ξ : U → ι → ℝ} (hχ : Integrable χ)
    (hZ : ∀ j, 0 < Z j) (hg : Integrable g ν) (hξ : Measurable ξ) :
    Integrable (fun x => packetWeight B χ Z ζ x * ‖packetExtension ν g ξ x‖ ^ 2) := by
  simp_rw [packetWeight_mul_sq]
  have hp (b) := isPacketPhase_planeWave (hξ.add (measurable_const (a := ζ b)))
  exact integrable_weighted_sq B (fun b => packetExtension ν g (fun u => ξ u + ζ b))
    (fun b _ c _ => integrable_packetPair_wavePacket
      (integrable_packetWindow hχ hZ) hg hg (hp b) (hp c))

/-- Energy lower bound in the original weighted integral, with a single
extension of a sum of bumps and the exponential sum in the weight. -/
theorem energy_le_weighted_extension (A : Finset ℝ) (B : Finset (ℝ × ℝ))
    (ζ : ℝ × ℝ → ι → ℝ) (g : ℝ → U → ℝ) (ξ : U → ι → ℝ)
    (hχ : Integrable χ) (hF : ∀ y, 𝓕 (fun x : ℝ => (χ x : ℂ)) y = (η y : ℂ))
    (hZ : ∀ j, 0 < Z j) (hη : ∀ y, 0 ≤ η y) {m κ r : ℝ}
    (hκ : 0 ≤ κ) (hη₀ : ∀ y, |y| ≤ r → κ ≤ η y)
    (hg : ∀ a ∈ A, Integrable (g a) ν) (hξ : Measurable ξ)
    (hg₀ : ∀ a ∈ A, ∀ u, 0 ≤ g a u)
    (hm : 0 ≤ m) (hmass : ∀ a ∈ A, m ≤ ∫ u, g a u ∂ν)
    (hclose : ∀ p ∈ pairs A B, ∀ q ∈ pairs A B, parabolaSum p = parabolaSum q →
      ∀ u, g p.1 u ≠ 0 → ∀ v, g q.1 v ≠ 0 →
        ∀ j, |Z j * ((ξ u + ζ p.2) j - (ξ v + ζ q.2) j)| ≤ r) :
    energy A B * ((∏ j, Z j) * κ ^ Fintype.card ι * m ^ 2) ≤
      ∫ x, packetWeight B χ Z ζ x *
        ‖packetExtension ν (fun u => ∑ a ∈ A, g a u) ξ x‖ ^ 2 := by
  simp_rw [packetWeight_mul_sum_sq A B χ Z ζ g ξ hg hξ]
  exact energy_le_fourier A B (fun p => g p.1) (fun p u => ξ u + ζ p.2)
    hχ hF hZ hη hκ hη₀ (fun _ hp => hg _ (Finset.mem_product.mp hp).1)
    (fun _ _ => hξ.add measurable_const) (fun _ hp => hg₀ _ (Finset.mem_product.mp hp).1)
    hm (fun _ hp => hmass _ (Finset.mem_product.mp hp).1) hclose

end Stein
