-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Kernel
public import Stein.Packet
public import Stein.Xray
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform ComplexConjugate
namespace Stein

/-! ## Specialization to the graph extension and the X-ray weight

Physical space uses the Euclidean norm and the last coordinate is time.
The product kernel is evaluated after translating time by `t₀` and passing
to ordinary coordinates, both of which preserve volume. -/

/-- Real part of the one-dimensional Fourier transform of the window. -/
def kernelEta (χ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (𝓕 (fun t : ℝ => (χ t : ℂ)) s).re

/-- Reality of the transform follows from evenness of the real window. -/
theorem fourier_eq_kernelEta {χ : ℝ → ℝ} (he : Function.Even χ) (s : ℝ) :
    𝓕 (fun t : ℝ => (χ t : ℂ)) s = (kernelEta χ s : ℂ) := by
  symm
  apply Complex.conj_eq_iff_re.mp
  rw [Real.fourier_eq, ← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self _ volume]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  simp only [Real.inner_apply, neg_mul, neg_neg, he t, Circle.smul_def, smul_eq_mul,
    map_mul, Complex.conj_ofReal, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj,
    starRingEnd_self_apply]

variable {d : ℕ}

/-- Ambient coordinates relative to the centre time. -/
def kernelPoint (t₀ : ℝ) (x : Space (d+1)) : Fin (d+1) → ℝ :=
  WithLp.ofLp x - Fin.snoc (fun _ : Fin d => (0 : ℝ)) t₀

theorem integral_kernelPoint (t₀ : ℝ) (f : (Fin (d+1) → ℝ) → ℝ) :
    (∫ x : Space (d+1), f (kernelPoint t₀ x)) = ∫ y, f y := by
  let v : Fin (d+1) → ℝ := Fin.snoc (fun _ => (0 : ℝ)) t₀
  exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin (d+1))).integral_comp' (fun y => f (y - v))).trans (integral_sub_right_eq_self f v)

/-- Product scales in the order of the coordinates in `xrayWeight`. -/
def kernelScales (d : ℕ) (Y T : ℝ) : Fin (d+1) → ℝ :=
  Fin.snoc (fun _ => Y) T

/-- Frequency coordinates of a point on the graph. -/
def kernelGraph (θ : Space d → ℝ) (u : Space d) : Fin (d+1) → ℝ :=
  Fin.snoc (fun j => u j) (θ u)

theorem measurable_kernelGraph {θ : Space d → ℝ} (hθ : Continuous θ) :
    Measurable (kernelGraph θ) := by
  refine Measurable.of_eval fun j => ?_
  cases j using Fin.lastCases with
  | last => simpa only [kernelGraph, Fin.snoc_last] using hθ.measurable
  | cast j =>
    simp only [kernelGraph, Fin.snoc_castSucc]
    fun_prop

theorem kernelScales_pos {Y T : ℝ} (hY : 0 < Y) (hT : 0 < T) (j : Fin (d+1)) :
    0 < kernelScales d Y T j := by
  cases j using Fin.lastCases <;> simp [kernelScales, hY, hT]

theorem prod_kernelScales (d : ℕ) (Y T : ℝ) :
    ∏ j, kernelScales d Y T j = Y ^ d * T := by
  rw [Fin.prod_univ_castSucc]
  simp [kernelScales]

theorem planeWave_snoc (u : Space d) (s t₀ : ℝ) (x : Space (d+1)) :
    planeWave (Fin.snoc (fun j => u j) s) (kernelPoint t₀ x) =
      osc (inner ℝ (hor x) u + (vert x - t₀) * s) := by
  rw [planeWave, Fin.sum_univ_castSucc, PiLp.inner_apply]
  simp only [kernelPoint, Pi.sub_apply, Fin.snoc_castSucc, sub_zero, Fin.snoc_last, osc,
    hor, vert, Real.inner_apply, WithLp.ofLp_toLp]

theorem packetExtension_eq_wave (θ g : Space d → ℝ) (t₀ : ℝ) (x : Space (d+1)) :
    packetExtension volume g (kernelGraph θ) (kernelPoint t₀ x) =
      wave θ g (hor x) (vert x - t₀) := by
  simp only [packetExtension, wavePacket, kernelGraph, planeWave_snoc, wave]

variable [NeZero d]

/-- The first unit coordinate vector in the spatial variables. -/
abbrev kernelE1 (d : ℕ) [NeZero d] : Space d := EuclideanSpace.single (0 : Fin d) 1

/-- Translation of graph frequencies by one term of the X-ray exponential sum. -/
def kernelShift (d : ℕ) [NeZero d] (μ h : ℝ) (z : ℝ × ℝ) : Fin (d+1) → ℝ :=
  Fin.snoc (fun j => ((h * z.1) • kernelE1 d) j) (μ / 2 * h ^ 2 * z.2)

theorem planeWave_kernelShift (μ h t₀ : ℝ) (z : ℝ × ℝ) (x : Space (d+1)) :
    planeWave (kernelShift d μ h z) (kernelPoint t₀ x) =
      (Real.fourierChar (h * z.1 * x 0 + μ / 2 * h ^ 2 * z.2 * (x (Fin.last d) - t₀)) : ℂ) := by
  rw [kernelShift, planeWave_snoc, inner_smul_right, kernelE1, EuclideanSpace.inner_single_right]
  simp only [hor, WithLp.ofLp_toLp, Fin.castSucc_zero, conj_trivial, one_mul, vert, osc]
  rw [mul_comm (x (Fin.last d) - t₀)]

theorem packetWeight_eq_xrayWeight (χ : ℝ → ℝ) (B : Finset (ℝ × ℝ))
    (μ h Y T t₀ : ℝ) (x : Space (d+1)) :
    packetWeight B χ (kernelScales d Y T) (kernelShift d μ h) (kernelPoint t₀ x) =
      xrayWeight χ B μ h Y T t₀ x := by
  rw [packetWeight, packetWindow, Fin.prod_univ_castSucc]
  simp_rw [planeWave_kernelShift]
  simp only [kernelScales, kernelPoint, Pi.sub_apply, Fin.snoc_castSucc, Fin.snoc_last,
    sub_zero, xrayWeight, xrayWave]
  rw [mul_comm _ (χ _)]

/-- Pull back the weighted extension, including its integrator and time shift. -/
theorem integral_wave_xrayWeight (B : Finset (ℝ × ℝ))
    (θ g : Space d → ℝ) (χ : ℝ → ℝ) (μ h Y T t₀ : ℝ) :
    (∫ x : Space (d+1), ‖wave θ g (hor x) (vert x - t₀)‖ ^ 2 *
      xrayWeight χ B μ h Y T t₀ x) =
    ∫ y, packetWeight B χ (kernelScales d Y T) (kernelShift d μ h) y *
      ‖packetExtension volume g (kernelGraph θ) y‖ ^ 2 := by
  rw [← integral_kernelPoint t₀]
  simp_rw [packetWeight_eq_xrayWeight, packetExtension_eq_wave, mul_comm]

/-- Absolute integrability of the same weighted square, without any
Fourier sign condition. -/
theorem integrable_wave_xrayWeight (B : Finset (ℝ × ℝ))
    {θ g : Space d → ℝ} {χ : ℝ → ℝ} {Y T : ℝ} (μ h t₀ : ℝ)
    (hχ : Integrable χ) (hθ : Continuous θ) (hg : Integrable g)
    (hY : 0 < Y) (hT : 0 < T) :
    Integrable (fun x : Space (d+1) => ‖wave θ g (hor x) (vert x - t₀)‖ ^ 2 *
      xrayWeight χ B μ h Y T t₀ x) := by
  let v : Fin (d+1) → ℝ := Fin.snoc (fun _ => (0 : ℝ)) t₀
  have hi := integrable_weighted_extension_sq B (kernelShift d μ h)
    hχ (kernelScales_pos hY hT) hg (measurable_kernelGraph hθ)
  have hc : Integrable (fun x : Space (d+1) =>
      packetWeight B χ (kernelScales d Y T) (kernelShift d μ h) (kernelPoint t₀ x) *
        ‖packetExtension volume g (kernelGraph θ) (kernelPoint t₀ x)‖ ^ 2) :=
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin (d+1))).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2
      (hi.comp_sub_right v)
  simpa only [packetWeight_eq_xrayWeight, packetExtension_eq_wave, mul_comm] using hc

theorem kernelGraph_sub_last (θ : Space d → ℝ) (μ h : ℝ)
    (u v : Space d) (z w : ℝ × ℝ) :
    (kernelGraph θ u + kernelShift d μ h z) (Fin.last d) -
      (kernelGraph θ v + kernelShift d μ h w) (Fin.last d) =
      θ u - θ v + μ / 2 * h ^ 2 * (z.2 - w.2) := by
  simp only [kernelGraph, kernelShift, Pi.add_apply, Fin.snoc_last]
  ring

theorem kernelGraph_sub_castSucc (θ : Space d → ℝ) (μ h : ℝ)
    (u v : Space d) (z w : ℝ × ℝ) (j : Fin d) :
    (kernelGraph θ u + kernelShift d μ h z) j.castSucc -
      (kernelGraph θ v + kernelShift d μ h w) j.castSucc =
      (u - v + (h * (z.1 - w.1)) • kernelE1 d) j := by
  simp only [kernelGraph, kernelShift, Pi.add_apply, Fin.snoc_castSucc,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Separate the vertical Fourier factor from the spatial ones. Only the
first spatial coordinate sees the modulation. -/
theorem windowKernel_graph (η : ℝ → ℝ) (θ : Space d → ℝ)
    (μ h Y T : ℝ) (u v : Space d) (z w : ℝ × ℝ) :
    windowKernel η (kernelScales d Y T)
      (kernelGraph θ u + kernelShift d μ h z) (kernelGraph θ v + kernelShift d μ h w) =
    Y ^ d * T * η (T * (θ u - θ v + μ / 2 * h ^ 2 * (z.2 - w.2))) *
      ∏ j, η (Y * ((u - v + (h * (z.1 - w.1)) • kernelE1 d) j)) := by
  rw [windowKernel, prod_kernelScales, Fin.prod_univ_castSucc]
  simp only [kernelScales, Fin.snoc_last, Fin.snoc_castSucc, kernelGraph_sub_last,
    kernelGraph_sub_castSucc]
  ring

/-- The double-integral expansion for the actual wave and X-ray weight. -/
theorem wave_xrayWeight_expand (B : Finset (ℝ × ℝ))
    {θ g : Space d → ℝ} {χ : ℝ → ℝ} {Y T : ℝ} (μ h t₀ : ℝ)
    (hχ : Integrable χ) (he : Function.Even χ) (hθ : Continuous θ) (hg : Integrable g)
    (hY : 0 < Y) (hT : 0 < T) :
    (∫ x : Space (d+1), ‖wave θ g (hor x) (vert x - t₀)‖ ^ 2 *
      xrayWeight χ B μ h Y T t₀ x) =
      ∑ t ∈ B ×ˢ B, ∫ z : Space d × Space d, g z.1 * g z.2 *
        windowKernel (kernelEta χ) (kernelScales d Y T)
          (kernelGraph θ z.1 + kernelShift d μ h t.1)
          (kernelGraph θ z.2 + kernelShift d μ h t.2) ∂volume.prod volume := by
  rw [integral_wave_xrayWeight]
  exact kernel_expand B _ g (kernelGraph θ) hχ (fourier_eq_kernelEta he)
    (kernelScales_pos hY hT) hg (measurable_kernelGraph hθ)

/-- Pass from the two geometric matching inequalities to the entrywise
frequency bounds used by the product Fourier kernel. -/
theorem kernel_close {θ : Space d → ℝ} {u v : Space d} {z w : ℝ × ℝ} {μ h Y T r : ℝ}
    (hY : 0 < Y) (hT : 0 < T)
    (hs : Y * ‖u - v + (h * (z.1 - w.1)) • kernelE1 d‖ ≤ r)
    (ht : T * |θ u - θ v + μ / 2 * h ^ 2 * (z.2 - w.2)| ≤ r)
    (j : Fin (d+1)) :
    |kernelScales d Y T j * ((kernelGraph θ u + kernelShift d μ h z) j -
      (kernelGraph θ v + kernelShift d μ h w) j)| ≤ r := by
  cases j using Fin.lastCases with
  | last =>
    rw [kernelGraph_sub_last, abs_mul, kernelScales, Fin.snoc_last, abs_of_pos hT]
    exact ht
  | cast j =>
    rw [kernelGraph_sub_castSucc, abs_mul, kernelScales, Fin.snoc_castSucc, abs_of_pos hY,
      ← Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ j) hY.le).trans hs

variable {θ b : Space d → ℝ} {χ : ℝ → ℝ} {μ h Y T r κ mass : ℝ}

/-- The geometric input only concerns colliding pairs on the nonzero sets
of their own tiles. -/
def KernelMatch (A : Finset ℝ) (B : Finset (ℝ × ℝ)) (θ b : Space d → ℝ)
    (μ h Y T r : ℝ) : Prop :=
  ∀ p ∈ pairs A B, ∀ q ∈ pairs A B, parabolaSum p = parabolaSum q →
    ∀ u, tile b (kernelE1 d) h Y p.1 u ≠ 0 →
    ∀ v, tile b (kernelE1 d) h Y q.1 v ≠ 0 →
    Y * ‖u - v + (h * (p.2.1 - q.2.1)) • kernelE1 d‖ ≤ r ∧
    T * |θ u - θ v + μ / 2 * h ^ 2 * (p.2.2 - q.2.2)| ≤ r

open scoped ComplexOrder in
/-- A nonnegative complex Fourier transform is automatically real.
This version requires neither symmetry nor compact support of the window. -/
theorem kernelBound_of_fourier_nonneg (A : Finset ℝ) (B : Finset (ℝ × ℝ)) (t₀ : ℝ)
    (hχ : Integrable χ) (hpos : ∀ s, (0 : ℂ) ≤ 𝓕 (fun t : ℝ => (χ t : ℂ)) s)
    (hl : ∀ s, |s| ≤ r → κ ≤ kernelEta χ s)
    (hY : 0 < Y) (hT : 0 < T) (hκ : 0 ≤ κ) (hm : 0 ≤ mass)
    (hθ : Continuous θ) (hb : ∀ u, 0 ≤ b u)
    (hi : ∀ a ∈ A, Integrable (tile b (kernelE1 d) h Y a))
    (hmass : ∀ a ∈ A, mass ≤ ∫ u, tile b (kernelE1 d) h Y a u)
    (hmatch : KernelMatch A B θ b μ h Y T r) :
    energy A B * (κ ^ (d+1) * Y ^ d * T * mass ^ 2) ≤
      ∫ x : Space (d+1), ‖wave θ (profile A b (kernelE1 d) h Y) (hor x) (vert x - t₀)‖ ^ 2 *
        xrayWeight χ B μ h Y T t₀ x := by
  have hn : ∀ s, 0 ≤ kernelEta χ s := fun s => (Complex.nonneg_iff.mp (hpos s)).1
  have hF (s : ℝ) : 𝓕 (fun t : ℝ => (χ t : ℂ)) s = (kernelEta χ s : ℂ) :=
    (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr
      (Complex.nonneg_iff.mp (hpos s)).2.symm)).symm
  rw [integral_wave_xrayWeight]
  have bound := energy_le_weighted_extension A B (kernelShift d μ h)
    (tile b (kernelE1 d) h Y) (kernelGraph θ) hχ hF
    (kernelScales_pos hY hT) hn hκ hl hi (measurable_kernelGraph hθ)
    (fun _ _ _ => hb _) hm hmass (fun p hp q hq heq u hu v hv =>
      let hclose := hmatch p hp q hq heq u hu v hv
      kernel_close (θ := θ) (u := u) (v := v) (z := p.2) (w := q.2) (μ := μ) (h := h)
        hY hT hclose.1 hclose.2)
  rw [prod_kernelScales, Fintype.card_fin, mul_comm (Y ^ d * T), ← mul_assoc (κ ^ (d+1))] at bound
  exact bound

/-- For an integrable even window, assume kernelEta is nonnegative everywhere and at least κ on |s| ≤ r. -/
theorem kernelBound_of_integrable (A : Finset ℝ) (B : Finset (ℝ × ℝ)) (t₀ : ℝ)
    (hχ : Integrable χ) (he : Function.Even χ)
    (hn : ∀ s, 0 ≤ kernelEta χ s) (hl : ∀ s, |s| ≤ r → κ ≤ kernelEta χ s)
    (hY : 0 < Y) (hT : 0 < T) (hκ : 0 ≤ κ) (hm : 0 ≤ mass)
    (hθ : Continuous θ) (hb : ∀ u, 0 ≤ b u)
    (hi : ∀ a ∈ A, Integrable (tile b (kernelE1 d) h Y a))
    (hmass : ∀ a ∈ A, mass ≤ ∫ u, tile b (kernelE1 d) h Y a u)
    (hmatch : KernelMatch A B θ b μ h Y T r) :
    energy A B * (κ ^ (d+1) * Y ^ d * T * mass ^ 2) ≤
      ∫ x : Space (d+1), ‖wave θ (profile A b (kernelE1 d) h Y) (hor x) (vert x - t₀)‖ ^ 2 *
        xrayWeight χ B μ h Y T t₀ x := by
  refine kernelBound_of_fourier_nonneg A B t₀ hχ ?_ hl hY hT hκ hm hθ hb hi hmass hmatch
  intro s
  rw [fourier_eq_kernelEta he, Complex.nonneg_iff]
  exact ⟨hn s, rfl⟩

/-- The kernel lower bound for `profile`, `wave` and `xrayWeight`, with the
time centre and normalization of the paper. -/
theorem kernelBound (A : Finset ℝ) (B : Finset (ℝ × ℝ))
    (hχ : Continuous χ) (hs : tsupport χ ⊆ Icc (-1 : ℝ) 1) (he : Function.Even χ)
    (hn : ∀ s, 0 ≤ kernelEta χ s) (hl : ∀ s, |s| ≤ r → κ ≤ kernelEta χ s)
    (hY : 0 < Y) (hT : 0 < T) (hκ : 0 ≤ κ) (hm : 0 ≤ mass)
    (hθ : Continuous θ) (hb : ∀ u, 0 ≤ b u)
    (hi : ∀ a ∈ A, Integrable (tile b (kernelE1 d) h Y a))
    (hmass : ∀ a ∈ A, mass ≤ ∫ u, tile b (kernelE1 d) h Y a u)
    (hmatch : KernelMatch A B θ b μ h Y T r) :
    energy A B * (κ ^ (d+1) * Y ^ d * T * mass ^ 2) ≤
      ∫ x : Space (d+1), ‖wave θ (profile A b (kernelE1 d) h Y) (hor x) (vert x - 10*T)‖ ^ 2 *
        xrayWeight χ B μ h Y T (10*T) x := by
  have hiχ : Integrable χ := hχ.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((subset_tsupport χ).trans hs))
  exact kernelBound_of_integrable A B (10*T) hiχ he hn hl hY hT hκ hm hθ hb hi hmass hmatch

omit [NeZero d] in
/-- Exact mass of a translated, dilated tile. -/
theorem kernel_tile_mass (b : Space d → ℝ) (v : Space d) (h a : ℝ) (hY : 0 < Y) :
    (∫ u, tile b v h Y a u) = (∫ u, b u) / Y ^ d := by
  unfold tile
  rw [integral_sub_right_eq_self (fun u => b (Y • u)), Measure.integral_comp_smul,
    finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul, div_eq_inv_mul]

omit [NeZero d] in
theorem kernel_tile_integrable {z : ℝ} (hb : PacketBump b z) (v : Space d)
    (h a : ℝ) (hY : 0 < Y) : Integrable (tile b v h Y a) := by
  have hi : Integrable b := hb.smooth.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      ((subset_tsupport b).trans hb.inside))
  exact ((integrable_comp_smul_iff volume b hY.ne').2 hi).comp_sub_right ((h * a) • v)

/-- For the project's packet bumps, no separate tile hypotheses are needed.
The factor of `Y ^ d` from the kernel cancels one of the two inverse volumes. -/
theorem kernelBound_of_packetBump (A : Finset ℝ) (B : Finset (ℝ × ℝ))
    (hχ : Continuous χ) (hs : tsupport χ ⊆ Icc (-1 : ℝ) 1) (he : Function.Even χ)
    (hn : ∀ s, 0 ≤ kernelEta χ s) (hl : ∀ s, |s| ≤ r → κ ≤ kernelEta χ s)
    (hY : 0 < Y) (hT : 0 < T) (hκ : 0 ≤ κ) (hθ : Continuous θ)
    {z : ℝ} (hb : PacketBump b z) (hmatch : KernelMatch A B θ b μ h Y T r) :
    energy A B * (κ ^ (d+1) * T * (∫ u, b u) ^ 2 / Y ^ d) ≤
      ∫ x : Space (d+1), ‖wave θ (profile A b (kernelE1 d) h Y) (hor x) (vert x - 10*T)‖ ^ 2 *
        xrayWeight χ B μ h Y T (10*T) x := by
  have hm : 0 ≤ (∫ u, b u) / Y ^ d := div_nonneg hb.mass.le (pow_nonneg hY.le _)
  have bound := kernelBound A B hχ hs he hn hl hY hT hκ hm hθ hb.nonneg
    (fun a _ => kernel_tile_integrable hb _ h a hY)
    (fun a _ => (kernel_tile_mass b _ h a hY).ge) hmatch
  convert bound using 1
  field_simp


/-- Pull out a lower bound on a time factor. The compact interval is used
only to guarantee integrability of the weighted product. -/
theorem integral_mul_time_lower {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {F t : X → ℝ} {a : ℝ → ℂ} {c : ℝ} (hF : Integrable F ν) (hF₀ : ∀ x, 0 ≤ F x)
    (ht : Measurable t) (hT : 0 < T) (hs : ∀ x, F x ≠ 0 → |t x| ≤ T)
    (ha : ContinuousOn a (Icc (-T) T)) (hl : ∀ s, |s| ≤ T → c ≤ ‖a s‖ ^ 2) :
    c * (∫ x, F x ∂ν) ≤ ∫ x, ‖a (t x)‖ ^ 2 * F x ∂ν := by
  let f : ℝ → ℝ := fun s => ‖a s‖ ^ 2
  let clamp : ℝ → ℝ := fun s => max (-T) (min T s)
  have hm (s) : clamp s ∈ Icc (-T) T :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hf : ContinuousOn f (Icc (-T) T) := ha.norm.pow 2
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hcont := hf.comp_continuous (show Continuous clamp by unfold clamp; fun_prop) hm
  have hi : Integrable (fun x => f (clamp (t x)) * F x) ν :=
    hF.bdd_mul (hcont.measurable.comp ht).aestronglyMeasurable
      (Eventually.of_forall fun x => hC _ (hm (t x)))
  have heq : (fun x => ‖a (t x)‖ ^ 2 * F x) = (fun x => f (clamp (t x)) * F x) := by
    funext x
    by_cases hx : F x = 0
    · simp [hx]
    · obtain ⟨h₁, h₂⟩ := abs_le.mp (hs x hx)
      simp only [clamp, min_eq_right h₂, max_eq_right h₁, f]
  rw [heq, ← integral_const_mul]
  exact integral_mono (hF.const_mul c) hi fun x =>
    mul_le_mul_of_nonneg_right (hl _ (abs_le.mpr (hm (t x)))) (hF₀ x)

omit [NeZero d] in
/-- The time interval on which the X-ray weight can be nonzero. -/
theorem kernel_time_support {B : Finset (ℝ × ℝ)} {t₀ : ℝ}
    (hs : tsupport χ ⊆ Icc (-1 : ℝ) 1) (hT : 0 < T) {x : Space (d+1)}
    (hx : xrayWeight χ B μ h Y T t₀ x ≠ 0) : |vert x - t₀| ≤ T := by
  have hc : χ ((vert x - t₀) / T) ≠ 0 :=
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).1).1
  have hle : |(vert x - t₀) / T| ≤ 1 := abs_le.mpr (hs (subset_tsupport χ hc))
  rwa [abs_div, abs_of_pos hT, div_le_iff₀ hT, one_mul] at hle

/-- Restore a complex time-dependent prefactor in the wave estimate.
Only its behaviour on the physical time window is relevant. -/
theorem wave_xrayWeight_mul_lower (B : Finset (ℝ × ℝ))
    {g : Space d → ℝ} (μ h t₀ : ℝ) (hχ : Integrable χ) (hχ₀ : ∀ s, 0 ≤ χ s)
    (hs : tsupport χ ⊆ Icc (-1 : ℝ) 1) (hθ : Continuous θ) (hg : Integrable g)
    (hY : 0 < Y) (hT : 0 < T) {a : ℝ → ℂ} {c : ℝ}
    (ha : ContinuousOn a (Icc (-T) T)) (hl : ∀ s, |s| ≤ T → c ≤ ‖a s‖ ^ 2) :
    c * (∫ x : Space (d+1), ‖wave θ g (hor x) (vert x - t₀)‖ ^ 2 *
      xrayWeight χ B μ h Y T t₀ x) ≤
    ∫ x : Space (d+1), ‖a (vert x - t₀) * wave θ g (hor x) (vert x - t₀)‖ ^ 2 *
      xrayWeight χ B μ h Y T t₀ x := by
  simp only [norm_mul, mul_pow, mul_assoc]
  refine integral_mul_time_lower (t := fun x => vert x - t₀)
    (integrable_wave_xrayWeight B μ h t₀ hχ hθ hg hY hT) ?_ ?_ hT ?_ ha hl
  · intro x
    refine mul_nonneg (sq_nonneg _) ?_
    rw [← packetWeight_eq_xrayWeight]
    exact packetWeight_nonneg _ hχ₀ _ _ _
  · unfold vert
    fun_prop
  · exact fun _ hx => kernel_time_support hs hT (mul_ne_zero_iff.mp hx).2

end Stein
