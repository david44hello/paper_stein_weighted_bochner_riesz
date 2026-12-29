-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Packet
public import Stein.Laplace
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein
open scoped ContDiff SchwartzMap RealInnerProductSpace

variable {d : ℕ}

private lemma inv_hor_join (u : Space d) (s : ℝ) : hor (joinCoord u s) = u := by
  ext i
  simp [hor, joinCoord]

private lemma inv_vert_join (u : Space d) (s : ℝ) : vert (joinCoord u s) = s := by
  simp [vert, joinCoord]

private lemma inv_inner_join (x : Space (d+1)) (u : Space d) (s : ℝ) :
    inner ℝ (joinCoord u s) x = inner ℝ (hor x) u + vert x * s := by
  rw [real_inner_comm, PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply]
  simp [hor, vert, joinCoord, mul_comm]

/-- Split off the last coordinate in the ordinary product measure, transporting
both the horizontal and the ambient spaces through their Euclidean coordinates. -/
private lemma inv_join_volume :
    MeasurePreserving (fun z : Space d × ℝ => joinCoord z.1 z.2)
      (volume.prod volume) volume := by
  have h₁ := (PiLp.volume_preserving_ofLp (Fin d)).prod
    (MeasurePreserving.id (volume : Measure ℝ))
  have h₂ := (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ)
    (Fin.last d)).symm _
  have h := (PiLp.volume_preserving_toLp (Fin (d+1))).comp
    (h₂.comp (Measure.measurePreserving_swap.comp h₁))
  convert h using 1
  funext z
  exact congrArg (WithLp.toLp 2) (Fin.insertNth_last' z.2 z.1.ofLp).symm

/-- Use the height above the graph as the last frequency coordinate. -/
private def graphCoord (θ : Space d → ℝ) (z : Space d × ℝ) :=
  joinCoord z.1 (θ z.1 + z.2)

variable {θ g : Space d → ℝ} {ψ : ℝ → ℝ} {T : ℝ}

private lemma graphCoord_volume (hθ : Continuous θ) :
    MeasurePreserving (graphCoord θ) (volume.prod volume) volume := by
  have hs : MeasurePreserving (fun z : Space d × ℝ => (z.1, θ z.1 + z.2))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun u σ => θ u + σ)
      ((hθ.measurable.comp measurable_fst).add measurable_snd)
      (.of_forall fun u => (measurePreserving_add_left volume (θ u)).map_eq)
  exact inv_join_volume.comp hs

private lemma graphCoord_embedding (hθ : Continuous θ) :
    MeasurableEmbedding (graphCoord θ) := by
  apply (graphCoord_volume hθ).measurable.measurableEmbedding
  apply Function.LeftInverse.injective (g := fun ξ => (hor ξ, vert ξ - θ (hor ξ)))
  intro z
  simp [graphCoord, inv_hor_join, inv_vert_join]

private lemma inv_freq_graph (θ g : Space d → ℝ) (ψ : ℝ → ℝ) (T : ℝ) (z : Space d × ℝ) :
    freq θ g ψ T (graphCoord θ z) =
      osc (-(10*T) * θ z.1) * (g z.1 : ℂ) * 𝓕 (fun u => (ψ u : ℂ)) (T / 10 * z.2) := by
  simp [freq, graphCoord, inv_hor_join, inv_vert_join]

private lemma inv_schwartz (hψ : Pulse ψ) (hT : 0 < T) :
    ∃ f : 𝓢(ℝ, ℂ), ∀ σ, f σ = 𝓕 (fun u => (ψ u : ℂ)) (T / 10 * σ) :=
  laplace_fourier_schwartz ψ hψ.smooth ((subset_tsupport ψ).trans hψ.inside) (by positivity)

/-- In graph coordinates the packet separates into two integrable factors. -/
theorem integrable_freq (hθ : Continuous θ) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hψ : Pulse ψ) (hT : 0 < T) : Integrable (freq θ g ψ T) := by
  obtain ⟨f, hf⟩ := inv_schwartz hψ hT
  apply ((graphCoord_volume hθ).integrable_comp_emb (graphCoord_embedding hθ)).mp
  simp_rw [Function.comp_def, inv_freq_graph, ← hf]
  have hc : Continuous (fun u => osc (-(10*T) * θ u)) := by
    simp only [osc, Real.fourierChar_apply]
    fun_prop
  have hi : Integrable g := hg.integrable_of_hasCompactSupport hgc
  exact (hi.ofReal.bdd_mul (c := 1) hc.aestronglyMeasurable
    (.of_forall fun _ => (Circle.norm_coe _).le)).mul_prod f.integrable

/-- The absolute square factors in the same coordinates. -/
theorem memLp_freq (hθ : Continuous θ) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hψ : Pulse ψ) (hT : 0 < T) : MemLp (freq θ g ψ T) 2 volume := by
  have hi := integrable_freq hθ hg hgc hψ hT
  apply (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr
  apply ((graphCoord_volume hθ).integrable_comp_emb (graphCoord_embedding hθ)).mp
  obtain ⟨f, hf⟩ := inv_schwartz hψ hT
  have hg₂ : MemLp g 2 volume := hg.memLp_of_hasCompactSupport hgc
  simp only [Function.comp_def, inv_freq_graph, ← hf, norm_mul, osc, Circle.norm_coe,
    Complex.norm_real, one_mul, mul_pow]
  exact hg₂.norm.integrable_sq.mul_prod (f.memLp 2 two_ne_zero).norm.integrable_sq

private lemma inv_osc_add (a b : ℝ) : osc (a + b) = osc a * osc b := by
  rw [osc, Real.fourierChar.map_add_eq_mul, Circle.coe_mul]
  rfl

private lemma inv_fourier_graph (hθ : Continuous θ) {F : Space (d+1) → ℂ}
    (hF : Integrable F) (x : Space (d+1)) :
    𝓕⁻ F x = ∫ u : Space d, ∫ σ : ℝ,
      osc (inner ℝ (hor x) u + vert x * (θ u + σ)) * F (graphCoord θ (u, σ)) := by
  have hi : Integrable (fun ξ => Real.fourierChar (inner ℝ ξ x) • F ξ) := by
    simpa only [inner_neg_right, neg_neg] using (Real.fourierIntegral_convergent_iff (-x)).mpr hF
  rw [Real.fourierInv_eq, ← (graphCoord_volume hθ).integral_comp (graphCoord_embedding hθ),
    integral_prod _]
  · simp only [graphCoord, inv_inner_join, Circle.smul_def, smul_eq_mul, osc]
  · exact (graphCoord_volume hθ).integrable_comp_of_integrable hi

private lemma inv_phase (a v b σ T : ℝ) :
    osc (a + v * (b + σ)) * osc (-(10*T) * b) =
      osc (a + (v - 10*T) * b) * osc ((10*T + (v - 10*T)) * σ) := by
  rw [← inv_osc_add, ← inv_osc_add]
  congr 1
  ring

variable {m : Space (d+1) → ℝ}

/-- Inverting the packet with a bounded measurable multiplier cancels the initial
phase and leaves the symbol inside the one-dimensional vertical integral. -/
theorem freqOut_eq_waveOut (hm : Measurable m) (hm₁ : ∀ ξ, 0 ≤ m ξ ∧ m ξ ≤ 1)
    (hθ : Continuous θ) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hψ : Pulse ψ) (hT : 0 < T) (x : Space (d+1)) :
    freqOut m θ g ψ T x = waveOut m θ g ψ T (hor x) (vert x - 10*T) := by
  have hi : Integrable (fun ξ => (m ξ : ℂ) * freq θ g ψ T ξ) := by
    refine (integrable_freq hθ hg hgc hψ hT).bdd_mul (c := 1)
      (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable ?_
    filter_upwards with ξ
    rw [Complex.norm_real, Real.norm_of_nonneg (hm₁ ξ).1]
    exact (hm₁ ξ).2
  rw [freqOut, inv_fourier_graph hθ hi, waveOut]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [verticalIntegral, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp_rw [inv_freq_graph, graphCoord]
  have hp := inv_phase (inner ℝ (hor x) u) (vert x) (θ u) σ T
  linear_combination (norm := ring) (m (joinCoord u (θ u + σ)) : ℂ) * (g u : ℂ) *
    𝓕 (fun r => (ψ r : ℂ)) (T / 10 * σ) * hp

private lemma inv_pulse (hψ : Pulse ψ) (y : ℝ) :
    (∫ τ : ℝ, osc (y * τ) * 𝓕 (fun r => (ψ r : ℂ)) τ) = (ψ y : ℂ) := by
  have hs := (subset_tsupport ψ).trans hψ.inside
  have hc : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  have hi : Integrable (fun r => (ψ r : ℂ)) :=
    (hψ.smooth.continuous.integrable_of_hasCompactSupport hc).ofReal
  obtain ⟨f, hf⟩ := laplace_fourier_schwartz ψ hψ.smooth hs (a := 1) one_ne_zero
  have hF : Integrable (𝓕 (fun r => (ψ r : ℂ))) := by
    simp only [one_mul] at hf
    rw [← funext hf]
    exact f.integrable
  have he := hi.fourierInv_fourier_eq hF (v := y)
    (Complex.continuous_ofReal.comp hψ.smooth.continuous).continuousAt
  rw [Real.fourierInv_eq] at he
  exact he

private lemma inv_vertical_one (θ : Space d → ℝ) (hψ : Pulse ψ) (hT : 0 < T)
    (u : Space d) (v : ℝ) :
    verticalIntegral (fun _ => 1) θ ψ T u (v - 10*T) =
      ((10 / T * ψ (10 / T * v) : ℝ) : ℂ) := by
  -- Substitute τ = (T / 10) σ in the inverse transform of the pulse.
  have hs := Measure.integral_comp_mul_left
    (fun τ => osc (10 / T * v * τ) * 𝓕 (fun r => (ψ r : ℂ)) τ) (T / 10)
  have he : ∀ σ : ℝ, 10 / T * v * (T / 10 * σ) = v * σ := by
    intro σ
    field_simp
  simp only [he, inv_div, abs_of_pos (show 0 < 10 / T by positivity),
    Complex.real_smul, inv_pulse hψ] at hs
  simpa only [verticalIntegral, Complex.ofReal_one, one_mul,
    show 10*T + (v - 10*T) = v by ring, Complex.ofReal_mul] using hs

/-- Pointwise inversion of the frequency packet, with the reciprocal vertical
scale and the translated wave in physical coordinates. -/
theorem fourierInv_freq_eq_phys (hθ : Continuous θ) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hψ : Pulse ψ) (hT : 0 < T) (x : Space (d+1)) :
    𝓕⁻ (freq θ g ψ T) x = phys θ g ψ T x := by
  have he := freqOut_eq_waveOut (m := fun _ => 1) measurable_const
    (fun _ => ⟨zero_le_one, le_rfl⟩) hθ hg hgc hψ hT x
  simp only [freqOut, Complex.ofReal_one, one_mul, waveOut, inv_vertical_one θ hψ hT,
    integral_mul_const] at he
  rw [he, phys, wave, mul_comm]

end Stein
