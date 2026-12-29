-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Packet
public import Stein.LaplaceBounds
public import Stein.Inversion
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein
open scoped ContDiff SchwartzMap RealInnerProductSpace

variable {d : ℕ} {m : Space (d+1) → ℝ} {θ g : Space d → ℝ} {ψ : ℝ → ℝ}
  {δ c D r a T : ℝ}

/-- The local expansion extends to a bound on the entire punctured vertical line.
Beyond the chart the factor `|σ|` absorbs both the bounded symbol and its model. -/
theorem SymbolEstimate.vertical_error (hm : SymbolEstimate m θ δ c D r a)
    (hδ : 0 ≤ δ) (hc : 0 < c) (hD : 0 < D) (ha : 0 < a)
    {u : Space d} (hu : ‖u‖ ≤ r) {σ : ℝ} (hσ : σ ≠ 0) :
    |m (joinCoord u (θ u + σ)) - (if 0 < σ then c * σ ^ δ else 0)| ≤
      (D + ((a ^ δ)⁻¹ + c) / a) * (‖u‖ + |σ|) * |σ| ^ δ := by
  rcases le_total |σ| a with h | h
  · rcases lt_or_gt_of_ne hσ with hs | hs
    · rw [ite_eq_right hs.not_gt, hm.below u hu σ (abs_le.mp h).1 hs, sub_zero, abs_zero]
      positivity
    · rw [ite_eq_left hs, abs_of_pos hs]
      refine (hm.above u hu σ hs (abs_le.mp h).2).trans ?_
      gcongr
      exact le_add_of_nonneg_right (by positivity)
  · have hm₁ := hm.range (joinCoord u (θ u + σ))
    have h₁ : 1 ≤ (a ^ δ)⁻¹ * |σ| ^ δ := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < a ^ δ), one_mul]
      exact Real.rpow_le_rpow ha.le h hδ
    have h₂ : |if 0 < σ then c * σ ^ δ else 0| ≤ c * |σ| ^ δ := by
      split_ifs with hs
      · rw [abs_of_pos hs, abs_of_nonneg (by positivity : 0 ≤ c * σ ^ δ)]
      · rw [abs_zero]
        positivity
    calc
      _ ≤ |m (joinCoord u (θ u + σ))| + |if 0 < σ then c * σ ^ δ else 0| :=
        abs_sub _ _
      _ ≤ (a ^ δ)⁻¹ * |σ| ^ δ + c * |σ| ^ δ := by
        rw [abs_of_nonneg hm₁.1]
        exact add_le_add (hm₁.2.trans h₁) h₂
      _ = (((a ^ δ)⁻¹ + c) / a * a) * |σ| ^ δ := by
        rw [div_mul_cancel₀ _ ha.ne', add_mul]
      _ ≤ _ := by
        have hle : a ≤ ‖u‖ + |σ| := h.trans (le_add_of_nonneg_left (norm_nonneg _))
        gcongr
        exact le_add_of_nonneg_left hD.le

private lemma vertical_moment_integrable (f : 𝓢(ℝ, ℂ)) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun v : ℝ => |v| ^ q * ‖f v‖) := by
  obtain ⟨n, hn⟩ := exists_nat_gt q
  have hi := f.integrable.norm.add (f.integrable_pow_mul volume n)
  refine hi.mono' (((Real.continuous_rpow_const hq).comp continuous_id.abs).mul
    f.continuous.norm).aestronglyMeasurable ?_
  filter_upwards with v
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg
    (by positivity : 0 ≤ |v| ^ q * ‖f v‖)]
  rcases le_total |v| 1 with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one (abs_nonneg _) h hq)
  · refine le_add_of_nonneg_of_le (norm_nonneg _) (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h hn.le

private def verticalWeight (f : ℝ → ℂ) (δ v : ℝ) :=
  (1 + 10 * |v|) * |v| ^ δ * ‖f v‖

private lemma verticalWeight_integrable (f : 𝓢(ℝ, ℂ)) (hδ : 0 ≤ δ) :
    Integrable (verticalWeight f δ) := by
  have h := (vertical_moment_integrable f hδ).add
    ((vertical_moment_integrable f (show 0 ≤ δ + 1 by positivity)).const_mul (10 : ℝ))
  refine h.congr (.of_forall fun v => ?_)
  simp only [Pi.add_apply, verticalWeight, Real.rpow_add_one' (abs_nonneg v)
    (by positivity : δ + 1 ≠ 0)]
  ring

private lemma verticalWeight_scale (f : ℝ → ℂ) {B U : ℝ} (hB : 0 < B)
    (hT : 0 < T) (hU : 0 ≤ U) (δ σ : ℝ) :
    B * (U + |σ|) * |σ| ^ δ * ‖f (T / 10 * σ)‖ ≤
      B * (U + 1/T) * (10/T) ^ δ * verticalWeight f δ (T / 10 * σ) := by
  have he : |σ| = 10/T * |T / 10 * σ| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < T / 10)]
    field_simp
  have hle : U + |σ| ≤ (U + 1/T) * (1 + 10 * |T / 10 * σ|) := by
    calc
      _ = U + 10/T * |T / 10 * σ| := congrArg (U + ·) he
      _ ≤ _ := by
        rw [div_eq_mul_inv, div_eq_mul_inv (1 : ℝ)]
        nlinarith [mul_nonneg hU (abs_nonneg (T / 10 * σ)), inv_pos.mpr hT]
  have hp : |σ| ^ δ = (10/T) ^ δ * |T / 10 * σ| ^ δ :=
    (congrArg (· ^ δ) he).trans (Real.mul_rpow (by positivity) (abs_nonneg _))
  calc
    _ ≤ B * ((U + 1/T) * (1 + 10 * |T / 10 * σ|)) * |σ| ^ δ * ‖f (T / 10 * σ)‖ := by
      gcongr
    _ = _ := by rw [hp, verticalWeight]; ring

/-- The change of variables `v = (T / 10) σ` leaves a single fixed integrable
weight. The extra unit in its mass makes the resulting constant positive. -/
private lemma vertical_majorant (hψ : Pulse ψ) (hδ : 0 ≤ δ) {B : ℝ} (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T U : ℝ}, 0 < T → 0 ≤ U →
      ∃ W : ℝ → ℝ, Integrable W ∧
        (∀ σ : ℝ, B * (U + |σ|) * |σ| ^ δ *
          ‖𝓕 (fun r => (ψ r : ℂ)) (T / 10 * σ)‖ ≤ W σ) ∧
        (∫ σ, W σ) ≤ K * (U + 1/T) * T ^ (-1-δ) := by
  obtain ⟨f, hf⟩ := laplace_fourier_schwartz ψ hψ.smooth
    ((subset_tsupport ψ).trans hψ.inside) (a := 1) one_ne_zero
  simp only [one_mul] at hf
  have hi := verticalWeight_integrable f hδ
  let M := ∫ v, verticalWeight f δ v
  have hM : 0 ≤ M := integral_nonneg fun v => by unfold verticalWeight; positivity
  refine ⟨B * (10 : ℝ) ^ δ * 10 * (M + 1), by positivity, ?_⟩
  intro T U hT hU
  have hs : 0 < T / 10 := by positivity
  refine ⟨_, (hi.comp_mul_left' hs.ne').const_mul (B * (U + 1/T) * (10/T) ^ δ), ?_, ?_⟩
  · intro σ
    rw [← hf]
    exact verticalWeight_scale f hB hT hU δ σ
  · rw [integral_const_mul, Measure.integral_comp_mul_left, inv_div,
      abs_of_pos (by positivity : 0 < 10 / T), smul_eq_mul]
    calc
      _ = B * (10 : ℝ) ^ δ * 10 * M * (U + 1/T) * T ^ (-1-δ) := by
        rw [Real.div_rpow (by norm_num) hT.le, Real.rpow_sub hT, Real.rpow_neg hT.le,
          Real.rpow_one]
        unfold M
        ring
      _ ≤ _ := by gcongr; linarith

/-- A measurable function dominated after subtracting an integrable main term
is itself integrable, so both integrals can be subtracted inside the norm. -/
private lemma vertical_domination {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F G : X → ℂ} {W : X → ℝ} (hF : StronglyMeasurable F)
    (hG : Integrable G μ) (hW : Integrable W μ) (h : ∀ᵐ x ∂μ, ‖F x - G x‖ ≤ W x) :
    ‖(∫ x, F x ∂μ) - ∫ x, G x ∂μ‖ ≤ ∫ x, W x ∂μ := by
  have he : Integrable (fun x => F x - G x) μ :=
    hW.mono' (hF.aestronglyMeasurable.sub hG.aestronglyMeasurable) h
  have hi : Integrable F μ := by simpa [Pi.add_def] using he.add hG
  rw [← integral_sub hi hG]
  exact norm_integral_le_of_norm_le hW h

private lemma vertical_join_continuous {X : Type*} [TopologicalSpace X]
    {u : X → Space d} {s : X → ℝ} (hu : Continuous u) (hs : Continuous s) :
    Continuous (fun x => joinCoord (u x) (s x)) := by
  have hf : Continuous (fun x => Fin.snoc (fun i => u x i) (s x) : X → Fin (d+1) → ℝ) := by
    apply continuous_pi
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hs
    | cast j =>
      simp only [Fin.snoc_castSucc]
      exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).comp hu
  exact (PiLp.continuous_toLp 2 _).comp hf

private lemma vertical_integrand_measurable {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {u : X → Space d} {s σ : X → ℝ}
    (hu : Continuous u) (hs : Continuous s) (hσ : Continuous σ) (hm : Measurable m)
    (hψ : Pulse ψ) (hT : 0 < T) (t : ℝ) :
    StronglyMeasurable (fun x => (m (joinCoord (u x) (s x + σ x)) : ℂ) *
      osc ((10*T+t) * σ x) * 𝓕 (fun r => (ψ r : ℂ)) (T / 10 * σ x)) := by
  obtain ⟨f, hf⟩ := laplace_fourier_schwartz ψ hψ.smooth
    ((subset_tsupport ψ).trans hψ.inside) (a := T / 10) (by positivity)
  have h₁ := Complex.continuous_ofReal.measurable.comp
    (hm.comp (vertical_join_continuous hu (hs.add hσ)).measurable)
  have h₂ : Continuous (fun x => osc ((10*T+t) * σ x)) := by
    simp only [osc, Real.fourierChar_apply]
    fun_prop
  simp_rw [← hf]
  exact (h₁.stronglyMeasurable.mul h₂.stronglyMeasurable).mul
    (f.continuous.comp hσ).stronglyMeasurable

theorem stronglyMeasurable_verticalIntegral (hm : Measurable m) (hθ : Continuous θ)
    (hψ : Pulse ψ) (hT : 0 < T) (t : ℝ) :
    StronglyMeasurable (fun u => verticalIntegral m θ ψ T u t) := by
  unfold verticalIntegral
  apply StronglyMeasurable.integral_prod_right
  exact vertical_integrand_measurable continuous_fst (hθ.comp continuous_fst)
    continuous_snd hm hψ hT t

/-- Uniform vertical remainder before evaluating the positive half-line integral.
No regularity of the graph or restriction on the phase parameter is needed here. -/
theorem verticalIntegral_remainder (hψ : Pulse ψ) (hδ : 0 ≤ δ) (hc : 0 < c)
    (hD : 0 < D) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ {d : ℕ} {T r : ℝ} {θ : Space d → ℝ} {m : Space (d+1) → ℝ},
      1 ≤ T → SymbolEstimate m θ δ c D r a → ∀ {u : Space d}, ‖u‖ ≤ r → ∀ t : ℝ,
      ‖verticalIntegral m θ ψ T u t - (c : ℂ) *
        (∫ σ : ℝ in Ioi 0, (↑(σ ^ δ) : ℂ) * osc ((10*T+t) * σ) *
          𝓕 (fun r => (ψ r : ℂ)) (T / 10 * σ))‖ ≤
        K * (‖u‖ + 1/T) * T ^ (-1-δ) := by
  let B := D + ((a ^ δ)⁻¹ + c) / a
  obtain ⟨K, hK, hmajor⟩ := vertical_majorant hψ hδ (show 0 < B by unfold B; positivity)
  refine ⟨K, hK, ?_⟩
  intro d T r θ m hT hm u hu t
  have hp : 0 < T := zero_lt_one.trans_le hT
  obtain ⟨W, hi, hw, hmass⟩ := hmajor hp (norm_nonneg u)
  let G := fun σ : ℝ => (↑(σ ^ δ) : ℂ) * osc ((10*T+t) * σ) *
    𝓕 (fun r => (ψ r : ℂ)) (T / 10 * σ)
  have hG : IntegrableOn G (Ioi 0) := by
    simpa only [G, osc, Real.fourierChar_apply] using
      laplace_integrand_integrable ψ hψ.smooth ((subset_tsupport ψ).trans hψ.inside)
        hδ (show T / 10 ≠ 0 by positivity) (10*T+t)
  change ‖verticalIntegral m θ ψ T u t - (c : ℂ) * (∫ σ in Ioi 0, G σ)‖ ≤ _
  rw [verticalIntegral, ← integral_indicator measurableSet_Ioi, ← integral_const_mul]
  refine le_trans (vertical_domination ?_
    (((integrable_indicator_iff measurableSet_Ioi).mpr hG).const_mul (c : ℂ)) hi ?_) hmass
  · exact vertical_integrand_measurable (continuous_const (y := u))
      (continuous_const (y := θ u)) continuous_id hm.measurable hψ hp t
  · have hne : ∀ᵐ σ : ℝ, σ ≠ 0 := by simp [ae_iff]
    filter_upwards [hne] with σ hσ
    have he : (c : ℂ) * (Ioi 0).indicator G σ =
        ((if 0 < σ then c * σ ^ δ else 0 : ℝ) : ℂ) * osc ((10*T+t) * σ) *
          𝓕 (fun r => (ψ r : ℂ)) (T / 10 * σ) := by
      by_cases hs : 0 < σ
      · rw [Set.indicator_of_mem (mem_Ioi.mpr hs), ite_eq_left hs, Complex.ofReal_mul]
        unfold G
        ring
      · rw [Set.indicator_of_notMem (mt mem_Ioi.mp hs), ite_eq_right hs]
        simp
    rw [he, ← sub_mul, ← sub_mul, ← Complex.ofReal_sub, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, osc, Circle.norm_coe, mul_one]
    exact (mul_le_mul_of_nonneg_right (hm.vertical_error hδ hc hD ha hu hσ)
      (norm_nonneg _)).trans (hw σ)

/-- A uniform vertical error on the support of the horizontal packet costs at
most its mass times that error. -/
private lemma waveOut_sub_wave_le (hm : Measurable m) (hθ : Continuous θ)
    (hg : Continuous g) (hgc : HasCompactSupport g) (hg₀ : ∀ u, 0 ≤ g u)
    (hψ : Pulse ψ) (hT : 0 < T) (x : Space d) (t : ℝ) {z : ℂ} {L : ℝ}
    (h : ∀ u, g u ≠ 0 → ‖verticalIntegral m θ ψ T u t - z‖ ≤ L) :
    ‖waveOut m θ g ψ T x t - z * wave θ g x t‖ ≤ (∫ u, g u) * L := by
  let P := fun u => (g u : ℂ) * osc (inner ℝ x u + t * θ u)
  have hc : Continuous P := by
    simp only [P, osc, Real.fourierChar_apply]
    fun_prop
  have hn (u : Space d) : ‖P u‖ = g u := by
    unfold P
    rw [norm_mul, osc, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (hg₀ u)]
  have hi : Integrable g := hg.integrable_of_hasCompactSupport hgc
  have hP : Integrable P := hi.mono' hc.aestronglyMeasurable (.of_forall fun u => (hn u).le)
  change ‖(∫ u, P u * verticalIntegral m θ ψ T u t) - z * (∫ u, P u)‖ ≤ _
  rw [mul_comm z, ← integral_mul_const, ← integral_mul_const]
  refine vertical_domination (hc.stronglyMeasurable.mul
    (stronglyMeasurable_verticalIntegral hm hθ hψ hT t)) (hP.mul_const z) (hi.mul_const L) ?_
  filter_upwards with u
  rw [← mul_sub, norm_mul, hn]
  by_cases hu : g u = 0
  · simp [hu]
  · exact mul_le_mul_of_nonneg_left (h u hu) (hg₀ u)

/-- Pointwise remainder for the outgoing wave after the exact Laplace
evaluation. The constant is uniform in the graph, symbol and packet. -/
theorem waveOut_remainder (hψ : Pulse ψ) (hδ : 0 ≤ δ) (hc : 0 < c)
    (hD : 0 < D) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ {d : ℕ} {T r h : ℝ} {θ g : Space d → ℝ} {m : Space (d+1) → ℝ},
      1 ≤ T → SymbolEstimate m θ δ c D r a → Continuous θ → Continuous g →
      (∀ u, 0 ≤ g u) → Function.support g ⊆ Metric.closedBall 0 (2*h) → 2*h ≤ r →
      ∀ (x : Space d) {t : ℝ}, |t| ≤ T →
      ‖waveOut m θ g ψ T x t -
        (c : ℂ) * laplaceConst δ * ↑(amplitude ψ δ T t) * wave θ g x t‖ ≤
        (∫ u, g u) * K * (2*h + 1/T) * T ^ (-1-δ) := by
  obtain ⟨K, hK, hv⟩ := verticalIntegral_remainder hψ hδ hc hD ha
  refine ⟨K, hK, ?_⟩
  intro d T r h θ g m hT hm hθ hg hg₀ hs hr x t ht
  have hp : 0 < T := zero_lt_one.trans_le hT
  have hgc : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs
  have he : (∫ σ : ℝ in Ioi 0, (↑(σ ^ δ) : ℂ) * osc ((10*T+t) * σ) *
      𝓕 (fun r => (ψ r : ℂ)) (T / 10 * σ)) =
      laplaceConst δ * ↑(amplitude ψ δ T t) := by
    simpa only [osc, Real.fourierChar_apply] using
      laplace_identity ψ hψ.smooth ((subset_tsupport ψ).trans hψ.inside) hδ hT ht
  calc
    _ ≤ (∫ u, g u) * (K * (2*h + 1/T) * T ^ (-1-δ)) := by
      refine waveOut_sub_wave_le hm.measurable hθ hg hgc hg₀ hψ hp x t ?_
      intro u hu
      have hu' : ‖u‖ ≤ 2*h := by simpa [Metric.mem_closedBall] using hs hu
      have hbound := hv hT hm (hu'.trans hr) t
      rw [he, ← mul_assoc] at hbound
      refine hbound.trans ?_
      gcongr
    _ = _ := by ring

private lemma wave_triangle_sq (y z b : ℂ) {E : ℝ} (he : ‖y - z‖ ≤ E) :
    ‖z‖ ^ 2 ≤ 4 * ‖b‖ ^ 2 + 4 * ‖y - b‖ ^ 2 + 2 * E ^ 2 := by
  have hy : ‖y‖ ≤ ‖y - b‖ + ‖b‖ := by
    simpa only [sub_add_cancel] using norm_add_le (y - b) b
  have hz : ‖z‖ ≤ ‖y‖ + E := by
    simpa only [sub_sub_cancel] using
      (norm_sub_le y (y - z)).trans (add_le_add le_rfl he)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hy 2,
    pow_le_pow_left₀ (norm_nonneg _) hz 2, sq_nonneg (‖y‖ - E),
    sq_nonneg (‖y - b‖ - ‖b‖)]

/-- Use the lower amplitude bound before weighting. This keeps the varying
amplitude out of all integrability hypotheses. -/
private lemma wave_amplitude_comparison (hψ : Pulse ψ) (hδ : 0 ≤ δ) (hc : 0 < c)
    (hT : 1 ≤ T) {t : ℝ} (ht : |t| ≤ T) {y z : ℂ} (b : ℂ) {E : ℝ}
    (he : ‖y - (c : ℂ) * laplaceConst δ * ↑(amplitude ψ δ T t) * z‖ ≤ E) :
    (c * ‖laplaceConst δ‖ * ((11.1*T) ^ (-δ-1))) ^ 2 * ‖z‖ ^ 2 ≤
      4 * ‖b‖ ^ 2 + 4 * ‖y - b‖ ^ 2 + 2 * E ^ 2 := by
  have hp : 0 < T := zero_lt_one.trans_le hT
  have hlo := (amplitude_bounds ψ hψ.smooth.continuous hψ.nonneg hψ.mass hδ hT ht).1
  have hA : 0 ≤ amplitude ψ δ T t := le_trans (by positivity) hlo
  rw [← mul_pow]
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 2) (wave_triangle_sq _ _ b he)
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, Real.norm_of_nonneg hA]
  gcongr

/-- Compare the weighted energy of the wave with that of an arbitrary target,
its frequency-side approximation error, and the uniform vertical remainder. -/
theorem wave_weighted_comparison (hψ : Pulse ψ) (hδ : 0 ≤ δ) (hc : 0 < c)
    (hD : 0 < D) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ {d : ℕ} {T r h : ℝ} {θ g : Space d → ℝ} {m : Space (d+1) → ℝ},
      1 ≤ T → SymbolEstimate m θ δ c D r a → Continuous θ → Continuous g →
      (∀ u, 0 ≤ g u) → Function.support g ⊆ Metric.closedBall 0 (2*h) → 2*h ≤ r → 0 < h →
      ∀ (w : Space (d+1) → ℝ), Continuous w → HasCompactSupport w → (∀ x, 0 ≤ w x) →
      (∀ x, w x ≠ 0 → |vert x - 10*T| ≤ T) →
      ∀ (F : Space (d+1) → ℂ), Integrable (fun x => ‖F x‖ ^ 2 * w x) →
      Integrable (fun x => ‖freqOut m θ g ψ T x - F x‖ ^ 2 * w x) →
      Integrable (fun x => ‖wave θ g (hor x) (vert x - 10*T)‖ ^ 2 * w x) →
      (c * ‖laplaceConst δ‖ * ((11.1*T) ^ (-δ-1))) ^ 2 *
        (∫ x, ‖wave θ g (hor x) (vert x - 10*T)‖ ^ 2 * w x) ≤
      4 * (∫ x, ‖F x‖ ^ 2 * w x) +
      4 * (∫ x, ‖freqOut m θ g ψ T x - F x‖ ^ 2 * w x) +
      2 * ((∫ u, g u) * K * (2*h + 1/T) * T ^ (-1-δ)) ^ 2 * ∫ x, w x := by
  obtain ⟨K, hK, hrem⟩ := waveOut_remainder hψ hδ hc hD ha
  refine ⟨K, hK, ?_⟩
  intro d T r h θ g m hT hm hθ hg hg₀ hs hr _hh w hw hwc hw₀ hstrip F hF herr hwave
  have hp : 0 < T := zero_lt_one.trans_le hT
  have hgc : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs
  have hwi : Integrable w := hw.integrable_of_hasCompactSupport hwc
  let A := c * ‖laplaceConst δ‖ * ((11.1*T) ^ (-δ-1))
  let E := (∫ u, g u) * K * (2*h + 1/T) * T ^ (-1-δ)
  have hsum := (hF.const_mul 4).add (herr.const_mul 4)
  simp only [Pi.add_def] at hsum
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hF.const_mul 4) (herr.const_mul 4),
    ← integral_add hsum (hwi.const_mul (2 * E ^ 2))]
  refine integral_mono (hwave.const_mul (A ^ 2)) (hsum.add (hwi.const_mul (2 * E ^ 2))) ?_
  intro x
  by_cases hx : w x = 0
  · simp [hx]
  have ht := hstrip x hx
  have he := hrem hT hm hθ hg hg₀ hs hr (hor x) ht
  rw [← freqOut_eq_waveOut hm.measurable hm.range hθ hg hgc hψ hp x] at he
  have hsq := wave_amplitude_comparison hψ hδ hc hT ht (F x) he
  simpa only [Pi.add_apply, add_mul, mul_assoc, A, E] using
    mul_le_mul_of_nonneg_right hsq (hw₀ x)

end Stein
