-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.GaugeCoordinates
public import Stein.Packet
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

open scoped ContDiff

/-! Smoothness of graph waves and spatial truncation of the physical packet.
The graph parametrization is only required to be continuous. -/

variable {d : ℕ}

theorem contDiff_hor : ContDiff ℝ ∞ (hor (d := d)) :=
  (gaugeJoin d).symm.contDiff.fst

theorem contDiff_vert : ContDiff ℝ ∞ (vert (d := d)) :=
  (gaugeJoin d).symm.contDiff.snd

variable {θ g : Space d → ℝ} {ψ : ℝ → ℝ} {T : ℝ}

private theorem inner_wave_graph (u : Space d) (s : ℝ) (z : Space d × ℝ) :
    inner ℝ (gaugeJoin d (u, s)) (gaugeJoin d z) = inner ℝ z.1 u + z.2 * s := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, real_inner_comm, PiLp.inner_apply]
  simp [mul_comm]

/-- Push volume forward to the graph of θ. After weighting by g every polynomial
moment is finite, so the Fourier integral is smooth jointly in space and time. -/
theorem contDiff_wave (hθ : Continuous θ) (hg : Continuous g) (hgc : HasCompactSupport g) :
    ContDiff ℝ ∞ (fun z : Space d × ℝ => wave θ g z.1 z.2) := by
  let G : Space d → Space (d+1) := fun u => gaugeJoin d (u, θ u)
  let a : Space (d+1) → ℂ := fun v => (g (hor v) : ℂ)
  have hG : Continuous G := (gaugeJoin d).continuous.comp (continuous_id.prodMk hθ)
  have hleft : Function.LeftInverse hor G := fun u =>
    congrArg Prod.fst ((gaugeJoin d).symm_apply_apply (u, θ u))
  have he := hG.measurableEmbedding hleft.injective
  have ha (u : Space d) : a (G u) = (g u : ℂ) := by
    simp only [a, hleft u]
  have hm (n : ℕ) : Integrable (fun v => ‖v‖ ^ n * ‖a v‖) (Measure.map G volume) := by
    rw [he.integrable_map_iff]
    simp only [Function.comp_def, ha, Complex.norm_real]
    exact ((hG.norm.pow n).mul hg.norm).integrable_of_hasCompactSupport
      (hgc.norm.mul_left (f := fun u => ‖G u‖ ^ n))
  have hw : (fun z : Space d × ℝ => wave θ g z.1 z.2) =
      VectorFourier.fourierIntegral Real.fourierChar (Measure.map G volume)
        (innerSL ℝ).toLinearMap₁₂ a ∘ (fun z => -gaugeJoin d z) := by
    funext z
    rw [Function.comp_apply, VectorFourier.fourierIntegral, he.integral_map, wave]
    congr 1
    funext u
    rw [ha, Circle.smul_def, smul_eq_mul, mul_comm]
    change osc _ * _ = osc (-inner ℝ (gaugeJoin d (u, θ u)) (-gaugeJoin d z)) * _
    rw [inner_neg_right, neg_neg, inner_wave_graph]
  rw [hw]
  exact (VectorFourier.contDiff_fourierIntegral (N := ⊤) (f := a) (innerSL ℝ)
    (fun n _ => hm n)).comp (gaugeJoin d).contDiff.neg

theorem continuous_wave (hθ : Continuous θ) (hg : Continuous g) (hgc : HasCompactSupport g) :
    Continuous (fun z : Space d × ℝ => wave θ g z.1 z.2) :=
  (contDiff_wave hθ hg hgc).continuous

theorem contDiff_wave_shift (hθ : Continuous θ) (hg : Continuous g) (hgc : HasCompactSupport g)
    (T : ℝ) : ContDiff ℝ ∞ (fun x : Space (d+1) => wave θ g (hor x) (vert x - 10*T)) := by
  have hs : ContDiff ℝ ∞ (fun x : Space (d+1) => (hor x, vert x - 10*T)) :=
    contDiff_hor.prodMk (contDiff_vert.sub (contDiff_const (c := 10*T)))
  have h := (contDiff_wave hθ hg hgc).comp hs
  simpa only [Function.comp_def] using h

theorem contDiff_phys (hθ : Continuous θ) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hψ : Pulse ψ) (T : ℝ) : ContDiff ℝ ∞ (phys θ g ψ T) := by
  have hp : ContDiff ℝ ∞ (fun x : Space (d+1) => 10 / T * ψ (10 / T * vert x)) :=
    contDiff_const.mul (hψ.smooth.comp (contDiff_const.mul contDiff_vert))
  exact (Complex.ofRealCLM.contDiff.comp hp).mul (contDiff_wave_shift hθ hg hgc T)

theorem phys_eq_zero (θ g : Space d → ℝ) (hψ : Pulse ψ) (hT : 0 < T)
    (x : Space (d+1)) (hx : T / 10 < |vert x|) : phys θ g ψ T x = 0 := by
  have hz : ψ (10 / T * vert x) = 0 := by
    by_contra hn
    have h := abs_le.mpr (hψ.inside (subset_tsupport ψ hn))
    rw [abs_mul, abs_of_pos (show 0 < 10 / T by positivity), div_mul_eq_mul_div,
      div_le_iff₀ hT] at h
    linarith
  simp [phys, hz]

private theorem tsupport_slab {f : Space (d+1) → ℂ}
    (hf : ∀ x, T / 10 < |vert x| → f x = 0) :
    tsupport f ⊆ {x | |vert x| ≤ T / 10} :=
  closure_minimal (fun x hx => le_of_not_gt fun h => hx (hf x h))
    (isClosed_le contDiff_vert.continuous.abs continuous_const)

theorem tsupport_phys_slab (θ g : Space d → ℝ) (hψ : Pulse ψ) (hT : 0 < T) :
    tsupport (phys θ g ψ T) ⊆ {x | |vert x| ≤ T / 10} :=
  tsupport_slab (phys_eq_zero θ g hψ hT)

theorem exists_cutoff (d : ℕ) : ∃ ρ : Space d → ℝ, Cutoff ρ := by
  let b : ContDiffBump (0 : Space d) := ⟨15, 20, by norm_num, by norm_num⟩
  refine ⟨b, b.contDiff, b.tsupport_eq.subset, fun _ => ⟨b.nonneg, b.le_one⟩, ?_⟩
  intro x hx
  exact b.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, dist_zero_right])

variable {f : Space (d+1) → ℂ} {ρ : Space d → ℝ}

theorem contDiff_trunc (hf : ContDiff ℝ ∞ f) (hρ : Cutoff ρ) (T : ℝ) :
    ContDiff ℝ ∞ (trunc f ρ T) := by
  have hs : ContDiff ℝ ∞ (fun x : Space (d+1) => T⁻¹ • hor x) :=
    (contDiff_const (c := T⁻¹)).smul (contDiff_hor (d := d))
  exact (Complex.ofRealCLM.contDiff.comp (hρ.smooth.comp hs)).mul hf

theorem trunc_eq_zero (hf : ∀ x, T / 10 < |vert x| → f x = 0) (ρ : Space d → ℝ)
    (x : Space (d+1)) (hx : T / 10 < |vert x|) : trunc f ρ T x = 0 := by
  rw [trunc, hf x hx, mul_zero]

theorem tsupport_trunc_slab (hf : ∀ x, T / 10 < |vert x| → f x = 0) (ρ : Space d → ℝ) :
    tsupport (trunc f ρ T) ⊆ {x | |vert x| ≤ T / 10} :=
  tsupport_slab (trunc_eq_zero hf ρ)

/-- The cutoff restricts the horizontal coordinates even on the closed support. -/
theorem tsupport_trunc_hor (f : Space (d+1) → ℂ) (hρ : Cutoff ρ) (hT : 0 < T) :
    tsupport (trunc f ρ T) ⊆ {x | ‖hor x‖ ≤ 20*T} := by
  refine closure_minimal ?_ (isClosed_le contDiff_hor.continuous.norm continuous_const)
  intro x hx
  have hn : ρ (T⁻¹ • hor x) ≠ 0 := by
    intro hz
    exact hx (by simp [trunc, hz])
  have h := hρ.inside (subset_tsupport ρ hn)
  rwa [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀' hT] at h

/-- The horizontal and vertical bounds leave a strict margin inside the test ball. -/
theorem tsupport_trunc (hf : ∀ x, T / 10 < |vert x| → f x = 0) (hρ : Cutoff ρ)
    (hT : 0 < T) : tsupport (trunc f ρ T) ⊆ Metric.ball 0 (21*T) := by
  intro x hx
  have hu : ‖hor x‖ ≤ 20*T := tsupport_trunc_hor f hρ hT hx
  have hv : |vert x| ≤ T / 10 := tsupport_trunc_slab hf ρ hx
  have he := gaugeJoin_norm_sq ((gaugeJoin d).symm x)
  rw [ContinuousLinearEquiv.apply_symm_apply] at he
  change ‖x‖ ^ 2 = ‖hor x‖ ^ 2 + vert x ^ 2 at he
  rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) (by positivity),
    he, ← sq_abs (vert x)]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hu 2, pow_le_pow_left₀ (abs_nonneg _) hv 2]

theorem hasCompactSupport_trunc (hf : ∀ x, T / 10 < |vert x| → f x = 0) (hρ : Cutoff ρ)
    (hT : 0 < T) : HasCompactSupport (trunc f ρ T) :=
  (isCompact_closedBall (0 : Space (d+1)) (21*T)).of_isClosed_subset (isClosed_tsupport _)
    ((tsupport_trunc hf hρ hT).trans Metric.ball_subset_closedBall)

theorem norm_trunc_le (f : Space (d+1) → ℂ) (hρ : Cutoff ρ) (T : ℝ) (x : Space (d+1)) :
    ‖trunc f ρ T x‖ ≤ ‖f x‖ := by
  rw [trunc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ.range _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hρ.range _).2

/-- Pointwise cost of truncation in terms of the horizontal second moment. -/
theorem norm_sub_trunc_sq_le (f : Space (d+1) → ℂ) (hρ : Cutoff ρ) (hT : 0 < T)
    (x : Space (d+1)) :
    ‖f x - trunc f ρ T x‖ ^ 2 ≤ 1 / T ^ 2 * (‖hor x‖ ^ 2 * ‖f x‖ ^ 2) := by
  have h (u : Space d) : 1 - ρ u ≤ ‖u‖ := by
    by_cases hu : ‖u‖ ≤ 15
    · rw [hρ.flat u hu, sub_self]
      exact norm_nonneg _
    · linarith [(hρ.range u).1]
  rw [trunc, ← one_sub_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hρ.range _).2)]
  calc
    _ ≤ (‖T⁻¹ • hor x‖ * ‖f x‖) ^ 2 := by
      exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr (hρ.range _).2) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (h _) (norm_nonneg _)) 2
    _ = _ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      ring

end Stein
