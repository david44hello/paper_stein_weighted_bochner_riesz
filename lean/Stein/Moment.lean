-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Plancherel
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.OperatorNorm
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {F : Space d → ℂ}

/-- The inverse Fourier integral of continuous compactly supported data has finite energy. -/
theorem integrable_norm_sq_fourierInv_of_continuous (hF : Continuous F)
    (hc : HasCompactSupport F) : Integrable (fun x => ‖𝓕⁻ F x‖ ^ 2) :=
  integrable_norm_sq_fourierInv (hF.integrable_of_hasCompactSupport hc)
    (hF.memLp_of_hasCompactSupport hc)

/-- Plancherel for continuous compactly supported data. -/
theorem integral_norm_sq_fourierInv_of_continuous (hF : Continuous F)
    (hc : HasCompactSupport F) :
    (∫ x, ‖𝓕⁻ F x‖ ^ 2) = ∫ u, ‖F u‖ ^ 2 :=
  integral_norm_sq_fourierInv (hF.integrable_of_hasCompactSupport hc)
    (hF.memLp_of_hasCompactSupport hc)

/-- In each coordinate the Fourier derivative rule supplies a factor of 2π times xᵢ. -/
private theorem norm_fourierInv_partial (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    (i : Fin d) (x : Space d) :
    ‖𝓕⁻ (fun u => fderiv ℝ F u (EuclideanSpace.single i 1)) x‖ =
      2 * π * (|x i| * ‖𝓕⁻ F x‖) := by
  have hD : Integrable (fderiv ℝ F) :=
    (hF.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hc.fderiv ℝ)
  rw [Real.fourierInv_eq_fourier_neg, ← Real.fourier_continuousLinearMap_apply hD,
    Real.fourier_fderiv (hF.continuous.integrable_of_hasCompactSupport hc)
      (hF.differentiable one_ne_zero) hD, VectorFourier.fourierSMulRight_apply,
    ← Real.fourierInv_eq_fourier_neg]
  simp [innerSL_apply_apply ℝ, EuclideanSpace.inner_single_right,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]

/-- Sum the squared coordinate identities before integrating. -/
private theorem sum_norm_sq_fourierInv_partial (hF : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) (x : Space d) :
    (∑ i : Fin d, ‖𝓕⁻ (fun u => fderiv ℝ F u (EuclideanSpace.single i 1)) x‖ ^ 2) =
      (2 * π) ^ 2 * (‖x‖ ^ 2 * ‖𝓕⁻ F x‖ ^ 2) := by
  simp only [norm_fourierInv_partial hF hc, mul_pow, sq_abs, EuclideanSpace.real_norm_sq_eq,
    Finset.sum_mul, Finset.mul_sum]

private theorem integrable_norm_sq_fourierInv_partial (hF : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) (i : Fin d) :
    Integrable (fun x => ‖𝓕⁻ (fun u => fderiv ℝ F u (EuclideanSpace.single i 1)) x‖ ^ 2) :=
  integrable_norm_sq_fourierInv_of_continuous
    ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (hc.fderiv_apply ℝ _)

/-- A compactly supported C¹ amplitude has an inverse transform with finite first L² moment. -/
theorem integrable_moment_fourierInv (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    Integrable (fun x => ‖x‖ ^ 2 * ‖𝓕⁻ F x‖ ^ 2) := by
  have h := integrable_finsetSum Finset.univ
    (fun i _ => integrable_norm_sq_fourierInv_partial hF hc i)
  simp_rw [sum_norm_sq_fourierInv_partial hF hc] at h
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity : (2 * π) ^ 2 ≠ 0))
    _).mp h

/-- Exact first moment identity in terms of the coordinate derivatives. -/
theorem integral_moment_fourierInv_eq (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    (2 * π) ^ 2 * (∫ x, ‖x‖ ^ 2 * ‖𝓕⁻ F x‖ ^ 2) =
      ∑ i : Fin d, ∫ u, ‖fderiv ℝ F u (EuclideanSpace.single i 1)‖ ^ 2 := by
  rw [← integral_const_mul]
  simp_rw [← sum_norm_sq_fourierInv_partial hF hc]
  rw [integral_finsetSum _ (fun i _ => integrable_norm_sq_fourierInv_partial hF hc i)]
  exact Finset.sum_congr rfl fun i _ => integral_norm_sq_fourierInv_of_continuous
    ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (hc.fderiv_apply ℝ _)

/-- Bound each unit directional derivative by the operator norm. -/
theorem integral_moment_fourierInv_le (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    (∫ x, ‖x‖ ^ 2 * ‖𝓕⁻ F x‖ ^ 2) ≤ (d : ℝ) * (∫ u, ‖fderiv ℝ F u‖ ^ 2) := by
  have hD := hF.continuous_fderiv one_ne_zero
  have hD₂ : MemLp (fderiv ℝ F) 2 volume := hD.memLp_of_hasCompactSupport (hc.fderiv ℝ)
  have hπ : 1 ≤ (2 * π) ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
  refine le_trans (le_mul_of_one_le_left (integral_nonneg fun x =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)) hπ) ?_
  rw [integral_moment_fourierInv_eq hF hc]
  calc
    _ ≤ ∑ _i : Fin d, ∫ u, ‖fderiv ℝ F u‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      let e : Space d := EuclideanSpace.single i 1
      have hi : MemLp (fun u => fderiv ℝ F u e) 2 volume :=
        (hD.clm_apply continuous_const).memLp_of_hasCompactSupport (hc.fderiv_apply ℝ e)
      refine integral_mono hi.norm.integrable_sq hD₂.norm.integrable_sq fun u => ?_
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa [e, EuclideanSpace.single] using (fderiv ℝ F u).le_opNorm e
    _ = _ := by simp

variable {θ g : Space d → ℝ} {M : ℝ}

/-- At fixed time the wave is the inverse transform of the phase-modulated amplitude. -/
theorem wave_eq_fourierInv (θ g : Space d → ℝ) (x : Space d) (t : ℝ) :
    wave θ g x t = 𝓕⁻ (fun u => (g u : ℂ) * osc (t * θ u)) x := by
  rw [wave, Real.fourierInv_eq]
  refine integral_congr_ae (.of_forall fun u => ?_)
  dsimp only
  rw [real_inner_comm x u, osc, Real.fourierChar.map_add_eq_mul, Circle.coe_mul,
    Circle.smul_def, smul_eq_mul, osc]
  ring

private theorem compact_wave_amplitude (θ : Space d → ℝ) (hc : HasCompactSupport g) (t : ℝ) :
    HasCompactSupport (fun u => (g u : ℂ) * osc (t * θ u)) := by
  have h : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
  exact h.mul_right (f' := fun u => osc (t * θ u))

private theorem continuous_wave_amplitude (hθ : Continuous θ) (hg : Continuous g) (t : ℝ) :
    Continuous (fun u => (g u : ℂ) * osc (t * θ u)) := by
  simp only [osc, Real.fourierChar_apply]
  fun_prop

private theorem contDiff_wave_amplitude (hθ : ContDiff ℝ 1 θ) (hg : ContDiff ℝ 1 g) (t : ℝ) :
    ContDiff ℝ 1 (fun u => (g u : ℂ) * osc (t * θ u)) := by
  simp only [osc, Real.fourierChar_apply]
  simp only [← Complex.ofRealCLM_apply]
  fun_prop

/-- Each fixed-time wave has finite horizontal energy. -/
theorem integrable_norm_sq_wave (hθ : Continuous θ) (hg : Continuous g)
    (hc : HasCompactSupport g) (t : ℝ) :
    Integrable (fun x => ‖wave θ g x t‖ ^ 2) := by
  simp_rw [wave_eq_fourierInv]
  exact integrable_norm_sq_fourierInv_of_continuous (continuous_wave_amplitude hθ hg t)
    (compact_wave_amplitude θ hc t)

/-- The phase has unit modulus, so the wave energy is independent of time. -/
theorem integral_norm_sq_wave (hθ : Continuous θ) (hg : Continuous g)
    (hc : HasCompactSupport g) (t : ℝ) :
    (∫ x, ‖wave θ g x t‖ ^ 2) = ∫ u, (g u) ^ 2 := by
  simp_rw [wave_eq_fourierInv]
  rw [integral_norm_sq_fourierInv_of_continuous (continuous_wave_amplitude hθ hg t)
    (compact_wave_amplitude θ hc t)]
  simp only [norm_mul, osc, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The horizontal first L² moment is finite without a prescribed slope bound. -/
theorem integrable_moment_wave (hθ : ContDiff ℝ 1 θ) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (t : ℝ) :
    Integrable (fun x => ‖x‖ ^ 2 * ‖wave θ g x t‖ ^ 2) := by
  simp_rw [wave_eq_fourierInv]
  exact integrable_moment_fourierInv (contDiff_wave_amplitude hθ hg t)
    (compact_wave_amplitude θ hc t)

private theorem norm_fderiv_wave_amplitude (hθ : ContDiff ℝ 1 θ) (hg : ContDiff ℝ 1 g)
    (u : Space d) (t : ℝ) :
    ‖fderiv ℝ (fun v => (g v : ℂ) * osc (t * θ v)) u‖ ≤
      |g u| * (2 * π * (|t| * ‖fderiv ℝ θ u‖)) + ‖fderiv ℝ g u‖ := by
  have ha := Complex.ofRealCLM.hasFDerivAt.comp u
    (hg.differentiable one_ne_zero u).hasFDerivAt
  have hb := (Real.hasDerivAt_fourierChar (t * θ u)).hasFDerivAt.comp u
    ((hθ.differentiable one_ne_zero u).hasFDerivAt.const_mul t)
  have hab := (ha.mul hb).fderiv
  change ‖fderiv ℝ ((Complex.ofRealCLM ∘ g) * (osc ∘ (fun v => t * θ v))) u‖ ≤ _
  unfold osc
  rw [hab]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  simp only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs,
    Circle.norm_coe, one_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) ?_
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [norm_smul]
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  · simpa only [Complex.ofRealCLM_norm, one_mul] using
      Complex.ofRealCLM.opNorm_comp_le (fderiv ℝ g u)

private theorem sq_norm_fderiv_wave_amplitude (hθ : ContDiff ℝ 1 θ) (hg : ContDiff ℝ 1 g)
    (hM : ∀ u ∈ tsupport g, ‖fderiv ℝ θ u‖ ≤ M) (t : ℝ) (u : Space d) :
    ‖fderiv ℝ (fun v => (g v : ℂ) * osc (t * θ v)) u‖ ^ 2 ≤
      2 * (‖fderiv ℝ g u‖ ^ 2 + (2 * π * |t| * M) ^ 2 * (g u) ^ 2) := by
  have h : |g u| * (2 * π * (|t| * ‖fderiv ℝ θ u‖)) ≤ |g u| * (2 * π * (|t| * M)) := by
    by_cases hu : g u = 0
    · simp [hu]
    · have hu' := hM u (subset_tsupport g hu)
      gcongr
  refine (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_fderiv_wave_amplitude hθ hg u t).trans (add_le_add_left h _)) 2).trans ?_
  refine add_sq_le.trans (le_of_eq ?_)
  rw [mul_pow, sq_abs]
  ring

/-- The horizontal wave moment only uses the slope bound on the amplitude support. -/
theorem integral_moment_wave_le (hθ : ContDiff ℝ 1 θ) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (hM : ∀ u ∈ tsupport g, ‖fderiv ℝ θ u‖ ≤ M) (t : ℝ) :
    (∫ x, ‖x‖ ^ 2 * ‖wave θ g x t‖ ^ 2) ≤
      2 * (d : ℝ) * ((∫ u, ‖fderiv ℝ g u‖ ^ 2) + (2 * π * |t| * M) ^ 2 * (∫ u, (g u) ^ 2)) := by
  have hA := contDiff_wave_amplitude hθ hg t
  have hAc := compact_wave_amplitude θ hc t
  have hD : MemLp (fderiv ℝ (fun v => (g v : ℂ) * osc (t * θ v))) 2 volume :=
    (hA.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hAc.fderiv ℝ)
  have hgD : MemLp (fderiv ℝ g) 2 volume :=
    (hg.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hc.fderiv ℝ)
  have hg₂ : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hc
  have hi := hg₂.integrable_sq.const_mul ((2 * π * |t| * M) ^ 2)
  have hle := integral_mono hD.norm.integrable_sq ((hgD.norm.integrable_sq.add hi).const_mul 2)
    (sq_norm_fderiv_wave_amplitude hθ hg hM t)
  simp only [Pi.add_apply] at hle
  rw [integral_const_mul, integral_add hgD.norm.integrable_sq hi, integral_const_mul] at hle
  simp_rw [wave_eq_fourierInv]
  refine (integral_moment_fourierInv_le hA hAc).trans ?_
  rw [mul_comm 2 (d : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)

variable {ψ : ℝ → ℝ} {T : ℝ}

/-- Put time first, so that the inner integral is horizontal. -/
private theorem moment_join_volume :
    MeasurePreserving (fun z : ℝ × Space d => joinCoord z.2 z.1)
      (volume.prod volume) volume := by
  have h₁ := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_ofLp (Fin d))
  have h₂ := (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ)
    (Fin.last d)).symm _
  have h := (PiLp.volume_preserving_toLp (Fin (d+1))).comp (h₂.comp h₁)
  convert h using 1
  funext z
  exact congrArg (WithLp.toLp 2) (Fin.insertNth_last' z.1 z.2.ofLp).symm

private theorem moment_hor_join (x : Space d) (s : ℝ) : hor (joinCoord x s) = x := by
  ext i
  simp [hor, joinCoord]

private theorem moment_vert_join (x : Space d) (s : ℝ) : vert (joinCoord x s) = s := by
  simp [vert, joinCoord]

/-- A bound on nonnegative horizontal integrals gives integrability before using Fubini. -/
private theorem moment_slices {f : Space (d+1) → ℝ} {B : ℝ → ℝ} (hf : Continuous f)
    (hf₀ : ∀ y, 0 ≤ f y) (hB : Integrable B)
    (hi : ∀ s, Integrable (fun x => f (joinCoord x s)))
    (hle : ∀ s, (∫ x, f (joinCoord x s)) ≤ B s) :
    Integrable f ∧ (∫ y, f y) = (∫ s, ∫ x, f (joinCoord x s)) ∧
      (∫ y, f y) ≤ ∫ s, B s := by
  let j := fun z : ℝ × Space d => joinCoord z.2 z.1
  have hj : MeasurePreserving j (volume.prod volume) volume := moment_join_volume
  have hm : AEStronglyMeasurable (f ∘ j) (volume.prod volume) :=
    (hf.stronglyMeasurable.comp_measurable hj.measurable).aestronglyMeasurable
  have houter : Integrable (fun s => ∫ x, f (joinCoord x s)) := by
    refine hB.mono' hm.integral_prod_right' (.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun x => hf₀ _)]
    exact hle s
  have hprod : Integrable (f ∘ j) (volume.prod volume) := by
    refine (integrable_prod_iff hm).mpr ⟨.of_forall hi, ?_⟩
    simpa only [Function.comp_apply, j, Real.norm_of_nonneg (hf₀ _)] using houter
  have he : (∫ y, f y) = ∫ s, ∫ x, f (joinCoord x s) := by
    rw [← hj.map_eq, integral_map hj.measurable.aemeasurable hf.aestronglyMeasurable]
    exact integral_prod _ hprod
  exact ⟨(hj.integrable_comp hf.aestronglyMeasurable).mp hprod, he,
    he.le.trans (integral_mono houter hB hle)⟩

private theorem integrable_pulse_sq (hψ : Pulse ψ) (hT : 0 < T) :
    Integrable (fun s => (10 / T * ψ (10 / T * s)) ^ 2) := by
  have hc : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((subset_tsupport ψ).trans hψ.inside)
  have h₂ : MemLp ψ 2 volume := hψ.smooth.continuous.memLp_of_hasCompactSupport hc
  simp only [mul_pow]
  exact (h₂.integrable_sq.comp_mul_left' (by positivity : 10 / T ≠ 0)).const_mul _

private theorem integral_pulse_sq (ψ : ℝ → ℝ) (hT : 0 < T) :
    (∫ s, (10 / T * ψ (10 / T * s)) ^ 2) = 10 / T * ∫ u, ψ u ^ 2 := by
  simp only [mul_pow, integral_const_mul]
  rw [Measure.integral_comp_mul_left (fun u => ψ u ^ 2), smul_eq_mul,
    abs_of_pos (by positivity : 0 < (10 / T)⁻¹)]
  field_simp

/-- The support of the scaled pulse confines the translated wave time. -/
private theorem pulse_time_le (hψ : Pulse ψ) (hT : 0 < T) {s : ℝ}
    (hs : ψ (10 / T * s) ≠ 0) : |s - 10 * T| ≤ 11 * T := by
  have hu : 10 / T * s ∈ Icc (-1 : ℝ) 1 := hψ.inside (subset_tsupport ψ hs)
  rw [div_mul_eq_mul_div, mem_Icc, le_div_iff₀ hT, div_le_iff₀ hT] at hu
  rw [abs_le]
  constructor <;> linarith [hu.1, hu.2]

/-- A uniform bound for nonnegative weighted wave energies on the relevant time interval
gives integrability, an exact slicing formula and a bound for the packet. -/
theorem phys_slices {w : Space d → ℝ} {B : ℝ} (hψ : Pulse ψ) (hT : 0 < T)
    (hp : Continuous (phys θ g ψ T)) (hw : Continuous w) (hw₀ : ∀ x, 0 ≤ w x)
    (hi : ∀ t, Integrable (fun x => w x * ‖wave θ g x t‖ ^ 2))
    (hle : ∀ t, |t| ≤ 11 * T → (∫ x, w x * ‖wave θ g x t‖ ^ 2) ≤ B) :
    Integrable (fun y => w (hor y) * ‖phys θ g ψ T y‖ ^ 2) ∧
    (∫ y, w (hor y) * ‖phys θ g ψ T y‖ ^ 2) =
      (∫ s, (10 / T * ψ (10 / T * s)) ^ 2 * ∫ x, w x * ‖wave θ g x (s - 10 * T)‖ ^ 2) ∧
    (∫ y, w (hor y) * ‖phys θ g ψ T y‖ ^ 2) ≤ (10 / T * ∫ u, ψ u ^ 2) * B := by
  have hh : Continuous (hor (d := d)) := by
    unfold hor
    fun_prop
  have hslice (x : Space d) (s : ℝ) :
      w (hor (joinCoord x s)) * ‖phys θ g ψ T (joinCoord x s)‖ ^ 2 =
        (10 / T * ψ (10 / T * s)) ^ 2 * (w x * ‖wave θ g x (s - 10 * T)‖ ^ 2) := by
    rw [phys, moment_hor_join, moment_vert_join, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, mul_left_comm]
  have hs (s : ℝ) :
      Integrable (fun x => w (hor (joinCoord x s)) * ‖phys θ g ψ T (joinCoord x s)‖ ^ 2) := by
    simp_rw [hslice]
    exact (hi _).const_mul _
  have hb (s : ℝ) :
      (∫ x, w (hor (joinCoord x s)) * ‖phys θ g ψ T (joinCoord x s)‖ ^ 2) ≤
        (10 / T * ψ (10 / T * s)) ^ 2 * B := by
    simp_rw [hslice, integral_const_mul]
    by_cases hz : ψ (10 / T * s) = 0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_left (hle _ (pulse_time_le hψ hT hz)) (sq_nonneg _)
  have h := moment_slices (f := fun y => w (hor y) * ‖phys θ g ψ T y‖ ^ 2)
    ((hw.comp hh).mul (hp.norm.pow 2))
    (fun y => mul_nonneg (hw₀ _) (sq_nonneg _)) ((integrable_pulse_sq hψ hT).mul_const B) hs hb
  simpa only [hslice, integral_const_mul, integral_mul_const,
    integral_pulse_sq ψ hT] using h

private theorem phys_energy (hθ : Continuous θ) (hg : Continuous g)
    (hc : HasCompactSupport g) (hψ : Pulse ψ) (hT : 0 < T) (hp : Continuous (phys θ g ψ T)) :
    Integrable (fun x => ‖phys θ g ψ T x‖ ^ 2) ∧
    (∫ x, ‖phys θ g ψ T x‖ ^ 2) = (10 / T * ∫ u, ψ u ^ 2) * ∫ u, (g u) ^ 2 := by
  obtain ⟨hi, he, _⟩ := phys_slices (w := fun _ => 1) (B := ∫ u, (g u) ^ 2)
    hψ hT hp continuous_const (fun _ => zero_le_one)
    (fun t => by simpa only [one_mul] using integrable_norm_sq_wave hθ hg hc t)
    (fun t _ => by simp only [one_mul, integral_norm_sq_wave hθ hg hc, le_refl])
  simpa only [one_mul, integral_norm_sq_wave hθ hg hc, integral_mul_const,
    integral_pulse_sq ψ hT] using And.intro hi he

/-- The packet has finite energy in space and time. -/
theorem integrable_norm_sq_phys (hθ : Continuous θ) (hg : Continuous g)
    (hc : HasCompactSupport g) (hψ : Pulse ψ) (hT : 0 < T) (hp : Continuous (phys θ g ψ T)) :
    Integrable (fun x => ‖phys θ g ψ T x‖ ^ 2) :=
  (phys_energy hθ hg hc hψ hT hp).1

/-- The scaled pulse and the horizontal amplitude contribute separate energy factors. -/
theorem integral_norm_sq_phys (hθ : Continuous θ) (hg : Continuous g)
    (hc : HasCompactSupport g) (hψ : Pulse ψ) (hT : 0 < T) (hp : Continuous (phys θ g ψ T)) :
    (∫ x, ‖phys θ g ψ T x‖ ^ 2) = (10 / T * ∫ u, ψ u ^ 2) * ∫ u, (g u) ^ 2 :=
  (phys_energy hθ hg hc hψ hT hp).2

private theorem phys_moment (hθ : ContDiff ℝ 1 θ) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (hψ : Pulse ψ) (hT : 0 < T) (hp : Continuous (phys θ g ψ T))
    (hM : ∀ u ∈ tsupport g, ‖fderiv ℝ θ u‖ ≤ M) :
    Integrable (fun x => ‖hor x‖ ^ 2 * ‖phys θ g ψ T x‖ ^ 2) ∧
    (∫ x, ‖hor x‖ ^ 2 * ‖phys θ g ψ T x‖ ^ 2) ≤
      (10 / T * ∫ u, ψ u ^ 2) *
        (2 * (d : ℝ) * ((∫ u, ‖fderiv ℝ g u‖ ^ 2) +
          (2 * π * (11 * T) * M) ^ 2 * (∫ u, (g u) ^ 2))) := by
  have hle (t : ℝ) (ht : |t| ≤ 11 * T) :
      (∫ x, ‖x‖ ^ 2 * ‖wave θ g x t‖ ^ 2) ≤
        2 * (d : ℝ) * ((∫ u, ‖fderiv ℝ g u‖ ^ 2) +
          (2 * π * (11 * T) * M) ^ 2 * (∫ u, (g u) ^ 2)) := by
    have hpow : (2 * π * |t| * M) ^ 2 ≤ (2 * π * (11 * T) * M) ^ 2 := by
      rw [mul_pow _ M, mul_pow _ M]
      gcongr
    refine (integral_moment_wave_le hθ hg hc hM t).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hpow (integral_nonneg fun u => sq_nonneg _))) (by positivity)
  obtain ⟨hi, _, hbound⟩ := phys_slices (w := fun x => ‖x‖ ^ 2) hψ hT hp
    (by fun_prop) (fun _ => sq_nonneg _) (integrable_moment_wave hθ hg hc) hle
  exact ⟨hi, hbound⟩

/-- Compactness supplies a slope bound for finiteness of the horizontal moment. -/
theorem integrable_moment_phys (hθ : ContDiff ℝ 1 θ) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (hψ : Pulse ψ) (hT : 0 < T) (hp : Continuous (phys θ g ψ T)) :
    Integrable (fun x => ‖hor x‖ ^ 2 * ‖phys θ g ψ T x‖ ^ 2) := by
  obtain ⟨M, hM⟩ := (show IsCompact (tsupport g) from hc).exists_bound_of_continuousOn
    (hθ.continuous_fderiv one_ne_zero).continuousOn
  exact (phys_moment hθ hg hc hψ hT hp hM).1

/-- The horizontal packet moment with the slope bound on the amplitude support. -/
theorem integral_moment_phys_le (hθ : ContDiff ℝ 1 θ) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (hψ : Pulse ψ) (hT : 0 < T) (hp : Continuous (phys θ g ψ T))
    (hM : ∀ u ∈ tsupport g, ‖fderiv ℝ θ u‖ ≤ M) :
    (∫ x, ‖hor x‖ ^ 2 * ‖phys θ g ψ T x‖ ^ 2) ≤
      (10 / T * ∫ u, ψ u ^ 2) *
        (2 * (d : ℝ) * ((∫ u, ‖fderiv ℝ g u‖ ^ 2) +
          (2 * π * (11 * T) * M) ^ 2 * (∫ u, (g u) ^ 2))) :=
  (phys_moment hθ hg hc hψ hT hp hM).2

end Stein
