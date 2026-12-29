-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Chart
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

/-! Second-order estimates for a graph and the choice of a curved axis. -/

open scoped ContDiff
variable {d : ℕ} {φ : Space d → ℝ} {r β : ℝ}

/-- A nonzero Hessian of a twice continuously differentiable function
has a nonzero diagonal value on the unit sphere. -/
theorem exists_curved_unit (hc : ContDiffAt ℝ 2 φ 0)
    (hne : fderiv ℝ (fderiv ℝ φ) 0 ≠ 0) :
    ∃ v : Space d, ‖v‖ = 1 ∧ fderiv ℝ (fderiv ℝ φ) 0 v v ≠ 0 := by
  let A := fderiv ℝ (fderiv ℝ φ) 0
  have hs : ∀ x y, A x y = A y x := hc.isSymmSndFDerivAt (by simp)
  have hdiag : ∃ x, A x x ≠ 0 := by
    by_contra! hz
    apply hne
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    change A x y = 0
    have h := hz (x + y)
    rw [map_add, hs (x + y) x, hs (x + y) y, map_add, map_add, hz x, hz y, hs y x] at h
    linarith
  obtain ⟨x, hx⟩ := hdiag
  have hne' : x ≠ 0 := by
    rintro rfl
    simp at hx
  refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
  · simp [norm_smul, norm_ne_zero_iff.mpr hne']
  · change A _ _ ≠ 0
    simp [map_smul, smul_eq_mul, hx, norm_ne_zero_iff.mpr hne']

/-- A smooth graph has a Lipschitz Hessian on a smaller ball. -/
theorem hessian_holder_of_smooth (hr : 0 < r) (hc : ContDiffOn ℝ ∞ φ (Metric.ball 0 r)) :
    ∃ s M : ℝ, 0 < s ∧ s ≤ r ∧ 0 ≤ M ∧ ∀ x y, ‖x‖ < s → ‖y‖ < s →
      ‖fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y‖ ≤ M * ‖x - y‖ ^ (1 : ℝ) := by
  have h₂ : ContDiffAt ℝ 2 (fderiv ℝ φ) 0 :=
    (hc.contDiffAt (Metric.ball_mem_nhds _ hr)).fderiv_right (by simp)
  have h₁ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ φ)) 0 := h₂.fderiv_right (by norm_num)
  obtain ⟨K, u, hu, hK⟩ := h₁.exists_lipschitzOnWith
  obtain ⟨s, hs, hsu⟩ := Metric.mem_nhds_iff.mp hu
  have hmem (x : Space d) (hx : ‖x‖ < min s r) : x ∈ u :=
    hsu (by rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hx (min_le_left _ _))
  refine ⟨min s r, K, lt_min hs hr, min_le_right _ _, K.coe_nonneg, ?_⟩
  intro x y hx hy
  simpa only [Real.rpow_one, dist_eq_norm] using hK.dist_le_mul x (hmem x hx) y (hmem y hy)

private theorem tangent_quadratic_deriv (A : Space d →L[ℝ] Space d →L[ℝ] ℝ)
    (hs : ∀ x y, A x y = A y x) (x : Space d) :
    HasFDerivAt (fun y => A y y / 2) (A x) x := by
  have h := (A.hasFDerivAt (x := x)).clm_apply (hasFDerivAt_id x)
  have he : (A x).comp (ContinuousLinearMap.id ℝ (Space d)) + A.flip x = A x + A x := by
    apply ContinuousLinearMap.ext
    intro y
    change A x y + A y x = A x y + A x y
    rw [hs y x]
  simp only [id_eq] at h
  rw [he] at h
  simpa only [div_eq_inv_mul, ← two_smul ℝ, smul_smul,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] using h.const_mul (2 : ℝ)⁻¹

/-- Taylor bounds on the closed half-ball. Use a common bound on the
Hessian error over the ball of radius ‖x‖ in both mean value estimates. -/
theorem tangent_taylor (hr : 0 < r) (hb : 0 < β)
    (hc : ContDiffOn ℝ 2 φ (Metric.ball 0 r))
    (hz : φ 0 = 0) (hf : fderiv ℝ φ 0 = 0)
    {M : ℝ} (hM : 0 ≤ M)
    (hh : ∀ x y, ‖x‖ < r → ‖y‖ < r →
      ‖fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y‖ ≤ M * ‖x - y‖ ^ β) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x, ‖x‖ ≤ r / 2 →
      |φ x - fderiv ℝ (fderiv ℝ φ) 0 x x / 2| ≤ D * ‖x‖ ^ (2 + β) ∧
      ‖fderiv ℝ φ x‖ ≤ D * ‖x‖ := by
  let A := fderiv ℝ (fderiv ℝ φ) 0
  have hs : ∀ x y, A x y = A y x :=
    (hc.contDiffAt (Metric.ball_mem_nhds _ hr)).isSymmSndFDerivAt (by simp)
  let D := max 1 (max M (M * r ^ β + ‖A‖))
  have hMD : M ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hAD : M * r ^ β + ‖A‖ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D, le_max_left _ _, ?_⟩
  intro x hx
  let S := Metric.closedBall (0 : Space d) ‖x‖
  have hcv : Convex ℝ S := convex_closedBall _ _
  have h0 : (0 : Space d) ∈ S := Metric.mem_closedBall_self (norm_nonneg _)
  have hxS : x ∈ S := by simp [S]
  have hn {y} (hy : y ∈ S) : ‖y‖ ≤ ‖x‖ := by simpa [S] using hy
  have hxr := hx.trans_lt (half_lt_self hr)
  have hc' (y) (hy : y ∈ S) : ContDiffAt ℝ 2 φ y :=
    hc.contDiffAt (Metric.isOpen_ball.mem_nhds (by
      rw [Metric.mem_ball, dist_zero_right]
      exact (hn hy).trans_lt hxr))
  have hd (y) (hy : y ∈ S) : DifferentiableAt ℝ (fderiv ℝ φ) y := by
    have h₁ : ContDiffAt ℝ 1 (fderiv ℝ φ) y := (hc' y hy).fderiv_right (by norm_num)
    exact h₁.differentiableAt one_ne_zero
  have hbnd (y) (hy : y ∈ S) : ‖fderiv ℝ (fderiv ℝ φ) y - A‖ ≤ M * ‖x‖ ^ β := by
    have h := hh y 0 ((hn hy).trans_lt hxr) (by simpa using hr)
    rw [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (hn hy) hb.le) hM)
  have hgrad (y) (hy : y ∈ S) : ‖fderiv ℝ φ y - A y‖ ≤ M * ‖x‖ ^ β * ‖x‖ := by
    have h := hcv.norm_image_sub_le_of_norm_fderiv_le' hd hbnd h0 hy
    rw [hf, sub_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hn hy) (by positivity))
  constructor
  · let R := fun y => φ y - A y y / 2
    have hR (y) (hy : y ∈ S) : HasFDerivAt R (fderiv ℝ φ y - A y) y :=
      ((hc' y hy).differentiableAt (by norm_num)).hasFDerivAt.sub
        (tangent_quadratic_deriv A hs y)
    have h := hcv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := fun y => fderiv ℝ φ y - A y) (fun y hy => (hR y hy).hasFDerivWithinAt)
      hgrad h0 hxS
    have hzero : R 0 = 0 := by simp [R, hz]
    rw [hzero, sub_zero, sub_zero, Real.norm_eq_abs] at h
    refine h.trans ?_
    rw [Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2) hb.le,
      Real.rpow_two]
    calc
      _ = M * (‖x‖ ^ 2 * ‖x‖ ^ β) := by ring
      _ ≤ D * (‖x‖ ^ 2 * ‖x‖ ^ β) := mul_le_mul_of_nonneg_right hMD (by positivity)
  · have hpow := Real.rpow_le_rpow (norm_nonneg _) hxr.le hb.le
    calc
      _ ≤ ‖fderiv ℝ φ x - A x‖ + ‖A x‖ := sub_le_iff_le_add.mp (norm_sub_norm_le _ _)
      _ ≤ M * ‖x‖ ^ β * ‖x‖ + ‖A‖ * ‖x‖ := add_le_add (hgrad x hxS) (A.le_opNorm x)
      _ = (M * ‖x‖ ^ β + ‖A‖) * ‖x‖ := (add_mul _ _ _).symm
      _ ≤ D * ‖x‖ := mul_le_mul_of_nonneg_right
        ((add_le_add_left (mul_le_mul_of_nonneg_left hpow hM) _).trans hAD) (norm_nonneg _)

/-- Cut off the input of the rotated graph. The image stays in the open
ball, and the cutoff is identically one on the open half-ball. -/
private theorem tangent_extension (hr : 0 < r) (hc : ContDiffOn ℝ 2 φ (Metric.ball 0 r))
    (U : Space d ≃ₗᵢ[ℝ] Space d) :
    ∃ θ : Space d → ℝ, ContDiff ℝ 2 θ ∧ ∀ x, ‖x‖ < r / 2 →
      θ x = φ (U x) ∧ fderiv ℝ θ x = (fderiv ℝ φ (U x)).comp (U : Space d →L[ℝ] Space d) := by
  let b : ContDiffBump (0 : Space d) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let g := fun x => b x • U x
  have hg : ContDiff ℝ 2 g := b.contDiff.smul U.contDiff
  have hball (x : Space d) : g x ∈ Metric.ball (0 : Space d) r := by
    rw [Metric.mem_ball, dist_zero_right]
    by_cases hx : ‖x‖ < r
    · rw [show g x = b x • U x from rfl, norm_smul, U.norm_map,
        Real.norm_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans_lt hx
    · have hb : b x = 0 := b.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_not_gt hx)
      simpa [g, hb] using hr
  refine ⟨φ ∘ g, hc.comp_contDiff hg hball, ?_⟩
  intro x hx
  have hl : (φ ∘ g) =ᶠ[𝓝 x] φ ∘ U := by
    filter_upwards [b.eventuallyEq_one_of_mem_ball (x := x) (by
      rw [Metric.mem_ball, dist_zero_right]
      exact hx)] with y hy
    change b y = 1 at hy
    simp [g, hy]
  have hU : HasFDerivAt U (U : Space d →L[ℝ] Space d) x :=
    U.toContinuousLinearEquiv.hasFDerivAt
  have hφ : ContDiffAt ℝ 2 φ (U x) := hc.contDiffAt (Metric.isOpen_ball.mem_nhds (by
    rw [Metric.mem_ball, dist_zero_right, U.norm_map]
    exact hx.trans (half_lt_self hr)))
  have hcomp := (hφ.differentiableAt (by norm_num)).hasFDerivAt.comp x hU
  exact ⟨hl.eq_of_nhds, (hcomp.congr_of_eventuallyEq hl).fderiv⟩

/-- Put a curved tangent direction on the first axis, preserving the vertical
coordinate and the local epigraph. Both regularity hypotheses give the same
Taylor estimate with the exponent selected by `regularity`. -/
theorem chart_of_curvedPatch {d : ℕ} [NeZero d] {Ω : Set (Space (d+1))}
    {β : ℝ} {smooth : Bool} (hb : 0 < β) (hb1 : β ≤ 1)
    (hp : CurvedPatch Ω β smooth) : Nonempty (Chart Ω (regularity β smooth)) := by
  obtain ⟨p, e, φ, r, a, _, he, hr, ha, hz, hf, hne, hgraph, hc, hreg⟩ := hp
  have hγ : regularity β smooth ∈ Ioc (0 : ℝ) 1 := by
    cases smooth <;> simp [regularity, hb, hb1]
  have hholder : ∃ s M : ℝ, 0 < s ∧ s ≤ r ∧ 0 ≤ M ∧ ∀ x y, ‖x‖ < s → ‖y‖ < s →
      ‖fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y‖ ≤
        M * ‖x - y‖ ^ regularity β smooth := by
    cases smooth
    · obtain ⟨M, hM, hh⟩ := hreg
      exact ⟨r, M, hr, le_rfl, hM, hh⟩
    · exact hessian_holder_of_smooth hr hreg
  obtain ⟨s, M, hs, hsr, hM, hh⟩ := hholder
  have hc' := hc.mono (Metric.ball_subset_ball hsr)
  obtain ⟨D, hD, hTaylor⟩ := tangent_taylor hs hγ.1 hc' hz hf hM hh
  obtain ⟨v, hv, hμ⟩ := exists_curved_unit (hc.contDiffAt (Metric.ball_mem_nhds _ hr)) hne
  let w : Space d := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have hw : ‖w‖ = 1 := by simp [w, EuclideanSpace.single]
  obtain ⟨U, hU⟩ : ∃ U : Space d ≃ₗᵢ[ℝ] Space d, U w = v :=
    ⟨_, Submodule.reflection_sub (hw.trans hv.symm)⟩
  let E := (U.toContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans e
  obtain ⟨θ, hθ, hloc⟩ := tangent_extension hs hc' U
  have hsmall : s / 2 / 2 < s / 2 := half_lt_self (half_pos hs)
  have h0 := hloc 0 (by simpa using half_pos hs)
  have hzero : θ 0 = 0 := by simpa [hz] using h0.1
  refine ⟨{
    p := p
    e := E
    θ := θ
    μ := fderiv ℝ (fderiv ℝ φ) 0 v v
    D := D
    r := s / 2 / 2
    a := a
    iso := ?_
    curved := hμ
    bound := hD
    hr := half_pos (half_pos hs)
    ha := ha
    zero := hzero
    flat := ?_
    graph := ?_
    regular := hθ.of_le (by norm_num)
    localRegular := hθ.contDiffOn
    slope := ?_
    axis := ?_ }⟩
  · intro z
    change ‖e (U z.1, z.2)‖ ^ 2 = _
    rw [he]
    simp
  · simpa [hf] using h0.2
  · intro x t hx ht
    rw [(hloc x (hx.trans hsmall)).1]
    exact hgraph (U x) t (by
      rw [U.norm_map]
      exact ((hx.trans hsmall).trans (half_lt_self hs)).trans_le hsr) ht
  · intro x hx
    rw [(hloc x (hx.trans_lt hsmall)).2, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
    simpa only [U.norm_map] using
      (hTaylor (U x) (by rw [U.norm_map]; exact hx.trans hsmall.le)).2
  · intro t ht
    have htw : ‖t • w‖ = |t| := by simp [norm_smul, hw]
    have htv : ‖t • v‖ = |t| := by simp [norm_smul, hv]
    have h := (hTaylor (t • v) (htv.le.trans (ht.trans hsmall.le))).1
    let A := fderiv ℝ (fderiv ℝ φ) 0
    have heq : A (t • v) (t • v) / 2 = A v v / 2 * t ^ 2 := by
      rw [map_smul, map_smul]
      change t * (t * A v v) / 2 = _
      ring
    rw [htv, heq] at h
    rw [(hloc (t • w) (htw.le.trans_lt (ht.trans_lt hsmall))).1, map_smul, hU, hzero, sub_zero]
    exact h

end Stein
