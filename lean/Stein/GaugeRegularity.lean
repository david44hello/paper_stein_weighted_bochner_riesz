-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.GaugePatch
public import Mathlib.Analysis.Calculus.Deriv.Prod
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

/-! Radial coordinates for the gauge.

Parametrize a neighborhood by a point of the graph and a dilation factor
`1 + t`. At the origin the differential sends `(v,t)` to `(v,0) + t • b`,
where `b` is the original base point written in the linear coordinates.
Transversality gives invertibility. Homogeneity identifies the gauge with
one plus the last coordinate of the local inverse.
-/

namespace GaugePatch
variable {m n : ℕ} {K : Set (Space n)} {p : Space n} {U : Space n ≃ₗᵢ[ℝ] Space n}
  {e : (Space m × ℝ) ≃L[ℝ] Space n} {φ : Space m → ℝ}

private def radial (b : Space m × ℝ) (φ : Space m → ℝ) (z : Space m × ℝ) :=
  (1 + z.2) • (b + (z.1, φ z.1)) - b

private def radialLin (b : Space m × ℝ) : (Space m × ℝ) →L[ℝ] (Space m × ℝ) :=
  (ContinuousLinearMap.fst ℝ (Space m) ℝ).prod 0 +
    (ContinuousLinearMap.snd ℝ (Space m) ℝ).smulRight b

private theorem radialLin_apply (b z : Space m × ℝ) :
    radialLin b z = (z.1, 0) + z.2 • b := rfl

private theorem radial_bijective {b : Space m × ℝ} (hb : b.2 ≠ 0) :
    Function.Bijective (radialLin b).toLinearMap := by
  suffices hi : Function.Injective (radialLin b).toLinearMap from
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  change radialLin b z = 0 at hz
  rw [radialLin_apply] at hz
  have ht : z.2 * b.2 = 0 := by simpa using congrArg Prod.snd hz
  have ht0 : z.2 = 0 := (mul_eq_zero.mp ht).resolve_right hb
  rw [ht0, zero_smul, add_zero] at hz
  have hx := congrArg Prod.fst hz
  exact Prod.ext hx ht0

variable (h : GaugePatch K p U e φ)
include h

private theorem radial_zero (b : Space m × ℝ) : radial b φ 0 = 0 := by
  simp [radial, h.zero, Prod.mk_zero_zero]

private theorem radial_deriv (b : Space m × ℝ) :
    HasFDerivAt (radial b φ) (radialLin b) 0 := by
  have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : Space m × ℝ))
  have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : Space m × ℝ))
  have hg := h₁.prodMk (h.flat.comp (0 : Space m × ℝ) h₁)
  have hd := ((h₂.const_add 1).smul (hg.const_add b)).sub_const b
  change HasFDerivAt (radial b φ) _ _ at hd
  simpa [radialLin, h.zero, Prod.mk_zero_zero] using hd

omit h in
private theorem radial_regular {k : WithTop ℕ∞} (hk : ContDiffAt ℝ k φ 0)
    (b : Space m × ℝ) : ContDiffAt ℝ k (radial b φ) 0 := by
  have hg := hk.comp (f := Prod.fst) (0 : Space m × ℝ) contDiffAt_fst
  exact ((contDiffAt_const.add contDiffAt_snd).smul
    (contDiffAt_const.add (contDiffAt_fst.prodMk hg))).sub contDiffAt_const

private theorem gauge_radial : ∀ᶠ z : Space m × ℝ in 𝓝 0,
    gauge K (p + U.symm (e (radial (e.symm (U p)) φ z))) = 1 + z.2 ∧
    0 < 1 + z.2 ∧ p + U.symm (e (radial (e.symm (U p)) φ z)) =
      (1 + z.2) • (p + U.symm (e (z.1, φ z.1))) := by
  have ht : Tendsto (@Prod.fst (Space m) ℝ) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt
  have hs : Tendsto (@Prod.snd (Space m) ℝ) (𝓝 0) (𝓝 0) := continuous_snd.continuousAt
  filter_upwards [ht.eventually h.on_graph, hs.eventually (eventually_gt_nhds
    (show (-1 : ℝ) < 0 by norm_num))] with z hz hz'
  have he : p + U.symm (e (radial (e.symm (U p)) φ z)) =
      (1 + z.2) • (p + U.symm (e (z.1, φ z.1))) := by
    simp only [radial, map_sub, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply,
      LinearIsometryEquiv.symm_apply_apply]
    abel
  have hp : 0 < 1 + z.2 := by linarith
  refine ⟨?_, hp, he⟩
  rw [he, gauge_smul_of_nonneg hp.le, hz, smul_eq_mul, mul_one]

private theorem coordinates {k : WithTop ℕ∞} (hk : ContDiffAt ℝ k φ 0) (hk0 : k ≠ 0) :
    ∃ g : Space m × ℝ → Space m × ℝ, ContDiffAt ℝ k g 0 ∧
      ∀ᶠ z : Space m × ℝ in 𝓝 0,
        gauge K (p + U.symm (e z)) = 1 + (g z).2 ∧ 0 < 1 + (g z).2 ∧
        p + U.symm (e z) = (1 + (g z).2) • (p + U.symm (e ((g z).1, φ (g z).1))) := by
  let b := e.symm (U p)
  let L := (LinearEquiv.ofBijective (radialLin b).toLinearMap
    (radial_bijective h.transverse.ne)).toContinuousLinearEquiv
  have hd : HasFDerivAt (radial b φ) (L : (Space m × ℝ) →L[ℝ] Space m × ℝ) 0 :=
    h.radial_deriv b
  have hc := radial_regular hk b
  let g := hc.localInverse hd hk0
  have hg : ContDiffAt ℝ k g 0 := h.radial_zero b ▸ hc.to_localInverse hd hk0
  have hgz : g 0 = 0 := by
    have he : g (radial b φ 0) = 0 := hc.localInverse_apply_image hd hk0
    rwa [h.radial_zero] at he
  have ht : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [hgz] using hg.continuousAt.tendsto
  have hr : ∀ᶠ z in 𝓝 (0 : Space m × ℝ), radial b φ (g z) = z := by
    have hi : ∀ᶠ z in 𝓝 (radial b φ 0), radial b φ (g z) = z :=
      (hc.hasStrictFDerivAt hd hk0).eventually_right_inverse
    rwa [h.radial_zero] at hi
  refine ⟨g, hg, ?_⟩
  filter_upwards [ht.eventually h.gauge_radial, hr] with z hz he
  change radial (e.symm (U p)) φ (g z) = z at he
  rwa [he] at hz

/-- The boundary point on the ray is in the local graph patch. -/
theorem normalized_on_graph : ∀ᶠ y in 𝓝 p, 0 < gauge K y ∧
    ∃ x : Space m, (gauge K y)⁻¹ • y = p + U.symm (e (x, φ x)) := by
  obtain ⟨g, _, hcoord⟩ := h.coordinates h.smooth (by norm_num)
  have ht : Tendsto (fun y => e.symm (U (y - p))) (𝓝 p) (𝓝 0) := by
    have hc : Continuous (fun y => e.symm (U (y - p))) := by fun_prop
    simpa using hc.continuousAt (x := p) |>.tendsto
  filter_upwards [ht.eventually hcoord] with y hy
  simp only [ContinuousLinearEquiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply,
    add_sub_cancel] at hy
  obtain ⟨he, hp, hsmul⟩ := hy
  rw [he]
  refine ⟨hp, (g (e.symm (U (y - p)))).1, ?_⟩
  exact (inv_smul_eq_iff₀ hp.ne').mpr hsmul

/-- The graph defining function in the original variables. -/
def defining (p : Space n) (U : Space n ≃ₗᵢ[ℝ] Space n)
    (e : (Space m × ℝ) ≃L[ℝ] Space n) (φ : Space m → ℝ) (y : Space n) : ℝ :=
  φ (e.symm (U (y - p))).1 - (e.symm (U (y - p))).2

theorem implicit_eq :
    ∀ᶠ y in 𝓝 p, defining p U e φ ((gauge K y)⁻¹ • y) = 0 := by
  filter_upwards [h.normalized_on_graph] with y hy
  obtain ⟨x, hx⟩ := hy.2
  simp [hx, defining]

/-- Local regularity in the translated graph coordinates. This also applies
to a smooth graph by taking `k = ∞`. -/
theorem regular_of_graph {k : WithTop ℕ∞} (hk : ContDiffAt ℝ k φ 0) (hk0 : k ≠ 0) :
    ContDiffAt ℝ k (fun z => gauge K (p + U.symm (e z))) 0 := by
  obtain ⟨g, hg, hcoord⟩ := h.coordinates hk hk0
  refine (contDiffAt_const (c := (1 : ℝ)) |>.add hg.snd).congr_of_eventuallyEq ?_
  exact hcoord.mono (fun _ hz => hz.1)

theorem regular : ContDiffAt ℝ 2 (fun z => gauge K (p + U.symm (e z))) 0 :=
  h.regular_of_graph h.smooth (by norm_num)

/-- Shrink any given cylinder so the gauge is C² on it and the graph
stays in the middle half of its vertical range. -/
theorem regular_cylinder {R A : ℝ} (hR : 0 < R) (hA : 0 < A) :
    ∃ r a : ℝ, 0 < r ∧ r < R ∧ 0 < a ∧ a ≤ A / 2 ∧
      (∀ x : Space m, ‖x‖ ≤ r → |φ x| ≤ a / 2) ∧
      ContDiffOn ℝ 2 (fun z => gauge K (p + U.symm (e z)))
        (Metric.closedBall 0 r ×ˢ Icc (-a) a) := by
  obtain ⟨b, hb, hball⟩ := Metric.eventually_nhds_iff.mp (h.regular.eventually (by norm_num))
  let a := min (A / 2) (b / 2)
  have ha : 0 < a := lt_min (half_pos hA) (half_pos hb)
  have hab : a < b := (min_le_right _ _).trans_lt (half_lt_self hb)
  have ht : ∀ᶠ x in 𝓝 (0 : Space m), |φ x| < a / 2 :=
    h.flat.continuousAt.abs.tendsto.eventually
      (eventually_lt_nhds (by simpa [h.zero] using half_pos ha))
  obtain ⟨d, hd, hφ⟩ := Metric.eventually_nhds_iff.mp ht
  let r := min (R / 2) (min a (d / 2))
  have hr : 0 < r := lt_min (half_pos hR) (lt_min ha (half_pos hd))
  have hrR : r < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hra : r ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hrd : r < d :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hd)
  refine ⟨r, a, hr, hrR, ha, min_le_left _ _, ?_, ?_⟩
  · exact fun x hx => (hφ (y := x) (by rw [dist_zero_right]; exact hx.trans_lt hrd)).le
  · intro z hz
    obtain ⟨hx, ht⟩ := hz
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    apply ContDiffAt.contDiffWithinAt
    apply hball
    rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
    exact (max_le (hx.trans hra) (abs_le.mpr ht)).trans_lt hab

/-- The unshifted gauge inherits the graph's regularity at the base point. -/
theorem regular_original {k : WithTop ℕ∞} (hk : ContDiffAt ℝ k φ 0) (hk0 : k ≠ 0) :
    ContDiffAt ℝ k (gauge K) p := by
  have hg : ContDiffAt ℝ k (fun y => e.symm (U (y - p))) p := by fun_prop
  have hc := h.regular_of_graph hk hk0
  have he : e.symm (U (p - p)) = 0 := by simp
  rw [← he] at hc
  simpa [Function.comp_def] using hc.comp p hg

/-- In these coordinates the differential is the last projection divided by
the last coordinate of the original base point. -/
theorem fderiv_apply (v : Space m × ℝ) :
    fderiv ℝ (fun z => gauge K (p + U.symm (e z))) 0 v = v.2 / (e.symm (U p)).2 := by
  let b := e.symm (U p)
  let f := fun z => gauge K (p + U.symm (e z))
  have hf : HasFDerivAt f (fderiv ℝ f 0) (radial b φ 0) := by
    rw [h.radial_zero]
    exact (h.regular.differentiableAt (by norm_num)).hasFDerivAt
  have hd := hf.comp 0 (h.radial_deriv b)
  have ht : HasFDerivAt (f ∘ radial b φ) (ContinuousLinearMap.snd ℝ (Space m) ℝ) 0 :=
    (hasFDerivAt_snd.const_add (1 : ℝ)).congr_of_eventuallyEq
      (h.gauge_radial.mono (fun _ hz => hz.1))
  obtain ⟨z, hz⟩ := (radial_bijective h.transverse.ne).2 v
  change radialLin b z = v at hz
  have he : fderiv ℝ f 0 (radialLin b z) = z.2 :=
    DFunLike.congr_fun (hd.unique ht) z
  rw [← hz, he, radialLin_apply]
  simp [b, h.transverse.ne]

theorem vertical_deriv :
    HasDerivAt (fun t : ℝ => gauge K (p + U.symm (e (0, t))))
      ((e.symm (U p)).2)⁻¹ 0 := by
  have hd := (h.regular.differentiableAt (by norm_num)).hasFDerivAt
  have ht := (hasDerivAt_const (0 : ℝ) (0 : Space m)).prodMk (hasDerivAt_id' 0)
  have hg := hd.comp_hasDerivAt (0 : ℝ) ht
  simpa [h.fderiv_apply, Function.comp_def] using hg

end GaugePatch
end Stein
