-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.GaugeRegularity
public import Mathlib.Analysis.Calculus.Gradient.Basic
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

/-! Standard last-coordinate splitting and geometric interpretation of the
supporting height. The other results also accept a user-provided splitting. -/

def gaugeJoinLinear (m : ℕ) : (Space m × ℝ) ≃ₗ[ℝ] Space (m + 1) where
  toFun z := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => z.1 i) z.2)
  invFun y := (WithLp.toLp 2 (fun i : Fin m => y i.castSucc), y (Fin.last m))
  left_inv z := by
    ext i <;> simp
  right_inv y := by
    ext i
    cases i using Fin.lastCases <;> simp
  map_add' x y := by
    ext i
    cases i using Fin.lastCases <;> simp
  map_smul' a x := by
    ext i
    cases i using Fin.lastCases <;> simp

/-- Place the scalar in the last coordinate of Euclidean space. -/
def gaugeJoin (m : ℕ) : (Space m × ℝ) ≃L[ℝ] Space (m + 1) :=
  (gaugeJoinLinear m).toContinuousLinearEquiv

variable {m : ℕ}

@[simp] theorem gaugeJoin_last (z : Space m × ℝ) :
    gaugeJoin m z (Fin.last m) = z.2 := by
  change Fin.snoc (α := fun _ => ℝ) (fun i => z.1 i) z.2 (Fin.last m) = _
  simp

@[simp] theorem gaugeJoin_castSucc (z : Space m × ℝ) (i : Fin m) :
    gaugeJoin m z i.castSucc = z.1 i := by
  change Fin.snoc (α := fun _ => ℝ) (fun j => z.1 j) z.2 i.castSucc = _
  simp

@[simp] theorem gaugeJoin_symm_snd (y : Space (m + 1)) :
    ((gaugeJoin m).symm y).2 = y (Fin.last m) := rfl

@[simp] theorem gaugeJoin_symm_fst (y : Space (m + 1)) (i : Fin m) :
    ((gaugeJoin m).symm y).1 i = y i.castSucc := rfl

/-- The splitting obeys the Euclidean norm identity used in a curved patch. -/
theorem gaugeJoin_norm_sq (z : Space m × ℝ) :
    ‖gaugeJoin m z‖ ^ 2 = ‖z.1‖ ^ 2 + z.2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.real_norm_sq_eq]
  simp

/-- Convert an orthogonal graph chart to the rigid motion in packet coordinates. -/
def gaugeRotation (e : (Space m × ℝ) ≃L[ℝ] Space (m + 1))
    (he : ∀ z, ‖e z‖ ^ 2 = ‖z.1‖ ^ 2 + z.2 ^ 2) :
    Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1) where
  toLinearEquiv := (e.symm.trans (gaugeJoin m)).toLinearEquiv
  norm_map' y := by
    change ‖gaugeJoin m (e.symm y)‖ = ‖y‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), gaugeJoin_norm_sq, ← he,
      e.apply_symm_apply]

@[simp] theorem gaugeRotation_symm_join (e : (Space m × ℝ) ≃L[ℝ] Space (m + 1))
    (he : ∀ z, ‖e z‖ ^ 2 = ‖z.1‖ ^ 2 + z.2 ^ 2) (z : Space m × ℝ) :
    (gaugeRotation e he).symm (gaugeJoin m z) = e z := by
  change e ((gaugeJoin m).symm (gaugeJoin m z)) = e z
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- Outward unit normal when the last coordinate points inwards. -/
def gaugeNormal (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) : Space (m + 1) :=
  - U.symm (EuclideanSpace.single (Fin.last m) (1 : ℝ))

variable {K : Set (Space (m + 1))} {p : Space (m + 1)}
  {U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)} {φ : Space m → ℝ}

@[simp] theorem gaugeNormal_norm (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)) :
    ‖gaugeNormal U‖ = 1 := by
  simp [gaugeNormal, EuclideanSpace.single]

theorem inner_gaugeNormal (U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1))
    (y : Space (m + 1)) : inner ℝ y (gaugeNormal U) = -U y (Fin.last m) := by
  rw [← U.inner_map_map y (gaugeNormal U)]
  simp [gaugeNormal, EuclideanSpace.inner_single_right]

namespace GaugePatch
/-- Construct the patch directly from a chart given in the form of the
local hypotheses of `CurvedPatch`. -/
theorem of_chart {e : (Space m × ℝ) ≃L[ℝ] Space (m + 1)}
    (hc : Convex ℝ K) (ho : (0 : Space (m + 1)) ∈ interior K)
    (he : ∀ z, ‖e z‖ ^ 2 = ‖z.1‖ ^ 2 + z.2 ^ 2)
    {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (hz : φ 0 = 0) (hf : fderiv ℝ φ 0 = 0)
    (hgraph : ∀ x t, ‖x‖ < r → |t| < a → (p + e (x, t) ∈ interior K ↔ φ x < t))
    (hs : ContDiffOn ℝ 2 φ (Metric.ball 0 r)) :
    GaugePatch K p (gaugeRotation e he) (gaugeJoin m) φ := by
  have hcd := hs.contDiffAt (Metric.ball_mem_nhds _ hr)
  have hd := (hcd.differentiableAt (by norm_num)).hasFDerivAt
  rw [hf] at hd
  refine of_cylinder hc ho hz hd hcd hr ha ?_
  intro x hx t ht
  rw [gaugeRotation_symm_join]
  exact hgraph x t hx ht

variable (h : GaugePatch K p U (gaugeJoin m) φ)
include h

/-- The tangent hyperplane supports the whole body. -/
theorem normal_support {y : Space (m + 1)} (hy : y ∈ closure K) :
    inner ℝ (y - p) (gaugeNormal U) ≤ 0 := by
  rw [inner_sub_left, inner_gaugeNormal, inner_gaugeNormal, sub_nonpos, neg_le_neg_iff]
  exact h.support hy

theorem normal_height : 0 < inner ℝ p (gaugeNormal U) := by
  rw [inner_gaugeNormal, neg_pos]
  exact h.transverse

/-- The supporting height bounds every inscribed radius centered at zero. -/
theorem radius_le_height {r : ℝ} (hr : 0 ≤ r) (hb : Metric.closedBall 0 r ⊆ K) :
    r ≤ inner ℝ p (gaugeNormal U) := by
  have hy : r • gaugeNormal U ∈ Metric.closedBall 0 r := by
    simp [Metric.mem_closedBall, norm_smul, Real.norm_of_nonneg hr]
  have hs := h.normal_support (subset_closure (hb hy))
  simpa [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sub_nonpos] using hs

theorem exists_radius :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall 0 r ⊆ K ∧ r ≤ inner ℝ p (gaugeNormal U) := by
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h.nhds
  exact ⟨r, hr, hb, h.radius_le_height hr.le hb⟩

omit h in
private theorem gradient_of_vertical {f : Space m × ℝ → ℝ}
    {L : (Space m × ℝ) →L[ℝ] ℝ} {c : ℝ}
    (hd : HasFDerivAt f L 0) (hv : ∀ z, L z = c * (-z.2)) :
    HasGradientAt (fun y => f ((gaugeJoin m).symm (U (y - p)))) (c • gaugeNormal U) p := by
  let A := U.toContinuousLinearEquiv.trans (gaugeJoin m).symm
  have hA : HasFDerivAt (fun y => A (y - p))
      (A : Space (m + 1) →L[ℝ] Space m × ℝ) p := by
    simpa [map_sub] using A.hasFDerivAt.sub_const (A p)
  have hf : HasFDerivAt f L (A (p - p)) := by simpa using hd
  have he : L.comp (A : Space (m + 1) →L[ℝ] Space m × ℝ) =
      InnerProductSpace.toDual ℝ (Space (m + 1)) (c • gaugeNormal U) := by
    ext y
    rw [ContinuousLinearMap.comp_apply, hv, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, real_inner_comm, inner_gaugeNormal]
    rfl
  rw [hasGradientAt_iff_hasFDerivAt, ← he]
  exact hf.comp p hA

/-- The normal is the gradient of the graph defining function in the
original coordinates. -/
theorem defining_gradient :
    HasGradientAt (defining p U (gaugeJoin m) φ) (gaugeNormal U) p := by
  have hg := (h.flat.comp (0 : Space m × ℝ) hasFDerivAt_fst).sub hasFDerivAt_snd
  simpa only [one_smul] using! (gradient_of_vertical (p := p) (U := U) (c := 1)
    hg (by intro z; simp))

/-- The derivative in the dilation parameter of the implicit equation
at `(p,1)` is the negative supporting height. -/
theorem implicit_deriv :
    HasDerivAt (fun t : ℝ => defining p U (gaugeJoin m) φ (t⁻¹ • p))
      (-inner ℝ p (gaugeNormal U)) 1 := by
  have ht : HasDerivAt (fun t : ℝ => t⁻¹ • p) (-p) 1 := by
    simpa using ((hasDerivAt_id' (1 : ℝ)).inv one_ne_zero).smul_const p
  have hg := hasGradientAt_iff_hasFDerivAt.mp h.defining_gradient
  have hd : HasFDerivAt (defining p U (gaugeJoin m) φ)
      (InnerProductSpace.toDual ℝ (Space (m + 1)) (gaugeNormal U)) ((1 : ℝ)⁻¹ • p) := by
    simpa using hg
  have he := hd.comp_hasDerivAt (1 : ℝ) ht
  rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_comm] at he
  exact he

/-- The gradient of the original gauge is the outward unit normal divided
by the supporting height. -/
theorem gauge_gradient :
    HasGradientAt (gauge K) ((inner ℝ p (gaugeNormal U))⁻¹ • gaugeNormal U) p := by
  have hd := (h.regular.differentiableAt (by norm_num)).hasFDerivAt
  have hg := gradient_of_vertical (p := p) (U := U)
    (c := (inner ℝ p (gaugeNormal U))⁻¹) hd (by
      intro z
      rw [h.fderiv_apply, inner_gaugeNormal, gaugeJoin_symm_snd]
      simp [div_eq_mul_inv, mul_comm])
  simpa using hg

end GaugePatch
end Stein
