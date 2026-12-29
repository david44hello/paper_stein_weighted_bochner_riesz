-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Packet
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

open scoped ContDiff

variable {d : ℕ} {z : ℝ}

/-- A smooth nonnegative bump of positive mass at any prescribed scale. -/
theorem exists_packetBump [NeZero d] (hz : 0 < z) : ∃ b : Space d → ℝ, PacketBump b z := by
  let b : ContDiffBump (0 : Space d) :=
    ⟨z / 2 / 2, z / 2, half_pos (half_pos hz), half_lt_self (half_pos hz)⟩
  exact ⟨b, b.contDiff, b.tsupport_eq.subset, b.nonneg', b.integral_pos⟩

/-- Translation does not change mass, and the dilation has Jacobian `Y ^ d`. -/
private theorem integral_scaled_sub (f : Space d → ℝ) (c : Space d) {Y : ℝ} (hY : 0 < Y) :
    (∫ x, f (Y • (x - c))) = (∫ x, f x) / Y ^ d := by
  rw [integral_sub_right_eq_self (fun x => f (Y • x)) c,
    Measure.integral_comp_smul_of_nonneg volume f Y (hR := hY.le),
    finrank_euclideanSpace_fin, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- At any point at most one term can be nonzero, also for a family of
derivatives whose supports lie in the same disjoint sets. -/
private theorem norm_sum_sq_of_disjoint {E : Type*} [NormedAddCommGroup E]
    {A : Finset ℝ} {s : ℝ → Set (Space d)} {f : ℝ → Space d → E}
    (hs : (A : Set ℝ).PairwiseDisjoint s) (hf : ∀ a, Function.support (f a) ⊆ s a)
    (x : Space d) :
    ‖∑ a ∈ A, f a x‖ ^ 2 = ∑ a ∈ A, ‖f a x‖ ^ 2 := by
  by_cases h : ∃ a ∈ A, f a x ≠ 0
  · obtain ⟨a, ha, hax⟩ := h
    have hz : ∀ a' ∈ A, a' ≠ a → f a' x = 0 := by
      intro a' ha' hne
      by_contra hax'
      exact Set.disjoint_left.mp (hs ha' ha hne) (hf a' hax') (hf a hax)
    rw [Finset.sum_eq_single_of_mem a ha hz,
      Finset.sum_eq_single_of_mem a ha (fun a' ha' hne => by simp [hz a' ha' hne])]
  · push Not at h
    rw [Finset.sum_eq_zero h, Finset.sum_eq_zero fun a ha => by simp [h a ha]]
    simp

private theorem integral_norm_sum_sq_of_disjoint {E : Type*} [NormedAddCommGroup E]
    {A : Finset ℝ} {s : ℝ → Set (Space d)} {f : ℝ → Space d → E}
    (hs : (A : Set ℝ).PairwiseDisjoint s) (hf : ∀ a, Function.support (f a) ⊆ s a)
    (hc : ∀ a, Continuous (f a)) (hk : ∀ a, HasCompactSupport (f a)) :
    (∫ x, ‖∑ a ∈ A, f a x‖ ^ 2) = ∑ a ∈ A, ∫ x, ‖f a x‖ ^ 2 := by
  simp_rw [norm_sum_sq_of_disjoint hs hf]
  apply integral_finsetSum A (f := fun a x => ‖f a x‖ ^ 2)
  intro a _
  apply Continuous.integrable_of_hasCompactSupport
  · exact (hc a).norm.pow 2
  · exact (hk a).comp_left (g := fun y : E => ‖y‖ ^ 2) (by simp)

namespace PacketBump

variable {b : Space d → ℝ} {v : Space d} {h Y H a : ℝ} {A : Finset ℝ}

theorem integral_tile [NeZero d] (_hb : PacketBump b z) (hY : 0 < Y) :
    (∫ x, tile b v h Y a x) = (∫ x, b x) / Y ^ d :=
  integral_scaled_sub b ((h*a) • v) hY

theorem integral_tile_sq [NeZero d] (_hb : PacketBump b z) (hY : 0 < Y) :
    (∫ x, tile b v h Y a x ^ 2) = (∫ x, b x ^ 2) / Y ^ d :=
  integral_scaled_sub (fun x => b x ^ 2) ((h*a) • v) hY

variable (hb : PacketBump b z)
include hb

theorem compact : HasCompactSupport b :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hb.inside

theorem tile_smooth [NeZero d] : ContDiff ℝ ∞ (tile b v h Y a) :=
  hb.smooth.comp (ContDiff.const_smul Y (contDiff_id.sub contDiff_const))

theorem tile_nonneg [NeZero d] (x : Space d) : 0 ≤ tile b v h Y a x := hb.nonneg _

/-- For Y > 0 the translated tile is supported within distance z/(2Y) of (h*a) • v. -/
theorem tile_inside [NeZero d] (hY : 0 < Y) :
    tsupport (tile b v h Y a) ⊆ Metric.closedBall ((h*a) • v) (z / 2 / Y) := by
  intro x hx
  have hmem := hb.inside (tsupport_comp_subset_preimage
    (f := fun u : Space d => Y • (u - (h*a) • v)) b (by fun_prop) hx)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos hY] at hmem
  rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ hY, mul_comm]
  exact hmem

theorem fderiv_tile [NeZero d] (x : Space d) :
    fderiv ℝ (tile b v h Y a) x = Y • fderiv ℝ b (Y • (x - (h*a) • v)) := by
  have haff : HasFDerivAt (fun u : Space d => Y • (u - (h*a) • v))
      (Y • ContinuousLinearMap.id ℝ (Space d)) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const ((h*a) • v)).const_smul Y
  have hd := hb.smooth.differentiable (by norm_num)
  refine ((hd _).hasFDerivAt.comp x haff).fderiv.trans ?_
  ext w
  simp

variable [NeZero d]

theorem tile_compact (hY : 0 < Y) : HasCompactSupport (tile b v h Y a) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hb.tile_inside hY)

theorem profile_smooth : ContDiff ℝ ∞ (profile A b v h Y) :=
  ContDiff.sum (s := A) (f := tile b v h Y) fun _ _ => hb.tile_smooth

theorem profile_nonneg (x : Space d) : 0 ≤ profile A b v h Y x :=
  Finset.sum_nonneg fun _ _ => hb.tile_nonneg x

theorem profile_compact (hY : 0 < Y) : HasCompactSupport (profile A b v h Y) := by
  have heq : profile A b v h Y = ∑ a ∈ A, tile b v h Y a := by
    ext x
    rw [profile, Finset.sum_apply]
  rw [heq]
  exact HasCompactSupport.finset_sum fun _ _ => hb.tile_compact hY

theorem profile_inside (hz' : z ≤ 1 / 2) (hv : ‖v‖ = 1)
    (hh : 0 < h) (hY : 0 < Y) (hH : 2 ≤ H) (hscale : 2 * H ≤ h * Y)
    (hbox : ∀ a ∈ A, |a| ≤ 1) :
    tsupport (profile A b v h Y) ⊆ Metric.closedBall 0 (2*h) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  change ∑ a ∈ A, tile b v h Y a x ≠ 0 at hx
  obtain ⟨a, ha, hax⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  have hx' : x ∈ tsupport (tile b v h Y a) := subset_closure hax
  refine Metric.closedBall_subset_closedBall' ?_ (hb.tile_inside hY hx')
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hh, hv, mul_one]
  have hr : z / 2 / Y ≤ h := (div_le_iff₀ hY).mpr (by linarith)
  linarith [mul_le_of_le_one_right hh.le (hbox a ha)]

/-- Separation at the original scale forces strict separation of the closed tiles. -/
theorem tile_pairwiseDisjoint (hz' : z ≤ 1 / 2) (hv : ‖v‖ = 1)
    (hh : 0 < h) (hY : 0 < Y) (hH : 2 ≤ H) (hscale : 2 * H ≤ h * Y)
    (hsep : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → H⁻¹ ≤ |a - a'|) :
    (A : Set ℝ).PairwiseDisjoint (fun a => tsupport (tile b v h Y a)) := by
  intro a ha a' ha' hne
  refine Disjoint.mono (hb.tile_inside hY) (hb.tile_inside hY)
    (Metric.closedBall_disjoint_closedBall ?_)
  rw [dist_eq_norm, ← sub_smul, ← mul_sub, norm_smul, Real.norm_eq_abs,
    abs_mul, abs_of_pos hh, hv, mul_one, ← add_div, div_lt_iff₀ hY]
  have hH' : 0 < H := by linarith
  calc
    z / 2 + z / 2 < 2 := by linarith
    _ = 2 * H * H⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hH'.ne', mul_one]
    _ ≤ h * Y * |a - a'| :=
      mul_le_mul hscale (hsep a ha a' ha' hne) (by positivity) (by positivity)
    _ = h * |a - a'| * Y := by ring

theorem tile_integrable (hY : 0 < Y) : Integrable (tile b v h Y a) :=
  hb.tile_smooth.continuous.integrable_of_hasCompactSupport (hb.tile_compact hY)

theorem integral_fderiv_tile_sq (hY : 0 < Y) :
    (∫ x, ‖fderiv ℝ (tile b v h Y a) x‖ ^ 2) =
      Y ^ 2 * (∫ x, ‖fderiv ℝ b x‖ ^ 2) / Y ^ d := by
  simp only [hb.fderiv_tile, norm_smul, Real.norm_eq_abs, abs_of_pos hY, mul_pow]
  rw [integral_const_mul, integral_scaled_sub (fun x => ‖fderiv ℝ b x‖ ^ 2) ((h*a) • v) hY,
    mul_div_assoc]

theorem profile_integrable (hY : 0 < Y) : Integrable (profile A b v h Y) :=
  hb.profile_smooth.continuous.integrable_of_hasCompactSupport (hb.profile_compact hY)

theorem integral_profile (hY : 0 < Y) :
    (∫ x, profile A b v h Y x) = A.card * (∫ x, b x) / Y ^ d := by
  unfold profile
  rw [integral_finsetSum A (f := tile b v h Y) (fun _ _ => hb.tile_integrable hY)]
  simp only [hb.integral_tile hY, Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

theorem fderiv_profile (x : Space d) :
    fderiv ℝ (profile A b v h Y) x = ∑ a ∈ A, fderiv ℝ (tile b v h Y a) x :=
  fderiv_fun_sum (u := A) (A := tile b v h Y) fun _ _ =>
    hb.tile_smooth.differentiable (by norm_num) x

/-- The squared L² norms of separated tiles add without cross terms. -/
theorem integral_profile_sq (hz' : z ≤ 1 / 2) (hv : ‖v‖ = 1)
    (hh : 0 < h) (hY : 0 < Y) (hH : 2 ≤ H) (hscale : 2 * H ≤ h * Y)
    (hsep : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → H⁻¹ ≤ |a - a'|) :
    (∫ x, profile A b v h Y x ^ 2) = A.card * (∫ x, b x ^ 2) / Y ^ d := by
  have hd := hb.tile_pairwiseDisjoint hz' hv hh hY hH hscale hsep
  have he := integral_norm_sum_sq_of_disjoint (f := tile b v h Y) hd
    (fun _ => subset_closure) (fun _ => hb.tile_smooth.continuous)
    (fun _ => hb.tile_compact hY)
  simpa only [profile, Real.norm_eq_abs, sq_abs, hb.integral_tile_sq hY,
    Finset.sum_const, nsmul_eq_mul, mul_div_assoc] using he

/-- Differentiation preserves separation and contributes one factor of `Y`
before squaring the norm. -/
theorem integral_fderiv_profile_sq (hz' : z ≤ 1 / 2) (hv : ‖v‖ = 1)
    (hh : 0 < h) (hY : 0 < Y) (hH : 2 ≤ H) (hscale : 2 * H ≤ h * Y)
    (hsep : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → H⁻¹ ≤ |a - a'|) :
    (∫ x, ‖fderiv ℝ (profile A b v h Y) x‖ ^ 2) =
      Y ^ 2 * A.card * (∫ x, ‖fderiv ℝ b x‖ ^ 2) / Y ^ d := by
  have hd := hb.tile_pairwiseDisjoint hz' hv hh hY hH hscale hsep
  have he := integral_norm_sum_sq_of_disjoint
    (f := fun a => fderiv ℝ (tile b v h Y a)) hd (fun _ => support_fderiv_subset ℝ)
    (fun _ => hb.tile_smooth.continuous_fderiv (by simp))
    (fun _ => (hb.tile_compact hY).fderiv ℝ)
  simp only [hb.integral_fderiv_tile_sq hY, Finset.sum_const, nsmul_eq_mul] at he
  simp_rw [hb.fderiv_profile]
  rw [he]
  ring

theorem integral_fderiv_profile_sq_le (hz' : z ≤ 1 / 2) (hv : ‖v‖ = 1)
    (hh : 0 < h) (hY : 0 < Y) (hH : 2 ≤ H) (hscale : 2 * H ≤ h * Y)
    (hsep : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → H⁻¹ ≤ |a - a'|) :
    (∫ x, ‖fderiv ℝ (profile A b v h Y) x‖ ^ 2) ≤
      Y ^ 2 * A.card * (∫ x, ‖fderiv ℝ b x‖ ^ 2) / Y ^ d :=
  (hb.integral_fderiv_profile_sq hz' hv hh hY hH hscale hsep).le

end PacketBump
end Stein
