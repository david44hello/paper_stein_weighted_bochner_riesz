-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Definitions
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

/-! Local geometry of a convex gauge at a graph patch.

The rigid motion taking the base point to the origin is `y ↦ U (y - p)`.
The linear equivalence `e` assembles the horizontal and vertical coordinates.
It is separate from the rotation since Lean gives the product the maximum norm.
-/

variable {m n : ℕ}

/-- A local epigraph for the interior in coordinates with horizontal tangent.
Convexity and an interior origin suffice, even without global compactness. -/
structure GaugePatch (K : Set (Space n)) (p : Space n) (U : Space n ≃ₗᵢ[ℝ] Space n)
    (e : (Space m × ℝ) ≃L[ℝ] Space n) (φ : Space m → ℝ) : Prop where
  convex : Convex ℝ K
  origin : (0 : Space n) ∈ interior K
  zero : φ 0 = 0
  flat : HasFDerivAt φ (0 : Space m →L[ℝ] ℝ) 0
  smooth : ContDiffAt ℝ 2 φ 0
  epigraph : ∀ᶠ z : Space m × ℝ in 𝓝 0, p + U.symm (e z) ∈ interior K ↔ φ z.1 < z.2

namespace GaugePatch

variable {K : Set (Space n)} {p : Space n} {U : Space n ≃ₗᵢ[ℝ] Space n}
  {e : (Space m × ℝ) ≃L[ℝ] Space n} {φ : Space m → ℝ}

theorem of_cylinder (hc : Convex ℝ K) (ho : (0 : Space n) ∈ interior K)
    (hz : φ 0 = 0) (hf : HasFDerivAt φ (0 : Space m →L[ℝ] ℝ) 0)
    (hs : ContDiffAt ℝ 2 φ 0) {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (he : ∀ x : Space m, ‖x‖ < r → ∀ t : ℝ, |t| < a →
      (p + U.symm (e (x, t)) ∈ interior K ↔ φ x < t)) :
    GaugePatch K p U e φ := by
  refine ⟨hc, ho, hz, hf, hs, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : Space m × ℝ) (lt_min hr ha)] with z hz'
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] at hz'
  exact he z.1 ((le_max_left _ _).trans_lt (lt_min_iff.mp hz').1)
    z.2 ((le_max_right _ _).trans_lt (lt_min_iff.mp hz').2)

variable (h : GaugePatch K p U e φ)
include h

theorem nhds : K ∈ 𝓝 (0 : Space n) := mem_interior_iff_mem_nhds.mp h.origin

/-- Points of the graph are on the gauge's unit level set. -/
theorem on_graph :
    ∀ᶠ x in 𝓝 (0 : Space m), gauge K (p + U.symm (e (x, φ x))) = 1 := by
  have ht : Tendsto (fun x => (x, φ x)) (𝓝 0) (𝓝 (0 : Space m × ℝ)) := by
    simpa [h.zero, Prod.mk_zero_zero] using (continuousAt_id.prodMk h.flat.continuousAt).tendsto
  filter_upwards [ht.eventually h.epigraph.eventually_nhds] with x hx
  apply (gauge_eq_one_iff_mem_frontier h.convex h.nhds).mpr
  refine ⟨?_, fun hi => (lt_irrefl (φ x)) (hx.self_of_nhds.mp hi)⟩
  have ht' : Tendsto (fun t : ℝ => (x, t)) (𝓝[>] (φ x)) (𝓝 (x, φ x)) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  have hc : Continuous (fun z => p + U.symm (e z)) := by fun_prop
  apply mem_closure_of_tendsto (hc.continuousAt.tendsto.comp ht')
  filter_upwards [ht'.eventually hx, self_mem_nhdsWithin] with t he ht
  exact interior_subset (he.mpr ht)

theorem gauge_eq_one : gauge K p = 1 := by
  simpa [h.zero, Prod.mk_zero_zero] using h.on_graph.self_of_nhds

theorem mem_closure : p ∈ closure K :=
  (gauge_le_one_iff_mem_closure h.convex h.nhds).mp h.gauge_eq_one.le

/-- Following a segment into the interior shows that the horizontal tangent
plane is supporting. The scalar coordinate increases in the inward direction. -/
theorem support_interior {y : Space n} (hy : y ∈ interior K) :
    (e.symm (U p)).2 ≤ (e.symm (U y)).2 := by
  let v := e.symm (U (y - p))
  have hd : HasDerivAt (fun t : ℝ => φ (t • v.1)) 0 0 := by
    have hf : HasFDerivAt φ (0 : Space m →L[ℝ] ℝ) ((0 : ℝ) • v.1) := by
      simpa using h.flat
    exact hf.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).smul_const v.1)
  suffices 0 ≤ v.2 by simpa [v, map_sub, sub_nonneg] using this
  apply le_of_tendsto hd.tendsto_slope_zero_right
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
    simpa using! ((continuous_id.smul (continuous_const (y := v))).continuousAt
      (x := (0 : ℝ))).continuousWithinAt (s := Ioi 0) |>.tendsto
  filter_upwards [ht.eventually h.epigraph, self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one' ℝ)).filter_mono nhdsWithin_le_nhds] with t he ht0 ht1
  change 0 < t at ht0
  have hi := h.convex.combo_interior_closure_mem_interior hy h.mem_closure ht0
    (sub_nonneg.mpr ht1.le) (by ring)
  have hseg : p + U.symm (e (t • v)) = t • y + (1 - t) • p := by
    simp [v, map_smul, smul_sub, sub_smul]
    abel
  rw [← hseg] at hi
  have hlt : φ (t • v.1) < t * v.2 := he.mp hi
  simp only [zero_add, zero_smul, h.zero, sub_zero, smul_eq_mul]
  exact (inv_mul_le_iff₀ ht0).mpr hlt.le

/-- The supporting inequality on all of `K`, by approximation from the interior. -/
theorem support {y : Space n} (hy : y ∈ closure K) :
    (e.symm (U p)).2 ≤ (e.symm (U y)).2 := by
  have ht : Tendsto (fun t : ℝ => (e.symm (U (t • (0 : Space n) + (1 - t) • y))).2)
      (𝓝[>] 0) (𝓝 (e.symm (U y)).2) := by
    have hc : Continuous (fun t : ℝ => (e.symm (U (t • (0 : Space n) + (1 - t) • y))).2) := by
      fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one' ℝ)).filter_mono nhdsWithin_le_nhds] with t ht0 ht1
  exact h.support_interior (h.convex.combo_interior_closure_mem_interior h.origin hy
    ht0 (sub_nonneg.mpr ht1.le) (by ring))

/-- Strict transversality of the ray from the original origin. -/
theorem transverse : (e.symm (U p)).2 < 0 := by
  have hc : Continuous (fun t : ℝ => U.symm (e (0, t))) := by fun_prop
  have hi : ∀ᶠ t : ℝ in 𝓝 0, U.symm (e (0, t)) ∈ interior K := by
    apply (hc.continuousAt (x := 0)).tendsto.eventually
    exact isOpen_interior.mem_nhds (by simpa [Prod.mk_zero_zero] using h.origin)
  obtain ⟨t, ht, ht0⟩ := ((hi.filter_mono (nhdsWithin_le_nhds (s := Iio 0))).and
    eventually_mem_nhdsWithin).exists
  exact lt_of_le_of_lt (by simpa using h.support_interior ht) (show t < 0 from ht0)

end GaugePatch
end Stein
