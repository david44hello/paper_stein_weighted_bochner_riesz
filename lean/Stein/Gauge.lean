-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.GaugeCoordinates
public import Stein.GaugeTaylor
public import Stein.Packet
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

/-! Gauge multipliers on a convex graph patch, for both choices in Section 4.
The multiplier at order zero uses the indicator of the open interior.
-/

variable {m n : ℕ} {K : Set (Space n)} {p : Space n} {U : Space n ≃ₗᵢ[ℝ] Space n}
  {e : (Space m × ℝ) ≃L[ℝ] Space n} {φ : Space m → ℝ}

/-- The signed gap before taking the positive part. -/
def gaugeGap (K : Set (Space n)) (sq : Bool) (y : Space n) : ℝ :=
  if sq then 1 - gauge K y ^ 2 else 1 - gauge K y

/-- Generalized Bochner–Riesz multiplier, including the boundary convention
for order zero. -/
def gaugeMultiplier (K : Set (Space n)) (sq : Bool) (δ : ℝ) (y : Space n) : ℝ :=
  if 0 < gaugeGap K sq y then gaugeGap K sq y ^ δ else 0

theorem gaugeGap_le_one (K : Set (Space n)) (sq : Bool) (y : Space n) :
    gaugeGap K sq y ≤ 1 := by
  cases sq
  · exact sub_le_self _ (gauge_nonneg y)
  · exact sub_le_self _ (sq_nonneg _)

theorem gaugeGap_pos_iff (hc : Convex ℝ K) (ho : (0 : Space n) ∈ interior K)
    (sq : Bool) (y : Space n) : 0 < gaugeGap K sq y ↔ y ∈ interior K := by
  rw [← gauge_lt_one_iff_mem_interior hc (mem_interior_iff_mem_nhds.mp ho)]
  have hn : 0 ≤ gauge K y := gauge_nonneg _
  cases sq
  · exact sub_pos
  · change 0 < 1 - gauge K y ^ 2 ↔ _
    constructor
    · intro h
      nlinarith [sq_nonneg (1 - gauge K y)]
    · intro h
      nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1 + gauge K y by linarith)]

theorem continuous_gaugeGap (hc : Convex ℝ K) (ho : (0 : Space n) ∈ interior K)
    (sq : Bool) : Continuous (gaugeGap K sq) := by
  have hg := continuous_gauge hc (mem_interior_iff_mem_nhds.mp ho)
  cases sq
  · exact continuous_const.sub hg
  · exact continuous_const.sub (hg.pow 2)

theorem measurable_gaugeMultiplier (hc : Convex ℝ K) (ho : (0 : Space n) ∈ interior K)
    (sq : Bool) (δ : ℝ) : Measurable (gaugeMultiplier K sq δ) := by
  have hg := (continuous_gaugeGap hc ho sq).measurable
  exact Measurable.ite (measurableSet_lt measurable_const hg) (hg.pow_const δ) measurable_const

theorem gaugeMultiplier_mem_Icc (K : Set (Space n)) (sq : Bool) {δ : ℝ} (hδ : 0 ≤ δ)
    (y : Space n) : gaugeMultiplier K sq δ y ∈ Icc (0 : ℝ) 1 := by
  unfold gaugeMultiplier
  split_ifs with h
  · exact ⟨(Real.rpow_pos_of_pos h _).le, Real.rpow_le_one h.le (gaugeGap_le_one K sq y) hδ⟩
  · exact left_mem_Icc.mpr zero_le_one

theorem gaugeMultiplier_zero (hc : Convex ℝ K) (ho : (0 : Space n) ∈ interior K)
    (sq : Bool) : gaugeMultiplier K sq 0 = (interior K).indicator (fun _ => (1 : ℝ)) := by
  ext y
  by_cases hi : y ∈ interior K
  · simp [gaugeMultiplier, (gaugeGap_pos_iff hc ho sq y).mpr hi, hi]
  · simp [gaugeMultiplier, mt (gaugeGap_pos_iff hc ho sq y).mp hi, hi]

theorem gaugeMultiplier_eq_max_rpow (K : Set (Space n)) (sq : Bool) {δ : ℝ} (hδ : 0 < δ)
    (y : Space n) : gaugeMultiplier K sq δ y = (max (gaugeGap K sq y) 0) ^ δ := by
  unfold gaugeMultiplier
  split_ifs with h
  · rw [max_eq_left h.le]
  · rw [max_eq_right (le_of_not_gt h), Real.zero_rpow hδ.ne']

namespace GaugePatch

/-- The signed gap in the coordinates `(x, σ)` above the graph. -/
def shiftedGap (K : Set (Space n)) (p : Space n) (U : Space n ≃ₗᵢ[ℝ] Space n)
    (e : (Space m × ℝ) ≃L[ℝ] Space n) (φ : Space m → ℝ) (sq : Bool)
    (z : Space m × ℝ) : ℝ :=
  gaugeGap K sq (p + U.symm (e (z.1, φ z.1 + z.2)))

variable (h : GaugePatch K p U e φ)
include h

theorem shiftedGap_zero (sq : Bool) :
    ∀ᶠ x : Space m in 𝓝 0, shiftedGap K p U e φ sq (x, 0) = 0 := by
  filter_upwards [h.on_graph] with x hx
  simp [shiftedGap, gaugeGap, hx]

theorem shiftedGap_regular (sq : Bool) :
    ContDiffAt ℝ 2 (shiftedGap K p U e φ sq) 0 := by
  let f := fun z : Space m × ℝ => (z.1, φ z.1 + z.2)
  have hf : ContDiffAt ℝ 2 f 0 :=
    contDiffAt_fst.prodMk ((h.smooth.comp (f := Prod.fst) 0 contDiffAt_fst).add contDiffAt_snd)
  have hg : ContDiffAt ℝ 2 (fun z => gauge K (p + U.symm (e z))) (f 0) := by
    simpa [f, h.zero, Prod.mk_zero_zero] using h.regular
  have hc := hg.comp (f := f) 0 hf
  cases sq
  · exact contDiffAt_const.sub hc
  · exact contDiffAt_const.sub (hc.pow 2)

/-- At the base point the derivative in the chosen vertical coordinate is
1 divided by −(e.symm (U p)).2, doubled for the squared gauge. -/
theorem gap_deriv (sq : Bool) :
    HasDerivAt (fun t => shiftedGap K p U e φ sq (0, t))
      ((if sq then 2 else 1) / (-(e.symm (U p)).2)) 0 := by
  cases sq
  · simpa [shiftedGap, gaugeGap, h.zero, one_div] using h.vertical_deriv.const_sub 1
  · simpa [shiftedGap, gaugeGap, h.zero, Prod.mk_zero_zero, h.gauge_eq_one,
      div_eq_mul_inv] using (h.vertical_deriv.pow 2).const_sub 1

theorem slope_zero (sq : Bool) :
    verticalSlope (shiftedGap K p U e φ sq) 0 = (if sq then 2 else 1) / (-(e.symm (U p)).2) := by
  have hd := ((h.shiftedGap_regular sq).differentiableAt (by norm_num)).hasFDerivAt
  have ht := (hasDerivAt_const (0 : ℝ) (0 : Space m)).prodMk (hasDerivAt_id' 0)
  exact (hd.comp_hasDerivAt (0 : ℝ) ht).unique (h.gap_deriv sq)

theorem slope_pos (sq : Bool) : 0 < verticalSlope (shiftedGap K p U e φ sq) 0 := by
  rw [h.slope_zero]
  exact div_pos (by split <;> norm_num) (neg_pos.mpr h.transverse)

theorem slope_regular (sq : Bool) :
    ContDiffAt ℝ 1 (verticalSlope (shiftedGap K p U e φ sq)) 0 :=
  verticalSlope_regular (h.shiftedGap_regular sq)

/-- The first Taylor estimate in the paper, with a positive slope throughout
the patch, Lipschitz control in the horizontal variables, and quadratic
error in the vertical displacement. -/
theorem taylor (sq : Bool) :
    ∃ c : Space m → ℝ, c 0 = (if sq then 2 else 1) / (-(e.symm (U p)).2) ∧
      0 < c 0 ∧ ContDiffAt ℝ 1 c 0 ∧ ∃ L r : ℝ, 0 < L ∧ 0 < r ∧
      ∀ x : Space m, ‖x‖ ≤ r →
        c 0 / 2 ≤ c x ∧
        HasDerivAt (fun σ => gaugeGap K sq (p + U.symm (e (x, φ x + σ)))) (c x) 0 ∧
        (∀ y : Space m, ‖y‖ ≤ r → |c x - c y| ≤ L * ‖x - y‖) ∧
        ∀ σ : ℝ, |σ| ≤ r →
          |gaugeGap K sq (p + U.symm (e (x, φ x + σ))) - c x * σ| ≤ L * σ ^ 2 := by
  let c := verticalSlope (shiftedGap K p U e φ sq)
  have hc : 0 < c 0 := h.slope_pos sq
  obtain ⟨L, a, hL, ha, ht⟩ := vertical_taylor (h.shiftedGap_regular sq) (h.shiftedGap_zero sq)
  let r := min a (c 0 / 2 / L)
  have hr : 0 < r := lt_min ha (by positivity)
  have hra : r ≤ a := min_le_left _ _
  refine ⟨c, h.slope_zero sq, hc, h.slope_regular sq, L, r, hL, hr, ?_⟩
  intro x hx
  obtain ⟨hd, hb, he⟩ := ht x (hx.trans hra)
  refine ⟨?_, hd, fun y hy => hb y (hy.trans hra), fun σ hσ => he σ (hσ.trans hra)⟩
  have hl : |c x - c 0| ≤ L * ‖x‖ := by simpa using hb 0 (by simpa using ha.le)
  have hm : ‖x‖ * L ≤ c 0 / 2 := (le_div_iff₀ hL).mp (hx.trans (min_le_right _ _))
  linarith [(abs_le.mp hl).1]

/-- Relative expansion using the explicit central slope. -/
theorem expansion_at_zero (sq : Bool) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ C * (r + r) ≤ 1 / 2 ∧
      ∀ x : Space m, ‖x‖ ≤ r → ∀ σ : ℝ, |σ| ≤ r →
        ∃ E : ℝ, |E| ≤ C * (‖x‖ + |σ|) ∧
          gaugeGap K sq (p + U.symm (e (x, φ x + σ))) =
            ((if sq then 2 else 1) / (-(e.symm (U p)).2)) * σ * (1 + E) := by
  rw [← h.slope_zero]
  exact relative_taylor (h.shiftedGap_regular sq) (h.shiftedGap_zero sq) (h.slope_pos sq)

/-- A coordinate-free choice of positive constants for the relative Taylor
bound in Section 4. The same estimate holds for negative displacements. -/
theorem expansion (sq : Bool) :
    ∃ c C r a : ℝ, 0 < c ∧ 0 < C ∧ 0 < r ∧ 0 < a ∧ C * (r + a) ≤ 1 / 2 ∧
      ∀ x : Space m, ‖x‖ ≤ r → ∀ σ : ℝ, |σ| ≤ a →
        ∃ E : ℝ, |E| ≤ C * (‖x‖ + |σ|) ∧
          gaugeGap K sq (p + U.symm (e (x, φ x + σ))) = c * σ * (1 + E) := by
  obtain ⟨C, r, hC, hr, hb, he⟩ := h.expansion_at_zero sq
  have hc := h.slope_pos sq
  rw [h.slope_zero] at hc
  exact ⟨_, C, r, r, hc, hC, hr, hr, hb, he⟩

/-- Local formulas simultaneous in the order. On the positive side the
perturbation is independent of the order. On the other side the multiplier
vanishes, including on the boundary. -/
theorem multiplier_profile (sq : Bool) :
    ∃ c C r a : ℝ, 0 < c ∧ 0 < C ∧ 0 < r ∧ 0 < a ∧ C * (r + a) ≤ 1 / 2 ∧
      ∀ x : Space m, ‖x‖ ≤ r → ∀ σ : ℝ, |σ| ≤ a →
        (σ ≤ 0 → ∀ δ : ℝ, gaugeMultiplier K sq δ (p + U.symm (e (x, φ x + σ))) = 0) ∧
        (0 < σ → gaugeMultiplier K sq 0 (p + U.symm (e (x, φ x + σ))) = 1 ∧
          ∃ E : ℝ, |E| ≤ C * (‖x‖ + σ) ∧ |E| ≤ 1 / 2 ∧
            ∀ δ : ℝ, gaugeMultiplier K sq δ (p + U.symm (e (x, φ x + σ))) =
              c ^ δ * σ ^ δ * (1 + E) ^ δ) := by
  obtain ⟨c, C, r, a, hc, hC, hr, ha, hs, hex⟩ := h.expansion sq
  refine ⟨c, C, r, a, hc, hC, hr, ha, hs, ?_⟩
  intro x hx σ hσ
  obtain ⟨E, hb, he⟩ := hex x hx σ hσ
  have hhalf := hb.trans ((mul_le_mul_of_nonneg_left (add_le_add hx hσ) hC.le).trans hs)
  have hp : 0 < 1 + E := by linarith [(abs_le.mp hhalf).1]
  constructor
  · intro hneg δ
    have hle := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hc.le hneg) hp.le
    simp [gaugeMultiplier, he, not_lt.mpr hle]
  · intro hpos
    have hlt := mul_pos (mul_pos hc hpos) hp
    refine ⟨by simp [gaugeMultiplier, he, hlt], E, by simpa [abs_of_pos hpos] using hb, hhalf, ?_⟩
    intro δ
    rw [gaugeMultiplier, he, ite_eq_left hlt, Real.mul_rpow (mul_pos hc hpos).le hp.le,
      Real.mul_rpow hc.le hpos.le]

omit h in
private theorem pow_perturbation (δ : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ E : ℝ, |E| ≤ 1 / 2 → |(1 + E) ^ δ - 1| ≤ D * |E| := by
  have hc : ContDiffOn ℝ 1 (fun z : ℝ => z ^ δ) (Icc (1 / 2) (3 / 2)) := by
    intro z hz
    exact (Real.contDiffAt_rpow_const_of_ne (by linarith [hz.1] : z ≠ 0)).contDiffWithinAt
  obtain ⟨D, hD⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨(D : ℝ) + 1, by positivity, ?_⟩
  intro E hE
  have h₁ : 1 + E ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
    constructor <;> linarith [(abs_le.mp hE).1, (abs_le.mp hE).2]
  have h₂ : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) (3 / 2) := by constructor <;> norm_num
  have he := hD.dist_le_mul _ h₁ _ h₂
  simp [Real.dist_eq] at he
  exact he.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

/-- Amplitude and perturbation bounds for the shifted vertical integral,
including order zero. -/
theorem multiplier_estimates (sq : Bool) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ c B D r a : ℝ, 0 < c ∧ 0 < B ∧ 0 < D ∧ 0 < r ∧ 0 < a ∧
      ∀ x : Space m, ‖x‖ ≤ r → ∀ σ : ℝ, |σ| ≤ a →
        (σ ≤ 0 → gaugeMultiplier K sq δ (p + U.symm (e (x, φ x + σ))) = 0) ∧
        (0 < σ →
          gaugeMultiplier K sq δ (p + U.symm (e (x, φ x + σ))) ≤ B * σ ^ δ ∧
          |gaugeMultiplier K sq δ (p + U.symm (e (x, φ x + σ))) - c ^ δ * σ ^ δ| ≤
            D * σ ^ δ * (‖x‖ + σ)) := by
  obtain ⟨c, C, r, a, hc, hC, hr, ha, _, hm⟩ := h.multiplier_profile sq
  obtain ⟨D, hD, hpow⟩ := pow_perturbation δ
  refine ⟨c, c ^ δ * (3 / 2 : ℝ) ^ δ, c ^ δ * D * C, r, a,
    hc, by positivity, by positivity, hr, ha, ?_⟩
  intro x hx σ hσ
  obtain ⟨hn, hp⟩ := hm x hx σ hσ
  refine ⟨fun hneg => hn hneg δ, ?_⟩
  intro hs
  obtain ⟨_, E, hb, hh, he⟩ := hp hs
  rw [he]
  have hcs : 0 ≤ c ^ δ * σ ^ δ := by positivity
  constructor
  · have h₁ : 0 ≤ 1 + E := by linarith [(abs_le.mp hh).1]
    have h₂ : 1 + E ≤ 3 / 2 := by linarith [(abs_le.mp hh).2]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h₁ h₂ hδ) hcs).trans_eq (by ring)
  · rw [← mul_sub_one, abs_mul, abs_of_nonneg hcs]
    have hle := (hpow E hh).trans (mul_le_mul_of_nonneg_left hb hD.le)
    exact (mul_le_mul_of_nonneg_left hle hcs).trans_eq (by ring)

end GaugePatch

/-- In standard Euclidean coordinates the coefficient in the relative
expansion is the reciprocal supporting height (twice this for the square). -/
theorem GaugePatch.normal_expansion {K : Set (Space (m + 1))} {p : Space (m + 1)}
    {U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)} (h : GaugePatch K p U (gaugeJoin m) φ)
    (sq : Bool) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ C * (r + r) ≤ 1 / 2 ∧
      ∀ x : Space m, ‖x‖ ≤ r → ∀ σ : ℝ, |σ| ≤ r →
        ∃ E : ℝ, |E| ≤ C * (‖x‖ + |σ|) ∧
          gaugeGap K sq (p + U.symm (gaugeJoin m (x, φ x + σ))) =
            ((if sq then 2 else 1) / inner ℝ p (gaugeNormal U)) * σ * (1 + E) := by
  rw [inner_gaugeNormal]
  exact h.expansion_at_zero sq

/-- The coordinate and symbol conventions agree definitionally with the
packet model. -/
theorem gaugeJoin_eq_joinCoord (x : Space m) (t : ℝ) :
    gaugeJoin m (x, t) = joinCoord x t := rfl

theorem gaugeMultiplier_eq_bodySymbol (K : Set (Space n)) (sq : Bool) (δ : ℝ) :
    gaugeMultiplier K sq δ = bodySymbol K sq δ := rfl

namespace GaugePatch

variable {K : Set (Space (m + 1))} {p : Space (m + 1)}
  {U : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1)} (h : GaugePatch K p U (gaugeJoin m) φ)
include h

/-- Packet estimates for the rigidly transformed body symbol. The constant
in the packet model is the central gap slope raised to order `δ`. -/
theorem symbolEstimate_of_patch (sq : Bool) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ c D r a : ℝ, 0 < c ∧ 1 ≤ D ∧ 0 < r ∧ 0 < a ∧
      SymbolEstimate (fun ξ => bodySymbol K sq δ (p + U.symm ξ)) φ δ c D r a := by
  obtain ⟨c, _, D, r, a, hc, _, _, hr, ha, hm⟩ := h.multiplier_estimates sq hδ
  refine ⟨c ^ δ, max 1 D, r, a, Real.rpow_pos_of_pos hc _, le_max_left _ _, hr, ha,
    ⟨?_, ?_, ?_, ?_⟩⟩
  · have ht : Continuous (fun ξ => p + U.symm ξ) := by fun_prop
    exact (measurable_gaugeMultiplier h.convex h.origin sq δ).comp ht.measurable
  · intro ξ
    exact gaugeMultiplier_mem_Icc K sq hδ (p + U.symm ξ)
  · intro u hu σ hσ hs
    exact (hm u hu σ (abs_le.mpr ⟨hσ, hs.le.trans ha.le⟩)).1 hs.le
  · intro u hu σ hs hσ
    have hb := ((hm u hu σ (by rwa [abs_of_pos hs])).2 hs).2
    refine hb.trans ?_
    rw [mul_right_comm D]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 D) (by positivity)) (by positivity)

/-- Section 4 symbol estimates for a compact convex body with a graph patch. -/
theorem symbolEstimate (_hK : IsCompact K) (sq : Bool) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ c D r a : ℝ, 0 < c ∧ 1 ≤ D ∧ 0 < r ∧ 0 < a ∧
      SymbolEstimate (fun ξ => bodySymbol K sq δ (p + U.symm ξ)) φ δ c D r a :=
  h.symbolEstimate_of_patch sq hδ

end GaugePatch
end Stein
