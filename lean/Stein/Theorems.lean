-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Construction
public import Stein.Tangent
public import Stein.SphereModel
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

variable {d : ℕ} [NeZero d] {m : Space (d+1) → ℝ} {δ γ C c₀ β : ℝ} {smooth : Bool}

lemma scale_constant {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/4) :
    1 ≤ 21 * (u^2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  nlinarith

/-- From one curved coordinate to a lower bound at every sufficiently large radius. -/
theorem LocalModel.loss (M : LocalModel m δ γ) (w₀ : Window) (hc : CFKOZZ C c₀)
    (hδ : 0 ≤ δ) (hγ : 0 < γ) {η u : ℝ} (hη : 1 ≤ η) (hu : 0 < u)
    (hu' : u ≤ 1/4) (hr : η*γ = 2 ∨ (η = 1 ∧ γ = 1 ∧ 4*M.D*u ≤ w₀.z)) :
    Loss m rectMax C (1+2*η) (21*(u^2)⁻¹) δ := by
  have hn : 2 ≤ d+1 := by have := NeZero.pos d; omega
  have hp : 1 ≤ 1+2*η := by linarith
  apply loss_reduction hn hc hp (scale_constant hu hu') hδ
  intro hs
  exact M.packets w₀ hc.1 hδ hγ hp (by positivity) hs
    (scales_eventually d M.bound M.hr hγ w₀.small hη hu hu' hr)

lemma LocalModel.patch_loss (M : LocalModel m δ (regularity β smooth))
    (hc : CFKOZZ C c₀) (hδ : 0 ≤ δ) (hb : 0 < β) (hb₁ : β ≤ 1) :
    ∃ κ : ℝ, 1 ≤ κ ∧ Loss m rectMax C (patchDegree β smooth) κ δ := by
  obtain ⟨w₀⟩ := window_exists
  cases smooth with
  | true =>
    let u := min (1/4) (w₀.z / (4*M.D))
    have hD := mul_pos (show (0:ℝ) < 4 by norm_num) (zero_lt_one.trans_le M.bound)
    have hu : 0 < u := lt_min (by norm_num) (div_pos w₀.small hD)
    have hu' : u ≤ 1/4 := min_le_left _ _
    have hm : 4*M.D*u ≤ w₀.z := (le_div_iff₀' hD).mp (min_le_right _ _)
    refine ⟨_, scale_constant hu hu', ?_⟩
    have hh := M.loss w₀ hc hδ (show 0 < regularity β true from zero_lt_one)
      (η := 1) le_rfl hu hu' (.inr ⟨rfl,rfl,hm⟩)
    norm_num [patchDegree] at hh ⊢
    exact hh
  | false =>
    have hη : 1 ≤ 2/β := (le_div_iff₀ hb).mpr (by linarith)
    have he : (2/β)*regularity β false = 2 := by
      change 2/β*β = 2
      field_simp
    refine ⟨_, scale_constant (u := 1/4) (by norm_num) le_rfl, ?_⟩
    have hh := M.loss w₀ hc hδ hb hη (u := 1/4) (by norm_num) le_rfl (.inl he)
    rw [show 1 + 2*(2/β) = patchDegree β false by simp [patchDegree]; ring] at hh
    exact hh

theorem euclidean : EuclideanTheorem := by
  intro C c₀ hc n hn δ hδ
  cases n with
  | zero => omega
  | succ d =>
    have : NeZero d := ⟨by omega⟩
    obtain ⟨M⟩ := ball_model (d := d) hδ
    obtain ⟨w₀⟩ := window_exists
    have h := M.loss w₀ hc hδ (by norm_num) (η := 1) le_rfl
      (u := 1/4) (by norm_num) le_rfl (.inl (by norm_num))
    norm_num at h
    exact h

theorem stein : SteinCorollary := corollary_of_euclidean euclidean

theorem domains : DomainTheorem := by
  intro C c₀ hc n hn β hb hb₁ smooth Ω hΩ hpatch
  cases n with
  | zero => omega
  | succ d =>
    have : NeZero d := ⟨by omega⟩
    obtain ⟨q⟩ := chart_of_curvedPatch hb hb₁ hpatch
    obtain ⟨S,he,⟨M⟩⟩ := q.domain_model hΩ
    obtain ⟨κ,hκ,h⟩ := M.patch_loss hc le_rfl hb hb₁
    exact ⟨κ,hκ,(rigid_loss q.rotation q.p (domainSymbol S) h).congr_symbol he⟩

theorem convex_bodies : BodyTheorem := by
  intro C c₀ hc n hn β hb hb₁ smooth K hK hcv ho hpatch δ hδ sq
  cases n with
  | zero => omega
  | succ d =>
    have : NeZero d := ⟨by omega⟩
    obtain ⟨q⟩ := chart_of_curvedPatch hb hb₁ hpatch
    obtain ⟨M⟩ := q.body_model hK hcv ho sq hδ
    obtain ⟨κ,hκ,h⟩ := M.patch_loss hc hδ hb hb₁
    exact ⟨κ,hκ,rigid_loss q.rotation q.p (bodySymbol K sq δ) h⟩

theorem ball_order_zero (n : ℕ) :
    ballSymbol n 0 = domainSymbol (Metric.ball (0 : Space n) 1) := by
  funext ξ
  simp only [ballSymbol, domainSymbol, Set.indicator, Metric.mem_ball, dist_zero_right, Real.rpow_zero]
  have h : 0 < 1 - ‖ξ‖ ^ 2 ↔ ‖ξ‖ < 1 := by
    constructor <;> intro he <;> nlinarith [norm_nonneg ξ]
  simp [h]

end Stein
