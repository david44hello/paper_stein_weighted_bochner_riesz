-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Chart
public import Stein.Gauge
public import Stein.Rigid
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

variable {n d : ℕ} [NeZero d] {Ω : Set (Space (d+1))} {γ δ : ℝ}

lemma output_congr_ae {m m' : Space n → ℝ} (hm : m =ᵐ[volume] m')
    (f : Space n → ℂ) (w : Space n → ℝ) : output m f w = output m' f w := by
  have he : multiplier m f = multiplier m' f := by
    funext x
    rw [multiplier, multiplier, Real.fourierInv_eq, Real.fourierInv_eq]
    apply integral_congr_ae
    filter_upwards [hm] with ξ h
    simp only [h]
  rw [output, output, he]

lemma Loss.congr_symbol {m m' : Space n → ℝ} {M : Maximal n} {C p κ : ℝ}
    (h : Loss m M C p κ δ) (hm : m =ᵐ[volume] m') :
    Loss m' M C p κ δ := by
  have hh {s R b} (hw : Witness m M s R b) : Witness m' M s R b := by
    obtain ⟨f,w,ht,hp,hi,ho⟩ := hw
    refine ⟨f,w,ht,?_,hi,?_⟩ <;> rwa [← output_congr_ae hm]
  obtain ⟨R,c,j,hR,hc,hj,h⟩ := h
  exact ⟨R,c,j,hR,hc,hj,fun s hs hb =>
    ⟨fun _ hr => hh ((h s hs hb).1 _ hr), fun _ hi => hh ((h s hs hb).2 _ hi)⟩⟩

def Chart.rotation (q : Chart Ω γ) := (gaugeRotation q.e q.iso).symm

@[simp] lemma Chart.rotation_join (q : Chart Ω γ) (x : Space d) (t : ℝ) :
    q.rotation (joinCoord x t) = q.e (x,t) :=
  gaugeRotation_symm_join q.e q.iso (x,t)

lemma Chart.local_model (q : Chart Ω γ) {m : Space (d+1) → ℝ}
    {c D r a : ℝ} (hc : 0 < c) (hD : 1 ≤ D) (hr : 0 < r) (ha : 0 < a)
    (he : SymbolEstimate m q.θ δ c D r a) : Nonempty (LocalModel m δ γ) := by
  refine ⟨⟨q.θ, q.μ, max q.D D, min q.r r, a, c, q.curved, le_max_of_le_right hD,
    lt_min q.hr hr, ha, hc, q.regular, ?_, ?_, ?_⟩⟩
  · intro u hu
    exact (q.slope u (le_min_iff.mp hu).1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · intro t ht
    exact (q.axis t (le_min_iff.mp ht).1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · refine ⟨he.measurable, he.range, fun u hu => he.below u (le_min_iff.mp hu).2, ?_⟩
    intro u hu σ hσ hσ'
    exact (he.above u (le_min_iff.mp hu).2 σ hσ hσ').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        (by positivity))

lemma Chart.body_model {K : Set (Space (d+1))}
    (q : Chart (interior K) γ) (hK : IsCompact K) (hcv : Convex ℝ K) (ho : 0 ∈ interior K)
    (sq : Bool) (hδ : 0 ≤ δ) :
    Nonempty (LocalModel (fun ξ => bodySymbol K sq δ (q.p + q.rotation ξ)) δ γ) := by
  have hg := GaugePatch.of_chart hcv ho q.iso q.hr q.ha q.zero q.flat q.graph q.localRegular
  obtain ⟨c,D,r,a,hc,hD,hr,ha,he⟩ := hg.symbolEstimate hK sq hδ
  exact q.local_model hc hD hr ha he

/-- Replace a Lebesgue measurable set away from the chart by a Borel set.
In the cylinder itself every section of the representative is exact. -/
lemma Chart.borel (q : Chart Ω γ) (hm : NullMeasurableSet Ω volume) :
    ∃ S : Set (Space (d+1)), MeasurableSet S ∧ S =ᵐ[volume] Ω ∧
      ∀ x t, ‖x‖ < q.r → |t| < q.a → (q.p + q.e (x,t) ∈ S ↔ q.θ x < t) := by
  obtain ⟨B,hB,hΩ⟩ := hm
  let z := fun y => q.e.symm (y-q.p)
  let U := {y | ‖(z y).1‖ < q.r ∧ |(z y).2| < q.a}
  let V := {y | q.θ (z y).1 < (z y).2}
  have hz : Continuous z := by unfold z; fun_prop
  have hU : MeasurableSet U := ((isOpen_lt hz.fst.norm continuous_const).inter
      (isOpen_lt hz.snd.abs continuous_const)).measurableSet
  have hV : MeasurableSet V :=
    (isOpen_lt (q.regular.continuous.comp hz.fst) hz.snd).measurableSet
  refine ⟨(U ∩ V) ∪ (B \ U), (hU.inter hV).union (hB.diff hU), ?_, ?_⟩
  · filter_upwards [hΩ] with y hy
    change (y ∈ U ∧ y ∈ V) ∨ (y ∈ B ∧ y ∉ U) ↔ y ∈ Ω
    by_cases hu : y ∈ U
    · have h := q.graph _ _ hu.1 hu.2
      change q.p + q.e (z y) ∈ Ω ↔ y ∈ V at h
      rw [show q.p + q.e (z y) = y by simp [z]] at h
      tauto
    · simp [hu, hy]
  · intro x t hx ht
    simp [U, V, z, hx, ht]

lemma Chart.domain_model (q : Chart Ω γ) (hm : NullMeasurableSet Ω volume) :
    ∃ S : Set (Space (d+1)), domainSymbol S =ᵐ[volume] domainSymbol Ω ∧
      Nonempty (LocalModel (fun ξ => domainSymbol S (q.p + q.rotation ξ)) 0 γ) := by
  obtain ⟨S,hS,he,hg⟩ := q.borel hm
  have ht : ContinuousAt q.θ 0 := q.regular.continuous.continuousAt
  obtain ⟨ε,hε,hball⟩ := Metric.continuousAt_iff.mp ht (q.a/2) (by linarith [q.ha])
  let r := min q.r ε / 2
  have hr : 0 < r := half_pos (lt_min q.hr hε)
  have hall (u : Space d) (hu : ‖u‖ ≤ r) (σ : ℝ) (hσ : |σ| ≤ q.a/2) :
      q.p + q.rotation (joinCoord u (q.θ u + σ)) ∈ S ↔ 0 < σ := by
    have hb : ‖u‖ < min q.r ε := hu.trans_lt (half_lt_self (lt_min q.hr hε))
    have hs := hball (show dist u 0 < ε by simpa using (lt_min_iff.mp hb).2)
    rw [q.zero, dist_zero_right, Real.norm_eq_abs] at hs
    rw [q.rotation_join, hg _ _ (lt_min_iff.mp hb).1
      ((abs_add_le _ _).trans_lt (by linarith)), lt_add_iff_pos_right]
  refine ⟨S, ?_, q.local_model (c := 1) (D := 1) zero_lt_one le_rfl hr (half_pos q.ha)
    ⟨?_, ?_, ?_, ?_⟩⟩
  · filter_upwards [he] with y hy
    by_cases hs : y ∈ S
    · simp [domainSymbol, hs, hy.mp hs]
    · simp [domainSymbol, hs, mt hy.mpr hs]
  · exact (measurable_const.indicator hS).comp (continuous_const.add q.rotation.continuous).measurable
  · intro x
    simp only [domainSymbol, indicator]
    split <;> norm_num
  · intro u hu σ hn hp
    rw [domainSymbol, indicator_of_notMem (mt (hall u hu σ (abs_le.mpr ⟨hn, by linarith [q.ha]⟩)).mp
      (not_lt.mpr hp.le))]
  · intro u hu σ hp hn
    rw [domainSymbol, indicator_of_mem ((hall u hu σ (by rwa [abs_of_pos hp])).mpr hp)]
    simp
    positivity

end Stein
