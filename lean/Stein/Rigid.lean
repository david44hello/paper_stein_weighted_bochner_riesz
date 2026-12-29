-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Definitions
public import Stein.Maximal
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform RealInnerProductSpace ContDiff
namespace Stein

variable {n : ℕ}

section

variable (U : Space n ≃ₗᵢ[ℝ] Space n)

/-! ### Rotating uncentered boxes -/

/-- Rotating the frame leaves both the lengths and the relative position unchanged. -/
theorem boxAvg_comp_linearIsometry (w : Space n → ℝ) (x : Space n)
    (e : OrthonormalBasis (Fin n) ℝ (Space n)) (l a : Fin n → ℝ) :
    boxAvg (w ∘ U) x e l a = boxAvg w (U x) (e.map U) l a := by
  simp only [boxAvg, Function.comp_apply, map_add, map_sum, map_smul,
    OrthonormalBasis.map_apply]

theorem rectMax_comp_linearIsometry (w : Space n → ℝ) (x : Space n) :
    rectMax (w ∘ U) x = rectMax w (U x) := by
  unfold rectMax
  congr 1
  ext v
  constructor
  · rintro ⟨e, l, a, hl, ha, rfl⟩
    exact ⟨e.map U, l, a, hl, ha, boxAvg_comp_linearIsometry U w x e l a⟩
  · rintro ⟨e, l, a, hl, ha, rfl⟩
    refine ⟨e.map U.symm, l, a, hl, ha, ?_⟩
    rw [boxAvg_comp_linearIsometry]
    simp only [boxAvg, OrthonormalBasis.map_apply, LinearIsometryEquiv.apply_symm_apply]

/-! ### Frequency translation and rotation -/

variable (p₀ : Space n)

/-- The physical-space test associated to the frequency map `ξ ↦ p₀ + U ξ`. -/
def rigidTest (f : Space n → ℂ) : Space n → ℂ :=
  fun x => 𝐞 ⟪x, p₀⟫ • f (U.symm x)

theorem norm_rigidTest (f : Space n → ℂ) (x : Space n) :
    ‖rigidTest U p₀ f x‖ = ‖f (U.symm x)‖ :=
  Circle.norm_smul _ _

theorem fourier_rigidTest (f : Space n → ℂ) (ξ : Space n) :
    𝓕 (rigidTest U p₀ f) (p₀ + U ξ) = 𝓕 f ξ := by
  calc
    _ = 𝓕 (f ∘ U.symm) (U ξ) := by
      rw [Real.fourier_eq, Real.fourier_eq]
      congr 1
      funext x
      simp only [rigidTest, Function.comp_apply, ← mul_smul, ← AddChar.map_add_eq_mul,
        inner_add_right, neg_add, add_right_comm, neg_add_cancel, zero_add]
    _ = _ := by rw [Real.fourier_comp_linearIsometry, U.symm_apply_apply]

private theorem fourierInv_rigid (g : Space n → ℂ) (x : Space n) :
    𝓕⁻ g x = 𝐞 ⟪x, p₀⟫ • 𝓕⁻ (fun ξ => g (p₀ + U ξ)) (U.symm x) := by
  change 𝓕⁻ g x = 𝐞 ⟪x, p₀⟫ • 𝓕⁻ ((fun ξ => g (p₀ + ξ)) ∘ U) (U.symm x)
  rw [Real.fourierInv_comp_linearIsometry, U.apply_symm_apply,
    Real.fourierInv_eq, Real.fourierInv_eq, ← integral_add_left_eq_self _ p₀,
    Circle.smul_def, ← integral_smul]
  congr 1
  funext ξ
  rw [inner_add_left, real_inner_comm p₀, AddChar.map_add_eq_mul, mul_smul, Circle.smul_def]

theorem multiplier_rigidTest (m : Space n → ℝ) (f : Space n → ℂ) (x : Space n) :
    multiplier m (rigidTest U p₀ f) x =
      𝐞 ⟪x, p₀⟫ • multiplier (fun ξ => m (p₀ + U ξ)) f (U.symm x) := by
  unfold multiplier
  rw [fourierInv_rigid U p₀]
  simp only [fourier_rigidTest]

/-! ### Transport of admissible tests -/

theorem tsupport_rigidTest (f : Space n → ℂ) :
    tsupport (rigidTest U p₀ f) = U.symm ⁻¹' tsupport f := by
  refine Eq.trans ?_ (tsupport_comp_eq_preimage f U.symm.toHomeomorph)
  unfold tsupport
  congr 1
  ext x
  change rigidTest U p₀ f x ≠ 0 ↔ f (U.symm x) ≠ 0
  rw [← norm_ne_zero_iff, norm_rigidTest, norm_ne_zero_iff]

theorem TestPair.rigid {R : ℝ} {f : Space n → ℂ} {w : Space n → ℝ} (h : TestPair R f w) :
    TestPair R (rigidTest U p₀ f) (w ∘ U.symm) := by
  have hball {x : Space n} (hx : U.symm x ∈ Metric.ball (0 : Space n) R) :
      x ∈ Metric.ball (0 : Space n) R := by
    simpa only [Metric.mem_ball, dist_zero_right, U.symm.norm_map] using hx
  refine ⟨?_, h.smoothW.comp U.symm.contDiff, ?_,
    h.compactW.comp_isClosedEmbedding U.symm.isometry.isClosedEmbedding, ?_, ?_,
    fun x => h.positive _, ?_, ?_⟩
  · unfold rigidTest
    simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    refine ContDiff.mul ?_ (h.smoothF.comp U.symm.contDiff)
    have hi : ContDiff ℝ ∞ (fun x => 2 * π * ⟪x, p₀⟫) :=
      contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)
    exact ((Complex.ofRealCLM.contDiff.comp hi).mul contDiff_const).cexp
  · change IsCompact (tsupport (rigidTest U p₀ f))
    rw [tsupport_rigidTest]
    exact U.symm.toHomeomorph.isCompact_preimage.mpr h.compactF
  · rw [tsupport_rigidTest]
    exact fun _ hx => hball (h.insideF hx)
  · exact fun _ hx => hball (h.insideW (tsupport_comp_subset_preimage w U.symm.continuous hx))
  · intro hz
    apply h.nonzeroF
    funext y
    have hnorm := norm_rigidTest U p₀ f (U y)
    simpa [hz] using hnorm.symm
  · intro hz
    apply h.nonzeroW
    funext y
    simpa using congrFun hz (U y)

/-! ### The two weighted integrals and witnesses -/

theorem output_rigid (m : Space n → ℝ) (f : Space n → ℂ) (w : Space n → ℝ) :
    output m (rigidTest U p₀ f) (w ∘ U.symm) =
      output (fun ξ => m (p₀ + U ξ)) f w := by
  simp only [output, multiplier_rigidTest, Circle.norm_smul, Function.comp_apply]
  exact U.symm.measurePreserving.integral_comp U.symm.toHomeomorph.measurableEmbedding
    (fun y => ‖multiplier (fun ξ => m (p₀ + U ξ)) f y‖ ^ 2 * w y)

theorem charge_integrand_rigid (s : ℝ) (f : Space n → ℂ) (w : Space n → ℝ) :
    (fun x => ‖rigidTest U p₀ f x‖ ^ 2 *
      (rectMax (fun y => (w ∘ U.symm) y ^ s) x) ^ (1 / s)) =
    (fun x => ‖f x‖ ^ 2 * (rectMax (fun y => w y ^ s) x) ^ (1 / s)) ∘ U.symm := by
  funext x
  rw [norm_rigidTest, Function.comp_apply,
    ← rectMax_comp_linearIsometry U.symm (fun y => w y ^ s)]
  rfl

theorem charge_rigid (s : ℝ) (f : Space n → ℂ) (w : Space n → ℝ) :
    charge rectMax s (rigidTest U p₀ f) (w ∘ U.symm) = charge rectMax s f w := by
  unfold charge
  rw [charge_integrand_rigid]
  exact U.symm.measurePreserving.integral_comp U.symm.toHomeomorph.measurableEmbedding
    (fun x => ‖f x‖ ^ 2 * (rectMax (fun y => w y ^ s) x) ^ (1 / s))

theorem Witness.rigid (m : Space n → ℝ) {s R factor : ℝ}
    (h : Witness (fun ξ => m (p₀ + U ξ)) rectMax s R factor) :
    Witness m rectMax s R factor := by
  obtain ⟨f, w, ht, ho, hi, hle⟩ := h
  refine ⟨rigidTest U p₀ f, w ∘ U.symm, ht.rigid U p₀, ?_, ?_, ?_⟩
  · rwa [output_rigid]
  · rw [charge_integrand_rigid]
    exact U.symm.measurePreserving.integrable_comp_of_integrable hi
  · rwa [charge_rigid, output_rigid]

/-- Transport both families of witnesses with the same thresholds and constants. -/
theorem rigid_loss (m : Space n → ℝ) {C p κ δ : ℝ}
    (hl : Loss (fun ξ => m (p₀ + U ξ)) rectMax C p κ δ) :
    Loss m rectMax C p κ δ := by
  obtain ⟨R₀, c, j₀, hR, hc, hj, h⟩ := hl
  refine ⟨R₀, c, j₀, hR, hc, hj, ?_⟩
  intro s hs hgain
  obtain ⟨hR', hj'⟩ := h s hs hgain
  exact ⟨fun R hr => (hR' R hr).rigid U p₀ m, fun j hk => (hj' j hk).rigid U p₀ m⟩

end

/-! ### Normalized integrals over uncentered boxes -/

open WithLp

/-- A translate of an orthogonal image of the coordinate box with lengths `l`. -/
def rigidBox (z : Space n) (U : Space n ≃ₗᵢ[ℝ] Space n) (l : Fin n → ℝ) : Set (Space n) :=
  (fun t : Fin n → ℝ => z + U (toLp 2 t)) '' Icc 0 l

theorem integral_rigidBox (w : Space n → ℝ) (z : Space n) (U : Space n ≃ₗᵢ[ℝ] Space n)
    (l : Fin n → ℝ) :
    (∫ y in rigidBox z U l, w y) = ∫ t in Icc 0 l, w (z + U (toLp 2 t)) := by
  have hp : MeasurePreserving (fun t : Fin n → ℝ => z + U (toLp 2 t)) :=
    (measurePreserving_add_left volume z).comp
      (U.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin n)))
  have he : MeasurableEmbedding (fun t : Fin n → ℝ => z + U (toLp 2 t)) :=
    (Homeomorph.addLeft z).measurableEmbedding.comp
      (U.toHomeomorph.measurableEmbedding.comp
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding)
  exact hp.setIntegral_image_emb he w (Icc 0 l)

private theorem scale_unitCube {l : Fin n → ℝ} (hl : ∀ i, 0 < l i) :
    (fun t => l * t) '' Icc 0 1 = Icc 0 l := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨fun i => mul_nonneg (hl i).le (ht.1 i),
      fun i => mul_le_of_le_one_right (hl i).le (ht.2 i)⟩
  · intro hx
    refine ⟨fun i => x i / l i, ⟨fun i => div_nonneg (hx.1 i) (hl i).le,
      fun i => (div_le_one (hl i)).mpr (hx.2 i)⟩, ?_⟩
    exact funext fun i => mul_div_cancel₀ _ (hl i).ne'

/-- Change variables from the unit cube using the diagonal map with entries `l i`. -/
private theorem integral_Icc_scale (g : (Fin n → ℝ) → ℝ) {l : Fin n → ℝ}
    (hl : ∀ i, 0 < l i) :
    (∫ t in Icc 0 l, g t) = (∏ i, l i) * ∫ t in Icc (0 : Fin n → ℝ) 1, g (l * t) := by
  let D := (Matrix.diagonal l).mulVecLin.toContinuousLinearMap
  have hD : ⇑D = (fun t => l * t) :=
    funext fun t => funext fun i => Matrix.mulVec_diagonal l t i
  have hdet : D.det = ∏ i, l i := by
    unfold D
    rw [LinearMap.det_toContinuousLinearMap, Matrix.det_mulVecLin, Matrix.det_diagonal]
  have hder (t : Fin n → ℝ) : HasFDerivAt (fun t => l * t) D t := by
    rw [← hD]
    exact D.hasFDerivAt
  have hinj : Function.Injective (fun t => l * t) := by
    intro t u h
    exact funext fun i => mul_left_cancel₀ (hl i).ne' (congrFun h i)
  have hpos : 0 < ∏ i, l i := Finset.prod_pos fun i _ => hl i
  rw [← scale_unitCube hl, integral_image_eq_integral_abs_det_fderiv_smul volume
    measurableSet_Icc (fun t _ => (hder t).hasFDerivWithinAt) hinj.injOn g]
  simp only [hdet, abs_of_pos hpos, smul_eq_mul, integral_const_mul]

theorem volume_real_rigidBox (z : Space n) (U : Space n ≃ₗᵢ[ℝ] Space n)
    {l : Fin n → ℝ} (hl : ∀ i, 0 < l i) :
    volume.real (rigidBox z U l) = ∏ i, l i := by
  have h := integral_rigidBox (fun _ => 1) z U l
  rw [integral_Icc_scale _ hl] at h
  simpa [measureReal_def, Real.volume_Icc_pi] using h

theorem mem_rigidBox_iff {z x : Space n} {U : Space n ≃ₗᵢ[ℝ] Space n}
    {l : Fin n → ℝ} (hl : ∀ i, 0 < l i) :
    x ∈ rigidBox z U l ↔ ∃ a ∈ Icc 0 1, z + U (toLp 2 (l * a)) = x := by
  unfold rigidBox
  rw [← scale_unitCube hl, image_image]
  rfl

/-- A box based at `z`, evaluated at relative position `a`, has the usual
volume-normalized average. -/
theorem boxAvg_eq_integral_rigidBox (w : Space n → ℝ) (z : Space n)
    (e : OrthonormalBasis (Fin n) ℝ (Space n)) {l : Fin n → ℝ} (hl : ∀ i, 0 < l i)
    (a : Fin n → ℝ) :
    boxAvg w (z + e.repr.symm (toLp 2 (l * a))) e l a =
      (∫ y in rigidBox z e.repr.symm l, w y) / volume.real (rigidBox z e.repr.symm l) := by
  have hpos : 0 < ∏ i, l i := Finset.prod_pos fun i _ => hl i
  rw [integral_rigidBox, volume_real_rigidBox _ _ hl, integral_Icc_scale _ hl,
    mul_div_cancel_left₀ _ hpos.ne']
  unfold boxAvg
  congr 1
  funext t
  congr 1
  simp only [← e.sum_repr_symm, Pi.mul_apply, mul_sub, sub_smul, Finset.sum_sub_distrib]
  abel

/-- The parameterized maximal function is exactly the supremum of normalized
integrals over all nondegenerate closed oriented boxes containing `x`. -/
theorem rectMax_eq_sSup_rigidBox (w : Space n → ℝ) (x : Space n) :
    rectMax w x = sSup {v | ∃ (z : Space n) (U : Space n ≃ₗᵢ[ℝ] Space n) (l : Fin n → ℝ),
      (∀ i, 0 < l i) ∧ x ∈ rigidBox z U l ∧
      v = (∫ y in rigidBox z U l, w y) / volume.real (rigidBox z U l)} := by
  unfold rectMax
  congr 1
  ext v
  constructor
  · rintro ⟨e, l, a, hl, ha, rfl⟩
    let z := x - e.repr.symm (toLp 2 (l * a))
    have hz : z + e.repr.symm (toLp 2 (l * a)) = x := sub_add_cancel _ _
    refine ⟨z, e.repr.symm, l, hl, (mem_rigidBox_iff hl).mpr ⟨a, ha, hz⟩, ?_⟩
    rw [← boxAvg_eq_integral_rigidBox w z e hl a, hz]
  · rintro ⟨z, U, l, hl, hx, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (mem_rigidBox_iff hl).mp hx
    exact ⟨OrthonormalBasis.ofRepr U.symm, l, a, hl, ha,
      (boxAvg_eq_integral_rigidBox w z (OrthonormalBasis.ofRepr U.symm) hl a).symm⟩

end Stein
