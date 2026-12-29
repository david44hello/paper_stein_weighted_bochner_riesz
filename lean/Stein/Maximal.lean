-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Definitions
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

variable {n : ℕ} {w : Space n → ℝ}

/-! ### Bounds on unit-volume averages -/

private theorem setIntegral_le_of_measure_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : μ s = 1) {f : α → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ t, f t ≤ C) :
    (∫ t in s, f t ∂μ) ≤ C := by
  by_cases hi : Integrable f (μ.restrict s)
  · calc
      _ ≤ ∫ _ in s, C ∂μ :=
        integral_mono hi (integrableOn_const (by simp [hs])) hf
      _ = C := by simp [measureReal_def, hs]
  · rwa [integral_undef hi]

theorem boxAvg_le {C : ℝ} (hC : 0 ≤ C) (hw : ∀ x, w x ≤ C)
    (x : Space n) (e : OrthonormalBasis (Fin n) ℝ (Space n)) (l a : Fin n → ℝ) :
    boxAvg w x e l a ≤ C :=
  setIntegral_le_of_measure_one (by simp [Real.volume_Icc_pi]) hC (fun _ => hw _)

theorem lineAvg_le {C : ℝ} (hC : 0 ≤ C) (hw : ∀ x, w x ≤ C)
    (x u : Space n) (r : ℝ) : lineAvg w x u r ≤ C :=
  setIntegral_le_of_measure_one (by simp [Real.volume_Icc]) hC (fun _ => hw _)

theorem rectMax_nonneg (hw : ∀ x, 0 ≤ w x) (x : Space n) : 0 ≤ rectMax w x := by
  apply Real.sSup_nonneg
  rintro _ ⟨e, l, a, _, _, rfl⟩
  exact integral_nonneg fun _ => hw _

theorem lineMax_nonneg (hw : ∀ x, 0 ≤ w x) (x : Space n) : 0 ≤ lineMax w x := by
  apply Real.sSup_nonneg
  rintro _ ⟨u, r, _, _, rfl⟩
  exact integral_nonneg fun _ => hw _

theorem rectMax_le {C : ℝ} (hC : 0 ≤ C) (hw : ∀ x, w x ≤ C) (x : Space n) :
    rectMax w x ≤ C := by
  refine Real.sSup_le ?_ hC
  rintro _ ⟨e, l, a, _, _, rfl⟩
  exact boxAvg_le hC hw x e l a

theorem lineMax_le {C : ℝ} (hC : 0 ≤ C) (hw : ∀ x, w x ≤ C) (x : Space n) :
    lineMax w x ≤ C := by
  refine Real.sSup_le ?_ hC
  rintro _ ⟨u, r, _, _, rfl⟩
  exact lineAvg_le hC hw x u r

private theorem exists_bound (hc : Continuous w) (hk : HasCompactSupport w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, w x ≤ C := by
  obtain ⟨C, hC⟩ := hc.bddAbove_range_of_hasCompactSupport hk
  exact ⟨max 0 C, le_max_left .., fun x => (hC (mem_range_self x)).trans (le_max_right ..)⟩

private theorem bddAbove_boxAvgs (hc : Continuous w) (hk : HasCompactSupport w) (x : Space n) :
    BddAbove {v | ∃ (e : OrthonormalBasis (Fin n) ℝ (Space n)) (l a : Fin n → ℝ),
      (∀ i, 0 < l i) ∧ a ∈ Icc 0 1 ∧ v = boxAvg w x e l a} := by
  obtain ⟨C, hC, hw⟩ := exists_bound hc hk
  refine ⟨C, ?_⟩
  rintro _ ⟨e, l, a, _, _, rfl⟩
  exact boxAvg_le hC hw x e l a

private theorem bddAbove_lineAvgs (hc : Continuous w) (hk : HasCompactSupport w) (x : Space n) :
    BddAbove {v | ∃ (u : Space n) (r : ℝ), ‖u‖ = 1 ∧ 0 < r ∧ v = lineAvg w x u r} := by
  obtain ⟨C, hC, hw⟩ := exists_bound hc hk
  refine ⟨C, ?_⟩
  rintro _ ⟨u, r, _, _, rfl⟩
  exact lineAvg_le hC hw x u r

theorem boxAvg_le_rectMax (hc : Continuous w) (hk : HasCompactSupport w)
    (x : Space n) (e : OrthonormalBasis (Fin n) ℝ (Space n)) {l a : Fin n → ℝ}
    (hl : ∀ i, 0 < l i) (ha : a ∈ Icc 0 1) : boxAvg w x e l a ≤ rectMax w x :=
  le_csSup (bddAbove_boxAvgs hc hk x) ⟨e, l, a, hl, ha, rfl⟩

theorem lineAvg_le_lineMax (hc : Continuous w) (hk : HasCompactSupport w)
    (x : Space n) {u : Space n} {r : ℝ} (hu : ‖u‖ = 1) (hr : 0 < r) :
    lineAvg w x u r ≤ lineMax w x :=
  le_csSup (bddAbove_lineAvgs hc hk x) ⟨u, r, hu, hr, rfl⟩

/-! ### Dependence on the center and side lengths -/

/-- We allow zero side lengths here so that boxes may collapse onto a segment. -/
theorem continuous_boxAvg (hc : Continuous w) (e : OrthonormalBasis (Fin n) ℝ (Space n))
    (a : Fin n → ℝ) :
    Continuous (fun p : Space n × (Fin n → ℝ) => boxAvg w p.1 e p.2 a) := by
  unfold boxAvg
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  unfold Function.uncurry
  fun_prop

theorem continuous_lineAvg (hc : Continuous w) (u : Space n) (r : ℝ) :
    Continuous (fun x => lineAvg w x u r) := by
  unfold lineAvg
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  unfold Function.uncurry
  fun_prop

/-- An average at one center extends to a continuous family of admissible values
at every center. Reindexing by these families also handles an empty supremum. -/
private theorem lowerSemicontinuous_sSup_of_continuous {X : Type*} [TopologicalSpace X]
    {s : X → Set ℝ} (hb : ∀ x, BddAbove (s x))
    (h : ∀ x, ∀ v ∈ s x, ∃ f : X → ℝ, Continuous f ∧ (∀ y, f y ∈ s y) ∧ f x = v) :
    LowerSemicontinuous (fun x => sSup (s x)) := by
  let I := {f : X → ℝ // Continuous f ∧ ∀ y, f y ∈ s y}
  have hs (x : X) : s x = range (fun i : I => i.val x) := by
    ext v
    constructor
    · intro hv
      obtain ⟨f, hf, hmem, rfl⟩ := h x v hv
      exact ⟨⟨f, hf, hmem⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.property.2 x
  simp_rw [hs]
  exact lowerSemicontinuous_ciSup (f := fun i : I => i.val) (fun x => (hs x) ▸ hb x)
    (fun i => i.property.1.lowerSemicontinuous)

theorem lowerSemicontinuous_rectMax (hc : Continuous w) (hk : HasCompactSupport w) :
    LowerSemicontinuous (rectMax w) := by
  refine lowerSemicontinuous_sSup_of_continuous (bddAbove_boxAvgs hc hk) ?_
  rintro x _ ⟨e, l, a, hl, ha, rfl⟩
  refine ⟨fun y => boxAvg w y e l a, ?_, fun y => ⟨e, l, a, hl, ha, rfl⟩, rfl⟩
  exact (continuous_boxAvg hc e a).comp (continuous_id.prodMk (continuous_const (y := l)))

theorem lowerSemicontinuous_lineMax (hc : Continuous w) (hk : HasCompactSupport w) :
    LowerSemicontinuous (lineMax w) := by
  refine lowerSemicontinuous_sSup_of_continuous (bddAbove_lineAvgs hc hk) ?_
  rintro x _ ⟨u, r, hu, hr, rfl⟩
  exact ⟨fun y => lineAvg w y u r, continuous_lineAvg hc u r,
    fun y => ⟨u, r, hu, hr, rfl⟩, rfl⟩

theorem measurable_rectMax (hc : Continuous w) (hk : HasCompactSupport w) :
    Measurable (rectMax w) :=
  (lowerSemicontinuous_rectMax hc hk).measurable

theorem measurable_lineMax (hc : Continuous w) (hk : HasCompactSupport w) :
    Measurable (lineMax w) :=
  (lowerSemicontinuous_lineMax hc hk).measurable

/-! ### Shrinking boxes to segments -/

/-- Replace each length by its maximum with a positive number tending to zero. -/
theorem boxAvg_le_rectMax_of_nonneg (hc : Continuous w) (hk : HasCompactSupport w)
    (x : Space n) (e : OrthonormalBasis (Fin n) ℝ (Space n)) {l a : Fin n → ℝ}
    (hl : ∀ i, 0 ≤ l i) (ha : a ∈ Icc 0 1) : boxAvg w x e l a ≤ rectMax w x := by
  let lengths (ε : ℝ) (i : Fin n) := max (l i) ε
  have hzero : lengths 0 = l := funext fun i => max_eq_left (hl i)
  have hcont : Continuous (fun ε => boxAvg w x e (lengths ε) a) := by
    have h : Continuous lengths := continuous_pi fun i => continuous_const.max continuous_id
    exact (continuous_boxAvg hc e a).comp (continuous_const.prodMk h)
  have hlim := hcont.continuousWithinAt (x := 0) (s := Ioi 0)
  rw [ContinuousWithinAt, hzero] at hlim
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact boxAvg_le_rectMax hc hk x e (fun i => lt_max_of_lt_right hε) ha

/-- The marginal of unit-cube volume along any coordinate is unit-interval volume. -/
theorem integral_unitCube_eval (j : Fin n) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in Icc (0 : Fin n → ℝ) 1, f (t j)) = ∫ s in Icc (0 : ℝ) 1, f s := by
  have hmap : (volume.restrict (Icc (0 : Fin n → ℝ) 1)).map (Function.eval j) =
      volume.restrict (Icc (0 : ℝ) 1) := by
    rw [← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi, Measure.pi_map_eval]
    simp [Real.volume_Icc]
  exact (integral_map_of_stronglyMeasurable (measurable_pi_apply j)
    (μ := volume.restrict (Icc (0 : Fin n → ℝ) 1)) hf.stronglyMeasurable).symm.trans
    (by rw [hmap])

private theorem exists_basis_with_vector (j : Fin n) {u : Space n} (hu : ‖u‖ = 1) :
    ∃ e : OrthonormalBasis (Fin n) ℝ (Space n), e j = u := by
  have ho : Orthonormal ℝ (({j} : Set (Fin n)).domRestrict (fun _ => u)) :=
    ⟨fun _ => hu, fun i k h => (h (Subsingleton.elim i k)).elim⟩
  obtain ⟨e, he⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp [Space])
  exact ⟨e, he j (mem_singleton j)⟩

/-- Every segment of length `L` containing `x` is dominated, with `a` the relative
position of `x` along the segment. Only the coordinate along `u` survives. -/
theorem segmentAvg_le_rectMax (hn : 0 < n) (hc : Continuous w) (hk : HasCompactSupport w)
    (x : Space n) {u : Space n} {L a : ℝ} (hu : ‖u‖ = 1) (hL : 0 < L)
    (ha : a ∈ Icc 0 1) :
    (∫ t in Icc (0 : ℝ) 1, w (x + (L * (t - a)) • u)) ≤ rectMax w x := by
  let j : Fin n := ⟨0, hn⟩
  obtain ⟨e, he⟩ := exists_basis_with_vector j hu
  let l (i : Fin n) := if i = j then L else 0
  have hl : ∀ i, 0 ≤ l i := by
    intro i
    unfold l
    split <;> positivity
  have ha' : (fun _ : Fin n => a) ∈ Icc 0 1 := ⟨fun _ => ha.1, fun _ => ha.2⟩
  refine le_of_eq_of_le ?_ (boxAvg_le_rectMax_of_nonneg hc hk x e hl ha')
  rw [← integral_unitCube_eval j (f := fun t => w (x + (L * (t - a)) • u)) (by fun_prop)]
  unfold boxAvg
  apply integral_congr_ae
  filter_upwards with t
  rw [Finset.sum_eq_single j]
  · simp [l, he]
  · intro i _ hij
    simp [l, hij]
  · simp

/-- The centered line maximal operator is dominated by the oriented-box maximal
operator (the first two comparisons of Lemma 2.1). -/
theorem lineMax_le_rectMax {n : ℕ} (hn : 2 ≤ n) {w : Space n → ℝ} (hc : Continuous w)
    (hk : HasCompactSupport w) (hw : ∀ x, 0 ≤ w x) (x : Space n) :
    lineMax w x ≤ rectMax w x := by
  refine Real.sSup_le ?_ (rectMax_nonneg hw x)
  rintro _ ⟨u, r, hu, hr, rfl⟩
  exact segmentAvg_le_rectMax (by omega) hc hk x (L := 2 * r) (a := 1 / 2) hu
    (by positivity) (by norm_num)

end Stein
