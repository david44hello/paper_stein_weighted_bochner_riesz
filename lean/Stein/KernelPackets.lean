-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.KernelBasic
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform ComplexConjugate
namespace Stein

/-! ## Superpositions of measurable phases

Use the product measure on the two frequency variables. The absolute
majorant for all changes of order is |g(u)| |h(v)| |w(x)|. -/

variable {X U V : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace V]

/-- A jointly measurable family of unit complex numbers. -/
structure IsPacketPhase (e : U → X → ℂ) : Prop where
  measurable : Measurable (Function.uncurry e)
  norm : ∀ u x, ‖e u x‖ = 1

/-- The extension integral of a real frequency density with phase `e`. -/
def wavePacket (ν : Measure U) (g : U → ℝ) (e : U → X → ℂ) (x : X) : ℂ :=
  ∫ u, (g u : ℂ) * e u x ∂ν

variable {μ : Measure X} {ν : Measure U} {ρ : Measure V}
  {w : X → ℝ} {g : U → ℝ} {h : V → ℝ} {e : U → X → ℂ} {d : V → X → ℂ}

theorem IsPacketPhase.integrable (he : IsPacketPhase e) (hg : Integrable g ν) (x : X) :
    Integrable (fun u => (g u : ℂ) * e u x) ν := by
  have hm : Measurable fun u => e u x :=
    he.measurable.comp (measurable_id.prodMk measurable_const)
  exact (hg.ofReal (𝕜 := ℂ)).mul_bdd hm.aestronglyMeasurable
    (Eventually.of_forall fun u => (he.norm u x).le)

variable [SFinite ν] [SFinite ρ]

/-- Expand one cross term before integrating in physical space. -/
theorem packetPair_wavePacket (w : X → ℝ) (hg : Integrable g ν) (hh : Integrable h ρ)
    (he : IsPacketPhase e) (hd : IsPacketPhase d) (x : X) :
    packetPair w (wavePacket ν g e) (wavePacket ρ h d) x =
      ∫ t, g t.1 * h t.2 * packetPair w (e t.1) (d t.2) x ∂ν.prod ρ := by
  have hconj : Integrable (fun v => conj ((h v : ℂ) * d v x)) ρ :=
    (hd.integrable hh x).mono
      (Complex.continuous_conj.comp_aestronglyMeasurable (hd.integrable hh x).1)
      (Eventually.of_forall fun _ => (Complex.norm_conj _).le)
  have hir := (he.integrable hg x).mul_prod hconj
  have hr : (∫ t, (↑(g t.1) * e t.1 x * conj (↑(h t.2) * d t.2 x)).re ∂ν.prod ρ) =
      (∫ t, ↑(g t.1) * e t.1 x * conj (↑(h t.2) * d t.2 x) ∂ν.prod ρ).re :=
    integral_re hir
  unfold packetPair wavePacket
  rw [← integral_conj, ← integral_prod_mul, ← hr, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  dsimp only
  rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm (g t.1 : ℂ), ← Complex.ofReal_mul,
    Complex.re_ofReal_mul]
  ring

omit [SFinite ν] [SFinite ρ] in
/-- Absolute integrability on frequency pairs times physical space. -/
theorem integrable_packet_triple (hw : Integrable w μ) (hg : Integrable g ν)
    (hh : Integrable h ρ) (he : IsPacketPhase e) (hd : IsPacketPhase d) :
    Integrable (fun z : (U × V) × X =>
      g z.1.1 * h z.1.2 * packetPair w (e z.1.1) (d z.1.2) z.2) ((ν.prod ρ).prod μ) := by
  have hm : Measurable (fun z : (U × V) × X => (e z.1.1 z.2 * conj (d z.1.2 z.2)).re) :=
    Complex.measurable_re.comp
      ((he.measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (Complex.continuous_conj.measurable.comp
          (hd.measurable.comp (measurable_fst.snd.prodMk measurable_snd))))
  have hb : ∀ z : (U × V) × X, ‖(e z.1.1 z.2 * conj (d z.1.2 z.2)).re‖ ≤ 1 := by
    intro z
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj, he.norm,
      hd.norm, one_mul])
  simpa only [packetPair, mul_assoc] using
    ((hg.mul_prod hh).mul_prod hw).mul_bdd hm.aestronglyMeasurable (Eventually.of_forall hb)

variable [SFinite μ]

theorem integrable_packetPair_wavePacket (hw : Integrable w μ) (hg : Integrable g ν)
    (hh : Integrable h ρ) (he : IsPacketPhase e) (hd : IsPacketPhase d) :
    Integrable (packetPair w (wavePacket ν g e) (wavePacket ρ h d)) μ := by
  rw [funext (packetPair_wavePacket w hg hh he hd)]
  exact (integrable_packet_triple hw hg hh he hd).integral_prod_right

omit [SFinite ν] [SFinite ρ] in
theorem integrable_packetKernel (hw : Integrable w μ) (hg : Integrable g ν)
    (hh : Integrable h ρ) (he : IsPacketPhase e) (hd : IsPacketPhase d) :
    Integrable (fun t => g t.1 * h t.2 * packetKernel μ w (e t.1) (d t.2)) (ν.prod ρ) := by
  simp_rw [packetKernel, ← integral_const_mul]
  exact (integrable_packet_triple hw hg hh he hd).integral_prod_left

/-- Pass from the physical correlation of two extension integrals to the
frequency integral of the phase kernel by Fubini. -/
theorem packetKernel_wavePacket (hw : Integrable w μ) (hg : Integrable g ν)
    (hh : Integrable h ρ) (he : IsPacketPhase e) (hd : IsPacketPhase d) :
    packetKernel μ w (wavePacket ν g e) (wavePacket ρ h d) =
      ∫ t, g t.1 * h t.2 * packetKernel μ w (e t.1) (d t.2) ∂ν.prod ρ := by
  simp_rw [packetKernel, packetPair_wavePacket w hg hh he hd, ← integral_const_mul]
  exact (integral_integral_swap (f := fun (t : U × V) (x : X) =>
    g t.1 * h t.2 * packetPair w (e t.1) (d t.2) x)
    (integrable_packet_triple hw hg hh he hd)).symm


/-- A phase bound restricted to the two nonzero sets suffices, including
when the bumps vanish identically or the bound is zero. -/
theorem packetKernel_wavePacket_lower (hw : Integrable w μ)
    (hg : Integrable g ν) (hh : Integrable h ρ) (he : IsPacketPhase e) (hd : IsPacketPhase d)
    (hg₀ : ∀ u, 0 ≤ g u) (hh₀ : ∀ v, 0 ≤ h v) {C : ℝ}
    (hl : ∀ u, g u ≠ 0 → ∀ v, h v ≠ 0 → C ≤ packetKernel μ w (e u) (d v)) :
    C * ((∫ u, g u ∂ν) * ∫ v, h v ∂ρ) ≤
      packetKernel μ w (wavePacket ν g e) (wavePacket ρ h d) := by
  rw [packetKernel_wavePacket hw hg hh he hd, ← integral_prod_mul, mul_comm C,
    ← integral_mul_const]
  refine integral_mono ((hg.mul_prod hh).mul_const C)
    (integrable_packetKernel hw hg hh he hd) ?_
  intro t
  by_cases hu : g t.1 = 0
  · simp [hu]
  by_cases hv : h t.2 = 0
  · simp [hv]
  exact mul_le_mul_of_nonneg_left (hl _ hu _ hv) (mul_nonneg (hg₀ _) (hh₀ _))

/-- Expand both the finite sum and the continuous superposition. -/
theorem weighted_wavePacket_expand {ι : Type*} (s : Finset ι)
    (g : ι → U → ℝ) (e : ι → U → X → ℂ) (hw : Integrable w μ)
    (hg : ∀ p ∈ s, Integrable (g p) ν) (he : ∀ p ∈ s, IsPacketPhase (e p)) :
    (∫ x, w x * ‖∑ p ∈ s, wavePacket ν (g p) (e p) x‖ ^ 2 ∂μ) =
      ∑ t ∈ s ×ˢ s, ∫ z, g t.1 z.1 * g t.2 z.2 *
        packetKernel μ w (e t.1 z.1) (e t.2 z.2) ∂ν.prod ν := by
  rw [weighted_sq_expand s (fun p => wavePacket ν (g p) (e p))
    (fun p hp q hq => integrable_packetPair_wavePacket hw (hg p hp) (hg q hq) (he p hp) (he q hq))]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨hp, hq⟩ := Finset.mem_product.mp ht
  exact packetKernel_wavePacket hw (hg _ hp) (hg _ hq) (he _ hp) (he _ hq)

/-- An entrywise nonnegative phase kernel, uniformly positive on collisions,
gives the energy lower bound with the square of the minimum bump mass. -/
theorem energy_le_wavePacket (A : Finset ℝ) (B : Finset (ℝ × ℝ))
    (g : ℝ × ℝ × ℝ → U → ℝ) (e : ℝ × ℝ × ℝ → U → X → ℂ)
    (hw : Integrable w μ) (hg : ∀ p ∈ pairs A B, Integrable (g p) ν)
    (he : ∀ p ∈ pairs A B, IsPacketPhase (e p))
    (hg₀ : ∀ p ∈ pairs A B, ∀ u, 0 ≤ g p u)
    {m C : ℝ} (hm : 0 ≤ m) (hC : 0 ≤ C)
    (hmass : ∀ p ∈ pairs A B, m ≤ ∫ u, g p u ∂ν)
    (hn : ∀ p ∈ pairs A B, ∀ q ∈ pairs A B,
      ∀ u, g p u ≠ 0 → ∀ v, g q v ≠ 0 → 0 ≤ packetKernel μ w (e p u) (e q v))
    (hl : ∀ p ∈ pairs A B, ∀ q ∈ pairs A B, parabolaSum p = parabolaSum q →
      ∀ u, g p u ≠ 0 → ∀ v, g q v ≠ 0 → C ≤ packetKernel μ w (e p u) (e q v)) :
    energy A B * (C * m ^ 2) ≤
      ∫ x, w x * ‖∑ p ∈ pairs A B, wavePacket ν (g p) (e p) x‖ ^ 2 ∂μ := by
  refine energy_le_weighted_sq A B (fun p => wavePacket ν (g p) (e p)) ?_ ?_ ?_
  · exact fun p hp q hq =>
      integrable_packetPair_wavePacket hw (hg p hp) (hg q hq) (he p hp) (he q hq)
  · intro p hp q hq
    simpa only [zero_mul] using packetKernel_wavePacket_lower hw (hg p hp) (hg q hq)
      (he p hp) (he q hq) (hg₀ p hp) (hg₀ q hq) (hn p hp q hq)
  · intro p hp q hq heq
    refine le_trans ?_ (packetKernel_wavePacket_lower hw (hg p hp) (hg q hq)
      (he p hp) (he q hq) (hg₀ p hp) (hg₀ q hq) (hl p hp q hq heq))
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hmass p hp) (hmass q hq) hm (hm.trans (hmass p hp))) hC

end Stein
