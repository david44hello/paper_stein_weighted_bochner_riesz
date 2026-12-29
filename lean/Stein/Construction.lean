-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Windows
public import Stein.Pair
public import Stein.InputMass
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

open scoped ContDiff

variable {d : ℕ} [NeZero d] {m : Space (d+1) → ℝ} {δ γ C c₀ p U : ℝ}

lemma tendsto_height (hC : 1 < C) :
    Tendsto (fun j : ℕ => C ^ (2 ^ j : ℕ)) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt hC).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))

/-- Build the tests at each sufficiently large dyadic exponent. Neither the
height threshold nor the bounds on the tests use the maximal-function power. -/
theorem LocalModel.packets (M : LocalModel m δ γ) (w₀ : Window) (hc : 1 < C)
    (hδ : 0 ≤ δ) (hγ : 0 < γ) (hp : 1 ≤ p) (hU : 0 < U)
    (hslack : 2*p*δ < alpha C)
    (hscales : ∀ᶠ H : ℝ in atTop, ∃ h Y : ℝ,
      Scales d M.D M.r γ w₀.z H h Y (U*H^p)) :
    PacketFamily m C c₀ p (21*U) δ := by
  obtain ⟨z,b,hz,hz',hz₀,hzb,hb⟩ := w₀.choose_bump M
  obtain ⟨ψ,hψ⟩ := pulse_exists
  obtain ⟨ρ,hρ⟩ := exists_cutoff d
  obtain ⟨J,hJ,hinput⟩ := input_mass_cutoff M hb hz' hψ hρ
  obtain ⟨K,hK,hcompare⟩ := wave_weighted_comparison hψ hδ M.hc
    (zero_lt_one.trans_le M.bound) M.ha
  let X := w₀.xrayConstant d M.μ
  let a := leading d (∫ u, b u) M.c ‖laplaceConst δ‖ w₀.κ U δ
  let v := verticalCost d (∫ u, b u) K X U δ
  let D := max (max 1 X) (max J (8/a))
  have hX : 0 < X := w₀.xray_pos d M.curved
  have hD : 1 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hDX : X ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have hDJ : J ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hDa : 8/a ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D,hD,?_⟩
  filter_upwards [(tendsto_height hc).eventually hscales,
    (tendsto_height hc).eventually (eventually_ge_atTop (2*(12*J+3*v)/a))] with j hj hsize
  intro q
  let T := U*(C^(2^j : ℕ))^p
  obtain ⟨h,Y,s⟩ := hj
  have hT : 0 < T := s.posT
  have hY := s.hY
  let g := profile q.A b (kernelE1 d) h Y
  let f := trunc (phys M.θ g ψ T) ρ T
  let w := xrayWeight (n := d) w₀.χ q.B M.μ h Y T (10*T)
  let V := 1/(Y^d*T)
  have hV : 0 < V := by unfold V; positivity
  have hgc : HasCompactSupport g := hb.profile_compact hY
  have hgs : ContDiff ℝ ∞ g := hb.profile_smooth
  have hgi : Integrable g := hb.profile_integrable hY
  have hgn : ∀ x, 0 ≤ g x := hb.profile_nonneg
  have hgv : ‖kernelE1 d‖ = 1 := by simp [kernelE1, EuclideanSpace.single]
  have hcap : tsupport g ⊆ Metric.closedBall 0 (2*h) :=
    hb.profile_inside hz' hgv s.hh hY s.hH s.sep.ge q.boxA
  have hθ := M.regular.continuous
  have hφ := phys_eq_zero M.θ g hψ hT
  have hfs : ContDiff ℝ ∞ f := contDiff_trunc (contDiff_phys hθ hgs.continuous hgc hψ T) hρ T
  have hfk : HasCompactSupport f := hasCompactSupport_trunc hφ hρ hT
  have hws : ContDiff ℝ ∞ w := contDiff_xrayWeight w₀.smooth _ _ _ _ _ _
  have hwk : HasCompactSupport w :=
    xrayWeight_hasCompactSupport ((subset_tsupport _).trans w₀.inside) hY hT _ _ _ _
  have hwn : ∀ x, 0 ≤ w x := xrayWeight_nonneg w₀.nonneg _ _ _ _ _ _
  have hwB : ∀ x, w x ≤ (q.B.card:ℝ)^2 :=
    xrayWeight_le_card_sq w₀.nonneg w₀.bounded _ _ _ _ _ _
  have hwt : ∀ x, w x ≠ 0 → |vert x - 10*T| ≤ T :=
    fun _ hw => xrayWeight_vert w₀.inside hY hT hw
  have hbox : ∀ p ∈ q.B, |p.2| ≤ 1 := fun p hq => (q.boxB p hq).2
  have hscl : h^2*T = 1*C^(2^j : ℕ) := s.relation.trans (one_mul _).symm
  have hx : XBound w (X*T*q.L*q.B.card) :=
    xrayWeight_XBound w₀.smooth.continuous w₀.compact w₀.nonneg w₀.bounded
      (zero_le_one.trans w₀.decayConst) w₀.decay s.hH q.posL.le hbox q.strip M.curved
      s.hh hY hT zero_lt_one s.size hscl (10*T)
  have hwMass : (∫ x, w x) ≤ (2*Y)^d * (X*T*q.L*q.B.card) :=
    xrayWeight_integral_le w₀.smooth.continuous w₀.inside w₀.nonneg w₀.bounded
      (zero_le_one.trans w₀.decayConst) w₀.decay s.hH q.posL.le hbox q.strip M.curved
      s.hh hY hT zero_lt_one s.size hscl (10*T)
  have hmatch := M.kernelMatch hγ q.A q.B q.boxA hb s.hh hY hT hz hz'
    (by linarith [s.hH,s.sep]) s.small (by linarith [s.aspect,s.hY]) hzb hz₀ s.phase
  have hmain := kernelBound_of_packetBump q.A q.B w₀.smooth.continuous w₀.inside w₀.even
    w₀.positive w₀.peak hY hT w₀.lower.le hθ hb hmatch
  obtain ⟨hfm,herr,hcut⟩ := hinput q s w hws.continuous hwn hwB
  have hF := integrable_output M.symbol.measurable M.symbol.range hfs hfk hws.continuous hwn hwB
  have hi := integrable_wave_xrayWeight q.B M.μ h (10*T) w₀.integrable hθ hgi hY hT
  have hcomp := hcompare s.hT M.symbol hθ hgs.continuous hgn
    ((subset_tsupport _).trans hcap) s.small s.hh w hws.continuous hwk hwn hwt
    (multiplier m f) hF herr hi
  have hmass : (∫ u, g u) = q.A.card * (∫ u, b u) / Y ^ d := hb.integral_profile hY
  have hL : 0 < ‖laplaceConst δ‖ := norm_pos_iff.mpr (laplaceConst_ne_zero hδ)
  obtain ⟨hpos,hlower⟩ := comparison_lower q hc s hU (p := p) rfl hp hδ hslack
    hb.mass hK hX hJ M.hc hL w₀.lower hsize hDa hmain hwMass hcut hmass hcomp
  have hne := output_ne_zero (m := m) (f := f) (w := w) hpos
  have ht : TestPair (21*T) f w :=
    ⟨hfs,hws,hfk,hwk,tsupport_trunc hφ hρ hT,
      xrayWeight_inside w₀.inside hY hT s.radius _ _ _,hwn,hne.1,hne.2⟩
  refine ⟨f,w,T,V,hT,hV,?_,slab_separation hT (trunc_eq_zero hφ ρ) hwt,hwB,?_,
    hfm.trans ?_,hlower⟩
  · rwa [mul_assoc]
  · intro x u hu
    refine (hx x u hu).trans ?_
    have := q.posL
    gcongr
  · gcongr

end Stein
