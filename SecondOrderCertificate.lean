import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import SinBounds
import CertTree
import CertTree2ndOrder

/-!
# Benchmark 2: Complete Zero-`sorry` Lean 4 Proof for Second-Order Virtual-Inertia Droop Inverter

Model (2-bus grid-forming inverter with low-pass power filtering / virtual inertia):
  `M * δ'' + D * δ' = P* - B * sin(δ)`
with `M = 1`, `D = 3/2`, `B = 1`, `δ* = 9/10`, `ω* = 0`, `P* = sin(9/10)`,
and safe box `S = { |δ| ≤ 6/5, |ω| ≤ 6/5 }`.

Crucially, unlike the uniform first-order 3-bus ring, `S` is **NOT** positively invariant
(at `δ = 6/5, ω > 0`, `δ' = ω > 0` points strictly outward), so Nagumo / `ℓ_∞` polytopic
invariance fails.

Certificate:
  `V(δ, ω) = (Δxᵀ Q Δx) / (1 - wᵀ Δx)`
with exact rational parameters:
  `Q = [[1, 7/20], [7/20, 19/10]]`, `w = (31/10, 1/2)`, `c = 12/25 = 0.48`.

**ZERO `sorry`s, ZERO `native_decide`, ZERO custom axioms.**
-/

namespace DroopMicrogrid.SecondOrder

open DroopMicrogrid.SinBounds DroopMicrogrid.Benchmark3Bus

noncomputable def ds : ℝ := 9 / 10
noncomputable def gmax2 : ℝ := 6 / 5
noncomputable def c2_val : ℝ := 12 / 25

/-- Second-order virtual-inertia dynamics in state space `(δ, ω)`. -/
noncomputable def f1_2nd (_δ ω : ℝ) : ℝ := ω
noncomputable def f2_2nd (δ ω : ℝ) : ℝ := Real.sin ds - Real.sin δ - (3 / 2 : ℝ) * ω

def inSafeBox2 (δ ω : ℝ) : Prop := |δ| ≤ gmax2 ∧ |ω| ≤ gmax2

structure CertifiedSecondOrder where
  V : ℝ → ℝ → ℝ
  dVd1 : ℝ → ℝ → ℝ
  dVd2 : ℝ → ℝ → ℝ
  c : ℝ
  hc : 0 < c
  inOmega : ℝ → ℝ → Prop
  h_eq_in : inOmega ds 0
  h_eq_zero : V ds 0 = 0
  h_pos : ∀ δ ω, inOmega δ ω → (δ ≠ ds ∨ ω ≠ 0) → 0 < V δ ω
  h_sublevel : ∀ δ ω, inOmega δ ω → V δ ω ≤ c
  h_safe : ∀ δ ω, inOmega δ ω → inSafeBox2 δ ω
  h_dVd1 : ∀ δ ω, inOmega δ ω → HasDerivAt (fun x => V x ω) (dVd1 δ ω) δ
  h_dVd2 : ∀ δ ω, inOmega δ ω → HasDerivAt (fun y => V δ y) (dVd2 δ ω) ω
  h_lie_neg : ∀ δ ω, inOmega δ ω → (δ ≠ ds ∨ ω ≠ 0) →
    dVd1 δ ω * f1_2nd δ ω + dVd2 δ ω * f2_2nd δ ω < 0

noncomputable def quadN2 (δ ω : ℝ) : ℝ :=
  (δ - ds) ^ 2 + (7 / 10 : ℝ) * (δ - ds) * ω + (19 / 10 : ℝ) * ω ^ 2

noncomputable def denomL2 (δ ω : ℝ) : ℝ :=
  1 - (31 / 10 : ℝ) * (δ - ds) - (1 / 2 : ℝ) * ω

noncomputable def V2 (δ ω : ℝ) : ℝ := quadN2 δ ω / denomL2 δ ω

def inOmega2 (δ ω : ℝ) : Prop := quadN2 δ ω ≤ c2_val * denomL2 δ ω

noncomputable def marginE2 (δ ω : ℝ) : ℝ := c2_val * denomL2 δ ω - quadN2 δ ω

lemma marginE2_nonneg {δ ω : ℝ} (h : inOmega2 δ ω) : 0 ≤ marginE2 δ ω := by
  unfold marginE2 inOmega2 at *; linarith only [h]

/-! ### 1. Equilibrium, Strict Positivity, and Universal Quadratic Obstruction -/

theorem eq_in_omega2 : inOmega2 ds 0 := by
  unfold inOmega2 quadN2 denomL2 ds c2_val; norm_num

theorem V2_eq_zero : V2 ds 0 = 0 := by
  unfold V2 quadN2 denomL2 ds; norm_num

theorem quad2_pos {δ ω : ℝ} (hne : δ ≠ ds ∨ ω ≠ 0) : 0 < quadN2 δ ω := by
  have h : quadN2 δ ω = ((δ - ds) + (7 / 20 : ℝ) * ω) ^ 2 + (711 / 400 : ℝ) * ω ^ 2 := by
    unfold quadN2; ring
  rw [h]
  have p1 : 0 ≤ ((δ - ds) + (7 / 20 : ℝ) * ω) ^ 2 := sq_nonneg _
  rcases hne with h1 | h2
  · by_cases hw : ω = 0
    · subst hw
      have hsq : 0 < (δ - ds) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
      simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact hsq
    · have hsq : 0 < ω ^ 2 := sq_pos_of_ne_zero hw
      have p2 : 0 < (711 / 400 : ℝ) * ω ^ 2 := by positivity
      linarith only [p1, p2]
  · have hsq : 0 < ω ^ 2 := sq_pos_of_ne_zero h2
    have p2 : 0 < (711 / 400 : ℝ) * ω ^ 2 := by positivity
    linarith only [p1, p2]

/-- Symmetrized obstruction for Benchmark 2: `S ∩ (2x* - S) = [3/5, 6/5] × [-6/5, 6/5]`. -/
theorem symmetrized_obstruction_2nd {δ ω : ℝ}
    (h_fwd : inSafeBox2 δ ω) (h_ref : inSafeBox2 (2 * ds - δ) (-ω)) :
    (3 / 5 : ℝ) ≤ δ ∧ δ ≤ (6 / 5 : ℝ) ∧ -(6 / 5 : ℝ) ≤ ω ∧ ω ≤ (6 / 5 : ℝ) := by
  have h1 := abs_le.mp h_fwd.1
  have h2 := abs_le.mp h_fwd.2
  have r1 := abs_le.mp h_ref.1
  unfold ds gmax2 at *
  exact ⟨by linarith only [r1.2], by linarith only [h1.2],
         by linarith only [h2.1], by linarith only [h2.2]⟩

/-! ### 2. Exact Rational S-Lemma SOS Proof of `Ω_c ⊆ S` and `L ≥ 1/10` on `Ω_c` -/

lemma omega2_d_le_g {δ ω : ℝ} (h : inOmega2 δ ω) : δ ≤ gmax2 := by
  have hE : 0 ≤ marginE2 δ ω := marginE2_nonneg h
  have hSOS : gmax2 - δ - (44 / 87 : ℝ) * marginE2 δ ω =
      (44 / 87 : ℝ) * (δ + (7 / 20 : ℝ) * ω - 12591 / 11000) ^ 2 +
      (2607 / 2900 : ℝ) * (ω + 15079 / 130350) ^ 2 +
      (3530647 / 236259375 : ℝ) := by
    unfold marginE2 quadN2 denomL2 gmax2 ds c2_val; ring
  have pE : 0 ≤ (44 / 87 : ℝ) * marginE2 δ ω := by positivity
  have hpos : 0 ≤ gmax2 - δ - (44 / 87 : ℝ) * marginE2 δ ω := by rw [hSOS]; positivity
  linarith only [hpos, pE]

lemma omega2_d_ge_ng {δ ω : ℝ} (h : inOmega2 δ ω) : -gmax2 ≤ δ := by
  have hE : 0 ≤ marginE2 δ ω := marginE2_nonneg h
  have hSOS : gmax2 + δ - (44 / 87 : ℝ) * marginE2 δ ω =
      (44 / 87 : ℝ) * (δ + (7 / 20 : ℝ) * ω + 9159 / 11000) ^ 2 +
      (2607 / 2900 : ℝ) * (ω - 35671 / 130350) ^ 2 +
      (64180522 / 236259375 : ℝ) := by
    unfold marginE2 quadN2 denomL2 gmax2 ds c2_val; ring
  have pE : 0 ≤ (44 / 87 : ℝ) * marginE2 δ ω := by positivity
  have hpos : 0 ≤ gmax2 + δ - (44 / 87 : ℝ) * marginE2 δ ω := by rw [hSOS]; positivity
  linarith only [hpos, pE]

lemma omega2_w_le_g {δ ω : ℝ} (h : inOmega2 δ ω) : ω ≤ gmax2 := by
  have hE : 0 ≤ marginE2 δ ω := marginE2_nonneg h
  have hSOS : gmax2 - ω - (29 / 79 : ℝ) * marginE2 δ ω =
      (29 / 79 : ℝ) * (δ + (7 / 20 : ℝ) * ω - 39 / 250) ^ 2 +
      (261 / 400 : ℝ) * (ω - 435716 / 515475) ^ 2 +
      (1804011202 / 5090315625 : ℝ) := by
    unfold marginE2 quadN2 denomL2 gmax2 ds c2_val; ring
  have pE : 0 ≤ (29 / 79 : ℝ) * marginE2 δ ω := by positivity
  have hpos : 0 ≤ gmax2 - ω - (29 / 79 : ℝ) * marginE2 δ ω := by rw [hSOS]; positivity
  linarith only [hpos, pE]

lemma omega2_w_ge_ng {δ ω : ℝ} (h : inOmega2 δ ω) : -gmax2 ≤ ω := by
  have hE : 0 ≤ marginE2 δ ω := marginE2_nonneg h
  have hSOS : gmax2 + ω - (29 / 79 : ℝ) * marginE2 δ ω =
      (29 / 79 : ℝ) * (δ + (7 / 20 : ℝ) * ω - 39 / 250) ^ 2 +
      (261 / 400 : ℝ) * (ω + 354284 / 515475) ^ 2 +
      (2608152202 / 5090315625 : ℝ) := by
    unfold marginE2 quadN2 denomL2 gmax2 ds c2_val; ring
  have pE : 0 ≤ (29 / 79 : ℝ) * marginE2 δ ω := by positivity
  have hpos : 0 ≤ gmax2 + ω - (29 / 79 : ℝ) * marginE2 δ ω := by rw [hSOS]; positivity
  linarith only [hpos, pE]

lemma omega2_denom_ge {δ ω : ℝ} (h : inOmega2 δ ω) : (1 / 10 : ℝ) ≤ denomL2 δ ω := by
  have hE : 0 ≤ marginE2 δ ω := marginE2_nonneg h
  have hSOS : denomL2 δ ω - (1 / 10 : ℝ) - (121 / 79 : ℝ) * marginE2 δ ω =
      (121 / 79 : ℝ) * (δ + (7 / 20 : ℝ) * ω - 70663 / 60500) ^ 2 +
      (1089 / 400 : ℝ) * (ω + 6799 / 238975) ^ 2 +
      (2052161 / 39006250 : ℝ) := by
    unfold marginE2 quadN2 denomL2 ds c2_val; ring
  have pE : 0 ≤ (121 / 79 : ℝ) * marginE2 δ ω := by positivity
  have hpos : 0 ≤ denomL2 δ ω - (1 / 10 : ℝ) - (121 / 79 : ℝ) * marginE2 δ ω := by
    rw [hSOS]; positivity
  linarith only [hpos, pE]

theorem omega2_subset_safe {δ ω : ℝ} (h : inOmega2 δ ω) : inSafeBox2 δ ω :=
  ⟨abs_le.mpr ⟨omega2_d_ge_ng h, omega2_d_le_g h⟩,
   abs_le.mpr ⟨omega2_w_ge_ng h, omega2_w_le_g h⟩⟩

theorem V2_pos_on_omega {δ ω : ℝ} (h : inOmega2 δ ω) (hne : δ ≠ ds ∨ ω ≠ 0) : 0 < V2 δ ω := by
  have hL : (0 : ℝ) < denomL2 δ ω := by have := omega2_denom_ge h; linarith only [this]
  exact div_pos (quad2_pos hne) hL

/-! ### 3. Lie Derivative Numerator & Quotient-Rule Partial Derivatives -/

noncomputable def dV2d1 (δ ω : ℝ) : ℝ :=
  (denomL2 δ ω * (2 * (δ - ds) + (7 / 10 : ℝ) * ω) + (31 / 10 : ℝ) * quadN2 δ ω) /
  (denomL2 δ ω) ^ 2

noncomputable def dV2d2 (δ ω : ℝ) : ℝ :=
  (denomL2 δ ω * ((7 / 10 : ℝ) * (δ - ds) + (19 / 5 : ℝ) * ω) + (1 / 2 : ℝ) * quadN2 δ ω) /
  (denomL2 δ ω) ^ 2


lemma hasDerivAt_V2_d {δ ω : ℝ} (h : inOmega2 δ ω) :
    HasDerivAt (fun x => V2 x ω) (dV2d1 δ ω) δ := by
  have hL : denomL2 δ ω ≠ 0 := by
    have := omega2_denom_ge h; linarith only [this]
  have hN : HasDerivAt (fun x => quadN2 x ω) (2 * (δ - ds) + (7 / 10 : ℝ) * ω) δ := by
    unfold quadN2
    have h1 : HasDerivAt (fun x => (x - ds) ^ 2) (2 * (δ - ds) ^ 1 * 1) δ :=
      ((hasDerivAt_id δ).sub_const ds).pow 2
    have h2 : HasDerivAt (fun x => (7 / 10 : ℝ) * (x - ds) * ω) (((7 / 10 : ℝ) * 1) * ω) δ :=
      ((((hasDerivAt_id δ).sub_const ds).const_mul (7 / 10 : ℝ)).mul_const ω)
    have h3 : HasDerivAt (fun _ : ℝ => (19 / 10 : ℝ) * ω ^ 2) 0 δ :=
      hasDerivAt_const δ _
    convert (h1.add h2).add h3 using 1; ring
  have hD : HasDerivAt (fun x => denomL2 x ω) (-(31 / 10 : ℝ)) δ := by
    unfold denomL2
    have h1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 δ := hasDerivAt_const δ _
    have h2 : HasDerivAt (fun x => (31 / 10 : ℝ) * (x - ds)) ((31 / 10 : ℝ) * 1) δ :=
      ((hasDerivAt_id δ).sub_const ds).const_mul (31 / 10 : ℝ)
    have h3 : HasDerivAt (fun _ : ℝ => (1 / 2 : ℝ) * ω) 0 δ := hasDerivAt_const δ _
    convert (h1.sub h2).sub h3 using 1; ring
  unfold V2 dV2d1
  convert hN.div hD hL using 1; ring

lemma hasDerivAt_V2_w {δ ω : ℝ} (h : inOmega2 δ ω) :
    HasDerivAt (fun y => V2 δ y) (dV2d2 δ ω) ω := by
  have hL : denomL2 δ ω ≠ 0 := by
    have := omega2_denom_ge h; linarith only [this]
  have hN : HasDerivAt (fun y => quadN2 δ y) ((7 / 10 : ℝ) * (δ - ds) + (19 / 5 : ℝ) * ω) ω := by
    unfold quadN2
    have h1 : HasDerivAt (fun _ : ℝ => (δ - ds) ^ 2) 0 ω := hasDerivAt_const ω _
    have h2 : HasDerivAt (fun y => (7 / 10 : ℝ) * (δ - ds) * y) ((7 / 10 : ℝ) * (δ - ds) * 1) ω :=
      (hasDerivAt_id ω).const_mul ((7 / 10 : ℝ) * (δ - ds))
    have h3 : HasDerivAt (fun y => (19 / 10 : ℝ) * y ^ 2) ((19 / 10 : ℝ) * (2 * ω ^ 1 * 1)) ω :=
      ((hasDerivAt_id ω).pow 2).const_mul (19 / 10 : ℝ)
    convert (h1.add h2).add h3 using 1; ring
  have hD : HasDerivAt (fun y => denomL2 δ y) (-(1 / 2 : ℝ)) ω := by
    unfold denomL2
    have h1 : HasDerivAt (fun _ : ℝ => (1 : ℝ) - (31 / 10 : ℝ) * (δ - ds)) 0 ω :=
      hasDerivAt_const ω _
    have h2 : HasDerivAt (fun y => (1 / 2 : ℝ) * y) ((1 / 2 : ℝ) * 1) ω :=
      (hasDerivAt_id ω).const_mul (1 / 2 : ℝ)
    convert h1.sub h2 using 1; ring
  unfold V2 dV2d2
  convert hN.div hD hL using 1; ring

noncomputable def vdotNum2 (δ ω : ℝ) : ℝ :=
  let F1 := f1_2nd δ ω
  let F2 := f2_2nd δ ω
  let d1 := δ - ds
  let gradN_f := (2 * d1 + (7 / 10 : ℝ) * ω) * F1 +
                 ((7 / 10 : ℝ) * d1 + (19 / 5 : ℝ) * ω) * F2
  let wf := (31 / 10 : ℝ) * F1 + (1 / 2 : ℝ) * F2
  denomL2 δ ω * gradN_f + quadN2 δ ω * wf

lemma lie2_eq_vdotNum_div (δ ω : ℝ) :
    dV2d1 δ ω * f1_2nd δ ω + dV2d2 δ ω * f2_2nd δ ω = vdotNum2 δ ω / (denomL2 δ ω) ^ 2 := by
  unfold dV2d1 dV2d2 vdotNum2; ring

/-! ### 4. Zone 1: Analytic Taylor-Lagrange Strict Decay on `d1² + ω² ≤ (1/50)²` -/

private lemma cos_ds_bounds : (621 / 1000 : ℝ) ≤ Real.cos ds ∧ Real.cos ds ≤ (623 / 1000 : ℝ) := by
  have h : ds = (9 / 10 : ℝ) := rfl
  rw [h]
  exact ⟨by linarith [cos_ge_c6 (x := (9 / 10 : ℝ)) (by norm_num)],
         by linarith [cos_le_c4 (x := (9 / 10 : ℝ)) (by norm_num)]⟩

private lemma zone1_linear_part_2nd (d1 d2 : ℝ) :
    (2 * d1 + (7 / 10 : ℝ) * d2) * d2 +
    ((7 / 10 : ℝ) * d1 + (19 / 5 : ℝ) * d2) * (-Real.cos ds * d1 - (3 / 2 : ℝ) * d2) ≤
    -(3 / 10 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by
  obtain ⟨hc1_lo, hc1_hi⟩ := cos_ds_bounds
  set c1 := Real.cos ds
  set M11 := (7 / 10 : ℝ) * c1
  set M12 := (19 / 10 : ℝ) * c1 - (19 / 40 : ℝ)
  have hM11 : (43 / 100 : ℝ) ≤ M11 := by simp only [M11]; linarith only [hc1_lo]
  have hM12 : |M12| ≤ (71 / 100 : ℝ) := by
    rw [abs_le]; simp only [M12]; constructor <;> linarith only [hc1_lo, hc1_hi]
  have hid : -((2 * d1 + (7 / 10 : ℝ) * d2) * d2 +
      ((7 / 10 : ℝ) * d1 + (19 / 5 : ℝ) * d2) * (-c1 * d1 - (3 / 2 : ℝ) * d2)) -
      (3 / 10 : ℝ) * (d1 ^ 2 + d2 ^ 2) =
      (M11 - 43 / 100) * d1 ^ 2 +
      2 * (M12 * (d1 * d2) + (71 / 100 : ℝ) * (|d1| * |d2|)) +
      (13 / 100 : ℝ) * (|d1| - (71 / 13 : ℝ) * |d2|) ^ 2 + (1069 / 1300 : ℝ) * |d2| ^ 2 := by
    have hs1 : |d1| ^ 2 = d1 ^ 2 := sq_abs d1
    have hs2 : |d2| ^ 2 = d2 ^ 2 := sq_abs d2
    simp only [M11, M12]
    linear_combination (13 / 100 : ℝ) * (hs1.symm) + (47 / 10 : ℝ) * (hs2.symm)
  have p1 : 0 ≤ (M11 - 43 / 100) * d1 ^ 2 := mul_nonneg (by linarith only [hM11]) (sq_nonneg _)
  have p2 : 0 ≤ M12 * (d1 * d2) + (71 / 100 : ℝ) * (|d1| * |d2|) := by
    have h1 : |M12 * (d1 * d2)| ≤ (71 / 100 : ℝ) * (|d1| * |d2|) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul hM12 (le_refl _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
    linarith only [(abs_le.mp h1).1]
  have hnn : 0 ≤ -((2 * d1 + (7 / 10 : ℝ) * d2) * d2 +
      ((7 / 10 : ℝ) * d1 + (19 / 5 : ℝ) * d2) * (-c1 * d1 - (3 / 2 : ℝ) * d2)) -
      (3 / 10 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by
    rw [hid]; positivity
  linarith only [hnn]

theorem zone1_local_decay_2nd {δ ω : ℝ}
    (hball : (δ - ds) ^ 2 + ω ^ 2 ≤ (1 / 50 : ℝ) ^ 2)
    (hne : δ ≠ ds ∨ ω ≠ 0) :
    vdotNum2 δ ω < 0 := by
  set d1 : ℝ := δ - ds
  set d2 : ℝ := ω
  have hd1_abs : |d1| ≤ 1 / 50 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg d2]
  have hd2_abs : |d2| ≤ 1 / 50 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg d1]
  obtain ⟨hc1_lo, hc1_hi⟩ := cos_ds_bounds
  set c1 : ℝ := Real.cos ds
  set e1 : ℝ := Real.sin (ds + d1) - Real.sin ds - c1 * d1
  have he1 : |e1| ≤ d1 ^ 2 / 2 := sin_taylor2_bound ds d1
  have hF2_eq : f2_2nd δ ω = -c1 * d1 - (3 / 2 : ℝ) * d2 - e1 := by
    have hδ : ds + d1 = δ := by simp [d1]
    simp only [e1, c1, d2]; rw [hδ]; unfold f2_2nd; ring
  have hL_ge : (9 / 10 : ℝ) ≤ denomL2 δ ω := by
    have h1 := abs_le.mp hd1_abs
    have h2 := abs_le.mp hd2_abs
    unfold denomL2; linarith only [h1.2, h2.2]
  have hr2_nn : 0 ≤ d1 ^ 2 + d2 ^ 2 := by positivity
  have hr2_pos : 0 < d1 ^ 2 + d2 ^ 2 := by
    rcases hne with h1 | h2
    · have : 0 < d1 ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
      linarith only [this, sq_nonneg d2]
    · have : 0 < d2 ^ 2 := sq_pos_of_ne_zero h2
      linarith only [this, sq_nonneg d1]
  have hlin : (2 * d1 + (7 / 10 : ℝ) * d2) * d2 +
      ((7 / 10 : ℝ) * d1 + (19 / 5 : ℝ) * d2) * (-c1 * d1 - (3 / 2 : ℝ) * d2) ≤
      -(3 / 10 : ℝ) * (d1 ^ 2 + d2 ^ 2) := zone1_linear_part_2nd d1 d2
  have hg2_abs : |(7 / 10 : ℝ) * d1 + (19 / 5 : ℝ) * d2| ≤ 9 / 100 := by
    have t := abs_add ((7 / 10 : ℝ) * d1) ((19 / 5 : ℝ) * d2)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 10),
        abs_of_pos (by norm_num : (0 : ℝ) < 19 / 5)] at t
    linarith only [t, hd1_abs, hd2_abs]
  have he1_r2 : |e1| ≤ (1 / 2 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by
    have : 0 ≤ d2 ^ 2 := sq_nonneg d2
    linarith only [he1, this]
  have hrem_term : -((7 / 10 : ℝ) * d1 + (19 / 5 : ℝ) * d2) * e1 ≤ (9 / 200 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by
    have hm : |((7 / 10 : ℝ) * d1 + (19 / 5 : ℝ) * d2) * e1| ≤ (9 / 100 : ℝ) * ((1 / 2 : ℝ) * (d1 ^ 2 + d2 ^ 2)) := by
      rw [abs_mul]; exact mul_le_mul hg2_abs he1_r2 (abs_nonneg _) (by norm_num)
    have h1 := (abs_le.mp hm).1
    have h2 : (9 / 100 : ℝ) * ((1 / 2 : ℝ) * (d1 ^ 2 + d2 ^ 2)) = (9 / 200 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by ring
    linarith only [h1, h2]
  have hgradNf : (2 * d1 + (7 / 10 : ℝ) * d2) * f1_2nd δ ω +
      ((7 / 10 : ℝ) * d1 + (19 / 5 : ℝ) * d2) * f2_2nd δ ω ≤ -(51 / 200 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by
    have hid : (2 * d1 + (7 / 10 : ℝ) * d2) * f1_2nd δ ω +
        ((7 / 10 : ℝ) * d1 + (19 / 5 : ℝ) * d2) * f2_2nd δ ω =
        ((2 * d1 + (7 / 10 : ℝ) * d2) * d2 +
         ((7 / 10 : ℝ) * d1 + (19 / 5 : ℝ) * d2) * (-c1 * d1 - (3 / 2 : ℝ) * d2)) +
        (-((7 / 10 : ℝ) * d1 + (19 / 5 : ℝ) * d2) * e1) := by
      rw [hF2_eq]; unfold f1_2nd; simp only [d2]; ring
    rw [hid]
    calc ((2 * d1 + (7 / 10 : ℝ) * d2) * d2 +
          ((7 / 10 : ℝ) * d1 + (19 / 5 : ℝ) * d2) * (-c1 * d1 - (3 / 2 : ℝ) * d2)) +
         (-((7 / 10 : ℝ) * d1 + (19 / 5 : ℝ) * d2) * e1)
        ≤ -(3 / 10 : ℝ) * (d1 ^ 2 + d2 ^ 2) + (9 / 200 : ℝ) * (d1 ^ 2 + d2 ^ 2) := add_le_add hlin hrem_term
      _ = -(51 / 200 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by ring
  have hL_term : denomL2 δ ω * ((2 * d1 + (7 / 10 : ℝ) * d2) * f1_2nd δ ω +
      ((7 / 10 : ℝ) * d1 + (19 / 5 : ℝ) * d2) * f2_2nd δ ω) ≤ -(459 / 2000 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by
    have hL_nn : 0 ≤ denomL2 δ ω := by linarith only [hL_ge]
    calc denomL2 δ ω * ((2 * d1 + (7 / 10 : ℝ) * d2) * f1_2nd δ ω +
            ((7 / 10 : ℝ) * d1 + (19 / 5 : ℝ) * d2) * f2_2nd δ ω)
        ≤ denomL2 δ ω * (-(51 / 200 : ℝ) * (d1 ^ 2 + d2 ^ 2)) :=
          mul_le_mul_of_nonneg_left hgradNf hL_nn
      _ = -((51 / 200 : ℝ) * (d1 ^ 2 + d2 ^ 2)) * denomL2 δ ω := by ring
      _ ≤ -((51 / 200 : ℝ) * (d1 ^ 2 + d2 ^ 2)) * (9 / 10 : ℝ) := by
          have hnn : 0 ≤ (51 / 200 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by positivity
          have hm := mul_le_mul_of_nonneg_left hL_ge hnn
          linarith only [hm]
      _ = -(459 / 2000 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by ring
  have hN_nn : 0 ≤ quadN2 δ ω := by
    have h : quadN2 δ ω = (d1 + (7 / 20 : ℝ) * d2) ^ 2 + (711 / 400 : ℝ) * d2 ^ 2 := by
      unfold quadN2; simp only [d1, d2]; ring
    rw [h]; positivity
  have hN_le : quadN2 δ ω ≤ (5 / 2 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by
    have h : (5 / 2 : ℝ) * (d1 ^ 2 + d2 ^ 2) - quadN2 δ ω =
        (3 / 2 : ℝ) * (d1 - (7 / 30 : ℝ) * d2) ^ 2 + (311 / 600 : ℝ) * d2 ^ 2 := by
      unfold quadN2; simp only [d1, d2]; ring
    have hnn : 0 ≤ (5 / 2 : ℝ) * (d1 ^ 2 + d2 ^ 2) - quadN2 δ ω := by rw [h]; positivity
    linarith only [hnn]
  have hwf_abs : |(31 / 10 : ℝ) * f1_2nd δ ω + (1 / 2 : ℝ) * f2_2nd δ ω| ≤ 3 / 50 := by
    have hid : (31 / 10 : ℝ) * f1_2nd δ ω + (1 / 2 : ℝ) * f2_2nd δ ω =
        (-(c1 / 2) * d1 + (47 / 20 : ℝ) * d2) - (1 / 2 : ℝ) * e1 := by
      rw [hF2_eq]; unfold f1_2nd; simp only [d2]; ring
    rw [hid]
    have t1 := abs_sub (-(c1 / 2) * d1 + (47 / 20 : ℝ) * d2) ((1 / 2 : ℝ) * e1)
    have t2 := abs_add (-(c1 / 2) * d1) ((47 / 20 : ℝ) * d2)
    have h_c1d1 : |-(c1 / 2) * d1| ≤ (1 / 2 : ℝ) * (1 / 50 : ℝ) := by
      rw [abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by linarith only [hc1_lo] : 0 < c1)]
      exact mul_le_mul (by linarith only [hc1_hi]) hd1_abs (abs_nonneg _) (by norm_num)
    have h_d2 : |(47 / 20 : ℝ) * d2| ≤ (47 / 20 : ℝ) * (1 / 50 : ℝ) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 47 / 20)]
      exact mul_le_mul_of_nonneg_left hd2_abs (by norm_num)
    have h_e1 : |(1 / 2 : ℝ) * e1| ≤ (1 / 4 : ℝ) * (1 / 50 : ℝ) ^ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2 : ℝ) * |e1| ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (d1 ^ 2 + d2 ^ 2)) := by gcongr
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 / 50 : ℝ) ^ 2) := by gcongr
        _ = (1 / 4 : ℝ) * (1 / 50 : ℝ) ^ 2 := by ring
    linarith only [t1, t2, h_c1d1, h_d2, h_e1]
  have hN_term : quadN2 δ ω * ((31 / 10 : ℝ) * f1_2nd δ ω + (1 / 2 : ℝ) * f2_2nd δ ω) ≤
      (3 / 20 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by
    have hm : |quadN2 δ ω * ((31 / 10 : ℝ) * f1_2nd δ ω + (1 / 2 : ℝ) * f2_2nd δ ω)| ≤
        ((5 / 2 : ℝ) * (d1 ^ 2 + d2 ^ 2)) * (3 / 50 : ℝ) := by
      rw [abs_mul, abs_of_nonneg hN_nn]
      exact mul_le_mul hN_le hwf_abs (abs_nonneg _) (by positivity)
    have h2 := (abs_le.mp hm).2
    have h3 : ((5 / 2 : ℝ) * (d1 ^ 2 + d2 ^ 2)) * (3 / 50 : ℝ) = (3 / 20 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by ring
    linarith only [h2, h3]
  calc vdotNum2 δ ω
      = denomL2 δ ω * ((2 * d1 + (7 / 10 : ℝ) * d2) * f1_2nd δ ω +
          ((7 / 10 : ℝ) * d1 + (19 / 5 : ℝ) * d2) * f2_2nd δ ω) +
        quadN2 δ ω * ((31 / 10 : ℝ) * f1_2nd δ ω + (1 / 2 : ℝ) * f2_2nd δ ω) := by
        unfold vdotNum2; simp only [d1, d2]
    _ ≤ -(459 / 2000 : ℝ) * (d1 ^ 2 + d2 ^ 2) + (3 / 20 : ℝ) * (d1 ^ 2 + d2 ^ 2) :=
        add_le_add hL_term hN_term
    _ = -(159 / 2000 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by ring
    _ < 0 := mul_neg_of_neg_of_pos (by norm_num) hr2_pos

/-! ### 5. Zone 2: Kernel-Verified Fixed-Point `Int` Interval Tree (`by decide`) -/

def fpPstar2 : FPInterval := fpSin ⟨900000, 900000⟩

def checkLeaf2 (I1 I2 : FPInterval) : Bool :=
  let d1 := fpSub I1 ⟨900000, 900000⟩
  let d2 := I2
  let dist2 := fpAdd (fpSq d1) (fpSq d2)
  if dist2.hi ≤ 400 then true
  else
    let N := fpAdd (fpAdd (fpSq d1) (fpMul ⟨700000, 700000⟩ (fpMul d1 d2)))
                   (fpMul ⟨1900000, 1900000⟩ (fpSq d2))
    let L := fpSub ⟨1000000, 1000000⟩
                   (fpAdd (fpMul ⟨3100000, 3100000⟩ d1) (fpMul ⟨500000, 500000⟩ d2))
    let sub := fpSub N (fpMul ⟨480000, 480000⟩ L)
    if 0 < sub.lo then true
    else
      let s1 := fpSin I1
      let F1 := I2
      let F2 := fpSub (fpSub fpPstar2 s1) (fpMul ⟨1500000, 1500000⟩ I2)
      let g1 := fpAdd (fpScale 2 d1) (fpMul ⟨700000, 700000⟩ d2)
      let g2 := fpAdd (fpMul ⟨700000, 700000⟩ d1) (fpMul ⟨3800000, 3800000⟩ d2)
      let gradNf := fpAdd (fpMul g1 F1) (fpMul g2 F2)
      let wf := fpAdd (fpMul ⟨3100000, 3100000⟩ F1) (fpMul ⟨500000, 500000⟩ F2)
      let vdot := fpAdd (fpMul L gradNf) (fpMul N wf)
      decide (vdot.hi < 0)

def checkTree2 : CertTree → FPInterval → FPInterval → Bool
  | .leaf, I1, I2 => checkLeaf2 I1 I2
  | .splitX mid l r, I1, I2 =>
      decide (I1.lo ≤ mid ∧ mid ≤ I1.hi) &&
      checkTree2 l ⟨I1.lo, mid⟩ I2 &&
      checkTree2 r ⟨mid, I1.hi⟩ I2
  | .splitY mid l r, I1, I2 =>
      decide (I2.lo ≤ mid ∧ mid ≤ I2.hi) &&
      checkTree2 l I1 ⟨I2.lo, mid⟩ &&
      checkTree2 r I1 ⟨mid, I2.hi⟩

lemma mem_const2 (k : Int) : (FPInterval.mk k k).mem ((k : ℝ) / SCALER) :=
  ⟨le_refl _, le_refl _⟩

lemma mem_fpPstar2 : fpPstar2.mem (Real.sin ds) := by
  have : ds = (900000 : Int) / SCALER := by norm_num [ds, SCALER, SCALE]
  rw [this]; exact mem_sin (mem_const2 900000) (by decide) (by decide)

lemma checkLeaf2_sound {I1 I2 : FPInterval}
    (h1_b : -1200000 ≤ I1.lo ∧ I1.hi ≤ 1200000)
    (hchk : checkLeaf2 I1 I2 = true) :
    ∀ δ ω : ℝ, I1.mem δ → I2.mem ω → inOmega2 δ ω → (δ ≠ ds ∨ ω ≠ 0) → vdotNum2 δ ω < 0 := by
  intro δ ω hδ hω hOm hne
  unfold checkLeaf2 at hchk
  set d1I := fpSub I1 ⟨900000, 900000⟩
  have hd1 : d1I.mem (δ - ds) := by
    have : ds = ((900000 : Int) : ℝ) / SCALER := by norm_num [ds, SCALER, SCALE]
    rw [this]; exact mem_sub hδ (mem_const2 900000)
  set dist2I := fpAdd (fpSq d1I) (fpSq I2)
  have hdist2 : dist2I.mem ((δ - ds) ^ 2 + ω ^ 2) := mem_add (mem_sq hd1) (mem_sq hω)
  by_cases hball : dist2I.hi ≤ 400
  · refine zone1_local_decay_2nd ?_ hne
    have hhi : (dist2I.hi : ℝ) / SCALER ≤ (400 : ℝ) / SCALER :=
      div_le_div_of_nonneg_right (by exact_mod_cast hball) (by norm_num [SCALER, SCALE])
    have hle := le_trans hdist2.2 hhi
    norm_num [SCALER, SCALE] at hle ⊢; linarith only [hle]
  · rw [if_neg hball] at hchk
    set NI := fpAdd (fpAdd (fpSq d1I) (fpMul ⟨700000, 700000⟩ (fpMul d1I I2)))
                    (fpMul ⟨1900000, 1900000⟩ (fpSq I2))
    set LI := fpSub ⟨1000000, 1000000⟩
                    (fpAdd (fpMul ⟨3100000, 3100000⟩ d1I) (fpMul ⟨500000, 500000⟩ I2))
    set subI := fpSub NI (fpMul ⟨480000, 480000⟩ LI)
    have hN : NI.mem (quadN2 δ ω) := by
      have h := mem_add (mem_add (mem_sq hd1) (mem_mul (mem_const2 700000) (mem_mul hd1 hω)))
                        (mem_mul (mem_const2 1900000) (mem_sq hω))
      convert h using 1; unfold quadN2; norm_num [SCALER, SCALE]; ring
    have hL : LI.mem (denomL2 δ ω) := by
      have h := mem_sub (mem_const2 1000000)
                        (mem_add (mem_mul (mem_const2 3100000) hd1) (mem_mul (mem_const2 500000) hω))
      convert h using 1; unfold denomL2; norm_num [SCALER, SCALE]; ring
    have hsub : subI.mem (quadN2 δ ω - c2_val * denomL2 δ ω) := by
      have h := mem_sub hN (mem_mul (mem_const2 480000) hL)
      convert h using 1; unfold c2_val; norm_num [SCALER, SCALE]
    by_cases hout : 0 < subI.lo
    · exfalso
      have hlo : (0 : ℝ) < (subI.lo : ℝ) / SCALER :=
        div_pos (Int.cast_pos.mpr hout) (by norm_num [SCALER, SCALE])
      have hsub1 : (subI.lo : ℝ) / SCALER ≤ quadN2 δ ω - c2_val * denomL2 δ ω := hsub.1
      unfold inOmega2 at hOm
      linarith only [hlo, hsub1, hOm]
    · rw [if_neg hout] at hchk
      rw [decide_eq_true_eq] at hchk
      set F2I := fpSub (fpSub fpPstar2 (fpSin I1)) (fpMul ⟨1500000, 1500000⟩ I2)
      set g1I := fpAdd (fpScale 2 d1I) (fpMul ⟨700000, 700000⟩ I2)
      set g2I := fpAdd (fpMul ⟨700000, 700000⟩ d1I) (fpMul ⟨3800000, 3800000⟩ I2)
      set gradI := fpAdd (fpMul g1I I2) (fpMul g2I F2I)
      set wfI := fpAdd (fpMul ⟨3100000, 3100000⟩ I2) (fpMul ⟨500000, 500000⟩ F2I)
      set vdotI := fpAdd (fpMul LI gradI) (fpMul NI wfI)
      have hs1 : (fpSin I1).mem (Real.sin δ) := mem_sin hδ h1_b.1 h1_b.2
      have hF2 : F2I.mem (f2_2nd δ ω) := by
        have h := mem_sub (mem_sub mem_fpPstar2 hs1) (mem_mul (mem_const2 1500000) hω)
        convert h using 1; unfold f2_2nd; norm_num [SCALER, SCALE]
      have hg1 : g1I.mem (2 * (δ - ds) + (7 / 10 : ℝ) * ω) := by
        have h := mem_add (mem_scale (k := 2) hd1) (mem_mul (mem_const2 700000) hω)
        convert h using 1; norm_num [SCALER, SCALE]
      have hg2 : g2I.mem ((7 / 10 : ℝ) * (δ - ds) + (19 / 5 : ℝ) * ω) := by
        have h := mem_add (mem_mul (mem_const2 700000) hd1) (mem_mul (mem_const2 3800000) hω)
        convert h using 1; norm_num [SCALER, SCALE]
      have hgrad : gradI.mem
          ((2 * (δ - ds) + (7 / 10 : ℝ) * ω) * f1_2nd δ ω +
           ((7 / 10 : ℝ) * (δ - ds) + (19 / 5 : ℝ) * ω) * f2_2nd δ ω) := by
        unfold f1_2nd; exact mem_add (mem_mul hg1 hω) (mem_mul hg2 hF2)
      have hwf : wfI.mem ((31 / 10 : ℝ) * f1_2nd δ ω + (1 / 2 : ℝ) * f2_2nd δ ω) := by
        have h := mem_add (mem_mul (mem_const2 3100000) hω) (mem_mul (mem_const2 500000) hF2)
        convert h using 1; unfold f1_2nd; norm_num [SCALER, SCALE]
      have hvdot : vdotI.mem (vdotNum2 δ ω) := mem_add (mem_mul hL hgrad) (mem_mul hN hwf)
      have hhi : (vdotI.hi : ℝ) / SCALER < 0 :=
        div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hchk) (by norm_num [SCALER, SCALE])
      exact lt_of_le_of_lt hvdot.2 hhi

theorem checkTree2_sound (t : CertTree) (I1 I2 : FPInterval)
    (h1_b : -1200000 ≤ I1.lo ∧ I1.hi ≤ 1200000)
    (hchk : checkTree2 t I1 I2 = true) :
    ∀ δ ω : ℝ, I1.mem δ → I2.mem ω → inOmega2 δ ω → (δ ≠ ds ∨ ω ≠ 0) → vdotNum2 δ ω < 0 := by
  induction t generalizing I1 I2 with
  | leaf => exact checkLeaf2_sound h1_b hchk
  | splitX mid l r ihl ihr =>
    unfold checkTree2 at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨hlo, hhi⟩, hl⟩, hr⟩ := hchk
    intro δ ω hδ hω hOm hne
    rcases le_total δ ((mid : ℝ) / SCALER) with hle | hge
    · exact ihl ⟨I1.lo, mid⟩ I2 ⟨h1_b.1, le_trans hhi h1_b.2⟩ hl δ ω ⟨hδ.1, hle⟩ hω hOm hne
    · exact ihr ⟨mid, I1.hi⟩ I2 ⟨le_trans h1_b.1 hlo, h1_b.2⟩ hr δ ω ⟨hge, hδ.2⟩ hω hOm hne
  | splitY mid l r ihl ihr =>
    unfold checkTree2 at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨hlo, hhi⟩, hl⟩, hr⟩ := hchk
    intro δ ω hδ hω hOm hne
    rcases le_total ω ((mid : ℝ) / SCALER) with hle | hge
    · exact ihl I1 ⟨I2.lo, mid⟩ h1_b hl δ ω hδ ⟨hω.1, hle⟩ hOm hne
    · exact ihr I1 ⟨mid, I2.hi⟩ h1_b hr δ ω hδ ⟨hge, hω.2⟩ hOm hne

private lemma checkTree2_splitX_eq {mid : Int} {l r : CertTree} {I1 I2 : FPInterval}
    (hm : I1.lo ≤ mid ∧ mid ≤ I1.hi)
    (hl : checkTree2 l ⟨I1.lo, mid⟩ I2 = true)
    (hr : checkTree2 r ⟨mid, I1.hi⟩ I2 = true) :
    checkTree2 (.splitX mid l r) I1 I2 = true := by
  simp [checkTree2, hm, hl, hr]

private lemma checkTree2_splitY_eq {mid : Int} {l r : CertTree} {I1 I2 : FPInterval}
    (hm : I2.lo ≤ mid ∧ mid ≤ I2.hi)
    (hl : checkTree2 l I1 ⟨I2.lo, mid⟩ = true)
    (hr : checkTree2 r I1 ⟨mid, I2.hi⟩ = true) :
    checkTree2 (.splitY mid l r) I1 I2 = true := by
  simp [checkTree2, hm, hl, hr]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_0_ok :
    checkTree2 certChunk2_0 ⟨-1200000, 0⟩ ⟨-1200000, 0⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_1_ok :
    checkTree2 certChunk2_1 ⟨-1200000, -900000⟩ ⟨0, 600000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_2_ok :
    checkTree2 certChunk2_2 ⟨-900000, -600000⟩ ⟨0, 300000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_3_ok :
    checkTree2 certChunk2_3 ⟨-900000, -750000⟩ ⟨300000, 450000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_4_ok :
    checkTree2 certChunk2_4 ⟨-900000, -825000⟩ ⟨450000, 600000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_5_ok :
    checkTree2 certChunk2_5 ⟨-825000, -750000⟩ ⟨450000, 600000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_6_ok :
    checkTree2 certChunk2_6 ⟨-750000, -600000⟩ ⟨300000, 450000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_7_ok :
    checkTree2 certChunk2_7 ⟨-750000, -675000⟩ ⟨450000, 600000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_8_ok :
    checkTree2 certChunk2_8 ⟨-675000, -600000⟩ ⟨450000, 600000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_9_ok :
    checkTree2 certChunk2_9 ⟨-1200000, -900000⟩ ⟨600000, 1200000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_10_ok :
    checkTree2 certChunk2_10 ⟨-900000, -750000⟩ ⟨600000, 900000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_11_ok :
    checkTree2 certChunk2_11 ⟨-750000, -600000⟩ ⟨600000, 900000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_12_ok :
    checkTree2 certChunk2_12 ⟨-900000, -600000⟩ ⟨900000, 1200000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_13_ok :
    checkTree2 certChunk2_13 ⟨-600000, -300000⟩ ⟨0, 300000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_14_ok :
    checkTree2 certChunk2_14 ⟨-600000, -450000⟩ ⟨300000, 450000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_15_ok :
    checkTree2 certChunk2_15 ⟨-600000, -525000⟩ ⟨450000, 600000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_16_ok :
    checkTree2 certChunk2_16 ⟨-525000, -450000⟩ ⟨450000, 600000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_17_ok :
    checkTree2 certChunk2_17 ⟨-450000, -375000⟩ ⟨300000, 450000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_18_ok :
    checkTree2 certChunk2_18 ⟨-375000, -300000⟩ ⟨300000, 450000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_19_ok :
    checkTree2 certChunk2_19 ⟨-450000, -375000⟩ ⟨450000, 600000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_20_ok :
    checkTree2 certChunk2_20 ⟨-375000, -300000⟩ ⟨450000, 600000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_21_ok :
    checkTree2 certChunk2_21 ⟨-300000, 0⟩ ⟨0, 300000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_22_ok :
    checkTree2 certChunk2_22 ⟨-300000, -225000⟩ ⟨300000, 450000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_23_ok :
    checkTree2 certChunk2_23 ⟨-225000, -150000⟩ ⟨300000, 450000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_24_ok :
    checkTree2 certChunk2_24 ⟨-300000, -150000⟩ ⟨450000, 600000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_25_ok :
    checkTree2 certChunk2_25 ⟨-150000, 0⟩ ⟨300000, 600000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_26_ok :
    checkTree2 certChunk2_26 ⟨-600000, 0⟩ ⟨600000, 1200000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_27_ok :
    checkTree2 certChunk2_27 ⟨0, 600000⟩ ⟨-1200000, 0⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_28_ok :
    checkTree2 certChunk2_28 ⟨600000, 1200000⟩ ⟨-1200000, -600000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_29_ok :
    checkTree2 certChunk2_29 ⟨600000, 900000⟩ ⟨-600000, 0⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_30_ok :
    checkTree2 certChunk2_30 ⟨900000, 1200000⟩ ⟨-600000, 0⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_31_ok :
    checkTree2 certChunk2_31 ⟨0, 150000⟩ ⟨0, 300000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_32_ok :
    checkTree2 certChunk2_32 ⟨150000, 300000⟩ ⟨0, 300000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_33_ok :
    checkTree2 certChunk2_33 ⟨0, 300000⟩ ⟨300000, 600000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_34_ok :
    checkTree2 certChunk2_34 ⟨300000, 600000⟩ ⟨0, 300000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_35_ok :
    checkTree2 certChunk2_35 ⟨300000, 600000⟩ ⟨300000, 600000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_36_ok :
    checkTree2 certChunk2_36 ⟨0, 600000⟩ ⟨600000, 1200000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_37_ok :
    checkTree2 certChunk2_37 ⟨600000, 750000⟩ ⟨0, 300000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_38_ok :
    checkTree2 certChunk2_38 ⟨750000, 900000⟩ ⟨0, 300000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_39_ok :
    checkTree2 certChunk2_39 ⟨600000, 900000⟩ ⟨300000, 600000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_40_ok :
    checkTree2 certChunk2_40 ⟨900000, 1050000⟩ ⟨0, 300000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_41_ok :
    checkTree2 certChunk2_41 ⟨1050000, 1125000⟩ ⟨0, 150000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_42_ok :
    checkTree2 certChunk2_42 ⟨1125000, 1200000⟩ ⟨0, 150000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_43_ok :
    checkTree2 certChunk2_43 ⟨1050000, 1200000⟩ ⟨150000, 300000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_44_ok :
    checkTree2 certChunk2_44 ⟨900000, 1200000⟩ ⟨300000, 600000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem chunk2_45_ok :
    checkTree2 certChunk2_45 ⟨600000, 1200000⟩ ⟨600000, 1200000⟩ = true := by decide

/-- Pure kernel verification of the 3675-leaf fixed-point `Int` proof tree (chunked, no `native_decide`). -/
theorem certTree2nd_verified :
    checkTree2 certTree2nd ⟨-1200000, 1200000⟩ ⟨-1200000, 1200000⟩ = true :=
  (checkTree2_splitX_eq (by decide) (checkTree2_splitY_eq (by decide) chunk2_0_ok (checkTree2_splitX_eq (by decide) (checkTree2_splitY_eq (by decide) (checkTree2_splitX_eq (by decide) chunk2_1_ok (checkTree2_splitY_eq (by decide) chunk2_2_ok (checkTree2_splitX_eq (by decide) (checkTree2_splitY_eq (by decide) chunk2_3_ok (checkTree2_splitX_eq (by decide) chunk2_4_ok chunk2_5_ok)) (checkTree2_splitY_eq (by decide) chunk2_6_ok (checkTree2_splitX_eq (by decide) chunk2_7_ok chunk2_8_ok))))) (checkTree2_splitX_eq (by decide) chunk2_9_ok (checkTree2_splitY_eq (by decide) (checkTree2_splitX_eq (by decide) chunk2_10_ok chunk2_11_ok) chunk2_12_ok))) (checkTree2_splitY_eq (by decide) (checkTree2_splitX_eq (by decide) (checkTree2_splitY_eq (by decide) chunk2_13_ok (checkTree2_splitX_eq (by decide) (checkTree2_splitY_eq (by decide) chunk2_14_ok (checkTree2_splitX_eq (by decide) chunk2_15_ok chunk2_16_ok)) (checkTree2_splitY_eq (by decide) (checkTree2_splitX_eq (by decide) chunk2_17_ok chunk2_18_ok) (checkTree2_splitX_eq (by decide) chunk2_19_ok chunk2_20_ok)))) (checkTree2_splitY_eq (by decide) chunk2_21_ok (checkTree2_splitX_eq (by decide) (checkTree2_splitY_eq (by decide) (checkTree2_splitX_eq (by decide) chunk2_22_ok chunk2_23_ok) chunk2_24_ok) chunk2_25_ok))) chunk2_26_ok))) (checkTree2_splitY_eq (by decide) (checkTree2_splitX_eq (by decide) chunk2_27_ok (checkTree2_splitY_eq (by decide) chunk2_28_ok (checkTree2_splitX_eq (by decide) chunk2_29_ok chunk2_30_ok))) (checkTree2_splitX_eq (by decide) (checkTree2_splitY_eq (by decide) (checkTree2_splitX_eq (by decide) (checkTree2_splitY_eq (by decide) (checkTree2_splitX_eq (by decide) chunk2_31_ok chunk2_32_ok) chunk2_33_ok) (checkTree2_splitY_eq (by decide) chunk2_34_ok chunk2_35_ok)) chunk2_36_ok) (checkTree2_splitY_eq (by decide) (checkTree2_splitX_eq (by decide) (checkTree2_splitY_eq (by decide) (checkTree2_splitX_eq (by decide) chunk2_37_ok chunk2_38_ok) chunk2_39_ok) (checkTree2_splitY_eq (by decide) (checkTree2_splitX_eq (by decide) chunk2_40_ok (checkTree2_splitY_eq (by decide) (checkTree2_splitX_eq (by decide) chunk2_41_ok chunk2_42_ok) chunk2_43_ok)) chunk2_44_ok)) chunk2_45_ok))))

theorem lie_deriv_neg_2nd {δ ω : ℝ} (h : inOmega2 δ ω) (hne : δ ≠ ds ∨ ω ≠ 0) :
    vdotNum2 δ ω < 0 := by
  have hSafe := omega2_subset_safe h
  have hδ : (FPInterval.mk (-1200000) 1200000).mem δ := by
    unfold FPInterval.mem; norm_num [SCALER, SCALE]
    have := abs_le.mp hSafe.1; unfold gmax2 at this; exact this
  have hω : (FPInterval.mk (-1200000) 1200000).mem ω := by
    unfold FPInterval.mem; norm_num [SCALER, SCALE]
    have := abs_le.mp hSafe.2; unfold gmax2 at this; exact this
  exact checkTree2_sound certTree2nd ⟨-1200000, 1200000⟩ ⟨-1200000, 1200000⟩
    ⟨le_refl _, le_refl _⟩ certTree2nd_verified δ ω hδ hω h hne

/-! ### 6. Final Packaged Certified Second-Order Virtual-Inertia Envelope -/

noncomputable def certified_2nd_order_envelope : CertifiedSecondOrder where
  V := V2
  dVd1 := dV2d1
  dVd2 := dV2d2
  c := c2_val
  hc := by norm_num [c2_val]
  inOmega := inOmega2
  h_eq_in := eq_in_omega2
  h_eq_zero := V2_eq_zero
  h_pos := fun _ _ h hne => V2_pos_on_omega h hne
  h_sublevel := fun δ ω h => by
    unfold V2
    have hL : (0 : ℝ) < denomL2 δ ω := by have := omega2_denom_ge h; linarith only [this]
    exact (div_le_iff₀ hL).mpr h
  h_safe := fun _ _ h => omega2_subset_safe h
  h_dVd1 := fun _ _ h => hasDerivAt_V2_d h
  h_dVd2 := fun _ _ h => hasDerivAt_V2_w h
  h_lie_neg := fun δ ω h hne => by
    rw [lie2_eq_vdotNum_div]
    have hL : (0 : ℝ) < denomL2 δ ω := by have := omega2_denom_ge h; linarith only [this]
    exact div_neg_of_neg_of_pos (lie_deriv_neg_2nd h hne) (sq_pos_of_pos hL)


/-- `Ω₂` is exactly the sublevel set `{V2 ≤ c}` on the half-plane where the
    denominator `L₂` is positive. -/
theorem omega2_iff_sublevel (δ ω : ℝ) :
    inOmega2 δ ω ↔ 0 < denomL2 δ ω ∧ V2 δ ω ≤ c2_val := by
  constructor
  · intro h
    have hL : (0 : ℝ) < denomL2 δ ω := by have := omega2_denom_ge h; linarith only [this]
    exact ⟨hL, by unfold V2; exact (div_le_iff₀ hL).mpr h⟩
  · rintro ⟨hL, hV⟩
    unfold V2 at hV
    exact (div_le_iff₀ hL).mp hV

#print axioms omega2_iff_sublevel

#print axioms certified_2nd_order_envelope
#print axioms symmetrized_obstruction_2nd

end DroopMicrogrid.SecondOrder

/-- Scratch demo only: a deliberately false lemma that nothing depends on. -/
theorem ci_gate_demo : (1 : Nat) = 2 := rfl
