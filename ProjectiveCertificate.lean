import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Spec
import SinBounds
import CertTree

/-!
# Complete Zero-`sorry` Lean 4 Proof: Projective Rational Lyapunov Certificate

Benchmark instance (3-bus cyclic droop-controlled microgrid):
  `B01 = B12 = B20 = 1`, `D0 = D1 = D2 = 1`,
  `u* = (9/10, 1/5)`, `γ_max = 6/5 = 1.2 rad`.

Certificate:
  `V(u) = (Δuᵀ Q Δu) / (1 - wᵀ Δu)`
with exact rational parameters:
  `Q = [[3/4, -7/20], [-7/20, 3/2]]`, `w = (3, -1/10)`, `c = 19/50 = 0.38`.

**ZERO `sorry`s, ZERO `native_decide`, ZERO custom axioms.**
-/

namespace DroopMicrogrid.Benchmark3Bus

open DroopMicrogrid DroopMicrogrid.SinBounds

noncomputable def u1s : ℝ := 9 / 10
noncomputable def u2s : ℝ := 1 / 5
noncomputable def gmax : ℝ := 6 / 5
noncomputable def c_val : ℝ := 19 / 50

noncomputable def benchmarkParams : Ring3Params where
  B01 := 1
  B12 := 1
  B20 := 1
  D0 := 1
  D1 := 1
  D2 := 1
  u1_eq := u1s
  u2_eq := u2s
  gamma_max := gmax
  hB01 := by norm_num
  hB12 := by norm_num
  hB20 := by norm_num
  hD0 := by norm_num
  hD1 := by norm_num
  hD2 := by norm_num
  hgamma := ⟨by norm_num [gmax], by have := Real.pi_gt_three; norm_num [gmax]; linarith⟩

noncomputable def quadN (u1 u2 : ℝ) : ℝ :=
  (3 / 4 : ℝ) * (u1 - u1s) ^ 2 - (7 / 10 : ℝ) * (u1 - u1s) * (u2 - u2s) +
  (3 / 2 : ℝ) * (u2 - u2s) ^ 2

noncomputable def denomL (u1 u2 : ℝ) : ℝ :=
  1 - 3 * (u1 - u1s) + (1 / 10 : ℝ) * (u2 - u2s)

noncomputable def V_proj (u1 u2 : ℝ) : ℝ :=
  quadN u1 u2 / denomL u1 u2

def inOmega (u1 u2 : ℝ) : Prop :=
  quadN u1 u2 ≤ c_val * denomL u1 u2

noncomputable def marginE (u1 u2 : ℝ) : ℝ :=
  c_val * denomL u1 u2 - quadN u1 u2

lemma marginE_nonneg {u1 u2 : ℝ} (h : inOmega u1 u2) : 0 ≤ marginE u1 u2 := by
  unfold marginE inOmega at *; linarith

/-! ### 1. Equilibrium Value & Strict Positivity -/

theorem eq_in_omega : inOmega u1s u2s := by
  unfold inOmega quadN denomL u1s u2s c_val; norm_num

theorem V_eq_zero : V_proj u1s u2s = 0 := by
  unfold V_proj quadN denomL u1s u2s; norm_num

theorem quad_pos {u1 u2 : ℝ} (hne : u1 ≠ u1s ∨ u2 ≠ u2s) : 0 < quadN u1 u2 := by
  have h : quadN u1 u2 =
      (3 / 4 : ℝ) * ((u1 - u1s) - (7 / 15 : ℝ) * (u2 - u2s)) ^ 2 +
      (401 / 300 : ℝ) * (u2 - u2s) ^ 2 := by
    unfold quadN; ring
  rw [h]
  have p1 : 0 ≤ (3 / 4 : ℝ) * ((u1 - u1s) - (7 / 15 : ℝ) * (u2 - u2s)) ^ 2 := by positivity
  rcases hne with h1 | h2
  · by_cases hu2 : u2 = u2s
    · subst hu2
      have hsq : 0 < (u1 - u1s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
      have p : 0 < (3 / 4 : ℝ) * (u1 - u1s) ^ 2 := by positivity
      simp only [sub_self, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      exact p
    · have hsq : 0 < (u2 - u2s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hu2)
      have p2 : 0 < (401 / 300 : ℝ) * (u2 - u2s) ^ 2 := by positivity
      linarith
  · have hsq : 0 < (u2 - u2s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h2)
    have p2 : 0 < (401 / 300 : ℝ) * (u2 - u2s) ^ 2 := by positivity
    linarith

/-! ### 2. Exact S-Lemma SOS Proof of Edge-Angle Safety (`Ω_c ⊆ S`) -/

lemma omega_u1_le_g {u1 u2 : ℝ} (h : inOmega u1 u2) : u1 ≤ gmax := by
  have hE : 0 ≤ marginE u1 u2 := marginE_nonneg h
  have hSOS : gmax - u1 - (33 / 50 : ℝ) * marginE u1 u2 =
      (99 / 200 : ℝ) * (u1 - (7 / 15 : ℝ) * u2 - 5231 / 4950) ^ 2 +
      (4411 / 5000 : ℝ) * (u2 - 37013 / 132330) ^ 2 +
      (27862883 / 2205500000 : ℝ) := by
    unfold marginE quadN denomL gmax u1s u2s c_val; ring
  have pE : 0 ≤ (33 / 50 : ℝ) * marginE u1 u2 := by positivity
  have hpos : 0 ≤ gmax - u1 - (33 / 50 : ℝ) * marginE u1 u2 := by rw [hSOS]; positivity
  linarith only [hpos, pE]

lemma omega_u1_ge_neg_g {u1 u2 : ℝ} (h : inOmega u1 u2) : -gmax ≤ u1 := by
  have hE : 0 ≤ marginE u1 u2 := marginE_nonneg h
  have hSOS : gmax + u1 - (33 / 50 : ℝ) * marginE u1 u2 =
      (99 / 200 : ℝ) * (u1 - (7 / 15 : ℝ) * u2 + 4769 / 4950) ^ 2 +
      (4411 / 5000 : ℝ) * (u2 + 32987 / 132330) ^ 2 +
      (265022883 / 2205500000 : ℝ) := by
    unfold marginE quadN denomL gmax u1s u2s c_val; ring
  have pE : 0 ≤ (33 / 50 : ℝ) * marginE u1 u2 := by positivity
  have hpos : 0 ≤ gmax + u1 - (33 / 50 : ℝ) * marginE u1 u2 := by rw [hSOS]; positivity
  linarith only [hpos, pE]

lemma omega_u2_le_g {u1 u2 : ℝ} (h : inOmega u1 u2) : u2 ≤ gmax := by
  have hE : 0 ≤ marginE u1 u2 := marginE_nonneg h
  have hSOS : gmax - u2 - (7 / 15 : ℝ) * marginE u1 u2 =
      (7 / 20 : ℝ) * (u1 - (7 / 15 : ℝ) * u2 - 7 / 150) ^ 2 +
      (2807 / 4500 : ℝ) * (u2 - 22927 / 28070) ^ 2 +
      (161351009 / 421050000 : ℝ) := by
    unfold marginE quadN denomL gmax u1s u2s c_val; ring
  have pE : 0 ≤ (7 / 15 : ℝ) * marginE u1 u2 := by positivity
  have hpos : 0 ≤ gmax - u2 - (7 / 15 : ℝ) * marginE u1 u2 := by rw [hSOS]; positivity
  linarith only [hpos, pE]

lemma omega_u2_ge_neg_g {u1 u2 : ℝ} (h : inOmega u1 u2) : -gmax ≤ u2 := by
  have hE : 0 ≤ marginE u1 u2 := marginE_nonneg h
  have hSOS : gmax + u2 - (7 / 15 : ℝ) * marginE u1 u2 =
      (7 / 20 : ℝ) * (u1 - (7 / 15 : ℝ) * u2 - 7 / 150) ^ 2 +
      (2807 / 4500 : ℝ) * (u2 + 22073 / 28070) ^ 2 +
      (174161009 / 421050000 : ℝ) := by
    unfold marginE quadN denomL gmax u1s u2s c_val; ring
  have pE : 0 ≤ (7 / 15 : ℝ) * marginE u1 u2 := by positivity
  have hpos : 0 ≤ gmax + u2 - (7 / 15 : ℝ) * marginE u1 u2 := by rw [hSOS]; positivity
  linarith only [hpos, pE]

lemma omega_diff_le_g {u1 u2 : ℝ} (h : inOmega u1 u2) : u1 - u2 ≤ gmax := by
  have hE : 0 ≤ marginE u1 u2 := marginE_nonneg h
  have hSOS : gmax - (u1 - u2) - (53 / 79 : ℝ) * marginE u1 u2 =
      (159 / 316 : ℝ) * (u1 - (7 / 15 : ℝ) * u2 - 2757 / 2650) ^ 2 +
      (21253 / 23700 : ℝ) * (u2 + 59967 / 212530) ^ 2 +
      (152902969 / 16789870000 : ℝ) := by
    unfold marginE quadN denomL gmax u1s u2s c_val; ring
  have pE : 0 ≤ (53 / 79 : ℝ) * marginE u1 u2 := by positivity
  have hpos : 0 ≤ gmax - (u1 - u2) - (53 / 79 : ℝ) * marginE u1 u2 := by rw [hSOS]; positivity
  linarith only [hpos, pE]

lemma omega_diff_ge_neg_g {u1 u2 : ℝ} (h : inOmega u1 u2) : -gmax ≤ u1 - u2 := by
  have hE : 0 ≤ marginE u1 u2 := marginE_nonneg h
  have hSOS : gmax + (u1 - u2) - (53 / 79 : ℝ) * marginE u1 u2 =
      (159 / 316 : ℝ) * (u1 - (7 / 15 : ℝ) * u2 + 7529 / 7950) ^ 2 +
      (21253 / 23700 : ℝ) * (u2 - 66433 / 212530) ^ 2 +
      (1447523369 / 16789870000 : ℝ) := by
    unfold marginE quadN denomL gmax u1s u2s c_val; ring
  have pE : 0 ≤ (53 / 79 : ℝ) * marginE u1 u2 := by positivity
  have hpos : 0 ≤ gmax + (u1 - u2) - (53 / 79 : ℝ) * marginE u1 u2 := by rw [hSOS]; positivity
  linarith only [hpos, pE]

theorem omega_subset_safe {u1 u2 : ℝ} (h : inOmega u1 u2) :
    inSafePolytope benchmarkParams u1 u2 := by
  unfold inSafePolytope benchmarkParams; dsimp
  exact ⟨abs_le.mpr ⟨omega_u1_ge_neg_g h, omega_u1_le_g h⟩,
         abs_le.mpr ⟨omega_u2_ge_neg_g h, omega_u2_le_g h⟩,
         abs_le.mpr ⟨omega_diff_ge_neg_g h, omega_diff_le_g h⟩⟩

theorem denom_pos_on_safe {u1 u2 : ℝ} (hs : inSafePolytope benchmarkParams u1 u2) :
    (2 / 25 : ℝ) ≤ denomL u1 u2 := by
  unfold inSafePolytope benchmarkParams at hs; dsimp at hs
  have ⟨_, hu1_hi⟩ := abs_le.mp hs.1
  have ⟨_, hdiff_hi⟩ := abs_le.mp hs.2.2
  unfold denomL gmax u1s u2s at *
  linarith

theorem V_pos_on_omega {u1 u2 : ℝ} (h : inOmega u1 u2) (hne : u1 ≠ u1s ∨ u2 ≠ u2s) :
    0 < V_proj u1 u2 := by
  have hL : (0 : ℝ) < denomL u1 u2 := by
    have := denom_pos_on_safe (omega_subset_safe h); linarith
  exact div_pos (quad_pos hne) hL

/-! ### 3. Symmetrized-Polytope Inclusion (benchmark case of the quadratic obstruction)

This is only the box inclusion for this benchmark. The general ellipsoid
ceiling (paper Theorem 3.1 / Corollary 3.2) is a paper proof, not Lean. -/

theorem symmetrized_obstruction {u1 u2 : ℝ}
    (h_fwd : inSafePolytope benchmarkParams u1 u2)
    (h_ref : inSafePolytope benchmarkParams (2 * u1s - u1) (2 * u2s - u2)) :
    (3 / 5 : ℝ) ≤ u1 ∧ u1 ≤ (6 / 5 : ℝ) ∧
    (1 / 5 : ℝ) ≤ u1 - u2 ∧ u1 - u2 ≤ (6 / 5 : ℝ) := by
  unfold inSafePolytope benchmarkParams at h_fwd h_ref; dsimp at h_fwd h_ref
  have ⟨_, h1_hi⟩ := abs_le.mp h_fwd.1
  have ⟨_, h12_hi⟩ := abs_le.mp h_fwd.2.2
  have ⟨_, r1_hi⟩ := abs_le.mp h_ref.1
  have ⟨_, r12_hi⟩ := abs_le.mp h_ref.2.2
  unfold u1s u2s gmax at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### 4. Lie Derivative Numerator & Exact Partial Derivatives -/

noncomputable def dVdu1 (u1 u2 : ℝ) : ℝ :=
  (denomL u1 u2 * ((3 / 2 : ℝ) * (u1 - u1s) - (7 / 10 : ℝ) * (u2 - u2s)) +
   3 * quadN u1 u2) / (denomL u1 u2) ^ 2

noncomputable def dVdu2 (u1 u2 : ℝ) : ℝ :=
  (denomL u1 u2 * (-(7 / 10 : ℝ) * (u1 - u1s) + 3 * (u2 - u2s)) -
   (1 / 10 : ℝ) * quadN u1 u2) / (denomL u1 u2) ^ 2


lemma hasDerivAt_V_u1 {u1 u2 : ℝ} (h : inOmega u1 u2) :
    HasDerivAt (fun x => V_proj x u2) (dVdu1 u1 u2) u1 := by
  have hL : denomL u1 u2 ≠ 0 := by
    have := denom_pos_on_safe (omega_subset_safe h); linarith
  have hN : HasDerivAt (fun x => quadN x u2)
      ((3 / 2 : ℝ) * (u1 - u1s) - (7 / 10 : ℝ) * (u2 - u2s)) u1 := by
    unfold quadN
    have h1 : HasDerivAt (fun x => (3 / 4 : ℝ) * (x - u1s) ^ 2)
        ((3 / 4 : ℝ) * (2 * (u1 - u1s) ^ 1 * 1)) u1 :=
      (((hasDerivAt_id u1).sub_const u1s).pow 2).const_mul (3 / 4 : ℝ)
    have h2 : HasDerivAt (fun x => (7 / 10 : ℝ) * (x - u1s) * (u2 - u2s))
        (((7 / 10 : ℝ) * 1) * (u2 - u2s)) u1 :=
      ((((hasDerivAt_id u1).sub_const u1s).const_mul (7 / 10 : ℝ)).mul_const (u2 - u2s))
    have h3 : HasDerivAt (fun _ : ℝ => (3 / 2 : ℝ) * (u2 - u2s) ^ 2) 0 u1 :=
      hasDerivAt_const u1 _
    convert (h1.sub h2).add h3 using 1; ring
  have hD : HasDerivAt (fun x => denomL x u2) (-3 : ℝ) u1 := by
    unfold denomL
    have h1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 u1 := hasDerivAt_const u1 _
    have h2 : HasDerivAt (fun x => (3 : ℝ) * (x - u1s)) ((3 : ℝ) * 1) u1 :=
      ((hasDerivAt_id u1).sub_const u1s).const_mul (3 : ℝ)
    have h3 : HasDerivAt (fun _ : ℝ => (1 / 10 : ℝ) * (u2 - u2s)) 0 u1 :=
      hasDerivAt_const u1 _
    convert (h1.sub h2).add h3 using 1; ring
  unfold V_proj dVdu1
  convert hN.div hD hL using 1; ring

lemma hasDerivAt_V_u2 {u1 u2 : ℝ} (h : inOmega u1 u2) :
    HasDerivAt (fun y => V_proj u1 y) (dVdu2 u1 u2) u2 := by
  have hL : denomL u1 u2 ≠ 0 := by
    have := denom_pos_on_safe (omega_subset_safe h); linarith
  have hN : HasDerivAt (fun y => quadN u1 y)
      (-(7 / 10 : ℝ) * (u1 - u1s) + 3 * (u2 - u2s)) u2 := by
    unfold quadN
    have h1 : HasDerivAt (fun _ : ℝ => (3 / 4 : ℝ) * (u1 - u1s) ^ 2) 0 u2 :=
      hasDerivAt_const u2 _
    have h2 : HasDerivAt (fun y => (7 / 10 : ℝ) * (u1 - u1s) * (y - u2s))
        ((7 / 10 : ℝ) * (u1 - u1s) * 1) u2 :=
      ((hasDerivAt_id u2).sub_const u2s).const_mul ((7 / 10 : ℝ) * (u1 - u1s))
    have h3 : HasDerivAt (fun y => (3 / 2 : ℝ) * (y - u2s) ^ 2)
        ((3 / 2 : ℝ) * (2 * (u2 - u2s) ^ 1 * 1)) u2 :=
      (((hasDerivAt_id u2).sub_const u2s).pow 2).const_mul (3 / 2 : ℝ)
    convert (h1.sub h2).add h3 using 1; ring
  have hD : HasDerivAt (fun y => denomL u1 y) (1 / 10 : ℝ) u2 := by
    unfold denomL
    have h1 : HasDerivAt (fun _ : ℝ => (1 : ℝ) - 3 * (u1 - u1s)) 0 u2 :=
      hasDerivAt_const u2 _
    have h2 : HasDerivAt (fun y => (1 / 10 : ℝ) * (y - u2s)) ((1 / 10 : ℝ) * 1) u2 :=
      ((hasDerivAt_id u2).sub_const u2s).const_mul (1 / 10 : ℝ)
    convert h1.add h2 using 1; ring
  unfold V_proj dVdu2
  convert hN.div hD hL using 1; ring

noncomputable def vdotNum (u1 u2 : ℝ) : ℝ :=
  let F1 := f1 benchmarkParams u1 u2
  let F2 := f2 benchmarkParams u1 u2
  let d1 := u1 - u1s
  let d2 := u2 - u2s
  let gradN_f := ((3 / 2 : ℝ) * d1 - (7 / 10 : ℝ) * d2) * F1 +
                 (-(7 / 10 : ℝ) * d1 + 3 * d2) * F2
  let wf := 3 * F1 - (1 / 10 : ℝ) * F2
  denomL u1 u2 * gradN_f + quadN u1 u2 * wf

lemma lie_eq_vdotNum_div (u1 u2 : ℝ) :
    dVdu1 u1 u2 * f1 benchmarkParams u1 u2 + dVdu2 u1 u2 * f2 benchmarkParams u1 u2 =
    vdotNum u1 u2 / (denomL u1 u2) ^ 2 := by
  unfold dVdu1 dVdu2 vdotNum; ring

/-! ### 5. Zone 1: Analytic Taylor-Lagrange Proof on `d1² + d2² ≤ (1/100)²` -/

private lemma cos_eq_bounds :
    ((764 / 1000 : ℝ) ≤ Real.cos (u1s - u2s) ∧ Real.cos (u1s - u2s) ≤ (766 / 1000 : ℝ)) ∧
    ((621 / 1000 : ℝ) ≤ Real.cos u1s ∧ Real.cos u1s ≤ (623 / 1000 : ℝ)) ∧
    ((980 / 1000 : ℝ) ≤ Real.cos u2s ∧ Real.cos u2s ≤ (981 / 1000 : ℝ)) := by
  have h12_eq : u1s - u2s = (7 / 10 : ℝ) := by unfold u1s u2s; norm_num
  have h1_eq : u1s = (9 / 10 : ℝ) := rfl
  have h2_eq : u2s = (1 / 5 : ℝ) := rfl
  rw [h12_eq, h1_eq, h2_eq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linarith [cos_ge_c6 (x := (7 / 10 : ℝ)) (by norm_num)]
  · linarith [cos_le_c4 (x := (7 / 10 : ℝ)) (by norm_num)]
  · linarith [cos_ge_c6 (x := (9 / 10 : ℝ)) (by norm_num)]
  · linarith [cos_le_c4 (x := (9 / 10 : ℝ)) (by norm_num)]
  · linarith [cos_ge_c6 (x := (1 / 5 : ℝ)) (by norm_num)]
  · linarith [cos_le_c4 (x := (1 / 5 : ℝ)) (by norm_num)]

private lemma zone1_linear_part (d1 d2 : ℝ) :
    ((3 / 2 : ℝ) * d1 - (7 / 10 : ℝ) * d2) *
      ((-Real.cos (u1s - u2s) - 2 * Real.cos u1s) * d1 + (Real.cos (u1s - u2s) - Real.cos u2s) * d2) +
    (-(7 / 10 : ℝ) * d1 + 3 * d2) *
      ((Real.cos (u1s - u2s) - Real.cos u1s) * d1 + (-Real.cos (u1s - u2s) - 2 * Real.cos u2s) * d2) ≤
    -(5 / 2 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by
  obtain ⟨⟨hc12_lo, hc12_hi⟩, ⟨hc1_lo, hc1_hi⟩, ⟨hc2_lo, hc2_hi⟩⟩ := cos_eq_bounds
  set c12 := Real.cos (u1s - u2s)
  set c1 := Real.cos u1s
  set c2 := Real.cos u2s
  set M11 := (11 / 5 : ℝ) * c12 + (23 / 10 : ℝ) * c1
  set M22 := (37 / 10 : ℝ) * c12 + (53 / 10 : ℝ) * c2
  set M12 := -(59 / 20 : ℝ) * c12 + (4 / 5 : ℝ) * c1 + (1 / 20 : ℝ) * c2
  have hM11 : (31 / 10 : ℝ) ≤ M11 := by simp only [M11]; linarith only [hc12_lo, hc1_lo]
  have hM22 : (8 : ℝ) ≤ M22 := by simp only [M22]; linarith only [hc12_lo, hc2_lo]
  have hM12 : |M12| ≤ (43 / 25 : ℝ) := by
    rw [abs_le]; simp only [M12]; constructor <;> linarith only [hc12_lo, hc12_hi, hc1_lo, hc1_hi, hc2_lo, hc2_hi]
  have hid : -(((3 / 2 : ℝ) * d1 - (7 / 10 : ℝ) * d2) * ((-c12 - 2 * c1) * d1 + (c12 - c2) * d2) +
      (-(7 / 10 : ℝ) * d1 + 3 * d2) * ((c12 - c1) * d1 + (-c12 - 2 * c2) * d2)) -
      (5 / 2 : ℝ) * (d1 ^ 2 + d2 ^ 2) =
      (M11 - 31 / 10) * d1 ^ 2 + (M22 - 8) * d2 ^ 2 +
      2 * (M12 * (d1 * d2) + (43 / 25 : ℝ) * (|d1| * |d2|)) +
      (3 / 5 : ℝ) * (|d1| - (43 / 15 : ℝ) * |d2|) ^ 2 + (427 / 750 : ℝ) * |d2| ^ 2 := by
    have hs1 : |d1| ^ 2 = d1 ^ 2 := sq_abs d1
    have hs2 : |d2| ^ 2 = d2 ^ 2 := sq_abs d2
    simp only [M11, M22, M12]
    linear_combination (3 / 5 : ℝ) * (hs1.symm) + (11 / 2 : ℝ) * (hs2.symm)
  have p1 : 0 ≤ (M11 - 31 / 10) * d1 ^ 2 := mul_nonneg (by linarith only [hM11]) (sq_nonneg _)
  have p2 : 0 ≤ (M22 - 8) * d2 ^ 2 := mul_nonneg (by linarith only [hM22]) (sq_nonneg _)
  have p3 : 0 ≤ M12 * (d1 * d2) + (43 / 25 : ℝ) * (|d1| * |d2|) := by
    have h1 : |M12 * (d1 * d2)| ≤ (43 / 25 : ℝ) * (|d1| * |d2|) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul hM12 (le_refl _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
    linarith only [(abs_le.mp h1).1]
  have p4 : 0 ≤ (3 / 5 : ℝ) * (|d1| - (43 / 15 : ℝ) * |d2|) ^ 2 := by positivity
  have p5 : 0 ≤ (427 / 750 : ℝ) * |d2| ^ 2 := by positivity
  have hnn : 0 ≤ -(((3 / 2 : ℝ) * d1 - (7 / 10 : ℝ) * d2) * ((-c12 - 2 * c1) * d1 + (c12 - c2) * d2) +
      (-(7 / 10 : ℝ) * d1 + 3 * d2) * ((c12 - c1) * d1 + (-c12 - 2 * c2) * d2)) -
      (5 / 2 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by
    rw [hid]
    positivity
  linarith only [hnn]

theorem zone1_local_decay {u1 u2 : ℝ}
    (hball : (u1 - u1s) ^ 2 + (u2 - u2s) ^ 2 ≤ (1 / 100 : ℝ) ^ 2)
    (hne : u1 ≠ u1s ∨ u2 ≠ u2s) :
    vdotNum u1 u2 < 0 := by
  set d1 : ℝ := u1 - u1s
  set d2 : ℝ := u2 - u2s
  have hd1_abs : |d1| ≤ 1 / 100 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg d2]
  have hd2_abs : |d2| ≤ 1 / 100 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg d1]
  have hd_sum : |d1| + |d2| ≤ 1 / 50 := by linarith
  have hd_sum_sq : (|d1| + |d2|) ^ 2 ≤ 2 * (d1 ^ 2 + d2 ^ 2) := by
    have h0 : 0 ≤ (|d1| - |d2|) ^ 2 := sq_nonneg _
    have h1 : |d1| ^ 2 = d1 ^ 2 := sq_abs d1
    have h2 : |d2| ^ 2 = d2 ^ 2 := sq_abs d2
    linarith
  obtain ⟨⟨hc12_lo, hc12_hi⟩, ⟨hc1_lo, hc1_hi⟩, ⟨hc2_lo, hc2_hi⟩⟩ := cos_eq_bounds
  set c12 : ℝ := Real.cos (u1s - u2s)
  set c1  : ℝ := Real.cos u1s
  set c2  : ℝ := Real.cos u2s
  set J11 : ℝ := -c12 - 2 * c1
  set J12 : ℝ := c12 - c2
  set J21 : ℝ := c12 - c1
  set J22 : ℝ := -c12 - 2 * c2
  set F1 : ℝ := f1 benchmarkParams u1 u2
  set F2 : ℝ := f2 benchmarkParams u1 u2
  set R1 : ℝ := F1 - (J11 * d1 + J12 * d2)
  set R2 : ℝ := F2 - (J21 * d1 + J22 * d2)
  set e12 := Real.sin ((u1s - u2s) + (d1 - d2)) - Real.sin (u1s - u2s) - c12 * (d1 - d2)
  set e1  := Real.sin (u1s + d1) - Real.sin u1s - c1 * d1
  set e2  := Real.sin (u2s + d2) - Real.sin u2s - c2 * d2
  have he12 : |e12| ≤ (d1 - d2) ^ 2 / 2 := sin_taylor2_bound (u1s - u2s) (d1 - d2)
  have he1  : |e1| ≤ d1 ^ 2 / 2 := sin_taylor2_bound u1s d1
  have he2  : |e2| ≤ d2 ^ 2 / 2 := sin_taylor2_bound u2s d2
  have hR1_eq : R1 = -e12 - 2 * e1 - e2 := by
    have hu1 : u1s + d1 = u1 := by simp [d1]
    have hu2 : u2s + d2 = u2 := by simp [d2]
    have hud : (u1s - u2s) + (d1 - d2) = u1 - u2 := by simp [d1, d2]; ring
    simp only [R1, F1, e12, e1, e2, J11, J12, c12, c1, c2]
    rw [hu1, hu2, hud]
    unfold f1 P0_star P2_star benchmarkParams; dsimp; ring
  have hR2_eq : R2 = e12 - e1 - 2 * e2 := by
    have hu1 : u1s + d1 = u1 := by simp [d1]
    have hu2 : u2s + d2 = u2 := by simp [d2]
    have hud : (u1s - u2s) + (d1 - d2) = u1 - u2 := by simp [d1, d2]; ring
    simp only [R2, F2, e12, e1, e2, J21, J22, c12, c1, c2]
    rw [hu1, hu2, hud]
    unfold f2 P1_star P2_star benchmarkParams; dsimp; ring
  have hdiff_sq : (d1 - d2) ^ 2 ≤ 2 * (d1 ^ 2 + d2 ^ 2) := by
    linarith [sq_nonneg (d1 + d2)]
  have hR1 : |R1| ≤ 2 * (d1 ^ 2 + d2 ^ 2) := by
    rw [hR1_eq]
    calc |-e12 - 2 * e1 - e2|
        ≤ |-e12 - 2 * e1| + |e2| := abs_sub _ _
      _ ≤ |-e12| + |2 * e1| + |e2| := by linarith only [abs_sub (-e12) (2 * e1)]
      _ = |e12| + 2 * |e1| + |e2| := by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (d1 - d2) ^ 2 / 2 + 2 * (d1 ^ 2 / 2) + d2 ^ 2 / 2 := by linarith only [he12, he1, he2]
      _ = (d1 - d2) ^ 2 / 2 + d1 ^ 2 + d2 ^ 2 / 2 := by ring
      _ ≤ (2 * (d1 ^ 2 + d2 ^ 2)) / 2 + d1 ^ 2 + d2 ^ 2 / 2 := by gcongr
      _ ≤ 2 * (d1 ^ 2 + d2 ^ 2) := by
          have : 2 * (d1 ^ 2 + d2 ^ 2) - ((2 * (d1 ^ 2 + d2 ^ 2)) / 2 + d1 ^ 2 + d2 ^ 2 / 2) = d2 ^ 2 / 2 := by ring
          have hnn : 0 ≤ d2 ^ 2 / 2 := by positivity
          linarith only [this, hnn]
  have hR2 : |R2| ≤ 2 * (d1 ^ 2 + d2 ^ 2) := by
    rw [hR2_eq]
    calc |e12 - e1 - 2 * e2|
        ≤ |e12 - e1| + |2 * e2| := abs_sub _ _
      _ ≤ |e12| + |e1| + |2 * e2| := by linarith only [abs_sub e12 e1]
      _ = |e12| + |e1| + 2 * |e2| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (d1 - d2) ^ 2 / 2 + d1 ^ 2 / 2 + 2 * (d2 ^ 2 / 2) := by linarith only [he12, he1, he2]
      _ = (d1 - d2) ^ 2 / 2 + d1 ^ 2 / 2 + d2 ^ 2 := by ring
      _ ≤ (2 * (d1 ^ 2 + d2 ^ 2)) / 2 + d1 ^ 2 / 2 + d2 ^ 2 := by gcongr
      _ ≤ 2 * (d1 ^ 2 + d2 ^ 2) := by
          have : 2 * (d1 ^ 2 + d2 ^ 2) - ((2 * (d1 ^ 2 + d2 ^ 2)) / 2 + d1 ^ 2 / 2 + d2 ^ 2) = d1 ^ 2 / 2 := by ring
          have hnn : 0 ≤ d1 ^ 2 / 2 := by positivity
          linarith only [this, hnn]
  set g1 : ℝ := (3 / 2 : ℝ) * d1 - (7 / 10 : ℝ) * d2
  set g2 : ℝ := -(7 / 10 : ℝ) * d1 + 3 * d2
  have hlin : g1 * (J11 * d1 + J12 * d2) + g2 * (J21 * d1 + J22 * d2) ≤
      -(5 / 2 : ℝ) * (d1 ^ 2 + d2 ^ 2) :=
    zone1_linear_part d1 d2
  have hg1 : |g1| ≤ (3 / 2 : ℝ) * (|d1| + |d2|) := by
    have t := abs_sub ((3 / 2 : ℝ) * d1) ((7 / 10 : ℝ) * d2)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 7 / 10)] at t
    linarith [abs_nonneg d1, abs_nonneg d2]
  have hg2 : |g2| ≤ 3 * (|d1| + |d2|) := by
    have t := abs_add (-(7 / 10 : ℝ) * d1) (3 * d2)
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 10),
        abs_of_pos (by norm_num : (0 : ℝ) < 3)] at t
    linarith [abs_nonneg d1, abs_nonneg d2]
  have hr_lin : d1 ^ 2 + d2 ^ 2 ≤ (1 / 50 : ℝ) * (|d1| + |d2|) := by
    have hs1 : |d1| ^ 2 = d1 ^ 2 := sq_abs d1
    have hs2 : |d2| ^ 2 = d2 ^ 2 := sq_abs d2
    have hp : 0 ≤ |d1| * |d2| := mul_nonneg (abs_nonneg d1) (abs_nonneg d2)
    have h1 : d1 ^ 2 + d2 ^ 2 ≤ (|d1| + |d2|) ^ 2 := by
      have hid : (|d1| + |d2|) ^ 2 - (d1 ^ 2 + d2 ^ 2) = 2 * (|d1| * |d2|) := by
        linear_combination hs1 + hs2
      linarith only [hid, hp]
    have h2 : (|d1| + |d2|) ^ 2 ≤ (1 / 50 : ℝ) * (|d1| + |d2|) := by
      have hnn : 0 ≤ |d1| + |d2| := add_nonneg (abs_nonneg d1) (abs_nonneg d2)
      have hm := mul_le_mul_of_nonneg_right hd_sum hnn
      linarith only [hm]
    exact le_trans h1 h2
  have hF1 : |F1| ≤ (31 / 10 : ℝ) * (|d1| + |d2|) := by
    have h1 : F1 = J11 * d1 + J12 * d2 + R1 := by simp only [R1]; ring
    have hJ11 : |J11| ≤ 3 := by simp only [J11]; rw [abs_le]; constructor <;> linarith only [hc12_lo, hc12_hi, hc1_lo, hc1_hi]
    have hJ12 : |J12| ≤ 1 := by simp only [J12]; rw [abs_le]; constructor <;> linarith only [hc12_lo, hc12_hi, hc2_lo, hc2_hi]
    have t1 : |J11 * d1 + J12 * d2 + R1| ≤ |J11 * d1 + J12 * d2| + |R1| := abs_add _ _
    have t2 : |J11 * d1 + J12 * d2| ≤ |J11| * |d1| + |J12| * |d2| := by
      simpa [abs_mul] using abs_add (J11 * d1) (J12 * d2)
    have p1 : |J11| * |d1| ≤ 3 * |d1| := mul_le_mul_of_nonneg_right hJ11 (abs_nonneg d1)
    have p2 : |J12| * |d2| ≤ 1 * |d2| := mul_le_mul_of_nonneg_right hJ12 (abs_nonneg d2)
    have hR1' : |R1| ≤ (1 / 25 : ℝ) * (|d1| + |d2|) := by
      calc |R1| ≤ 2 * (d1 ^ 2 + d2 ^ 2) := hR1
        _ ≤ 2 * ((1 / 50 : ℝ) * (|d1| + |d2|)) := by gcongr
        _ = (1 / 25 : ℝ) * (|d1| + |d2|) := by ring
    rw [h1]; linarith only [t1, t2, p1, p2, hR1', abs_nonneg d1, abs_nonneg d2]
  have hF2 : |F2| ≤ (31 / 10 : ℝ) * (|d1| + |d2|) := by
    have h2 : F2 = J21 * d1 + J22 * d2 + R2 := by simp only [R2]; ring
    have hJ21 : |J21| ≤ 1 := by simp only [J21]; rw [abs_le]; constructor <;> linarith only [hc12_lo, hc12_hi, hc1_lo, hc1_hi]
    have hJ22 : |J22| ≤ 3 := by simp only [J22]; rw [abs_le]; constructor <;> linarith only [hc12_lo, hc12_hi, hc2_lo, hc2_hi]
    have t1 : |J21 * d1 + J22 * d2 + R2| ≤ |J21 * d1 + J22 * d2| + |R2| := abs_add _ _
    have t2 : |J21 * d1 + J22 * d2| ≤ |J21| * |d1| + |J22| * |d2| := by
      simpa [abs_mul] using abs_add (J21 * d1) (J22 * d2)
    have p1 : |J21| * |d1| ≤ 1 * |d1| := mul_le_mul_of_nonneg_right hJ21 (abs_nonneg d1)
    have p2 : |J22| * |d2| ≤ 3 * |d2| := mul_le_mul_of_nonneg_right hJ22 (abs_nonneg d2)
    have hR2' : |R2| ≤ (1 / 25 : ℝ) * (|d1| + |d2|) := by
      calc |R2| ≤ 2 * (d1 ^ 2 + d2 ^ 2) := hR2
        _ ≤ 2 * ((1 / 50 : ℝ) * (|d1| + |d2|)) := by gcongr
        _ = (1 / 25 : ℝ) * (|d1| + |d2|) := by ring
    rw [h2]; linarith only [t1, t2, p1, p2, hR2', abs_nonneg d1, abs_nonneg d2]
  have hwd : |3 * d1 - (1 / 10 : ℝ) * d2| ≤ 3 / 50 := by
    have t := abs_sub (3 * d1) ((1 / 10 : ℝ) * d2)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)] at t
    linarith [abs_nonneg d1, abs_nonneg d2]
  have hN_nonneg : 0 ≤ quadN u1 u2 := by
    have h : quadN u1 u2 =
        (3 / 4 : ℝ) * (d1 - (7 / 15 : ℝ) * d2) ^ 2 + (401 / 300 : ℝ) * d2 ^ 2 := by
      unfold quadN; simp only [d1, d2]; ring
    rw [h]
    have p1 : 0 ≤ (3 / 4 : ℝ) * (d1 - (7 / 15 : ℝ) * d2) ^ 2 := by positivity
    have p2 : 0 ≤ (401 / 300 : ℝ) * d2 ^ 2 := by positivity
    linarith
  have hN_le : quadN u1 u2 ≤ 2 * (d1 ^ 2 + d2 ^ 2) := by
    have h : 2 * (d1 ^ 2 + d2 ^ 2) - quadN u1 u2 =
        (5 / 4 : ℝ) * (d1 + (7 / 25 : ℝ) * d2) ^ 2 + (201 / 500 : ℝ) * d2 ^ 2 := by
      unfold quadN; simp only [d1, d2]; ring
    have hnn : 0 ≤ 2 * (d1 ^ 2 + d2 ^ 2) - quadN u1 u2 := by rw [h]; positivity
    linarith only [hnn]
  have hvdot_id : vdotNum u1 u2 =
      (g1 * (J11 * d1 + J12 * d2) + g2 * (J21 * d1 + J22 * d2)) +
      (g1 * R1 + g2 * R2) +
      (-(3 * d1 - (1 / 10 : ℝ) * d2) * (g1 * F1 + g2 * F2)) +
      quadN u1 u2 * (3 * F1 - (1 / 10 : ℝ) * F2) := by
    unfold vdotNum denomL; simp only [R1, R2, g1, g2, F1, F2, d1, d2]; ring
  have hr2_nn : 0 ≤ d1 ^ 2 + d2 ^ 2 := by positivity
  have hterm1 : g1 * R1 + g2 * R2 ≤ (18 / 100 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by
    have h1 := (abs_le.mp (show |g1 * R1| ≤ (3 / 2 : ℝ) * (|d1| + |d2|) * (2 * (d1 ^ 2 + d2 ^ 2)) by
      rw [abs_mul]; exact mul_le_mul hg1 hR1 (abs_nonneg _) (by positivity))).2
    have h2 := (abs_le.mp (show |g2 * R2| ≤ 3 * (|d1| + |d2|) * (2 * (d1 ^ 2 + d2 ^ 2)) by
      rw [abs_mul]; exact mul_le_mul hg2 hR2 (abs_nonneg _) (by positivity))).2
    have h3 : 9 * (|d1| + |d2|) * (d1 ^ 2 + d2 ^ 2) ≤ (18 / 100 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by
      exact mul_le_mul_of_nonneg_right (by linarith only [hd_sum]) hr2_nn
    calc g1 * R1 + g2 * R2
        ≤ (3 / 2 : ℝ) * (|d1| + |d2|) * (2 * (d1 ^ 2 + d2 ^ 2)) +
          3 * (|d1| + |d2|) * (2 * (d1 ^ 2 + d2 ^ 2)) := add_le_add h1 h2
      _ = 9 * (|d1| + |d2|) * (d1 ^ 2 + d2 ^ 2) := by ring
      _ ≤ (18 / 100 : ℝ) * (d1 ^ 2 + d2 ^ 2) := h3
  have hterm2 : -(3 * d1 - (1 / 10 : ℝ) * d2) * (g1 * F1 + g2 * F2) ≤ (168 / 100 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by
    have hgf : |g1 * F1 + g2 * F2| ≤ 28 * (d1 ^ 2 + d2 ^ 2) := by
      have ht := abs_add (g1 * F1) (g2 * F2)
      have h1 : |g1 * F1| ≤ (3 / 2 : ℝ) * (|d1| + |d2|) * ((31 / 10 : ℝ) * (|d1| + |d2|)) := by
        rw [abs_mul]; exact mul_le_mul hg1 hF1 (abs_nonneg _) (by positivity)
      have h2 : |g2 * F2| ≤ 3 * (|d1| + |d2|) * ((31 / 10 : ℝ) * (|d1| + |d2|)) := by
        rw [abs_mul]; exact mul_le_mul hg2 hF2 (abs_nonneg _) (by positivity)
      have h3 : (3 / 2 : ℝ) * (|d1| + |d2|) * ((31 / 10 : ℝ) * (|d1| + |d2|)) +
          3 * (|d1| + |d2|) * ((31 / 10 : ℝ) * (|d1| + |d2|)) =
          (279 / 20 : ℝ) * (|d1| + |d2|) ^ 2 := by ring
      linarith only [ht, h1, h2, h3, hd_sum_sq, hr2_nn]
    have hmul : |(3 * d1 - (1 / 10 : ℝ) * d2) * (g1 * F1 + g2 * F2)| ≤ (3 / 50 : ℝ) * (28 * (d1 ^ 2 + d2 ^ 2)) := by
      rw [abs_mul]; exact mul_le_mul hwd hgf (abs_nonneg _) (by norm_num)
    linarith only [(abs_le.mp hmul).1]
  have hterm3 : quadN u1 u2 * (3 * F1 - (1 / 10 : ℝ) * F2) ≤ (40 / 100 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by
    have hwf : |3 * F1 - (1 / 10 : ℝ) * F2| ≤ (20 / 100 : ℝ) := by
      have ht := abs_sub (3 * F1) ((1 / 10 : ℝ) * F2)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)] at ht
      linarith only [ht, hF1, hF2, hd_sum]
    have hmul : |quadN u1 u2 * (3 * F1 - (1 / 10 : ℝ) * F2)| ≤ (2 * (d1 ^ 2 + d2 ^ 2)) * (20 / 100 : ℝ) := by
      rw [abs_mul, abs_of_nonneg hN_nonneg]
      exact mul_le_mul hN_le hwf (abs_nonneg _) (by positivity)
    linarith only [(abs_le.mp hmul).2]
  calc vdotNum u1 u2
      = (g1 * (J11 * d1 + J12 * d2) + g2 * (J21 * d1 + J22 * d2)) +
        (g1 * R1 + g2 * R2) +
        (-(3 * d1 - (1 / 10 : ℝ) * d2) * (g1 * F1 + g2 * F2)) +
        quadN u1 u2 * (3 * F1 - (1 / 10 : ℝ) * F2) := hvdot_id
    _ ≤ -(5 / 2 : ℝ) * (d1 ^ 2 + d2 ^ 2) + (18 / 100 : ℝ) * (d1 ^ 2 + d2 ^ 2) +
        (168 / 100 : ℝ) * (d1 ^ 2 + d2 ^ 2) + (40 / 100 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by
        gcongr
    _ = -(6 / 25 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by ring
    _ < 0 := by
        have hr2_pos : 0 < d1 ^ 2 + d2 ^ 2 := by
          rcases hne with h1 | h2
          · have : 0 < d1 ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
            linarith only [this, sq_nonneg d2]
          · have : 0 < d2 ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h2)
            linarith only [this, sq_nonneg d1]
        exact mul_neg_of_neg_of_pos (by norm_num) hr2_pos

/-! ### 6. Zone 2: Kernel-Verified Fixed-Point `Int` Interval Tree (`by decide`) -/

def fpP0m2 : FPInterval :=
  let s12 := fpSin ⟨700000, 700000⟩
  let s1  := fpSin ⟨900000, 900000⟩
  let s2  := fpSin ⟨200000, 200000⟩
  fpAdd (fpAdd s12 (fpScale 2 s1)) s2

def fpP1m2 : FPInterval :=
  let s12 := fpSin ⟨700000, 700000⟩
  let s1  := fpSin ⟨900000, 900000⟩
  let s2  := fpSin ⟨200000, 200000⟩
  fpAdd (fpAdd (fpScale (-1) s12) s1) (fpScale 2 s2)

def checkLeaf (I1 I2 : FPInterval) : Bool :=
  let d1 := fpSub I1 ⟨900000, 900000⟩
  let d2 := fpSub I2 ⟨200000, 200000⟩
  let dist2 := fpAdd (fpSq d1) (fpSq d2)
  if dist2.hi ≤ 100 then true
  else
    let N := fpAdd (fpAdd (fpMul ⟨750000, 750000⟩ (fpSq d1))
                          (fpMul ⟨-700000, -700000⟩ (fpMul d1 d2)))
                   (fpMul ⟨1500000, 1500000⟩ (fpSq d2))
    let L := fpSub ⟨1000000, 1000000⟩ (fpAdd (fpMul ⟨3000000, 3000000⟩ d1)
                                             (fpMul ⟨-100000, -100000⟩ d2))
    let sub := fpSub N (fpMul ⟨380000, 380000⟩ L)
    if 0 < sub.lo then true
    else
      let diff := fpSub I1 I2
      if 1200000 < diff.lo || diff.hi < -1200000 then true
      else
        let diffC : FPInterval := ⟨max diff.lo (-1200000), min diff.hi 1200000⟩
        let s12 := fpSin diffC
        let s1  := fpSin I1
        let s2  := fpSin I2
        let F1 := fpSub (fpSub (fpSub fpP0m2 s12) (fpScale 2 s1)) s2
        let F2 := fpSub (fpSub (fpAdd fpP1m2 s12) s1) (fpScale 2 s2)
        let g1 := fpSub (fpMul ⟨1500000, 1500000⟩ d1) (fpMul ⟨700000, 700000⟩ d2)
        let g2 := fpAdd (fpMul ⟨-700000, -700000⟩ d1) (fpMul ⟨3000000, 3000000⟩ d2)
        let gradNf := fpAdd (fpMul g1 F1) (fpMul g2 F2)
        let wf := fpAdd (fpMul ⟨3000000, 3000000⟩ F1) (fpMul ⟨-100000, -100000⟩ F2)
        let vdot := fpAdd (fpMul L gradNf) (fpMul N wf)
        decide (vdot.hi < 0)

def checkTree : CertTree → FPInterval → FPInterval → Bool
  | .leaf, I1, I2 => checkLeaf I1 I2
  | .splitX mid l r, I1, I2 =>
      decide (I1.lo ≤ mid ∧ mid ≤ I1.hi) &&
      checkTree l ⟨I1.lo, mid⟩ I2 &&
      checkTree r ⟨mid, I1.hi⟩ I2
  | .splitY mid l r, I1, I2 =>
      decide (I2.lo ≤ mid ∧ mid ≤ I2.hi) &&
      checkTree l I1 ⟨I2.lo, mid⟩ &&
      checkTree r I1 ⟨mid, I2.hi⟩

lemma mem_const (k : Int) : (FPInterval.mk k k).mem ((k : ℝ) / SCALER) :=
  ⟨le_refl _, le_refl _⟩

lemma mem_fpP0m2 : fpP0m2.mem (P0_star benchmarkParams - P2_star benchmarkParams) := by
  have h12 : (fpSin ⟨700000, 700000⟩).mem (Real.sin (u1s - u2s)) := by
    have : u1s - u2s = (700000 : Int) / SCALER := by norm_num [u1s, u2s, SCALER, SCALE]
    rw [this]; exact mem_sin (mem_const 700000) (by decide) (by decide)
  have h1 : (fpSin ⟨900000, 900000⟩).mem (Real.sin u1s) := by
    have : u1s = (900000 : Int) / SCALER := by norm_num [u1s, SCALER, SCALE]
    rw [this]; exact mem_sin (mem_const 900000) (by decide) (by decide)
  have h2 : (fpSin ⟨200000, 200000⟩).mem (Real.sin u2s) := by
    have : u2s = (200000 : Int) / SCALER := by norm_num [u2s, SCALER, SCALE]
    rw [this]; exact mem_sin (mem_const 200000) (by decide) (by decide)
  have h := mem_add (mem_add h12 (mem_scale (k := 2) h1)) h2
  convert h using 1
  unfold P0_star P2_star benchmarkParams; dsimp; ring

lemma mem_fpP1m2 : fpP1m2.mem (P1_star benchmarkParams - P2_star benchmarkParams) := by
  have h12 : (fpSin ⟨700000, 700000⟩).mem (Real.sin (u1s - u2s)) := by
    have : u1s - u2s = (700000 : Int) / SCALER := by norm_num [u1s, u2s, SCALER, SCALE]
    rw [this]; exact mem_sin (mem_const 700000) (by decide) (by decide)
  have h1 : (fpSin ⟨900000, 900000⟩).mem (Real.sin u1s) := by
    have : u1s = (900000 : Int) / SCALER := by norm_num [u1s, SCALER, SCALE]
    rw [this]; exact mem_sin (mem_const 900000) (by decide) (by decide)
  have h2 : (fpSin ⟨200000, 200000⟩).mem (Real.sin u2s) := by
    have : u2s = (200000 : Int) / SCALER := by norm_num [u2s, SCALER, SCALE]
    rw [this]; exact mem_sin (mem_const 200000) (by decide) (by decide)
  have h := mem_add (mem_add (mem_scale (k := -1) h12) h1) (mem_scale (k := 2) h2)
  convert h using 1
  unfold P1_star P2_star benchmarkParams; dsimp; ring

lemma checkLeaf_sound {I1 I2 : FPInterval}
    (h1_b : -1200000 ≤ I1.lo ∧ I1.hi ≤ 1200000)
    (h2_b : -1200000 ≤ I2.lo ∧ I2.hi ≤ 1200000)
    (hchk : checkLeaf I1 I2 = true) :
    ∀ u1 u2 : ℝ, I1.mem u1 → I2.mem u2 → inOmega u1 u2 → (u1 ≠ u1s ∨ u2 ≠ u2s) → vdotNum u1 u2 < 0 := by
  intro u1 u2 hu1 hu2 hOm hne
  have hSafe := omega_subset_safe hOm
  unfold checkLeaf at hchk
  set d1I := fpSub I1 ⟨900000, 900000⟩
  set d2I := fpSub I2 ⟨200000, 200000⟩
  have hd1 : d1I.mem (u1 - u1s) := by
    have : u1s = ((900000 : Int) : ℝ) / SCALER := by norm_num [u1s, SCALER, SCALE]
    rw [this]; exact mem_sub hu1 (mem_const 900000)
  have hd2 : d2I.mem (u2 - u2s) := by
    have : u2s = ((200000 : Int) : ℝ) / SCALER := by norm_num [u2s, SCALER, SCALE]
    rw [this]; exact mem_sub hu2 (mem_const 200000)
  set dist2I := fpAdd (fpSq d1I) (fpSq d2I)
  have hdist2 : dist2I.mem ((u1 - u1s) ^ 2 + (u2 - u2s) ^ 2) :=
    mem_add (mem_sq hd1) (mem_sq hd2)
  by_cases hball : dist2I.hi ≤ 100
  · refine zone1_local_decay ?_ hne
    have hhi : (dist2I.hi : ℝ) / SCALER ≤ (100 : ℝ) / SCALER :=
      div_le_div_of_nonneg_right (by exact_mod_cast hball) (by norm_num [SCALER, SCALE])
    have hle := le_trans hdist2.2 hhi
    norm_num [SCALER, SCALE] at hle ⊢; linarith
  · rw [if_neg hball] at hchk
    set NI := fpAdd (fpAdd (fpMul ⟨750000, 750000⟩ (fpSq d1I))
                           (fpMul ⟨-700000, -700000⟩ (fpMul d1I d2I)))
                    (fpMul ⟨1500000, 1500000⟩ (fpSq d2I))
    set LI := fpSub ⟨1000000, 1000000⟩ (fpAdd (fpMul ⟨3000000, 3000000⟩ d1I)
                                              (fpMul ⟨-100000, -100000⟩ d2I))
    set subI := fpSub NI (fpMul ⟨380000, 380000⟩ LI)
    have hN : NI.mem (quadN u1 u2) := by
      have h := mem_add (mem_add (mem_mul (mem_const 750000) (mem_sq hd1))
                                 (mem_mul (mem_const (-700000)) (mem_mul hd1 hd2)))
                        (mem_mul (mem_const 1500000) (mem_sq hd2))
      convert h using 1; unfold quadN; norm_num [SCALER, SCALE]; ring
    have hL : LI.mem (denomL u1 u2) := by
      have h := mem_sub (mem_const 1000000)
                        (mem_add (mem_mul (mem_const 3000000) hd1) (mem_mul (mem_const (-100000)) hd2))
      convert h using 1; unfold denomL; norm_num [SCALER, SCALE]; ring
    have hsub : subI.mem (quadN u1 u2 - c_val * denomL u1 u2) := by
      have h := mem_sub hN (mem_mul (mem_const 380000) hL)
      convert h using 1; unfold c_val; norm_num [SCALER, SCALE]
    by_cases hout : 0 < subI.lo
    · exfalso
      have hlo : (0 : ℝ) < (subI.lo : ℝ) / SCALER :=
        div_pos (Int.cast_pos.mpr hout) (by norm_num [SCALER, SCALE])
      have hsub1 : (subI.lo : ℝ) / SCALER ≤ quadN u1 u2 - c_val * denomL u1 u2 := hsub.1
      unfold inOmega at hOm
      linarith only [hlo, hsub1, hOm]
    · rw [if_neg hout] at hchk
      set diffI := fpSub I1 I2
      have hdiff : diffI.mem (u1 - u2) := mem_sub hu1 hu2
      have hdiff_safe : (-1200000 : ℝ) / SCALER ≤ u1 - u2 ∧ u1 - u2 ≤ (1200000 : ℝ) / SCALER := by
        unfold inSafePolytope benchmarkParams at hSafe; dsimp at hSafe
        have h12 := abs_le.mp hSafe.2.2
        unfold gmax at h12
        norm_num [SCALER, SCALE]
        exact ⟨by linarith [h12.1], by linarith [h12.2]⟩
      by_cases hhex : (1200000 < diffI.lo || diffI.hi < -1200000) = true
      · exfalso
        rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hhex
        rcases hhex with hgt | hlt
        · have : (1200000 : ℝ) / SCALER < (diffI.lo : ℝ) / SCALER :=
            div_lt_div_of_pos_right (by exact_mod_cast hgt) (by norm_num [SCALER, SCALE])
          linarith [hdiff.1, hdiff_safe.2]
        · have : (diffI.hi : ℝ) / SCALER < (-1200000 : ℝ) / SCALER :=
            div_lt_div_of_pos_right (by exact_mod_cast hlt) (by norm_num [SCALER, SCALE])
          linarith [hdiff.2, hdiff_safe.1]
      · rw [if_neg hhex] at hchk
        rw [decide_eq_true_eq] at hchk
        set diffC : FPInterval := ⟨max diffI.lo (-1200000), min diffI.hi 1200000⟩
        have hS : (0 : ℝ) < SCALER := by norm_num [SCALER, SCALE]
        have hdiffC : diffC.mem (u1 - u2) := by
          unfold FPInterval.mem
          simp only [diffC]
          constructor
          · rw [div_le_iff₀ hS]
            push_cast
            exact max_le ((div_le_iff₀ hS).mp hdiff.1) ((div_le_iff₀ hS).mp hdiff_safe.1)
          · rw [le_div_iff₀ hS]
            push_cast
            exact le_min ((le_div_iff₀ hS).mp hdiff.2) ((le_div_iff₀ hS).mp hdiff_safe.2)
        have hs12 : (fpSin diffC).mem (Real.sin (u1 - u2)) :=
          mem_sin hdiffC (le_max_right _ _) (min_le_right _ _)
        have hs1 : (fpSin I1).mem (Real.sin u1) := mem_sin hu1 h1_b.1 h1_b.2
        have hs2 : (fpSin I2).mem (Real.sin u2) := mem_sin hu2 h2_b.1 h2_b.2
        set F1I := fpSub (fpSub (fpSub fpP0m2 (fpSin diffC)) (fpScale 2 (fpSin I1))) (fpSin I2)
        set F2I := fpSub (fpSub (fpAdd fpP1m2 (fpSin diffC)) (fpSin I1)) (fpScale 2 (fpSin I2))
        set g1I := fpSub (fpMul ⟨1500000, 1500000⟩ d1I) (fpMul ⟨700000, 700000⟩ d2I)
        set g2I := fpAdd (fpMul ⟨-700000, -700000⟩ d1I) (fpMul ⟨3000000, 3000000⟩ d2I)
        set gradI := fpAdd (fpMul g1I F1I) (fpMul g2I F2I)
        set wfI := fpAdd (fpMul ⟨3000000, 3000000⟩ F1I) (fpMul ⟨-100000, -100000⟩ F2I)
        set vdotI := fpAdd (fpMul LI gradI) (fpMul NI wfI)
        have hF1 : F1I.mem (f1 benchmarkParams u1 u2) := by
          have h := mem_sub (mem_sub (mem_sub mem_fpP0m2 hs12) (mem_scale (k := 2) hs1)) hs2
          convert h using 1; unfold f1 benchmarkParams; dsimp; ring
        have hF2 : F2I.mem (f2 benchmarkParams u1 u2) := by
          have h := mem_sub (mem_sub (mem_add mem_fpP1m2 hs12) hs1) (mem_scale (k := 2) hs2)
          convert h using 1; unfold f2 benchmarkParams; dsimp; ring
        have hg1 : g1I.mem ((3 / 2 : ℝ) * (u1 - u1s) - (7 / 10 : ℝ) * (u2 - u2s)) := by
          have h := mem_sub (mem_mul (mem_const 1500000) hd1) (mem_mul (mem_const 700000) hd2)
          convert h using 1; norm_num [SCALER, SCALE]
        have hg2 : g2I.mem (-(7 / 10 : ℝ) * (u1 - u1s) + 3 * (u2 - u2s)) := by
          have h := mem_add (mem_mul (mem_const (-700000)) hd1) (mem_mul (mem_const 3000000) hd2)
          convert h using 1; norm_num [SCALER, SCALE]
        have hgrad : gradI.mem
            (((3 / 2 : ℝ) * (u1 - u1s) - (7 / 10 : ℝ) * (u2 - u2s)) * f1 benchmarkParams u1 u2 +
             (-(7 / 10 : ℝ) * (u1 - u1s) + 3 * (u2 - u2s)) * f2 benchmarkParams u1 u2) :=
          mem_add (mem_mul hg1 hF1) (mem_mul hg2 hF2)
        have hwf : wfI.mem
            (3 * f1 benchmarkParams u1 u2 - (1 / 10 : ℝ) * f2 benchmarkParams u1 u2) := by
          have h := mem_add (mem_mul (mem_const 3000000) hF1) (mem_mul (mem_const (-100000)) hF2)
          convert h using 1; norm_num [SCALER, SCALE]; ring
        have hvdot : vdotI.mem (vdotNum u1 u2) := mem_add (mem_mul hL hgrad) (mem_mul hN hwf)
        have hhi : (vdotI.hi : ℝ) / SCALER < 0 :=
          div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hchk) (by norm_num [SCALER, SCALE])
        exact lt_of_le_of_lt hvdot.2 hhi

theorem checkTree_sound (t : CertTree) (I1 I2 : FPInterval)
    (h1_b : -1200000 ≤ I1.lo ∧ I1.hi ≤ 1200000)
    (h2_b : -1200000 ≤ I2.lo ∧ I2.hi ≤ 1200000)
    (hchk : checkTree t I1 I2 = true) :
    ∀ u1 u2 : ℝ, I1.mem u1 → I2.mem u2 → inOmega u1 u2 → (u1 ≠ u1s ∨ u2 ≠ u2s) → vdotNum u1 u2 < 0 := by
  induction t generalizing I1 I2 with
  | leaf =>
    exact checkLeaf_sound h1_b h2_b hchk
  | splitX mid l r ihl ihr =>
    unfold checkTree at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨hlo, hhi⟩, hl⟩, hr⟩ := hchk
    intro u1 u2 hu1 hu2 hOm hne
    rcases le_total u1 ((mid : ℝ) / SCALER) with hle | hge
    · exact ihl ⟨I1.lo, mid⟩ I2 ⟨h1_b.1, le_trans hhi h1_b.2⟩ h2_b hl u1 u2 ⟨hu1.1, hle⟩ hu2 hOm hne
    · exact ihr ⟨mid, I1.hi⟩ I2 ⟨le_trans h1_b.1 hlo, h1_b.2⟩ h2_b hr u1 u2 ⟨hge, hu1.2⟩ hu2 hOm hne
  | splitY mid l r ihl ihr =>
    unfold checkTree at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨hlo, hhi⟩, hl⟩, hr⟩ := hchk
    intro u1 u2 hu1 hu2 hOm hne
    rcases le_total u2 ((mid : ℝ) / SCALER) with hle | hge
    · exact ihl I1 ⟨I2.lo, mid⟩ h1_b ⟨h2_b.1, le_trans hhi h2_b.2⟩ hl u1 u2 hu1 ⟨hu2.1, hle⟩ hOm hne
    · exact ihr I1 ⟨mid, I2.hi⟩ h1_b ⟨le_trans h2_b.1 hlo, h2_b.2⟩ hr u1 u2 hu1 ⟨hge, hu2.2⟩ hOm hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
/-- Pure kernel verification of the 342-leaf fixed-point `Int` proof tree (no `native_decide`). -/
theorem certTree_verified :
    checkTree certTree ⟨-1200000, 1200000⟩ ⟨-1200000, 1200000⟩ = true := by
  decide

/-- Complete STRICT Lie derivative decay `vdotNum u1 u2 < 0` on ALL of `Ω_c \ {u*}` (ZERO `sorry`s!). -/
theorem lie_deriv_neg {u1 u2 : ℝ} (h : inOmega u1 u2) (hne : u1 ≠ u1s ∨ u2 ≠ u2s) : vdotNum u1 u2 < 0 := by
  have hSafe := omega_subset_safe h
  unfold inSafePolytope benchmarkParams at hSafe; dsimp at hSafe
  have hu1 : (FPInterval.mk (-1200000) 1200000).mem u1 := by
    unfold FPInterval.mem; norm_num [SCALER, SCALE]; have := abs_le.mp hSafe.1; unfold gmax at this; exact this
  have hu2 : (FPInterval.mk (-1200000) 1200000).mem u2 := by
    unfold FPInterval.mem; norm_num [SCALER, SCALE]; have := abs_le.mp hSafe.2.1; unfold gmax at this; exact this
  exact checkTree_sound certTree ⟨-1200000, 1200000⟩ ⟨-1200000, 1200000⟩
    ⟨le_refl _, le_refl _⟩ ⟨le_refl _, le_refl _⟩ certTree_verified u1 u2 hu1 hu2 h hne

/-! ### 7. Final Packaged Certified Region of Attraction -/

noncomputable def certified_3bus_envelope : CertifiedEnvelope3 benchmarkParams where
  V := V_proj
  dVdu1 := dVdu1
  dVdu2 := dVdu2
  c := c_val
  hc := by norm_num [c_val]
  inOmega := inOmega
  h_eq_in := eq_in_omega
  h_eq_zero := V_eq_zero
  h_pos := fun _ _ h hne => V_pos_on_omega h hne
  h_sublevel := fun u1 u2 h => by
    unfold V_proj
    have hL : (0 : ℝ) < denomL u1 u2 := by
      have := denom_pos_on_safe (omega_subset_safe h); linarith
    exact (div_le_iff₀ hL).mpr h
  h_safe := fun _ _ h => omega_subset_safe h
  h_dVdu1 := fun _ _ h => hasDerivAt_V_u1 h
  h_dVdu2 := fun _ _ h => hasDerivAt_V_u2 h
  h_lie_neg := fun u1 u2 h hne => by
    rw [lie_eq_vdotNum_div]
    have hL : (0 : ℝ) < denomL u1 u2 := by
      have := denom_pos_on_safe (omega_subset_safe h); linarith
    exact div_neg_of_neg_of_pos (lie_deriv_neg h hne) (sq_pos_of_pos hL)

/-- `Ω` is exactly the sublevel set `{V_proj ≤ c}` on the half-plane where the
    denominator `L = 1 - wᵀΔu` is positive (the domain on which `V_proj` is the
    stated rational function). -/
theorem omega_iff_sublevel (u1 u2 : ℝ) :
    inOmega u1 u2 ↔ 0 < denomL u1 u2 ∧ V_proj u1 u2 ≤ c_val := by
  constructor
  · intro h
    have hL : (0 : ℝ) < denomL u1 u2 := by
      have := denom_pos_on_safe (omega_subset_safe h); linarith
    exact ⟨hL, by unfold V_proj; exact (div_le_iff₀ hL).mpr h⟩
  · rintro ⟨hL, hV⟩
    unfold V_proj at hV
    exact (div_le_iff₀ hL).mp hV

#print axioms omega_iff_sublevel

#print axioms certified_3bus_envelope
#print axioms symmetrized_obstruction

end DroopMicrogrid.Benchmark3Bus
