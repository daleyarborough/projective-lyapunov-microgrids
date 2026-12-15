import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Elementary Taylor Bounds for `Real.sin` / `Real.cos` and Fixed-Point `Int` Interval Arithmetic

Zero-`sorry` self-contained library for discharging transcendental `Real.sin`
inequalities inside Lean 4's kernel using pure `Int` fixed-point arithmetic
at scale `S = 1_000_000`.
-/

namespace DroopMicrogrid.SinBounds

/-! ### 1. Alternating Taylor Bounds on `x ≥ 0` via Repeated Integration -/

private lemma nonneg_of_deriv_nonneg {f : ℝ → ℝ} {f' : ℝ → ℝ}
    (hf0 : 0 ≤ f 0)
    (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hpos : ∀ x, 0 ≤ x → 0 ≤ f' x) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
      (fun y _ => (hderiv y).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [(hderiv y).deriv]
        rw [interior_Ici] at hy
        exact hpos y (le_of_lt hy))
  exact le_trans hf0 (hmono (Set.left_mem_Ici) hx hx)

lemma sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have h := nonneg_of_deriv_nonneg (f := fun t => t - Real.sin t) (f' := fun t => 1 - Real.cos t)
    (by norm_num)
    (fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
    (fun t _ => sub_nonneg.mpr (Real.cos_le_one t)) x hx
  dsimp only at h; linarith

lemma cos_ge_c2 {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (f' := fun t => t - Real.sin t)
    (by norm_num)
    (fun t => by
      have h1 := Real.hasDerivAt_cos t
      have h2 : HasDerivAt (fun s => 1 - s ^ 2 / 2) (-t) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_pow 2 t).div_const 2))
      convert h1.sub h2 using 1; ring)
    (fun t ht => sub_nonneg.mpr (sin_le_self_of_nonneg ht)) x hx
  dsimp only at h; linarith

lemma sin_ge_p3 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (by norm_num)
    (fun t => by
      have h1 := Real.hasDerivAt_sin t
      have h2 : HasDerivAt (fun s => s - s ^ 3 / 6) (1 - t ^ 2 / 2) t := by
        convert (hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6) using 1; ring
      exact h1.sub h2)
    (fun t ht => sub_nonneg.mpr (cos_ge_c2 ht)) x hx
  dsimp only at h; linarith

lemma cos_le_c4 {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6))
    (by norm_num)
    (fun t => by
      have h1 : HasDerivAt (fun s => 1 - s ^ 2 / 2 + s ^ 4 / 24) (-t + t ^ 3 / 6) t := by
        convert ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24) using 1; ring
      convert h1.sub (Real.hasDerivAt_cos t) using 1; ring)
    (fun t ht => sub_nonneg.mpr (sin_ge_p3 ht)) x hx
  dsimp only at h; linarith

lemma sin_le_p5 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (by norm_num)
    (fun t => by
      have h1 : HasDerivAt (fun s => s - s ^ 3 / 6 + s ^ 5 / 120) (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
        convert ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120) using 1; ring
      exact h1.sub (Real.hasDerivAt_sin t))
    (fun t ht => sub_nonneg.mpr (cos_le_c4 ht)) x hx
  dsimp only at h; linarith

lemma cos_ge_c6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (by norm_num)
    (fun t => by
      have h1 : HasDerivAt (fun s => 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)
          (-t + t ^ 3 / 6 - t ^ 5 / 120) t := by
        convert (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720) using 1; ring
      convert (Real.hasDerivAt_cos t).sub h1 using 1; ring)
    (fun t ht => sub_nonneg.mpr (sin_le_p5 ht)) x hx
  dsimp only at h; linarith

lemma sin_ge_p7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (by norm_num)
    (fun t => by
      have h1 : HasDerivAt (fun s => s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) t := by
        convert (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040) using 1; ring
      exact (Real.hasDerivAt_sin t).sub h1)
    (fun t ht => sub_nonneg.mpr (cos_ge_c6 ht)) x hx
  dsimp only at h; linarith

lemma cos_le_c8 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (by norm_num)
    (fun t => by
      have h1 : HasDerivAt (fun s => 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320)
          (-t + t ^ 3 / 6 - t ^ 5 / 120 + t ^ 7 / 5040) t := by
        convert ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320) using 1; ring
      convert h1.sub (Real.hasDerivAt_cos t) using 1; ring)
    (fun t ht => sub_nonneg.mpr (sin_ge_p7 ht)) x hx
  dsimp only at h; linarith

lemma sin_le_p9 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    (by norm_num)
    (fun t => by
      have h1 : HasDerivAt (fun s => s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) t := by
        convert ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
          ((hasDerivAt_pow 9 t).div_const 362880) using 1; ring
      exact h1.sub (Real.hasDerivAt_sin t))
    (fun t ht => sub_nonneg.mpr (cos_le_c8 ht)) x hx
  dsimp only at h; linarith

/-! ### 2. Second-Order Taylor Remainder for `Real.sin` (Zone 1 Local Proof) -/

private lemma cos_sub_le_of_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Real.cos (a + t) - Real.cos a ≤ t := by
  have h := nonneg_of_deriv_nonneg
    (f := fun s => s - (Real.cos (a + s) - Real.cos a))
    (f' := fun s => 1 + Real.sin (a + s))
    (by norm_num)
    (fun s => by
      have hc : HasDerivAt (fun u => Real.cos (a + u)) (-Real.sin (a + s)) s := by
        simpa using (Real.hasDerivAt_cos (a + s)).comp s ((hasDerivAt_const s a).add (hasDerivAt_id s))
      convert (hasDerivAt_id s).sub (hc.sub (hasDerivAt_const s (Real.cos a))) using 1; ring)
    (fun s _ => by dsimp only; linarith [Real.neg_one_le_sin (a + s)]) t ht
  dsimp only at h; linarith

private lemma neg_le_cos_sub_of_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    -t ≤ Real.cos (a + t) - Real.cos a := by
  have h := nonneg_of_deriv_nonneg
    (f := fun s => s + (Real.cos (a + s) - Real.cos a))
    (f' := fun s => 1 - Real.sin (a + s))
    (by norm_num)
    (fun s => by
      have hc : HasDerivAt (fun u => Real.cos (a + u)) (-Real.sin (a + s)) s := by
        simpa using (Real.hasDerivAt_cos (a + s)).comp s ((hasDerivAt_const s a).add (hasDerivAt_id s))
      convert (hasDerivAt_id s).add (hc.sub (hasDerivAt_const s (Real.cos a))) using 1; ring)
    (fun s _ => by dsimp only; linarith [Real.sin_le_one (a + s)]) t ht
  dsimp only at h; linarith

private lemma sin_taylor2_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |Real.sin (a + t) - Real.sin a - Real.cos a * t| ≤ t ^ 2 / 2 := by
  have hu := nonneg_of_deriv_nonneg
    (f := fun s => s ^ 2 / 2 - (Real.sin (a + s) - Real.sin a - Real.cos a * s))
    (f' := fun s => s - (Real.cos (a + s) - Real.cos a))
    (by norm_num)
    (fun s => by
      have hs1 : HasDerivAt (fun u => u ^ 2 / 2) s s := by
        convert (hasDerivAt_pow 2 s).div_const 2 using 1; ring
      have hs2 : HasDerivAt (fun u => Real.sin (a + u)) (Real.cos (a + s)) s := by
        simpa using (Real.hasDerivAt_sin (a + s)).comp s ((hasDerivAt_const s a).add (hasDerivAt_id s))
      have hs3 : HasDerivAt (fun u => Real.cos a * u) (Real.cos a) s := by
        simpa using (hasDerivAt_id s).const_mul (Real.cos a)
      convert hs1.sub ((hs2.sub (hasDerivAt_const s (Real.sin a))).sub hs3) using 1; ring)
    (fun s hs => by dsimp only; linarith [cos_sub_le_of_nonneg a hs]) t ht
  have hl := nonneg_of_deriv_nonneg
    (f := fun s => s ^ 2 / 2 + (Real.sin (a + s) - Real.sin a - Real.cos a * s))
    (f' := fun s => s + (Real.cos (a + s) - Real.cos a))
    (by norm_num)
    (fun s => by
      have hs1 : HasDerivAt (fun u => u ^ 2 / 2) s s := by
        convert (hasDerivAt_pow 2 s).div_const 2 using 1; ring
      have hs2 : HasDerivAt (fun u => Real.sin (a + u)) (Real.cos (a + s)) s := by
        simpa using (Real.hasDerivAt_sin (a + s)).comp s ((hasDerivAt_const s a).add (hasDerivAt_id s))
      have hs3 : HasDerivAt (fun u => Real.cos a * u) (Real.cos a) s := by
        simpa using (hasDerivAt_id s).const_mul (Real.cos a)
      convert hs1.add ((hs2.sub (hasDerivAt_const s (Real.sin a))).sub hs3) using 1; ring)
    (fun s hs => by dsimp only; linarith [neg_le_cos_sub_of_nonneg a hs]) t ht
  dsimp only at hu hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma sin_taylor2_bound (a h : ℝ) :
    |Real.sin (a + h) - Real.sin a - Real.cos a * h| ≤ h ^ 2 / 2 := by
  by_cases hh : 0 ≤ h
  · exact sin_taylor2_nonneg a hh
  · have hneg : 0 ≤ -h := by linarith
    have h1 := sin_taylor2_nonneg (-a) hneg
    have hrew : Real.sin (-a + -h) - Real.sin (-a) - Real.cos (-a) * -h =
        -(Real.sin (a + h) - Real.sin a - Real.cos a * h) := by
      have : -a + -h = -(a + h) := by ring
      rw [this, Real.sin_neg, Real.sin_neg, Real.cos_neg]; ring
    rw [hrew, abs_neg] at h1
    simpa [neg_sq] using h1

/-! ### 3. Fixed-Point `Int` Interval Arithmetic (`S = 1_000_000`) -/

abbrev SCALE : Int := 1000000
abbrev SCALER : ℝ := (SCALE : ℝ)

/-- Outward-rounded floor division `⌊x / d⌋` for `d > 0`. -/
def fdiv (x d : Int) : Int := Int.ediv x d

/-- Outward-rounded ceil division `⌈x / d⌉` for `d > 0`. -/
def cdiv (x d : Int) : Int := -Int.ediv (-x) d

lemma fdiv_le_div {x d : Int} (hd : 0 < d) : ((fdiv x d : Int) : ℝ) ≤ (x : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  rw [le_div_iff₀ hdR]
  have h : fdiv x d * d ≤ x := by
    unfold fdiv
    have hmod := Int.emod_nonneg x (ne_of_gt hd)
    have hdiv := Int.ediv_add_emod x d
    change d * x.ediv d + x % d = x at hdiv
    nlinarith
  exact_mod_cast h

lemma div_le_cdiv {x d : Int} (hd : 0 < d) : (x : ℝ) / (d : ℝ) ≤ ((cdiv x d : Int) : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  rw [div_le_iff₀ hdR]
  have h : x ≤ cdiv x d * d := by
    unfold cdiv
    have hmod := Int.emod_nonneg (-x) (ne_of_gt hd)
    have hdiv := Int.ediv_add_emod (-x) d
    change d * (-x).ediv d + (-x) % d = -x at hdiv
    nlinarith
  exact_mod_cast h

/-- A fixed-point interval `[lo / S, hi / S]`. -/
structure FPInterval where
  lo : Int
  hi : Int

def FPInterval.mem (I : FPInterval) (x : ℝ) : Prop :=
  (I.lo : ℝ) / SCALER ≤ x ∧ x ≤ (I.hi : ℝ) / SCALER

def fpAdd (a b : FPInterval) : FPInterval := ⟨a.lo + b.lo, a.hi + b.hi⟩
def fpSub (a b : FPInterval) : FPInterval := ⟨a.lo - b.hi, a.hi - b.lo⟩
def fpScale (k : Int) (a : FPInterval) : FPInterval :=
  if 0 ≤ k then ⟨k * a.lo, k * a.hi⟩ else ⟨k * a.hi, k * a.lo⟩

def fpMul (a b : FPInterval) : FPInterval :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨fdiv (min (min p1 p2) (min p3 p4)) SCALE,
   cdiv (max (max p1 p2) (max p3 p4)) SCALE⟩

def fpSq (a : FPInterval) : FPInterval :=
  if 0 ≤ a.lo then ⟨fdiv (a.lo * a.lo) SCALE, cdiv (a.hi * a.hi) SCALE⟩
  else if a.hi ≤ 0 then ⟨fdiv (a.hi * a.hi) SCALE, cdiv (a.lo * a.lo) SCALE⟩
  else
    let m := max (-a.lo) a.hi
    ⟨0, cdiv (m * m) SCALE⟩

def sinLoNonneg (n : Int) : Int :=
  n - cdiv (n ^ 3) (6 * SCALE ^ 2)
    + fdiv (n ^ 5) (120 * SCALE ^ 4)
    - cdiv (n ^ 7) (5040 * SCALE ^ 6)

def sinHiNonneg (n : Int) : Int :=
  n - fdiv (n ^ 3) (6 * SCALE ^ 2)
    + cdiv (n ^ 5) (120 * SCALE ^ 4)
    - fdiv (n ^ 7) (5040 * SCALE ^ 6)
    + cdiv (n ^ 9) (362880 * SCALE ^ 8)

def sinLo (n : Int) : Int := if 0 ≤ n then sinLoNonneg n else -sinHiNonneg (-n)
def sinHi (n : Int) : Int := if 0 ≤ n then sinHiNonneg n else -sinLoNonneg (-n)

def fpSin (a : FPInterval) : FPInterval := ⟨sinLo a.lo, sinHi a.hi⟩

/-! ### 4. Soundness Theorems for Fixed-Point Interval Operations -/

lemma mem_add {a b : FPInterval} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (fpAdd a b).mem (x + y) := by
  unfold FPInterval.mem fpAdd at *
  push_cast
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, add_div (a.lo : ℝ) (b.lo : ℝ) SCALER,
                             add_div (a.hi : ℝ) (b.hi : ℝ) SCALER]

lemma mem_sub {a b : FPInterval} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (fpSub a b).mem (x - y) := by
  unfold FPInterval.mem fpSub at *
  push_cast
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, sub_div (a.lo : ℝ) (b.hi : ℝ) SCALER,
                             sub_div (a.hi : ℝ) (b.lo : ℝ) SCALER]

lemma mem_scale {k : Int} {a : FPInterval} {x : ℝ} (hx : a.mem x) :
    (fpScale k a).mem ((k : ℝ) * x) := by
  unfold FPInterval.mem fpScale at *
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte]; push_cast
    have hkR : (0 : ℝ) ≤ (k : ℝ) := Int.cast_nonneg.mpr hk
    constructor
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hx.1 hkR
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hx.2 hkR
  · simp only [hk, ↓reduceIte]; push_cast
    have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk)
    constructor
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hx.2 hkR
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hx.1 hkR

lemma mem_mul {a b : FPInterval} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (fpMul a b).mem (x * y) := by
  unfold FPInterval.mem fpMul at *
  have hS : (0 : ℝ) < SCALER := by norm_num [SCALER, SCALE]
  have hS_int : (0 : Int) < SCALE := by decide
  have hx1 : (a.lo : ℝ) ≤ x * SCALER := (div_le_iff₀ hS).mp hx.1
  have hx2 : x * SCALER ≤ (a.hi : ℝ) := (le_div_iff₀ hS).mp hx.2
  have hy1 : (b.lo : ℝ) ≤ y * SCALER := (div_le_iff₀ hS).mp hy.1
  have hy2 : y * SCALER ≤ (b.hi : ℝ) := (le_div_iff₀ hS).mp hy.2
  have hmin : ((min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) : Int) : ℝ) ≤
      (x * SCALER) * (y * SCALER) := by
    have hm1 : ((min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) : Int) : ℝ) ≤ (a.lo : ℝ) * (b.lo : ℝ) := by
      exact_mod_cast le_trans (min_le_left _ _) (min_le_left _ _)
    have hm2 : ((min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) : Int) : ℝ) ≤ (a.lo : ℝ) * (b.hi : ℝ) := by
      exact_mod_cast le_trans (min_le_left _ _) (min_le_right _ _)
    have hm3 : ((min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) : Int) : ℝ) ≤ (a.hi : ℝ) * (b.lo : ℝ) := by
      exact_mod_cast le_trans (min_le_right _ _) (min_le_left _ _)
    have hm4 : ((min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) : Int) : ℝ) ≤ (a.hi : ℝ) * (b.hi : ℝ) := by
      exact_mod_cast le_trans (min_le_right _ _) (min_le_right _ _)
    rcases le_total 0 (y * SCALER) with hy0 | hy0
    · have h1 := mul_le_mul_of_nonneg_right hx1 hy0
      rcases le_total 0 (a.lo : ℝ) with ha0 | ha0
      · linarith [mul_le_mul_of_nonneg_left hy1 ha0]
      · linarith [mul_le_mul_of_nonpos_left hy2 ha0]
    · have h1 := mul_le_mul_of_nonpos_right hx2 hy0
      rcases le_total 0 (a.hi : ℝ) with ha0 | ha0
      · linarith [mul_le_mul_of_nonneg_left hy1 ha0]
      · linarith [mul_le_mul_of_nonpos_left hy2 ha0]
  have hmax : (x * SCALER) * (y * SCALER) ≤
      ((max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) : Int) : ℝ) := by
    have hm1 : (a.lo : ℝ) * (b.lo : ℝ) ≤ ((max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) : Int) : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
    have hm2 : (a.lo : ℝ) * (b.hi : ℝ) ≤ ((max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) : Int) : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
    have hm3 : (a.hi : ℝ) * (b.lo : ℝ) ≤ ((max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) : Int) : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
    have hm4 : (a.hi : ℝ) * (b.hi : ℝ) ≤ ((max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) : Int) : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
    rcases le_total 0 (y * SCALER) with hy0 | hy0
    · have h1 := mul_le_mul_of_nonneg_right hx2 hy0
      rcases le_total 0 (a.hi : ℝ) with ha0 | ha0
      · linarith [mul_le_mul_of_nonneg_left hy2 ha0]
      · linarith [mul_le_mul_of_nonpos_left hy1 ha0]
    · have h1 := mul_le_mul_of_nonpos_right hx1 hy0
      rcases le_total 0 (a.lo : ℝ) with ha0 | ha0
      · linarith [mul_le_mul_of_nonneg_left hy2 ha0]
      · linarith [mul_le_mul_of_nonpos_left hy1 ha0]
  constructor
  · have hfd := fdiv_le_div (x := min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))) hS_int
    rw [div_le_iff₀ hS]
    calc ((fdiv _ SCALE : Int) : ℝ) ≤ _ / SCALER := hfd
      _ ≤ ((x * SCALER) * (y * SCALER)) / SCALER := div_le_div_of_nonneg_right hmin (le_of_lt hS)
      _ = x * y * SCALER := by field_simp; ring
  · have hcd := div_le_cdiv (x := max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))) hS_int
    rw [le_div_iff₀ hS]
    calc x * y * SCALER = ((x * SCALER) * (y * SCALER)) / SCALER := by field_simp; ring
      _ ≤ _ / SCALER := div_le_div_of_nonneg_right hmax (le_of_lt hS)
      _ ≤ ((cdiv _ SCALE : Int) : ℝ) := hcd

lemma mem_sq {a : FPInterval} {x : ℝ} (hx : a.mem x) : (fpSq a).mem (x ^ 2) := by
  unfold FPInterval.mem fpSq at *
  have hS : (0 : ℝ) < SCALER := by norm_num [SCALER, SCALE]
  have hS_int : (0 : Int) < SCALE := by decide
  have hx1 : (a.lo : ℝ) ≤ x * SCALER := (div_le_iff₀ hS).mp hx.1
  have hx2 : x * SCALER ≤ (a.hi : ℝ) := (le_div_iff₀ hS).mp hx.2
  by_cases h1 : 0 ≤ a.lo
  · simp only [h1, ↓reduceIte]
    have h1R : (0 : ℝ) ≤ (a.lo : ℝ) := Int.cast_nonneg.mpr h1
    constructor
    · rw [div_le_iff₀ hS]
      have hfd := fdiv_le_div (x := a.lo * a.lo) hS_int
      have hsq : ((a.lo * a.lo : Int) : ℝ) ≤ (x * SCALER) * (x * SCALER) := by
        push_cast; nlinarith
      calc ((fdiv (a.lo * a.lo) SCALE : Int) : ℝ)
          ≤ ((a.lo * a.lo : Int) : ℝ) / SCALER := hfd
        _ ≤ ((x * SCALER) * (x * SCALER)) / SCALER := div_le_div_of_nonneg_right hsq (le_of_lt hS)
        _ = x ^ 2 * SCALER := by field_simp; ring
    · rw [le_div_iff₀ hS]
      have hcd := div_le_cdiv (x := a.hi * a.hi) hS_int
      have hsq : (x * SCALER) * (x * SCALER) ≤ ((a.hi * a.hi : Int) : ℝ) := by
        push_cast; nlinarith
      calc x ^ 2 * SCALER = ((x * SCALER) * (x * SCALER)) / SCALER := by field_simp; ring
        _ ≤ ((a.hi * a.hi : Int) : ℝ) / SCALER := div_le_div_of_nonneg_right hsq (le_of_lt hS)
        _ ≤ ((cdiv (a.hi * a.hi) SCALE : Int) : ℝ) := hcd
  · by_cases h2 : a.hi ≤ 0
    · simp only [h1, h2, ↓reduceIte]
      have h2R : (a.hi : ℝ) ≤ 0 := Int.cast_nonpos.mpr h2
      constructor
      · rw [div_le_iff₀ hS]
        have hfd := fdiv_le_div (x := a.hi * a.hi) hS_int
        have hsq : ((a.hi * a.hi : Int) : ℝ) ≤ (x * SCALER) * (x * SCALER) := by
          push_cast; nlinarith
        calc ((fdiv (a.hi * a.hi) SCALE : Int) : ℝ)
            ≤ ((a.hi * a.hi : Int) : ℝ) / SCALER := hfd
          _ ≤ ((x * SCALER) * (x * SCALER)) / SCALER := div_le_div_of_nonneg_right hsq (le_of_lt hS)
          _ = x ^ 2 * SCALER := by field_simp; ring
      · rw [le_div_iff₀ hS]
        have hcd := div_le_cdiv (x := a.lo * a.lo) hS_int
        have hsq : (x * SCALER) * (x * SCALER) ≤ ((a.lo * a.lo : Int) : ℝ) := by
          push_cast; nlinarith
        calc x ^ 2 * SCALER = ((x * SCALER) * (x * SCALER)) / SCALER := by field_simp; ring
          _ ≤ ((a.lo * a.lo : Int) : ℝ) / SCALER := div_le_div_of_nonneg_right hsq (le_of_lt hS)
          _ ≤ ((cdiv (a.lo * a.lo) SCALE : Int) : ℝ) := hcd
    · simp only [h1, h2, ↓reduceIte]
      constructor
      · simp only [Int.cast_zero, zero_div]; exact sq_nonneg x
      · rw [le_div_iff₀ hS]
        let m := max (-a.lo) a.hi
        have hcd := div_le_cdiv (x := m * m) hS_int
        have hm1 : -(m : ℝ) ≤ x * SCALER := by
          have : -(a.lo : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left (-a.lo) a.hi
          linarith
        have hm2 : x * SCALER ≤ (m : ℝ) := by
          have : (a.hi : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right (-a.lo) a.hi
          linarith
        have hsq : (x * SCALER) * (x * SCALER) ≤ ((m * m : Int) : ℝ) := by
          have : (x * SCALER) * (x * SCALER) ≤ (m : ℝ) * (m : ℝ) := by nlinarith
          exact_mod_cast this
        calc x ^ 2 * SCALER = ((x * SCALER) * (x * SCALER)) / SCALER := by field_simp; ring
          _ ≤ ((m * m : Int) : ℝ) / SCALER := div_le_div_of_nonneg_right hsq (le_of_lt hS)
          _ ≤ ((cdiv (m * m) SCALE : Int) : ℝ) := hcd

lemma sinLoNonneg_le_sin {n : Int} (hn : 0 ≤ n) :
    ((sinLoNonneg n : Int) : ℝ) / SCALER ≤ Real.sin ((n : ℝ) / SCALER) := by
  have hS : (0 : ℝ) < SCALER := by norm_num [SCALER, SCALE]
  have hx : 0 ≤ (n : ℝ) / SCALER := div_nonneg (Int.cast_nonneg.mpr hn) (le_of_lt hS)
  have htay := sin_ge_p7 hx
  have h3 := div_le_cdiv (x := n ^ 3) (d := 6 * SCALE ^ 2) (by decide)
  have h5 := fdiv_le_div (x := n ^ 5) (d := 120 * SCALE ^ 4) (by decide)
  have h7 := div_le_cdiv (x := n ^ 7) (d := 5040 * SCALE ^ 6) (by decide)
  rw [div_le_iff₀ hS]
  unfold sinLoNonneg
  push_cast at h3 h5 h7 ⊢
  have hmul : (n : ℝ) - (n : ℝ) ^ 3 / (6 * (1000000 : ℝ) ^ 2) + (n : ℝ) ^ 5 / (120 * (1000000 : ℝ) ^ 4) -
      (n : ℝ) ^ 7 / (5040 * (1000000 : ℝ) ^ 6) ≤ Real.sin ((n : ℝ) / (1000000 : ℝ)) * (1000000 : ℝ) := by
    have := mul_le_mul_of_nonneg_right htay (le_of_lt hS)
    dsimp only [SCALER, SCALE] at this
    push_cast at this
    convert this using 1; field_simp; ring
  dsimp only [SCALER, SCALE] at hmul ⊢
  push_cast at h3 h5 h7 ⊢
  linarith

lemma sin_le_sinHiNonneg {n : Int} (hn : 0 ≤ n) :
    Real.sin ((n : ℝ) / SCALER) ≤ ((sinHiNonneg n : Int) : ℝ) / SCALER := by
  have hS : (0 : ℝ) < SCALER := by norm_num [SCALER, SCALE]
  have hx : 0 ≤ (n : ℝ) / SCALER := div_nonneg (Int.cast_nonneg.mpr hn) (le_of_lt hS)
  have htay := sin_le_p9 hx
  have h3 := fdiv_le_div (x := n ^ 3) (d := 6 * SCALE ^ 2) (by decide)
  have h5 := div_le_cdiv (x := n ^ 5) (d := 120 * SCALE ^ 4) (by decide)
  have h7 := fdiv_le_div (x := n ^ 7) (d := 5040 * SCALE ^ 6) (by decide)
  have h9 := div_le_cdiv (x := n ^ 9) (d := 362880 * SCALE ^ 8) (by decide)
  rw [le_div_iff₀ hS]
  unfold sinHiNonneg
  push_cast at h3 h5 h7 h9 ⊢
  have hmul : Real.sin ((n : ℝ) / (1000000 : ℝ)) * (1000000 : ℝ) ≤
      (n : ℝ) - (n : ℝ) ^ 3 / (6 * (1000000 : ℝ) ^ 2) + (n : ℝ) ^ 5 / (120 * (1000000 : ℝ) ^ 4) -
      (n : ℝ) ^ 7 / (5040 * (1000000 : ℝ) ^ 6) + (n : ℝ) ^ 9 / (362880 * (1000000 : ℝ) ^ 8) := by
    have := mul_le_mul_of_nonneg_right htay (le_of_lt hS)
    dsimp only [SCALER, SCALE] at this
    push_cast at this
    convert this using 1; field_simp; ring
  dsimp only [SCALER, SCALE] at hmul ⊢
  push_cast at h3 h5 h7 h9 ⊢
  linarith

lemma sinLo_le_sin (n : Int) : ((sinLo n : Int) : ℝ) / SCALER ≤ Real.sin ((n : ℝ) / SCALER) := by
  unfold sinLo
  by_cases hn : 0 ≤ n
  · simp only [hn, ↓reduceIte]; exact sinLoNonneg_le_sin hn
  · simp only [hn, ↓reduceIte]
    have hnn : 0 ≤ -n := by omega
    have h := sin_le_sinHiNonneg hnn
    push_cast at h ⊢
    rw [neg_div, Real.sin_neg] at h
    rw [neg_div]
    linarith

lemma sin_le_sinHi (n : Int) : Real.sin ((n : ℝ) / SCALER) ≤ ((sinHi n : Int) : ℝ) / SCALER := by
  unfold sinHi
  by_cases hn : 0 ≤ n
  · simp only [hn, ↓reduceIte]; exact sin_le_sinHiNonneg hn
  · simp only [hn, ↓reduceIte]
    have hnn : 0 ≤ -n := by omega
    have h := sinLoNonneg_le_sin hnn
    push_cast at h ⊢
    rw [neg_div, Real.sin_neg] at h
    rw [neg_div]
    linarith

/-- Soundness of `fpSin` on `[-1.2, 1.2] ⊆ [-π/2, π/2]` where `Real.sin` is increasing. -/
lemma mem_sin {a : FPInterval} {x : ℝ} (hx : a.mem x)
    (hlo : -1200000 ≤ a.lo) (hhi : a.hi ≤ 1200000) :
    (fpSin a).mem (Real.sin x) := by
  have hpi : (1.2 : ℝ) ≤ Real.pi / 2 := by
    have := Real.pi_gt_three; linarith
  have ha_lo : -(Real.pi / 2) ≤ (a.lo : ℝ) / SCALER := by
    have : (-1200000 : ℝ) / SCALER ≤ (a.lo : ℝ) / SCALER :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlo) (by norm_num [SCALER, SCALE])
    norm_num [SCALER, SCALE] at this; linarith
  have ha_hi : (a.hi : ℝ) / SCALER ≤ Real.pi / 2 := by
    have : (a.hi : ℝ) / SCALER ≤ (1200000 : ℝ) / SCALER :=
      div_le_div_of_nonneg_right (by exact_mod_cast hhi) (by norm_num [SCALER, SCALE])
    norm_num [SCALER, SCALE] at this; linarith
  unfold FPInterval.mem fpSin at *
  constructor
  · exact le_trans (sinLo_le_sin a.lo)
      (Real.sin_le_sin_of_le_of_le_pi_div_two ha_lo (le_trans hx.2 ha_hi) hx.1)
  · exact le_trans
      (Real.sin_le_sin_of_le_of_le_pi_div_two (le_trans ha_lo hx.1) ha_hi hx.2)
      (sin_le_sinHi a.hi)

end DroopMicrogrid.SinBounds
