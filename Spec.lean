import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Corrected Specification: Cyclic Droop-Controlled Microgrid Stability Envelope

Fixes two formalization subtleties in the initial stub:
1. **Shift-invariance quotient**: The lossless droop vector field
   `D_i θ̇_i = P_i* - ∑_j B_ij sin(θ_i - θ_j)` is invariant under uniform
   phase shifts `θ ↦ θ + α · 1`. Working in reduced coordinates
   `u_i = θ_i - θ_{N-1}` (`i : Fin (N - 1)`) removes the zero-eigenvalue
   neutral direction so strict positivity `V u > 0` for `u ≠ u_eq` is well-posed.
2. **Compact Region of Attraction**: Nonlinear/rational Lyapunov functions may
   have poles or disconnected sublevel components far outside the safe polytope.
   A `CertifiedEnvelope` therefore pairs `V` with a compact predicate `inOmega`
   (e.g., the polynomial inequality `Δuᵀ Q Δu ≤ c (1 - wᵀ Δu)`) containing `u_eq`.
-/

namespace DroopMicrogrid

/-- Reduced 3-bus cyclic ring coordinates:
    `u₁ = θ₀ - θ₂`, `u₂ = θ₁ - θ₂`, so `θ₀ - θ₁ = u₁ - u₂`. -/
structure Ring3Params where
  B01 : ℝ
  B12 : ℝ
  B20 : ℝ
  D0 : ℝ
  D1 : ℝ
  D2 : ℝ
  u1_eq : ℝ
  u2_eq : ℝ
  gamma_max : ℝ
  hB01 : 0 < B01
  hB12 : 0 < B12
  hB20 : 0 < B20
  hD0 : 0 < D0
  hD1 : 0 < D1
  hD2 : 0 < D2
  hgamma : 0 < gamma_max ∧ gamma_max < Real.pi / 2

/-- Equilibrium power injections determined by `u_eq = (u1_eq, u2_eq)`. -/
noncomputable def P0_star (p : Ring3Params) : ℝ :=
  p.B01 * Real.sin (p.u1_eq - p.u2_eq) + p.B20 * Real.sin p.u1_eq

noncomputable def P1_star (p : Ring3Params) : ℝ :=
  -p.B01 * Real.sin (p.u1_eq - p.u2_eq) + p.B12 * Real.sin p.u2_eq

noncomputable def P2_star (p : Ring3Params) : ℝ :=
  -p.B12 * Real.sin p.u2_eq - p.B20 * Real.sin p.u1_eq

/-- Reduced-coordinate droop vector field `(u̇₁, u̇₂) = (θ̇₀ - θ̇₂, θ̇₁ - θ̇₂)`. -/
noncomputable def f1 (p : Ring3Params) (u1 u2 : ℝ) : ℝ :=
  (P0_star p - p.B01 * Real.sin (u1 - u2) - p.B20 * Real.sin u1) / p.D0 -
  (P2_star p + p.B12 * Real.sin u2 + p.B20 * Real.sin u1) / p.D2

noncomputable def f2 (p : Ring3Params) (u1 u2 : ℝ) : ℝ :=
  (P1_star p + p.B01 * Real.sin (u1 - u2) - p.B12 * Real.sin u2) / p.D1 -
  (P2_star p + p.B12 * Real.sin u2 + p.B20 * Real.sin u1) / p.D2

/-- Hard edge-angle saturation polytope (hexagon in `(u1, u2)`):
    `|θ₀ - θ₂| ≤ γ_max`, `|θ₁ - θ₂| ≤ γ_max`, `|θ₀ - θ₁| ≤ γ_max`. -/
def inSafePolytope (p : Ring3Params) (u1 u2 : ℝ) : Prop :=
  |u1| ≤ p.gamma_max ∧ |u2| ≤ p.gamma_max ∧ |u1 - u2| ≤ p.gamma_max

/-- A certified Region of Attraction `Ω` for a 3-bus cyclic microgrid. -/
structure CertifiedEnvelope3 (p : Ring3Params) where
  V : ℝ → ℝ → ℝ
  dVdu1 : ℝ → ℝ → ℝ
  dVdu2 : ℝ → ℝ → ℝ
  c : ℝ
  hc : 0 < c
  inOmega : ℝ → ℝ → Prop
  h_eq_in : inOmega p.u1_eq p.u2_eq
  h_eq_zero : V p.u1_eq p.u2_eq = 0
  h_pos : ∀ u1 u2, inOmega u1 u2 → (u1 ≠ p.u1_eq ∨ u2 ≠ p.u2_eq) → 0 < V u1 u2
  h_sublevel : ∀ u1 u2, inOmega u1 u2 → V u1 u2 ≤ c
  h_safe : ∀ u1 u2, inOmega u1 u2 → inSafePolytope p u1 u2
  h_dVdu1 : ∀ u1 u2, inOmega u1 u2 → HasDerivAt (fun x => V x u2) (dVdu1 u1 u2) u1
  h_dVdu2 : ∀ u1 u2, inOmega u1 u2 → HasDerivAt (fun y => V u1 y) (dVdu2 u1 u2) u2
  h_lie_neg : ∀ u1 u2, inOmega u1 u2 → (u1 ≠ p.u1_eq ∨ u2 ≠ p.u2_eq) →
    dVdu1 u1 u2 * f1 p u1 u2 + dVdu2 u1 u2 * f2 p u1 u2 < 0

end DroopMicrogrid
