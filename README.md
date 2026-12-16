# Projective Rational Lyapunov Envelopes for Droop-Controlled Microgrids

[![Lean 4 CI](https://github.com/joshua-d-marcus/projective-lyapunov-microgrids/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/joshua-d-marcus/projective-lyapunov-microgrids/actions/workflows/lean_action_ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.16.0-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

Machine-checked **Lean 4 / Mathlib4 (`v4.16.0`)** formalization—**zero `sorry`, zero `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**—accompanying the preprint [`paper/marcus_2026_projective_lyapunov_microgrids.pdf`](paper/marcus_2026_projective_lyapunov_microgrids.pdf).

Repository: <https://github.com/joshua-d-marcus/projective-lyapunov-microgrids>

## Formalization Scope & Trust Boundary

Inside the Lean 4 kernel, the two certificates (`certified_3bus_envelope` and `certified_2nd_order_envelope`) formally verify all pointwise Lyapunov inequalities on $\mathbb{R}^2$:
- Equilibrium membership and $V(x^*) = 0$;
- Strict positivity $V(x) > 0$ on $\Omega_c \setminus \{x^*\}$;
- Sublevel inclusion `h_sublevel` ($x \in \Omega_c \implies V(x) \le c$) and safety polytope containment $\Omega_c \subseteq \mathcal{S}$ via exact rational S-lemma SOS witnesses;
- $\Omega_c$ is exactly the sublevel set: `omega_iff_sublevel` and `omega2_iff_sublevel` prove $x \in \Omega_c \iff L(x) > 0 \wedge V(x) \le c$ for each benchmark. (The generic structures `CertifiedEnvelope3` / `CertifiedSecondOrder` take `inOmega` as a parameter and require only $\Omega \subseteq \{V \le c\}$; the exact characterization is proved for the two benchmark instances, not by the structures themselves.)
- Quotient-rule partial derivatives tied directly to $V$ via Mathlib `HasDerivAt` (`h_dVdu1`, `h_dVdu2` and `h_dVd1`, `h_dVd2`);
- Strict Lie-derivative decay $\nabla V(x) \cdot f(x) < 0$ on $\Omega_c \setminus \{x^*\}$ via an analytic Taylor–Lagrange proof near $x^*$ and a kernel-verified fixed-point `Int` interval tree (`by decide`).

**Outside Lean 4:** ODE trajectory existence/uniqueness, forward invariance of $\Omega_c$, asymptotic convergence $x(t) \to x^*$ (standard Picard–Lindelöf and Lyapunov direct method), 2D area integrals, and the general-dimension ellipsoid ceiling (Theorem 3.1 / Corollary 3.2 in the paper; Lean formalizes only the benchmark-specific symmetrized-box linear inclusions `symmetrized_obstruction` and `symmetrized_obstruction_2nd`).

## Verified 2D Proof-of-Concept Benchmarks

1. **Benchmark 1 (`ProjectiveCertificate.lean`) — 3-Bus Cyclic First-Order Droop Ring (Warm-Up)**
   - Equilibrium $u^* = (9/10, 1/5)$, safe polytope $\mathcal{S} = \{|u_1|, |u_2|, |u_1 - u_2| \le 6/5\}$ ($\operatorname{Area}(\mathcal{S}) = 4.32$).
   - *Note:* On this uniform first-order model, simpler Nagumo / $\ell_\infty$ box invariance already certifies $100\%$ of $\mathcal{S}$. Benchmark 1 isolates the single-quadratic symmetry ceiling ($\frac{3\pi}{20} \approx 0.4712$, paper Thm 3.1 / Cor 3.2; box inclusion in Lean via `symmetrized_obstruction`).
   - Certifies the projective rational envelope $V_{\text{proj}}(u) \le 19/50$ (area $2.6948$, $62.38\%$ of $\mathcal{S}$, $5.72\times$ the single-quadratic ceiling) with `HasDerivAt` partial derivatives and **strict** decay $\dot{V}(u) < 0$ via 6 exact rational S-lemma SOS witnesses and a 342-leaf `Int` interval tree (`by decide`).

2. **Benchmark 2 (`SecondOrderCertificate.lean`) — 2-Bus Second-Order Virtual-Inertia Droop Inverter**
   - Swing / low-pass-filtered droop model $M\ddot{\delta} + D\dot{\delta} = P^* - B\sin\delta$ ($M=1, D=3/2, B=1, \delta^*=9/10, \omega^*=0$, damping ratio $\zeta \approx 0.95$) on the **non-invariant** safe box $\mathcal{S} = [-6/5, 6/5]^2$ ($\operatorname{Area}(\mathcal{S}) = 5.76$, where Nagumo $\ell_\infty$ polytopic invariance fails).
   - Single-quadratic ceiling $\frac{9\pi}{25} \approx 1.1310$ (paper Thm 3.1 / Cor 3.2; box inclusion in Lean via `symmetrized_obstruction_2nd`).
   - Certifies the projective rational envelope $V_2(\delta, \omega) \le 12/25$ (area $2.4615$, $42.73\%$ of $\mathcal{S}$, $2.18\times$ the single-quadratic ceiling and $12.6\times$ classical energy) with `HasDerivAt` partial derivatives and **strict** decay $\dot{V}_2 < 0$ via 5 exact rational S-lemma SOS witnesses and a chunked 3,675-leaf `Int` interval tree (`by decide`, 46 chunks).

## Reproducing the Verification Locally

```bash
# 1. Fetch prebuilt Mathlib4 cache and run full Lean 4 kernel verification:
lake exe cache get
lake build

# 2. (Optional) Run the independent Python stdlib verifiers & deterministic tree generators:
python3 scripts/certify_lyapunov.py --emit-lean CertTree.lean
python3 scripts/certify_second_order.py --emit-lean CertTree2ndOrder.lean
```

The main theorems report strictly the three standard Lean 4 axioms:
```text
'DroopMicrogrid.Benchmark3Bus.certified_3bus_envelope' depends on axioms: [propext, Classical.choice, Quot.sound]
'DroopMicrogrid.Benchmark3Bus.symmetrized_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'DroopMicrogrid.SecondOrder.certified_2nd_order_envelope' depends on axioms: [propext, Classical.choice, Quot.sound]
'DroopMicrogrid.SecondOrder.symmetrized_obstruction_2nd' depends on axioms: [propext, Classical.choice, Quot.sound]
'DroopMicrogrid.Benchmark3Bus.omega_iff_sublevel' depends on axioms: [propext, Classical.choice, Quot.sound]
'DroopMicrogrid.SecondOrder.omega2_iff_sublevel' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Repository Contents

- `paper/marcus_2026_projective_lyapunov_microgrids.pdf` — Accompanying preprint.
- `Spec.lean` — Formal specification `CertifiedEnvelope3` (including Mathlib `HasDerivAt` fields and strict `h_lie_neg : dV/dt < 0`).
- `SinBounds.lean` — Verified Taylor–Lagrange bounds on $\sin/\cos$ and sound fixed-point `Int` interval arithmetic.
- `CertTree.lean`, `ProjectiveCertificate.lean` — Benchmark 1 proof tree and Lean 4 certificate.
- `CertTree2ndOrder.lean`, `SecondOrderCertificate.lean` — Benchmark 2 chunked proof tree and Lean 4 certificate.
- `scripts/certify_lyapunov.py`, `scripts/certify_second_order.py` — Independent Python stdlib exact-rational SOS verifiers and deterministic Lean tree generators.
- `.github/workflows/lean_action_ci.yml` — GitHub Actions CI workflow running `lake build`, enforcing the standard-axioms audit, and running both Python verifiers.
- `lean-toolchain`, `lakefile.lean`, `lake-manifest.json` — Pins Lean 4 & Mathlib4 `v4.16.0`.
- `LICENSE` — MIT License.

## License

Released under the [MIT License](LICENSE).
