# Projective Rational Lyapunov Envelopes for Droop-Controlled Microgrids

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.16.0-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

Machine-checked **Lean 4 / Mathlib4 (`v4.16.0`)** formalization—**zero `sorry`, zero `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**—accompanying the preprint [`paper/marcus_2026_projective_lyapunov_microgrids.pdf`](paper/marcus_2026_projective_lyapunov_microgrids.pdf).

Repository: <https://github.com/joshua-d-marcus/projective-lyapunov-microgrids>

## Verified Benchmarks

1. **Benchmark 1 (`ProjectiveCertificate.lean`) — 3-Bus Cyclic First-Order Droop Ring**
   - Equilibrium $u^* = (9/10, 1/5)$, safe polytope $\mathcal{S} = \{|u_1|, |u_2|, |u_1 - u_2| \le 6/5\}$ ($\operatorname{Area}(\mathcal{S}) = 4.32$).
   - Proves the Universal Quadratic Obstruction (`symmetrized_obstruction`, ceiling $\frac{3\pi}{20} \approx 0.4712$).
   - Certifies the projective rational envelope $V_{\text{proj}}(u) \le 19/50$ (area $2.6948$, $62.38\%$ of $\mathcal{S}$, $+471.85\%$ over the quadratic ceiling) with **strict** Lie-derivative decay ($\dot{V}(u) < 0$ on $\Omega_c \setminus \{u^*\}$) via 6 exact rational S-lemma SOS witnesses and a 342-leaf kernel-verified fixed-point `Int` interval tree (`by decide`, $76.1\text{ s}$).

2. **Benchmark 2 (`SecondOrderCertificate.lean`) — 2-Bus Second-Order Virtual-Inertia Droop Inverter**
   - Swing / low-pass-filtered droop model $M\ddot{\delta} + D\dot{\delta} = P^* - B\sin\delta$ ($M=1, D=3/2, B=1, \delta^*=9/10, \omega^*=0$, damping ratio $\zeta \approx 0.95$) on the **non-invariant** safe box $\mathcal{S} = [-6/5, 6/5]^2$ ($\operatorname{Area}(\mathcal{S}) = 5.76$, where Nagumo $\ell_\infty$ polytopic invariance fails).
   - Proves the Universal Quadratic Obstruction (`symmetrized_obstruction_2nd`, ceiling $\frac{9\pi}{25} \approx 1.1310$).
   - Certifies the projective rational envelope $V_2(\delta, \omega) \le 12/25$ (area $2.4615$, $42.73\%$ of $\mathcal{S}$, $+117.65\%$ over the universal quadratic ceiling) with **strict** Lie-derivative decay ($\dot{V}_2 < 0$ on $\Omega_c \setminus \{x^*\}$) via 5 exact rational S-lemma SOS witnesses and a chunked 3,675-leaf kernel-verified fixed-point `Int` interval tree (`by decide`, 46 chunks, $167.8\text{ s}$).

## Reproducing the Verification Locally

```bash
# 1. Fetch prebuilt Mathlib4 cache and run full Lean 4 kernel verification:
lake exe cache get
lake build

# 2. (Optional) Run the independent Python synthesis & tree generators:
python3 scripts/certify_lyapunov.py
python3 scripts/certify_second_order.py --emit-lean CertTree2ndOrder.lean
```

All four main theorems report strictly the three standard Lean 4 axioms:
```text
'DroopMicrogrid.Benchmark3Bus.certified_3bus_envelope' depends on axioms: [propext, Classical.choice, Quot.sound]
'DroopMicrogrid.Benchmark3Bus.symmetrized_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'DroopMicrogrid.SecondOrder.certified_2nd_order_envelope' depends on axioms: [propext, Classical.choice, Quot.sound]
'DroopMicrogrid.SecondOrder.symmetrized_obstruction_2nd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Repository Contents

- `paper/marcus_2026_projective_lyapunov_microgrids.pdf` — Accompanying preprint.
- `Spec.lean` — Formal specification `CertifiedEnvelope3` (strict `h_lie_neg : dV/dt < 0`).
- `SinBounds.lean` — Verified Taylor–Lagrange bounds on $\sin/\cos$ and sound fixed-point `Int` interval arithmetic.
- `CertTree.lean`, `ProjectiveCertificate.lean` — Benchmark 1 proof tree and Lean 4 certificate.
- `CertTree2ndOrder.lean`, `SecondOrderCertificate.lean` — Benchmark 2 chunked proof tree and Lean 4 certificate.
- `scripts/certify_lyapunov.py`, `scripts/certify_second_order.py` — Independent Python synthesis and tree generators.
- `lean-toolchain`, `lakefile.lean` — Pins Lean 4 & Mathlib4 `v4.16.0`.

## License

Released under the [MIT License](LICENSE).
