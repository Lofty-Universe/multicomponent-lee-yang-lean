# Formalization of "A Multicomponent Lee–Yang Theorem" in Lean 4

This repository contains a complete Lean 4 / Mathlib formalization of the paper:

> **A Multicomponent Lee–Yang Theorem**  
> Yuxuan Sun (Qiuzhen College, Tsinghua University)

All main theorems, corollaries, lemmas, and sharpness counterexamples in the manuscript are formally verified in Lean 4 (`v4.32.0`) with **zero `sorry`s** and **zero custom axioms**—every audited declaration depends solely on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Theorem-to-Lean Mapping

The top-level audit module [`src/AuditLeeYangSharpCRepaired.lean`](src/AuditLeeYangSharpCRepaired.lean) checks `#print axioms` across all 44 root declarations covering the entire paper:

| Paper Result | Description | Key Lean Declarations | Source Module |
| :--- | :--- | :--- | :--- |
| **Theorem 1** (`thm:main`) | Multicomponent Lee–Yang theorem under maximum coupling and hypotheses (i)–(iii), including absolute convergence for all complex fields, analyticity, and zero-freeness on $\mathcal{D}^V$ | `LeeYangMainNew.source_main_max`, `LeeYangMainNew.source_absolute`, `LeeYangGeneralBridge.source_bridge_general`, `LeeYangBridgeMainJoin.source_main_absolute_identity` | `src/LeeYangMainNew.lean`, `src/LeeYangGeneralBridge.lean`, `src/LeeYangBridgeMainJoin.lean` |
| **Theorem 1** (`thm:main`, eq. `eq:mom`) | Sufficient Gaussian moment condition ($\beta > \kappa := \frac{1}{2}\|A\|_{\mathrm{op}}$) | `LeeYangMainStrict.source_strict_conditions`, `LeeYangMainStrict.source_strict_main` | `src/LeeYangMainStrict.lean` |
| **Corollary 1** (`cor:sphere`) | Spherical spins on $R_i \mathbb{S}^{N-1}$ | `LeeYangSphereNew.source_sphere_new`, `LeeYangSphereNew.source_sphere_LY`, `LeeYangSphereBesselActual.source_product` | `src/LeeYangSphereNew.lean`, `src/LeeYangSphereBesselActual.lean` |
| **Corollary 2** (`cor:radial`) | Finite convolutions of radial single-spin measures (site-dependent $C_i$, $\max_{i\in V} C_i$, and all $c \ge 0$) | `LeeYangRadialNew.source_radial_max`, `LeeYangRadialNew.source_radial_max_weight`, `LeeYangRadialNew.source_radial_all_weight` | `src/LeeYangRadialNew.lean` |
| **Lemma 1** (`lem:avg`) | Gaussian averaging lemma for class $\mathcal{L}$ | `LeeYangAverageSource.source_avg` | `src/LeeYangAverageSource.lean` |
| **Lemma 2** (`lem:weights`) | Single-spin Hadamard factorization into $\mathcal{L}$ and downward monotonicity of admissible weights | `LeeYangRadialUnconditional.source_class`, `LeeYangRadialUnconditional.source_weights`, `LeeYangHadamardFinal.source_order_one` | `src/LeeYangRadialUnconditional.lean`, `src/LeeYangHadamardFinal.lean` |
| **Fact 1** (`fact:change`) | Changing the hyperbolicity direction in an open convex cone | `LeeYangChangeDirection.source_change` | `src/LeeYangChangeDirection.lean` |
| **Lemma 3** (`lem:heat`) | Real-rootedness and simplicity under the second-order differential operator $e^{sL}$ | `LeeYangHeatOriginal.source_heat` | `src/LeeYangHeatOriginal.lean` |
| **Proposition 1(a)** (`prop:sharp`) | Sharpness of the maximum coupling bound ($J_{11}=J_{22}=0$) | `LeeYangSharpABNew.source_coupling_sharp_new` | `src/LeeYangSharpABNew.lean` |
| **Proposition 1(b)** (`prop:sharp`) | Sharpness of the zero-free field domain $\mathcal{D}$ | `LeeYangSharpABNew.source_field_sharp_new` | `src/LeeYangSharpABNew.lean` |
| **Proposition 1(c)** (`prop:sharp`) | Sharpness of the Gaussian moment exponent ($0 < \beta < \kappa$, arbitrary nonnegative symmetric $A$) | `LeeYangSharpCFixed.source_below_every_matrix`, `LeeYangSharpCFixed.source_divergence` | `src/LeeYangSharpCFixed.lean` |
| **Proposition 1(d)** (`prop:sharp`) | Sharpness of the interaction-dependent test weight range (fixed dimension $N \ge 2$, arbitrary $\Lambda \ge 0$) | `LeeYangShellOriginal.source_shell_exact` | `src/LeeYangShellOriginal.lean` |

### Additional formalized results (not stated in the paper)

The audit root also covers results proved during the formalization that go beyond the published statements:

- **Endpoint moment criterion.** If $\beta = \kappa > 0$ in `eq:mom` and condition (iii) of Theorem 1 holds, the conclusion of Theorem 1 still holds: `LeeYangEndpointRefutation.source_endpoint_main` (with `LeeYangEndpointMoment.source_improve`, `LeeYangEndpointRefutation.source_uniform_improve`). Consequently no endpoint counterexample exists (`LeeYangSharpCRefuted.source_no_endpoint_counterexample`).
- **One-site subcritical counterexample** (special case of Proposition 1(c)): `LeeYangSharpOneSite.source_below_threshold_counterexample`.

Module names containing `Refutation`/`Refuted` are historical: they record that an earlier draft's endpoint version of Proposition 1(c) was false. The current paper states Proposition 1(c) only for $0 < \beta < \kappa$, which is exactly what `LeeYangSharpCFixed.source_below_every_matrix` proves.

> **Scope note on Corollary 1 (eq. `eq:bessel`):** Rather than building a separate special-function library for the printed $\Gamma / I_\lambda / J_\lambda$ notation, `LeeYangSphereBesselActual.source_product` and `LeeYangSphereNew.source_sphere_LY` directly formalize the exact spherical Laplace-transform reciprocal-root product factorization and the resulting $\mathrm{LY}_{\omega_i}(c)$ property for all $c \ge 0$.

---

## Repository Statistics & Audit Summary

- **Lean toolchain:** `leanprover/lean4:v4.32.0` (commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`)
- **Mathlib revision:** `81a5d257c8e410db227a6665ed08f64fea08e997` (pinned in `lakefile.toml` and `lake-manifest.json`)
- **Source size:** 308 `.lean` modules (~19,200 lines of Lean 4) in `src/`
- **Axioms:** All 44 distinct theorem roots in `AuditLeeYangSharpCRepaired` depend exclusively on `[propext, Classical.choice, Quot.sound]`; no `sorry` or extra axioms appear anywhere in `src/`.
- **Provenance:** Recorded compilation logs, SHA-256 receipts, module dependency graph, and topological build order are stored in `audit/`. See [`audit/logs/AuditLeeYangSharpCRepaired.log`](audit/logs/AuditLeeYangSharpCRepaired.log) for the complete axiom check output.

---

## Reproducing the Verification

1. Install [elan](https://github.com/leanprover/elan) (which will automatically provision `leanprover/lean4:v4.32.0` from `lean-toolchain`).
2. Fetch the pinned Mathlib precompiled cache for the required external imports:
   ```bash
   lake exe cache get $(cat audit/EXTERNAL_IMPORTS.txt)
   ```
3. Run the verification script from the repository root:
   ```bash
   bash build.sh
   ```

`build.sh` verifies the exact Lean commit hash, compiles all 308 modules in topological order (`audit/BUILD_ORDER.txt`), fails immediately on any `sorryAx` or compiler error, and checks that all 44 audit roots in `AuditLeeYangSharpCRepaired` use only standard Lean axioms.

---

## Directory Structure

```text
.
├── src/                        # 308 Lean 4 source files (0 sorry, 0 custom axioms)
├── audit/
│   ├── BUILD_ORDER.txt         # Topological compilation order (308 modules)
│   ├── EXTERNAL_IMPORTS.txt    # 134 Mathlib imports for cache prefetching
│   ├── DEPENDENCY_GRAPH.json   # Local module dependency graph
│   ├── ROOTS.txt               # Top-level audit entry point
│   ├── SRC_SHA256SUMS.txt      # SHA-256 checksums for all 308 source files
│   ├── logs/                   # Per-module verification logs & axiom audit output
│   └── receipts/               # Per-module build receipts (source/olean/log hashes)
├── build.sh                    # End-to-end verification and axiom-audit script
├── lakefile.toml               # Lake package configuration (pinned Mathlib rev)
├── lake-manifest.json          # Exact dependency lockfile
├── lean-toolchain              # Pinned Lean 4 toolchain (v4.32.0)
├── CITATION.cff                # Citation metadata
└── LICENSE                     # Apache-2.0 License
```

---

## License

This formalization is released under the [Apache License 2.0](LICENSE).
