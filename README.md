# Unconditional Disproof of Belardo–Cioabă–Koolen–Wang Problem 3.26 & Parity Classification of Gregory's Conjecture 3.25 (`FORM-21546`)

[![Verify Lean 4 Proof & Adversarial Traces](https://github.com/sntntHb/form-21546-signed-spectral-radius/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/form-21546-signed-spectral-radius/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24718045.svg)](https://doi.org/10.5281/zenodo.24718045)
[![Concept DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24718044.svg)](https://doi.org/10.5281/zenodo.24718044)

Machine-verified **Lean 4.36.0** formalization (zero external imports, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`; strictly `propext`, `Classical.choice`, `Quot.sound`) and independent Python numerical/adversarial verification resolving **Section 8, Problem 20** (Belardo–Cioabă–Koolen–Wang 2018, Problem 3.26) and classifying **Section 8, Conjecture 19** ($\Delta \in \{1, 2\}$, Gregory 2018, Conjecture 3.25) in:

> Lele Liu & Bo Ning, *"Unsolved Problems in Spectral Graph Theory"*, `arXiv:2305.10290` ([Unsolved Science `FORM-21546`](https://unsolvedscience.org)).

---

## Main Results

1. **Universal Signed Degree Lower Bound (`SignedSpectral.signed_spectral_radius_sq_ge_deg`):**
   For every simple graph $G$, every edge signing $A_\sigma \in \{0, \pm 1\}^{n \times n}$, and every vertex $u$,
   $$\rho(G, \sigma)^2 \ge \deg_G(u) \implies \rho(G, \sigma) \ge \sqrt{\Delta(G)}.$$
2. **Unconditional Disproof of Problem 3.26 at ALL Connectivities $k \ge 1$ (`bckw_disproof_k_kd`, `bckw_disproof_integer_rho`):**
   For every vertex connectivity $k \ge 1$ and $m \ge 4$, $K_{k, k m^2}$ is $k$-connected (`k_kd_k_connected`), has exact integer unsigned spectral radius $\rho(K_{k, k m^2}) = km$ (`k_kd_unsigned_upper_bound`, `k_kd_unsigned_lower_bound`), and **every** signing $\sigma$ satisfies:
   $$\rho(K_{k, k m^2}, \sigma)^2 \ge k m^2 > 4(km - 1) = \bigl(2\sqrt{\rho(K_{k, k m^2}) - 1}\bigr)^2.$$
   Smallest explicit integer-spectrum counterexamples: $K_{1, 9}$ ($\rho = 3, R^2 \ge 9 > 8$) and 2-connected $K_{2, 32}$ ($\rho = 8, R^2 \ge 32 > 28$).
3. **Unbounded Violation Ratio (`bckw_unbounded_ratio_disproof`):**
   For every $k \ge 1$ and every $M \ge 1$, setting $m = 4 M^2 + 1$ in $K_{k, k m^2}$ proves:
   $$\frac{\min_\sigma \rho(K_{k, k m^2}, \sigma)}{2\sqrt{\rho(K_{k, k m^2}) - 1}} > M.$$
4. **Exact $K_{2, d}$ Minimum & Non-Monotonic Parity Threshold (`k_2d_signed_lower_bound`, `balancedSigningK2d_upper_bound`, `k_2d_exact_bckw_threshold`):**
   For all $d \ge 1$, $\min_\sigma \rho(K_{2, d}, \sigma)^2 = d + (d \bmod 2)$ unconditionally, yielding the sharp dichotomy:
   - $1 \le d \le 20$: succeeds (`< 2 \sqrt{\rho - 1}`).
   - **$d = 21$ (odd): FAILS** ($\min_\sigma \rho^2 = 22$, $(22 + 4)^2 = 676 > 672 = 32 \cdot 21$).
   - **$d = 22$ (even): SUCCEEDS** (`balancedSigningK2d 22` achieves $22$, $(22 + 4)^2 = 676 < 704 = 32 \cdot 22$).
   - **All $d \ge 23$: FAILS** ($28^2 = 784 > 736$ at $d = 23$, and $(d + (d \bmod 2) + 4)^2 > 32 d$ for all $d \ge 24$).
5. **All Nontrivial Trees Fail Problem 3.26 (`star_switching_equiv_unsigned`, `path_switching_equiv_unsigned`, `tree_spectral_inequality`):**
   Every signing of any tree is switching-equivalent to $+1$, and $(r - 2)^2 \ge 0 \iff 4(r - 1) \le r^2$ (strict for $r \ne 2$).
6. **Gregory's Conjecture 3.25 Parity Classification on $\Delta \in \{1, 2\}$ (`gregory_fails_K2`, `odd_cycle_signed_spectral_radius_ge_2`, `even_cycle_C4_neg_signing_strictly_lt_2`):**
   Disproves `< 2 \sqrt{\Delta - 1}` for $K_2$ ($\Delta = 1$) and **all** odd cycles $C_{2m+1}$ ($\Delta = 2$, explicit $\pm 1$ eigenvector gives $A v = (2P) v \implies \rho \ge 2$), contrasting with negative $C_4$ ($\rho = \sqrt{2} < 2$).
   - *Prior literature credit:* PR #2286 on `FORM-21546` solved a different conjecture in `arXiv:2305.10290` (Liu–Li degree-sequence conjecture), and Zhiqiang Xu (September 2026) disproved Gregory / Bilu–Linial at $\Delta = 3$.

---

## Repository Contents

- [`SignedSpectralRadius.lean`](SignedSpectralRadius.lean) — Standalone pure Lean 4.36.0 proof across 7 sections.
- [`PROOF.md`](PROOF.md) — Complete human-readable mathematical proof & literature audit.
- [`verify_form_21546.py`](verify_form_21546.py) — Independent Python 3 stdlib cyclic-Jacobi & brute-force verifier.
- [`verify_adversarial_traces.py`](verify_adversarial_traces.py) — Monte Carlo random signing, switching-invariance, and exact rational margin stress suite (`trace_report.json`).
- [`paper/FORM21546_SignedSpectralRadius.md`](paper/FORM21546_SignedSpectralRadius.md) & [`paper/signed_spectral_radius.tex`](paper/signed_spectral_radius.tex) — Preprint writeup.
- [`.github/workflows/verify.yml`](.github/workflows/verify.yml) — CI workflow (`Verify Lean 4 Proof & Adversarial Traces`).

---

## Reproduce Locally

```bash
lean SignedSpectralRadius.lean
python3 verify_form_21546.py
python3 verify_adversarial_traces.py
```

- **Unsolved Science Submission:** [Okidoki9903/unsolved-science#3435](https://github.com/Okidoki9903/unsolved-science/pull/3435) (`FORM-21546`)
- **Zenodo Archive (`v1.0.0`):** [`10.5281/zenodo.24718045`](https://doi.org/10.5281/zenodo.24718045) ([Record](https://zenodo.org/records/24718045))
- **Zenodo Concept DOI (all versions):** [`10.5281/zenodo.24718044`](https://doi.org/10.5281/zenodo.24718044)
- **GitHub Release:** [`v1.0.0`](https://github.com/sntntHb/form-21546-signed-spectral-radius/releases/tag/v1.0.0)
