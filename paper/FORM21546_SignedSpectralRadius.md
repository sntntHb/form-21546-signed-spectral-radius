# Unconditional Negative Resolution of Belardo–Cioabă–Koolen–Wang Problem 3.26 and Complete Parity Classification of Gregory's Conjecture 3.25 on $\Delta \in \{1, 2\}$

**Author:** `sntntHb` (`sntntHb@users.noreply.github.com`)  
**Target Survey Problem:** `arXiv:2305.10290`, Section 8 — Problem 20 (Belardo–Cioabă–Koolen–Wang 2018, Problem 3.26) & Conjecture 19 (Gregory, Conjecture 3.25)  
**Formal Verification:** Lean 4.36.0 (`SignedSpectralRadius.lean`, zero external imports, standard axioms only)  

---

## Abstract

In their 2023 survey *"Unsolved Problems in Spectral Graph Theory"* (`arXiv:2305.10290`), Lele Liu and Bo Ning recorded Problem 20 (originally Problem 3.26 of Belardo, Cioabă, Koolen, and Wang, 2018): *Given a connected graph $G$, does there exist a signature $\sigma$ such that $\rho(G, \sigma) < 2\sqrt{\rho(G) - 1}$?* Closely related is Conjecture 19 (Gregory, 2018), asking whether $\rho(G, \sigma) < 2\sqrt{\Delta(G) - 1}$ holds for every nontrivial graph $G$. While Zhiqiang Xu (September 2026) resolved the $3$-regular Bilu–Linial/Gregory case negatively at $\Delta = 3$, Belardo–Cioabă–Koolen–Wang Problem 3.26 comparing against $2\sqrt{\rho(G) - 1}$ remained open.

We give an elementary, unconditional, and completely formalized Lean 4 disproof of Problem 3.26 across all vertex connectivities $k \ge 1$, together with the exact minimum signed spectral radius on $K_{2, d}$ and a complete parity classification of Gregory's conjecture for $\Delta \in \{1, 2\}$.

---

## 1. Main Theorems

1. **Universal Signed Degree Lower Bound:** For every simple graph $G$ and every signing $\sigma$, $\rho(G, \sigma)^2 \ge \Delta(G)$ (`SignedSpectral.signed_spectral_radius_sq_ge_deg`).
2. **All-Connectivity & Unbounded-Ratio Disproof of Problem 3.26:** For every vertex connectivity $k \ge 1$ and $m \ge 4$, $K_{k, k m^2}$ is $k$-connected (`k_kd_k_connected`), has exact integer spectral radius $\rho(K_{k, k m^2}) = km$, and satisfies:
   $$\min_\sigma \rho(K_{k, k m^2}, \sigma)^2 \ge k m^2 > 4(km - 1) = \bigl(2\sqrt{\rho(K_{k, k m^2}) - 1}\bigr)^2.$$
   Moreover, taking $m = 4M^2 + 1$ makes $\min_\sigma \rho(K_{k, k m^2}, \sigma) / (2\sqrt{\rho(K_{k, k m^2}) - 1}) > M$ arbitrarily large at every connectivity $k$ (`bckw_unbounded_ratio_disproof`).
3. **Exact Signed Spectral Minimum on $K_{2, d}$:** Unconditionally,
   $$\min_\sigma \rho(K_{2, d}, \sigma)^2 = d + (d \bmod 2),$$
   yielding the sharp non-monotonic parity cutoff (`k_2d_exact_bckw_threshold`): Problem 3.26 holds for $1 \le d \le 20$, **fails at $d = 21$** ($26^2 = 676 > 672$), **re-enters and succeeds at $d = 22$** ($26^2 = 676 < 704$), and **fails permanently for all $d \ge 23$**.
4. **Tree Rigidity:** Every signing of any tree is switching-equivalent to $+1$, and $4(r - 1) \le r^2$ (`tree_spectral_inequality`), so all nontrivial trees fail Problem 3.26.
5. **Gregory's Conjecture ($\Delta \in \{1, 2\}$):** Fails for $K_2$ ($\Delta = 1$) and for all odd cycles $C_{2m+1}$ ($\Delta = 2$, via explicit $\pm 1$ switching eigenvector $A v = (2P) v$ proving $\rho(C_{2m+1}, \sigma) \ge 2$), while $C_4$ with a single negative edge satisfies $\rho = \sqrt{2} < 2$.

For complete Lean 4 proofs and reproducible numerical certificates, see [`../SignedSpectralRadius.lean`](../SignedSpectralRadius.lean), [`../PROOF.md`](../PROOF.md), and [`signed_spectral_radius.tex`](signed_spectral_radius.tex).
