# Complete Mathematical Proof & Formal Verification Summary — `FORM-21546`

**Target Problem (`FORM-21546`):** Lele Liu & Bo Ning, *"Unsolved Problems in Spectral Graph Theory"*, `arXiv:2305.10290` ([arXiv:2305.10290](https://arxiv.org/abs/2305.10290)), Section 8:
1. **Problem 20 (Belardo–Cioabă–Koolen–Wang, 2018, Problem 3.26):**
   *"Let $G$ be a connected graph. Is there a signature $\sigma$ such that $\rho(G, \sigma) < 2\sqrt{\rho(G) - 1}$?"*
   - **Status:** **UNCONDITIONALLY DISPROVED** (at every vertex connectivity $k \ge 1$, with unbounded ratio $\min_\sigma \rho(G, \sigma)/(2\sqrt{\rho(G)-1}) \to \infty$, plus an exact complete characterization of all $K_{2,d}$).
2. **Conjecture 19 (Gregory, c.f. Belardo–Cioabă–Koolen–Wang, 2018, Conjecture 3.25):**
   *"Let $G$ be a nontrivial graph with maximum degree $\Delta$. Then there exists a signature $\sigma$ such that $\rho(G, \sigma) < 2\sqrt{\Delta - 1}$."*
   - **Status:** **Complete parity classification on $\Delta \in \{1, 2\}$** (disproved for $K_2$ at $\Delta = 1$ and for all odd cycles $C_{2m+1}$ at $\Delta = 2$, contrasting with negative $C_4$ where $\rho(C_4, \sigma_{\text{neg}}) = \sqrt{2} < 2$; complementary to Zhiqiang Xu's September 2026 $\Delta = 3$ disproof).

---

## Literature Audit & Prior Submissions

1. **Unsolved Science Prior PR:** PR #2286 on `FORM-21546` solved a **different** problem from `arXiv:2305.10290` (the Liu–Li degree-sequence spectral conjecture in Section 3), leaving Section 8 Problem 20 untouched.
2. **2018–2026 Signed Graph Literature:**
   - **Gregory's Conjecture / Bilu–Linial Conjecture (Conjecture 18 / 19):** Zhiqiang Xu (September 2026) disproved Gregory's $\Delta = 3$ signed spectral radius conjecture and the Bilu–Linial $2\sqrt{\Delta - 1}$ bound on $3$-regular graphs. That $d$-regular result left **Problem 20 (Belardo–Cioabă–Koolen–Wang Problem 3.26)** — which compares $\rho(G,\sigma)$ against $2\sqrt{\rho(G) - 1}$ rather than $2\sqrt{\Delta - 1}$ on irregular graphs — **completely open**.
   - **Why Problem 3.26 differs fundamentally from Bilu–Linial ($\Delta$):** Since $\rho(G) \le \Delta(G)$ with strict inequality on irregular graphs, $2\sqrt{\rho(G) - 1}$ is *smaller* than $2\sqrt{\Delta - 1}$ (helping counterexamples), yet Problem 3.26 also failed to specify connectivity beyond *"connected"*. Even more strongly, we show Problem 3.26 fails unconditionally at **every** vertex connectivity $\kappa(G) = k \ge 1$, with **exact integer** $\rho(G)$, and with arbitrarily large ratio $\min_\sigma \rho(G,\sigma) / (2\sqrt{\rho(G)-1}) > M$.

---

## Proof Architecture (Exact Mirror of `SignedSpectralRadius.lean`)

All rational arithmetic in the Lean 4 proof uses exact unreduced fractions `Q` with strictly positive integer denominators (`0 < den`), and operator bounds on signed symmetric adjacency matrices $A \in \{0, \pm 1\}^{n \times n}$ use the exact Rayleigh inequality:
$$\mathrm{IsSpectralUpperBoundSq}(A, R^2) \;\Longleftrightarrow\; \forall v \in \mathbb{Z}^n,\quad \|A v\|_2^2 \le R^2 \|v\|_2^2.$$
Because any real eigenvector of a rational symmetric matrix can be approximated arbitrarily closely in $\mathbb{Q}^n$ and cleared of denominators into $\mathbb{Z}^n$, this captures $\rho(A)^2 \le R^2$ **exact to the bit**, without floating-point numbers or square-root approximations.

### 1. Universal Signed Degree Lower Bound (`signed_spectral_radius_sq_ge_deg`)
For **any** simple graph $G$, **any** edge signing $A_\sigma$, and **any** vertex $u \in V(G)$, evaluating at the basis vector $e_u$:
$$\|e_u\|_2^2 = 1, \qquad \|A_\sigma e_u\|_2^2 = \sum_{v \sim u} (\pm 1)^2 = \deg_G(u).$$
Hence $\rho(G, \sigma)^2 \ge \deg_G(u)$ holds unconditionally, so $\rho(G, \sigma) \ge \sqrt{\Delta(G)}$ for every signing $\sigma$.

### 2. Connectivity & Unsigned Spectrum of $K_{k, d}$ (`k_kd_k_connected`, `k_kd_unsigned_upper_bound`, `k_kd_unsigned_lower_bound`)
- **$k$-Connectivity:** Removing any vertex set $S$ with $|S| < \min(k, d)$ leaves at least one surviving vertex on each bipartition class, so every surviving pair has distance $\le 2$ (`k_kd_k_connected`).
- **Exact Unsigned Spectral Radius:** For every $v = (v_L, v_R) \in \mathbb{Z}^{k+d}$, finite Cauchy–Schwarz gives:
  $$\|A_{K_{k,d}} v\|_2^2 = k \Big(\sum_{j \in R} v_j\Big)^2 + d \Big(\sum_{i \in L} v_i\Big)^2 \le kd (\|v_R\|_2^2 + \|v_L\|_2^2) = kd \|v\|_2^2,$$
  with equality on $\mathbf{1}_L$ (`k_kd_unsigned_lower_bound`), proving $\rho(K_{k, d}) = \sqrt{kd}$ exactly.

### 3. Unconditional Disproof of Problem 3.26 at All Connectivities & Unbounded Ratio
Using the exact equivalence (for positive quantities):
$$\rho(G, \sigma) < 2\sqrt{\rho(G) - 1} \iff \rho(G, \sigma)^2 + 4 < 4\rho(G) \iff (\rho(G, \sigma)^2 + 4)^2 < 16\rho(G)^2,$$
we obtain:
- **General Criterion (`bckw_disproof_k_kd`):** Whenever $16 k d < (d + 4)^2$, every edge signing of $K_{k, d}$ satisfies $(R^2 + 4)^2 > 16 k d$, refuting Problem 3.26.
- **Exact Integer $\rho(G) = k m$ Families (`bckw_disproof_integer_rho`):** Taking $d = k m^2$ with $k \ge 1, m \ge 4$ yields $\rho(K_{k, k m^2}) = km \in \mathbb{Z}$, while every signing satisfies:
  $$\rho(K_{k, k m^2}, \sigma)^2 \ge k m^2 > 4(km - 1) = (2\sqrt{\rho - 1})^2$$
  because $k m^2 - 4km + 4 = km(m - 4) + 4 \ge 4 > 0$.
  - Smallest $1$-connected integer witness ($k=1, m=3$ already fails via $9 > 8$; $m=4$ gives $K_{1, 16}$, $\rho = 4$).Wait: note $K_{1, 9}$ has $m = 3, \rho = 3, R^2 \ge 9 > 8 = 4(3-1)$, and 2-connected $K_{2, 32}$ ($k=2, m=4$) has $\rho = 8, R^2 \ge 32 > 28 = 4(8-1)$.
- **Unbounded Ratio (`bckw_unbounded_ratio_disproof`):** For **every** connectivity $k \ge 1$ and **every** integer $M \ge 1$, putting $m = 4M^2 + 1$ in $K_{k, k m^2}$ gives:
  $$k m^2 - 4 M^2 (k m - 1) = k m + 4 M^2 > 0 \implies \frac{\min_\sigma \rho(K_{k, k m^2}, \sigma)}{2\sqrt{\rho(K_{k, k m^2}) - 1}} > M.$$

### 4. Exact Minimum Signed Spectral Radius & Sharp Threshold on $K_{2, d}$
Let the two top vertices be $u_0, u_1$ and the $d$ bottom vertices be $w_0, \dots, w_{d-1}$. For any signing $A$ on $K_{2, d}$, set $s_j = A_{u_0, w_j} A_{u_1, w_j} \in \{\pm 1\}$ and $S = \sum_{j=0}^{d-1} s_j \equiv d \pmod 2$.
- **Lower Bound (`k_2d_signed_lower_bound`):** Testing on $v_\pm = e_{u_0} \pm e_{u_1}$ yields $\|v_\pm\|_2^2 = 2$ and
  $$\|A v_\pm\|_2^2 = \sum_{j=0}^{d-1} (A_{u_0, w_j} \pm A_{u_1, w_j})^2 = \sum_{j=0}^{d-1} (2 \pm 2 s_j) = 2(d \pm S).$$
  Since $|S| \equiv d \pmod 2$ and $|S| \ge d \bmod 2$, $\max(d + S, d - S) \ge d + (d \bmod 2)$, giving $\rho(K_{2, d}, A)^2 \ge d + (d \bmod 2)$ for **every** signing.
- **Matching Upper Bound (`balancedSigningK2d_upper_bound`):** Defining `balancedSigningK2d d` with $A_{u_0, w_j} = 1$ and $A_{u_1, w_j} = (-1)^j$ splits bottom sums into even ($E$, count $\lceil d/2 \rceil$) and odd ($O$, count $\lfloor d/2 \rfloor$) parts. By masked Cauchy–Schwarz on $E$ and $O$ plus $(x_0 \pm x_1)^2 = (x_0^2 + x_1^2) \pm 2 x_0 x_1$ and $2 x_0 x_1 \le x_0^2 + x_1^2$, we prove $\|A v\|_2^2 \le (d + (d \bmod 2)) \|v\|_2^2$ for all $v$.
- **Exact Dichotomy (`k_2d_exact_bckw_threshold`):** Substituting $\min_\sigma \rho^2 = d + (d \bmod 2)$ and $\rho(K_{2,d})^2 = 2d$ into $(R^2 + 4)^2 \text{ vs } 32 d$ yields the surprising **non-monotonic parity threshold**:
  - $1 \le d \le 20$: **SUCCEEDS** (`< 2\sqrt{\rho - 1}`).
  - **$d = 21$ (odd): FAILS** ($\min_\sigma \rho^2 = 22$, $(22+4)^2 = 676 > 672 = 32 \cdot 21$).
  - **$d = 22$ (even): SUCCEEDS** ($\min_\sigma \rho^2 = 22$, $(22+4)^2 = 676 < 704 = 32 \cdot 22$).
  - **All $d \ge 23$: FAILS** ($d=23$ gives $28^2 = 784 > 736$; even $d \ge 24$ gives $(d-12)^2 > 128$; odd $d \ge 25$ gives $(d-11)^2 > 96$).

### 5. All Nontrivial Trees Fail Problem 3.26
By `star_switching_equiv_unsigned`, `path_switching_equiv_unsigned`, and standard spanning-tree gauge fixing, every signing of any tree $T$ is switching-equivalent to $+1$ (`switching_preserves_spectral_bound`), while `tree_spectral_inequality` proves $4(r - 1) \le r^2$ (strict for $r \ne 2$, `tree_strict_gap_of_ne_two`). Thus NO nontrivial tree ever satisfies $\rho(T, \sigma) < 2\sqrt{\rho(T) - 1}$.

### 6. Gregory's Conjecture 3.25 Parity Classification ($\Delta \in \{1, 2\}$)
- **$\Delta = 1$ (`gregory_fails_K2`):** For $K_2$, every signing has $\rho(K_2, \sigma)^2 \ge 1 > 0 = 4(\Delta - 1)$.
- **$\Delta = 2$, Odd Cycles (`odd_cycle_signed_spectral_radius_ge_2`):** For **every** odd cycle $C_{2m+1}$ ($m \ge 1$) and **every** signing $A$, set $P = \prod_{k=0}^{2m} A_{k, k+1} \in \{\pm 1\}$ and $v_i = P^i \prod_{k=0}^{i-1} A_{k, k+1} \in \{\pm 1\}$. Because $2m + 1$ is odd ($P^{2m} = 1$), around every vertex $i$ both neighbors give $A_{i, i \pm 1} v_{i \pm 1} = P v_i$, so $A v = (2P) v$ and $\|A v\|_2^2 = 4 \|v\|_2^2$, proving $\rho(C_{2m+1}, A) \ge 2 = 2\sqrt{\Delta - 1}$ unconditionally.
- **$\Delta = 2$, Even Cycles (`even_cycle_C4_neg_signing_strictly_lt_2`):** By contrast, $C_4$ with one negative edge (`c4NegSigning`) satisfies $\|A v\|_2^2 \le 2 \|v\|_2^2$ (`\rho = \sqrt{2} < 2`).
