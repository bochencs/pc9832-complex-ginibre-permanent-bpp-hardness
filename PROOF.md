# Unconditional Randomized Polynomial-Time Average-Case `#P`-Hardness Advances for Squared-Permanent Estimation in Complex Ginibre Ensembles

## 1. Introduction and Statement of Main Theorems

Let $\mathcal{N}_{\mathbb{C}}(0, 1)$ denote the standard circularly symmetric complex Gaussian law on $\mathbb{C}$ with density $\pi^{-1} e^{-|z|^2}$ against planar Lebesgue measure (equivalently, $\operatorname{Re} Z, \operatorname{Im} Z \sim \mathcal{N}(0, 1/2)$ independently, so $\mathbb{E}[Z] = 0$, $\mathbb{E}[Z^2] = 0$, and $\mathbb{E}[|Z|^2] = 1$). For $n \ge 1$, let $X \sim \mathcal{N}_{\mathbb{C}}(0, 1)^{n \times n}$ be an $n \times n$ standard complex Ginibre matrix, with permanent
$$
\operatorname{Per}(X) = \sum_{\sigma \in S_n} \prod_{i=1}^n X_{i, \sigma(i)}, \qquad \mathbb{E}\bigl[|\operatorname{Per}(X)|^2\bigr] = n!.
$$
When $U \in \mathrm{U}(m)$ is a Haar-random $m \times m$ interferometer in the dilute regime $m \gg n^2$, the rescaled $n \times n$ collision-free submatrix $\sqrt{m}\,U_{S, T}$ converges in total variation distance to $\mathcal{N}_{\mathbb{C}}(0, 1)^{n \times n}$ ([Aaronson and Arkhipov, *Theory of Computing* 9, 143–252 (2013)](https://arxiv.org/abs/1011.3245)).

### 1.1 Finite-precision binary input model and complexity status prior to this work

Because $\mathcal{N}_{\mathbb{C}}(0, 1)^{n \times n}$ is continuous, Turing reductions query an oracle on finite-precision dyadic matrices. Fix a bit precision $b \in \mathbb{Z}_{\ge 1}$ and box cutoff $M_{\mathrm{cut}} = 2^{b_{\mathrm{int}}} \in \mathbb{Z}_{\ge 1}$. For $x \in \mathbb{R}$, let $\operatorname{round}_{b, M_{\mathrm{cut}}}(x) := 2^{-b}\lfloor 2^b \max(-M_{\mathrm{cut}}, \min(M_{\mathrm{cut}}, x)) + 1/2\rfloor \in 2^{-b}\mathbb{Z}$, and for $X \in \mathbb{C}^{n \times n}$ define $\widetilde{X}^{(b, M_{\mathrm{cut}})}$ entrywise by rounding $\operatorname{Re} X_{ij}$ and $\operatorname{Im} X_{ij}$. Write $\mathcal{D}_{n, b, M_{\mathrm{cut}}}$ for the pushforward law of $\widetilde{X}^{(b, M_{\mathrm{cut}})}$ when $X \sim \mathcal{N}_{\mathbb{C}}(0, 1)^{n \times n}$.

An oracle $\mathcal{O}$ solves **complex Gaussian Squared-Permanent Estimation** $\mathsf{GPE}_{\pm}^{\mathbb{C}}(\epsilon(n), \delta(n))$ at precision $(b(n), M_{\mathrm{cut}}(n))$ if, for every $n \ge 1$,
$$
\Pr_{X \sim \mathcal{N}_{\mathbb{C}}(0, 1)^{n \times n},\, \mathcal{O}}\Bigl[\bigl|\mathcal{O}\bigl(\widetilde{X}^{(b(n), M_{\mathrm{cut}}(n))}\bigr) - |\operatorname{Per}(X)|^2\bigr| \le \epsilon(n)\,n!\Bigr] \ge 1 - \delta(n).
$$
The Permanent-of-Gaussians Conjecture ([Aaronson and Arkhipov 2013](https://arxiv.org/abs/1011.3245); [Hangleiter and Eisert, *Rev. Mod. Phys.* 95, 035001 (2023)](https://arxiv.org/abs/2206.04079)) asks whether $\mathsf{GPE}_{\pm}^{\mathbb{C}}(\epsilon, \delta)$ is `#P`-hard under $\mathsf{BPP}$ oracle reductions when $1/\epsilon, 1/\delta \le \operatorname{poly}(n)$ and $b(n) = \operatorname{poly}(n)$. Prior to the theorems proved below, existing results for complex Ginibre average-case `#P`-hardness stood as follows:
1. **Unconditional vs. conditional additive tolerances for complex Ginibre**: Unconditionally (without anticoncentration conjectures, under $\mathsf{BPP}^{\mathsf{NP}}$ reductions), [Bouland, Fefferman, Landau, and Liu, *FOCS 2021*, 1308–1317 (2022)](https://arxiv.org/abs/2102.01738) proved `#P`-hardness at BosonSampling output-probability error $e^{-6n\log n - O(n)}$, corresponding after $m^n$ dilution rescaling ($m = \Theta(n^2)$) to $\epsilon(n) = e^{-4n\log n - O(n)}$ for complex Ginibre $|\operatorname{Per}(X)|^2$ (improved by Krovi's Pinsker shift-and-scale bound to $e^{-2n\log n - O(n)}$). Conditionally on permanent anticoncentration and under $\mathsf{BPP}^{\mathsf{NP}}$ reductions, **Theorem 1 of [Bouland, Datta, Fefferman, and Hernández, *FOCS 2025*, 912–933 (2025)](https://arxiv.org/abs/2411.04566)** already established `#P`-hardness of additive error $\exp(-n\log n - n - O(n^\delta))$ on output probabilities of an $n$-photon, $O(n^2)$-mode Haar-unitary BosonSampling experiment; because its coefficient-extraction and dilution arguments apply directly to unitaries, after the $m^n$ rescaling this corresponds to sub-exponential additive tolerance $\pm \exp(-O(n^\delta))\,n!$ for complex Ginibre $|\operatorname{Per}(X)|^2$. By contrast, in the high-probability inverse-polynomial tolerance regime ($\epsilon(n) = 1/\operatorname{poly}(n)$), the real-interval square method of `arXiv:2411.04566` (Theorems 2 and 11) applied only to real Gaussian matrices $R \sim \mathcal{N}_{\mathbb{R}}(0, 1)^{n \times n}$, because modulus-squared evaluations $|p(t)|^2$ on a real interval $t \in [-1, 1]$ do not determine a complex polynomial $p(t)$ up to a global phase (Appendix E and Conjecture 19 therein).
2. **Complexity class of the reduction ($\mathsf{BPP}^{\mathsf{NP}}$ vs. $\mathsf{BPP}$)**: Both `arXiv:2102.01738` (Theorem 3) and `arXiv:2411.04566` (Theorems 1, 2, 11, and 15) invoke an $\mathsf{NP}$ oracle to decode noisy polynomial evaluations with a constant fraction of adversarial outliers, leaving pure-$\mathsf{BPP}$ `#P`-hardness at exponentially smaller tolerances.
3. **Anticoncentration assumptions**: `arXiv:2411.04566` assumed permanent anticoncentration (Conjecture 6 for Theorem 1, and shifted permanent anticoncentration Conjecture 9 for Theorem 2). In July 2026, [Koehler and Leung (`arXiv:2607.20329v1`)](https://arxiv.org/abs/2607.20329) proved radial density bounds for Ginibre permanents, without deriving complex counting-hardness reductions.

### 1.2 Main unconditional $\mathsf{BPP}$ `#P`-hardness theorems for complex Ginibre matrices

We eliminate both the $\mathsf{NP}$ decoding oracle and the permanent anticoncentration conjecture in the sub-exponential additive-error regime, and extend the square method unconditionally under pure $\mathsf{BPP}$ reductions to complex Ginibre matrices in the inverse-polynomial additive-error regime:

- **Theorem 1.1 (Unconditional $\mathsf{BPP}$ `#P`-hardness at sub-exponential additive error $e^{-O(n^\gamma)} n!$).** *Fix any constants $\gamma \in (0, 1)$ and $\delta \in (0, 1/4)$ (proved via the two-circle complex harmonic branch of §5.2 for $\delta \in (0, 1/8)$ and via the single-polynomial Kronecker real-interval branch of §4.4 for all $\delta \in (0, 1/4)$). There exist explicit polynomials $b(n) = O(n \log n)$ and $b_{\mathrm{int}}(n) = O(\log n)$ such that if an oracle $\mathcal{O}$ solves $\mathsf{GPE}_{\pm}^{\mathbb{C}}(\epsilon(n), \delta)$ on $(b(n), 2^{b_{\mathrm{int}}(n)})$-rounded complex Ginibre matrices with additive tolerance*
  $$
  \epsilon(n) = \exp\bigl(-C_{\gamma, \delta}\, n^\gamma\bigr)
  $$
  *for a constant $C_{\gamma, \delta} > 0$, then $\mathsf{FP}^{\#\mathsf{P}} \subseteq \mathsf{FBPP}^{\mathcal{O}}$. That is, $\mathsf{GPE}_{\pm}^{\mathbb{C}}(e^{-O(n^\gamma)}, \delta)$ is unconditionally `#P`-hard under randomized polynomial-time ($\mathsf{BPP}$) Turing reductions.*

- **Theorem 1.2 (Unconditional $\mathsf{BPP}$ `#P`-hardness in the $1/\operatorname{poly}(n)$ additive regime at failure $\delta(n) = e^{-(e + \eta)n}$).** *Fix any polynomial tolerance $\epsilon(n) = n^{-C_0}$ ($C_0 > 0$) and any constant $\eta > 0$. There exist explicit polynomials $b(n) = O(n \log n)$ and $b_{\mathrm{int}}(n) = O(\log n)$ such that solving $\mathsf{GPE}_{\pm}^{\mathbb{C}}\bigl(n^{-C_0}, \exp(-(e + \eta)n)\bigr)$ on $(b(n), 2^{b_{\mathrm{int}}(n)})$-rounded complex Ginibre matrices is unconditionally `#P`-hard under $\mathsf{BPP}$ Turing reductions.*

**Explicit comparison with `arXiv:2411.04566` Theorem 1 and prior complex Ginibre results:**
- *Comparison with `arXiv:2411.04566` Theorem 1*: Theorem 1 of Bouland, Datta, Fefferman, and Hernández (`arXiv:2411.04566`) already establishes `#P`-hardness at output-probability additive error $\exp(-n\log n - n - O(n^\delta))$ for $n$-photon, $O(n^2)$-mode Haar-unitary BosonSampling—which after $m^n$ rescaling equals $\pm \exp(-O(n^\delta))\,n!$ for complex Ginibre $|\operatorname{Per}(X)|^2$—under $\mathsf{BPP}^{\mathsf{NP}}$ reductions and assuming permanent anticoncentration. **Theorem 1.1 matches this $\pm \exp(-O(n^\gamma))\,n!$ tolerance rather than improving the tolerance magnitude**; its contribution is obtaining this sub-exponential tolerance for complex Ginibre matrices **under pure $\mathsf{BPP}$ Turing reductions (without an $\mathsf{NP}$ oracle) and unconditionally (without the permanent anticoncentration conjecture)**, while also improving the best *unconditional* complex Ginibre tolerance from $e^{-2n\log n - O(n)}$ (under $\mathsf{BPP}^{\mathsf{NP}}$) to $e^{-O(n^\gamma)}$ (under $\mathsf{BPP}$).
- *Comparison in the $1/\operatorname{poly}(n)$ additive regime (Theorem 1.2)*: Theorem 1.2 reaches the $\epsilon(n) = 1/\operatorname{poly}(n)$ additive tolerance regime unconditionally under pure $\mathsf{BPP}$ reductions for complex Ginibre matrices (bypassing the real-interval phase ambiguity of `arXiv:2411.04566` Appendix E by evaluating on a complex circle $|z| = r$) at failure probability $\delta(n) = e^{-(e + \eta)n}$, improving the $16 e^5 \approx 2374.6$ failure-exponent constant of `arXiv:2411.04566` Theorem 11 by a factor of $16 e^4 > 873.5$ via optimal Hölder shifted-Gaussian measure transport. Reaching $\epsilon(n) = 1/\operatorname{poly}(n)$ simultaneously with $\delta(n) = 1/\operatorname{poly}(n)$ remains open (see §7 for the exact Remez-amplification vs. KL-shift duality barrier).

---

## 2. Self-Contained Shifted Complex Ginibre Small-Ball Bound

To ensure zero external black-box reliance on recent preprints, we record a complete, self-contained proof of the shifted complex Ginibre small-ball bound of [Koehler and Leung (`arXiv:2607.20329v1`, Theorems 1.1 and 4.1)](https://arxiv.org/abs/2607.20329) specialized to $\mathbb{K} = \mathbb{C}$ ($\beta = 2$).

### 2.1 Gaussian bilinear geometric interpolation and Fourier coordinate compression

Let $d \ge 1$, $T \in \mathbb{R}^{d \times d}$, $L \in \mathbb{R}^{d \times 2}$, and $a, b \in \mathbb{R}^2$. For independent $X, Y \sim \mathcal{N}(0, I_d)$, define
$$
F_{T, L}(a, b) := \mathbb{E}_{X, Y}\Bigl[\exp\bigl(i(X^\top T Y + X^\top L b + Y^\top L a)\bigr)\Bigr].
$$

**Lemma 2.1 (Gaussian geometric interpolation).** *For all $T, L, a, b$ and every $\theta \in [0, 1]$, $F_{T, L}(a, 0) > 0$, $F_{T, L}(0, b) > 0$, and*
$$
\bigl|F_{T, L}(\sqrt{\theta}\,a, \sqrt{1 - \theta}\,b)\bigr| = F_{T, L}(a, 0)^\theta \, F_{T, L}(0, b)^{1 - \theta}.
$$

*Proof.* Conditioning on $Y$ gives $F_{T, L}(a, 0) = \mathbb{E}_Y[\exp(-\frac{1}{2}\|T Y\|_2^2 + i Y^\top L a)]$. Completing the square against the standard Gaussian density $(2\pi)^{-d/2} e^{-\|y\|_2^2/2}$ yields
$$
F_{T, L}(a, 0) = \det(I_d + T^\top T)^{-1/2} \exp\Bigl(-\tfrac{1}{2} a^\top L^\top (I_d + T^\top T)^{-1} L a\Bigr) > 0,
$$
and symmetrically $F_{T, L}(0, b) = \det(I_d + T T^\top)^{-1/2} \exp(-\frac{1}{2} b^\top L^\top (I_d + T T^\top)^{-1} L b) > 0$. Since $\det(I_d + T^\top T) = \det(I_d + T T^\top) = F_{T, L}(0, 0)^{-2}$, one has the exact quadratic scaling
$$
\frac{F_{T, L}(t a, 0)}{F_{T, L}(0, 0)} = \left(\frac{F_{T, L}(a, 0)}{F_{T, L}(0, 0)}\right)^{t^2}, \qquad \frac{F_{T, L}(0, t b)}{F_{T, L}(0, 0)} = \left(\frac{F_{T, L}(0, b)}{F_{T, L}(0, 0)}\right)^{t^2} \qquad (\forall t \in \mathbb{R}).
$$
Next, let $(X', Y')$ be an independent copy of $(X, Y)$ and set $X_\pm := (X \pm X')/\sqrt{2}$, $Y_\pm := (Y \pm Y')/\sqrt{2}$. By orthogonal invariance of $\mathcal{N}(0, I_{2d})$, $(X_+, X_-, Y_+, Y_-)$ are mutually independent $\mathcal{N}(0, I_d)$ vectors, and
$$
(X^\top T Y - X'^\top T Y') + \frac{(X - X')^\top L b}{\sqrt{2}} + \frac{(Y - Y')^\top L a}{\sqrt{2}} = (X_+^\top T Y_- + Y_-^\top L a) + (X_-^\top T Y_+ + X_-^\top L b).
$$
Because $(X_+, Y_-)$ and $(X_-, Y_+)$ are independent, taking expectations of $\exp(i(\cdots))$ gives $|F_{T, L}(a/\sqrt{2}, b/\sqrt{2})|^2 = F_{T, L}(a, 0) F_{T, L}(0, b)$. Replacing $(a, b)$ by $(\sqrt{2\theta}\,a, \sqrt{2(1-\theta)}\,b)$ and applying quadratic scaling gives
$$
\bigl|F_{T, L}(\sqrt{\theta}\,a, \sqrt{1-\theta}\,b)\bigr|^2 = F_{T, L}(0, 0)^2 \left(\frac{F_{T, L}(a, 0)}{F_{T, L}(0, 0)}\right)^{2\theta} \left(\frac{F_{T, L}(0, b)}{F_{T, L}(0, 0)}\right)^{2(1-\theta)} = F_{T, L}(a, 0)^{2\theta} F_{T, L}(0, b)^{2(1-\theta)}.
$$
Taking nonnegative square roots completes the proof. $\square$

For $n \ge 2$, let $B \sim \mathcal{N}_{\mathbb{C}}(0, 1)^{(n-1) \times n}$ and define its permanental cofactor column $C_n \in \mathbb{C}^n$ by $(C_n)_j := \operatorname{Per}(B_{-j})$ ($1 \le j \le n$, deleting column $j$), with $C_1 := (1)$. Write $(z, w)_{\mathbb{R}} := \operatorname{Re}\sum_{j=1}^n \overline{z_j} w_j$.

**Lemma 2.2 (Fourier coordinate compression).** *For every $n \ge 2$ and $z \in \mathbb{C}^n$, $\varphi_n(z) := \mathbb{E}[\exp(i(z, C_n)_{\mathbb{R}})]$ satisfies $0 \le \varphi_n(z) \le \varphi_n(\|z\|_2 e_1)$.*

*Proof.* Put $w = \overline{z}$, so $(z, C_n)_{\mathbb{R}} = \operatorname{Re}\sum_{j=1}^n w_j (C_n)_j = \operatorname{Re}\operatorname{Per}\binom{w}{B}$. Conditioning on the first $n-2$ rows of $B$, the permanent is $\sum_{j=1}^n D_j h_j$ where $h = (h_1, \dots, h_n) \sim \mathcal{N}_{\mathbb{C}}(0, 1)^n$ is the last row of $B$ and $D_j \in \mathbb{C}$ are fixed. Then $\operatorname{Re}(D_j h_j) \sim \mathcal{N}(0, |D_j|^2 / 2)$ independently across $j$, so $\mathbb{E}_h[\exp(i\operatorname{Re}\sum_j D_j h_j)] = \exp(-\frac{1}{4}\sum_j |D_j|^2) \ge 0$, proving $\varphi_n(z) \ge 0$.

For the upper bound, if $z$ has at most one nonzero entry, column exchangeability of $B$ and phase invariance $e^{i\phi} B_1 \stackrel{d}{=} B_1$ give $\varphi_n(z) = \varphi_n(\|z\|_2 e_1)$. Otherwise, relabel two nonzero entries as $z_1, z_2$, write $B = [X_{\mathbb{C}}, Y_{\mathbb{C}}, R]$ with $X_{\mathbb{C}}, Y_{\mathbb{C}} \in \mathbb{C}^{n-1}$, and expand along row $w$:
$$
\sum_{j=1}^n w_j (C_n)_j = w_1 \operatorname{Per}[Y_{\mathbb{C}}, R] + w_2 \operatorname{Per}[X_{\mathbb{C}}, R] + \sum_{j=3}^n w_j \operatorname{Per}[X_{\mathbb{C}}, Y_{\mathbb{C}}, R_{-j}].
$$
Identifying $\mathbb{C}^{n-1} \simeq \mathbb{R}^{2(n-1)}$ and writing $X_{\mathbb{R}} = \sqrt{2}\,(\operatorname{Re} X_{\mathbb{C}}, \operatorname{Im} X_{\mathbb{C}}) \sim \mathcal{N}(0, I_{2(n-1)})$ and $Y_{\mathbb{R}} = \sqrt{2}\,(\operatorname{Re} Y_{\mathbb{C}}, \operatorname{Im} Y_{\mathbb{C}}) \sim \mathcal{N}(0, I_{2(n-1)})$ puts the conditional expectation over $(X_{\mathbb{C}}, Y_{\mathbb{C}})$ into the exact form $F_{T_R, L_R}(w_1, w_2)$ of Lemma 2.1 (where $T_R$ and $L_R$ are the rescaled real bilinear and linear operators absorbing the factors $1/2$ and $1/\sqrt{2}$). Setting $r = \sqrt{|z_1|^2 + |z_2|^2}$ and $\theta = |z_1|^2 / r^2$, Lemma 2.1 and Hölder's inequality over $R$ give
$$
\varphi_n(z) \le \mathbb{E}_R\bigl|F_{T_R, L_R}(w_1, w_2)\bigr| \le \bigl(\varphi_n(r \tfrac{z_1}{|z_1|}, 0, z_3, \dots)\bigr)^\theta \bigl(\varphi_n(0, r \tfrac{z_2}{|z_2|}, z_3, \dots)\bigr)^{1-\theta} \le \max\Bigl\{\varphi_n(r \tfrac{z_1}{|z_1|}, 0, z_3, \dots),\, \varphi_n(0, r \tfrac{z_2}{|z_2|}, z_3, \dots)\Bigr\}.
$$
Iterating at most $n - 1$ times reduces the support of $z$ to a single coordinate of modulus $\|z\|_2$. $\square$

### 2.2 Laplace-transform induction and shifted small-ball theorem

Let $\gamma_k \sim \operatorname{Gamma}(k, 1)$ independently for $k \ge 1$ (so $\|g_k\|_2^2 \stackrel{d}{=} \gamma_k$ for $g_k \sim \mathcal{N}_{\mathbb{C}}(0, 1)^k$), and set $\Pi_n := \prod_{k=2}^n \gamma_k$ ($\Pi_1 := 1$).

**Theorem 2.3 (Shifted complex Ginibre small-ball bound).** *Let $X \sim \mathcal{N}_{\mathbb{C}}(0, 1)^{n \times n}$ and let $Z \in \mathbb{C}^{n \times n}$ be any deterministic (or independent random) shift matrix. For every $w \in \mathbb{C}$ and every $\varepsilon > 0$,*
$$
\Pr\Bigl[\bigl|\operatorname{Per}(X + Z) - w\bigr| \le \varepsilon \sqrt{n!}\Bigr] \le \min\bigl\{1,\, n\,\varepsilon^2\bigr\}.
$$

*Proof.* First, we prove by induction on $n \ge 1$ that $\mathbb{E}[e^{-s \|C_n\|_2^2}] \le \mathbb{E}[e^{-s \Pi_n}]$ for all $s \ge 0$. At $n = 1$, $\|C_1\|_2^2 = 1 = \Pi_1$. Assuming the bound at $n$, let $z \in \mathbb{C}^{n+1}$. Lemma 2.2 gives $0 \le \varphi_{n+1}(z) \le \varphi_{n+1}(\|z\|_2 e_1)$. Since $(C_{n+1})_1 \stackrel{d}{=} \sum_{j=1}^n g_{1, j} (C_n)_j$ where $g_1 \sim \mathcal{N}_{\mathbb{C}}(0, 1)^n$ is independent of $C_n$, conditioning on $C_n$ gives
$$
\varphi_{n+1}(\|z\|_2 e_1) = \mathbb{E}\bigl[e^{-\|z\|_2^2 \|C_n\|_2^2 / 4}\bigr] \le \mathbb{E}\bigl[e^{-\|z\|_2^2 \Pi_n / 4}\bigr] = \mathbb{E}\bigl[e^{i(z, \sqrt{\Pi_n}\, g_{n+1})_{\mathbb{R}}}\bigr].
$$
Integrating this pointwise real-Fourier inequality against the positive Gaussian kernel $(4\pi)^{-(n+1)} s^{-(n+1)} \int_{\mathbb{C}^{n+1}} e^{-\|z\|_2^2 / (4s)} e^{i(z, x)_{\mathbb{R}}}\,dz = e^{-s \|x\|_2^2}$ ($s > 0$) yields
$$
\mathbb{E}\bigl[e^{-s \|C_{n+1}\|_2^2}\bigr] \le \mathbb{E}\bigl[e^{-s \Pi_n \|g_{n+1}\|_2^2}\bigr] = \mathbb{E}\bigl[e^{-s \Pi_{n+1}}\bigr],
$$
closing the induction. Expanding $\operatorname{Per}(X)$ along row 1 gives $|\operatorname{Per}(X)|^2 \stackrel{d}{=} \gamma_1 \|C_n\|_2^2$, whence $\mathbb{E}[e^{-s |\operatorname{Per}(X)|^2}] \le \mathbb{E}[e^{-s \gamma_1 \Pi_n}]$ for all $s \ge 0$.

Second, for any fixed $c \in \mathbb{C}^n$, $b \in \mathbb{C}$, $s \ge 0$, and $g \sim \mathcal{N}_{\mathbb{C}}(0, 1)^n$, $g \cdot c$ is circular complex Gaussian of variance $\|c\|_2^2$, so direct Gaussian integration in $\mathbb{C} \simeq \mathbb{R}^2$ gives the exact noncentral Laplace formula (`noncentralComplexGaussianLaplaceDomination` in `PC9832.lean`):
$$
\mathbb{E}_g\bigl[e^{-s |g \cdot c + b|^2}\bigr] = \bigl(1 + s \|c\|_2^2\bigr)^{-1} \exp\left(-\frac{s |b|^2}{1 + s \|c\|_2^2}\right) \le \bigl(1 + s \|c\|_2^2\bigr)^{-1} = \mathbb{E}_g\bigl[e^{-s |g \cdot c|^2}\bigr].
$$
Applying this inequality row by row — conditioning on rows $2, \dots, n$ of $X + Z$ with $b = Z_1 \cdot C^{(1)} - w$ to center row 1 and remove $w$, then replacing rows $2, \dots, n$ successively by centered rows with $b = Z_i \cdot C^{(i)}$ — yields $\mathbb{E}[e^{-s |\operatorname{Per}(X + Z) - w|^2}] \le \mathbb{E}[e^{-s |\operatorname{Per}(X)|^2}] \le \mathbb{E}[e^{-s \gamma_1 \Pi_n}]$.

Third, put $V := \operatorname{Per}(X + Z) / \sqrt{n!}$ and $D_{n, 2} := \Pi_n / n! = \prod_{k=2}^n (\gamma_k / k)$. Rescaling $s = t / n!$ ($t > 0$) and $w = u \sqrt{n!}$ gives, for the Gaussian approximate identity $K_t(x) = \frac{t}{\pi} e^{-t |x|^2}$ on $\mathbb{C}$,
$$
(K_t * \mu_V)(u) = \frac{t}{\pi}\,\mathbb{E}\bigl[e^{-t |V - u|^2}\bigr] \le \frac{t}{\pi}\,\mathbb{E}\bigl[(1 + t D_{n, 2})^{-1}\bigr] \uparrow \frac{1}{\pi}\,\mathbb{E}\bigl[D_{n, 2}^{-1}\bigr] \qquad (t \to \infty).
$$
Since $\gamma_k \sim \operatorname{Gamma}(k, 1)$ has $\mathbb{E}[\gamma_k^{-1}] = \frac{1}{k - 1}$ for every $k \ge 2$, independence and telescoping (`complexGinibreInverseGammaTelescope` in `PC9832.lean`) yield
$$
\kappa_{n, 2} := \frac{1}{\pi}\,\mathbb{E}\bigl[D_{n, 2}^{-1}\bigr] = \frac{1}{\pi}\prod_{k=2}^n \frac{k}{k - 1} = \frac{n}{\pi}.
$$
By weak convergence $K_t * \mu_V \to \mu_V$, the law $\mu_V$ is absolutely continuous with density $\|q\|_\infty \le n / \pi$. Integrating over the disk $\{u \in \mathbb{C} : |u - w/\sqrt{n!}| \le \varepsilon\}$ of area $\omega_2 \varepsilon^2 = \pi \varepsilon^2$ gives $\Pr[|V - w/\sqrt{n!}| \le \varepsilon] \le (\pi \varepsilon^2)(n / \pi) = n \varepsilon^2$. $\square$

---

## 3. Worst-Case `#P`-Hardness of Multiplicative $\{0, 1, -1\}$ Squared Permanents

To apply polynomial dilution to a small $k \times k$ integer block while keeping all perturbation entries bounded by $1$ (as needed for Gaussian KL-shift control), we prove from scratch that factor-$2$ multiplicative estimation of $|\operatorname{Per}(W')|^2$ for matrices $W' \in \{0, 1, -1\}^{k \times k}$ is `#P`-hard under deterministic polynomial-time Turing reductions. ([Aaronson and Arkhipov 2013, Theorem 21](https://arxiv.org/abs/1011.3245) proved multiplicative `#P`-hardness for real matrices $X^{[r]}$ with rational top-left entry $x_{11} - r$ and noted entry bounding without writing out the $\{0, 1, -1\}$ gadget compilation.)

**Lemma 3.1 (Exact integer-to-$\{0, 1, -1\}$ permanent compilation).** *Given any integer matrix $M \in \mathbb{Z}^{m \times m}$ whose entries have binary bit-length at most $B$ (so $|M_{ij}| < 2^B$), one can construct in deterministic time $\operatorname{poly}(m, B)$ a matrix $W' \in \{0, 1, -1\}^{k \times k}$ of dimension $k \le m + 5 m^2 B$ such that $\operatorname{Per}(W') = \operatorname{Per}(M)$.*

*Proof.* Because $\operatorname{Per}(M)$ is invariant under row and column permutations, any entry $M_{ij} \notin \{0, 1, -1\}$ can be swapped to position $(1, 1)$. Write the resulting $N \times N$ matrix in block form as $A = \bigl(\begin{smallmatrix} z & w^\top \\ y & M_{\mathrm{sub}} \end{smallmatrix}\bigr)$, so $\operatorname{Per}(A) = z \operatorname{Per}(M_{\mathrm{sub}}) + \sum_{p, q} w_q y_p \operatorname{Per}((M_{\mathrm{sub}})_{-p, -q})$. We use two local gadgets (`permanentAddSplitGadget` and `permanentDoubleEntryGadget` in `PC9832.lean`):
1. **Additive split ($z = a + b$, $+2$ dimension)**: Replace $A$ by the $(N + 2) \times (N + 2)$ matrix
   $$
   A_{\mathrm{add}}(a, b) := \begin{pmatrix} 0 & w^\top & 1 & 1 \\ y & M_{\mathrm{sub}} & 0 & 0 \\ a & 0 & 1 & 0 \\ b & 0 & 0 & 1 \end{pmatrix}.
   $$
   In any permutation $\sigma \in S_{N+2}$ with nonzero weight: if $\sigma(1) \in \{2, \dots, N\}$, rows $N+1$ and $N+2$ must pick columns $N+1$ and $N+2$, contributing $\sum_{p, q} w_q y_p \operatorname{Per}((M_{\mathrm{sub}})_{-p, -q})$; if $\sigma(1) = N+1$, row $N+2$ must pick column $N+2$ and row $N+1$ must pick column $1$ (weight $a$), contributing $a \operatorname{Per}(M_{\mathrm{sub}})$; if $\sigma(1) = N+2$, row $N+1$ picks column $N+1$ and row $N+2$ picks column $1$ (weight $b$), contributing $b \operatorname{Per}(M_{\mathrm{sub}})$. Hence $\operatorname{Per}(A_{\mathrm{add}}(a, b)) = \operatorname{Per}(A)$, introducing only entries $\{0, 1, a, b\}$.
2. **Even doubling ($z = 2c$, $+3$ dimension)**: Replace $A$ by the $(N + 3) \times (N + 3)$ matrix
   $$
   A_{\mathrm{dbl}}(c) := \begin{pmatrix} 0 & w^\top & 1 & 0 & 0 \\ y & M_{\mathrm{sub}} & 0 & 0 & 0 \\ 0 & 0 & 1 & 1 & 1 \\ 0 & 0 & 0 & 1 & 1 \\ c & 0 & 0 & 0 & 1 \end{pmatrix}.
   $$
   If $\sigma(1) \in \{2, \dots, N\}$, column $N+1$ can only be matched by row $N+1$, forcing $\sigma(N+1) = N+1$, then $\sigma(N+2) = N+2$ (only remaining column in $\{N+2, N+3\}$ if $\sigma(N+3) = N+3$, as column $1$ is already taken by some row in $\{2, \dots, N\}$), giving weight $1$ and total $\sum_{p, q} w_q y_p \operatorname{Per}((M_{\mathrm{sub}})_{-p, -q})$. If $\sigma(1) = N+1$, column $1$ can either be taken by row $N+3$ ($\sigma(N+3) = 1$, weight $c$) — leaving rows $\{N+1, N+2\}$ to match columns $\{N+2, N+3\}$ via the $2 \times 2$ all-ones block $\bigl(\begin{smallmatrix} 1 & 1 \\ 1 & 1 \end{smallmatrix}\bigr)$ of permanent $2$, contributing $2c \operatorname{Per}(M_{\mathrm{sub}})$ — or by $\{2, \dots, N\}$, which leaves row $N+3$ forced to column $N+3$ and rows $\{N+1, N+2\}$ unable to cover column $N+2$ twice (zero permanent). Thus $\operatorname{Per}(A_{\mathrm{dbl}}(c)) = \operatorname{Per}(A)$, introducing only entries $\{0, 1, c\}$.

Given $|z| < 2^B$ with $z \notin \{0, 1, -1\}$, if $z$ is odd we apply $A_{\mathrm{add}}(\operatorname{sgn}(z), z - \operatorname{sgn}(z))$ ($+2$ rows/cols, leaving the even integer $z - \operatorname{sgn}(z)$) followed by $A_{\mathrm{dbl}}((z - \operatorname{sgn}(z))/2)$ ($+3$ rows/cols); if $z$ is even we apply $A_{\mathrm{dbl}}(z / 2)$ ($+3$ rows/cols). Each binary bit of $z$ costs at most $5$ extra rows and columns and creates no new entries outside $\{0, 1, -1\}$. Repeating across all at most $m^2$ initial entries terminates at dimension $k \le m + 5 m^2 B$ with all entries in $\{0, 1, -1\}$. $\square$

**Proposition 3.2 (`#P`-hardness of factor-$2$ multiplicative $\{0, 1, -1\}$ squared permanents).** *Suppose a randomized subroutine $\mathcal{M}$, given any matrix $W' \in \{0, 1, -1\}^{k \times k}$, outputs in $\operatorname{poly}(k)$ time a real number $\widehat{V}$ satisfying $\frac{1}{2}|\operatorname{Per}(W')|^2 \le \widehat{V} \le 2|\operatorname{Per}(W')|^2$ with probability at least $2/3$. Then $\mathsf{FP}^{\#\mathsf{P}} \subseteq \mathsf{FBPP}^{\mathcal{M}}$.*

*Proof.* By Valiant's theorem (*Theoret. Comput. Sci.* 8, 189–201 (1979)), computing $\operatorname{Per}(X^{(0)})$ for $X^{(0)} \in \{0, 1\}^{m_0 \times m_0}$ is `#P`-complete. Using Hopcroft–Karp bipartite matching in polynomial time, check whether $\operatorname{Per}(X^{(0)}) = 0$; if nonzero, permute columns so $X^{(0)}_{ii} = 1$ for all $1 \le i \le m_0$, ensuring every trailing principal minor $Y_s$ ($1 \le s \le m_0$) has $\operatorname{Per}(Y_s) \ge 1$. Inductively from $s = 1$ to $m_0$, suppose $\operatorname{Per}(Y_{s-1}) \in [1, (s-1)!]$ is known, and for dyadic rationals $r = P / 2^q$ ($|P| \le 2^{q + s \log_2 s + 2}$, $q \le Q_{\max} := \lceil 4 s \log_2(s + 2) + 10\rceil$) define $Y_s^{[r]}$ by replacing $(Y_s)_{1, 1}$ with $(Y_s)_{1, 1} - r$, so $\operatorname{Per}(Y_s^{[r]}) = \operatorname{Per}(Y_s) - r \operatorname{Per}(Y_{s-1})$. Multiply row $1$ of $Y_s^{[r]}$ by $2^q$ to obtain an integer matrix $M_{s, r} \in \mathbb{Z}^{s \times s}$ with entry bit-length $B = O(s \log s)$ and $\operatorname{Per}(M_{s, r}) = 2^q \operatorname{Per}(Y_s^{[r]})$. By Lemma 3.1, compile $M_{s, r}$ into $W'_{s, r} \in \{0, 1, -1\}^{k \times k}$ of size $k = O(s^3 \log s)$. Taking the median of $O(\log(m_0^2 \log m_0))$ independent calls to $\mathcal{M}(W'_{s, r})$ and dividing by $2^{2q}$ yields a factor-$2$ multiplicative estimate $\widetilde{\mathcal{O}}(Y_s^{[r]})$ of $|\operatorname{Per}(Y_s^{[r]})|^2$ across all $O(m_0^2 \log m_0)$ search steps with joint success probability $\ge 9/10$.

At step $t$ of the adaptive interval-halving search for $r^* := \operatorname{Per}(Y_s)/\operatorname{Per}(Y_{s-1})$ (initialized at $r(0) = 0$), $\beta_t := \sqrt{2\,\widetilde{\mathcal{O}}(Y_s^{[r(t)]})} / \operatorname{Per}(Y_{s-1})$ satisfies $|r(t) - r^*| \le \beta_t$. Dividing $[r(t) - \beta_t, r(t) + \beta_t]$ into $L_{\mathrm{seg}} = 8$ equal subintervals and rounding their grid points to denominator $2^{Q_{\max}}$ (perturbing $s_i$ by $\le 2^{-Q_{\max}} \le \beta_t / 16$ whenever $\widetilde{\mathcal{O}}(Y_s^{[r(t)]}) \ge 1/16$) guarantees a grid point $s_i$ with $|s_i - r^*| \le \frac{3}{16}\beta_t$, for which
$$
\widetilde{\mathcal{O}}(Y_s^{[s_i]}) \le 2(s_i - r^*)^2 \operatorname{Per}(Y_{s-1})^2 \le 2 \cdot \frac{9}{256} \beta_t^2 \operatorname{Per}(Y_{s-1})^2 = \frac{9}{64}\,\widetilde{\mathcal{O}}(Y_s^{[r(t)]}) < \frac{1}{2}\,\widetilde{\mathcal{O}}(Y_s^{[r(t)]}).
$$
Choosing $r(t + 1) = \arg\min_i \widetilde{\mathcal{O}}(Y_s^{[s_i]})$ halves the objective at each iteration; within $T = O(s \log s)$ steps $\widetilde{\mathcal{O}}(Y_s^{[r(T)]}) < 1/16$, whence $|r(T) \operatorname{Per}(Y_{s-1}) - \operatorname{Per}(Y_s)| \le \sqrt{2 / 16} < 1/2$, recovering the exact integer $\operatorname{Per}(Y_s)$ by rounding $r(T)\operatorname{Per}(Y_{s-1})$. $\square$

---

## 4. Harmonic Complex-Circle Square Method and Rational Monic LP Berlekamp–Welch Decoding

### 4.1 Bypassing the real-interval complex phase obstruction on complex circles

As shown in Appendix E of `arXiv:2411.04566`, real-interval modulus-squared evaluations $|p(t)|^2$ ($t \in [-1, 1]$) cannot determine a degree-$d$ complex polynomial $p$ up to a global phase: $p_d(t) = \sum_{j=0}^d (i t / 2)^j / j!$ satisfies $\sup_{[-1, 1]} ||p_d(t)| - 1| \le 2^{-d} / d!$, yet $\inf_{|\omega|=1} \sup_{[0, 1]} |p_d(t) - \omega| > 1/4$. We bypass Conjecture 19 of `arXiv:2411.04566` altogether by moving the perturbation parameter $z \in \mathbb{C}$ onto a circle $|z| = r > 0$.

**Lemma 4.1 (Harmonic complex-circle polynomialization and square-root gain).** *Let $f(z) = \sum_{j=0}^d c_j z^j \in \mathbb{C}[z]$ have degree at most $d$, and fix $r > 0$. For every $w \in S^1 := \{\zeta \in \mathbb{C} : |\zeta| = 1\}$, since $\overline{w} = w^{-1}$, the shifted observable*
$$
G_f(w) := w^d \bigl|f(r w)\bigr|^2 = w^d \left(\sum_{j=0}^d c_j r^j w^j\right)\left(\sum_{k=0}^d \overline{c_k} r^k w^{-k}\right) = \sum_{m=0}^{2d} G_{f, m}\, w^m
$$
*coincides on $S^1$ with an ordinary holomorphic polynomial of degree $2d$ in $w$ whose leading coefficient is*
$$
G_{f, 2d} = c_d\,\overline{c_0}\,r^d.
$$
*In particular, if $L \ge 2d + 1$ and $\zeta_\ell = e^{2\pi i \ell / L}$ ($0 \le \ell < L$), then $\frac{1}{L}\sum_{\ell=0}^{L-1} |f(r\zeta_\ell)|^2 \zeta_\ell^{-d} = c_d\,\overline{c_0}\,r^d$ (`harmonicCircleIndexUniqueness` and `harmonicCircleDFTIdentity` in `PC9832.lean`).*

*Proof.* Expanding the product gives exponents $d + j - k \in \{0, 1, \dots, 2d\}$ as $0 \le j, k \le d$. The top exponent $d + j - k = 2d$ occurs if and only if $(j, k) = (d, 0)$, giving $G_{f, 2d} = c_d \overline{c_0} r^d$. On $L$-th roots of unity with $L \ge 2d + 1$, $j - k - d \in [-2d, 0]$ is divisible by $L$ iff $j - k - d = 0$, i.e., $(j, k) = (d, 0)$. $\square$

Note the twofold exponential gain over real-interval degree-$2d$ extraction of $|c_d|^2$: (i) the radius attenuation is $r^d$ rather than $r^{2d}$, halving the Remez degree from $2d$ to $d$; and (ii) $c_d$ is multiplied by $\overline{c_0} = \overline{f(0)} \sim \sqrt{n!}$, so additive noise $\gamma$ on $|f(r w)|^2$ divides by $|\overline{c_0}| r^d \sim \sqrt{n!} r^d$ (`squareRootNoiseSuppression`), achieving the full complex square-method gain without phase disambiguation.

### 4.2 Exact rational Pythagorean nodes on $S^1$ and non-asymptotic Lagrange separation

To build an exact rational linear program in $\mathsf{P}$ (avoiding irrational roots of unity), we place $L$ rational stereographic nodes on $S^1$. For $L \ge 2$ and $0 \le \ell < L$, set
$$
\tau_\ell := \frac{2\ell - (L - 1)}{L} \in (-1, 1), \qquad w_\ell := \frac{1 - \tau_\ell^2}{1 + \tau_\ell^2} + i\,\frac{2\tau_\ell}{1 + \tau_\ell^2} \in S^1 \cap \mathbb{Q}(i).
$$

**Lemma 4.2 (Chordal separation and Lagrange coefficient bound on Pythagorean nodes).** *Every $w_\ell$ satisfies $|w_\ell| = 1$, and for all $0 \le a \ne b < L$ (`pythagoreanCircleUnitModulus` and `pythagoreanCircleSeparationSq` in `PC9832.lean`),*
$$
|w_a - w_b| = \frac{2|\tau_a - \tau_b|}{\sqrt{(1 + \tau_a^2)(1 + \tau_b^2)}} \ge |\tau_a - \tau_b| = \frac{2|a - b|}{L}.
$$
*Consequently, for any subset $I \subseteq \{0, \dots, L - 1\}$ of cardinality $m + 1$ ($m \ge 1$) and any complex polynomial $H(w) = \sum_{s=0}^m h_s w^s$ of degree at most $m$, its top coefficient satisfies*
$$
|h_m| \le (m + 1)\left(\frac{e L}{m}\right)^m \max_{a \in I} |H(w_a)|.
$$

*Proof.* Since $\tau_a^2, \tau_b^2 \le 1$, $(1 + \tau_a^2)(1 + \tau_b^2) \le 4$, giving $|w_a - w_b|^2 = 4(\tau_a - \tau_b)^2 / [(1 + \tau_a^2)(1 + \tau_b^2)] \ge (\tau_a - \tau_b)^2$. Writing $I = \{a_0 < a_1 < \cdots < a_m\}$, Lagrange interpolation gives $h_m = \sum_{u=0}^m H(w_{a_u}) \prod_{v \ne u} (w_{a_u} - w_{a_v})^{-1}$. Because $|a_u - a_v| \ge |u - v|$,
$$
\prod_{v \ne u} |w_{a_u} - w_{a_v}| \ge \left(\frac{2}{L}\right)^m u!\,(m - u)! \ge \left(\frac{2}{L}\right)^m \lfloor m/2\rfloor!\,\lceil m/2\rceil! = \left(\frac{2}{L}\right)^m \prod_{t=1}^m \lceil t/2\rceil.
$$
Since $\lceil t/2\rceil \ge t/2$ for all $t \ge 1$ and $m! \ge (m / e)^m$, we have $\prod_{t=1}^m \lceil t/2\rceil \ge 2^{-m} m! \ge (m / (2e))^m$, so $\prod_{v \ne u} |w_{a_u} - w_{a_v}|^{-1} \le (e L / m)^m$. Summing over the $m + 1$ indices $u$ yields the claim. $\square$

### 4.3 Polynomial-time Monic LP Berlekamp–Welch decoder (eliminating the $\mathsf{NP}$ oracle)

Unlike finite-field Berlekamp–Welch (where $N(w_\ell) = y_\ell E(w_\ell)$ is homogeneous and solved by Gaussian elimination), noisy real/complex evaluations require bounding $|N(w_\ell) - y_\ell E(w_\ell)| \le B \gamma$; naive normalization $E(0) = 1$ fails when outliers vanish near $0$, which is why `arXiv:2102.01738` and `arXiv:2411.04566` resorted to an $\mathsf{NP}$ oracle. Fixing $E$ to be **monic** ($e_{k_{\mathrm{err}}} = 1$) makes feasibility convex and decidable in deterministic polynomial time.

**Proposition 4.3 (Deterministic polynomial-time Monic LP decoder on $S^1$).** *Let $G(w) = \sum_{s=0}^{2d} G_s w^s \in \mathbb{C}[w]$ have degree at most $2d$, let $w_0, \dots, w_{L-1} \in S^1 \cap \mathbb{Q}(i)$ be the Pythagorean nodes of Lemma 4.2, and let $k_{\mathrm{err}} \in \mathbb{Z}_{\ge 0}$ satisfy $L - 2 k_{\mathrm{err}} \ge 2d + 1$. Given rational observations $\widetilde{y}_0, \dots, \widetilde{y}_{L-1} \in \mathbb{Q}(i)$ and rational $\gamma > 0$ such that $|\{\ell : |\widetilde{y}_\ell - G(w_\ell)| > \gamma\}| \le k_{\mathrm{err}}$, set $m := 2d + k_{\mathrm{err}}$ and consider the rational linear program over $e_0, \dots, e_{k_{\mathrm{err}}-1} \in \mathbb{C}$ and $n_0, \dots, n_m \in \mathbb{C}$ (identified with $2 k_{\mathrm{err}} + 2(m + 1)$ real variables), where $E(w) := w^{k_{\mathrm{err}}} + \sum_{s=0}^{k_{\mathrm{err}}-1} e_s w^s$ and $N(w) := \sum_{s=0}^m n_s w^s$:*
$$
\forall \ell \in \{0, \dots, L - 1\}: \quad |\operatorname{Re} E(w_\ell)| \le 2^{k_{\mathrm{err}}},\quad |\operatorname{Im} E(w_\ell)| \le 2^{k_{\mathrm{err}}},\quad |\operatorname{Re}(N(w_\ell) - \widetilde{y}_\ell E(w_\ell))| \le 2^{k_{\mathrm{err}}}\gamma,\quad |\operatorname{Im}(N(w_\ell) - \widetilde{y}_\ell E(w_\ell))| \le 2^{k_{\mathrm{err}}}\gamma.
$$
*Then: (i) the LP is feasible and solvable in deterministic $\operatorname{poly}(L, \text{bit-length})$ time; and (ii) EVERY feasible solution returns a top coefficient $n_m$ satisfying*
$$
|n_m - G_{2d}| \le 2\sqrt{2}\,(m + 1)\, 2^{k_{\mathrm{err}}} \left(\frac{e L}{m}\right)^m \gamma.
$$

*Proof.* Let $B_{\mathrm{bad}} := \{\ell : |\widetilde{y}_\ell - G(w_\ell)| > \gamma\}$ ($|B_{\mathrm{bad}}| \le k_{\mathrm{err}}$), pad $B_{\mathrm{bad}}$ to a subset $S_{\mathrm{bad}}$ of size $k_{\mathrm{err}}$, and define $E^*(w) := \prod_{\ell \in S_{\mathrm{bad}}} (w - w_\ell)$ and $N^*(w) := G(w) E^*(w)$. Then $E^*$ is monic of degree $k_{\mathrm{err}}$, $\deg N^* \le 2d + k_{\mathrm{err}} = m$, and for every $\ell$, $|E^*(w_\ell)| = \prod_{u \in S_{\mathrm{bad}}} |w_\ell - w_u| \le 2^{k_{\mathrm{err}}}$. On $\ell \in S_{\mathrm{bad}}$, $E^*(w_\ell) = N^*(w_\ell) = 0$, so $N^*(w_\ell) - \widetilde{y}_\ell E^*(w_\ell) = 0$ regardless of how large $\widetilde{y}_\ell$ is. On $\ell \notin S_{\mathrm{bad}}$, $|N^*(w_\ell) - \widetilde{y}_\ell E^*(w_\ell)| = |G(w_\ell) - \widetilde{y}_\ell| \cdot |E^*(w_\ell)| \le 2^{k_{\mathrm{err}}}\gamma$. Hence $(E^*, N^*)$ is feasible, and Khachiyan's ellipsoid / interior-point LP solver finds an exact rational feasible point $(E, N)$ in deterministic polynomial time.

For soundness, let $(E, N)$ be any feasible solution and form the polynomial $H(w) := N(w) - G(w) E(w)$ of degree at most $m = 2d + k_{\mathrm{err}}$; since $E$ is monic of degree $k_{\mathrm{err}}$, the coefficient of $w^m$ in $H(w)$ is $h_m = n_m - G_{2d}$. On the set $I_{\mathrm{good}} := \{0, \dots, L - 1\} \setminus B_{\mathrm{bad}}$ of size at least $L - k_{\mathrm{err}} \ge 2d + k_{\mathrm{err}} + 1 = m + 1$, $|E(w_\ell)| \le \sqrt{2}\,2^{k_{\mathrm{err}}}$ and $|N(w_\ell) - \widetilde{y}_\ell E(w_\ell)| \le \sqrt{2}\,2^{k_{\mathrm{err}}}\gamma$, so (`monicLPPointwiseResidualBound` in `PC9832.lean`)
$$
|H(w_\ell)| \le |N(w_\ell) - \widetilde{y}_\ell E(w_\ell)| + |\widetilde{y}_\ell - G(w_\ell)|\,|E(w_\ell)| \le 2\sqrt{2}\,2^{k_{\mathrm{err}}}\gamma.
$$
Applying Lemma 4.2 to a subset $I \subseteq I_{\mathrm{good}}$ of size $m + 1$ proves $|n_m - G_{2d}| = |h_m| \le 2\sqrt{2}(m + 1) 2^{k_{\mathrm{err}}} (e L / m)^m \gamma$. $\square$

### 4.4 Single-polynomial Kronecker real-interval dilution for all $\delta \in (0, 1/4)$

Because taking the median of independent trials without failure detection requires each trial to succeed with probability strictly above $1/2$, union-bounding two separate circle decodings requires per-circle Markov failure strictly below $1/4$ (hence $\delta < 1/8$, §5.2). To cover the full range $\delta \in (0, 1/4)$ (and in particular $1/8 \le \delta < 1/4$), we decode a **single** real-parameter diluted trajectory: for $W' \in \{0, 1, -1\}^{k \times k}$ and $q := 2k + 1$, set
$$
A_{\mathrm{Kron}}(t) := X + t\,(I_k \oplus 0_{n-k}) + t^{2k+1}\,(W' \oplus 0_{n-k}) \qquad (t \in [-r, r] \subset \mathbb{R}).
$$
Expanding $\operatorname{Per}(A_{\mathrm{Kron}}(t))$ over $\sigma \in S_n$, each $i \in \{1, \dots, k\}$ picks up $t^{2k+1} W'_{i, \sigma(i)}$ (choice $A$), $t\,\mathbf{1}_{\sigma(i)=i}$ (choice $B$), or $X_{i, \sigma(i)}$ (choice $C$). Hence $P(t) := |\operatorname{Per}(A_{\mathrm{Kron}}(t))|^2$ is a real polynomial of degree $D = 2k(2k + 1)$ whose exponent $(a_1 + a_2)(2k + 1) + (b_1 + b_2)$ equals $2k$ iff $(a_1, a_2, b_1, b_2) = (0, 0, k, k)$ and equals $D$ iff $(a_1, a_2, b_1, b_2) = (k, k, 0, 0)$ (`kroneckerBaseExponentIsolation` in `PC9832.lean`). Thus a single real polynomial simultaneously satisfies
$$
[t^{2k}]\,P(t) = |\operatorname{Per}(X_D)|^2, \qquad [t^{2k(2k+1)}]\,P(t) = |\operatorname{Per}(W')|^2\,|\operatorname{Per}(X_D)|^2,
$$
where $X_D$ is the bottom-right $(n - k) \times (n - k)$ minor of $X$. Querying $M$ uniform rational points $u_j = -1 + \frac{2j}{M-1}$ ($t_j = r u_j$) with $k_{\mathrm{err}} = \lfloor \theta M\rfloor$ ($\delta < \theta < 1/2$, $M - 2 k_{\mathrm{err}} \ge D + 2$, `monicLPUniqueDecodingCount`) and solving the real Monic LP $|E(u_j)| \le 2^{k_{\mathrm{err}}}$, $|N(u_j) - \widetilde{y}_j E(u_j)| \le 2^{k_{\mathrm{err}}}\gamma$ ($\deg N \le m := D + k_{\mathrm{err}}$), the residual polynomial $H(u) := N(u) - P(r u) E(u)$ ($\deg H \le m$) satisfies $|H(u_j)| \le 2\cdot 2^{k_{\mathrm{err}}}\gamma$ on at least $M - k_{\mathrm{err}} \ge m + 1$ good grid points of pairwise separation $\ge \frac{2}{M-1}$, so real Lagrange extrapolation gives $\max_{z \in [-1, 1]} |H(z)| \le (m + 1)\bigl(\frac{2e(M - 1)}{m}\bigr)^m \cdot 2\cdot 2^{k_{\mathrm{err}}}\gamma$. Ordering a uniform grid of $m + 2$ points on $[-1, 1]$ (gap $\frac{2}{m+1}$) by decreasing $|E(z_{(1)})| \ge \cdots \ge |E(z_{(m+2)})|$, monic Lagrange interpolation of $u^{k_{\mathrm{err}}}$ on the trailing $k_{\mathrm{err}} + 1$ points $\{z_{(D+2)}, \dots, z_{(m+2)}\}$ forces $|E(z_{(i)})| \ge |E(z_{(D+2)})| \ge k_{\mathrm{err}}! (m + 1)^{-k_{\mathrm{err}}}$ for every $1 \le i \le D + 1$. Interpolating the degree-$D$ polynomial $\widetilde{P}(u)$ through $(z_{(i)}, N(z_{(i)})/E(z_{(i)}))$ ($1 \le i \le D + 1$, where $|N(z_{(i)})/E(z_{(i)}) - P(r z_{(i)})| = |H(z_{(i)})|/|E(z_{(i)})|$) and bounding every monomial of $\widetilde{P}(u)$ by $3^D \|\widetilde{P} - P(r\cdot)\|_{L^\infty[-1,1]}$ via the Chebyshev recursion $\|T_s\|_1 \le 3^s$ recovers both $[t^{2k}]P$ and $[t^D]P$ in deterministic polynomial time with amplification $e^{O(k^2 \log(M/r))}$ whenever $|B_{\mathrm{bad}}| \le k_{\mathrm{err}}$ (valid deterministically for any outlier fraction $\theta < 1/2$).

**Explicit per-trial success bound $> 1/2$ for all $\delta \in (0, 1/4)$.** Fix $\delta \in (0, 1/4)$ and set $\sigma_1 := \frac{1}{4} - \delta \in (0, 1/4)$, $\alpha \in (0, \gamma/2)$, $k := \lfloor n^\alpha\rfloor$ ($D = 2k(2k+1) = \Theta(n^{2\alpha})$), $\eta_{\mathrm{TV}} := \frac{\sigma_1}{8}$, and $\theta_1 := \frac{1}{2} - \frac{\sigma_1}{2} \in (\frac{3}{8}, \frac{1}{2})$. Choose $r := 2^{-\lceil \log_2(2k / \eta_{\mathrm{TV}}) + 3\rceil} \le \frac{\eta_{\mathrm{TV}}}{16 k} < \frac{1}{2}$, $M := \lceil \frac{D + 4}{\sigma_1}\rceil + 4$, and $k_{\mathrm{err}} := \lfloor \theta_1 M\rfloor$, so $M - 2 k_{\mathrm{err}} \ge \sigma_1 M \ge D + 4 \ge D + 2$ and $k_{\mathrm{err}} + 1 > \theta_1 M$. Rounding $t_j = r u_j$ and $t_j^{2k+1}$ to $b(n)$ dyadic bits gives dyadic shifts $Z_j \in 2^{-b(n)}\mathbb{Z}^{n \times n}$ with $\|Z_j\|_{\mathrm{HS}} \le 2 r k \le \frac{\eta_{\mathrm{TV}}}{8}$, so Pinsker's inequality ($D_{\mathrm{TV}} \le \|Z_j\|_{\mathrm{HS}} / \sqrt{2} < \frac{\eta_{\mathrm{TV}}}{2}$) and Lemma 5.1 ($\le \frac{\eta_{\mathrm{TV}}}{2}$ for large $n$) bound each point's query failure probability above $\gamma_{\mathrm{err}} = 2\epsilon(n)n!$ by $p_{\mathrm{q}} \le \delta + \eta_{\mathrm{TV}} = \frac{1}{4} - \frac{7}{8}\sigma_1$. By Markov's inequality on the integer count $|B_{\mathrm{bad}}|$,
$$
\Pr\bigl[|B_{\mathrm{bad}}| > k_{\mathrm{err}}\bigr] = \Pr\bigl[|B_{\mathrm{bad}}| \ge k_{\mathrm{err}} + 1\bigr] < \frac{p_{\mathrm{q}} M}{\theta_1 M} \le \frac{\frac{1}{4} - \frac{7}{8}\sigma_1}{\frac{1}{2} - \frac{1}{2}\sigma_1} = \frac{1}{2} - \frac{5\sigma_1}{4(1 - \sigma_1)} < \frac{1}{2} - \frac{5}{4}\sigma_1.
$$
By Theorem 2.3 (with $\varepsilon_D = \sqrt{\frac{\sigma_1}{4(n - k)}}$) and Lemma 5.1's coupling ($\le \frac{\sigma_1}{4}$ for large $n$), $|\operatorname{Per}(\widehat{X}_D)|^2 \ge \frac{\sigma_1}{8(n - k)}(n - k)! = n!\,e^{-O(k \ln n)}$ fails with probability at most $\eta_{\mathrm{sb}} := \frac{\sigma_1}{2}$. Union-bounding the single-trajectory Markov failure and this minor small-ball event yields total per-trial failure probability strictly below $(\frac{1}{2} - \frac{5}{4}\sigma_1) + \frac{\sigma_1}{2} = \frac{1}{2} - \frac{3}{4}\sigma_1$, so **each independent trial succeeds with probability at least $\frac{1}{2} + \frac{3}{4}(\frac{1}{4} - \delta) > \frac{1}{2}$** (whereas for $\delta \ge 1/4$, Markov's guarantee $1 - \delta / \theta < 1 - 2\delta \le 1/2$ does not exceed $1/2$ without additional failure verification). Taking the median of $R_1 := 2\lceil \frac{8\ln 6}{9\sigma_1^2}\rceil + 1 = O(\sigma_1^{-2})$ independent trials, Hoeffding's inequality bounds the probability that at least $(R_1 + 1)/2$ trials fail by $\exp(-2 R_1 (3\sigma_1 / 4)^2) \le 1/6 < 1/3$, boosting overall success to $\ge 5/6 > 2/3$. Since $D \ln(M / r) = O(n^{2\alpha}\ln n) = o(n^\gamma)$, choosing $C_{\gamma, \delta}$ sufficiently large ensures that the recovered ratio $\widehat{V} := ([t^D]\widetilde{P})/([t^{2k}]\widetilde{P})$ approximates $|\operatorname{Per}(W')|^2 \in \mathbb{Z}_{\ge 0}$ within additive error $\le 1/4$ (hence within multiplicative factor $2$).

---

## 5. Finite-Precision Gaussian Sampling and Proof of Theorem 1.1

### 5.1 Polynomial-time dyadic complex Gaussian sampler and rounding-error control

**Lemma 5.1 (Exact TV-close dyadic complex Gaussian sampling and permanent Lipschitz bound).** *Given $n \ge 1$, bit precision $b \in \mathbb{Z}_{\ge 1}$, and cutoff $M_{\mathrm{cut}} = 2^{b_{\mathrm{int}}} \ge 4\sqrt{n}$, one can sample in $\mathsf{BPP}$ (time $\operatorname{poly}(n, b, b_{\mathrm{int}})$) a dyadic matrix $\widehat{X} \in (2^{-(b + n^2)}\mathbb{Z}[i])^{n \times n}$ whose rounded projection $\widetilde{X} := \operatorname{round}_{b, M_{\mathrm{cut}}}(\widehat{X})$ has total variation distance $\le 2^{-n^2}$ from the rounded complex Ginibre law $\mathcal{D}_{n, b, M_{\mathrm{cut}}}$, and such that for every shift $Z \in \mathbb{C}^{n \times n}$ with $|Z_{ij}| \le 1$, with probability at least $1 - 2 n^2 e^{-M_{\mathrm{cut}}^2} - 2^{-n^2}$,*
$$
\Bigl|\bigl|\operatorname{Per}\bigl(\operatorname{round}_{b, M_{\mathrm{cut}}}(\widehat{X} + Z)\bigr)\bigr|^2 - |\operatorname{Per}(\widehat{X} + Z)|^2\Bigr| \le 4\,(n!)^2\,(2 M_{\mathrm{cut}})^{2n}\, 2^{-b}.
$$

*Proof.* Each real coordinate $G \sim \mathcal{N}(0, 1/2)$ maps bijectively to $U = \Phi(\sqrt{2}\,G) \sim \operatorname{Unif}(0, 1)$. Drawing $B_{\mathrm{unif}} := 2b + 4 b_{\mathrm{int}} + 2 n^2 + 20$ unbiased bits defines a dyadic uniform interval $[u, u + 2^{-B_{\mathrm{unif}}})$; evaluating $\Phi$ via truncated Taylor/continued-fraction rational arithmetic to $2^{-B_{\mathrm{unif}} - 10}$ precision decides which $2^{-(b + n^2)}$-bin $\Phi^{-1}(U)/\sqrt{2}$ falls into whenever $[u, u + 2^{-B_{\mathrm{unif}}})$ does not straddle a bin boundary. Since the $2 M_{\mathrm{cut}} 2^{b + n^2}$ bin boundaries in $[-M_{\mathrm{cut}}, M_{\mathrm{cut}}]$ have $\Phi$-measure at most $2^{-B_{\mathrm{unif}}} \cdot 2 M_{\mathrm{cut}} 2^{b + n^2}$ per coordinate, summing over $2 n^2$ coordinates bounds the total variation distance between $\operatorname{round}_{b, M_{\mathrm{cut}}}(\widehat{X})$ and $\mathcal{D}_{n, b, M_{\mathrm{cut}}}$ by $\le 2^{-n^2}$ (and similarly for $\widehat{X} + Z$ when $Z \in 2^{-b}\mathbb{Z}[i]^{n \times n}$). When $\max_{i, j} |\widehat{X}_{ij}| \le M_{\mathrm{cut}} - 1$ (probability $\ge 1 - 4 n^2 e^{-(M_{\mathrm{cut}}-1)^2}$), neither $\widehat{X}$ nor $\widehat{X} + Z$ saturates the clamp $M_{\mathrm{cut}}$, so entrywise rounding alters each complex entry by at most $\sqrt{2}\cdot 2^{-b-1} < 2^{-b}$. Since $|\widehat{X}_{ij} + Z_{ij}| \le \sqrt{2}\,M_{\mathrm{cut}}$, multilinearity of the permanent gives $|\operatorname{Per}(Y') - \operatorname{Per}(Y)| \le n! (2 M_{\mathrm{cut}})^{n-1} n 2^{-b}$ and $||u|^2 - |v|^2| \le (|u| + |v|)|u - v| \le 4(n!)^2 (2 M_{\mathrm{cut}})^{2n} 2^{-b}$. $\square$

### 5.2 Proof of Theorem 1.1

Fix $\gamma \in (0, 1)$ and $\delta \in (0, 1/4)$. By Proposition 3.2, to solve any `#P` query on input size $m_0$ in $\mathsf{FBPP}^{\mathcal{O}}$, it suffices to multiplicatively approximate $|\operatorname{Per}(W')|^2$ within factor $2$ with probability $\ge 2/3$ in $\operatorname{poly}(n)$ time for any $W' \in \{0, 1, -1\}^{k \times k}$. When $\delta \in [1/8, 1/4)$ (and indeed for every $\delta \in (0, 1/4)$), the single-polynomial Kronecker real-interval reduction of §4.4 with $\alpha \in (0, \gamma/2)$ and $k = \lfloor n^\alpha\rfloor$ already achieves explicit per-trial success probability $\ge \frac{1}{2} + \frac{3}{4}(\frac{1}{4} - \delta) > \frac{1}{2}$ and boosts to $\ge 5/6 > 2/3$ via the median of $R_1 = O((1/4 - \delta)^{-2})$ independent trials. We now give the direct degree-$2k$ two-circle complex harmonic reduction for every $\delta \in (0, 1/8)$ (where $\alpha$ can be taken anywhere in $(0, \gamma)$, setting $k := \lfloor n^\alpha\rfloor$ and $n = \lceil k^{1/\alpha}\rceil = \operatorname{poly}(m_0)$).

Set $\sigma_2 := \frac{1}{8} - \delta \in (0, 1/8)$, $\eta_{\mathrm{TV}} := \frac{\sigma_2}{8} > 0$, and $\theta_2 := \frac{1}{2} - \frac{\sigma_2}{2} \in (\frac{7}{16}, \frac{1}{2})$. Choose $r := 2^{-\lceil \log_2(k / \eta_{\mathrm{TV}}) + 3\rceil} \le \frac{\eta_{\mathrm{TV}}}{8 k}$ (an exact dyadic rational) and $L := 2^{\lceil \log_2((2 k + 4) / \sigma_2) + 1\rceil} \ge \frac{2 k + 4}{\sigma_2}$ so that every Pythagorean node $w_\ell = \frac{1-\tau_\ell^2}{1+\tau_\ell^2} + i\frac{2\tau_\ell}{1+\tau_\ell^2}$ ($\tau_\ell = \frac{2\ell - (L-1)}{L}$) has denominator $(L^2 + (2\ell - L + 1)^2)$ of bit-length $O(\log k)$; let $\widetilde{z}_\ell \in 2^{-b(n)}\mathbb{Z}[i]$ be the $b(n)$-bit dyadic rounding of $z_\ell := r w_\ell$ ($|\widetilde{z}_\ell - z_\ell| < 2^{-b(n)}$). Choose $b_{\mathrm{int}}(n) = \lceil \log_2 n + 4\rceil$ ($M_{\mathrm{cut}} = 2^{b_{\mathrm{int}}} \ge 16 n$) and $b(n) = \lceil 6 n \log_2 n + 2 C_{\gamma, \delta} n^\gamma / \ln 2 + 40\rceil = O(n \log n)$ so both the matrix-rounding error of Lemma 5.1 and the shift-rounding perturbation $||\operatorname{Per}(\widehat{X} + \widetilde{z}_\ell B)|^2 - |\operatorname{Per}(\widehat{X} + z_\ell B)|^2|$ are each $\le \frac{1}{4}\epsilon(n) n!$ and $2^{-b(n)} \le r$.

For any $B \in \{W_{\mathrm{dil}}, I_{\mathrm{dil}}\}$ ($W_{\mathrm{dil}} := W' \oplus 0_{n-k}$, $I_{\mathrm{dil}} := I_k \oplus 0_{n-k}$) and $0 \le \ell < L$, $\|\widetilde{z}_\ell B\|_{\mathrm{HS}} \le (r + 2^{-b(n)}) k \le 2 r k \le \frac{\eta_{\mathrm{TV}}}{4}$. Because $\mathcal{N}_{\mathbb{C}}(\mu, 1) \simeq \mathcal{N}(\operatorname{Re}\mu, 1/2) \otimes \mathcal{N}(\operatorname{Im}\mu, 1/2)$ has $D_{\mathrm{KL}}(\mathcal{N}_{\mathbb{C}}(\mu, 1) \,\|\, \mathcal{N}_{\mathbb{C}}(0, 1)) = |\mu|^2$, Pinsker's inequality gives
$$
D_{\mathrm{TV}}\bigl(\mathcal{N}_{\mathbb{C}}(\widetilde{z}_\ell B, 1)^{n \times n},\, \mathcal{N}_{\mathbb{C}}(0, 1)^{n \times n}\bigr) \le \sqrt{\tfrac{1}{2} D_{\mathrm{KL}}} = \frac{\|\widetilde{z}_\ell B\|_{\mathrm{HS}}}{\sqrt{2}} \le \frac{\eta_{\mathrm{TV}}}{4\sqrt{2}} < \frac{\eta_{\mathrm{TV}}}{2}.
$$
Since $\widetilde{z}_\ell B \in 2^{-b(n)}\mathbb{Z}[i]^{n \times n}$, data processing under $\operatorname{round}_{b, M_{\mathrm{cut}}}$ and Lemma 5.1 (contributing sampler/clamp error $\le 2^{-n^2} + 4 n^2 e^{-(M_{\mathrm{cut}}-1)^2} \le \frac{\eta_{\mathrm{TV}}}{2}$ for large $n$) imply that on each query $\operatorname{round}_{b, M_{\mathrm{cut}}}(\widehat{X} + \widetilde{z}_\ell B)$ ($0 \le \ell < L$), $\mathcal{O}$ fails to approximate $|\operatorname{Per}(\widehat{X} + z_\ell B)|^2$ within $\gamma_{\mathrm{err}} := 2 \epsilon(n) n!$ with probability at most $p_{\mathrm{q}} \le \delta + \eta_{\mathrm{TV}} = \frac{1}{8} - \frac{7}{8}\sigma_2$. Setting the outlier budget to $k_{\mathrm{err}} := \lfloor \theta_2 L\rfloor$ ensures $L - 2 k_{\mathrm{err}} \ge \sigma_2 L \ge 2k + 4 \ge 2k + 1$ and $k_{\mathrm{err}} + 1 > \theta_2 L$. By Markov's inequality on the integer count $|B_{\mathrm{bad}}(B)|$, for each $B \in \{W_{\mathrm{dil}}, I_{\mathrm{dil}}\}$,
$$
\Pr\bigl[|B_{\mathrm{bad}}(B)| > k_{\mathrm{err}}\bigr] = \Pr\bigl[|B_{\mathrm{bad}}(B)| \ge k_{\mathrm{err}} + 1\bigr] < \frac{p_{\mathrm{q}} L}{\theta_2 L} \le \frac{\frac{1}{8} - \frac{7}{8}\sigma_2}{\frac{1}{2} - \frac{1}{2}\sigma_2} = \frac{1}{4} - \frac{3\sigma_2}{2(1 - \sigma_2)} < \frac{1}{4} - \frac{3}{2}\sigma_2.
$$
Next, by Theorem 2.3 applied both to $X \sim \mathcal{N}_{\mathbb{C}}(0, 1)^{n \times n}$ (with $\varepsilon = \sqrt{\frac{3\sigma_2}{8 n}}$) and to its $(n - k) \times (n - k)$ minor $X_D$ (with $\varepsilon_D = \sqrt{\frac{3\sigma_2}{8(n - k)}}$), combined with Lemma 5.1's coupling between $\widehat{X}$ and $X$ (failure $\le \frac{\sigma_2}{4}$ for large $n$), the small-ball bounds $|\operatorname{Per}(\widehat{X})| \ge \sqrt{\frac{\sigma_2}{4 n}}\,\sqrt{n!}$ and $|\operatorname{Per}(\widehat{X}_D)| \ge \sqrt{\frac{\sigma_2}{4(n - k)}}\,\sqrt{(n - k)!} \ge \sqrt{n!}\,e^{-k \ln n - O(1)}$ fail with total probability at most $\frac{3}{8}\sigma_2 + \frac{3}{8}\sigma_2 + \frac{1}{4}\sigma_2 = \sigma_2$. By a union bound over both circles and the small-ball event on the same background matrix $\widehat{X}$, a single trial fails with probability strictly below
$$
2\Bigl(\frac{1}{4} - \frac{3}{2}\sigma_2\Bigr) + \sigma_2 = \frac{1}{2} - 2\sigma_2 < \frac{1}{2},
$$
so **each independent trial succeeds with probability strictly at least $\frac{1}{2} + 2\sigma_2 = \frac{1}{2} + 2(\frac{1}{8} - \delta) > \frac{1}{2}$**.

On every successful trial, Lemma 4.1 applied to $f_W(z) = \operatorname{Per}(\widehat{X} + z W_{\mathrm{dil}})$ and $f_I(z) = \operatorname{Per}(\widehat{X} + z I_{\mathrm{dil}})$ gives top coefficients
$$
G_{f_W, 2k} = \operatorname{Per}(W')\,\operatorname{Per}(\widehat{X}_D)\,\overline{\operatorname{Per}(\widehat{X})}\,r^k, \qquad G_{f_I, 2k} = \operatorname{Per}(\widehat{X}_D)\,\overline{\operatorname{Per}(\widehat{X})}\,r^k,
$$
with $|G_{f_I, 2k}| \ge n!\,e^{-O(k \ln n)}$. By Proposition 4.3, both Monic LPs execute in deterministic polynomial time and return $n_{m, W}$ and $n_{m, I}$ within additive error $E_{\mathrm{LP}} \le e^{O(k \ln(k/\sigma_2))} \epsilon(n) n!$. Since $k \ln n = O(n^\alpha \ln n) = o(n^\gamma)$, choosing $C_{\gamma, \delta}$ sufficiently large ensures $E_{\mathrm{LP}} / |G_{f_I, 2k}| \le (10 \cdot k!)^{-1}$, so the trial output $\widehat{V} := |n_{m, W} / n_{m, I}|^2$ approximates $|\operatorname{Per}(W')|^2 \in \mathbb{Z}_{\ge 0}$ within additive error $\le 1/4$ (hence within multiplicative factor $2$). Finally, running $R_2 := 2\lceil \frac{\ln 6}{8\sigma_2^2}\rceil + 1 = O(\sigma_2^{-2}) = O(1)$ independent trials and returning the sample median $\operatorname{med}(\widehat{V}_1, \dots, \widehat{V}_{R_2})$, the median can leave $[\frac{1}{2}|\operatorname{Per}(W')|^2, 2|\operatorname{Per}(W')|^2]$ only if at least $(R_2 + 1)/2 > R_2 / 2$ trials fail; by Hoeffding's inequality this occurs with probability at most $\exp(-2 R_2 (2\sigma_2)^2) \le 1/6 < 1/3$, yielding overall success probability $\ge 5/6 > 2/3$ and completing the proof of Theorem 1.1. $\square$

---

## 6. Optimal Hölder Shifted-Gaussian Attenuation and Proof of Theorem 1.2

### 6.1 Optimal Hölder exponent vs. Cauchy–Schwarz

In `arXiv:2411.04566` Lemma 7, shifted-Gaussian failure probabilities were bounded via Cauchy–Schwarz ($p = q = 2$), which halves the failure exponent of $\delta$ and inflates the required failure exponent to $16 e^5 n \approx 2374.6 n$. Optimizing the Hölder conjugate pair $(p, q)$ eliminates the exponent halving and reduces the constant by a factor of $16 e^4 > 873.5$:

**Lemma 6.1 (Optimal Hölder complex Gaussian shift attenuation).** *Let $S \subseteq \mathbb{C}^{n \times n}$ be measurable with $\Pr_{X \sim \mathcal{N}_{\mathbb{C}}(0, 1)^{n \times n}}[X \in S] \le \delta \in (0, 1)$, and let $Z \in \mathbb{C}^{n \times n}$ satisfy $s := \|Z\|_{\mathrm{HS}} > 0$. Set $L_{\delta} := \sqrt{\ln(1/\delta)}$. Whenever $L_{\delta} > s$ (`optimalHolderGaussianExponent` and `optimalHolderBeatsCauchySchwarz` in `PC9832.lean`),*
$$
\Pr_{X \sim \mathcal{N}_{\mathbb{C}}(0, 1)^{n \times n}}[X + Z \in S] \le \exp\bigl(-(L_{\delta} - s)^2\bigr).
$$

*Proof.* Identifying $\mathbb{C}^{n \times n} \simeq \mathbb{R}^{2n^2}$ with standard complex Gaussian probability measure $d\mu(u) = \pi^{-n^2} e^{-\|u\|_2^2}\,du$ and writing $v = Z$ ($\|v\|_2 = s$), we have $\Pr[X + Z \in S] = e^{-s^2} \int e^{2\langle v, u\rangle_{\mathbb{R}}} \mathbf{1}_S(u)\,d\mu(u)$. Applying Hölder's inequality with $p := L_{\delta} / s > 1$ and $q := p/(p - 1)$ ($1 - 1/p = 1/q$) gives
$$
\Pr[X + Z \in S] \le e^{-s^2} \left(\int e^{2p\langle v, u\rangle_{\mathbb{R}}}\,d\mu(u)\right)^{1/p} \delta^{1 - 1/p} = e^{(p - 1)s^2}\,\exp\bigl(-(1 - 1/p) L_{\delta}^2\bigr) = \exp\bigl(-(L_{\delta} - s)^2\bigr),
$$
since $(L_{\delta}/s - 1) s^2 - (1 - s/L_{\delta}) L_{\delta}^2 = -(L_{\delta} - s)^2$. Compared with Cauchy–Schwarz ($p = 2$, exponent $s^2 - L_{\delta}^2 / 2$), the exponent difference is $(L_{\delta} - 2s)^2 / 2 \ge 0$. $\square$

### 6.2 Exact fourth moment, Paley–Zygmund pre-selection, and proof of Theorem 1.2

**Lemma 6.2 (Exact fourth moment and Paley–Zygmund lower tail for complex Ginibre permanents).** *For $X \sim \mathcal{N}_{\mathbb{C}}(0, 1)^{n \times n}$, $\mathbb{E}[|\operatorname{Per}(X)|^4] = (n + 1)(n!)^2$, and consequently*
$$
\Pr\bigl[|\operatorname{Per}(X)|^2 \ge \tfrac{1}{2}\,n!\bigr] \ge \frac{1}{4(n + 1)}.
$$

*Proof.* Expanding $|\operatorname{Per}(X)|^4 = \sum_{\pi_1, \pi_2, \sigma_1, \sigma_2 \in S_n} \prod_{i=1}^n X_{i, \pi_1(i)} X_{i, \pi_2(i)} \overline{X_{i, \sigma_1(i)} X_{i, \sigma_2(i)}}$ and using $\mathbb{E}[Z^a \overline{Z}^b] = a!\,\delta_{a, b}$ for $Z \sim \mathcal{N}_{\mathbb{C}}(0, 1)$, a quadruple contributes nonzero expectation iff for every $i$, $\{\sigma_1(i), \sigma_2(i)\} = \{\pi_1(i), \pi_2(i)\}$ as multisets. Let $\tau := \pi_1^{-1}\pi_2 \in S_n$ have $f$ fixed points and $c$ cycles of length $\ge 2$. Each fixed point forces $\sigma_1(i) = \sigma_2(i) = \pi_1(i)$ with moment $\mathbb{E}[|Z|^4] = 2$, while each cycle of length $\ge 2$ admits exactly $2$ choices ($(\sigma_1, \sigma_2) = (\pi_1, \pi_2)$ or $(\pi_2, \pi_1)$ on the cycle) with unit moments $\mathbb{E}[|Z|^2]^2 = 1$. Hence each pair $(\pi_1, \pi_2)$ contributes $2^{f + c} = 2^{\mathrm{cyc}(\tau)}$. Summing over $\pi_1 \in S_n$ and $\tau \in S_n$ yields $n! \sum_{\tau \in S_n} 2^{\mathrm{cyc}(\tau)} = n! \prod_{j=0}^{n-1}(2 + j) = (n + 1)(n!)^2$. Applying the Paley–Zygmund inequality to $Y := |\operatorname{Per}(X)|^2 / n!$ ($\mathbb{E}[Y] = 1$, $\mathbb{E}[Y^2] = n + 1$) gives $\Pr[Y \ge 1/2] \ge (1 - 1/2)^2 / (n + 1) = \frac{1}{4(n+1)}$. $\square$

*Proof of Theorem 1.2.* Fix $\epsilon(n) = n^{-C_0}$ ($C_0 > 0$) and $\eta > 0$. Choose $\alpha \in (0, 1/2)$, set $k := \lfloor n^\alpha\rfloor$, and given $W' \in \{0, 1, -1\}^{k \times k}$ define $W := W' \oplus J_{n - k} \in \{0, 1, -1\}^{n \times n}$, where $J_{n-k}$ is the $(n - k) \times (n - k)$ all-ones matrix ($\operatorname{Per}(W) = (n - k)!\,\operatorname{Per}(W')$, $\|W\|_{\mathrm{HS}} \le n$). Set $b_{\mathrm{int}}(n) = \lceil \log_2 n + 4\rceil$ and $b(n) = \lceil 6 n \log_2 n + 2 C_0 \log_2 n + 40\rceil$ so rounding alters $|\operatorname{Per}|^2$ by at most $\frac{1}{4} n^{-C_0} n!$ (Lemma 5.1).

First, draw $T_0 := 16(n + 1)$ independent dyadic complex Ginibre matrices $\widehat{X}^{(1)}, \dots, \widehat{X}^{(T_0)}$ via Lemma 5.1 and query $\widehat{y}_{\mathrm{origin}}^{(t)} := \mathcal{O}(\operatorname{round}_{b, M_{\mathrm{cut}}}(\widehat{X}^{(t)}))$. By Lemma 6.2 and a union bound over $T_0$ unshifted oracle calls, with probability $\ge 1 - (1 - \frac{1}{4(n+1)})^{16(n+1)} - T_0 \delta(n) \ge 1 - e^{-4} - o(1) > 9/10$, all $T_0$ oracle calls succeed within $\gamma_{\mathrm{err}} := 2 n^{-C_0} n!$ and at least one index $t_*$ satisfies $\widehat{y}_{\mathrm{origin}} := \widehat{y}_{\mathrm{origin}}^{(t_*)} \ge \frac{1}{3} n!$. Fix $\widehat{X} := \widehat{X}^{(t_*)}$; then $|c_0|^2 := |\operatorname{Per}(\widehat{X})|^2 \ge \frac{1}{3} n! - \gamma_{\mathrm{err}} \ge \frac{1}{4} n!$ for large $n$, so $|c_0| \ge \frac{1}{2}\sqrt{n!}$ and (`squareRootNoiseSuppression`)
$$
\frac{\bigl|\sqrt{\widehat{y}_{\mathrm{origin}}} - |c_0|\bigr|}{|c_0|} \le \frac{\gamma_{\mathrm{err}}}{|c_0|^2} \le 8\,n^{-C_0}.
$$

Second, for each candidate $t \in \{1, \dots, T_0\}$, consider $f_t(z) := \operatorname{Per}(\widehat{X}^{(t)} + z W)$ on the circle $|z| = r := \sqrt{(e + \eta/2)/n}$ at the $L = 2n + 1$ roots of unity $\zeta_\ell = e^{2\pi i \ell / (2n + 1)}$ ($0 \le \ell \le 2n$). To execute in finite precision within $\mathsf{BPP}$, compute $b(n)$-bit dyadic approximations $\widetilde{z}_\ell \in 2^{-b(n)}\mathbb{Z}[i]$ to $r\zeta_\ell$ ($|\widetilde{z}_\ell - r\zeta_\ell| < 2^{-b(n)}$) and $(b(n) + 10)$-bit dyadic approximations $\widetilde{\zeta}_\ell^{(-n)} \in 2^{-(b(n)+10)}\mathbb{Z}[i]$ to $\zeta_\ell^{-n}$ ($|\widetilde{\zeta}_\ell^{(-n)} - \zeta_\ell^{-n}| < 2^{-(b(n)+10)}$) in deterministic $\operatorname{poly}(n, b(n))$ time via truncated Taylor series of $\sqrt{\cdot}$ and $\exp$, and form the dyadic shift matrices $Z_\ell := \widetilde{z}_\ell W \in 2^{-b(n)}\mathbb{Z}[i]^{n \times n}$. Because $Z_\ell \in 2^{-b(n)}\mathbb{Z}[i]^{n \times n}$, Lemma 5.1 guarantees that $\operatorname{round}_{b, M_{\mathrm{cut}}}(\widehat{X}^{(t)} + Z_\ell)$ has total variation distance $\le 2^{-n^2} \ll e^{-(e+\eta)n}$ from the exact rounded pushforward of $\mathcal{N}_{\mathbb{C}}(Z_\ell, 1)^{n \times n}$, while both the matrix-rounding perturbation and the shift perturbation $||\operatorname{Per}(\widehat{X}^{(t)} + \widetilde{z}_\ell W)|^2 - |\operatorname{Per}(\widehat{X}^{(t)} + r\zeta_\ell W)|^2|$ are bounded by $4(n!)^2 (2 M_{\mathrm{cut}})^{2n} 2^{-b(n)} \le \frac{1}{4} n^{-C_0} n!$. Moreover, for all large $n$, $\|Z_\ell\|_{\mathrm{HS}} \le (r + 2^{-b(n)})n \le \sqrt{(e + 3\eta/4)n}$ while $L_{\delta} = \sqrt{(e + \eta)n}$. Hence Lemma 6.1 and an unconditional union bound over all $T_0(2n + 2) = O(n^2)$ queries guarantee that $\mathcal{O}$ succeeds on $\operatorname{round}_{b, M_{\mathrm{cut}}}(\widehat{X}^{(t)} + Z_\ell)$ — yielding $\widehat{y}_\ell$ within $\frac{7}{4} n^{-C_0} n!$ of $|f_t(r\zeta_\ell)|^2$ — across *all* $T_0$ candidates simultaneously with probability $1 - O(n^2)\exp(-(\sqrt{e + \eta} - \sqrt{e + 3\eta/4})^2 n) - O(n^2) 2^{-n^2} = 1 - e^{-\Omega(n)}$ (while at runtime the reduction queries only the $2n + 1$ points of the selected candidate $t_*$!).

On the selected candidate $t_*$, Lemma 4.1 (`harmonicCircleDFTIdentity`) applied with the dyadic weights $\widetilde{\zeta}_\ell^{(-n)}$ gives the discrete Fourier estimate $\widehat{G}_{2n} := \frac{1}{2n + 1}\sum_{\ell=0}^{2n} \widehat{y}_{\ell}\,\widetilde{\zeta}_\ell^{(-n)}$ satisfying $|\widehat{G}_{2n} - c_n \overline{c_0} r^n| \le \frac{7}{4} n^{-C_0} n! + 2^{-(b(n)+10)}\max_\ell |\widehat{y}_\ell| \le \gamma_{\mathrm{err}} = 2 n^{-C_0} n!$ (with zero Lagrange blowup because $|\zeta_\ell^{-n}| = 1$), where $c_n = (n - k)!\,\operatorname{Per}(W')$. Define the normalized estimator $\widehat{A} := \frac{|\widehat{G}_{2n}|}{\sqrt{\widehat{y}_{\mathrm{origin}}}\,r^n (n - k)!}$ (computing $r^n$ and $\sqrt{\widehat{y}_{\mathrm{origin}}}$ to $b(n)$ dyadic bits). Using $\gamma_{\mathrm{err}} = 2 n^{-C_0} n!$, $\sqrt{\widehat{y}_{\mathrm{origin}}} \ge \frac{1}{\sqrt{3}}\sqrt{n!}$, Stirling's formula $\sqrt{n!} = \Theta(n^{n/2 + 1/4} e^{-n/2})$, and $(n - k)! = n!\,e^{-O(n^\alpha \ln n)}$, the additive leakage term satisfies
$$
\varepsilon_{\mathrm{add}}(n) := \frac{\gamma_{\mathrm{err}}}{\sqrt{\widehat{y}_{\mathrm{origin}}}\,r^n (n - k)!} \le O(n^{-C_0})\,\frac{n!}{\sqrt{n!}\,n!\,e^{-O(n^\alpha \ln n)}}\left(\frac{n}{e + \eta/2}\right)^{n/2} = \operatorname{poly}(n)\,e^{O(n^\alpha \ln n)}\left(\frac{e}{e + \eta/2}\right)^{n/2} \longrightarrow 0
$$
exponentially fast as $n \to \infty$, while the multiplicative error from $\sqrt{\widehat{y}_{\mathrm{origin}}} / |c_0| = 1 + O(n^{-C_0})$ is $O(n^{-C_0})$. Outputting $\widehat{V} := 0$ if $\widehat{A} < 1/2$ and $\widehat{V} := \widehat{A}^2$ otherwise:
- If $\operatorname{Per}(W') = 0$, then $\widehat{A} \le \varepsilon_{\mathrm{add}}(n) < 1/2$, so $\widehat{V} = 0 = |\operatorname{Per}(W')|^2$ exactly.
- If $|\operatorname{Per}(W')| \ge 1$, then $\widehat{A} = |\operatorname{Per}(W')|(1 + O(n^{-C_0})) + O(\varepsilon_{\mathrm{add}}(n)) \ge 3/4 > 1/2$ and $\widehat{V} \in [\frac{1}{2}|\operatorname{Per}(W')|^2, 2|\operatorname{Per}(W')|^2]$ for all sufficiently large $n$.

By Proposition 3.2, $\mathsf{FP}^{\#\mathsf{P}} \subseteq \mathsf{FBPP}^{\mathcal{O}}$, completing the proof of Theorem 1.2. $\square$

---

## 7. Exact Remez-Amplification vs. KL-Shift Duality Barrier at $\epsilon, \delta = 1/\operatorname{poly}(n)$

Why does closing the remaining gap from $\epsilon(n) = e^{-O(n^\gamma)}$ at constant $\delta$ (Theorem 1.1) and $\epsilon(n) = 1/\operatorname{poly}(n)$ at $\delta(n) = e^{-(e + \eta)n}$ (Theorem 1.2) to simultaneous $\epsilon(n), \delta(n) = 1/\operatorname{poly}(n)$ remain open across all polynomial-trajectory reductions?

Consider any worst-to-average-case reduction querying $\mathcal{N}_{\mathbb{C}}(0, 1)^{n \times n}$ along an algebraic matrix curve $A(z) = X + \sum_{j=1}^q z^j W^{(j)}$ encoding a `#P`-hard permanent instance of effective size $k \to \infty$ (where $k \ge \log^{\omega(1)} n$ is required under standard exponential-time hypotheses so `#P` on size $k$ is not solvable in $\operatorname{poly}(n)$ time).
1. **KL-shift / failure-probability radius ceiling**: At failure rate $\delta(n) = n^{-C}$, Lemma 6.1 allows querying shifts of Hilbert–Schmidt norm at most $s = \|A(z) - X\|_{\mathrm{HS}} \le L_{\delta} = \sqrt{C \ln n}$. If the worst-case perturbation touches $d_{\mathrm{eff}} \in [k, n]$ rows with $\Theta(1)$ entries (or magnification $J_{n-k}$ of norm $\Theta(n)$), keeping $\|z W\|_{\mathrm{HS}} \le O(\sqrt{\ln n})$ forces $|z| = r \le O(\sqrt{\ln n} / \sqrt{d_{\mathrm{eff}}})$ (for sparse $1$-per-row blocks) or $r \le O(\sqrt{\ln n} / n)$ (for dense $n \times n$ magnification).
2. **Coefficient-attenuation vs. magnification budget**: Extracting a degree-$d$ coefficient at radius $r$ attenuates the signal by $r^d$, while the complex square method and block magnification supply at most $(n - k)! / \sqrt{n!} \asymp n^{n/2} e^{-n/2 - k \ln n}$.
   - *Diluted regime ($d = k$, no magnification)*: Signal-to-noise ratio is $r^k \asymp (\sqrt{\ln n} / k)^k = \exp(-k \ln(k / \sqrt{\ln n}))$, requiring $\epsilon(n) \le \exp(-\Omega(k \ln k))$. Taking $k = n^\alpha$ gives Theorem 1.1 ($\epsilon = e^{-O(n^\gamma)}$); taking $k = \operatorname{polylog}(n)$ gives quasipolynomial `#P`-hardness at $\epsilon = 2^{-\operatorname{polylog}(n)}$.
   - *Magnified regime ($d = n$, magnification $(n - k)!$)*: Signal-to-noise ratio is $\frac{(n - k)!}{\sqrt{n!}}\,r^n \asymp \bigl(e^{-1/2}\sqrt{n}\,r\bigr)^n e^{-k \ln n}$, which exceeds $1/\operatorname{poly}(n)$ if and only if $r \ge \sqrt{e / n}$, forcing $\|r W\|_{\mathrm{HS}} \ge \sqrt{e n}$ and hence $\delta(n) \le e^{-e n}$ — matching Theorem 1.2 to the exact constant $e$.

Consequently, Theorem 1.1 and Theorem 1.2 saturate the two dual endpoints of shifted-Gaussian harmonic-circle polynomial reductions.



