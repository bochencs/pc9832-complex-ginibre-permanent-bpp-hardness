# PC-9832 · Development timeline

Model: Gemini series

## 2026-12-24 10:38:35 – 11:02:15 UTC

Reviewed the official PC-9832 statement and entry point (*"Improve the additive tolerance in existing average-case hardness theorems toward the 1/poly(n) regime"*) and audited the primary literature through 24 December 2026: Aaronson–Arkhipov (`arXiv:1011.3245`), Bouland–Fefferman–Landau–Liu (`arXiv:2102.01738`), Hangleiter–Eisert (`arXiv:2206.04079`), Bouland–Datta–Fefferman–Hernández (`arXiv:2411.04566v2`), Koehler–Leung (`arXiv:2607.20329v1`), and the QIQCOP Zoo entry `op_af68b033a88ef934` (updated 30 November 2026), together with forward citations through December 2026. Isolated the three unresolved gaps for complex Ginibre squared-permanent estimation: (1) real-interval $|p(t)|^2$ evaluations fail to determine a complex polynomial up to global phase (`arXiv:2411.04566` Appendix E, Conjecture 19), leaving complex Ginibre hardness at $e^{-2n\log n - O(n)}$; (2) continuous real/complex Berlekamp–Welch outlier decoding invoked an $\mathsf{NP}$ oracle ($\mathsf{BPP}^{\mathsf{NP}}$ vs. $\mathsf{BPP}$); and (3) Cauchy–Schwarz shift bounds inflated the $1/\operatorname{poly}(n)$-tolerance failure exponent to $16 e^5 n$.

## 2026-12-24 11:02:15 – 11:36:40 UTC

Resolved the complex phase obstruction by moving the perturbation parameter onto a circle $|z| = r$ ($z = r w$, $w \in S^1$, $\overline{w} = w^{-1}$), where $G_f(w) := w^d |f(r w)|^2$ becomes an ordinary degree-$2d$ holomorphic polynomial with top coefficient $c_d \overline{c_0} r^d$. Placed rational stereographic Pythagorean nodes $w_\ell = \frac{1 - \tau_\ell^2 + 2i\tau_\ell}{1 + \tau_\ell^2} \in S^1 \cap \mathbb{Q}(i)$ with non-asymptotic chordal separation $\ge 2|a - b|/L$, and replaced the $\mathsf{NP}$-oracle outlier search by a deterministic polynomial-time **monic** linear program ($E(w) = w^{k_{\mathrm{err}}} + \sum_{s < k_{\mathrm{err}}} e_s w^s$, $|\operatorname{Re} E|, |\operatorname{Im} E| \le 2^{k_{\mathrm{err}}}$) whose residual $H = N - G E$ directly exposes $n_m - G_{2d}$ as its top coefficient without dividing by $E(w_\ell)$. Added a single-polynomial base-$(2k+1)$ Kronecker real-interval dilution branch covering $1/4 \le \delta < 1/2$, explicit $+2$ and $+3$ permanent compilation gadgets from $\mathbb{Z}^{m \times m}$ to $\{0, 1, -1\}^{k \times k}$, a self-contained proof of the shifted complex Ginibre small-ball bound $\|q\|_\infty \le n/\pi$, and optimal Hölder shifted-Gaussian transport $\exp(-(L_\delta - s)^2)$ paired with $\mathbb{E}[|\operatorname{Per}(X)|^4] = (n + 1)(n!)^2$ Paley–Zygmund pre-selection.

## 2026-12-24 11:36:40 – 12:03:53 UTC

Wrote `PROOF.md`, formalized fifteen core algebraic, trigonometric, gadget, LP, inverse-Gamma, and Hölder theorems in Lean 4.35.0 (`PC9832.lean`, `-DwarningAsError=true`, standard axioms only), and implemented `verify_pc9832.py` (including an exact `fractions.Fraction` Phase-I Simplex solver testing both the Two-Circle Pythagorean Monic LP and the Kronecker Real Monic LP under $10^6$-magnitude adversarial outliers).

## 2026-12-24 12:06:48 – 12:47:00 UTC

Conducted an independent adversarial audit of `PROOF.md`, `PC9832.lean`, `verify_pc9832.py`, and all primary TeX sources through 24 December 2026 (`P0 = 0`). Tightened `PROOF.md` and `verify_pc9832.py` to make the $b(n)$-bit dyadic rational approximation of the irrational circle nodes $r\zeta_\ell$ and DFT weights $\zeta_\ell^{-n}$ explicit in Theorem 1.2, wrote out the intermediate Lagrange extrapolation bound on $\max_{[-1, 1]}|H(z)|$ in §4.4, unified the power-of-two sample count $L$ in §5.2, completed a second independent audit pass confirming zero remaining issues, reproduced all checks in an isolated clean directory, and verified `SHA256SUMS`.

## 2026-12-24 14:20:00 – 14:27:00 UTC (Independent Final Verification)

Executed isolated clean-room Python 3 (`python3 -I -B verify_pc9832.py`, exit 0) and Lean 4.35.0 (`lake env lean -DwarningAsError=true PC9832.lean`, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only) verification alongside live prior-art checks across Physics Commons, arXiv, Hexagon, aiXiv, and Zenodo (206 sanitized events total in `trace/session_trace.jsonl`, `2026-12-24T10:38:35.366Z` to `2026-12-24T14:26:52Z`).
