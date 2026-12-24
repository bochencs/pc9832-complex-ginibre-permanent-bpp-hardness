# PC-9832 · Unconditional $\mathsf{BPP}$ `#P`-hardness advances for complex Ginibre squared-permanent estimation

**Claim: improvement of the published record** for *Average-case hardness of additive squared-permanent estimation for Fock BosonSampling*.

Let $X \sim \mathcal{N}_{\mathbb{C}}(0, 1)^{n \times n}$ be an $n \times n$ standard complex Ginibre matrix ($\mathbb{E}[|\operatorname{Per}(X)|^2] = n!$), rounded to $b(n) = O(n \log n)$ dyadic bits. Prior to this package, complex Ginibre counting hardness stood at $\epsilon(n) = e^{-2n\log n - O(n)}$ under $\mathsf{BPP}^{\mathsf{NP}}$ reductions (`arXiv:2102.01738`, `arXiv:2411.04566`): Appendix E of `arXiv:2411.04566` left the complex square method open because $|p(t)|^2$ on a real interval fails to determine a complex polynomial up to phase, and noisy Berlekamp–Welch outlier decoding required an $\mathsf{NP}$ oracle. This package proves two unconditional pure-$\mathsf{BPP}$ `#P`-hardness theorems:

1. **Sub-exponential additive tolerance $\epsilon(n) = e^{-O(n^\gamma)}$ (Theorem 1.1)**: For every fixed $\gamma \in (0, 1)$ and $\delta \in (0, 1/2)$, estimating $|\operatorname{Per}(X)|^2$ within $\pm \exp(-C_{\gamma, \delta} n^\gamma) n!$ on $O(n \log n)$-bit rounded complex Ginibre matrices is **unconditionally `#P`-hard under pure $\mathsf{BPP}$ Turing reductions**. Evaluating $f(z) = \operatorname{Per}(X + z W)$ on a circle $|z| = r$ ($z = r w$, $\overline{w} = w^{-1}$) turns $G_f(w) = w^d |f(r w)|^2$ into an ordinary degree-$2d$ polynomial with top coefficient $c_d \overline{c_0} r^d$, while stereographic Pythagorean rational circle nodes and a monic error-locator linear program decode outliers in deterministic polynomial time.
2. **Inverse-polynomial additive tolerance $\epsilon(n) = n^{-C_0}$ at failure $\delta(n) = e^{-(e + \eta)n}$ (Theorem 1.2)**: For every $C_0 > 0$ and $\eta > 0$, estimating $|\operatorname{Per}(X)|^2$ within $\pm n^{-C_0} n!$ at failure probability $\delta(n) \le \exp(-(e + \eta)n)$ on $O(n \log n)$-bit rounded complex Ginibre matrices is **unconditionally `#P`-hard under pure $\mathsf{BPP}$ Turing reductions** (improving the $16 e^5$ failure-exponent constant of `arXiv:2411.04566` Theorem 11 by $16 e^4 > 873.5\times$ via optimal Hölder shifted-Gaussian transport and fourth-moment Paley–Zygmund pre-selection).

Reaching $\epsilon(n) = 1/\operatorname{poly}(n)$ simultaneously with $\delta(n) = 1/\operatorname{poly}(n)$ remains open (§7).

| File | Description |
| --- | --- |
| [`PROOF.md`](PROOF.md) | Complete, self-contained mathematical proof and bibliography |
| [`PC9832.lean`](PC9832.lean) | Lean 4 (v4.35.0 + Mathlib v4.35.0) formalization of fifteen harmonic-circle, Pythagorean-node, Kronecker-dilution, Monic-LP, permanent-gadget, inverse-Gamma, and optimal-Hölder theorems |
| [`verify_pc9832.py`](verify_pc9832.py) | Standalone Python 3 standard-library verifier (exact `Fraction` Phase-I Simplex Monic LP decoders, Ryser permanent gadgets, Wick moments, and dyadic rounding checks) |
| [`outputs/verification_output.txt`](outputs/verification_output.txt) | Reference output of `python3 -I -B verify_pc9832.py` |
| [`AI_TRAJECTORY.md`](AI_TRAJECTORY.md), [`trace/session_trace.jsonl`](trace/session_trace.jsonl) | Chronological UTC development timeline and redacted tool-event session trace |
| [`ISSUE_BODY.md`](ISSUE_BODY.md) | Formatted Physics Commons solution issue text |

## Reproduce

From the repository root, using Python 3.10+ (standard library only) and Lean 4.35.0 with Mathlib v4.35.0:

```sh
set -eu
python3 -I -B verify_pc9832.py > /tmp/verify_pc9832.out
cmp outputs/verification_output.txt /tmp/verify_pc9832.out
cat /tmp/verify_pc9832.out
rm -f /tmp/verify_pc9832.out

# Optional: if no prebuilt Mathlib cache is set in MATHLIB_CACHE_DIR, fetch Mathlib cache once via:
# lake exe cache get
sh check_lean.sh
shasum -a 256 -c SHA256SUMS
```

The checksum manifest covers all distributed files except itself and `ISSUE_BODY.md`.
