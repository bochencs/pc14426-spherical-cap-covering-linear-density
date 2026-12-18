# PC-14426: Linear Density Lower Bound for Covers of the Sphere by Fixed-Radius Caps

Complete, elementary affirmative resolution of **PC-14426** (*Linear density lower bound for covers of the sphere by fixed-radius caps*).

## Main Result (`PROOF.md`)

For every integer $d \ge 4$, every fixed angular radius $0 < \theta < \pi/2$ with $a = \cos\theta$, and every finite cover of the Euclidean unit sphere $S^{d-1}$ by $m$ spherical caps of angular radius $\theta$ (each of normalized surface measure $s_d(\theta)$), the covering density satisfies
$$
 m s_d(\theta) \ge \frac{a(d-3)(d+2)}{2e(d-1)(2+a^{-2})} \ge \frac{a}{6e(2+a^{-2})}\,d .
$$

1. **Conical Coordinates (§1):** Taking the convex hull $P = \operatorname{conv}\{x_i\}$ of distinct centers (which contains the closed ball of radius $a$ about $0$) and subdividing each facet into $(d-1)$-simplices partitions $\mathbb{R}^d$ into simplicial cones on which $y = \sum_{i \in I} t_i(y) x_i$ ($t_i \ge 0$) satisfies $\sum_i t_i(u) \le a^{-1}$ and $\sum_i t_i(u) r_i(u) = 1$ ($r_i = x_i \cdot u$).
2. **Exact Second Moment via a Zero-Side-Flux Cubic Vector Field (§2):** On each cone, $V(y) = \sum_{i \in I} t_i(y)^2 (x_i \cdot y) x_i$ has zero normal flux through every flat side $t_j = 0$ and Euclidean divergence $2|y|^2 + \sum_{i\in I} t_i(y)^2$. Integrating over the unit ball and summing over cones yields
   $$
    (d+2)\int_{S^{d-1}} \sum_i t_i^2 r_i^2\,d\sigma = 2 + \int_{S^{d-1}} \sum_i t_i^2\,d\sigma \le 2 + a^{-2}.
   $$
3. **Weighted Count & Single-Center Marginal Bound (§§3–4):** With $H(r) = (1 + \lambda(r-a))_+$ and $\lambda = (d-3)a/(1-a^2)$, the scalar inequality $r_+ H(r) \ge r + \lambda a(r-a)$ yields $\int \sum_i H(r_i)^2\,d\sigma \ge (d+2)/(2+a^{-2})$, while log-concavity of the spherical marginal density $f(r) = (1-r^2)^{(d-3)/2}$ bounds each single center by $\int H(r_i)^2\,d\sigma \le \frac{2e(d-1)}{(d-3)a} s_d(\theta)$. Summing over all $m$ centers gives the theorem.

**Related work:** Related facet decompositions appear in G. Ivanov (`arXiv:2609.38394v3`, §2.2), M. Liu (`DOI:10.5281/zenodo.25228951`, §2 & Lemma 4.1), and A. Schejter (`hexagonmath.org/2612.02491v2`, §§2, 5). Liu and Schejter obtain polynomial vertex bounds from boundary integrals over polytopes; the present proof integrates a cubic vector field over sectors of the unit ball and combines the resulting uniform-direction fourth-degree moment with a squared affine weight near the cap boundary.

## Contents

- `PROOF.md`: Complete, self-contained 154-line proof.
- `PC14426.lean`: Lean 4.35.0 / Mathlib v4.35.0 companion formalizing 14 declarations with `-DwarningAsError=true`, zero `sorry`, and standard axioms `[propext, Classical.choice, Quot.sound]` only.
- `verify_pc14426.py`: Standard-library offline verifier checking 9 symbolic Gram matrices ($d=4..12$), flat-side flux vanishing, divergence identity, support/square/primitive/endpoint identities, and 186 exact rational marginal/density checks.
- `outputs/verification_output.txt`: Recorded verification transcript.
- `trace/session_trace.jsonl` & `AI_TRAJECTORY.md`: Redacted chronological UTC session trajectory.
- `SHA256SUMS.txt`: File integrity manifest.

## Reproducibility

```sh
sh check_lean.sh
python3 -I -B verify_pc14426.py
shasum -a 256 -c SHA256SUMS.txt
```
