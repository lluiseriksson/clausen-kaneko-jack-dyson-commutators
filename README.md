# The Four-Parameter Clausen–Kaneko–Jack Quadratic Transformation, Universal All-$\beta$ Jacobi–Selberg Commutator Factorization, Stieltjes–Jacobi Crystallization, and All-Dimension Pólya–Schur Real-Rootedness of Dyson Kernels

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Complete manuscript, constructive zero-choice Lean 4.36.0 formalization, AST-audited zero-float exact-$\mathbb{Q}$ verification suite (16 certificates `C01`–`C16`), adversarial `pytest` regression suite, and reproducible 300-DPI STIX figures.

## Main Results

1. **Four-Parameter Clausen–Kaneko–Jack Quadratic Transformation (Theorem 1):**
   Along the unit hyperbola $(1 - z_1)(1 - z_2) = 1$ ($z_1 = 1 - w$, $z_2 = 1 - w^{-1}$), for all non-pole complex $(a,b,c)$ and Jack parameter $\alpha = 1/\theta \in \mathbb{C}\setminus\{0\}$,
   $${}_2 F_1^{(\alpha)}\!\left(\begin{matrix} a,\; b \\ c \end{matrix};\; 1 - w,\; 1 - w^{-1}\right) = {}_4 F_3\!\left(\begin{matrix} a,\; c + \theta - a,\; b,\; c + \theta - b \\ \tfrac{c + \theta}{2},\; \tfrac{c + \theta + 1}{2},\; c \end{matrix};\; -\frac{(w - 1)^2}{4 w}\right),$$
   proved in five elementary algebraic lines directly from Kaneko's coupled PDEs. At $\alpha = 1$, this yields an exact $2 \times 2$ Schur–Wronskian Clausen determinant identity on the unit circle.
2. **Universal All-$\beta$ Jacobi–Selberg Commutator Factorization (Theorem 2 — resolves Open Problem 7.2(i) of `ARR-2026-1JCRNQYT0B8J88WZ`):**
   For every real $\beta > 0$ and all $1 \le r \le s$ with $r + s \le m$,
   $$Q_{m,r,s}^{(\beta)}(y) := \mathbb{E}_\beta\!\left[\prod_{k=1}^r \bigl(y - t_k(1 - t_k)\bigr)\right] = y^r\,{}_4 F_3\!\left(\begin{matrix} -r,\; -(m-r),\; -s,\; -(m-s) \\ -\tfrac{m}{2},\; -\tfrac{m-1}{2},\; -m - \tfrac{2}{\beta} \end{matrix};\; \frac{1}{4 y}\right),$$
   implying the rank-independent all-$\beta$ multiplier law $c_{2j}^{(\beta)}/c_{2j}^{(2)} = (-m-1)_j / (-m-2/\beta)_j$, exact factorization in terms of $\operatorname{Sym}(p_{P_r}) = p_{P_r} \boxplus_m p_{-P_r}$, and a universal $\theta \mapsto \theta + 1$ Euler–Rolle differential ladder.
3. **Stieltjes–Jacobi Crystallization ($\beta \to \infty$) & Gegenbauer Double-Root Locus (Theorem 3):**
   $Q_{m,r,s}^{(\beta)}(y) \to \prod_{k=1}^r (y - t_k^*(1 - t_k^*))$ where $t_k^*$ are the exact zeros of $P_r^{(s-r,\; m-r-s)}(1 - 2t)$, with complete double-root crystallization on the Gegenbauer symmetry locus $m = 2s$ ($r \ge 2$) and unconditional strict real-rootedness + interlacing in $(0, \tfrac{1}{4})$ for all $\beta \in \{2/n : n \in \mathbb{N}\}$.
4. **All-Dimension Pólya–Schur Real-Rootedness of Dyson Kernels (Theorem 4 — resolves Open Problem 7.1 Part 1 of `ARR-2026-1JCRNQYT0B8J88WZ`):**
   Four-line all-$d$ proof of strict real-rootedness of $z_d^{(2/n)}(x) = x^{d\bmod 2} r_d^{(2/n)}(x^2)$ and strict reduced-kernel interlacing $r_d^{(2/(n+1))} \prec \dots \prec r_d^{O(d)} \prec r_d^{U(d)} \prec r_d^{(\infty)}$ for all $d \ge 2$ and all $n \in \mathbb{N}$, plus the fused Borcea–Brändén ${}_2 F_2(-m, a+\theta; a, a; y)$ / ${}_1 F_2(a+\theta; a, a; z)$ reduction for continuous $\beta > 0$ ($\mathrm{Sp}$ certified through $d = 20$).

## Repository Structure

```text
lean/ClausenKanekoDyson.lean     # 30 zero-choice Lean 4.36.0 theorems (0 sorry, 0 Classical.choice)
python/verify_zero_float.py      # AST-audited exact-Q verifier emitting C01-C16 + MANIFEST.json
tests/test_adversarial.py        # Parametrized adversarial pytest suite
scripts/generate_figures.py      # Reproducible 300-DPI STIX figures (Figs. 1-3)
certificates/                    # 16 SHA-256-hashed exact-Q JSON certificates + MANIFEST.json
paper/main.tex                   # Complete LaTeX manuscript (0 warnings, 0 overfull boxes)
paper/references.bib             # BibTeX bibliography
paper/figures/                   # Generated PDF/PNG figures
```

## Quick Reproduction

```bash
lean -DwarningAsError=true lean/ClausenKanekoDyson.lean
python3 python/verify_zero_float.py
pytest -v tests/test_adversarial.py
python3 scripts/generate_figures.py
cd paper && pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
```

## License

MIT License — see [LICENSE](LICENSE).
