# First exit in delayed Hopf bifurcation with weak complex diffusion

[![Lean official mechanical verification](https://github.com/h-lu/first-exit-delayed-hopf-weak-diffusion/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/first-exit-delayed-hopf-weak-diffusion/actions/runs/52755542396)

**Formalization scope:** Ten exact selected statement–solution pairs covering the leading/refined exits, comparison, incident waves, carrier singularity, complex passage, diffusion arc, outgoing signal, transmission and saturation: all ten groups passed official verification. [official run](https://github.com/h-lu/first-exit-delayed-hopf-weak-diffusion/actions/runs/52755542396).

**Haibo Lu** · Shanghai Institute of Technology



[Read the paper (45 pages)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Reproduction materials](reproduction/) · [Zenodo preprint · DOI 10.5281/zenodo.25708979](https://doi.org/10.5281/zenodo.25708979) · [Hexagon preprint](https://hexagonmath.org/2612.10110v1)

## The question

When a slowly swept parameter crosses a Hopf threshold, oscillations may remain small long after the equilibrium loses stability. In a spatially extended system, growing Fourier modes need not be the modes that first reach a fixed observable amplitude. Moreover, the spatial maximum and root-mean-square (RMS) can cross the same threshold at quite different times. This paper determines both first exits rigorously in a weak-diffusion regime in which the number of weakly damped modes diverges.

The problem builds on the delayed-loss-of-stability and space–time buffer-curve literature, particularly [Kaper and Vo (2018)](https://doi.org/10.1063/1.5050508), [Avitabile et al. (2020)](https://doi.org/10.1137/19M1306610), [Goh, Kaper and Vo (2022)](https://doi.org/10.1093/imamat/hxac001), and [their two-dimensional study (2025)](https://doi.org/10.1017/S1446181125000112). The mechanism here is different from a fixed isolated Hopf pair: wave numbers of order $\varepsilon^{-1/2}$ become important.

## Model and main theorem

On the circle $\mathbb T=\mathbb R/(2\pi\mathbb Z)$, the paper studies the forced complex Ginzburg–Landau equation

$$
\varepsilon u_s=(s-i)u+\varepsilon(R-iD)u_{XX}-(1+i\chi)|u|^2u+\sqrt{\varepsilon}f(X),
\qquad u(-T,X)=0.
$$

The prescribed forcing has Fourier coefficients

$$
\widehat f_j=\frac{\mu e^{-\sigma |j|}}{(1+|j|)^4},
\qquad 0<R<D,\quad \mu,\sigma>0.
$$

Theorem 1.1 holds for each fixed diffusion ratio $p=R/D\in(0,1)$, sufficiently small $|\chi|$, and the paper's fixed entry condition. Define $\eta=\varepsilon^{1/4}$, $L=\log(1/\eta)$, $H=\sqrt{2\sigma/\sqrt D}$, $M=H/\sqrt{1-p^2}$, and $Y=\pi/(2M)$. The reference time is

$$
s_0=p+(1-p^2)M\eta-\tfrac14pH^2\eta^2+\tfrac{15}{2M}\eta^3 L.
$$

The phase-sensitive incident waves define a local singularity time $t_X$ (equations 1.7–1.8); $t_{\ast}=\min_X t_X=O(1)$, $g(X)=t_X-t_{\ast}$, and

$$
s_a=s_0+\eta^3(t_{\ast}+Y/p),\qquad
F_\eta(h)=\frac{1}{2\pi}|\{X:g(X)\le h\}|.
$$

Let $h_\eta(r)=\inf\{h:F_\eta(h)\ge r\}$. Writing $s_\infty(\rho)$ and $s_2(\rho)$ for the first nonnegative slow times at which the supremum norm and normalized RMS reach the fixed level $\rho$, respectively, the theorem gives

$$
s_\infty(\rho)=s_a+O_\rho(\varepsilon L),
\qquad
\sup_{-T\le s\le s_\infty(\rho)}\lVert u(s,\cdot)\rVert_2=o(1),
\quad 0<\rho\le\sqrt p.
$$

For sufficiently small fixed $\rho>0$,

$$
s_2(\rho)=s_a+\eta^3 h_\eta(\rho^2/p)+O_\rho(\varepsilon L),
\qquad
s_2(\rho)-s_\infty(\rho)\asymp_\rho\varepsilon^{3/4}.
$$

The quantile is bounded above and away from zero for such levels. Uniformly on the stated short interval,

$$
\lVert u(s_a+\eta^3h,\cdot)\rVert_2^2=pF_\eta(h)+o(1).
$$

Both hits tend to $p$. Proposition 2.4 shows that the corresponding linear exits occur later: $s_j^{\rm lin}(\rho)=s_0+\eta^3[L/(2M)+O_\rho(1)]$. Thus the dissipative cubic advances both hits by $\eta^3 L/(2M)+O_\rho(\eta^3)$ in their common range of levels.

## Mechanism and finer results

Two high-frequency bands grow and saturate at vanishing amplitude. Their interaction with the forced response generates a low-frequency oscillation. Complex singularities of the incident-wave amplitudes determine its first rapid growth; spatial sublevel sets determine how much of the domain has transitioned. This yields the local maximum exit before the bulk RMS exit.

Theorem 8.1 further resolves the supremum hit to $o_\rho(\varepsilon)$, including the endpoint $\rho=\sqrt p$. It gives a corrected RMS formula with $O_\rho(\varepsilon)$ error, improving to $o_\rho(\varepsilon)$ outside a finite exceptional set of diffusion ratios. These results concern the specified forced periodic equation with $0<p<1$, not a universal Hopf formula for arbitrary sources or initial conditions. The exceptional ratios arise from possible interference.

The paper contains two vector schematics and the analytic proof, including the rational enclosure in Appendix B.

## Lean 4 formalization

The selected main statements and supporting propositions are implemented in the [Lean project](formalization/README.md). Ten exact statement–solution pairs cover the leading and refined first exits, the linear comparison, incident waves, the carrier singularity, complex passage, the diffusion arc, the outgoing signal, transmission, and saturation. All ten proof-side declarations completed local Lean compilation and type/axiom inspection. Their dependencies use only `propext`, `Classical.choice`, and `Quot.sound`. The workflow above independently checks the frozen Challenge statements and matching Solutions; its reports are the source of record for official mechanical verification.

On 30 December 2026 the official run at the original formalization commit reported eight auxiliary-proof-name comparison errors and a memory failure in Leading; Linear passed at that commit. The repaired source retains all ten frozen Challenge files, exact theorem statements and complete target proof texts. The shared definitions now use separately elaborated modules and four internal proof steps have more explicit conversions, without changing their types. All ten groups subsequently passed official verification on the repaired commit (run 52755542396); no earlier failed verdict is carried forward. See the [repair and verification note](CI-REPAIR.md) for the scope of local checks and the historical report.

- [Theorem-to-source map](formalization/README.md#theorem-map) · [Lean source](formalization/HopfSolutions/) · [official CI reports](https://github.com/h-lu/first-exit-delayed-hopf-weak-diffusion/actions/workflows/lean.yml).
- Challenge files intentionally contain target placeholders; these files are separate from the proof-side import graph.
- The formalization is of the fixed published 45-page manuscript and is not a registration or peer-review claim.

## Reproduction

The exact released PDF is under CC BY 4.0. Its source consists of `paper/paper.tex`, `paper/sections/` and `paper/figures/`; it builds using pdfLaTeX/latexmk, standard AMS/Latin Modern packages, TikZ, and no shell escape.

From the repository root:

```sh
sha256sum -c RELEASE.sha256
cd paper
mkdir -p build
SOURCE_DATE_EPOCH=1798416000 FORCE_SOURCE_DATE=1 TZ=UTC \
  latexmk -norc -pdf -pdflatex='pdflatex -no-shell-escape %O %S' \
  -halt-on-error -interaction=nonstopmode -outdir=build paper.tex
```

The reference build used TeX Live 2025 and pdfTeX 1.40.28. To replay the Appendix B rational certificate (Python standard library, exact integer and fraction arithmetic):

```sh
cd reproduction
python3 -B checks/arc_bounds.py > /tmp/hopf-arc-bounds.csv
cmp /tmp/hopf-arc-bounds.csv evidence/arc_bounds.csv
```

The stored CSV is the exact output used in the paper; the certificate establishes an interval enclosure for one coefficient. The exit-time statements themselves are analytic theorems.

## AI disclosure and licensing

OpenAI Codex (GPT-6.3 Astra) was used extensively to assist in developing and checking mathematical arguments, searching the literature, preparing and revising the manuscript, and preparing and running reproducible computational materials. The mathematical conclusions are based on the arguments presented in the paper. The author takes responsibility for the manuscript.

See [license scope](LICENSE-SCOPE.md). The original reproduction code and Lean formalization are Apache-2.0; the manuscript, author-created LaTeX source, figures and data retain [CC BY 4.0](PAPER-LICENSE.md).
