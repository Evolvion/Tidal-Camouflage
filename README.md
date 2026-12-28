# What can a fluid mantle hide from static tides?

**Jan Vorel** · [jan.vorel@evolvion.com](mailto:jan.vorel@evolvion.com) · 28 December 2026

[Interactive guide](index.html) · [PDF](Tidal-Camouflage.pdf) · [LaTeX source](paper/paper.tex) · [Lean proofs and assumptions](lean/README.md) · [Numerical checks](checks/)

A difference in one electric Love number bounds how far inward two equal-mass stars can share a fluid layer. If their surface radii differ, the first density difference is at the larger surface. Below a common surface the relative signal decays exponentially with degree, so a fixed fractional error on either full response can hide it.

Equation (1) uses the measured difference, its error bar and the known exterior. Equation (8a) shows what extra information about the interior slopes buys. At a density jump, an independent bound $\lvert\log(y_2/y_1)\rvert\le A_0/\nu$ at the edge improves the relative gap from order $\log(\ell)/\ell$ to order $1/\ell$ as the error relative to the difference vanishes.

The core theorem concerns an abstract reciprocal interface at high degree. Exact matching at finitely many degrees is possible. Applying this model to elastic solids requires a separate derivation.

## Explore the result

Open [index.html](index.html) directly in a browser with JavaScript enabled. All figures and data are local. Try the jump at degree 20, then raise the error bar until the measurement includes zero. Compare the jump with a linear taper, see the effect of an extra assumption on the slopes, or hold the mantle fixed and change its inner boundary. The proof guide links each step to the paper and Lean source.

The [guide data](guide/main-data.js) come from the numerical checks below. Run `python3 -B guide/models.py --check` to verify all 51 sampled degrees and the core examples. Omit `--check` to rebuild the data.

## Reproduce the PDF

Run the following commands from the repository root. The [build script](build.py) uses Python 3 and [Tectonic](https://tectonic-typesetting.github.io/). The first run may download TeX resources. The included six-page PDF was built with Tectonic 0.17.0.

~~~sh
python3 build.py --check
~~~

This builds in a temporary directory, checks the page count and TeX log, and compares the output byte for byte with the included PDF. With the TeX resources cached, use `python3 build.py --offline --check`. To regenerate the PDF after editing, run `python3 build.py`.

## Reproduce the numerical results

The three checks use the Python standard library. Run with assertions enabled.

~~~sh
python3 -B checks/check.py
python3 -B checks/stellar.py
python3 -B checks/density.py
~~~

| Script | Result to check |
|---|---|
| [check.py](checks/check.py) | The transfer and cancellation identities in Sections 3 and 4. At $\nu=40$ the cancelling slope lies about $1.14\times10^{-31}$ below the pole. |
| [stellar.py](checks/stellar.py) | For a uniform mantle with $R=4M$ and $r_b=R/2$, the scaled free versus clamped contrast obeys the finite bound and approaches one. |
| [density.py](checks/density.py) | The Section 5 table, the slope factor in Eq. (8a) and the resolution law in Eq. (16), including simulated noisy data for a jump and a linear taper. |

In Section 5, the densities in units of the mean are $(16,16,8)/9$ and $(44,12,8)/9$ on shells divided at $R/4$ and $R/2$. Both decrease outwards, enclose $2M/9$ at $R/2$ and have $R=4M$. The relative signal $\lvert D_\ell\rvert/\mathcal K_{\ell,1}$ falls from $1.39\%$ at $\ell=2$ to $2.62\times10^{-16}$ at $\ell=20$.

The true edge is $s_*/M=1.251058$. At $\ell=20$ the exact-data bound is $1.105365$. Supplying $A_0=1$ raises it to $1.231065$. The calculation checks this slope assumption at the sampled degrees. It integrates the common mantle separately from the uniform example in [stellar.py](checks/stellar.py) and computes the difference directly to avoid cancellation. Mesh comparisons test sensitivity to step size. The figures are floating-point estimates.

## Verify the Lean proofs

Install [elan](https://github.com/leanprover/elan). The [toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json) pin Lean and its dependencies. The first setup needs network access. Skip the cache command if the dependencies and compiled mathlib cache are already present.

~~~sh
cd lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker TidalCamouflage
~~~

The [audit](lean/Audit.lean) checks that the library imports every proof module and uses only standard Lean axioms. The kernel checker replays the compiled proofs. The [proof guide](lean/README.md) maps the statements to the paper and lists the physical inputs, including the field equations, regular inner data and normalized exterior modes.
