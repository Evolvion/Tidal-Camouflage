# Lean proofs for Tidal Camouflage

[Paper](../Tidal-Camouflage.pdf) · [LaTeX](../paper/paper.tex) · [Library imports](TidalCamouflage.lean) · [Axiom audit](Audit.lean)

## Build and verify

Run in this directory. The toolchain file pins Lean 4.35.0-rc3. The Lake manifest pins mathlib and its dependencies. The first setup needs network access to fetch any missing packages and their build cache.

~~~sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker TidalCamouflage
~~~

With the pinned packages and cache present, start at `lake build`. Warnings are errors. The audit rejects unimported proof files, project axioms and theorem dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Lean's `leanchecker` replays each compiled module against its imports using the Lean kernel.

## Where to start

All declarations below are in the `TidalCamouflage` namespace. The two main statements use a strictly increasing sequence of degrees `l : ℕ → ℕ`, with `2 ≤ l i`. The real variable `R` in the top-level theorems means the dimensionless isotropic radius $s_R/M$. The areal radii used in the paper are separate. The functions `nu`, `rate` and `power` are $\nu$, $2\nu$ and $2\ell+1$. The last two satisfy $n^2=(2\nu)^2+9$ and are kept distinct.

| Paper | Checked statement | Meaning |
|---|---|---|
| Theorem 1 | [`density_theorem`](TidalCamouflage/Model.lean) | Each noisy observation bounds the radius. Successive maxima are monotone and converge under the noise and degree conditions. The raw roots give the signed limsup or the ordered limit. |
| Eq. (1) | [`finite_radius`, `finite_attenuation`](TidalCamouflage/FiniteRadius.lean) | A bound at a single degree, even for a nonmaximal shared layer. Zero depth is included. |
| Eq. (2) | [`radius_recovery`](TidalCamouflage/Common.lean), [`noisy_radius_from_below`](TidalCamouflage/Records.lean) | The common layer follows from the radial densities. The error bars may be larger than some of the true differences. |
| Eq. (8a) | [`slope_attenuation`, `prior_radius`](TidalCamouflage/SlopeContrast.lean) | The sharp factor for two positive slopes, and a noisy lower radius given a bound on their log ratio. Zero depth is included. |
| Even degrees | [`even_first_difference`](TidalCamouflage/Depth.lean), [`even_divergent`](TidalCamouflage/Rate.lean) | The subsequence $2,4,6,\ldots$ works without an ordering assumption. |
| Eq. (15) | [`ordered_first_difference`](TidalCamouflage/Depth.lean), [`jump_first_difference`](TidalCamouflage/JumpLimit.lean) | For densities ordered almost everywhere on the inner collar, the relative error is bounded by a constant times $1/\nu$. The jump limit holds for any finite right limit of the weighted density contrast. |
| Power law | [`power_first_difference`](TidalCamouflage/PowerLaw.lean), [`density_coefficient`](TidalCamouflage/JumpLimit.lean) | The signed leading coefficient includes the gamma factor. The second statement starts with the unweighted density contrast of two fluid models. |
| Eq. (16) | [`lower_resolution`](TidalCamouflage/Resolution.lean), [`density_resolution`](TidalCamouflage/EdgeOrder.lean) | Both terms of the logarithmic error are proved for a nonzero leading coefficient and vanishing relative noise. |
| Jump with interior information | [`prior_resolution`](TidalCamouflage/SlopeContrast.lean) | Starting from the jump coefficient and vanishing relative noise, the scaled log gap tends to $\log(A_0/\lvert G\rvert)$. |
| Abstract | [`logarithmic_order`, `relative_order`](TidalCamouflage/EdgeOrder.lean) | The normalized log gap and the relative error at the measured degree give the same order of vanishing. |
| Theorem 2 | [`core_theorem`, `sharp_band`](TidalCamouflage/Core.lean) | The interface selects one boundary line. The measured response is eventually positive, has the surface root limit and satisfies Eq. (3). Every limiting value in the interval occurs. |
| Eq. (10) | [`Surface.cancellation`](TidalCamouflage/Gap.lean), [`Surface.pole_rate`](TidalCamouflage/PoleRate.lean) | Unique finite cancelling slope away from the pole, both endpoint laws and the exact log rate of the distance to the pole. |

## Physical inputs and scope

The arguments start with static spherical equilibrium and a linear even-parity tidal equation. Existence of a star, the general-relativistic field equations, regular center or horizon boundary data and existence of the normalized vacuum modes are inputs. The project does not establish dynamical stability or a microscopic realization of the example core response laws.

- [`Reduction.physical_transfer`](TidalCamouflage/Reduction.lean) takes the physical equations on smooth phases, the monic metric equation, equilibrium jump data, a bounded drift and column normalization. It produces the layer and its absolutely continuous solution. The reduction proves the dipole substitution, cancellation of derivative jumps, the vacuum potential and amplitude matching. The top-level theorems work with the resulting reduced equations.
- [`Fluid.Profile`](TidalCamouflage/Background.lean) records the integrated hydrostatic equations in inward log distance with state $(4\pi r^2/v,h,v,p)$. A bounded measurable density suffices on the collar. The two profiles share the exterior state at the outer sphere. [`Fluid.same_state`](TidalCamouflage/Common.lean) proves inward uniqueness when their densities agree almost everywhere.
- [`Model`](TidalCamouflage/Model.lean) specifies outer and inner restrictions of a radial density, matched states, and a normalized positive displacement with nonnegative derivative at any smaller positive radius. These inner data may vary independently with degree. The two radial assumptions in `density_theorem` mean equality almost everywhere outside $s_*$ and a positive-measure difference immediately inside every neighborhood of $s_*$. [`Radius.Reaches.profile_starts`](TidalCamouflage/Radius.lean) converts that condition to support in log distance.
- [`Modes`](TidalCamouflage/Transmission.lean) supplies two normalized solutions of the vacuum normal form with their asymptotics at infinity and a positive horizon branch on a fixed inner interval. The exterior field `W` is the potential. The measured width $W_\ell$ is `Modes.width`. The [Schwarzschild shift](TidalCamouflage/Shift.lean) and [vacuum signs](TidalCamouflage/VacuumSigns.lean) prove the signs needed for the finite inequality at every measured degree. The normalization of the pair fixes the mass-normalized observable in Eq. (6).
- [`Surface`](TidalCamouflage/Surface.lean) matches a fluid collar of positive density mass arbitrarily close to the surface to a vacuum comparison collar. It takes the continuation of the regular horizon slope through the vacuum collar. The theorem uses only its local equation and nonnegativity. The core theorem takes a reciprocal rational relation and Rayleigh bounds. [`CoreGrowth.of_extrema`](TidalCamouflage/InterfaceSpectrum.lean) supplies them from Eq. (12). The [continuum comparison](TidalCamouflage/InterfaceCollar.lean) assumes attained energy minima and uniformly coercive bounds.

The noise hypothesis in `density_theorem` is expressed as an eventual upper bound $\sigma_i^{1/n_i}\le r$ for some $r<s_*/M$. It guarantees convergence of the records. The individual lower bounds require only valid absolute error bars. The finite-degree result is one-sided. The Python examples use floating-point integration. Their printed values are outside the Lean audit.

In `density_resolution` the input `A` is the coefficient of the unweighted density difference in inward log distance. Multiplication by the state factor $4\pi r_*^2/v_*$ gives the paper's $G$. The theorem uses $C=G\Gamma(1+\beta)/2$ and concludes both Eq. (16) and the relative error formula in the abstract. It applies to every increasing degree sequence with $\sigma_i/|D_i|\to0$. The coefficient proof allows a zero limit and either sign. Only the logarithmic and relative error formulas require a nonzero coefficient.

## Three proof details

**Transmission at finite degree.** The paper evolves a row of the transfer matrix backwards from the matching sphere. [`Solution.product` and `adjoint`](TidalCamouflage/Energy.lean) prove the same inequality by applying the energy identity for the two real modes to the reversed equation. [`Layer.width`](TidalCamouflage/Window.lean) gives

$$
\mathcal K(1)-\mathcal K(0)\le W_\ell e^{-2\nu b}.
$$

The result uses positive interior data and holds even when the two Love numbers agree exactly. [Existence and uniqueness](TidalCamouflage/TransferExistence.lean) and [the transfer map](TidalCamouflage/TransferExistenceContrast.lean) make every output well defined. [`Surface.admissible`](TidalCamouflage/PoleRate.lean) covers the two denominators for bounded reflection at high degree.

For the [slope refinement](TidalCamouflage/SlopeContrast.lean), `Transfer.Layer.slope_identity` factors the response difference through the same interval. The scalar estimate `slope_ratio_bound` has equality at the geometric mean of the slopes by `slope_ratio_attained`. The resulting factor is

$
\tanh\!\left(\frac{\lvert\log(y_2/y_1)\rvert}{4}\right)
=\frac{\lvert y_2-y_1\rvert}{(\sqrt{y_1}+\sqrt{y_2})^2}.
$

The inputs to `prior_radius` include positive slopes at the cut and an independent bound $\lvert\log(y_2/y_1)\rvert\le A_0/\nu$. Equation (1) needs neither this bound nor values of the slopes. The limit in `prior_resolution` is an identity for the rescaled estimator. Its interpretation as a lower bound uses the hypothesis in `prior_radius`.

**Rational matching.** The proof of Lemma 3 uses the orthogonal projector onto the reciprocal relation. [`Interface.port_estimate`](TidalCamouflage/InterfaceProjection.lean) constructs its entries by solving two real systems together. This avoids inverting a potentially singular auxiliary block. [`Interface.negative_gap`](TidalCamouflage/Interface.lean) proves that a finite negative slope stays bounded or has at least quadratic magnitude. [`Interface.orthogonal_limit`](TidalCamouflage/InterfaceLimit.lean) proves that the reference reflection matrix tends to a symmetric orthogonal matrix.

**Detection of signed density changes.** The paper cites a sampled Laplace support theorem. Lean proves the needed version directly in [`Sampling.local_support`](TidalCamouflage/Support.lean). [The kernel construction](TidalCamouflage/Kernel.lean) produces one bounded function before any frequency or terminal data are chosen. The error in the reflection difference is at most $8e^{-2\nu a}$, uniformly in the deeper continuation. The Volterra estimate preserves the first point of support through sign changes.

### Additional finite estimate for local reflection data

The lower radius in Eq. (1) uses exterior Love differences. The following separate estimate in [`finite_density_test`](TidalCamouflage/Observation.lean) applies when reflection differences are available at a specified sphere. It is included to explain the constructive support proof.

On a collar $[0,a]$ let $B_j=K_j/2$ and let $g$ and $J$ be as in Section 5. Take a scale $A\ge1$ with $4aA\le1$, $|B_j|\le A/2$ and $|B_2-B_1-g|\le A J$. Let $d_i$ approximate the difference of the two reflections to within $\sigma_i$ at distinct rates $\beta_i=2\nu_i$. For a finite index set $I$ define

$$
p_i=\prod_{j\in I\setminus\{i\}}\frac{\beta_j}{\beta_j-\beta_i},
\qquad \mu=\sum_{i\in I}\beta_i^{-1},
\qquad V=\sum_{i\in I}\beta_i^{-2}.
$$

For $0\le t\le a$ the weighted observations satisfy

$$
\left|\sum_{i\in I}p_i d_i\right|
\le (1+4At)J(t)
 +2A\sqrt{(\mu-t)^2+V}
 +\sum_{i\in I}|p_i|(\sigma_i+8 e^{-\beta_i a}).
$$

A positive excess over the two error terms forces a nonzero integrated contrast. The coefficients can amplify measurement errors. The last term records this cost explicitly. [Weights](TidalCamouflage/Weights.lean), [finite resolution](TidalCamouflage/FiniteData.lean) and [coefficient bounds](TidalCamouflage/SamplingBounds.lean) prove the estimate used in the support argument.
