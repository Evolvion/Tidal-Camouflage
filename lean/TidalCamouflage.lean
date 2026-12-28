import TidalCamouflage.Model
import TidalCamouflage.PoleRate
import TidalCamouflage.EdgeOrder
import TidalCamouflage.SlopeContrast

/-!
# Tidal camouflage

Theorem 1 is `TidalCamouflage.density_theorem`. The pointwise bound
`TidalCamouflage.finite_radius` also applies to a nonmaximal shared layer.
The sharper factor for positive inner slopes is `TidalCamouflage.slope_attenuation`.
The conditional radius and jump rate are `TidalCamouflage.prior_radius` and
`TidalCamouflage.prior_resolution`.
The coefficient and convergence rate for a power-law difference are in
`TidalCamouflage.density_coefficient` and `TidalCamouflage.density_resolution`.
`TidalCamouflage.relative_order` gives the relative error in the abstract.
Theorem 2 is `TidalCamouflage.core_theorem`, with sharpness results in
`TidalCamouflage.sharp_band` and `TidalCamouflage.Surface.cancellation`.
See README.md for assumptions, intermediate theorems and build commands.
-/
