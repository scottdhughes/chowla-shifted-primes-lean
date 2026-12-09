import Par2Plan
import VBounds1567

/-! Gate wrapper for required intermediate (ii) of Parity2.
`Par2Plan.VBounds` (frozen in Par2Plan.lean, sha256 76046bc4...) is, by definitional unfolding,
`VBounds1567.VBounds`, proved in VBounds1567.lean (n24, sha256 c96be69b...) from `Moduli.BandEst`. -/

namespace VBoundsWrap1575

theorem vBounds : Par2Plan.VBounds := VBounds1567.vBounds

end VBoundsWrap1575
