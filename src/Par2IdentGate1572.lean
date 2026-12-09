import Par2Iv1566
import Par2Plan

/-!
# Parity2, intermediate (iv): `Par2Plan.Ident`

Imports `Par2Iv1566` (n18; imports `Par2Defs` only; namespace `Par2Iv1566`) and the frozen plan file `Par2Plan`.
Fresh namespace `Par2IdentGate1572`.

The objects `shiftNat`, `PP`, `R`, `Sq`, `NSq` of `Par2Iv1566` are character for character those of `Par2Plan`, and
`Par2Iv1566.Ident` is character for character `Par2Plan.Ident` with `Par2Plan.` replaced by `Par2Iv1566.`; so the two
statements are definitionally equal and `Par2Iv1566.ident` proves the frozen one.
-/

namespace Par2IdentGate1572

/-- Intermediate (iv) of the plan, with no hypothesis. -/
theorem ident : Par2Plan.Ident := Par2Iv1566.ident

end Par2IdentGate1572
