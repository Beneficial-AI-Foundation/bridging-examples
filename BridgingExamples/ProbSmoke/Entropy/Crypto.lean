import BridgingExamples.ProbSmoke.Aeneas
import Common.Byte
import Common.Metadata

namespace prob_smoke.Entropy.Crypto

open Aeneas.Std

/-- The crypto program of `fill_bytes`:

    fill_bytes(length) =
      bytes ←$ ({0,1}^8)^length
      return bytes
-/
@[crypto_for rand_core.RngCore.fill_bytes]
def fill_bytes (length : ℕ) : ProbComp (List.Vector U8 length) :=
  $ᵗ (List.Vector U8 length)

/-- The crypto program of `fill_random`:

    fill_random(length) =
      return fill_bytes(length)
-/
def fill_random (length : ℕ) : ProbComp (List.Vector U8 length) :=
  fill_bytes length

end prob_smoke.Entropy.Crypto
