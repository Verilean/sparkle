/-
  SHAKE256 and a general Keccak sponge (rate 136 bytes) over the pure
  `Keccak256.keccakF`: the hash functions leanSPHINCS uses
  (notes/pqc/contract.md §3).

  * Keccak-256 (Ethereum): domain byte `0x01`, output 32 bytes —
    the same function as `Keccak256.keccak256OfBytes`.
  * SHAKE256 (FIPS 202): domain byte `0x1F`, any output length, squeezed
    136 bytes per permutation.

  Padding is the multi-rate pad: `ds, 0x00, …, 0x00, 0x80` (one byte
  `ds ||| 0x80` when only one byte of the block is left).
-/
import IP.Crypto.Proof.Keccak256

namespace Sparkle.IP.PQC.Shake256

open Sparkle.IP.Crypto.Keccak256

/-- Multi-rate padding to a multiple of 136 bytes with domain byte `ds`. -/
def padWith (ds : UInt8) (input : Array UInt8) : Array UInt8 := Id.run do
  let mut padded := input
  let zerosNeeded := rateBytes - input.size % rateBytes - 1
  if zerosNeeded == 0 then
    padded := padded.push (ds ||| 0x80)
  else
    padded := padded.push ds
    for _ in [:zerosNeeded - 1] do
      padded := padded.push 0x00
    padded := padded.push 0x80
  return padded

/-- Absorb `input` padded with `ds`, then squeeze `outLen` bytes. -/
def sponge (ds : UInt8) (input : Array UInt8) (outLen : Nat) : Array UInt8 := Id.run do
  let padded := padWith ds input
  let mut state := State.empty
  for blockIdx in [:padded.size / rateBytes] do
    state := absorbBlock state (padded.extract (blockIdx * rateBytes) ((blockIdx + 1) * rateBytes))
  let mut out : Array UInt8 := #[]
  while out.size < outLen do
    for laneIdx in [:rateBytes / 8] do
      out := out ++ laneToBytes (state.getD laneIdx 0#64)
    if out.size < outLen then
      state := keccakF state
  return out.extract 0 outLen

/-- Keccak-256 (Ethereum padding), 32 bytes. -/
def keccak256 (input : Array UInt8) : Array UInt8 := sponge 0x01 input 32

/-- SHAKE256, `outLen` bytes. -/
def shake256 (input : Array UInt8) (outLen : Nat) : Array UInt8 := sponge 0x1F input outLen

end Sparkle.IP.PQC.Shake256
