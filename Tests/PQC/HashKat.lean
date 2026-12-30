/-
  Known answers for the pure Keccak-256 and SHAKE256 of `IP.PQC.Shake256`
  (notes/pqc/contract.md §3, §6).

  The vectors are copied verbatim from `formal/Tests/Vectors.lean` of
  ethereum/lean-sphincs at 8cc0d76056d9a102bb08fd245d96bb08e77b3e0a
  (dual-licensed MIT OR Apache-2.0; see LICENSE-MIT / LICENSE-APACHE there).
  There they come from OpenSSL's `openssl dgst -keccak-256` and Python's
  `hashlib.shake_256`; `ramp n` is the bytes 0, 1, …, n - 1.
  Three mutated controls at the end must fail (a changed message byte, SHAKE256 vs Keccak-256 on
  32 bytes, a wrong domain byte).
-/
import IP.PQC.Shake256

namespace Sparkle.Tests.PQC.HashKat

open Sparkle.IP.PQC.Shake256

def ramp (n : Nat) : List UInt8 := (List.range n).map Nat.toUInt8

def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

def hex (s : String) : List UInt8 :=
  let rec go : List Char → List UInt8
    | a :: b :: rest => (16 * hexDigit a + hexDigit b).toUInt8 :: go rest
    | _ => []
  go s.toList

def keccakRamps : List (Nat × List UInt8) := [
  (0, hex "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"),
  (84, hex "4a40f287c7b21ed8e07bda2c39a927cb3c489a4a3b2ecb38b5fad1b114c9b082"),
  (135, hex "cbdfd9dee5faad3818d6b06f95a219fd290b0e1706f6a82e5a595b9ce9faca62"),
  (136, hex "7ce759f1ab7f9ce437719970c26b0a66ff11fe3e38e17df89cf5d29c7d7f807e"),
  (137, hex "ac73d4fae68b8453f764007c1a20ce95994187861f0c3227a3a8e99a73a3b1db"),
  (272, hex "fdf2ec49e749960d3c8521a0219af8d03e30e2b3bf19bd16150ee0eaf133d66e"),
  (300, hex "a679e749a6af300c36e7ff2255d220864eab27b382f9cfdc5aa4d13563ba36ff")]

def shake126Empty : List UInt8 := hex (
    "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762fd75dc4ddd8c0f200cb05019d67b592f6" ++
    "fc821c49479ab48640292eacb3b7c4be141e96616fb13957692cc7edd0b45ae3dc07223c8e92937bef84bc0eab862853" ++
    "349ec75546f58fb7c2775c38462c5010d846c185c15111e595522a6bcd16")

def shake126Abc : List UInt8 := hex (
    "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739d5a15bef186a5386c75744c0527e1faa" ++
    "9f8726e462a12a4feb06bd8801e751e41385141204f329979fd3047a13c5657724ada64d2470157b3cdc288620944d78" ++
    "dbcddbd912993f0913f164fb2ce95131a2d09a3e6d51cbfc622720d7a75c")

def shake126Ramps : List (Nat × List UInt8) := [
  (72, hex (
    "2bb9aade91b40cfced14ad1fd7e26aa839b5140227fad20311d24db1578a8a554e11cdc53600e451ea0cebcca9b700ee" ++
    "7636d47934192c46d6cd4a27c148f8c62f1f4c7d12b56c7bd4d44dee8fffa5b03cc20cdfde2f503bd19b624e50bf194c" ++
    "7e52d77b5fb201de3fabced1a0b35b06bff458100f8e54bcb26f2725f720")),
  (80, hex (
    "c2a11a26513bc86d6251bb14da1e7dd654e1072daa0bc8f06eadc4e6bf0d5a50ca54790545b0f2f9ca4204572c1256bf" ++
    "dd2742d3990021fb02e1395f17076393d4ab270d0ed110304610cfb086f27d1922b15d3a4a00595952120e29581c7cdc" ++
    "4e9361cdde395fa34af324bce687519d7050d435e43a5b2500ea0f0ba338")),
  (82, hex (
    "e68da7ffeb261025a8ba45a8658002e8c33cf2ff4ced4b71e955bc691a56c812d634001639975b147ef51ce063315203" ++
    "8798d7ff4e8b7086be29f61cd873e68194ccf7dc60f6f50202f1805e71a95395b00e8c3f36846b8dd128d3e41c89fcb1" ++
    "fa62b033575611c4fe4699c23d85f31369098e36cd8298c083948cceee09")),
  (84, hex (
    "eb8f477e83693bbc41b3362c60372a89cc2a671be16ebd1c8ec7558661fbc8525fe3f0f2e812563860fb8da905f5b61c" ++
    "466cefcf44a9d34325a7c1a8f2c3d70114bce48d13bec45a8f587e4fd7161c7222703ac54b0880a5d8f72f1fe17466a2" ++
    "96d0b3aab447c6fa0cc23dd944f1b74834ce6936acb2b883f373934e01a8")),
  (135, hex (
    "c45dae624ad8a2f5aa7bac9d7557737fd91c96eedb70a6be5574d57a844eade07f4056bf081a1098101cea8132188c42" ++
    "2136feb4687d1e2209f3fd28bedfb8f4468cba8501763511f507c9c14537403bf7804a89607b4c3f5afd484ec0c411c6" ++
    "1e61d8784b2a0cb281ef9f44a4e32732adaba131875b0e34d587d1e63fea")),
  (136, hex (
    "b7ff4073b3f5a8eabd6e17705ca7f6761a31058f9df781a6a47e3a3063b9d67a757e8dbf043dac48d2154e46d59c0b9e" ++
    "8bc36ba035153691fbe83b9eff5dae4a0aa01d73c984c49adc271297af1baa96931f24ef47a11781fed7722a293e2236" ++
    "47e4be704fd5d63ee4e15a4a7cf7ad586b561b840e6225e6aae344dbe9a1")),
  (137, hex (
    "01d90952c642a5eb2a8fc9d713f843a45d7ac05132dddcb2efc9bebc27e37bcbe42130c36f3540250ab11796980e7736" ++
    "83f28d07f0f838606fb9c45e452bd38fb9ed42c8994cbad998a1971cf3d7bc763f40cb04fefe876a20c27ece851d4895" ++
    "39e1eaa5ecd62bb20bdad6526819462c6e4efb71a45c5b46dd012647abd1")),
  (272, hex (
    "8379a36d10791291fbc946794bf8009519fd0b2ff6c0bd99a2b014e8422abef08de0d667db69fa4203fd37232cbb5c79" ++
    "80a795ea6795025551995d904cb24eabf077f63edad33b4af0316145cd7d65099eb127f921f19b9a197cc7508eea5c1a" ++
    "e3cf5dd77924b581784f4ac6c528a6bafa9982809844d64829bfbaf82d19")),
  (300, hex (
    "bced6f4208dce0e6bc155ae057d0589bbfa798b46c7866d107e8d14aee3a46e9a292d82d60f77802cadfa9a46c8142a7" ++
    "268863fbb6f64007d6e9fd44334f0ece99b18c33f33ccf7b0df916e4889508473aa6f226734cd80ae0e180985884d57e" ++
    "990ad16b511020ed5049b23d8150043eb4a902299e0498bf33484fb8de22"))]

def shakeLongRamps : List (Nat × Nat × List UInt8) := [
  (0, 136, hex (
    "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762fd75dc4ddd8c0f200cb05019d67b592f6" ++
    "fc821c49479ab48640292eacb3b7c4be141e96616fb13957692cc7edd0b45ae3dc07223c8e92937bef84bc0eab862853" ++
    "349ec75546f58fb7c2775c38462c5010d846c185c15111e595522a6bcd16cf86f3d122109e3b1fdd")),
  (0, 137, hex (
    "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762fd75dc4ddd8c0f200cb05019d67b592f6" ++
    "fc821c49479ab48640292eacb3b7c4be141e96616fb13957692cc7edd0b45ae3dc07223c8e92937bef84bc0eab862853" ++
    "349ec75546f58fb7c2775c38462c5010d846c185c15111e595522a6bcd16cf86f3d122109e3b1fdd94")),
  (3, 272, hex (
    "714501167ead924ea87e422993eea1e67df0ead7b93140c1109470fb66d50aaaff04ddafd104b481b98b1f4a81be29fa" ++
    "10e54a51b2cf5f804c158a95202ced095112b66e383aaf06b0afbcf715260060eb5cc7272863a4525a974eabe52faaa1" ++
    "27ba418cfae66dfa2b4d723e513978f8dd7a8c823b28e28d11c39259caf837461f08b7e9b047d0274d93fea5019346c8" ++
    "d8ed259bf3c4f229177ffca556523f66f5873a81ca0754e055d1a367a1116c463fe191a67f4e4530cbf038b117b7315d" ++
    "4535e8c06ac355ec0d283ce78b242d9cc2908004711aaaaa5a7cddea0d700171610a608014488eb4fc4e7e4be83cfe18" ++
    "395d81c6dcfda261bb995a77114cdb401c1984f8e67714ce8391086ac85ebc29")),
  (82, 273, hex (
    "e68da7ffeb261025a8ba45a8658002e8c33cf2ff4ced4b71e955bc691a56c812d634001639975b147ef51ce063315203" ++
    "8798d7ff4e8b7086be29f61cd873e68194ccf7dc60f6f50202f1805e71a95395b00e8c3f36846b8dd128d3e41c89fcb1" ++
    "fa62b033575611c4fe4699c23d85f31369098e36cd8298c083948cceee09fe408314169e6d21c23a17329045e22e52fd" ++
    "37641d2d21969e7394accf3876631d4de0c33d91366e025f3476dbf4822e6d16d46d418402511213a25490bc96a5ca48" ++
    "cabfc5ff3dcc898f7b500d3e4991f584df369e50552b8bf63a7c6c40725c9b670f3a374f5f14ae34fd34f64e4d221a76" ++
    "963805d0f3e869427ff93681e10535ee808ac5049f38a86c4146192e3c53d0779f")),
  (82, 300, hex (
    "e68da7ffeb261025a8ba45a8658002e8c33cf2ff4ced4b71e955bc691a56c812d634001639975b147ef51ce063315203" ++
    "8798d7ff4e8b7086be29f61cd873e68194ccf7dc60f6f50202f1805e71a95395b00e8c3f36846b8dd128d3e41c89fcb1" ++
    "fa62b033575611c4fe4699c23d85f31369098e36cd8298c083948cceee09fe408314169e6d21c23a17329045e22e52fd" ++
    "37641d2d21969e7394accf3876631d4de0c33d91366e025f3476dbf4822e6d16d46d418402511213a25490bc96a5ca48" ++
    "cabfc5ff3dcc898f7b500d3e4991f584df369e50552b8bf63a7c6c40725c9b670f3a374f5f14ae34fd34f64e4d221a76" ++
    "963805d0f3e869427ff93681e10535ee808ac5049f38a86c4146192e3c53d0779f0b275cbd2093d7e9e7c2cfad1de77e" ++
    "6e78ecc5174a09893f0d92e9")),
  (135, 300, hex (
    "c45dae624ad8a2f5aa7bac9d7557737fd91c96eedb70a6be5574d57a844eade07f4056bf081a1098101cea8132188c42" ++
    "2136feb4687d1e2209f3fd28bedfb8f4468cba8501763511f507c9c14537403bf7804a89607b4c3f5afd484ec0c411c6" ++
    "1e61d8784b2a0cb281ef9f44a4e32732adaba131875b0e34d587d1e63fea83b177a04230d041b8f96e77d6d9a7c14281" ++
    "7cbf4cedfa17f386dc0206f4509ab4306763512d155dcbfa8ffeadb0a909da9464a28f01c9b5441ec85b534786c6a0ce" ++
    "90ec7721ed0f5a031b2caf7ae4f045c9aa1ffd346a5855500d7ce8981652a0d341005a8110c8f142b8e5c3f8fcfed96c" ++
    "9074c47e92c7f561ca73ab936d0b1a2bd65dabe82a1870f393db9c9a97a138194629fc4ba1b467acb533f52668759099" ++
    "525c4a6da6733c2eabb3bb4a")),
  (136, 300, hex (
    "b7ff4073b3f5a8eabd6e17705ca7f6761a31058f9df781a6a47e3a3063b9d67a757e8dbf043dac48d2154e46d59c0b9e" ++
    "8bc36ba035153691fbe83b9eff5dae4a0aa01d73c984c49adc271297af1baa96931f24ef47a11781fed7722a293e2236" ++
    "47e4be704fd5d63ee4e15a4a7cf7ad586b561b840e6225e6aae344dbe9a15fb155e4fa2ab7d7df09be06d83195c8892a" ++
    "2e6c5b56dadbb8f808ac517e305957e7e7cca407f39840a00bb60e35638bf0e2d551fb0e2703b4eb654c53427abb3932" ++
    "a40afb86b76373e6d8e3cfb91f3afa5412c6f1b9882876d7e458199d28d69fec8f6162b42243a85f2d2f63281c36f776" ++
    "623fb8cbd9e0664f492887059e38afbdee2b7861bbcb2ab0909ea36d91962dfbaa95eb700ce10e88cfa3b7911a24d648" ++
    "b1bf2b782c7c7a0867dbae51")),
  (300, 408, hex (
    "bced6f4208dce0e6bc155ae057d0589bbfa798b46c7866d107e8d14aee3a46e9a292d82d60f77802cadfa9a46c8142a7" ++
    "268863fbb6f64007d6e9fd44334f0ece99b18c33f33ccf7b0df916e4889508473aa6f226734cd80ae0e180985884d57e" ++
    "990ad16b511020ed5049b23d8150043eb4a902299e0498bf33484fb8de2251f9372ee787e59dc389560ab4f14e291c5a" ++
    "bebf3f05afc61b3d0417b01e575e17061fbb73a646c10e3ef4194c333fc18b03968afe8fb7db5686000572878c31dceb" ++
    "17e563080fb9ef000f076101713f284b1566b874a12e162d8297a77b2fef0eb48c2da245e6b67a4f24642831c07780b6" ++
    "20e6b354ac4dc12045d604bd7148552b1127c02b9a2ce8194f8b1b2d0e043cbf2e8a09a5f185cb79a8528d4347902157" ++
    "74e4decc106eb0ab31d9bfa8a0ad540b9a5218991e1f100dd074c2e0d324587a27d7fb85d841f6e3b15cb99d677afb55" ++
    "c9b36ad297c6dbb4de949ab49adb68a67cd433ede7dbecfb78741193945ae3ead72e11401a77157fa6eeb4f0a7592091" ++
    "b741d3fbcfb2a1f35fc86956089b51f091724f031cacf108"))]

def shakeWindows648 : List (Nat × List UInt8) := [
  (0, hex (
    "e68da7ffeb261025a8ba45a8658002e8c33cf2ff4ced4b71e955bc691a56c812d634001639975b14")),
  (126, hex (
    "fe408314169e6d21c23a17329045e22e52fd3764")),
  (262, hex (
    "a86c4146192e3c53d0779f0b275cbd2093d7e9e7")),
  (534, hex (
    "98d4a85e058223eb2f0c800c5724467cb4e4912a")),
  (630, hex (
    "39f47e356d691461fdd77c61cb8cf5852713"))]

def shakeWindows18432 : List (Nat × List UInt8) := [
  (0, hex (
    "e68da7ffeb261025a8ba45a8658002e8c33cf2ff4ced4b71e955bc691a56c812d634001639975b14")),
  (126, hex (
    "fe408314169e6d21c23a17329045e22e52fd3764")),
  (9238, hex (
    "e6c0c8b204cb2c66dc7deaef7cc813e62feacddc")),
  (18350, hex (
    "5c0b5a02787ef87b7fdf7b15d23f5a61a94ec24e")),
  (18414, hex (
    "8b8849cac95a5c11705d11cd8300f0335a46"))]

def k (l : List UInt8) : List UInt8 := (keccak256 l.toArray).toList
def s (l : List UInt8) (n : Nat) : List UInt8 := (shake256 l.toArray n).toList

def checks : List (String × Bool) :=
  let long82 := s (ramp 82) 18432
  [ ("keccak256 empty (Ethereum)",
      k [] = hex "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"),
    ("keccak256 abc (Ethereum)",
      k [0x61, 0x62, 0x63] = hex "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"),
    ("keccak256 ramps 0..300 (OpenSSL)", keccakRamps.all fun v => k (ramp v.1) = v.2),
    ("keccak256 here = Keccak256.keccak256OfBytes on the ramps",
      keccakRamps.all fun v => k (ramp v.1) = (Sparkle.IP.Crypto.Keccak256.keccak256OfBytes (ramp v.1).toArray).toList),
    ("shake256 empty, 126 B", s [] 126 = shake126Empty),
    ("shake256 abc, 126 B", s [0x61, 0x62, 0x63] 126 = shake126Abc),
    ("shake256 ramps 72..300, 126 B", shake126Ramps.all fun v => s (ramp v.1) 126 = v.2),
    ("shake256 long reads", shakeLongRamps.all fun v => s (ramp v.1) v.2.1 = v.2.2),
    ("shake256 ramp 82, windows of 648 B",
      shakeWindows648.all fun v => ((s (ramp 82) 648).drop v.1).take v.2.length = v.2),
    ("shake256 ramp 82, windows of 18432 B",
      shakeWindows18432.all fun v => (long82.drop v.1).take v.2.length = v.2),
    ("shake256 prefix: 18432 B read starts with the 648 B read", long82.take 648 = s (ramp 82) 648),
    ("control: abd is not abc (shake)", s [0x61, 0x62, 0x64] 126 ≠ shake126Abc),
    ("control: shake256 is not keccak256 on 32 B", s [0x61, 0x62, 0x63] 32 ≠ k [0x61, 0x62, 0x63]),
    ("control: wrong domain byte fails the abc vector", (sponge 0x06 #[0x61, 0x62, 0x63] 126).toList ≠ shake126Abc) ]

def main : IO UInt32 := do
  let mut ok := true
  for (name, good) in checks do
    IO.println s!"  {if good then "ok  " else "FAIL"} {name}"
    ok := ok && good
  IO.println (if ok then "ALL PASS" else "FAIL")
  return (if ok then 0 else 1)

end Sparkle.Tests.PQC.HashKat
