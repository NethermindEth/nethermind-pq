-- Vendored from ethereum/lean-sphincs formal/Tests/Vectors.lean by scripts/vendor-lean-sphincs-spec.py.
import Specs.LeanSphincs.Shake

/-!
# Known answers of the Lean Keccak-256 and SHAKE256

`keccak256` and `shake256`, evaluated with `#guard` (compiled evaluation: nothing is added to the
trusted base of the theorems) against known answers:

* Keccak-256: the empty message and `"abc"` (Ethereum's values), and the byte ramps `0, 1, …, n - 1`
  around the 136-byte block boundary, from OpenSSL 3.5.5's `openssl dgst -keccak-256`.
* SHAKE256: Python's `hashlib.shake_256(data).digest(L)`, read within the first block of output (126
  bytes) and past it, up to 648 and 18,432 bytes (the reads of a WOTS+C key and of a FORS tree), on
  the empty message, `"abc"` and byte ramps, the 72-byte one included (the length of the scheme's
  derivation input).
-/

namespace Tests

open leanSphincs.Keccak leanSphincs.Model

/-- The bytes `0, 1, …, n - 1`, modulo `256`. -/
def ramp (n : ℕ) : List UInt8 := (List.range n).map Nat.toUInt8

/-- The value of a hexadecimal digit. -/
def hexDigit (c : Char) : ℕ :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

/-- The bytes of a lowercase hexadecimal string. -/
def hex (s : String) : List UInt8 :=
  let rec go : List Char → List UInt8
    | a :: b :: rest => (16 * hexDigit a + hexDigit b).toUInt8 :: go rest
    | _ => []
  go s.toList

/-! ## The evaluation of `shake256`

`shake256` reads byte `j` of its output as `List.getD j` of the flattened blocks, which its compiled
code rebuilds for every `j`: a read of `L` bytes takes time quadratic in `L`, 4 s in the interpreter
for the 18,432 bytes of a FORS tree. `shake256Fast` is the same sponge (the same absorbing,
Keccak-f[1600] and squeezing) with the blocks flattened once, into an array. The two are equal
(`shake256_eq_shake256Fast`), and `@[csimp]` has the `#guard`s of this module and of the modules
that import it evaluate `shake256` as `shake256Fast`. -/

/-- `shake256With`, with the output's bytes read from one array. -/
def shake256WithFast {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (data : List UInt8) (outputBytes : ℕ) : m (Vector UInt8 outputBytes) := do
  let state ← absorbWith π shakePadFirst (data.length / rate) (Vector.replicate 25 0) data
  let blocks ← squeezeWith π ((outputBytes - 1) / rate) state
  let bytes := (blocks.flatMap Vector.toList).toArray
  pure (Vector.ofFn fun j : Fin outputBytes ↦ bytes.getD j.val 0)

theorem shake256With_eq_shake256WithFast : @shake256With = @shake256WithFast := by
  funext m _ π data outputBytes
  simp only [shake256With, shake256WithFast]
  congr; funext state; congr; funext blocks; congr 1
  ext j hj
  simp

/-- `shake256` over `shake256WithFast`. -/
def shake256Fast (data : List UInt8) (outputBytes : ℕ) : Vector UInt8 outputBytes :=
  Id.run (shake256WithFast (fun s ↦ pure (keccakF1600 s)) data outputBytes)

@[csimp] theorem shake256_eq_shake256Fast : @shake256 = @shake256Fast := by
  funext data outputBytes
  simp only [shake256, shake256Fast, shake256With_eq_shake256WithFast]

/-! ## Keccak-256 (the first set) -/

#guard keccak256 [] =
  #v[0x3c23f7860146d2c5, 0xc003c7dcb27d7e92, 0x3b2782ca53b600e5, 0x70a4855d04d8fa7b]

/-- Keccak-256 of `"abc"`. -/
def abcDigest : Digest256 :=
  #v[0x4fa945ea7a65034e, 0x67d6c826a87bd4c7, 0x36a0643ae3e6d1c0, 0x456c2da18ff544ec]

#guard keccak256 [0x61, 0x62, 0x63] = abcDigest

/- The digest's bytes are Ethereum's `4e03657a…6c45`, and the empty message's `c5d24601…a470`. -/
#guard digestBytes abcDigest =
  hex "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"

#guard digestBytes (keccak256 []) =
  hex "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"

#guard keccak256 (ramp 135) =
  #v[0x38adfae5ded9dfcb, 0xfd19a2956fb0d618, 0x2ea8f606170e0b29, 0x62cafae99c5b595a]

#guard keccak256 (ramp 136) =
  #v[0xe49c7fabf159e77c, 0x660a6bc270997137, 0xf87de1383efe11ff, 0x7e807f7d9cd2f59c]

#guard keccak256 (ramp 137) =
  #v[0x53848be6fad473ac, 0x95ce201a7c0064f7, 0x27320c1f86874199, 0xdbb1a3739ae9a8a3]

#guard keccak256 (ramp 272) =
  #v[0x0d9649e749ecf2fd, 0xd0f89a21a021853c, 0x16bd19bfb3e2303e, 0x6ed633f1eae00e15]

#guard keccak256 (ramp 300) =
  #v[0x0c30afa649e779a6, 0x8620d25522ffe736, 0xdccff982b327ab4e, 0xff36ba6335d1a45a]

-- Mutation: one byte changed.
#guard keccak256 [0x61, 0x62, 0x64] ≠ abcDigest

/-! ## Keccak-256 (OpenSSL's `openssl dgst -keccak-256`) -/

/-- Keccak-256 of the byte ramps: the lengths and OpenSSL's answers. -/
def keccakRamps : List (ℕ × List UInt8) := [
  (0, hex "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"),
  (84, hex "4a40f287c7b21ed8e07bda2c39a927cb3c489a4a3b2ecb38b5fad1b114c9b082"),
  (135, hex "cbdfd9dee5faad3818d6b06f95a219fd290b0e1706f6a82e5a595b9ce9faca62"),
  (136, hex "7ce759f1ab7f9ce437719970c26b0a66ff11fe3e38e17df89cf5d29c7d7f807e"),
  (137, hex "ac73d4fae68b8453f764007c1a20ce95994187861f0c3227a3a8e99a73a3b1db"),
  (272, hex "fdf2ec49e749960d3c8521a0219af8d03e30e2b3bf19bd16150ee0eaf133d66e"),
  (300, hex "a679e749a6af300c36e7ff2255d220864eab27b382f9cfdc5aa4d13563ba36ff")]

#guard keccakRamps.all fun v ↦ digestBytes (keccak256 (ramp v.1)) = v.2

/-! ## SHAKE256, read to 126 bytes (`hashlib.shake_256(data).digest(126)`) -/

/-- SHAKE256 of the empty message, 126 bytes. -/
def shake126Empty : List UInt8 := hex (
    "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762fd75dc4ddd8c0f200cb05019d67b592f6" ++
    "fc821c49479ab48640292eacb3b7c4be141e96616fb13957692cc7edd0b45ae3dc07223c8e92937bef84bc0eab862853" ++
    "349ec75546f58fb7c2775c38462c5010d846c185c15111e595522a6bcd16")

/-- SHAKE256 of `"abc"`, 126 bytes. -/
def shake126Abc : List UInt8 := hex (
    "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739d5a15bef186a5386c75744c0527e1faa" ++
    "9f8726e462a12a4feb06bd8801e751e41385141204f329979fd3047a13c5657724ada64d2470157b3cdc288620944d78" ++
    "dbcddbd912993f0913f164fb2ce95131a2d09a3e6d51cbfc622720d7a75c")

/-- SHAKE256 of the byte ramps, 126 bytes: the lengths and the answers. -/
def shake126Ramps : List (ℕ × List UInt8) := [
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

#guard shake126Empty.length = 126 ∧ shake126Abc.length = 126 ∧
  shake126Ramps.all fun v ↦ v.2.length = 126

#guard (shake256 [] 126).toList = shake126Empty

#guard (shake256 [0x61, 0x62, 0x63] 126).toList = shake126Abc

/- 72 bytes is the length of the scheme's derivation input (`P ‖ ADRS ‖ S`); the other lengths lie
around it and around the block boundary. -/
#guard shake126Ramps.map (·.1) = [72, 80, 82, 84, 135, 136, 137, 272, 300]

#guard shake126Ramps.all fun v ↦ (shake256 (ramp v.1) 126).toList = v.2

/-! ## SHAKE256, read past the first block (`hashlib.shake_256(data).digest(L)`) -/

/-- SHAKE256 of byte ramps read to `L` bytes: the ramp's length, `L`, the answer. -/
def shakeLongRamps : List (ℕ × ℕ × List UInt8) := [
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

#guard shakeLongRamps.all fun v ↦ v.2.2.length = v.2.1

#guard shakeLongRamps.all fun v ↦ (shake256 (ramp v.1) v.2.1).toList = v.2.2

-- A longer read extends a shorter one: the output is one stream.
#guard (shake256 (ramp 82) 300).toList.take 126 = (shake256 (ramp 82) 126).toList

/-- Windows of SHAKE256 of the 82-byte ramp read to 648 and to 18,432 bytes (5 and 136 blocks): the
offset and the bytes. -/
def shakeWindows648 : List (ℕ × List UInt8) := [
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

def shakeWindows18432 : List (ℕ × List UInt8) := [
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

#guard shakeWindows648.all fun v ↦
  ((shake256 (ramp 82) 648).toList.drop v.1).take v.2.length = v.2

#guard shakeWindows18432.all fun v ↦
  ((shake256 (ramp 82) 18432).toList.drop v.1).take v.2.length = v.2

#guard (shake256 (ramp 82) 18432).toList.take 648 = (shake256 (ramp 82) 648).toList

-- Mutations: one byte of the message changed; and SHAKE256 is not Keccak-256 on the first 32 bytes.
#guard (shake256 [0x61, 0x62, 0x64] 126).toList ≠ shake126Abc

#guard (shake256 [0x61, 0x62, 0x63] 126).toList.take 32 ≠ digestBytes abcDigest

end Tests
