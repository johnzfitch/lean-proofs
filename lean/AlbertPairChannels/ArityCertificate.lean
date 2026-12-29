/-
"Pair Channels, Polar Transport, and the Generic Compact Stratum on the Albert Algebra",
Proposition 7.6, the certificate for the ranks at one point with integer coordinates.

The witness consists of eleven points `z₀, …, z₁₀` of `J`. They are twice points of the lattice of
the hermitian matrices with integers on the diagonal and integral octonions (a maximal order of the
octonions with rational coordinates) as entries. On this lattice the words are integral, if
`d_N(x, x, y)` and `d_N(x, y, y)` are multiplied by `3`. So the rows of the Jacobian at the witness,
with these factors `3` and evaluated at the twenty-seven test vectors, are integers after the
division by fixed powers of two. The words are numbered from `0` to `252`. For each word
with a number below `245` a tuple of integer points is given, such that the matrix of the
derivatives of these words along these tuples is the unit matrix modulo two.

The derivatives modulo two are calculated in the kernel. The coefficients of the tuples are stored
as the binary digits of numbers, and a sum modulo two is the operation `^^^` on numbers.
-/
import AlbertPairChannels.ArityWords

namespace AlbertPairChannels

open RotationSeparation hiding dg en dg_add dg_smul en_add en_smul X
open Finset J

/-! ### The witness and the certificate -/

/-- The eleven points of the witness, with integer coordinates. -/
def zArity : Fin 11 → JZ := ![
  ⟨2, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 1, 1, 1, 1⟩, ⟨2, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 2, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 2, 0⟩, ⟨0, 0, 0, 0, 1, 1, 1, 1⟩⟩,
  ⟨0, 0, 2, ⟨0, 1, 0, 1, 0, 1, 1, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨1, 1, 0, 0, 1, 1, 0, 0⟩⟩,
  ⟨0, 0, 2, ⟨0, 0, 1, 1, 1, 1, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨1, 0, 1, 0, 0, 1, 1, 0⟩⟩,
  ⟨2, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 1, 1, 0, 1, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 2⟩⟩,
  ⟨0, 0, 2, ⟨0, 0, 1, 1, 0, 0, 1, 1⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨1, 1, 0, 0, 1, 1, 0, 0⟩⟩,
  ⟨0, 0, 2, ⟨2, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨1, 0, 1, 0, 1, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 0, 2, ⟨0, 0, 0, 0, 0, 0, 0, 2⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 2, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 2, ⟨0, 0, 0, 0, 0, 0, 2, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 2, 0, 0, 0, 0⟩⟩,
  ⟨2, 0, 2, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨1, 1, 0, 0, 0, 0, 1, 1⟩, ⟨0, 0, 1, 1, 0, 0, 1, 1⟩⟩,
  ⟨0, 2, 0, ⟨1, 0, 1, 0, 0, 1, 1, 0⟩,
    ⟨0, 0, 0, 2, 0, 0, 0, 0⟩, ⟨0, 0, 1, 1, 1, 1, 0, 0⟩⟩]

/-- The twenty-seven test vectors: a basis of the lattice of the points `2 y`, where `y` has
integers on the diagonal and integral octonions as entries. -/
def testZ : List JZ := [
  ⟨2, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 2, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 2, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 0, ⟨1, 1, 1, 1, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 0, ⟨1, 1, 0, 0, 1, 1, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 0, ⟨0, 1, 1, 0, 1, 0, 1, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 0, ⟨1, 0, 1, 0, 1, 0, 0, 1⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 0, ⟨2, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 0, ⟨0, 2, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 0, ⟨0, 0, 2, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 0, ⟨0, 0, 0, 0, 2, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨1, 1, 1, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨1, 1, 0, 0, 1, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 1, 1, 0, 1, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨1, 0, 1, 0, 1, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨2, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 2, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 2, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨1, 1, 1, 1, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨1, 1, 0, 0, 1, 1, 0, 0⟩⟩,
  ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 1, 0, 1, 0, 1, 0⟩⟩,
  ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨1, 0, 1, 0, 1, 0, 0, 1⟩⟩,
  ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 2, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 2, 0, 0, 0, 0, 0⟩⟩,
  ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 2, 0, 0, 0⟩⟩]

/-- The certificate. It describes a tuple of eleven points for each number `l` below `245`: the
coefficient of the test vector number `c` in the point `i` of the tuple is the binary digit number
`l` of the entry number `c` of the list `certB i`. After the division by powers of two the word
number `l` has an odd derivative along this tuple, and the other words with a number below `245`
have even derivatives. -/
def certB : Fin 11 → List ℕ := ![
  [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
  [0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0x400000009, 0, 0, 40, 0, 0, 0, 0, 0x800000021, 0, 0, 0,
   0xa0000000a, 0, 0, 0x1a00000013, 0xa0000003a],
  [0, 0, 64, 0, 0, 0, 0x1678acd65b3235808cb792ca2f42d2dacefddd2efd0d2f0a2f6fc0957ae217, 0, 0,
   0x1cc4a80db7349cbc378d8ee75eb6c44e8286f811380b7b2576382b28afbb11,
   0x1678acd65b3235808cb792ca2f42d2dacefddd2efd0d2f0a2f6f80957ae250,
   0x11266d0bb0980a8159825a9b2884e175185320b73f8ebcbea3bc38204b66ea,
   0x85ebf00e21c21ccc9f0391d5a988416c8356f6b9e24f0911c8841ca557a8f,
   0x1cc4a80db7349cbc378d8ee75eb6c44e8286f811380b7b25763c2328afbb60,
   0x1dacbe47dbeb755995b75f8c5e95075e59dcd13bf3814e7e442289b219bb12,
   0x1587540761ab3b956b5bb4c962eba4d5f57174b9691df9a702aa06957a6bb4,
   0x103b2e01841b8c64cca459a84e4105f8a791c374f0bcceadcba25c57cbcd71,
   0xd9790465ff0f93d5913062410d402a6fe4d124f033d80d38f81d5e5d27724,
   0x15f2014739f754955c476691040d834891e9be506da5beef58b1c8784cc02a, 0,
   0x943fc0ad69fa7295cd63a2e3c5d609b77f78ca8511682827492edbdd5d1e0,
   0x190d874b1d25931a90a22d940b5abd4d72518a5e9d6c869acae7ff1d5b672a,
   0x1587540761ab3b956b5bb4c962eba4d5f57174b9691df9a702b5ee957a6b35,
   0x11d430a348386e59526033366c5e48dbfc2e3c3cf327213680fa47780ab01,
   0x149a170d5528bd70fe7db7fa042e40584ab3977aa62f8bb46aa36ae2fac139,
   0x1a5f706f244c50bdfd1580e44f67d8a8d86002df5a2d5f61d029650a82c05,
   0x190d874b1d25931a90a22d940b5abd4d72518a5e9d6c869acafedf1d5b66a7],
  [0x12d995da9c024cb51c94399f18adccf423c480f7ddc389dc769b6610130c1f,
   0x3474cddf9006e330bd68ef2f47602104f4da448c0bd6f047089f60a16b2c9,
   0x119ed907650222861742b76decdbcee46c8924bf1d7ee6d80612901a05bcd6,
   0x1978d20b5fc9256697073ca7219365ee149d94bcb33783464c9a8dfd322aa9,
   0x1e9ea7da7096023a8e8cc67c3a8e5074c00b3b5e4a292af896ad5f773f1fe5,
   0x19b53347cff41cb4ffb4ae364d87e13709d5b51926f56ffbeaf09d0eca2586,
   0x3fff8d13c8f31c0d90f47bd5ebbcbf971e5ad3a9e3b2f86136dde07dca534,
   0x126121d64c62ed66e68ecb8184116b4c57cadeb47cdc30ee90c7621bbc006e,
   0x158754077afb7e1600f8d1c60cbe4ec02d5728448f5cec1629ac94b7184e70,
   0x104e7b41c63e71f3caa1a5b4a09bbd3391079e2cde2f3669fecd40818963fd,
   0x160df9961fef63fbb4a31668311fb64e9bffa38a2f24e35919eb7a6e3a9149,
   0x160df99616fbe373014315ad19a16bc0d82fbd4be06db8471262685a0b3bcc,
   0x137c62dc61b2950a3c1eacc286889a2f2cc2a5d966449e31233c4a4dc273d7,
   0x1cc4a80da351b282cff7285a7d1eb57cc18b5d32d6990cb6dfcd5133f40643,
   0x75ec1dded4d0e2b079a3c44c514ca61d22c4b7f735cd3b7ad7968948e97b6,
   0x168164a74308add077d7abc75f8a645ff79bb740d7eea20b0349aa509583b,
   0xc473200f98abe5056975119c592b6e9e7825ed3d387e3bcded3c9472a3213,
   0x332199db2e9caba82893a60d5d96924fab43862d5a38cf6dcb164c1c46246,
   0x16b54d9ad4921498afeb4eded3d3f06a9da9bf3b438aa67841c94c6901c480,
   0xd97904643766d50cf78a1bd7a1509d6bf1191bd2a55b48f00764debae2be6,
   0x8e60b0c3acd33b93bb4892bad3d77f473029cec9e54975a162e79f69621db,
   0x68e639b54e65bf0eae5d239c0380021e145fb97a3fd1776b20f101e55d11c,
   0x9fb48061e852f67b3c0e70b22d4a78e4d1b8109e9c94d4170a26d8e922087,
   0x1af27f9a26d17c85e9c254d7b348b679eebec826a876654b1e97e92186cf58,
   0x3fff8d1218b4951f2ff9e06729e0ff470e343bde066c8d825078016f57276,
   0x1a872ada75fe6c5d125b5e92f3f2b53944241131fbe6c68208fc9bdad4c962,
   0x1810c4412aff9b9fa6b01ab1c6b96737519a1f08c244aedf79c7b75fb364d2],
  [0x121474960341b9b0d7d1c1328a9f2489831a14d0ae466fe82d9522e397202e,
   0x1dea5821b7ec452a0d02070059277b2954d2399c9b47c51c8396e540199e9f,
   0xffe2cb7b4adfc9adad3c632d3b85fa0d7c82d4c3501aaf4ae03c7a38eaeb1,
   0x104e7b41c0fe9f0b19da6c8f0627885de06f82066dbd59464ee0e6bdc2de2e,
   0xd69c22cf95df63298b6a93614c4ca67050e6a0a05ac5e943c098936a891e3,
   0x75554051b670839b0382dd4d604a3da01f25861752da1b11a660e0766766,
   0x137c62dc6f9e505575eb10598abce79958403dfa65cc4a3b1f8b8879211115,
   0x1cf71b2b8a85dc4c343b54b61464f2042f973530479f3ad8a02e2f3ad9d8c6,
   0x1f7db6bafa1c4f824f6768049e5beeee86147edaabea317c119cabd53fe1cd,
   0xba147d1d740d3d472060da6fd3c8e7ea0cd208864c6dcc9e7ae95da82b84b,
   0xc748126c4346f54a18ffa805987434a7e4b66a6d974a1581fb1434c68d7bb,
   0x86d0c26d9a3693980f0aadc72a098dcd264679b62eed9d94193f7cd65669a,
   0x18659101799289802371bfdc6706f5f103d1c048923f7f09429285928543e7,
   0x1a4acb96f52e8929458872fbb0fcfc202a4b5a3431a762de6a2f5f3685d620,
   0x1a7978b0dfcf113f2c4224acc4c6abef0bcae2d3dcd012ff8d10232dbaed61,
   0x2e2bbdb1f006e8d979f5964e4df3c6a194d6a7b2693ca8ae7a6ee4957ff26,
   0x1227c7b020ac96fe7fb950aa6496862028171a486072520ba74a26da206c96,
   0x9704f2ce7d17cf8644a0131e240e50ec0164679e166892348472bb7fceed9,
   0x1153384be9356b030f33e2ea1ad6efd192613cb7ba47b59470ba3cfff02d3c,
   0x542286c4d010457aea2b4a8c4f97d1643b3a6ae16476d4c36743036c5d95a,
   0xc326740a6f10e4170293d1480737ac4539dc730c41a0d61f2c595a0f9dbac,
   0xfcd9f919056ec7cc18fdd9db916856bc9c3da793f8b363a20752d8c101fc5,
   0x126121d652f7c9334cd243efc7ff6eb423053156b914b57b3c334203e17741,
   0x1ba9daf6703a94c4f1c9de77df5d8c5ec6dd5b030e95908fae60d1af1579f6,
   0x1a5f706f574bc3e4f7d7abc7496f7320836421c32921866ba89f05530e27e,
   0x9bdae607e4bc99a2aa7d188e4de620ae0c4c1394cbaeb1a85fa2d63a88c9b,
   0x163e4ab02692e70db5fed69d17411612c7c24fb7e86529c2073a425994fbbc],
  [0xc00000000000000020100, 0x154ab54bfe17c8d49bf525a7c3731afe943c30ea22fbf29077c0065718d565,
   0x154ab54bfe17c8d49bf525a7c3731afe943c30ea2efbf29077c006571a5465,
   0xf752b9d4cbbadbfffab3908f174e7336b053315888b7bfc19408db8e3a399,
   0xac9519bb99b2c2d6d447d708634ac1bbb721020160751b1e98ba35be4a0ed,
   0x1865910177f472fa79f01e00ba529f286abc2b271071582078f813922d8c16,
   0x160df9960b5aa8b11b8b44fa3500ea0809b5090adca2c759c4798059fffc4f,
   0x1810c441384c64322e1b0e5931783e14384d7246c19a621f50149d7bc4b037,
   0xc326740a3e327f57e65169e7fffe3d3267e271bb5ef0457ca57e5ad02eedc,
   0x1a4acb96fd240a55b3903339bd3fb354d8c21b0eb84cc690bef22d12cd6bb8,
   0x4a1390cc535f6660f3f278a0966d93bd87b320dd6d0cec8550a30903451b3,
   0x126121d6587a299d15908d1892b54530f2ea50b4691ca2ddd2c4fc3993e9f3,
   0xa04b0d73e952455aaf63e4640b1a997ecc6a087a7e1ae3f40faeb9c0999dc,
   0x160df996117f3b689a1e35fe49eaf1bbac4d6574d008f8f85c49445624384e,
   0x104e7b41d8aacce9431cd25866c32b4104a9a29d978707976e0304952bf75c,
   0xf007edd18282068721fc9b9e50198287c5332f0128d5b385939e95e383be2,
   0x1a4acb96fad504694e3bcd8adb1083ee7a646768fcd4ca7fd67c47214fe195,
   0x1f3b50dc84346f54a1cee82d184695cc8e693ff64900783095be8b0e4ae8c5,
   0x4198d000db391201f434b2a40db922ea8349a5b78ae7eba2c09daaaec74f8,
   0x1f3b50dc927b2d09aa0c25c6642bf1c555d7f8d5d7843acd8079e31cff7d0b,
   0xde2c50614d82abdbd25d59495c75cfc3014191ed11822da7db7f71b51caa9,
   0x1f3b50dc8960cfe0f076fae1ff66c047657ae1c1531c55f51072210712f91e,
   0x1a872ada7c5045407b9e6298deaf4c7a89d51cfe925e37fda37765f2469496,
   0xb19f3dd1bf2dbc6c30a05809fcf93c4e1117672fc6b2b725d0395ea21030a,
   0x149a170d411f9abb607d90e7e4d0ee01f851f8fbdacbe988e7b7f6da5435a6,
   0x1d140a4b0cd7d507cf8ac12721abb06d022d3bcb2b10e0ef0eee9399ecb2d2,
   0xb19f3dd0e8053a137265db43e973b84e4cab1bfe2894abae53bf1ef394a32],
  [0x1b22dddc8c1e9eecce236ceea1600e13b5a2c42985002ce1ea0391ae7889a8,
   0x3474cddf418c4fbf2beabb6d2eaa270eb6e6191634b8fbaf60ff224e4b63b,
   0x1865910178065a173c9dc758738aac635ecca5b8e64ba35b1c0c638a983f93,
   0x12acc09acbd7d5c4dfef699870feee78942721782508fca722b296cf24cb76,
   0x1d615f0b517ea227b896ad5e6908b5245764f455a1c3a4b27a29a95fd6e514,
   0xd5a710ad9952496bb4d3d96c2ec720d4e058b1835deb2e0db69ef0a42378c,
   0x1e534696fbcd33c4b62ff709eb03d47899b27f6464b6546804b177a1c01303,
   0x3474cddf8006e4e87a54fb4724e8c0c52f27fbbe8bbf5b6764b0218d1c120,
   0x1af27f9a372a9f35f8d5ec89cf8dac43fccb2099fe3044737de58729515f57,
   0x1b57889cc2e513d14850d4329f1da2db93442122096fdd1e5d0b9b6caa7448,
   0x154ab54bff382b997bd70b2fe1871d423571c44075ab6edb4ff2a05a284836,
   0x46cd840557d1993001d5d78956540a1632713d16a948a6339438a59ec9cce,
   0x943fc0ac97769c4715308688bebae432c3620dd7a2f2c9ffaad078c0c3064,
   0x149a170d584458d0424e26774152fe8ac6da3531af3af2da67cf60f914542b,
   0x1457f641d0db910904a36ff2892a91972e3f20ea0a83a8938c50d81ea037c3,
   0x46cd8404c754b42673d0d6a562c9edeb617f2494244c3145ff56e54ed8d60,
   0x10f6cf4d155ac6410000271de17a711e3e329529a0cd432b4d931e805245e6,
   0x7e675d13ac33b02ed607943b9ae5bf77f8b8ba05246bdaa79fda0a42c30fd,
   0x13c4d6d0ab9a46f75496f3d93121f606446a7025a9b585bec20f08679347ee,
   0x104e7b41dfdf1a0d35c7f64c04893ef75682cfda6ef874be4a1072bfe8beda,
   0x68e639b5b14731dae4f1d8b7a9ef78e68cbe27bddc527a855e6d202953cd2,
   0x1a3f9ed6a4896bd7e55b0ae84ccf9b90a65fae28fa4c02976435afcef5e990,
   0x17a80e90e2a711163683351dadc5f0320b52ac8b401e8c9f26c8861f2e1fc3,
   0xf752b9d574976793c94fe248f54430ebb028a0fc9d8c362237acf93c6b078,
   0x104e7b41cae001594ad7e174703ca9308176b85f7cd33f527caa40951d30a3,
   0x64382d7d807c3581eb6a93615f84419a0b19b6c3e273af1fb50e4c62f5128,
   0x1cc4a80db16695f7cd67afbf082cc0d6e872b678abe6d4c086db610ebe2890],
  [0x1309379c2b9a46f7554f49f1c5df696cf49500d5fa5404e3601f90a66a60cc,
   0x25a0fd7c57fc8431d6099e5ce57b0346b059af0e380bd54cd9d9267ed2f25,
   0x1153384beee58eb4482fd0140b88d9589f909a2519d4b9b7ad8202c1a74fe9,
   0x2e2bbdb17349cbc365d7429ef5c84902336a863965d3d91f0dd1268659dcd,
   0x1c7c1c017e0fff04eeef83c3e1c646f16ff720cbfd7f61b36e4fdd0000babe,
   0x1978d20b4c5b313d2849102d8735f477a9cd385f33866b11acce6bc09acbca,
   0x1a872ada6f3d575fffe250bfcef222b947d7a4592dc1c6ea33cdb1f847b960,
   0xf007edd0e50b6d5606345bfdbeb6155c099048f1a292aacde2e1347584712,
   0x13c4d6d0b1a9ea4577869d7bfc2351a44bb8b6aa30dd59aa819ae06d9c9be4,
   0x1f3b50dc9c9f3af2c04e98566e0fe625653b2e2334b3defdc0b72912b9ae4c,
   0xc8ad34c76f3df916c0b8aa06ddef9533578bc18196cc8ab9153979e97a8de,
   0x936a94a817a47ae1e6ebb23f2a6befbc727d47e18cf64cdaabfbf730423ba,
   0x1309379c3740d3d473c85baacb11a19ef83d7c221d1ec6d39ccac69f5e7723,
   0x98e1d4644a711a8aaad194e0b2d4bcbb342a48cd795c20953d2215eadd984,
   0x18dd250db6980a3fc405db010e6b5a61207a425e290bb98e028575a6de8182,
   0x186591017cfcd3be05622a395ffd56128057a093ab30be4d7fc1bfa89022d3,
   0x1b9a69d05e831b3e09ca714a94b33a5527119426d966e9398ece979b94f0d3,
   0x297ee9b586d8fb9946fde58904faa846347519d5692ebfe0f976eb04d2a16,
   0x1153384beee58eb4482fd0140b88d947df909a2519d4b9b7ad8202c1674fc0,
   0x18dd250daa429f1ce282c95a00a5928d2cd23ea9ce417bbefe50239fca9645,
   0xabc04dbfc024cb51daf67d4eab036ca73c0292866233dd62c0d199647f06f,
   0x1710ba9c211837adf9c3d10aa7328b2ea0fb60ce9788841bb9624a01935f16,
   0x126121d65640d3a9ff2dae8eea15a4583f121781a8624668d25d3a09ad6602,
   0x104e7b41c5c3558f7b7e352748525b38571b5d821961b363b77b3aaa8bb372,
   0x1af27f9a33455c39707b2360367b68922f97352909b67272ca42350bf8f912,
   0x15f201472cf63e8c746ff94570bcc0b77b51b933bb549d4d907cbc506dcef5,
   0x4198d000a82715aac8c98fb62ede241346e601b6ddc80f8d97ddaa7393fd2],
  [0x1309379c2b9a46f755af49f1c5df696cf49500d5fa5404e3601f90a1aa60cc,
   0x1710ba9c2805128803197e80993086f4282302bd40c2aedf71a18c3aa7dec0,
   0x4198d00039f547f56b637715cefef98dcb60268ba96aa3c11be1c9a0dbe0c,
   0x104e7b41cb5c9ce8a0323ad571bbd98b6abc008dc467bc5fe161208a42a976,
   0x190d874b1f852f1a3f3d9e782134d2081ce5a7a595c3a27a49db731dd446ae,
   0xb6ca69d59318e8aa9912f15d79d63d7c027aef29fea3d44a180fb13c8fb7b,
   0x8935e4c7a57e8e87efa6f879e5ab5192e3d32f481ad90bf3e83212f9589d1,
   0x1678acd65703485c2fec951d092a7506ce61027d1297311a873faea6bf8195,
   0x126121d64b8a4dc54ca9a022109c1ef62b9c3798e6448528e506d63738b128,
   0x11eb8c4735c01d1045676fbeb2f80df4b21341d11b2427901d1f72dcb1db6f,
   0x9fb480617790f8fbdf9971ba92c6daa066a3b7671d00b62b6c739812354ce,
   0xbd412918a52942efb3e2fc6812d06f6d3e787d640625f2c1c238f0ccd67d6,
   0x1865910172abc87dfc3e66e412420abb34b2ae2765be39a7c19f6bb5629bb7,
   0xd9790465be2d0f4da1c3c65f90c6cbf635cda138a49aa05beb96bfe547077,
   0x1865910172abc87dfc3e66e5b2420abb34b2ae2765be39a7c19f6bb0629b8f,
   0x636d7978765ddd66edb67cb07759246d1dea2cb19bb9a5693b1b03fc8532a,
   0x16c018da96769e06c54c76c52f93efdcc2ed7df1674d74a1f317048f2d6d18,
   0x1a4acb96f66f309993aac65428bda3dfe883516ecee92a06f4c123119e84fa,
   0x2e2bbdb014c0a01253b2401627ee0f07fcd7689af353d7d0e878c74913506,
   0xf752b9d5aaedaf5ff2718648b728c4f1c91ac9a257c9778b03ee78ac54577,
   0xf752b9d431db8fe67914911ac5cc28eb22073a472e721559ca3b393d2abb8,
   0x1d140a4b009adb5145415a4fc485a3fe09427aa1ea858fc97ae8199cdf5bbc,
   0x1c7c1c016887fe09323e00e1db83abe246b5737188b325b6fcbc233778cb4b,
   0xea589dbf42e8954c80c49aae859cedfc34e9b983a88b986069391226abfa6,
   0x7555405b870de1a53e46d3442af36f67d4a02235040704189440d6e5e411,
   0x1cc4a80dba990e15e607d15c554bfc8c08c90e8c817aad68cd116103efdff7,
   0x149a170d58e75fdac9eb515af36620d9b6a8a2dada5a8ff0d5ef6efc8695f0],
  [0x154ab54be2a23e24cfd881d4ce02d84b49d3e8fa5f9de76f7b37b26a35226f,
   0x82bea40b938fc9ab875b57ac3e837d98eda7167cc13f43dbb5a0910dbfa2f,
   0x1d615f0b5b9ac2be77ad34ae0deaef92c709999d938e1352c06dbb72eed840,
   0x154ab54be2a23e242fd881d4ce02d84b49d3e8fa5f9de76f7b37b25235225f,
   0x1457f641d9b8960749f0679a0359d8a2ea68f1831a2f99098512aa32663f87,
   0x1457f641c5535ad2ee21460efe3bd99a786394f1d72dfade7d97063a0930ac,
   0x10f6cf4d17b44a7644cf87ab9c2747d949bf47919af92fe610e5ac89137fc1,
   0xd5a710adffbfbbcd2b03dac26b7ef3363e5d8bea78f44d11d375d07c025b8,
   0xcde14c883c1956337f7741cbdcb0d7694dc4456a3c43e82ce258e1e0eaee,
   0xd5a710acb5d99caa004005b4376b6100676312f60be39c24d049b0eb8a25e,
   0x5bc7a06e9fdb88728c627ebaf479eaa9267ca190866ab5e9357b2e3495283,
   0x8935e4c654df0c99c48ec6a2bb8d19d3e120fa05d0d8405ff1c29181c10b8,
   0x1cb1fd4dec631e5d85724e66752d71294fc54cda25b904a83e6281f6fed360,
   0x1d0a246bb6b1fd620328d6c9e24e8253d6e51df25bd234a7a712eb0a47fda,
   0x1dacbe47c5585c55601e12e3a9d4669313e300d2c0dbd9db7baeddaea6b85e,
   0x636d797913cde978ecdd4d17ba57ddf555cbf7ba390841bfbdd440d53e362,
   0x1678acd65b78b6182eb3552afa7564a520309d48c6505d995d7cf09046e0df,
   0x12acc09adadbe56821da32085efdb86694aa882e2efccffb0921c0c53403c3,
   0xc473200f6c0b9b499dc6129fa4ef8893fc394b642ed99a258fb0567984ea4,
   0x1a4acb96fc457c567e7f9d1a5b19dff06f6e26e8768ccce2f51cdd16b115f0,
   0x1b9a69d050bbef4de95b2df5ac3135c90485b7d2faf277b4aca0bba656a7da,
   0xed0dc9baefded823cebdd1ffb8d0e3e958be15b3ff1dfdc675aadcef141b7,
   0x1810c4412acc4955067e81fb81b935647cb3f0a151d13ba245cda355b6ca07,
   0x137c62dc751968efb0e5d239c1c4ebe48681eb619becbd726b30687615302c,
   0x332199da37a297ee2c227b0eda43b5b7838a5426743e1e40de8cac5498298,
   0x1cb1fd4dfc15e18305f7c8fc0a70e40b22ba76312cad7f1f0ad135e8d8638e,
   0x4a1390cd6d9a8d66b8949078bc9d16f5e0986907d7c44bd4f1c829d6ea9a6],
  [0x1914cccb436fc3cf99fdbe1bcba35440878f91886b46171abb47b9f645fbcf,
   0x147ebe4bc7baa956cc90a0f8947239d739f0c466535891595a010a4da43eea,
   0xd6a728084d56a99556d1ee35fd16d97be7f55ee381e8643e146b3fbe1c525,
   0x109def6ac7c74393c694671840a9c7982865cc7110adec4ec4f7fe30e7c0b3,
   0x3d34439a68b4992e37bc93ba648449536f6e1459a5f74f533c8f04497ade0,
   0x126a1875f3e1fc0c0e89284c65b52ba8817334ae11fbc7dc8631d0944e966,
   0xb18c81eecbd99e6456165a26303e4d3f017b635b8c5444f6867012f94cb2b,
   0x44008000eb61e0e0d38f176b87805b1f2fdcafcaa314c775af29d6a302874,
   0x1863954f8fa984b56d46b736aefabc491620c805ca52ef2cf0f92d746d1f15,
   0x199cb002473e718e46aff415c20b1441d145fc4fb1c0086898377f518f6791,
   0x10f9e16b16670c7bff0f8006c8b3a6bcc979f5b2a8c39bdd288b55d4027465,
   0xa27ec68d17ea227b863a519ad1c4622c9c0f71553334b3473ba409c142d0b,
   0x11699e61b0ae472e63ca08d02c6581bc32964db0a5188015d0978ea3da9d66,
   0x1d8d4005da70373a7fc49ecad971ab433a005c745bfa0054411869f0d3424a,
   0x16c4df2f553113efa84f6411c25990d79970ba21f7ef72686fa2e4fa3cc2e5,
   0xa2a9911b1c4fffc28697861ae97c9ea0e2b14384b8aa5cff827dc155ecca,
   0xccbfbea9e17c8d49ace7bec31cbf204e02576ba7c12115bf96cd8d1544f0a,
   0x1bfffa813218c4456fc8e58be5a322077468bfafdb21c258c839c564a64c77,
   0xaad2a46137525cff00c25c6657d2f36c3ab294c59675905e85fe95cdfa954,
   0x1dab9719b0fc4edb04eb3db98c5ae9d3ed78bb390a2d90a9ba2f25c567ebc0,
   0x1a9589a87274bcfd5e8e2b27f2433cb543c966bd95b544581aae9b40b93b9c,
   0x3514987a240208278087b1a7ed06769cae31d7596e505ab825fcefa2cd2b0,
   0xea7f9778d7d77dd87d57f48e78a14387b73cea5a4b468c70db4ed86719f0d,
   0x1b40030b1f19c012c126c488f19dc7670c98e30091a51a05be5db8945b8909,
   0x14173816ecbbadbfffdfe9095026ced9c42ad8b7a81f5412baf194bbd3d362,
   0xead41be20b5386128bd5a0cc1fd20265b938ea0ca3dff5f1d73e600bf8459,
   0x1e90c714408375ce12071147261add70f1a92d7faf46b8398e5cc181930aa2]]

/-- The certificate for the gradients in the eleventh element, in the same form. -/
def certL : List ℕ := [
  106094611, 113167113, 15477531, 127752673, 130282409, 34892501, 5173499, 131651996, 25236411,
  109844713, 63670661, 71034484, 38093593, 76765449, 20053361, 109537143, 32747558, 70353992,
  72066939, 30037913, 78175362, 92362387, 10234650, 98756087, 25824337, 36837748, 60306315]

/-! ### The rows of the Jacobian at integer points -/

/-- The integer rows of the gradients `g4`: the two mixed cubic rows are multiplied by `3`. -/
def gz4 (x y : JZ) : Fin 4 → JZ := ![y, x.cross y, y.sharp, x.cross y.sharp]

/-- The integer rows of the gradients `h4`: the two mixed cubic rows are multiplied by `3`. -/
def hz4 (x y : JZ) : Fin 4 → JZ := ![x, x.sharp, x.cross y, y.cross x.sharp]

/-- The powers of two that divide the three rows of one element. -/
def pow3 : Fin 3 → ℤ := ![2, 4, 8]

/-- The powers of two that divide the four rows of a pair. -/
def pow4 : Fin 4 → ℤ := ![4, 8, 8, 16]

/-- The values of the trace form of an octonion entry and the entries of eight test vectors. -/
def dotsO (x : OZ) : List ℤ :=
  [2 * (x.a0 + x.a1 + x.a2 + x.a3), 2 * (x.a0 + x.a1 + x.a4 + x.a5),
    2 * (x.a1 + x.a2 + x.a4 + x.a6), 2 * (x.a0 + x.a2 + x.a4 + x.a7),
    4 * x.a0, 4 * x.a1, 4 * x.a2, 4 * x.a4]

/-- The values of the trace form of a point and the test vectors. -/
def dots (x : JZ) : List ℤ :=
  2 * x.d0 :: 2 * x.d1 :: 2 * x.d2 :: (dotsO x.o0 ++ (dotsO x.o1 ++ dotsO x.o2))

/-- The numbers `0, …, 252` of the words of eleven elements. The words are ordered by first
introduction: the words of the first `m` elements and of their pairs come before the words of the
pairs that contain a later element. The unary words are the first ones. -/
def wordNum : WordIdx 11 → ℕ := Sum.elim (fun k => 3 * k.1 + k.2)
  fun k => 33 + 4 * (k.1.1.2 * (k.1.1.2 - 1) / 2 + k.1.1.1) + k.2

/-! ### The check -/

/-- The combination of the numbers in the second list with the coefficients `a / e` modulo two,
where `a` runs through the first list. The numbers are vectors over the field with two elements,
given by their binary digits. -/
def xcomb (e : ℤ) : List ℤ → List ℕ → ℕ
  | a :: l, b :: m => (a / e).natAbs % 2 * b ^^^ xcomb e l m
  | _, _ => 0

/-- All the numbers of the list are divisible by `e`. -/
def divs (e : ℤ) (l : List ℤ) : Bool := l.all fun a => a % e == 0

/-- The certificate for the unary words. -/
lemma check_one : ∀ i : Fin 11, ∀ t : Fin 3, divs (pow3 t) (dots (gz3 (zArity i) t)) ∧
    xcomb (pow3 t) (dots (gz3 (zArity i) t)) (certB i) = 2 ^ wordNum (.inl (i, t)) := by
  decide +kernel

/-- The certificate for the words of the pairs. -/
lemma check_two : ∀ (j i : Fin 11) (h : i < j) (t : Fin 4), wordNum (.inr (⟨(i, j), h⟩, t)) < 245 →
    divs (pow4 t) (dots (gz4 (zArity i) (zArity j) t)) ∧
    divs (pow4 t) (dots (hz4 (zArity i) (zArity j) t)) ∧
    xcomb (pow4 t) (dots (gz4 (zArity i) (zArity j) t)) (certB i) ^^^
      xcomb (pow4 t) (dots (hz4 (zArity i) (zArity j) t)) (certB j) =
        2 ^ wordNum (.inr (⟨(i, j), h⟩, t)) := by
  decide +kernel

/-- The certificate for the gradients in the eleventh element. -/
lemma check_last : (∀ t : Fin 3, xcomb (pow3 t) (dots (gz3 (zArity 10) t)) certL = 2 ^ (t : ℕ)) ∧
    ∀ (i : Fin 6) (t : Fin 4),
      xcomb (pow4 t) (dots (hz4 (zArity (i.castLE (by decide))) (zArity 10) t)) certL =
        2 ^ (3 + 4 * i + t : ℕ) := by decide +kernel

end AlbertPairChannels
