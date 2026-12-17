/-
Exact path/range/hash pins for the Zig and CPython contract slices the N4
memory bridge reads.  The slice hashes are `sha256sum` over the inclusive line
range `startLine..endLine`; `checks/anchors.sh` recomputes every range, file
hash, line count, a symbol needle in the range, and checks that this manifest
contains the same path, symbol label and hashes.  The Lean list is the
structural anchor check (ranges inside the file and sha256-shaped digests).
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

structure SourceSlice where
  path : String
  symbol : String
  startLine : Nat
  endLine : Nat
  sliceSha256 : String
  fileSha256 : String
  fileLines : Nat
deriving Repr, DecidableEq

def SourceSlice.anchoredB (s : SourceSlice) : Bool :=
  !s.path.isEmpty &&
    decide (s.startLine ≤ s.endLine) &&
    decide (s.endLine ≤ s.fileLines) &&
    (s.sliceSha256.length == 64) &&
    (s.fileSha256.length == 64)

def sourceSlices : List SourceSlice :=
  [ ⟨"python/src/zigolean_dom.zig", "Scratch.ensure", 199, 214,
      "2623ee9ae7fdca4a59b82069546c8210bf3dffe092efd3a8efbd06e2007caefe",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "Sink.grow", 713, 734,
      "4ca947bb3228fe606890c744607586bd92009e7815604168eee964c4fa85d19b",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "newAsciiString", 1016, 1031,
      "140344166974657d96e0d6deb24db31b8c69f291f06fdbd45b490134473f7c88",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "newUnicodeKnown", 1065, 1101,
      "be4df633a1c6f71e709766ac8385b8e1aed8811e499728e5e0ee3cbc0ac47984",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "newUnicodeFromCodes", 1114, 1145,
      "bd91ca60c9bac0b2996035743885dd312776934d75599fbcbb612dec9d859ad8",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "newDictFromRefs", 1402, 1430,
      "a9e324de80893495a759ad644a54f4267286d21b8985c7630686cbbad511b6b1",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "utf8SeqLen", 1039, 1044,
      "fa200697037289cf82ce3ea1eca1c1d2da3ab579aad424415667de85641b2323",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "utf8SeqCp", 1047, 1059,
      "29fca068906e093141d3a0d32457f1272a8fa2816977eb6c9bb1e52935a6beae",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "unicodeWidth", 1228, 1230,
      "3a072fdfe430b47a4a07659c8f31ce13785914bd94414e381e44de5a3ee7b609",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dumps.zig", "Owner/Buffer.ensure", 76, 159,
      "e0688f5ddd8836cf5ca0e01a5fd7454509b016a18e3c9c6075f0b60ca9716b24",
      "10bb34b0e96c166e87db4cad4a962250881fd5aa1cf2e417dce6afb1fef4384c", 1418⟩
  , ⟨"python/src/zigolean_dumps.zig", "copyBytes", 1061, 1087,
      "ca5693b54105c94d3a381c0f35194af1d6f4485621f7a6af0362cb81bb34d92a",
      "10bb34b0e96c166e87db4cad4a962250881fd5aa1cf2e417dce6afb1fef4384c", 1418⟩
  , ⟨"python/src/zigolean_fused_ext.zig", "validUtf8", 1463, 1485,
      "42244cab17422f7f2967552197eaaeef1b8309be1c372ec93fa961bca32cd3c6",
      "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae", 1749⟩
  , ⟨"python/src/zigolean_fused_ext.zig", "materializeInner", 1490, 1575,
      "4af80215ca452b4f6dc1e39fa174bf42cf12687ffade4d52ffa3a1982a1db18f",
      "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae", 1749⟩
  , ⟨"python/src/zigolean_fused_ext.zig", "materialize", 1577, 1588,
      "d5da3b1dabfcc516b650c737a7444355f997780f4d1dbca0d5563c6ceb85381c",
      "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae", 1749⟩
  , ⟨"python/src/zigolean_json_ext.zig", "docView", 945, 1020,
      "563fcca5f74df4debc6a521a2bc8cbcb6a632ba3710d4dc08ff6ee84f6b8b575",
      "a4531b12a0c49e0e0804ba6a618641e4f33cc0b3c89829d628b4ef36fbc0bb11", 4833⟩
  , ⟨"python/src/zigolean_json_ext.zig", "fusedLoads", 1028, 1052,
      "c0c2bc9696969b2e890bd7bfa24b4f0f94da4b7767fb5dd1105eedeac20fe2d7",
      "a4531b12a0c49e0e0804ba6a618641e4f33cc0b3c89829d628b4ef36fbc0bb11", 4833⟩
  , ⟨"python/src/zigolean_json_ext.zig", "BytesSink", 4466, 4495,
      "9c16821afc1c165d695b311ca869848c7ae6058b70133ba4b34deb31493116f3",
      "a4531b12a0c49e0e0804ba6a618641e4f33cc0b3c89829d628b4ef36fbc0bb11", 4833⟩
  , ⟨"Zjson/CPython/Api.lean", "unicodeNew", 778, 793,
      "64c836c31068a272a737df660928963b183cf11f3273e61f08ad90e2e6ab6361",
      "9cedf5aee9a7af460046320983956691d2c6a63fcc0fe7683d44e14366914bc2", 2496⟩
  , ⟨"Zjson/CPython/Api.lean", "dictNewPresized", 795, 807,
      "f7eb60c31e08a1ed90ebb0d7c705c363fe018b7efc50919095e01da752f3c56f",
      "9cedf5aee9a7af460046320983956691d2c6a63fcc0fe7683d44e14366914bc2", 2496⟩
  , ⟨"Zjson/CPython/Api.lean", "dictSetItemKnownHash", 809, 827,
      "03c170832e7e463f2b79a15d445ab261bffc278dd517078011da4184cd3471fd",
      "9cedf5aee9a7af460046320983956691d2c6a63fcc0fe7683d44e14366914bc2", 2496⟩
  , ⟨"Zjson/CPython/Api.lean", "objectHash", 829, 843,
      "edde3b9c7f7cb3de45488030ed4d76bf53d5c1a4ddd8f6fd3a833c71b8956150",
      "9cedf5aee9a7af460046320983956691d2c6a63fcc0fe7683d44e14366914bc2", 2496⟩
  , ⟨"Zjson/CPython/Api.lean", "bytesAsString", 1033, 1045,
      "4e6e72a3fcb8a802ebca53b113a5cc09e5943315a63703a69da9b8efa272ec10",
      "9cedf5aee9a7af460046320983956691d2c6a63fcc0fe7683d44e14366914bc2", 2496⟩
  , ⟨"Zjson/CPython/Api.lean", "bytesAsStringAndSize", 1047, 1063,
      "6618b34deae6811f3ed1f9332c1288416a0b16c3755315cf6f8a5e1cb035ebbb",
      "9cedf5aee9a7af460046320983956691d2c6a63fcc0fe7683d44e14366914bc2", 2496⟩
  , ⟨"Zjson/CPython/Api.lean", "byteArrayAsString", 1080, 1094,
      "97caf2e948df08e6f99d93b947cb27e09a6e42f634f780e668829a672a62ae7a",
      "9cedf5aee9a7af460046320983956691d2c6a63fcc0fe7683d44e14366914bc2", 2496⟩
  , ⟨"Zjson/CPython/Api.lean", "byteArraySize", 1104, 1118,
      "8e2d5be0a09a758065b0c04c52bef29479fe030a0e1e8dbcabd71eb980c6322c",
      "9cedf5aee9a7af460046320983956691d2c6a63fcc0fe7683d44e14366914bc2", 2496⟩
  , ⟨"Zjson/CPython/Api.lean", "unicodeAsUTF8AndSize", 1128, 1143,
      "65c3eb421411c9aaa08dcbb1540b0eebcf6caa17017f09ad079d2fcc8b96cd96",
      "9cedf5aee9a7af460046320983956691d2c6a63fcc0fe7683d44e14366914bc2", 2496⟩
  , ⟨"Zjson/CPython/Api.lean", "objectGetBuffer", 1145, 1171,
      "5d9bd32bfcb72e4cfb21e3f7c14c3134264c58e09d742d6766219f041aeab7e4",
      "9cedf5aee9a7af460046320983956691d2c6a63fcc0fe7683d44e14366914bc2", 2496⟩
  , ⟨"Zjson/CPython/Api.lean", "bufferRelease", 1195, 1211,
      "834112e66ba7308b0c77e7b54902e88cce6eb0c8901d4b4a71d2a52095129252",
      "9cedf5aee9a7af460046320983956691d2c6a63fcc0fe7683d44e14366914bc2", 2496⟩
  , ⟨"Zjson/CPython/Api.lean", "bytesResize", 1272, 1294,
      "657b3d5dc96c08fdbed8890286d48c3d35e9ddc96191b4c35fe63de92c8f5020",
      "9cedf5aee9a7af460046320983956691d2c6a63fcc0fe7683d44e14366914bc2", 2496⟩
  , ⟨"Zjson/CPython/Layout.lean", "PyUnicodeLayout", 99, 124,
      "ad148d79c7de26133454ba6cbf425500a924bf005816be29447a1c57b13ce855",
      "57e5616fb7be388f6c8be4f54d71f65f185628193037d0777d2d546aef8d88c9", 254⟩
  , ⟨"Zjson/CPython/Layout.lean", "StrKind.ofMaxChar", 126, 131,
      "92da2fa1c6d509772a8ff9d342e5b210cbbf0d7f69035837a4c4bd119daf1f9b",
      "57e5616fb7be388f6c8be4f54d71f65f185628193037d0777d2d546aef8d88c9", 254⟩
  , ⟨"Zjson/CPython/Private.lean", "PrivateBytesPre", 271, 310,
      "a89e83d5945ab2e13481d3ebb5c6a247001eee5f6acc4fa05c19e8025619c43c",
      "c397b1c214f3d770e9563828a7550167f6368e8f12be2806cf9d272c17a19dc1", 805⟩
  , ⟨"Zjson/CPython/Private.lean", "knownHash_pre_of_model", 462, 511,
      "43364fecb3b12fba7d8b297ced7aa66dda2b8584b12c5c4db26eb87249382432",
      "c397b1c214f3d770e9563828a7550167f6368e8f12be2806cf9d272c17a19dc1", 805⟩
  , ⟨"Zjson/CPython/Private.lean", "PyHashT/hashScalar", 515, 536,
      "f90382cf462a116a0ee325835c2b11e1cef5faf3e1f123066971507f817fc22f",
      "c397b1c214f3d770e9563828a7550167f6368e8f12be2806cf9d272c17a19dc1", 805⟩
  , ⟨"python/src/zigolean_dom.zig", "retainCached", 92, 96,
      "7f5f0d28aac478b02387988327275f705ec2167f7ef72cf981527b01cc856876",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "newNone", 970, 973,
      "45716c2bb02d5f5ccb3ab8df5ff55c79ad3e92a2670dd3c84b6c4f7a4fa61e5d",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "newTrue", 975, 978,
      "ccf3bdbeaa9bc33321a6346080a10e1eb1fa8ad0ae396948cc937e3b8aa189dd",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "newFalse", 980, 983,
      "0e0ff718d6899df84bea8f6071431292b09b0fa1c6d1f284e95c20e9765fa3c2",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "newUnsigned", 985, 987,
      "cf442ee3f48de501d4276e493defb0204d04ba607494102699a8c114ca2aba46",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "newSigned", 989, 991,
      "0cd6ff248ee0d2c9984fdd8b9973653ba0e99d3dc6f8208cd48ab7b807fdf0ff",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "newFloat", 993, 995,
      "7fa087add40e3b31f97768a4e465d24398cd4aab404b78908cb9cc2e70b4573f",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "newUtf8String", 1033, 1035,
      "de2421cd714e9f46658e1d698210416c1e8d99cf54e070ee02611e90883441c0",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "newEmptyList", 1106, 1108,
      "0832ce771669312fd5dc34436663f89912df9d82f5c79dbb076ee7b49daafa22",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "newEmptyDict", 1110, 1112,
      "900b7e53d8059618929e8f31b133eaf419126289e217681fc98df7fc2ffc1593",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "utf8Step", 1153, 1157,
      "6ba21931aa21cf2bc3bf50b05fca7130decc1f692dd65c1ec3025b4451f2aeb7",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_json_ext.zig", "deinit", 929, 931,
      "31c3e160c0ba17ff127d826b00a0888890a4c1793c696290d0f7910392ad0fb0",
      "a4531b12a0c49e0e0804ba6a618641e4f33cc0b3c89829d628b4ef36fbc0bb11", 4833⟩
  , ⟨"python/src/zigolean_dom.zig", "utf8StepStrict", 1162, 1200,
      "87f03a4cdf9b346253691a3e8ccc0ac6b405e65120bde22ef69f8a47ca274997",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "scanUtf8Body", 1210, 1222,
      "7adf0c99b428051a66bf37f016715b44d85d2445bdd9825f7b510ca84e2339ee",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "newListFromRefs", 1383, 1397,
      "69a389ef4a0a995d3189f82e41a13bb89c42bcd8d9e41ec63a5a8ad205fea7cf",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "release", 1370, 1374,
      "208552e616ade5aaebc6cc5bd75b21d7db1d635dcc80fcc637dc72a7c9ede53c",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "releaseRange", 1632, 1640,
      "3799a5f7fb7bf5a943f958883a7c9dce4ca97c673a77c6edf3eeaab4d2cf100d",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "finishValue", 1794, 1804,
      "0f0f19a3415659f3ed0e737bd32b951fd5a451e83427a87dfa72e73ef3d1776a",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "objectHashCached", 1808, 1812,
      "a3554abeb86835392fedc16094c9578bc8e028286147fb24b6d0128a20e26e22",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "max_frames", 109, 109,
      "3f84e01f2f2edcd0ee1e24fd9f7422d616766647f33132a7ef9a841a7b30cdb0",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "FusedFrame", 1448, 1452,
      "02722c92f495ba58431a4e91567784659d81c3d6e1f35e57b80b176582023b47",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "key_cache_slots", 1467, 1467,
      "ff6d689867a626009fa7972f743295f2beed2875c9c4651b69f871d4e6137539",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "key_cache_min_document", 1475, 1475,
      "f1e27125d0f8822584706711611318fe9d04510fda83f46de015cb43ca39518d",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "KeyCache", 1490, 1497,
      "4d69c8473b086efbca832d44aaa7f8288660d348cdbee25279d6dec53844e26b",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "init", 1528, 1533,
      "ba62dbb47a1f3d621d7be555cfd9f56cdf61ce06f847ae423f4ef2c52bc4bb69",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "cacheUsable", 1626, 1630,
      "58bae2ba0f3dea9ad00e22eea744e37f7b28a3b6013230ea976e36ad3ac37bcd",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "begin", 1738, 1746,
      "d4656ef15cd8ff48c329df00d64186c71eae25a672bdb7122099f056e93b5c5a",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "beginArray", 1748, 1750,
      "c798747e3cadc507eafb9f9aa6c0ae28c994f63bce840b78dc98322fd3fc9ecc",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
  , ⟨"python/src/zigolean_dom.zig", "buildList", 1756, 1758,
      "233d4cd14be284b8958a136221bb530646ffcc48048b8fe90fc8c5e7dd31b8c3",
      "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
   , ⟨"python/src/zigolean_dom.zig", "buildDict", 1760, 1762,
       "10c644e1f29f6d7a77f75b03660fe42f7a7099d3e38be9dc5a67a6c14947738f",
       "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
   , ⟨"python/src/zigolean_dom.zig", "key_cache_max_load", 1468, 1468,
       "574a7e095222b33644a2c2e86b7c6c05c0fec01e22861f02c8219454c9bee5b2",
       "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩
   , ⟨"python/src/zigolean_dom.zig", "KeyEntry", 1482, 1488,
       "332b1aec4ea8b19fc31cf2e3f3ed150d67d4e57eacad09275b89c9f43cb97d9f",
       "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78", 1812⟩ ]

theorem sourceSlices_anchored :
    sourceSlices.all (fun s => s.anchoredB) = true := by decide

theorem sourceSlices_nonempty : sourceSlices.length = 66 := by decide


end Zjson.MemoryBridge
