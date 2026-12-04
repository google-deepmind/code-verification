/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.KeygenXeddsaSignBase -- proof-setup: allow-public-import
import ProofLib
import VerifiedLibraries.MuslRust
import VerifiedLibraries.Mallocng
import VerifiedLibraries.RustStd
import LibsignalBinary.Specifications.CryptoGames.Hash.Sha512
import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
import LibsignalBinary.Specifications.CryptoGames.XEdDSA
import LibsignalBinary.Specifications.SignalPqxdh.Model
import LibsignalBinary.Specifications.LibsignalE2E.PqxdhModelLink
import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Math
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge
import LibsignalBinary.Proofs.Crypto.Sha2.Sha512RoundDefs
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Crypto.Sha2.Compress512
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.Edwards
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath
import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarAdd
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarMul
import LibsignalBinary.Proofs.Crypto.Curve25519.Top
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto
import LibsignalBinary.Proofs.Protocol.CoreVerify1
import LibsignalBinary.Proofs.Protocol.CoreVerify2a
import LibsignalBinary.Proofs.Protocol.CoreVerify2b
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.KeygenCryptoDefs
import LibsignalBinary.Proofs.Cli.KeygenScalarFromHash

/-!
# XEdDSA Signing Second Half (`KeygenXeddsaSignHash2`)

Proves `XeddsaHash2Spec` for `+0x028c .. ret` of `xeddsaSignMultipartAtom`:
`R = [r]B`, `R_bytes = R.compress()`, streaming `Sha512(R ‖ A ‖ msg)` (`msg.length ≤ 63` and
`64 ≤ msg.length` with `nb = 0` / `1 ≤ nb`) finalized via `Scalar::from_hash::<Sha512>`
to `h`, `s = (h * a) + r`, `bfxil` bit-7 `sign_bit` packing, `64`-byte
`Box<[u8]>` allocation under `DeserHeap0` (`OOM` branch dead), `StaticSecret::drop`, and epilogue
`ret`, matching `CryptoGames.XEdDSA.realXeddsaSignVec` bit-for-bit.

Factors the control-flow join points into three private continuations:
1. `xeddsa_pack_epilogue_3f4_ok` (`+0x03f4 → ret`): packs `R ‖ s`, calls `__rust_no_alloc_shim`
   and `__rust_alloc(64, 1)` under `DeserHeap0` (dead OOM branch), packs `bfxil` sign bit into
   byte 63, writes `Ok((ptr, 64))` to `x19`, zeroizes clamped `sk` via `StaticSecret::drop`,
   and runs the epilogue `ret`;
2. `xeddsa_finalize_378_ok` (`+0x0378 → +0x03f4`): copies the 208-byte `Sha512` state to
   `sp + 0x380`, calls `Scalar::from_hash`, `<Scalar as Mul>::mul`, and `<Scalar as Add>::add`,
   and enters `xeddsa_pack_epilogue_3f4_ok`;
3. `xeddsa_hash2_tail_364_ok` (`+0x0364 → +0x0378`): joins the `nb = 0` and `1 ≤ nb` paths of
   `64 ≤ msg.length`, copies the tail remainder via `memcpy`, and enters `xeddsa_finalize_378_ok`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.KeygenXeddsaSignHash2

open Arm64 (USER_VA_LIMIT leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk CalleeSavedPreserved Dfrac Entails GName MachineRegs Reaches SepProp SepPersistent
  StackBelow emp ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn sepConj_assoc sepExists
  ptsTo_append ptsToUninit_add ptsTo_va_bound
  sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right
  sepExists_intro pure_sepConj_intro_left pers_dup
)
open Carbon.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Common (
  clampScalarBytes edAdd edBasepoint edOrderL edSmul edZero encodeEd leBytesToNat natToLeBytes
)
open VerifiedLibraries.MuslRust (
  MuslAllocVmaDepsIfaceAt memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16
  memcpyUninitSpec_frameX30 memcpy_uninit_sym_ok
)
open VerifiedLibraries.Mallocng (MallocngBlock MallocngPlacement mkMallocngIfaceGib2)
open VerifiedLibraries.RustStd (
  rustAllocSym rustNoAllocShimSym rustNoAllocShimSpec
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
)
open CryptoGames.HMAC (toBEBytes)
open CryptoGames.SHA512 (sha512CompressState)
open CryptoGames.LibsignalSession (PrivateKey)
open CryptoGames.XEdDSA (
  realXeddsaPrimsBase realXeddsaPrims realXeddsaSign realXeddsaSignVec
  u8Vec sha512StateOf sha512StateBytesBE
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Math (chunks128_eq_map_range)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges (
  clampScalarBytes_map_ofBitVec_eq_signalPqxdh
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  edExtToAffine_edExtZero edOnCurve_edBasepoint edOnCurve_edSmul edZero_edAdd
)
open LibsignalBinary.Proofs.Crypto.Sha2.Sha512RoundDefs (rev64_eq_beU64_leBytes64)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge (
  ofU8_toU8 toU8_length
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Crypto.Aes.Base (getauxvalHwcapSym)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (hwcapCalleeSpec)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (
  compress512Sym Compress512Ctx Sha512HwStorageInv sha512StateBytes sha512StateAt
  compress512Spec compress512Spec_frameX16 compress512Spec_frameX30 compress512_sym_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes length_ed51Bytes Ed51Valid edwardsCompressSpec edwardsCompressSpec_frameX16
  edwardsCompressSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  ed25519BasepointTableSym ed25519BasepointTableInnerSym
  edwardsScalarMulBasepointTableSpec edwardsScalarMulBasepointTableSpec_frameX16
  edwardsScalarMulBasepointTableSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (EdwardsLoadedCtx EdwardsTablesSubCtx)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (clampScalarBytes_props)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (
  x25519Drop32CallSpec x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarAdd (
  scalarAddSpec scalarAddSpec_frameX16 scalarAddSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarMul (
  scalarMulSpec scalarMulSpec_frameX16 scalarMulSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (
  Curve25519LoadedCtx curve25519_holds curve25519LoadedCtx_edwards edOrderL_lt_two_pow_255
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (PrivateKeyAt RustBoxSliceOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (chunks128)
open LibsignalBinary.Proofs.Protocol.CoreVerify1 (readSlice_16 readSlice_pair32 leBytes128_pair32)
open LibsignalBinary.Proofs.Protocol.CoreVerify2a (
  sha512IV sha512BitLen128BE sha512PadBytes sha512DigestBytes sha512FinalizeState
  sha512StateBytes_length sha512DigestBytes_length leBytesToNat_natToLeBytes_mod_edOrderL
  chunks128_zero chunks128_one chunks128_append sha512Streaming_eq_sha512DigestBytes
  sha512Stream0_ge64_eq bv_lsr7_eq bv_and_mod128_eq bv_and_align128_eq
)
open LibsignalBinary.Proofs.Protocol.CoreVerify2b (
  reaches_eq_frame uninit_split_at uninit_split_to intro_cur_regs
)
open scoped LibsignalBinary.Proofs.Protocol.CoreVerify2b
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  toBEBytes_8_length leBytes64_rev64_eq_toBEBytes_8
  reaches_bupd_frame ptsTo_demote_eq ptsTo_merge_at
  reaches_materialize_frame Simd8Eq simd_ch csp_of_keep
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserPoolCtx)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
  rust_alloc_deserHeap0_sym_ok
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.KeygenCryptoDefs (
  xeddsaSignMultipartAtom KeygenCryptoPlacement KeygenCryptoPrimaryCtx KeygenCryptoLoadedCtx
  Sha512HasherAt scalarFromSha512State scalarFromHashSha512Spec
  scalarFromHashSha512Spec_frameX16 scalarFromHashSha512Spec_frameX30
  xeddsaSignMultipartSpec
)
open LibsignalBinary.Proofs.Cli.KeygenScalarFromHash (scalar_from_hash_sha512_atom_ok)
open LibsignalBinary.Proofs.Cli.KeygenXeddsaSignBase (
  xeddsaMidOff xeddsaPrefixBytes xeddsaSavedIvBytes xeddsaScalarA xeddsaCapA xeddsaNonceR
  XeddsaMidRegs xeddsaSaveArea xeddsaMidStack XeddsaHash2Spec
)

attribute [local irreducible] edSmul sha512CompressState

private theorem compress512_sha512StateBytes_length (st : List.Vector (BitVec 64) 8) :
    (sha512StateBytes st).length = 64 := by
  rcases st with ⟨l, hl⟩
  rcases l with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; simp at hl; done)
  rfl

attribute [local simp]
  compress512_sha512StateBytes_length
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  compress512Spec_frameX16 compress512Spec_frameX30
  edwardsScalarMulBasepointTableSpec_frameX16 edwardsScalarMulBasepointTableSpec_frameX30
  edwardsCompressSpec_frameX16 edwardsCompressSpec_frameX30
  scalarFromHashSha512Spec_frameX16 scalarFromHashSha512Spec_frameX30
  scalarMulSpec_frameX16 scalarMulSpec_frameX30
  scalarAddSpec_frameX16 scalarAddSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30

/-! ## 1. Pure XEdDSA Algebra, Bitwise, & Context Helpers -/

private theorem encodeEd_len (P : VerifiedLibraries.Common.EdPoint) : (encodeEd P).length = 32 := by
  unfold encodeEd; simp [natToLeBytes]

private theorem xeddsaCapA_length (sk : PrivateKey) : (xeddsaCapA sk).length = 32 :=
  encodeEd_len _

private theorem xeddsaScalarA_length (sk : PrivateKey) : (xeddsaScalarA sk).length = 32 := by
  unfold xeddsaScalarA; simp [natToLeBytes]

private theorem xeddsaNonceR_length (sk : PrivateKey) (msg tape : List (BitVec 8)) :
    (xeddsaNonceR sk msg tape).length = 32 := by
  unfold xeddsaNonceR; simp [natToLeBytes]

private theorem natToLeBytes_mod_edOrderL_lt (n : Nat) :
    leBytesToNat (natToLeBytes 32 (n % edOrderL)) < edOrderL := by
  rw [(leBytesToNat_natToLeBytes_mod_edOrderL n).1]
  exact Nat.mod_lt _ (by decide)

private theorem leBytesToNat_xeddsaScalarA_lt (sk : PrivateKey) :
    leBytesToNat (xeddsaScalarA sk) < edOrderL :=
  natToLeBytes_mod_edOrderL_lt _

private theorem leBytesToNat_xeddsaNonceR_lt (sk : PrivateKey) (msg tape : List (BitVec 8)) :
    leBytesToNat (xeddsaNonceR sk msg tape) < edOrderL :=
  natToLeBytes_mod_edOrderL_lt _

private theorem chunks128_spec_eq {n : Nat} {bs : List (BitVec 8)} (h : bs.length = 128 * n) :
    CryptoVerification.E2E.chunks128 bs = chunks128 n bs := by
  rw [chunks128_eq_map_range, h, show (128 * n) / 128 = n by omega]
  rfl

private theorem u8Vec_map_ofBitVec {n : Nat} {bs : List (BitVec 8)} (h : bs.length = n) :
    (u8Vec n (bs.map UInt8.ofBitVec)).toList = bs := by
  unfold u8Vec
  change List.take n ((bs.map UInt8.ofBitVec).map UInt8.toBitVec ++ List.replicate n 0#8) = bs
  have hmap : (bs.map UInt8.ofBitVec).map UInt8.toBitVec = bs := by
    rw [List.map_map]
    clear h
    induction bs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, Function.comp, ih]
  rw [hmap, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem edSmul_zero_any (P : VerifiedLibraries.Common.EdPoint) :
    edSmul 0 P = edZero := by
  have hloop : ∀ (k : Nat) (Q acc : VerifiedLibraries.Common.EdExtPoint),
      VerifiedLibraries.Common.edExtSmulLoop k 0 Q acc = acc := by
    intro k Q acc
    cases k with
    | zero => rfl
    | succ k' => rfl
  unfold edSmul
  rw [hloop, edExtToAffine_edExtZero]

private theorem rev64_involutive_local (w : BitVec 64) : Arm64.rev64 (Arm64.rev64 w) = w := by
  unfold Arm64.rev64
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

private theorem beWord64_toBEBytes8_local (w : BitVec 64) :
    CryptoGames.XEdDSA.beWord 64 (toBEBytes 8 w) 0 = w := by
  rw [← leBytes64_rev64_eq_toBEBytes_8]
  have hlen : (Arm64.leBytes64 (Arm64.rev64 w)).length = 8 := rfl
  unfold CryptoGames.XEdDSA.beWord
  simp only [Nat.zero_mul, List.drop_zero, show (64 : Nat) / 8 = 8 from rfl,
    List.take_of_length_le (by omega : (Arm64.leBytes64 (Arm64.rev64 w)).length ≤ 8)]
  change CryptoGames.SHA512.beU64OfBytes (Arm64.leBytes64 (Arm64.rev64 w)) = w
  rw [← rev64_eq_beU64_leBytes64, rev64_involutive_local]

private theorem sha512StateOf_sha512StateBytesBE_local (st : List.Vector (BitVec 64) 8) :
    sha512StateOf (sha512StateBytesBE st) = st := by
  rcases st with ⟨l, hl⟩
  rcases l with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; simp at hl; done)
  apply Subtype.ext
  change List.ofFn (fun i : Fin 8 => CryptoGames.XEdDSA.beWord 64
    ((sha512StateBytesBE ⟨[w0, w1, w2, w3, w4, w5, w6, w7], hl⟩).map UInt8.toBitVec) i.val) =
    [w0, w1, w2, w3, w4, w5, w6, w7]
  have hbytes : (sha512StateBytesBE ⟨[w0, w1, w2, w3, w4, w5, w6, w7], hl⟩).map UInt8.toBitVec =
      toBEBytes 8 w0 ++ toBEBytes 8 w1 ++ toBEBytes 8 w2 ++ toBEBytes 8 w3 ++
      toBEBytes 8 w4 ++ toBEBytes 8 w5 ++ toBEBytes 8 w6 ++ toBEBytes 8 w7 := by
    unfold sha512StateBytesBE
    have hinv : ∀ xs : List (BitVec 8), (xs.map UInt8.ofBitVec).map UInt8.toBitVec = xs := fun xs => by
      rw [List.map_map]
      induction xs with
      | nil => rfl
      | cons x rest ih => simp [Function.comp, ih]
    rw [hinv]
    change [w0, w1, w2, w3, w4, w5, w6, w7].flatMap (toBEBytes 8) = _
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [hbytes]
  have hl8 : ∀ w : BitVec 64, (toBEBytes 8 w).length = 8 := toBEBytes_8_length
  have hw (k : Nat) (wk : BitVec 64) (pref suf : List (BitVec 8))
      (hp : pref.length = 8 * k) (hwk : (toBEBytes 8 wk).length = 8) :
      CryptoGames.XEdDSA.beWord 64 (pref ++ toBEBytes 8 wk ++ suf) k = wk := by
    have heq : ((pref ++ toBEBytes 8 wk ++ suf).drop (k * (64 / 8))).take (64 / 8) =
        toBEBytes 8 wk := by
      have hk : k * (64 / 8) = pref.length := by omega
      rw [hk, List.append_assoc, List.drop_left, List.take_left' hwk]
    have hbw := beWord64_toBEBytes8_local wk
    unfold CryptoGames.XEdDSA.beWord at hbw ⊢
    rw [heq]
    rw [Nat.zero_mul, List.drop_zero, show (64 : Nat) / 8 = 8 by decide,
        List.take_of_length_le (by omega : (toBEBytes 8 wk).length ≤ 8)] at hbw
    exact hbw
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
  refine congrArg₂ List.cons (hw 0 w0 [] _ rfl (hl8 w0)) ?_
  refine congrArg₂ List.cons (hw 1 w1 (toBEBytes 8 w0) _ (by simp [hl8]) (hl8 w1)) ?_
  refine congrArg₂ List.cons
    (hw 2 w2 (toBEBytes 8 w0 ++ toBEBytes 8 w1) _ (by simp [hl8]) (hl8 w2)) ?_
  refine congrArg₂ List.cons
    (hw 3 w3 (toBEBytes 8 w0 ++ toBEBytes 8 w1 ++ toBEBytes 8 w2) _ (by simp [hl8]) (hl8 w3)) ?_
  refine congrArg₂ List.cons
    (hw 4 w4 (toBEBytes 8 w0 ++ toBEBytes 8 w1 ++ toBEBytes 8 w2 ++ toBEBytes 8 w3) _
      (by simp [hl8]) (hl8 w4)) ?_
  refine congrArg₂ List.cons
    (hw 5 w5 (toBEBytes 8 w0 ++ toBEBytes 8 w1 ++ toBEBytes 8 w2 ++ toBEBytes 8 w3 ++
      toBEBytes 8 w4) _ (by simp [hl8]) (hl8 w5)) ?_
  refine congrArg₂ List.cons
    (hw 6 w6 (toBEBytes 8 w0 ++ toBEBytes 8 w1 ++ toBEBytes 8 w2 ++ toBEBytes 8 w3 ++
      toBEBytes 8 w4 ++ toBEBytes 8 w5) _ (by simp [hl8]) (hl8 w6)) ?_
  refine congrArg₂ List.cons
    (hw 7 w7 (toBEBytes 8 w0 ++ toBEBytes 8 w1 ++ toBEBytes 8 w2 ++ toBEBytes 8 w3 ++
      toBEBytes 8 w4 ++ toBEBytes 8 w5 ++ toBEBytes 8 w6) [] (by simp [hl8]) (hl8 w7)) rfl

private theorem sha512StateBytesBE_length_local (st : List.Vector (BitVec 64) 8) :
    (sha512StateBytesBE st).length = 64 := by
  rcases st with ⟨l, hl⟩
  rcases l with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; simp at hl; done)
  simp [sha512StateBytesBE, toBEBytes_8_length]

private theorem sha512Pad_realXeddsa_eq {data : List (BitVec 8)} (hbit : 8 * data.length < 2 ^ 64) :
    SignalPqxdh.sha512Pad (data.map UInt8.ofBitVec) = (sha512PadBytes data).map UInt8.ofBitVec := by
  unfold SignalPqxdh.sha512Pad sha512PadBytes
  rw [List.length_map]
  have hrep : ∀ n, List.replicate n (0 : UInt8) = (List.replicate n 0#8).map UInt8.ofBitVec :=
    fun n => by simp
  have hlen128 : SignalPqxdh.encodeBitLen128BE data.length =
      (sha512BitLen128BE data.length).map UInt8.ofBitVec := by
    unfold SignalPqxdh.encodeBitLen128BE sha512BitLen128BE
    rw [Nat.div_eq_of_lt hbit]
    have hz8 : (toBEBytes 8 0#64).map UInt8.ofBitVec = List.replicate 8 (0 : UInt8) := rfl
    have hlo : SignalPqxdh.encodeBitLen64BE data.length =
        (toBEBytes 8 (BitVec.ofNat 64 (8 * data.length))).map UInt8.ofBitVec := by
      unfold SignalPqxdh.encodeBitLen64BE
      rcases h : (data.length.toUInt64 * 8) with ⟨w⟩
      have hw : w = BitVec.ofNat 64 (8 * data.length) := by
        have hu := (congrArg UInt64.toBitVec h).symm
        rw [UInt64.toBitVec_mul] at hu
        change w = BitVec.ofNat 64 data.length * BitVec.ofNat 64 8 at hu
        rwa [← BitVec.ofNat_mul, Nat.mul_comm] at hu
      subst hw
      have hsh (v : BitVec 64) (sv : BitVec 64) (s : Nat) (hsv : sv.toNat = s) (hs : s + 8 ≤ 64) :
          UInt8.ofBitVec ((v >>> sv &&& 0xFF#64).setWidth 8) =
            UInt8.ofBitVec (v.extractLsb' s 8) := by
        apply congrArg UInt8.ofBitVec
        ext i hi
        have hff : (255#8)[i] = true := by revert i hi; decide
        simp [hsv, show s + i < 64 by omega, hff]
      change [UInt8.ofBitVec ((_ >>> 56#64 &&& 0xFF#64).setWidth 8),
              UInt8.ofBitVec ((_ >>> 48#64 &&& 0xFF#64).setWidth 8),
              UInt8.ofBitVec ((_ >>> 40#64 &&& 0xFF#64).setWidth 8),
              UInt8.ofBitVec ((_ >>> 32#64 &&& 0xFF#64).setWidth 8),
              UInt8.ofBitVec ((_ >>> 24#64 &&& 0xFF#64).setWidth 8),
              UInt8.ofBitVec ((_ >>> 16#64 &&& 0xFF#64).setWidth 8),
              UInt8.ofBitVec ((_ >>>  8#64 &&& 0xFF#64).setWidth 8),
              UInt8.ofBitVec ((_           &&& 0xFF#64).setWidth 8)] =
        [_, _, _, _, _, _, _, _]
      rw [hsh _ 56#64 56 rfl (by decide), hsh _ 48#64 48 rfl (by decide),
          hsh _ 40#64 40 rfl (by decide), hsh _ 32#64 32 rfl (by decide),
          hsh _ 24#64 24 rfl (by decide), hsh _ 16#64 16 rfl (by decide),
          hsh _  8#64  8 rfl (by decide),
          show (BitVec.ofNat 64 (8 * data.length) &&& 0xFF#64).setWidth 8 =
            (BitVec.ofNat 64 (8 * data.length) >>> 0#64 &&& 0xFF#64).setWidth 8 by simp,
          hsh _  0#64  0 rfl (by decide)]
      rfl
    rw [List.map_append, hz8, hlo]
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [hrep, hlen128]; rfl

private theorem sha512Ref_realXeddsa_eq {data : List (BitVec 8)} (hbit : 8 * data.length < 2 ^ 64) :
    SignalPqxdh.sha512Ref realXeddsaPrimsBase (data.map UInt8.ofBitVec) =
      (sha512DigestBytes data).map UInt8.ofBitVec := by
  unfold SignalPqxdh.sha512Ref sha512DigestBytes
  have hinit : SignalPqxdh.sha512InitState = sha512StateBytesBE sha512IV := by decide
  rw [sha512Pad_realXeddsa_eq hbit, hinit]
  set pad := sha512PadBytes data
  have hchunks : SignalPqxdh.chunkBlocks 128 (pad.map UInt8.ofBitVec) =
      (chunks128 (pad.length / 128) pad).map (List.map UInt8.ofBitVec) := by
    unfold SignalPqxdh.chunkBlocks chunks128
    rw [List.length_map, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp [List.map_drop, List.map_take, Nat.mul_comm]
  dsimp only
  rw [hchunks]
  have hfit64 : ∀ bs : List UInt8, bs.length = 64 → SignalPqxdh.fitBytesRef 64 bs = bs := by
    intro bs hbs; unfold SignalPqxdh.fitBytesRef; simp [hbs]
  have hfold : ∀ (blks : List (List (BitVec 8))) (st : List.Vector (BitVec 64) 8),
      (blks.map (List.map UInt8.ofBitVec)).foldl (SignalPqxdh.sha512Step realXeddsaPrimsBase)
        (sha512StateBytesBE st) =
      sha512StateBytesBE (blks.foldl sha512CompressState st) := by
    intro blks
    induction blks with
    | nil => intro st; rfl
    | cons b bs ih =>
      intro st
      simp only [List.map_cons, List.foldl_cons]
      have hstep : SignalPqxdh.sha512Step realXeddsaPrimsBase (sha512StateBytesBE st)
          (b.map UInt8.ofBitVec) = sha512StateBytesBE (sha512CompressState st b) := by
        unfold SignalPqxdh.sha512Step
        rw [hfit64 _ (sha512StateBytesBE_length_local st)]
        change SignalPqxdh.fitBytesRef 64
          (sha512StateBytesBE (sha512CompressState (sha512StateOf (sha512StateBytesBE st))
            ((b.map UInt8.ofBitVec).map UInt8.toBitVec))) = _
        have hinv : (b.map UInt8.ofBitVec).map UInt8.toBitVec = b := by
          rw [List.map_map]
          induction b with
          | nil => rfl
          | cons x rest ihr => simp [Function.comp, ihr]
        rw [sha512StateOf_sha512StateBytesBE_local, hinv,
            hfit64 _ (sha512StateBytesBE_length_local _)]
      rw [hstep, ih]
  rw [hfold, hfit64 _ (sha512StateBytesBE_length_local _)]
  rfl

private theorem realXeddsaSignVec_toList_eq (sk : PrivateKey) (msg tape : List (BitVec 8))
    (hmsg_bit : 8 * (128 + msg.length) < 2 ^ 64) :
    let randVec : List.Vector (BitVec 8) 64 := ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩
    let capA := xeddsaCapA sk
    let r := xeddsaNonceR sk msg tape
    let capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
    let h := natToLeBytes 32 (leBytesToNat (sha512DigestBytes (capR ++ capA ++ msg)) % edOrderL)
    let ha := natToLeBytes 32 ((leBytesToNat h * leBytesToNat (xeddsaScalarA sk)) % edOrderL)
    let s := natToLeBytes 32 ((leBytesToNat ha + leBytesToNat r) % edOrderL)
    capR ++ s.take 31 ++ [(s.getD 31 0#8 &&& 0x7f#8) ||| (capA.getD 31 0#8 &&& 0x80#8)] =
      (realXeddsaSignVec sk.bytes msg randVec).toList := by
  dsimp only
  set rand64 := (coinsDraw tape 64).1
  have hrand64 : rand64.length = 64 := coinsDraw_fst_length tape 64
  set clSk := clampScalarBytes sk.bytes.toList
  have hclSk : clSk.length = 32 := (clampScalarBytes_props sk.bytes.toList_length).1
  set a := xeddsaScalarA sk
  set capA := xeddsaCapA sk
  set r := xeddsaNonceR sk msg tape
  set capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
  set h := natToLeBytes 32 (leBytesToNat (sha512DigestBytes (capR ++ capA ++ msg)) % edOrderL)
  set ha := natToLeBytes 32 ((leBytesToNat h * leBytesToNat a) % edOrderL)
  set s := natToLeBytes 32 ((leBytesToNat ha + leBytesToNat r) % edOrderL)
  have hsig_len :
      (capR ++ s.take 31 ++ [(s.getD 31 0#8 &&& 0x7f#8) ||| (capA.getD 31 0#8 &&& 0x80#8)]).length =
        64 := by
    have hs_len : s.length = 32 := by unfold s; simp [natToLeBytes]
    simp [capR, encodeEd_len, hs_len]
  have hreal_eq :
      realXeddsaSign (sk.bytes.toList.map UInt8.ofBitVec) (msg.map UInt8.ofBitVec)
        (rand64.map UInt8.ofBitVec) =
      (capR ++ s.take 31 ++ [(s.getD 31 0#8 &&& 0x7f#8) ||| (capA.getD 31 0#8 &&& 0x80#8)]).map
        UInt8.ofBitVec := by
    unfold realXeddsaSign
    dsimp only
    have hkeyData : SignalPqxdh.clampScalar25519 (sk.bytes.toList.map UInt8.ofBitVec) =
        clSk.map UInt8.ofBitVec :=
      (clampScalarBytes_map_ofBitVec_eq_signalPqxdh sk.bytes.toList_length).symm
    have hfitRand : SignalPqxdh.fitBytesRef 64 (rand64.map UInt8.ofBitVec) =
        rand64.map UInt8.ofBitVec := by
      unfold SignalPqxdh.fitBytesRef; simp [hrand64]
    have hpref : ([0xFE] ++ List.replicate 31 (0xFF : UInt8)) =
        xeddsaPrefixBytes.map UInt8.ofBitVec := by decide
    have ha_eq : realXeddsaPrims.scalarFromBytesModOrder (clSk.map UInt8.ofBitVec) =
        a.map UInt8.ofBitVec := by
      change (natToLeBytes 32 (leBytesToNat (u8Vec 32 (clSk.map UInt8.ofBitVec)).toList % edOrderL)).map
        UInt8.ofBitVec = _
      rw [u8Vec_map_ofBitVec hclSk]; rfl
    have hedBaseMul (x : List (BitVec 8)) (hx_len : x.length = 32) (hx_lt : leBytesToNat x < 2 ^ 256)
        (edD : VerifiedLibraries.Common.EdPoint) :
        realXeddsaPrims.doubleScalarMulBasepoint (List.replicate 32 (0 : UInt8)) edD
          (x.map UInt8.ofBitVec) = edSmul (leBytesToNat x) edBasepoint := by
      change edAdd (edSmul (leBytesToNat (u8Vec 32 (List.replicate 32 (0 : UInt8))).toList) edD)
        (edSmul (leBytesToNat (u8Vec 32 (x.map UInt8.ofBitVec)).toList) edBasepoint) = _
      have hz0 : leBytesToNat (u8Vec 32 (List.replicate 32 (0 : UInt8))).toList = 0 := by decide
      rw [hz0, edSmul_zero_any, u8Vec_map_ofBitVec hx_len,
          edZero_edAdd (edOnCurve_edSmul hx_lt edOnCurve_edBasepoint)]
    have ha_lt256 : leBytesToNat a < 2 ^ 256 :=
      Nat.lt_trans (Nat.lt_trans (leBytesToNat_xeddsaScalarA_lt sk) edOrderL_lt_two_pow_255)
        (by decide)
    have hr_lt256 : leBytesToNat r < 2 ^ 256 :=
      Nat.lt_trans (Nat.lt_trans (leBytesToNat_xeddsaNonceR_lt sk msg tape) edOrderL_lt_two_pow_255)
        (by decide)
    have hcapA_eq : ∀ edD,
        realXeddsaPrims.compress (realXeddsaPrims.doubleScalarMulBasepoint
          (List.replicate 32 (0 : UInt8)) edD (a.map UInt8.ofBitVec)) =
        capA.map UInt8.ofBitVec := fun edD => by
      rw [hedBaseMul a (xeddsaScalarA_length sk) ha_lt256 edD]; rfl
    have hd1_len : (xeddsaPrefixBytes ++ clSk ++ msg ++ rand64).length = 128 + msg.length := by
      have hp : xeddsaPrefixBytes.length = 32 := by decide
      simp [hp, hclSk, hrand64]; omega
    have hr_eq : realXeddsaPrims.scalarFromWide (realXeddsaPrims.sha512
        (([0xFE] ++ List.replicate 31 (0xFF : UInt8)) ++ clSk.map UInt8.ofBitVec ++
          msg.map UInt8.ofBitVec ++ rand64.map UInt8.ofBitVec)) =
        r.map UInt8.ofBitVec := by
      rw [hpref, ← List.map_append, ← List.map_append, ← List.map_append]
      change (natToLeBytes 32 (leBytesToNat (u8Vec 64
        (SignalPqxdh.sha512Ref realXeddsaPrimsBase
          ((xeddsaPrefixBytes ++ clSk ++ msg ++ rand64).map UInt8.ofBitVec))).toList % edOrderL)).map
        UInt8.ofBitVec = _
      rw [sha512Ref_realXeddsa_eq (by rw [hd1_len]; exact hmsg_bit),
          u8Vec_map_ofBitVec (sha512DigestBytes_length _)]; rfl
    have hcapR_eq : ∀ edD,
        realXeddsaPrims.compress (realXeddsaPrims.doubleScalarMulBasepoint
          (List.replicate 32 (0 : UInt8)) edD (r.map UInt8.ofBitVec)) =
        capR.map UInt8.ofBitVec := fun edD => by
      rw [hedBaseMul r (xeddsaNonceR_length sk msg tape) hr_lt256 edD]; rfl
    have hd2_len : (capR ++ capA ++ msg).length = 64 + msg.length := by
      simp [capR, capA, encodeEd_len, xeddsaCapA_length]; omega
    have hh_eq : realXeddsaPrims.scalarFromWide (realXeddsaPrims.sha512
        (capR.map UInt8.ofBitVec ++ capA.map UInt8.ofBitVec ++ msg.map UInt8.ofBitVec)) =
        h.map UInt8.ofBitVec := by
      rw [← List.map_append, ← List.map_append]
      change (natToLeBytes 32 (leBytesToNat (u8Vec 64
        (SignalPqxdh.sha512Ref realXeddsaPrimsBase
          ((capR ++ capA ++ msg).map UInt8.ofBitVec))).toList % edOrderL)).map UInt8.ofBitVec = _
      rw [sha512Ref_realXeddsa_eq (by rw [hd2_len]; omega),
          u8Vec_map_ofBitVec (sha512DigestBytes_length _)]
    have hh_len : h.length = 32 := by unfold h; simp [natToLeBytes]
    have hha_len : ha.length = 32 := by unfold ha; simp [natToLeBytes]
    have hs_len : s.length = 32 := by unfold s; simp [natToLeBytes]
    have hha_eq : realXeddsaPrims.scalarMul (h.map UInt8.ofBitVec) (a.map UInt8.ofBitVec) =
        ha.map UInt8.ofBitVec := by
      change (natToLeBytes 32 ((leBytesToNat (u8Vec 32 (h.map UInt8.ofBitVec)).toList *
        leBytesToNat (u8Vec 32 (a.map UInt8.ofBitVec)).toList) % edOrderL)).map UInt8.ofBitVec = _
      rw [u8Vec_map_ofBitVec hh_len, u8Vec_map_ofBitVec (xeddsaScalarA_length sk)]
    have hs_eq : realXeddsaPrims.scalarAdd (ha.map UInt8.ofBitVec) (r.map UInt8.ofBitVec) =
        s.map UInt8.ofBitVec := by
      change (natToLeBytes 32 ((leBytesToNat (u8Vec 32 (ha.map UInt8.ofBitVec)).toList +
        leBytesToNat (u8Vec 32 (r.map UInt8.ofBitVec)).toList) % edOrderL)).map UInt8.ofBitVec = _
      rw [u8Vec_map_ofBitVec hha_len, u8Vec_map_ofBitVec (xeddsaNonceR_length sk msg tape)]
    rw [hkeyData, hfitRand, ha_eq, hcapA_eq, hr_eq, hcapR_eq, hh_eq, hha_eq, hs_eq]
    have hget31 (xs : List (BitVec 8)) (hxs : xs.length = 32) :
        (xs.map UInt8.ofBitVec).getD 31 0 = UInt8.ofBitVec (xs.getD 31 0#8) := by
      simp [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp [hxs] : 31 < (xs.map UInt8.ofBitVec).length),
            List.getElem?_eq_getElem (by omega : 31 < xs.length)]
    rw [hget31 s hs_len, hget31 capA (xeddsaCapA_length sk)]
    simp only [List.map_append, List.map_take, List.map_cons, List.map_nil]
    rfl
  change _ = (u8Vec 64 (realXeddsaSign (sk.bytes.toList.map UInt8.ofBitVec)
    (msg.map UInt8.ofBitVec) (rand64.map UInt8.ofBitVec))).toList
  rw [hreal_eq, u8Vec_map_ofBitVec hsig_len]

private theorem readSlice_byte_getD {bs : List (BitVec 8)} {i : Nat} (hi : i < bs.length) :
    (Carbon.Pure.readSlice bs i 1).getD 0 0#8 = bs.getD i 0#8 := by
  unfold Carbon.Pure.readSlice
  have h1 : (bs.drop i).take 1 = [bs[i]] := by
    have hd : bs.drop i = bs[i] :: bs.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [hd]; rfl
  rw [h1]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem bfxil_sign_bit_eq (a31 s31 : BitVec 8) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 a31 &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 7 - 1) |||
           BitVec.zeroExtend 64 s31 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 7 - 1)))) =
      (s31 &&& 0x7f#8) ||| (a31 &&& 0x80#8) := by
  have hm : BitVec.ofNat 64 (Nat.shiftLeft 1 7 - 1) = 0x7f#64 := rfl
  rw [hm]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp

private theorem orr_w20_64_eq {n : Nat} (hn : n < 64) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) ||| 274877907008#64))) =
      BitVec.ofNat 8 (64 + n) := by
  have h : ∀ k : Fin 64,
      BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k.val)) ||| 274877907008#64))) =
        BitVec.ofNat 8 (64 + k.val) := by
    decide
  exact h ⟨n, hn⟩

private theorem xeddsaSavedIvBytes_length : xeddsaSavedIvBytes.length = 64 := by
  decide

attribute [local simp]
  encodeEd_len xeddsaCapA_length xeddsaSavedIvBytes_length
  Carbon.Pure.leBytes64_length Carbon.Pure.leBytes128_length

private theorem xeddsaSavedIvBytes_restore :
    (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice xeddsaSavedIvBytes 32 32) 16) ++
     leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice xeddsaSavedIvBytes 32 32) 0)) ++
    (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice xeddsaSavedIvBytes 0 32) 16) ++
     leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice xeddsaSavedIvBytes 0 32) 0)) =
      sha512StateBytes sha512IV := by
  decide

private theorem ctx_code_xeddsa {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded xeddsaSignMultipartAtom pl :=
  Entails.trans hctx (by unfold KeygenCryptoLoadedCtx KeygenCryptoPrimaryCtx; sep_cancel)

private theorem ctx_compress512 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) :
    ctx ⊢ Compress512Ctx pl :=
  Entails.trans hctx (by unfold KeygenCryptoLoadedCtx; sep_cancel)

private theorem ctx_curve25519 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) :
    ctx ⊢ Curve25519LoadedCtx pl :=
  Entails.trans hctx (by unfold KeygenCryptoLoadedCtx; sep_cancel)

private theorem ctx_runtime {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) :
    ctx ⊢ RuntimeLoadedCtx pl :=
  Entails.trans hctx (by unfold KeygenCryptoLoadedCtx; sep_cancel)

private theorem ctx_memcpy {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
  Entails.trans hctx (by unfold KeygenCryptoLoadedCtx RuntimeLoadedCtx; sep_cancel)

private theorem memcpy_from_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : KeygenCryptoPlacement pl) (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
    (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx (ctx_memcpy hctx) (memcpy_uninit_sym_ok dq srcBs hpl.runtime.sym_memcpy)

private theorem bp_table_page_add (addr : BitVec 64) :
    (addr &&& 0xfffffffffffff000#64) + AndOp.and addr 0xfff#64 = addr := by
  have hand : (addr &&& 0xfffffffffffff000#64) &&& (addr &&& 0xfff#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    interval_cases i <;> simp
  change (addr &&& 0xfffffffffffff000#64) + (addr &&& 0xfff#64) = addr
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hand]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp

private theorem merge_buf128_copy_h2 (dst : BitVec 64) {bs : List (BitVec 8)}
    (_hbnd : dst.toNat + 128 ≤ 2 ^ 64) (hlen : bs.length = 128) :
    (ptsTo dst .full
       (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 32) 0) ++
        leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 32) 16)) ∗
     ptsTo (dst + 0x20#64) .full
       (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 32 32) 0) ++
        leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 32 32) 16)) ∗
     ptsTo (dst + 0x40#64) .full
       (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 64 32) 0) ++
        leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 64 32) 16)) ∗
     ptsTo (dst + 0x60#64) .full
       (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 96 32) 0) ++
        leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 96 32) 16))) =
    ptsTo dst .full bs := by
  rw [readSlice_pair32 0 (by omega), readSlice_pair32 32 (by omega),
      readSlice_pair32 64 (by omega), readSlice_pair32 96 (by omega)]
  rw [← sepConj_assoc, ← sepConj_assoc,
      ptsTo_merge_at dst .full _ _ 32 (by simp [hlen]) (by simp [hlen]),
      ptsTo_merge_at dst .full _ _ 64 (by simp [hlen]) (by simp [hlen]),
      ptsTo_merge_at dst .full _ _ 96 (by simp [hlen]) (by simp [hlen])]
  have h1 : (bs.drop 0).take 32 ++ (bs.drop 32).take 32 = bs.take 64 := by
    have htd := List.take_append_drop 32 (bs.take 64)
    rw [List.take_take, List.drop_take] at htd; simpa using htd
  have h2 : bs.take 64 ++ (bs.drop 64).take 32 = bs.take 96 := by
    have htd := List.take_append_drop 64 (bs.take 96)
    rw [List.take_take, List.drop_take] at htd; exact htd
  have h3 : bs.take 96 ++ (bs.drop 96).take 32 = bs := by
    rw [List.take_of_length_le (by simp [hlen] : (bs.drop 96).length ≤ 32), List.take_append_drop]
  rw [h1, h2, h3]

private theorem merge_st64_copy_h2 (dst : BitVec 64) {bs : List (BitVec 8)}
    (_hbnd : dst.toNat + 64 ≤ 2 ^ 64) (hlen : bs.length = 64) :
    (ptsTo dst .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 32) 0)) ∗
     ptsTo (dst + 0x10#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 32) 16)) ∗
     ptsTo (dst + 0x20#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 32 32) 0)) ∗
     ptsTo (dst + 0x30#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 32 32) 16))) =
    ptsTo dst .full bs := by
  have ha30 : dst + 0x30#64 = (dst + 0x20#64) + 0x10#64 := by bv_omega
  have hm0 :
      (ptsTo dst .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 32) 0)) ∗
       ptsTo (dst + 0x10#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 32) 16))) =
      ptsTo dst .full (bs.take 32) := by
    rw [ptsTo_merge_at dst .full _ _ 16 rfl (by change 16 + 16 ≤ 2 ^ 64; decide),
        readSlice_pair32 0 (by omega), List.drop_zero]
  have hm32 :
      (ptsTo (dst + 0x20#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 32 32) 0)) ∗
       ptsTo (dst + 0x30#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 32 32) 16))) =
      ptsTo (dst + 0x20#64) .full ((bs.drop 32).take 32) := by
    rw [ha30, ptsTo_merge_at (dst + 0x20#64) .full _ _ 16 rfl (by change 16 + 16 ≤ 2 ^ 64; decide),
        readSlice_pair32 32 (by omega)]
  have h1 :
      (ptsTo dst .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 32) 0)) ∗
       ptsTo (dst + 0x10#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 32) 16)) ∗
       ptsTo (dst + 0x20#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 32 32) 0)) ∗
       ptsTo (dst + 0x30#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 32 32) 16))) =
      ((ptsTo dst .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 32) 0)) ∗
        ptsTo (dst + 0x10#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 32) 16))) ∗
       (ptsTo (dst + 0x20#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 32 32) 0)) ∗
        ptsTo (dst + 0x30#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 32 32) 16)))) := by
    sep_perm
  rw [h1, hm0, hm32,
      ptsTo_merge_at dst .full _ _ 32 (by simp [hlen]) (by simp [hlen]),
      List.take_of_length_le (by simp [hlen] : (bs.drop 32).length ≤ 32), List.take_append_drop]

private theorem take15_append_drop15_take16 {s : List (BitVec 8)} (_hs : s.length = 32) :
    s.take 15 ++ (s.drop 15).take 16 = s.take 31 := by
  have htd := List.take_append_drop 15 (s.take 31)
  rw [List.take_take, List.drop_take] at htd
  simpa using htd

private theorem ptsTo_split_k (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (k : Nat)
    (hk : k ≤ bs.length) (hbnd : addr.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo addr dq bs =
      (ptsTo addr dq (bs.take k) ∗ ptsTo (addr + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  have hlen : (bs.take k).length = k := by simp; omega
  have h1 := ptsTo_append (addr := addr) (dq := dq) (bs1 := bs.take k) (bs2 := bs.drop k)
    (by simp [hlen]; omega)
  rw [List.take_append_drop, hlen] at h1
  exact h1

private theorem reaches_intro_ctx_entails {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx A R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hA : ctx ⊢ A) (h : Reaches onExit pc (ctx ∗ A ∗ R) post) :
    Reaches onExit pc (ctx ∗ R) post :=
  Reaches.mono_pre
    (Entails.trans (sepConj_mono_left R (Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right ctx hA))) (Entails.of_eq (sepConj_assoc ctx A R))) h

private theorem reaches_drop_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A Cur Rest : SepProp} {post : BitVec 64 → SepProp}
    (heq : Cur = (A ∗ Rest)) (h : Reaches onExit pc Rest post) :
    Reaches onExit pc Cur post :=
  Reaches.mono_pre (heq ▸ sepConj_elim_right A Rest) h

private theorem reaches_msg_bit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {msgPtr : BitVec 64} {dqMsg : Dfrac} {msg : List (BitVec 8)}
    {Cur Rest : SepProp} {post : BitVec 64 → SepProp}
    (heq : Cur = (ptsTo msgPtr dqMsg msg ∗ Rest))
    (h : 8 * (128 + msg.length) < 2 ^ 64 → Reaches onExit pc Cur post) :
    Reaches onExit pc Cur post := by
  by_cases hnil : msg = []
  · exact h (by simp [hnil])
  · rw [heq]
    refine Reaches.assert_pure
      (Entails.trans (sepConj_elim_left _ _) (ptsTo_va_bound hnil)) fun hva => ?_
    rw [← heq]
    exact h (by unfold USER_VA_LIMIT at hva; omega)

private theorem xeddsaSaveArea_eq_sp {sp0 : BitVec 64} {rb0 : MachineRegs}
    (_h1328 : 0x530 ≤ sp0.toNat) :
    let sp := sp0 - 0x530#64
    xeddsaSaveArea sp0 rb0 =
    (ptsTo (sp + 0x4d0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
     ptsTo (sp + 0x4e0#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
     ptsTo (sp + 0x4f0#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
     ptsTo (sp + 0x500#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
     ptsTo (sp + 0x510#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
     ptsTo (sp + 0x520#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) := by
  dsimp only
  set sp := sp0 - 0x530#64
  have hsp_lt := sp0.isLt
  have hpair (off : Nat) (a b : BitVec 64) (hoff : off + 16 ≤ 0x530) :
      (ptsToU64 (sp0 - BitVec.ofNat 64 (0x530 - off)) .full a ∗
       ptsToU64 (sp0 - BitVec.ofNat 64 (0x530 - off - 8)) .full b) =
      ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes64 a ++ leBytes64 b) := by
    have ha1 : sp0 - BitVec.ofNat 64 (0x530 - off) = sp + BitVec.ofNat 64 off := by
      dsimp only [sp]; bv_omega
    have ha2 : sp0 - BitVec.ofNat 64 (0x530 - off - 8) = (sp + BitVec.ofNat 64 off) + 8#64 := by
      dsimp only [sp]; bv_omega
    rw [ha1, ha2]; unfold ptsToU64
    exact ptsTo_merge_at (sp + BitVec.ofNat 64 off) .full (leBytes64 a) (leBytes64 b) 8 rfl
      (by change 8 + 8 ≤ 2 ^ 64; decide)
  unfold xeddsaSaveArea
  have h1 :
      (ptsToU64 (sp0 - 0x60#64) .full rb0.x29 ∗ ptsToU64 (sp0 - 0x58#64) .full rb0.x30 ∗
       ptsToU64 (sp0 - 0x50#64) .full rb0.x28 ∗ ptsToU64 (sp0 - 0x48#64) .full rb0.x27 ∗
       ptsToU64 (sp0 - 0x40#64) .full rb0.x26 ∗ ptsToU64 (sp0 - 0x38#64) .full rb0.x25 ∗
       ptsToU64 (sp0 - 0x30#64) .full rb0.x24 ∗ ptsToU64 (sp0 - 0x28#64) .full rb0.x23 ∗
       ptsToU64 (sp0 - 0x20#64) .full rb0.x22 ∗ ptsToU64 (sp0 - 0x18#64) .full rb0.x21 ∗
       ptsToU64 (sp0 - 0x10#64) .full rb0.x20 ∗ ptsToU64 (sp0 - 0x08#64) .full rb0.x19) =
      ((ptsToU64 (sp0 - 0x60#64) .full rb0.x29 ∗ ptsToU64 (sp0 - 0x58#64) .full rb0.x30) ∗
       (ptsToU64 (sp0 - 0x50#64) .full rb0.x28 ∗ ptsToU64 (sp0 - 0x48#64) .full rb0.x27) ∗
       (ptsToU64 (sp0 - 0x40#64) .full rb0.x26 ∗ ptsToU64 (sp0 - 0x38#64) .full rb0.x25) ∗
       (ptsToU64 (sp0 - 0x30#64) .full rb0.x24 ∗ ptsToU64 (sp0 - 0x28#64) .full rb0.x23) ∗
       (ptsToU64 (sp0 - 0x20#64) .full rb0.x22 ∗ ptsToU64 (sp0 - 0x18#64) .full rb0.x21) ∗
       (ptsToU64 (sp0 - 0x10#64) .full rb0.x20 ∗ ptsToU64 (sp0 - 0x08#64) .full rb0.x19)) := by
    sep_perm
  rw [h1, hpair 0x4d0 rb0.x29 rb0.x30 (by decide), hpair 0x4e0 rb0.x28 rb0.x27 (by decide),
      hpair 0x4f0 rb0.x26 rb0.x25 (by decide), hpair 0x500 rb0.x24 rb0.x23 (by decide),
      hpair 0x510 rb0.x22 rb0.x21 (by decide), hpair 0x520 rb0.x20 rb0.x19 (by decide)]

/-! ## 2. Signature Packing, Box Allocation, Drop, & Epilogue (`+0x03f4 → ret`) -/

set_option maxHeartbeats 400000 in
private theorem xeddsa_pack_epilogue_3f4_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : KeygenCryptoPlacement pl)
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
    (hpool : ctx ⊢ deserPoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte)
    {γ : GName} {gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat}
    {dqSk dqMsg dqTape : Dfrac}
    {outResultPtr privKeyPtr msgPtr coinsPtr nextPtr : BitVec 64}
    {sk : PrivateKey} {msg tape : List (BitVec 8)} {stackNeed : Nat}
    {rb0 rb : MachineRegs} {R : SepProp}
    (hstack : 8192 ≤ stackNeed) (hsp : rb0.sp.toNat % 16 = 0)
    (h1328 : 0x530 ≤ rb0.sp.toNat)
    (houtBnd : outResultPtr.toNat + 24 ≤ 2 ^ 64)
    (hmsg_bit : 8 * (128 + msg.length) < 2 ^ 64)
    (hsp_rb : rb.sp = rb0.sp - 0x530#64) (hfp_rb : rb.x29 = (rb0.sp - 0x530#64) + 0x4d0#64)
    (hx19 : rb.x19 = outResultPtr) (hx22 : rb.x22 = (rb0.sp - 0x530#64) + 0x450#64)
    (hx23 : rb.x23 = ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64)
    (hsimd : Simd8Eq rb rb0) :
    let sp := rb0.sp - 0x530#64
    let r := xeddsaNonceR sk msg tape
    let capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
    let h := natToLeBytes 32 (leBytesToNat (sha512DigestBytes (capR ++ xeddsaCapA sk ++ msg)) % edOrderL)
    let ha := natToLeBytes 32 ((leBytesToNat h * leBytesToNat (xeddsaScalarA sk)) % edOrderL)
    let s := natToLeBytes 32 ((leBytesToNat ha + leBytesToNat r) % edOrderL)
    let nowLen := min tape.length 64
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x3f4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (stackNeed - 0x530) ∗
       ptsToUninit sp 0x040 ∗
       ptsTo (sp + 0x040#64) .full (clampScalarBytes sk.bytes.toList) ∗
       ptsToUninit (sp + 0x060#64) 0x210 ∗
       ptsTo (sp + 0x270#64) .full capR ∗
       ptsToUninit (sp + 0x290#64) 0x1c0 ∗
       ptsTo (sp + 0x450#64) .full s ∗
       ptsToUninit (sp + 0x470#64) 0x060 ∗
       xeddsaSaveArea rb0.sp rb0 ∗
       ptsToUninit outResultPtr 24 ∗
       PrivateKeyAt privKeyPtr dqSk sk ∗
       ptsTo msgPtr dqMsg msg ∗
       ptsTo nextPtr dqTape (tape.take nowLen) ∗
       CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen) ∗
       Sha512HwStorageInv pl ∗
       DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
         (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64) ∗ R)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        (sepExists fun rb' : MachineRegs =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          ctx ∗ regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
          (xeddsaSignMultipartSpec γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
            dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape
            stackNeed).post rb0 rb' ∗ R)) := by
  dsimp only
  have hcode : ctx ⊢ CodeAtomLoaded xeddsaSignMultipartAtom pl := ctx_code_xeddsa hctx
  have v410 := hpl.ven_xeddsa_none (off := 0x0410)
  have v41c := hpl.ven_xeddsa_none (off := 0x041c)
  have v454 := hpl.ven_xeddsa_none (off := 0x0454)
  have hsp_lt := rb0.sp.isLt
  set sp := rb0.sp - 0x530#64
  have hsp_bnd : sp.toNat + 0x530 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have hcl_len : (clampScalarBytes sk.bytes.toList).length = 32 :=
    (clampScalarBytes_props sk.bytes.toList_length).1
  set r := xeddsaNonceR sk msg tape
  set capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
  have hcapR_len : capR.length = 32 := encodeEd_len _
  set h := natToLeBytes 32 (leBytesToNat (sha512DigestBytes (capR ++ xeddsaCapA sk ++ msg)) % edOrderL)
  set ha := natToLeBytes 32 ((leBytesToNat h * leBytesToNat (xeddsaScalarA sk)) % edOrderL)
  set s := natToLeBytes 32 ((leBytesToNat ha + leBytesToNat r) % edOrderL)
  have hs_len : s.length = 32 := by unfold s; simp [natToLeBytes]
  have hrb : { rb with
      sp := sp, x29 := sp + 0x4d0#64, x19 := outResultPtr,
      x22 := sp + 0x450#64,
      x23 := ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64 } = rb := by
    dsimp only [sp] at hsp_rb hfp_rb hx22 ⊢
    rw [← hfp_rb, ← hx22, ← hsp_rb, ← hx19, ← hx23]
  rw [← hrb]
  -- Split [sp+0x470..0x4d0) (96 B) -> 32 (pad) + 32 (R copy) + 16 (s[0..16)) + 15 (s[16..31)) + 1
  split_uninit sp 1136 32 64
  split_uninit sp 1168 32 32
  split_uninit sp 1200 16 16
  split_uninit sp 1216 15 1
  -- Step +0x03f4..+0x040c: copy R to sp+0x490, s[0..16) to sp+0x4b0, s[31] to w20, s[15..31) to q0
  sym_block to 0x40c
  rw [leBytes128_pair32 hcapR_len, readSlice_16 0 (by omega), List.drop_zero]
  -- Split [sp+0x4b0..0x4c0) (s.take 16) into s.take 15 + byte 15, demote byte 15 & merge with 15 uninit
  have hsplit_s16 :
      ptsTo (sp + 0x4b0#64) .full (s.take 16) =
      (ptsTo (sp + 0x4b0#64) .full (s.take 15) ∗
       ptsTo (sp + 0x4bf#64) .full ((s.take 16).drop 15)) := by
    have ha4bf : sp + 0x4bf#64 = (sp + 0x4b0#64) + 15#64 := by dsimp [sp]; bv_omega
    have htd := (List.take_append_drop 15 (s.take 16)).symm
    rw [List.take_take, show min 15 16 = 15 from rfl] at htd
    rw [ha4bf, htd]
    exact ptsTo_append (by simp [hs_len])
  refine reaches_eq_frame hsplit_s16 (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 0x4bf#64) ((s.take 16).drop 15)
    (show ((s.take 16).drop 15).length = 1 by simp [hs_len])) (by sep_perm) ?_
  have hmerge_4bf :
      (ptsToUninit (sp + 0x4bf#64) 1 ∗ ptsToUninit (sp + 0x4c0#64) 15) =
      ptsToUninit (sp + 0x4bf#64) 16 := by
    have ha4c0 : sp + 0x4c0#64 = (sp + 0x4bf#64) + 1#64 := by dsimp [sp]; bv_omega
    rw [ha4c0, ← ptsToUninit_add (addr := sp + 0x4bf#64) (m := 1) (n := 15) (by dsimp [sp]; bv_omega)]
  refine reaches_eq_frame hmerge_4bf (by sep_perm) ?_
  sym_block to 0x410
  rw [readSlice_16 15 (by omega)]
  -- Merge [sp+0x4b0..0x4bf) (s.take 15) + [sp+0x4bf..0x4cf) ((s.drop 15).take 16) -> s.take 31
  have hmerge_s31 :
      (ptsTo (sp + 0x4b0#64) .full (s.take 15) ∗
       ptsTo (sp + 0x4bf#64) .full ((s.drop 15).take 16)) =
      ptsTo (sp + 0x4b0#64) .full (s.take 31) := by
    have ha4bf : sp + 0x4bf#64 = (sp + 0x4b0#64) + 15#64 := by dsimp [sp]; bv_omega
    rw [ha4bf, ptsTo_merge_at (sp + 0x4b0#64) .full (s.take 15) ((s.drop 15).take 16) 15
      (by simp [hs_len]) (by simp [hs_len]),
      take15_append_drop15_take16 hs_len]
  refine reaches_eq_frame hmerge_s31 (by sep_perm) ?_
  -- Call ___rust_no_alloc_shim_is_unstable_v2 (+0x0410)
  sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.runtime (ctx_runtime hctx))
  have hsimd := step_simd hcs hsimd
  sym_block to 0x41c
  -- Call ___rust_alloc(64, 1) (+0x041c) under DeserHeap0
  sym_call (rust_alloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hpl.runtime (ctx_runtime hctx) hpool gid0 ma0 m0 paFloor saFloor 64
    (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64))
  have hsimd := step_simd hcs hsimd
  sym_open_inv as ⟨hbuf_ne, hbuf_al16, hbuf_va, hbuf_bnd⟩
  sym_bind_regs rbAlloc
  set bufPtr := rbAlloc.x0
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
  -- Branch cbz x0, +0x478 (dead OOM branch)
  sym_branch hbr_oom
  · exfalso; exact hbuf_ne (beq_iff_eq.mp hbr_oom)
  · -- Split outResultPtr (24 B -> 8 + 16) and bufPtr (64 B -> 32 + 16 + 15 + 1)
    have hout_split : ptsToUninit outResultPtr 24 =
        (ptsToUninit outResultPtr 8 ∗ ptsToUninit (outResultPtr + 8#64) 16) := by
      exact ptsToUninit_add (addr := outResultPtr) (m := 8) (n := 16) (by omega)
    sep_rw [Entails.of_eq hout_split]
    have hbuf_split : ptsToUninit bufPtr 64 =
        (ptsToUninit bufPtr 32 ∗ ptsToUninit (bufPtr + 32#64) 16 ∗
         ptsToUninit (bufPtr + 48#64) 15 ∗ ptsToUninit (bufPtr + 63#64) 1) := by
      have ha48 : bufPtr + 48#64 = (bufPtr + 32#64) + 16#64 := by bv_omega
      have ha63 : bufPtr + 63#64 = (bufPtr + 48#64) + 15#64 := by bv_omega
      have h1 : ptsToUninit bufPtr 64 =
          (ptsToUninit bufPtr 32 ∗ ptsToUninit (bufPtr + 32#64) 32) :=
        ptsToUninit_add (addr := bufPtr) (m := 32) (n := 32) (by omega)
      have h2 : ptsToUninit (bufPtr + 32#64) 32 =
          (ptsToUninit (bufPtr + 32#64) 16 ∗ ptsToUninit (bufPtr + 48#64) 16) := by
        rw [ha48]; exact ptsToUninit_add (addr := bufPtr + 32#64) (m := 16) (n := 16) (by bv_omega)
      have h3 : ptsToUninit (bufPtr + 48#64) 16 =
          (ptsToUninit (bufPtr + 48#64) 15 ∗ ptsToUninit (bufPtr + 63#64) 1) := by
        rw [ha63]; exact ptsToUninit_add (addr := bufPtr + 48#64) (m := 15) (n := 1) (by bv_omega)
      rw [h1, h2, h3]
    sep_rw [Entails.of_eq hbuf_split]
    sym_block to 0x448
    rw [leBytes128_pair32 hcapR_len, readSlice_16 0 (by simp [hs_len]), List.drop_zero,
        List.take_take, show min 16 31 = 16 from rfl]
    -- Overlap byte 47 on bufPtr before stur q0, [x0, #0x2f]
    have hsplit_b16 :
        ptsTo (bufPtr + 32#64) .full (s.take 16) =
        (ptsTo (bufPtr + 32#64) .full (s.take 15) ∗
         ptsTo (bufPtr + 47#64) .full ((s.take 16).drop 15)) := by
      have ha47 : bufPtr + 47#64 = (bufPtr + 32#64) + 15#64 := by bv_omega
      have htd := (List.take_append_drop 15 (s.take 16)).symm
      rw [List.take_take, show min 15 16 = 15 from rfl] at htd
      rw [ha47, htd]
      exact ptsTo_append (by simp [hs_len])
    refine reaches_eq_frame hsplit_b16 (by sep_perm) ?_
    refine reaches_bupd_frame (ptsTo_demote_eq (bufPtr + 47#64) ((s.take 16).drop 15)
      (show ((s.take 16).drop 15).length = 1 by simp [hs_len])) (by sep_perm) ?_
    have hmerge_b47 :
        (ptsToUninit (bufPtr + 47#64) 1 ∗ ptsToUninit (bufPtr + 48#64) 15) =
        ptsToUninit (bufPtr + 47#64) 16 := by
      have ha48 : bufPtr + 48#64 = (bufPtr + 47#64) + 1#64 := by bv_omega
      rw [ha48, ← ptsToUninit_add (addr := bufPtr + 47#64) (m := 1) (n := 15) (by bv_omega)]
    refine reaches_eq_frame hmerge_b47 (by sep_perm) ?_
    sym_block to 0x454
    -- Call StaticSecret::drop (+0x0454) on [sp + 0x40 .. sp + 0x60)
    sym_call ((curve25519_holds hpl.curve25519).x25519_static_drop_ok 0
      (sp + 0x40#64) (clampScalarBytes sk.bytes.toList) (ctx_curve25519 hctx))
    have hsimd := step_simd hcs hsimd
    -- Epilogue (+0x0458..+0x0474)
    refine reaches_eq_frame (xeddsaSaveArea_eq_sp (rb0 := rb0) h1328) (by sep_perm) ?_
    sym_block to 0x474
    -- Reassemble 64-byte signature in bufPtr
    have hsig_buf :
        (ptsTo bufPtr .full capR ∗
         ptsTo (bufPtr + 32#64) .full (s.take 15) ∗
         ptsTo (bufPtr + 47#64) .full
           (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice (s.take 31) 15 16) 0)) ∗
         ptsTo (bufPtr + 63#64) .full
           [BitVec.truncate 8
             (BitVec.zeroExtend 64
               (BitVec.truncate 32
                 (BitVec.zeroExtend 64 ((xeddsaCapA sk).getD 31 0#8) &&&
                    ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 7 - 1) |||
                  BitVec.zeroExtend 64 ((Carbon.Pure.readSlice s 31 1).getD 0 0#8) &&&
                    BitVec.ofNat 64 (Nat.shiftLeft 1 7 - 1))))]) =
        ptsTo bufPtr .full
          (realXeddsaSignVec sk.bytes msg
            ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩).toList := by
      rw [readSlice_16 15 (by simp [hs_len]), List.drop_take, show 31 - 15 = 16 from rfl,
          List.take_take, show min 16 16 = 16 from rfl,
          readSlice_byte_getD (by omega : 31 < s.length), bfxil_sign_bit_eq]
      rw [← sepConj_assoc, ← sepConj_assoc,
          ptsTo_merge_at bufPtr .full capR (s.take 15) 32 hcapR_len (by simp [hs_len]),
          ptsTo_merge_at bufPtr .full (capR ++ s.take 15) ((s.drop 15).take 16) 47
            (by simp [hcapR_len, hs_len]) (by simp [hs_len]),
          ptsTo_merge_at bufPtr .full _ _ 63
            (by simp [hcapR_len, hs_len]) (by simp)]
      rw [List.append_assoc capR (s.take 15) ((s.drop 15).take 16),
          take15_append_drop15_take16 hs_len,
          realXeddsaSignVec_toList_eq sk msg tape hmsg_bit]
    refine reaches_eq_frame hsig_buf (by sep_perm) ?_
    -- Demote remaining stack slots and free stack frame [sp .. rb0.sp)
    refine reaches_bupd_frame (ptsTo_demote_eq (sp + 0x270#64) capR hcapR_len) (by sep_perm) ?_
    refine reaches_bupd_frame (ptsTo_demote_eq (sp + 0x450#64) s hs_len) (by sep_perm) ?_
    refine reaches_bupd_frame (ptsTo_demote_eq (sp + 0x490#64) capR hcapR_len) (by sep_perm) ?_
    refine reaches_bupd_frame (ptsTo_demote_eq (sp + 0x4b0#64) (s.take 31)
      (show (s.take 31).length = 31 by simp [hs_len])) (by sep_perm) ?_
    stack_frame join sp
    sym_stack_free
    -- Pack RustBoxSliceOwn and close with sym_ret
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) = 64#64 from rfl]
    have hsplit_out8 :
        ptsTo (outResultPtr + 8#64) .full (leBytes64 bufPtr ++ leBytes64 64#64) =
        (ptsToU64 (outResultPtr + 8#64) .full bufPtr ∗
         ptsToU64 ((outResultPtr + 8#64) + 8#64) .full 64#64) := by
      unfold ptsToU64
      exact ptsTo_append (by simp [Carbon.Pure.leBytes64_length])
    refine reaches_eq_frame hsplit_out8 (by sep_perm) ?_
    have hbox :
        (ptsToU64 (outResultPtr + 8#64) .full bufPtr ∗
         ptsToU64 ((outResultPtr + 8#64) + 8#64) .full 64#64 ∗
         ptsTo bufPtr .full
           (realXeddsaSignVec sk.bytes msg
             ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩).toList ∗
         MallocngBlock γ bufPtr 64) ⊢
        RustBoxSliceOwn (MallocngBlock γ) (outResultPtr + 8#64) .full
          (realXeddsaSignVec sk.bytes msg
            ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩).toList := by
      unfold RustBoxSliceOwn
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      have hlen64 :
          (realXeddsaSignVec sk.bytes msg
            ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩).toList.length = 64 :=
        List.Vector.toList_length _
      rw [hlen64]
      refine pure_sepConj_intro_left ⟨by bv_omega, by decide, hbuf_ne, by omega⟩ ?_
      simp only [show ¬(64 = 0) by decide, ↓reduceIte]
      sep_perm
    sep_rw [hbox]
    have hsp_back : sp + 0x530#64 = rb0.sp := by dsimp only [sp]; bv_omega
    rw [hsp_back]
    sym_step
    sym_bind_regs rbFinal
    refine Reaches.mono_pre ?_ (Reaches.refl_post onExit rb0.x30 _)
    dsimp only [xeddsaSignMultipartSpec]
    refine pure_sepConj_intro_left rfl ?_
    refine Entails.trans ?_ (sepExists_intro _ rbFinal)
    refine pure_sepConj_intro_left
      (csp_of_keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd) ?_
    have hout0 : ptsTo outResultPtr .full (leBytes64 0#64) = ptsToU64 outResultPtr .full 0#64 := rfl
    rw [hout0]
    sep_perm

/-! ## 3. Hash-2 Finalization & Scalar Arithmetic (`+0x0378 → +0x03f4`) -/

set_option maxHeartbeats 400000 in
private theorem xeddsa_finalize_378_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
    (hpl : KeygenCryptoPlacement pl)
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
    (hpool : ctx ⊢ deserPoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte)
    (hhw_bit : (hwcapVal &&& 2228224#64) ≠ 0#64)
    (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCalleeSpec hwcapVal 32 emp emp))
    {γ : GName} {gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat}
    {dqSk dqMsg dqTape : Dfrac}
    {outResultPtr privKeyPtr msgPtr coinsPtr nextPtr : BitVec 64}
    {sk : PrivateKey} {msg tape : List (BitVec 8)} {stackNeed : Nat}
    {rb0 rb : MachineRegs} {R : SepProp}
    (hstack : 8192 ≤ stackNeed) (hsp : rb0.sp.toNat % 16 = 0)
    (h1328 : 0x530 ≤ rb0.sp.toNat)
    (houtBnd : outResultPtr.toNat + 24 ≤ 2 ^ 64)
    (hmsg_bit : 8 * (128 + msg.length) < 2 ^ 64)
    (hsp_rb : rb.sp = rb0.sp - 0x530#64) (hfp_rb : rb.x29 = rb0.sp - 0x60#64)
    (hx19 : rb.x19 = outResultPtr) (hx22 : rb.x22 = rb0.sp - 0xe0#64)
    (hx23 : rb.x23 = ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64)
    (hsimd : Simd8Eq rb rb0) :
    let sp := rb0.sp - 0x530#64
    let r := xeddsaNonceR sk msg tape
    let capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
    let fullData := capR ++ xeddsaCapA sk ++ msg
    let blockLen := fullData.length / 128
    let rem := fullData.drop (128 * blockLen)
    let st := (chunks128 blockLen (fullData.take (128 * blockLen))).foldl sha512CompressState sha512IV
    let nowLen := min tape.length 64
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x378#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (stackNeed - 0x530) ∗
       ptsToUninit sp 0x040 ∗
       ptsTo (sp + 0x040#64) .full (clampScalarBytes sk.bytes.toList) ∗
       ptsToUninit (sp + 0x060#64) 0x040 ∗
       ptsTo (sp + 0x0a0#64) .full (xeddsaScalarA sk) ∗
       ptsToUninit (sp + 0x0c0#64) 0x190 ∗
       ptsTo (sp + 0x250#64) .full r ∗
       ptsTo (sp + 0x270#64) .full capR ∗
       ptsTo (sp + 0x290#64) .full rem ∗
       ptsToUninit ((sp + 0x290#64) + BitVec.ofNat 64 rem.length) (127 - rem.length) ∗
       ptsTo (sp + 0x30f#64) .full [BitVec.ofNat 8 rem.length] ∗
       ptsTo (sp + 0x310#64) .full (sha512StateBytes st) ∗
       ptsTo (sp + 0x350#64) .full (leBytes64 (BitVec.ofNat 64 blockLen) ++ leBytes64 0#64) ∗
       ptsToUninit (sp + 0x360#64) 0x170 ∗
       xeddsaSaveArea rb0.sp rb0 ∗
       ptsToUninit outResultPtr 24 ∗
       PrivateKeyAt privKeyPtr dqSk sk ∗
       ptsTo msgPtr dqMsg msg ∗
       ptsTo nextPtr dqTape (tape.take nowLen) ∗
       CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen) ∗
       Sha512HwStorageInv pl ∗
       DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
         (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64) ∗ R)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        (sepExists fun rb' : MachineRegs =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          ctx ∗ regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
          (xeddsaSignMultipartSpec γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
            dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape
            stackNeed).post rb0 rb' ∗ R)) := by
  dsimp only
  have hcode : ctx ⊢ CodeAtomLoaded xeddsaSignMultipartAtom pl := ctx_code_xeddsa hctx
  have v3c0 := hpl.ven_xeddsa_none (off := 0x03c0)
  have v3d8 := hpl.ven_xeddsa_none (off := 0x03d8)
  have v3f0 := hpl.ven_xeddsa_none (off := 0x03f0)
  have hsp_lt := rb0.sp.isLt
  set sp := rb0.sp - 0x530#64
  have hsp_bnd : sp.toNat + 0x530 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have ha_len : (xeddsaScalarA sk).length = 32 := xeddsaScalarA_length sk
  have ha_lt : leBytesToNat (xeddsaScalarA sk) < edOrderL := leBytesToNat_xeddsaScalarA_lt sk
  set r := xeddsaNonceR sk msg tape
  have hr_len : r.length = 32 := xeddsaNonceR_length sk msg tape
  have hr_lt : leBytesToNat r < edOrderL := leBytesToNat_xeddsaNonceR_lt sk msg tape
  set capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
  have hcapR_len : capR.length = 32 := encodeEd_len _
  set fullData := capR ++ xeddsaCapA sk ++ msg
  have hfd_len : fullData.length = 64 + msg.length := by
    simp [fullData, hcapR_len, xeddsaCapA_length]; omega
  set blockLen := fullData.length / 128
  set rem := fullData.drop (128 * blockLen)
  set st := (chunks128 blockLen (fullData.take (128 * blockLen))).foldl sha512CompressState sha512IV
  have hrem_lt : rem.length < 128 := by simp [rem, blockLen]; omega
  have hbl_lt : blockLen < 2 ^ 118 := by omega
  have hbl_div : blockLen / 2 ^ 64 = 0 := Nat.div_eq_of_lt (by omega)
  have hrb : { rb with
      sp := sp, x29 := sp + 0x4d0#64, x19 := outResultPtr,
      x22 := sp + 0x450#64,
      x23 := ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64 } = rb := by
    have hfp_sp : sp + 0x4d0#64 = rb0.sp - 0x60#64 := by dsimp only [sp]; bv_omega
    have hx22_sp : sp + 0x450#64 = rb0.sp - 0xe0#64 := by dsimp only [sp]; bv_omega
    rw [hfp_sp, hx22_sp]
    dsimp only [sp] at hsp_rb ⊢
    rw [← hsp_rb, ← hfp_rb, ← hx19, ← hx22, ← hx23]
  rw [← hrb]
  -- Materialize uninitialized tail of Hash 2 buffer to step 16-byte copies
  refine reaches_materialize_frame ((sp + 0x290#64) + BitVec.ofNat 64 rem.length)
    (127 - rem.length) (by sep_perm) fun bufPad hpad_len => ?_
  set buf128 := rem ++ bufPad ++ [BitVec.ofNat 8 rem.length]
  have hbuf128 : buf128.length = 128 := by simp [buf128, hpad_len]; omega
  have hm_buf128 :
      (ptsTo (sp + 0x290#64) .full rem ∗
       ptsTo ((sp + 0x290#64) + BitVec.ofNat 64 rem.length) .full bufPad ∗
       ptsTo (sp + 0x30f#64) .full [BitVec.ofNat 8 rem.length]) =
      ptsTo (sp + 0x290#64) .full buf128 := by
    have ha30f : sp + 0x30f#64 = (sp + 0x290#64) + 127#64 := by dsimp [sp]; bv_omega
    rw [ha30f, ← sepConj_assoc,
        ptsTo_merge_at (sp + 0x290#64) .full rem bufPad rem.length rfl
          (by rw [hpad_len]; dsimp [sp]; bv_omega),
        ptsTo_merge_at (sp + 0x290#64) .full (rem ++ bufPad) _ 127
          (by simp [hpad_len]; omega) (by simp)]
  refine reaches_eq_frame hm_buf128 (by sep_perm) ?_
  -- Split [sp+0x360..sp+0x4d0) (368 B): 32 (h), 32*4 (buf copy), 16*4 (st copy), 16 (cnt), 128 (tail)
  split_uninit sp 864 32 336
  split_uninit sp 896 32 304
  split_uninit sp 928 32 272
  split_uninit sp 960 32 240
  split_uninit sp 992 32 208
  split_uninit sp 1024 16 192
  split_uninit sp 1040 16 176
  split_uninit sp 1056 16 160
  split_uninit sp 1072 16 144
  split_uninit sp 1088 16 128
  sym_block to 0x3c0
  -- Reassemble copied Sha512HasherAt at sp + 0x380
  have ha3a0 : sp + 0x3a0#64 = (sp + 0x380#64) + 0x20#64 := by dsimp [sp]; bv_omega
  have ha3c0 : sp + 0x3c0#64 = (sp + 0x380#64) + 0x40#64 := by dsimp [sp]; bv_omega
  have ha3e0 : sp + 0x3e0#64 = (sp + 0x380#64) + 0x60#64 := by dsimp [sp]; bv_omega
  have ha410 : sp + 0x410#64 = (sp + 0x400#64) + 0x10#64 := by dsimp [sp]; bv_omega
  have ha420 : sp + 0x420#64 = (sp + 0x400#64) + 0x20#64 := by dsimp [sp]; bv_omega
  have ha430 : sp + 0x430#64 = (sp + 0x400#64) + 0x30#64 := by dsimp [sp]; bv_omega
  rw [ha3a0, ha3c0, ha3e0, ha410, ha420, ha430]
  refine reaches_eq_frame (merge_buf128_copy_h2 (sp + 0x380#64) (by dsimp [sp]; bv_omega) hbuf128)
    (by sep_perm) ?_
  refine reaches_eq_frame (merge_st64_copy_h2 (sp + 0x400#64) (by dsimp [sp]; bv_omega)
    (compress512_sha512StateBytes_length st)) (by sep_perm) ?_
  have hsplit_buf380 :
      ptsTo (sp + 0x380#64) .full buf128 =
      (ptsTo (sp + 0x380#64) .full rem ∗
       ptsTo ((sp + 0x380#64) + BitVec.ofNat 64 rem.length) .full bufPad ∗
       ptsTo ((sp + 0x380#64) + 0x7f#64) .full [BitVec.ofNat 8 rem.length]) := by
    rw [← sepConj_assoc,
        ptsTo_merge_at (sp + 0x380#64) .full rem bufPad rem.length rfl
          (by rw [hpad_len]; dsimp [sp]; bv_omega),
        ptsTo_merge_at (sp + 0x380#64) .full (rem ++ bufPad) _ 127
          (by simp [hpad_len]; omega) (by simp)]
  refine reaches_eq_frame hsplit_buf380 (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq ((sp + 0x380#64) + BitVec.ofNat 64 rem.length)
    bufPad hpad_len) (by sep_perm) ?_
  rw [Carbon.Pure.leBytes128_append 0#64 (BitVec.ofNat 64 blockLen)]
  have hsplit_cnt :
      ptsTo (sp + 0x440#64) .full (leBytes64 (BitVec.ofNat 64 blockLen) ++ leBytes64 0#64) =
      (ptsToU64 ((sp + 0x380#64) + 0xc0#64) .full (BitVec.ofNat 64 blockLen) ∗
       ptsToU64 ((sp + 0x380#64) + 0xc8#64) .full (BitVec.ofNat 64 (blockLen / 2 ^ 64))) := by
    rw [hbl_div]
    have ha440 : sp + 0x440#64 = (sp + 0x380#64) + 0xc0#64 := by dsimp [sp]; bv_omega
    have ha448 : (sp + 0x380#64) + 0xc8#64 = ((sp + 0x380#64) + 0xc0#64) + 8#64 := by
      dsimp [sp]; bv_omega
    rw [ha440, ha448]; unfold ptsToU64
    exact ptsTo_append (by simp)
  refine reaches_eq_frame hsplit_cnt (by sep_perm) ?_
  have hpack_hasher :
      (ptsTo (sp + 0x380#64) .full rem ∗
       ptsToUninit ((sp + 0x380#64) + BitVec.ofNat 64 rem.length) (127 - rem.length) ∗
       ptsTo ((sp + 0x380#64) + 0x7f#64) .full [BitVec.ofNat 8 rem.length] ∗
       ptsTo (sp + 0x400#64) .full (sha512StateBytes st) ∗
       ptsToU64 ((sp + 0x380#64) + 0xc0#64) .full (BitVec.ofNat 64 blockLen) ∗
       ptsToU64 ((sp + 0x380#64) + 0xc8#64) .full (BitVec.ofNat 64 (blockLen / 2 ^ 64))) ⊢
      Sha512HasherAt (sp + 0x380#64) rem st blockLen := by
    unfold Sha512HasherAt ptsToU8
    have ha400 : sp + 0x400#64 = (sp + 0x380#64) + 0x80#64 := by dsimp [sp]; bv_omega
    rw [ha400]
    exact pure_sepConj_intro_left ⟨by dsimp [sp]; bv_omega, hrem_lt, hbl_lt⟩ (by sep_perm)
  sep_rw [hpack_hasher]
  -- Call Scalar::from_hash::<Sha512> (+0x03c0) -> h at sp + 0x360
  sym_call (scalar_from_hash_sha512_atom_ok hpl (sp + 0x360#64) (sp + 0x380#64)
    rem st blockLen (stackNeed := 4608) (by decide) hctx hhw_bit hhwcap)
  have hsimd := step_simd hcs hsimd
  have hh_eq_digest :
      scalarFromSha512State st rem blockLen =
        natToLeBytes 32 (leBytesToNat (sha512DigestBytes fullData) % edOrderL) := by
    unfold scalarFromSha512State
    dsimp only [st, rem, blockLen]
    have hlen_tot : fullData.length / 128 * 128 +
        (fullData.drop (128 * (fullData.length / 128))).length = fullData.length := by
      simp; omega
    rw [hlen_tot, sha512Streaming_eq_sha512DigestBytes fullData]
  rw [hh_eq_digest]
  set h := natToLeBytes 32 (leBytesToNat (sha512DigestBytes fullData) % edOrderL)
  have hh_len : h.length = 32 := by unfold h; simp [natToLeBytes]
  have hh_lt : leBytesToNat h < edOrderL := natToLeBytes_mod_edOrderL_lt _
  -- Demote old hash2 copy at sp + 0x290..0x360
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 0x290#64) buf128 hbuf128) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 0x310#64) (sha512StateBytes st)
    (compress512_sha512StateBytes_length st)) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 0x350#64)
    (leBytes64 (BitVec.ofNat 64 blockLen) ++ leBytes64 0#64)
    (show (leBytes64 (BitVec.ofNat 64 blockLen) ++ leBytes64 0#64).length = 16 by rfl))
    (by sep_perm) ?_
  -- Split [sp+0x380..0x450) (208 B) -> 32 (copy slot) + 176
  split_uninit sp 896 32 176
  -- Split [sp+0x450..0x4d0) (128 B) -> 32 (s) + 32 (ha) + 64 (tail)
  split_uninit sp 1104 32 96
  split_uninit sp 1136 32 64
  -- Step +0x03c4..+0x03d8: copy a to sp + 0x380, call <Scalar as Mul>::mul -> ha at sp + 0x470
  sym_block to 0x3d8
  rw [leBytes128_pair32 (xeddsaScalarA_length sk)]
  have hfp_sub60 : (sp + 0x4d0#64) - 0x60#64 = sp + 0x470#64 := by dsimp [sp]; bv_omega
  rw [hfp_sub60]
  sym_call ((curve25519_holds hpl.curve25519).scalar_val_mul_ok
    (sp + 0x360#64) (sp + 0x380#64) (sp + 0x470#64) .full .full h (xeddsaScalarA sk)
    (ctx_curve25519 hctx))
  have hsimd := step_simd hcs hsimd
  set ha := natToLeBytes 32 ((leBytesToNat h * leBytesToNat (xeddsaScalarA sk)) % edOrderL)
  have hha_len : ha.length = 32 := by unfold ha; simp [natToLeBytes]
  have hha_lt : leBytesToNat ha < edOrderL := natToLeBytes_mod_edOrderL_lt _
  -- Demote a copy at sp + 0x380 so r can be copied into it
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 0x380#64) (xeddsaScalarA sk)
    (xeddsaScalarA_length sk)) (by sep_perm) ?_
  -- Step +0x03dc..+0x03f0: copy r to sp + 0x380, call <Scalar as Add>::add -> s at sp + 0x450
  sym_block to 0x3f0
  rw [leBytes128_pair32 (xeddsaNonceR_length sk msg tape)]
  have hfp_sub80 : (sp + 0x4d0#64) - 0x80#64 = sp + 0x450#64 := by dsimp [sp]; bv_omega
  rw [hfp_sub80, hfp_sub60]
  sym_call ((curve25519_holds hpl.curve25519).scalar_val_add_ok
    (sp + 0x470#64) (sp + 0x380#64) (sp + 0x450#64) .full .full ha r
    (ctx_curve25519 hctx))
  have hsimd := step_simd hcs hsimd
  -- Demote dead intermediates (a, r, h, r-copy, ha) and merge uninit ranges before +0x03f4
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 0x0a0#64) (xeddsaScalarA sk) ha_len) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 0x250#64) r hr_len) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 0x360#64) h hh_len) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 0x380#64) r hr_len) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 0x470#64) ha hha_len) (by sep_perm) ?_
  have hm_060 :
      (ptsToUninit (sp + 0x060#64) 0x040 ∗ ptsToUninit (sp + 0x0a0#64) 32 ∗
       ptsToUninit (sp + 0x0c0#64) 0x190 ∗ ptsToUninit (sp + 0x250#64) 32) =
      ptsToUninit (sp + 0x060#64) 0x210 := by
    have h1 := uninit_split_at sp 0x060 0x040 0x1d0 (by omega)
    have h2 := uninit_split_at sp 0x0a0 32 0x1b0 (by omega)
    have h3 := uninit_split_at sp 0x0c0 0x190 32 (by omega)
    rw [h1, h2, h3]
  have hm_290 :
      (ptsToUninit (sp + 0x290#64) 128 ∗ ptsToUninit (sp + 0x310#64) 64 ∗
       ptsToUninit (sp + 0x350#64) 16 ∗ ptsToUninit (sp + 0x360#64) 32 ∗
       ptsToUninit (sp + 0x380#64) 32 ∗ ptsToUninit (sp + 0x3a0#64) 176) =
      ptsToUninit (sp + 0x290#64) 0x1c0 := by
    have h1 := uninit_split_at sp 0x290 128 320 (by omega)
    have h2 := uninit_split_at sp 0x310 64 256 (by omega)
    have h3 := uninit_split_at sp 0x350 16 240 (by omega)
    have h4 := uninit_split_at sp 0x360 32 208 (by omega)
    have h5 := uninit_split_at sp 0x380 32 176 (by omega)
    rw [h1, h2, h3, h4, h5]
  have hm_470 :
      (ptsToUninit (sp + 0x470#64) 32 ∗ ptsToUninit (sp + 0x490#64) 64) =
      ptsToUninit (sp + 0x470#64) 0x060 :=
    (uninit_split_at sp 0x470 32 64 (by omega)).symm
  refine reaches_eq_frame hm_060 (by sep_perm) ?_
  refine reaches_eq_frame hm_290 (by sep_perm) ?_
  refine reaches_eq_frame hm_470 (by sep_perm) ?_
  sym_bind_regs rb3f4
  refine Reaches.mono_pre ?_
    (xeddsa_pack_epilogue_3f4_ok (rb0 := rb0) (rb := rb3f4)
      hpl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte
      hctx hpool hstack hsp h1328 houtBnd hmsg_bit
      rfl rfl rfl rfl rfl hsimd)
  dsimp only [ha, h, fullData, capR, r]
  sep_perm

/-! ## 4. Hash-2 Tail Remainder Join Point (`+0x0364 → +0x0378`) -/

set_option maxHeartbeats 400000 in
private theorem xeddsa_hash2_tail_364_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
    (hpl : KeygenCryptoPlacement pl)
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
    (hpool : ctx ⊢ deserPoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte)
    (hhw_bit : (hwcapVal &&& 2228224#64) ≠ 0#64)
    (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCalleeSpec hwcapVal 32 emp emp))
    {γ : GName} {gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat}
    {dqSk dqMsg dqTape : Dfrac}
    {outResultPtr privKeyPtr msgPtr coinsPtr nextPtr : BitVec 64}
    {sk : PrivateKey} {msg tape : List (BitVec 8)} {stackNeed : Nat}
    {rb0 rb : MachineRegs} {R : SepProp}
    (hstack : 8192 ≤ stackNeed) (hsp : rb0.sp.toNat % 16 = 0)
    (h1328 : 0x530 ≤ rb0.sp.toNat)
    (houtBnd : outResultPtr.toNat + 24 ≤ 2 ^ 64)
    (hmsg64 : 64 ≤ msg.length) (hmsgLt : msg.length < 2 ^ 61)
    (hmsgBnd : msgPtr.toNat + msg.length ≤ 2 ^ 64)
    (hmsg_bit : 8 * (128 + msg.length) < 2 ^ 64)
    (hsp_rb : rb.sp = rb0.sp - 0x530#64) (hfp_rb : rb.x29 = rb0.sp - 0x60#64)
    (hx19 : rb.x19 = outResultPtr)
    (hx20 : rb.x20 = BitVec.ofNat 64 ((msg.length - 64) % 128))
    (hx21 : rb.x21 = msgPtr + 0x40#64)
    (hx22 : rb.x22 = rb0.sp - 0xe0#64)
    (hx23 : rb.x23 = ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64)
    (hx25 : rb.x25 = BitVec.ofNat 64 (128 * ((msg.length - 64) / 128)))
    (hsimd : Simd8Eq rb rb0) :
    let sp := rb0.sp - 0x530#64
    let r := xeddsaNonceR sk msg tape
    let capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
    let nb := (msg.length - 64) / 128
    let st0 := sha512CompressState sha512IV (capR ++ xeddsaCapA sk ++ msg.take 64)
    let st := (chunks128 nb ((msg.drop 64).take (128 * nb))).foldl sha512CompressState st0
    let nowLen := min tape.length 64
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x364#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (stackNeed - 0x530) ∗
       ptsToUninit sp 0x040 ∗
       ptsTo (sp + 0x040#64) .full (clampScalarBytes sk.bytes.toList) ∗
       ptsToUninit (sp + 0x060#64) 0x040 ∗
       ptsTo (sp + 0x0a0#64) .full (xeddsaScalarA sk) ∗
       ptsToUninit (sp + 0x0c0#64) 0x190 ∗
       ptsTo (sp + 0x250#64) .full r ∗
       ptsTo (sp + 0x270#64) .full capR ∗
       ptsToUninit (sp + 0x290#64) 127 ∗
       ptsTo (sp + 0x30f#64) .full [0#8] ∗
       ptsTo (sp + 0x310#64) .full (sha512StateBytes st) ∗
       ptsTo (sp + 0x350#64) .full (leBytes64 (BitVec.ofNat 64 (1 + nb)) ++ leBytes64 0#64) ∗
       ptsToUninit (sp + 0x360#64) 0x170 ∗
       xeddsaSaveArea rb0.sp rb0 ∗
       ptsToUninit outResultPtr 24 ∗
       PrivateKeyAt privKeyPtr dqSk sk ∗
       ptsTo msgPtr dqMsg msg ∗
       ptsTo nextPtr dqTape (tape.take nowLen) ∗
       CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen) ∗
       Sha512HwStorageInv pl ∗
       DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
         (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64) ∗ R)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        (sepExists fun rb' : MachineRegs =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          ctx ∗ regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
          (xeddsaSignMultipartSpec γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
            dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape
            stackNeed).post rb0 rb' ∗ R)) := by
  dsimp only
  have hcode : ctx ⊢ CodeAtomLoaded xeddsaSignMultipartAtom pl := ctx_code_xeddsa hctx
  have v374 := hpl.ven_xeddsa_none (off := 0x0374)
  have hsp_lt := rb0.sp.isLt
  set sp := rb0.sp - 0x530#64
  have hsp_bnd : sp.toNat + 0x530 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  set r := xeddsaNonceR sk msg tape
  set capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
  have hcapR_len : capR.length = 32 := encodeEd_len _
  set nb := (msg.length - 64) / 128
  set remLen := (msg.length - 64) % 128
  have hrem_lt : remLen < 128 := Nat.mod_lt _ (by decide)
  have hk_le : 64 + 128 * nb ≤ msg.length := by omega
  have hrb : { rb with
      sp := sp, x29 := rb0.sp - 0x60#64, x19 := outResultPtr,
      x20 := BitVec.ofNat 64 remLen, x21 := msgPtr + 0x40#64,
      x22 := rb0.sp - 0xe0#64,
      x23 := ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64,
      x25 := BitVec.ofNat 64 (128 * nb) } = rb := by
    dsimp only [sp] at hsp_rb ⊢
    rw [← hsp_rb, ← hfp_rb, ← hx19, ← hx20, ← hx21, ← hx22, ← hx23, ← hx25]
  rw [← hrb]
  -- Split msg at 64 + 128 * nb for tail memcpy
  have hmsg_split : ptsTo msgPtr dqMsg msg =
      (ptsTo msgPtr dqMsg (msg.take (64 + 128 * nb)) ∗
       ptsTo (msgPtr + BitVec.ofNat 64 (64 + 128 * nb)) dqMsg (msg.drop (64 + 128 * nb))) :=
    ptsTo_split_k msgPtr dqMsg msg (64 + 128 * nb) hk_le hmsgBnd
  refine reaches_eq_frame hmsg_split (by sep_perm) ?_
  -- Split ptsToUninit (sp + 0x290#64) 127 into remLen + (127 - remLen)
  have hu_rem : ptsToUninit (sp + 0x290#64) 127 =
      (ptsToUninit (sp + 0x290#64) remLen ∗
       ptsToUninit ((sp + 0x290#64) + BitVec.ofNat 64 remLen) (127 - remLen)) := by
    have h1 := ptsToUninit_add (addr := sp + 0x290#64) (m := remLen) (n := 127 - remLen)
      (by dsimp [sp]; bv_omega)
    rwa [show remLen + (127 - remLen) = 127 by omega] at h1
  refine reaches_eq_frame hu_rem (by sep_perm) ?_
  -- Step +0x0364..+0x0370 and call memcpy (+0x0374)
  sym_block to 0x374
  have hrem_toNat : (BitVec.ofNat 64 remLen).toNat = remLen := by simp; omega
  have htrunc_rem : (BitVec.ofNat 64 remLen).truncate 8 = BitVec.ofNat 8 remLen := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [htrunc_rem]
  have htail_len : (msg.drop (64 + 128 * nb)).length = (BitVec.ofNat 64 remLen).toNat := by
    rw [hrem_toNat]; simp [remLen]; omega
  rw [← hrem_toNat]
  sym_call (memcpy_from_ctx hpl hctx dqMsg (msg.drop (64 + 128 * nb)))
  have hsimd := step_simd hcs hsimd
  rw [hrem_toNat]
  -- Re-merge msg
  refine reaches_eq_frame hmsg_split.symm (by sep_perm) ?_
  -- Bridge streaming state to fullData = capR ++ capA ++ msg
  have ⟨hnblk, hst_eq, hrem_eq⟩ :=
    sha512Stream0_ge64_eq hcapR_len (xeddsaCapA_length sk) hmsg64 sha512IV
  have hdrop_eq : msg.drop (64 + 128 * nb) = (capR ++ xeddsaCapA sk ++ msg).drop
      (128 * ((capR ++ xeddsaCapA sk ++ msg).length / 128)) := by
    rw [← hrem_eq, List.drop_drop]
  have hremLen_eq : remLen =
      ((capR ++ xeddsaCapA sk ++ msg).drop
        (128 * ((capR ++ xeddsaCapA sk ++ msg).length / 128))).length := by
    rw [← hdrop_eq]; simp [remLen]; omega
  rw [← hnblk, hst_eq, hdrop_eq, hremLen_eq]
  sym_bind_regs rb378
  refine Reaches.mono_pre ?_
    (xeddsa_finalize_378_ok (rb0 := rb0) (rb := rb378)
      hpl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte
      hctx hpool hhw_bit hhwcap hstack hsp h1328 houtBnd hmsg_bit
      rfl rfl rfl rfl rfl hsimd)
  dsimp only [capR, r]
  sep_perm

/-! ## 4b. Post-First-Compress512 Continuation (`+0x0328 → +0x0364`, opaque `st0`) -/

set_option maxHeartbeats 400000 in
private theorem xeddsa_hash2_ge64_328_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
    (hpl : KeygenCryptoPlacement pl)
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
    (hpool : ctx ⊢ deserPoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte)
    (hhw_bit : (hwcapVal &&& 2228224#64) ≠ 0#64)
    (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCalleeSpec hwcapVal 32 emp emp))
    {γ : GName} {gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat}
    {dqSk dqMsg dqTape : Dfrac}
    {outResultPtr privKeyPtr msgPtr coinsPtr nextPtr : BitVec 64}
    {sk : PrivateKey} {msg tape : List (BitVec 8)} {stackNeed : Nat}
    {rb0 rb : MachineRegs} {R : SepProp}
    (st0 : List.Vector (BitVec 64) 8)
    (hst0 : st0 = sha512CompressState sha512IV
      (encodeEd (edSmul (leBytesToNat (xeddsaNonceR sk msg tape)) edBasepoint) ++
        xeddsaCapA sk ++ msg.take 64))
    (hstack : 8192 ≤ stackNeed) (hsp : rb0.sp.toNat % 16 = 0)
    (h1328 : 0x530 ≤ rb0.sp.toNat)
    (houtBnd : outResultPtr.toNat + 24 ≤ 2 ^ 64)
    (hmsg64 : 64 ≤ msg.length) (hmsgLt : msg.length < 2 ^ 61)
    (hmsgBnd : msgPtr.toNat + msg.length ≤ 2 ^ 64)
    (hmsg_bit : 8 * (128 + msg.length) < 2 ^ 64)
    (hsp_rb : rb.sp = rb0.sp - 0x530#64) (hfp_rb : rb.x29 = rb0.sp - 0x60#64)
    (hx19 : rb.x19 = outResultPtr) (hx20 : rb.x20 = BitVec.ofNat 64 msg.length)
    (hx21 : rb.x21 = msgPtr + 0x40#64) (hx22 : rb.x22 = rb0.sp - 0xe0#64)
    (hx23 : rb.x23 = ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64)
    (hx24 : rb.x24 = (rb0.sp - 0x530#64) + 0x290#64)
    (hsimd : Simd8Eq rb rb0) :
    let sp := rb0.sp - 0x530#64
    let r := xeddsaNonceR sk msg tape
    let capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
    let nowLen := min tape.length 64
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x328#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (stackNeed - 0x530) ∗
       ptsToUninit sp 0x040 ∗
       ptsTo (sp + 0x040#64) .full (clampScalarBytes sk.bytes.toList) ∗
       ptsToUninit (sp + 0x060#64) 0x040 ∗
       ptsTo (sp + 0x0a0#64) .full (xeddsaScalarA sk) ∗
       ptsToUninit (sp + 0x0c0#64) 0x190 ∗
       ptsTo (sp + 0x250#64) .full r ∗
       ptsTo (sp + 0x270#64) .full capR ∗
       ptsToUninit (sp + 0x290#64) 128 ∗
       sha512StateAt (sp + 0x310#64) .full st0 ∗
       ptsTo (sp + 0x350#64) .full (leBytes64 1#64) ∗
       ptsTo (sp + 0x358#64) .full (leBytes64 0#64) ∗
       ptsToUninit (sp + 0x360#64) 0x170 ∗
       xeddsaSaveArea rb0.sp rb0 ∗
       ptsToUninit outResultPtr 24 ∗
       PrivateKeyAt privKeyPtr dqSk sk ∗
       ptsTo msgPtr dqMsg msg ∗
       ptsTo nextPtr dqTape (tape.take nowLen) ∗
       CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen) ∗
       Sha512HwStorageInv pl ∗
       DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
         (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64) ∗ R)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        (sepExists fun rb' : MachineRegs =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          ctx ∗ regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
          (xeddsaSignMultipartSpec γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
            dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape
            stackNeed).post rb0 rb' ∗ R)) := by
  dsimp only
  have hcode : ctx ⊢ CodeAtomLoaded xeddsaSignMultipartAtom pl := ctx_code_xeddsa hctx
  have v360 := hpl.ven_xeddsa_none (off := 0x0360)
  have hsp_lt := rb0.sp.isLt
  set sp := rb0.sp - 0x530#64
  have hsp_bnd : sp.toNat + 0x530 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  set r := xeddsaNonceR sk msg tape
  set capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
  have hrb : { rb with
      sp := sp, x29 := rb0.sp - 0x60#64, x19 := outResultPtr,
      x20 := BitVec.ofNat 64 msg.length, x21 := msgPtr + 0x40#64,
      x22 := rb0.sp - 0xe0#64,
      x23 := ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64,
      x24 := sp + 0x290#64 } = rb := by
    dsimp only [sp] at hsp_rb hx24 ⊢
    rw [← hx24, ← hsp_rb, ← hfp_rb, ← hx19, ← hx20, ← hx21, ← hx22, ← hx23]
  rw [← hrb]
  split_uninit sp 656 127 1
  sym_block to 0x33c
  have hsub64 : BitVec.ofNat 64 msg.length - 0x40#64 = BitVec.ofNat 64 (msg.length - 64) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [hsub64, bv_lsr7_eq (by omega : msg.length - 64 < 2 ^ 61),
      bv_and_align128_eq (by omega : msg.length - 64 < 2 ^ 61),
      bv_and_mod128_eq (by omega : msg.length - 64 < 2 ^ 61)]
  set nb := (msg.length - 64) / 128
  -- Branch +0x033c: cbz x2, +0x0364
  sym_branch hcbz
  · -- nb = 0: jump directly to +0x0364
    have hnb0 : nb = 0 := by
      have h1 : (BitVec.ofNat 64 nb).toNat = (0#64 : BitVec 64).toNat :=
        congrArg BitVec.toNat (beq_iff_eq.mp hcbz)
      simp only [BitVec.toNat_ofNat] at h1; omega
    have hm_cnt1 :
        (ptsTo (sp + 0x350#64) .full (leBytes64 1#64) ∗
         ptsTo (sp + 0x358#64) .full (leBytes64 0#64)) =
        ptsTo (sp + 0x350#64) .full (leBytes64 (BitVec.ofNat 64 (1 + nb)) ++ leBytes64 0#64) := by
      have ha358 : sp + 0x358#64 = (sp + 0x350#64) + 8#64 := by dsimp [sp]; bv_omega
      rw [ha358, hnb0, ptsTo_merge_at (sp + 0x350#64) .full _ _ 8 rfl (by decide)]
    refine reaches_eq_frame hm_cnt1 (by sep_perm) ?_
    dsimp only [sha512StateAt]
    have hst_nb0 : (chunks128 nb ((msg.drop 64).take (128 * nb))).foldl sha512CompressState st0 =
        st0 := by rw [hnb0, chunks128_zero]; rfl
    rw [← hst_nb0, hst0]
    sym_bind_regs rb364
    refine Reaches.mono_pre ?_
      (xeddsa_hash2_tail_364_ok (rb0 := rb0) (rb := rb364)
        hpl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte
        hctx hpool hhw_bit hhwcap hstack hsp h1328 houtBnd hmsg64 hmsgLt hmsgBnd hmsg_bit
        rfl rfl rfl rfl rfl rfl rfl rfl hsimd)
    dsimp only [nb, capR, r]
    sep_perm
  · -- 1 ≤ nb: increment block_len by nb and call compress512 (+0x0360)
    sym_block to 0x360
    have hcc : decide (1 + (BitVec.ofNat 64 nb).toNat < 18446744073709551616) = true := by
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nb < 2 ^ 64)]
      exact decide_eq_true (by omega)
    have hadd1 : 1#64 + BitVec.ofNat 64 nb = BitVec.ofNat 64 (1 + nb) := by
      rw [← BitVec.ofNat_add]
    rw [hcc, show (if true = true then (0#64 : BitVec 64) else 1#64) = 0#64 from rfl, hadd1]
    have hmsg_split64 : ptsTo msgPtr dqMsg msg =
        (ptsTo msgPtr dqMsg (msg.take 64) ∗ ptsTo (msgPtr + 64#64) dqMsg (msg.drop 64)) :=
      ptsTo_split_k msgPtr dqMsg msg 64 hmsg64 hmsgBnd
    refine reaches_eq_frame hmsg_split64 (by sep_perm) ?_
    have hmid_split : ptsTo (msgPtr + 64#64) dqMsg (msg.drop 64) =
        (ptsTo (msgPtr + 64#64) dqMsg ((msg.drop 64).take (128 * nb)) ∗
         ptsTo ((msgPtr + 64#64) + BitVec.ofNat 64 (128 * nb)) dqMsg
           ((msg.drop 64).drop (128 * nb))) :=
      ptsTo_split_k (msgPtr + 64#64) dqMsg (msg.drop 64) (128 * nb)
        (by simp [nb]; omega) (by simp; bv_omega)
    refine reaches_eq_frame hmid_split (by sep_perm) ?_
    have hmid_len : ((msg.drop 64).take (128 * nb)).length = 128 * nb := by simp [nb]; omega
    sym_call (compress512_sym_ok hpl.compress512 (ctx_compress512 hctx) hhw_bit hhwcap
      (sp + 0x310#64) (msgPtr + 64#64) dqMsg st0 ((msg.drop 64).take (128 * nb)) nb)
    have hsimd := step_simd hcs hsimd
    dsimp only [sha512StateAt]
    rw [chunks128_spec_eq hmid_len, hst0]
    refine reaches_eq_frame hmid_split.symm (by sep_perm) ?_
    refine reaches_eq_frame hmsg_split64.symm (by sep_perm) ?_
    have hm_cnt2 :
        (ptsTo (sp + 0x350#64) .full (leBytes64 (BitVec.ofNat 64 (1 + nb))) ∗
         ptsTo (sp + 0x358#64) .full (leBytes64 0#64)) =
        ptsTo (sp + 0x350#64) .full (leBytes64 (BitVec.ofNat 64 (1 + nb)) ++ leBytes64 0#64) := by
      have ha358 : sp + 0x358#64 = (sp + 0x350#64) + 8#64 := by dsimp [sp]; bv_omega
      rw [ha358, ptsTo_merge_at (sp + 0x350#64) .full _ _ 8 rfl (by simp)]
    refine reaches_eq_frame hm_cnt2 (by sep_perm) ?_
    sym_bind_regs rb364
    refine Reaches.mono_pre ?_
      (xeddsa_hash2_tail_364_ok (rb0 := rb0) (rb := rb364)
        hpl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte
        hctx hpool hhw_bit hhwcap hstack hsp h1328 houtBnd hmsg64 hmsgLt hmsgBnd hmsg_bit
        rfl rfl rfl rfl rfl rfl rfl rfl hsimd)
    dsimp only [nb, capR, r]
    sep_perm

/-! ## 4c. Branch Stages (`+0x02f8 → +0x0328`, `+0x02dc → +0x0378`, `+0x028c → +0x02d8`) -/

set_option maxHeartbeats 400000 in
private theorem xeddsa_hash2_ge64_2f8_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
    (hpl : KeygenCryptoPlacement pl)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
    (hhw_bit : (hwcapVal &&& 2228224#64) ≠ 0#64)
    (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCalleeSpec hwcapVal 32 emp emp))
    {dqMsg : Dfrac} {outResultPtr msgPtr : BitVec 64}
    {sk : PrivateKey} {msg tape : List (BitVec 8)} {stackNeed : Nat}
    {rb0 rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hstack : 8192 ≤ stackNeed) (hsp : rb0.sp.toNat % 16 = 0)
    (h1328 : 0x530 ≤ rb0.sp.toNat)
    (hmsg64 : 64 ≤ msg.length)
    (hmsgBnd : msgPtr.toNat + msg.length ≤ 2 ^ 64)
    (hsp_rb : rb.sp = rb0.sp - 0x530#64) (hfp_rb : rb.x29 = rb0.sp - 0x60#64)
    (hx19 : rb.x19 = outResultPtr) (hx20 : rb.x20 = BitVec.ofNat 64 msg.length)
    (hx21 : rb.x21 = msgPtr) (hx22 : rb.x22 = rb0.sp - 0xe0#64)
    (hx23 : rb.x23 = ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64)
    (hx24 : rb.x24 = (rb0.sp - 0x530#64) + 0x290#64)
    (hsimd : Simd8Eq rb rb0)
    (hcont :
      let sp := rb0.sp - 0x530#64
      let capR := encodeEd (edSmul (leBytesToNat (xeddsaNonceR sk msg tape)) edBasepoint)
      ∀ rb328 : MachineRegs,
        rb328.sp = sp → rb328.x29 = rb0.sp - 0x60#64 →
        rb328.x19 = outResultPtr → rb328.x20 = BitVec.ofNat 64 msg.length →
        rb328.x21 = msgPtr + 0x40#64 → rb328.x22 = rb0.sp - 0xe0#64 →
        rb328.x23 = ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64 →
        rb328.x24 = sp + 0x290#64 →
        Simd8Eq rb328 rb0 →
        Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x328#64)
          (ctx ∗ regsOwn rb328 ∗ StackBelow sp (stackNeed - 0x530) ∗
           ptsToUninit (sp + 0x290#64) 128 ∗
           sha512StateAt (sp + 0x310#64) .full
             (sha512CompressState sha512IV (capR ++ xeddsaCapA sk ++ msg.take 64)) ∗
           ptsTo (sp + 0x350#64) .full (leBytes64 1#64) ∗
           ptsTo (sp + 0x358#64) .full (leBytes64 0#64) ∗
           ptsTo msgPtr dqMsg msg ∗
           Sha512HwStorageInv pl ∗ R) post) :
    let sp := rb0.sp - 0x530#64
    let capR := encodeEd (edSmul (leBytesToNat (xeddsaNonceR sk msg tape)) edBasepoint)
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x2f8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (stackNeed - 0x530) ∗
       ptsTo (sp + 0x290#64) .full (capR ++ xeddsaCapA sk) ∗
       ptsToUninit (sp + 0x2d0#64) 64 ∗
       ptsTo (sp + 0x310#64) .full (sha512StateBytes sha512IV) ∗
       ptsTo (sp + 0x350#64) .full (leBytes64 0#64) ∗
       ptsTo (sp + 0x358#64) .full (leBytes64 0#64) ∗
       ptsTo msgPtr dqMsg msg ∗
       Sha512HwStorageInv pl ∗ R) post := by
  dsimp only
  have hcode : ctx ⊢ CodeAtomLoaded xeddsaSignMultipartAtom pl := ctx_code_xeddsa hctx
  have v324 := hpl.ven_xeddsa_none (off := 0x0324)
  have hsp_lt := rb0.sp.isLt
  set sp := rb0.sp - 0x530#64
  have hsp_bnd : sp.toNat + 0x530 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  set r := xeddsaNonceR sk msg tape
  set capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
  have hcapR_len : capR.length = 32 := encodeEd_len _
  have hrb : { rb with
      sp := sp, x29 := rb0.sp - 0x60#64, x19 := outResultPtr,
      x20 := BitVec.ofNat 64 msg.length, x21 := msgPtr,
      x22 := rb0.sp - 0xe0#64,
      x23 := ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64,
      x24 := sp + 0x290#64 } = rb := by
    dsimp only [sp] at hsp_rb hx24 ⊢
    rw [← hx24, ← hsp_rb, ← hfp_rb, ← hx19, ← hx20, ← hx21, ← hx22, ← hx23]
  rw [← hrb]
  split_uninit sp 720 32 32
  have hmsg_split64 : ptsTo msgPtr dqMsg msg =
      (ptsTo msgPtr dqMsg (msg.take 64) ∗ ptsTo (msgPtr + 64#64) dqMsg (msg.drop 64)) :=
    ptsTo_split_k msgPtr dqMsg msg 64 hmsg64 hmsgBnd
  refine reaches_eq_frame hmsg_split64 (by sep_perm) ?_
  have htake64_len : (msg.take 64).length = 64 := by simp; omega
  sym_block to 0x324
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl,
      readSlice_pair32 0 (by omega), readSlice_pair32 32 (by omega), List.drop_zero,
      List.take_of_length_le (by simp [htake64_len] : ((msg.take 64).drop 32).length ≤ 32)]
  set blk0 := capR ++ xeddsaCapA sk ++ msg.take 64
  have hblk0_len : blk0.length = 128 := by simp [blk0, hcapR_len, xeddsaCapA_length, htake64_len]
  have hm_blk0 :
      (ptsTo (sp + 0x290#64) .full (capR ++ xeddsaCapA sk) ∗
       ptsTo (sp + 0x2d0#64) .full ((msg.take 64).take 32) ∗
       ptsTo (sp + 0x2f0#64) .full ((msg.take 64).drop 32)) =
      ptsTo (sp + 0x290#64) .full blk0 := by
    have ha2d0 : sp + 0x2d0#64 = (sp + 0x290#64) + 64#64 := by dsimp [sp]; bv_omega
    have ha2f0 : sp + 0x2f0#64 = (sp + 0x290#64) + 96#64 := by dsimp [sp]; bv_omega
    rw [ha2d0, ha2f0, ← sepConj_assoc,
        ptsTo_merge_at (sp + 0x290#64) .full (capR ++ xeddsaCapA sk) _ 64
          (by simp [hcapR_len, xeddsaCapA_length]) (by simp [htake64_len]),
        ptsTo_merge_at (sp + 0x290#64) .full _ _ 96
          (by simp [hcapR_len, xeddsaCapA_length, htake64_len]) (by simp [htake64_len])]
    congr 1; simp only [blk0, List.append_assoc, List.take_append_drop]
  refine reaches_eq_frame hm_blk0 (by sep_perm) ?_
  have hst_at : ptsTo (sp + 0x310#64) .full (sha512StateBytes sha512IV) =
      sha512StateAt (sp + 0x310#64) .full sha512IV := rfl
  rw [hst_at]
  sym_call (compress512_sym_ok hpl.compress512 (ctx_compress512 hctx) hhw_bit hhwcap
    (sp + 0x310#64) (sp + 0x290#64) .full sha512IV blk0 1)
  have hsimd := step_simd hcs hsimd
  rw [chunks128_spec_eq (by omega : blk0.length = 128 * 1), chunks128_one hblk0_len,
      List.foldl_cons, List.foldl_nil]
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 0x290#64) blk0 hblk0_len) (by sep_perm) ?_
  refine reaches_eq_frame hmsg_split64.symm (by sep_perm) ?_
  sym_bind_regs rb328
  refine Reaches.mono_pre ?_
    (hcont rb328 rfl rfl rfl rfl rfl rfl rfl rfl hsimd)
  dsimp only [blk0, capR, r]
  sep_perm

set_option maxHeartbeats 400000 in
private theorem xeddsa_hash2_le63_2dc_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : KeygenCryptoPlacement pl)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
    {dqMsg : Dfrac} {outResultPtr msgPtr : BitVec 64}
    {sk : PrivateKey} {msg tape : List (BitVec 8)} {stackNeed : Nat}
    {rb0 rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (_hstack : 8192 ≤ stackNeed) (hsp : rb0.sp.toNat % 16 = 0)
    (h1328 : 0x530 ≤ rb0.sp.toNat)
    (hmsg63 : msg.length ≤ 63) (hmsgBnd : msgPtr.toNat + msg.length ≤ 2 ^ 64)
    (hsp_rb : rb.sp = rb0.sp - 0x530#64) (hfp_rb : rb.x29 = rb0.sp - 0x60#64)
    (hx19 : rb.x19 = outResultPtr) (hx20 : rb.x20 = BitVec.ofNat 64 msg.length)
    (hx21 : rb.x21 = msgPtr) (hx22 : rb.x22 = rb0.sp - 0xe0#64)
    (hx23 : rb.x23 = ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64)
    (hx24 : rb.x24 = (rb0.sp - 0x530#64) + 0x290#64)
    (hsimd : Simd8Eq rb rb0)
    (hcont :
      let sp := rb0.sp - 0x530#64
      let capR := encodeEd (edSmul (leBytesToNat (xeddsaNonceR sk msg tape)) edBasepoint)
      let fullData := capR ++ xeddsaCapA sk ++ msg
      let blockLen := fullData.length / 128
      let rem := fullData.drop (128 * blockLen)
      let st := (chunks128 blockLen (fullData.take (128 * blockLen))).foldl sha512CompressState sha512IV
      ∀ rb378 : MachineRegs,
        rb378.sp = sp → rb378.x29 = rb0.sp - 0x60#64 →
        rb378.x19 = outResultPtr → rb378.x22 = rb0.sp - 0xe0#64 →
        rb378.x23 = ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64 →
        Simd8Eq rb378 rb0 →
        Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x378#64)
          (ctx ∗ regsOwn rb378 ∗ StackBelow sp (stackNeed - 0x530) ∗
           ptsTo (sp + 0x290#64) .full rem ∗
           ptsToUninit ((sp + 0x290#64) + BitVec.ofNat 64 rem.length) (127 - rem.length) ∗
           ptsTo (sp + 0x30f#64) .full [BitVec.ofNat 8 rem.length] ∗
           ptsTo (sp + 0x310#64) .full (sha512StateBytes st) ∗
           ptsTo (sp + 0x350#64) .full (leBytes64 (BitVec.ofNat 64 blockLen) ++ leBytes64 0#64) ∗
           ptsTo msgPtr dqMsg msg ∗ R) post) :
    let sp := rb0.sp - 0x530#64
    let capR := encodeEd (edSmul (leBytesToNat (xeddsaNonceR sk msg tape)) edBasepoint)
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x2dc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (stackNeed - 0x530) ∗
       ptsTo (sp + 0x290#64) .full (capR ++ xeddsaCapA sk) ∗
       ptsToUninit (sp + 0x2d0#64) 64 ∗
       ptsTo (sp + 0x310#64) .full (sha512StateBytes sha512IV) ∗
       ptsTo (sp + 0x350#64) .full (leBytes64 0#64) ∗
       ptsTo (sp + 0x358#64) .full (leBytes64 0#64) ∗
       ptsTo msgPtr dqMsg msg ∗ R) post := by
  dsimp only
  have hcode : ctx ⊢ CodeAtomLoaded xeddsaSignMultipartAtom pl := ctx_code_xeddsa hctx
  have v2e8 := hpl.ven_xeddsa_none (off := 0x02e8)
  have hsp_lt := rb0.sp.isLt
  set sp := rb0.sp - 0x530#64
  have hsp_bnd : sp.toNat + 0x530 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  set r := xeddsaNonceR sk msg tape
  set capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
  have hcapR_len : capR.length = 32 := encodeEd_len _
  have hrb : { rb with
      sp := sp, x29 := rb0.sp - 0x60#64, x19 := outResultPtr,
      x20 := BitVec.ofNat 64 msg.length, x21 := msgPtr,
      x22 := rb0.sp - 0xe0#64,
      x23 := ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64,
      x24 := sp + 0x290#64 } = rb := by
    dsimp only [sp] at hsp_rb hx24 ⊢
    rw [← hx24, ← hsp_rb, ← hfp_rb, ← hx19, ← hx20, ← hx21, ← hx22, ← hx23]
  rw [← hrb]
  have hu_msg : ptsToUninit (sp + 0x2d0#64) 64 =
      (ptsToUninit (sp + 0x2d0#64) msg.length ∗
       ptsToUninit ((sp + 0x2d0#64) + BitVec.ofNat 64 msg.length) (63 - msg.length) ∗
       ptsToUninit (sp + 0x30f#64) 1) := by
    have ha30f : sp + 0x30f#64 = (sp + 0x2d0#64) + 63#64 := by dsimp [sp]; bv_omega
    have h1 := ptsToUninit_add (addr := sp + 0x2d0#64) (m := 63) (n := 1) (by dsimp [sp]; bv_omega)
    have h2 := ptsToUninit_add (addr := sp + 0x2d0#64) (m := msg.length) (n := 63 - msg.length)
      (by dsimp [sp]; bv_omega)
    rw [show msg.length + (63 - msg.length) = 63 by omega] at h2
    rw [ha30f, h1, h2, sepConj_assoc]
  refine reaches_eq_frame hu_msg (by sep_perm) ?_
  sym_block to 0x2e8
  have hml_toNat : (BitVec.ofNat 64 msg.length).toNat = msg.length := by simp; omega
  rw [← hml_toNat]
  sym_call (memcpy_from_ctx hpl hctx dqMsg msg)
  have hsimd := step_simd hcs hsimd
  sym_open_inv as ⟨_⟩
  rw [hml_toNat]
  sym_block to 0x2f4
  sym_step
  set fullData := capR ++ xeddsaCapA sk ++ msg
  have hfd_len : fullData.length = 64 + msg.length := by
    simp [fullData, hcapR_len, xeddsaCapA_length]; omega
  have hbl0 : fullData.length / 128 = 0 := Nat.div_eq_of_lt (by omega)
  have hrem_eq : fullData.drop (128 * (fullData.length / 128)) = fullData := by
    rw [hbl0]; simp
  have hst_iv : (chunks128 (fullData.length / 128)
      (fullData.take (128 * (fullData.length / 128)))).foldl sha512CompressState sha512IV =
      sha512IV := by rw [hbl0, chunks128_zero]; rfl
  have hm_fd :
      (ptsTo (sp + 0x290#64) .full (capR ++ xeddsaCapA sk) ∗
       ptsTo (sp + 0x2d0#64) .full msg) =
      ptsTo (sp + 0x290#64) .full fullData := by
    have ha2d0' : sp + 0x2d0#64 = (sp + 0x290#64) + 64#64 := by dsimp [sp]; bv_omega
    rw [ha2d0', ptsTo_merge_at (sp + 0x290#64) .full (capR ++ xeddsaCapA sk) msg 64
      (by simp [hcapR_len, xeddsaCapA_length]) (by omega)]
  have hm_cnt0 :
      (ptsTo (sp + 0x350#64) .full (leBytes64 0#64) ∗
       ptsTo (sp + 0x358#64) .full (leBytes64 0#64)) =
      ptsTo (sp + 0x350#64) .full
        (leBytes64 (BitVec.ofNat 64 (fullData.length / 128)) ++ leBytes64 0#64) := by
    have ha358 : sp + 0x358#64 = (sp + 0x350#64) + 8#64 := by dsimp [sp]; bv_omega
    rw [ha358, hbl0, ptsTo_merge_at (sp + 0x350#64) .full _ _ 8 rfl (by decide)]
  refine reaches_eq_frame hm_fd (by sep_perm) ?_
  have ha_rem_pad : (sp + 0x2d0#64) + BitVec.ofNat 64 msg.length =
      (sp + 0x290#64) + BitVec.ofNat 64 fullData.length := by
    rw [hfd_len]; dsimp [sp]; bv_omega
  have hrem_pad_len : 63 - msg.length = 127 - fullData.length := by omega
  rw [ha_rem_pad, hrem_pad_len, orr_w20_64_eq (by omega : msg.length < 64),
      ← hfd_len, ← hrem_eq, ← hst_iv]
  refine reaches_eq_frame hm_cnt0 (by sep_perm) ?_
  sym_bind_regs rb378
  refine Reaches.mono_pre ?_
    (hcont rb378 rfl rfl rfl rfl rfl hsimd)
  dsimp only [fullData, capR, r]
  sep_perm

set_option maxHeartbeats 400000 in
private theorem xeddsa_hash2_reload_2a8_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (_hpl : KeygenCryptoPlacement pl)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
    {outResultPtr msgPtr : BitVec 64}
    {msg capR capA : List (BitVec 8)} {stackNeed : Nat}
    {rb0 rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (_hstack : 8192 ≤ stackNeed) (hsp : rb0.sp.toNat % 16 = 0)
    (h1328 : 0x530 ≤ rb0.sp.toNat) (hmsgLt : msg.length < 2 ^ 61)
    (hcapR_len : capR.length = 32) (hcapA_len : capA.length = 32)
    (hsp_rb : rb.sp = rb0.sp - 0x530#64) (hfp_rb : rb.x29 = rb0.sp - 0x60#64)
    (hx19 : rb.x19 = outResultPtr) (hx20 : rb.x20 = BitVec.ofNat 64 msg.length)
    (hx21 : rb.x21 = msgPtr) (hx22 : rb.x22 = rb0.sp - 0xe0#64)
    (hx23 : rb.x23 = (capA.getD 31 0#8).zeroExtend 64)
    (hsimd : Simd8Eq rb rb0)
    (hge64 :
      let sp := rb0.sp - 0x530#64
      ∀ (_ : 64 ≤ msg.length) (rb' : MachineRegs),
        rb'.sp = sp → rb'.x29 = rb0.sp - 0x60#64 →
        rb'.x19 = outResultPtr → rb'.x20 = BitVec.ofNat 64 msg.length →
        rb'.x21 = msgPtr → rb'.x22 = rb0.sp - 0xe0#64 →
        rb'.x23 = (capA.getD 31 0#8).zeroExtend 64 →
        rb'.x24 = sp + 0x290#64 →
        Simd8Eq rb' rb0 →
        Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x2f8#64)
          (ctx ∗ regsOwn rb' ∗ StackBelow sp (stackNeed - 0x530) ∗
           ptsToUninit sp 0x040 ∗
           ptsToUninit (sp + 0x0c0#64) 0x190 ∗
           ptsTo (sp + 0x270#64) .full capR ∗
           ptsTo (sp + 0x290#64) .full (capR ++ capA) ∗
           ptsToUninit (sp + 0x2d0#64) 64 ∗
           ptsTo (sp + 0x310#64) .full (sha512StateBytes sha512IV) ∗
           ptsTo (sp + 0x350#64) .full (leBytes64 0#64) ∗
           ptsTo (sp + 0x358#64) .full (leBytes64 0#64) ∗
           ptsToUninit (sp + 0x360#64) 0x170 ∗ R) post)
    (hle63 :
      let sp := rb0.sp - 0x530#64
      ∀ (_ : msg.length ≤ 63) (rb' : MachineRegs),
        rb'.sp = sp → rb'.x29 = rb0.sp - 0x60#64 →
        rb'.x19 = outResultPtr → rb'.x20 = BitVec.ofNat 64 msg.length →
        rb'.x21 = msgPtr → rb'.x22 = rb0.sp - 0xe0#64 →
        rb'.x23 = (capA.getD 31 0#8).zeroExtend 64 →
        rb'.x24 = sp + 0x290#64 →
        Simd8Eq rb' rb0 →
        Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x2dc#64)
          (ctx ∗ regsOwn rb' ∗ StackBelow sp (stackNeed - 0x530) ∗
           ptsToUninit sp 0x040 ∗
           ptsToUninit (sp + 0x0c0#64) 0x190 ∗
           ptsTo (sp + 0x270#64) .full capR ∗
           ptsTo (sp + 0x290#64) .full (capR ++ capA) ∗
           ptsToUninit (sp + 0x2d0#64) 64 ∗
           ptsTo (sp + 0x310#64) .full (sha512StateBytes sha512IV) ∗
           ptsTo (sp + 0x350#64) .full (leBytes64 0#64) ∗
           ptsTo (sp + 0x358#64) .full (leBytes64 0#64) ∗
           ptsToUninit (sp + 0x360#64) 0x170 ∗ R) post) :
    let sp := rb0.sp - 0x530#64
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x2a8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (stackNeed - 0x530) ∗
       ptsTo sp .full xeddsaSavedIvBytes ∗
       ptsToUninit (sp + 0x0c0#64) 0x0a0 ∗
       ptsTo (sp + 0x160#64) .full capA ∗
       ptsToUninit (sp + 0x180#64) 0x0d0 ∗
       ptsTo (sp + 0x270#64) .full capR ∗
       ptsToUninit (sp + 0x290#64) 576 ∗ R) post := by
  dsimp only
  have hcode : ctx ⊢ CodeAtomLoaded xeddsaSignMultipartAtom pl := ctx_code_xeddsa hctx
  have hsp_lt := rb0.sp.isLt
  set sp := rb0.sp - 0x530#64
  have hsp_bnd : sp.toNat + 0x530 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have hrb : { rb with
      sp := sp, x29 := rb0.sp - 0x60#64, x19 := outResultPtr,
      x20 := BitVec.ofNat 64 msg.length, x21 := msgPtr, x22 := rb0.sp - 0xe0#64,
      x23 := (capA.getD 31 0#8).zeroExtend 64 } = rb := by
    dsimp only [sp] at hsp_rb ⊢
    rw [← hsp_rb, ← hfp_rb, ← hx19, ← hx20, ← hx21, ← hx22, ← hx23]
  rw [← hrb]
  split_uninit sp 656 32 544
  split_uninit sp 688 32 512
  split_uninit sp 720 64 448
  split_uninit sp 784 32 416
  split_uninit sp 816 32 384
  split_uninit sp 848 8 376
  split_uninit sp 856 8 368
  sym_block to 0x2d8
  rw [leBytes128_pair32 hcapR_len, leBytes128_pair32 hcapA_len]
  refine reaches_bupd_frame (ptsTo_demote_eq sp xeddsaSavedIvBytes xeddsaSavedIvBytes_length)
    (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 0x160#64) capA hcapA_len)
    (by sep_perm) ?_
  have hm_0c0 :
      (ptsToUninit (sp + 0x0c0#64) 0x0a0 ∗ ptsToUninit (sp + 0x160#64) 32 ∗
       ptsToUninit (sp + 0x180#64) 0x0d0) =
      ptsToUninit (sp + 0x0c0#64) 0x190 := by
    have h1 := uninit_split_at sp 0x0c0 0x0a0 0x0f0 (by omega)
    have h2 := uninit_split_at sp 0x160 32 0x0d0 (by omega)
    rw [h1, h2]
  refine reaches_eq_frame hm_0c0 (by sep_perm) ?_
  have hm_iv :
      (ptsTo (sp + 0x310#64) .full
         (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice xeddsaSavedIvBytes 32 32) 16) ++
          leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice xeddsaSavedIvBytes 32 32) 0)) ∗
       ptsTo (sp + 0x330#64) .full
         (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice xeddsaSavedIvBytes 0 32) 16) ++
          leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice xeddsaSavedIvBytes 0 32) 0))) =
      ptsTo (sp + 0x310#64) .full (sha512StateBytes sha512IV) := by
    have ha330 : sp + 0x330#64 = (sp + 0x310#64) + 32#64 := by dsimp [sp]; bv_omega
    rw [ha330, ptsTo_merge_at (sp + 0x310#64) .full _ _ 32 (by simp) (by simp),
        xeddsaSavedIvBytes_restore]
  have hm_RA :
      (ptsTo (sp + 0x290#64) .full capR ∗ ptsTo (sp + 0x2b0#64) .full capA) =
      ptsTo (sp + 0x290#64) .full (capR ++ capA) := by
    have ha2b0 : sp + 0x2b0#64 = (sp + 0x290#64) + 32#64 := by dsimp [sp]; bv_omega
    rw [ha2b0, ptsTo_merge_at (sp + 0x290#64) .full capR capA 32 hcapR_len (by omega)]
  refine reaches_eq_frame hm_iv (by sep_perm) ?_
  refine reaches_eq_frame hm_RA (by sep_perm) ?_
  sym_branch hbr_hi
  · have hmsg64 : 64 ≤ msg.length := by
      rw [decide_eq_true_iff, BitVec.lt_def] at hbr_hi
      simp only [BitVec.toNat_ofNat] at hbr_hi; omega
    sym_bind_regs rb2f8
    refine Reaches.mono_pre (by sep_perm)
      (hge64 hmsg64 rb2f8 rfl rfl rfl rfl rfl rfl rfl rfl hsimd)
  · have hmsg63 : msg.length ≤ 63 := by
      rw [decide_eq_false_iff_not, BitVec.lt_def] at hbr_hi
      simp only [BitVec.toNat_ofNat] at hbr_hi; omega
    sym_bind_regs rb2dc
    refine Reaches.mono_pre (by sep_perm)
      (hle63 hmsg63 rb2dc rfl rfl rfl rfl rfl rfl rfl rfl hsimd)

set_option maxHeartbeats 400000 in
private theorem xeddsa_hash2_mul_28c_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : KeygenCryptoPlacement pl)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
    {outResultPtr msgPtr : BitVec 64}
    {r capA msg : List (BitVec 8)} {stackNeed : Nat}
    {rb0 rbM : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hstack : 8192 ≤ stackNeed) (hsp : rb0.sp.toNat % 16 = 0)
    (h1328 : 0x530 ≤ rb0.sp.toNat)
    (hr_len : r.length = 32) (hr_lt255 : leBytesToNat r < 2 ^ 255)
    (hsp_rb : rbM.sp = rb0.sp - 0x530#64) (hfp_rb : rbM.x29 = rb0.sp - 0x60#64)
    (hx19 : rbM.x19 = outResultPtr) (hx20 : rbM.x20 = BitVec.ofNat 64 msg.length)
    (hx21 : rbM.x21 = msgPtr) (hx22 : rbM.x22 = rb0.sp - 0xe0#64)
    (hx23 : rbM.x23 = (capA.getD 31 0#8).zeroExtend 64)
    (hx24 : rbM.x24 = (pl.symAddr ed25519BasepointTableSym) &&& 0xfffffffffffff000#64)
    (hsimd : Simd8Eq rbM rb0)
    (hcont :
      let sp := rb0.sp - 0x530#64
      ∀ rb2a8 : MachineRegs,
        rb2a8.sp = sp → rb2a8.x29 = rb0.sp - 0x60#64 →
        rb2a8.x19 = outResultPtr → rb2a8.x20 = BitVec.ofNat 64 msg.length →
        rb2a8.x21 = msgPtr → rb2a8.x22 = rb0.sp - 0xe0#64 →
        rb2a8.x23 = (capA.getD 31 0#8).zeroExtend 64 →
        Simd8Eq rb2a8 rb0 →
        Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x2a8#64)
          (ctx ∗ regsOwn rb2a8 ∗ StackBelow sp (stackNeed - 0x530) ∗
           ptsTo (sp + 0x250#64) .full r ∗
           ptsTo (sp + 0x270#64) .full (encodeEd (edSmul (leBytesToNat r) edBasepoint)) ∗
           ptsToUninit (sp + 0x290#64) 576 ∗ R) post) :
    let sp := rb0.sp - 0x530#64
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x28c#64)
      (ctx ∗ regsOwn rbM ∗ StackBelow sp (stackNeed - 0x530) ∗
       ptsTo (sp + 0x250#64) .full r ∗
       ptsToUninit (sp + 0x270#64) 0x260 ∗ R) post := by
  dsimp only
  have hcode : ctx ⊢ CodeAtomLoaded xeddsaSignMultipartAtom pl := ctx_code_xeddsa hctx
  have hctx_curve : ctx ⊢ Curve25519LoadedCtx pl := ctx_curve25519 hctx
  have hctx_ed : ctx ⊢ EdwardsLoadedCtx pl :=
    Entails.trans hctx_curve (curve25519LoadedCtx_edwards pl)
  have hcurve := curve25519_holds hpl.curve25519
  have v298 := hpl.ven_xeddsa_none (off := 0x0298)
  have v2a4 := hpl.ven_xeddsa_none (off := 0x02a4)
  have hsp_lt := rb0.sp.isLt
  set sp := rb0.sp - 0x530#64
  have hsp_bnd : sp.toNat + 0x530 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have hrb : { rbM with
      sp := sp, x29 := rb0.sp - 0x60#64, x19 := outResultPtr,
      x20 := BitVec.ofNat 64 msg.length, x21 := msgPtr, x22 := rb0.sp - 0xe0#64,
      x23 := (capA.getD 31 0#8).zeroExtend 64,
      x24 := (pl.symAddr ed25519BasepointTableSym) &&& 0xfffffffffffff000#64 } = rbM := by
    dsimp only [sp] at hsp_rb ⊢
    rw [← hsp_rb, ← hfp_rb, ← hx19, ← hx20, ← hx21, ← hx22, ← hx23, ← hx24]
  rw [← hrb]
  split_uninit sp 624 32 576
  split_uninit sp 656 240 336
  split_uninit sp 896 160 176
  refine reaches_eq_frame (show ctx = ctx from rfl) (by sep_perm) ?_
  refine reaches_intro_ctx_entails (hcurve.edwards.basepoint_table_ptr_ok hctx_ed) ?_
  unfold ed25519BasepointTableSym
  have hbp_addr_eq :
      ptsToU64 (pl.symAddr "_RNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants23ED25519_BASEPOINT_TABLE")
        .discarded (pl.symAddr ed25519BasepointTableInnerSym) =
      ptsToU64
        ((pl.symAddr "_RNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants23ED25519_BASEPOINT_TABLE" &&&
            0xfffffffffffff000#64) +
          AndOp.and (pl.symAddr "_RNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants23ED25519_BASEPOINT_TABLE")
            0xfff#64)
        .discarded (pl.symAddr ed25519BasepointTableInnerSym) := by
    rw [bp_table_page_add]
  refine reaches_eq_frame hbp_addr_eq (by sep_perm) ?_
  sym_block to 0x298
  refine reaches_drop_frame
    (A := ptsToU64
      ((pl.symAddr "_RNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants23ED25519_BASEPOINT_TABLE" &&&
          0xfffffffffffff000#64) +
        AndOp.and (pl.symAddr "_RNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants23ED25519_BASEPOINT_TABLE")
          0xfff#64)
      .discarded (pl.symAddr ed25519BasepointTableInnerSym))
    (by sep_perm) ?_
  rw [hpl.curve25519.edwards.sym_bp_table_inner]
  sym_call (hcurve.edwards.scalar_mul_basepoint_table_ok (onExit := onExit)
    (sp + 0x380#64) (sp + 0x250#64) .full r hctx_ed)
  have hsimd := step_simd hcs hsimd
  sym_open_inv as ⟨edPtR, hEdValidR⟩
  sym_block to 0x2a4
  sym_call (hcurve.edwards.compress_ok (onExit := onExit)
    (sp + 0x270#64) (sp + 0x380#64) .full edPtR (edSmul (leBytesToNat r) edBasepoint) hctx_ed)
  have hsimd := step_simd hcs hsimd
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 0x380#64) (ed51Bytes edPtR)
    (length_ed51Bytes edPtR)) (by sep_perm) ?_
  have hm_290 :
      (ptsToUninit (sp + 0x290#64) 240 ∗ ptsToUninit (sp + 0x380#64) 160 ∗
       ptsToUninit (sp + 0x420#64) 176) =
      ptsToUninit (sp + 0x290#64) 576 := by
    have h1 := uninit_split_at sp 0x290 240 336 (by omega)
    have h2 := uninit_split_at sp 0x380 160 176 (by omega)
    rw [h1, h2]
  refine reaches_eq_frame hm_290 (by sep_perm) ?_
  sym_bind_regs rb2a8
  refine Reaches.mono_pre (by sep_perm)
    (hcont rb2a8 rfl rfl rfl rfl rfl rfl rfl hsimd)

set_option maxHeartbeats 400000 in
private theorem xeddsa_hash2_prefix_28c_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : KeygenCryptoPlacement pl)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
    {outResultPtr msgPtr : BitVec 64}
    {sk : PrivateKey} {msg tape : List (BitVec 8)} {stackNeed : Nat}
    {rb0 rbM : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hstack : 8192 ≤ stackNeed) (hsp : rb0.sp.toNat % 16 = 0)
    (hmsgLt : msg.length < 2 ^ 61)
    (hmid : XeddsaMidRegs pl sk msg outResultPtr msgPtr rb0 rbM)
    (hge64 :
      let sp := rb0.sp - 0x530#64
      let r := xeddsaNonceR sk msg tape
      let capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
      ∀ (_ : 0x530 ≤ rb0.sp.toNat) (_ : 64 ≤ msg.length) (rb : MachineRegs),
        rb.sp = sp → rb.x29 = rb0.sp - 0x60#64 →
        rb.x19 = outResultPtr → rb.x20 = BitVec.ofNat 64 msg.length →
        rb.x21 = msgPtr → rb.x22 = rb0.sp - 0xe0#64 →
        rb.x23 = ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64 →
        rb.x24 = sp + 0x290#64 →
        Simd8Eq rb rb0 →
        Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x2f8#64)
          (ctx ∗ regsOwn rb ∗ StackBelow sp (stackNeed - 0x530) ∗
           ptsToUninit sp 0x040 ∗
           ptsTo (sp + 0x040#64) .full (clampScalarBytes sk.bytes.toList) ∗
           ptsToUninit (sp + 0x060#64) 0x040 ∗
           ptsTo (sp + 0x0a0#64) .full (xeddsaScalarA sk) ∗
           ptsToUninit (sp + 0x0c0#64) 0x190 ∗
           ptsTo (sp + 0x250#64) .full r ∗
           ptsTo (sp + 0x270#64) .full capR ∗
           ptsTo (sp + 0x290#64) .full (capR ++ xeddsaCapA sk) ∗
           ptsToUninit (sp + 0x2d0#64) 64 ∗
           ptsTo (sp + 0x310#64) .full (sha512StateBytes sha512IV) ∗
           ptsTo (sp + 0x350#64) .full (leBytes64 0#64) ∗
           ptsTo (sp + 0x358#64) .full (leBytes64 0#64) ∗
           ptsToUninit (sp + 0x360#64) 0x170 ∗
           xeddsaSaveArea rb0.sp rb0 ∗ R) post)
    (hle63 :
      let sp := rb0.sp - 0x530#64
      let r := xeddsaNonceR sk msg tape
      let capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
      ∀ (_ : 0x530 ≤ rb0.sp.toNat) (_ : msg.length ≤ 63) (rb : MachineRegs),
        rb.sp = sp → rb.x29 = rb0.sp - 0x60#64 →
        rb.x19 = outResultPtr → rb.x20 = BitVec.ofNat 64 msg.length →
        rb.x21 = msgPtr → rb.x22 = rb0.sp - 0xe0#64 →
        rb.x23 = ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64 →
        rb.x24 = sp + 0x290#64 →
        Simd8Eq rb rb0 →
        Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x2dc#64)
          (ctx ∗ regsOwn rb ∗ StackBelow sp (stackNeed - 0x530) ∗
           ptsToUninit sp 0x040 ∗
           ptsTo (sp + 0x040#64) .full (clampScalarBytes sk.bytes.toList) ∗
           ptsToUninit (sp + 0x060#64) 0x040 ∗
           ptsTo (sp + 0x0a0#64) .full (xeddsaScalarA sk) ∗
           ptsToUninit (sp + 0x0c0#64) 0x190 ∗
           ptsTo (sp + 0x250#64) .full r ∗
           ptsTo (sp + 0x270#64) .full capR ∗
           ptsTo (sp + 0x290#64) .full (capR ++ xeddsaCapA sk) ∗
           ptsToUninit (sp + 0x2d0#64) 64 ∗
           ptsTo (sp + 0x310#64) .full (sha512StateBytes sha512IV) ∗
           ptsTo (sp + 0x350#64) .full (leBytes64 0#64) ∗
           ptsTo (sp + 0x358#64) .full (leBytes64 0#64) ∗
           ptsToUninit (sp + 0x360#64) 0x170 ∗
           xeddsaSaveArea rb0.sp rb0 ∗ R) post) :
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + xeddsaMidOff)
      (ctx ∗ regsOwn rbM ∗ StackBelow (rb0.sp - 0x530#64) (stackNeed - 0x530) ∗
       xeddsaMidStack rb0.sp sk msg tape rb0 ∗ R) post := by
  unfold xeddsaMidOff xeddsaMidStack
  dsimp only
  have hsp_lt := rb0.sp.isLt
  set sp := rb0.sp - 0x530#64
  refine Reaches.mono_pre (P' := ptsTo sp .full xeddsaSavedIvBytes ∗ _) (by sep_perm) ?_
  refine Reaches.assert_pure
    (Entails.trans (sepConj_elim_left _ _)
      (ptsTo_va_bound (by intro h; have hl := xeddsaSavedIvBytes_length; simp [h] at hl)))
    fun hsp_va => ?_
  have h1328 : 0x530 ≤ rb0.sp.toNat := by
    rw [xeddsaSavedIvBytes_length] at hsp_va
    unfold USER_VA_LIMIT at hsp_va
    dsimp only [sp] at hsp_va
    bv_omega
  have hsimd : Simd8Eq rbM rb0 :=
    ⟨hmid.d8_eq, hmid.d9_eq, hmid.d10_eq, hmid.d11_eq,
     hmid.d12_eq, hmid.d13_eq, hmid.d14_eq, hmid.d15_eq⟩
  refine Reaches.mono_pre (by sep_perm)
    (xeddsa_hash2_mul_28c_ok (r := xeddsaNonceR sk msg tape) (capA := xeddsaCapA sk) (msg := msg)
      (R := ptsTo sp .full xeddsaSavedIvBytes ∗
        ptsTo (sp + 0x040#64) .full (clampScalarBytes sk.bytes.toList) ∗
        ptsToUninit (sp + 0x060#64) 0x040 ∗
        ptsTo (sp + 0x0a0#64) .full (xeddsaScalarA sk) ∗
        ptsToUninit (sp + 0x0c0#64) 0x0a0 ∗
        ptsTo (sp + 0x160#64) .full (xeddsaCapA sk) ∗
        ptsToUninit (sp + 0x180#64) 0x0d0 ∗
        xeddsaSaveArea rb0.sp rb0 ∗ R)
      hpl hctx hstack hsp h1328
      (xeddsaNonceR_length sk msg tape)
      (lt_trans (leBytesToNat_xeddsaNonceR_lt sk msg tape) edOrderL_lt_two_pow_255)
      hmid.sp_eq hmid.fp_eq hmid.x19_eq hmid.x20_eq hmid.x21_eq hmid.x22_eq hmid.x23_eq hmid.x24_eq
      hsimd fun rb2a8 hsp2a8 hfp2a8 hx19_2a8 hx20_2a8 hx21_2a8 hx22_2a8 hx23_2a8 hsimd2a8 =>
        Reaches.mono_pre (by sep_perm)
          (xeddsa_hash2_reload_2a8_ok (msg := msg)
            (capR := encodeEd (edSmul (leBytesToNat (xeddsaNonceR sk msg tape)) edBasepoint))
            (capA := xeddsaCapA sk)
            (R := ptsTo (sp + 0x040#64) .full (clampScalarBytes sk.bytes.toList) ∗
              ptsToUninit (sp + 0x060#64) 0x040 ∗
              ptsTo (sp + 0x0a0#64) .full (xeddsaScalarA sk) ∗
              ptsTo (sp + 0x250#64) .full (xeddsaNonceR sk msg tape) ∗
              xeddsaSaveArea rb0.sp rb0 ∗ R)
            hpl hctx hstack hsp h1328 hmsgLt
            (encodeEd_len _) (xeddsaCapA_length sk)
            hsp2a8 hfp2a8 hx19_2a8 hx20_2a8 hx21_2a8 hx22_2a8 hx23_2a8 hsimd2a8
            (fun hmsg64 rb2f8 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
              Reaches.mono_pre (by sep_perm)
                (hge64 h1328 hmsg64 rb2f8 h1 h2 h3 h4 h5 h6 h7 h8 h9))
            (fun hmsg63 rb2dc h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
              Reaches.mono_pre (by sep_perm)
                (hle63 h1328 hmsg63 rb2dc h1 h2 h3 h4 h5 h6 h7 h8 h9))))

/-! ## 5. Main Leaf Theorem: `XeddsaHash2Spec` (`+0x028c → ret`) -/

set_option maxHeartbeats 600000 in
/-- Discharges `XeddsaHash2Spec` (`+0x028c → ret`). -/
theorem xeddsa_sign_hash2_ok : XeddsaHash2Spec := by
  refine ⟨fun {onExit pl ctx _ hwcapVal} hpl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte
      hctx hpool hhw_bit hhwcap {γ gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
        dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape stackNeed
        rb0 rbM R} hstack hsp houtBnd hmsgLt hmsgBnd hmid => ?_⟩
  dsimp only
  refine reaches_msg_bit (msgPtr := msgPtr) (dqMsg := dqMsg) (msg := msg) (by sep_perm)
    fun hmsg_bit => ?_
  refine xeddsa_hash2_prefix_28c_ok (tape := tape) hpl hctx hstack hsp hmsgLt hmid
      (fun h1328 hmsg64 rb hsp_rb hfp_rb hx19 hx20 hx21 hx22 hx23 hx24 hsimd =>
        Reaches.mono_pre (by sep_perm)
          (xeddsa_hash2_ge64_2f8_ok (dqMsg := dqMsg) (tape := tape) (R :=
            ptsToUninit (rb0.sp - 0x530#64) 0x040 ∗
            ptsTo ((rb0.sp - 0x530#64) + 0x040#64) .full (clampScalarBytes sk.bytes.toList) ∗
            ptsToUninit ((rb0.sp - 0x530#64) + 0x060#64) 0x040 ∗
            ptsTo ((rb0.sp - 0x530#64) + 0x0a0#64) .full (xeddsaScalarA sk) ∗
            ptsToUninit ((rb0.sp - 0x530#64) + 0x0c0#64) 0x190 ∗
            ptsTo ((rb0.sp - 0x530#64) + 0x250#64) .full (xeddsaNonceR sk msg tape) ∗
            ptsTo ((rb0.sp - 0x530#64) + 0x270#64) .full
              (encodeEd (edSmul (leBytesToNat (xeddsaNonceR sk msg tape)) edBasepoint)) ∗
            ptsToUninit ((rb0.sp - 0x530#64) + 0x360#64) 0x170 ∗
            xeddsaSaveArea rb0.sp rb0 ∗
            ptsToUninit outResultPtr 24 ∗
            PrivateKeyAt privKeyPtr dqSk sk ∗
            ptsTo nextPtr dqTape (tape.take (min tape.length 64)) ∗
            CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 64))
              (tape.drop (min tape.length 64)) ∗
            DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
              (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64) ∗ R)
            hpl hctx hhw_bit hhwcap hstack hsp h1328
            hmsg64 hmsgBnd hsp_rb hfp_rb hx19 hx20 hx21 hx22 hx23 hx24 hsimd
            fun rb328 hsp328 hfp328 hx19_328 hx20_328 hx21_328 hx22_328 hx23_328 hx24_328 hsimd328 =>
              Reaches.mono_pre (by sep_perm)
                (xeddsa_hash2_ge64_328_ok (rb0 := rb0) (rb := rb328)
                  hpl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte
                  hctx hpool hhw_bit hhwcap _ rfl hstack hsp h1328 houtBnd
                  hmsg64 hmsgLt hmsgBnd hmsg_bit
                  hsp328 hfp328 hx19_328 hx20_328 hx21_328 hx22_328 hx23_328 hx24_328 hsimd328)))
      (fun h1328 hmsg63 rb hsp_rb hfp_rb hx19 hx20 hx21 hx22 hx23 hx24 hsimd =>
        Reaches.mono_pre (by sep_perm)
          (xeddsa_hash2_le63_2dc_ok (dqMsg := dqMsg) (tape := tape) (R :=
            ptsToUninit (rb0.sp - 0x530#64) 0x040 ∗
            ptsTo ((rb0.sp - 0x530#64) + 0x040#64) .full (clampScalarBytes sk.bytes.toList) ∗
            ptsToUninit ((rb0.sp - 0x530#64) + 0x060#64) 0x040 ∗
            ptsTo ((rb0.sp - 0x530#64) + 0x0a0#64) .full (xeddsaScalarA sk) ∗
            ptsToUninit ((rb0.sp - 0x530#64) + 0x0c0#64) 0x190 ∗
            ptsTo ((rb0.sp - 0x530#64) + 0x250#64) .full (xeddsaNonceR sk msg tape) ∗
            ptsTo ((rb0.sp - 0x530#64) + 0x270#64) .full
              (encodeEd (edSmul (leBytesToNat (xeddsaNonceR sk msg tape)) edBasepoint)) ∗
            ptsToUninit ((rb0.sp - 0x530#64) + 0x360#64) 0x170 ∗
            xeddsaSaveArea rb0.sp rb0 ∗
            ptsToUninit outResultPtr 24 ∗
            PrivateKeyAt privKeyPtr dqSk sk ∗
            ptsTo nextPtr dqTape (tape.take (min tape.length 64)) ∗
            CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 64))
              (tape.drop (min tape.length 64)) ∗
            Sha512HwStorageInv pl ∗
            DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
              (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64) ∗ R)
            hpl hctx hstack hsp h1328
            hmsg63 hmsgBnd hsp_rb hfp_rb hx19 hx20 hx21 hx22 hx23 hx24 hsimd
            fun rb378 hsp378 hfp378 hx19_378 hx22_378 hx23_378 hsimd378 =>
              Reaches.mono_pre (by sep_perm)
                (xeddsa_finalize_378_ok (rb0 := rb0) (rb := rb378)
                  hpl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte
                  hctx hpool hhw_bit hhwcap hstack hsp h1328 houtBnd hmsg_bit
                  hsp378 hfp378 hx19_378 hx22_378 hx23_378 hsimd378)))

end LibsignalBinary.Proofs.Cli.KeygenXeddsaSignHash2
