/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Cli.KeygenCryptoDefs -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath
import LibsignalBinary.Proofs.Crypto.Sha2.Sha512RoundDefs
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.KeygenKeyPairGen
import LibsignalBinary.Proofs.Cli.KeygenScalarFromHash
import LibsignalBinary.Proofs.Crypto.Sha2.Compress512
import LibsignalBinary.Proofs.Crypto.Curve25519.Top
import LibsignalBinary.Proofs.Protocol.CoreVerify2a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Runtime.AllocShims
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5KeygenXeddsaSignDecomp

/-!
# XEdDSA Multipart Signing Proof & `keygen_crypto_holds` (`LibsignalBinary.Proofs.Cli.KeygenXeddsaSign`)

Proves `xeddsa_sign_multipart_atom_ok`, `xeddsa_sign_multipart_sym_ok` (`289` insns, `24` reachable
`bl` sites, dead OOM block at `+0x478`), and assembles `keygen_crypto_holds` via ProofLib V5
(`GeneratedLean.VDec.CliV5KeygenXeddsaSignDecomp`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Cli.KeygenXeddsaSign

open Arm64 (leBytes64 leBytes128 USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac Entails GName MachineRegs SepProp SepPersistent emp
  ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full ptsTo_va_bound
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists sepExists_intro sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (
  edOrderL leBytesToNat natToLeBytes edZero edBasepoint edAdd edSmul encodeEd
  clampScalarBytes
)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngBlock)
open VerifiedLibraries.MuslRust (
  MuslAllocVmaDepsIfaceAt memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok
)
open VerifiedLibraries.RustStd (rustAllocSym rustNoAllocShimSym rustNoAllocShimSpec)
open CryptoGames.HMAC (toBEBytes)
open CryptoGames.SHA512 (sha512CompressState)
open CryptoGames.LibsignalSession (PrivateKey)
open CryptoGames.XEdDSA (
  u8Vec realXeddsaPrimsBase realXeddsaPrims realXeddsaSign realXeddsaSignVec
  sha512StateOf sha512StateBytesBE
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges (
  clampScalarBytes_map_ofBitVec_eq_signalPqxdh
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec (
  leBytesToNat_natToLeBytes_of_lt
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  edZero_edAdd edOnCurve_edSmul edOnCurve_edBasepoint edExtToAffine_edExtZero
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (clampScalarBytes_props)
open LibsignalBinary.Proofs.Crypto.Aes.Base (getauxvalHwcapSym)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (hwcapCalleeSpec)
open LibsignalBinary.Proofs.Crypto.Sha2.Sha512RoundDefs (rev64_eq_beU64_leBytes64)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (
  compress512Sym Compress512Ctx Sha512HwStorageInv sha512StateBytes sha512StateAt
  compress512Spec compress512_sym_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes length_ed51Bytes Ed51Valid edwardsCompressSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  edwardsCompressSym edwardsScalarMulBasepointTableSym edwardsScalarMulBasepointTableSpec
  ed25519BasepointTableSym ed25519BasepointTableInnerSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (EdwardsLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (
  x25519StaticSecretDropSym x25519Drop32CallSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarReduce (
  scalarFromBytesModOrderSym scalarFromBytesModOrderSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarMul (scalarValMulSym scalarMulSpec)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarAdd (scalarValAddSym scalarAddSpec)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (
  Curve25519LoadedCtx curve25519_holds curve25519LoadedCtx_edwards edOrderL_lt_two_pow_255
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (PrivateKeyAt RustBoxSliceOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (chunks128)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  toBEBytes_8_length leBytes64_rev64_eq_toBEBytes_8
)
open LibsignalBinary.Proofs.Protocol.CoreVerify2a (
  sha512IV chunks128_zero sha512PadBytes sha512DigestBytes sha512BitLen128BE
  sha512FinalizeState sha512Stream0_ge64_eq sha512DigestBytes_length
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserPoolCtx)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec rust_alloc_deserHeap0_sym_ok
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx CoinsState coinsDraw coinsDraw_fst_length
  ratchetCoinsFillBytesSym ratchetCoinsFillBytesUninitSpec
  ratchet_coins_fill_bytes_uninit_sym_ok
)
open LibsignalBinary.Proofs.Cli.KeygenCryptoDefs (
  KeygenCryptoPlacement KeygenCryptoPrimaryCtx KeygenCryptoLoadedCtx KeygenCryptoContracts
  xeddsaSignMultipartSym xeddsaSignMultipartAtom xeddsaSignCallOffs
  scalarFromHashSha512Atom cliSha512IvAtom
  Sha512HasherAt scalarFromSha512State scalarFromHashSha512Spec
  xeddsaSignMultipartSpec
)
open LibsignalBinary.Proofs.Cli.KeygenKeyPairGen (keypair_generate_coins_sym_ok)
open LibsignalBinary.Proofs.Cli.KeygenScalarFromHash (
  scalar_from_hash_sha512_atom_ok scalar_from_hash_sha512_sym_ok
)
open ProofLib.V4 (SymId CallConvId Val wpOps wpBlockTerm)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx AtomLiveVeneersLoaded atomLiveVeneersLoaded_of_relocs
  arm64V4Arch aapcs64CallConv aapcs64Sret aapcs64SretCallSig
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg progArch)
open ProofLib.Arm64.V5 (
  Arm64ProgLinked Arm64ExtSound arm64ProgLinked_empty arm64ProgLinked_add
  arm64NoTpidr_to_with aapcs64GprVals mkV4SretSpec
  fnSpecAt_of_abiCallOk_gpr fnSpecAt_of_abiCallOk_sret
  abiCallOk_of_wpProgCall_gpr
  wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr1 wpProgOps_call_ext_sret
  midAllocaRes_arm64_eq
  instElimBupdArm64WpOpsStore instElimBupdArm64WpOpsProgCall
  instElimBupdArm64ProgWpOpsLoad
)
open GeneratedLean.VDec.CliV5KeygenXeddsaSignDecomp (
  cliKeygenXeddsaSign_ccTable cliKeygenXeddsaSign_hints cliKeygenXeddsaSign_l2
  cliKeygenXeddsaSign_lowerSoundWith_liveVeneers
)

/-! ## 1. Pure XEdDSA Algebra, SHA-512 Streaming, & Byte Helpers -/

private def xeddsaPrefixBytes : List (BitVec 8) :=
  [0xfe#8] ++ List.replicate 31 0xff#8

private def xeddsaScalarA (sk : PrivateKey) : List (BitVec 8) :=
  natToLeBytes 32 (leBytesToNat (clampScalarBytes sk.bytes.toList) % edOrderL)

private def xeddsaCapA (sk : PrivateKey) : List (BitVec 8) :=
  encodeEd (edSmul (leBytesToNat (xeddsaScalarA sk)) edBasepoint)

private def xeddsaNonceR (sk : PrivateKey) (msg tape : List (BitVec 8)) : List (BitVec 8) :=
  let full := xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg ++ (coinsDraw tape 64).1
  natToLeBytes 32 (leBytesToNat (sha512DigestBytes full) % edOrderL)

private theorem encodeEd_len (P : VerifiedLibraries.Common.EdPoint) : (encodeEd P).length = 32 := by
  unfold encodeEd; simp [natToLeBytes]

private theorem xeddsaPrefixBytes_length : xeddsaPrefixBytes.length = 32 := by decide

private theorem xeddsaCapA_length (sk : PrivateKey) : (xeddsaCapA sk).length = 32 :=
  encodeEd_len _

private theorem xeddsaScalarA_length (sk : PrivateKey) : (xeddsaScalarA sk).length = 32 := by
  unfold xeddsaScalarA; simp [natToLeBytes]

private theorem xeddsaNonceR_length (sk : PrivateKey) (msg tape : List (BitVec 8)) :
    (xeddsaNonceR sk msg tape).length = 32 := by
  unfold xeddsaNonceR; simp [natToLeBytes]

private theorem natToLeBytes_mod_edOrderL_lt (n : Nat) :
    leBytesToNat (natToLeBytes 32 (n % edOrderL)) < edOrderL := by
  rw [leBytesToNat_natToLeBytes_of_lt
    (lt_trans (Nat.mod_lt n (by decide)) (lt_trans edOrderL_lt_two_pow_255 (by decide)))]
  exact Nat.mod_lt n (by decide)

private theorem leBytesToNat_xeddsaScalarA_lt (sk : PrivateKey) :
    leBytesToNat (xeddsaScalarA sk) < edOrderL :=
  natToLeBytes_mod_edOrderL_lt _

private theorem leBytesToNat_xeddsaNonceR_lt (sk : PrivateKey) (msg tape : List (BitVec 8)) :
    leBytesToNat (xeddsaNonceR sk msg tape) < edOrderL :=
  natToLeBytes_mod_edOrderL_lt _

private theorem chunks128_spec_eq {n : Nat} {bs : List (BitVec 8)} (h : bs.length = 128 * n) :
    CryptoVerification.E2E.chunks128 bs = chunks128 n bs := by
  unfold CryptoVerification.E2E.chunks128 chunks128
  rw [h, Nat.mul_div_right n (by decide : 0 < 128)]
  apply List.ext_getElem <;> simp

private theorem map_toBitVec_ofBitVec (xs : List (BitVec 8)) :
    (xs.map UInt8.ofBitVec).map UInt8.toBitVec = xs := by
  induction xs with | nil => rfl | cons _ _ ih => simp [ih]

private theorem u8Vec_map_ofBitVec {n : Nat} {bs : List (BitVec 8)} (h : bs.length = n) :
    (u8Vec n (bs.map UInt8.ofBitVec)).toList = bs := by
  unfold u8Vec
  change List.take n ((bs.map UInt8.ofBitVec).map UInt8.toBitVec ++ List.replicate n 0#8) = bs
  rw [map_toBitVec_ofBitVec, List.take_append_of_le_length (by omega),
    List.take_of_length_le (by omega)]

private theorem edSmul_zero_any (P : VerifiedLibraries.Common.EdPoint) : edSmul 0 P = edZero := by
  have hloop : ∀ k Q acc, VerifiedLibraries.Common.edExtSmulLoop k 0 Q acc = acc := by
    intro k Q acc; cases k <;> rfl
  unfold edSmul; rw [hloop, edExtToAffine_edExtZero]

private theorem rev64_involutive_local (w : BitVec 64) : Arm64.rev64 (Arm64.rev64 w) = w := by
  unfold Arm64.rev64; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; interval_cases i <;> simp

private theorem sha512StateOf_sha512StateBytesBE_local (st : List.Vector (BitVec 64) 8) :
    sha512StateOf (sha512StateBytesBE st) = st := by
  have hbw (w : BitVec 64) : CryptoGames.XEdDSA.beWord 64 (toBEBytes 8 w) 0 = w := by
    rw [← leBytes64_rev64_eq_toBEBytes_8]; unfold CryptoGames.XEdDSA.beWord
    simp only [Nat.zero_mul, List.drop_zero, show (64 : Nat) / 8 = 8 from rfl,
      List.take_of_length_le (by simp : (Arm64.leBytes64 (Arm64.rev64 w)).length ≤ 8)]
    change CryptoGames.SHA512.beU64OfBytes (Arm64.leBytes64 (Arm64.rev64 w)) = w
    rw [← rev64_eq_beU64_leBytes64, rev64_involutive_local]
  have hget : ∀ (l : List (BitVec 64)) (k : Nat) (hk : k < l.length),
      CryptoGames.XEdDSA.beWord 64 (l.flatMap (toBEBytes 8)) k = l[k] := by
    intro l; induction l with
    | nil => intro _ h; simp at h
    | cons w ws ih =>
      intro k hk; cases k with
      | zero =>
        simp only [List.flatMap_cons, List.getElem_cons_zero]
        have heq : ((toBEBytes 8 w ++ ws.flatMap (toBEBytes 8)).drop (0 * (64 / 8))).take (64 / 8) =
            toBEBytes 8 w := by simp [List.take_left' (toBEBytes_8_length w)]
        have h0 := hbw w; unfold CryptoGames.XEdDSA.beWord at h0 ⊢
        rw [heq]; rwa [Nat.zero_mul, List.drop_zero, show (64 : Nat) / 8 = 8 from rfl,
          List.take_of_length_le (by rw [toBEBytes_8_length])] at h0
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        have hdrop : (toBEBytes 8 w ++ ws.flatMap (toBEBytes 8)).drop ((k + 1) * (64 / 8)) =
            (ws.flatMap (toBEBytes 8)).drop (k * (64 / 8)) := by
          rw [show (k + 1) * (64 / 8) = (toBEBytes 8 w).length + k * (64 / 8) by
            rw [toBEBytes_8_length]; omega, ← List.drop_drop, List.drop_left]
        unfold CryptoGames.XEdDSA.beWord; rw [hdrop]; exact ih k (by simp at hk; omega)
  rcases st with ⟨l, hl⟩; apply List.Vector.eq; apply List.ext_getElem
  · simp [sha512StateOf, hl]
  · intro i hi₁ hi₂
    change (List.ofFn (fun j : Fin 8 =>
      CryptoGames.XEdDSA.beWord 64 ((sha512StateBytesBE ⟨l, hl⟩).map UInt8.toBitVec) j.val))[i]'(by
        simp [hl] at hi₂ ⊢; omega) = l[i]
    rw [List.getElem_ofFn]; unfold sha512StateBytesBE; rw [map_toBitVec_ofBitVec]; exact hget l i hi₂

private theorem sha512StateBytesBE_length_local (st : List.Vector (BitVec 64) 8) :
    (sha512StateBytesBE st).length = 64 := by
  rcases st with ⟨l, hl⟩
  rcases l with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; simp at hl; done)
  simp [sha512StateBytesBE, toBEBytes_8_length]

private theorem sha512Ref_realXeddsa_eq {data : List (BitVec 8)} (hbit : 8 * data.length < 2 ^ 64) :
    SignalPqxdh.sha512Ref realXeddsaPrimsBase (data.map UInt8.ofBitVec) =
      (sha512DigestBytes data).map UInt8.ofBitVec := by
  have hpad : SignalPqxdh.sha512Pad (data.map UInt8.ofBitVec) =
      (sha512PadBytes data).map UInt8.ofBitVec := by
    unfold SignalPqxdh.sha512Pad sha512PadBytes; rw [List.length_map]
    have hlo : SignalPqxdh.encodeBitLen64BE data.length =
        (toBEBytes 8 (BitVec.ofNat 64 (8 * data.length))).map UInt8.ofBitVec := by
      unfold SignalPqxdh.encodeBitLen64BE; rcases h : (data.length.toUInt64 * 8) with ⟨w⟩
      have hw : w = BitVec.ofNat 64 (8 * data.length) := by
        have hu := (congrArg UInt64.toBitVec h).symm; rw [UInt64.toBitVec_mul] at hu
        change w = BitVec.ofNat 64 data.length * BitVec.ofNat 64 8 at hu
        rwa [← BitVec.ofNat_mul, Nat.mul_comm] at hu
      subst hw
      have hsh (v sv : BitVec 64) (s : Nat) (hsv : sv.toNat = s) (hs : s + 8 ≤ 64) :
          UInt8.ofBitVec ((v >>> sv &&& 0xFF#64).setWidth 8) = UInt8.ofBitVec (v.extractLsb' s 8) := by
        apply congrArg UInt8.ofBitVec; ext i hi
        simp [hsv, show s + i < 64 by omega, (by revert i hi; decide : (255#8)[i] = true)]
      change [UInt8.ofBitVec ((_ >>> 56#64 &&& 0xFF#64).setWidth 8), UInt8.ofBitVec ((_ >>> 48#64 &&& 0xFF#64).setWidth 8),
              UInt8.ofBitVec ((_ >>> 40#64 &&& 0xFF#64).setWidth 8), UInt8.ofBitVec ((_ >>> 32#64 &&& 0xFF#64).setWidth 8),
              UInt8.ofBitVec ((_ >>> 24#64 &&& 0xFF#64).setWidth 8), UInt8.ofBitVec ((_ >>> 16#64 &&& 0xFF#64).setWidth 8),
              UInt8.ofBitVec ((_ >>>  8#64 &&& 0xFF#64).setWidth 8), UInt8.ofBitVec ((_ &&& 0xFF#64).setWidth 8)] = _
      rw [hsh _ 56#64 56 rfl (by decide), hsh _ 48#64 48 rfl (by decide), hsh _ 40#64 40 rfl (by decide),
          hsh _ 32#64 32 rfl (by decide), hsh _ 24#64 24 rfl (by decide), hsh _ 16#64 16 rfl (by decide),
          hsh _ 8#64 8 rfl (by decide),
          show (BitVec.ofNat 64 (8 * data.length) &&& 0xFF#64).setWidth 8 =
            (BitVec.ofNat 64 (8 * data.length) >>> 0#64 &&& 0xFF#64).setWidth 8 by simp,
          hsh _ 0#64 0 rfl (by decide)]; rfl
    have hlen128 : SignalPqxdh.encodeBitLen128BE data.length =
        (sha512BitLen128BE data.length).map UInt8.ofBitVec := by
      unfold SignalPqxdh.encodeBitLen128BE sha512BitLen128BE
      rw [Nat.div_eq_of_lt hbit, List.map_append,
        show (toBEBytes 8 0#64).map UInt8.ofBitVec = List.replicate 8 (0 : UInt8) from rfl, hlo]
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_replicate]; rw [hlen128]; rfl
  unfold SignalPqxdh.sha512Ref sha512DigestBytes
  rw [hpad, show SignalPqxdh.sha512InitState = sha512StateBytesBE sha512IV by decide]
  set pad := sha512PadBytes data
  have hchunks : SignalPqxdh.chunkBlocks 128 (pad.map UInt8.ofBitVec) =
      (chunks128 (pad.length / 128) pad).map (List.map UInt8.ofBitVec) := by
    unfold SignalPqxdh.chunkBlocks chunks128; rw [List.length_map, List.map_map]
    exact List.map_congr_left fun i _ => by simp [List.map_drop, List.map_take, Nat.mul_comm]
  dsimp only; rw [hchunks]
  have hfit64 : ∀ bs : List UInt8, bs.length = 64 → SignalPqxdh.fitBytesRef 64 bs = bs :=
    fun bs h => by unfold SignalPqxdh.fitBytesRef; simp [h]
  have hfold : ∀ (blks : List (List (BitVec 8))) (st : List.Vector (BitVec 64) 8),
      (blks.map (List.map UInt8.ofBitVec)).foldl (SignalPqxdh.sha512Step realXeddsaPrimsBase) (sha512StateBytesBE st) =
        sha512StateBytesBE (blks.foldl sha512CompressState st) := by
    intro blks; induction blks with
    | nil => intro _; rfl
    | cons b bs ih =>
      intro st; simp only [List.map_cons, List.foldl_cons]
      have hstep : SignalPqxdh.sha512Step realXeddsaPrimsBase (sha512StateBytesBE st) (b.map UInt8.ofBitVec) =
          sha512StateBytesBE (sha512CompressState st b) := by
        unfold SignalPqxdh.sha512Step; rw [hfit64 _ (sha512StateBytesBE_length_local st)]
        change SignalPqxdh.fitBytesRef 64 (sha512StateBytesBE (sha512CompressState
          (sha512StateOf (sha512StateBytesBE st)) ((b.map UInt8.ofBitVec).map UInt8.toBitVec))) = _
        rw [sha512StateOf_sha512StateBytesBE_local, map_toBitVec_ofBitVec,
          hfit64 _ (sha512StateBytesBE_length_local _)]
      rw [hstep, ih]
  rw [hfold, hfit64 _ (sha512StateBytesBE_length_local _)]; rfl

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
  set a := xeddsaScalarA sk; set capA := xeddsaCapA sk
  set r := xeddsaNonceR sk msg tape
  set capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
  set h := natToLeBytes 32 (leBytesToNat (sha512DigestBytes (capR ++ capA ++ msg)) % edOrderL)
  set ha := natToLeBytes 32 ((leBytesToNat h * leBytesToNat a) % edOrderL)
  set s := natToLeBytes 32 ((leBytesToNat ha + leBytesToNat r) % edOrderL)
  have hh_len : h.length = 32 := by unfold h; simp [natToLeBytes]
  have hha_len : ha.length = 32 := by unfold ha; simp [natToLeBytes]
  have hs_len : s.length = 32 := by unfold s; simp [natToLeBytes]
  have hsig_len : (capR ++ s.take 31 ++ [(s.getD 31 0#8 &&& 0x7f#8) ||| (capA.getD 31 0#8 &&& 0x80#8)]).length = 64 := by
    simp [capR, hs_len]
  have hedBaseMul (x : List (BitVec 8)) (hx_len : x.length = 32) (hx_lt : leBytesToNat x < edOrderL) edD :
      realXeddsaPrims.doubleScalarMulBasepoint (List.replicate 32 (0 : UInt8)) edD (x.map UInt8.ofBitVec) =
        edSmul (leBytesToNat x) edBasepoint := by
    change edAdd (edSmul (leBytesToNat (u8Vec 32 (List.replicate 32 (0 : UInt8))).toList) edD)
      (edSmul (leBytesToNat (u8Vec 32 (x.map UInt8.ofBitVec)).toList) edBasepoint) = _
    rw [show leBytesToNat (u8Vec 32 (List.replicate 32 (0 : UInt8))).toList = 0 by decide,
        edSmul_zero_any, u8Vec_map_ofBitVec hx_len,
        edZero_edAdd (edOnCurve_edSmul (lt_trans (lt_trans hx_lt edOrderL_lt_two_pow_255) (by decide)) edOnCurve_edBasepoint)]
  have hreal_eq : realXeddsaSign (sk.bytes.toList.map UInt8.ofBitVec) (msg.map UInt8.ofBitVec) (rand64.map UInt8.ofBitVec) =
      (capR ++ s.take 31 ++ [(s.getD 31 0#8 &&& 0x7f#8) ||| (capA.getD 31 0#8 &&& 0x80#8)]).map UInt8.ofBitVec := by
    unfold realXeddsaSign; dsimp only
    have hkeyData : SignalPqxdh.clampScalar25519 (sk.bytes.toList.map UInt8.ofBitVec) = clSk.map UInt8.ofBitVec :=
      (clampScalarBytes_map_ofBitVec_eq_signalPqxdh sk.bytes.toList_length).symm
    have hfitRand : SignalPqxdh.fitBytesRef 64 (rand64.map UInt8.ofBitVec) = rand64.map UInt8.ofBitVec := by
      unfold SignalPqxdh.fitBytesRef; simp [hrand64]
    have ha_eq : realXeddsaPrims.scalarFromBytesModOrder (clSk.map UInt8.ofBitVec) = a.map UInt8.ofBitVec := by
      change (natToLeBytes 32 (leBytesToNat (u8Vec 32 (clSk.map UInt8.ofBitVec)).toList % edOrderL)).map UInt8.ofBitVec = _
      rw [u8Vec_map_ofBitVec hclSk]; rfl
    have hr_eq : realXeddsaPrims.scalarFromWide (realXeddsaPrims.sha512
        (([0xFE] ++ List.replicate 31 (0xFF : UInt8)) ++ clSk.map UInt8.ofBitVec ++ msg.map UInt8.ofBitVec ++ rand64.map UInt8.ofBitVec)) =
        r.map UInt8.ofBitVec := by
      rw [show ([0xFE] ++ List.replicate 31 (0xFF : UInt8)) = xeddsaPrefixBytes.map UInt8.ofBitVec by decide,
          ← List.map_append, ← List.map_append, ← List.map_append]
      change (natToLeBytes 32 (leBytesToNat (u8Vec 64 (SignalPqxdh.sha512Ref realXeddsaPrimsBase
        ((xeddsaPrefixBytes ++ clSk ++ msg ++ rand64).map UInt8.ofBitVec))).toList % edOrderL)).map UInt8.ofBitVec = _
      have hd1 : (xeddsaPrefixBytes ++ clSk ++ msg ++ rand64).length = 128 + msg.length := by
        simp [xeddsaPrefixBytes_length, hclSk, hrand64]; omega
      rw [sha512Ref_realXeddsa_eq (by rw [hd1]; exact hmsg_bit), u8Vec_map_ofBitVec (sha512DigestBytes_length _)]; rfl
    have hh_eq : realXeddsaPrims.scalarFromWide (realXeddsaPrims.sha512
        (capR.map UInt8.ofBitVec ++ capA.map UInt8.ofBitVec ++ msg.map UInt8.ofBitVec)) = h.map UInt8.ofBitVec := by
      rw [← List.map_append, ← List.map_append]
      change (natToLeBytes 32 (leBytesToNat (u8Vec 64 (SignalPqxdh.sha512Ref realXeddsaPrimsBase
        ((capR ++ capA ++ msg).map UInt8.ofBitVec))).toList % edOrderL)).map UInt8.ofBitVec = _
      rw [sha512Ref_realXeddsa_eq (by simp [capR, capA, xeddsaCapA_length]; omega),
          u8Vec_map_ofBitVec (sha512DigestBytes_length _)]
    have hha_eq : realXeddsaPrims.scalarMul (h.map UInt8.ofBitVec) (a.map UInt8.ofBitVec) = ha.map UInt8.ofBitVec := by
      change (natToLeBytes 32 ((leBytesToNat (u8Vec 32 (h.map UInt8.ofBitVec)).toList *
        leBytesToNat (u8Vec 32 (a.map UInt8.ofBitVec)).toList) % edOrderL)).map UInt8.ofBitVec = _
      rw [u8Vec_map_ofBitVec hh_len, u8Vec_map_ofBitVec (xeddsaScalarA_length sk)]
    have hs_eq : realXeddsaPrims.scalarAdd (ha.map UInt8.ofBitVec) (r.map UInt8.ofBitVec) = s.map UInt8.ofBitVec := by
      change (natToLeBytes 32 ((leBytesToNat (u8Vec 32 (ha.map UInt8.ofBitVec)).toList +
        leBytesToNat (u8Vec 32 (r.map UInt8.ofBitVec)).toList) % edOrderL)).map UInt8.ofBitVec = _
      rw [u8Vec_map_ofBitVec hha_len, u8Vec_map_ofBitVec (xeddsaNonceR_length sk msg tape)]
    have hcapA_eq : ∀ edD, realXeddsaPrims.compress
        (realXeddsaPrims.doubleScalarMulBasepoint (List.replicate 32 0) edD (a.map UInt8.ofBitVec)) =
        capA.map UInt8.ofBitVec :=
      fun edD => by rw [hedBaseMul a (xeddsaScalarA_length sk) (leBytesToNat_xeddsaScalarA_lt sk) edD]; rfl
    have hcapR_eq : ∀ edD, realXeddsaPrims.compress
        (realXeddsaPrims.doubleScalarMulBasepoint (List.replicate 32 0) edD (r.map UInt8.ofBitVec)) =
        capR.map UInt8.ofBitVec :=
      fun edD => by rw [hedBaseMul r (xeddsaNonceR_length sk msg tape) (leBytesToNat_xeddsaNonceR_lt sk msg tape) edD]; rfl
    rw [hkeyData, hfitRand, ha_eq, hcapA_eq, hr_eq, hcapR_eq, hh_eq, hha_eq, hs_eq]
    have hget31 (xs : List (BitVec 8)) (hxs : xs.length = 32) :
        (xs.map UInt8.ofBitVec).getD 31 0 = UInt8.ofBitVec (xs.getD 31 0#8) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hxs] : 31 < (xs.map UInt8.ofBitVec).length),
        List.getElem?_eq_getElem (by omega : 31 < xs.length)]
    rw [hget31 s hs_len, hget31 capA (xeddsaCapA_length sk)]
    simp only [List.map_append, List.map_take, List.map_cons, List.map_nil]; rfl
  change _ = (u8Vec 64 (realXeddsaSign (sk.bytes.toList.map UInt8.ofBitVec) (msg.map UInt8.ofBitVec) (rand64.map UInt8.ofBitVec))).toList
  rw [hreal_eq, u8Vec_map_ofBitVec hsig_len]

private theorem scalarFromSha512State_stream_eq (fullData : List (BitVec 8)) :
    let bl := fullData.length / 128
    let st := (chunks128 bl (fullData.take (128 * bl))).foldl sha512CompressState sha512IV
    let rem := fullData.drop (128 * bl)
    scalarFromSha512State st rem bl =
      natToLeBytes 32 (leBytesToNat (sha512DigestBytes fullData) % edOrderL) := by
  dsimp only
  unfold scalarFromSha512State
  dsimp only
  have hlen : fullData.length / 128 * 128 + (fullData.drop (128 * (fullData.length / 128))).length =
      fullData.length := by simp; omega
  rw [hlen]
  rw [LibsignalBinary.Proofs.Protocol.CoreVerify2a.sha512Streaming_eq_sha512DigestBytes fullData]

private theorem sha512Stream_append64_no_overflow (data z : List (BitVec 8))
    (hz : z.length = 64) (hrem : (data.drop (128 * (data.length / 128))).length < 64) :
    let bl := data.length / 128
    (data ++ z).length / 128 = bl ∧
    (data ++ z).take (128 * bl) = data.take (128 * bl) ∧
    (data ++ z).drop (128 * bl) = data.drop (128 * bl) ++ z := by
  dsimp only
  have hmod : data.length % 128 < 64 := by
    simp only [List.length_drop] at hrem; omega
  have hdiv : (data ++ z).length / 128 = data.length / 128 := by
    rw [List.length_append, hz]
    have heq : data.length + 64 = (data.length % 128 + 64) + 128 * (data.length / 128) := by omega
    rw [heq, Nat.add_mul_div_left _ _ (by omega : 0 < 128), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  refine ⟨hdiv, ?_, ?_⟩
  · rw [List.take_append_of_le_length (by omega)]
  · rw [List.drop_append_of_le_length (by omega)]

private theorem sha512Stream_append64_overflow (data z : List (BitVec 8))
    (hz : z.length = 64) (hrem_lo : 64 ≤ (data.drop (128 * (data.length / 128))).length) :
    let bl := data.length / 128
    let rem := data.drop (128 * bl)
    let st := (chunks128 bl (data.take (128 * bl))).foldl sha512CompressState sha512IV
    (data ++ z).length / 128 = bl + 1 ∧
    (chunks128 (bl + 1) ((data ++ z).take (128 * (bl + 1)))).foldl sha512CompressState sha512IV =
      sha512CompressState st (rem ++ z.take (128 - rem.length)) ∧
    (data ++ z).drop (128 * (bl + 1)) = z.drop (128 - rem.length) := by
  dsimp only
  set bl := data.length / 128
  set rem := data.drop (128 * bl)
  have hrem_len : rem.length = data.length % 128 := by simp [rem, bl]; omega
  have hrem_lt : rem.length < 128 := by rw [hrem_len]; exact Nat.mod_lt _ (by omega)
  have hdiv : (data ++ z).length / 128 = bl + 1 := by
    rw [List.length_append, hz]
    have heq : data.length + 64 = (data.length % 128 - 64) + 128 * (bl + 1) := by omega
    rw [heq, Nat.add_mul_div_left _ _ (by omega : 0 < 128), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have htake : (data ++ z).take (128 * (bl + 1)) =
      data.take (128 * bl) ++ (rem ++ z.take (128 - rem.length)) := by
    have h1 : data = data.take (128 * bl) ++ rem := (List.take_append_drop (128 * bl) data).symm
    have hlt1 : (data.take (128 * bl)).length = 128 * bl := by simp [bl]; omega
    conv_lhs => rw [h1, List.append_assoc]
    rw [show 128 * (bl + 1) = 128 * bl + 128 by omega, List.take_append, hlt1,
        List.take_of_length_le (by omega : (data.take (128 * bl)).length ≤ 128 * bl + 128),
        Nat.add_sub_cancel_left, List.take_append,
        List.take_of_length_le (by omega : rem.length ≤ 128)]
  have hchunks : chunks128 (bl + 1) (data.take (128 * bl) ++ (rem ++ z.take (128 - rem.length))) =
      chunks128 bl (data.take (128 * bl)) ++ [rem ++ z.take (128 - rem.length)] := by
    unfold chunks128
    have hlt1 : (data.take (128 * bl)).length = 128 * bl := by simp [bl]; omega
    have hlast : (rem ++ z.take (128 - rem.length)).length = 128 := by simp [hz]; omega
    rw [List.range_succ, List.map_append, List.map_singleton]
    congr 1
    · apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      rw [List.drop_append_of_le_length (by rw [hlt1]; omega),
          List.take_append_of_le_length (by simp [hlt1]; omega)]
    · simp only [List.cons.injEq, and_true]
      rw [List.drop_append, hlt1, Nat.sub_self, List.drop_zero,
          List.drop_of_length_le (by rw [hlt1]), List.nil_append,
          List.take_of_length_le (by omega)]
  refine ⟨hdiv, ?_, ?_⟩
  · rw [htake, hchunks, List.foldl_append, List.foldl_cons, List.foldl_nil]
  · rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        show 128 * (bl + 1) - data.length = 128 - rem.length by omega]

/-! ## 2. V5 Program Linking & Callee Environment -/

private abbrev xeddsaSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr ratchetCoinsFillBytesSym
  | 1 => pl.symAddr scalarFromBytesModOrderSym
  | 2 => pl.symAddr ed25519BasepointTableSym
  | 3 => pl.symAddr edwardsScalarMulBasepointTableSym
  | 4 => pl.symAddr edwardsCompressSym
  | 5 => pl.atomAddr cliSha512IvAtom.id
  | 6 => pl.symAddr "memcpy"
  | 7 => pl.symAddr compress512Sym
  | 8 => pl.atomAddr scalarFromHashSha512Atom.id
  | 9 => pl.symAddr scalarValMulSym
  | 10 => pl.symAddr scalarValAddSym
  | 11 => pl.symAddr rustNoAllocShimSym
  | 12 => pl.symAddr rustAllocSym
  | 13 => pl.symAddr x25519StaticSecretDropSym
  | _ => pl.atomAddr xeddsaSignMultipartAtom.id

private abbrev xeddsaStackOf : SymId → Nat
  | 0 => 80
  | 1 => 192
  | 3 => 1696
  | 4 => 1552
  | 6 => 0
  | 7 => 304
  | 8 => 4608
  | 9 => 512
  | 10 => 128
  | 11 => 0
  | 12 => 4880
  | 13 => 0
  | _ => 6208

private theorem resolveTarget_sym_zero (pl : LinkPlacement) (name : String) :
    pl.resolveTarget (.sym name false) 0 = pl.symAddr name := by
  simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
    AtomSep.ObjLink.LinkPlacement.targetBase]
  exact BitVec.add_zero _

private theorem resolveTarget_atom_zero (pl : LinkPlacement) (id : AtomSep.ObjLink.AtomId) :
    pl.resolveTarget (.atom id 0) 0 = pl.atomAddr id := by
  simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
    AtomSep.ObjLink.LinkPlacement.targetBase]
  change (pl.atomAddr id + 0#64) + 0#64 = pl.atomAddr id
  simp only [BitVec.add_zero]

private theorem xeddsa_live_veneers_loaded {pl : LinkPlacement} {ctx : SepProp}
    (hpl : KeygenCryptoPlacement pl) :
    ctx ⊢ AtomLiveVeneersLoaded xeddsaSignMultipartAtom cliKeygenXeddsaSign_hints pl := by
  refine Entails.trans (by sep_cancel : ctx ⊢ emp) ?_
  refine atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_
  rcases hlive with ⟨b, hb, hnd, hlo, hhi⟩
  have hmem : r.offset ∈ xeddsaSignCallOffs := by
    have hall :
        xeddsaSignMultipartAtom.relocs.all (fun r =>
          !(r.kind == .call26 || r.kind == .jump26) ||
          !(cliKeygenXeddsaSign_hints.blocks.any fun b =>
            !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) ||
          xeddsaSignCallOffs.contains r.offset) = true := by decide +kernel
    have h1 := List.all_eq_true.mp hall r hr
    have hany : (cliKeygenXeddsaSign_hints.blocks.any fun b =>
        !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
      List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hlo, hhi]⟩
    rcases hkind with hk | hk <;> simp [hk, hany] at h1 <;> exact h1
  exact hpl.ven_xeddsa_none hmem

private abbrev coinsFillPre (pl : LinkPlacement) (dqTape : Dfrac)
    (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8))
    (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [_, x1, x2] =>
      ⌜x1 = dstPtr ∧ x2.toNat = len ∧ dstPtr.toNat + len ≤ 2 ^ 64⌝ ∗
      ptsToUninit dstPtr len ∗ CoinsState pl dqTape nextPtr tape
  | _ => ⌜False⌝

private abbrev coinsFillPost (pl : LinkPlacement) (dqTape : Dfrac)
    (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8))
    (_ _ : List (BitVec 64)) : SepProp :=
  let nowLen := min tape.length len
  ptsTo dstPtr .full (coinsDraw tape len).1 ∗ ptsTo nextPtr dqTape (tape.take nowLen) ∗
  CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen)

private abbrev fromBytesPre (inPtr sretPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (sret : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  ⌜xs = [inPtr] ∧ sret = sretPtr ∧ bs.length = 32 ∧
    inPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
  ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32

private abbrev fromBytesPost (inPtr sretPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (_ : BitVec 64) (_ : List (BitVec 64)) : SepProp :=
  ptsTo inPtr dq bs ∗ ptsTo sretPtr .full (natToLeBytes 32 (leBytesToNat bs % edOrderL))

private abbrev mulBasePre (tableAddr outPtr scalarPtr : BitVec 64)
    (dqScalar : Dfrac) (sBytes : List (BitVec 8))
    (sret : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  ⌜sret = outPtr ∧ xs = [scalarPtr, tableAddr] ∧
    sBytes.length = 32 ∧ leBytesToNat sBytes < 2 ^ 255 ∧
    outPtr.toNat + 160 ≤ 2 ^ 64 ∧ scalarPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
  ptsToUninit outPtr 160 ∗ ptsTo scalarPtr dqScalar sBytes

private abbrev mulBasePost (outPtr scalarPtr : BitVec 64)
    (dqScalar : Dfrac) (sBytes : List (BitVec 8))
    (_ : BitVec 64) (_ : List (BitVec 64)) : SepProp :=
  (sepExists fun out : Ed51Point =>
    ⌜Ed51Valid out (edSmul (leBytesToNat sBytes) edBasepoint)⌝ ∗
    ptsTo outPtr .full (ed51Bytes out)) ∗
  ptsTo scalarPtr dqScalar sBytes

private abbrev compressPre (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : Ed51Point) (P : VerifiedLibraries.Common.EdPoint)
    (sret : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  ⌜sret = outPtr ∧ xs = [selfPtr] ∧ Ed51Valid pt P ∧
    outPtr.toNat + 32 ≤ 2 ^ 64 ∧ selfPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
  ptsToUninit outPtr 32 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt)

private abbrev compressPost (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : Ed51Point) (P : VerifiedLibraries.Common.EdPoint)
    (_ : BitVec 64) (_ : List (BitVec 64)) : SepProp :=
  ptsTo outPtr .full (encodeEd P) ∗ ptsTo selfPtr dqSelf (ed51Bytes pt)

private abbrev memcpyPre (dq : Dfrac) (srcBs : List (BitVec 8)) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [dst, src, n] =>
      ⌜srcBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs
  | _ => ⌜False⌝

private abbrev memcpyPost (dq : Dfrac) (srcBs : List (BitVec 8)) (xs rs : List (BitVec 64)) : SepProp :=
  match xs, rs with
  | [dst, src, _], [r0] => ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜r0 = dst⌝
  | _, _ => ⌜False⌝

private abbrev compress512Pre (pl : LinkPlacement) (statePtr blocksPtr : BitVec 64)
    (dqBlk : Dfrac) (initState : List.Vector (BitVec 64) 8)
    (blocksBytes : List (BitVec 8)) (nBlocks : Nat) (xs : List (BitVec 64)) : SepProp :=
  ⌜xs = [statePtr, blocksPtr, BitVec.ofNat 64 nBlocks] ∧ blocksBytes.length = 128 * nBlocks⌝ ∗
  (Sha512HwStorageInv pl ∗ sha512StateAt statePtr .full initState ∗ ptsTo blocksPtr dqBlk blocksBytes)

private abbrev compress512Post (pl : LinkPlacement) (statePtr blocksPtr : BitVec 64)
    (dqBlk : Dfrac) (initState : List.Vector (BitVec 64) 8)
    (blocksBytes : List (BitVec 8)) (_ _ : List (BitVec 64)) : SepProp :=
  Sha512HwStorageInv pl ∗
  sha512StateAt statePtr .full ((CryptoVerification.E2E.chunks128 blocksBytes).foldl sha512CompressState initState) ∗
  ptsTo blocksPtr dqBlk blocksBytes

private abbrev fromHashPre (pl : LinkPlacement) (outPtr hasherPtr : BitVec 64)
    (rem : List (BitVec 8)) (st : List.Vector (BitVec 64) 8) (blockLen : Nat)
    (xs : List (BitVec 64)) : SepProp :=
  ⌜xs = [outPtr, hasherPtr] ∧ outPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
  ptsToUninit outPtr 32 ∗ Sha512HasherAt hasherPtr rem st blockLen ∗ Sha512HwStorageInv pl

private abbrev fromHashPost (pl : LinkPlacement) (outPtr hasherPtr : BitVec 64)
    (rem : List (BitVec 8)) (st : List.Vector (BitVec 64) 8) (blockLen : Nat)
    (_ _ : List (BitVec 64)) : SepProp :=
  ptsTo outPtr .full (scalarFromSha512State st rem blockLen) ∗
  ptsToUninit hasherPtr 208 ∗ Sha512HwStorageInv pl

private abbrev scalarMulPre (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac)
    (a b : List (BitVec 8)) (sret : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  ⌜xs = [aPtr, bPtr] ∧ sret = sretPtr ∧
    a.length = 32 ∧ b.length = 32 ∧
    leBytesToNat a < edOrderL ∧ leBytesToNat b < edOrderL ∧
    aPtr.toNat + 32 ≤ 2 ^ 64 ∧ bPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
  ptsTo aPtr dqA a ∗ ptsTo bPtr dqB b ∗ ptsToUninit sretPtr 32

private abbrev scalarMulPost (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac)
    (a b : List (BitVec 8)) (_ : BitVec 64) (_ : List (BitVec 64)) : SepProp :=
  ptsTo aPtr dqA a ∗ ptsTo bPtr dqB b ∗
  ptsTo sretPtr .full (natToLeBytes 32 ((leBytesToNat a * leBytesToNat b) % edOrderL))

private abbrev scalarAddPre (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac)
    (a b : List (BitVec 8)) (sret : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  ⌜xs = [aPtr, bPtr] ∧ sret = sretPtr ∧
    a.length = 32 ∧ b.length = 32 ∧
    leBytesToNat a < edOrderL ∧ leBytesToNat b < edOrderL ∧
    aPtr.toNat + 32 ≤ 2 ^ 64 ∧ bPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
  ptsTo aPtr dqA a ∗ ptsTo bPtr dqB b ∗ ptsToUninit sretPtr 32

private abbrev scalarAddPost (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac)
    (a b : List (BitVec 8)) (_ : BitVec 64) (_ : List (BitVec 64)) : SepProp :=
  ptsTo aPtr dqA a ∗ ptsTo bPtr dqB b ∗
  ptsTo sretPtr .full (natToLeBytes 32 ((leBytesToNat a + leBytesToNat b) % edOrderL))

private abbrev noAllocPre (_ : List (BitVec 64)) : SepProp := emp
private abbrev noAllocPost (_ _ : List (BitVec 64)) : SepProp := emp

private abbrev rustAllocPre (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat)
    (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, x1] =>
      ⌜x0.toNat = req ∧ 1 ≤ req ∧ req ≤ 2 ^ 30 ∧ x1.toNat ≤ 16 ∧ x1.toNat ≤ req ∧
        poolAllocPhys req ≤ remPhys ∧ poolAllocSlots6400 req ≤ remSlots6400⌝ ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  | _ => ⌜False⌝

private abbrev rustAllocPost (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat)
    (_ rs : List (BitVec 64)) : SepProp :=
  match rs with
  | [r0] =>
      ⌜r0 ≠ 0#64 ∧ r0.toNat % 16 = 0 ∧ r0.toNat + req ≤ USER_VA_LIMIT ∧ r0.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToUninit r0 req ∗ MallocngBlock γ r0 req ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys req) (remSlots6400 - poolAllocSlots6400 req)
  | _ => ⌜False⌝

private abbrev drop32Pre (ptr : BitVec 64) (bs : List (BitVec 8)) (xs : List (BitVec 64)) : SepProp :=
  ⌜xs = [ptr] ∧ bs.length = 32 ∧ ptr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo ptr .full bs

private abbrev drop32Post (ptr : BitVec 64) (_ _ : List (BitVec 64)) : SepProp :=
  ptsToUninit ptr 32

private def xeddsaExt (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : Arm64EnvCtx :=
  { symAddr := xeddsaSymAddr pl
    callConvs := cliKeygenXeddsaSign_ccTable
    calls := fun s ccId sp =>
      (s = 0 ∧ ccId = 1 ∧ ∃ dqTape dstPtr nextPtr len tape,
        sp = mkV4GprSpec 1 3 1 (coinsFillPre pl dqTape dstPtr nextPtr len tape)
          (coinsFillPost pl dqTape dstPtr nextPtr len tape)) ∨
      (s = 1 ∧ ccId = 2 ∧ ∃ inPtr sretPtr dq bs,
        sp = mkV4SretSpec 2 1 (fromBytesPre inPtr sretPtr dq bs)
          (fromBytesPost inPtr sretPtr dq bs)) ∨
      (s = 3 ∧ ccId = 3 ∧ ∃ outPtr scalarPtr dqSc sBs,
        sp = mkV4SretSpec 3 2
          (mulBasePre (pl.symAddr ed25519BasepointTableInnerSym) outPtr scalarPtr dqSc sBs)
          (mulBasePost outPtr scalarPtr dqSc sBs)) ∨
      (s = 4 ∧ ccId = 2 ∧ ∃ outPtr selfPtr dqSelf pt P,
        sp = mkV4SretSpec 2 1 (compressPre outPtr selfPtr dqSelf pt P)
          (compressPost outPtr selfPtr dqSelf pt P)) ∨
      (s = 6 ∧ ccId = 1 ∧ ∃ dq srcBs,
        sp = mkV4GprSpec 1 3 1 (memcpyPre dq srcBs) (memcpyPost dq srcBs)) ∨
      (s = 7 ∧ ccId = 4 ∧ ∃ stPtr blkPtr dqBlk initSt blkBs nBlks,
        sp = mkV4GprSpec 4 3 0 (compress512Pre pl stPtr blkPtr dqBlk initSt blkBs nBlks)
          (compress512Post pl stPtr blkPtr dqBlk initSt blkBs)) ∨
      (s = 8 ∧ ccId = 5 ∧ ∃ outPtr hasherPtr rem st blockLen,
        sp = mkV4GprSpec 5 2 0 (fromHashPre pl outPtr hasherPtr rem st blockLen)
          (fromHashPost pl outPtr hasherPtr rem st blockLen)) ∨
      (s = 9 ∧ ccId = 3 ∧ ∃ aPtr bPtr sretPtr dqA dqB a b,
        sp = mkV4SretSpec 3 2 (scalarMulPre aPtr bPtr sretPtr dqA dqB a b)
          (scalarMulPost aPtr bPtr sretPtr dqA dqB a b)) ∨
      (s = 10 ∧ ccId = 3 ∧ ∃ aPtr bPtr sretPtr dqA dqB a b,
        sp = mkV4SretSpec 3 2 (scalarAddPre aPtr bPtr sretPtr dqA dqB a b)
          (scalarAddPost aPtr bPtr sretPtr dqA dqB a b)) ∨
      (s = 11 ∧ ccId = 6 ∧ sp = mkV4GprSpec 6 0 0 noAllocPre noAllocPost) ∨
      (s = 12 ∧ ccId = 7 ∧
        sp = mkV4GprSpec 7 2 1
          (rustAllocPre γ pl gid0 ma0 m0 paFloor saFloor 64 (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64))
          (rustAllocPost γ pl gid0 ma0 m0 paFloor saFloor 64 (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64))) ∨
      (s = 13 ∧ ccId = 8 ∧ ∃ ptr bs,
        sp = mkV4GprSpec 8 1 1 (drop32Pre ptr bs) (drop32Post ptr))
    callsInd := fun _ _ _ => False }

private def xeddsaProg : MidProg :=
  MidProg.empty.add 14 { fn := cliKeygenXeddsaSign_l2, cc := 0 }

private theorem xeddsa_prog_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
    (hpl : KeygenCryptoPlacement pl) (hplM : MallocngPlacement pl)
    (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (γ : GName) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
    (hpool : ctx ⊢ deserPoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte)
    (hhw_bit : (hwcapVal &&& 0x220000#64) ≠ 0#64)
    (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCalleeSpec hwcapVal 32 emp emp)) :
    Arm64ProgLinked onExit ctx xeddsaProg
      (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) xeddsaStackOf .sysv := by
  have hcurve := curve25519_holds hpl.curve25519
  have hctx_coins : ctx ⊢ CoinsCodeCtx pl :=
    Entails.trans hctx (by unfold KeygenCryptoLoadedCtx; sep_cancel)
  have hctx_curve : ctx ⊢ Curve25519LoadedCtx pl :=
    Entails.trans hctx (by unfold KeygenCryptoLoadedCtx; sep_cancel)
  have hctx_ed : ctx ⊢ EdwardsLoadedCtx pl :=
    Entails.trans hctx_curve (curve25519LoadedCtx_edwards pl)
  have hctx_comp : ctx ⊢ Compress512Ctx pl :=
    Entails.trans hctx (by unfold KeygenCryptoLoadedCtx; sep_cancel)
  have hctx_rt : ctx ⊢ RuntimeLoadedCtx pl :=
    Entails.trans hctx (by unfold KeygenCryptoLoadedCtx; sep_cancel)
  have hExtSound : Arm64ExtSound onExit ctx
      (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) xeddsaStackOf .sysv := by
    intro s cId cc sig sp hCall hLook hSig
    rcases hCall with
      ⟨rfl, rfl, dqTape, dstPtr, nextPtr, len, tape, rfl⟩ |
      ⟨rfl, rfl, inPtr, sretPtr, dq, bs, rfl⟩ |
      ⟨rfl, rfl, outPtr, scalarPtr, dqSc, sBs, rfl⟩ |
      ⟨rfl, rfl, outPtr, selfPtr, dqSelf, pt, P, rfl⟩ |
      ⟨rfl, rfl, dq, srcBs, rfl⟩ |
      ⟨rfl, rfl, stPtr, blkPtr, dqBlk, initSt, blkBs, nBlks, rfl⟩ |
      ⟨rfl, rfl, outPtr, hasherPtr, rem, st, blockLen, rfl⟩ |
      ⟨rfl, rfl, aPtr, bPtr, sretPtr, dqA, dqB, a, b, rfl⟩ |
      ⟨rfl, rfl, aPtr, bPtr, sretPtr, dqA, dqB, a, b, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, ptr, bs, rfl⟩
    · -- sym 0: Coins::fill_bytes
      have hcc : cc = aapcs64CallConv 3 1 0 0 false := Option.some.inj hLook.symm; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 3 1 80 .sysv := Option.some.inj hSig.symm; subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (nArgs := 3) (nRets := 1) (Nat.le_refl 80)
        (fun rb => by dsimp only [aapcs64GprVals, ratchetCoinsFillBytesUninitSpec]; exact Entails.rfl)
        (fun _ _ => by dsimp only [ratchetCoinsFillBytesUninitSpec]; exact Entails.rfl)
        (ratchet_coins_fill_bytes_uninit_sym_ok dqTape dstPtr nextPtr len tape hpl.coins hctx_coins)
    · -- sym 1: Scalar::from_bytes_mod_order
      have hcc : cc = aapcs64Sret 1 := Option.some.inj hLook.symm; subst hcc
      have hsig : sig = aapcs64SretCallSig 1 192 .sysv := Option.some.inj hSig.symm; subst hsig
      exact fnSpecAt_of_abiCallOk_sret (nArgs := 1) (Nat.le_refl 192)
        (fun rb => by
          dsimp only [aapcs64GprVals, scalarFromBytesModOrderSpec]
          refine pure_sepConj_elim_left fun ⟨hxs, hsret, hlen, hin, hout⟩ => ?_
          simp only [List.cons.injEq, and_true] at hxs
          exact pure_sepConj_intro_left ⟨hxs, hsret, hlen, hin, hout⟩ Entails.rfl)
        (fun _ _ => by dsimp only [scalarFromBytesModOrderSpec]; exact Entails.rfl)
        (hcurve.scalar_from_bytes_mod_order_ok inPtr sretPtr dq bs hctx_curve)
    · -- sym 3: EdwardsBasepointTable::mul
      have hcc : cc = aapcs64Sret 2 := Option.some.inj hLook.symm; subst hcc
      have hsig : sig = aapcs64SretCallSig 2 1696 .sysv := Option.some.inj hSig.symm; subst hsig
      have hmul := hcurve.edwards.scalar_mul_basepoint_table_ok (onExit := onExit)
        outPtr scalarPtr dqSc sBs hctx_ed
      rw [← hpl.curve25519.edwards.sym_bp_table_inner] at hmul
      exact fnSpecAt_of_abiCallOk_sret (nArgs := 2) (Nat.le_refl 1696)
        (fun rb => by
          dsimp only [aapcs64GprVals, edwardsScalarMulBasepointTableSpec]
          refine pure_sepConj_elim_left fun ⟨hsret, hxs, hlen, hlt, hout, hsc⟩ => ?_
          simp only [List.cons.injEq, and_true] at hxs
          exact pure_sepConj_intro_left ⟨hsret, hxs.1, hxs.2, hlen, hlt, hout, hsc⟩ Entails.rfl)
        (fun _ _ => by dsimp only [edwardsScalarMulBasepointTableSpec]; exact Entails.rfl)
        hmul
    · -- sym 4: EdwardsPoint::compress
      have hcc : cc = aapcs64Sret 1 := Option.some.inj hLook.symm; subst hcc
      have hsig : sig = aapcs64SretCallSig 1 1552 .sysv := Option.some.inj hSig.symm; subst hsig
      exact fnSpecAt_of_abiCallOk_sret (nArgs := 1) (Nat.le_refl 1552)
        (fun rb => by
          dsimp only [aapcs64GprVals, edwardsCompressSpec]
          refine pure_sepConj_elim_left fun ⟨hsret, hxs, hval, hout, hself⟩ => ?_
          simp only [List.cons.injEq, and_true] at hxs
          exact pure_sepConj_intro_left ⟨hsret, hxs, hval, hout, hself⟩ Entails.rfl)
        (fun _ _ => by dsimp only [edwardsCompressSpec]; exact Entails.rfl)
        (hcurve.edwards.compress_ok (onExit := onExit) outPtr selfPtr dqSelf pt P hctx_ed)
    · -- sym 6: memcpy
      have hcc : cc = aapcs64CallConv 3 1 0 0 false := Option.some.inj hLook.symm; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv := Option.some.inj hSig.symm; subst hsig
      have hMem : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
        AbiCallOk.mono_ctx
          (Entails.trans hctx_coins (by unfold CoinsCodeCtx; sep_cancel))
          (memcpy_uninit_sym_ok dq srcBs hpl.coins.sym_memcpy)
      exact fnSpecAt_of_abiCallOk_gpr (nArgs := 3) (nRets := 1) (Nat.le_refl 0)
        (fun rb => by dsimp only [aapcs64GprVals, memcpyUninitSpec]; exact Entails.rfl)
        (fun _ _ => by dsimp only [aapcs64GprVals, memcpyUninitSpec]; exact Entails.rfl)
        hMem
    · -- sym 7: compress512
      have hcc : cc = aapcs64CallConv 3 0 0 0 false := Option.some.inj hLook.symm; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 3 0 304 .sysv := Option.some.inj hSig.symm; subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (nArgs := 3) (nRets := 0) (Nat.le_refl 304)
        (fun rb => by
          dsimp only [aapcs64GprVals, compress512Spec]
          refine pure_sepConj_elim_left fun ⟨hxs, hlen⟩ => ?_
          simp only [List.cons.injEq, and_true] at hxs
          exact pure_sepConj_intro_left ⟨hxs.1, hxs.2.1, hxs.2.2, hlen⟩ Entails.rfl)
        (fun _ _ => by dsimp only [compress512Spec]; exact Entails.rfl)
        (compress512_sym_ok hpl.compress512 hctx_comp hhw_bit hhwcap stPtr blkPtr dqBlk initSt blkBs nBlks)
    · -- sym 8: Scalar::from_hash::<Sha512>
      have hcc : cc = aapcs64CallConv 2 0 0 0 false := Option.some.inj hLook.symm; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 2 0 4608 .sysv := Option.some.inj hSig.symm; subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (nArgs := 2) (nRets := 0) (Nat.le_refl 4608)
        (fun rb => by
          dsimp only [aapcs64GprVals, scalarFromHashSha512Spec]
          refine pure_sepConj_elim_left fun ⟨hxs, hout⟩ => ?_
          simp only [List.cons.injEq, and_true] at hxs
          exact pure_sepConj_intro_left ⟨hxs.1, hxs.2, hout⟩ Entails.rfl)
        (fun _ _ => by dsimp only [scalarFromHashSha512Spec]; exact Entails.rfl)
        (scalar_from_hash_sha512_atom_ok hpl outPtr hasherPtr rem st blockLen (by decide) hctx hhw_bit hhwcap)
    · -- sym 9: <Scalar as Mul>::mul
      have hcc : cc = aapcs64Sret 2 := Option.some.inj hLook.symm; subst hcc
      have hsig : sig = aapcs64SretCallSig 2 512 .sysv := Option.some.inj hSig.symm; subst hsig
      exact fnSpecAt_of_abiCallOk_sret (nArgs := 2) (Nat.le_refl 512)
        (fun rb => by
          dsimp only [aapcs64GprVals, scalarMulSpec]
          refine pure_sepConj_elim_left fun ⟨hxs, hsret, ha, hb, hal, hbl, hap, hbp, hsp⟩ => ?_
          simp only [List.cons.injEq, and_true] at hxs
          exact pure_sepConj_intro_left ⟨hxs.1, hxs.2, hsret, ha, hb, hal, hbl, hap, hbp, hsp⟩ Entails.rfl)
        (fun _ _ => by dsimp only [scalarMulSpec]; exact Entails.rfl)
        (hcurve.scalar_val_mul_ok aPtr bPtr sretPtr dqA dqB a b hctx_curve)
    · -- sym 10: <Scalar as Add>::add
      have hcc : cc = aapcs64Sret 2 := Option.some.inj hLook.symm; subst hcc
      have hsig : sig = aapcs64SretCallSig 2 128 .sysv := Option.some.inj hSig.symm; subst hsig
      exact fnSpecAt_of_abiCallOk_sret (nArgs := 2) (Nat.le_refl 128)
        (fun rb => by
          dsimp only [aapcs64GprVals, scalarAddSpec]
          refine pure_sepConj_elim_left fun ⟨hxs, hsret, ha, hb, hal, hbl, hap, hbp, hsp⟩ => ?_
          simp only [List.cons.injEq, and_true] at hxs
          exact pure_sepConj_intro_left ⟨hxs.1, hxs.2, hsret, ha, hb, hal, hbl, hap, hbp, hsp⟩ Entails.rfl)
        (fun _ _ => by dsimp only [scalarAddSpec]; exact Entails.rfl)
        (hcurve.scalar_val_add_ok aPtr bPtr sretPtr dqA dqB a b hctx_curve)
    · -- sym 11: ___rust_no_alloc_shim_is_unstable_v2
      have hcc : cc = aapcs64CallConv 0 0 0 0 false := Option.some.inj hLook.symm; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 0 0 0 .sysv := Option.some.inj hSig.symm; subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (nArgs := 0) (nRets := 0) (Nat.le_refl 0)
        (fun _ => by dsimp only [rustNoAllocShimSpec]; exact Entails.rfl)
        (fun _ _ => by dsimp only [rustNoAllocShimSpec]; exact Entails.rfl)
        (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hctx_rt)
    · -- sym 12: ___rust_alloc
      have hcc : cc = aapcs64CallConv 2 1 0 0 false := Option.some.inj hLook.symm; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 2 1 4880 .sysv := Option.some.inj hSig.symm; subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (nArgs := 2) (nRets := 1) (Nat.le_refl 4880)
        (fun rb => by dsimp only [aapcs64GprVals, rdlAllocDeserReqSpec]; exact Entails.rfl)
        (fun _ _ => by dsimp only [aapcs64GprVals, rdlAllocDeserReqSpec]; exact Entails.rfl)
        (rust_alloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          hpl.runtime hctx_rt hpool gid0 ma0 m0 paFloor saFloor 64
          (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64))
    · -- sym 13: StaticSecret::drop
      have hcc : cc = aapcs64CallConv 1 1 0 0 false := Option.some.inj hLook.symm; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 1 1 0 .sysv := Option.some.inj hSig.symm; subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (nArgs := 1) (nRets := 1) (Nat.le_refl 0)
        (fun rb => by
          dsimp only [aapcs64GprVals, x25519Drop32CallSpec]
          refine pure_sepConj_elim_left fun ⟨hxs, hlen, hptr⟩ => ?_
          simp only [List.cons.injEq, and_true] at hxs
          exact pure_sepConj_intro_left ⟨hxs, hlen, hptr⟩ Entails.rfl)
        (fun _ _ => by dsimp only [x25519Drop32CallSpec]; exact Entails.rfl)
        (hcurve.x25519_static_drop_ok 0 ptr bs hctx_curve)
  have hCode : ctx ⊢ CodeAtomLoaded xeddsaSignMultipartAtom pl :=
    Entails.trans hctx (by unfold KeygenCryptoLoadedCtx KeygenCryptoPrimaryCtx; sep_cancel)
  have hVen : ctx ⊢ AtomLiveVeneersLoaded xeddsaSignMultipartAtom cliKeygenXeddsaSign_hints pl :=
    xeddsa_live_veneers_loaded hpl
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) rfl ?_
  intro envCtx hSymAddrs _ _ hCalls
  refine arm64NoTpidr_to_with ?_
  refine (cliKeygenXeddsaSign_lowerSoundWith_liveVeneers onExit pl ctx envCtx 4880
    (fun d => xeddsaStackOf d.sym) hCode hVen ?_ ?_ ?_ ?_).forget
  · intro d hd
    simp only [cliKeygenXeddsaSign_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro desc calleeCc sig spec hmem hLook hSig hCall
    simp only [cliKeygenXeddsaSign_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only at hLook hSig hCall ⊢
      rw [resolveTarget_sym_zero]
      exact ⟨rfl, hCalls 0 1 calleeCc sig spec hLook hSig hCall⟩
    · dsimp only at hLook hSig hCall ⊢
      rw [resolveTarget_sym_zero]
      exact ⟨rfl, hCalls 1 2 calleeCc sig spec hLook hSig hCall⟩
    · dsimp only at hLook hSig hCall ⊢
      rw [resolveTarget_sym_zero]
      exact ⟨rfl, hCalls 3 3 calleeCc sig spec hLook hSig hCall⟩
    · dsimp only at hLook hSig hCall ⊢
      rw [resolveTarget_sym_zero]
      exact ⟨rfl, hCalls 4 2 calleeCc sig spec hLook hSig hCall⟩
    · dsimp only at hLook hSig hCall ⊢
      rw [resolveTarget_sym_zero]
      exact ⟨rfl, hCalls 6 1 calleeCc sig spec hLook hSig hCall⟩
    · dsimp only at hLook hSig hCall ⊢
      rw [resolveTarget_sym_zero]
      exact ⟨rfl, hCalls 7 4 calleeCc sig spec hLook hSig hCall⟩
    · dsimp only at hLook hSig hCall ⊢
      rw [resolveTarget_atom_zero]
      exact ⟨rfl, hCalls 8 5 calleeCc sig spec hLook hSig hCall⟩
    · dsimp only at hLook hSig hCall ⊢
      rw [resolveTarget_sym_zero]
      exact ⟨rfl, hCalls 9 3 calleeCc sig spec hLook hSig hCall⟩
    · dsimp only at hLook hSig hCall ⊢
      rw [resolveTarget_sym_zero]
      exact ⟨rfl, hCalls 10 3 calleeCc sig spec hLook hSig hCall⟩
    · dsimp only at hLook hSig hCall ⊢
      rw [resolveTarget_sym_zero]
      exact ⟨rfl, hCalls 11 6 calleeCc sig spec hLook hSig hCall⟩
    · dsimp only at hLook hSig hCall ⊢
      rw [resolveTarget_sym_zero]
      exact ⟨rfl, hCalls 12 7 calleeCc sig spec hLook hSig hCall⟩
    · dsimp only at hLook hSig hCall ⊢
      rw [resolveTarget_sym_zero]
      exact ⟨rfl, hCalls 13 8 calleeCc sig spec hLook hSig hCall⟩
  · intro desc hd
    simp only [cliKeygenXeddsaSign_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl
    dsimp only
    rw [resolveTarget_atom_zero, hSymAddrs]
    rfl
  · intro desc hd
    simp only [cliKeygenXeddsaSign_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl
    dsimp only
    rw [resolveTarget_sym_zero, hSymAddrs]
    exact BitVec.add_zero _

/-! ## 3. V5 Memory, Splitting, & Callee-Dispatch Helpers -/

private theorem xeddsa_midAllocaRes_eq (ab : ProofLib.V4.AllocaId → BitVec 64) :
    ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliKeygenXeddsaSign_l2.allocas ab =
      (⌜(ab 0).toNat + 1232 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 1232) := by
  have hall : cliKeygenXeddsaSign_l2.allocas.map ProofLib.V4.AllocaSlot.size = [1232] := by
    decide +kernel
  rcases h : cliKeygenXeddsaSign_l2.allocas with _ | ⟨d, _ | _⟩ <;> simp [h] at hall
  change ProofLib.Core.V5.midAllocaRes ProofLib.Arm64.V4.arm64V4Arch.logic _ ab = _
  rw [midAllocaRes_arm64_eq, ProofLib.Arm64.V4.allocaRes_singleton, hall, AtomSep.sepConj_emp]

private theorem roData_cliSha512IV_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded cliSha512IvAtom pl ⊢
      ptsTo (pl.atomAddr cliSha512IvAtom.id) .discarded (sha512StateBytes sha512IV) := by
  have hbs : cliSha512IvAtom.bytes = sha512StateBytes sha512IV := by decide +kernel
  refine Entails.trans
    (LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath.roDataAtomLoaded_ptsTo_bounds
      (atom := cliSha512IvAtom) (pl := pl)) ?_
  rw [hbs]; sep_cancel

private theorem ptsTo_split_n (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (k : Nat)
    (hk : k ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs = (ptsTo p dq (bs.take k) ∗ ptsTo (p + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  have hlen : (bs.take k).length = k := List.length_take_of_le hk
  have h := ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take k) (bs2 := bs.drop k) (by simp; omega)
  rw [List.take_append_drop, hlen] at h
  exact h

private theorem leBytes128_word128OfBytesLE {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (AsmCore.word128OfBytesLE bs 0) = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; simp at h; done)
  simp only [AsmCore.word128OfBytesLE, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE,
    AsmCore.leBytes128, AsmCore.leBytes64, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.cons_append, List.nil_append,
    List.cons.injEq, and_true]
  repeat' (first | refine And.intro ?_ ?_ | (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; interval_cases i <;> simp))

private theorem ptsTo_split_16x2_v128 (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    (hbs : bs.length = 32) :
    ptsTo p dq bs =
      (ptsTo p dq (leBytes128 (AsmCore.word128OfBytesLE (bs.take 16) 0)) ∗
       ptsTo (p + 16#64) dq (leBytes128 (AsmCore.word128OfBytesLE (bs.drop 16) 0))) := by
  rw [leBytes128_word128OfBytesLE (by simp [hbs]), leBytes128_word128OfBytesLE (by simp [hbs])]
  exact ptsTo_split_n p dq bs 16 (by omega) (by omega)

private theorem ptsTo_split_16x4_v128 (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    (hbs : bs.length = 64) :
    ptsTo p dq bs =
      (ptsTo p dq (leBytes128 (AsmCore.word128OfBytesLE (bs.take 16) 0)) ∗
       ptsTo (p + 16#64) dq (leBytes128 (AsmCore.word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
       ptsTo (p + 32#64) dq (leBytes128 (AsmCore.word128OfBytesLE ((bs.drop 32).take 16) 0)) ∗
       ptsTo (p + 48#64) dq (leBytes128 (AsmCore.word128OfBytesLE (bs.drop 48) 0))) := by
  rw [leBytes128_word128OfBytesLE (by simp [hbs]),
      leBytes128_word128OfBytesLE (by simp [hbs]),
      leBytes128_word128OfBytesLE (by simp [hbs]),
      leBytes128_word128OfBytesLE (by simp [hbs])]
  rw [ptsTo_split_n p dq bs 16 (by omega) (by omega),
      ptsTo_split_n (p + 16#64) dq (bs.drop 16) 16 (by simp [hbs]) (by simp [hbs]),
      ptsTo_split_n (p + 16#64 + 16#64) dq ((bs.drop 16).drop 16) 16 (by simp [hbs]) (by simp [hbs])]
  simp only [List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

private theorem ptsTo_split_16x8_v128 (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    (hbs : bs.length = 128) :
    ptsTo p dq bs =
      (ptsTo p dq (leBytes128 (AsmCore.word128OfBytesLE (bs.take 16) 0)) ∗
       ptsTo (p + 16#64) dq (leBytes128 (AsmCore.word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
       ptsTo (p + 32#64) dq (leBytes128 (AsmCore.word128OfBytesLE ((bs.drop 32).take 16) 0)) ∗
       ptsTo (p + 48#64) dq (leBytes128 (AsmCore.word128OfBytesLE ((bs.drop 48).take 16) 0)) ∗
       ptsTo (p + 64#64) dq (leBytes128 (AsmCore.word128OfBytesLE ((bs.drop 64).take 16) 0)) ∗
       ptsTo (p + 80#64) dq (leBytes128 (AsmCore.word128OfBytesLE ((bs.drop 80).take 16) 0)) ∗
       ptsTo (p + 96#64) dq (leBytes128 (AsmCore.word128OfBytesLE ((bs.drop 96).take 16) 0)) ∗
       ptsTo (p + 112#64) dq (leBytes128 (AsmCore.word128OfBytesLE (bs.drop 112) 0))) := by
  rw [leBytes128_word128OfBytesLE (by simp [hbs]),
      leBytes128_word128OfBytesLE (by simp [hbs]),
      leBytes128_word128OfBytesLE (by simp [hbs]),
      leBytes128_word128OfBytesLE (by simp [hbs]),
      leBytes128_word128OfBytesLE (by simp [hbs]),
      leBytes128_word128OfBytesLE (by simp [hbs]),
      leBytes128_word128OfBytesLE (by simp [hbs]),
      leBytes128_word128OfBytesLE (by simp [hbs])]
  rw [ptsTo_split_n p dq bs 16 (by omega) (by omega),
      ptsTo_split_n (p + 16#64) dq (bs.drop 16) 16 (by simp [hbs]) (by simp [hbs]),
      ptsTo_split_n (p + 16#64 + 16#64) dq ((bs.drop 16).drop 16) 16 (by simp [hbs]) (by simp [hbs]),
      ptsTo_split_n (p + 16#64 + 16#64 + 16#64) dq (((bs.drop 16).drop 16).drop 16) 16 (by simp [hbs]) (by simp [hbs]),
      ptsTo_split_n (p + 16#64 + 16#64 + 16#64 + 16#64) dq ((((bs.drop 16).drop 16).drop 16).drop 16) 16 (by simp [hbs]) (by simp [hbs]),
      ptsTo_split_n (p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) dq (((((bs.drop 16).drop 16).drop 16).drop 16).drop 16) 16 (by simp [hbs]) (by simp [hbs]),
      ptsTo_split_n (p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) dq ((((((bs.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) 16 (by simp [hbs]) (by simp [hbs])]
  simp only [List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

private theorem bupd_join2 {A B : SepProp} : ((|==> A) ∗ (|==> B)) ⊢ |==> (A ∗ B) :=
  Entails.trans (AtomSep.bupd_frame_r _ _)
    (Entails.trans (AtomSep.bupd_mono (AtomSep.bupd_frame_l _ _))
      (by rw [AtomSep.bupd_trans]; exact Entails.rfl))

private theorem entails_bupd_here {P A B R Q : SepProp} [hE : AtomSep.IPM.ElimBupd Q]
    (hSplit : P ⊢ A ∗ R) (hUpd : A ⊢ |==> B) (hCont : (B ∗ R) ⊢ Q) : P ⊢ Q :=
  Entails.trans hSplit
    (Entails.trans (sepConj_mono_left _ hUpd)
      (Entails.trans (AtomSep.bupd_frame_r _ _)
        (Entails.trans (AtomSep.bupd_mono hCont) hE.elim_bupd)))

private theorem entails_materialize_uninit {P R Q : SepProp} (addr : BitVec 64) (len : Nat)
    [hE : AtomSep.IPM.ElimUninit Q]
    (hSplit : P ⊢ ptsToUninit addr len ∗ R)
    (hCont : ∀ bs : List (BitVec 8), bs.length = len → (ptsTo addr .full bs ∗ R) ⊢ Q) :
    P ⊢ Q :=
  Entails.trans hSplit (hE.elim_uninit addr len R hCont)

private theorem entails_pure_frame {P A F : SepProp} {φ : Prop} (h : φ) (hA : P ⊢ A ∗ F) :
    P ⊢ (⌜φ⌝ ∗ A) ∗ F :=
  Entails.trans hA (sepConj_mono_left F (pure_sepConj_intro_left h Entails.rfl))

private theorem bvInsertBits_0_6_64 (b : BitVec 8) :
    BitVec.truncate 8 (ProofLib.V4.bvInsertBits 0 6 64#32 (BitVec.zeroExtend 32 b)) =
      (b &&& 0x3f#8) ||| 0x40#8 := by
  unfold ProofLib.V4.bvInsertBits
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_and]
  interval_cases i <;> simp

private theorem bvInsertBits_0_7_sign (a b : BitVec 8) :
    BitVec.truncate 8 (ProofLib.V4.bvInsertBits 0 7 (BitVec.zeroExtend 32 a) (BitVec.zeroExtend 32 b)) =
      (b &&& 0x7f#8) ||| (a &&& 0x80#8) := by
  unfold ProofLib.V4.bvInsertBits
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_and]
  interval_cases i <;> simp

private theorem truncate_and_248 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 32 b &&& 248#32) = b &&& 0xf8#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
  interval_cases i <;> simp

private theorem bitvec64_page_add_lo (x : BitVec 64) :
    (x &&& 0xfffffffffffff000#64) + (x &&& 0xfff#64) = x := by
  have h1 : (x &&& 0xfffffffffffff000#64) ||| (x &&& 0xfff#64) = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
    by_cases h12 : i < 12
    · have ha : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = false := by interval_cases i <;> decide
      have hb : (0xfff#64 : BitVec 64).getLsbD i = true := by interval_cases i <;> decide
      simp [ha, hb]
    · have h12' : 12 ≤ i := by omega
      have ha : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = true := by interval_cases i <;> decide
      have hb : (0xfff#64 : BitVec 64).getLsbD i = false := by interval_cases i <;> decide
      simp [ha, hb]
  have h2 : (x &&& 0xfffffffffffff000#64) &&& (x &&& 0xfff#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h12 : i < 12
    · have ha : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = false := by interval_cases i <;> decide
      simp [ha]
    · have h12' : 12 ≤ i := by omega
      have hb : (0xfff#64 : BitVec 64).getLsbD i = false := by interval_cases i <;> decide
      simp [hb]
  conv_rhs => rw [← h1]
  exact BitVec.add_eq_or_of_and_eq_zero _ _ h2

private theorem bv64_lsr7 (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n) >>> (7 : Nat) = BitVec.ofNat 64 (n / 128) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_and_127 (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n &&& 127#64) = BitVec.ofNat 64 (n % 128) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn, show (127 : Nat) % 2 ^ 64 = 2 ^ 7 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (2 : Nat) ^ 7 = 128 from rfl]
  exact (Nat.mod_eq_of_lt (by omega : n % 128 < 2 ^ 64)).symm

private theorem bv64_and_hi7 (n : Nat) (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n &&& 0x7fffffffffffff80#64) = BitVec.ofNat 64 (128 * (n / 128)) := by
  have h1 : (BitVec.ofNat 64 n &&& 0x7fffffffffffff80#64) ||| (BitVec.ofNat 64 n &&& 127#64) = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ofNat]
    by_cases h63 : i = 63
    · subst h63
      have htb : n.testBit 63 = false := Nat.testBit_lt_two_pow hn
      simp [htb]
    · have hor : (Nat.testBit 9223372036854775680 i || Nat.testBit 127 i) = true := by
        have : i < 63 := by omega
        interval_cases i <;> decide
      cases hb : n.testBit i <;> simp_all
  have h2 : (BitVec.ofNat 64 n &&& 0x7fffffffffffff80#64) &&& (BitVec.ofNat 64 n &&& 127#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    have hand : ((9223372036854775680#64 : BitVec 64).getLsbD i && (127#64 : BitVec 64).getLsbD i) = false := by
      interval_cases i <;> decide
    cases hb : (BitVec.ofNat 64 n).getLsbD i <;> simp_all
  have hsum := BitVec.add_eq_or_of_and_eq_zero _ _ h2
  rw [h1, bv64_and_127 n (by omega)] at hsum
  have hsplit : BitVec.ofNat 64 (128 * (n / 128)) + BitVec.ofNat 64 (n % 128) = BitVec.ofNat 64 n := by
    rw [← BitVec.ofNat_add, Nat.div_add_mod]
  bv_omega

private theorem trunc8_or64_eq (n : Nat) (hn : n ≤ 63) :
    BitVec.truncate 8 (BitVec.truncate 32 (BitVec.ofNat 64 n) ||| 64#32) = BitVec.ofNat 8 (64 + n) := by
  interval_cases n <;> decide

private theorem zext64_or64_and255_eq (n : Nat) (hn : n ≤ 63) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n) ||| 64#32) &&& 255#64) =
      BitVec.ofNat 64 (64 + n) := by
  interval_cases n <;> decide

private theorem evalOvfPred_addU_false (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    ProofLib.V4.evalOvfPred ProofLib.V4.OvfPred.addU ProofLib.V4.W.w64 a b = false := by
  unfold ProofLib.V4.evalOvfPred
  simp only [decide_eq_false_iff_not, not_le]
  exact h

private theorem leBytes128_as128_decodeLE {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (Val.decodeLE ProofLib.V4.MemW.w128 bs).as128 = bs := by
  simpa [ProofLib.V4.Val.decodeLE, ProofLib.V4.Val.as128] using leBytes128_word128OfBytesLE h

private theorem ptsTo_demote_tail (p : BitVec 64) (bs : List (BitVec 8)) (k m : Nat)
    (hk : k ≤ bs.length) (h64 : bs.length + m ≤ 2 ^ 64) :
    (ptsTo p .full bs ∗ ptsToUninit (p + BitVec.ofNat 64 bs.length) m) ⊢
      |==> (ptsTo p .full (bs.take k) ∗ ptsToUninit (p + BitVec.ofNat 64 k) (bs.length - k + m)) := by
  rw [ptsTo_split_n p .full bs k hk (by omega)]
  have hd_len : (bs.drop k).length = bs.length - k := List.length_drop
  have hu : ptsTo (p + BitVec.ofNat 64 k) .full (bs.drop k) ⊢
      |==> ptsToUninit (p + BitVec.ofNat 64 k) (bs.length - k) := by
    simpa only [hd_len] using ptsTo_uninit_of_full (p + BitVec.ofNat 64 k) (bs.drop k)
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo p .full (bs.take k) ∗
      (ptsTo (p + BitVec.ofNat 64 k) .full (bs.drop k) ∗
       ptsToUninit (p + BitVec.ofNat 64 bs.length) m)) ?_
  refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hu)
    (AtomSep.bupd_frame_r _ _))) (Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_))
  have hadd : p + BitVec.ofNat 64 k + BitVec.ofNat 64 (bs.length - k) = p + BitVec.ofNat 64 bs.length := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le hk]
  have hm := (ptsToUninit_add (addr := p + BitVec.ofNat 64 k) (m := bs.length - k) (n := m) (by omega)).symm
  rw [hadd] at hm
  rw [hm]
  exact Entails.rfl

private theorem uninit_of_16x4 (p : BitVec 64) (a b c d : List (BitVec 8))
    (ha : a.length = 16) (hb : b.length = 16) (hc : c.length = 16) (hd : d.length = 16) :
    (ptsTo p .full a ∗ ptsTo (p + 16#64) .full b ∗ ptsTo (p + 32#64) .full c ∗ ptsTo (p + 48#64) .full d) ⊢
      |==> ptsToUninit p 64 := by
  have h1 : ptsTo p .full a ⊢ |==> ptsToUninit p 16 := by simpa only [ha] using ptsTo_uninit_of_full p a
  have h2 : ptsTo (p + 16#64) .full b ⊢ |==> ptsToUninit (p + 16#64) 16 := by
    simpa only [hb] using ptsTo_uninit_of_full (p + 16#64) b
  have h3 : ptsTo (p + 32#64) .full c ⊢ |==> ptsToUninit (p + 32#64) 16 := by
    simpa only [hc] using ptsTo_uninit_of_full (p + 32#64) c
  have h4 : ptsTo (p + 48#64) .full d ⊢ |==> ptsToUninit (p + 48#64) 16 := by
    simpa only [hd] using ptsTo_uninit_of_full (p + 48#64) d
  refine Entails.trans (sepConj_mono h1 (sepConj_mono h2 (sepConj_mono h3 h4))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ bupd_join2)) ?_
  refine Entails.trans (sepConj_mono_right _ bupd_join2) ?_
  refine Entails.trans bupd_join2 (AtomSep.bupd_mono ?_)
  have u1 := ptsToUninit_add (addr := p) (m := 16) (n := 48) (by decide)
  have u2 := ptsToUninit_add (addr := p + 16#64) (m := 16) (n := 32) (by decide)
  have u3 := ptsToUninit_add (addr := p + 32#64) (m := 16) (n := 16) (by decide)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at u1 u2 u3
  rw [u1, u2, u3]; exact Entails.rfl

private theorem uninit_of_16x2 (p : BitVec 64) (a b : List (BitVec 8))
    (ha : a.length = 16) (hb : b.length = 16) :
    (ptsTo p .full a ∗ ptsTo (p + 16#64) .full b) ⊢ |==> ptsToUninit p 32 := by
  have h1 : ptsTo p .full a ⊢ |==> ptsToUninit p 16 := by simpa only [ha] using ptsTo_uninit_of_full p a
  have h2 : ptsTo (p + 16#64) .full b ⊢ |==> ptsToUninit (p + 16#64) 16 := by
    simpa only [hb] using ptsTo_uninit_of_full (p + 16#64) b
  refine Entails.trans (sepConj_mono h1 h2) (Entails.trans bupd_join2 (AtomSep.bupd_mono ?_))
  rw [show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide)]
  exact Entails.rfl

private theorem clampScalarBytes_decomp {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    [bs.getD 0 0#8 &&& 0xf8#8] ++ (((bs.drop 1).take 16).take 14) ++
      ((bs.drop 15).take 16) ++ [(bs.getD 31 0#8 &&& 0x3f#8) ||| 0x40#8] =
      clampScalarBytes bs := by
  have hcl : clampScalarBytes bs =
      [bs.getD 0 0#8 &&& 0xf8#8] ++ ((bs.drop 1).take 30) ++ [(bs.getD 31 0#8 &&& 0x7f#8) ||| 0x40#8] := by
    unfold clampScalarBytes
    rcases bs with _ | ⟨b0, rest⟩
    · simp at hlen
    · simp only [List.length_cons] at hlen
      have h31 : rest.length = 31 := by omega
      apply List.ext_getElem
      · simp [h31]
      · intro i hi1 hi2
        have hi32 : i < 32 := by simp [h31] at hi2; exact hi2
        by_cases h0 : i = 0
        · subst h0; simp [List.getD]
        · by_cases h31' : i = 31
          · subst h31'
            simp [List.getD, h31]
          · simp [
              h31]
  have hlast : (bs.getD 31 0#8 &&& 0x3f#8) ||| 0x40#8 = (bs.getD 31 0#8 &&& 0x7f#8) ||| 0x40#8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; interval_cases i <;> simp
  have hmid : (((bs.drop 1).take 16).take 14) ++ ((bs.drop 15).take 16) = (bs.drop 1).take 30 := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp only [List.length_append, List.length_take, List.length_drop, hlen] at hi1
      by_cases h14 : i < 14
      · simp [h14, hlen]
      · simp [List.getElem_append, h14, hlen]; congr 1; omega
  rw [hcl, hlast, List.append_assoc ([bs.getD 0 0#8 &&& 0xf8#8]), hmid]

private theorem xeddsaPrefixBytes_decomp :
    [0xfe#8] ++ leBytes128 0xffffffffffffffffffffffffffffffff#128 ++
      (leBytes64 0xffffffffffffffff#64).take 7 ++ leBytes64 0xffffffffffffffff#64 =
      xeddsaPrefixBytes := by
  decide +kernel

private def ivQ0 : List (BitVec 8) := (sha512StateBytes sha512IV).take 16
private def ivQ1 : List (BitVec 8) := ((sha512StateBytes sha512IV).drop 16).take 16
private def ivQ2 : List (BitVec 8) := ((sha512StateBytes sha512IV).drop 32).take 16
private def ivQ3 : List (BitVec 8) := (sha512StateBytes sha512IV).drop 48

private theorem ivQ0_len : ivQ0.length = 16 := by decide
private theorem ivQ1_len : ivQ1.length = 16 := by decide
private theorem ivQ2_len : ivQ2.length = 16 := by decide
private theorem ivQ3_len : ivQ3.length = 16 := by decide

private theorem sha512IV_split_4 (p : BitVec 64) (dq : Dfrac) :
    ptsTo p dq (sha512StateBytes sha512IV) =
      (ptsTo p dq ivQ0 ∗ ptsTo (p + 16#64) dq ivQ1 ∗
       ptsTo (p + 32#64) dq ivQ2 ∗ ptsTo (p + 48#64) dq ivQ3) := by
  have hlen : (sha512StateBytes sha512IV).length = 64 := by decide
  rw [ptsTo_split_n p dq (sha512StateBytes sha512IV) 16 (by omega) (by omega),
      ptsTo_split_n (p + 16#64) dq ((sha512StateBytes sha512IV).drop 16) 16 (by simp [hlen]) (by simp [hlen]),
      ptsTo_split_n (p + 16#64 + 16#64) dq (((sha512StateBytes sha512IV).drop 16).drop 16) 16
        (by simp [hlen]) (by simp [hlen])]
  simp only [List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rfl

private def xeddsaPost (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (dqSk dqMsg dqTape : Dfrac) (outResultPtr privKeyPtr msgPtr nextPtr : BitVec 64)
    (sk : PrivateKey) (msg tape : List (BitVec 8)) (_ _ : List (BitVec 64)) : SepProp :=
  let nowLen := min tape.length 64
  let randVec : List.Vector (BitVec 8) 64 := ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩
  ptsToU64 outResultPtr .full 0#64 ∗
  RustBoxSliceOwn (MallocngBlock γ) (outResultPtr + 8#64) .full
    (realXeddsaSignVec sk.bytes msg randVec).toList ∗
  PrivateKeyAt privKeyPtr dqSk sk ∗ ptsTo msgPtr dqMsg msg ∗
  ptsTo nextPtr dqTape (tape.take nowLen) ∗
  CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen) ∗
  Sha512HwStorageInv pl ∗
  DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

private def savedIvAt (p : BitVec 64) : SepProp :=
  ptsTo p .full ivQ3 ∗ ptsTo (p + 16#64) .full ivQ2 ∗
  ptsTo (p + 32#64) .full ivQ1 ∗ ptsTo (p + 48#64) .full ivQ0

private def xeddsaBlockPost (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (dqSk dqMsg dqTape : Dfrac) (x0 x1 x2 nextPtr : BitVec 64)
    (sk : PrivateKey) (msg tape : List (BitVec 8))
    (ab : ProofLib.V4.AllocaId → BitVec 64) (rets : List Val) : SepProp :=
  |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliKeygenXeddsaSign_l2.allocas ab ∗
        ProofLib.Arm64.V4.Bridges.matchGprList 1 rets
          (xeddsaPost γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
            dqSk dqMsg dqTape x0 x1 x2 nextPtr sk msg tape
            [x0, x1, x2, BitVec.ofNat 64 msg.length, 0#64]))

private theorem ptsTo_split_16x2 (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    (hbs : bs.length = 32) :
    ptsTo p dq bs =
      (ptsTo p dq (bs.take 16) ∗ ptsTo (p + 16#64) dq (bs.drop 16)) :=
  ptsTo_split_n p dq bs 16 (by omega) (by omega)

private theorem ptsTo_split_16x4 (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    (hbs : bs.length = 64) :
    ptsTo p dq bs =
      (ptsTo p dq (bs.take 16) ∗
       ptsTo (p + 16#64) dq ((bs.drop 16).take 16) ∗
       ptsTo (p + 32#64) dq ((bs.drop 32).take 16) ∗
       ptsTo (p + 48#64) dq (bs.drop 48)) := by
  rw [ptsTo_split_n p dq bs 16 (by omega) (by omega),
      ptsTo_split_n (p + 16#64) dq (bs.drop 16) 16 (by simp [hbs]) (by simp [hbs]),
      ptsTo_split_n (p + 16#64 + 16#64) dq ((bs.drop 16).drop 16) 16 (by simp [hbs]) (by simp [hbs])]
  simp only [List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

private theorem ptsTo_split_16x8 (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    (hbs : bs.length = 128) :
    ptsTo p dq bs =
      (ptsTo p dq (bs.take 16) ∗
       ptsTo (p + 16#64) dq ((bs.drop 16).take 16) ∗
       ptsTo (p + 32#64) dq ((bs.drop 32).take 16) ∗
       ptsTo (p + 48#64) dq ((bs.drop 48).take 16) ∗
       ptsTo (p + 64#64) dq ((bs.drop 64).take 16) ∗
       ptsTo (p + 80#64) dq ((bs.drop 80).take 16) ∗
       ptsTo (p + 96#64) dq ((bs.drop 96).take 16) ∗
       ptsTo (p + 112#64) dq (bs.drop 112)) := by
  rw [ptsTo_split_n p dq bs 16 (by omega) (by omega),
      ptsTo_split_n (p + 16#64) dq (bs.drop 16) 16 (by simp [hbs]) (by simp [hbs]),
      ptsTo_split_n (p + 16#64 + 16#64) dq ((bs.drop 16).drop 16) 16 (by simp [hbs]) (by simp [hbs]),
      ptsTo_split_n (p + 16#64 + 16#64 + 16#64) dq (((bs.drop 16).drop 16).drop 16) 16 (by simp [hbs]) (by simp [hbs]),
      ptsTo_split_n (p + 16#64 + 16#64 + 16#64 + 16#64) dq ((((bs.drop 16).drop 16).drop 16).drop 16) 16 (by simp [hbs]) (by simp [hbs]),
      ptsTo_split_n (p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) dq (((((bs.drop 16).drop 16).drop 16).drop 16).drop 16) 16 (by simp [hbs]) (by simp [hbs]),
      ptsTo_split_n (p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) dq ((((((bs.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) 16 (by simp [hbs]) (by simp [hbs])]
  simp only [List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

private theorem ptsToUninit_split (q : BitVec 64) (a b c : Nat) (hc : a + b = c) (h : a + b ≤ 2 ^ 64) :
    ptsToUninit q c = (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) := by
  rw [← hc]; exact ptsToUninit_add h

private theorem ptsToUninit_208_split16 (p : BitVec 64) :
    ptsToUninit p 208 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
       ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16 ∗
       ptsToUninit (p + 96#64) 16 ∗ ptsToUninit (p + 112#64) 16 ∗ ptsToUninit (p + 128#64) 16 ∗
       ptsToUninit (p + 144#64) 16 ∗ ptsToUninit (p + 160#64) 16 ∗ ptsToUninit (p + 176#64) 16 ∗
       ptsToUninit (p + 192#64) 16) := by
  rw [ptsToUninit_split _ 16 192 208 rfl (by omega)]
  rw [ptsToUninit_split _ 16 176 192 rfl (by omega)]
  rw [ptsToUninit_split _ 16 160 176 rfl (by omega)]
  rw [ptsToUninit_split _ 16 144 160 rfl (by omega)]
  rw [ptsToUninit_split _ 16 128 144 rfl (by omega)]
  rw [ptsToUninit_split _ 16 112 128 rfl (by omega)]
  rw [ptsToUninit_split _ 16 96 112 rfl (by omega)]
  rw [ptsToUninit_split _ 16 80 96 rfl (by omega)]
  rw [ptsToUninit_split _ 16 64 80 rfl (by omega)]
  rw [ptsToUninit_split _ 16 48 64 rfl (by omega)]
  rw [ptsToUninit_split _ 16 32 48 rfl (by omega)]
  rw [ptsToUninit_split _ 16 16 32 rfl (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

private theorem ptsTo_u64_pair_to_16 (p : BitVec 64) (a b : BitVec 64) :
    (ptsTo p .full (leBytes64 a) ∗ ptsTo (p + 8#64) .full (leBytes64 b)) =
      ptsTo p .full (leBytes64 a ++ leBytes64 b) := by
  have h := (@ptsTo_append p .full (leBytes64 a) (leBytes64 b) (by simp)).symm
  have hl : (leBytes64 a).length = 8 := by simp
  rwa [hl] at h

private theorem sha512Hasher_pack_from_buf (p : BitVec 64) (rem padBs : List (BitVec 8))
    (st : List.Vector (BitVec 64) 8) (blockLen : Nat)
    (hp_bnd : p.toNat + 208 ≤ 2 ^ 64) (hrem : rem.length < 128)
    (hbl : blockLen < 2 ^ 118) (hpad : padBs.length = 127 - rem.length) :
    (ptsTo p .full (rem ++ padBs ++ [BitVec.ofNat 8 rem.length]) ∗
     ptsTo (p + 128#64) .full (sha512StateBytes st) ∗
     ptsTo (p + 192#64) .full (leBytes64 (BitVec.ofNat 64 blockLen) ++ leBytes64 (BitVec.ofNat 64 (blockLen / 2 ^ 64)))) ⊢
      |==> Sha512HasherAt p rem st blockLen := by
  unfold Sha512HasherAt ptsToU8 ptsToU64
  rw [← ptsTo_u64_pair_to_16 (p + 192#64)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hlen127 : (rem ++ padBs).length = 127 := by simp [hpad]; omega
  rw [@ptsTo_append p .full (rem ++ padBs) [BitVec.ofNat 8 rem.length] (by simp [hlen127])]
  rw [hlen127]
  rw [@ptsTo_append p .full rem padBs (by simp [hpad]; omega)]
  have hu : ptsTo (p + BitVec.ofNat 64 rem.length) .full padBs ⊢
      |==> ptsToUninit (p + BitVec.ofNat 64 rem.length) (127 - rem.length) := by
    simpa only [hpad] using ptsTo_uninit_of_full (p + BitVec.ofNat 64 rem.length) padBs
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (p + BitVec.ofNat 64 rem.length) .full padBs ∗
      (ptsTo p .full rem ∗ ptsTo (p + 127#64) .full [BitVec.ofNat 8 rem.length] ∗
       ptsTo (p + 128#64) .full (sha512StateBytes st) ∗
       ptsTo (p + 192#64) .full (leBytes64 (BitVec.ofNat 64 blockLen)) ∗
       ptsTo (p + 200#64) .full (leBytes64 (BitVec.ofNat 64 (blockLen / 2 ^ 64))))) ?_
  refine Entails.trans (sepConj_mono_left _ hu) (Entails.trans (AtomSep.bupd_frame_r _ _)
    (AtomSep.bupd_mono (pure_sepConj_intro_left ⟨hp_bnd, hrem, hbl⟩ (by sep_perm))))

private theorem prefix_merge (p : BitVec 64) :
    (ptsTo p .full [0xfe#8] ∗
     ptsTo (p + 1#64) .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
     ptsTo (p + 17#64) .full ((leBytes64 0xffffffffffffffff#64).take 7) ∗
     ptsTo (p + 24#64) .full (leBytes64 0xffffffffffffffff#64)) =
      ptsTo p .full xeddsaPrefixBytes := by
  have h1 : (ptsTo p .full [0xfe#8] ∗
      ptsTo (p + 1#64) .full (leBytes128 0xffffffffffffffffffffffffffffffff#128)) =
      ptsTo p .full ([0xfe#8] ++ leBytes128 0xffffffffffffffffffffffffffffffff#128) := by
    have ha := (@ptsTo_append p .full [0xfe#8] (leBytes128 0xffffffffffffffffffffffffffffffff#128) (by simp)).symm
    simpa only [List.length_singleton] using ha
  have h2 : (ptsTo p .full ([0xfe#8] ++ leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
      ptsTo (p + 17#64) .full ((leBytes64 0xffffffffffffffff#64).take 7)) =
      ptsTo p .full ([0xfe#8] ++ leBytes128 0xffffffffffffffffffffffffffffffff#128 ++
        (leBytes64 0xffffffffffffffff#64).take 7) := by
    have ha := (@ptsTo_append p .full ([0xfe#8] ++ leBytes128 0xffffffffffffffffffffffffffffffff#128)
      ((leBytes64 0xffffffffffffffff#64).take 7) (by simp)).symm
    have hl : ([0xfe#8] ++ leBytes128 0xffffffffffffffffffffffffffffffff#128).length = 17 := by simp
    rw [hl] at ha; exact ha
  have h3 : (ptsTo p .full ([0xfe#8] ++ leBytes128 0xffffffffffffffffffffffffffffffff#128 ++
        (leBytes64 0xffffffffffffffff#64).take 7) ∗
      ptsTo (p + 24#64) .full (leBytes64 0xffffffffffffffff#64)) =
      ptsTo p .full xeddsaPrefixBytes := by
    have ha := (@ptsTo_append p .full ([0xfe#8] ++ leBytes128 0xffffffffffffffffffffffffffffffff#128 ++
        (leBytes64 0xffffffffffffffff#64).take 7)
      (leBytes64 0xffffffffffffffff#64) (by simp)).symm
    have hl : ([0xfe#8] ++ leBytes128 0xffffffffffffffffffffffffffffffff#128 ++
        (leBytes64 0xffffffffffffffff#64).take 7).length = 24 := by simp
    rw [hl, xeddsaPrefixBytes_decomp] at ha; exact ha
  rw [← sepConj_assoc, ← sepConj_assoc, h1, h2, h3]

private theorem uninit_of_full_len (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  simpa only [h] using ptsTo_uninit_of_full p bs

private theorem uninit_of_13x16 (p : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : List (BitVec 8))
    (h0 : b0.length = 16) (h1 : b1.length = 16) (h2 : b2.length = 16) (h3 : b3.length = 16)
    (h4 : b4.length = 16) (h5 : b5.length = 16) (h6 : b6.length = 16) (h7 : b7.length = 16)
    (h8 : b8.length = 16) (h9 : b9.length = 16) (h10 : b10.length = 16)
    (h11 : b11.length = 16) (h12 : b12.length = 16) :
    (ptsTo p .full b0 ∗ ptsTo (p + 16#64) .full b1 ∗ ptsTo (p + 32#64) .full b2 ∗
     ptsTo (p + 48#64) .full b3 ∗ ptsTo (p + 64#64) .full b4 ∗ ptsTo (p + 80#64) .full b5 ∗
     ptsTo (p + 96#64) .full b6 ∗ ptsTo (p + 112#64) .full b7 ∗ ptsTo (p + 128#64) .full b8 ∗
     ptsTo (p + 144#64) .full b9 ∗ ptsTo (p + 160#64) .full b10 ∗ ptsTo (p + 176#64) .full b11 ∗
     ptsTo (p + 192#64) .full b12) ⊢
      |==> ptsToUninit p 208 := by
  have f0 := uninit_of_full_len p b0 16 h0
  have f1 := uninit_of_full_len (p + 16#64) b1 16 h1
  have f2 := uninit_of_full_len (p + 32#64) b2 16 h2
  have f3 := uninit_of_full_len (p + 48#64) b3 16 h3
  have f4 := uninit_of_full_len (p + 64#64) b4 16 h4
  have f5 := uninit_of_full_len (p + 80#64) b5 16 h5
  have f6 := uninit_of_full_len (p + 96#64) b6 16 h6
  have f7 := uninit_of_full_len (p + 112#64) b7 16 h7
  have f8 := uninit_of_full_len (p + 128#64) b8 16 h8
  have f9 := uninit_of_full_len (p + 144#64) b9 16 h9
  have f10 := uninit_of_full_len (p + 160#64) b10 16 h10
  have f11 := uninit_of_full_len (p + 176#64) b11 16 h11
  have f12 := uninit_of_full_len (p + 192#64) b12 16 h12
  refine Entails.trans
    (sepConj_mono f0 (sepConj_mono f1 (sepConj_mono f2 (sepConj_mono f3
      (sepConj_mono f4 (sepConj_mono f5 (sepConj_mono f6 (sepConj_mono f7
        (sepConj_mono f8 (sepConj_mono f9 (sepConj_mono f10 (sepConj_mono f11 f12)))))))))))) ?_
  iterate 11 (refine Entails.trans (by
    first
    | exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ bupd_join2))))))))))
    | exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ bupd_join2)))))))))
    | exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ bupd_join2))))))))
    | exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ bupd_join2)))))))
    | exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ bupd_join2))))))
    | exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ bupd_join2)))))
    | exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ bupd_join2))))
    | exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ bupd_join2)))
    | exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ bupd_join2))
    | exact sepConj_mono_right _ (sepConj_mono_right _ bupd_join2)
    | exact sepConj_mono_right _ bupd_join2) ?_)
  refine Entails.trans bupd_join2 (AtomSep.bupd_mono ?_)
  rw [ptsToUninit_208_split16 p]; exact Entails.rfl

private theorem ptsToUninit_640_b7_split (p : BitVec 64) :
    ptsToUninit (p + 0x250#64) 640 =
      (ptsToUninit (p + 0x250#64) 32 ∗
       ptsToUninit (p + 0x270#64) 32 ∗
       ptsToUninit (p + 0x290#64) 16 ∗ ptsToUninit (p + 0x2a0#64) 16 ∗
       ptsToUninit (p + 0x2b0#64) 16 ∗ ptsToUninit (p + 0x2c0#64) 16 ∗
       ptsToUninit (p + 0x2d0#64) 64 ∗
       ptsToUninit (p + 0x310#64) 16 ∗ ptsToUninit (p + 0x320#64) 16 ∗
       ptsToUninit (p + 0x330#64) 16 ∗ ptsToUninit (p + 0x340#64) 16 ∗
       ptsToUninit (p + 0x350#64) 8 ∗ ptsToUninit (p + 0x358#64) 8 ∗
       ptsToUninit (p + 0x360#64) 32 ∗
       ptsToUninit (p + 0x380#64) 208 ∗
       ptsToUninit (p + 0x450#64) 128) := by
  rw [ptsToUninit_split _ 32 608 640 rfl (by omega)]
  rw [ptsToUninit_split _ 32 576 608 rfl (by omega)]
  rw [ptsToUninit_split _ 16 560 576 rfl (by omega)]
  rw [ptsToUninit_split _ 16 544 560 rfl (by omega)]
  rw [ptsToUninit_split _ 16 528 544 rfl (by omega)]
  rw [ptsToUninit_split _ 16 512 528 rfl (by omega)]
  rw [ptsToUninit_split _ 64 448 512 rfl (by omega)]
  rw [ptsToUninit_split _ 16 432 448 rfl (by omega)]
  rw [ptsToUninit_split _ 16 416 432 rfl (by omega)]
  rw [ptsToUninit_split _ 16 400 416 rfl (by omega)]
  rw [ptsToUninit_split _ 16 384 400 rfl (by omega)]
  rw [ptsToUninit_split _ 8 376 384 rfl (by omega)]
  rw [ptsToUninit_split _ 8 368 376 rfl (by omega)]
  rw [ptsToUninit_split _ 32 336 368 rfl (by omega)]
  rw [ptsToUninit_split _ 208 128 336 rfl (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

private theorem demote_ab0_64_to_4x16 (p : BitVec 64) :
    (ptsTo p .full (leBytes64 0#64) ∗ ptsToUninit (p + 8#64) 56) ⊢
      |==> (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗
            ptsToUninit (p + 32#64) 16 ∗ ptsToUninit (p + 48#64) 16) := by
  have h1 : ptsTo p .full (leBytes64 0#64) ⊢ |==> ptsToUninit p 8 := by
    have hlen : (leBytes64 0#64).length = 8 := by simp
    simpa only [hlen] using ptsTo_uninit_of_full p (leBytes64 0#64)
  refine Entails.trans (sepConj_mono_left _ h1) (Entails.trans (AtomSep.bupd_frame_r _ _)
    (AtomSep.bupd_mono ?_))
  rw [← ptsToUninit_add (addr := p) (m := 8) (n := 56) (by omega)]
  rw [show (8 + 56 : Nat) = 16 + 48 from rfl, ptsToUninit_add (by omega)]
  rw [show (48 : Nat) = 16 + 32 from rfl, ptsToUninit_add (by omega)]
  rw [show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  exact Entails.rfl

private theorem list_drop31_eq_singleton {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    bs.drop 31 = [bs.getD 31 0#8] := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    have hi0 : i = 0 := by simp at hi2; omega
    subst hi0
    simp [List.getD_eq_getElem?_getD, hlen]

private theorem encodeLE_decodeLE_16 {bs : List (BitVec 8)} (h : bs.length = 16) :
    Val.encodeLE ProofLib.V4.MemW.w128 (Val.decodeLE ProofLib.V4.MemW.w128 bs) = bs := by
  simpa [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.decodeLE] using leBytes128_word128OfBytesLE h

private theorem ptsTo_ab0_part1_split (p : BitVec 64) :
    ptsToUninit p 1232 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 56 ∗
       ptsToUninit (p + 0x40#64) 1 ∗ ptsToUninit (p + 0x41#64) 16 ∗
       ptsToUninit (p + 0x51#64) 14 ∗ ptsToUninit (p + 0x5f#64) 1 ∗
       ptsToUninit (p + 0x60#64) 16 ∗ ptsToUninit (p + 0x70#64) 16 ∗
       ptsToUninit (p + 0x80#64) 16 ∗ ptsToUninit (p + 0x90#64) 16 ∗
       ptsToUninit (p + 0xa0#64) 32 ∗ ptsToUninit (p + 0xc0#64) 160 ∗
       ptsToUninit (p + 0x160#64) 32 ∗
       ptsToUninit (p + 0x180#64) 208 ∗
       ptsToUninit (p + 0x250#64) 640) := by
  rw [ptsToUninit_split _ 8 1224 1232 rfl (by omega)]
  rw [ptsToUninit_split _ 56 1168 1224 rfl (by omega)]
  rw [ptsToUninit_split _ 1 1167 1168 rfl (by omega)]
  rw [ptsToUninit_split _ 16 1151 1167 rfl (by omega)]
  rw [ptsToUninit_split _ 14 1137 1151 rfl (by omega)]
  rw [ptsToUninit_split _ 1 1136 1137 rfl (by omega)]
  rw [ptsToUninit_split _ 16 1120 1136 rfl (by omega)]
  rw [ptsToUninit_split _ 16 1104 1120 rfl (by omega)]
  rw [ptsToUninit_split _ 16 1088 1104 rfl (by omega)]
  rw [ptsToUninit_split _ 16 1072 1088 rfl (by omega)]
  rw [ptsToUninit_split _ 32 1040 1072 rfl (by omega)]
  rw [ptsToUninit_split _ 160 880 1040 rfl (by omega)]
  rw [ptsToUninit_split _ 32 848 880 rfl (by omega)]
  rw [ptsToUninit_split _ 208 640 848 rfl (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

private theorem ptsTo_h1_init_split (p : BitVec 64) :
    ptsToUninit (p + 0x180#64) 208 =
      (ptsToUninit (p + 0x180#64) 1 ∗ ptsToUninit (p + 0x181#64) 16 ∗
       ptsToUninit (p + 0x191#64) 8 ∗ ptsToUninit (p + 0x199#64) 7 ∗
       ptsToUninit (p + 0x1a0#64) 16 ∗ ptsToUninit (p + 0x1b0#64) 16 ∗
       ptsToUninit (p + 0x1c0#64) 64 ∗
       ptsToUninit (p + 0x200#64) 16 ∗ ptsToUninit (p + 0x210#64) 16 ∗
       ptsToUninit (p + 0x220#64) 16 ∗ ptsToUninit (p + 0x230#64) 16 ∗
       ptsToUninit (p + 0x240#64) 8 ∗ ptsToUninit (p + 0x248#64) 8) := by
  rw [ptsToUninit_split (p + 0x180#64) 1 207 208 rfl (by omega)]
  rw [ptsToUninit_split (p + 0x180#64 + 1#64) 16 191 207 rfl (by omega)]
  rw [ptsToUninit_split (p + 0x180#64 + 1#64 + 16#64) 8 183 191 rfl (by omega)]
  rw [ptsToUninit_split (p + 0x180#64 + 1#64 + 16#64 + 8#64) 7 176 183 rfl (by omega)]
  rw [ptsToUninit_split (p + 0x180#64 + 1#64 + 16#64 + 8#64 + 7#64) 16 160 176 rfl (by omega)]
  rw [ptsToUninit_split (p + 0x180#64 + 1#64 + 16#64 + 8#64 + 7#64 + 16#64) 16 144 160 rfl (by omega)]
  rw [ptsToUninit_split (p + 0x180#64 + 1#64 + 16#64 + 8#64 + 7#64 + 16#64 + 16#64) 64 80 144 rfl (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_split (p + 0x200#64) 16 64 80 rfl (by omega)]
  rw [ptsToUninit_split (p + 0x200#64 + 16#64) 16 48 64 rfl (by omega)]
  rw [ptsToUninit_split (p + 0x200#64 + 16#64 + 16#64) 16 32 48 rfl (by omega)]
  rw [ptsToUninit_split (p + 0x200#64 + 16#64 + 16#64 + 16#64) 16 16 32 rfl (by omega)]
  rw [ptsToUninit_split (p + 0x200#64 + 16#64 + 16#64 + 16#64 + 16#64) 8 8 16 rfl (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

private theorem xeddsaExt_calls_coinsFill {γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400}
    (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8)) :
    (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).calls 0 1
      (mkV4GprSpec 1 3 1 (coinsFillPre pl dqTape dstPtr nextPtr len tape)
        (coinsFillPost pl dqTape dstPtr nextPtr len tape)) :=
  Or.inl ⟨rfl, rfl, dqTape, dstPtr, nextPtr, len, tape, rfl⟩

private theorem xeddsaExt_calls_fromBytes {γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400}
    (inPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).calls 1 2
      (mkV4SretSpec 2 1 (fromBytesPre inPtr sretPtr dq bs)
        (fromBytesPost inPtr sretPtr dq bs)) :=
  Or.inr (Or.inl ⟨rfl, rfl, inPtr, sretPtr, dq, bs, rfl⟩)

private theorem xeddsaExt_calls_mulBase {γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400}
    (outPtr scalarPtr : BitVec 64) (dqSc : Dfrac) (sBs : List (BitVec 8)) :
    (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).calls 3 3
      (mkV4SretSpec 3 2
        (mulBasePre (pl.symAddr ed25519BasepointTableInnerSym) outPtr scalarPtr dqSc sBs)
        (mulBasePost outPtr scalarPtr dqSc sBs)) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, rfl, outPtr, scalarPtr, dqSc, sBs, rfl⟩))

private theorem xeddsaExt_calls_compress {γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400}
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : VerifiedLibraries.Common.EdPoint) :
    (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).calls 4 2
      (mkV4SretSpec 2 1 (compressPre outPtr selfPtr dqSelf pt P)
        (compressPost outPtr selfPtr dqSelf pt P)) :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, outPtr, selfPtr, dqSelf, pt, P, rfl⟩)))

private theorem xeddsaExt_calls_memcpy {γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400}
    (dq : Dfrac) (srcBs : List (BitVec 8)) :
    (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).calls 6 1
      (mkV4GprSpec 1 3 1 (memcpyPre dq srcBs) (memcpyPost dq srcBs)) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dq, srcBs, rfl⟩))))

private theorem xeddsaExt_calls_compress512 {γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400}
    (stPtr blkPtr : BitVec 64) (dqBlk : Dfrac) (initSt : List.Vector (BitVec 64) 8)
    (blkBs : List (BitVec 8)) (nBlks : Nat) :
    (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).calls 7 4
      (mkV4GprSpec 4 3 0 (compress512Pre pl stPtr blkPtr dqBlk initSt blkBs nBlks)
        (compress512Post pl stPtr blkPtr dqBlk initSt blkBs)) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, stPtr, blkPtr, dqBlk, initSt, blkBs, nBlks, rfl⟩)))))

private theorem xeddsaExt_calls_fromHash {γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400}
    (outPtr hasherPtr : BitVec 64) (rem : List (BitVec 8)) (st : List.Vector (BitVec 64) 8)
    (blockLen : Nat) :
    (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).calls 8 5
      (mkV4GprSpec 5 2 0 (fromHashPre pl outPtr hasherPtr rem st blockLen)
        (fromHashPost pl outPtr hasherPtr rem st blockLen)) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, outPtr, hasherPtr, rem, st, blockLen, rfl⟩))))))

private theorem xeddsaExt_calls_scalarMul {γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400}
    (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac) (a b : List (BitVec 8)) :
    (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).calls 9 3
      (mkV4SretSpec 3 2 (scalarMulPre aPtr bPtr sretPtr dqA dqB a b)
        (scalarMulPost aPtr bPtr sretPtr dqA dqB a b)) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, aPtr, bPtr, sretPtr, dqA, dqB, a, b, rfl⟩)))))))

private theorem xeddsaExt_calls_scalarAdd {γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400}
    (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac) (a b : List (BitVec 8)) :
    (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).calls 10 3
      (mkV4SretSpec 3 2 (scalarAddPre aPtr bPtr sretPtr dqA dqB a b)
        (scalarAddPost aPtr bPtr sretPtr dqA dqB a b)) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, aPtr, bPtr, sretPtr, dqA, dqB, a, b, rfl⟩))))))))

private theorem xeddsaExt_calls_noAlloc {γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400} :
    (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).calls 11 6
      (mkV4GprSpec 6 0 0 noAllocPre noAllocPost) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))

private theorem xeddsaExt_calls_rustAlloc {γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400} :
    (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).calls 12 7
      (mkV4GprSpec 7 2 1
        (rustAllocPre γ pl gid0 ma0 m0 paFloor saFloor 64 (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64))
        (rustAllocPost γ pl gid0 ma0 m0 paFloor saFloor 64 (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64))) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))

private theorem xeddsaExt_calls_drop32 {γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400}
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).calls 13 8
      (mkV4GprSpec 8 1 1 (drop32Pre ptr bs) (drop32Post ptr)) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ptr, bs, rfl⟩))))))))))

/-! ## 4. Modular `wpBlockTerm` Proofs & Public Top-Level Contracts -/

/-- Block 6 (`64 ≤ pos < 128` in Hasher 1): appends 64B `Z` with overflow compression and jumps to B7. -/
private theorem xeddsa_block6_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {γ : GName} {gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat}
    {dqSk dqMsg dqTape : Dfrac} {x0 x1 x2 nextPtr : BitVec 64}
    {sk : PrivateKey} {msg tape : List (BitVec 8)}
    {ab : ProofLib.V4.AllocaId → BitVec 64}
    (hab_bnd : (ab 0).toNat + 1232 ≤ 2 ^ 64)
    {st : List.Vector (BitVec 64) 8} {rem : List (BitVec 8)} {blockLen : Nat}
    (hrem_lo : 64 ≤ rem.length) (hrem_hi : rem.length < 128)
    (hbl_lt : blockLen < 2 ^ 60)
    (F_rest : SepProp)
    (hB7 : ∀ (st' : List.Vector (BitVec 64) 8) (rem' : List (BitVec 8)) (bl' : Nat),
      st' = sha512CompressState st (rem ++ (coinsDraw tape 64).1.take (128 - rem.length)) →
      rem' = (coinsDraw tape 64).1.drop (128 - rem.length) →
      bl' = blockLen + 1 →
      (Sha512HasherAt (ab 0 + 384#64) rem' st' bl' ∗
       ptsTo (ab 0 + 96#64) .full (coinsDraw tape 64).1 ∗
       Sha512HwStorageInv pl ∗ F_rest) ⊢
      wpBlockTerm
        (progArch arm64V4Arch .erased xeddsaProg
          (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) {} (fun o _ => onExit o))
        .erased (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) {}
        cliKeygenXeddsaSign_l2 ab
        (xeddsaBlockPost γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
          dqSk dqMsg dqTape x0 x1 x2 nextPtr sk msg tape ab)
        (xeddsaBlockPost γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
          dqSk dqMsg dqTape x0 x1 x2 nextPtr sk msg tape ab)
        (fun o _ => onExit o) 7
        [Val.int .w64 x0, Val.int .w64 (BitVec.ofNat 64 msg.length), Val.int .w64 x2,
         Val.int .w64 (BitVec.zeroExtend 64 ((xeddsaCapA sk).getD 31 0#8)),
         Val.int .w64 (pl.symAddr ed25519BasepointTableSym &&& 0xfffffffffffff000#64),
         Val.int .w64 (ab 0 + 1232#64)]) :
    (ptsTo (ab 0 + 384#64) .full rem ∗
     ptsToUninit (ab 0 + 384#64 + BitVec.ofNat 64 rem.length) (127 - rem.length) ∗
     ptsTo (ab 0 + 511#64) .full [BitVec.ofNat 8 rem.length] ∗
     ptsTo (ab 0 + 512#64) .full (sha512StateBytes st) ∗
     ptsTo (ab 0 + 576#64) .full (leBytes64 (BitVec.ofNat 64 blockLen)) ∗
     ptsTo (ab 0 + 584#64) .full (leBytes64 0#64) ∗
     ptsTo (ab 0 + 96#64) .full (coinsDraw tape 64).1 ∗
     Sha512HwStorageInv pl ∗ F_rest) ⊢
    wpBlockTerm
      (progArch arm64V4Arch .erased xeddsaProg
        (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) {} (fun o _ => onExit o))
      .erased (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) {}
      cliKeygenXeddsaSign_l2 ab
      (xeddsaBlockPost γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
        dqSk dqMsg dqTape x0 x1 x2 nextPtr sk msg tape ab)
      (xeddsaBlockPost γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
        dqSk dqMsg dqTape x0 x1 x2 nextPtr sk msg tape ab)
      (fun o _ => onExit o) 6
      [Val.int .w64 x0, Val.int .w64 (BitVec.ofNat 64 msg.length), Val.int .w64 x2,
       Val.int .w64 (BitVec.zeroExtend 64 ((xeddsaCapA sk).getD 31 0#8)),
       Val.int .w64 (pl.symAddr ed25519BasepointTableSym &&& 0xfffffffffffff000#64),
       Val.int .w64 (ab 0 + 384#64), Val.int .w64 (ab 0 + 1232#64),
       Val.int .w64 (BitVec.ofNat 64 rem.length)] := by
  set z := (coinsDraw tape 64).1
  have hz_len : z.length = 64 := coinsDraw_fst_length tape 64
  set k1 := 128 - rem.length
  set k2 := rem.length - 64
  have hk1_le : k1 ≤ 64 := by omega
  have hk1_add : rem.length + k1 = 128 := by omega
  have hk2_eq : 64 - k1 = k2 := by omega
  prog_enter
  prog_steps_block
  -- Demote pos byte at ab 0 + 511 and merge with tail uninit -> ptsToUninit (ab 0 + 384 + rem.length) k1
  have hdem_tail :
      (ptsToUninit (ab 0 + 384#64 + BitVec.ofNat 64 rem.length) (127 - rem.length) ∗
       ptsTo (ab 0 + 511#64) .full [BitVec.ofNat 8 rem.length]) ⊢
      |==> ptsToUninit (ab 0 + 384#64 + BitVec.ofNat 64 rem.length) k1 := by
    have h1 : ptsTo (ab 0 + 511#64) .full [BitVec.ofNat 8 rem.length] ⊢ |==> ptsToUninit (ab 0 + 511#64) 1 :=
      uninit_of_full_len _ _ 1 rfl
    refine Entails.trans (sepConj_mono_right _ h1) (Entails.trans (AtomSep.bupd_frame_l _ _)
      (AtomSep.bupd_mono ?_))
    have hadd : ab 0 + 384#64 + BitVec.ofNat 64 rem.length + BitVec.ofNat 64 (127 - rem.length) = ab 0 + 511#64 := by
      rw [BitVec.add_assoc (ab 0 + 384#64), ← BitVec.ofNat_add, show rem.length + (127 - rem.length) = 127 by omega,
          BitVec.add_assoc, ← BitVec.ofNat_add]
    have hm := (ptsToUninit_add (addr := ab 0 + 384#64 + BitVec.ofNat 64 rem.length)
      (m := 127 - rem.length) (n := 1) (by omega)).symm
    rw [hadd, show 127 - rem.length + 1 = k1 by omega] at hm
    rw [hm]; exact Entails.rfl
  refine entails_bupd_here (hE := instElimBupdArm64WpOpsProgCall _ _ _ _ _ _ _ _ _ _ _)
    (by sep_cancel; exact Entails.rfl) hdem_tail ?_
  -- Split Z into take k1 and drop k1
  rw [ptsTo_split_n (ab 0 + 96#64) .full z k1 (by omega) (by omega)]
  have hsub1 : (128#64 : BitVec 64) - BitVec.ofNat 64 rem.length = BitVec.ofNat 64 k1 := by
    apply BitVec.eq_of_toNat_eq; simp [k1]; omega
  -- Call memcpy(ab 0 + 384 + rem.length, ab 0 + 96, k1)
  refine wpProgOps_call_ext_gpr1 (nArgs := 3)
    (preFn := memcpyPre .full (z.take k1))
    (postFn := memcpyPost .full (z.take k1))
    (xs := [ab 0 + 384#64 + BitVec.ofNat 64 rem.length, ab 0 + 96#64, BitVec.ofNat 64 k1])
    rfl (xeddsaExt_calls_memcpy .full (z.take k1))
    (by simp [ProofLib.V4.envGetList, hsub1]) rfl
    (by
      dsimp only [memcpyPre]
      have hk1_tn : (BitVec.ofNat 64 k1).toNat = k1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hk1_tn]
      exact entails_pure_frame ⟨by simp [hz_len]; omega, by bv_omega, by bv_omega⟩
        (by sep_cancel; exact Entails.rfl))
    ?_
  intro _
  dsimp only [memcpyPost]
  prog_steps_block
  -- Merge rem ++ z.take k1 into 128B block at ab 0 + 384
  have hblk_merge :
      (ptsTo (ab 0 + 384#64) .full rem ∗
       ptsTo (ab 0 + 384#64 + BitVec.ofNat 64 rem.length) .full (z.take k1)) =
      ptsTo (ab 0 + 384#64) .full (rem ++ z.take k1) :=
    (@ptsTo_append (ab 0 + 384#64) .full rem (z.take k1) (by simp [hz_len]; omega)).symm
  have hbl_no_carry :
      ProofLib.V4.evalOvfPred ProofLib.V4.OvfPred.addU ProofLib.V4.W.w64
        (BitVec.ofNat 64 blockLen) 1#64 = false :=
    evalOvfPred_addU_false _ _ (by simp; omega)
  -- Call compress512(ab 0 + 512, ab 0 + 384, 1)
  refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
    (ptsTo (ab 0 + 384#64) .full rem ∗
     ptsTo (ab 0 + 384#64 + BitVec.ofNat 64 rem.length) .full (z.take k1)) ∗ _) ?_
  rw [hblk_merge]
  refine wpProgOps_call_ext_gpr0 (nArgs := 3)
    (preFn := compress512Pre pl (ab 0 + 512#64) (ab 0 + 384#64) .full st (rem ++ z.take k1) 1)
    (postFn := compress512Post pl (ab 0 + 512#64) (ab 0 + 384#64) .full st (rem ++ z.take k1))
    (xs := [ab 0 + 512#64, ab 0 + 384#64, 1#64])
    rfl (xeddsaExt_calls_compress512 (ab 0 + 512#64) (ab 0 + 384#64) .full st (rem ++ z.take k1) 1)
    rfl rfl
    (by
      dsimp only [compress512Pre, sha512StateAt]
      exact entails_pure_frame
        ⟨rfl, by simp [hz_len]; omega⟩
        (by sep_cancel; exact Entails.rfl))
    ?_
  dsimp only [compress512Post, sha512StateAt]
  have hfold1 : (CryptoVerification.E2E.chunks128 (rem ++ z.take k1)).foldl sha512CompressState st =
      sha512CompressState st (rem ++ z.take k1) := by
    rw [chunks128_spec_eq (n := 1) (by simp [hz_len]; omega)]
    unfold chunks128
    simp [List.range_succ, List.take_of_length_le (by simp [hz_len]; omega : (rem ++ z.take k1).length ≤ 128)]
  rw [hfold1]
  -- Demote 128B block at ab 0 + 384 -> k2 + (127 - k2) + 1 uninit
  have hdem_blk :
      ptsTo (ab 0 + 384#64) .full (rem ++ z.take k1) ⊢
      |==> (ptsToUninit (ab 0 + 384#64) k2 ∗
            ptsToUninit (ab 0 + 384#64 + BitVec.ofNat 64 k2) (127 - k2) ∗
            ptsToUninit (ab 0 + 511#64) 1) := by
    have h1 := uninit_of_full_len (ab 0 + 384#64) (rem ++ z.take k1) 128 (by simp [hz_len]; omega)
    refine Entails.trans h1 (AtomSep.bupd_mono ?_)
    have u1 := ptsToUninit_add (addr := ab 0 + 384#64) (m := 127) (n := 1) (by omega)
    have u2 := ptsToUninit_add (addr := ab 0 + 384#64) (m := k2) (n := 127 - k2) (by omega)
    rw [show k2 + (127 - k2) = 127 by omega] at u2
    rw [show (127 + 1 : Nat) = 128 from rfl] at u1
    rw [u1, u2]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, sepConj_assoc]
    exact Entails.rfl
  prog_steps_block
  refine entails_bupd_here (hE := instElimBupdArm64WpOpsStore _ _ _ _ _ _ _ _ _ _ _)
    (by sep_cancel; exact Entails.rfl) hdem_blk ?_
  prog_steps_block
  have hsub2 : BitVec.ofNat 64 rem.length - 64#64 = BitVec.ofNat 64 k2 := by
    apply BitVec.eq_of_toNat_eq; simp [k2]; omega
  have hand0 : (BitVec.ofNat 64 k2 &&& 0x7fffffffffffff80#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat]
    by_cases h7 : i < 7
    · have hb : Nat.testBit 9223372036854775680 i = false := by interval_cases i <;> decide
      simp [hb]
    · have hdiv : k2 / 2 ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le (by omega : k2 < 2 ^ 7) (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  -- Call memcpy(ab 0 + 384, ab 0 + 96 + k1, k2)
  refine wpProgOps_call_ext_gpr1 (nArgs := 3)
    (preFn := memcpyPre .full (z.drop k1))
    (postFn := memcpyPost .full (z.drop k1))
    (xs := [ab 0 + 384#64, ab 0 + 96#64 + BitVec.ofNat 64 k1, BitVec.ofNat 64 k2])
    rfl (xeddsaExt_calls_memcpy .full (z.drop k1))
    (by simp [ProofLib.V4.envGetList, hsub1, hsub2, hand0]) rfl
    (by
      dsimp only [memcpyPre]
      have hk2_tn : (BitVec.ofNat 64 k2).toNat = k2 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hk2_tn]
      exact entails_pure_frame ⟨by simp [hz_len]; omega, by bv_omega, by bv_omega⟩
        (by sep_cancel; exact Entails.rfl))
    ?_
  intro _
  dsimp only [memcpyPost]
  dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList]
  -- Reassemble Z and Sha512HasherAt at ab 0 + 384, then invoke hB7!
  have hz_merge :
      (ptsTo (ab 0 + 96#64) .full (z.take k1) ∗
       ptsTo (ab 0 + 96#64 + BitVec.ofNat 64 k1) .full (z.drop k1)) =
      ptsTo (ab 0 + 96#64) .full z :=
    (ptsTo_split_n (ab 0 + 96#64) .full z k1 (by omega) (by omega)).symm
  have hpos2 : BitVec.truncate 8 (BitVec.ofNat 64 rem.length - 64#64) =
      BitVec.ofNat 8 (z.drop k1).length := by
    rw [hsub2, List.length_drop, hz_len, hk2_eq]
    apply BitVec.eq_of_toNat_eq; simp
  have hbl_add : BitVec.ofNat 64 blockLen + 1#64 = BitVec.ofNat 64 (blockLen + 1) := by
    apply BitVec.eq_of_toNat_eq; simp
  have hbl_hi : (blockLen + 1) / 2 ^ 64 = 0 := Nat.div_eq_of_lt (by omega)
  dsimp only [ProofLib.V4.MemW.bytes, ProofLib.V4.Val.encodeLE, Val.asInt, Val.as64,
    ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.Val.asBool,
    ProofLib.V4.argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, ProofLib.V4.Val.decodeLE]
  simp only [↓reduceDIte, hpos2, hbl_no_carry, Bool.not_false, ↓reduceIte]
  have hw0 : AsmCore.word64OfBytesLE (List.take 8 (List.drop 0 (leBytes64 0#64))) 0 = 0#64 := by decide
  rw [hw0]
  have hrem'_len : (z.drop k1).length = k2 := by simp [hz_len]; omega
  refine Entails.trans ?_ (hB7 (sha512CompressState st (rem ++ z.take k1)) (z.drop k1) (blockLen + 1) rfl rfl rfl)
  unfold Sha512HasherAt ptsToU8 ptsToU64
  rw [hrem'_len, hbl_hi, ← hbl_add]
  refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
    (ptsTo (ab 0 + 96#64) .full (z.take k1) ∗
     ptsTo (ab 0 + 96#64 + BitVec.ofNat 64 k1) .full (z.drop k1)) ∗ _) ?_
  rw [hz_merge]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine entails_pure_frame ⟨by bv_omega, by omega, by omega⟩ (by sep_cancel)

/-- Blocks 7–11: finalizes Hash 1 → `r`, computes `capR = encodeEd (r·B)`, restores IV, initializes
    Hash 2 with `capR || capA || msg` (via B8 for `msg.length ≤ 63` or B9/B10/B11 for `msg.length ≥ 64`),
    and jumps to B12. -/
private theorem xeddsa_block7_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {γ : GName} {gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat}
    {dqSk dqMsg dqTape : Dfrac} {x0 x1 x2 nextPtr : BitVec 64}
    {sk : PrivateKey} {msg tape : List (BitVec 8)}
    {ab : ProofLib.V4.AllocaId → BitVec 64}
    (hab_bnd : (ab 0).toNat + 1232 ≤ 2 ^ 64)
    (hmsg_lt : msg.length < 2 ^ 61)
    (hmsg_bnd : x2.toNat + msg.length ≤ 2 ^ 64)
    {st1 : List.Vector (BitVec 64) 8} {rem1 : List (BitVec 8)} {bl1 : Nat}
    (hr_eq : scalarFromSha512State st1 rem1 bl1 = xeddsaNonceR sk msg tape)
    (F_rest : SepProp)
    (hB12 : ∀ (rem2 : List (BitVec 8)) (st2 : List.Vector (BitVec 64) 8) (bl2 : Nat),
      let capR := encodeEd (edSmul (leBytesToNat (xeddsaNonceR sk msg tape)) edBasepoint)
      let full2 := capR ++ xeddsaCapA sk ++ msg
      bl2 = full2.length / 128 →
      st2 = (chunks128 bl2 (full2.take (128 * bl2))).foldl sha512CompressState sha512IV →
      rem2 = full2.drop (128 * bl2) →
      (Sha512HasherAt (ab 0 + 0x290#64) rem2 st2 bl2 ∗
       ptsTo (ab 0 + 0x250#64) .full (xeddsaNonceR sk msg tape) ∗
       ptsTo (ab 0 + 0x270#64) .full capR ∗
       ptsToUninit (ab 0) 64 ∗
       ptsToUninit (ab 0 + 0x160#64) 32 ∗
       ptsToUninit (ab 0 + 0x180#64) 208 ∗
       ptsToUninit (ab 0 + 0x360#64) 32 ∗
       ptsToUninit (ab 0 + 0x380#64) 208 ∗
       ptsToUninit (ab 0 + 0x450#64) 128 ∗
       ptsTo x2 dqMsg msg ∗
       Sha512HwStorageInv pl ∗ F_rest) ⊢
      wpBlockTerm
        (progArch arm64V4Arch .erased xeddsaProg
          (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) {} (fun o _ => onExit o))
        .erased (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) {}
        cliKeygenXeddsaSign_l2 ab
        (xeddsaBlockPost γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
          dqSk dqMsg dqTape x0 x1 x2 nextPtr sk msg tape ab)
        (xeddsaBlockPost γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
          dqSk dqMsg dqTape x0 x1 x2 nextPtr sk msg tape ab)
        (fun o _ => onExit o) 12
        [Val.int .w64 x0,
         Val.int .w64 (BitVec.zeroExtend 64 ((xeddsaCapA sk).getD 31 0#8)),
         Val.int .w64 (ab 0 + 1232#64),
         Val.int .w64 (ab 0 + 1104#64)]) :
    (Sha512HasherAt (ab 0 + 0x180#64) rem1 st1 bl1 ∗
     savedIvAt (ab 0) ∗
     ptsTo (ab 0 + 0x160#64) .full (xeddsaCapA sk) ∗
     ptsToUninit (ab 0 + 0x250#64) 640 ∗
     ptsToU64 (pl.symAddr ed25519BasepointTableSym) .discarded (pl.symAddr ed25519BasepointTableInnerSym) ∗
     ptsTo x2 dqMsg msg ∗
     Sha512HwStorageInv pl ∗ F_rest) ⊢
    wpBlockTerm
      (progArch arm64V4Arch .erased xeddsaProg
        (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) {} (fun o _ => onExit o))
      .erased (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) {}
      cliKeygenXeddsaSign_l2 ab
      (xeddsaBlockPost γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
        dqSk dqMsg dqTape x0 x1 x2 nextPtr sk msg tape ab)
      (xeddsaBlockPost γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
        dqSk dqMsg dqTape x0 x1 x2 nextPtr sk msg tape ab)
      (fun o _ => onExit o) 7
      [Val.int .w64 x0, Val.int .w64 (BitVec.ofNat 64 msg.length), Val.int .w64 x2,
       Val.int .w64 (BitVec.zeroExtend 64 ((xeddsaCapA sk).getD 31 0#8)),
       Val.int .w64 (pl.symAddr ed25519BasepointTableSym &&& 0xfffffffffffff000#64),
       Val.int .w64 (ab 0 + 1232#64)] := by
  set r := xeddsaNonceR sk msg tape
  set capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
  have hr_len : r.length = 32 := xeddsaNonceR_length sk msg tape
  have hcapR_len : capR.length = 32 := encodeEd_len _
  have hcapA_len : (xeddsaCapA sk).length = 32 := xeddsaCapA_length sk
  have hst1_len : (sha512StateBytes st1).length = 64 := by
    rcases st1 with ⟨l, hl⟩
    rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try (exfalso; simp at hl; done)
    simp [sha512StateBytes]
  -- Unpack Sha512HasherAt at ab 0 + 0x180
  unfold Sha512HasherAt ptsToU8 ptsToU64
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(ab 0 + 0x180#64).toNat + 208 ≤ 2 ^ 64 ∧ rem1.length < 128 ∧ bl1 < 2 ^ 118⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨_, hrem1_lt, hbl1_lt⟩ => ?_
  rw [ptsToUninit_640_b7_split (ab 0)]
  -- Hide untouched resources behind F_b7a during Hasher 1 copy + from_hash + mul + compress
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit (ab 0 + 0x180#64 + BitVec.ofNat 64 rem1.length) (127 - rem1.length) ∗
    (ptsTo (ab 0 + 0x180#64) .full rem1 ∗
     ptsTo (ab 0 + 0x180#64 + 127#64) .full [BitVec.ofNat 8 rem1.length] ∗
     ptsTo (ab 0 + 0x180#64 + 128#64) .full (sha512StateBytes st1) ∗
     ptsTo (ab 0 + 0x180#64 + 192#64) .full (leBytes64 (BitVec.ofNat 64 bl1)) ∗
     ptsTo (ab 0 + 0x180#64 + 200#64) .full (leBytes64 (BitVec.ofNat 64 (bl1 / 2 ^ 64))) ∗
     ptsToUninit (ab 0 + 0x250#64) 32 ∗
     ptsToUninit (ab 0 + 0x270#64) 32 ∗
     ptsToUninit (ab 0 + 0x380#64) 208 ∗
     ptsToU64 (pl.symAddr ed25519BasepointTableSym) .discarded (pl.symAddr ed25519BasepointTableInnerSym) ∗
     Sha512HwStorageInv pl ∗
     (savedIvAt (ab 0) ∗ ptsTo (ab 0 + 0x160#64) .full (xeddsaCapA sk) ∗
      ptsToUninit (ab 0 + 0x290#64) 16 ∗ ptsToUninit (ab 0 + 0x2a0#64) 16 ∗
      ptsToUninit (ab 0 + 0x2b0#64) 16 ∗ ptsToUninit (ab 0 + 0x2c0#64) 16 ∗
      ptsToUninit (ab 0 + 0x2d0#64) 64 ∗
      ptsToUninit (ab 0 + 0x310#64) 16 ∗ ptsToUninit (ab 0 + 0x320#64) 16 ∗
      ptsToUninit (ab 0 + 0x330#64) 16 ∗ ptsToUninit (ab 0 + 0x340#64) 16 ∗
      ptsToUninit (ab 0 + 0x350#64) 8 ∗ ptsToUninit (ab 0 + 0x358#64) 8 ∗
      ptsToUninit (ab 0 + 0x360#64) 32 ∗ ptsToUninit (ab 0 + 0x450#64) 128 ∗
      ptsTo x2 dqMsg msg ∗ F_rest))) ?_
  generalize hF_b7a :
    (savedIvAt (ab 0) ∗ ptsTo (ab 0 + 0x160#64) .full (xeddsaCapA sk) ∗
     ptsToUninit (ab 0 + 0x290#64) 16 ∗ ptsToUninit (ab 0 + 0x2a0#64) 16 ∗
     ptsToUninit (ab 0 + 0x2b0#64) 16 ∗ ptsToUninit (ab 0 + 0x2c0#64) 16 ∗
     ptsToUninit (ab 0 + 0x2d0#64) 64 ∗
     ptsToUninit (ab 0 + 0x310#64) 16 ∗ ptsToUninit (ab 0 + 0x320#64) 16 ∗
     ptsToUninit (ab 0 + 0x330#64) 16 ∗ ptsToUninit (ab 0 + 0x340#64) 16 ∗
     ptsToUninit (ab 0 + 0x350#64) 8 ∗ ptsToUninit (ab 0 + 0x358#64) 8 ∗
     ptsToUninit (ab 0 + 0x360#64) 32 ∗ ptsToUninit (ab 0 + 0x450#64) 128 ∗
     ptsTo x2 dqMsg msg ∗ F_rest) = F_b7a
  prog_enter
  -- Step 1: materialize pad1 in ab 0 + 0x180..0x1ff, merge 128B buf1 + 64B st1 + 16B bl1, copy to 0x380..0x450
  -- First step pure ops until first load (so ElimUninit fires on .load)
  prog_steps_block
  refine entails_materialize_uninit
    (hE := ProofLib.Arm64.V5.instElimUninitArm64ProgWpOpsLoad _ _ _ _ _ _ _ _ _ _)
    (ab 0 + 0x180#64 + BitVec.ofNat 64 rem1.length) (127 - rem1.length)
    (by sep_cancel; exact Entails.rfl) fun pad1 hpad1 => ?_
  set buf1 := rem1 ++ pad1 ++ [BitVec.ofNat 8 rem1.length]
  have hbuf1_len : buf1.length = 128 := by simp [buf1, hpad1]; omega
  set bl1Bs := leBytes64 (BitVec.ofNat 64 bl1) ++ leBytes64 (BitVec.ofNat 64 (bl1 / 2 ^ 64))
  have hbl1Bs_len : bl1Bs.length = 16 := by simp [bl1Bs]
  have hbuf1_merge :
      (ptsTo (ab 0 + 0x180#64) .full rem1 ∗
       ptsTo (ab 0 + 0x180#64 + BitVec.ofNat 64 rem1.length) .full pad1 ∗
       ptsTo (ab 0 + 0x180#64 + 127#64) .full [BitVec.ofNat 8 rem1.length]) =
      ptsTo (ab 0 + 0x180#64) .full buf1 := by
    have h1 := (@ptsTo_append (ab 0 + 0x180#64) .full rem1 pad1 (by simp [hpad1]; omega)).symm
    have h127 : (rem1 ++ pad1).length = 127 := by simp [hpad1]; omega
    have h2 := (@ptsTo_append (ab 0 + 0x180#64) .full (rem1 ++ pad1) [BitVec.ofNat 8 rem1.length] (by simp [h127])).symm
    rw [h127] at h2
    rw [← sepConj_assoc, h1, h2]
  refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
    (ptsTo (ab 0 + 0x180#64) .full rem1 ∗
     ptsTo (ab 0 + 0x180#64 + BitVec.ofNat 64 rem1.length) .full pad1 ∗
     ptsTo (ab 0 + 0x180#64 + 127#64) .full [BitVec.ofNat 8 rem1.length]) ∗
    (ptsTo (ab 0 + 0x180#64 + 192#64) .full (leBytes64 (BitVec.ofNat 64 bl1)) ∗
     ptsTo (ab 0 + 0x180#64 + 200#64) .full (leBytes64 (BitVec.ofNat 64 (bl1 / 2 ^ 64)))) ∗ _) ?_
  rw [hbuf1_merge]
  have hbl1_merge :
      (ptsTo (ab 0 + 0x180#64 + 192#64) .full (leBytes64 (BitVec.ofNat 64 bl1)) ∗
       ptsTo (ab 0 + 0x180#64 + 200#64) .full (leBytes64 (BitVec.ofNat 64 (bl1 / 2 ^ 64)))) =
      ptsTo (ab 0 + 0x240#64) .full bl1Bs := by
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      ptsTo_u64_pair_to_16 (ab 0 + 0x240#64) (BitVec.ofNat 64 bl1) (BitVec.ofNat 64 (bl1 / 2 ^ 64))
  rw [hbl1_merge]
  rw [ptsTo_split_16x8 (ab 0 + 0x180#64) .full hbuf1_len]
  rw [ptsTo_split_16x4 (ab 0 + 0x180#64 + 128#64) .full hst1_len]
  rw [ptsToUninit_208_split16 (ab 0 + 0x380#64)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  -- Local length hypotheses for prog_steps_block 16B loads
  have hb0 : (buf1.take 16).length = 16 := by simp [hbuf1_len]
  have hb1 : ((buf1.drop 16).take 16).length = 16 := by simp [hbuf1_len]
  have hb2 : ((buf1.drop 32).take 16).length = 16 := by simp [hbuf1_len]
  have hb3 : ((buf1.drop 48).take 16).length = 16 := by simp [hbuf1_len]
  have hb4 : ((buf1.drop 64).take 16).length = 16 := by simp [hbuf1_len]
  have hb5 : ((buf1.drop 80).take 16).length = 16 := by simp [hbuf1_len]
  have hb6 : ((buf1.drop 96).take 16).length = 16 := by simp [hbuf1_len]
  have hb7 : (buf1.drop 112).length = 16 := by simp [hbuf1_len]
  have hs0 : ((sha512StateBytes st1).take 16).length = 16 := by simp [hst1_len]
  have hs1 : (((sha512StateBytes st1).drop 16).take 16).length = 16 := by simp [hst1_len]
  have hs2 : (((sha512StateBytes st1).drop 32).take 16).length = 16 := by simp [hst1_len]
  have hs3 : ((sha512StateBytes st1).drop 48).length = 16 := by simp [hst1_len]
  prog_steps_block
  -- Simplify decoded-encoded 16B copies, repack dst as Sha512HasherAt (ab 0 + 0x380), demote src 0x180..0x250
  dsimp only [ProofLib.V4.MemW.bytes, ProofLib.V4.Val.encodeLE, Val.as128]
  simp only [List.drop_zero,
    List.take_of_length_le (by omega : (buf1.take 16).length ≤ 16),
    List.take_of_length_le (by omega : ((buf1.drop 16).take 16).length ≤ 16),
    List.take_of_length_le (by omega : ((buf1.drop 32).take 16).length ≤ 16),
    List.take_of_length_le (by omega : ((buf1.drop 48).take 16).length ≤ 16),
    List.take_of_length_le (by omega : ((buf1.drop 64).take 16).length ≤ 16),
    List.take_of_length_le (by omega : ((buf1.drop 80).take 16).length ≤ 16),
    List.take_of_length_le (by omega : ((buf1.drop 96).take 16).length ≤ 16),
    List.take_of_length_le (by omega : (buf1.drop 112).length ≤ 16),
    List.take_of_length_le (by omega : ((sha512StateBytes st1).take 16).length ≤ 16),
    List.take_of_length_le (by omega : (((sha512StateBytes st1).drop 16).take 16).length ≤ 16),
    List.take_of_length_le (by omega : (((sha512StateBytes st1).drop 32).take 16).length ≤ 16),
    List.take_of_length_le (by omega : ((sha512StateBytes st1).drop 48).length ≤ 16),
    List.take_of_length_le (by omega : bl1Bs.length ≤ 16)]
  rw [leBytes128_as128_decodeLE hb0, leBytes128_as128_decodeLE hb1,
      leBytes128_as128_decodeLE hb2, leBytes128_as128_decodeLE hb3,
      leBytes128_as128_decodeLE hb4, leBytes128_as128_decodeLE hb5,
      leBytes128_as128_decodeLE hb6, leBytes128_as128_decodeLE hb7,
      leBytes128_as128_decodeLE hs0, leBytes128_as128_decodeLE hs1,
      leBytes128_as128_decodeLE hs2, leBytes128_as128_decodeLE hs3,
      leBytes128_as128_decodeLE hbl1Bs_len]
  have hdem_src1 :
      (ptsTo (ab 0 + 384#64) .full (buf1.take 16) ∗
       ptsTo (ab 0 + 400#64) .full ((buf1.drop 16).take 16) ∗
       ptsTo (ab 0 + 416#64) .full ((buf1.drop 32).take 16) ∗
       ptsTo (ab 0 + 432#64) .full ((buf1.drop 48).take 16) ∗
       ptsTo (ab 0 + 448#64) .full ((buf1.drop 64).take 16) ∗
       ptsTo (ab 0 + 464#64) .full ((buf1.drop 80).take 16) ∗
       ptsTo (ab 0 + 480#64) .full ((buf1.drop 96).take 16) ∗
       ptsTo (ab 0 + 496#64) .full (buf1.drop 112) ∗
       ptsTo (ab 0 + 512#64) .full ((sha512StateBytes st1).take 16) ∗
       ptsTo (ab 0 + 528#64) .full (((sha512StateBytes st1).drop 16).take 16) ∗
       ptsTo (ab 0 + 544#64) .full (((sha512StateBytes st1).drop 32).take 16) ∗
       ptsTo (ab 0 + 560#64) .full ((sha512StateBytes st1).drop 48) ∗
       ptsTo (ab 0 + 576#64) .full bl1Bs) ⊢
      |==> ptsToUninit (ab 0 + 0x180#64) 208 := by
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      uninit_of_13x16 (ab 0 + 0x180#64) _ _ _ _ _ _ _ _ _ _ _ _ _
        hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hs0 hs1 hs2 hs3 hbl1Bs_len
  refine entails_bupd_here (hE := instElimBupdArm64WpOpsProgCall _ _ _ _ _ _ _ _ _ _ _)
    (by sep_cancel; exact Entails.rfl) hdem_src1 ?_
  have hdst1_buf :
      (ptsTo (ab 0 + 896#64) .full (buf1.take 16) ∗
       ptsTo (ab 0 + 912#64) .full ((buf1.drop 16).take 16) ∗
       ptsTo (ab 0 + 928#64) .full ((buf1.drop 32).take 16) ∗
       ptsTo (ab 0 + 944#64) .full ((buf1.drop 48).take 16) ∗
       ptsTo (ab 0 + 960#64) .full ((buf1.drop 64).take 16) ∗
       ptsTo (ab 0 + 976#64) .full ((buf1.drop 80).take 16) ∗
       ptsTo (ab 0 + 992#64) .full ((buf1.drop 96).take 16) ∗
       ptsTo (ab 0 + 1008#64) .full (buf1.drop 112)) =
      ptsTo (ab 0 + 0x380#64) .full buf1 := by
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      (ptsTo_split_16x8 (ab 0 + 0x380#64) .full hbuf1_len).symm
  have hdst1_st :
      (ptsTo (ab 0 + 1024#64) .full ((sha512StateBytes st1).take 16) ∗
       ptsTo (ab 0 + 1040#64) .full (((sha512StateBytes st1).drop 16).take 16) ∗
       ptsTo (ab 0 + 1056#64) .full (((sha512StateBytes st1).drop 32).take 16) ∗
       ptsTo (ab 0 + 1072#64) .full ((sha512StateBytes st1).drop 48)) =
      ptsTo (ab 0 + 0x380#64 + 128#64) .full (sha512StateBytes st1) := by
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      (ptsTo_split_16x4 (ab 0 + 0x380#64 + 128#64) .full hst1_len).symm
  refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
    (ptsTo (ab 0 + 896#64) .full (buf1.take 16) ∗
     ptsTo (ab 0 + 912#64) .full ((buf1.drop 16).take 16) ∗
     ptsTo (ab 0 + 928#64) .full ((buf1.drop 32).take 16) ∗
     ptsTo (ab 0 + 944#64) .full ((buf1.drop 48).take 16) ∗
     ptsTo (ab 0 + 960#64) .full ((buf1.drop 64).take 16) ∗
     ptsTo (ab 0 + 976#64) .full ((buf1.drop 80).take 16) ∗
     ptsTo (ab 0 + 992#64) .full ((buf1.drop 96).take 16) ∗
     ptsTo (ab 0 + 1008#64) .full (buf1.drop 112)) ∗
    (ptsTo (ab 0 + 1024#64) .full ((sha512StateBytes st1).take 16) ∗
     ptsTo (ab 0 + 1040#64) .full (((sha512StateBytes st1).drop 16).take 16) ∗
     ptsTo (ab 0 + 1056#64) .full (((sha512StateBytes st1).drop 32).take 16) ∗
     ptsTo (ab 0 + 1072#64) .full ((sha512StateBytes st1).drop 48)) ∗ _) ?_
  rw [hdst1_buf, hdst1_st]
  have hpack1 :
      (ptsTo (ab 0 + 0x380#64) .full buf1 ∗
       ptsTo (ab 0 + 0x380#64 + 128#64) .full (sha512StateBytes st1) ∗
       ptsTo (ab 0 + 1088#64) .full bl1Bs) ⊢
      |==> Sha512HasherAt (ab 0 + 0x380#64) rem1 st1 bl1 := by
    have hp := sha512Hasher_pack_from_buf (ab 0 + 0x380#64) rem1 pad1 st1 bl1
      (by bv_omega) hrem1_lt hbl1_lt hpad1
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, buf1, bl1Bs] using hp
  refine entails_bupd_here (hE := instElimBupdArm64WpOpsProgCall _ _ _ _ _ _ _ _ _ _ _)
    (by sep_cancel; exact Entails.rfl) hpack1 ?_
  -- Call Scalar::from_hash(ab 0 + 0x250, ab 0 + 0x380)
  refine wpProgOps_call_ext_gpr0 (nArgs := 2)
    (preFn := fromHashPre pl (ab 0 + 0x250#64) (ab 0 + 0x380#64) rem1 st1 bl1)
    (postFn := fromHashPost pl (ab 0 + 0x250#64) (ab 0 + 0x380#64) rem1 st1 bl1)
    (xs := [ab 0 + 0x250#64, ab 0 + 0x380#64])
    rfl (xeddsaExt_calls_fromHash (ab 0 + 0x250#64) (ab 0 + 0x380#64) rem1 st1 bl1)
    rfl rfl
    (by
      dsimp only [fromHashPre]
      exact entails_pure_frame ⟨rfl, by bv_omega⟩ (by sep_cancel; exact Entails.rfl))
    ?_
  dsimp only [fromHashPost]
  rw [hr_eq]
  -- Split ptsToUninit (ab 0 + 0x380) 208 -> 160 + 48 for mulBase
  rw [show (208 : Nat) = 160 + 48 from rfl, ptsToUninit_add (addr := ab 0 + 0x380#64) (m := 160) (n := 48) (by omega)]
  have hbp_addr :
      (pl.symAddr ed25519BasepointTableSym &&& 0xfffffffffffff000#64) +
        ((progArch arm64V4Arch .erased xeddsaProg
            (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) {} (fun o _ => onExit o)).symAddr
          (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) 2 &&& 4095#64) =
      pl.symAddr ed25519BasepointTableSym :=
    bitvec64_page_add_lo (pl.symAddr ed25519BasepointTableSym)
  conv_lhs => rw [← hbp_addr]
  prog_steps_block
  -- Call EdwardsBasepointTable::mul(ab 0 + 0x250, tableInner, sret := ab 0 + 0x380)
  refine wpProgOps_call_ext_sret (nArgs := 2)
    (preFn := mulBasePre (pl.symAddr ed25519BasepointTableInnerSym)
      (ab 0 + 0x380#64) (ab 0 + 0x250#64) .full r)
    (postFn := mulBasePost (ab 0 + 0x380#64) (ab 0 + 0x250#64) .full r)
    (sretPtr := ab 0 + 0x380#64) (xs := [ab 0 + 0x250#64, pl.symAddr ed25519BasepointTableInnerSym])
    rfl (xeddsaExt_calls_mulBase (ab 0 + 0x380#64) (ab 0 + 0x250#64) .full r)
    rfl rfl
    (by
      dsimp only [mulBasePre]
      exact entails_pure_frame
        ⟨rfl, rfl, hr_len, lt_trans (leBytesToNat_xeddsaNonceR_lt sk msg tape) edOrderL_lt_two_pow_255,
         by bv_omega, by bv_omega⟩
        (by sep_cancel; exact Entails.rfl))
    ?_
  dsimp only [mulBasePost]
  rw [sepConj_assoc, AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun ptR => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hptR => ?_
  prog_steps_block
  -- Call EdwardsPoint::compress(ab 0 + 0x380, sret := ab 0 + 0x270)
  refine wpProgOps_call_ext_sret (nArgs := 1)
    (preFn := compressPre (ab 0 + 0x270#64) (ab 0 + 0x380#64) .full ptR
      (edSmul (leBytesToNat r) edBasepoint))
    (postFn := compressPost (ab 0 + 0x270#64) (ab 0 + 0x380#64) .full ptR
      (edSmul (leBytesToNat r) edBasepoint))
    (sretPtr := ab 0 + 0x270#64) (xs := [ab 0 + 0x380#64])
    rfl (xeddsaExt_calls_compress (ab 0 + 0x270#64) (ab 0 + 0x380#64) .full ptR
      (edSmul (leBytesToNat r) edBasepoint))
    rfl rfl
    (by
      dsimp only [compressPre]
      exact entails_pure_frame ⟨rfl, rfl, hptR, by bv_omega, by bv_omega⟩
        (by sep_cancel; exact Entails.rfl))
    ?_
  dsimp only [compressPost]
  change ((ptsTo (ab 0 + 0x270#64) .full capR ∗ ptsTo (ab 0 + 0x380#64) .full (ed51Bytes ptR)) ∗ _) ⊢ _
  -- Demote ptR (160B) + 48B back to ptsToUninit (ab 0 + 0x380) 208; unpack F_b7a for Hasher 2 init
  rw [← hF_b7a]
  unfold savedIvAt
  have hdem_ptR :
      (ptsTo (ab 0 + 0x380#64) .full (ed51Bytes ptR) ∗ ptsToUninit (ab 0 + 0x380#64 + 160#64) 48) ⊢
      |==> ptsToUninit (ab 0 + 0x380#64) 208 := by
    have h1 := uninit_of_full_len (ab 0 + 0x380#64) (ed51Bytes ptR) 160 (length_ed51Bytes ptR)
    refine Entails.trans (sepConj_mono_left _ h1) (Entails.trans (AtomSep.bupd_frame_r _ _)
      (AtomSep.bupd_mono ?_))
    rw [← ptsToUninit_add (addr := ab 0 + 0x380#64) (m := 160) (n := 48) (by omega)]
    exact Entails.rfl
  -- Hide untouched items behind F_b7b during IV restore + capR/capA copy
  refine Entails.trans (by sep_cancel : _ ⊢
    ptsTo (ab 0) .full ivQ3 ∗ ptsTo (ab 0 + 16#64) .full ivQ2 ∗
    ptsTo (ab 0 + 32#64) .full ivQ1 ∗ ptsTo (ab 0 + 48#64) .full ivQ0 ∗
    ptsTo (ab 0 + 0x270#64) .full capR ∗ ptsTo (ab 0 + 0x160#64) .full (xeddsaCapA sk) ∗
    ptsToUninit (ab 0 + 0x290#64) 16 ∗ ptsToUninit (ab 0 + 0x2a0#64) 16 ∗
    ptsToUninit (ab 0 + 0x2b0#64) 16 ∗ ptsToUninit (ab 0 + 0x2c0#64) 16 ∗
    ptsToUninit (ab 0 + 0x310#64) 16 ∗ ptsToUninit (ab 0 + 0x320#64) 16 ∗
    ptsToUninit (ab 0 + 0x330#64) 16 ∗ ptsToUninit (ab 0 + 0x340#64) 16 ∗
    ptsToUninit (ab 0 + 0x350#64) 8 ∗ ptsToUninit (ab 0 + 0x358#64) 8 ∗
    (ptsTo (ab 0 + 0x380#64) .full (ed51Bytes ptR) ∗ ptsToUninit (ab 0 + 0x380#64 + 160#64) 48 ∗
     ptsTo (ab 0 + 0x250#64) .full r ∗ ptsToUninit (ab 0 + 0x180#64) 208 ∗
     ptsToUninit (ab 0 + 0x2d0#64) 64 ∗ ptsToUninit (ab 0 + 0x360#64) 32 ∗
     ptsToUninit (ab 0 + 0x450#64) 128 ∗ ptsTo x2 dqMsg msg ∗ Sha512HwStorageInv pl ∗ F_rest)) ?_
  generalize hF_b7b :
    (ptsTo (ab 0 + 0x380#64) .full (ed51Bytes ptR) ∗ ptsToUninit (ab 0 + 0x380#64 + 160#64) 48 ∗
     ptsTo (ab 0 + 0x250#64) .full r ∗ ptsToUninit (ab 0 + 0x180#64) 208 ∗
     ptsToUninit (ab 0 + 0x2d0#64) 64 ∗ ptsToUninit (ab 0 + 0x360#64) 32 ∗
     ptsToUninit (ab 0 + 0x450#64) 128 ∗ ptsTo x2 dqMsg msg ∗ Sha512HwStorageInv pl ∗ F_rest) = F_b7b
  have hiv0_len : ivQ0.length = 16 := ivQ0_len
  have hiv1_len : ivQ1.length = 16 := ivQ1_len
  have hiv2_len : ivQ2.length = 16 := ivQ2_len
  have hiv3_len : ivQ3.length = 16 := ivQ3_len
  have hcapR0 : (capR.take 16).length = 16 := by simp [hcapR_len]
  have hcapR1 : (capR.drop 16).length = 16 := by simp [hcapR_len]
  have hcapA0 : ((xeddsaCapA sk).take 16).length = 16 := by simp [hcapA_len]
  have hcapA1 : ((xeddsaCapA sk).drop 16).length = 16 := by simp [hcapA_len]
  rw [ptsTo_split_16x2 (ab 0 + 0x270#64) .full hcapR_len,
      ptsTo_split_16x2 (ab 0 + 0x160#64) .full hcapA_len]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  prog_steps_block
  -- Simplify stored copies, merge IV at 0x310, capR++capA at 0x290, capR at 0x270
  dsimp only [ProofLib.V4.MemW.bytes, ProofLib.V4.Val.encodeLE, Val.as64, Val.as128]
  simp only [List.drop_zero,
    List.take_of_length_le (by omega : ivQ0.length ≤ 16),
    List.take_of_length_le (by omega : ivQ1.length ≤ 16),
    List.take_of_length_le (by omega : ivQ2.length ≤ 16),
    List.take_of_length_le (by omega : ivQ3.length ≤ 16),
    List.take_of_length_le (by omega : (capR.take 16).length ≤ 16),
    List.take_of_length_le (by omega : (capR.drop 16).length ≤ 16),
    List.take_of_length_le (by omega : ((xeddsaCapA sk).take 16).length ≤ 16),
    List.take_of_length_le (by omega : ((xeddsaCapA sk).drop 16).length ≤ 16)]
  rw [leBytes128_as128_decodeLE hiv0_len, leBytes128_as128_decodeLE hiv1_len,
      leBytes128_as128_decodeLE hiv2_len, leBytes128_as128_decodeLE hiv3_len,
      leBytes128_as128_decodeLE hcapR0, leBytes128_as128_decodeLE hcapR1,
      leBytes128_as128_decodeLE hcapA0, leBytes128_as128_decodeLE hcapA1]
  have hiv2_merge :
      (ptsTo (ab 0 + 784#64) .full ivQ0 ∗ ptsTo (ab 0 + 800#64) .full ivQ1 ∗
       ptsTo (ab 0 + 816#64) .full ivQ2 ∗ ptsTo (ab 0 + 832#64) .full ivQ3) =
      ptsTo (ab 0 + 0x310#64) .full (sha512StateBytes sha512IV) := by
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      (sha512IV_split_4 (ab 0 + 0x310#64) .full).symm
  have hcapR_copy_merge :
      (ptsTo (ab 0 + 656#64) .full (capR.take 16) ∗ ptsTo (ab 0 + 672#64) .full (capR.drop 16)) =
      ptsTo (ab 0 + 0x290#64) .full capR := by
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      (ptsTo_split_16x2 (ab 0 + 0x290#64) .full hcapR_len).symm
  have hcapA_copy_merge :
      (ptsTo (ab 0 + 688#64) .full ((xeddsaCapA sk).take 16) ∗
       ptsTo (ab 0 + 704#64) .full ((xeddsaCapA sk).drop 16)) =
      ptsTo (ab 0 + 0x2b0#64) .full (xeddsaCapA sk) := by
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      (ptsTo_split_16x2 (ab 0 + 0x2b0#64) .full hcapA_len).symm
  have hcapR_orig_merge :
      (ptsTo (ab 0 + 624#64) .full (capR.take 16) ∗ ptsTo (ab 0 + 640#64) .full (capR.drop 16)) =
      ptsTo (ab 0 + 0x270#64) .full capR := by
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      (ptsTo_split_16x2 (ab 0 + 0x270#64) .full hcapR_len).symm
  have hhdr2_merge :
      (ptsTo (ab 0 + 0x290#64) .full capR ∗ ptsTo (ab 0 + 0x2b0#64) .full (xeddsaCapA sk)) =
      ptsTo (ab 0 + 0x290#64) .full (capR ++ xeddsaCapA sk) := by
    have h := (@ptsTo_append (ab 0 + 0x290#64) .full capR (xeddsaCapA sk) (by simp [hcapR_len, hcapA_len])).symm
    rw [hcapR_len] at h
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using h
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (ab 0 + 656#64) .full (capR.take 16) ∗ ptsTo (ab 0 + 672#64) .full (capR.drop 16)) ∗
    (ptsTo (ab 0 + 688#64) .full ((xeddsaCapA sk).take 16) ∗ ptsTo (ab 0 + 704#64) .full ((xeddsaCapA sk).drop 16)) ∗
    (ptsTo (ab 0 + 784#64) .full ivQ0 ∗ ptsTo (ab 0 + 800#64) .full ivQ1 ∗
     ptsTo (ab 0 + 816#64) .full ivQ2 ∗ ptsTo (ab 0 + 832#64) .full ivQ3) ∗
    (ptsTo (ab 0 + 624#64) .full (capR.take 16) ∗ ptsTo (ab 0 + 640#64) .full (capR.drop 16)) ∗
    (ptsTo (ab 0) .full ivQ3 ∗ ptsTo (ab 0 + 16#64) .full ivQ2 ∗
     ptsTo (ab 0 + 32#64) .full ivQ1 ∗ ptsTo (ab 0 + 48#64) .full ivQ0) ∗
    (ptsTo (ab 0 + 352#64) .full ((xeddsaCapA sk).take 16) ∗ ptsTo (ab 0 + 368#64) .full ((xeddsaCapA sk).drop 16)) ∗
    ptsTo (ab 0 + 848#64) .full (leBytes64 0#64) ∗
    ptsTo (ab 0 + 856#64) .full (leBytes64 0#64) ∗ F_b7b) ?_
  rw [hcapR_copy_merge, hcapA_copy_merge, hiv2_merge, hcapR_orig_merge]
  rw [← sepConj_assoc (ptsTo (ab 0 + 0x290#64) _ _) (ptsTo (ab 0 + 0x2b0#64) _ _), hhdr2_merge]
  rw [← hF_b7b]
  -- Helper bupd to demote savedIV (0..64), capA (0x160..0x180), ptR+48 (0x380..0x450)
  have hdem_b7_done :
      ((ptsTo (ab 0) .full ivQ3 ∗ ptsTo (ab 0 + 16#64) .full ivQ2 ∗
        ptsTo (ab 0 + 32#64) .full ivQ1 ∗ ptsTo (ab 0 + 48#64) .full ivQ0) ∗
       (ptsTo (ab 0 + 352#64) .full ((xeddsaCapA sk).take 16) ∗
        ptsTo (ab 0 + 368#64) .full ((xeddsaCapA sk).drop 16)) ∗
       (ptsTo (ab 0 + 0x380#64) .full (ed51Bytes ptR) ∗
        ptsToUninit (ab 0 + 0x380#64 + 160#64) 48)) ⊢
      |==> (ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 0x160#64) 32 ∗
            ptsToUninit (ab 0 + 0x380#64) 208) := by
    have ha := uninit_of_16x4 (ab 0) ivQ3 ivQ2 ivQ1 ivQ0 hiv3_len hiv2_len hiv1_len hiv0_len
    have hb : (ptsTo (ab 0 + 352#64) .full ((xeddsaCapA sk).take 16) ∗
        ptsTo (ab 0 + 368#64) .full ((xeddsaCapA sk).drop 16)) ⊢ |==> ptsToUninit (ab 0 + 0x160#64) 32 := by
      simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
        uninit_of_16x2 (ab 0 + 0x160#64) ((xeddsaCapA sk).take 16) ((xeddsaCapA sk).drop 16) hcapA0 hcapA1
    refine Entails.trans (sepConj_mono ha (sepConj_mono hb hdem_ptR)) ?_
    exact Entails.trans (sepConj_mono_right _ bupd_join2) bupd_join2
  -- Branch on msg.length > 63 (B9) vs msg.length ≤ 63 (B8)
  have hult_iff : ((63#64).ult (BitVec.ofNat 64 msg.length) = true) ↔ 63 < msg.length := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : msg.length < 2 ^ 64),
      decide_eq_true_eq]
  split_ifs with hgt
  · -- B9 -> (B10?) -> B11 -> B12 (msg.length ≥ 64)
    have hmsg_ge64 : 64 ≤ msg.length := by have := hult_iff.mp hgt; omega
    prog_enter
    -- Split msg into take 64 + drop 64, and take 64 into 4×16B
    rw [ptsTo_split_n x2 dqMsg msg 64 (by omega) (by omega)]
    have hm64_len : (msg.take 64).length = 64 := by simp; omega
    rw [ptsTo_split_16x4 x2 dqMsg hm64_len]
    have hm0 : ((msg.take 64).take 16).length = 16 := by simp [hm64_len]
    have hm1 : (((msg.take 64).drop 16).take 16).length = 16 := by simp [hm64_len]
    have hm2 : (((msg.take 64).drop 32).take 16).length = 16 := by simp [hm64_len]
    have hm3 : ((msg.take 64).drop 48).length = 16 := by simp [hm64_len]
    have hu64_4 : ptsToUninit (ab 0 + 0x2d0#64) 64 =
        (ptsToUninit (ab 0 + 0x2d0#64) 16 ∗ ptsToUninit (ab 0 + 0x2e0#64) 16 ∗
         ptsToUninit (ab 0 + 0x2f0#64) 16 ∗ ptsToUninit (ab 0 + 0x300#64) 16) := by
      have h1 := ptsToUninit_add (addr := ab 0 + 0x2d0#64) (m := 16) (n := 48) (by omega)
      have h2 := ptsToUninit_add (addr := ab 0 + 0x2d0#64 + 16#64) (m := 16) (n := 32) (by omega)
      have h3 := ptsToUninit_add (addr := ab 0 + 0x2d0#64 + 16#64 + 16#64) (m := 16) (n := 16) (by omega)
      rw [show (16 + 48 : Nat) = 64 from rfl] at h1
      rw [show (16 + 32 : Nat) = 48 from rfl] at h2
      rw [show (16 + 16 : Nat) = 32 from rfl] at h3
      rw [h1, h2, h3]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rw [hu64_4]
    -- Step B9 stores (overwriting 0x350/0x358 in-place) up to compress512; demote savedIV/capA/ptR
    prog_steps_block
    refine entails_bupd_here (hE := instElimBupdArm64WpOpsProgCall _ _ _ _ _ _ _ _ _ _ _)
      (by sep_cancel; exact Entails.rfl) hdem_b7_done ?_
    -- Simplify msg[0..64] copies, merge 128B block at ab 0 + 0x290
    dsimp only [ProofLib.V4.MemW.bytes, ProofLib.V4.Val.encodeLE, Val.as64, Val.as128]
    simp only [List.drop_zero,
      List.take_of_length_le (by omega : ((msg.take 64).take 16).length ≤ 16),
      List.take_of_length_le (by omega : (((msg.take 64).drop 16).take 16).length ≤ 16),
      List.take_of_length_le (by omega : (((msg.take 64).drop 32).take 16).length ≤ 16),
      List.take_of_length_le (by omega : ((msg.take 64).drop 48).length ≤ 16)]
    rw [leBytes128_as128_decodeLE hm0, leBytes128_as128_decodeLE hm1,
        leBytes128_as128_decodeLE hm2, leBytes128_as128_decodeLE hm3]
    have hm64_copy_merge :
        (ptsTo (ab 0 + 720#64) .full ((msg.take 64).take 16) ∗
         ptsTo (ab 0 + 736#64) .full (((msg.take 64).drop 16).take 16) ∗
         ptsTo (ab 0 + 752#64) .full (((msg.take 64).drop 32).take 16) ∗
         ptsTo (ab 0 + 768#64) .full ((msg.take 64).drop 48)) =
        ptsTo (ab 0 + 0x2d0#64) .full (msg.take 64) := by
      simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
        (ptsTo_split_16x4 (ab 0 + 0x2d0#64) .full hm64_len).symm
    have hblk2_merge :
        (ptsTo (ab 0 + 0x290#64) .full (capR ++ xeddsaCapA sk) ∗
         ptsTo (ab 0 + 0x2d0#64) .full (msg.take 64)) =
        ptsTo (ab 0 + 0x290#64) .full (capR ++ xeddsaCapA sk ++ msg.take 64) := by
      have h := (@ptsTo_append (ab 0 + 0x290#64) .full (capR ++ xeddsaCapA sk) (msg.take 64)
        (by simp [hcapR_len, hcapA_len, hm64_len])).symm
      rw [show (capR ++ xeddsaCapA sk).length = 64 by simp [hcapR_len, hcapA_len]] at h
      simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using h
    refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
      (ptsTo (ab 0 + 720#64) .full ((msg.take 64).take 16) ∗
       ptsTo (ab 0 + 736#64) .full (((msg.take 64).drop 16).take 16) ∗
       ptsTo (ab 0 + 752#64) .full (((msg.take 64).drop 32).take 16) ∗
       ptsTo (ab 0 + 768#64) .full ((msg.take 64).drop 48)) ∗ _) ?_
    rw [hm64_copy_merge]
    refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
      (ptsTo (ab 0 + 0x290#64) .full (capR ++ xeddsaCapA sk) ∗
       ptsTo (ab 0 + 0x2d0#64) .full (msg.take 64)) ∗ _) ?_
    rw [hblk2_merge]
    -- Call compress512(ab 0 + 0x310, ab 0 + 0x290, 1)
    refine wpProgOps_call_ext_gpr0 (nArgs := 3)
      (preFn := compress512Pre pl (ab 0 + 0x310#64) (ab 0 + 0x290#64) .full sha512IV
        (capR ++ xeddsaCapA sk ++ msg.take 64) 1)
      (postFn := compress512Post pl (ab 0 + 0x310#64) (ab 0 + 0x290#64) .full sha512IV
        (capR ++ xeddsaCapA sk ++ msg.take 64))
      (xs := [ab 0 + 0x310#64, ab 0 + 0x290#64, 1#64])
      rfl (xeddsaExt_calls_compress512 (ab 0 + 0x310#64) (ab 0 + 0x290#64) .full sha512IV
        (capR ++ xeddsaCapA sk ++ msg.take 64) 1)
      rfl rfl
      (by
        dsimp only [compress512Pre, sha512StateAt]
        exact entails_pure_frame ⟨rfl, by simp [hcapR_len, hcapA_len, hm64_len]⟩
          (by sep_cancel; exact Entails.rfl))
      ?_
    dsimp only [compress512Post, sha512StateAt]
    set st2_1 := sha512CompressState sha512IV (capR ++ xeddsaCapA sk ++ msg.take 64)
    have hblk2_len : (capR ++ xeddsaCapA sk ++ msg.take 64).length = 128 := by
      simp [hcapR_len, hcapA_len, hm64_len]
    have hfold2_1 :
        (CryptoVerification.E2E.chunks128 (capR ++ xeddsaCapA sk ++ msg.take 64)).foldl
          sha512CompressState sha512IV = st2_1 := by
      rw [chunks128_spec_eq (n := 1) (by omega)]
      unfold chunks128
      simp only [st2_1, List.range_succ, List.range_zero, List.map_nil,
        List.map_cons, List.nil_append, List.foldl_cons, List.foldl_nil, Nat.mul_zero, List.drop_zero]
      rw [List.take_of_length_le (Nat.le_of_eq hblk2_len)]
    rw [hfold2_1]
    -- Demote 128B block at ab 0 + 0x290 -> 127 + 1 uninit for strb wzr, [sp, #0x30f]
    have hdem_blk2 :
        ptsTo (ab 0 + 0x290#64) .full (capR ++ xeddsaCapA sk ++ msg.take 64) ⊢
        |==> (ptsToUninit (ab 0 + 0x290#64) 127 ∗ ptsToUninit (ab 0 + 0x30f#64) 1) := by
      have h1 := uninit_of_full_len (ab 0 + 0x290#64) (capR ++ xeddsaCapA sk ++ msg.take 64) 128 hblk2_len
      refine Entails.trans h1 (AtomSep.bupd_mono ?_)
      have u1 := ptsToUninit_add (addr := ab 0 + 0x290#64) (m := 127) (n := 1) (by omega)
      rw [show (127 + 1 : Nat) = 128 from rfl] at u1
      have h783 : ab 0 + 0x290#64 + 127#64 = ab 0 + 0x30f#64 := by bv_omega
      rw [h783] at u1
      rw [u1]; exact Entails.rfl
    prog_steps_block
    refine entails_bupd_here (hE := instElimBupdArm64WpOpsStore _ _ _ _ _ _ _ _ _ _ _)
      (by sep_cancel; exact Entails.rfl) hdem_blk2 ?_
    prog_steps_block
    -- Now at cbz nblk: B11 (nblk = 0) vs B10 (nblk > 0) -> B11 -> B12
    set nb := (msg.length - 64) / 128
    set tailLen := (msg.length - 64) % 128
    have hsub64 : BitVec.ofNat 64 msg.length - 64#64 = BitVec.ofNat 64 (msg.length - 64) := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    have hlsr7 : (BitVec.ofNat 64 (msg.length - 64)) >>> (7 : Nat) = BitVec.ofNat 64 nb :=
      bv64_lsr7 (msg.length - 64) (by omega)
    have hand_hi : (BitVec.ofNat 64 (msg.length - 64) &&& 0x7fffffffffffff80#64) =
        BitVec.ofNat 64 (128 * nb) :=
      bv64_and_hi7 (msg.length - 64) (by omega)
    have hand_lo : (BitVec.ofNat 64 (msg.length - 64) &&& 127#64) = BitVec.ofNat 64 tailLen :=
      bv64_and_127 (msg.length - 64) (by omega)
    -- Split msg.drop 64 into take (128 * nb) and drop (128 * nb)
    rw [ptsTo_split_n (x2 + 64#64) dqMsg (msg.drop 64) (128 * nb) (by simp; omega) (by simp; omega)]
    -- Handle B11 / B10 uniformly via a local helper for B11
    have hstream2 := sha512Stream0_ge64_eq hcapR_len hcapA_len hmsg_ge64 sha512IV
    dsimp only at hstream2
    rcases hstream2 with ⟨hbl2_eq, hst2_eq, hrem2_eq⟩
    have hB11_common :
        ∀ (st2_cur : List.Vector (BitVec 64) 8) (bl2_cur : Nat),
        st2_cur = (chunks128 nb ((msg.drop 64).take (128 * nb))).foldl sha512CompressState st2_1 →
        bl2_cur = 1 + nb →
        (ptsToUninit (ab 0 + 0x290#64) 127 ∗
         ptsTo (ab 0 + 0x30f#64) .full [0#8] ∗
         ptsTo (ab 0 + 0x310#64) .full (sha512StateBytes st2_cur) ∗
         ptsTo (ab 0 + 848#64) .full (leBytes64 (BitVec.ofNat 64 bl2_cur)) ∗
         ptsTo (ab 0 + 856#64) .full (leBytes64 0#64) ∗
         ptsTo (ab 0 + 0x250#64) .full r ∗
         ptsTo (ab 0 + 0x270#64) .full capR ∗
         ptsToUninit (ab 0) 64 ∗
         ptsToUninit (ab 0 + 0x160#64) 32 ∗
         ptsToUninit (ab 0 + 0x180#64) 208 ∗
         ptsToUninit (ab 0 + 0x360#64) 32 ∗
         ptsToUninit (ab 0 + 0x380#64) 208 ∗
         ptsToUninit (ab 0 + 0x450#64) 128 ∗
         ptsTo x2 dqMsg ((msg.take 64).take 16) ∗
         ptsTo (x2 + 16#64) dqMsg (((msg.take 64).drop 16).take 16) ∗
         ptsTo (x2 + 32#64) dqMsg (((msg.take 64).drop 32).take 16) ∗
         ptsTo (x2 + 48#64) dqMsg ((msg.take 64).drop 48) ∗
         ptsTo (x2 + 64#64) dqMsg ((msg.drop 64).take (128 * nb)) ∗
         ptsTo (x2 + 64#64 + BitVec.ofNat 64 (128 * nb)) dqMsg ((msg.drop 64).drop (128 * nb)) ∗
         Sha512HwStorageInv pl ∗ F_rest) ⊢
        wpBlockTerm
          (progArch arm64V4Arch .erased xeddsaProg
            (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) {} (fun o _ => onExit o))
          .erased (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) {}
          cliKeygenXeddsaSign_l2 ab
          (xeddsaBlockPost γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
            dqSk dqMsg dqTape x0 x1 x2 nextPtr sk msg tape ab)
          (xeddsaBlockPost γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
            dqSk dqMsg dqTape x0 x1 x2 nextPtr sk msg tape ab)
          (fun o _ => onExit o) 11
          [Val.int .w64 x0, Val.int .w64 (BitVec.ofNat 64 tailLen),
           Val.int .w64 (x2 + 64#64),
           Val.int .w64 (BitVec.zeroExtend 64 ((xeddsaCapA sk).getD 31 0#8)),
           Val.int .w64 (BitVec.ofNat 64 (128 * nb)),
           Val.int .w64 (ab 0 + 1232#64), Val.int .w64 (ab 0 + 1104#64)] := by
      intro st2_cur bl2_cur hst2_cur hbl2_cur
      prog_enter
      prog_steps_block
      -- Split ptsToUninit (ab 0 + 0x290) 127 into tailLen + (127 - tailLen)
      have hu127 : ptsToUninit (ab 0 + 0x290#64) 127 =
          (ptsToUninit (ab 0 + 0x290#64) tailLen ∗
           ptsToUninit (ab 0 + 0x290#64 + BitVec.ofNat 64 tailLen) (127 - tailLen)) := by
        have h := ptsToUninit_add (addr := ab 0 + 0x290#64) (m := tailLen) (n := 127 - tailLen) (by omega)
        rwa [show tailLen + (127 - tailLen) = 127 by omega] at h
      rw [hu127]
      -- Call memcpy(ab 0 + 0x290, x2 + 64 + 128*nb, tailLen)
      refine wpProgOps_call_ext_gpr1 (nArgs := 3)
        (preFn := memcpyPre dqMsg ((msg.drop 64).drop (128 * nb)))
        (postFn := memcpyPost dqMsg ((msg.drop 64).drop (128 * nb)))
        (xs := [ab 0 + 0x290#64, x2 + 64#64 + BitVec.ofNat 64 (128 * nb), BitVec.ofNat 64 tailLen])
        rfl (xeddsaExt_calls_memcpy dqMsg ((msg.drop 64).drop (128 * nb))) rfl rfl
        (by
          dsimp only [memcpyPre]
          have htl_tn : (BitVec.ofNat 64 tailLen).toNat = tailLen := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [htl_tn]
          exact entails_pure_frame ⟨by simp [tailLen, nb]; omega, by bv_omega, by bv_omega⟩
            (by sep_cancel; exact Entails.rfl))
        ?_
      intro _
      dsimp only [memcpyPost]
      dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList]
      -- Reassemble msg and Sha512HasherAt (ab 0 + 0x290), call hB12!
      have hmsg_remerge :
          (ptsTo x2 dqMsg ((msg.take 64).take 16) ∗
           ptsTo (x2 + 16#64) dqMsg (((msg.take 64).drop 16).take 16) ∗
           ptsTo (x2 + 32#64) dqMsg (((msg.take 64).drop 32).take 16) ∗
           ptsTo (x2 + 48#64) dqMsg ((msg.take 64).drop 48) ∗
           ptsTo (x2 + 64#64) dqMsg ((msg.drop 64).take (128 * nb)) ∗
           ptsTo (x2 + 64#64 + BitVec.ofNat 64 (128 * nb)) dqMsg ((msg.drop 64).drop (128 * nb))) =
          ptsTo x2 dqMsg msg := by
        have h1 := (ptsTo_split_16x4 x2 dqMsg hm64_len).symm
        have h2 := (ptsTo_split_n (x2 + 64#64) dqMsg (msg.drop 64) (128 * nb) (by simp; omega) (by simp; omega)).symm
        have h3 := (ptsTo_split_n x2 dqMsg msg 64 (by omega) (by omega)).symm
        calc
          _ = (ptsTo x2 dqMsg ((msg.take 64).take 16) ∗
               ptsTo (x2 + 16#64) dqMsg (((msg.take 64).drop 16).take 16) ∗
               ptsTo (x2 + 32#64) dqMsg (((msg.take 64).drop 32).take 16) ∗
               ptsTo (x2 + 48#64) dqMsg ((msg.take 64).drop 48)) ∗
              (ptsTo (x2 + 64#64) dqMsg ((msg.drop 64).take (128 * nb)) ∗
               ptsTo (x2 + 64#64 + BitVec.ofNat 64 (128 * nb)) dqMsg ((msg.drop 64).drop (128 * nb))) := by
            simp only [sepConj_assoc]
          _ = ptsTo x2 dqMsg (msg.take 64) ∗ ptsTo (x2 + 64#64) dqMsg (msg.drop 64) := by rw [h1, h2]
          _ = ptsTo x2 dqMsg msg := h3
      have hrem2_len : ((msg.drop 64).drop (128 * nb)).length = tailLen := by simp [tailLen, nb]; omega
      have hpos_t : BitVec.truncate 8 (BitVec.ofNat 64 tailLen) = BitVec.ofNat 8 tailLen := by
        apply BitVec.eq_of_toNat_eq; simp
      have hbl2_hi : bl2_cur / 2 ^ 64 = 0 := Nat.div_eq_of_lt (by omega)
      dsimp only [ProofLib.V4.MemW.bytes, ProofLib.V4.Val.encodeLE, Val.asInt]
      simp only [↓reduceDIte, hpos_t]
      refine Entails.trans ?_ (hB12 ((msg.drop 64).drop (128 * nb)) st2_cur bl2_cur
        (by rw [hbl2_cur, hbl2_eq])
        (by rw [hst2_cur, hst2_eq, hbl2_cur, ← hbl2_eq])
        (by rw [hrem2_eq, hbl2_cur, ← hbl2_eq]))
      unfold Sha512HasherAt ptsToU8 ptsToU64
      rw [hrem2_len, hbl2_hi]
      refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
        (ptsTo x2 dqMsg ((msg.take 64).take 16) ∗
         ptsTo (x2 + 16#64) dqMsg (((msg.take 64).drop 16).take 16) ∗
         ptsTo (x2 + 32#64) dqMsg (((msg.take 64).drop 32).take 16) ∗
         ptsTo (x2 + 48#64) dqMsg ((msg.take 64).drop 48) ∗
         ptsTo (x2 + 64#64) dqMsg ((msg.drop 64).take (128 * nb)) ∗
         ptsTo (x2 + 64#64 + BitVec.ofNat 64 (128 * nb)) dqMsg ((msg.drop 64).drop (128 * nb))) ∗ _) ?_
      rw [hmsg_remerge]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      refine entails_pure_frame ⟨by bv_omega, by omega, by omega⟩ (by sep_cancel)
    -- Dispatch cbz nb: B11 (nb = 0) vs B10 (nb > 0) -> B11
    rw [hsub64, hlsr7, hand_hi, hand_lo]
    dsimp only [ProofLib.V4.MemW.bytes, ProofLib.V4.Val.encodeLE, Val.asInt]
    simp only [↓reduceDIte]
    split_ifs with hnb0
    · -- nb = 0 -> B11 directly
      have hnb_zero : nb = 0 := by
        have h1 : (BitVec.ofNat 64 nb).toNat = 0 := congrArg BitVec.toNat (beq_iff_eq.mp hnb0)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
      refine Entails.trans ?_ (hB11_common st2_1 1 (by simp [hnb_zero, chunks128_zero]) (by omega))
      sep_cancel
    · -- nb > 0 -> B10: blockLen += nb, compress512(ab 0 + 0x310, x2 + 64, nb) -> B11
      prog_enter
      prog_steps_block
      -- Call compress512(ab 0 + 0x310, x2 + 64, nb)
      refine wpProgOps_call_ext_gpr0 (nArgs := 3)
        (preFn := compress512Pre pl (ab 0 + 0x310#64) (x2 + 64#64) dqMsg st2_1
          ((msg.drop 64).take (128 * nb)) nb)
        (postFn := compress512Post pl (ab 0 + 0x310#64) (x2 + 64#64) dqMsg st2_1
          ((msg.drop 64).take (128 * nb)))
        (xs := [ab 0 + 0x310#64, x2 + 64#64, BitVec.ofNat 64 nb])
        rfl (xeddsaExt_calls_compress512 (ab 0 + 0x310#64) (x2 + 64#64) dqMsg st2_1
          ((msg.drop 64).take (128 * nb)) nb)
        rfl rfl
        (by
          dsimp only [compress512Pre, sha512StateAt]
          exact entails_pure_frame ⟨rfl, by simp [nb]; omega⟩ (by sep_cancel; exact Entails.rfl))
        ?_
      dsimp only [compress512Post, sha512StateAt]
      dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList]
      have hno_ovf :
          ProofLib.V4.evalOvfPred ProofLib.V4.OvfPred.addU ProofLib.V4.W.w64 1#64 (BitVec.ofNat 64 nb) = false :=
        evalOvfPred_addU_false _ _ (by simp; omega)
      have hw0 : AsmCore.word64OfBytesLE (List.take 8 (List.drop 0 (leBytes64 0#64))) 0 = 0#64 := by decide
      have hw1 : AsmCore.word64OfBytesLE (List.take 8 (List.drop 0 (leBytes64 1#64))) 0 = 1#64 := by decide
      dsimp only [ProofLib.V4.MemW.bytes, ProofLib.V4.Val.encodeLE, Val.asInt, Val.as64,
        ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.Val.asBool,
        ProofLib.V4.argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, ProofLib.V4.Val.decodeLE]
      simp only [hw0, hw1, ↓reduceDIte, hno_ovf, Bool.not_false, ↓reduceIte]
      have hadd_nb : (1#64 : BitVec 64) + BitVec.ofNat 64 nb = BitVec.ofNat 64 (1 + nb) := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [hadd_nb, chunks128_spec_eq (n := nb) (by simp [nb]; omega)]
      refine Entails.trans ?_ (hB11_common _ (1 + nb) rfl rfl)
      sep_cancel
  · -- B8 -> B12 (msg.length ≤ 63)
    have hmsg_le63 : msg.length ≤ 63 := by
      have : ¬ (63 < msg.length) := fun h => hgt (hult_iff.mpr h)
      omega
    prog_enter
    prog_steps_block
    refine entails_bupd_here (hE := instElimBupdArm64WpOpsProgCall _ _ _ _ _ _ _ _ _ _ _)
      (by sep_cancel; exact Entails.rfl) hdem_b7_done ?_
    have hu64_b8 : ptsToUninit (ab 0 + 0x2d0#64) 64 =
        (ptsToUninit (ab 0 + 0x2d0#64) msg.length ∗
         ptsToUninit (ab 0 + 0x2d0#64 + BitVec.ofNat 64 msg.length) (63 - msg.length) ∗
         ptsToUninit (ab 0 + 0x30f#64) 1) := by
      have h1 := ptsToUninit_add (addr := ab 0 + 0x2d0#64) (m := 63) (n := 1) (by omega)
      have h2 := ptsToUninit_add (addr := ab 0 + 0x2d0#64) (m := msg.length) (n := 63 - msg.length) (by omega)
      rw [show msg.length + (63 - msg.length) = 63 by omega] at h2
      rw [show (63 + 1 : Nat) = 64 from rfl] at h1
      rw [h1, h2]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, sepConj_assoc]
    rw [hu64_b8]
    -- Call memcpy(ab 0 + 0x2d0, x2, msg.length)
    refine wpProgOps_call_ext_gpr1 (nArgs := 3)
      (preFn := memcpyPre dqMsg msg)
      (postFn := memcpyPost dqMsg msg)
      (xs := [ab 0 + 0x2d0#64, x2, BitVec.ofNat 64 msg.length])
      rfl (xeddsaExt_calls_memcpy dqMsg msg) rfl rfl
      (by
        dsimp only [memcpyPre]
        have hlen_m : (BitVec.ofNat 64 msg.length).toNat = msg.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hlen_m]
        exact entails_pure_frame ⟨rfl, by bv_omega, hmsg_bnd⟩ (by sep_cancel; exact Entails.rfl))
      ?_
    intro _
    dsimp only [memcpyPost]
    prog_steps_block
    -- Merge (capR ++ capA) ++ msg at ab 0 + 0x290, pack Sha512HasherAt, call hB12!
    have hrem2_merge :
        (ptsTo (ab 0 + 0x290#64) .full (capR ++ xeddsaCapA sk) ∗
         ptsTo (ab 0 + 0x2d0#64) .full msg) =
        ptsTo (ab 0 + 0x290#64) .full (capR ++ xeddsaCapA sk ++ msg) := by
      have h := (@ptsTo_append (ab 0 + 0x290#64) .full (capR ++ xeddsaCapA sk) msg
        (by simp [hcapR_len, hcapA_len]; omega)).symm
      rw [show (capR ++ xeddsaCapA sk).length = 64 by simp [hcapR_len, hcapA_len]] at h
      simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using h
    have hrem2_len : (capR ++ xeddsaCapA sk ++ msg).length = 64 + msg.length := by
      simp [hcapR_len, hcapA_len]; omega
    have hpos_b8 : BitVec.truncate 8 (BitVec.truncate 32 (BitVec.ofNat 64 msg.length) ||| 64#32) =
        BitVec.ofNat 8 (64 + msg.length) :=
      trunc8_or64_eq msg.length hmsg_le63
    dsimp only [ProofLib.V4.MemW.bytes, ProofLib.V4.Val.encodeLE, Val.asInt]
    simp only [↓reduceDIte, hpos_b8]
    have hdiv0 : (capR ++ xeddsaCapA sk ++ msg).length / 128 = 0 := Nat.div_eq_of_lt (by omega)
    refine Entails.trans ?_ (hB12 (capR ++ xeddsaCapA sk ++ msg) sha512IV 0
      hdiv0.symm (by simp [chunks128_zero]) (by simp))
    unfold Sha512HasherAt ptsToU8 ptsToU64
    rw [hrem2_len]
    refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
      (ptsTo (ab 0 + 0x290#64) .full (capR ++ xeddsaCapA sk) ∗
       ptsTo (ab 0 + 0x2d0#64) .full msg) ∗ _) ?_
    rw [hrem2_merge]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd,
      show 127 - (64 + msg.length) = 63 - msg.length by omega,
      show 656 + (64 + msg.length) = 720 + msg.length by omega]
    refine entails_pure_frame ⟨by bv_omega, by omega, by omega⟩ (by sep_cancel)

private theorem s31_overlap_merge {s : List (BitVec 8)} (hs : s.length = 32) :
    s.take 15 ++ (s.drop 15).take 16 = s.take 31 := by
  apply List.ext_getElem
  · simp [hs]
  · intro i hi1 hi2
    simp only [List.length_append, List.length_take, List.length_drop, hs] at hi1
    by_cases h15 : i < 15
    · simp [h15, hs]
    · simp [List.getElem_append, h15, hs]; congr 1; omega

private theorem ptsToUninit_1232_b13_merge (p : BitVec 64) :
    (ptsToUninit p 64 ∗
     ptsToUninit (p + 0x40#64) 32 ∗
     ptsToUninit (p + 0x60#64) 64 ∗
     ptsToUninit (p + 0xa0#64) 32 ∗
     ptsToUninit (p + 0xc0#64) 160 ∗
     ptsToUninit (p + 0x160#64) 32 ∗
     ptsToUninit (p + 0x180#64) 208 ∗
     ptsToUninit (p + 0x250#64) 32 ∗
     ptsToUninit (p + 0x270#64) 32 ∗
     ptsToUninit (p + 0x290#64) 208 ∗
     ptsToUninit (p + 0x360#64) 32 ∗
     ptsToUninit (p + 0x380#64) 208 ∗
     ptsToUninit (p + 0x450#64) 32 ∗
     ptsToUninit (p + 0x470#64) 32 ∗
     ptsToUninit (p + 0x490#64) 32 ∗
     ptsToUninit (p + 0x4b0#64) 31 ∗
     ptsToUninit (p + 0x4cf#64) 1) = ptsToUninit p 1232 := by
  symm
  rw [ptsToUninit_split p 64 1168 1232 rfl (by omega)]
  rw [ptsToUninit_split (p + 64#64) 32 1136 1168 rfl (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_split (p + 96#64) 64 1072 1136 rfl (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_split (p + 160#64) 32 1040 1072 rfl (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_split (p + 192#64) 160 880 1040 rfl (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_split (p + 352#64) 32 848 880 rfl (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_split (p + 384#64) 208 640 848 rfl (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_split (p + 592#64) 32 608 640 rfl (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_split (p + 624#64) 32 576 608 rfl (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_split (p + 656#64) 208 368 576 rfl (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_split (p + 864#64) 32 336 368 rfl (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_split (p + 896#64) 208 128 336 rfl (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_split (p + 1104#64) 32 96 128 rfl (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_split (p + 1136#64) 32 64 96 rfl (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_split (p + 1168#64) 32 32 64 rfl (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_split (p + 1200#64) 31 1 32 rfl (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

private theorem ptsToUninit_128_b12_split (p : BitVec 64) :
    ptsToUninit (p + 0x450#64) 128 =
      (ptsToUninit (p + 0x450#64) 32 ∗
       ptsToUninit (p + 0x470#64) 32 ∗
       ptsToUninit (p + 0x490#64) 16 ∗ ptsToUninit (p + 0x4a0#64) 16 ∗
       ptsToUninit (p + 0x4b0#64) 16 ∗ ptsToUninit (p + 0x4c0#64) 15 ∗
       ptsToUninit (p + 0x4cf#64) 1) := by
  rw [ptsToUninit_split (p + 0x450#64) 32 96 128 rfl (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_split (p + 1136#64) 32 64 96 rfl (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_split (p + 1168#64) 16 48 64 rfl (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_split (p + 1184#64) 16 32 48 rfl (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_split (p + 1200#64) 16 16 32 rfl (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_split (p + 1216#64) 15 1 16 rfl (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

/-- Block 13: writes `Ok(Vec)` and the 64B XEdDSA signature to `bufPtr`, drops `StaticSecret`,
    demotes the stack frame to `ptsToUninit (ab 0) 1232`, and returns. -/
private theorem xeddsa_block13_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {γ : GName} {gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat}
    {dqSk dqMsg dqTape : Dfrac} {x0 x1 x2 nextPtr bufPtr : BitVec 64}
    {sk : PrivateKey} {msg tape : List (BitVec 8)} {ptA : Ed51Point}
    {ab : ProofLib.V4.AllocaId → BitVec 64}
    (hab_bnd : (ab 0).toNat + 1232 ≤ 2 ^ 64)
    (hout_bnd : x0.toNat + 24 ≤ 2 ^ 64)
    (hsk_bnd : x1.toNat + 32 ≤ 2 ^ 64)
    (hmsg_bit : 8 * (128 + msg.length) < 2 ^ 64)
    (hbuf_ne : bufPtr ≠ 0#64) (hbuf_bnd : bufPtr.toNat + 64 ≤ 2 ^ 64) :
    let a := xeddsaScalarA sk
    let r := xeddsaNonceR sk msg tape
    let capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
    let h := natToLeBytes 32 (leBytesToNat (sha512DigestBytes (capR ++ xeddsaCapA sk ++ msg)) % edOrderL)
    let ha := natToLeBytes 32 ((leBytesToNat h * leBytesToNat a) % edOrderL)
    let s := natToLeBytes 32 ((leBytesToNat ha + leBytesToNat r) % edOrderL)
    (ptsToUninit bufPtr 64 ∗
     MallocngBlock γ bufPtr 64 ∗
     DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 ∗
     ptsTo (ab 0 + 1215#64) .full ((s.drop 15).take 16) ∗
     ptsTo (ab 0 + 1200#64) .full (s.take 15) ∗
     ptsTo (ab 0 + 1104#64) .full (s.take 15) ∗
     ptsTo (ab 0 + 1119#64) .full ((s.drop 15).take 16) ∗
     ptsTo (ab 0 + 1135#64) .full [s.getD 31 0#8] ∗
     ptsTo (ab 0 + 1184#64) .full (capR.drop 16) ∗
     ptsTo (ab 0 + 1168#64) .full (capR.take 16) ∗
     ptsTo (ab 0 + 1136#64) .full ha ∗
     ptsTo (ab 0 + 896#64) .full r ∗
     ptsTo (ab 0 + 864#64) .full h ∗
     ptsTo (ab 0 + 160#64) .full (a.take 16) ∗
     ptsTo (ab 0 + 176#64) .full (a.drop 16) ∗
     ptsTo (ab 0 + 592#64) .full (r.take 16) ∗
     ptsTo (ab 0 + 608#64) .full (r.drop 16) ∗
     ptsTo (ab 0 + 624#64) .full (capR.take 16) ∗
     ptsTo (ab 0 + 640#64) .full (capR.drop 16) ∗
     ptsToUninit (ab 0 + 0x3a0#64) 176 ∗ ptsToUninit (ab 0 + 0x4cf#64) 1 ∗
     ptsTo (ab 0 + 0x40#64) .full (clampScalarBytes sk.bytes.toList) ∗
     ptsTo (ab 0 + 0x60#64) .full (coinsDraw tape 64).1 ∗
     ptsTo (ab 0 + 0xc0#64) .full (ed51Bytes ptA) ∗
     ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 0x160#64) 32 ∗
     ptsToUninit (ab 0 + 0x180#64) 208 ∗ ptsToUninit (ab 0 + 0x290#64) 208 ∗
     ptsTo nextPtr dqTape (tape.take (min tape.length 64)) ∗
     CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 64)) (tape.drop (min tape.length 64)) ∗
     ptsTo x1 dqSk sk.bytes.toList ∗ ptsTo x2 dqMsg msg ∗ ptsToUninit x0 24 ∗
     Sha512HwStorageInv pl) ⊢
    wpBlockTerm
      (progArch arm64V4Arch .erased xeddsaProg
        (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) {} (fun o _ => onExit o))
      .erased (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) {}
      cliKeygenXeddsaSign_l2 ab
      (xeddsaBlockPost γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
        dqSk dqMsg dqTape x0 x1 x2 nextPtr sk msg tape ab)
      (xeddsaBlockPost γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
        dqSk dqMsg dqTape x0 x1 x2 nextPtr sk msg tape ab)
      (fun o _ => onExit o) 13
      [Val.int .w64 bufPtr, Val.int .w64 x0,
       Val.int .w64 (BitVec.zeroExtend 64 (s.getD 31 0#8)),
       Val.int .w64 (BitVec.zeroExtend 64 ((xeddsaCapA sk).getD 31 0#8)),
       Val.int .w64 (ab 0 + 1232#64), Val.int .w64 (ab 0 + 1104#64)] := by
  dsimp only
  set a := xeddsaScalarA sk
  set r := xeddsaNonceR sk msg tape
  set capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
  set h := natToLeBytes 32 (leBytesToNat (sha512DigestBytes (capR ++ xeddsaCapA sk ++ msg)) % edOrderL)
  set ha := natToLeBytes 32 ((leBytesToNat h * leBytesToNat a) % edOrderL)
  set s := natToLeBytes 32 ((leBytesToNat ha + leBytesToNat r) % edOrderL)
  have ha_len : a.length = 32 := xeddsaScalarA_length sk
  have hr_len : r.length = 32 := xeddsaNonceR_length sk msg tape
  have hcapR_len : capR.length = 32 := encodeEd_len _
  have hh_len : h.length = 32 := by unfold h; simp [natToLeBytes]
  have hha_len : ha.length = 32 := by unfold ha; simp [natToLeBytes]
  have hs_len : s.length = 32 := by unfold s; simp [natToLeBytes]
  have hcl_len : (clampScalarBytes sk.bytes.toList).length = 32 :=
    (clampScalarBytes_props sk.bytes.toList_length).1
  have hz_len : (coinsDraw tape 64).1.length = 64 := coinsDraw_fst_length tape 64
  have hcapR0 : (capR.take 16).length = 16 := by simp [hcapR_len]
  have hcapR1 : (capR.drop 16).length = 16 := by simp [hcapR_len]
  have hs0_len : (s.take 16).length = 16 := by simp [hs_len]
  have hs15_len : ((s.drop 15).take 16).length = 16 := by simp [hs_len]
  -- Hide untouched stack + post items behind F_b13 during B13 stores and drop32
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit bufPtr 64 ∗
    ptsToUninit x0 24 ∗
    ptsTo (ab 0 + 1168#64) .full (capR.take 16) ∗
    ptsTo (ab 0 + 1184#64) .full (capR.drop 16) ∗
    ptsTo (ab 0 + 1200#64) .full (s.take 15) ∗
    ptsTo (ab 0 + 1215#64) .full ((s.drop 15).take 16) ∗
    ptsTo (ab 0 + 0x40#64) .full (clampScalarBytes sk.bytes.toList) ∗
    (MallocngBlock γ bufPtr 64 ∗
     DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 ∗
     ptsTo (ab 0 + 1104#64) .full (s.take 15) ∗
     ptsTo (ab 0 + 1119#64) .full ((s.drop 15).take 16) ∗
     ptsTo (ab 0 + 1135#64) .full [s.getD 31 0#8] ∗
     ptsTo (ab 0 + 1136#64) .full ha ∗
     ptsTo (ab 0 + 896#64) .full r ∗
     ptsTo (ab 0 + 864#64) .full h ∗
     ptsTo (ab 0 + 160#64) .full (a.take 16) ∗
     ptsTo (ab 0 + 176#64) .full (a.drop 16) ∗
     ptsTo (ab 0 + 592#64) .full (r.take 16) ∗
     ptsTo (ab 0 + 608#64) .full (r.drop 16) ∗
     ptsTo (ab 0 + 624#64) .full (capR.take 16) ∗
     ptsTo (ab 0 + 640#64) .full (capR.drop 16) ∗
     ptsToUninit (ab 0 + 0x3a0#64) 176 ∗ ptsToUninit (ab 0 + 0x4cf#64) 1 ∗
     ptsTo (ab 0 + 0x60#64) .full (coinsDraw tape 64).1 ∗
     ptsTo (ab 0 + 0xc0#64) .full (ed51Bytes ptA) ∗
     ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 0x160#64) 32 ∗
     ptsToUninit (ab 0 + 0x180#64) 208 ∗ ptsToUninit (ab 0 + 0x290#64) 208 ∗
     ptsTo nextPtr dqTape (tape.take (min tape.length 64)) ∗
     CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 64)) (tape.drop (min tape.length 64)) ∗
     ptsTo x1 dqSk sk.bytes.toList ∗ ptsTo x2 dqMsg msg ∗ Sha512HwStorageInv pl)) ?_
  generalize hF_b13 :
    (MallocngBlock γ bufPtr 64 ∗
     DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 ∗
     ptsTo (ab 0 + 1104#64) .full (s.take 15) ∗
     ptsTo (ab 0 + 1119#64) .full ((s.drop 15).take 16) ∗
     ptsTo (ab 0 + 1135#64) .full [s.getD 31 0#8] ∗
     ptsTo (ab 0 + 1136#64) .full ha ∗
     ptsTo (ab 0 + 896#64) .full r ∗
     ptsTo (ab 0 + 864#64) .full h ∗
     ptsTo (ab 0 + 160#64) .full (a.take 16) ∗
     ptsTo (ab 0 + 176#64) .full (a.drop 16) ∗
     ptsTo (ab 0 + 592#64) .full (r.take 16) ∗
     ptsTo (ab 0 + 608#64) .full (r.drop 16) ∗
     ptsTo (ab 0 + 624#64) .full (capR.take 16) ∗
     ptsTo (ab 0 + 640#64) .full (capR.drop 16) ∗
     ptsToUninit (ab 0 + 0x3a0#64) 176 ∗ ptsToUninit (ab 0 + 0x4cf#64) 1 ∗
     ptsTo (ab 0 + 0x60#64) .full (coinsDraw tape 64).1 ∗
     ptsTo (ab 0 + 0xc0#64) .full (ed51Bytes ptA) ∗
     ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 0x160#64) 32 ∗
     ptsToUninit (ab 0 + 0x180#64) 208 ∗ ptsToUninit (ab 0 + 0x290#64) 208 ∗
     ptsTo nextPtr dqTape (tape.take (min tape.length 64)) ∗
     CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 64)) (tape.drop (min tape.length 64)) ∗
     ptsTo x1 dqSk sk.bytes.toList ∗ ptsTo x2 dqMsg msg ∗ Sha512HwStorageInv pl) = F_b13
  have hs31_merge :
      (ptsTo (ab 0 + 1200#64) .full (s.take 15) ∗
       ptsTo (ab 0 + 1215#64) .full ((s.drop 15).take 16)) =
      ptsTo (ab 0 + 1200#64) .full (s.take 31) := by
    have h := (@ptsTo_append (ab 0 + 1200#64) .full (s.take 15) ((s.drop 15).take 16) (by simp [hs_len])).symm
    rw [show (s.take 15).length = 15 by simp [hs_len], s31_overlap_merge hs_len] at h
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using h
  have hs31_split16 : ptsTo (ab 0 + 1200#64) .full (s.take 31) =
      (ptsTo (ab 0 + 1200#64) .full (s.take 16) ∗
       ptsTo (ab 0 + 1216#64) .full ((s.take 31).drop 16)) := by
    have h := ptsTo_split_n (ab 0 + 1200#64) .full (s.take 31) 16 (by simp [hs_len]) (by simp [hs_len])
    rw [List.take_take, show min 16 31 = 16 from rfl] at h
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using h
  have hx0_split : ptsToUninit x0 24 =
      (ptsToUninit x0 8 ∗ ptsToUninit (x0 + 8#64) 8 ∗ ptsToUninit (x0 + 16#64) 8) := by
    have h1 := ptsToUninit_add (addr := x0) (m := 8) (n := 16) (by omega)
    have h2 := ptsToUninit_add (addr := x0 + 8#64) (m := 8) (n := 8) (by omega)
    rw [show (8 + 16 : Nat) = 24 from rfl] at h1
    rw [show (8 + 8 : Nat) = 16 from rfl] at h2
    rw [h1, h2]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hbuf_split : ptsToUninit bufPtr 64 =
      (ptsToUninit bufPtr 16 ∗ ptsToUninit (bufPtr + 16#64) 16 ∗
       ptsToUninit (bufPtr + 32#64) 16 ∗ ptsToUninit (bufPtr + 48#64) 15 ∗
       ptsToUninit (bufPtr + 63#64) 1) := by
    have h1 := ptsToUninit_add (addr := bufPtr) (m := 16) (n := 48) (by omega)
    have h2 := ptsToUninit_add (addr := bufPtr + 16#64) (m := 16) (n := 32) (by omega)
    have h3 := ptsToUninit_add (addr := bufPtr + 32#64) (m := 16) (n := 16) (by omega)
    have h4 := ptsToUninit_add (addr := bufPtr + 48#64) (m := 15) (n := 1) (by omega)
    rw [show (16 + 48 : Nat) = 64 from rfl] at h1
    rw [show (16 + 32 : Nat) = 48 from rfl] at h2
    rw [show (16 + 16 : Nat) = 32 from rfl] at h3
    rw [show (15 + 1 : Nat) = 16 from rfl] at h4
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h2 h3 h4
    rw [h1, h2, h3, h4]
  refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
    (ptsTo (ab 0 + 1200#64) .full (s.take 15) ∗
     ptsTo (ab 0 + 1215#64) .full ((s.drop 15).take 16)) ∗ _) ?_
  rw [hs31_merge, hs31_split16, hx0_split, hbuf_split]
  prog_enter
  prog_steps_block
  -- Re-split ab 0 + 1200..1231 at 15 for ldur q0, [x22, #0x6f] (ab 0 + 1215)
  refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
    (ptsTo (ab 0 + 1200#64) .full (s.take 16) ∗
     ptsTo (ab 0 + 1216#64) .full ((s.take 31).drop 16)) ∗ _) ?_
  rw [← hs31_split16, ← hs31_merge]
  prog_steps_block
  dsimp only [ProofLib.V4.MemW.bytes, ProofLib.V4.Val.encodeLE, Val.asInt, Val.as64, Val.as128]
  simp only [↓reduceDIte, List.drop_zero,
    List.take_of_length_le (by omega : (capR.take 16).length ≤ 16),
    List.take_of_length_le (by omega : (capR.drop 16).length ≤ 16),
    List.take_of_length_le (by omega : (s.take 16).length ≤ 16)]
  rw [leBytes128_as128_decodeLE hcapR0, leBytes128_as128_decodeLE hcapR1,
      leBytes128_as128_decodeLE hs0_len]
  have hdem_buf47 :
      (ptsTo (bufPtr + 32#64) .full (s.take 16) ∗ ptsToUninit (bufPtr + 48#64) 15) ⊢
      |==> (ptsTo (bufPtr + 32#64) .full (s.take 15) ∗ ptsToUninit (bufPtr + 47#64) 16) := by
    have h1 := ptsTo_demote_tail (bufPtr + 32#64) (s.take 16) 15 15 (by simp [hs_len]) (by simp [hs_len])
    rw [hs0_len, List.take_take, show min 15 16 = 15 from rfl] at h1
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, Nat.reduceSub] using h1
  refine entails_bupd_here (hE := instElimBupdArm64WpOpsStore _ _ _ _ _ _ _ _ _ _ _)
    (by sep_cancel; exact Entails.rfl) hdem_buf47 ?_
  prog_steps_block
  dsimp only [ProofLib.V4.MemW.bytes, ProofLib.V4.Val.encodeLE, Val.asInt, Val.as64, Val.as128]
  simp only [List.take_of_length_le (by omega : ((s.drop 15).take 16).length ≤ 16)]
  rw [leBytes128_as128_decodeLE hs15_len]
  -- Call StaticSecret::drop(ab 0 + 0x40)
  refine wpProgOps_call_ext_gpr1 (nArgs := 1)
    (preFn := drop32Pre (ab 0 + 0x40#64) (clampScalarBytes sk.bytes.toList))
    (postFn := drop32Post (ab 0 + 0x40#64))
    (xs := [ab 0 + 0x40#64])
    rfl (xeddsaExt_calls_drop32 (ab 0 + 0x40#64) (clampScalarBytes sk.bytes.toList))
    rfl rfl
    (by
      dsimp only [drop32Pre]
      exact entails_pure_frame ⟨rfl, hcl_len, by bv_omega⟩ (by sep_cancel; exact Entails.rfl))
    ?_
  intro _
  dsimp only [drop32Post]
  dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, List.map,
    ProofLib.V4.envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
    xeddsaBlockPost, ProofLib.Arm64.V4.Bridges.matchGprList, xeddsaPost]
  rw [xeddsa_midAllocaRes_eq, ← hF_b13]
  -- Assemble 64B signature at bufPtr, RustBoxSliceOwn, PrivateKeyAt, and demote ab 0 -> 1232 uninit!
  have hsign_byte :
      BitVec.truncate 8
        (ProofLib.V4.bvInsertBits 0 7
          (BitVec.truncate 32 (BitVec.zeroExtend 64 ((xeddsaCapA sk).getD 31 0#8)))
          (BitVec.truncate 32 (BitVec.zeroExtend 64 (s.getD 31 0#8)))) =
      ((s.getD 31 0#8 &&& 0x7f#8) ||| ((xeddsaCapA sk).getD 31 0#8 &&& 0x80#8)) := by
    have htr (b : BitVec 8) : BitVec.truncate 32 (BitVec.zeroExtend 64 b) = BitVec.zeroExtend 32 b := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
    rw [htr, htr]
    exact bvInsertBits_0_7_sign ((xeddsaCapA sk).getD 31 0#8) (s.getD 31 0#8)
  dsimp only [List.getD] at hsign_byte
  conv_lhs => rw [hsign_byte]
  have hsig_merge :
      (ptsTo bufPtr .full (capR.take 16) ∗ ptsTo (bufPtr + 16#64) .full (capR.drop 16) ∗
       ptsTo (bufPtr + 32#64) .full (s.take 15) ∗
       ptsTo (bufPtr + 47#64) .full ((s.drop 15).take 16) ∗
       ptsTo (bufPtr + 63#64) .full [((s.getD 31 0#8 &&& 0x7f#8) ||| ((xeddsaCapA sk).getD 31 0#8 &&& 0x80#8))]) =
      ptsTo bufPtr .full (realXeddsaSignVec sk.bytes msg ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩).toList := by
    have h1 := (ptsTo_split_16x2 bufPtr .full hcapR_len).symm
    have h2 : (ptsTo (bufPtr + 32#64) .full (s.take 15) ∗
        ptsTo (bufPtr + 47#64) .full ((s.drop 15).take 16)) =
        ptsTo (bufPtr + 32#64) .full (s.take 31) := by
      have ha := (@ptsTo_append (bufPtr + 32#64) .full (s.take 15) ((s.drop 15).take 16) (by simp [hs_len])).symm
      rw [show (s.take 15).length = 15 by simp [hs_len], s31_overlap_merge hs_len] at ha
      simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using ha
    have h3 : (ptsTo bufPtr .full capR ∗ ptsTo (bufPtr + 32#64) .full (s.take 31)) =
        ptsTo bufPtr .full (capR ++ s.take 31) := by
      have ha := (@ptsTo_append bufPtr .full capR (s.take 31) (by simp [hcapR_len, hs_len])).symm
      rwa [hcapR_len] at ha
    have h4 : (ptsTo bufPtr .full (capR ++ s.take 31) ∗
        ptsTo (bufPtr + 63#64) .full [((s.getD 31 0#8 &&& 0x7f#8) ||| ((xeddsaCapA sk).getD 31 0#8 &&& 0x80#8))]) =
        ptsTo bufPtr .full (capR ++ s.take 31 ++ [((s.getD 31 0#8 &&& 0x7f#8) ||| ((xeddsaCapA sk).getD 31 0#8 &&& 0x80#8))]) := by
      have ha := (@ptsTo_append bufPtr .full (capR ++ s.take 31)
        [((s.getD 31 0#8 &&& 0x7f#8) ||| ((xeddsaCapA sk).getD 31 0#8 &&& 0x80#8))]
        (by simp [hcapR_len, hs_len])).symm
      rwa [show (capR ++ s.take 31).length = 63 by simp [hcapR_len, hs_len]] at ha
    have hreal := realXeddsaSignVec_toList_eq sk msg tape hmsg_bit
    dsimp only at hreal
    rw [← hreal, ← h4, ← h3, ← h1, ← h2]
    simp only [sepConj_assoc]
  have hs_split2 : ptsTo (ab 0 + 0x450#64) .full s =
      (ptsTo (ab 0 + 1104#64) .full (s.take 15) ∗
       ptsTo (ab 0 + 1119#64) .full ((s.drop 15).take 16) ∗
       ptsTo (ab 0 + 1135#64) .full [s.getD 31 0#8]) := by
    rw [ptsTo_split_n (ab 0 + 0x450#64) .full s 15 (by omega) (by omega),
        ptsTo_split_n (ab 0 + 0x450#64 + 15#64) .full (s.drop 15) 16 (by simp [hs_len]) (by simp [hs_len]),
        List.drop_drop, show (15 + 16 : Nat) = 31 from rfl, list_drop31_eq_singleton hs_len]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hdem_stack :
      (ptsTo (ab 0 + 0x60#64) .full (coinsDraw tape 64).1 ∗
       (ptsTo (ab 0 + 160#64) .full (a.take 16) ∗ ptsTo (ab 0 + 176#64) .full (a.drop 16)) ∗
       ptsTo (ab 0 + 0xc0#64) .full (ed51Bytes ptA) ∗
       (ptsTo (ab 0 + 592#64) .full (r.take 16) ∗ ptsTo (ab 0 + 608#64) .full (r.drop 16)) ∗
       (ptsTo (ab 0 + 624#64) .full (capR.take 16) ∗ ptsTo (ab 0 + 640#64) .full (capR.drop 16)) ∗
       ptsTo (ab 0 + 0x360#64) .full h ∗
       ptsTo (ab 0 + 0x380#64) .full r ∗
       (ptsTo (ab 0 + 1104#64) .full (s.take 15) ∗
        ptsTo (ab 0 + 1119#64) .full ((s.drop 15).take 16) ∗
        ptsTo (ab 0 + 1135#64) .full [s.getD 31 0#8]) ∗
       ptsTo (ab 0 + 0x470#64) .full ha ∗
       (ptsTo (ab 0 + 1168#64) .full (capR.take 16) ∗ ptsTo (ab 0 + 1184#64) .full (capR.drop 16)) ∗
       (ptsTo (ab 0 + 1200#64) .full (s.take 15) ∗ ptsTo (ab 0 + 1215#64) .full ((s.drop 15).take 16)) ∗
       ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 0x40#64) 32 ∗
       ptsToUninit (ab 0 + 0x160#64) 32 ∗ ptsToUninit (ab 0 + 0x180#64) 208 ∗
       ptsToUninit (ab 0 + 0x290#64) 208 ∗ ptsToUninit (ab 0 + 0x3a0#64) 176 ∗
       ptsToUninit (ab 0 + 0x4cf#64) 1) ⊢
      |==> ptsToUninit (ab 0) 1232 := by
    rw [← hs_split2, hs31_merge]
    have ha_m : (ptsTo (ab 0 + 160#64) .full (a.take 16) ∗ ptsTo (ab 0 + 176#64) .full (a.drop 16)) =
        ptsTo (ab 0 + 0xa0#64) .full a := by
      simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
        (ptsTo_split_16x2 (ab 0 + 0xa0#64) .full ha_len).symm
    have hr_m : (ptsTo (ab 0 + 592#64) .full (r.take 16) ∗ ptsTo (ab 0 + 608#64) .full (r.drop 16)) =
        ptsTo (ab 0 + 0x250#64) .full r := by
      simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
        (ptsTo_split_16x2 (ab 0 + 0x250#64) .full hr_len).symm
    have hcr1_m : (ptsTo (ab 0 + 624#64) .full (capR.take 16) ∗ ptsTo (ab 0 + 640#64) .full (capR.drop 16)) =
        ptsTo (ab 0 + 0x270#64) .full capR := by
      simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
        (ptsTo_split_16x2 (ab 0 + 0x270#64) .full hcapR_len).symm
    have hcr2_m : (ptsTo (ab 0 + 1168#64) .full (capR.take 16) ∗ ptsTo (ab 0 + 1184#64) .full (capR.drop 16)) =
        ptsTo (ab 0 + 0x490#64) .full capR := by
      simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
        (ptsTo_split_16x2 (ab 0 + 0x490#64) .full hcapR_len).symm
    rw [ha_m, hr_m, hcr1_m, hcr2_m]
    have d1 := uninit_of_full_len (ab 0 + 0x60#64) _ 64 hz_len
    have d2 := uninit_of_full_len (ab 0 + 0xa0#64) _ 32 ha_len
    have d3 := uninit_of_full_len (ab 0 + 0xc0#64) _ 160 (length_ed51Bytes ptA)
    have d4 := uninit_of_full_len (ab 0 + 0x250#64) _ 32 hr_len
    have d5 := uninit_of_full_len (ab 0 + 0x270#64) _ 32 hcapR_len
    have d6 := uninit_of_full_len (ab 0 + 0x360#64) _ 32 hh_len
    have d7 := uninit_of_full_len (ab 0 + 0x380#64) _ 32 hr_len
    have d8 := uninit_of_full_len (ab 0 + 0x450#64) _ 32 hs_len
    have d9 := uninit_of_full_len (ab 0 + 0x470#64) _ 32 hha_len
    have d10 := uninit_of_full_len (ab 0 + 0x490#64) _ 32 hcapR_len
    have d11 := uninit_of_full_len (ab 0 + 0x4b0#64) (s.take 31) 31 (by simp [hs_len])
    refine Entails.trans
      (sepConj_mono d1 (sepConj_mono d2 (sepConj_mono d3 (sepConj_mono d4
        (sepConj_mono d5 (sepConj_mono d6 (sepConj_mono d7 (sepConj_mono d8
          (sepConj_mono d9 (sepConj_mono d10 (sepConj_mono d11 (AtomSep.bupd_intro _)))))))))))) ?_
    iterate 10 (refine Entails.trans (by
      first
      | exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_mono_right _ bupd_join2)))))))))
      | exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ bupd_join2))))))))
      | exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ bupd_join2)))))))
      | exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ bupd_join2))))))
      | exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ bupd_join2)))))
      | exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ bupd_join2))))
      | exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ bupd_join2)))
      | exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ bupd_join2))
      | exact sepConj_mono_right _ (sepConj_mono_right _ bupd_join2)
      | exact sepConj_mono_right _ bupd_join2) ?_)
    refine Entails.trans bupd_join2 (AtomSep.bupd_mono ?_)
    have hu380 : (ptsToUninit (ab 0 + 0x380#64) 32 ∗ ptsToUninit (ab 0 + 0x3a0#64) 176) =
        ptsToUninit (ab 0 + 0x380#64) 208 := by
      have hm := (ptsToUninit_add (addr := ab 0 + 0x380#64) (m := 32) (n := 176) (by omega)).symm
      rw [show (32 + 176 : Nat) = 208 from rfl] at hm
      simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using hm
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit (ab 0 + 0x380#64) 32 ∗ ptsToUninit (ab 0 + 0x3a0#64) 176) ∗ _) ?_
    rw [hu380, ← ptsToUninit_1232_b13_merge (ab 0)]
    sep_perm
  refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
    (ptsTo (ab 0 + 0x60#64) .full (coinsDraw tape 64).1 ∗
     (ptsTo (ab 0 + 160#64) .full (a.take 16) ∗ ptsTo (ab 0 + 176#64) .full (a.drop 16)) ∗
     ptsTo (ab 0 + 0xc0#64) .full (ed51Bytes ptA) ∗
     (ptsTo (ab 0 + 592#64) .full (r.take 16) ∗ ptsTo (ab 0 + 608#64) .full (r.drop 16)) ∗
     (ptsTo (ab 0 + 624#64) .full (capR.take 16) ∗ ptsTo (ab 0 + 640#64) .full (capR.drop 16)) ∗
     ptsTo (ab 0 + 0x360#64) .full h ∗
     ptsTo (ab 0 + 0x380#64) .full r ∗
     (ptsTo (ab 0 + 1104#64) .full (s.take 15) ∗
      ptsTo (ab 0 + 1119#64) .full ((s.drop 15).take 16) ∗
      ptsTo (ab 0 + 1135#64) .full [s.getD 31 0#8]) ∗
     ptsTo (ab 0 + 0x470#64) .full ha ∗
     (ptsTo (ab 0 + 1168#64) .full (capR.take 16) ∗ ptsTo (ab 0 + 1184#64) .full (capR.drop 16)) ∗
     (ptsTo (ab 0 + 1200#64) .full (s.take 15) ∗ ptsTo (ab 0 + 1215#64) .full ((s.drop 15).take 16)) ∗
     ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 0x40#64) 32 ∗
     ptsToUninit (ab 0 + 0x160#64) 32 ∗ ptsToUninit (ab 0 + 0x180#64) 208 ∗
     ptsToUninit (ab 0 + 0x290#64) 208 ∗ ptsToUninit (ab 0 + 0x3a0#64) 176 ∗
     ptsToUninit (ab 0 + 0x4cf#64) 1) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hdem_stack) (Entails.trans (AtomSep.bupd_frame_r _ _)
    (AtomSep.bupd_mono ?_))
  refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
    (ptsTo bufPtr .full (capR.take 16) ∗ ptsTo (bufPtr + 16#64) .full (capR.drop 16) ∗
     ptsTo (bufPtr + 32#64) .full (s.take 15) ∗
     ptsTo (bufPtr + 47#64) .full ((s.drop 15).take 16) ∗
     ptsTo (bufPtr + 63#64) .full [((s.getD 31 0#8 &&& 0x7f#8) ||| ((xeddsaCapA sk).getD 31 0#8 &&& 0x80#8))]) ∗ _) ?_
  rw [hsig_merge]
  have hsig_len : (realXeddsaSignVec sk.bytes msg ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩).toList.length = 64 :=
    List.Vector.toList_length _
  have hbox :
      (ptsTo (x0 + 8#64) .full (leBytes64 bufPtr) ∗
       ptsTo (x0 + 16#64) .full (leBytes64 64#64) ∗
       ptsTo bufPtr .full (realXeddsaSignVec sk.bytes msg ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩).toList ∗
       MallocngBlock γ bufPtr 64) ⊢
      RustBoxSliceOwn (MallocngBlock γ) (x0 + 8#64) .full
        (realXeddsaSignVec sk.bytes msg ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩).toList := by
    unfold RustBoxSliceOwn ptsToU64
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    rw [hsig_len, show (x0 + 8#64) + 8#64 = x0 + 16#64 by bv_omega]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
    exact pure_sepConj_intro_left ⟨by bv_omega, by decide, hbuf_ne, hbuf_bnd⟩ Entails.rfl
  refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
    (ptsTo (x0 + 8#64) .full (leBytes64 bufPtr) ∗
     ptsTo (x0 + 16#64) .full (leBytes64 64#64) ∗
     ptsTo bufPtr .full (realXeddsaSignVec sk.bytes msg ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩).toList ∗
     MallocngBlock γ bufPtr 64) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hbox) ?_
  unfold PrivateKeyAt ptsToU64
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo x1 dqSk sk.bytes.toList ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hsk_bnd Entails.rfl)) ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0) 1232 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hab_bnd Entails.rfl)) ?_
  sep_cancel

/-- Block 12: finalizes Hash 2 → `h`, computes `s = h·a + r`, allocates 64B `Vec`, and enters B13. -/
private theorem xeddsa_block12_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {γ : GName} {gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat}
    {dqSk dqMsg dqTape : Dfrac} {x0 x1 x2 nextPtr : BitVec 64}
    {sk : PrivateKey} {msg tape : List (BitVec 8)} {ptA : Ed51Point}
    {ab : ProofLib.V4.AllocaId → BitVec 64}
    (hab_bnd : (ab 0).toNat + 1232 ≤ 2 ^ 64)
    (hout_bnd : x0.toNat + 24 ≤ 2 ^ 64)
    (hsk_bnd : x1.toNat + 32 ≤ 2 ^ 64)
    (hmsg_bit : 8 * (128 + msg.length) < 2 ^ 64)
    {rem2 : List (BitVec 8)} {st2 : List.Vector (BitVec 64) 8} {bl2 : Nat}
    (hbl2 : bl2 = (encodeEd (edSmul (leBytesToNat (xeddsaNonceR sk msg tape)) edBasepoint) ++
        xeddsaCapA sk ++ msg).length / 128)
    (hst2 : st2 = (chunks128 bl2 ((encodeEd (edSmul (leBytesToNat (xeddsaNonceR sk msg tape)) edBasepoint) ++
        xeddsaCapA sk ++ msg).take (128 * bl2))).foldl sha512CompressState sha512IV)
    (hrem2 : rem2 = (encodeEd (edSmul (leBytesToNat (xeddsaNonceR sk msg tape)) edBasepoint) ++
        xeddsaCapA sk ++ msg).drop (128 * bl2)) :
    (Sha512HasherAt (ab 0 + 0x290#64) rem2 st2 bl2 ∗
     ptsTo (ab 0 + 0x250#64) .full (xeddsaNonceR sk msg tape) ∗
     ptsTo (ab 0 + 0x270#64) .full (encodeEd (edSmul (leBytesToNat (xeddsaNonceR sk msg tape)) edBasepoint)) ∗
     ptsToUninit (ab 0) 64 ∗
     ptsToUninit (ab 0 + 0x160#64) 32 ∗
     ptsToUninit (ab 0 + 0x180#64) 208 ∗
     ptsToUninit (ab 0 + 0x360#64) 32 ∗
     ptsToUninit (ab 0 + 0x380#64) 208 ∗
     ptsToUninit (ab 0 + 0x450#64) 128 ∗
     ptsTo x2 dqMsg msg ∗
     Sha512HwStorageInv pl ∗
     ptsTo (ab 0 + 0x40#64) .full (clampScalarBytes sk.bytes.toList) ∗
     ptsTo (ab 0 + 0x60#64) .full (coinsDraw tape 64).1 ∗
     ptsTo (ab 0 + 0xa0#64) .full (xeddsaScalarA sk) ∗
     ptsTo (ab 0 + 0xc0#64) .full (ed51Bytes ptA) ∗
     ptsTo nextPtr dqTape (tape.take (min tape.length 64)) ∗
     CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 64)) (tape.drop (min tape.length 64)) ∗
     ptsTo x1 dqSk sk.bytes.toList ∗
     ptsToUninit x0 24 ∗
     DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
       (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64)) ⊢
    wpBlockTerm
      (progArch arm64V4Arch .erased xeddsaProg
        (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) {} (fun o _ => onExit o))
      .erased (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) {}
      cliKeygenXeddsaSign_l2 ab
      (xeddsaBlockPost γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
        dqSk dqMsg dqTape x0 x1 x2 nextPtr sk msg tape ab)
      (xeddsaBlockPost γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
        dqSk dqMsg dqTape x0 x1 x2 nextPtr sk msg tape ab)
      (fun o _ => onExit o) 12
      [Val.int .w64 x0,
       Val.int .w64 (BitVec.zeroExtend 64 ((xeddsaCapA sk).getD 31 0#8)),
       Val.int .w64 (ab 0 + 1232#64),
       Val.int .w64 (ab 0 + 1104#64)] := by
  set a := xeddsaScalarA sk
  set r := xeddsaNonceR sk msg tape
  set capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
  set full2 := capR ++ xeddsaCapA sk ++ msg
  set h := natToLeBytes 32 (leBytesToNat (sha512DigestBytes full2) % edOrderL)
  set ha := natToLeBytes 32 ((leBytesToNat h * leBytesToNat a) % edOrderL)
  set s := natToLeBytes 32 ((leBytesToNat ha + leBytesToNat r) % edOrderL)
  have ha_len : a.length = 32 := xeddsaScalarA_length sk
  have hr_len : r.length = 32 := xeddsaNonceR_length sk msg tape
  have hcapR_len : capR.length = 32 := encodeEd_len _
  have hh_len : h.length = 32 := by unfold h; simp [natToLeBytes]
  have hha_len : ha.length = 32 := by unfold ha; simp [natToLeBytes]
  have hs_len : s.length = 32 := by unfold s; simp [natToLeBytes]
  have hcl_len : (clampScalarBytes sk.bytes.toList).length = 32 :=
    (clampScalarBytes_props sk.bytes.toList_length).1
  have hz_len : (coinsDraw tape 64).1.length = 64 := coinsDraw_fst_length tape 64
  have hst2_len : (sha512StateBytes st2).length = 64 := by
    rcases st2 with ⟨l, hl⟩
    rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try (exfalso; simp at hl; done)
    simp [sha512StateBytes]
  have hh_eq : scalarFromSha512State st2 rem2 bl2 = h := by
    rw [hst2, hrem2, hbl2]
    exact scalarFromSha512State_stream_eq full2
  -- Unpack Sha512HasherAt at ab 0 + 0x290
  unfold Sha512HasherAt ptsToU8 ptsToU64
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(ab 0 + 0x290#64).toNat + 208 ≤ 2 ^ 64 ∧ rem2.length < 128 ∧ bl2 < 2 ^ 118⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨_, hrem2_lt, hbl2_lt⟩ => ?_
  -- Hide untouched items behind F_b12a during Hasher 2 copy + from_hash
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit (ab 0 + 0x290#64 + BitVec.ofNat 64 rem2.length) (127 - rem2.length) ∗
    ptsTo (ab 0 + 0x290#64) .full rem2 ∗
    ptsTo (ab 0 + 0x290#64 + 127#64) .full [BitVec.ofNat 8 rem2.length] ∗
    ptsTo (ab 0 + 0x290#64 + 128#64) .full (sha512StateBytes st2) ∗
    ptsTo (ab 0 + 0x290#64 + 192#64) .full (leBytes64 (BitVec.ofNat 64 bl2)) ∗
    ptsTo (ab 0 + 0x290#64 + 200#64) .full (leBytes64 (BitVec.ofNat 64 (bl2 / 2 ^ 64))) ∗
    ptsToUninit (ab 0 + 0x360#64) 32 ∗
    ptsToUninit (ab 0 + 0x380#64) 208 ∗
    Sha512HwStorageInv pl ∗
    (ptsTo (ab 0 + 0x250#64) .full r ∗ ptsTo (ab 0 + 0x270#64) .full capR ∗
     ptsTo (ab 0 + 0xa0#64) .full a ∗ ptsToUninit (ab 0 + 0x450#64) 128 ∗
     ptsTo (ab 0 + 0x40#64) .full (clampScalarBytes sk.bytes.toList) ∗
     ptsTo (ab 0 + 0x60#64) .full (coinsDraw tape 64).1 ∗
     ptsTo (ab 0 + 0xc0#64) .full (ed51Bytes ptA) ∗
     ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 0x160#64) 32 ∗
     ptsToUninit (ab 0 + 0x180#64) 208 ∗
     ptsTo nextPtr dqTape (tape.take (min tape.length 64)) ∗
     CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 64)) (tape.drop (min tape.length 64)) ∗
     ptsTo x1 dqSk sk.bytes.toList ∗ ptsTo x2 dqMsg msg ∗ ptsToUninit x0 24 ∗
     DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
       (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64))) ?_
  generalize hF_b12a :
    (ptsTo (ab 0 + 0x250#64) .full r ∗ ptsTo (ab 0 + 0x270#64) .full capR ∗
     ptsTo (ab 0 + 0xa0#64) .full a ∗ ptsToUninit (ab 0 + 0x450#64) 128 ∗
     ptsTo (ab 0 + 0x40#64) .full (clampScalarBytes sk.bytes.toList) ∗
     ptsTo (ab 0 + 0x60#64) .full (coinsDraw tape 64).1 ∗
     ptsTo (ab 0 + 0xc0#64) .full (ed51Bytes ptA) ∗
     ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 0x160#64) 32 ∗
     ptsToUninit (ab 0 + 0x180#64) 208 ∗
     ptsTo nextPtr dqTape (tape.take (min tape.length 64)) ∗
     CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 64)) (tape.drop (min tape.length 64)) ∗
     ptsTo x1 dqSk sk.bytes.toList ∗ ptsTo x2 dqMsg msg ∗ ptsToUninit x0 24 ∗
     DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
       (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64)) = F_b12a
  prog_enter
  prog_steps_block
  -- Materialize pad2 in Hasher 2, copy 13×16B from 0x290..0x360 -> 0x380..0x450
  refine entails_materialize_uninit
    (hE := ProofLib.Arm64.V5.instElimUninitArm64ProgWpOpsLoad _ _ _ _ _ _ _ _ _ _)
    (ab 0 + 0x290#64 + BitVec.ofNat 64 rem2.length) (127 - rem2.length)
    (by sep_cancel; exact Entails.rfl) fun pad2 hpad2 => ?_
  set buf2 := rem2 ++ pad2 ++ [BitVec.ofNat 8 rem2.length]
  have hbuf2_len : buf2.length = 128 := by simp [buf2, hpad2]; omega
  set bl2Bs := leBytes64 (BitVec.ofNat 64 bl2) ++ leBytes64 (BitVec.ofNat 64 (bl2 / 2 ^ 64))
  have hbl2Bs_len : bl2Bs.length = 16 := by simp [bl2Bs]
  have hbuf2_merge :
      (ptsTo (ab 0 + 0x290#64) .full rem2 ∗
       ptsTo (ab 0 + 0x290#64 + BitVec.ofNat 64 rem2.length) .full pad2 ∗
       ptsTo (ab 0 + 0x290#64 + 127#64) .full [BitVec.ofNat 8 rem2.length]) =
      ptsTo (ab 0 + 0x290#64) .full buf2 := by
    have h1 := (@ptsTo_append (ab 0 + 0x290#64) .full rem2 pad2 (by simp [hpad2]; omega)).symm
    have h127 : (rem2 ++ pad2).length = 127 := by simp [hpad2]; omega
    have h2 := (@ptsTo_append (ab 0 + 0x290#64) .full (rem2 ++ pad2) [BitVec.ofNat 8 rem2.length] (by simp [h127])).symm
    rw [h127] at h2; rw [← sepConj_assoc, h1, h2]
  have hbl2_merge :
      (ptsTo (ab 0 + 0x290#64 + 192#64) .full (leBytes64 (BitVec.ofNat 64 bl2)) ∗
       ptsTo (ab 0 + 0x290#64 + 200#64) .full (leBytes64 (BitVec.ofNat 64 (bl2 / 2 ^ 64)))) =
      ptsTo (ab 0 + 0x350#64) .full bl2Bs := by
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      ptsTo_u64_pair_to_16 (ab 0 + 0x350#64) (BitVec.ofNat 64 bl2) (BitVec.ofNat 64 (bl2 / 2 ^ 64))
  refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
    (ptsTo (ab 0 + 0x290#64) .full rem2 ∗
     ptsTo (ab 0 + 0x290#64 + BitVec.ofNat 64 rem2.length) .full pad2 ∗
     ptsTo (ab 0 + 0x290#64 + 127#64) .full [BitVec.ofNat 8 rem2.length]) ∗
    (ptsTo (ab 0 + 0x290#64 + 192#64) .full (leBytes64 (BitVec.ofNat 64 bl2)) ∗
     ptsTo (ab 0 + 0x290#64 + 200#64) .full (leBytes64 (BitVec.ofNat 64 (bl2 / 2 ^ 64)))) ∗ _) ?_
  rw [hbuf2_merge, hbl2_merge]
  rw [ptsTo_split_16x8 (ab 0 + 0x290#64) .full hbuf2_len]
  rw [ptsTo_split_16x4 (ab 0 + 0x290#64 + 128#64) .full hst2_len]
  rw [ptsToUninit_208_split16 (ab 0 + 0x380#64)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hb0 : (buf2.take 16).length = 16 := by simp [hbuf2_len]
  have hb1 : ((buf2.drop 16).take 16).length = 16 := by simp [hbuf2_len]
  have hb2 : ((buf2.drop 32).take 16).length = 16 := by simp [hbuf2_len]
  have hb3 : ((buf2.drop 48).take 16).length = 16 := by simp [hbuf2_len]
  have hb4 : ((buf2.drop 64).take 16).length = 16 := by simp [hbuf2_len]
  have hb5 : ((buf2.drop 80).take 16).length = 16 := by simp [hbuf2_len]
  have hb6 : ((buf2.drop 96).take 16).length = 16 := by simp [hbuf2_len]
  have hb7 : (buf2.drop 112).length = 16 := by simp [hbuf2_len]
  have hs0 : ((sha512StateBytes st2).take 16).length = 16 := by simp [hst2_len]
  have hs1 : (((sha512StateBytes st2).drop 16).take 16).length = 16 := by simp [hst2_len]
  have hs2 : (((sha512StateBytes st2).drop 32).take 16).length = 16 := by simp [hst2_len]
  have hs3 : ((sha512StateBytes st2).drop 48).length = 16 := by simp [hst2_len]
  prog_steps_block
  dsimp only [ProofLib.V4.MemW.bytes, ProofLib.V4.Val.encodeLE, Val.as128]
  simp only [List.drop_zero,
    List.take_of_length_le (by omega : (buf2.take 16).length ≤ 16),
    List.take_of_length_le (by omega : ((buf2.drop 16).take 16).length ≤ 16),
    List.take_of_length_le (by omega : ((buf2.drop 32).take 16).length ≤ 16),
    List.take_of_length_le (by omega : ((buf2.drop 48).take 16).length ≤ 16),
    List.take_of_length_le (by omega : ((buf2.drop 64).take 16).length ≤ 16),
    List.take_of_length_le (by omega : ((buf2.drop 80).take 16).length ≤ 16),
    List.take_of_length_le (by omega : ((buf2.drop 96).take 16).length ≤ 16),
    List.take_of_length_le (by omega : (buf2.drop 112).length ≤ 16),
    List.take_of_length_le (by omega : ((sha512StateBytes st2).take 16).length ≤ 16),
    List.take_of_length_le (by omega : (((sha512StateBytes st2).drop 16).take 16).length ≤ 16),
    List.take_of_length_le (by omega : (((sha512StateBytes st2).drop 32).take 16).length ≤ 16),
    List.take_of_length_le (by omega : ((sha512StateBytes st2).drop 48).length ≤ 16),
    List.take_of_length_le (by omega : bl2Bs.length ≤ 16)]
  rw [leBytes128_as128_decodeLE hb0, leBytes128_as128_decodeLE hb1,
      leBytes128_as128_decodeLE hb2, leBytes128_as128_decodeLE hb3,
      leBytes128_as128_decodeLE hb4, leBytes128_as128_decodeLE hb5,
      leBytes128_as128_decodeLE hb6, leBytes128_as128_decodeLE hb7,
      leBytes128_as128_decodeLE hs0, leBytes128_as128_decodeLE hs1,
      leBytes128_as128_decodeLE hs2, leBytes128_as128_decodeLE hs3,
      leBytes128_as128_decodeLE hbl2Bs_len]
  have hdem_src2 :
      (ptsTo (ab 0 + 656#64) .full (buf2.take 16) ∗
       ptsTo (ab 0 + 672#64) .full ((buf2.drop 16).take 16) ∗
       ptsTo (ab 0 + 688#64) .full ((buf2.drop 32).take 16) ∗
       ptsTo (ab 0 + 704#64) .full ((buf2.drop 48).take 16) ∗
       ptsTo (ab 0 + 720#64) .full ((buf2.drop 64).take 16) ∗
       ptsTo (ab 0 + 736#64) .full ((buf2.drop 80).take 16) ∗
       ptsTo (ab 0 + 752#64) .full ((buf2.drop 96).take 16) ∗
       ptsTo (ab 0 + 768#64) .full (buf2.drop 112) ∗
       ptsTo (ab 0 + 784#64) .full ((sha512StateBytes st2).take 16) ∗
       ptsTo (ab 0 + 800#64) .full (((sha512StateBytes st2).drop 16).take 16) ∗
       ptsTo (ab 0 + 816#64) .full (((sha512StateBytes st2).drop 32).take 16) ∗
       ptsTo (ab 0 + 832#64) .full ((sha512StateBytes st2).drop 48) ∗
       ptsTo (ab 0 + 848#64) .full bl2Bs) ⊢
      |==> ptsToUninit (ab 0 + 0x290#64) 208 := by
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      uninit_of_13x16 (ab 0 + 0x290#64) _ _ _ _ _ _ _ _ _ _ _ _ _
        hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hs0 hs1 hs2 hs3 hbl2Bs_len
  refine entails_bupd_here (hE := instElimBupdArm64WpOpsProgCall _ _ _ _ _ _ _ _ _ _ _)
    (by sep_cancel; exact Entails.rfl) hdem_src2 ?_
  have hdst2_buf :
      (ptsTo (ab 0 + 896#64) .full (buf2.take 16) ∗
       ptsTo (ab 0 + 912#64) .full ((buf2.drop 16).take 16) ∗
       ptsTo (ab 0 + 928#64) .full ((buf2.drop 32).take 16) ∗
       ptsTo (ab 0 + 944#64) .full ((buf2.drop 48).take 16) ∗
       ptsTo (ab 0 + 960#64) .full ((buf2.drop 64).take 16) ∗
       ptsTo (ab 0 + 976#64) .full ((buf2.drop 80).take 16) ∗
       ptsTo (ab 0 + 992#64) .full ((buf2.drop 96).take 16) ∗
       ptsTo (ab 0 + 1008#64) .full (buf2.drop 112)) =
      ptsTo (ab 0 + 0x380#64) .full buf2 := by
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      (ptsTo_split_16x8 (ab 0 + 0x380#64) .full hbuf2_len).symm
  have hdst2_st :
      (ptsTo (ab 0 + 1024#64) .full ((sha512StateBytes st2).take 16) ∗
       ptsTo (ab 0 + 1040#64) .full (((sha512StateBytes st2).drop 16).take 16) ∗
       ptsTo (ab 0 + 1056#64) .full (((sha512StateBytes st2).drop 32).take 16) ∗
       ptsTo (ab 0 + 1072#64) .full ((sha512StateBytes st2).drop 48)) =
      ptsTo (ab 0 + 0x380#64 + 128#64) .full (sha512StateBytes st2) := by
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      (ptsTo_split_16x4 (ab 0 + 0x380#64 + 128#64) .full hst2_len).symm
  refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
    (ptsTo (ab 0 + 896#64) .full (buf2.take 16) ∗
     ptsTo (ab 0 + 912#64) .full ((buf2.drop 16).take 16) ∗
     ptsTo (ab 0 + 928#64) .full ((buf2.drop 32).take 16) ∗
     ptsTo (ab 0 + 944#64) .full ((buf2.drop 48).take 16) ∗
     ptsTo (ab 0 + 960#64) .full ((buf2.drop 64).take 16) ∗
     ptsTo (ab 0 + 976#64) .full ((buf2.drop 80).take 16) ∗
     ptsTo (ab 0 + 992#64) .full ((buf2.drop 96).take 16) ∗
     ptsTo (ab 0 + 1008#64) .full (buf2.drop 112)) ∗
    (ptsTo (ab 0 + 1024#64) .full ((sha512StateBytes st2).take 16) ∗
     ptsTo (ab 0 + 1040#64) .full (((sha512StateBytes st2).drop 16).take 16) ∗
     ptsTo (ab 0 + 1056#64) .full (((sha512StateBytes st2).drop 32).take 16) ∗
     ptsTo (ab 0 + 1072#64) .full ((sha512StateBytes st2).drop 48)) ∗ _) ?_
  rw [hdst2_buf, hdst2_st]
  have hpack2 :
      (ptsTo (ab 0 + 0x380#64) .full buf2 ∗
       ptsTo (ab 0 + 0x380#64 + 128#64) .full (sha512StateBytes st2) ∗
       ptsTo (ab 0 + 1088#64) .full bl2Bs) ⊢
      |==> Sha512HasherAt (ab 0 + 0x380#64) rem2 st2 bl2 := by
    have hp := sha512Hasher_pack_from_buf (ab 0 + 0x380#64) rem2 pad2 st2 bl2
      (by bv_omega) hrem2_lt hbl2_lt hpad2
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, buf2, bl2Bs] using hp
  refine entails_bupd_here (hE := instElimBupdArm64WpOpsProgCall _ _ _ _ _ _ _ _ _ _ _)
    (by sep_cancel; exact Entails.rfl) hpack2 ?_
  -- Call Scalar::from_hash(ab 0 + 0x360, ab 0 + 0x380) -> h
  refine wpProgOps_call_ext_gpr0 (nArgs := 2)
    (preFn := fromHashPre pl (ab 0 + 0x360#64) (ab 0 + 0x380#64) rem2 st2 bl2)
    (postFn := fromHashPost pl (ab 0 + 0x360#64) (ab 0 + 0x380#64) rem2 st2 bl2)
    (xs := [ab 0 + 0x360#64, ab 0 + 0x380#64])
    rfl (xeddsaExt_calls_fromHash (ab 0 + 0x360#64) (ab 0 + 0x380#64) rem2 st2 bl2)
    rfl rfl
    (by
      dsimp only [fromHashPre]
      exact entails_pure_frame ⟨rfl, by bv_omega⟩ (by sep_cancel; exact Entails.rfl))
    ?_
  dsimp only [fromHashPost]
  rw [hh_eq]
  -- Unpack F_b12a; hide untouched items behind F_b12b during mul + add + sig prep + alloc
  rw [← hF_b12a]
  rw [ptsToUninit_128_b12_split (ab 0)]
  have hu208_32 : ptsToUninit (ab 0 + 0x380#64) 208 =
      (ptsToUninit (ab 0 + 0x380#64) 16 ∗ ptsToUninit (ab 0 + 0x390#64) 16 ∗
       ptsToUninit (ab 0 + 0x3a0#64) 176) := by
    have h1 := ptsToUninit_add (addr := ab 0 + 0x380#64) (m := 16) (n := 192) (by omega)
    have h2 := ptsToUninit_add (addr := ab 0 + 0x380#64 + 16#64) (m := 16) (n := 176) (by omega)
    rw [show (16 + 192 : Nat) = 208 from rfl] at h1
    rw [show (16 + 176 : Nat) = 192 from rfl] at h2
    rw [h1, h2]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [hu208_32]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (ab 0 + 0x360#64) .full h ∗
    ptsTo (ab 0 + 0xa0#64) .full a ∗
    ptsTo (ab 0 + 0x250#64) .full r ∗
    ptsTo (ab 0 + 0x270#64) .full capR ∗
    ptsToUninit (ab 0 + 0x380#64) 16 ∗ ptsToUninit (ab 0 + 0x390#64) 16 ∗
    ptsToUninit (ab 0 + 0x450#64) 32 ∗ ptsToUninit (ab 0 + 0x470#64) 32 ∗
    ptsToUninit (ab 0 + 0x490#64) 16 ∗ ptsToUninit (ab 0 + 0x4a0#64) 16 ∗
    ptsToUninit (ab 0 + 0x4b0#64) 16 ∗ ptsToUninit (ab 0 + 0x4c0#64) 15 ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64) ∗
    (ptsToUninit (ab 0 + 0x3a0#64) 176 ∗ ptsToUninit (ab 0 + 0x4cf#64) 1 ∗
     ptsTo (ab 0 + 0x40#64) .full (clampScalarBytes sk.bytes.toList) ∗
     ptsTo (ab 0 + 0x60#64) .full (coinsDraw tape 64).1 ∗
     ptsTo (ab 0 + 0xc0#64) .full (ed51Bytes ptA) ∗
     ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 0x160#64) 32 ∗
     ptsToUninit (ab 0 + 0x180#64) 208 ∗ ptsToUninit (ab 0 + 0x290#64) 208 ∗
     ptsTo nextPtr dqTape (tape.take (min tape.length 64)) ∗
     CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 64)) (tape.drop (min tape.length 64)) ∗
     ptsTo x1 dqSk sk.bytes.toList ∗ ptsTo x2 dqMsg msg ∗ ptsToUninit x0 24 ∗
     Sha512HwStorageInv pl)) ?_
  generalize hF_b12b :
    (ptsToUninit (ab 0 + 0x3a0#64) 176 ∗ ptsToUninit (ab 0 + 0x4cf#64) 1 ∗
     ptsTo (ab 0 + 0x40#64) .full (clampScalarBytes sk.bytes.toList) ∗
     ptsTo (ab 0 + 0x60#64) .full (coinsDraw tape 64).1 ∗
     ptsTo (ab 0 + 0xc0#64) .full (ed51Bytes ptA) ∗
     ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 0x160#64) 32 ∗
     ptsToUninit (ab 0 + 0x180#64) 208 ∗ ptsToUninit (ab 0 + 0x290#64) 208 ∗
     ptsTo nextPtr dqTape (tape.take (min tape.length 64)) ∗
     CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 64)) (tape.drop (min tape.length 64)) ∗
     ptsTo x1 dqSk sk.bytes.toList ∗ ptsTo x2 dqMsg msg ∗ ptsToUninit x0 24 ∗
     Sha512HwStorageInv pl) = F_b12b
  -- Copy a (0xa0..0xc0) -> 0x380..0x3a0, then call Scalar::mul(0x360, 0x380, sret := 0x470)
  rw [ptsTo_split_16x2 (ab 0 + 0xa0#64) .full ha_len]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have ha0 : (a.take 16).length = 16 := by simp [ha_len]
  have ha1 : (a.drop 16).length = 16 := by simp [ha_len]
  prog_steps_block
  dsimp only [ProofLib.V4.MemW.bytes, ProofLib.V4.Val.encodeLE, Val.as128]
  simp only [List.drop_zero,
    List.take_of_length_le (by omega : (a.take 16).length ≤ 16),
    List.take_of_length_le (by omega : (a.drop 16).length ≤ 16)]
  rw [leBytes128_as128_decodeLE ha0, leBytes128_as128_decodeLE ha1]
  have ha_copy_merge :
      (ptsTo (ab 0 + 896#64) .full (a.take 16) ∗ ptsTo (ab 0 + 912#64) .full (a.drop 16)) =
      ptsTo (ab 0 + 0x380#64) .full a := by
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      (ptsTo_split_16x2 (ab 0 + 0x380#64) .full ha_len).symm
  refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
    (ptsTo (ab 0 + 896#64) .full (a.take 16) ∗ ptsTo (ab 0 + 912#64) .full (a.drop 16)) ∗ _) ?_
  rw [ha_copy_merge]
  refine wpProgOps_call_ext_sret (nArgs := 2)
    (preFn := scalarMulPre (ab 0 + 0x360#64) (ab 0 + 0x380#64) (ab 0 + 0x470#64) .full .full h a)
    (postFn := scalarMulPost (ab 0 + 0x360#64) (ab 0 + 0x380#64) (ab 0 + 0x470#64) .full .full h a)
    (sretPtr := ab 0 + 0x470#64) (xs := [ab 0 + 0x360#64, ab 0 + 0x380#64])
    rfl (xeddsaExt_calls_scalarMul (ab 0 + 0x360#64) (ab 0 + 0x380#64) (ab 0 + 0x470#64) .full .full h a)
    rfl rfl
    (by
      dsimp only [scalarMulPre]
      exact entails_pure_frame
        ⟨rfl, rfl, hh_len, ha_len, natToLeBytes_mod_edOrderL_lt _, leBytesToNat_xeddsaScalarA_lt sk,
         by bv_omega, by bv_omega, by bv_omega⟩
        (by sep_cancel; exact Entails.rfl))
    ?_
  dsimp only [scalarMulPost]
  change ((ptsTo (ab 0 + 0x360#64) .full h ∗ ptsTo (ab 0 + 0x380#64) .full a ∗
    ptsTo (ab 0 + 0x470#64) .full ha) ∗ _) ⊢ _
  -- Copy r (0x250..0x270) -> 0x380..0x3a0 (overwriting a-copy), then call Scalar::add(0x470, 0x380, sret := 0x450)
  rw [ptsTo_split_16x2 (ab 0 + 0x250#64) .full hr_len,
      ptsTo_split_16x2 (ab 0 + 0x380#64) .full ha_len]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hr0 : (r.take 16).length = 16 := by simp [hr_len]
  have hr1 : (r.drop 16).length = 16 := by simp [hr_len]
  prog_steps_block
  dsimp only [ProofLib.V4.MemW.bytes, ProofLib.V4.Val.encodeLE, Val.as128]
  simp only [List.drop_zero,
    List.take_of_length_le (by omega : (r.take 16).length ≤ 16),
    List.take_of_length_le (by omega : (r.drop 16).length ≤ 16)]
  rw [leBytes128_as128_decodeLE hr0, leBytes128_as128_decodeLE hr1]
  have hr_copy_merge :
      (ptsTo (ab 0 + 896#64) .full (r.take 16) ∗ ptsTo (ab 0 + 912#64) .full (r.drop 16)) =
      ptsTo (ab 0 + 0x380#64) .full r := by
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      (ptsTo_split_16x2 (ab 0 + 0x380#64) .full hr_len).symm
  refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
    (ptsTo (ab 0 + 896#64) .full (r.take 16) ∗ ptsTo (ab 0 + 912#64) .full (r.drop 16)) ∗ _) ?_
  rw [hr_copy_merge]
  refine wpProgOps_call_ext_sret (nArgs := 2)
    (preFn := scalarAddPre (ab 0 + 0x470#64) (ab 0 + 0x380#64) (ab 0 + 0x450#64) .full .full ha r)
    (postFn := scalarAddPost (ab 0 + 0x470#64) (ab 0 + 0x380#64) (ab 0 + 0x450#64) .full .full ha r)
    (sretPtr := ab 0 + 0x450#64) (xs := [ab 0 + 0x470#64, ab 0 + 0x380#64])
    rfl (xeddsaExt_calls_scalarAdd (ab 0 + 0x470#64) (ab 0 + 0x380#64) (ab 0 + 0x450#64) .full .full ha r)
    rfl rfl
    (by
      dsimp only [scalarAddPre]
      exact entails_pure_frame
        ⟨rfl, rfl, hha_len, hr_len, natToLeBytes_mod_edOrderL_lt _, leBytesToNat_xeddsaNonceR_lt sk msg tape,
         by bv_omega, by bv_omega, by bv_omega⟩
        (by sep_cancel; exact Entails.rfl))
    ?_
  dsimp only [scalarAddPost]
  change ((ptsTo (ab 0 + 0x470#64) .full ha ∗ ptsTo (ab 0 + 0x380#64) .full r ∗
    ptsTo (ab 0 + 0x450#64) .full s) ∗ _) ⊢ _
  -- Copy capR (0x270..0x290) -> 0x490..0x4b0, s[0..16] -> 0x4b0, s[31] -> w20, s[15..31] -> 0x4bf
  rw [ptsTo_split_16x2 (ab 0 + 0x270#64) .full hcapR_len]
  have hcapR0 : (capR.take 16).length = 16 := by simp [hcapR_len]
  have hcapR1 : (capR.drop 16).length = 16 := by simp [hcapR_len]
  -- Split s into [0..16) + [16..31) + [31] for ldur q2 [0x450] and ldurb w20 [0x46f], then re-split at 15 for [0x45f]
  have hs_split1 : ptsTo (ab 0 + 0x450#64) .full s =
      (ptsTo (ab 0 + 1104#64) .full (s.take 16) ∗
       ptsTo (ab 0 + 1120#64) .full ((s.drop 16).take 15) ∗
       ptsTo (ab 0 + 1135#64) .full [s.getD 31 0#8]) := by
    rw [ptsTo_split_n (ab 0 + 0x450#64) .full s 16 (by omega) (by omega),
        ptsTo_split_n (ab 0 + 0x450#64 + 16#64) .full (s.drop 16) 15 (by simp [hs_len]) (by simp [hs_len]),
        List.drop_drop, show (16 + 15 : Nat) = 31 from rfl, list_drop31_eq_singleton hs_len]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hs0_len : (s.take 16).length = 16 := by simp [hs_len]
  rw [hs_split1]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  prog_steps_block
  -- Merge s back and split at 15 for ldur q0, [x22, #0xf] (ab 0 + 1119), and demote overlap at ab 0 + 1215
  dsimp only [ProofLib.V4.MemW.bytes, ProofLib.V4.Val.encodeLE, Val.as128]
  simp only [List.drop_zero,
    List.take_of_length_le (by omega : (capR.take 16).length ≤ 16),
    List.take_of_length_le (by omega : (capR.drop 16).length ≤ 16),
    List.take_of_length_le (by omega : (s.take 16).length ≤ 16)]
  rw [leBytes128_as128_decodeLE hcapR0, leBytes128_as128_decodeLE hcapR1,
      leBytes128_as128_decodeLE hs0_len]
  have hs_split2 : ptsTo (ab 0 + 0x450#64) .full s =
      (ptsTo (ab 0 + 1104#64) .full (s.take 15) ∗
       ptsTo (ab 0 + 1119#64) .full ((s.drop 15).take 16) ∗
       ptsTo (ab 0 + 1135#64) .full [s.getD 31 0#8]) := by
    rw [ptsTo_split_n (ab 0 + 0x450#64) .full s 15 (by omega) (by omega),
        ptsTo_split_n (ab 0 + 0x450#64 + 15#64) .full (s.drop 15) 16 (by simp [hs_len]) (by simp [hs_len]),
        List.drop_drop, show (15 + 16 : Nat) = 31 from rfl, list_drop31_eq_singleton hs_len]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
    (ptsTo (ab 0 + 1104#64) .full (s.take 16) ∗
     ptsTo (ab 0 + 1120#64) .full ((s.drop 16).take 15) ∗
     ptsTo (ab 0 + 1135#64) .full [s.getD 31 0#8]) ∗ _) ?_
  rw [← hs_split1, hs_split2]
  have hs15_len : ((s.drop 15).take 16).length = 16 := by simp [hs_len]
  prog_steps_block
  have hdem_1215 :
      (ptsTo (ab 0 + 1200#64) .full (s.take 16) ∗ ptsToUninit (ab 0 + 1216#64) 15) ⊢
      |==> (ptsTo (ab 0 + 1200#64) .full (s.take 15) ∗ ptsToUninit (ab 0 + 1215#64) 16) := by
    have h1 := ptsTo_demote_tail (ab 0 + 1200#64) (s.take 16) 15 15 (by simp [hs_len]) (by simp [hs_len])
    rw [hs0_len, List.take_take, show min 15 16 = 15 from rfl] at h1
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, Nat.reduceSub] using h1
  refine entails_bupd_here (hE := instElimBupdArm64WpOpsStore _ _ _ _ _ _ _ _ _ _ _)
    (by sep_cancel; exact Entails.rfl) hdem_1215 ?_
  prog_steps_block
  dsimp only [ProofLib.V4.MemW.bytes, ProofLib.V4.Val.encodeLE, Val.as128]
  simp only [List.drop_zero,
    List.take_of_length_le (by omega : ((s.drop 15).take 16).length ≤ 16)]
  rw [leBytes128_as128_decodeLE hs15_len]
  -- Call rust_no_alloc_shim()
  refine wpProgOps_call_ext_gpr0 (nArgs := 0)
    (preFn := noAllocPre) (postFn := noAllocPost) (xs := [])
    rfl xeddsaExt_calls_noAlloc rfl rfl
    (by dsimp only [noAllocPre]; exact Entails.trans (by sep_perm) Entails.rfl)
    ?_
  dsimp only [noAllocPost]
  prog_steps_block
  -- Call rust_alloc(64, 1) -> bufPtr ≠ 0
  refine wpProgOps_call_ext_gpr1 (nArgs := 2)
    (preFn := rustAllocPre γ pl gid0 ma0 m0 paFloor saFloor 64
      (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64))
    (postFn := rustAllocPost γ pl gid0 ma0 m0 paFloor saFloor 64
      (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64))
    (xs := [64#64, 1#64])
    rfl xeddsaExt_calls_rustAlloc rfl rfl
    (by
      dsimp only [rustAllocPre]
      exact entails_pure_frame
        ⟨rfl, by decide, by decide, by decide, by decide, Nat.le_add_left _ _, Nat.le_add_left _ _⟩
        (by sep_cancel; exact Entails.rfl))
    ?_
  intro bufPtr
  dsimp only [rustAllocPost]
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧ bufPtr.toNat + 64 ≤ USER_VA_LIMIT ∧ bufPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hbuf_ne, _, _, hbuf_bnd⟩ => ?_
  prog_steps_block
  -- cbz bufPtr is FALSE since bufPtr ≠ 0 -> enters B13!
  have hbuf_beq : (bufPtr == 0#64) = false := beq_false_of_ne hbuf_ne
  simp only [hbuf_beq, Bool.false_eq_true, ↓reduceIte]
  rw [← hF_b12b]
  refine Entails.trans ?_ (xeddsa_block13_ok (onExit := onExit) (pl := pl) (γ := γ)
    (gid0 := gid0) (ma0 := ma0) (m0 := m0) (paFloor := paFloor) (saFloor := saFloor)
    (remPhys := remPhys) (remSlots6400 := remSlots6400)
    (dqSk := dqSk) (dqMsg := dqMsg) (dqTape := dqTape)
    (x0 := x0) (x1 := x1) (x2 := x2) (nextPtr := nextPtr) (bufPtr := bufPtr)
    (sk := sk) (msg := msg) (tape := tape) (ptA := ptA) (ab := ab)
    hab_bnd hout_bnd hsk_bnd hmsg_bit hbuf_ne hbuf_bnd)
  sep_cancel

/-- Blocks 2–6: Hasher 1 streaming path for `msg.length ≥ 64` (compresses `prefix || clSk || msg[0..64]`,
    optional bulk `compress512` in B3, copies `tail` in B4, appends 64B `Z` via B5 or B6, and jumps to B7). -/
private theorem xeddsa_block2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {γ : GName} {gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat}
    {dqSk dqMsg dqTape : Dfrac} {x0 x1 x2 nextPtr : BitVec 64}
    {sk : PrivateKey} {msg tape : List (BitVec 8)}
    {ab : ProofLib.V4.AllocaId → BitVec 64}
    (hab_bnd : (ab 0).toNat + 1232 ≤ 2 ^ 64)
    (hmsg_ge64 : 64 ≤ msg.length)
    (hmsg_lt : msg.length < 2 ^ 61)
    (hmsg_bnd : x2.toNat + msg.length ≤ 2 ^ 64)
    (F_rest : SepProp)
    (hB7 : ∀ (st1 : List.Vector (BitVec 64) 8) (rem1 : List (BitVec 8)) (bl1 : Nat),
      scalarFromSha512State st1 rem1 bl1 = xeddsaNonceR sk msg tape →
      (Sha512HasherAt (ab 0 + 0x180#64) rem1 st1 bl1 ∗
       ptsTo (ab 0 + 96#64) .full (coinsDraw tape 64).1 ∗
       ptsTo x2 dqMsg msg ∗
       Sha512HwStorageInv pl ∗ F_rest) ⊢
      wpBlockTerm
        (progArch arm64V4Arch .erased xeddsaProg
          (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) {} (fun o _ => onExit o))
        .erased (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) {}
        cliKeygenXeddsaSign_l2 ab
        (xeddsaBlockPost γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
          dqSk dqMsg dqTape x0 x1 x2 nextPtr sk msg tape ab)
        (xeddsaBlockPost γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
          dqSk dqMsg dqTape x0 x1 x2 nextPtr sk msg tape ab)
        (fun o _ => onExit o) 7
        [Val.int .w64 x0, Val.int .w64 (BitVec.ofNat 64 msg.length), Val.int .w64 x2,
         Val.int .w64 (BitVec.zeroExtend 64 ((xeddsaCapA sk).getD 31 0#8)),
         Val.int .w64 (pl.symAddr ed25519BasepointTableSym &&& 0xfffffffffffff000#64),
         Val.int .w64 (ab 0 + 1232#64)]) :
    (ptsTo (ab 0 + 384#64) .full (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList) ∗
     ptsToUninit (ab 0 + 448#64) 64 ∗
     ptsTo (ab 0 + 512#64) .full (sha512StateBytes sha512IV) ∗
     ptsTo (ab 0 + 576#64) .full (leBytes64 0#64) ∗
     ptsTo (ab 0 + 584#64) .full (leBytes64 0#64) ∗
     ptsTo (ab 0 + 96#64) .full (coinsDraw tape 64).1 ∗
     ptsTo x2 dqMsg msg ∗
     Sha512HwStorageInv pl ∗ F_rest) ⊢
    wpBlockTerm
      (progArch arm64V4Arch .erased xeddsaProg
        (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) {} (fun o _ => onExit o))
      .erased (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) {}
      cliKeygenXeddsaSign_l2 ab
      (xeddsaBlockPost γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
        dqSk dqMsg dqTape x0 x1 x2 nextPtr sk msg tape ab)
      (xeddsaBlockPost γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
        dqSk dqMsg dqTape x0 x1 x2 nextPtr sk msg tape ab)
      (fun o _ => onExit o) 2
      [Val.int .w64 x0, Val.int .w64 (BitVec.ofNat 64 msg.length), Val.int .w64 x2,
       Val.int .w64 (BitVec.zeroExtend 64 ((xeddsaCapA sk).getD 31 0#8)),
       Val.int .w64 (pl.symAddr ed25519BasepointTableSym &&& 0xfffffffffffff000#64),
       Val.int .w64 (ab 0 + 384#64), Val.int .w64 (ab 0 + 1232#64)] := by
  have hsk_len : sk.bytes.toList.length = 32 := sk.bytes.toList_length
  have hcl_len : (clampScalarBytes sk.bytes.toList).length = 32 := (clampScalarBytes_props hsk_len).1
  have hm64_len : (msg.take 64).length = 64 := by simp; omega
  have hm0 : ((msg.take 64).take 16).length = 16 := by simp [hm64_len]
  have hm1 : (((msg.take 64).drop 16).take 16).length = 16 := by simp [hm64_len]
  have hm2 : (((msg.take 64).drop 32).take 16).length = 16 := by simp [hm64_len]
  have hm3 : ((msg.take 64).drop 48).length = 16 := by simp [hm64_len]
  prog_enter
  -- Split msg into 4x16B (msg.take 64) + msg.drop 64, and uninit (ab 0 + 448) 64 into 4x16B
  rw [ptsTo_split_n x2 dqMsg msg 64 (by omega) (by omega),
      ptsTo_split_16x4 x2 dqMsg hm64_len]
  have hu64_4 : ptsToUninit (ab 0 + 448#64) 64 =
      (ptsToUninit (ab 0 + 448#64) 16 ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
       ptsToUninit (ab 0 + 480#64) 16 ∗ ptsToUninit (ab 0 + 496#64) 16) := by
    have h1 := ptsToUninit_add (addr := ab 0 + 448#64) (m := 16) (n := 48) (by omega)
    have h2 := ptsToUninit_add (addr := ab 0 + 448#64 + 16#64) (m := 16) (n := 32) (by omega)
    have h3 := ptsToUninit_add (addr := ab 0 + 448#64 + 16#64 + 16#64) (m := 16) (n := 16) (by omega)
    rw [show (16 + 48 : Nat) = 64 from rfl] at h1
    rw [show (16 + 32 : Nat) = 48 from rfl] at h2
    rw [show (16 + 16 : Nat) = 32 from rfl] at h3
    rw [h1, h2, h3]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [hu64_4]
  prog_steps_block
  dsimp only [ProofLib.V4.MemW.bytes, ProofLib.V4.Val.encodeLE, Val.as64, Val.as128]
  simp only [List.drop_zero,
    List.take_of_length_le (by omega : ((msg.take 64).take 16).length ≤ 16),
    List.take_of_length_le (by omega : (((msg.take 64).drop 16).take 16).length ≤ 16),
    List.take_of_length_le (by omega : (((msg.take 64).drop 32).take 16).length ≤ 16),
    List.take_of_length_le (by omega : ((msg.take 64).drop 48).length ≤ 16)]
  rw [leBytes128_as128_decodeLE hm0, leBytes128_as128_decodeLE hm1,
      leBytes128_as128_decodeLE hm2, leBytes128_as128_decodeLE hm3]
  have hm64_copy_merge :
      (ptsTo (ab 0 + 448#64) .full ((msg.take 64).take 16) ∗
       ptsTo (ab 0 + 464#64) .full (((msg.take 64).drop 16).take 16) ∗
       ptsTo (ab 0 + 480#64) .full (((msg.take 64).drop 32).take 16) ∗
       ptsTo (ab 0 + 496#64) .full ((msg.take 64).drop 48)) =
      ptsTo (ab 0 + 448#64) .full (msg.take 64) := by
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      (ptsTo_split_16x4 (ab 0 + 448#64) .full hm64_len).symm
  have hblk1_merge :
      (ptsTo (ab 0 + 384#64) .full (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList) ∗
       ptsTo (ab 0 + 448#64) .full (msg.take 64)) =
      ptsTo (ab 0 + 384#64) .full (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg.take 64) := by
    have h := (@ptsTo_append (ab 0 + 384#64) .full
      (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList) (msg.take 64)
      (by simp [xeddsaPrefixBytes_length, hcl_len, hm64_len])).symm
    rw [show (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList).length = 64 by
      simp [xeddsaPrefixBytes_length, hcl_len]] at h
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using h
  refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
    (ptsTo (ab 0 + 448#64) .full ((msg.take 64).take 16) ∗
     ptsTo (ab 0 + 464#64) .full (((msg.take 64).drop 16).take 16) ∗
     ptsTo (ab 0 + 480#64) .full (((msg.take 64).drop 32).take 16) ∗
     ptsTo (ab 0 + 496#64) .full ((msg.take 64).drop 48)) ∗ _) ?_
  rw [hm64_copy_merge]
  refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
    (ptsTo (ab 0 + 384#64) .full (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList) ∗
     ptsTo (ab 0 + 448#64) .full (msg.take 64)) ∗ _) ?_
  rw [hblk1_merge]
  -- Call compress512(ab 0 + 512, ab 0 + 384, 1)
  refine wpProgOps_call_ext_gpr0 (nArgs := 3)
    (preFn := compress512Pre pl (ab 0 + 512#64) (ab 0 + 384#64) .full sha512IV
      (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg.take 64) 1)
    (postFn := compress512Post pl (ab 0 + 512#64) (ab 0 + 384#64) .full sha512IV
      (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg.take 64))
    (xs := [ab 0 + 512#64, ab 0 + 384#64, 1#64])
    rfl (xeddsaExt_calls_compress512 (ab 0 + 512#64) (ab 0 + 384#64) .full sha512IV
      (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg.take 64) 1)
    rfl rfl
    (by
      dsimp only [compress512Pre, sha512StateAt]
      exact entails_pure_frame ⟨rfl, by simp [xeddsaPrefixBytes_length, hcl_len, hm64_len]⟩
        (by sep_cancel; exact Entails.rfl))
    ?_
  dsimp only [compress512Post, sha512StateAt]
  set st1_1 := sha512CompressState sha512IV
    (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg.take 64)
  have hblk1_len : (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg.take 64).length = 128 := by
    simp [xeddsaPrefixBytes_length, hcl_len, hm64_len]
  have hfold1_1 :
      (CryptoVerification.E2E.chunks128
        (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg.take 64)).foldl
        sha512CompressState sha512IV = st1_1 := by
    rw [chunks128_spec_eq (n := 1) (by omega)]
    unfold chunks128
    simp only [st1_1, List.range_succ, List.range_zero, List.map_nil,
      List.map_cons, List.nil_append, List.foldl_cons, List.foldl_nil, Nat.mul_zero, List.drop_zero]
    rw [List.take_of_length_le (Nat.le_of_eq hblk1_len)]
  rw [hfold1_1]
  have hdem_blk1 :
      ptsTo (ab 0 + 384#64) .full
        (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg.take 64) ⊢
      |==> (ptsToUninit (ab 0 + 384#64) 127 ∗ ptsToUninit (ab 0 + 511#64) 1) := by
    have h1 := uninit_of_full_len (ab 0 + 384#64) _ 128 hblk1_len
    refine Entails.trans h1 (AtomSep.bupd_mono ?_)
    have u1 := ptsToUninit_add (addr := ab 0 + 384#64) (m := 127) (n := 1) (by omega)
    rw [show (127 + 1 : Nat) = 128 from rfl] at u1
    have h511 : ab 0 + 384#64 + 127#64 = ab 0 + 511#64 := by bv_omega
    rw [h511] at u1
    rw [u1]; exact Entails.rfl
  prog_steps_block
  refine entails_bupd_here (hE := instElimBupdArm64WpOpsStore _ _ _ _ _ _ _ _ _ _ _)
    (by sep_cancel; exact Entails.rfl) hdem_blk1 ?_
  prog_steps_block
  set nb := (msg.length - 64) / 128
  set tailLen := (msg.length - 64) % 128
  set z := (coinsDraw tape 64).1
  have hz_len : z.length = 64 := coinsDraw_fst_length tape 64
  have hsub64 : BitVec.ofNat 64 msg.length - 64#64 = BitVec.ofNat 64 (msg.length - 64) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hlsr7 : (BitVec.ofNat 64 (msg.length - 64)) >>> (7 : Nat) = BitVec.ofNat 64 nb :=
    bv64_lsr7 (msg.length - 64) (by omega)
  have hand_hi : (BitVec.ofNat 64 (msg.length - 64) &&& 0x7fffffffffffff80#64) =
      BitVec.ofNat 64 (128 * nb) :=
    bv64_and_hi7 (msg.length - 64) (by omega)
  have hand_lo : (BitVec.ofNat 64 (msg.length - 64) &&& 127#64) = BitVec.ofNat 64 tailLen :=
    bv64_and_127 (msg.length - 64) (by omega)
  rw [ptsTo_split_n (x2 + 64#64) dqMsg (msg.drop 64) (128 * nb) (by simp; omega) (by simp; omega)]
  have hstream1 := sha512Stream0_ge64_eq xeddsaPrefixBytes_length hcl_len hmsg_ge64 sha512IV
  dsimp only at hstream1
  rcases hstream1 with ⟨hbl1_eq, hst1_eq, hrem1_eq⟩
  have hB4_common :
      ∀ (st1_cur : List.Vector (BitVec 64) 8) (bl1_cur : Nat),
      st1_cur = (chunks128 nb ((msg.drop 64).take (128 * nb))).foldl sha512CompressState st1_1 →
      bl1_cur = 1 + nb →
      (ptsToUninit (ab 0 + 384#64) 127 ∗
       ptsTo (ab 0 + 511#64) .full [0#8] ∗
       ptsTo (ab 0 + 512#64) .full (sha512StateBytes st1_cur) ∗
       ptsTo (ab 0 + 576#64) .full (leBytes64 (BitVec.ofNat 64 bl1_cur)) ∗
       ptsTo (ab 0 + 584#64) .full (leBytes64 0#64) ∗
       ptsTo (ab 0 + 96#64) .full z ∗
       ptsTo x2 dqMsg ((msg.take 64).take 16) ∗
       ptsTo (x2 + 16#64) dqMsg (((msg.take 64).drop 16).take 16) ∗
       ptsTo (x2 + 32#64) dqMsg (((msg.take 64).drop 32).take 16) ∗
       ptsTo (x2 + 48#64) dqMsg ((msg.take 64).drop 48) ∗
       ptsTo (x2 + 64#64) dqMsg ((msg.drop 64).take (128 * nb)) ∗
       ptsTo (x2 + 64#64 + BitVec.ofNat 64 (128 * nb)) dqMsg ((msg.drop 64).drop (128 * nb)) ∗
       Sha512HwStorageInv pl ∗ F_rest) ⊢
      wpBlockTerm
        (progArch arm64V4Arch .erased xeddsaProg
          (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) {} (fun o _ => onExit o))
        .erased (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) {}
        cliKeygenXeddsaSign_l2 ab
        (xeddsaBlockPost γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
          dqSk dqMsg dqTape x0 x1 x2 nextPtr sk msg tape ab)
        (xeddsaBlockPost γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
          dqSk dqMsg dqTape x0 x1 x2 nextPtr sk msg tape ab)
        (fun o _ => onExit o) 4
        [Val.int .w64 x0, Val.int .w64 (BitVec.ofNat 64 msg.length),
         Val.int .w64 x2, Val.int .w64 (BitVec.zeroExtend 64 ((xeddsaCapA sk).getD 31 0#8)),
         Val.int .w64 (pl.symAddr ed25519BasepointTableSym &&& 0xfffffffffffff000#64),
         Val.int .w64 (ab 0 + 384#64), Val.int .w64 (ab 0 + 1232#64),
         Val.int .w64 (BitVec.ofNat 64 tailLen),
         Val.int .w64 (x2 + 64#64),
         Val.int .w64 (BitVec.ofNat 64 (128 * nb))] := by
    intro st1_cur bl1_cur hst1_cur hbl1_cur
    prog_enter
    prog_steps_block
    have hu127 : ptsToUninit (ab 0 + 384#64) 127 =
        (ptsToUninit (ab 0 + 384#64) tailLen ∗
         ptsToUninit (ab 0 + 384#64 + BitVec.ofNat 64 tailLen) (127 - tailLen)) := by
      have h := ptsToUninit_add (addr := ab 0 + 384#64) (m := tailLen) (n := 127 - tailLen) (by omega)
      rwa [show tailLen + (127 - tailLen) = 127 by omega] at h
    rw [hu127]
    -- Call memcpy(ab 0 + 384, x2 + 64 + 128*nb, tailLen)
    refine wpProgOps_call_ext_gpr1 (nArgs := 3)
      (preFn := memcpyPre dqMsg ((msg.drop 64).drop (128 * nb)))
      (postFn := memcpyPost dqMsg ((msg.drop 64).drop (128 * nb)))
      (xs := [ab 0 + 384#64, x2 + 64#64 + BitVec.ofNat 64 (128 * nb), BitVec.ofNat 64 tailLen])
      rfl (xeddsaExt_calls_memcpy dqMsg ((msg.drop 64).drop (128 * nb))) rfl rfl
      (by
        dsimp only [memcpyPre]
        have htl_tn : (BitVec.ofNat 64 tailLen).toNat = tailLen := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [htl_tn]
        exact entails_pure_frame ⟨by simp [tailLen, nb]; omega, by bv_omega, by bv_omega⟩
          (by sep_cancel; exact Entails.rfl))
      ?_
    intro _
    dsimp only [memcpyPost]
    -- Reassemble msg before branching into B6 vs B5
    have hmsg_remerge :
        (ptsTo x2 dqMsg ((msg.take 64).take 16) ∗
         ptsTo (x2 + 16#64) dqMsg (((msg.take 64).drop 16).take 16) ∗
         ptsTo (x2 + 32#64) dqMsg (((msg.take 64).drop 32).take 16) ∗
         ptsTo (x2 + 48#64) dqMsg ((msg.take 64).drop 48) ∗
         ptsTo (x2 + 64#64) dqMsg ((msg.drop 64).take (128 * nb)) ∗
         ptsTo (x2 + 64#64 + BitVec.ofNat 64 (128 * nb)) dqMsg ((msg.drop 64).drop (128 * nb))) =
        ptsTo x2 dqMsg msg := by
      have h1 := (ptsTo_split_16x4 x2 dqMsg hm64_len).symm
      have h2 := (ptsTo_split_n (x2 + 64#64) dqMsg (msg.drop 64) (128 * nb) (by simp; omega) (by simp; omega)).symm
      have h3 := (ptsTo_split_n x2 dqMsg msg 64 (by omega) (by omega)).symm
      calc
        _ = (ptsTo x2 dqMsg ((msg.take 64).take 16) ∗
             ptsTo (x2 + 16#64) dqMsg (((msg.take 64).drop 16).take 16) ∗
             ptsTo (x2 + 32#64) dqMsg (((msg.take 64).drop 32).take 16) ∗
             ptsTo (x2 + 48#64) dqMsg ((msg.take 64).drop 48)) ∗
            (ptsTo (x2 + 64#64) dqMsg ((msg.drop 64).take (128 * nb)) ∗
             ptsTo (x2 + 64#64 + BitVec.ofNat 64 (128 * nb)) dqMsg ((msg.drop 64).drop (128 * nb))) := by
          simp only [sepConj_assoc]
        _ = ptsTo x2 dqMsg (msg.take 64) ∗ ptsTo (x2 + 64#64) dqMsg (msg.drop 64) := by rw [h1, h2]
        _ = ptsTo x2 dqMsg msg := h3
    refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
      (ptsTo x2 dqMsg ((msg.take 64).take 16) ∗
       ptsTo (x2 + 16#64) dqMsg (((msg.take 64).drop 16).take 16) ∗
       ptsTo (x2 + 32#64) dqMsg (((msg.take 64).drop 32).take 16) ∗
       ptsTo (x2 + 48#64) dqMsg ((msg.take 64).drop 48) ∗
       ptsTo (x2 + 64#64) dqMsg ((msg.drop 64).take (128 * nb)) ∗
       ptsTo (x2 + 64#64 + BitVec.ofNat 64 (128 * nb)) dqMsg ((msg.drop 64).drop (128 * nb))) ∗ _) ?_
    rw [hmsg_remerge]
    have hpos_t : BitVec.truncate 8 (BitVec.ofNat 64 tailLen) = BitVec.ofNat 8 tailLen := by
      apply BitVec.eq_of_toNat_eq; simp
    dsimp only [ProofLib.V4.MemW.bytes, ProofLib.V4.Val.encodeLE, Val.asInt]
    simp only [↓reduceDIte, hpos_t]
    prog_steps_block
    -- Simplify ldrb w8, [sp, #0x1ff] and cmp w8, #0x3f
    have hze32_t : BitVec.zeroExtend 32 (BitVec.ofNat 8 tailLen) = BitVec.ofNat 32 tailLen := by
      apply BitVec.eq_of_toNat_eq; simp [tailLen]; omega
    have hze64_t : BitVec.zeroExtend 64 (BitVec.ofNat 8 tailLen) = BitVec.ofNat 64 tailLen := by
      apply BitVec.eq_of_toNat_eq; simp [tailLen]; omega
    simp only [hze32_t, hze64_t]
    set data1 := xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg
    set rem_t := (msg.drop 64).drop (128 * nb)
    have hrem_t_len : rem_t.length = tailLen := by simp [rem_t, tailLen, nb]; omega
    have hbl1_data : bl1_cur = data1.length / 128 := by rw [hbl1_cur, hbl1_eq]
    have hst1_data : st1_cur = (chunks128 (data1.length / 128) (data1.take (128 * (data1.length / 128)))).foldl
        sha512CompressState sha512IV := by
      rw [hst1_cur, hst1_eq, hbl1_eq]
    have hrem1_data : rem_t = data1.drop (128 * (data1.length / 128)) := by
      rw [hrem1_eq, hbl1_eq]
    have hult_t : ((63#32).ult (BitVec.ofNat 32 tailLen) = true) ↔ 63 < tailLen := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tailLen < 2 ^ 32),
        decide_eq_true_eq]
    split_ifs with hgt_t
    · -- B6: 64 ≤ tailLen < 128
      have htl_ge64 : 64 ≤ tailLen := by have := hult_t.mp hgt_t; omega
      simp only [← hrem_t_len]
      refine Entails.trans ?_ (xeddsa_block6_ok hab_bnd (st := st1_cur) (rem := rem_t) (blockLen := bl1_cur)
        (by omega) (by omega) (by omega) (ptsTo x2 dqMsg msg ∗ F_rest) fun st' rem' bl' hst' hrem' hbl' => ?_)
      · sep_cancel
      · have hovf := sha512Stream_append64_overflow data1 z hz_len (by rw [← hrem1_data]; omega)
        dsimp only at hovf
        rw [← hrem1_data, ← hst1_data, ← hbl1_data] at hovf
        have hr_eq : scalarFromSha512State st' rem' bl' = xeddsaNonceR sk msg tape := by
          have hst_f : st' = (chunks128 ((data1 ++ z).length / 128)
              ((data1 ++ z).take (128 * ((data1 ++ z).length / 128)))).foldl
              sha512CompressState sha512IV := by rw [hovf.1, hovf.2.1, hst']
          have hrem_f : rem' = (data1 ++ z).drop (128 * ((data1 ++ z).length / 128)) := by
            rw [hovf.1, hovf.2.2, hrem']
          have hbl_f : bl' = (data1 ++ z).length / 128 := by rw [hovf.1, hbl']
          rw [hst_f, hrem_f, hbl_f]
          exact scalarFromSha512State_stream_eq (data1 ++ z)
        refine Entails.trans ?_ (hB7 st' rem' bl' hr_eq)
        sep_cancel
    · -- B5: tailLen ≤ 63 -> copy 4x16B Z to ab 0 + 384 + tailLen, pos = tailLen + 64, br B7
      have htl_le63 : tailLen ≤ 63 := by
        have : ¬ (63 < tailLen) := fun h => hgt_t (hult_t.mpr h)
        omega
      prog_enter
      have hz_split : ptsTo (ab 0 + 96#64) .full z =
          (ptsTo (ab 0 + 96#64) .full (z.take 16) ∗
           ptsTo (ab 0 + 112#64) .full ((z.drop 16).take 16) ∗
           ptsTo (ab 0 + 128#64) .full ((z.drop 32).take 16) ∗
           ptsTo (ab 0 + 144#64) .full (z.drop 48)) := by
        simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
          ptsTo_split_16x4 (ab 0 + 96#64) .full hz_len
      rw [hz_split]
      have hz0 : (z.take 16).length = 16 := by simp [hz_len]
      have hz1 : ((z.drop 16).take 16).length = 16 := by simp [hz_len]
      have hz2 : ((z.drop 32).take 16).length = 16 := by simp [hz_len]
      have hz3 : (z.drop 48).length = 16 := by simp [hz_len]
      have hu_b5 : ptsToUninit (ab 0 + 384#64 + BitVec.ofNat 64 tailLen) (127 - tailLen) =
          (ptsToUninit (ab 0 + 384#64 + BitVec.ofNat 64 tailLen) 16 ∗
           ptsToUninit (ab 0 + 384#64 + BitVec.ofNat 64 tailLen + 16#64) 16 ∗
           ptsToUninit (ab 0 + 384#64 + BitVec.ofNat 64 tailLen + 32#64) 16 ∗
           ptsToUninit (ab 0 + 384#64 + BitVec.ofNat 64 tailLen + 48#64) 16 ∗
           ptsToUninit (ab 0 + 384#64 + BitVec.ofNat 64 tailLen + 64#64) (63 - tailLen)) := by
        set p := ab 0 + 384#64 + BitVec.ofNat 64 tailLen
        have h1 := ptsToUninit_add (addr := p) (m := 64) (n := 63 - tailLen) (by omega)
        rw [show 64 + (63 - tailLen) = 127 - tailLen by omega] at h1
        have h2 := ptsToUninit_add (addr := p) (m := 16) (n := 48) (by omega)
        have h3 := ptsToUninit_add (addr := p + 16#64) (m := 16) (n := 32) (by omega)
        have h4 := ptsToUninit_add (addr := p + 16#64 + 16#64) (m := 16) (n := 16) (by omega)
        rw [show (16 + 48 : Nat) = 64 from rfl] at h2
        rw [show (16 + 32 : Nat) = 48 from rfl] at h3
        rw [show (16 + 16 : Nat) = 32 from rfl] at h4
        rw [h1, h2, h3, h4]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, sepConj_assoc]
      rw [hu_b5]
      prog_steps_block
      dsimp only [ProofLib.V4.MemW.bytes, ProofLib.V4.Val.encodeLE, Val.asInt, Val.as128]
      simp only [List.drop_zero,
        List.take_of_length_le (by omega : (z.take 16).length ≤ 16),
        List.take_of_length_le (by omega : ((z.drop 16).take 16).length ≤ 16),
        List.take_of_length_le (by omega : ((z.drop 32).take 16).length ≤ 16),
        List.take_of_length_le (by omega : (z.drop 48).length ≤ 16), ↓reduceDIte]
      rw [leBytes128_as128_decodeLE hz0, leBytes128_as128_decodeLE hz1,
          leBytes128_as128_decodeLE hz2, leBytes128_as128_decodeLE hz3]
      have hz_copy_merge :
          (ptsTo (ab 0 + 384#64 + BitVec.ofNat 64 tailLen) .full (z.take 16) ∗
           ptsTo (ab 0 + 384#64 + BitVec.ofNat 64 tailLen + 16#64) .full ((z.drop 16).take 16) ∗
           ptsTo (ab 0 + 384#64 + BitVec.ofNat 64 tailLen + 32#64) .full ((z.drop 32).take 16) ∗
           ptsTo (ab 0 + 384#64 + BitVec.ofNat 64 tailLen + 48#64) .full (z.drop 48)) =
          ptsTo (ab 0 + 384#64 + BitVec.ofNat 64 tailLen) .full z := by
        set p := ab 0 + 384#64 + BitVec.ofNat 64 tailLen
        simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
          (ptsTo_split_16x4 p .full hz_len).symm
      have hrem_z_merge :
          (ptsTo (ab 0 + 384#64) .full rem_t ∗
           ptsTo (ab 0 + 384#64 + BitVec.ofNat 64 tailLen) .full z) =
          ptsTo (ab 0 + 384#64) .full (rem_t ++ z) := by
        have h := (@ptsTo_append (ab 0 + 384#64) .full rem_t z (by omega)).symm
        rwa [hrem_t_len] at h
      have hno_ovf := sha512Stream_append64_no_overflow data1 z hz_len (by rw [← hrem1_data]; omega)
      dsimp only at hno_ovf
      have hr_eq : scalarFromSha512State st1_cur (rem_t ++ z) bl1_cur = xeddsaNonceR sk msg tape := by
        have hbl_f : bl1_cur = (data1 ++ z).length / 128 := by rw [hbl1_data, hno_ovf.1]
        have hst_f : st1_cur = (chunks128 ((data1 ++ z).length / 128)
            ((data1 ++ z).take (128 * ((data1 ++ z).length / 128)))).foldl
            sha512CompressState sha512IV := by rw [hst1_data, hno_ovf.1, hno_ovf.2.1]
        have hrem_f : rem_t ++ z = (data1 ++ z).drop (128 * ((data1 ++ z).length / 128)) := by
          rw [hrem1_data, hno_ovf.1, hno_ovf.2.2]
        rw [hst_f, hrem_f, hbl_f]
        exact scalarFromSha512State_stream_eq (data1 ++ z)
      have hrem_z_len : (rem_t ++ z).length = 64 + tailLen := by simp [hrem_t_len, hz_len]; omega
      have hbl1_hi : bl1_cur / 2 ^ 64 = 0 := Nat.div_eq_of_lt (by omega)
      refine Entails.trans ?_ (hB7 st1_cur (rem_t ++ z) bl1_cur hr_eq)
      unfold Sha512HasherAt ptsToU8 ptsToU64
      rw [hrem_z_len, hbl1_hi, trunc8_or64_eq tailLen htl_le63]
      have haddr_tail : ab 0 + 384#64 + BitVec.ofNat 64 (64 + tailLen) =
          ab 0 + 384#64 + BitVec.ofNat 64 tailLen + 64#64 := by bv_omega
      rw [haddr_tail, show 127 - (64 + tailLen) = 63 - tailLen by omega]
      refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
        (ptsTo (ab 0 + 96#64) .full (z.take 16) ∗
         ptsTo (ab 0 + 112#64) .full ((z.drop 16).take 16) ∗
         ptsTo (ab 0 + 128#64) .full ((z.drop 32).take 16) ∗
         ptsTo (ab 0 + 144#64) .full (z.drop 48)) ∗
        (ptsTo (ab 0 + 384#64 + BitVec.ofNat 64 tailLen) .full (z.take 16) ∗
         ptsTo (ab 0 + 384#64 + BitVec.ofNat 64 tailLen + 16#64) .full ((z.drop 16).take 16) ∗
         ptsTo (ab 0 + 384#64 + BitVec.ofNat 64 tailLen + 32#64) .full ((z.drop 32).take 16) ∗
         ptsTo (ab 0 + 384#64 + BitVec.ofNat 64 tailLen + 48#64) .full (z.drop 48)) ∗ _) ?_
      rw [← hz_split, hz_copy_merge]
      refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
        (ptsTo (ab 0 + 384#64) .full rem_t ∗
         ptsTo (ab 0 + 384#64 + BitVec.ofNat 64 tailLen) .full z) ∗ _) ?_
      rw [hrem_z_merge]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      refine entails_pure_frame ⟨by bv_omega, by omega, by omega⟩ (by sep_cancel)
  -- Dispatch cbz nb: B4 (nb = 0) vs B3 (nb > 0) -> B4
  rw [hsub64, hlsr7, hand_hi, hand_lo]
  dsimp only [ProofLib.V4.MemW.bytes, ProofLib.V4.Val.encodeLE, Val.asInt]
  simp only [↓reduceDIte]
  split_ifs with hnb0
  · -- nb = 0 -> B4 directly
    have hnb_zero : nb = 0 := by
      have h1 : (BitVec.ofNat 64 nb).toNat = 0 := congrArg BitVec.toNat (beq_iff_eq.mp hnb0)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
    refine Entails.trans ?_ (hB4_common st1_1 1 (by simp [hnb_zero, chunks128_zero]) (by omega))
    sep_cancel
  · -- nb > 0 -> B3: blockLen += nb, compress512(ab 0 + 512, x2 + 64, nb) -> B4
    prog_enter
    prog_steps_block
    refine wpProgOps_call_ext_gpr0 (nArgs := 3)
      (preFn := compress512Pre pl (ab 0 + 512#64) (x2 + 64#64) dqMsg st1_1
        ((msg.drop 64).take (128 * nb)) nb)
      (postFn := compress512Post pl (ab 0 + 512#64) (x2 + 64#64) dqMsg st1_1
        ((msg.drop 64).take (128 * nb)))
      (xs := [ab 0 + 512#64, x2 + 64#64, BitVec.ofNat 64 nb])
      rfl (xeddsaExt_calls_compress512 (ab 0 + 512#64) (x2 + 64#64) dqMsg st1_1
        ((msg.drop 64).take (128 * nb)) nb)
      rfl rfl
      (by
        dsimp only [compress512Pre, sha512StateAt]
        exact entails_pure_frame ⟨rfl, by simp [nb]; omega⟩ (by sep_cancel; exact Entails.rfl))
      ?_
    dsimp only [compress512Post, sha512StateAt]
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList]
    have hno_ovf :
        ProofLib.V4.evalOvfPred ProofLib.V4.OvfPred.addU ProofLib.V4.W.w64 1#64 (BitVec.ofNat 64 nb) = false :=
      evalOvfPred_addU_false _ _ (by simp; omega)
    have hw0 : AsmCore.word64OfBytesLE (List.take 8 (List.drop 0 (leBytes64 0#64))) 0 = 0#64 := by decide
    have hw1 : AsmCore.word64OfBytesLE (List.take 8 (List.drop 0 (leBytes64 1#64))) 0 = 1#64 := by decide
    dsimp only [ProofLib.V4.MemW.bytes, ProofLib.V4.Val.encodeLE, Val.asInt, Val.as64,
      ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.Val.asBool,
      ProofLib.V4.argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, ProofLib.V4.Val.decodeLE]
    simp only [hw0, hw1, ↓reduceDIte, hno_ovf, Bool.not_false, ↓reduceIte]
    have hadd_nb : (1#64 : BitVec 64) + BitVec.ofNat 64 nb = BitVec.ofNat 64 (1 + nb) := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [hadd_nb, chunks128_spec_eq (n := nb) (by simp [nb]; omega)]
    refine Entails.trans ?_ (hB4_common _ (1 + nb) rfl rfl)
    sep_cancel

/-! ## 5. Public Top-Level Contracts & `KeygenCryptoContracts` Bundle -/

public section

/-- End-to-end `AbiCallOk` on `xeddsaSignMultipartAtom`. -/
theorem xeddsa_sign_multipart_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
    (hpl : KeygenCryptoPlacement pl) (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (γ : GName) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (dqSk dqMsg dqTape : Dfrac) (outResultPtr privKeyPtr msgPtr coinsPtr nextPtr : BitVec 64)
    (sk : PrivateKey) (msg tape : List (BitVec 8)) {stackNeed : Nat} (hstack : 8192 ≤ stackNeed := by decide)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) (hpool : ctx ⊢ deserPoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte)
    (hhw_bit : (hwcapVal &&& 0x220000#64) ≠ 0#64) (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx (hwcapCalleeSpec hwcapVal 32 emp emp)) :
    AbiCallOk onExit (pl.atomAddr xeddsaSignMultipartAtom.id) ctx
      (xeddsaSignMultipartSpec γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
        dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape stackNeed) := by
  have hLinked := xeddsa_prog_linked hpl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte
    γ gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 hctx hpool hhw_bit hhwcap
  have hcurve := curve25519_holds hpl.curve25519
  have hctx_ed : ctx ⊢ EdwardsLoadedCtx pl :=
    Entails.trans hctx (Entails.trans (by unfold KeygenCryptoLoadedCtx; sep_cancel)
      (curve25519LoadedCtx_edwards pl))
  have hbp_ro : ctx ⊢ ptsToU64 (pl.symAddr ed25519BasepointTableSym) .discarded
      (pl.symAddr ed25519BasepointTableInnerSym) :=
    hcurve.edwards.basepoint_table_ptr_ok hctx_ed
  have hiv_ro : ctx ⊢ ptsTo (pl.atomAddr cliSha512IvAtom.id) .discarded (sha512StateBytes sha512IV) :=
    Entails.trans hctx (Entails.trans (by unfold KeygenCryptoLoadedCtx KeygenCryptoPrimaryCtx; sep_cancel)
      (roData_cliSha512IV_ptsTo pl))
  refine abiCallOk_of_wpProgCall_gpr (sym := 14) (ccId := 0) (nArgs := 5) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_trans (by decide) hstack)
    (fun xs =>
      ⌜xs = [outResultPtr, privKeyPtr, msgPtr, BitVec.ofNat 64 msg.length, coinsPtr] ∧
        outResultPtr.toNat + 24 ≤ 2 ^ 64 ∧ msg.length < 2 ^ 61 ∧
        msgPtr.toNat + msg.length ≤ 2 ^ 64⌝ ∗
      ptsToUninit outResultPtr 24 ∗ PrivateKeyAt privKeyPtr dqSk sk ∗ ptsTo msgPtr dqMsg msg ∗
      CoinsState pl dqTape nextPtr tape ∗ Sha512HwStorageInv pl ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64))
    (xeddsaPost γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
      dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr nextPtr sk msg tape)
    (fun rb => by
      dsimp only [aapcs64GprVals, xeddsaSignMultipartSpec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hx4, hout, hmlt, hmb⟩ => ?_
      exact pure_sepConj_intro_left
        ⟨show [rb.x0, rb.x1, rb.x2, rb.x3, rb.x4] = _ by rw [hx0, hx1, hx2, hx3, hx4], hout, hmlt, hmb⟩
        Entails.rfl)
    (fun _ _ => by dsimp only [xeddsaSignMultipartSpec, xeddsaPost]; exact Entails.rfl)
    ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  have hctx_ro : ctx ⊢
      ptsToU64 (pl.symAddr ed25519BasepointTableSym) .discarded (pl.symAddr ed25519BasepointTableInnerSym) ∗
      ptsTo (pl.atomAddr cliSha512IvAtom.id) .discarded (sha512StateBytes sha512IV) :=
    Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono hbp_ro hiv_ro)
  refine Entails.trans (sepConj_mono_left _ hctx_ro) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜[x0, x1, x2, x3, x4] = [outResultPtr, privKeyPtr, msgPtr, BitVec.ofNat 64 msg.length, coinsPtr] ∧
      outResultPtr.toNat + 24 ≤ 2 ^ 64 ∧ msg.length < 2 ^ 61 ∧
      msgPtr.toNat + msg.length ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hxs, hout_bnd, hmsg_lt, hmsg_bnd⟩ => ?_
  simp only [List.cons.injEq, and_true] at hxs
  rcases hxs with ⟨rfl, rfl, rfl, rfl, rfl⟩
  unfold PrivateKeyAt
  have hsk_len : sk.bytes.toList.length = 32 := sk.bytes.toList_length
  refine Entails.trans (by sep_perm : _ ⊢ ⌜x1.toNat + 32 ≤ 2 ^ 64⌝ ∗
    (ptsToU64 (pl.symAddr ed25519BasepointTableSym) .discarded (pl.symAddr ed25519BasepointTableInnerSym) ∗
     ptsTo (pl.atomAddr cliSha512IvAtom.id) .discarded (sha512StateBytes sha512IV) ∗
     ptsToUninit x0 24 ∗ ptsTo x1 dqSk sk.bytes.toList ∗ ptsTo x2 dqMsg msg ∗
     CoinsState pl dqTape nextPtr tape ∗ Sha512HwStorageInv pl ∗
     DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
       (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64))) ?_
  refine pure_sepConj_elim_left fun hsk_bnd => ?_
  have hmsg_bit_ent : ptsTo x2 dqMsg msg ⊢ ⌜8 * (128 + msg.length) < 2 ^ 64⌝ ∗ ptsTo x2 dqMsg msg := by
    by_cases hne : msg = []
    · subst hne; exact pure_sepConj_intro_left (by decide) Entails.rfl
    · refine Entails.trans (AtomSep.assert_pure_left (ptsTo_va_bound hne)) ?_
      refine pure_sepConj_elim_left fun hva => ?_
      have hlim : USER_VA_LIMIT ≤ 2 ^ 48 := by decide
      exact pure_sepConj_intro_left (by omega) Entails.rfl
  refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ ptsTo x2 dqMsg msg ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hmsg_bit_ent) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hmsg_bit => ?_
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter
  conv_lhs => rw [xeddsa_midAllocaRes_eq]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 1232 ≤ 2 ^ 64⌝ ∗
    (ptsToUninit (ab 0) 1232 ∗
     ptsToU64 (pl.symAddr ed25519BasepointTableSym) .discarded (pl.symAddr ed25519BasepointTableInnerSym) ∗
     ptsTo (pl.atomAddr cliSha512IvAtom.id) .discarded (sha512StateBytes sha512IV) ∗
     ptsToUninit x0 24 ∗ ptsTo x1 dqSk sk.bytes.toList ∗ ptsTo x2 dqMsg msg ∗
     CoinsState pl dqTape nextPtr tape ∗ Sha512HwStorageInv pl ∗
     DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
       (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64))) ?_
  refine pure_sepConj_elim_left fun hab_bnd => ?_
  rw [ptsTo_ab0_part1_split (ab 0)]
  -- Hide untouched resources behind an opaque FVar during Calls 1–4
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 56 ∗
    ptsToUninit (ab 0 + 0x40#64) 1 ∗ ptsToUninit (ab 0 + 0x41#64) 16 ∗
    ptsToUninit (ab 0 + 0x51#64) 14 ∗ ptsToUninit (ab 0 + 0x5f#64) 1 ∗
    ptsToUninit (ab 0 + 0x60#64) 16 ∗ ptsToUninit (ab 0 + 0x70#64) 16 ∗
    ptsToUninit (ab 0 + 0x80#64) 16 ∗ ptsToUninit (ab 0 + 0x90#64) 16 ∗
    ptsToUninit (ab 0 + 0xa0#64) 32 ∗ ptsToUninit (ab 0 + 0xc0#64) 160 ∗
    ptsToUninit (ab 0 + 0x160#64) 32 ∗
    ptsToU64 (pl.symAddr ed25519BasepointTableSym) .discarded (pl.symAddr ed25519BasepointTableInnerSym) ∗
    ptsTo x1 dqSk sk.bytes.toList ∗ CoinsState pl dqTape nextPtr tape ∗
    (ptsToUninit (ab 0 + 0x180#64) 208 ∗ ptsToUninit (ab 0 + 0x250#64) 640 ∗
     ptsTo (pl.atomAddr cliSha512IvAtom.id) .discarded (sha512StateBytes sha512IV) ∗
     ptsToUninit x0 24 ∗ ptsTo x2 dqMsg msg ∗ Sha512HwStorageInv pl ∗
     DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
       (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64))) ?_
  generalize hF_idle :
    (ptsToUninit (ab 0 + 0x180#64) 208 ∗ ptsToUninit (ab 0 + 0x250#64) 640 ∗
     ptsTo (pl.atomAddr cliSha512IvAtom.id) .discarded (sha512StateBytes sha512IV) ∗
     ptsToUninit x0 24 ∗ ptsTo x2 dqMsg msg ∗ Sha512HwStorageInv pl ∗
     DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
       (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64)) = F_idle
  prog_steps_block
  dsimp only [ProofLib.V4.MemW.bytes]
  rw [encodeLE_decodeLE_16 (by simp [hsk_len])]
  have hdem4f :
      (ptsTo (ab 0 + 65#64) .full (List.take 16 (List.drop 1 sk.bytes.toList)) ∗
       ptsToUninit (ab 0 + 81#64) 14) ⊢
      |==> (ptsTo (ab 0 + 65#64) .full (((sk.bytes.toList.drop 1).take 16).take 14) ∗
            ptsToUninit (ab 0 + 79#64) 16) := by
    have h1 := ptsTo_demote_tail (ab 0 + 65#64) ((sk.bytes.toList.drop 1).take 16) 14 14
      (by simp [hsk_len]) (by simp [hsk_len])
    have hlen16 : ((sk.bytes.toList.drop 1).take 16).length = 16 := by simp [hsk_len]
    rw [hlen16] at h1
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, Nat.reduceSub] using h1
  refine entails_bupd_here (by sep_cancel; exact Entails.rfl) hdem4f ?_
  prog_steps_block
  dsimp only [ProofLib.V4.MemW.bytes, ProofLib.V4.Val.encodeLE]
  -- Call 1: Coins::fill_bytes(x4, ab 0 + 96, 64)
  have hz64 :
      (ptsTo (ab 0 + 96#64) .full (leBytes128 0#128) ∗
       ptsTo (ab 0 + 112#64) .full (leBytes128 0#128) ∗
       ptsTo (ab 0 + 128#64) .full (leBytes128 0#128) ∗
       ptsTo (ab 0 + 144#64) .full (leBytes128 0#128)) ⊢
      |==> ptsToUninit (ab 0 + 96#64) 64 := by
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      uninit_of_16x4 (ab 0 + 96#64) (leBytes128 0#128) (leBytes128 0#128)
        (leBytes128 0#128) (leBytes128 0#128) (by simp) (by simp) (by simp) (by simp)
  refine entails_bupd_here (by sep_cancel; exact Entails.rfl) hz64 ?_
  refine wpProgOps_call_ext_gpr1 (nArgs := 3)
    (preFn := coinsFillPre pl dqTape (ab 0 + 96#64) nextPtr 64 tape)
    (postFn := coinsFillPost pl dqTape (ab 0 + 96#64) nextPtr 64 tape)
    (xs := [x4, ab 0 + 96#64, 64#64])
    rfl (xeddsaExt_calls_coinsFill dqTape (ab 0 + 96#64) nextPtr 64 tape) rfl rfl
    (by
      dsimp only [coinsFillPre]
      exact entails_pure_frame ⟨rfl, rfl, by bv_omega⟩ (by sep_cancel; exact Entails.rfl))
    ?_
  intro _
  dsimp only [coinsFillPost]
  dsimp only [Val.asInt, Val.as64]
  rw [bvInsertBits_0_6_64, truncate_and_248, leBytes128_as128_decodeLE (by simp [hsk_len])]
  have hsk0 : sk.bytes.toList[0]'(by omega) = sk.bytes.toList.getD 0 0#8 := by
    simp [List.getD_eq_getElem?_getD]
  have hsk31 : sk.bytes.toList[31]'(by omega) = sk.bytes.toList.getD 31 0#8 := by
    simp [List.getD_eq_getElem?_getD]
  rw [hsk0, hsk31]
  prog_steps_block
  -- Merge clamped key at ab 0 + 64..96
  have hcl_merge :
      (ptsTo (ab 0 + 64#64) .full [sk.bytes.toList.getD 0 0#8 &&& 0xf8#8] ∗
       ptsTo (ab 0 + 65#64) .full (((sk.bytes.toList.drop 1).take 16).take 14) ∗
       ptsTo (ab 0 + 79#64) .full ((sk.bytes.toList.drop 15).take 16) ∗
       ptsTo (ab 0 + 95#64) .full [(sk.bytes.toList.getD 31 0#8 &&& 0x3f#8) ||| 0x40#8]) =
      ptsTo (ab 0 + 64#64) .full (clampScalarBytes sk.bytes.toList) := by
    have h1 : (ptsTo (ab 0 + 64#64) .full [sk.bytes.toList.getD 0 0#8 &&& 0xf8#8] ∗
        ptsTo (ab 0 + 65#64) .full (((sk.bytes.toList.drop 1).take 16).take 14)) =
        ptsTo (ab 0 + 64#64) .full ([sk.bytes.toList.getD 0 0#8 &&& 0xf8#8] ++
          (((sk.bytes.toList.drop 1).take 16).take 14)) := by
      have ha := (@ptsTo_append (ab 0 + 64#64) .full
        [sk.bytes.toList.getD 0 0#8 &&& 0xf8#8]
        (((sk.bytes.toList.drop 1).take 16).take 14) (by simp [hsk_len])).symm
      simpa only [List.length_singleton, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using ha
    have h2 : (ptsTo (ab 0 + 64#64) .full ([sk.bytes.toList.getD 0 0#8 &&& 0xf8#8] ++
          (((sk.bytes.toList.drop 1).take 16).take 14)) ∗
        ptsTo (ab 0 + 79#64) .full ((sk.bytes.toList.drop 15).take 16)) =
        ptsTo (ab 0 + 64#64) .full ([sk.bytes.toList.getD 0 0#8 &&& 0xf8#8] ++
          (((sk.bytes.toList.drop 1).take 16).take 14) ++ ((sk.bytes.toList.drop 15).take 16)) := by
      have ha := (@ptsTo_append (ab 0 + 64#64) .full
        ([sk.bytes.toList.getD 0 0#8 &&& 0xf8#8] ++ (((sk.bytes.toList.drop 1).take 16).take 14))
        ((sk.bytes.toList.drop 15).take 16) (by simp [hsk_len])).symm
      have hl : ([sk.bytes.toList.getD 0 0#8 &&& 0xf8#8] ++
          (((sk.bytes.toList.drop 1).take 16).take 14)).length = 15 := by simp [hsk_len]
      rw [hl] at ha
      simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using ha
    have h3 : (ptsTo (ab 0 + 64#64) .full ([sk.bytes.toList.getD 0 0#8 &&& 0xf8#8] ++
          (((sk.bytes.toList.drop 1).take 16).take 14) ++ ((sk.bytes.toList.drop 15).take 16)) ∗
        ptsTo (ab 0 + 95#64) .full [(sk.bytes.toList.getD 31 0#8 &&& 0x3f#8) ||| 0x40#8]) =
        ptsTo (ab 0 + 64#64) .full (clampScalarBytes sk.bytes.toList) := by
      have ha := (@ptsTo_append (ab 0 + 64#64) .full
        ([sk.bytes.toList.getD 0 0#8 &&& 0xf8#8] ++
          (((sk.bytes.toList.drop 1).take 16).take 14) ++ ((sk.bytes.toList.drop 15).take 16))
        [(sk.bytes.toList.getD 31 0#8 &&& 0x3f#8) ||| 0x40#8] (by simp [hsk_len])).symm
      have hl : ([sk.bytes.toList.getD 0 0#8 &&& 0xf8#8] ++
          (((sk.bytes.toList.drop 1).take 16).take 14) ++ ((sk.bytes.toList.drop 15).take 16)).length = 31 := by
        simp [hsk_len]
      rw [hl, clampScalarBytes_decomp hsk_len] at ha
      simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using ha
    rw [← sepConj_assoc, ← sepConj_assoc, h1, h2, h3]
  -- Call 2: Scalar::from_bytes_mod_order(ab 0 + 64, sret := ab 0 + 160)
  refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
    (ptsTo (ab 0 + 64#64) .full [sk.bytes.toList.getD 0 0#8 &&& 0xf8#8] ∗
     ptsTo (ab 0 + 65#64) .full (((sk.bytes.toList.drop 1).take 16).take 14) ∗
     ptsTo (ab 0 + 79#64) .full ((sk.bytes.toList.drop 15).take 16) ∗
     ptsTo (ab 0 + 95#64) .full [(sk.bytes.toList.getD 31 0#8 &&& 0x3f#8) ||| 0x40#8]) ∗ _) ?_
  rw [hcl_merge]
  refine wpProgOps_call_ext_sret (nArgs := 1)
    (preFn := fromBytesPre (ab 0 + 64#64) (ab 0 + 160#64) .full (clampScalarBytes sk.bytes.toList))
    (postFn := fromBytesPost (ab 0 + 64#64) (ab 0 + 160#64) .full (clampScalarBytes sk.bytes.toList))
    (sretPtr := ab 0 + 160#64) (xs := [ab 0 + 64#64])
    rfl (xeddsaExt_calls_fromBytes (ab 0 + 64#64) (ab 0 + 160#64) .full (clampScalarBytes sk.bytes.toList))
    rfl rfl
    (by
      dsimp only [fromBytesPre]
      exact entails_pure_frame
        ⟨rfl, rfl, (clampScalarBytes_props hsk_len).1, by bv_omega, by bv_omega⟩
        (by sep_cancel; exact Entails.rfl))
    ?_
  dsimp only [fromBytesPost]
  change ((ptsTo (ab 0 + 64#64) .full (clampScalarBytes sk.bytes.toList) ∗
    ptsTo (ab 0 + 160#64) .full (xeddsaScalarA sk)) ∗ _) ⊢ _
  prog_steps_block
  -- Call 3: EdwardsBasepointTable::mul(ab 0 + 160, tableInner, sret := ab 0 + 192)
  refine wpProgOps_call_ext_sret (nArgs := 2)
    (preFn := mulBasePre (pl.symAddr ed25519BasepointTableInnerSym)
      (ab 0 + 192#64) (ab 0 + 160#64) .full (xeddsaScalarA sk))
    (postFn := mulBasePost (ab 0 + 192#64) (ab 0 + 160#64) .full (xeddsaScalarA sk))
    (sretPtr := ab 0 + 192#64) (xs := [ab 0 + 160#64, pl.symAddr ed25519BasepointTableInnerSym])
    rfl (xeddsaExt_calls_mulBase (ab 0 + 192#64) (ab 0 + 160#64) .full (xeddsaScalarA sk))
    rfl rfl
    (by
      dsimp only [mulBasePre]
      exact entails_pure_frame
        ⟨rfl, rfl, xeddsaScalarA_length sk,
         lt_trans (leBytesToNat_xeddsaScalarA_lt sk) edOrderL_lt_two_pow_255, by bv_omega, by bv_omega⟩
        (by sep_cancel; exact Entails.rfl))
    ?_
  dsimp only [mulBasePost]
  rw [sepConj_assoc, AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun ptA => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hptA => ?_
  prog_steps_block
  -- Call 4: EdwardsPoint::compress(ab 0 + 192, sret := ab 0 + 352)
  refine wpProgOps_call_ext_sret (nArgs := 1)
    (preFn := compressPre (ab 0 + 352#64) (ab 0 + 192#64) .full ptA
      (edSmul (leBytesToNat (xeddsaScalarA sk)) edBasepoint))
    (postFn := compressPost (ab 0 + 352#64) (ab 0 + 192#64) .full ptA
      (edSmul (leBytesToNat (xeddsaScalarA sk)) edBasepoint))
    (sretPtr := ab 0 + 352#64) (xs := [ab 0 + 192#64])
    rfl (xeddsaExt_calls_compress (ab 0 + 352#64) (ab 0 + 192#64) .full ptA
      (edSmul (leBytesToNat (xeddsaScalarA sk)) edBasepoint))
    rfl rfl
    (by
      dsimp only [compressPre]
      exact entails_pure_frame ⟨rfl, rfl, hptA, by bv_omega, by bv_omega⟩
        (by sep_cancel; exact Entails.rfl))
    ?_
  dsimp only [compressPost]
  change ((ptsTo (ab 0 + 352#64) .full (xeddsaCapA sk) ∗
    ptsTo (ab 0 + 192#64) .full (ed51Bytes ptA)) ∗ _) ⊢ _
  rw [sepConj_assoc]
  -- Unpack only ab 0 + 0x180..0x250 + IV; hide everything untouched behind F_mid
  rw [← hF_idle]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (ab 0 + 352#64) .full (xeddsaCapA sk) ∗
    ptsTo (ab 0 + 64#64) .full (clampScalarBytes sk.bytes.toList) ∗
    ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 56 ∗
    ptsToUninit (ab 0 + 0x180#64) 208 ∗
    ptsTo (pl.atomAddr cliSha512IvAtom.id) .discarded (sha512StateBytes sha512IV) ∗
    (ptsTo (ab 0 + 192#64) .full (ed51Bytes ptA) ∗
     ptsTo (ab 0 + 160#64) .full (xeddsaScalarA sk) ∗
     ptsTo (ab 0 + 96#64) .full (coinsDraw tape 64).1 ∗
     ptsTo nextPtr dqTape (List.take (min tape.length 64) tape) ∗
     CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 64))
       (List.drop (min tape.length 64) tape) ∗
     ptsToU64 (pl.symAddr ed25519BasepointTableSym) .discarded (pl.symAddr ed25519BasepointTableInnerSym) ∗
     ptsTo x1 dqSk sk.bytes.toList ∗
     ptsToUninit (ab 0 + 0x250#64) 640 ∗ ptsToUninit x0 24 ∗ ptsTo x2 dqMsg msg ∗
     Sha512HwStorageInv pl ∗
     DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
       (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64))) ?_
  generalize hF_mid :
    (ptsTo (ab 0 + 192#64) .full (ed51Bytes ptA) ∗
     ptsTo (ab 0 + 160#64) .full (xeddsaScalarA sk) ∗
     ptsTo (ab 0 + 96#64) .full (coinsDraw tape 64).1 ∗
     ptsTo nextPtr dqTape (List.take (min tape.length 64) tape) ∗
     CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 64))
       (List.drop (min tape.length 64) tape) ∗
     ptsToU64 (pl.symAddr ed25519BasepointTableSym) .discarded (pl.symAddr ed25519BasepointTableInnerSym) ∗
     ptsTo x1 dqSk sk.bytes.toList ∗
     ptsToUninit (ab 0 + 0x250#64) 640 ∗ ptsToUninit x0 24 ∗ ptsTo x2 dqMsg msg ∗
     Sha512HwStorageInv pl ∗
     DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
       (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64)) = F_mid
  rw [ptsTo_h1_init_split (ab 0)]
  have hcapA_len : (xeddsaCapA sk).length = 32 := xeddsaCapA_length sk
  have hcl_len : (clampScalarBytes sk.bytes.toList).length = 32 := (clampScalarBytes_props hsk_len).1
  have hiv0_len : ivQ0.length = 16 := ivQ0_len
  have hiv1_len : ivQ1.length = 16 := ivQ1_len
  have hiv2_len : ivQ2.length = 16 := ivQ2_len
  have hiv3_len : ivQ3.length = 16 := ivQ3_len
  have hcl0_len : ((clampScalarBytes sk.bytes.toList).take 16).length = 16 := by simp [hcl_len]
  have hcl1_len : ((clampScalarBytes sk.bytes.toList).drop 16).length = 16 := by simp [hcl_len]
  rw [ptsTo_split_n (ab 0 + 352#64) .full (xeddsaCapA sk) 31 (by omega) (by omega),
      list_drop31_eq_singleton hcapA_len]
  rw [show ab 0 + 352#64 + 31#64 = ab 0 + 383#64 by bv_omega]
  rw [ptsTo_split_n (ab 0 + 64#64) .full (clampScalarBytes sk.bytes.toList) 16 (by omega) (by omega)]
  rw [show ab 0 + 64#64 + 16#64 = ab 0 + 80#64 by bv_omega]
  rw [sha512IV_split_4 (pl.atomAddr cliSha512IvAtom.id) .discarded]
  prog_steps_block
  refine entails_bupd_here (hE := instElimBupdArm64WpOpsStore _ _ _ _ _ _ _ _ _ _ _)
    (by sep_cancel; exact Entails.rfl) (demote_ab0_64_to_4x16 (ab 0)) ?_
  prog_steps_block
  -- Demote overlap at ab 0 + 0x198 (0x191..0x199 ∩ 0x198..0x1a0)
  dsimp only [ProofLib.V4.MemW.bytes, ProofLib.V4.Val.encodeLE, Val.as64]
  have hdem198 :
      (ptsTo (ab 0 + 401#64) .full (leBytes64 0xffffffffffffffff#64) ∗
       ptsToUninit (ab 0 + 409#64) 7) ⊢
      |==> (ptsTo (ab 0 + 401#64) .full ((leBytes64 0xffffffffffffffff#64).take 7) ∗
            ptsToUninit (ab 0 + 408#64) 8) := by
    have h1 := ptsTo_demote_tail (ab 0 + 401#64) (leBytes64 0xffffffffffffffff#64) 7 7
      (by simp) (by simp)
    have hl : (leBytes64 0xffffffffffffffff#64).length = 8 := by simp
    rw [hl] at h1
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, Nat.reduceSub] using h1
  refine entails_bupd_here (hE := instElimBupdArm64WpOpsStore _ _ _ _ _ _ _ _ _ _ _)
    (by sep_cancel; exact Entails.rfl) hdem198 ?_
  prog_steps_block
  -- Normalize B0 exit memory: merge prefix + clSk, IV, savedIv, capA, clSk; drop discarded IV RO copy
  dsimp only [ProofLib.V4.MemW.bytes, ProofLib.V4.Val.encodeLE, Val.asInt, Val.as64, Val.as128]
  simp only [List.drop_zero, List.take_of_length_le (by omega : ((clampScalarBytes sk.bytes.toList).take 16).length ≤ 16),
    List.take_of_length_le (by omega : ((clampScalarBytes sk.bytes.toList).drop 16).length ≤ 16)]
  rw [leBytes128_as128_decodeLE ivQ0_len, leBytes128_as128_decodeLE ivQ1_len,
      leBytes128_as128_decodeLE ivQ2_len, leBytes128_as128_decodeLE ivQ3_len,
      leBytes128_as128_decodeLE hcl0_len, leBytes128_as128_decodeLE hcl1_len]
  have hprefix_b0 :
      (ptsTo (ab 0 + 384#64) .full [0xfe#8] ∗
       ptsTo (ab 0 + 385#64) .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
       ptsTo (ab 0 + 401#64) .full ((leBytes64 0xffffffffffffffff#64).take 7) ∗
       ptsTo (ab 0 + 408#64) .full (leBytes64 0xffffffffffffffff#64)) =
      ptsTo (ab 0 + 384#64) .full xeddsaPrefixBytes := by
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using prefix_merge (ab 0 + 384#64)
  have hcl_copy_merge :
      (ptsTo (ab 0 + 416#64) .full ((clampScalarBytes sk.bytes.toList).take 16) ∗
       ptsTo (ab 0 + 432#64) .full ((clampScalarBytes sk.bytes.toList).drop 16)) =
      ptsTo (ab 0 + 416#64) .full (clampScalarBytes sk.bytes.toList) := by
    have h := (ptsTo_split_16x2 (ab 0 + 416#64) .full hcl_len).symm
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using h
  have hcl_orig_merge :
      (ptsTo (ab 0 + 64#64) .full ((clampScalarBytes sk.bytes.toList).take 16) ∗
       ptsTo (ab 0 + 80#64) .full ((clampScalarBytes sk.bytes.toList).drop 16)) =
      ptsTo (ab 0 + 64#64) .full (clampScalarBytes sk.bytes.toList) := by
    have h := (ptsTo_split_16x2 (ab 0 + 64#64) .full hcl_len).symm
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using h
  have hcapA_merge :
      (ptsTo (ab 0 + 352#64) .full ((xeddsaCapA sk).take 31) ∗
       ptsTo (ab 0 + 383#64) .full [(xeddsaCapA sk).getD 31 0#8]) =
      ptsTo (ab 0 + 352#64) .full (xeddsaCapA sk) := by
    have h := (ptsTo_split_n (ab 0 + 352#64) .full (xeddsaCapA sk) 31 (by omega) (by omega)).symm
    rw [list_drop31_eq_singleton hcapA_len] at h
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using h
  have hiv_h1_merge :
      (ptsTo (ab 0 + 512#64) .full ivQ0 ∗ ptsTo (ab 0 + 528#64) .full ivQ1 ∗
       ptsTo (ab 0 + 544#64) .full ivQ2 ∗ ptsTo (ab 0 + 560#64) .full ivQ3) =
      ptsTo (ab 0 + 512#64) .full (sha512StateBytes sha512IV) := by
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      (sha512IV_split_4 (ab 0 + 512#64) .full).symm
  have hhdr1_merge :
      (ptsTo (ab 0 + 384#64) .full xeddsaPrefixBytes ∗
       ptsTo (ab 0 + 416#64) .full (clampScalarBytes sk.bytes.toList)) =
      ptsTo (ab 0 + 384#64) .full (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList) := by
    have h := (@ptsTo_append (ab 0 + 384#64) .full xeddsaPrefixBytes
      (clampScalarBytes sk.bytes.toList) (by simp [xeddsaPrefixBytes_length, hcl_len])).symm
    rw [xeddsaPrefixBytes_length] at h
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using h
  -- Rewrite into clean state for B1 / B2
  refine Entails.trans (by sep_cancel : _ ⊢
    (ptsTo (ab 0 + 384#64) .full [0xfe#8] ∗
     ptsTo (ab 0 + 385#64) .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
     ptsTo (ab 0 + 401#64) .full ((leBytes64 0xffffffffffffffff#64).take 7) ∗
     ptsTo (ab 0 + 408#64) .full (leBytes64 0xffffffffffffffff#64)) ∗
    (ptsTo (ab 0 + 416#64) .full ((clampScalarBytes sk.bytes.toList).take 16) ∗
     ptsTo (ab 0 + 432#64) .full ((clampScalarBytes sk.bytes.toList).drop 16)) ∗
    (ptsTo (ab 0 + 512#64) .full ivQ0 ∗ ptsTo (ab 0 + 528#64) .full ivQ1 ∗
     ptsTo (ab 0 + 544#64) .full ivQ2 ∗ ptsTo (ab 0 + 560#64) .full ivQ3) ∗
    (ptsTo (ab 0) .full ivQ3 ∗ ptsTo (ab 0 + 16#64) .full ivQ2 ∗
     ptsTo (ab 0 + 32#64) .full ivQ1 ∗ ptsTo (ab 0 + 48#64) .full ivQ0) ∗
    (ptsTo (ab 0 + 352#64) .full ((xeddsaCapA sk).take 31) ∗
     ptsTo (ab 0 + 383#64) .full [(xeddsaCapA sk).getD 31 0#8]) ∗
    (ptsTo (ab 0 + 64#64) .full ((clampScalarBytes sk.bytes.toList).take 16) ∗
     ptsTo (ab 0 + 80#64) .full ((clampScalarBytes sk.bytes.toList).drop 16)) ∗
    ptsToUninit (ab 0 + 448#64) 64 ∗
    ptsTo (ab 0 + 576#64) .full (leBytes64 0#64) ∗
    ptsTo (ab 0 + 584#64) .full (leBytes64 0#64) ∗
    F_mid) ?_
  rw [hprefix_b0, hcl_copy_merge, hiv_h1_merge, hcapA_merge, hcl_orig_merge]
  rw [← sepConj_assoc (ptsTo (ab 0 + 384#64) _ _) (ptsTo (ab 0 + 416#64) _ _), hhdr1_merge]
  change (ptsTo (ab 0 + 384#64) .full (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList) ∗
    ptsTo (ab 0 + 512#64) .full (sha512StateBytes sha512IV) ∗
    savedIvAt (ab 0) ∗
    ptsTo (ab 0 + 352#64) .full (xeddsaCapA sk) ∗
    ptsTo (ab 0 + 64#64) .full (clampScalarBytes sk.bytes.toList) ∗
    ptsToUninit (ab 0 + 448#64) 64 ∗
    ptsTo (ab 0 + 576#64) .full (leBytes64 0#64) ∗
    ptsTo (ab 0 + 584#64) .full (leBytes64 0#64) ∗
    F_mid) ⊢ _
  rw [← hF_mid]
  -- Shared B7 → B12 → B13 continuation
  set F_b7 :=
    (ptsTo (ab 0 + 192#64) .full (ed51Bytes ptA) ∗
     ptsTo (ab 0 + 160#64) .full (xeddsaScalarA sk) ∗
     ptsTo (ab 0 + 96#64) .full (coinsDraw tape 64).1 ∗
     ptsTo (ab 0 + 64#64) .full (clampScalarBytes sk.bytes.toList) ∗
     ptsTo nextPtr dqTape (List.take (min tape.length 64) tape) ∗
     CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 64))
       (List.drop (min tape.length 64) tape) ∗
     ptsTo x1 dqSk sk.bytes.toList ∗
     ptsToUninit x0 24 ∗
     DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
       (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64))
  have hB7_all :
      ∀ (st1 : List.Vector (BitVec 64) 8) (rem1 : List (BitVec 8)) (bl1 : Nat),
      scalarFromSha512State st1 rem1 bl1 = xeddsaNonceR sk msg tape →
      (Sha512HasherAt (ab 0 + 0x180#64) rem1 st1 bl1 ∗
       savedIvAt (ab 0) ∗
       ptsTo (ab 0 + 0x160#64) .full (xeddsaCapA sk) ∗
       ptsToUninit (ab 0 + 0x250#64) 640 ∗
       ptsToU64 (pl.symAddr ed25519BasepointTableSym) .discarded (pl.symAddr ed25519BasepointTableInnerSym) ∗
       ptsTo x2 dqMsg msg ∗
       Sha512HwStorageInv pl ∗ F_b7) ⊢
      wpBlockTerm
        (progArch arm64V4Arch .erased xeddsaProg
          (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) {} (fun o _ => onExit o))
        .erased (xeddsaExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) {}
        cliKeygenXeddsaSign_l2 ab
        (xeddsaBlockPost γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
          dqSk dqMsg dqTape x0 x1 x2 nextPtr sk msg tape ab)
        (xeddsaBlockPost γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
          dqSk dqMsg dqTape x0 x1 x2 nextPtr sk msg tape ab)
        (fun o _ => onExit o) 7
        [Val.int .w64 x0, Val.int .w64 (BitVec.ofNat 64 msg.length), Val.int .w64 x2,
         Val.int .w64 (BitVec.zeroExtend 64 ((xeddsaCapA sk).getD 31 0#8)),
         Val.int .w64 (pl.symAddr ed25519BasepointTableSym &&& 0xfffffffffffff000#64),
         Val.int .w64 (ab 0 + 1232#64)] := by
    intro st1 rem1 bl1 hr_eq
    refine xeddsa_block7_ok hab_bnd hmsg_lt hmsg_bnd hr_eq F_b7 fun rem2 st2 bl2 hbl2 hst2 hrem2 => ?_
    dsimp only [F_b7]
    refine Entails.trans ?_ (xeddsa_block12_ok (ptA := ptA) hab_bnd hout_bnd hsk_bnd hmsg_bit hbl2 hst2 hrem2)
    sep_cancel
  -- Split on msg.length > 63 (B2) vs msg.length ≤ 63 (B1)
  have hult_iff : ((63#64).ult (BitVec.ofNat 64 msg.length) = true) ↔ 63 < msg.length := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : msg.length < 2 ^ 64),
      decide_eq_true_eq]
  split_ifs with hgt
  · -- B2: msg.length ≥ 64
    have hmsg_ge64 : 64 ≤ msg.length := by have := hult_iff.mp hgt; omega
    set F_b2 :=
      (savedIvAt (ab 0) ∗
       ptsTo (ab 0 + 0x160#64) .full (xeddsaCapA sk) ∗
       ptsToUninit (ab 0 + 0x250#64) 640 ∗
       ptsToU64 (pl.symAddr ed25519BasepointTableSym) .discarded (pl.symAddr ed25519BasepointTableInnerSym) ∗
       ptsTo (ab 0 + 192#64) .full (ed51Bytes ptA) ∗
       ptsTo (ab 0 + 160#64) .full (xeddsaScalarA sk) ∗
       ptsTo (ab 0 + 64#64) .full (clampScalarBytes sk.bytes.toList) ∗
       ptsTo nextPtr dqTape (List.take (min tape.length 64) tape) ∗
       CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 64))
         (List.drop (min tape.length 64) tape) ∗
       ptsTo x1 dqSk sk.bytes.toList ∗
       ptsToUninit x0 24 ∗
       DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
         (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64))
    refine Entails.trans ?_ (xeddsa_block2_ok hab_bnd hmsg_ge64 hmsg_lt hmsg_bnd F_b2 fun st1 rem1 bl1 hr_eq => ?_)
    · dsimp only [F_b2]; sep_cancel
    · refine Entails.trans ?_ (hB7_all st1 rem1 bl1 hr_eq)
      dsimp only [F_b2, F_b7]; sep_cancel
  · -- B1: msg.length ≤ 63
    have hmsg_le63 : msg.length ≤ 63 := by
      have : ¬ (63 < msg.length) := fun h => hgt (hult_iff.mpr h)
      omega
    prog_enter
    prog_steps_block
    -- Split ptsToUninit (ab 0 + 448) 64 into msg.length + (63 - msg.length) + 1
    have hu64 : ptsToUninit (ab 0 + 448#64) 64 =
        (ptsToUninit (ab 0 + 448#64) msg.length ∗
         ptsToUninit (ab 0 + 448#64 + BitVec.ofNat 64 msg.length) (63 - msg.length) ∗
         ptsToUninit (ab 0 + 511#64) 1) := by
      have h1 := ptsToUninit_add (addr := ab 0 + 448#64) (m := 63) (n := 1) (by omega)
      have h2 := ptsToUninit_add (addr := ab 0 + 448#64) (m := msg.length) (n := 63 - msg.length) (by omega)
      rw [show msg.length + (63 - msg.length) = 63 by omega] at h2
      rw [show (63 + 1 : Nat) = 64 from rfl] at h1
      rw [h1, h2]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, sepConj_assoc]
    rw [hu64]
    -- Call memcpy(ab 0 + 448, x2, msg.length)
    refine wpProgOps_call_ext_gpr1 (nArgs := 3)
      (preFn := memcpyPre dqMsg msg)
      (postFn := memcpyPost dqMsg msg)
      (xs := [ab 0 + 448#64, x2, BitVec.ofNat 64 msg.length])
      rfl (xeddsaExt_calls_memcpy dqMsg msg) rfl rfl
      (by
        dsimp only [memcpyPre]
        have hlen_m : (BitVec.ofNat 64 msg.length).toNat = msg.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hlen_m]
        exact entails_pure_frame ⟨rfl, by bv_omega, hmsg_bnd⟩ (by sep_cancel; exact Entails.rfl))
      ?_
    intro _
    dsimp only [memcpyPost]
    prog_steps_block
    -- Merge (prefix ++ clSk) ++ msg at ab 0 + 384, enter B6 via xeddsa_block6_ok -> hB7_all
    set rem0 := xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg
    have hrem0_len : rem0.length = 64 + msg.length := by
      simp [rem0, xeddsaPrefixBytes_length, hcl_len]; omega
    have hrem0_merge :
        (ptsTo (ab 0 + 384#64) .full (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList) ∗
         ptsTo (ab 0 + 448#64) .full msg) =
        ptsTo (ab 0 + 384#64) .full rem0 := by
      have h := (@ptsTo_append (ab 0 + 384#64) .full
        (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList) msg
        (by simp [xeddsaPrefixBytes_length, hcl_len]; omega)).symm
      rw [show (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList).length = 64 by
        simp [xeddsaPrefixBytes_length, hcl_len]] at h
      simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, rem0] using h
    dsimp only [ProofLib.V4.MemW.bytes, ProofLib.V4.Val.encodeLE, Val.asInt]
    simp only [↓reduceDIte, trunc8_or64_eq msg.length hmsg_le63, zext64_or64_and255_eq msg.length hmsg_le63]
    rw [← hrem0_len]
    set F_b6 :=
      (savedIvAt (ab 0) ∗
       ptsTo (ab 0 + 0x160#64) .full (xeddsaCapA sk) ∗
       ptsToUninit (ab 0 + 0x250#64) 640 ∗
       ptsToU64 (pl.symAddr ed25519BasepointTableSym) .discarded (pl.symAddr ed25519BasepointTableInnerSym) ∗
       ptsTo x2 dqMsg msg ∗
       ptsTo (ab 0 + 192#64) .full (ed51Bytes ptA) ∗
       ptsTo (ab 0 + 160#64) .full (xeddsaScalarA sk) ∗
       ptsTo (ab 0 + 64#64) .full (clampScalarBytes sk.bytes.toList) ∗
       ptsTo nextPtr dqTape (List.take (min tape.length 64) tape) ∗
       CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 64))
         (List.drop (min tape.length 64) tape) ∗
       ptsTo x1 dqSk sk.bytes.toList ∗
       ptsToUninit x0 24 ∗
       DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
         (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64))
    refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
      (ptsTo (ab 0 + 384#64) .full (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList) ∗
       ptsTo (ab 0 + 448#64) .full msg) ∗ _) ?_
    rw [hrem0_merge]
    refine Entails.trans ?_ (xeddsa_block6_ok hab_bnd (st := sha512IV) (rem := rem0) (blockLen := 0)
      (by omega) (by omega) (by omega) F_b6 fun st' rem' bl' hst' hrem' hbl' => ?_)
    · dsimp only [F_b6]
      rw [show 127 - rem0.length = 63 - msg.length by omega,
          show ab 0 + 384#64 + BitVec.ofNat 64 rem0.length = ab 0 + 448#64 + BitVec.ofNat 64 msg.length by
            rw [hrem0_len]; bv_omega]
      sep_cancel
    · have hdiv0 : rem0.length / 128 = 0 := Nat.div_eq_of_lt (by omega)
      have hovf := sha512Stream_append64_overflow rem0 (coinsDraw tape 64).1
        (coinsDraw_fst_length tape 64) (by simp [hdiv0]; omega)
      dsimp only at hovf
      rw [hdiv0] at hovf
      simp only [Nat.mul_zero, List.drop_zero, chunks128_zero, List.foldl_nil] at hovf
      have hst_eq : st' = (chunks128 ((rem0 ++ (coinsDraw tape 64).1).length / 128)
          ((rem0 ++ (coinsDraw tape 64).1).take (128 * ((rem0 ++ (coinsDraw tape 64).1).length / 128)))).foldl
          sha512CompressState sha512IV := by
        rw [hovf.1, hovf.2.1, hst']
      have hrem_eq : rem' = (rem0 ++ (coinsDraw tape 64).1).drop
          (128 * ((rem0 ++ (coinsDraw tape 64).1).length / 128)) := by
        rw [hovf.1, hovf.2.2, hrem']
      have hbl_eq : bl' = (rem0 ++ (coinsDraw tape 64).1).length / 128 := by
        rw [hovf.1, hbl']
      have hr_eq : scalarFromSha512State st' rem' bl' = xeddsaNonceR sk msg tape := by
        rw [hst_eq, hrem_eq, hbl_eq]
        exact scalarFromSha512State_stream_eq (rem0 ++ (coinsDraw tape 64).1)
      refine Entails.trans ?_ (hB7_all st' rem' bl' hr_eq)
      dsimp only [F_b6, F_b7]; sep_cancel

/-- Symbol-addressed contract for `calculate_signature_for_multipart_message`. -/
theorem xeddsa_sign_multipart_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
    (hpl : KeygenCryptoPlacement pl) (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (γ : GName) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (dqSk dqMsg dqTape : Dfrac) (outResultPtr privKeyPtr msgPtr coinsPtr nextPtr : BitVec 64)
    (sk : PrivateKey) (msg tape : List (BitVec 8)) {stackNeed : Nat} (hstack : 8192 ≤ stackNeed := by decide)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) (hpool : ctx ⊢ deserPoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte)
    (hhw_bit : (hwcapVal &&& 0x220000#64) ≠ 0#64) (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx (hwcapCalleeSpec hwcapVal 32 emp emp)) :
    AbiCallOk onExit (pl.symAddr xeddsaSignMultipartSym) ctx
      (xeddsaSignMultipartSpec γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
        dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape stackNeed) := by
  rw [hpl.sym_xeddsa_sign]
  exact xeddsa_sign_multipart_atom_ok hpl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte
    γ gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape hstack hctx hpool hhw_bit hhwcap

/-- Assembles `KeygenCryptoContracts pl` from `KeygenKeyPairGen`, `KeygenScalarFromHash`, and `KeygenXeddsaSign`. -/
theorem keygen_crypto_holds {pl : LinkPlacement} (hpl : KeygenCryptoPlacement pl) :
    KeygenCryptoContracts pl where
  placement := hpl
  keypair_generate_ok := fun dqTape outPtr coinsPtr nextPtr tape _ hstack hctx =>
    keypair_generate_coins_sym_ok hpl dqTape outPtr coinsPtr nextPtr tape hstack hctx
  scalar_from_hash_ok := fun outPtr hasherPtr rem st blockLen _ hstack hctx hhw_bit hhwcap =>
    scalar_from_hash_sha512_sym_ok hpl outPtr hasherPtr rem st blockLen hstack hctx hhw_bit hhwcap
  xeddsa_sign_multipart_ok := fun hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape _ hstack hctx hpool hhw_bit hhwcap =>
    xeddsa_sign_multipart_sym_ok hpl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape hstack hctx hpool hhw_bit hhwcap

end

end LibsignalBinary.Proofs.Cli.KeygenXeddsaSign
