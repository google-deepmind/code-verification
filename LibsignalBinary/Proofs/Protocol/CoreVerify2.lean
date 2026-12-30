/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.Curve25519
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify2a -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5VerifySigDecomp
import GeneratedLean.VDec.ProtoV5VerifySigMultipartDecomp
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
import LibsignalBinary.Specifications.CryptoGames.Hash.Sha512

/-!
# `PublicKey::verify_signature` & Multipart Entry (`Protocol.CoreVerify2`)

Proves `0-sorry` layout-generic `AbiCallOk` contracts for
`PublicKey::verify_signature_for_multipart_message` (`P001`) and
`PublicKey::verify_signature` (`P021`, `rfl`-identical to
`Cli.ExtDepsProtocol1.publicKeyVerifySigSpec`) via `ProofLib.Arm64.V5`
(`GeneratedLean.VDec.ProtoV5VerifySigMultipartDecomp` & `ProtoV5VerifySigDecomp`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CoreVerify2

export LibsignalBinary.Proofs.Protocol.CoreVerify2a (
  publicKeyVerifySigSym publicKeyVerifySigPure publicKeyVerifySigPure_eq_modelPrims
  publicKeyVerifySigPure_eq_realModelPrims publicKeyVerifySigSpec
)

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk MachineRegs
  CodeAtomLoaded RODataAtomLoaded emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append ptsToUninit_add sepConj_assoc sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_elim sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memsetUninitSpec)
open VerifiedLibraries.Common (
  edOrderL leBytesToNat natToLeBytes
  EdPoint edBasepoint edAdd edNeg edSmul encodeEd fpInv recoverXEven
)
open CryptoGames.HMAC (toBEBytes)
open CryptoGames.SHA512 (sha512CompressState)
open CryptoGames.LibsignalSession (PublicKey)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx
  sha512CompressSym montgomeryToEdwardsSym edwardsCompressSym edwardsNegSym
  edwardsDoubleScalarMulSym scalarFromBytesModOrderSym scalarFromBytesModOrderWideSym
  subtleBlackBoxDalekSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (PublicKeyAt)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  montLiftEd sha512StateBytes chunks128 sha512CompressBlocksCallSpec
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  subtleBlackBoxU8Spec ctEqAtom ctEq32Spec ct_eq_32_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CoreVerify1 (
  MontToEdRelOutOwn montToEdRelCallSpec edCompressRelCallSpec edNegRelCallSpec
  edDsmbRelCallSpec scalarModVecCallSpec scalarWideVecCallSpec
  leBytes128_pair32
)
open LibsignalBinary.Proofs.Protocol.CoreVerify2a (
  publicKeyVerifySigMultipartSym publicKeyVerifySigMultipart1Spec
  publicKeyVerifySigAtom publicKeyVerifySigMultipartAtom sha512IvRoAtom
  sha512IV sha512IvRo_bytes_eq sha512StateBytes_length sha512DigestBytes
  sha512DigestBytes_length sha512FinalizeState sha512BitLen128BE sha512BitLen128BE_length
  chunks128_zero chunks128_one chunks128_append
  sha512Streaming_eq_sha512DigestBytes sha512Stream0_ge64_eq
  eor127_of_lt128 bv_lsr7_eq bv_and_mod128_eq bv_and_align128_eq
  bitlen512_orr_eq bitlen512_extr_eq
  bv8_7f_lt_32_eq_mask60 leBytesToNat_natToLeBytes_mod_edOrderL
)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  toBEBytes_8_length leBytes64_rev64_eq_toBEBytes_8
)
open ProofLib.V4 (Val SymId CallConvId CallConv CallConvTable V4Fn V4CallSpec wpOps wpBlockTerm envGetList)
open ProofLib.V4.L1 (intToBv64)
open ProofLib.Core.V5 (MidProg MidFn midAllocaRes wpProgCall MidBlockCtx)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx Arm64AtomCalleeDesc arm64V4Arch
  FrameChunksAbLayout frameChunksAb frameChunkAllocaOff
  aapcs64CallConv aapcs64Sret callConvToCallSig?
  arm64RawTable arm64RawSimdEval SimdRawKey
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked
  arm64ExtSound_empty arm64ExtSound_withCall arm64ExtSound_withCall_abiCallOk_gpr
  arm64ExtSound_withCallFam_abiCallOk_gpr arm64ExtSound_withCallFam_sret
  arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr mkV4SretSpec
  aapcs64GprVals matchGprList wpOps_isaRaw_arm64_simd_eval1
)
open GeneratedLean.VDec.ProtoV5VerifySigDecomp (
  protoVerifySig_cc protoVerifySig_ccTable protoVerifySig_hints protoVerifySig_l2
  protoVerifySig_lowerSoundWith
)
open GeneratedLean.VDec.ProtoV5VerifySigMultipartDecomp (
  protoVerifySigMultipart_cc protoVerifySigMultipart_ccTable protoVerifySigMultipart_hints
  protoVerifySigMultipart_l1 protoVerifySigMultipart_atom_ok protoVerifySigMultipart_no_tpidr
)

attribute [local irreducible] fpInv recoverXEven edSmul sha512CompressState

/-! ## 1. ROData & Pure Byte/BitVec Helpers -/

theorem roData_sha512IV_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded sha512IvRoAtom pl ⊢
      ptsTo (pl.atomAddr sha512IvRoAtom.id) .discarded (sha512StateBytes sha512IV) := by
  rw [← sha512IvRo_bytes_eq]
  exact AtomSep.roDataAtomLoaded_noRelocs (atom := sha512IvRoAtom) (pl := pl) rfl rfl

private def setGprArgs (xs : List (BitVec 64)) : MachineRegs :=
  { (default : MachineRegs) with
    x0 := xs.getD 0 0#64, x1 := xs.getD 1 0#64, x2 := xs.getD 2 0#64,
    x3 := xs.getD 3 0#64, x4 := xs.getD 4 0#64 }

private def setGprRet (rs : List (BitVec 64)) : MachineRegs :=
  { (default : MachineRegs) with x0 := rs.getD 0 0#64 }

private def setSretArgs (sretPtr : BitVec 64) (xs : List (BitVec 64)) : MachineRegs :=
  { (default : MachineRegs) with
    x0 := xs.getD 0 0#64, x1 := xs.getD 1 0#64, x2 := xs.getD 2 0#64, x8 := sretPtr }

private theorem veneers_of_core {ctx : SepProp} {pl : LinkPlacement}
    (atom : AtomSep.ObjLink.CodeAtom) (hpl : ProtocolPlacementCore pl) :
    ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded atom pl :=
  Entails.trans (AtomSep.affine_elim ctx)
    (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers fun off => hpl.no_veneers atom.id off)

private theorem ab0_align8_of_frameChunks {ab : ProofLib.V4.AllocaId → BitVec 64}
    (h : FrameChunksAbLayout 1248 protoVerifySigMultipart_hints.chunks ab) :
    (ab 0).toNat % 8 = 0 := by
  obtain ⟨sp0, hSp, rfl⟩ := h
  have hoff : frameChunkAllocaOff 1248 protoVerifySigMultipart_hints.chunks 0 = -1248 := by decide +kernel
  change (sp0 + intToBv64 (frameChunkAllocaOff 1248 protoVerifySigMultipart_hints.chunks 0)).toNat % 8 = 0
  rw [hoff]
  have hneg : (intToBv64 (-1248)).toNat = 2 ^ 64 - 1248 := by decide +kernel
  rw [BitVec.toNat_add, hneg]
  have := sp0.isLt; omega

private theorem arm64RawSimdEval_rev64_16b (v : BitVec 128) :
    arm64RawSimdEval 1280 [.v128 v] = some [.v128 (AtomSep.Pure.simdRev64_8 v)] := by
  have hk : SimdRawKey.ofRawId? 1280 = some (.twoRegMisc true false 0#2 0#5) := by decide +kernel
  have hv : ProofLib.Arm64.V4.simdTwoRegMiscValid true false 0#2 0#5 = true := by decide +kernel
  have hr : ProofLib.Arm64.V4.simdTwoRegMiscReadsRd true 0#5 = false := by decide +kernel
  unfold arm64RawSimdEval
  rw [hk]
  simp only [hv, hr, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff]
  refine ⟨AtomSep.Pure.simdRev64_8 v, ?_, rfl⟩
  unfold ProofLib.Arm64.V4.evalSimdTwoRegMiscVal
  have hc : (!false && 0#5 == 0#5 && 0#2 != 3#2) = true := by decide +kernel
  simp only [hc, ↓reduceIte, Option.some.injEq]
  have hdo (x : BitVec 64) :
      (do
        let __s ←
          forIn [:64 / 8 <<< (0#2).toNat] 0#64 fun i __s =>
            pure (ForInStep.yield (__s |||
              (x >>> (i * 8 <<< (0#2).toNat) &&& 1#64 <<< (8 <<< (0#2).toNat) - 1#64) <<<
                ((64 / 8 <<< (0#2).toNat - 1 - i) * 8 <<< (0#2).toNat)))
        pure __s : Id (BitVec 64)).run = Arm64.rev64 x := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hrange : List.range' [:64 / 8 <<< (0#2).toNat].start [:64 / 8 <<< (0#2).toNat].size
        [:64 / 8 <<< (0#2).toNat].step = [0, 1, 2, 3, 4, 5, 6, 7] := by decide +kernel
    rw [hrange]
    have h8' : 8 <<< (0#2).toNat = 8 := by decide +kernel
    simp only [h8', List.forIn_cons, List.forIn_nil, pure, bind, Id.run]
    unfold Arm64.rev64
    bv_solve
  simp only [bind_pure]
  rw [hdo (BitVec.extractLsb' 64 64 v), hdo (BitVec.truncate 64 v)]
  apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
  rw [AtomSep.Pure.lane8_simdRev64_8 v hi]
  interval_cases i <;> (simp only [AtomSep.Pure.lane8, Arm64.rev64]; bv_solve)

private theorem wpOps_isaRaw_rev64_16b {A : ProofLib.V4.V4Arch SepProp}
    [ProofLib.Arm64.V5.HasArm64Raw A] {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (AtomSep.Pure.simdRev64_8 vn) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 1280 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_simd_eval1 (id := 1280) (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hIns (arm64RawSimdEval_rev64_16b vn) hCont

private theorem mask60_of_ge32 {b : BitVec 8}
    (h : decide (32#32 ≤ b.zeroExtend 32 &&& 127#32) = true) :
    (b &&& 0x60#8 == 0#8) = false := by
  rw [← bv8_7f_lt_32_eq_mask60, show BitVec.truncate 32 127#64 = 127#32 from rfl,
      show BitVec.truncate 32 32#64 = 32#32 from rfl, decide_eq_false_iff_not, BitVec.lt_def]
  rw [decide_eq_true_iff, BitVec.le_def] at h; omega

private theorem mask60_of_lt32 {b : BitVec 8}
    (h : decide (32#32 ≤ b.zeroExtend 32 &&& 127#32) = false) :
    (b &&& 0x60#8 == 0#8) = true := by
  rw [← bv8_7f_lt_32_eq_mask60, show BitVec.truncate 32 127#64 = 127#32 from rfl,
      show BitVec.truncate 32 32#64 = 32#32 from rfl, decide_eq_true_iff, BitVec.lt_def]
  rw [decide_eq_false_iff_not, BitVec.le_def] at h; omega

private theorem ptsTo_split32_pairQ (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen : bs.length = 32) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗
       ptsToU128 (p + 16#64) dq (word128OfBytesLE bs 16)) := by
  unfold ptsToU128
  conv_lhs => rw [← leBytes128_pair32 hlen]
  rw [ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.Pure.leBytes128_length]

private theorem word128_eq_of_slice_eq {bs1 bs2 : List (BitVec 8)} {o1 o2 : Nat}
    (h1 : o1 + 16 ≤ bs1.length) (h2 : o2 + 16 ≤ bs2.length)
    (heq : (bs1.drop o1).take 16 = (bs2.drop o2).take 16) :
    word128OfBytesLE bs1 o1 = word128OfBytesLE bs2 o2 := by
  rw [← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE bs1 o1),
      ← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE bs2 o2),
      AtomSep.Pure.leBytes128_word128OfBytesLE h1,
      AtomSep.Pure.leBytes128_word128OfBytesLE h2, heq]

private theorem ptsTo_split64_quadQ (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen : bs.length = 64) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗
       ptsToU128 (p + 16#64) dq (word128OfBytesLE bs 16) ∗
       ptsToU128 (p + 32#64) dq (word128OfBytesLE bs 32) ∗
       ptsToU128 (p + 48#64) dq (word128OfBytesLE bs 48)) := by
  have hl1 : (bs.take 32).length = 32 := by simp [hlen]
  have hl2 : (bs.drop 32).length = 32 := by simp [hlen]
  conv_lhs => rw [← List.take_append_drop 32 bs]
  rw [ptsTo_append (by omega), hl1,
      ptsTo_split32_pairQ p dq (bs.take 32) hl1,
      ptsTo_split32_pairQ (p + 32#64) dq (bs.drop 32) hl2]
  have h0 : word128OfBytesLE (bs.take 32) 0 = word128OfBytesLE bs 0 :=
    word128_eq_of_slice_eq (by omega) (by omega) (by simp [List.take_take])
  have h16 : word128OfBytesLE (bs.take 32) 16 = word128OfBytesLE bs 16 :=
    word128_eq_of_slice_eq (by omega) (by omega) (by simp [List.drop_take, List.take_take])
  have h32 : word128OfBytesLE (bs.drop 32) 0 = word128OfBytesLE bs 32 :=
    word128_eq_of_slice_eq (by omega) (by omega) (by simp)
  have h48 : word128OfBytesLE (bs.drop 32) 16 = word128OfBytesLE bs 48 :=
    word128_eq_of_slice_eq (by omega) (by omega) (by simp [List.drop_drop])
  rw [h0, h16, h32, h48]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem ptsTo_split160_10Q (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen : bs.length = 160) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗
       ptsToU128 (p + 16#64) dq (word128OfBytesLE bs 16) ∗
       ptsToU128 (p + 32#64) dq (word128OfBytesLE bs 32) ∗
       ptsToU128 (p + 48#64) dq (word128OfBytesLE bs 48) ∗
       ptsToU128 (p + 64#64) dq (word128OfBytesLE bs 64) ∗
       ptsToU128 (p + 80#64) dq (word128OfBytesLE bs 80) ∗
       ptsToU128 (p + 96#64) dq (word128OfBytesLE bs 96) ∗
       ptsToU128 (p + 112#64) dq (word128OfBytesLE bs 112) ∗
       ptsToU128 (p + 128#64) dq (word128OfBytesLE bs 128) ∗
       ptsToU128 (p + 144#64) dq (word128OfBytesLE bs 144)) := by
  have hl1 : (bs.take 64).length = 64 := by simp [hlen]
  have hl2 : ((bs.drop 64).take 64).length = 64 := by simp [hlen]
  have hl3 : ((bs.drop 64).drop 64).length = 32 := by simp [hlen]
  conv_lhs => rw [← List.take_append_drop 64 bs]
  rw [ptsTo_append (by simp [hlen]), hl1, ptsTo_split64_quadQ p dq _ hl1]
  conv_lhs => enter [2]; rw [← List.take_append_drop 64 (bs.drop 64),
    ptsTo_append (by simp [hlen]), hl2,
    ptsTo_split64_quadQ (p + 64#64) dq _ hl2,
    ptsTo_split32_pairQ (p + 64#64 + 64#64) dq _ hl3]
  have hwt (off : Nat) (ho : off + 16 ≤ 64) :
      word128OfBytesLE (bs.take 64) off = word128OfBytesLE bs off :=
    word128_eq_of_slice_eq (by omega) (by omega)
      (by rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)])
  have hwm (off : Nat) (ho : off + 16 ≤ 64) :
      word128OfBytesLE ((bs.drop 64).take 64) off = word128OfBytesLE bs (64 + off) :=
    word128_eq_of_slice_eq (by omega) (by omega)
      (by rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop])
  have hwr (off : Nat) (ho : off + 16 ≤ 32) :
      word128OfBytesLE ((bs.drop 64).drop 64) off = word128OfBytesLE bs (128 + off) :=
    word128_eq_of_slice_eq (by omega) (by omega)
      (by rw [List.drop_drop, List.drop_drop, show 64 + (64 + off) = 128 + off by omega])
  rw [hwt 0 (by omega), hwt 16 (by omega), hwt 32 (by omega), hwt 48 (by omega),
      hwm 0 (by omega), hwm 16 (by omega), hwm 32 (by omega), hwm 48 (by omega),
      hwr 0 (by omega), hwr 16 (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem ptsTo_split128_8Q (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen : bs.length = 128) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗
       ptsToU128 (p + 16#64) dq (word128OfBytesLE bs 16) ∗
       ptsToU128 (p + 32#64) dq (word128OfBytesLE bs 32) ∗
       ptsToU128 (p + 48#64) dq (word128OfBytesLE bs 48) ∗
       ptsToU128 (p + 64#64) dq (word128OfBytesLE bs 64) ∗
       ptsToU128 (p + 80#64) dq (word128OfBytesLE bs 80) ∗
       ptsToU128 (p + 96#64) dq (word128OfBytesLE bs 96) ∗
       ptsToU128 (p + 112#64) dq (word128OfBytesLE bs 112)) := by
  have hl1 : (bs.take 64).length = 64 := by simp [hlen]
  have hl2 : (bs.drop 64).length = 64 := by simp [hlen]
  conv_lhs => rw [← List.take_append_drop 64 bs]
  rw [ptsTo_append (by omega), hl1,
      ptsTo_split64_quadQ p dq _ hl1,
      ptsTo_split64_quadQ (p + 64#64) dq _ hl2]
  have hwt (off : Nat) (ho : off + 16 ≤ 64) :
      word128OfBytesLE (bs.take 64) off = word128OfBytesLE bs off :=
    word128_eq_of_slice_eq (by omega) (by omega)
      (by rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)])
  have hwd (off : Nat) (ho : off + 16 ≤ 64) :
      word128OfBytesLE (bs.drop 64) off = word128OfBytesLE bs (64 + off) :=
    word128_eq_of_slice_eq (by omega) (by omega) (by rw [List.drop_drop])
  rw [hwt 0 (by omega), hwt 16 (by omega), hwt 32 (by omega), hwt 48 (by omega),
      hwd 0 (by omega), hwd 16 (by omega), hwd 32 (by omega), hwd 48 (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem ptsTo_split112_7Q (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen : bs.length = 112) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗
       ptsToU128 (p + 16#64) dq (word128OfBytesLE bs 16) ∗
       ptsToU128 (p + 32#64) dq (word128OfBytesLE bs 32) ∗
       ptsToU128 (p + 48#64) dq (word128OfBytesLE bs 48) ∗
       ptsToU128 (p + 64#64) dq (word128OfBytesLE bs 64) ∗
       ptsToU128 (p + 80#64) dq (word128OfBytesLE bs 80) ∗
       ptsToU128 (p + 96#64) dq (word128OfBytesLE bs 96)) := by
  have hl1 : (bs.take 64).length = 64 := by simp [hlen]
  have hl2a : ((bs.drop 64).take 32).length = 32 := by simp [hlen]
  have hl2b : ((bs.drop 64).drop 32).length = 16 := by simp [hlen]
  conv_lhs => rw [← List.take_append_drop 64 bs]
  rw [ptsTo_append (by simp [hlen]), hl1, ptsTo_split64_quadQ p dq _ hl1]
  conv_lhs => enter [2]; rw [← List.take_append_drop 32 (bs.drop 64),
    ptsTo_append (by rw [hl2a, hl2b]; omega), hl2a,
    ptsTo_split32_pairQ (p + 64#64) dq _ hl2a]
  have hwt (off : Nat) (ho : off + 16 ≤ 64) :
      word128OfBytesLE (bs.take 64) off = word128OfBytesLE bs off :=
    word128_eq_of_slice_eq (by omega) (by omega)
      (by rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)])
  have hwd (off : Nat) (ho : off + 16 ≤ 32) :
      word128OfBytesLE ((bs.drop 64).take 32) off = word128OfBytesLE bs (64 + off) :=
    word128_eq_of_slice_eq (by omega) (by omega)
      (by rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop])
  have hlast : ptsTo (p + 64#64 + 32#64) dq ((bs.drop 64).drop 32) =
      ptsToU128 (p + 96#64) dq (word128OfBytesLE bs 96) := by
    unfold ptsToU128
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        List.drop_drop, show 64 + 32 = 96 from rfl,
        List.take_of_length_le (by simp [hlen]), BitVec.add_assoc]; rfl
  rw [hwt 0 (by omega), hwt 16 (by omega), hwt 32 (by omega), hwt 48 (by omega),
      hwd 0 (by omega), hwd 16 (by omega), hlast]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem simdRev64_8_pair (w0 w1 : BitVec 64) :
    leBytes128 (AtomSep.Pure.simdRev64_8 (word128OfBytesLE (leBytes64 w0 ++ leBytes64 w1) 0)) =
      toBEBytes 8 w0 ++ toBEBytes 8 w1 := by
  have hv : word128OfBytesLE (leBytes64 w0 ++ leBytes64 w1) 0 = w1 ++ w0 := by
    rw [← AtomSep.Pure.leBytes128_append w1 w0, AtomSep.Pure.word128OfBytesLE_leBytes128]
  rw [hv]
  have hrev : AtomSep.Pure.simdRev64_8 (w1 ++ w0) = Arm64.rev64 w1 ++ Arm64.rev64 w0 := by
    apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
    rw [AtomSep.Pure.lane8_simdRev64_8 _ hi]
    interval_cases i <;> (simp only [AtomSep.Pure.lane8, Arm64.rev64]; bv_solve)
  rw [hrev, AtomSep.Pure.leBytes128_append,
      leBytes64_rev64_eq_toBEBytes_8, leBytes64_rev64_eq_toBEBytes_8]

private theorem sha512State_rev64_quad (st : List.Vector (BitVec 64) 8) :
    let s := sha512StateBytes st
    (leBytes128 (AtomSep.Pure.simdRev64_8 (word128OfBytesLE s 0)) ++
     leBytes128 (AtomSep.Pure.simdRev64_8 (word128OfBytesLE s 16))) ++
    (leBytes128 (AtomSep.Pure.simdRev64_8 (word128OfBytesLE s 32)) ++
     leBytes128 (AtomSep.Pure.simdRev64_8 (word128OfBytesLE s 48))) =
      st.toList.flatMap (toBEBytes 8) := by
  rcases st with ⟨l, hl⟩
  rcases l with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; simp at hl; done)
  dsimp only
  have hsb : sha512StateBytes ⟨[w0, w1, w2, w3, w4, w5, w6, w7], hl⟩ =
      (leBytes64 w0 ++ leBytes64 w1) ++ (leBytes64 w2 ++ leBytes64 w3) ++
      (leBytes64 w4 ++ leBytes64 w5) ++ (leBytes64 w6 ++ leBytes64 w7) := by
    simp [sha512StateBytes, List.append_assoc]
  rw [hsb]
  have hp (a b : BitVec 64) : (leBytes64 a ++ leBytes64 b).length = 16 := rfl
  have h0 : word128OfBytesLE ((leBytes64 w0 ++ leBytes64 w1) ++ (leBytes64 w2 ++ leBytes64 w3) ++
      (leBytes64 w4 ++ leBytes64 w5) ++ (leBytes64 w6 ++ leBytes64 w7)) 0 =
      word128OfBytesLE (leBytes64 w0 ++ leBytes64 w1) 0 :=
    word128_eq_of_slice_eq (by simp [hp]) (by simp [hp]) (by
      rw [List.drop_zero, List.drop_zero, List.append_assoc, List.append_assoc,
          List.take_append_of_le_length (by rw [hp])])
  have h16 : word128OfBytesLE ((leBytes64 w0 ++ leBytes64 w1) ++ (leBytes64 w2 ++ leBytes64 w3) ++
      (leBytes64 w4 ++ leBytes64 w5) ++ (leBytes64 w6 ++ leBytes64 w7)) 16 =
      word128OfBytesLE (leBytes64 w2 ++ leBytes64 w3) 0 :=
    word128_eq_of_slice_eq (by simp [hp]) (by simp [hp]) (by
      rw [List.drop_zero, List.append_assoc, List.append_assoc,
          List.drop_append_of_le_length (by rw [hp]), List.drop_eq_nil_of_le (by rw [hp]),
          List.nil_append, List.take_append_of_le_length (by rw [hp])])
  have h32 : word128OfBytesLE ((leBytes64 w0 ++ leBytes64 w1) ++ (leBytes64 w2 ++ leBytes64 w3) ++
      (leBytes64 w4 ++ leBytes64 w5) ++ (leBytes64 w6 ++ leBytes64 w7)) 32 =
      word128OfBytesLE (leBytes64 w4 ++ leBytes64 w5) 0 :=
    word128_eq_of_slice_eq (by simp [hp]) (by simp [hp]) (by
      rw [List.drop_zero, List.append_assoc, List.drop_append_of_le_length (by simp [hp]),
          List.drop_eq_nil_of_le (by simp [hp]), List.nil_append,
          List.take_append_of_le_length (by rw [hp])])
  have h48 : word128OfBytesLE ((leBytes64 w0 ++ leBytes64 w1) ++ (leBytes64 w2 ++ leBytes64 w3) ++
      (leBytes64 w4 ++ leBytes64 w5) ++ (leBytes64 w6 ++ leBytes64 w7)) 48 =
      word128OfBytesLE (leBytes64 w6 ++ leBytes64 w7) 0 :=
    word128_eq_of_slice_eq (by simp [hp]) (by simp [hp]) (by
      rw [List.drop_zero, List.drop_append_of_le_length (by simp [hp]),
          List.drop_eq_nil_of_le (by simp [hp]), List.nil_append])
  rw [h0, h16, h32, h48, simdRev64_8_pair, simdRev64_8_pair, simdRev64_8_pair, simdRev64_8_pair]
  simp [List.append_assoc]

private theorem ret_pure_frame {P Q R : SepProp} {φ : Prop} (hφ : φ) (h : P ⊢ Q ∗ R) :
    P ⊢ (⌜φ⌝ ∗ Q) ∗ R :=
  Entails.trans h (AtomSep.sepConj_mono_left R (pure_sepConj_intro_left hφ Entails.rfl))

private theorem bupd_demote_and_frame {P Q R F : SepProp} {a : BitVec 64} {bs : List (BitVec 8)}
    {n : Nat} {φ : Prop} (hlen : bs.length = n) (hφ : φ)
    (h1 : P ⊢ ptsTo a .full bs ∗ R)
    (h2 : (ptsToUninit a n ∗ R) ⊢ Q ∗ F) :
    P ⊢ |==> ((⌜φ⌝ ∗ Q) ∗ F) :=
  Entails.trans (Entails.trans h1
    (Entails.trans (AtomSep.sepConj_mono_left R (by simpa [hlen] using AtomSep.ptsTo_uninit_of_full a bs))
      (AtomSep.bupd_frame_r _ _)))
    (AtomSep.bupd_mono (ret_pure_frame hφ h2))

private theorem ptsTo_encodeLE_w8 (p : BitVec 64) (v : BitVec 8) :
    ptsTo p .full (Val.encodeLE .w8 (.int .w8 v)) = ptsToU8 p .full v := by
  rw [ProofLib.V4.Tactics.val_encodeLE_w8]; rfl

private theorem ptsTo_encodeLE_w32 (p : BitVec 64) (v : BitVec 32) :
    ptsTo p .full (Val.encodeLE .w32 (.int .w32 v)) = ptsToU32 p .full v := by
  rw [ProofLib.V4.Tactics.val_encodeLE_w32]; rfl

private theorem ptsTo_encodeLE_w64 (p : BitVec 64) (v : BitVec 64) :
    ptsTo p .full (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 p .full v := by
  rw [ProofLib.V4.Tactics.val_encodeLE_w64]; rfl

private theorem ptsTo_encodeLE_w128 (p : BitVec 64) (v : BitVec 128) :
    ptsTo p .full (Val.encodeLE .w128 (.v128 v)) = ptsToU128 p .full v := by
  rw [ProofLib.V4.Tactics.val_encodeLE_w128]; rfl

private theorem ptsTo_leBytes64 (p : BitVec 64) (v : BitVec 64) :
    ptsTo p .full (leBytes64 v) = ptsToU64 p .full v := rfl

private theorem ptsTo_join_8x16 (p : BitVec 64) (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 128) :
    (ptsToU128 p .full v0 ∗
     ptsToU128 (p + 16#64) .full v1 ∗
     ptsToU128 (p + 32#64) .full v2 ∗
     ptsToU128 (p + 48#64) .full v3 ∗
     ptsToU128 (p + 64#64) .full v4 ∗
     ptsToU128 (p + 80#64) .full v5 ∗
     ptsToU128 (p + 96#64) .full v6 ∗
     ptsToU128 (p + 112#64) .full v7) =
    ptsTo p .full (leBytes128 v0 ++ leBytes128 v1 ++ leBytes128 v2 ++ leBytes128 v3 ++
      leBytes128 v4 ++ leBytes128 v5 ++ leBytes128 v6 ++ leBytes128 v7) := by
  have hl16 (v : BitVec 128) : (leBytes128 v).length = 16 := AtomSep.Pure.leBytes128_length v
  unfold ptsToU128
  simp only [List.append_assoc]
  rw [ptsTo_append (by simp [hl16]), ptsTo_append (by simp [hl16]),
      ptsTo_append (by simp [hl16]), ptsTo_append (by simp [hl16]),
      ptsTo_append (by simp [hl16]), ptsTo_append (by simp [hl16]),
      ptsTo_append (by simp [hl16])]
  simp [hl16, BitVec.add_assoc, BitVec.reduceAdd]

/-! ## 2. `P001` `PublicKey::verify_signature_for_multipart_message` via ProofLib V5 -/

private def verifySigMultipartSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr montgomeryToEdwardsSym
  | 1 => pl.symAddr edwardsCompressSym
  | 2 => pl.symAddr edwardsNegSym
  | 3 => pl.atomAddr sha512IvRoAtom.id
  | 4 => pl.symAddr "memcpy"
  | 5 => pl.symAddr sha512CompressSym
  | 6 => pl.symAddr "memset"
  | 7 => pl.symAddr scalarFromBytesModOrderWideSym
  | 8 => pl.symAddr scalarFromBytesModOrderSym
  | 9 => pl.symAddr edwardsDoubleScalarMulSym
  | 10 => pl.atomAddr ctEqAtom.id
  | 11 => pl.atomAddr publicKeyVerifySigMultipartAtom.id
  | _ => 0#64

private def verifySigMultipartStackOf : SymId → Nat
  | 11 => 9440
  | _ => 8192

private def verifySigMultipartExt (pl : LinkPlacement)
    (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop) (sha512Inv : SepProp) : Arm64EnvCtx :=
  let e0 := Arm64EnvCtx.empty (verifySigMultipartSymAddr pl) protoVerifySigMultipart_ccTable
  let e1 := e0.withCallFam 0 1
    (fun (p : BitVec 64 × BitVec 64 × Dfrac × List.Vector (BitVec 8) 32 × BitVec 8) =>
      let spec := montToEdRelCallSpec Rep 4096 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
      mkV4SretSpec 1 2 (fun s xs => spec.pre (setSretArgs s xs))
        (fun s xs => spec.post (setSretArgs s xs) default))
  let e2 := e1.withCallFam 1 2
    (fun (p : BitVec 64 × BitVec 64 × Dfrac × List.Vector (BitVec 8) 160 × EdPoint) =>
      let spec := edCompressRelCallSpec Rep 4096 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
      mkV4SretSpec 2 1 (fun s xs => spec.pre (setSretArgs s xs))
        (fun s xs => spec.post (setSretArgs s xs) default))
  let e3 := e2.withCallFam 2 2
    (fun (p : BitVec 64 × BitVec 64 × List.Vector (BitVec 8) 160 × EdPoint) =>
      let spec := edNegRelCallSpec Rep 2048 p.1 p.2.1 p.2.2.1 p.2.2.2
      mkV4SretSpec 2 1 (fun s xs => spec.pre (setSretArgs s xs))
        (fun s xs => spec.post (setSretArgs s xs) default))
  let e4 := e3.withCallFam 4 3
    (fun (p : Dfrac × List (BitVec 8)) =>
      let spec := memcpyUninitSpec p.1 p.2
      mkV4GprSpec 3 3 1 (fun xs => spec.pre (setGprArgs xs))
        (fun xs rs => spec.post (setGprArgs xs) (setGprRet rs)))
  let e5 := e4.withCallFam 5 4
    (fun (p : BitVec 64 × BitVec 64 × Dfrac × List.Vector (BitVec 64) 8 × Nat × List (BitVec 8)) =>
      let spec := sha512CompressBlocksCallSpec 4096 sha512Inv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
      mkV4GprSpec 4 3 0 (fun xs => spec.pre (setGprArgs xs))
        (fun xs _ => spec.post (setGprArgs xs) default))
  let e6 := e5.withCall 6 3
    (mkV4GprSpec 3 3 1 (fun xs => memsetUninitSpec.pre (setGprArgs xs))
      (fun xs rs => memsetUninitSpec.post (setGprArgs xs) (setGprRet rs)))
  let e7 := e6.withCallFam 7 2
    (fun (p : BitVec 64 × BitVec 64 × Dfrac × List.Vector (BitVec 8) 64) =>
      let spec := scalarWideVecCallSpec 4096 p.1 p.2.1 p.2.2.1 p.2.2.2
      mkV4SretSpec 2 1 (fun s xs => spec.pre (setSretArgs s xs))
        (fun s xs => spec.post (setSretArgs s xs) default))
  let e8 := e7.withCallFam 8 2
    (fun (p : BitVec 64 × BitVec 64 × List.Vector (BitVec 8) 32) =>
      let spec := scalarModVecCallSpec 2048 p.1 p.2.1 p.2.2
      mkV4SretSpec 2 1 (fun s xs => spec.pre (setSretArgs s xs))
        (fun s xs => spec.post (setSretArgs s xs) default))
  let e9 := e8.withCallFam 9 5
    (fun (p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × Dfrac ×
        List.Vector (BitVec 8) 32 × List.Vector (BitVec 8) 160 × EdPoint × List.Vector (BitVec 8) 32) =>
      let spec := edDsmbRelCallSpec Rep 8192 p.1 p.2.1 p.2.2.1 p.2.2.2.1
        p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2
      mkV4SretSpec 5 3 (fun s xs => spec.pre (setSretArgs s xs))
        (fun s xs => spec.post (setSretArgs s xs) default))
  e9.withCallFam 10 6
    (fun (p : BitVec 64 × BitVec 64 × Dfrac × Dfrac × List (BitVec 8) × List (BitVec 8)) =>
      let spec := ctEq32Spec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
      mkV4GprSpec 6 2 1 (fun xs => spec.pre (setGprArgs xs))
        (fun xs rs => spec.post (setGprArgs xs) (setGprRet rs)))

private def verifySigMultipartProg : MidProg :=
  MidProg.add MidProg.empty 11
    { fn := protoVerifySigMultipart_l1, cc := 0,
      abPred := FrameChunksAbLayout protoVerifySigMultipart_hints.frameSize protoVerifySigMultipart_hints.chunks }

private theorem extCall_mont (pl : LinkPlacement)
    (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop) (sha512Inv : SepProp)
    (uPtr sretPtr : BitVec 64) (dqU : Dfrac) (u : List.Vector (BitVec 8) 32) (sign : BitVec 8) :
    (verifySigMultipartExt pl Rep sha512Inv).calls 0 1
      (mkV4SretSpec 1 2
        (fun s xs => (montToEdRelCallSpec Rep 4096 uPtr sretPtr dqU u sign).pre (setSretArgs s xs))
        (fun s xs => (montToEdRelCallSpec Rep 4096 uPtr sretPtr dqU u sign).post (setSretArgs s xs) default)) := by
  unfold verifySigMultipartExt
  exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Or.inr (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
        (Arm64EnvCtx.withCallFam_self _ _ _ _ (uPtr, sretPtr, dqU, u, sign))))))))))

private theorem extCall_compress (pl : LinkPlacement)
    (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop) (sha512Inv : SepProp)
    (ptPtr sretPtr : BitVec 64) (dq : Dfrac) (pt : List.Vector (BitVec 8) 160) (P : EdPoint) :
    (verifySigMultipartExt pl Rep sha512Inv).calls 1 2
      (mkV4SretSpec 2 1
        (fun s xs => (edCompressRelCallSpec Rep 4096 ptPtr sretPtr dq pt P).pre (setSretArgs s xs))
        (fun s xs => (edCompressRelCallSpec Rep 4096 ptPtr sretPtr dq pt P).post (setSretArgs s xs) default)) := by
  unfold verifySigMultipartExt
  exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Or.inr (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCallFam_prev
        (Arm64EnvCtx.withCallFam_self _ _ _ _ (ptPtr, sretPtr, dq, pt, P)))))))))

private theorem extCall_neg (pl : LinkPlacement)
    (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop) (sha512Inv : SepProp)
    (ptPtr sretPtr : BitVec 64) (pt : List.Vector (BitVec 8) 160) (P : EdPoint) :
    (verifySigMultipartExt pl Rep sha512Inv).calls 2 2
      (mkV4SretSpec 2 1
        (fun s xs => (edNegRelCallSpec Rep 2048 ptPtr sretPtr pt P).pre (setSretArgs s xs))
        (fun s xs => (edNegRelCallSpec Rep 2048 ptPtr sretPtr pt P).post (setSretArgs s xs) default)) := by
  unfold verifySigMultipartExt
  exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Or.inr (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCallFam_self _ _ _ _ (ptPtr, sretPtr, pt, P))))))))

private theorem extCall_memcpy (pl : LinkPlacement)
    (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop) (sha512Inv : SepProp)
    (dq : Dfrac) (srcBs : List (BitVec 8)) :
    (verifySigMultipartExt pl Rep sha512Inv).calls 4 3
      (mkV4GprSpec 3 3 1
        (fun xs => (memcpyUninitSpec dq srcBs).pre (setGprArgs xs))
        (fun xs rs => (memcpyUninitSpec dq srcBs).post (setGprArgs xs) (setGprRet rs))) := by
  unfold verifySigMultipartExt
  exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Or.inr (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCallFam_self _ _ _ _ (dq, srcBs)))))))

private theorem extCall_sha512 (pl : LinkPlacement)
    (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop) (sha512Inv : SepProp)
    (stPtr blkPtr : BitVec 64) (dqBlk : Dfrac) (st : List.Vector (BitVec 64) 8)
    (n : Nat) (bs : List (BitVec 8)) :
    (verifySigMultipartExt pl Rep sha512Inv).calls 5 4
      (mkV4GprSpec 4 3 0
        (fun xs => (sha512CompressBlocksCallSpec 4096 sha512Inv stPtr blkPtr dqBlk st n bs).pre (setGprArgs xs))
        (fun xs _ => (sha512CompressBlocksCallSpec 4096 sha512Inv stPtr blkPtr dqBlk st n bs).post (setGprArgs xs) default)) := by
  unfold verifySigMultipartExt
  exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Or.inr
      (Arm64EnvCtx.withCallFam_self _ _ _ _ (stPtr, blkPtr, dqBlk, st, n, bs))))))

private theorem extCall_memset (pl : LinkPlacement)
    (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop) (sha512Inv : SepProp) :
    (verifySigMultipartExt pl Rep sha512Inv).calls 6 3
      (mkV4GprSpec 3 3 1
        (fun xs => memsetUninitSpec.pre (setGprArgs xs))
        (fun xs rs => memsetUninitSpec.post (setGprArgs xs) (setGprRet rs))) := by
  unfold verifySigMultipartExt
  exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Or.inl ⟨rfl, rfl, rfl⟩))))

private theorem extCall_scalarWide (pl : LinkPlacement)
    (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop) (sha512Inv : SepProp)
    (inPtr sretPtr : BitVec 64) (dq : Dfrac) (a : List.Vector (BitVec 8) 64) :
    (verifySigMultipartExt pl Rep sha512Inv).calls 7 2
      (mkV4SretSpec 2 1
        (fun s xs => (scalarWideVecCallSpec 4096 inPtr sretPtr dq a).pre (setSretArgs s xs))
        (fun s xs => (scalarWideVecCallSpec 4096 inPtr sretPtr dq a).post (setSretArgs s xs) default)) := by
  unfold verifySigMultipartExt
  exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ _ _ _ (inPtr, sretPtr, dq, a))))

private theorem extCall_scalarMod (pl : LinkPlacement)
    (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop) (sha512Inv : SepProp)
    (inPtr sretPtr : BitVec 64) (a : List.Vector (BitVec 8) 32) :
    (verifySigMultipartExt pl Rep sha512Inv).calls 8 2
      (mkV4SretSpec 2 1
        (fun s xs => (scalarModVecCallSpec 2048 inPtr sretPtr a).pre (setSretArgs s xs))
        (fun s xs => (scalarModVecCallSpec 2048 inPtr sretPtr a).post (setSretArgs s xs) default)) := by
  unfold verifySigMultipartExt
  exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ _ _ _ (inPtr, sretPtr, a)))

private theorem extCall_dsmb (pl : LinkPlacement)
    (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop) (sha512Inv : SepProp)
    (aPtr ptPtr bPtr sretPtr : BitVec 64) (dqA dqPt dqB : Dfrac)
    (a : List.Vector (BitVec 8) 32) (pt : List.Vector (BitVec 8) 160) (P : EdPoint)
    (b : List.Vector (BitVec 8) 32) :
    (verifySigMultipartExt pl Rep sha512Inv).calls 9 5
      (mkV4SretSpec 5 3
        (fun s xs => (edDsmbRelCallSpec Rep 8192 aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b).pre (setSretArgs s xs))
        (fun s xs => (edDsmbRelCallSpec Rep 8192 aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b).post (setSretArgs s xs) default)) := by
  unfold verifySigMultipartExt
  exact Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ _ _ _ (aPtr, ptPtr, bPtr, sretPtr, dqA, dqPt, dqB, a, pt, P, b))

private theorem extCall_ctEq (pl : LinkPlacement)
    (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop) (sha512Inv : SepProp)
    (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (bsA bsB : List (BitVec 8)) :
    (verifySigMultipartExt pl Rep sha512Inv).calls 10 6
      (mkV4GprSpec 6 2 1
        (fun xs => (ctEq32Spec ptrA ptrB dqA dqB bsA bsB).pre (setGprArgs xs))
        (fun xs rs => (ctEq32Spec ptrA ptrB dqA dqB bsA bsB).post (setGprArgs xs) (setGprRet rs))) := by
  unfold verifySigMultipartExt
  exact Arm64EnvCtx.withCallFam_self _ _ _ _ (ptrA, ptrB, dqA, dqB, bsA, bsB)

private abbrev mpPost (sha512Inv : SepProp)
    (pkPtr partsPtr msgPtr sigPtr : BitVec 64) (dqPk dqParts dqMsg dqSig : Dfrac)
    (pk : PublicKey) (msgBs sigBs : List (BitVec 8))
    (ab : ProofLib.V4.AllocaId → BitVec 64) (rets : List Val) : SepProp :=
  |==> ((⌜(ab 0).toNat + 1152 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 1152 ∗ emp) ∗
    matchGprList 1 rets fun rs =>
      (publicKeyVerifySigMultipart1Spec sha512Inv pkPtr partsPtr msgPtr sigPtr
        dqPk dqParts dqMsg dqSig pk msgBs sigBs).post
        (setGprArgs [pkPtr, partsPtr, 1#64, sigPtr, BitVec.ofNat 64 sigBs.length])
        (setGprRet rs))

private abbrev mpWpBlk {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop) (sha512Inv : SepProp)
    (pkPtr partsPtr msgPtr sigPtr : BitVec 64) (dqPk dqParts dqMsg dqSig : Dfrac)
    (pk : PublicKey) (msgBs sigBs : List (BitVec 8))
    (ab : ProofLib.V4.AllocaId → BitVec 64) (blk : ProofLib.V4.BlockId) (args : List Val) : SepProp :=
  let ext := verifySigMultipartExt pl Rep sha512Inv
  let post := mpPost sha512Inv pkPtr partsPtr msgPtr sigPtr dqPk dqParts dqMsg dqSig pk msgBs sigBs ab
  wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased verifySigMultipartProg ext
    { tlsBase := 0#64 } (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 }
    protoVerifySigMultipart_l1 ab post post (fun o _ => onExit o) blk args

private theorem ptsToUninit_split128_8x16 (p : BitVec 64) :
    ptsToUninit p 128 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗
       ptsToUninit (p + 32#64) 16 ∗ ptsToUninit (p + 48#64) 16 ∗
       ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16 ∗
       ptsToUninit (p + 96#64) 16 ∗ ptsToUninit (p + 112#64) 16) := by
  have h1 : ptsToUninit p 128 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 112) :=
    ptsToUninit_add (addr := p) (m := 16) (n := 112) (by decide +kernel)
  have h2 : ptsToUninit (p + 16#64) 112 = (ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 16#64 + 16#64) 96) :=
    ptsToUninit_add (addr := p + 16#64) (m := 16) (n := 96) (by decide +kernel)
  have h3 : ptsToUninit (p + 32#64) 96 = (ptsToUninit (p + 32#64) 16 ∗ ptsToUninit (p + 32#64 + 16#64) 80) :=
    ptsToUninit_add (addr := p + 32#64) (m := 16) (n := 80) (by decide +kernel)
  have h4 : ptsToUninit (p + 48#64) 80 = (ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 48#64 + 16#64) 64) :=
    ptsToUninit_add (addr := p + 48#64) (m := 16) (n := 64) (by decide +kernel)
  have h5 : ptsToUninit (p + 64#64) 64 = (ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 64#64 + 16#64) 48) :=
    ptsToUninit_add (addr := p + 64#64) (m := 16) (n := 48) (by decide +kernel)
  have h6 : ptsToUninit (p + 80#64) 48 = (ptsToUninit (p + 80#64) 16 ∗ ptsToUninit (p + 80#64 + 16#64) 32) :=
    ptsToUninit_add (addr := p + 80#64) (m := 16) (n := 32) (by decide +kernel)
  have h7 : ptsToUninit (p + 96#64) 32 = (ptsToUninit (p + 96#64) 16 ∗ ptsToUninit (p + 96#64 + 16#64) 16) :=
    ptsToUninit_add (addr := p + 96#64) (m := 16) (n := 16) (by decide +kernel)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h2 h3 h4 h5 h6 h7
  rw [h1, h2, h3, h4, h5, h6, h7]

private theorem ptsToUninit_split160_10x16 (p : BitVec 64) :
    ptsToUninit p 160 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗
       ptsToUninit (p + 32#64) 16 ∗ ptsToUninit (p + 48#64) 16 ∗
       ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16 ∗
       ptsToUninit (p + 96#64) 16 ∗ ptsToUninit (p + 112#64) 16 ∗
       ptsToUninit (p + 128#64) 16 ∗ ptsToUninit (p + 144#64) 16) := by
  have h1 : ptsToUninit p 160 = (ptsToUninit p 128 ∗ ptsToUninit (p + 128#64) 32) :=
    ptsToUninit_add (addr := p) (m := 128) (n := 32) (by decide +kernel)
  have h2 : ptsToUninit (p + 128#64) 32 =
      (ptsToUninit (p + 128#64) 16 ∗ ptsToUninit (p + 128#64 + 16#64) 16) :=
    ptsToUninit_add (addr := p + 128#64) (m := 16) (n := 16) (by decide +kernel)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h2
  rw [h1, ptsToUninit_split128_8x16 p, h2]
  simp only [sepConj_assoc]

private theorem ct_eq_v5_ret_to_bool (b : Bool) :
    BitVec.zeroExtend 64
      (if (BitVec.truncate 32 (if b then 1#64 else 0#64) &&& 255#32 == 0#32) = true
       then 0#32 else 1#32) =
    if b then 1#64 else 0#64 := by
  cases b <;> decide +kernel

private theorem verify_sig_mp_b15
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop} {sha512Inv : SepProp}
    {pkPtr partsPtr msgPtr sigPtr : BitVec 64} {dqPk dqParts dqMsg dqSig : Dfrac}
    {pk : PublicKey} {msgBs sigBs : List (BitVec 8)}
    {ab : ProofLib.V4.AllocaId → BitVec 64}
    {Apt : EdPoint} {pt ptNeg : List.Vector (BitVec 8) 160}
    {buf128 pad1040 : List (BitVec 8)}
    {stMid stFin : List.Vector (BitVec 64) 8}
    (hab0_bnd : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (hab0_al8 : (ab 0).toNat % 8 = 0)
    (hpk_bnd : pkPtr.toNat + 32 ≤ 2 ^ 64)
    (hsig_bnd : sigPtr.toNat + sigBs.length ≤ 2 ^ 64)
    (hsig64 : sigBs.length = 64)
    (hlift : montLiftEd pk.bytes ((sigBs.getD 63 0#8) >>> 7) = some Apt)
    (hm60 : (sigBs.getD 63 0#8 &&& 0x60#8 == 0#8) = true)
    (hRepNeg : Rep ptNeg (edNeg Apt))
    (hbuf128_len : buf128.length = 128)
    (hpad1040_len : pad1040.length = 32) :
    let data := sigBs.take 32 ++ encodeEd Apt ++ msgBs
    let nblk := data.length / 128
    let sClamped := (sigBs.drop 32).take 31 ++ [sigBs.getD 63 0#8 &&& 0x7f#8]
    let hNat := leBytesToNat (sha512DigestBytes data) % edOrderL
    let sNat := leBytesToNat sClamped % edOrderL
    (ptsToU32 (ab 0) .full 0#32 ∗
     ptsToU32 (ab 0 + 4#64) .full ((sigBs.getD 63 0#8).zeroExtend 32 &&& 0x7f#32) ∗
     ptsToU64 (ab 0 + 8#64) .full sigPtr ∗
     ptsTo (ab 0 + 16#64) .full pk.bytes.toList ∗
     ptsTo (ab 0 + 48#64) .full pt.toList ∗
     ptsToUninit (ab 0 + 208#64) 160 ∗
     ptsTo (ab 0 + 368#64) .full (encodeEd Apt) ∗
     ptsTo (ab 0 + 400#64) .full ptNeg.toList ∗
     ptsTo (ab 0 + 560#64) .full buf128 ∗
     ptsTo (ab 0 + 688#64) .full (sha512StateBytes stMid) ∗
     ptsToU128 (ab 0 + 752#64) .full (0#64 ++ BitVec.ofNat 64 nblk) ∗
     ptsTo (ab 0 + 768#64) .full (natToLeBytes 32 hNat) ∗
     ptsToUninit (ab 0 + 800#64) 32 ∗
     ptsToU128 (ab 0 + 832#64) .full 0#128 ∗
     ptsToU128 (ab 0 + 848#64) .full 0#128 ∗
     ptsToU128 (ab 0 + 864#64) .full 0#128 ∗
     ptsToU128 (ab 0 + 880#64) .full 0#128 ∗
     ptsToU128 (ab 0 + 896#64) .full 0#128 ∗
     ptsToU128 (ab 0 + 912#64) .full 0#128 ∗
     ptsToU128 (ab 0 + 928#64) .full (word128OfBytesLE (sha512StateBytes stFin) 0) ∗
     ptsToU128 (ab 0 + 944#64) .full (word128OfBytesLE (sha512StateBytes stFin) 16) ∗
     ptsToU128 (ab 0 + 960#64) .full (word128OfBytesLE (sha512StateBytes stFin) 32) ∗
     ptsToU128 (ab 0 + 976#64) .full (word128OfBytesLE (sha512StateBytes stFin) 48) ∗
     ptsToU128 (ab 0 + 992#64) .full (0#64 ++ BitVec.ofNat 64 nblk) ∗
     ptsTo (ab 0 + 1008#64) .full (natToLeBytes 32 sNat) ∗
     ptsTo (ab 0 + 1040#64) .full pad1040 ∗
     ptsToU128 (ab 0 + 1072#64) .full 0#128 ∗
     ptsToU128 (ab 0 + 1088#64) .full 0#128 ∗
     ptsToU128 (ab 0 + 1104#64) .full 0#128 ∗
     ptsToU128 (ab 0 + 1120#64) .full 0#128 ∗
     ptsToUninit (ab 0 + 1136#64) 16 ∗
     ptsTo pkPtr dqPk pk.bytes.toList ∗
     ptsTo partsPtr dqParts (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
     ptsTo msgPtr dqMsg msgBs ∗
     ptsTo sigPtr dqSig sigBs ∗
     sha512Inv) ⊢
      mpWpBlk (onExit := onExit) pl Rep sha512Inv pkPtr partsPtr msgPtr sigPtr
        dqPk dqParts dqMsg dqSig pk msgBs sigBs ab 15
        [.int .w64 sigPtr, .int .w64 (ab 0 + 1152#64)] := by
  intro data nblk sClamped hNat sNat
  have hpk_len : pk.bytes.toList.length = 32 := pk.bytes.toList_length
  have hpt_len : pt.toList.length = 160 := pt.toList_length
  have hcapR_len : (sigBs.take 32).length = 32 := by simp [hsig64]
  have hcapA_len : (encodeEd Apt).length = 32 := by unfold encodeEd; simp [natToLeBytes]
  have hscl_len : sClamped.length = 32 := by simp [sClamped, hsig64]
  dsimp only [mpWpBlk]
  prog_enter
  prog_steps_block
  have h832_128_join := ptsTo_join_8x16 (ab 0 + 832#64)
    0#128 0#128 0#128 0#128 0#128 0#128
    (word128OfBytesLE (sha512StateBytes stFin) 0)
    (word128OfBytesLE (sha512StateBytes stFin) 16)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h832_128_join
  have h832_len128 : (leBytes128 0#128 ++ leBytes128 0#128 ++ leBytes128 0#128 ++
      leBytes128 0#128 ++ leBytes128 0#128 ++ leBytes128 0#128 ++
      leBytes128 (word128OfBytesLE (sha512StateBytes stFin) 0) ++
      leBytes128 (word128OfBytesLE (sha512StateBytes stFin) 16)).length = 128 := by
    simp [AtomSep.Pure.leBytes128_length]
  sep_rw [h832_128_join]
  set hVec : List.Vector (BitVec 8) 32 := ⟨natToLeBytes 32 hNat, by simp [natToLeBytes]⟩
  set sRedVec : List.Vector (BitVec 8) 32 := ⟨natToLeBytes 32 sNat, by simp [natToLeBytes]⟩
  have h768_32 : (ab 0 + 768#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have h400_al : (ab 0 + 400#64).toNat % 8 = 0 := by bv_omega
  have h400_160 : (ab 0 + 400#64).toNat + 160 ≤ 2 ^ 64 := by bv_omega
  have h1008_32 : (ab 0 + 1008#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have h800_al : (ab 0 + 800#64).toNat % 8 = 0 := by bv_omega
  have h800_160 : (ab 0 + 800#64).toNat + 160 ≤ 2 ^ 64 := by bv_omega
  have hh_mod := leBytesToNat_natToLeBytes_mod_edOrderL (leBytesToNat (sha512DigestBytes data))
  have hs_mod := leBytesToNat_natToLeBytes_mod_edOrderL (leBytesToNat sClamped)
  have hcall_dsmb := extCall_dsmb pl Rep sha512Inv (ab 0 + 768#64) (ab 0 + 400#64) (ab 0 + 1008#64)
    (ab 0 + 800#64) .full .full .full hVec ptNeg (edNeg Apt) sRedVec
  have h800_uninit : ptsToUninit (ab 0 + 800#64) 160 =
      (ptsToUninit (ab 0 + 800#64) 32 ∗ ptsToUninit (ab 0 + 832#64) 128) := by
    have h := AtomSep.ptsToUninit_split (ab 0 + 800#64) 32 128 (by omega)
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using h
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_sret_bupd (sretPtr := ab 0 + 800#64)
    (xs := [ab 0 + 768#64, ab 0 + 400#64, ab 0 + 1008#64]) (hNone := rfl) hcall_dsmb rfl rfl
  · dsimp only [edDsmbRelCallSpec, setSretArgs, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, hVec, sRedVec, List.Vector.toList_mk]
    rw [h800_uninit]
    apply bupd_demote_and_frame h832_len128 ⟨rfl, rfl, rfl, rfl, hRepNeg, by simpa [hVec] using hh_mod.2,
      by simpa [sRedVec] using hs_mod.2, h768_32, h400_al, h400_160, h1008_32, h800_al, h800_160⟩
    · sep_cancel; exact Entails.rfl
    · sep_cancel; exact Entails.rfl
  -- Unpack existential ptR from dsmb postcondition
  dsimp only [edDsmbRelCallSpec, setSretArgs, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  ipm enter as [[h768_out, h400_out, h1008_out, exists ptR, [pure hRepR, hptR]], hrest1]
  ipm exit
  prog_steps_block
  have hsRed_len : sRedVec.toList.length = 32 := by simp [sRedVec, natToLeBytes]
  set Rpt := edAdd (edSmul (leBytesToNat hVec.toList) (edNeg Apt)) (edSmul (leBytesToNat sRedVec.toList) edBasepoint)
  have hcall_cmp := extCall_compress pl Rep sha512Inv (ab 0 + 800#64) (ab 0 + 1008#64) .full ptR Rpt
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_sret_bupd (sretPtr := ab 0 + 1008#64)
    (xs := [ab 0 + 800#64]) (hNone := rfl) hcall_cmp rfl rfl
  · dsimp only [edCompressRelCallSpec, setSretArgs, List.getD, List.getElem?_cons_zero, Option.getD_some]
    apply bupd_demote_and_frame hsRed_len ⟨rfl, rfl, hRepR, h800_al, h800_160, h1008_32⟩
    · sep_cancel; exact Entails.rfl
    · sep_cancel; exact Entails.rfl
  dsimp only [edCompressRelCallSpec, setSretArgs, List.getD, List.getElem?_cons_zero, Option.getD_some]
  prog_steps_block
  -- Split sigPtr for ctEq32 (ab 0 + 1008, sigPtr)
  have hsig_32_tail : ptsTo sigPtr dqSig sigBs =
      (ptsTo sigPtr dqSig (sigBs.take 32) ∗ ptsTo (sigPtr + 32#64) dqSig (sigBs.drop 32)) := by
    conv_lhs => rw [← List.take_append_drop 32 sigBs]
    rw [ptsTo_append (by simp [hsig64]), hcapR_len]
  sep_rw [hsig_32_tail]
  have hR_len : (encodeEd Rpt).length = 32 := by unfold encodeEd; simp [natToLeBytes]
  have hsig_32_bnd : sigPtr.toNat + 32 ≤ 2 ^ 64 := by omega
  have hcall_ct := extCall_ctEq pl Rep sha512Inv (ab 0 + 1008#64) sigPtr .full dqSig (encodeEd Rpt) (sigBs.take 32)
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1
    (xs := [ab 0 + 1008#64, sigPtr]) (hNone := rfl) hcall_ct rfl rfl
  · dsimp only [ctEq32Spec, setGprArgs, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    apply ret_pure_frame ⟨rfl, rfl, hR_len, hcapR_len, h1008_32, hsig_32_bnd⟩
    sep_cancel; exact Entails.rfl
  intro ctRet
  dsimp only [ctEq32Spec, setGprArgs, setGprRet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  ipm enter as [[pure hct, hctA, hctB], hrest2]
  ipm exit
  sep_rw [← hsig_32_tail]
  prog_steps_block
  prog_enter
  prog_steps_block
  have hptNeg_len : ptNeg.toList.length = 160 := ptNeg.toList_length
  have hstMid_len : (sha512StateBytes stMid).length = 64 := sha512StateBytes_length stMid
  have hhVec_len : hVec.toList.length = 32 := hVec.toList_length
  have hptR_len : ptR.toList.length = 160 := ptR.toList_length
  dsimp only [mpPost, ptsToU32, ptsToU64, ptsToU128]
  prog_reclaim
  dsimp only [matchGprList, publicKeyVerifySigMultipart1Spec, PublicKeyAt,
    setGprRet, List.getD, List.getElem?_cons_zero, Option.getD_some]
  have hpure_eq : publicKeyVerifySigPure pk msgBs sigBs = (encodeEd Rpt == sigBs.take 32) := by
    unfold publicKeyVerifySigPure
    have h64b : (sigBs.length == 64) = true := by simp [hsig64]
    simp only [h64b, hm60, Bool.and_true, ↓reduceIte, hlift]
    dsimp only [Rpt, hVec, sRedVec, hNat, sNat, data, sClamped]
    simp only [List.Vector.toList_mk]
    rw [hh_mod.1, hs_mod.1]
  rw [hpure_eq, sepConj_assoc]
  ipm enter
  ipm goal split
  · rw [hct]; exact ct_eq_v5_ret_to_bool (encodeEd Rpt == sigBs.take 32)
  · ipm goal split
    · exact hpk_bnd
    · ipm frame

private theorem wpProgOps_isaRaw_rev64_16b {onExit : ProcessOutcome → Prop} {P : MidProg}
    {ext : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {Pre : SepProp} {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : Pre ⊢ wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) rest
      (.v128 (AtomSep.Pure.simdRev64_8 vn) :: env) k) :
    Pre ⊢ wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.isaRaw 1280 argVars :: rest) env k :=
  @wpOps_isaRaw_rev64_16b
    (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
    (ProofLib.Arm64.V5.instHasArm64RawProgArchArm64Mix .erased P ext cfg (fun o _ => onExit o))
    ext cfg ab (fun o _ => onExit o) argVars rest env k Pre vn hIns hCont

set_option maxHeartbeats 400000 in
private theorem verify_sig_mp_b14
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop} {sha512Inv : SepProp}
    {pkPtr partsPtr msgPtr sigPtr : BitVec 64} {dqPk dqParts dqMsg dqSig : Dfrac}
    {pk : PublicKey} {msgBs sigBs : List (BitVec 8)}
    {ab : ProofLib.V4.AllocaId → BitVec 64}
    {Apt : EdPoint} {pt ptNeg : List.Vector (BitVec 8) 160}
    {buf128 pref112 tail16 : List (BitVec 8)}
    {stPre : List.Vector (BitVec 64) 8}
    (hab0_bnd : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (hab0_al8 : (ab 0).toNat % 8 = 0)
    (hpk_bnd : pkPtr.toNat + 32 ≤ 2 ^ 64)
    (hmsg_max : msgBs.length < 2 ^ 61)
    (hsig_bnd : sigPtr.toNat + sigBs.length ≤ 2 ^ 64)
    (hsig64 : sigBs.length = 64)
    (hlift : montLiftEd pk.bytes ((sigBs.getD 63 0#8) >>> 7) = some Apt)
    (hm60 : (sigBs.getD 63 0#8 &&& 0x60#8 == 0#8) = true)
    (hRepNeg : Rep ptNeg (edNeg Apt))
    (hbuf128_len : buf128.length = 128)
    (hp112 : pref112.length = 112)
    (ht16 : tail16.length = 16)
    (hfin_eq :
      let data := sigBs.take 32 ++ encodeEd Apt ++ msgBs
      let nblk := data.length / 128
      let rem := data.drop (128 * nblk)
      let stMid := (chunks128 nblk (data.take (128 * nblk))).foldl sha512CompressState sha512IV
      sha512CompressState stPre (pref112 ++ sha512BitLen128BE data.length) =
        sha512FinalizeState stMid rem data.length) :
    let data := sigBs.take 32 ++ encodeEd Apt ++ msgBs
    let nblk := data.length / 128
    let rem := data.drop (128 * nblk)
    let stMid := (chunks128 nblk (data.take (128 * nblk))).foldl sha512CompressState sha512IV
    (ptsToU32 (ab 0) .full 0#32 ∗
     ptsToU32 (ab 0 + 4#64) .full ((sigBs.getD 63 0#8).zeroExtend 32 &&& 0x7f#32) ∗
     ptsToU64 (ab 0 + 8#64) .full sigPtr ∗
     ptsTo (ab 0 + 16#64) .full pk.bytes.toList ∗
     ptsTo (ab 0 + 48#64) .full pt.toList ∗
     ptsToUninit (ab 0 + 208#64) 160 ∗
     ptsTo (ab 0 + 368#64) .full (encodeEd Apt) ∗
     ptsTo (ab 0 + 400#64) .full ptNeg.toList ∗
     ptsTo (ab 0 + 560#64) .full buf128 ∗
     ptsTo (ab 0 + 688#64) .full (sha512StateBytes stMid) ∗
     ptsToU128 (ab 0 + 752#64) .full (0#64 ++ BitVec.ofNat 64 nblk) ∗
     ptsToUninit (ab 0 + 768#64) 32 ∗
     ptsTo (ab 0 + 800#64) .full pref112 ∗
     ptsTo (ab 0 + 912#64) .full tail16 ∗
     ptsTo (ab 0 + 928#64) .full (sha512StateBytes stPre) ∗
     ptsToU128 (ab 0 + 992#64) .full (0#64 ++ BitVec.ofNat 64 nblk) ∗
     ptsToUninit (ab 0 + 1008#64) 128 ∗
     ptsToUninit (ab 0 + 1136#64) 16 ∗
     ptsTo pkPtr dqPk pk.bytes.toList ∗
     ptsTo partsPtr dqParts (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
     ptsTo msgPtr dqMsg msgBs ∗
     ptsTo sigPtr dqSig sigBs ∗
     sha512Inv) ⊢
      mpWpBlk (onExit := onExit) pl Rep sha512Inv pkPtr partsPtr msgPtr sigPtr
        dqPk dqParts dqMsg dqSig pk msgBs sigBs ab 14
        [.int .w64 (ab 0 + 928#64), .int .w64 (BitVec.ofNat 64 rem.length),
         .int .w64 (ab 0 + 1152#64), .int .w64 (ab 0 + 800#64),
         .int .w64 0#64, .int .w64 (BitVec.ofNat 64 nblk)] := by
  intro data nblk rem stMid
  have hpk_len : pk.bytes.toList.length = 32 := pk.bytes.toList_length
  have hpt_len : pt.toList.length = 160 := pt.toList_length
  have hcapR_len : (sigBs.take 32).length = 32 := by simp [hsig64]
  have hcapA_len : (encodeEd Apt).length = 32 := by unfold encodeEd; simp [natToLeBytes]
  have hdata_len : data.length = 64 + msgBs.length := by simp [data, hcapR_len, hcapA_len]; omega
  have hrem_len : rem.length = data.length % 128 := by simp [rem, nblk]; omega
  have hrem_lt : rem.length < 128 := by omega
  have hdata_eq : 128 * nblk + rem.length = data.length := by omega
  have hnblk_lt : nblk < 2 ^ 55 := by dsimp only [nblk]; omega
  dsimp only [mpWpBlk]
  have htail_u64s : ptsTo (ab 0 + 912#64) .full tail16 =
      (ptsToU64 (ab 0 + 912#64) .full (word64OfBytesLE tail16 0) ∗
       ptsToU64 (ab 0 + 920#64) .full (word64OfBytesLE tail16 8)) := by
    unfold ptsToU64
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
        List.drop_zero, show (tail16.drop 8).take 8 = tail16.drop 8 from List.take_of_length_le (by simp [ht16])]
    conv_lhs => rw [← List.take_append_drop 8 tail16]
    rw [ptsTo_append (by simp [ht16]), List.length_take_of_le (by omega), BitVec.add_assoc]; rfl
  have hpref_split : ptsTo (ab 0 + 800#64) .full pref112 =
      (ptsToU128 (ab 0 + 800#64) .full (word128OfBytesLE pref112 0) ∗
       ptsToU128 (ab 0 + 816#64) .full (word128OfBytesLE pref112 16) ∗
       ptsToU128 (ab 0 + 832#64) .full (word128OfBytesLE pref112 32) ∗
       ptsToU128 (ab 0 + 848#64) .full (word128OfBytesLE pref112 48) ∗
       ptsToU128 (ab 0 + 864#64) .full (word128OfBytesLE pref112 64) ∗
       ptsToU128 (ab 0 + 880#64) .full (word128OfBytesLE pref112 80) ∗
       ptsToU128 (ab 0 + 896#64) .full (word128OfBytesLE pref112 96)) := by
    rw [ptsTo_split112_7Q (ab 0 + 800#64) .full pref112 hp112]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h1008_split : ptsToUninit (ab 0 + 1008#64) 128 =
      (ptsToUninit (ab 0 + 1008#64) 16 ∗ ptsToUninit (ab 0 + 1024#64) 16 ∗
       ptsToUninit (ab 0 + 1040#64) 16 ∗ ptsToUninit (ab 0 + 1056#64) 16 ∗
       ptsToUninit (ab 0 + 1072#64) 16 ∗ ptsToUninit (ab 0 + 1088#64) 16 ∗
       ptsToUninit (ab 0 + 1104#64) 16 ∗ ptsToUninit (ab 0 + 1120#64) 16) := by
    rw [ptsToUninit_split128_8x16]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [hpref_split, htail_u64s, h1008_split]
  prog_enter
  -- Step first half of B14 up to storing BE bit length at 912, 920
  prog_steps_block
  have hbl_lo : (BitVec.ofNat 64 nblk <<< 10) |||
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 rem.length)) <<< 3) =
      BitVec.ofNat 64 (8 * data.length) := by
    have htr : BitVec.truncate 32 (BitVec.ofNat 64 rem.length) =
        BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 rem.length)) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : rem.length < 256)]
    rw [htr, bitlen512_orr_eq hrem_lt, hdata_eq]
  have hbl_hi : (BitVec.ofNat 64 nblk >>> 54) ||| (0#64 <<< 10) =
      BitVec.ofNat 64 ((8 * data.length) / 2 ^ 64) := by
    have hex : (BitVec.ofNat 64 nblk >>> 54) ||| (0#64 <<< 10) =
        BitVec.extractLsb' 54 64 (0#64 ++ BitVec.ofNat 64 nblk) := by
      bv_solve
    rw [hex, bitlen512_extr_eq (by omega) hrem_lt, hdata_eq]
  have hbe_pair :
      (ptsToU64 (ab 0 + 912#64) .full (Arm64.rev64 ((BitVec.ofNat 64 nblk >>> 54) ||| (0#64 <<< 10))) ∗
       ptsToU64 (ab 0 + 920#64) .full (Arm64.rev64 ((BitVec.ofNat 64 nblk <<< 10) |||
         (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 rem.length)) <<< 3)))) =
      ptsToU128 (ab 0 + 912#64) .full (word128OfBytesLE (sha512BitLen128BE data.length) 0) := by
    rw [hbl_hi, hbl_lo]
    unfold ptsToU64 ptsToU128 sha512BitLen128BE
    rw [leBytes64_rev64_eq_toBEBytes_8, leBytes64_rev64_eq_toBEBytes_8,
        AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [toBEBytes_8_length]),
        List.drop_zero, List.take_of_length_le (by simp [toBEBytes_8_length]),
        ptsTo_append (by simp [toBEBytes_8_length]), toBEBytes_8_length, BitVec.add_assoc]; rfl
  sep_rw [hbe_pair]
  -- Step copy of remaining 16B chunks (896, 912, 832, 848) into 1008..1136, up to compress512 call
  prog_steps_block
  set finalBlk := pref112 ++ sha512BitLen128BE data.length
  have hfblk_len : finalBlk.length = 128 := by simp [finalBlk, hp112, sha512BitLen128BE_length]
  have hfblk_1008 : (ptsToU128 (ab 0 + 1008#64) .full (word128OfBytesLE pref112 0) ∗
      ptsToU128 (ab 0 + 1024#64) .full (word128OfBytesLE pref112 16) ∗
      ptsToU128 (ab 0 + 1040#64) .full (word128OfBytesLE pref112 32) ∗
      ptsToU128 (ab 0 + 1056#64) .full (word128OfBytesLE pref112 48) ∗
      ptsToU128 (ab 0 + 1072#64) .full (word128OfBytesLE pref112 64) ∗
      ptsToU128 (ab 0 + 1088#64) .full (word128OfBytesLE pref112 80) ∗
      ptsToU128 (ab 0 + 1104#64) .full (word128OfBytesLE pref112 96) ∗
      ptsToU128 (ab 0 + 1120#64) .full (word128OfBytesLE (sha512BitLen128BE data.length) 0)) =
      ptsTo (ab 0 + 1008#64) .full finalBlk := by
    dsimp only [finalBlk]
    rw [ptsTo_append (by simp [hp112, sha512BitLen128BE_length]), hp112,
        ptsTo_split112_7Q (ab 0 + 1008#64) .full pref112 hp112]
    have hlast : ptsTo (ab 0 + 1008#64 + 112#64) .full (sha512BitLen128BE data.length) =
        ptsToU128 (ab 0 + 1120#64) .full (word128OfBytesLE (sha512BitLen128BE data.length) 0) := by
      unfold ptsToU128
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [sha512BitLen128BE_length]),
          List.drop_zero, List.take_of_length_le (by simp [sha512BitLen128BE_length]),
          BitVec.add_assoc]; rfl
    rw [hlast]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  sep_rw [hfblk_1008]
  have h928_al : (ab 0 + 928#64).toNat % 8 = 0 := by bv_omega
  have h928_64 : (ab 0 + 928#64).toNat + 64 ≤ 2 ^ 64 := by bv_omega
  have h1008_128 : (ab 0 + 1008#64).toNat + 128 ≤ 2 ^ 64 := by bv_omega
  have hcall_sha := extCall_sha512 pl Rep sha512Inv (ab 0 + 928#64) (ab 0 + 1008#64) .full stPre 1 finalBlk
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0
    (xs := [ab 0 + 928#64, ab 0 + 1008#64, 1#64]) (hNone := rfl) hcall_sha rfl rfl
  · dsimp only [sha512CompressBlocksCallSpec, setGprArgs, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    apply ret_pure_frame ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel, hfblk_len, h928_al, h928_64,
      by rw [hfblk_len]; exact h1008_128⟩
    sep_cancel; exact Entails.rfl
  dsimp only [sha512CompressBlocksCallSpec, setGprArgs, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  set stFin := sha512FinalizeState stMid rem data.length
  have hstFin_eq : List.foldl sha512CompressState stPre (chunks128 1 finalBlk) = stFin := by
    rw [chunks128_one hfblk_len, List.foldl_cons, List.foldl_nil, hfin_eq]
  -- Prepare for zeroing 927, 1008..1136, copying 1008..1136 -> 800..928, loading stFin -> 4 × rev64 -> 1008..1072
  have hstFin_split : ptsTo (ab 0 + 928#64) .full
      (sha512StateBytes (List.foldl sha512CompressState stPre (chunks128 1 finalBlk))) =
      (ptsToU128 (ab 0 + 928#64) .full (word128OfBytesLE (sha512StateBytes stFin) 0) ∗
       ptsToU128 (ab 0 + 944#64) .full (word128OfBytesLE (sha512StateBytes stFin) 16) ∗
       ptsToU128 (ab 0 + 960#64) .full (word128OfBytesLE (sha512StateBytes stFin) 32) ∗
       ptsToU128 (ab 0 + 976#64) .full (word128OfBytesLE (sha512StateBytes stFin) 48)) := by
    rw [hstFin_eq, ptsTo_split64_quadQ (ab 0 + 928#64) .full (sha512StateBytes stFin) (sha512StateBytes_length stFin)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h912_split : ptsToU128 (ab 0 + 912#64) .full (word128OfBytesLE (sha512BitLen128BE data.length) 0) =
      (ptsTo (ab 0 + 912#64) .full ((sha512BitLen128BE data.length).take 15) ∗
       ptsToU8 (ab 0 + 927#64) .full ((sha512BitLen128BE data.length).getD 15 0#8)) := by
    unfold ptsToU128 ptsToU8
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [sha512BitLen128BE_length]),
        List.drop_zero, List.take_of_length_le (by simp [sha512BitLen128BE_length])]
    have h15 : sha512BitLen128BE data.length =
        (sha512BitLen128BE data.length).take 15 ++ [(sha512BitLen128BE data.length).getD 15 0#8] := by
      have ht := List.take_append_drop 15 (sha512BitLen128BE data.length)
      have hl : ((sha512BitLen128BE data.length).drop 15).length = 1 := by simp [sha512BitLen128BE_length]
      rcases hd : (sha512BitLen128BE data.length).drop 15 with _ | ⟨b, _ | _⟩
      · simp [hd] at hl
      · have hg := congrArg (fun l => l.getD 0 0#8) hd
        simp [List.getD_eq_getElem?_getD, List.getElem?_drop] at hg
        rw [hd] at ht
        rw [List.getD_eq_getElem?_getD, hg]
        exact ht.symm
      · simp [hd] at hl
    conv_lhs => rw [h15]
    rw [ptsTo_append (by simp [sha512BitLen128BE_length]),
        List.length_take_of_le (by simp [sha512BitLen128BE_length]), BitVec.add_assoc]; rfl
  have hfblk_split : ptsTo (ab 0 + 1008#64) .full finalBlk =
      (ptsToU128 (ab 0 + 1008#64) .full (word128OfBytesLE finalBlk 0) ∗
       ptsToU128 (ab 0 + 1024#64) .full (word128OfBytesLE finalBlk 16) ∗
       ptsToU128 (ab 0 + 1040#64) .full (word128OfBytesLE finalBlk 32) ∗
       ptsToU128 (ab 0 + 1056#64) .full (word128OfBytesLE finalBlk 48) ∗
       ptsToU128 (ab 0 + 1072#64) .full (word128OfBytesLE finalBlk 64) ∗
       ptsToU128 (ab 0 + 1088#64) .full (word128OfBytesLE finalBlk 80) ∗
       ptsToU128 (ab 0 + 1104#64) .full (word128OfBytesLE finalBlk 96) ∗
       ptsToU128 (ab 0 + 1120#64) .full (word128OfBytesLE finalBlk 112)) := by
    rw [ptsTo_split128_8Q (ab 0 + 1008#64) .full finalBlk hfblk_len]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [hstFin_split, h912_split, hfblk_split]
  -- Step zeroing of 927 (store .w8), then rejoin 912..928 into w128 so zero-copy 1008..1136 -> 800..928 works!
  prog_steps_block 6
  conv_lhs => simp only [ptsTo_encodeLE_w8]
  -- Rejoin 912..927 + 927..928 into a single 16B ptsToU128 so store .w128 at 912 succeeds
  have h912_rejoin : (ptsTo (ab 0 + 912#64) .full ((sha512BitLen128BE data.length).take 15) ∗
      ptsToU8 (ab 0 + 927#64) .full 0#8) =
      ptsToU128 (ab 0 + 912#64) .full (word128OfBytesLE ((sha512BitLen128BE data.length).take 15 ++ [0#8]) 0) := by
    unfold ptsToU128 ptsToU8
    have hlen16 : ((sha512BitLen128BE data.length).take 15 ++ [0#8]).length = 16 := by
      simp [sha512BitLen128BE_length]
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]
    rw [show List.take 16 ((sha512BitLen128BE data.length).take 15 ++ [0#8]) =
        (sha512BitLen128BE data.length).take 15 ++ [0#8] from List.take_of_length_le hlen16.le]
    rw [ptsTo_append (by simp [sha512BitLen128BE_length]),
        List.length_take_of_le (by simp [sha512BitLen128BE_length]), BitVec.add_assoc]; rfl
  sep_rw [h912_rejoin]
  -- Step the 8 zero stores into 1008..1136, normalize to ptsToU128 so all 8 copies hit fast exact loads!
  prog_steps_block 12
  conv_lhs => simp only [ptsTo_encodeLE_w128]
  -- Step copying 1008..1136 -> 800..928 and loading stFin, stopping at the 4 Op.isaRaw 1280 ops
  prog_steps_block
  let hstep := @wpProgOps_isaRaw_rev64_16b onExit verifySigMultipartProg
    (verifySigMultipartExt pl Rep sha512Inv) { tlsBase := 0#64 } ab
  apply hstep (vn := word128OfBytesLE (sha512StateBytes stFin) 0); · rfl
  apply hstep (vn := word128OfBytesLE (sha512StateBytes stFin) 16); · rfl
  apply hstep (vn := word128OfBytesLE (sha512StateBytes stFin) 32); · rfl
  apply hstep (vn := word128OfBytesLE (sha512StateBytes stFin) 48); · rfl
  -- Step storing the 4 rev64'd 128-bit lanes into 1008..1072, up to scalarWide call
  prog_steps_block
  conv_lhs => simp only [ptsTo_encodeLE_w128]
  set digVec : List.Vector (BitVec 8) 64 := ⟨sha512DigestBytes data, sha512DigestBytes_length data⟩
  have hdig_vec : (ptsToU128 (ab 0 + 1008#64) .full (AtomSep.Pure.simdRev64_8 (word128OfBytesLE (sha512StateBytes stFin) 0)) ∗
      ptsToU128 (ab 0 + 1024#64) .full (AtomSep.Pure.simdRev64_8 (word128OfBytesLE (sha512StateBytes stFin) 16)) ∗
      ptsToU128 (ab 0 + 1040#64) .full (AtomSep.Pure.simdRev64_8 (word128OfBytesLE (sha512StateBytes stFin) 32)) ∗
      ptsToU128 (ab 0 + 1056#64) .full (AtomSep.Pure.simdRev64_8 (word128OfBytesLE (sha512StateBytes stFin) 48))) =
      ptsTo (ab 0 + 1008#64) .full digVec.toList := by
    unfold ptsToU128
    have hl16 (v : BitVec 128) : (leBytes128 v).length = 16 := AtomSep.Pure.leBytes128_length v
    change _ = ptsTo (ab 0 + 1008#64) .full (sha512DigestBytes data)
    rw [← sha512Streaming_eq_sha512DigestBytes data, ← sha512State_rev64_quad stFin,
        ptsTo_append (by simp [hl16]), ptsTo_append (by simp [hl16]), ptsTo_append (by simp [hl16])]
    simp [hl16, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  sep_rw [hdig_vec]
  have h1008_64 : (ab 0 + 1008#64).toNat + 64 ≤ 2 ^ 64 := by bv_omega
  have h768_32 : (ab 0 + 768#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hcall_sw := extCall_scalarWide pl Rep sha512Inv (ab 0 + 1008#64) (ab 0 + 768#64) .full digVec
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_sret (sretPtr := ab 0 + 768#64)
    (xs := [ab 0 + 1008#64]) (hNone := rfl) hcall_sw rfl rfl
  · dsimp only [scalarWideVecCallSpec, setSretArgs, List.getD, List.getElem?_cons_zero, Option.getD_some]
    apply ret_pure_frame ⟨rfl, rfl, h1008_64, h768_32⟩
    sep_cancel; exact Entails.rfl
  dsimp only [scalarWideVecCallSpec, setSretArgs, List.getD, List.getElem?_cons_zero, Option.getD_some]
  -- Next in B14: load sig[32..48] and sig[47..63] from sigPtr, build sClamped at ab 0 + 800..832
  have hsig_32_split : ptsTo sigPtr dqSig sigBs =
      (ptsTo sigPtr dqSig (sigBs.take 32) ∗
       ptsToU128 (sigPtr + 32#64) dqSig (word128OfBytesLE (sigBs.drop 32) 0) ∗
       ptsTo (sigPtr + 48#64) dqSig (sigBs.drop 48)) := by
    conv_lhs => rw [← List.take_append_drop 32 sigBs]
    rw [ptsTo_append (by simp [hsig64]), hcapR_len]
    conv_lhs => enter [2]; rw [← List.take_append_drop 16 (sigBs.drop 32),
      ptsTo_append (by simp [hsig64]), List.length_take_of_le (by simp [hsig64]),
      List.drop_drop, show 32 + 16 = 48 from rfl]
    unfold ptsToU128
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hsig64]), List.drop_zero,
        BitVec.add_assoc]; rfl
  have hsig_47_split : ptsTo sigPtr dqSig sigBs =
      (ptsTo sigPtr dqSig (sigBs.take 47) ∗
       ptsToU128 (sigPtr + 47#64) dqSig (word128OfBytesLE (sigBs.drop 32) 15) ∗
       ptsTo (sigPtr + 63#64) dqSig (sigBs.drop 63)) := by
    conv_lhs => rw [← List.take_append_drop 47 sigBs]
    rw [ptsTo_append (by simp [hsig64]), List.length_take_of_le (by omega)]
    conv_lhs => enter [2]; rw [← List.take_append_drop 16 (sigBs.drop 47),
      ptsTo_append (by simp [hsig64]), List.length_take_of_le (by simp [hsig64]),
      List.drop_drop, show 47 + 16 = 63 from rfl]
    unfold ptsToU128
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hsig64]),
        List.drop_drop, show 32 + 15 = 47 from rfl, BitVec.add_assoc]; rfl
  -- Prepare ab 0 + 816..832 split into 15B + byte 831 for overlapping w128 stores at 800 and 815
  have h816_split : ptsToU128 (ab 0 + 816#64) .full 0#128 =
      (ptsTo (ab 0 + 816#64) .full (List.replicate 15 0#8) ∗ ptsToU8 (ab 0 + 831#64) .full 0#8) := by
    unfold ptsToU128 ptsToU8
    have h016 : leBytes128 0#128 = List.replicate 15 0#8 ++ [0#8] := by decide +kernel
    rw [h016, ptsTo_append (by decide +kernel), List.length_replicate, BitVec.add_assoc]; rfl
  sep_rw [h816_split, hsig_32_split]
  prog_steps_block
  sep_rw [← hsig_32_split, hsig_47_split]
  prog_steps_block
  conv_lhs => simp only [ptsTo_encodeLE_w8, ptsTo_encodeLE_w128]
  sep_rw [← hsig_47_split]
  -- Now store .w8 at 831 and store .w128 at 800 have executed; split [800..816) at 15B + [815..816) and combine with [816..831)
  have h800_15_16 : (ptsToU128 (ab 0 + 800#64) .full (word128OfBytesLE (sigBs.drop 32) 0) ∗
      ptsTo (ab 0 + 816#64) .full (List.replicate 15 0#8)) =
      (ptsTo (ab 0 + 800#64) .full ((sigBs.drop 32).take 15) ∗
       ptsToU128 (ab 0 + 815#64) .full
         (word128OfBytesLE (((sigBs.drop 32).drop 15).take 1 ++ List.replicate 15 0#8) 0)) := by
    unfold ptsToU128
    have hl16 : (((sigBs.drop 32).drop 15).take 1 ++ List.replicate 15 0#8).length = 16 := by
      simp [hsig64]
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hsig64]), List.drop_zero,
        AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]
    rw [show List.take 16 (((sigBs.drop 32).drop 15).take 1 ++ List.replicate 15 0#8) =
        ((sigBs.drop 32).drop 15).take 1 ++ List.replicate 15 0#8 from List.take_of_length_le hl16.le]
    have h15_1 : (sigBs.drop 32).take 16 = (sigBs.drop 32).take 15 ++ ((sigBs.drop 32).drop 15).take 1 := by
      have h := List.take_append_drop 15 ((sigBs.drop 32).take 16)
      rw [List.take_take, List.drop_take] at h; simpa using h.symm
    rw [h15_1, ptsTo_append (by simp [hsig64]), List.length_take_of_le (by simp [hsig64]),
        ptsTo_append (by simp [hsig64]), List.length_take_of_le (by simp [hsig64]), sepConj_assoc]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [h800_15_16]
  -- Step final store .w128 at 815 -> stops at Op.call 8 2 (scalarMod)
  prog_steps_block
  conv_lhs => simp only [ptsTo_encodeLE_w128]
  set sClamped := (sigBs.drop 32).take 31 ++ [sigBs.getD 63 0#8 &&& 0x7f#8]
  have hscl_len : sClamped.length = 32 := by simp [sClamped, hsig64]
  set sVec : List.Vector (BitVec 8) 32 := ⟨sClamped, hscl_len⟩
  have hb63 (b : BitVec 8) :
      BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b &&& 127#32)) = b &&& 0x7f#8 := by
    bv_solve
  have hscl_pts : (ptsTo (ab 0 + 800#64) .full ((sigBs.drop 32).take 15) ∗
      ptsToU128 (ab 0 + 815#64) .full (word128OfBytesLE (sigBs.drop 32) 15) ∗
      ptsToU8 (ab 0 + 831#64) .full
        (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (sigBs.getD 63 0#8) &&& 127#32)))) =
      ptsTo (ab 0 + 800#64) .full sVec.toList := by
    rw [hb63]
    change _ = ptsTo (ab 0 + 800#64) .full sClamped
    dsimp only [sClamped]; unfold ptsToU128 ptsToU8
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hsig64])]
    have h15_16 : (sigBs.drop 32).take 15 ++ ((sigBs.drop 32).drop 15).take 16 = (sigBs.drop 32).take 31 := by
      have htd := List.take_append_drop 15 ((sigBs.drop 32).take 31)
      rw [List.take_take, List.drop_take] at htd; simpa using htd
    rw [← h15_16, ptsTo_append (by simp [hsig64]), ptsTo_append (by simp [hsig64])]
    simp [hsig64, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  sep_rw [hscl_pts]
  -- Split digVec at ab 0 + 1008..1072 into [32, 32] for scalarMod sret at ab 0 + 1008
  have hdig_split : ptsTo (ab 0 + 1008#64) .full digVec.toList =
      (ptsTo (ab 0 + 1008#64) .full (digVec.toList.take 32) ∗
       ptsTo (ab 0 + 1040#64) .full (digVec.toList.drop 32)) := by
    have h64 : digVec.toList.length = 64 := sha512DigestBytes_length data
    conv_lhs => rw [← List.take_append_drop 32 digVec.toList]
    rw [ptsTo_append (by simp [h64]), List.length_take_of_le (by omega), BitVec.add_assoc]; rfl
  have hdig_t32_len : (digVec.toList.take 32).length = 32 := by
    have h64 : digVec.toList.length = 64 := sha512DigestBytes_length data
    simp [h64]
  sep_rw [hdig_split]
  have h800_32 : (ab 0 + 800#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have h1008_32 : (ab 0 + 1008#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hcall_sm := extCall_scalarMod pl Rep sha512Inv (ab 0 + 800#64) (ab 0 + 1008#64) sVec
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_sret_bupd (sretPtr := ab 0 + 1008#64)
    (xs := [ab 0 + 800#64]) (hNone := rfl) hcall_sm rfl rfl
  · dsimp only [scalarModVecCallSpec, setSretArgs, List.getD, List.getElem?_cons_zero, Option.getD_some]
    apply bupd_demote_and_frame hdig_t32_len ⟨rfl, rfl, h800_32, h1008_32⟩
    · sep_cancel; exact Entails.rfl
    · sep_cancel; exact Entails.rfl
  dsimp only [scalarModVecCallSpec, setSretArgs, List.getD, List.getElem?_cons_zero, Option.getD_some]
  -- Jump to B15 -> delegate to `verify_sig_mp_b15`!
  prog_steps_block 2
  have hdig_d32_len : (digVec.toList.drop 32).length = 32 := by
    have h64 : digVec.toList.length = 64 := sha512DigestBytes_length data
    simp [h64]
  refine Entails.trans ?_
    (verify_sig_mp_b15 (onExit := onExit) (pl := pl) (Rep := Rep) (sha512Inv := sha512Inv)
      (stMid := stMid) (stFin := stFin) (Apt := Apt) (pt := pt) (ptNeg := ptNeg)
      (buf128 := buf128) (pad1040 := digVec.toList.drop 32)
      hab0_bnd hab0_al8 hpk_bnd hsig_bnd hsig64 hlift hm60 hRepNeg hbuf128_len hdig_d32_len)
  dsimp only [digVec, sVec, List.Vector.toList_mk, data, nblk, sClamped]
  simp only [List.getD_eq_getElem?_getD]
  sep_perm

private theorem elim_bupd_wpOps_store {onExit : ProcessOutcome → Prop} {P : MidProg}
    {ext : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {w : ProofLib.V4.MemW} {addrVar valVar : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {Pre Frame : SepProp} {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n)
    (h1 : Pre ⊢ ptsTo a .full bs ∗ Frame)
    (h2 : (ptsToUninit a n ∗ Frame) ⊢
      wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) (.store w addrVar valVar :: rest) env k) :
    Pre ⊢ wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.store w addrVar valVar :: rest) env k :=
  Entails.trans
    (Entails.trans h1
      (Entails.trans (AtomSep.sepConj_mono_left Frame (by simpa [hlen] using AtomSep.ptsTo_uninit_of_full a bs))
        (AtomSep.bupd_frame_r _ _)))
    (Entails.trans (AtomSep.bupd_mono h2)
      (ProofLib.Core.V5.instElimBupdWpOpsStore
        (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
        ext cfg ab (fun o _ => onExit o) w addrVar valVar rest env k).elim_bupd)

private theorem elim_uninit_wpOps_load {onExit : ProcessOutcome → Prop} {P : MidProg}
    {ext : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {w : ProofLib.V4.MemW} {addrVar : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {Pre Frame : SepProp} {uAddr : BitVec 64} {uLen : Nat}
    (hPull : Pre ⊢ ptsToUninit uAddr uLen ∗ Frame)
    (hCont : ∀ bs : List (BitVec 8), bs.length = uLen →
      (ptsTo uAddr .full bs ∗ Frame) ⊢
        wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
          .erased ext cfg ab (fun o _ => onExit o) (.load w addrVar :: rest) env k) :
    Pre ⊢ wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.load w addrVar :: rest) env k :=
  Entails.trans hPull
    ((ProofLib.Core.V5.instElimUninitWpOpsLoad
        (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
        ext cfg ab (fun o _ => onExit o) w addrVar rest env k).elim_uninit uAddr uLen Frame hCont)

set_option maxHeartbeats 400000 in
private theorem verify_sig_mp_b12
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop} {sha512Inv : SepProp}
    {pkPtr partsPtr msgPtr sigPtr : BitVec 64} {dqPk dqParts dqMsg dqSig : Dfrac}
    {pk : PublicKey} {msgBs sigBs : List (BitVec 8)}
    {ab : ProofLib.V4.AllocaId → BitVec 64}
    {Apt : EdPoint} {pt ptNeg : List.Vector (BitVec 8) 160}
    (hab0_bnd : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (hab0_al8 : (ab 0).toNat % 8 = 0)
    (hpk_bnd : pkPtr.toNat + 32 ≤ 2 ^ 64)
    (hmsg_max : msgBs.length < 2 ^ 61)
    (hsig_bnd : sigPtr.toNat + sigBs.length ≤ 2 ^ 64)
    (hsig64 : sigBs.length = 64)
    (hlift : montLiftEd pk.bytes ((sigBs.getD 63 0#8) >>> 7) = some Apt)
    (hm60 : (sigBs.getD 63 0#8 &&& 0x60#8 == 0#8) = true)
    (hRepNeg : Rep ptNeg (edNeg Apt)) :
    let data := sigBs.take 32 ++ encodeEd Apt ++ msgBs
    let nblk := data.length / 128
    let rem := data.drop (128 * nblk)
    let stMid := (chunks128 nblk (data.take (128 * nblk))).foldl sha512CompressState sha512IV
    (ptsToU32 (ab 0) .full 0#32 ∗
     ptsToU32 (ab 0 + 4#64) .full ((sigBs.getD 63 0#8).zeroExtend 32 &&& 0x7f#32) ∗
     ptsToU64 (ab 0 + 8#64) .full sigPtr ∗
     ptsTo (ab 0 + 16#64) .full pk.bytes.toList ∗
     ptsTo (ab 0 + 48#64) .full pt.toList ∗
     ptsToUninit (ab 0 + 208#64) 160 ∗
     ptsTo (ab 0 + 368#64) .full (encodeEd Apt) ∗
     ptsTo (ab 0 + 400#64) .full ptNeg.toList ∗
     ptsTo (ab 0 + 560#64) .full rem ∗
     ptsToUninit (ab 0 + 560#64 + BitVec.ofNat 64 rem.length) (127 - rem.length) ∗
     ptsToU8 (ab 0 + 687#64) .full (BitVec.ofNat 8 rem.length) ∗
     ptsTo (ab 0 + 688#64) .full (sha512StateBytes stMid) ∗
     ptsToU64 (ab 0 + 752#64) .full (BitVec.ofNat 64 nblk) ∗
     ptsToU64 (ab 0 + 760#64) .full 0#64 ∗
     ptsToUninit (ab 0 + 768#64) 32 ∗
     ptsToUninit (ab 0 + 800#64) 352 ∗
     ptsTo pkPtr dqPk pk.bytes.toList ∗
     ptsTo partsPtr dqParts (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
     ptsTo msgPtr dqMsg msgBs ∗
     ptsTo sigPtr dqSig sigBs ∗
     sha512Inv) ⊢
      mpWpBlk (onExit := onExit) pl Rep sha512Inv pkPtr partsPtr msgPtr sigPtr
        dqPk dqParts dqMsg dqSig pk msgBs sigBs ab 12
        [.int .w64 (ab 0 + 1152#64), .int .w64 (ab 0 + 800#64)] := by
  intro data nblk rem stMid
  have hcapR_len : (sigBs.take 32).length = 32 := by simp [hsig64]
  have hcapA_len : (encodeEd Apt).length = 32 := by unfold encodeEd; simp [natToLeBytes]
  have hdata_len : data.length = 64 + msgBs.length := by simp [data, hcapR_len, hcapA_len]; omega
  have hrem_len : rem.length = data.length % 128 := by simp [rem, nblk]; omega
  have hrem_lt : rem.length < 128 := by omega
  have hdata_eq : 128 * nblk + rem.length = data.length := by omega
  have hnblk_lt : nblk < 2 ^ 55 := by dsimp only [nblk]; omega
  dsimp only [mpWpBlk]
  prog_enter
  prog_steps_block 1
  -- Materialize the uninitialized tail `[560 + rem.length .. 687)` into `bufTail`
  apply elim_uninit_wpOps_load (uAddr := ab 0 + 560#64 + BitVec.ofNat 64 rem.length) (uLen := 127 - rem.length)
  · sep_cancel; exact Entails.rfl
  intro bufTail hbtLen
  set buf128 := rem ++ bufTail ++ [BitVec.ofNat 8 rem.length]
  have hbuf128_len : buf128.length = 128 := by simp [buf128, hbtLen]; omega
  have hbuf560_join :
      (ptsTo (ab 0 + 560#64) .full rem ∗
       ptsTo (ab 0 + 560#64 + BitVec.ofNat 64 rem.length) .full bufTail ∗
       ptsToU8 (ab 0 + 687#64) .full (BitVec.ofNat 8 rem.length)) =
      ptsTo (ab 0 + 560#64) .full buf128 := by
    dsimp only [buf128]; unfold ptsToU8
    rw [ptsTo_append (by simp [hbtLen]; omega), ptsTo_append (by simp [hbtLen]; omega),
        List.length_append, hbtLen, show rem.length + (127 - rem.length) = 127 by omega,
        show ab 0 + 560#64 + BitVec.ofNat 64 127 = ab 0 + 687#64 by bv_omega, sepConj_assoc]
  sep_rw [hbuf560_join]
  -- Split buf128 (8×w128), stMid (4×w128), join counter (w128), split [800..1152)
  have hbuf560_split := ptsTo_split128_8Q (ab 0 + 560#64) .full buf128 hbuf128_len
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbuf560_split
  have hst688_split := ptsTo_split64_quadQ (ab 0 + 688#64) .full (sha512StateBytes stMid)
    (sha512StateBytes_length stMid)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hst688_split
  have hcnt_pair : (ptsToU64 (ab 0 + 752#64) .full (BitVec.ofNat 64 nblk) ∗
      ptsToU64 (ab 0 + 760#64) .full 0#64) =
      ptsToU128 (ab 0 + 752#64) .full (0#64 ++ BitVec.ofNat 64 nblk) := by
    unfold ptsToU64 ptsToU128
    rw [AtomSep.Pure.leBytes128_append, ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]),
        BitVec.add_assoc]; rfl
  have h800_352 : ptsToUninit (ab 0 + 800#64) 352 =
      (ptsToUninit (ab 0 + 800#64) 128 ∗
       ptsToUninit (ab 0 + 928#64) 16 ∗ ptsToUninit (ab 0 + 944#64) 16 ∗
       ptsToUninit (ab 0 + 960#64) 16 ∗ ptsToUninit (ab 0 + 976#64) 16 ∗
       ptsToUninit (ab 0 + 992#64) 16 ∗
       ptsToUninit (ab 0 + 1008#64) 128 ∗ ptsToUninit (ab 0 + 1136#64) 16) := by
    have h1 := ptsToUninit_add (addr := ab 0 + 800#64) (m := 128) (n := 224) (by omega)
    have h2 := ptsToUninit_add (addr := ab 0 + 928#64) (m := 16) (n := 208) (by omega)
    have h3 := ptsToUninit_add (addr := ab 0 + 944#64) (m := 16) (n := 192) (by omega)
    have h4 := ptsToUninit_add (addr := ab 0 + 960#64) (m := 16) (n := 176) (by omega)
    have h5 := ptsToUninit_add (addr := ab 0 + 976#64) (m := 16) (n := 160) (by omega)
    have h6 := ptsToUninit_add (addr := ab 0 + 992#64) (m := 16) (n := 144) (by omega)
    have h7 := ptsToUninit_add (addr := ab 0 + 1008#64) (m := 128) (n := 16) (by omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4 h5 h6 h7
    rw [h1, h2, h3, h4, h5, h6, h7]
  have h800_8x16 := ptsToUninit_split128_8x16 (ab 0 + 800#64)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h800_8x16
  sep_rw [hbuf560_split, hst688_split, hcnt_pair, h800_352, h800_8x16]
  -- Step ops 1..25 (up through store .w128 at ab 0 + 992)
  prog_steps_block 25
  conv_lhs => simp only [ptsTo_encodeLE_w128]
  -- Split counter at ab 0 + 992 into two u64s so loads at 1000 & 992 are exact
  have h992_split : ptsToU128 (ab 0 + 992#64) .full (0#64 ++ BitVec.ofNat 64 nblk) =
      (ptsToU64 (ab 0 + 992#64) .full (BitVec.ofNat 64 nblk) ∗
       ptsToU64 (ab 0 + 1000#64) .full 0#64) := by
    unfold ptsToU64 ptsToU128
    rw [AtomSep.Pure.leBytes128_append, ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]),
        BitVec.add_assoc]; rfl
  sep_rw [h992_split]
  -- Step ops 26..34 (load 1000, load 992, store 896 & 912)
  prog_steps_block 9
  conv_lhs => simp only [ptsTo_encodeLE_w128]
  -- Split ab 0 + 912..928 into [912..927) + byte 927 (= rem.length) for exact load .w8 at 927
  have h912_split : ptsToU128 (ab 0 + 912#64) .full (word128OfBytesLE buf128 112) =
      (ptsTo (ab 0 + 912#64) .full ((buf128.drop 112).take 15) ∗
       ptsToU8 (ab 0 + 927#64) .full (BitVec.ofNat 8 rem.length)) := by
    unfold ptsToU128 ptsToU8
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
    have h16 : (buf128.drop 112).take 16 = (buf128.drop 112).take 15 ++ [BitVec.ofNat 8 rem.length] := by
      have hlen16 : (buf128.drop 112).length = 16 := by simp [hbuf128_len]
      rw [List.take_of_length_le hlen16.le]
      conv_lhs => rw [← List.take_append_drop 15 (buf128.drop 112)]
      congr 1
      rw [List.drop_drop, show 112 + 15 = 127 from rfl]
      dsimp only [buf128]
      rw [List.drop_append_of_le_length (by simp [hbtLen]; omega),
          List.drop_eq_nil_of_le (by simp [hbtLen]; omega), List.nil_append]
    rw [h16, ptsTo_append (by simp [hbuf128_len]), List.length_take_of_le (by simp [hbuf128_len]),
        BitVec.add_assoc]; rfl
  sep_rw [h912_split]
  -- Step ops 35..84 (load 688..704, load 927, stores 928..944, 832..848, 864..880, 800..816)
  prog_steps_block 50
  conv_lhs => simp only [ptsTo_encodeLE_w128]
  -- Rejoin ab 0 + 800..928 into buf128, then split at rem.length for store 0x80 and memset
  sep_rw [← h912_split]
  have h800_buf_join := (ptsTo_split128_8Q (ab 0 + 800#64) .full buf128 hbuf128_len).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h800_buf_join
  sep_rw [h800_buf_join]
  have htail_len : (bufTail ++ [BitVec.ofNat 8 rem.length]).length = 128 - rem.length := by
    simp [hbtLen]; omega
  obtain ⟨b0, restTail, htail_eq⟩ :
      ∃ b0 restTail, bufTail ++ [BitVec.ofNat 8 rem.length] = b0 :: restTail := by
    cases h : bufTail ++ [BitVec.ofNat 8 rem.length] with
    | nil => simp [h] at htail_len; omega
    | cons b r => exact ⟨b, r, rfl⟩
  have hrest_len : restTail.length = 127 - rem.length := by
    have := congrArg List.length htail_eq; simp [htail_len] at this; omega
  have hbuf_at_pos : ptsTo (ab 0 + 800#64) .full buf128 =
      (ptsTo (ab 0 + 800#64) .full rem ∗
       ptsToU8 (ab 0 + 800#64 + BitVec.ofNat 64 rem.length) .full b0 ∗
       ptsTo (ab 0 + 800#64 + BitVec.ofNat 64 rem.length + 1#64) .full restTail) := by
    dsimp only [buf128]; unfold ptsToU8
    rw [List.append_assoc, htail_eq,
        ptsTo_append (by simp [hrest_len]; omega),
        show b0 :: restTail = [b0] ++ restTail from rfl,
        ptsTo_append (by simp [hrest_len]; omega),
        List.length_singleton]
  sep_rw [hbuf_at_pos]
  have hrem_z64 : (BitVec.ofNat 8 rem.length).zeroExtend 64 = BitVec.ofNat 64 rem.length := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem.length < 256)]
  have heor64 : BitVec.ofNat 64 rem.length ^^^ 127#64 = BitVec.ofNat 64 (127 - rem.length) := by
    rw [← hrem_z64]; exact eor127_of_lt128 hrem_lt
  -- Step ops 85..88 (compute +1, trunc 0x80, store .w8 at ab 0 + 800 + rem.length)
  rw [hrem_z64]
  prog_steps_block
  conv_lhs => simp only [ptsTo_encodeLE_w8]
  -- Call memset (sym 6, cc 3) to zero [ab 0 + 800 + rem.length + 1 .. ab 0 + 928)
  have hpad_bnd : (ab 0 + 800#64 + BitVec.ofNat 64 rem.length + 1#64).toNat + (127 - rem.length) ≤ 2 ^ 64 := by
    bv_omega
  have h127_toNat : (BitVec.ofNat 64 (127 - rem.length)).toNat = 127 - rem.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcall_ms := extCall_memset pl Rep sha512Inv
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1_bupd
    (xs := [ab 0 + 800#64 + BitVec.ofNat 64 rem.length + 1#64, 0#64, BitVec.ofNat 64 (127 - rem.length)])
    (hNone := rfl) hcall_ms (by rw [heor64]; rfl) rfl
  · dsimp only [memsetUninitSpec, setGprArgs, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    rw [h127_toNat]
    apply bupd_demote_and_frame hrest_len hpad_bnd
    · sep_cancel; exact Entails.rfl
    · sep_cancel; exact Entails.rfl
  intro msRet
  dsimp only [memsetUninitSpec, setGprArgs, setGprRet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  rw [h127_toNat]
  ipm enter as [[hms, pure _], hrest_ms]
  ipm exit
  -- Rejoin pad128, buf128, stMid, stPre, counter
  set pad128 := rem ++ [0x80#8] ++ List.replicate (127 - rem.length) 0#8
  have hpad128_len : pad128.length = 128 := by simp [pad128]; omega
  have hpad128_eq : (ptsTo (ab 0 + 800#64) .full rem ∗
      ptsToU8 (ab 0 + 800#64 + BitVec.ofNat 64 rem.length) .full 0x80#8 ∗
      ptsTo (ab 0 + 800#64 + BitVec.ofNat 64 rem.length + 1#64) .full (List.replicate (127 - rem.length) 0#8)) =
      ptsTo (ab 0 + 800#64) .full pad128 := by
    dsimp only [pad128]; unfold ptsToU8
    rw [ptsTo_append (by simp; omega), ptsTo_append (by simp; omega),
        List.length_append, List.length_singleton, BitVec.ofNat_add, sepConj_assoc]
    simp only [BitVec.add_assoc]
  have hst928_join := (ptsTo_split64_quadQ (ab 0 + 928#64) .full (sha512StateBytes stMid)
    (sha512StateBytes_length stMid)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hst928_join
  sep_rw [hpad128_eq, ← hbuf560_split, ← hst688_split, hst928_join, ← h992_split]
  -- Step remaining pure comparison ops up to condBr
  prog_steps_block
  rw [heor64]
  by_cases hlt112 : rem.length < 112
  · -- True branch: 127 - rem.length > 15 -> B14 directly
    have hcond_t : ((15#64).ule (BitVec.ofNat 64 (127 - rem.length)) &&
        !(BitVec.ofNat 64 (127 - rem.length) - 15#64 == 0#64)) = true := by
      have h1 : (15#64).ule (BitVec.ofNat 64 (127 - rem.length)) = true := by
        simp [BitVec.ule, BitVec.toNat_ofNat]; omega
      have h2 : (BitVec.ofNat 64 (127 - rem.length) - 15#64 == 0#64) = false := by
        rw [beq_eq_false_iff_ne]
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_sub, BitVec.toNat_ofNat] at this; omega
      simp [h1, h2]
    rw [hcond_t]
    simp only [↓reduceIte]
    have hpad_split : pad128 =
        (rem ++ [0x80#8] ++ List.replicate (111 - rem.length) 0#8) ++ List.replicate 16 0#8 := by
      dsimp only [pad128]
      rw [show 127 - rem.length = (111 - rem.length) + 16 by omega, List.replicate_add]
      simp only [List.append_assoc]
    have hp112_len : (rem ++ [0x80#8] ++ List.replicate (111 - rem.length) 0#8).length = 112 := by
      simp; omega
    have hpad_sep : ptsTo (ab 0 + 800#64) .full pad128 =
        (ptsTo (ab 0 + 800#64) .full (rem ++ [0x80#8] ++ List.replicate (111 - rem.length) 0#8) ∗
         ptsTo (ab 0 + 912#64) .full (List.replicate 16 0#8)) := by
      rw [hpad_split, ptsTo_append (by simp; omega), hp112_len, BitVec.add_assoc]; rfl
    have hfin1 : sha512CompressState stMid
        ((rem ++ [0x80#8] ++ List.replicate (111 - rem.length) 0#8) ++ sha512BitLen128BE data.length) =
        sha512FinalizeState stMid rem data.length := by
      unfold sha512FinalizeState; simp [hlt112]
    sep_rw [hpad_sep]
    refine Entails.trans ?_
      (verify_sig_mp_b14 (onExit := onExit) (pl := pl) (Rep := Rep) (sha512Inv := sha512Inv)
        (Apt := Apt) (pt := pt) (ptNeg := ptNeg) (buf128 := buf128)
        (pref112 := rem ++ [0x80#8] ++ List.replicate (111 - rem.length) 0#8)
        (tail16 := List.replicate 16 0#8) (stPre := stMid)
        hab0_bnd hab0_al8 hpk_bnd hmsg_max hsig_bnd hsig64 hlift hm60 hRepNeg hbuf128_len
        hp112_len (by simp) hfin1)
    simp only [List.getD_eq_getElem?_getD]
    sep_cancel
  · -- False branch: 112 ≤ rem.length -> B13 (compress pad128, zero [800..912)) -> B14
    have hge112 : 112 ≤ rem.length := by omega
    have hcond_f : ((15#64).ule (BitVec.ofNat 64 (127 - rem.length)) &&
        !(BitVec.ofNat 64 (127 - rem.length) - 15#64 == 0#64)) = false := by
      by_cases heq15 : 127 - rem.length = 15
      · simp [heq15]
      · have h1 : (15#64).ule (BitVec.ofNat 64 (127 - rem.length)) = false := by
          simp [BitVec.ule, BitVec.toNat_ofNat]; omega
        simp [h1]
    rw [hcond_f]
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- Enter B13
    prog_enter
    have hpad_8x16 := ptsTo_split128_8Q (ab 0 + 800#64) .full pad128 hpad128_len
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpad_8x16
    have h1008_8x16 := ptsToUninit_split128_8x16 (ab 0 + 1008#64)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1008_8x16
    sep_rw [hpad_8x16, h1008_8x16]
    -- Step B13 up to sha512Compress (sym 5, cc 4)
    prog_steps_block
    conv_lhs => simp only [ptsTo_encodeLE_w128]
    have h1008_join := (ptsTo_split128_8Q (ab 0 + 1008#64) .full pad128 hpad128_len).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1008_join
    sep_rw [h1008_join]
    have h928_al : (ab 0 + 928#64).toNat % 8 = 0 := by bv_omega
    have h928_64 : (ab 0 + 928#64).toNat + 64 ≤ 2 ^ 64 := by bv_omega
    have h1008_128 : (ab 0 + 1008#64).toNat + 128 ≤ 2 ^ 64 := by bv_omega
    have hcall_sha := extCall_sha512 pl Rep sha512Inv (ab 0 + 928#64) (ab 0 + 1008#64) .full stMid 1 pad128
    apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0
      (xs := [ab 0 + 928#64, ab 0 + 1008#64, 1#64]) (hNone := rfl) hcall_sha rfl rfl
    · dsimp only [sha512CompressBlocksCallSpec, setGprArgs, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      apply ret_pure_frame ⟨rfl, rfl, rfl, by omega, by omega, hpad128_len, h928_al, h928_64,
        by rw [hpad128_len]; exact h1008_128⟩
      sep_cancel; exact Entails.rfl
    dsimp only [sha512CompressBlocksCallSpec, setGprArgs, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    rw [chunks128_one hpad128_len, List.foldl_cons, List.foldl_nil]
    -- Demote [1008..1136) back to ptsToUninit right before the first store .w128 in B13
    prog_steps_block 1
    apply elim_bupd_wpOps_store hpad128_len
    · sep_cancel; exact Entails.rfl
    -- Step 7 zero stores + 6 pure batches + wpOps [] + br 14 = 15 steps
    prog_steps_block 15
    conv_lhs => simp only [ptsTo_encodeLE_w128]
    have h800_zero112 :
        (ptsToU128 (ab 0 + 800#64) .full 0#128 ∗ ptsToU128 (ab 0 + 816#64) .full 0#128 ∗
         ptsToU128 (ab 0 + 832#64) .full 0#128 ∗ ptsToU128 (ab 0 + 848#64) .full 0#128 ∗
         ptsToU128 (ab 0 + 864#64) .full 0#128 ∗ ptsToU128 (ab 0 + 880#64) .full 0#128 ∗
         ptsToU128 (ab 0 + 896#64) .full 0#128) =
        ptsTo (ab 0 + 800#64) .full (List.replicate 112 0#8) := by
      have hz : ptsTo (ab 0 + 800#64) .full (List.replicate 112 0#8) =
          (ptsToU128 (ab 0 + 800#64) .full (word128OfBytesLE (List.replicate 112 0#8) 0) ∗
           ptsToU128 (ab 0 + 816#64) .full (word128OfBytesLE (List.replicate 112 0#8) 16) ∗
           ptsToU128 (ab 0 + 832#64) .full (word128OfBytesLE (List.replicate 112 0#8) 32) ∗
           ptsToU128 (ab 0 + 848#64) .full (word128OfBytesLE (List.replicate 112 0#8) 48) ∗
           ptsToU128 (ab 0 + 864#64) .full (word128OfBytesLE (List.replicate 112 0#8) 64) ∗
           ptsToU128 (ab 0 + 880#64) .full (word128OfBytesLE (List.replicate 112 0#8) 80) ∗
           ptsToU128 (ab 0 + 896#64) .full (word128OfBytesLE (List.replicate 112 0#8) 96)) := by
        have h := ptsTo_split112_7Q (ab 0 + 800#64) .full (List.replicate 112 0#8) (by simp)
        simpa [BitVec.add_assoc, BitVec.reduceAdd] using h
      have hw0 (off : Nat) (ho : off + 16 ≤ 112) :
          word128OfBytesLE (List.replicate 112 0#8) off = 0#128 := by
        have hrep : ((List.replicate 112 0#8).drop off).take 16 = leBytes128 0#128 := by
          rw [List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]
          decide +kernel
        rw [← AtomSep.Pure.word128OfBytesLE_leBytes128 0#128]
        exact word128_eq_of_slice_eq (by simp; omega) (by decide +kernel)
          (by rw [hrep, List.drop_zero, List.take_of_length_le (by simp [AtomSep.Pure.leBytes128_length])])
      rw [hz, hw0 0 (by omega), hw0 16 (by omega), hw0 32 (by omega), hw0 48 (by omega),
          hw0 64 (by omega), hw0 80 (by omega), hw0 96 (by omega)]
    sep_rw [h800_zero112]
    have hfin2 : sha512CompressState (sha512CompressState stMid pad128)
        (List.replicate 112 0#8 ++ sha512BitLen128BE data.length) =
        sha512FinalizeState stMid rem data.length := by
      unfold sha512FinalizeState
      have hnot : ¬ rem.length < 112 := by omega
      simp [hnot, pad128]
    refine Entails.trans ?_
      (verify_sig_mp_b14 (onExit := onExit) (pl := pl) (Rep := Rep) (sha512Inv := sha512Inv)
        (Apt := Apt) (pt := pt) (ptNeg := ptNeg) (buf128 := buf128)
        (pref112 := List.replicate 112 0#8)
        (tail16 := leBytes128 (word128OfBytesLE pad128 112))
        (stPre := sha512CompressState stMid pad128)
        hab0_bnd hab0_al8 hpk_bnd hmsg_max hsig_bnd hsig64 hlift hm60 hRepNeg hbuf128_len
        (by simp) (AtomSep.Pure.leBytes128_length _) hfin2)
    unfold ptsToU128
    simp only [List.getD_eq_getElem?_getD]
    sep_cancel

private theorem verify_sig_mp_b11
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop} {sha512Inv : SepProp}
    {pkPtr partsPtr msgPtr sigPtr : BitVec 64} {dqPk dqParts dqMsg dqSig : Dfrac}
    {pk : PublicKey} {msgBs sigBs : List (BitVec 8)}
    {ab : ProofLib.V4.AllocaId → BitVec 64}
    {Apt : EdPoint} {pt ptNeg : List.Vector (BitVec 8) 160}
    (hab0_bnd : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (hab0_al8 : (ab 0).toNat % 8 = 0)
    (hpk_bnd : pkPtr.toNat + 32 ≤ 2 ^ 64)
    (hmsg_max : msgBs.length < 2 ^ 61)
    (hmsg_bnd : msgPtr.toNat + msgBs.length ≤ 2 ^ 64)
    (hsig_bnd : sigPtr.toNat + sigBs.length ≤ 2 ^ 64)
    (hsig64 : sigBs.length = 64)
    (hm_ge64 : 64 ≤ msgBs.length)
    (hlift : montLiftEd pk.bytes ((sigBs.getD 63 0#8) >>> 7) = some Apt)
    (hm60 : (sigBs.getD 63 0#8 &&& 0x60#8 == 0#8) = true)
    (hRepNeg : Rep ptNeg (edNeg Apt)) :
    let data := sigBs.take 32 ++ encodeEd Apt ++ msgBs
    let nblk := data.length / 128
    let stMid := (chunks128 nblk (data.take (128 * nblk))).foldl sha512CompressState sha512IV
    (ptsToU32 (ab 0) .full 0#32 ∗
     ptsToU32 (ab 0 + 4#64) .full ((sigBs.getD 63 0#8).zeroExtend 32 &&& 0x7f#32) ∗
     ptsToU64 (ab 0 + 8#64) .full sigPtr ∗
     ptsTo (ab 0 + 16#64) .full pk.bytes.toList ∗
     ptsTo (ab 0 + 48#64) .full pt.toList ∗
     ptsToUninit (ab 0 + 208#64) 160 ∗
     ptsTo (ab 0 + 368#64) .full (encodeEd Apt) ∗
     ptsTo (ab 0 + 400#64) .full ptNeg.toList ∗
     ptsToUninit (ab 0 + 560#64) 127 ∗
     ptsToU8 (ab 0 + 687#64) .full 0#8 ∗
     ptsTo (ab 0 + 688#64) .full (sha512StateBytes stMid) ∗
     ptsToU64 (ab 0 + 752#64) .full (BitVec.ofNat 64 nblk) ∗
     ptsToU64 (ab 0 + 760#64) .full 0#64 ∗
     ptsToUninit (ab 0 + 768#64) 32 ∗
     ptsToUninit (ab 0 + 800#64) 352 ∗
     ptsTo pkPtr dqPk pk.bytes.toList ∗
     ptsTo partsPtr dqParts (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
     ptsTo msgPtr dqMsg (msgBs.take 64) ∗
     ptsTo (msgPtr + 64#64) dqMsg (msgBs.drop 64) ∗
     ptsTo sigPtr dqSig sigBs ∗
     sha512Inv) ⊢
      mpWpBlk (onExit := onExit) pl Rep sha512Inv pkPtr partsPtr msgPtr sigPtr
        dqPk dqParts dqMsg dqSig pk msgBs sigBs ab 11
        [.int .w64 partsPtr, .int .w64 (msgPtr + 64#64), .int .w64 (BitVec.ofNat 64 (msgBs.length - 64)),
         .int .w64 (ab 0 + 1152#64), .int .w64 (ab 0 + 800#64), .int .w64 (partsPtr + 16#64),
         .int .w64 (ab 0 + 560#64), .int .w64 128#64] := by
  intro data nblk stMid
  have hcapR_len : (sigBs.take 32).length = 32 := by simp [hsig64]
  have hcapA_len : (encodeEd Apt).length = 32 := by unfold encodeEd; simp [natToLeBytes]
  have hdata_len : data.length = 64 + msgBs.length := by simp [data, hcapR_len, hcapA_len]; omega
  set nb := (msgBs.length - 64) / 128
  set rem := data.drop (128 * nblk)
  have hstream := sha512Stream0_ge64_eq hcapR_len hcapA_len hm_ge64 sha512IV
  obtain ⟨hnblk_eq, _, hrem_eq⟩ := hstream
  have hrem_len : rem.length = data.length % 128 := by simp [rem, nblk]; omega
  have hrem_lt : rem.length < 128 := by omega
  have hrem_mod : (msgBs.length - 64) % 128 = rem.length := by
    rw [hrem_len, hdata_len]; omega
  dsimp only [mpWpBlk]
  prog_enter
  -- Step ops 0..8 (up through store .w8 at ab 0 + 687)
  prog_steps_block
  conv_lhs => simp only [ptsTo_encodeLE_w8]
  -- Normalize bitmask arithmetic: align128 = 128*nb, mod128 = rem.length
  have halign := bv_and_align128_eq (n := msgBs.length - 64) (by omega)
  have hmod := bv_and_mod128_eq (n := msgBs.length - 64) (by omega)
  have htrunc_rem : BitVec.truncate 8 (BitVec.ofNat 64 rem.length) = BitVec.ofNat 8 rem.length := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  rw [show (9223372036854775680#64 : BitVec 64) = 0x7fffffffffffff80#64 from rfl,
      halign, hmod, hrem_mod, htrunc_rem]
  -- Split msgBs.drop 64 at 128 * nb and ab 0 + 560..687 at rem.length
  have hdrop_split : ptsTo (msgPtr + 64#64) dqMsg (msgBs.drop 64) =
      (ptsTo (msgPtr + 64#64) dqMsg ((msgBs.drop 64).take (128 * nb)) ∗
       ptsTo (msgPtr + 64#64 + BitVec.ofNat 64 (128 * nb)) dqMsg rem) := by
    conv_lhs => rw [← List.take_append_drop (128 * nb) (msgBs.drop 64)]
    rw [ptsTo_append (by simp; omega), List.length_take_of_le (by simp [nb]; omega)]
    exact congrArg (fun l => ptsTo (msgPtr + 64#64) dqMsg ((msgBs.drop 64).take (128 * nb)) ∗
      ptsTo (msgPtr + 64#64 + BitVec.ofNat 64 (128 * nb)) dqMsg l) hrem_eq
  have h127_split : ptsToUninit (ab 0 + 560#64) 127 =
      (ptsToUninit (ab 0 + 560#64) rem.length ∗
       ptsToUninit (ab 0 + 560#64 + BitVec.ofNat 64 rem.length) (127 - rem.length)) := by
    rw [← ptsToUninit_add (addr := ab 0 + 560#64) (m := rem.length) (n := 127 - rem.length) (by omega),
        show rem.length + (127 - rem.length) = 127 by omega]
  sep_rw [hdrop_split, h127_split]
  have hrem_toNat : (BitVec.ofNat 64 rem.length).toNat = rem.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h560_rem : (ab 0 + 560#64).toNat + rem.length ≤ 2 ^ 64 := by bv_omega
  have hsrc_rem : (msgPtr + 64#64 + BitVec.ofNat 64 (128 * nb)).toNat + rem.length ≤ 2 ^ 64 := by
    by_cases hr0 : rem.length = 0
    · rw [hr0]; bv_omega
    · have hmsg_sum : 64 + 128 * nb + rem.length = msgBs.length := by
        dsimp only [nb]; omega
      have h1 : (msgPtr + 64#64 + BitVec.ofNat 64 (128 * nb)).toNat = msgPtr.toNat + 64 + 128 * nb := by
        have h64 : (msgPtr + 64#64).toNat = msgPtr.toNat + 64 := by
          rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega)]
        rw [BitVec.toNat_add, h64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1]; omega
  -- Call memcpy (sym 4, cc 3)
  have hcall_mc := extCall_memcpy pl Rep sha512Inv dqMsg rem
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1
    (xs := [ab 0 + 560#64, msgPtr + 64#64 + BitVec.ofNat 64 (128 * nb), BitVec.ofNat 64 rem.length])
    (hNone := rfl) hcall_mc rfl rfl
  · dsimp only [memcpyUninitSpec, setGprArgs, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    rw [hrem_toNat]
    apply ret_pure_frame ⟨rfl, h560_rem, hsrc_rem⟩
    sep_cancel; exact Entails.rfl
  intro mcRet
  dsimp only [memcpyUninitSpec, setGprArgs, setGprRet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  ipm enter as [[hmc_dst, hmc_src, pure _], hrest_mc]
  ipm exit
  -- Rejoin msgPtr
  have hmsg_split64 : ptsTo msgPtr dqMsg msgBs =
      (ptsTo msgPtr dqMsg (msgBs.take 64) ∗ ptsTo (msgPtr + 64#64) dqMsg (msgBs.drop 64)) := by
    conv_lhs => rw [← List.take_append_drop 64 msgBs]
    rw [ptsTo_append (by simp; omega), List.length_take_of_le hm_ge64]
  sep_rw [← hdrop_split, ← hmsg_split64]
  -- Step ops 10..18 + condBr (partsPtr + 16 - (partsPtr + 16) != 0 is false -> B12!)
  prog_steps_block
  have hbr_f : (!(partsPtr + 16#64 - (partsPtr + 16#64) == 0#64)) = false := by simp
  rw [hbr_f]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Entails.trans ?_
    (verify_sig_mp_b12 (onExit := onExit) (pl := pl) (Rep := Rep) (sha512Inv := sha512Inv)
      (Apt := Apt) (pt := pt) (ptNeg := ptNeg)
      hab0_bnd hab0_al8 hpk_bnd hmsg_max hsig_bnd hsig64 hlift hm60 hRepNeg)
  simp only [List.getD_eq_getElem?_getD]
  sep_perm

set_option maxHeartbeats 400000 in
private theorem verify_sig_mp_b3
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop} {sha512Inv : SepProp}
    {pkPtr partsPtr msgPtr sigPtr : BitVec 64} {dqPk dqParts dqMsg dqSig : Dfrac}
    {pk : PublicKey} {msgBs sigBs : List (BitVec 8)}
    {ab : ProofLib.V4.AllocaId → BitVec 64}
    {Apt : EdPoint} {pt : List.Vector (BitVec 8) 160}
    (hab0_bnd : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (hab0_al8 : (ab 0).toNat % 8 = 0)
    (hpk_bnd : pkPtr.toNat + 32 ≤ 2 ^ 64)
    (hmsg_max : msgBs.length < 2 ^ 61)
    (hmsg_bnd : msgPtr.toNat + msgBs.length ≤ 2 ^ 64)
    (hsig_bnd : sigPtr.toNat + sigBs.length ≤ 2 ^ 64)
    (hsig64 : sigBs.length = 64)
    (hlift : montLiftEd pk.bytes ((sigBs.getD 63 0#8) >>> 7) = some Apt)
    (hm60 : (sigBs.getD 63 0#8 &&& 0x60#8 == 0#8) = true)
    (hRepA : Rep pt Apt) :
    (ptsTo (pl.atomAddr sha512IvRoAtom.id) .discarded (sha512StateBytes sha512IV) ∗
     ptsToU64 (ab 0) .full 0#64 ∗
     ptsToUninit (ab 0 + 8#64) 8 ∗
     ptsTo (ab 0 + 16#64) .full pk.bytes.toList ∗
     ptsTo (ab 0 + 48#64) .full pt.toList ∗
     ptsTo (ab 0 + 208#64) .full pt.toList ∗
     ptsTo (ab 0 + 368#64) .full (encodeEd Apt) ∗
     ptsToUninit (ab 0 + 400#64) 160 ∗
     ptsToUninit (ab 0 + 560#64) 240 ∗
     ptsToU64 (ab 0 + 800#64) .full 1#64 ∗
     ptsTo (ab 0 + 808#64) .full pt.toList ∗
     ptsToUninit (ab 0 + 968#64) 184 ∗
     ptsTo pkPtr dqPk pk.bytes.toList ∗
     ptsTo partsPtr dqParts (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
     ptsTo msgPtr dqMsg msgBs ∗
     ptsTo sigPtr dqSig sigBs ∗
     sha512Inv) ⊢
      mpWpBlk (onExit := onExit) pl Rep sha512Inv pkPtr partsPtr msgPtr sigPtr
        dqPk dqParts dqMsg dqSig pk msgBs sigBs ab 3
        [.int .w64 sigPtr, .int .w64 partsPtr, .int .w64 1#64, .int .w64 (ab 0 + 1152#64),
         .int .w64 (((sigBs.getD 63 0#8).zeroExtend 32 &&& 127#32).zeroExtend 64),
         .int .w64 (ab 0 + 800#64)] := by
  have hpk_len : pk.bytes.toList.length = 32 := pk.bytes.toList_length
  have hpt_len : pt.toList.length = 160 := pt.toList_length
  have hcapR_len : (sigBs.take 32).length = 32 := by simp [hsig64]
  have hcapA_len : (encodeEd Apt).length = 32 := by unfold encodeEd; simp [natToLeBytes]
  set data := sigBs.take 32 ++ encodeEd Apt ++ msgBs
  have hdata_len : data.length = 64 + msgBs.length := by simp [data, hcapR_len, hcapA_len]; omega
  set nblk := data.length / 128
  set rem := data.drop (128 * nblk)
  set stMid := (chunks128 nblk (data.take (128 * nblk))).foldl sha512CompressState sha512IV
  have hrem_len : rem.length = data.length % 128 := by simp [rem, nblk]; omega
  dsimp only [mpWpBlk]
  prog_enter
  -- Step 2 pure ops to reach store .w32 at ab 0 + 4, then demote [800..968) to uninit
  prog_steps_block 1
  have h800_168_join : (ptsToU64 (ab 0 + 800#64) .full 1#64 ∗ ptsTo (ab 0 + 808#64) .full pt.toList) =
      ptsTo (ab 0 + 800#64) .full (leBytes64 1#64 ++ pt.toList) := by
    unfold ptsToU64
    rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length, hpt_len]),
        AtomSep.Pure.leBytes64_length, BitVec.add_assoc]; rfl
  have h800_168_len : (leBytes64 1#64 ++ pt.toList).length = 168 := by
    simp [AtomSep.Pure.leBytes64_length, hpt_len]
  sep_rw [h800_168_join]
  apply elim_bupd_wpOps_store h800_168_len
  · sep_cancel; exact Entails.rfl
  have h800_352_join : (ptsToUninit (ab 0 + 800#64) 168 ∗ ptsToUninit (ab 0 + 968#64) 184) =
      ptsToUninit (ab 0 + 800#64) 352 := by
    have h := ptsToUninit_add (addr := ab 0 + 800#64) (m := 168) (n := 184) (by omega)
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using h.symm
  -- Split ab 0 (u64 -> 2×u32) so store .w32 at ab 0 + 4 is exact
  have hu64_0 : ptsToU64 (ab 0) .full 0#64 =
      (ptsToU32 (ab 0) .full 0#32 ∗ ptsToU32 (ab 0 + 4#64) .full 0#32) := by
    unfold ptsToU64 ptsToU32
    rw [show leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 from rfl,
        ptsTo_append (by decide +kernel)]; rfl
  sep_rw [h800_352_join, hu64_0]
  -- Step store .w32 at ab 0 + 4 + allocaAddrs to reach call 2 2 (edwardsNeg)
  prog_steps_block
  conv_lhs => simp only [ptsTo_encodeLE_w32]
  -- Call edwardsNeg (sym 2, cc 2): sret := ab 0 + 400, xs := [ab 0 + 208]
  have h208_al : (ab 0 + 208#64).toNat % 8 = 0 := by bv_omega
  have h208_160 : (ab 0 + 208#64).toNat + 160 ≤ 2 ^ 64 := by bv_omega
  have h400_al : (ab 0 + 400#64).toNat % 8 = 0 := by bv_omega
  have h400_160 : (ab 0 + 400#64).toNat + 160 ≤ 2 ^ 64 := by bv_omega
  have hcall_neg := extCall_neg pl Rep sha512Inv (ab 0 + 208#64) (ab 0 + 400#64) pt Apt
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_sret (sretPtr := ab 0 + 400#64)
    (xs := [ab 0 + 208#64]) (hNone := rfl) hcall_neg rfl rfl
  · dsimp only [edNegRelCallSpec, setSretArgs, List.getD, List.getElem?_cons_zero, Option.getD_some]
    apply ret_pure_frame ⟨rfl, rfl, hRepA, h208_al, h208_160, h400_al, h400_160⟩
    sep_cancel; exact Entails.rfl
  dsimp only [edNegRelCallSpec, setSretArgs, List.getD, List.getElem?_cons_zero, Option.getD_some]
  ipm enter as [[h208_u, exists ptNeg, [pure hRepNeg, hptNeg]], hrest_neg]
  ipm exit
  -- Split sha512IV, sigPtr (first 32B -> 2×w128), encodeEd Apt (2×w128), and [560..800) for B3 stores
  have hiv_split := ptsTo_split64_quadQ (pl.atomAddr sha512IvRoAtom.id) .discarded
    (sha512StateBytes sha512IV) (sha512StateBytes_length sha512IV)
  have hsig_32_split : ptsTo sigPtr dqSig sigBs =
      (ptsToU128 sigPtr dqSig (word128OfBytesLE (sigBs.take 32) 0) ∗
       ptsToU128 (sigPtr + 16#64) dqSig (word128OfBytesLE (sigBs.take 32) 16) ∗
       ptsTo (sigPtr + 32#64) dqSig (sigBs.drop 32)) := by
    conv_lhs => rw [← List.take_append_drop 32 sigBs]
    rw [ptsTo_append (by simp [hsig64]), hcapR_len,
        ptsTo_split32_pairQ sigPtr dqSig (sigBs.take 32) hcapR_len, sepConj_assoc]
  have hcapA_split := ptsTo_split32_pairQ (ab 0 + 368#64) .full (encodeEd Apt) hcapA_len
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcapA_split
  have h560_240 : ptsToUninit (ab 0 + 560#64) 240 =
      (ptsToUninit (ab 0 + 560#64) 16 ∗ ptsToUninit (ab 0 + 576#64) 16 ∗
       ptsToUninit (ab 0 + 592#64) 16 ∗ ptsToUninit (ab 0 + 608#64) 16 ∗
       ptsToUninit (ab 0 + 624#64) 63 ∗ ptsToUninit (ab 0 + 687#64) 1 ∗
       ptsToUninit (ab 0 + 688#64) 16 ∗ ptsToUninit (ab 0 + 704#64) 16 ∗
       ptsToUninit (ab 0 + 720#64) 16 ∗ ptsToUninit (ab 0 + 736#64) 16 ∗
       ptsToUninit (ab 0 + 752#64) 8 ∗ ptsToUninit (ab 0 + 760#64) 8 ∗
       ptsToUninit (ab 0 + 768#64) 32) := by
    have s1 := ptsToUninit_add (addr := ab 0 + 560#64) (m := 16) (n := 224) (by omega)
    have s2 := ptsToUninit_add (addr := ab 0 + 576#64) (m := 16) (n := 208) (by omega)
    have s3 := ptsToUninit_add (addr := ab 0 + 592#64) (m := 16) (n := 192) (by omega)
    have s4 := ptsToUninit_add (addr := ab 0 + 608#64) (m := 16) (n := 176) (by omega)
    have s5 := ptsToUninit_add (addr := ab 0 + 624#64) (m := 63) (n := 113) (by omega)
    have s6 := ptsToUninit_add (addr := ab 0 + 687#64) (m := 1) (n := 112) (by omega)
    have s7 := ptsToUninit_add (addr := ab 0 + 688#64) (m := 16) (n := 96) (by omega)
    have s8 := ptsToUninit_add (addr := ab 0 + 704#64) (m := 16) (n := 80) (by omega)
    have s9 := ptsToUninit_add (addr := ab 0 + 720#64) (m := 16) (n := 64) (by omega)
    have s10 := ptsToUninit_add (addr := ab 0 + 736#64) (m := 16) (n := 48) (by omega)
    have s11 := ptsToUninit_add (addr := ab 0 + 752#64) (m := 8) (n := 40) (by omega)
    have s12 := ptsToUninit_add (addr := ab 0 + 760#64) (m := 8) (n := 32) (by omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12
    rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12]
  sep_rw [hiv_split, hsig_32_split, hcapA_split, h560_240]
  -- Step rest of B3 -> B4 (1 == 0 is false!)
  prog_steps_block
  conv_lhs => simp only [ptsTo_encodeLE_w8, ptsTo_encodeLE_w64, ptsTo_encodeLE_w128, ptsTo_leBytes64]
  -- Rejoin capR || capA at ab 0 + 560..624, sha512IV state at 688..752, sigPtr, encodeEd Apt
  have hcapRA : (ptsToU128 (ab 0 + 560#64) .full (word128OfBytesLE (sigBs.take 32) 0) ∗
      ptsToU128 (ab 0 + 576#64) .full (word128OfBytesLE (sigBs.take 32) 16) ∗
      ptsToU128 (ab 0 + 592#64) .full (word128OfBytesLE (encodeEd Apt) 0) ∗
      ptsToU128 (ab 0 + 608#64) .full (word128OfBytesLE (encodeEd Apt) 16)) =
      ptsTo (ab 0 + 560#64) .full (sigBs.take 32 ++ encodeEd Apt) := by
    rw [ptsTo_append (by omega), hcapR_len,
        ptsTo_split32_pairQ (ab 0 + 560#64) .full (sigBs.take 32) hcapR_len,
        ptsTo_split32_pairQ (ab 0 + 560#64 + 32#64) .full (encodeEd Apt) hcapA_len]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  have hiv_st : (ptsToU128 (ab 0 + 688#64) .full (word128OfBytesLE (sha512StateBytes sha512IV) 0) ∗
      ptsToU128 (ab 0 + 704#64) .full (word128OfBytesLE (sha512StateBytes sha512IV) 16) ∗
      ptsToU128 (ab 0 + 720#64) .full (word128OfBytesLE (sha512StateBytes sha512IV) 32) ∗
      ptsToU128 (ab 0 + 736#64) .full (word128OfBytesLE (sha512StateBytes sha512IV) 48)) =
      ptsTo (ab 0 + 688#64) .full (sha512StateBytes sha512IV) := by
    rw [ptsTo_split64_quadQ (ab 0 + 688#64) .full (sha512StateBytes sha512IV)
      (sha512StateBytes_length sha512IV)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hparts_pair : ptsTo partsPtr dqParts
      (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBs.length)) =
      (ptsToU64 partsPtr dqParts msgPtr ∗
       ptsToU64 (partsPtr + 8#64) dqParts (BitVec.ofNat 64 msgBs.length)) := by
    unfold ptsToU64; rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length])]; rfl
  sep_rw [hcapRA, hiv_st, ← hsig_32_split, ← hcapA_split, hparts_pair]
  -- Enter B4 -> B6 and step up to msgBs.length < 64 branch
  prog_enter
  prog_steps_block
  rw [show (1#64 : BitVec 64) <<< 4 = 16#64 from rfl]
  prog_enter
  prog_steps_block
  sep_rw [← hparts_pair]
  by_cases hm_lt64 : msgBs.length < 64
  · -- True branch: msgBs.length < 64 -> B5 -> B12
    have hcond_lt : (!(64#64).ule (BitVec.ofNat 64 msgBs.length)) = true := by
      simp [BitVec.ule, BitVec.toNat_ofNat]; omega
    rw [hcond_lt]
    simp only [↓reduceIte]
    prog_enter
    prog_steps_block
    have hnblk0 : nblk = 0 := by simp [nblk, hdata_len]; omega
    have hrem_eq : rem = data := by simp [rem, hnblk0]
    have hst_eq : stMid = sha512IV := by simp [stMid, hnblk0, chunks128_zero]
    have hmsg_len_toNat : (BitVec.ofNat 64 msgBs.length).toNat = msgBs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h63_split : ptsToUninit (ab 0 + 624#64) 63 =
        (ptsToUninit (ab 0 + 624#64) msgBs.length ∗
         ptsToUninit (ab 0 + 624#64 + BitVec.ofNat 64 msgBs.length) (63 - msgBs.length)) := by
      rw [← ptsToUninit_add (addr := ab 0 + 624#64) (m := msgBs.length) (n := 63 - msgBs.length) (by omega),
          show msgBs.length + (63 - msgBs.length) = 63 by omega]
    sep_rw [h63_split]
    have h624_bnd : (ab 0 + 624#64).toNat + msgBs.length ≤ 2 ^ 64 := by bv_omega
    have hcall_mc := extCall_memcpy pl Rep sha512Inv dqMsg msgBs
    apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1
      (xs := [ab 0 + 624#64, msgPtr, BitVec.ofNat 64 msgBs.length])
      (hNone := rfl) hcall_mc rfl rfl
    · dsimp only [memcpyUninitSpec, setGprArgs, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      rw [hmsg_len_toNat]
      apply ret_pure_frame ⟨rfl, h624_bnd, hmsg_bnd⟩
      sep_cancel; exact Entails.rfl
    intro mcRet
    dsimp only [memcpyUninitSpec, setGprArgs, setGprRet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    ipm enter as [[hmc_dst, hmc_src, pure _], hrest_mc]
    ipm exit
    -- Step store .w8 (64 + msgBs.length) at ab 0 + 687 + condBr (partsPtr + 16 == partsPtr + 16 -> B12!)
    prog_steps_block
    conv_lhs => simp only [ptsTo_encodeLE_w8]
    have hbr_eq : (partsPtr + 16#64 - (partsPtr + 16#64) == 0#64) = true := by simp
    rw [hbr_eq]
    simp only [↓reduceIte]
    have hpos_eq : BitVec.truncate 8 (BitVec.zeroExtend 64 (64#32 + BitVec.truncate 32 (BitVec.ofNat 64 msgBs.length))) =
        BitVec.ofNat 8 rem.length := by
      rw [hrem_eq, hdata_len]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hrem_pts : (ptsTo (ab 0 + 560#64) .full (sigBs.take 32 ++ encodeEd Apt) ∗
        ptsTo (ab 0 + 624#64) .full msgBs) = ptsTo (ab 0 + 560#64) .full rem := by
      rw [hrem_eq]; dsimp only [data]
      rw [ptsTo_append (bs1 := sigBs.take 32 ++ encodeEd Apt) (bs2 := msgBs)
            (by simp [hcapR_len, hcapA_len]; omega),
          List.length_append, hcapR_len, hcapA_len,
          show ab 0 + 560#64 + BitVec.ofNat 64 (32 + 32) = ab 0 + 624#64 by bv_omega]
    have h624_uninit_eq : ptsToUninit (ab 0 + 624#64 + BitVec.ofNat 64 msgBs.length) (63 - msgBs.length) =
        ptsToUninit (ab 0 + 560#64 + BitVec.ofNat 64 rem.length) (127 - rem.length) := by
      rw [hrem_eq, hdata_len, show 127 - (64 + msgBs.length) = 63 - msgBs.length by omega,
          show ab 0 + 560#64 + BitVec.ofNat 64 (64 + msgBs.length) =
            ab 0 + 624#64 + BitVec.ofNat 64 msgBs.length by bv_omega]
    sep_rw [hrem_pts, h624_uninit_eq]
    rw [hpos_eq]
    refine Entails.trans ?_
      (verify_sig_mp_b12 (onExit := onExit) (pl := pl) (Rep := Rep) (sha512Inv := sha512Inv)
        (Apt := Apt) (pt := pt) (ptNeg := ptNeg)
        hab0_bnd hab0_al8 hpk_bnd hmsg_max hsig_bnd hsig64 hlift hm60 hRepNeg)
    dsimp only [data, nblk, rem, stMid] at hnblk0 hst_eq ⊢
    rw [hnblk0, chunks128_zero, List.foldl_nil]
    simp only [List.getD_eq_getElem?_getD]
    sep_cancel
  · -- False branch: 64 ≤ msgBs.length -> B7 -> B8 -> B9 -> (B10?) -> B11
    have hm_ge64 : 64 ≤ msgBs.length := by omega
    have hcond_ge : (!(64#64).ule (BitVec.ofNat 64 msgBs.length)) = false := by
      simp [BitVec.ule, BitVec.toNat_ofNat]; omega
    rw [hcond_ge]
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- Enter B7 (64 == 0 is false -> B8!) -> Enter B8
    prog_enter
    prog_steps_block
    prog_enter
    prog_steps_block
    -- Split msgBs into take 64 + drop 64, and call memcpy (sym 4, cc 3) demoting byte 687 (64#8)
    have hmsg_split64 : ptsTo msgPtr dqMsg msgBs =
        (ptsTo msgPtr dqMsg (msgBs.take 64) ∗ ptsTo (msgPtr + 64#64) dqMsg (msgBs.drop 64)) := by
      conv_lhs => rw [← List.take_append_drop 64 msgBs]
      rw [ptsTo_append (by simp; omega), List.length_take_of_le hm_ge64]
    sep_rw [hmsg_split64]
    have h624_64 : (ab 0 + 624#64).toNat + 64 ≤ 2 ^ 64 := by bv_omega
    have hmsg_64 : msgPtr.toNat + 64 ≤ 2 ^ 64 := by omega
    have h624_uninit : ptsToUninit (ab 0 + 624#64) 64 =
        (ptsToUninit (ab 0 + 624#64) 63 ∗ ptsToUninit (ab 0 + 687#64) 1) := by
      have h := ptsToUninit_add (addr := ab 0 + 624#64) (m := 63) (n := 1) (by omega)
      simpa [BitVec.add_assoc, BitVec.reduceAdd] using h
    have hcall_mc1 := extCall_memcpy pl Rep sha512Inv dqMsg (msgBs.take 64)
    apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1_bupd
      (xs := [ab 0 + 624#64, msgPtr, 64#64]) (hNone := rfl) hcall_mc1 rfl rfl
    · dsimp only [memcpyUninitSpec, setGprArgs, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      rw [show (64#64 : BitVec 64).toNat = 64 from rfl, h624_uninit]
      unfold ptsToU8
      apply bupd_demote_and_frame (a := ab 0 + 687#64) (bs := [64#8]) (n := 1) rfl
        ⟨by simp [hm_ge64], h624_64, hmsg_64⟩
      · sep_cancel; exact Entails.rfl
      · sep_cancel; exact Entails.rfl
    intro mc1
    dsimp only [memcpyUninitSpec, setGprArgs, setGprRet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    ipm enter as [[hmc1_dst, hmc1_src, pure _], hrest_mc1]
    ipm exit
    -- Join blk0 = capR || capA || msgBs.take 64 at ab 0 + 560..688
    set blk0 := sigBs.take 32 ++ encodeEd Apt ++ msgBs.take 64
    have hblk0_len : blk0.length = 128 := by simp [blk0, hcapR_len, hcapA_len, hm_ge64]
    have hblk0_pts : (ptsTo (ab 0 + 560#64) .full (sigBs.take 32 ++ encodeEd Apt) ∗
        ptsTo (ab 0 + 624#64) .full (msgBs.take 64)) = ptsTo (ab 0 + 560#64) .full blk0 := by
      dsimp only [blk0]
      rw [ptsTo_append (bs1 := sigBs.take 32 ++ encodeEd Apt) (bs2 := msgBs.take 64)
            (by simp [hcapR_len, hcapA_len]; omega),
          List.length_append, hcapR_len, hcapA_len,
          show ab 0 + 560#64 + BitVec.ofNat 64 (32 + 32) = ab 0 + 624#64 by bv_omega]
    sep_rw [hblk0_pts]
    -- Step B8 counter update ([752] := 1, [760] := 0) up to call 5 4 (sha512Compress)
    prog_steps_block
    conv_lhs => simp only [ptsTo_encodeLE_w64, ptsTo_leBytes64]
    have h688_al : (ab 0 + 688#64).toNat % 8 = 0 := by bv_omega
    have h688_64 : (ab 0 + 688#64).toNat + 64 ≤ 2 ^ 64 := by bv_omega
    have h560_128 : (ab 0 + 560#64).toNat + 128 ≤ 2 ^ 64 := by bv_omega
    have hcall_sha1 := extCall_sha512 pl Rep sha512Inv (ab 0 + 688#64) (ab 0 + 560#64) .full sha512IV 1 blk0
    apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0
      (xs := [ab 0 + 688#64, ab 0 + 560#64, 1#64]) (hNone := rfl) hcall_sha1 rfl rfl
    · dsimp only [sha512CompressBlocksCallSpec, setGprArgs, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      apply ret_pure_frame ⟨rfl, rfl, rfl, by omega, by omega, hblk0_len, h688_al, h688_64,
        by rw [hblk0_len]; exact h560_128⟩
      sep_cancel; exact Entails.rfl
    dsimp only [sha512CompressBlocksCallSpec, setGprArgs, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    rw [chunks128_one hblk0_len, List.foldl_cons, List.foldl_nil]
    set st1 := sha512CompressState sha512IV blk0
    -- Demote blk0 at ab 0 + 560..688 to ptsToUninit 127 + ptsToUninit 1 right before store .w8 0#8 at 687
    prog_steps_block 1
    apply elim_bupd_wpOps_store hblk0_len
    · sep_cancel; exact Entails.rfl
    have h560_127_1 : ptsToUninit (ab 0 + 560#64) 128 =
        (ptsToUninit (ab 0 + 560#64) 127 ∗ ptsToUninit (ab 0 + 687#64) 1) := by
      have h := ptsToUninit_add (addr := ab 0 + 560#64) (m := 127) (n := 1) (by omega)
      simpa [BitVec.add_assoc, BitVec.reduceAdd] using h
    sep_rw [h560_127_1]
    -- Step store .w8 at 687 + tail of B8 -> B9, then enter B9 and step to condBr (nb == 0)
    prog_steps_block
    conv_lhs => simp only [ptsTo_encodeLE_w8]
    prog_enter
    prog_steps_block
    have hsub64 : BitVec.ofNat 64 msgBs.length - 64#64 = BitVec.ofNat 64 (msgBs.length - 64) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [hsub64, bv_lsr7_eq (n := msgBs.length - 64) (by omega)]
    set nb := (msgBs.length - 64) / 128
    have hstream := sha512Stream0_ge64_eq hcapR_len hcapA_len hm_ge64 sha512IV
    obtain ⟨hnblk_eq, hst_eq, _⟩ := hstream
    by_cases hnb0 : nb = 0
    · -- True branch: nb == 0 -> B11 directly!
      have hcond_nb0 : (BitVec.ofNat 64 ((msgBs.length - 64) / 128) == 0#64) = true := by
        rw [show (msgBs.length - 64) / 128 = 0 from hnb0]; rfl
      rw [hcond_nb0]
      simp only [↓reduceIte]
      have hnblk1 : nblk = 1 := by dsimp only [nblk, data]; omega
      have hst1_eq : st1 = stMid := by
        dsimp only [stMid, nblk, data]
        rw [← hst_eq, show (msgBs.length - 64) / 128 = 0 from hnb0, chunks128_zero, List.foldl_nil]
      refine Entails.trans ?_
        (verify_sig_mp_b11 (onExit := onExit) (pl := pl) (Rep := Rep) (sha512Inv := sha512Inv)
          (Apt := Apt) (pt := pt) (ptNeg := ptNeg)
          hab0_bnd hab0_al8 hpk_bnd hmsg_max hmsg_bnd hsig_bnd hsig64 hm_ge64 hlift hm60 hRepNeg)
      rw [hst1_eq]
      dsimp only [stMid, nblk, data] at hnblk1 ⊢
      rw [hnblk1]
      simp only [List.getD_eq_getElem?_getD]
      sep_cancel
    · -- False branch: 1 ≤ nb -> B10 (compress nb blocks, add nb to counter) -> B11!
      have hnb_pos : 1 ≤ nb := by omega
      have hcond_nb1 : (BitVec.ofNat 64 ((msgBs.length - 64) / 128) == 0#64) = false := by
        rw [beq_eq_false_iff_ne]
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat] at this
        omega
      rw [hcond_nb1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      prog_enter
      prog_steps_block
      conv_lhs => simp only [ptsTo_encodeLE_w64, ptsTo_leBytes64]
      have hcarry : ProofLib.V4.evalOvfPred .addU .w64 1#64 (BitVec.ofNat 64 nb) = false := by
        simp [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits, BitVec.toNat_ofNat]; omega
      have h1_nb : (1#64 : BitVec 64) + BitVec.ofNat 64 nb = BitVec.ofNat 64 nblk := by
        dsimp only [nblk, data]; rw [hnblk_eq, BitVec.ofNat_add]
      rw [hcarry, h1_nb]
      simp only [Bool.not_false, ↓reduceIte]
      -- Split msgBs.drop 64 into take (128 * nb) + drop (128 * nb)
      have hdrop_split : ptsTo (msgPtr + 64#64) dqMsg (msgBs.drop 64) =
          (ptsTo (msgPtr + 64#64) dqMsg ((msgBs.drop 64).take (128 * nb)) ∗
           ptsTo (msgPtr + 64#64 + BitVec.ofNat 64 (128 * nb)) dqMsg ((msgBs.drop 64).drop (128 * nb))) := by
        conv_lhs => rw [← List.take_append_drop (128 * nb) (msgBs.drop 64)]
        rw [ptsTo_append (by simp; omega), List.length_take_of_le (by simp [nb]; omega)]
      sep_rw [hdrop_split]
      have hmid_len : ((msgBs.drop 64).take (128 * nb)).length = 128 * nb := by simp [nb]; omega
      have hmid_bnd : (msgPtr + 64#64).toNat + ((msgBs.drop 64).take (128 * nb)).length ≤ 2 ^ 64 := by
        rw [hmid_len]
        have h64 : (msgPtr + 64#64).toNat = msgPtr.toNat + 64 := by
          rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega)]
        omega
      have hcall_sha2 := extCall_sha512 pl Rep sha512Inv (ab 0 + 688#64) (msgPtr + 64#64)
        dqMsg st1 nb ((msgBs.drop 64).take (128 * nb))
      apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0
        (xs := [ab 0 + 688#64, msgPtr + 64#64, BitVec.ofNat 64 nb]) (hNone := rfl) hcall_sha2 rfl rfl
      · dsimp only [sha512CompressBlocksCallSpec, setGprArgs, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some]
        apply ret_pure_frame ⟨rfl, rfl, rfl, hnb_pos, by dsimp only [nb]; omega, hmid_len,
          h688_al, h688_64, hmid_bnd⟩
        sep_cancel; exact Entails.rfl
      dsimp only [sha512CompressBlocksCallSpec, setGprArgs, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      sep_rw [← hdrop_split]
      -- Step wpOps [] + br 11 (2 steps!) -> delegate to verify_sig_mp_b11
      prog_steps_block 2
      refine Entails.trans ?_
        (verify_sig_mp_b11 (onExit := onExit) (pl := pl) (Rep := Rep) (sha512Inv := sha512Inv)
          (Apt := Apt) (pt := pt) (ptNeg := ptNeg)
          hab0_bnd hab0_al8 hpk_bnd hmsg_max hmsg_bnd hsig_bnd hsig64 hm_ge64 hlift hm60 hRepNeg)
      rw [show List.foldl sha512CompressState st1 (chunks128 nb ((msgBs.drop 64).take (128 * nb))) = stMid
            from hst_eq]
      dsimp only [nblk, data]
      simp only [List.getD_eq_getElem?_getD]
      sep_cancel

private theorem verifySigMultipartExtSound
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop} (sha512Inv : SepProp)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsha512 : ∀ stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha512CompressSym) ctx
      (sha512CompressBlocksCallSpec 4096 sha512Inv stPtr blkPtr dqBlk st n bs))
    (hmont : ∀ uPtr sretPtr dqU u sign, AbiCallOk onExit (pl.symAddr montgomeryToEdwardsSym) ctx
      (montToEdRelCallSpec Rep 4096 uPtr sretPtr dqU u sign))
    (hcompress : ∀ ptPtr sretPtr dq pt P, AbiCallOk onExit (pl.symAddr edwardsCompressSym) ctx
      (edCompressRelCallSpec Rep 4096 ptPtr sretPtr dq pt P))
    (hneg : ∀ ptPtr sretPtr pt P, AbiCallOk onExit (pl.symAddr edwardsNegSym) ctx
      (edNegRelCallSpec Rep 2048 ptPtr sretPtr pt P))
    (hscalarWide : ∀ inPtr sretPtr dq a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderWideSym) ctx
      (scalarWideVecCallSpec 4096 inPtr sretPtr dq a))
    (hscalarMod : ∀ inPtr sretPtr a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym) ctx
      (scalarModVecCallSpec 2048 inPtr sretPtr a))
    (hdsmb : ∀ aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b,
      AbiCallOk onExit (pl.symAddr edwardsDoubleScalarMulSym) ctx
        (edDsmbRelCallSpec Rep 8192 aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) :
    Arm64ExtSound onExit ctx (verifySigMultipartExt pl Rep sha512Inv) verifySigMultipartStackOf .sysv := by
  have hcode_ct : ctx ⊢ CodeAtomLoaded ctEqAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hcc0 : protoVerifySigMultipart_ccTable.lookup 0 = some (aapcs64CallConv 5 1 0 0 false) := by decide +kernel
  have hcc1 : protoVerifySigMultipart_ccTable.lookup 1 = some (aapcs64Sret 2) := by decide +kernel
  have hcc2 : protoVerifySigMultipart_ccTable.lookup 2 = some (aapcs64Sret 1) := by decide +kernel
  have hcc3 : protoVerifySigMultipart_ccTable.lookup 3 = some (aapcs64CallConv 3 1 0 0 false) := by decide +kernel
  have hcc4 : protoVerifySigMultipart_ccTable.lookup 4 = some (aapcs64CallConv 3 0 0 0 false) := by decide +kernel
  have hcc5 : protoVerifySigMultipart_ccTable.lookup 5 = some (aapcs64Sret 3) := by decide +kernel
  have hcc6 : protoVerifySigMultipart_ccTable.lookup 6 = some (aapcs64CallConv 2 1 0 0 false) := by decide +kernel
  have _ := hcc0
  have h0 := arm64ExtSound_empty (onExit := onExit) (ctx := ctx) (flavor := .sysv)
    (verifySigMultipartSymAddr pl) protoVerifySigMultipart_ccTable verifySigMultipartStackOf
  have h1 := arm64ExtSound_withCallFam_sret (sym := 0) (ccId := 1) (nArgs := 2)
    (abiSpec := fun p : BitVec 64 × BitVec 64 × Dfrac × List.Vector (BitVec 8) 32 × BitVec 8 =>
      montToEdRelCallSpec Rep 4096 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (preFn := fun p s xs => (montToEdRelCallSpec Rep 4096 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).pre (setSretArgs s xs))
    (postFn := fun p s xs => (montToEdRelCallSpec Rep 4096 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).post (setSretArgs s xs) default)
    h0 hcc1 (fun _ => by simp [montToEdRelCallSpec, verifySigMultipartStackOf])
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => hmont p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  have h2 := arm64ExtSound_withCallFam_sret (sym := 1) (ccId := 2) (nArgs := 1)
    (abiSpec := fun p : BitVec 64 × BitVec 64 × Dfrac × List.Vector (BitVec 8) 160 × EdPoint =>
      edCompressRelCallSpec Rep 4096 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (preFn := fun p s xs => (edCompressRelCallSpec Rep 4096 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).pre (setSretArgs s xs))
    (postFn := fun p s xs => (edCompressRelCallSpec Rep 4096 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).post (setSretArgs s xs) default)
    h1 hcc2 (fun _ => by simp [edCompressRelCallSpec, verifySigMultipartStackOf])
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => hcompress p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  have h3 := arm64ExtSound_withCallFam_sret (sym := 2) (ccId := 2) (nArgs := 1)
    (abiSpec := fun p : BitVec 64 × BitVec 64 × List.Vector (BitVec 8) 160 × EdPoint =>
      edNegRelCallSpec Rep 2048 p.1 p.2.1 p.2.2.1 p.2.2.2)
    (preFn := fun p s xs => (edNegRelCallSpec Rep 2048 p.1 p.2.1 p.2.2.1 p.2.2.2).pre (setSretArgs s xs))
    (postFn := fun p s xs => (edNegRelCallSpec Rep 2048 p.1 p.2.1 p.2.2.1 p.2.2.2).post (setSretArgs s xs) default)
    h2 hcc2 (fun _ => by simp [edNegRelCallSpec, verifySigMultipartStackOf])
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => hneg p.1 p.2.1 p.2.2.1 p.2.2.2)
  have h4 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 4) (ccId := 3) (nArgs := 3) (nRets := 1)
    (abiSpec := fun p : Dfrac × List (BitVec 8) => memcpyUninitSpec p.1 p.2)
    (preFn := fun p xs => (memcpyUninitSpec p.1 p.2).pre (setGprArgs xs))
    (postFn := fun p xs rs => (memcpyUninitSpec p.1 p.2).post (setGprArgs xs) (setGprRet rs))
    h3 hcc3 (fun _ => by simp [memcpyUninitSpec, verifySigMultipartStackOf])
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => hmemcpy p.1 p.2)
  have h5 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 5) (ccId := 4) (nArgs := 3) (nRets := 0)
    (abiSpec := fun p : BitVec 64 × BitVec 64 × Dfrac × List.Vector (BitVec 64) 8 × Nat × List (BitVec 8) =>
      sha512CompressBlocksCallSpec 4096 sha512Inv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    (preFn := fun p xs => (sha512CompressBlocksCallSpec 4096 sha512Inv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2).pre (setGprArgs xs))
    (postFn := fun p xs _ => (sha512CompressBlocksCallSpec 4096 sha512Inv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2).post (setGprArgs xs) default)
    h4 hcc4 (fun _ => by simp [sha512CompressBlocksCallSpec, verifySigMultipartStackOf])
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => hsha512 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
  have h6 := arm64ExtSound_withCall_abiCallOk_gpr (sym := 6) (ccId := 3) (nArgs := 3) (nRets := 1)
    (abiSpec := memsetUninitSpec)
    (preFn := fun xs => memsetUninitSpec.pre (setGprArgs xs))
    (postFn := fun xs rs => memsetUninitSpec.post (setGprArgs xs) (setGprRet rs))
    h5 hcc3 (by simp [memsetUninitSpec, verifySigMultipartStackOf])
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hmemset
  have h7 := arm64ExtSound_withCallFam_sret (sym := 7) (ccId := 2) (nArgs := 1)
    (abiSpec := fun p : BitVec 64 × BitVec 64 × Dfrac × List.Vector (BitVec 8) 64 =>
      scalarWideVecCallSpec 4096 p.1 p.2.1 p.2.2.1 p.2.2.2)
    (preFn := fun p s xs => (scalarWideVecCallSpec 4096 p.1 p.2.1 p.2.2.1 p.2.2.2).pre (setSretArgs s xs))
    (postFn := fun p s xs => (scalarWideVecCallSpec 4096 p.1 p.2.1 p.2.2.1 p.2.2.2).post (setSretArgs s xs) default)
    h6 hcc2 (fun _ => by simp [scalarWideVecCallSpec, verifySigMultipartStackOf])
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => hscalarWide p.1 p.2.1 p.2.2.1 p.2.2.2)
  have h8 := arm64ExtSound_withCallFam_sret (sym := 8) (ccId := 2) (nArgs := 1)
    (abiSpec := fun p : BitVec 64 × BitVec 64 × List.Vector (BitVec 8) 32 =>
      scalarModVecCallSpec 2048 p.1 p.2.1 p.2.2)
    (preFn := fun p s xs => (scalarModVecCallSpec 2048 p.1 p.2.1 p.2.2).pre (setSretArgs s xs))
    (postFn := fun p s xs => (scalarModVecCallSpec 2048 p.1 p.2.1 p.2.2).post (setSretArgs s xs) default)
    h7 hcc2 (fun _ => by simp [scalarModVecCallSpec, verifySigMultipartStackOf])
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => hscalarMod p.1 p.2.1 p.2.2)
  have h9 := arm64ExtSound_withCallFam_sret (sym := 9) (ccId := 5) (nArgs := 3)
    (abiSpec := fun p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × Dfrac ×
        List.Vector (BitVec 8) 32 × List.Vector (BitVec 8) 160 × EdPoint × List.Vector (BitVec 8) 32 =>
      edDsmbRelCallSpec Rep 8192 p.1 p.2.1 p.2.2.1 p.2.2.2.1
        p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2)
    (preFn := fun p s xs => (edDsmbRelCallSpec Rep 8192 p.1 p.2.1 p.2.2.1 p.2.2.2.1
        p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2).pre (setSretArgs s xs))
    (postFn := fun p s xs => (edDsmbRelCallSpec Rep 8192 p.1 p.2.1 p.2.2.1 p.2.2.2.1
        p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2).post (setSretArgs s xs) default)
    h8 hcc5 (fun _ => by simp [edDsmbRelCallSpec, verifySigMultipartStackOf])
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => hdsmb p.1 p.2.1 p.2.2.1 p.2.2.2.1
      p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2)
  exact arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 10) (ccId := 6) (nArgs := 2) (nRets := 1)
    (abiSpec := fun p : BitVec 64 × BitVec 64 × Dfrac × Dfrac × List (BitVec 8) × List (BitVec 8) =>
      ctEq32Spec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    (preFn := fun p xs => (ctEq32Spec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2).pre (setGprArgs xs))
    (postFn := fun p xs rs => (ctEq32Spec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2).post (setGprArgs xs) (setGprRet rs))
    h9 hcc6 (fun _ => by simp [ctEq32Spec, verifySigMultipartStackOf])
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => ct_eq_32_atom_ok p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 hpl hcode_ct hbb)

/-- `publicKeyVerifySigMultipartAtom` (`P001`) satisfies `publicKeyVerifySigMultipart1Spec`
(`0-sorry`, via `ProtoV5VerifySigMultipartDecomp`). -/
theorem public_key_verify_sig_multipart1_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop}
    (sha512Inv : SepProp)
    (pkPtr partsPtr msgPtr sigPtr : BitVec 64) (dqPk dqParts dqMsg dqSig : Dfrac)
    (pk : PublicKey) (msgBs sigBs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsha512 : ∀ stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha512CompressSym) ctx
      (sha512CompressBlocksCallSpec 4096 sha512Inv stPtr blkPtr dqBlk st n bs))
    (hmont : ∀ uPtr sretPtr dqU u sign, AbiCallOk onExit (pl.symAddr montgomeryToEdwardsSym) ctx
      (montToEdRelCallSpec Rep 4096 uPtr sretPtr dqU u sign))
    (hcompress : ∀ ptPtr sretPtr dq pt P, AbiCallOk onExit (pl.symAddr edwardsCompressSym) ctx
      (edCompressRelCallSpec Rep 4096 ptPtr sretPtr dq pt P))
    (hneg : ∀ ptPtr sretPtr pt P, AbiCallOk onExit (pl.symAddr edwardsNegSym) ctx
      (edNegRelCallSpec Rep 2048 ptPtr sretPtr pt P))
    (hscalarWide : ∀ inPtr sretPtr dq a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderWideSym) ctx
      (scalarWideVecCallSpec 4096 inPtr sretPtr dq a))
    (hscalarMod : ∀ inPtr sretPtr a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym) ctx
      (scalarModVecCallSpec 2048 inPtr sretPtr a))
    (hdsmb : ∀ aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b,
      AbiCallOk onExit (pl.symAddr edwardsDoubleScalarMulSym) ctx
        (edDsmbRelCallSpec Rep 8192 aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.atomAddr publicKeyVerifySigMultipartAtom.id) ctx
      (publicKeyVerifySigMultipart1Spec sha512Inv pkPtr partsPtr msgPtr sigPtr
        dqPk dqParts dqMsg dqSig pk msgBs sigBs) := by
  have hcode : ctx ⊢ CodeAtomLoaded publicKeyVerifySigMultipartAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded publicKeyVerifySigMultipartAtom pl :=
    veneers_of_core publicKeyVerifySigMultipartAtom hpl
  have hiv : ctx ⊢ ptsTo (pl.atomAddr sha512IvRoAtom.id) .discarded (sha512StateBytes sha512IV) :=
    Entails.trans (Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)) (roData_sha512IV_ptsTo pl)
  have hExtSound := verifySigMultipartExtSound sha512Inv hpl hcore hmemcpy hmemset
    hsha512 hmont hcompress hneg hscalarWide hscalarMod hdsmb hbb
  have hcc0_mp : protoVerifySigMultipart_ccTable.lookup 0 = some protoVerifySigMultipart_cc := by decide +kernel
  have hcc0_gpr : protoVerifySigMultipart_ccTable.lookup 0 = some (aapcs64CallConv 5 1 0 0 false) := by decide +kernel
  have hLinked : Arm64ProgLinked onExit ctx verifySigMultipartProg
      (verifySigMultipartExt pl Rep sha512Inv) verifySigMultipartStackOf .sysv :=
    (arm64ProgLinked_empty hExtSound).add (sym := 11) hcc0_mp fun envCtx hSa _ hCc hEnv => by
      refine ProofLib.Arm64.V4.arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit
        publicKeyVerifySigMultipartAtom pl ctx protoVerifySigMultipart_ccTable
        protoVerifySigMultipart_cc protoVerifySigMultipart_hints protoVerifySigMultipart_l1
        envCtx 8192 (fun _ => 8192) rfl (fun _ h => h) hcode hven
        protoVerifySigMultipart_atom_ok protoVerifySigMultipart_no_tpidr
        (fun _ _ => Nat.le_refl _) (fun desc calleeCc sig spec hMem hLk hSig hCall => ?_)
        (hSyms := fun desc hMem => ?_)
      · have hSym : pl.isUndefWeakTarget desc.target = false ∧
            pl.resolveTarget desc.target desc.addend = (verifySigMultipartExt pl Rep sha512Inv).symAddr desc.sym ∧
            desc.flavor = .sysv ∧ verifySigMultipartStackOf desc.sym = 8192 := by
          simp only [protoVerifySigMultipart_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨rfl, by
              simp only [LinkPlacement.resolveTarget_sym_zero, LinkPlacement.resolveTarget_atom_zero]
              rfl, rfl, rfl⟩
        refine ⟨hSym.1, ?_⟩
        rw [hSym.2.1]
        exact hEnv desc.sym desc.ccId calleeCc sig spec hLk
          (by rw [hSym.2.2.2, ← hSym.2.2.1]; exact hSig) hCall
      · simp only [protoVerifySigMultipart_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        subst hMem
        rw [hSa]
        simp only [LinkPlacement.resolveTarget_atom_zero]
        rfl
  let spec := publicKeyVerifySigMultipart1Spec sha512Inv pkPtr partsPtr msgPtr sigPtr
    dqPk dqParts dqMsg dqSig pk msgBs sigBs
  change AbiCallOk onExit ((verifySigMultipartExt pl Rep sha512Inv).symAddr 11) ctx spec
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 11) (ccId := 0) (nArgs := 5) (nRets := 1) hLinked
    hcc0_gpr (by simp [spec, publicKeyVerifySigMultipart1Spec, verifySigMultipartStackOf])
    (fun xs => spec.pre (setGprArgs xs)) (fun xs rs => spec.post (setGprArgs xs) (setGprRet rs))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hLen
  match xs with
  | [v0, v1, v2, v3, v4] =>
    refine Entails.trans (AtomSep.sepConj_mono_left _ hiv) ?_
    have halloc : protoVerifySigMultipart_l1.allocas = [{ size := 1152, align := 16 }] := rfl
    prog_inline
    intro ab hab
    have hab0_al8 : (ab 0).toNat % 8 = 0 := ab0_align8_of_frameChunks hab
    rw [halloc]
    dsimp only [spec, publicKeyVerifySigMultipart1Spec, PublicKeyAt, setGprArgs, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      midAllocaRes, ProofLib.Core.V5.midAllocaResAux]
    ipm enter as [[hiv_pts, pure hpre, [pure hpk_bnd, hpk], hparts, hmsg, hsig, hsha], [pure hab0_bnd, hab0, _]]
    rcases hpre with ⟨hx0, hx1, hx2, hx3, hx4, hparts_bnd, hmsg_max, hsig_max, hmsg_bnd, hsig_bnd⟩
    subst v0 v1 v2 v3 v4
    ipm exit
    have hpk_len : pk.bytes.toList.length = 32 := pk.bytes.toList_length
    -- B0: check sigBs.length == 64
    prog_enter
    prog_steps_block
    by_cases hsig64 : sigBs.length = 64
    · -- sigBs.length = 64 -> false branch -> B1
      have hne64_f : (!(BitVec.ofNat 64 sigBs.length - 64#64 == 0#64)) = false := by
        rw [hsig64]; rfl
      rw [hne64_f]
      simp only [Bool.false_eq_true, ↓reduceIte]
      -- Split sigPtr (32 + 31 + 1), pkPtr (2×w128), and ab 0 (1152B)
      have hsig_split : sigBs = sigBs.take 32 ++ (sigBs.drop 32).take 31 ++ [sigBs.getD 63 0#8] := by
        have h1 := List.take_append_drop 32 sigBs
        have h2 := List.take_append_drop 31 (sigBs.drop 32)
        have hlast : (sigBs.drop 32).drop 31 = [sigBs.getD 63 0#8] := by
          rw [List.drop_drop, show 32 + 31 = 63 from rfl]
          have hlen1 : (sigBs.drop 63).length = 1 := by simp [hsig64]
          rcases h : sigBs.drop 63 with _ | ⟨b, _ | _⟩
          · simp [h] at hlen1
          · congr 1
            have hg := congrArg (fun l => l.getD 0 0#8) h
            simp [List.getD_eq_getElem?_getD, List.getElem?_drop] at hg; exact hg.symm
          · simp [h] at hlen1
        rw [hlast] at h2; rw [← h2] at h1; simpa [List.append_assoc] using h1.symm
      have hsig63_pts : ptsTo sigPtr dqSig sigBs =
          (ptsTo sigPtr dqSig (sigBs.take 32) ∗
           ptsTo (sigPtr + 32#64) dqSig ((sigBs.drop 32).take 31) ∗
           ptsToU8 (sigPtr + 63#64) dqSig (sigBs.getD 63 0#8)) := by
        conv_lhs => rw [hsig_split]
        unfold ptsToU8
        rw [ptsTo_append (by simp [hsig64]), ptsTo_append (by simp [hsig64])]
        simp [hsig64, sepConj_assoc]
      have hpk_split := ptsTo_split32_pairQ pkPtr dqPk pk.bytes.toList hpk_len
      have hab0_split : ptsToUninit (ab 0) 1152 =
          (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
           ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
           ptsToUninit (ab 0 + 48#64) 160 ∗ ptsToUninit (ab 0 + 208#64) 160 ∗
           ptsToUninit (ab 0 + 368#64) 32 ∗ ptsToUninit (ab 0 + 400#64) 160 ∗
           ptsToUninit (ab 0 + 560#64) 240 ∗ ptsToUninit (ab 0 + 800#64) 168 ∗
           ptsToUninit (ab 0 + 968#64) 184) := by
        have s1 := ptsToUninit_add (addr := ab 0) (m := 8) (n := 1144) (by omega)
        have s2 := ptsToUninit_add (addr := ab 0 + 8#64) (m := 8) (n := 1136) (by omega)
        have s3 := ptsToUninit_add (addr := ab 0 + 16#64) (m := 16) (n := 1120) (by omega)
        have s4 := ptsToUninit_add (addr := ab 0 + 32#64) (m := 16) (n := 1104) (by omega)
        have s5 := ptsToUninit_add (addr := ab 0 + 48#64) (m := 160) (n := 944) (by omega)
        have s6 := ptsToUninit_add (addr := ab 0 + 208#64) (m := 160) (n := 784) (by omega)
        have s7 := ptsToUninit_add (addr := ab 0 + 368#64) (m := 32) (n := 752) (by omega)
        have s8 := ptsToUninit_add (addr := ab 0 + 400#64) (m := 160) (n := 592) (by omega)
        have s9 := ptsToUninit_add (addr := ab 0 + 560#64) (m := 240) (n := 352) (by omega)
        have s10 := ptsToUninit_add (addr := ab 0 + 800#64) (m := 168) (n := 184) (by omega)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
        rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]
      sep_rw [hsig63_pts, hpk_split, hab0_split]
      -- Enter B1 and step up to call 0 1 (montgomeryToEdwards)
      prog_enter
      prog_steps_block
      conv_lhs => simp only [ptsTo_encodeLE_w64, ptsTo_encodeLE_w128, ptsTo_leBytes64]
      have hpk16_join := (ptsTo_split32_pairQ (ab 0 + 16#64) .full pk.bytes.toList hpk_len).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpk16_join
      sep_rw [hpk16_join]
      have hsign_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (sigBs.getD 63 0#8)) >>> 7) =
          (sigBs.getD 63 0#8 >>> 7).zeroExtend 64 := by
        bv_solve
      have hsign_tr : BitVec.truncate 8 ((sigBs.getD 63 0#8 >>> 7).zeroExtend 64) = sigBs.getD 63 0#8 >>> 7 := by
        bv_solve
      have hsign_le1 : ((sigBs.getD 63 0#8 >>> 7).zeroExtend 64 : BitVec 64).toNat ≤ 1 := by
        bv_omega
      have h16_bnd : (ab 0 + 16#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
      have h800_al : (ab 0 + 800#64).toNat % 8 = 0 := by bv_omega
      have h800_168 : (ab 0 + 800#64).toNat + 168 ≤ 2 ^ 64 := by bv_omega
      have hcall_mont := extCall_mont pl Rep sha512Inv (ab 0 + 16#64) (ab 0 + 800#64) .full
        pk.bytes (sigBs.getD 63 0#8 >>> 7)
      apply ProofLib.Arm64.V5.wpProgOps_call_ext_sret (sretPtr := ab 0 + 800#64)
        (xs := [ab 0 + 16#64, (sigBs.getD 63 0#8 >>> 7).zeroExtend 64]) (hNone := rfl)
        hcall_mont (by rw [hsign_eq]; rfl) rfl
      · dsimp only [montToEdRelCallSpec, setSretArgs, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some]
        apply ret_pure_frame ⟨rfl, hsign_tr, hsign_le1, rfl, h16_bnd, h800_al, h800_168⟩
        sep_cancel; exact Entails.rfl
      dsimp only [montToEdRelCallSpec, setSretArgs, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      cases hlift : montLiftEd pk.bytes (sigBs.getD 63 0#8 >>> 7) with
      | none =>
        have hlift' : montLiftEd pk.bytes (sigBs[63]?.getD 0#8 >>> 7) = none := by
          simpa [List.getD_eq_getElem?_getD] using hlift
        dsimp only [MontToEdRelOutOwn]
        rw [hlift']; dsimp only
        -- B1 loads tag = 0 at ab 0 + 800 -> !(0 - 1 == 0) = true -> B17 -> B18 -> ret 0
        prog_steps_block
        simp only [show (!0#64 - 1#64 == 0#64) = true from rfl, ↓reduceIte]
        prog_enter
        prog_steps_block
        prog_enter
        prog_steps_block
        sep_rw [← hsig63_pts, ← hpk_split]
        dsimp only [ptsToU64]
        prog_reclaim
        have hpure_f : publicKeyVerifySigPure pk msgBs sigBs = false := by
          unfold publicKeyVerifySigPure; rw [hlift]; split <;> rfl
        dsimp only [matchGprList, spec, publicKeyVerifySigMultipart1Spec, PublicKeyAt,
          setGprRet, List.getD, List.getElem?_cons_zero, Option.getD_some]
        rw [hpure_f]
        simp only [sepConj_assoc]
        ipm enter
        ipm goal split
        · rfl
        · ipm goal split
          · exact hpk_bnd
          · ipm frame
      | some Apt =>
        have hlift' : montLiftEd pk.bytes (sigBs[63]?.getD 0#8 >>> 7) = some Apt := by
          simpa [List.getD_eq_getElem?_getD] using hlift
        dsimp only [MontToEdRelOutOwn]
        rw [hlift']; dsimp only
        ipm enter as [[h16_out, h800_tag, exists pt, [pure hRepA, h808_pt]], hrest_m]
        ipm exit
        have hpt_len : pt.toList.length = 160 := pt.toList_length
        -- B1 loads tag = 1 at ab 0 + 800 -> !(1 - 1 == 0) = false -> B2
        prog_steps_block
        prog_enter
        have h808_split := ptsTo_split160_10Q (ab 0 + 808#64) .full pt.toList hpt_len
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h808_split
        have h48_u := ptsToUninit_split160_10x16 (ab 0 + 48#64)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h48_u
        have h208_u := ptsToUninit_split160_10x16 (ab 0 + 208#64)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h208_u
        rw [BitVec.add_assoc, show (800#64 : BitVec 64) + 8#64 = 808#64 from rfl]
        sep_rw [h808_split, h48_u, h208_u]
        -- Step B2 copies (20 loads + 20 stores) up to call 1 2 (edwardsCompress)
        prog_steps_block
        conv_lhs => simp only [ptsTo_encodeLE_w128]
        have h48_join := (ptsTo_split160_10Q (ab 0 + 48#64) .full pt.toList hpt_len).symm
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h48_join
        have h208_join := (ptsTo_split160_10Q (ab 0 + 208#64) .full pt.toList hpt_len).symm
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h208_join
        sep_rw [h48_join, h208_join, ← h808_split]
        have h48_al : (ab 0 + 48#64).toNat % 8 = 0 := by bv_omega
        have h48_160 : (ab 0 + 48#64).toNat + 160 ≤ 2 ^ 64 := by bv_omega
        have h368_32 : (ab 0 + 368#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
        have hcall_cmp := extCall_compress pl Rep sha512Inv (ab 0 + 48#64) (ab 0 + 368#64) .full pt Apt
        apply ProofLib.Arm64.V5.wpProgOps_call_ext_sret (sretPtr := ab 0 + 368#64)
          (xs := [ab 0 + 48#64]) (hNone := rfl) hcall_cmp rfl rfl
        · dsimp only [edCompressRelCallSpec, setSretArgs, List.getD, List.getElem?_cons_zero, Option.getD_some]
          apply ret_pure_frame ⟨rfl, rfl, hRepA, h48_al, h48_160, h368_32⟩
          sep_cancel; exact Entails.rfl
        dsimp only [edCompressRelCallSpec, setSretArgs, List.getD, List.getElem?_cons_zero, Option.getD_some]
        -- Step B2 comparison: clamped = trunc32 (zext64 b63) &&& 127#32; check 32 ≤ clamped
        prog_steps_block
        have htr32 : BitVec.truncate 32 (BitVec.zeroExtend 64 (sigBs[63]?.getD 0#8)) =
            BitVec.zeroExtend 32 (sigBs[63]?.getD 0#8) := by bv_solve
        rw [htr32]
        have hcapA_len : (encodeEd Apt).length = 32 := by unfold encodeEd; simp [natToLeBytes]
        sep_rw [← hsig63_pts, ← hpk_split]
        by_cases hge32 : (32#32).ule (BitVec.zeroExtend 32 (sigBs[63]?.getD 0#8) &&& 127#32) = true
        · -- True branch: clamped >= 32 -> B17 -> B18 -> ret 0
          rw [hge32]
          simp only [↓reduceIte]
          have hm60_f : (sigBs.getD 63 0#8 &&& 0x60#8 == 0#8) = false := by
            have hge' : decide (32 ≤ (BitVec.zeroExtend 32 (sigBs.getD 63 0#8) &&& 127#32).toNat) = true := by
              simpa [BitVec.ule, List.getD_eq_getElem?_getD] using hge32
            exact mask60_of_ge32 hge'
          have hpure_f : publicKeyVerifySigPure pk msgBs sigBs = false := by
            unfold publicKeyVerifySigPure
            rw [show (sigBs.length == 64) = true by simp [hsig64], hm60_f]; rfl
          prog_enter
          prog_steps_block
          prog_enter
          prog_steps_block
          dsimp only [ptsToU64]
          prog_reclaim
          dsimp only [matchGprList, spec, publicKeyVerifySigMultipart1Spec, PublicKeyAt,
            setGprRet, List.getD, List.getElem?_cons_zero, Option.getD_some]
          rw [hpure_f]
          simp only [sepConj_assoc]
          ipm enter
          ipm goal split
          · rfl
          · ipm goal split
            · exact hpk_bnd
            · ipm frame
        · -- False branch: clamped < 32 -> B3 -> delegate to verify_sig_mp_b3!
          have hlt32 : (32#32).ule (BitVec.zeroExtend 32 (sigBs[63]?.getD 0#8) &&& 127#32) = false :=
            Bool.eq_false_iff.mpr hge32
          rw [hlt32]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hm60 : (sigBs.getD 63 0#8 &&& 0x60#8 == 0#8) = true := by
            have hge' : decide (32 ≤ (BitVec.zeroExtend 32 (sigBs.getD 63 0#8) &&& 127#32).toNat) = false := by
              simpa [BitVec.ule, List.getD_eq_getElem?_getD] using hlt32
            exact mask60_of_lt32 hge'
          refine Entails.trans ?_
            (verify_sig_mp_b3 (onExit := onExit) (pl := pl) (Rep := Rep) (sha512Inv := sha512Inv)
              (Apt := Apt) (pt := pt)
              hab0_bnd hab0_al8 hpk_bnd hmsg_max hmsg_bnd hsig_bnd hsig64 hlift hm60 hRepA)
          sep_cancel
    · -- sigBs.length ≠ 64 -> true branch -> B16 -> ret 0
      have hne64_t : (!(BitVec.ofNat 64 sigBs.length - 64#64 == 0#64)) = true := by
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
        omega
      rw [hne64_t]
      simp only [↓reduceIte]
      have hpure_f : publicKeyVerifySigPure pk msgBs sigBs = false := by
        unfold publicKeyVerifySigPure; simp [beq_eq_false_iff_ne.mpr hsig64]
      prog_enter
      prog_steps_block
      prog_reclaim
      dsimp only [matchGprList, spec, publicKeyVerifySigMultipart1Spec, PublicKeyAt,
        setGprRet, List.getD, List.getElem?_cons_zero, Option.getD_some]
      rw [hpure_f]
      simp only [sepConj_assoc]
      ipm enter
      ipm goal split
      · rfl
      · ipm goal split
        · exact hpk_bnd
        · ipm frame

/-- `pl.symAddr publicKeyVerifySigMultipartSym` satisfies `publicKeyVerifySigMultipart1Spec` (`0-sorry`). -/
theorem public_key_verify_sig_multipart1_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop}
    (sha512Inv : SepProp)
    (pkPtr partsPtr msgPtr sigPtr : BitVec 64) (dqPk dqParts dqMsg dqSig : Dfrac)
    (pk : PublicKey) (msgBs sigBs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsha512 : ∀ stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha512CompressSym) ctx
      (sha512CompressBlocksCallSpec 4096 sha512Inv stPtr blkPtr dqBlk st n bs))
    (hmont : ∀ uPtr sretPtr dqU u sign, AbiCallOk onExit (pl.symAddr montgomeryToEdwardsSym) ctx
      (montToEdRelCallSpec Rep 4096 uPtr sretPtr dqU u sign))
    (hcompress : ∀ ptPtr sretPtr dq pt P, AbiCallOk onExit (pl.symAddr edwardsCompressSym) ctx
      (edCompressRelCallSpec Rep 4096 ptPtr sretPtr dq pt P))
    (hneg : ∀ ptPtr sretPtr pt P, AbiCallOk onExit (pl.symAddr edwardsNegSym) ctx
      (edNegRelCallSpec Rep 2048 ptPtr sretPtr pt P))
    (hscalarWide : ∀ inPtr sretPtr dq a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderWideSym) ctx
      (scalarWideVecCallSpec 4096 inPtr sretPtr dq a))
    (hscalarMod : ∀ inPtr sretPtr a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym) ctx
      (scalarModVecCallSpec 2048 inPtr sretPtr a))
    (hdsmb : ∀ aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b,
      AbiCallOk onExit (pl.symAddr edwardsDoubleScalarMulSym) ctx
        (edDsmbRelCallSpec Rep 8192 aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.symAddr publicKeyVerifySigMultipartSym) ctx
      (publicKeyVerifySigMultipart1Spec sha512Inv pkPtr partsPtr msgPtr sigPtr
        dqPk dqParts dqMsg dqSig pk msgBs sigBs) := by
  rw [show pl.symAddr publicKeyVerifySigMultipartSym =
      pl.atomAddr publicKeyVerifySigMultipartAtom.id from hpl.sym_24]
  exact public_key_verify_sig_multipart1_atom_ok sha512Inv pkPtr partsPtr msgPtr sigPtr
    dqPk dqParts dqMsg dqSig pk msgBs sigBs hpl hcore
    hmemcpy hmemset hsha512 hmont hcompress hneg hscalarWide hscalarMod hdsmb hbb

/-! ## 3. `P021` `PublicKey::verify_signature` via ProofLib V5 (`0-sorry`) -/

private def verifySigSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr publicKeyVerifySigMultipartSym
  | 1 => pl.atomAddr publicKeyVerifySigAtom.id
  | _ => 0#64

private def verifySigStackOf : SymId → Nat
  | 0 => 9440
  | 1 => 9472
  | _ => 0

private def verifySigExt (pl : LinkPlacement) (sha512Inv : SepProp)
    (pkPtr msgPtr sigPtr : BitVec 64) (dqPk dqMsg dqSig : Dfrac)
    (pk : PublicKey) (msgBs sigBs : List (BitVec 8)) : Arm64EnvCtx :=
  (Arm64EnvCtx.empty (verifySigSymAddr pl) protoVerifySig_ccTable).withCallFam 0 1
    (fun partsPtr : BitVec 64 =>
      let spec := publicKeyVerifySigMultipart1Spec sha512Inv pkPtr partsPtr msgPtr sigPtr
        dqPk .full dqMsg dqSig pk msgBs sigBs
      mkV4GprSpec 1 5 1 (fun xs => spec.pre (setGprArgs xs))
        (fun xs rs => spec.post (setGprArgs xs) (setGprRet rs)))

private def verifySigProg : MidProg :=
  MidProg.add MidProg.empty 1
    { fn := protoVerifySig_l2, cc := 0,
      abPred := FrameChunksAbLayout protoVerifySig_hints.frameSize protoVerifySig_hints.chunks }

/-- `publicKeyVerifySigAtom` (`P021` `PublicKey::verify_signature`) satisfies
`publicKeyVerifySigSpec publicKeyVerifySigPure` (`rfl`-identical to
`Cli.ExtDepsProtocol1.publicKeyVerifySigSpec`) for any `stackNeed ≥ 9472` (`0-sorry`). -/
theorem public_key_verify_sig_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop}
    (heap : Nat → Nat → SepProp)
    (pkPtr msgPtr sigPtr : BitVec 64) (dqPk dqMsg dqSig : Dfrac)
    (pk : PublicKey) (msgBs sigBs : List (BitVec 8)) (pa sa stackNeed : Nat)
    (hstack : 9472 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsha512 : ∀ stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha512CompressSym) ctx
      (sha512CompressBlocksCallSpec 4096 (heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmont : ∀ uPtr sretPtr dqU u sign, AbiCallOk onExit (pl.symAddr montgomeryToEdwardsSym) ctx
      (montToEdRelCallSpec Rep 4096 uPtr sretPtr dqU u sign))
    (hcompress : ∀ ptPtr sretPtr dq pt P, AbiCallOk onExit (pl.symAddr edwardsCompressSym) ctx
      (edCompressRelCallSpec Rep 4096 ptPtr sretPtr dq pt P))
    (hneg : ∀ ptPtr sretPtr pt P, AbiCallOk onExit (pl.symAddr edwardsNegSym) ctx
      (edNegRelCallSpec Rep 2048 ptPtr sretPtr pt P))
    (hscalarWide : ∀ inPtr sretPtr dq a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderWideSym) ctx
      (scalarWideVecCallSpec 4096 inPtr sretPtr dq a))
    (hscalarMod : ∀ inPtr sretPtr a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym) ctx
      (scalarModVecCallSpec 2048 inPtr sretPtr a))
    (hdsmb : ∀ aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b,
      AbiCallOk onExit (pl.symAddr edwardsDoubleScalarMulSym) ctx
        (edDsmbRelCallSpec Rep 8192 aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.atomAddr publicKeyVerifySigAtom.id) ctx
      (publicKeyVerifySigSpec publicKeyVerifySigPure heap
        pkPtr msgPtr sigPtr dqPk dqMsg dqSig pk msgBs sigBs pa sa stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded publicKeyVerifySigAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded publicKeyVerifySigAtom pl :=
    veneers_of_core publicKeyVerifySigAtom hpl
  have hcc0_vs : protoVerifySig_ccTable.lookup 0 = some protoVerifySig_cc := by decide +kernel
  have hcc0_gpr : protoVerifySig_ccTable.lookup 0 = some (aapcs64CallConv 5 1 0 0 false) := by decide +kernel
  have hcc1_vs : protoVerifySig_ccTable.lookup 1 = some (aapcs64CallConv 5 1 0 0 false) := by decide +kernel
  have hExtSound : Arm64ExtSound onExit ctx
      (verifySigExt pl (heap pa sa) pkPtr msgPtr sigPtr dqPk dqMsg dqSig pk msgBs sigBs)
      verifySigStackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 0) (ccId := 1) (nArgs := 5) (nRets := 1)
      (abiSpec := fun partsPtr : BitVec 64 => publicKeyVerifySigMultipart1Spec (heap pa sa) pkPtr partsPtr msgPtr sigPtr
        dqPk .full dqMsg dqSig pk msgBs sigBs)
      (preFn := fun partsPtr xs => (publicKeyVerifySigMultipart1Spec (heap pa sa) pkPtr partsPtr msgPtr sigPtr
        dqPk .full dqMsg dqSig pk msgBs sigBs).pre (setGprArgs xs))
      (postFn := fun partsPtr xs rs => (publicKeyVerifySigMultipart1Spec (heap pa sa) pkPtr partsPtr msgPtr sigPtr
        dqPk .full dqMsg dqSig pk msgBs sigBs).post (setGprArgs xs) (setGprRet rs))
      (arm64ExtSound_empty (verifySigSymAddr pl) protoVerifySig_ccTable verifySigStackOf)
      hcc1_vs (fun _ => by simp [publicKeyVerifySigMultipart1Spec, verifySigStackOf])
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun partsPtr => public_key_verify_sig_multipart1_sym_ok (heap pa sa) pkPtr partsPtr msgPtr sigPtr
        dqPk .full dqMsg dqSig pk msgBs sigBs hpl hcore
        hmemcpy hmemset hsha512 hmont hcompress hneg hscalarWide hscalarMod hdsmb hbb)
  have hLinked : Arm64ProgLinked onExit ctx verifySigProg
      (verifySigExt pl (heap pa sa) pkPtr msgPtr sigPtr dqPk dqMsg dqSig pk msgBs sigBs)
      verifySigStackOf .sysv :=
    (arm64ProgLinked_empty hExtSound).add (sym := 1) hcc0_vs fun envCtx hSa _ hCc hEnv => by
      refine protoVerifySig_lowerSoundWith onExit pl ctx envCtx 9440 (fun _ => 9440)
        hcode hven (fun _ _ => Nat.le_refl _) fun desc calleeCc sig spec hMem hLk hSig hCall => ?_
      simp only [protoVerifySig_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      refine ⟨rfl, ?_⟩
      simp only [LinkPlacement.resolveTarget_sym_zero]
      exact hEnv 0 1 calleeCc sig spec hLk hSig hCall
  let spec := publicKeyVerifySigSpec publicKeyVerifySigPure heap
    pkPtr msgPtr sigPtr dqPk dqMsg dqSig pk msgBs sigBs pa sa stackNeed
  change AbiCallOk onExit ((verifySigExt pl (heap pa sa) pkPtr msgPtr sigPtr dqPk dqMsg dqSig pk msgBs sigBs).symAddr 1) ctx spec
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 5) (nRets := 1) hLinked
    hcc0_gpr (by simp [spec, publicKeyVerifySigSpec, verifySigStackOf, hstack])
    (fun xs => spec.pre (setGprArgs xs)) (fun xs rs => spec.post (setGprArgs xs) (setGprRet rs))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hLen
  match xs with
  | [v0, v1, v2, v3, v4] =>
    have halloc : protoVerifySig_l2.allocas = [{ size := 16, align := 16 }] := by decide +kernel
    prog_inline
    intro ab _hab
    rw [halloc]
    dsimp only [spec, publicKeyVerifySigSpec, setGprArgs, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, midAllocaRes, ProofLib.Core.V5.midAllocaResAux]
    ipm enter as [[pers hctx, pure hpre, hpk, hmsg, hsig, hheap], [pure hab0_bnd, hab0, _]]
    rcases hpre with ⟨hx0, hx1, hx2, hx3, hx4, hmsg_max, hsig_max, hmsg_bnd, hsig_bnd⟩
    subst v0 v1 v2 v3 v4
    ipm exit
    prog_alloca_split (ab 0) into [8, 8]
    prog_enter
    prog_steps_block
    have hpair : (ptsToU64 (ab 0) .full msgPtr ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 msgBs.length)) =
        ptsTo (ab 0) .full (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBs.length)) := by
      unfold ptsToU64; rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length])]; rfl
    sep_rw [hpair]
    have hcall : (verifySigExt pl (heap pa sa) pkPtr msgPtr sigPtr dqPk dqMsg dqSig pk msgBs sigBs).calls 0 1
        (mkV4GprSpec 1 5 1
          (fun xs => (publicKeyVerifySigMultipart1Spec (heap pa sa) pkPtr (ab 0) msgPtr sigPtr
            dqPk .full dqMsg dqSig pk msgBs sigBs).pre (setGprArgs xs))
          (fun xs rs => (publicKeyVerifySigMultipart1Spec (heap pa sa) pkPtr (ab 0) msgPtr sigPtr
            dqPk .full dqMsg dqSig pk msgBs sigBs).post (setGprArgs xs) (setGprRet rs))) :=
      Arm64EnvCtx.withCallFam_self _ _ _ _ (ab 0)
    prog_ext_call! hcall => retVal
    dsimp only [setGprRet, List.getD, List.getElem?_cons_zero, Option.getD_some]
    ipm enter as [[pure hret, hpk', hparts', hmsg', hsig', hheap'], hctx']
    ipm exit
    sep_rw [← hpair]
    prog_steps_block
    prog_reclaim
    dsimp only [matchGprList, setGprRet, List.getD, List.getElem?_cons_zero, Option.getD_some]
    ipm enter
    ipm goal split
    · exact hret
    · ipm frame

/-- `pl.symAddr publicKeyVerifySigSym` (`P021` `PublicKey::verify_signature`) satisfies
`publicKeyVerifySigSpec publicKeyVerifySigPure` (`rfl`-identical to
`Cli.ExtDepsProtocol1.publicKeyVerifySigSpec`) for any `stackNeed ≥ 9472` (`0-sorry`). -/
theorem public_key_verify_sig_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop}
    (heap : Nat → Nat → SepProp)
    (pkPtr msgPtr sigPtr : BitVec 64) (dqPk dqMsg dqSig : Dfrac)
    (pk : PublicKey) (msgBs sigBs : List (BitVec 8)) (pa sa stackNeed : Nat)
    (hstack : 9472 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsha512 : ∀ stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha512CompressSym) ctx
      (sha512CompressBlocksCallSpec 4096 (heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmont : ∀ uPtr sretPtr dqU u sign, AbiCallOk onExit (pl.symAddr montgomeryToEdwardsSym) ctx
      (montToEdRelCallSpec Rep 4096 uPtr sretPtr dqU u sign))
    (hcompress : ∀ ptPtr sretPtr dq pt P, AbiCallOk onExit (pl.symAddr edwardsCompressSym) ctx
      (edCompressRelCallSpec Rep 4096 ptPtr sretPtr dq pt P))
    (hneg : ∀ ptPtr sretPtr pt P, AbiCallOk onExit (pl.symAddr edwardsNegSym) ctx
      (edNegRelCallSpec Rep 2048 ptPtr sretPtr pt P))
    (hscalarWide : ∀ inPtr sretPtr dq a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderWideSym) ctx
      (scalarWideVecCallSpec 4096 inPtr sretPtr dq a))
    (hscalarMod : ∀ inPtr sretPtr a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym) ctx
      (scalarModVecCallSpec 2048 inPtr sretPtr a))
    (hdsmb : ∀ aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b,
      AbiCallOk onExit (pl.symAddr edwardsDoubleScalarMulSym) ctx
        (edDsmbRelCallSpec Rep 8192 aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.symAddr publicKeyVerifySigSym) ctx
      (publicKeyVerifySigSpec publicKeyVerifySigPure heap
        pkPtr msgPtr sigPtr dqPk dqMsg dqSig pk msgBs sigBs pa sa stackNeed) := by
  rw [show pl.symAddr publicKeyVerifySigSym = pl.atomAddr publicKeyVerifySigAtom.id from hpl.sym_23]
  exact public_key_verify_sig_atom_ok heap pkPtr msgPtr sigPtr dqPk dqMsg dqSig pk msgBs sigBs
    pa sa stackNeed hstack hpl hcore hmemcpy hmemset hsha512 hmont hcompress hneg hscalarWide hscalarMod hdsmb hbb

end LibsignalBinary.Proofs.Protocol.CoreVerify2
