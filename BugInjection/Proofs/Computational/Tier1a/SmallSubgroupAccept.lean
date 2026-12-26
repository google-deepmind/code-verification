/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
public import LibsignalBinary.Proofs.Protocol.DropGlue
public import LibsignalBinary.Proofs.Protocol.CoreCurve
public import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a
public import GeneratedLean.ProtocolAtoms
public import BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant
public import BugInjection.Proofs.Computational.Tier1a.MutantAtoms
import ProofLib.Arm64.V5
import GeneratedLean.VDec.BugV5SmallSubgroupAcceptDecomp
import BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail
import BugInjection.Proofs.Computational.Tier1a.V5Patch
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.Pqxdh2

/-!
# ProofLib V5 Proof for `Historical/SmallSubgroup` `<Pqxdh as Handshake>::accept`

Proves `small_subgroup_accept_ok` over the canonical mutant `CodeAtom`
`smallSubgroupAcceptAtom` (`MutantAtoms`) along the straight-line happy path
(`ourOpkKp = none`, non-zero X25519 agreements `DH1..DH3`, valid 1569-byte
Kyber ciphertext, 3168-byte Kyber secret key, terminating decapsulation) via
ProofLib V5 (`GeneratedLean.VDec.BugV5SmallSubgroupAcceptDecomp`) without
requiring `ProtocolPlacementCore` or bundled `Protocol*Ctx` contexts.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Tier1a.SmallSubgroupAccept

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails MachineRegs Reaches SepPersistent SepProp emp
  emp_sepConj ptsTo ptsToU32 ptsToU64 ptsToU8 ptsToUninit ptsTo_append
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_assoc sepConj_mono
  sepConj_mono_left sepConj_mono_right sepExists_mono sepImp_elim sepImp_intro
  bupd_frame_r bupd_intro bupd_mono
)
open AtomSep.ABI.V2 (
  CallSig FnSpecAt RegLoc atomVeneersLoaded_of_noVeneers fnSpecAt_of_abiCallOk
)
open AtomSep.ObjLink (
  CodeAtomLoaded LinkPlacement RODataAtomLoaded
)
open CryptoGames.HKDF (hkdfExpand hkdfExtract)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair PrivateKey PublicKey ShaCompress
  SignalProtocolError
)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.RFC7748 (x25519Ref)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurveAgreementResultOwn privateKeyCalculateAgreementSpec
  privateKeyCalculateAgreementSym
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  HkdfSaltMem HkdfSaltRegs hkdfExtractAtom hkdfExtractRawBytes
  hkdfExtractRawBytes_eq_hkdfExtract hkdfExtractRawBytes_length hkdfExtractSpec
)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (
  HmacSha256At HmacSha256Own hmacSha256Bytes hmacSha256Bytes_length
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt IdentityKeyPairAt KemKeyPairOwn KeyPairAt PrivateKeyAt
  PublicKeyAt RustBoxSliceOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  hkdfExpandMultiInfoAtom hkdfExpandMultiInfoSpec kyberDecapsTermCallSpec
)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.Placement (kyber1024DecapsulateSym)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  OptKeyPairAt RecipientParamsOwn hkdfExpand_96_length pqxdhDeriveKeys
  pqxdhInfoBytes
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  PqxdhAcceptResultOwn leBytes128_pair_of_len32
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
open BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant (
  pqxdhAcceptSpecOf
)
open BugInjection.Proofs.Computational.Tier1a.MutantAtoms (
  smallSubgroupAcceptAtom
)
open BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail (
  bv64_ab0_align16 bv64_add1_bnd bv64_add_add calcAgrV4Spec deallocV4Spec
  decapsTermV4Spec forget_16x6 forget_b0_stack forget_dh_sret24 forget_ptsTo
  hkdfExpandV4Spec intro_ro_pqxdhInfo_atom join_u64_pair_to_u128 join_zero128_x6
  memcpyV4Spec merge_sec_32 noAllocShimV4Spec orr_one_of_align16 pack_ff32
  pack_sret_ok pqxdh_b67_forget_frame pqxdh_b67_repack_hmac pqxdh_b67_split_prk
  pqxdh_repack_box pqxdh_repack_kem pqxdh_repack_params_outer
  pqxdh_v5_lift_accept_ok ptsTo_cons_eq ptsTo_sret_split_ok rdlAllocV4Spec
  sepExists_elim_left split_hmac144_9_single split_okm96 uninit_merge
  uninit_split uninit_split_16x9 wpBlockTerm_enter_from
)
open BugInjection.Proofs.Computational.Tier1a.V5Patch (
  abiLowerSoundTermNoTpidrWith_raiseFn raiseFn_patch_getElem?_ne
)
open GeneratedLean.VDec.BugV5SmallSubgroupAcceptDecomp (
  smallSubgroupAccept_cc smallSubgroupAccept_ccTable smallSubgroupAccept_hints
  smallSubgroupAccept_l1 smallSubgroupAccept_l2
)
open ProofLib.V4 (
  AllocaId CallConv CallConvId CallConvTable Op SymId Term V4CallSpec V4Fn Val
  wpBlockTerm wpOps wpTerm
)
open ProofLib.Arm64.V4 (
  Arm64AbiLowerSoundTermNoTpidrWith Arm64AtomBlockHint Arm64AtomCalleeDesc
  Arm64AtomHints Arm64EnvCtx Arm64Loc FrameChunksAbLayout
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith arm64V4Arch callConvToCallSig?
  checkArm64Atom checkAtomNoTpidr
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidBlockCtx MidProg midAllocaRes progArch)
open ProofLib.Arm64.V5 (
  Arm64ExtSound arm64ExtSound_empty arm64ExtSound_withCallFam
  arm64ExtSound_withCallFam_abiCallOk_gpr arm64ExtSound_withCallFam_sret
  arm64ExtSound_withCall_abiCallOk_gpr machEnvCtx machEnvCtx_fnSpecAt
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rustAllocSym rustDeallocSym rustNoAllocShimSpec
  rustNoAllocShimSym
)

/-! ## 1. Pure Evaluator & Happy-Path Precondition -/

/-- Pure `SmallSubgroup` `accept` evaluator (omits `is_canonical` check). -/
@[expose] def smallSubgroupAcceptEval (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) :
    Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)) :=
  let dh1 := (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList
  if dh1 == List.replicate 32 0#8 then .error .invalidKeyAgreement
  else
    let dh2 := (x25519Ref ourIdSk.bytes theirEk.bytes).toList
    if dh2 == List.replicate 32 0#8 then .error .invalidKeyAgreement
    else
      let dh3 := (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList
      if dh3 == List.replicate 32 0#8 then .error .invalidKeyAgreement
      else
        let secPre : Option (List (BitVec 8)) :=
          match ourOpkKp with
          | none => some (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3)
          | some opk =>
            let dh4 := (x25519Ref opk.privateKey.bytes theirEk.bytes).toList
            if dh4 == List.replicate 32 0#8 then none
            else some (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4)
        match secPre with
        | none => .error .invalidKeyAgreement
        | some pre =>
          match ctBs with
          | [] => .error .noKeyTypeIdentifier
          | b0 :: ctRest =>
            if b0 != 8#8 then .error (.badKeyType b0)
            else if (b0 :: ctRest).length != 1569 then
              .error (.badKeyLength (b0 :: ctRest).length)
            else if kpkSec.length != 3168 then
              .error (.badKeyLength kpkSec.length)
            else .ok (pqxdhDeriveKeys F (pre ++ kyberDecaps kpkSec ctRest))

/-- Happy-path domain for `small_subgroup_accept_ok` (`opk = none`, valid
DH1..DH3, valid 1569B Kyber ciphertext and 3168B secret key). -/
@[expose] def SmallSubgroupHappyDom (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) : Prop :=
  ((x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ==
      List.replicate 32 0#8) = false ∧
  ((x25519Ref ourIdSk.bytes theirEk.bytes).toList ==
      List.replicate 32 0#8) = false ∧
  ((x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList ==
      List.replicate 32 0#8) = false ∧
  ourOpkKp = none ∧
  kpkSec.length = 3168 ∧
  ∃ ctRest : List (BitVec 8), ctBs = 8#8 :: ctRest ∧ ctRest.length = 1568

/-! ## 2. Patched V5 IR (`hkdfExtract` `cc10`) & Minimal Callee Environment -/

private def ssCc10 : CallConv Arm64Loc :=
  { smallSubgroupAccept_cc with
    argLocs := [.x 0, .x 1, .x 3, .x 4]
    retLocs := []
    argTys := [.int .w64, .int .w64, .int .w64, .int .w64]
    retTys := [] }

private def ssCcTable : CallConvTable Arm64Loc :=
  { lookup := fun id => if id == 10 then some ssCc10 else smallSubgroupAccept_ccTable.lookup id }

private def ssHints : Arm64AtomHints :=
  { smallSubgroupAccept_hints with
    maxCalleeStack := 81
    blocks := match smallSubgroupAccept_hints.blocks[20]? with
      | some bh20 => smallSubgroupAccept_hints.blocks.set 20 { bh20 with dead := true }
      | none => smallSubgroupAccept_hints.blocks
    callees := smallSubgroupAccept_hints.callees.map fun (d : Arm64AtomCalleeDesc) =>
      if d.sym == 6 then { d with ccId := 10 }
      else if d.sym == 4 then { d with stackNeed := 81 }
      else d }

private def ss_l1 : V4Fn :=
  let blocks1 := match smallSubgroupAccept_l1.blocks[20]? with
    | some b20 => smallSubgroupAccept_l1.blocks.set 20 { b20 with ops := [], term := .unreachable }
    | none => smallSubgroupAccept_l1.blocks
  let blocks2 := match blocks1[37]? with
    | some b37 => blocks1.set 37
        { b37 with ops := b37.ops.set 45 (.call 6 10 [19, 16, 14, 12]) }
    | none => blocks1
  { smallSubgroupAccept_l1 with blocks := blocks2 }

private def ss_l2 : V4Fn := ProofLib.V4.L2.raiseFn .erased ss_l1 {}

private theorem ssL1_atom_ok :
    checkArm64Atom smallSubgroupAcceptAtom ssCcTable ssHints ss_l1 = true := by
  decide +kernel

private theorem ssL1_no_tpidr :
    checkAtomNoTpidr smallSubgroupAcceptAtom ssHints = true := by
  decide +kernel

private theorem ssL2_allocas : ss_l2.allocas = [{ size := 4864, align := 16 }] := by
  decide +kernel

private theorem ss_ab0_mod16 {ab : AllocaId → BitVec 64}
    (hab : FrameChunksAbLayout ssHints.frameSize ssHints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  rcases hab with ⟨sp0, hsp0, rfl⟩
  change (sp0 + BitVec.ofInt 64 (-4944)).toNat % 16 = 0
  rw [BitVec.toNat_add, BitVec.toNat_ofInt]
  have h4944 : ((-4944 : Int) % (2 ^ 64 : Int)).toNat % 16 = 0 := by decide +kernel
  omega

/-- Callee/symbol address table matching `smallSubgroupAccept_hints`. -/
private def ssSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustNoAllocShimSym
  | 1 => pl.symAddr rustAllocSym
  | 2 => pl.symAddr privateKeyCalculateAgreementSym
  | 3 => pl.symAddr "memcpy"
  | 4 => pl.symAddr rustDeallocSym
  | 5 => pl.symAddr kyber1024DecapsulateSym
  | 6 => pl.atomAddr hkdfExtractAtom.id
  | 7 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId
  | 8 => pl.atomAddr hkdfExpandMultiInfoAtom.id
  | 9 => pl.atomAddr LibsignalBinary.Generated.Protocol.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
  | 10 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 11 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc5alloc18handle_alloc_error"
  | _ => 0#64

private def ssStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : SymId → Nat :=
  fun _ => pqxdhAcceptSubStack m

/-- `hkdfExtractSpec` specialized to `salt? = none` over `cc10` (`[x0, x1, x3, x4] -> []`,
since `x2` is dead/unwritten for `Option::None`). -/
private def hkdfExtractNoneV4Spec (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (outPtr ikmPtr : BitVec 64) (dqIkm : Dfrac) (ikm : List (BitVec 8))
    (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 10 4 0
    (fun xs => match xs with
      | [x0, x1, x3, x4] =>
        ⌜x0 = outPtr ∧ x1 = 0#64 ∧
          x3 = ikmPtr ∧ x4 = BitVec.ofNat 64 ikm.length ∧
          outPtr.toNat % 4 = 0 ∧ outPtr.toNat + 176 ≤ 2 ^ 64 ∧
          ikmPtr.toNat + ikm.length ≤ 2 ^ 64 ∧ ikm.length < 2 ^ 59⌝ ∗
        ptsToUninit outPtr 176 ∗ ptsTo ikmPtr dqIkm ikm ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      let prk := hkdfExtractRawBytes F none ikm
      ptsTo outPtr .full prk ∗ HmacSha256Own F (outPtr + 32#64) prk [] ∗
      ptsTo ikmPtr dqIkm ikm ∗ heap pa sa)

private theorem fnSpecAt_hkdfExtractNone {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (outPtr ikmPtr : BitVec 64) (dqIkm : Dfrac) (ikm : List (BitVec 8))
    (pa sa stackNeed : Nat)
    (hStack : (hkdfExtractSpec F (heap pa sa) outPtr 0#64 ikmPtr .full dqIkm none ikm).stackNeed ≤ stackNeed)
    (hOk : AbiCallOk onExit entry ctx
      (hkdfExtractSpec F (heap pa sa) outPtr 0#64 ikmPtr .full dqIkm none ikm) .sysv) :
    ctx ⊢ FnSpecAt onExit entry
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec
        { argLocs := [.x 0, .x 1, .x 3, .x 4], retLocs := [],
          stackNeed := stackNeed, flavor := .sysv }
        (hkdfExtractNoneV4Spec F heap outPtr ikmPtr dqIkm ikm pa sa)) := by
  refine fnSpecAt_of_abiCallOk ?_
  rw [AbiCallOk.def_iff] at hOk ⊢
  intro rb cap hsp hcap
  refine Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
      dsimp only [AtomSep.ABI.V2.CallSpec.toAbiSpec, ProofLib.Arm64.V4.V4CallSpec.toCallSpec,
        hkdfExtractNoneV4Spec, mkV4GprSpec, CallSig.readArgs, RegLoc.read,
        ProofLib.Arm64.V4.Bridges.matchGprList, ProofLib.Arm64.V4.abiValToValExact,
        AtomSep.ABI.V2.readGpr8, hkdfExtractSpec, HkdfSaltRegs, HkdfSaltMem, List.map]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx3, hx4, hal, hb1, hb2, hlt⟩ => ?_
      refine pure_sepConj_intro_left ⟨hx0, hx1, hx3, hx4, hal, hb1, hb2, hlt⟩ ?_
      sep_perm))))
    (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (by
        dsimp only [AtomSep.ABI.V2.CallSpec.toAbiSpec, ProofLib.Arm64.V4.V4CallSpec.toCallSpec,
          hkdfExtractNoneV4Spec, mkV4GprSpec, CallSig.readArgs, CallSig.readRets, RegLoc.read,
          ProofLib.Arm64.V4.Bridges.matchGprList, ProofLib.Arm64.V4.abiValToValExact,
          AtomSep.ABI.V2.readGpr8, hkdfExtractSpec, HkdfSaltMem, List.map]
        sep_perm)))))
    (hOk rb cap hsp (Nat.le_trans hStack hcap))

private def ssExt {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) : Arm64EnvCtx :=
  let e0 : Arm64EnvCtx := Arm64EnvCtx.empty (ssSymAddr pl) ssCcTable
  let e1 := e0.withCall 0 1 (noAllocShimV4Spec 1)
  let e2 := e1.withCallFam 1 2 (fun (p : Nat × Nat) =>
    rdlAllocV4Spec 2 m.Heap m.Block p.1 p.2)
  let e3 := e2.withCallFam 2 3
    (fun (p : BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × PrivateKey × PublicKey × Nat × Nat) =>
      calcAgrV4Spec 3 m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2)
  let e4 := e3.withCallFam 3 4 (fun (p : Dfrac × List (BitVec 8) × Nat) =>
    memcpyV4Spec 4 p.1 p.2.1 p.2.2)
  let e5 := e4.withCallFam 4 5 (fun (p : BitVec 64 × Nat × Nat × Nat) =>
    deallocV4Spec 5 m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2)
  let e6 := e5.withCallFam 5 3
    (fun (p : { q : BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × List (BitVec 8) × List (BitVec 8) //
        Kyber1024DecapsTerminates q.2.2.2.2.2.1 }) =>
      decapsTermV4Spec 3 kyberDecaps p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1
        p.1.2.2.2.2.2.1 p.1.2.2.2.2.2.2)
  let e7 := e6.withCallFam 6 10
    (fun (p : BitVec 64 × BitVec 64 × Dfrac × List (BitVec 8) × Nat × Nat) =>
      hkdfExtractNoneV4Spec F m.Heap p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
  e7.withCallFam 8 7
    (fun (p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × Dfrac ×
        List (BitVec 8) × List (BitVec 8) × Nat × Nat × Nat) =>
      hkdfExpandV4Spec 7 F m.Heap p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2)

private theorem ssExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (halloc : ∀ pa sa,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hdealloc : ∀ ptr sz pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr sz pa sa m.freeStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (hagr : ∀ sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa,
      AbiCallOk onExit (pl.symAddr privateKeyCalculateAgreementSym) ctx
        (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa))
    (hdecaps : ∀ skP ctP outP dqSk dqCt sk ct,
      AbiCallOk onExit (pl.symAddr kyber1024DecapsulateSym) ctx
        (kyberDecapsTermCallSpec kyberDecaps 65536 skP ctP outP dqSk dqCt sk ct))
    (hmemcpy : ∀ dq src,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src))
    (hexp : ∀ hkdfP infoCellP infoP okmP dqH dqC dqI prk info okmLen pa sa,
      AbiCallOk onExit (pl.atomAddr hkdfExpandMultiInfoAtom.id) ctx
        (hkdfExpandMultiInfoSpec F (m.Heap pa sa) hkdfP infoCellP infoP okmP
          dqH dqC dqI prk info okmLen))
    (hext : ∀ outP saltP ikmP dqS dqI salt? ikm pa sa,
      AbiCallOk onExit (pl.atomAddr hkdfExtractAtom.id) ctx
        (hkdfExtractSpec F (m.Heap pa sa) outP saltP ikmP dqS dqI salt? ikm)) :
    Arm64ExtSound onExit ctx (ssExt pl F kyberDecaps m) (ssStackOf m) .sysv := by
  dsimp only [ssExt, noAllocShimV4Spec, rdlAllocV4Spec, calcAgrV4Spec, memcpyV4Spec,
    deallocV4Spec, decapsTermV4Spec, hkdfExpandV4Spec]
  refine arm64ExtSound_withCallFam_abiCallOk_gpr ?_
    (by change ssCcTable.lookup 7 = some _; decide +kernel) ?_
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => hexp p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
      p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2)
  swap
  · intro _; simp only [hkdfExpandMultiInfoSpec, ssStackOf, pqxdhAcceptSubStack]; omega
  refine arm64ExtSound_withCallFam ?_ (cc := ssCc10)
    (sig := { argLocs := [.x 0, .x 1, .x 3, .x 4], retLocs := [],
              stackNeed := pqxdhAcceptSubStack m, flavor := .sysv })
    rfl rfl (fun p => fnSpecAt_hkdfExtractNone F m.Heap p.1 p.2.1 p.2.2.1 p.2.2.2.1
      p.2.2.2.2.1 p.2.2.2.2.2 (pqxdhAcceptSubStack m)
      (by simp only [hkdfExtractSpec, pqxdhAcceptSubStack]; omega)
      (hext p.1 0#64 p.2.1 .full p.2.2.1 none p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2))
  refine arm64ExtSound_withCallFam_sret ?_
    (by change ssCcTable.lookup 3 = some _; decide +kernel) ?_
    (fun p _ => by
      dsimp only [kyberDecapsTermCallSpec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx8, hdk, hct, hb1, hb2, hb3⟩ => ?_
      exact pure_sepConj_intro_left ⟨hx0, hx1, hx8, hdk, hct, p.property, hb1, hb2, hb3⟩ Entails.rfl)
    (fun _ _ _ => Entails.rfl)
    (fun p => hdecaps p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1
      p.1.2.2.2.2.2.1 p.1.2.2.2.2.2.2)
  swap
  · intro _; simp only [kyberDecapsTermCallSpec, ssStackOf, pqxdhAcceptSubStack]; omega
  refine arm64ExtSound_withCallFam_abiCallOk_gpr ?_
    (by change ssCcTable.lookup 5 = some _; decide +kernel) ?_
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => hdealloc p.1 p.2.1 p.2.2.1 p.2.2.2)
  swap
  · intro _; simp only [freeBlockNoRefundSpec, ssStackOf, pqxdhAcceptSubStack]; omega
  refine arm64ExtSound_withCallFam_abiCallOk_gpr ?_
    (by change ssCcTable.lookup 4 = some _; decide +kernel) ?_
    (fun _ _ => by
      dsimp only [memcpyUninitSpec]
      refine pure_sepConj_elim_left fun ⟨hn, hlen, hdb, hsb⟩ => ?_
      rw [← hn] at hlen hdb hsb ⊢
      exact pure_sepConj_intro_left ⟨hlen, hdb, hsb⟩ Entails.rfl)
    (fun _ _ _ => Entails.rfl)
    (fun p => hmemcpy p.1 p.2.1)
  swap
  · intro _; simp only [memcpyUninitSpec, ssStackOf, pqxdhAcceptSubStack]; omega
  refine arm64ExtSound_withCallFam_sret ?_
    (by change ssCcTable.lookup 3 = some _; decide +kernel) ?_
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => hagr p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
      p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2)
  swap
  · intro _; simp only [privateKeyCalculateAgreementSpec, ssStackOf, pqxdhAcceptSubStack]; omega
  refine arm64ExtSound_withCallFam_abiCallOk_gpr ?_
    (by change ssCcTable.lookup 2 = some _; decide +kernel) ?_
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => halloc p.1 p.2)
  swap
  · intro _; simp only [rdlAllocSpec, ssStackOf, pqxdhAcceptSubStack]; omega
  refine arm64ExtSound_withCall_abiCallOk_gpr ?_
    (by change ssCcTable.lookup 1 = some _; decide +kernel) ?_
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    hshim
  swap
  · simp only [rustNoAllocShimSpec, ssStackOf, pqxdhAcceptSubStack]; omega
  exact arm64ExtSound_empty (ssSymAddr pl) ssCcTable (ssStackOf m)

private theorem ss_lowerSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded smallSubgroupAcceptAtom pl)
    (hnoVen : ∀ off, pl.veneerAt smallSubgroupAcceptAtom.id off = none) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr smallSubgroupAcceptAtom.id) ctx
      (machEnvCtx onExit ctx (ssExt pl F kyberDecaps m) (ssStackOf m) .sysv)
      smallSubgroupAccept_cc (4944 + pqxdhAcceptSubStack m) .sysv
      (FrameChunksAbLayout ssHints.frameSize ssHints.chunks) ss_l2 := by
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded smallSubgroupAcceptAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers hnoVen)
  have hTailTop : ∀ d ∈ ssHints.callees,
      ProofLib.Arm64.V4.arm64CalleeHasJump26 smallSubgroupAcceptAtom d = true →
      d.stackNeed ≤ ProofLib.Arm64.V4.frameChunksTopNonAllocaBytes ssHints.chunks →
      ssStackOf m d.sym ≤ ProofLib.Arm64.V4.frameChunksTopNonAllocaBytes ssHints.chunks := by
    intro d hd hj hle
    have hfalse : ssHints.callees.all (fun d =>
        !(ProofLib.Arm64.V4.arm64CalleeHasJump26 smallSubgroupAcceptAtom d &&
          decide (d.stackNeed ≤ ProofLib.Arm64.V4.frameChunksTopNonAllocaBytes ssHints.chunks))) = true := by
      decide +kernel
    have hmem := List.all_eq_true.mp hfalse d hd
    simp [hj, hle] at hmem
  have hL1 : Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr smallSubgroupAcceptAtom.id) ctx
      (machEnvCtx onExit ctx (ssExt pl F kyberDecaps m) (ssStackOf m) .sysv)
      smallSubgroupAccept_cc (4944 + pqxdhAcceptSubStack m) .sysv
      (FrameChunksAbLayout ssHints.frameSize ssHints.chunks) ss_l1 := by
    have hframeEq : ssHints.frameSize + pqxdhAcceptSubStack m = 4944 + pqxdhAcceptSubStack m := rfl
    rw [← hframeEq]
    refine arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit smallSubgroupAcceptAtom pl ctx
      ssCcTable smallSubgroupAccept_cc ssHints ss_l1
      (machEnvCtx onExit ctx (ssExt pl F kyberDecaps m) (ssStackOf m) .sysv)
      (pqxdhAcceptSubStack m) (fun d => ssStackOf m d.sym)
      rfl
      (by intro l hl; dsimp only [Arm64Loc.aapcs64Preserved, smallSubgroupAccept_cc] at hl ⊢; simp_all)
      hcode hven ssL1_atom_ok ssL1_no_tpidr
      (fun _ _ => Nat.le_refl _)
      (hCalls := ?_) (hDataRefs := ?_) (hSyms := ?_) (hTailTop := Or.inr (Or.inr hTailTop))
    · intro desc calleeCc sig spec hmem hlk hsig hcall
      dsimp only [ssHints, smallSubgroupAccept_hints] at hmem
      simp only [List.map_cons, List.map_nil, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨rfl, ?_⟩ <;>
        · have hFn := machEnvCtx_fnSpecAt (ext := ssExt pl F kyberDecaps m)
            (stackOf := ssStackOf m) (flavor := .sysv) hlk hsig hcall
          convert hFn using 2
          simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
            AtomSep.ObjLink.LinkPlacement.targetBase, ssExt,
            ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_symAddr,
            ProofLib.Arm64.V4.Arm64EnvCtx.withCall_symAddr,
            show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          rfl
    · intro _ hmem; simp [ssHints, smallSubgroupAccept_hints] at hmem
    · intro desc hmem
      dsimp only [ssHints, smallSubgroupAccept_hints] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl
      simp only [machEnvCtx, ssExt, AtomSep.ObjLink.LinkPlacement.resolveTarget,
        AtomSep.ObjLink.LinkPlacement.targetBase,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
  exact abiLowerSoundTermNoTpidrWith_raiseFn hL1

private theorem ssExt_calls_noAllocShim (pl : LinkPlacement) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl) :
    (ssExt pl F kyberDecaps m).calls 0 1 (noAllocShimV4Spec 1) :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))))))

private theorem ssExt_calls_rdlAlloc (pl : LinkPlacement) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl) (pa sa : Nat) :
    (ssExt pl F kyberDecaps m).calls 1 2 (rdlAllocV4Spec 2 m.Heap m.Block pa sa) :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, ⟨pa, sa⟩, rfl⟩))))))

private theorem ssExt_calls_calcAgr (pl : LinkPlacement) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl)
    (sretPtr skPtr pkPtr : BitVec 64) (dqSk dqPk : Dfrac)
    (sk : PrivateKey) (pk : PublicKey) (pa sa : Nat) :
    (ssExt pl F kyberDecaps m).calls 2 3
      (calcAgrV4Spec 3 m sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa) :=
  .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl,
    ⟨sretPtr, skPtr, pkPtr, dqSk, dqPk, sk, pk, pa, sa⟩, rfl⟩)))))

private theorem ssExt_calls_memcpy (pl : LinkPlacement) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl)
    (dq : Dfrac) (srcBs : List (BitVec 8)) (n : Nat) :
    (ssExt pl F kyberDecaps m).calls 3 4 (memcpyV4Spec 4 dq srcBs n) :=
  .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, ⟨dq, srcBs, n⟩, rfl⟩))))

private theorem ssExt_calls_dealloc (pl : LinkPlacement) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (req pa sa : Nat) :
    (ssExt pl F kyberDecaps m).calls 4 5 (deallocV4Spec 5 m.Heap m.Block ptr req pa sa) :=
  .inr (.inr (.inr (.inl ⟨rfl, rfl, ⟨ptr, req, pa, sa⟩, rfl⟩)))

private theorem ssExt_calls_decaps (pl : LinkPlacement) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl)
    (dkPtr ctPtr sretPtr : BitVec 64) (dqDk dqCt : Dfrac) (dk ct : List (BitVec 8))
    (hTerm : Kyber1024DecapsTerminates dk) :
    (ssExt pl F kyberDecaps m).calls 5 3
      (decapsTermV4Spec 3 kyberDecaps dkPtr ctPtr sretPtr dqDk dqCt dk ct) :=
  .inr (.inr (.inl ⟨rfl, rfl, ⟨⟨dkPtr, ctPtr, sretPtr, dqDk, dqCt, dk, ct⟩, hTerm⟩, rfl⟩))

private theorem ssExt_calls_hkdfExtract (pl : LinkPlacement) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl)
    (outPtr ikmPtr : BitVec 64) (dqIkm : Dfrac) (ikm : List (BitVec 8)) (pa sa : Nat) :
    (ssExt pl F kyberDecaps m).calls 6 10
      (hkdfExtractNoneV4Spec F m.Heap outPtr ikmPtr dqIkm ikm pa sa) :=
  .inr (.inl ⟨rfl, rfl, ⟨outPtr, ikmPtr, dqIkm, ikm, pa, sa⟩, rfl⟩)

private theorem ssExt_calls_hkdfExpand (pl : LinkPlacement) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    {onExit : ProcessOutcome → Prop} (m : MallocngIface onExit pl)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64)
    (dqHkdf dqCell dqInfo : Dfrac) (prk info : List (BitVec 8)) (okmLen pa sa : Nat) :
    (ssExt pl F kyberDecaps m).calls 8 7
      (hkdfExpandV4Spec 7 F m.Heap hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo
        prk info okmLen pa sa) :=
  .inl ⟨rfl, rfl, ⟨hkdfPtr, infoCellPtr, infoPtr, okmPtr, dqHkdf, dqCell, dqInfo,
    prk, info, okmLen, pa, sa⟩, rfl⟩

/-! ## 3. Straight-Line Happy-Path V5 Block Proofs (`B0 → B45`) -/

private structure SsEnv
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (acceptRes : Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8))) where
  ext : Arm64EnvCtx
  ab : AllocaId → BitVec 64
  sretPtr : BitVec 64
  paramsPtr : BitVec 64
  ctBoxPtr : BitVec 64
  dqP : Dfrac
  dqCt : Dfrac
  ourIk : IdentityKey
  ourIdSk : PrivateKey
  ourSpkKp : KeyPair
  theirIk : IdentityKey
  theirEk : PublicKey
  kpkPub : List (BitVec 8)
  kpkSec : List (BitVec 8)
  ctBs : List (BitVec 8)
  selfSess : Bool
  physAvail : Nat
  slotsAvail : Nat
  retPost : List Val → SepProp
  hSymAddr : ext.symAddr = ssSymAddr pl
  hExtCalls : ∀ {sym cc spec}, (ssExt pl F kyberDecaps m).calls sym cc spec → ext.calls sym cc spec
  hab_bnd : (ab 0).toNat + 4864 ≤ Arm64.USER_VA_LIMIT
  hab_mod16 : (ab 0).toNat % 16 = 0
  hsretAl : sretPtr.toNat % 8 = 0
  hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64
  hpa0 : pqxdhAcceptPhysNeed ≤ physAvail
  hsa0 : pqxdhAcceptSlotsNeed ≤ slotsAvail
  hOkPost : ∀ (sec : List (BitVec 8)) (pa sa : Nat),
    acceptRes = .ok (pqxdhDeriveKeys F sec) →
    physAvail - pqxdhAcceptPhysNeed ≤ pa →
    slotsAvail - pqxdhAcceptSlotsNeed ≤ sa →
    (PqxdhAcceptResultOwn m.Block sretPtr .full (.ok (pqxdhDeriveKeys F sec)) ∗
      RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP ourIk ourIdSk ourSpkKp theirIk theirEk
        kpkPub kpkSec none selfSess ∗
      RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
      m.Heap pa sa) ⊢ retPost []

section SsPhases

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {F : ShaCompress}
  {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
  {acceptRes : Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8))}

private abbrev SsEnv.mc (e : SsEnv ctx m F kyberDecaps acceptRes) :
    MidBlockCtx arm64V4Arch .erased where
  prog := MidProg.empty
  ext := e.ext
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := ss_l2
  ab := e.ab
  post := fun rs => |==> (midAllocaRes arm64V4Arch.logic [{ size := 4864, align := 16 }] e.ab ∗ e.retPost rs)
  tailPost := fun rs => |==> (midAllocaRes arm64V4Arch.logic [{ size := 4864, align := 16 }] e.ab ∗ e.retPost rs)

private theorem SsEnv.ab0_bnd (e : SsEnv ctx m F kyberDecaps acceptRes)
    (off len : Nat) (h : off + len ≤ 4864) :
    (e.ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have h1 := e.hab_bnd; dsimp only [Arm64.USER_VA_LIMIT] at h1; bv_omega

private abbrev SsEnv.paramsAndCt (e : SsEnv ctx m F kyberDecaps acceptRes) : SepProp :=
  RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP e.ourIk e.ourIdSk e.ourSpkKp e.theirIk
    e.theirEk e.kpkPub e.kpkSec none e.selfSess ∗
  RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs

private abbrev SsEnv.stackLive (e : SsEnv ctx m F kyberDecaps acceptRes)
    (secBuf len : BitVec 64) : SepProp :=
  ptsToUninit (e.ab 0) 8 ∗
  ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
  ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗
  ptsToU64 (e.ab 0 + 24#64) .full len ∗
  ptsToUninit (e.ab 0 + 32#64) 4832

private abbrev SsEnv.dh1 (e : SsEnv ctx m F kyberDecaps acceptRes) : List (BitVec 8) :=
  (x25519Ref e.ourSpkKp.privateKey.bytes e.theirIk.publicKey.bytes).toList

private abbrev SsEnv.dh2 (e : SsEnv ctx m F kyberDecaps acceptRes) : List (BitVec 8) :=
  (x25519Ref e.ourIdSk.bytes e.theirEk.bytes).toList

private abbrev SsEnv.dh3 (e : SsEnv ctx m F kyberDecaps acceptRes) : List (BitVec 8) :=
  (x25519Ref e.ourSpkKp.privateKey.bytes e.theirEk.bytes).toList

private theorem ss_b6_absorbs_bupd :
    ProofLib.Core.V5.blockAbsorbsBupd ss_l2 4 6 false = true := by
  decide +kernel

private theorem ss_b11_absorbs_bupd :
    ProofLib.Core.V5.blockAbsorbsBupd ss_l2 4 11 false = true := by
  decide +kernel

private theorem ss_b39_absorbs_bupd :
    ProofLib.Core.V5.blockAbsorbsBupd ss_l2 2 39 false = true := by
  decide +kernel

private theorem ss_post_of_uninit_bupd (e : SsEnv ctx m F kyberDecaps acceptRes) :
    ((|==> ptsToUninit (e.ab 0) 4864) ∗ e.retPost []) ⊢ (e.mc).post [] := by
  dsimp only [SsEnv.mc]
  rw [ProofLib.Core.V5.midAllocaRes_singleton]
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  change (ptsToUninit (e.ab 0) 4864 ∗ e.retPost []) ⊢
    ((⌜(e.ab 0).toNat + 4864 ≤ 2 ^ 64⌝ ∗ ptsToUninit (e.ab 0) 4864 ∗ emp) ∗ e.retPost [])
  exact sepConj_mono_left _ (pure_sepConj_intro_left
    (by have h1 := e.hab_bnd; dsimp only [Arm64.USER_VA_LIMIT] at h1; bv_omega) (by sep_perm))

private theorem ss_l2_block_eq (bid : Nat) (hne20 : bid ≠ 20) (hne37 : bid ≠ 37) :
    ss_l2.blocks[bid]? = smallSubgroupAccept_l2.blocks[bid]? := by
  refine raiseFn_patch_getElem?_ne .erased {} (Or.inl rfl) ?_
  dsimp only [ss_l1]
  have h20 : (smallSubgroupAccept_l1.blocks[20]?).isSome = true := by decide +kernel
  have h37 : (smallSubgroupAccept_l1.blocks[37]?).isSome = true := by decide +kernel
  cases hb20 : smallSubgroupAccept_l1.blocks[20]? with
  | none => simp [hb20] at h20
  | some b20 =>
    dsimp only
    rw [List.getElem?_set_ne (by decide : (20 : Nat) ≠ 37)]
    cases hb37 : smallSubgroupAccept_l1.blocks[37]? with
    | none => simp [hb37] at h37
    | some b37 =>
      dsimp only
      rw [List.getElem?_set_ne (Ne.symm hne37), List.getElem?_set_ne (Ne.symm hne20)]

private def ssB37_preOps : List Op :=
  match smallSubgroupAccept_l2.blocks[37]? with
  | some b => (b.ops.set 45 (.call 6 10 [19, 16, 14, 12])).take 46
  | none => []

private def ssB37_midOps : List Op :=
  match smallSubgroupAccept_l2.blocks[37]? with | some b => (b.ops.drop 46).take 69 | none => []

private def ssB37_tailOps : List Op :=
  match smallSubgroupAccept_l2.blocks[37]? with | some b => b.ops.drop 115 | none => []

private theorem ss_l2_block_37 :
    ss_l2.blocks[37]? = some {
      params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64],
      ops := ssB37_preOps ++ ssB37_midOps ++ ssB37_tailOps,
      term := Term.br 38 [143, 142, 140, 139, 7, 4, 10] } := by
  decide +kernel

attribute [local irreducible] ss_l2

private theorem ss_b39_dealloc_ret (e : SsEnv ctx m F kyberDecaps acceptRes)
    (secBuf : BitVec 64) (pa sa : Nat) (hsecNe : secBuf ≠ 0#64) :
    ((|==> ptsToUninit (e.ab 0) 4864) ∗ ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗
      m.Heap pa sa ∗ (m.Heap pa sa -∗ e.retPost [])) ⊢
    (e.mc).wpBlk 39 [Val.int .w64 192#64, Val.int .w64 secBuf] := by
  refine Entails.trans ?_ (wpBlockTerm_enter_from
    ((ss_l2_block_eq 39 (by decide) (by decide)).trans (by v4_reduce_l2_block)))
  prog_steps_block
  prog_ext_call! (e.hExtCalls (ssExt_calls_dealloc pl F kyberDecaps m secBuf 192 pa sa)) => _
  prog_steps_block
  refine Entails.trans ?_ (wpBlockTerm_enter_from
    ((ss_l2_block_eq 45 (by decide) (by decide)).trans (by v4_reduce_l2_block)))
  prog_steps_block
  refine Entails.trans ?_ (ss_post_of_uninit_bupd e)
  refine Entails.trans (by sep_perm :
    _ ⊢ (|==> ptsToUninit (e.ab 0) 4864) ∗ ((m.Heap pa sa -∗ e.retPost []) ∗ m.Heap pa sa)) ?_
  exact sepConj_mono_right _ (sepImp_elim Entails.rfl)

/-- `B0 → B1 → B2 → B3 → B4 → B6`: stack probe, alloc 192 B `secBuf`, write `0xff*32`,
compute `DH1`, append `dh1` to `secBuf`, dealloc `dh1Buf`, jump to `B6`. -/
private theorem ss_b0_to_b6 (e : SsEnv ctx m F kyberDecaps acceptRes)
    (sretBs : List (BitVec 8)) (Frame : SepProp)
    (hdh1f : (e.dh1 == List.replicate 32 0#8) = false)
    (hB6 : ∀ (secBuf : BitVec 64), secBuf ≠ 0#64 → secBuf.toNat + 192 ≤ 2 ^ 64 →
      (|==> (e.stackLive secBuf 64#64 ∗
        ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1) ∗
        ptsToUninit (secBuf + 64#64) 128 ∗ m.Block secBuf 192 ∗
        ptsTo e.sretPtr .full sretBs ∗
        PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
        m.Heap (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32)
          (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32) ∗ Frame)) ⊢
      (e.mc).wpBlk 6 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr,
        Val.int .w64 (e.ab 0 + 4864#64), Val.int .w64 secBuf, Val.int .w64 64#64]) :
    (ptsToUninit (e.ab 0) 4864 ∗ ptsTo e.sretPtr .full sretBs ∗
      PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
      PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
      m.Heap e.physAvail e.slotsAvail ∗ Frame) ⊢
    (e.mc).wpBlk 0 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr] := by
  have hpa192 : mallocPhysCost 192 ≤ e.physAvail := by
    have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega
  have hsa192 : mallocSlotsCost 192 ≤ e.slotsAvail := by
    have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega
  have hpa1_32 : mallocPhysCost 32 ≤ e.physAvail - mallocPhysCost 192 := by
    have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega
  have hsa1_32 : mallocSlotsCost 32 ≤ e.slotsAvail - mallocSlotsCost 192 := by
    have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega
  have hb0Sp : ptsToUninit (e.ab 0) 4864 ⊢
      ptsToUninit (e.ab 0) 768 ∗ ptsToUninit (e.ab 0 + 768#64) 8 ∗ ptsToUninit (e.ab 0 + 776#64) 4088 := by
    have s1 := uninit_split (e.ab 0) 768 4096 (by omega)
    have s2 := uninit_split (e.ab 0 + 768#64) 8 4088 (by omega)
    rw [bv64_add_add] at s2
    exact Entails.trans s1 (sepConj_mono_right _ s2)
  refine Entails.trans (sepConj_mono_left _ hb0Sp) ?_
  refine Entails.trans ?_ (wpBlockTerm_enter_from
    ((ss_l2_block_eq 0 (by decide) (by decide)).trans (by v4_reduce_l2_block)))
  prog_steps_block
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := MidProg.empty) (xs := [])
    rfl (e.hExtCalls (ssExt_calls_noAllocShim pl F kyberDecaps m)) rfl rfl
    (F := ptsToUninit (e.ab 0) 4864 ∗ ptsTo e.sretPtr .full sretBs ∗
      PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
      PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
      m.Heap e.physAvail e.slotsAvail ∗ Frame) ?_ ?_
  · refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (e.ab 0) 768 ∗ ptsTo (e.ab 0 + 768#64) .full (leBytes64 0#64) ∗
        ptsToUninit (e.ab 0 + 776#64) 4088) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (forget_b0_stack (e.ab 0))) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))
  prog_steps_block
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (P := MidProg.empty) (xs := [192#64, 1#64])
    rfl (e.hExtCalls (ssExt_calls_rdlAlloc pl F kyberDecaps m e.physAvail e.slotsAvail)) rfl rfl
    (F := ptsToUninit (e.ab 0) 4864 ∗ ptsTo e.sretPtr .full sretBs ∗
      PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
      PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗ Frame) ?_ fun secBuf => ?_
  · refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        hpa192, hsa192⟩ Entails.rfl))
    sep_perm
  dsimp only
  simp only [show (192#64 : BitVec 64).toNat = 192 from rfl]
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜secBuf ≠ 0#64 ∧ secBuf.toNat % 16 = 0 ∧ secBuf.toNat + 192 ≤ Arm64.USER_VA_LIMIT ∧
          secBuf.toNat + 192 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hsecNe, _, _, hsecBnd⟩ => ?_
  prog_steps_block
  simp only [hsecNe, beq_iff_eq, ite_false]
  -- Enter B1
  have habSp : ptsToUninit (e.ab 0) 4864 ⊢
      ptsToUninit (e.ab 0) 8 ∗ ptsToUninit (e.ab 0 + 8#64) 8 ∗ ptsToUninit (e.ab 0 + 16#64) 8 ∗
      ptsToUninit (e.ab 0 + 24#64) 8 ∗ ptsToUninit (e.ab 0 + 32#64) 24 ∗ ptsToUninit (e.ab 0 + 56#64) 4808 := by
    have s1 := uninit_split (e.ab 0) 8 4856 (by omega)
    have s2 := uninit_split (e.ab 0 + 8#64) 8 4848 (by omega)
    have s3 := uninit_split (e.ab 0 + 16#64) 8 4840 (by omega)
    have s4 := uninit_split (e.ab 0 + 24#64) 8 4832 (by omega)
    have s5 := uninit_split (e.ab 0 + 32#64) 24 4808 (by omega)
    rw [bv64_add_add] at s2 s3 s4 s5
    exact Entails.trans s1 (sepConj_mono_right _ (Entails.trans s2 (sepConj_mono_right _
      (Entails.trans s3 (sepConj_mono_right _ (Entails.trans s4 (sepConj_mono_right _ s5)))))))
  have hsecSp : ptsToUninit secBuf 192 ⊢
      ptsToUninit secBuf 16 ∗ ptsToUninit (secBuf + 16#64) 16 ∗
      ptsToUninit (secBuf + 32#64) 32 ∗ ptsToUninit (secBuf + 64#64) 128 := by
    have s1 := uninit_split secBuf 16 176 (by omega)
    have s2 := uninit_split (secBuf + 16#64) 16 160 (by omega)
    have s3 := uninit_split (secBuf + 32#64) 32 128 (by omega)
    rw [bv64_add_add] at s2 s3
    exact Entails.trans s1 (sepConj_mono_right _ (Entails.trans s2 (sepConj_mono_right _ s3)))
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf 192 ∗ _) ?_
  refine Entails.trans (sepConj_mono habSp (sepConj_mono_left _ hsecSp)) ?_
  have h_ab32_24 : (e.ab 0 + 32#64).toNat + 24 ≤ 2 ^ 64 := e.ab0_bnd 32 24 (by omega)
  refine Entails.trans ?_ (wpBlockTerm_enter_from
    ((ss_l2_block_eq 1 (by decide) (by decide)).trans (by v4_reduce_l2_block)))
  prog_steps_block
  have hCallAgr1 := e.hExtCalls (ssExt_calls_calcAgr pl F kyberDecaps m (e.ab 0 + 32#64)
    (e.paramsPtr + 96#64) (e.paramsPtr + 128#64) e.dqP e.dqP e.ourSpkKp.privateKey e.theirIk.publicKey
    (e.physAvail - mallocPhysCost 192) (e.slotsAvail - mallocSlotsCost 192))
  dsimp only [calcAgrV4Spec] at hCallAgr1
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_sret (P := MidProg.empty)
    (sretPtr := e.ab 0 + 32#64) (xs := [e.paramsPtr + 96#64, e.paramsPtr + 128#64])
    rfl hCallAgr1 rfl rfl
    (F := ptsTo (secBuf + 16#64) .full (Val.encodeLE ProofLib.V4.MemW.w128 (Val.v128 0xffffffffffffffffffffffffffffffff#128)) ∗
      ptsTo secBuf .full (Val.encodeLE ProofLib.V4.MemW.w128 (Val.v128 0xffffffffffffffffffffffffffffffff#128)) ∗
      ptsTo (e.ab 0 + 24#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int .w64 32#64)) ∗
      ptsTo (e.ab 0 + 16#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int .w64 secBuf)) ∗
      ptsTo (e.ab 0 + 8#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int .w64 192#64)) ∗
      ptsToUninit (e.ab 0) 8 ∗ ptsToUninit (e.ab 0 + 56#64) 4808 ∗
      ptsToUninit (secBuf + 32#64) 32 ∗ ptsToUninit (secBuf + 64#64) 128 ∗
      m.Block secBuf 192 ∗ ptsTo e.sretPtr .full sretBs ∗ Frame) ?_ ?_
  · refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨rfl, rfl, rfl, h_ab32_24, hpa1_32, hsa1_32⟩ Entails.rfl))
    sep_cancel
  refine Entails.trans (by sep_perm :
    _ ⊢ CurveAgreementResultOwn m.Heap m.Block (e.physAvail - mallocPhysCost 192)
          (e.slotsAvail - mallocSlotsCost 192) (e.ab 0 + 32#64)
          e.ourSpkKp.privateKey e.theirIk.publicKey ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (by unfold CurveAgreementResultOwn; exact Entails.rfl)) ?_
  dsimp only; rw [hdh1f]; simp only [Bool.false_eq_true, ite_false]
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun _ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ RustBoxSliceOwn m.Block ((e.ab 0 + 32#64) + 8#64) .full e.dh1 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (by unfold RustBoxSliceOwn; exact Entails.rfl)) ?_
  refine sepExists_elim_left fun dh1Buf => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, _, hdh1Ne, hdh1Bnd⟩ => ?_
  have hdh1Len : e.dh1.length = 32 := (x25519Ref _ _).toList_length
  simp only [bv64_add_add, BitVec.reduceAdd, hdh1Len, show (32 : Nat) ≠ 0 by omega, ite_false, ite_true]
  have hsec32Bnd : (secBuf + 32#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  prog_steps_block
  refine Entails.trans ?_ (wpBlockTerm_enter_from
    ((ss_l2_block_eq 2 (by decide) (by decide)).trans (by v4_reduce_l2_block)))
  prog_steps_block
  refine Entails.trans ?_ (wpBlockTerm_enter_from
    ((ss_l2_block_eq 3 (by decide) (by decide)).trans (by v4_reduce_l2_block)))
  prog_steps_block
  refine Entails.trans ?_ (wpBlockTerm_enter_from
    ((ss_l2_block_eq 4 (by decide) (by decide)).trans (by v4_reduce_l2_block)))
  prog_steps_block
  have hCallMc1 := e.hExtCalls (ssExt_calls_memcpy pl F kyberDecaps m .full e.dh1 32)
  dsimp only [memcpyV4Spec] at hCallMc1
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (P := MidProg.empty)
    (xs := [secBuf + 32#64, dh1Buf, 32#64]) rfl hCallMc1 rfl rfl
    (F := ptsTo (e.ab 0 + 32#64) .full (leBytes64 0#64) ∗
      ptsTo (e.ab 0 + 40#64) .full (leBytes64 dh1Buf) ∗
      ptsTo (e.ab 0 + 48#64) .full (leBytes64 32#64) ∗
      m.Block dh1Buf 32 ∗
      m.Heap (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32)
        (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32) ∗
      ptsTo (secBuf + 16#64) .full (Val.encodeLE ProofLib.V4.MemW.w128 (Val.v128 0xffffffffffffffffffffffffffffffff#128)) ∗
      ptsTo secBuf .full (Val.encodeLE ProofLib.V4.MemW.w128 (Val.v128 0xffffffffffffffffffffffffffffffff#128)) ∗
      ptsTo (e.ab 0 + 24#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int .w64 32#64)) ∗
      ptsTo (e.ab 0 + 16#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int .w64 secBuf)) ∗
      ptsTo (e.ab 0 + 8#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int .w64 192#64)) ∗
      ptsToUninit (e.ab 0) 8 ∗ ptsToUninit (e.ab 0 + 56#64) 4808 ∗
      ptsToUninit (secBuf + 64#64) 128 ∗ m.Block secBuf 192 ∗
      ptsTo e.sretPtr .full sretBs ∗
      PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
      PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗ Frame) ?_ fun _r1 => ?_
  · refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨rfl, hdh1Len, hsec32Bnd, hdh1Bnd⟩ Entails.rfl))
    dsimp only [ptsToU64]; sep_perm
  prog_steps_block
  have hCallFr1 := e.hExtCalls (ssExt_calls_dealloc pl F kyberDecaps m dh1Buf 32
    (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32)
    (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32))
  dsimp only [deallocV4Spec] at hCallFr1
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := MidProg.empty)
    (xs := [dh1Buf, 32#64, 1#64]) rfl hCallFr1 rfl rfl
    (F := ptsTo (e.ab 0 + 24#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int .w64 64#64)) ∗
      ptsTo (secBuf + 32#64) .full e.dh1 ∗
      ptsTo (e.ab 0 + 32#64) .full (leBytes64 0#64) ∗
      ptsTo (e.ab 0 + 40#64) .full (leBytes64 dh1Buf) ∗
      ptsTo (e.ab 0 + 48#64) .full (leBytes64 32#64) ∗
      ptsTo (secBuf + 16#64) .full (Val.encodeLE ProofLib.V4.MemW.w128 (Val.v128 0xffffffffffffffffffffffffffffffff#128)) ∗
      ptsTo secBuf .full (Val.encodeLE ProofLib.V4.MemW.w128 (Val.v128 0xffffffffffffffffffffffffffffffff#128)) ∗
      ptsTo (e.ab 0 + 16#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int .w64 secBuf)) ∗
      ptsTo (e.ab 0 + 8#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int .w64 192#64)) ∗
      ptsToUninit (e.ab 0) 8 ∗ ptsToUninit (e.ab 0 + 56#64) 4808 ∗
      ptsToUninit (secBuf + 64#64) 128 ∗ m.Block secBuf 192 ∗
      ptsTo e.sretPtr .full sretBs ∗
      PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
      PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗ Frame) ?_ ?_
  · dsimp only
    refine Entails.trans (by sep_cancel : _ ⊢ ptsTo dh1Buf .full e.dh1 ∗
      (ptsTo (e.ab 0 + 24#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int .w64 64#64)) ∗
      ptsTo (secBuf + 32#64) .full e.dh1 ∗
      ptsTo (e.ab 0 + 32#64) .full (leBytes64 0#64) ∗
      ptsTo (e.ab 0 + 40#64) .full (leBytes64 dh1Buf) ∗
      ptsTo (e.ab 0 + 48#64) .full (leBytes64 32#64) ∗
      m.Block dh1Buf 32 ∗
      m.Heap (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32)
        (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32) ∗
      ptsTo (secBuf + 16#64) .full (Val.encodeLE ProofLib.V4.MemW.w128 (Val.v128 0xffffffffffffffffffffffffffffffff#128)) ∗
      ptsTo secBuf .full (Val.encodeLE ProofLib.V4.MemW.w128 (Val.v128 0xffffffffffffffffffffffffffffffff#128)) ∗
      ptsTo (e.ab 0 + 16#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int .w64 secBuf)) ∗
      ptsTo (e.ab 0 + 8#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int .w64 192#64)) ∗
      ptsToUninit (e.ab 0) 8 ∗ ptsToUninit (e.ab 0 + 56#64) 4808 ∗
      ptsToUninit (secBuf + 64#64) 128 ∗ m.Block secBuf 192 ∗
      ptsTo e.sretPtr .full sretBs ∗
      PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
      PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗ Frame)) ?_
    refine Entails.trans (sepConj_mono_left _ (forget_ptsTo dh1Buf e.dh1 32 hdh1Len)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨rfl, hdh1Ne⟩ Entails.rfl))
    sep_perm
  prog_steps_block
  have hsecJoin : (ptsTo secBuf .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
      ptsTo (secBuf + 16#64) .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
      ptsTo (secBuf + 32#64) .full e.dh1) ⊢
      ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1) := by
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo secBuf .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
            ptsTo (secBuf + 16#64) .full (leBytes128 0xffffffffffffffffffffffffffffffff#128)) ∗
          ptsTo (secBuf + 32#64) .full e.dh1) ?_
    refine Entails.trans (sepConj_mono_left _ (pack_ff32 secBuf)) ?_
    rw [ptsTo_append (addr := secBuf) (by simp [hdh1Len]), List.length_replicate]
    exact Entails.rfl
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
  refine Entails.trans (by
    dsimp only [ptsToU64]
    sep_cancel :
    _ ⊢ (ptsToU64 (e.ab 0 + 32#64) .full 0#64 ∗
          ptsToU64 ((e.ab 0 + 32#64) + 8#64) .full dh1Buf ∗
          ptsToU64 ((e.ab 0 + 32#64) + 16#64) .full 32#64) ∗
        (ptsTo secBuf .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
          ptsTo (secBuf + 16#64) .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
          ptsTo (secBuf + 32#64) .full e.dh1) ∗
        (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
          ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 64#64 ∗
          ptsToUninit (e.ab 0 + 56#64) 4808 ∗ ptsToUninit (secBuf + 64#64) 128 ∗
          m.Block secBuf 192 ∗ ptsTo e.sretPtr .full sretBs ∗
          PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
          PublicKeyAt (e.paramsPtr + 128#64) e.dqP e.theirIk.publicKey ∗
          m.Heap (e.physAvail - mallocPhysCost 192 - mallocPhysCost 32)
            (e.slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32) ∗ Frame)) ?_
  refine Entails.trans (sepConj_mono (forget_dh_sret24 (e.ab 0 + 32#64) _ _ _) (sepConj_mono_left _ hsecJoin)) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine Entails.trans (bupd_mono ?_) (hB6 secBuf hsecNe hsecBnd)
  have hm := uninit_merge (e.ab 0 + 32#64) 24 4808 (by omega)
  rw [bv64_add_add] at hm
  dsimp only [SsEnv.stackLive]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (e.ab 0 + 32#64) 24 ∗ ptsToUninit (e.ab 0 + 56#64) 4808) ∗ _) ?_
  exact Entails.trans (sepConj_mono_left _ hm) (by sep_perm)

/-- `B6 → B7 → B8 → B9 → B11`: compute `DH2`, append `dh2` to `secBuf + 64`, dealloc `dh2Buf`. -/
private theorem ss_b6_to_b11 (e : SsEnv ctx m F kyberDecaps acceptRes)
    (secBuf : BitVec 64) (pa sa : Nat) (Frame : SepProp)
    (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hpa32 : mallocPhysCost 32 ≤ pa) (hsa32 : mallocSlotsCost 32 ≤ sa)
    (hdh2f : (e.dh2 == List.replicate 32 0#8) = false)
    (hB11 : (|==> (e.stackLive secBuf 96#64 ∗
        ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2) ∗
        ptsToUninit (secBuf + 96#64) 96 ∗
        PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
        PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
        m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗ Frame)) ⊢
      (e.mc).wpBlk 11 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr,
        Val.int .w64 (e.ab 0 + 4864#64), Val.int .w64 secBuf, Val.int .w64 96#64]) :
    (e.stackLive secBuf 64#64 ∗
      ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1) ∗
      ptsToUninit (secBuf + 64#64) 128 ∗
      PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
      PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
      m.Heap pa sa ∗ Frame) ⊢
    (e.mc).wpBlk 6 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr,
      Val.int .w64 (e.ab 0 + 4864#64), Val.int .w64 secBuf, Val.int .w64 64#64] := by
  dsimp only [SsEnv.stackLive]
  have habSp := uninit_split (e.ab 0 + 32#64) 24 4808 (by omega)
  have hsecSp := uninit_split (secBuf + 64#64) 32 96 (by omega)
  rw [bv64_add_add] at habSp hsecSp
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit (e.ab 0 + 32#64) 4832 ∗ ptsToUninit (secBuf + 64#64) 128 ∗ _) ?_
  refine Entails.trans (sepConj_mono habSp (sepConj_mono_left _ hsecSp)) ?_
  have h_ab32_24 : (e.ab 0 + 32#64).toNat + 24 ≤ 2 ^ 64 := e.ab0_bnd 32 24 (by omega)
  refine Entails.trans ?_ (wpBlockTerm_enter_from
    ((ss_l2_block_eq 6 (by decide) (by decide)).trans (by v4_reduce_l2_block)))
  prog_steps_block
  have hCallAgr2 := e.hExtCalls (ssExt_calls_calcAgr pl F kyberDecaps m (e.ab 0 + 32#64)
    (e.paramsPtr + 32#64) (e.paramsPtr + 160#64) e.dqP e.dqP e.ourIdSk e.theirEk pa sa)
  dsimp only [calcAgrV4Spec] at hCallAgr2
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_sret (P := MidProg.empty)
    (sretPtr := e.ab 0 + 32#64) (xs := [e.paramsPtr + 32#64, e.paramsPtr + 160#64])
    rfl hCallAgr2 rfl rfl
    (F := ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
      ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 64#64 ∗
      ptsToUninit (e.ab 0 + 56#64) 4808 ∗
      ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1) ∗
      ptsToUninit (secBuf + 64#64) 32 ∗ ptsToUninit (secBuf + 96#64) 96 ∗ Frame) ?_ ?_
  · refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨rfl, rfl, rfl, h_ab32_24, hpa32, hsa32⟩ Entails.rfl))
    sep_perm
  refine Entails.trans (by sep_perm :
    _ ⊢ CurveAgreementResultOwn m.Heap m.Block pa sa (e.ab 0 + 32#64) e.ourIdSk e.theirEk ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (by unfold CurveAgreementResultOwn; exact Entails.rfl)) ?_
  dsimp only; rw [hdh2f]; simp only [Bool.false_eq_true, ite_false]
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun _ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ RustBoxSliceOwn m.Block ((e.ab 0 + 32#64) + 8#64) .full e.dh2 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (by unfold RustBoxSliceOwn; exact Entails.rfl)) ?_
  refine sepExists_elim_left fun dh2Buf => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, _, hdh2Ne, hdh2Bnd⟩ => ?_
  have hdh1Len : e.dh1.length = 32 := (x25519Ref _ _).toList_length
  have hdh2Len : e.dh2.length = 32 := (x25519Ref _ _).toList_length
  simp only [bv64_add_add, BitVec.reduceAdd, hdh2Len, show (32 : Nat) ≠ 0 by omega, ite_false, ite_true]
  have hsec64Bnd : (secBuf + 64#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  prog_steps_block
  refine Entails.trans ?_ (wpBlockTerm_enter_from
    ((ss_l2_block_eq 7 (by decide) (by decide)).trans (by v4_reduce_l2_block)))
  prog_steps_block
  refine Entails.trans ?_ (wpBlockTerm_enter_from
    ((ss_l2_block_eq 8 (by decide) (by decide)).trans (by v4_reduce_l2_block)))
  prog_steps_block
  refine Entails.trans ?_ (wpBlockTerm_enter_from
    ((ss_l2_block_eq 9 (by decide) (by decide)).trans (by v4_reduce_l2_block)))
  prog_steps_block
  have hCallMc2 := e.hExtCalls (ssExt_calls_memcpy pl F kyberDecaps m .full e.dh2 32)
  dsimp only [memcpyV4Spec] at hCallMc2
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (P := MidProg.empty)
    (xs := [secBuf + 64#64, dh2Buf, 32#64]) rfl hCallMc2 rfl rfl
    (F := ptsTo (e.ab 0 + 32#64) .full (leBytes64 0#64) ∗
      ptsTo (e.ab 0 + 40#64) .full (leBytes64 dh2Buf) ∗
      ptsTo (e.ab 0 + 48#64) .full (leBytes64 32#64) ∗
      m.Block dh2Buf 32 ∗
      m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗
      ptsToUninit (e.ab 0) 8 ∗ ptsTo (e.ab 0 + 8#64) .full (leBytes64 192#64) ∗
      ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 64#64 ∗
      ptsToUninit (e.ab 0 + 56#64) 4808 ∗
      ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1) ∗
      ptsToUninit (secBuf + 96#64) 96 ∗
      PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
      PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗ Frame) ?_ fun _r2 => ?_
  · refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨rfl, hdh2Len, hsec64Bnd, hdh2Bnd⟩ Entails.rfl))
    dsimp only [ptsToU64]; sep_perm
  prog_steps_block
  have hCallFr2 := e.hExtCalls (ssExt_calls_dealloc pl F kyberDecaps m dh2Buf 32
    (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
  dsimp only [deallocV4Spec] at hCallFr2
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := MidProg.empty)
    (xs := [dh2Buf, 32#64, 1#64]) rfl hCallFr2 rfl rfl
    (F := ptsTo (e.ab 0 + 24#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int .w64 96#64)) ∗
      ptsTo (secBuf + 64#64) .full e.dh2 ∗
      ptsTo (e.ab 0 + 32#64) .full (leBytes64 0#64) ∗
      ptsTo (e.ab 0 + 40#64) .full (leBytes64 dh2Buf) ∗
      ptsTo (e.ab 0 + 48#64) .full (leBytes64 32#64) ∗
      ptsToUninit (e.ab 0) 8 ∗ ptsTo (e.ab 0 + 8#64) .full (leBytes64 192#64) ∗
      ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗
      ptsToUninit (e.ab 0 + 56#64) 4808 ∗
      ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1) ∗
      ptsToUninit (secBuf + 96#64) 96 ∗
      PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
      PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗ Frame) ?_ ?_
  · dsimp only
    refine Entails.trans (by sep_cancel : _ ⊢ ptsTo dh2Buf .full e.dh2 ∗
      (ptsTo (e.ab 0 + 24#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int .w64 96#64)) ∗
      ptsTo (secBuf + 64#64) .full e.dh2 ∗
      ptsTo (e.ab 0 + 32#64) .full (leBytes64 0#64) ∗
      ptsTo (e.ab 0 + 40#64) .full (leBytes64 dh2Buf) ∗
      ptsTo (e.ab 0 + 48#64) .full (leBytes64 32#64) ∗
      m.Block dh2Buf 32 ∗
      m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗
      ptsToUninit (e.ab 0) 8 ∗ ptsTo (e.ab 0 + 8#64) .full (leBytes64 192#64) ∗
      ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗
      ptsToUninit (e.ab 0 + 56#64) 4808 ∗
      ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1) ∗
      ptsToUninit (secBuf + 96#64) 96 ∗
      PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
      PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗ Frame)) ?_
    refine Entails.trans (sepConj_mono_left _ (forget_ptsTo dh2Buf e.dh2 32 hdh2Len)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨rfl, hdh2Ne⟩ Entails.rfl))
    sep_perm
  prog_steps_block
  have hmerge2 : (ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1) ∗
      ptsTo (secBuf + 64#64) .full e.dh2) ⊢
      ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2) := by
    rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 (List.replicate 32 0xff#8 ++ e.dh1).length by
      simp [hdh1Len]]
    have hm := merge_sec_32 secBuf (List.replicate 32 0xff#8 ++ e.dh1) e.dh2
      (by simp [hdh1Len]) hdh2Len
    simpa only [List.append_assoc] using hm
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
  refine Entails.trans (by
    dsimp only [ptsToU64]
    sep_cancel :
    _ ⊢ (ptsToU64 (e.ab 0 + 32#64) .full 0#64 ∗
          ptsToU64 ((e.ab 0 + 32#64) + 8#64) .full dh2Buf ∗
          ptsToU64 ((e.ab 0 + 32#64) + 16#64) .full 32#64) ∗
        (ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1) ∗
          ptsTo (secBuf + 64#64) .full e.dh2) ∗
        (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
          ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 96#64 ∗
          ptsToUninit (e.ab 0 + 56#64) 4808 ∗ ptsToUninit (secBuf + 96#64) 96 ∗
          PrivateKeyAt (e.paramsPtr + 32#64) e.dqP e.ourIdSk ∗
          PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
          m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗ Frame)) ?_
  refine Entails.trans (sepConj_mono (forget_dh_sret24 (e.ab 0 + 32#64) _ _ _)
    (sepConj_mono_left _ hmerge2)) ?_
  refine Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) hB11)
  have hm := uninit_merge (e.ab 0 + 32#64) 24 4808 (by omega)
  rw [bv64_add_add] at hm
  dsimp only [SsEnv.stackLive]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (e.ab 0 + 32#64) 24 ∗ ptsToUninit (e.ab 0 + 56#64) 4808) ∗ _) ?_
  exact Entails.trans (sepConj_mono_left _ hm) (by sep_perm)

/-- `B11 → B21 → B22 → B23 → B24 → B31 → B32 → B33 → B34 → B35`: compute `DH3`,
append `dh3` to `secBuf + 96`, verify `ourOpkKp = none`, check CT header (`8#8`),
CT length (`1569`), and Kyber secret key length (`3168`). -/
private theorem ss_b11_to_b35 (e : SsEnv ctx m F kyberDecaps acceptRes)
    (secBuf kpkSecBuf ctBuf : BitVec 64) (ctRest opkPad : List (BitVec 8))
    (pa sa : Nat) (Frame : SepProp)
    (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hpa32 : mallocPhysCost 32 ≤ pa) (hsa32 : mallocSlotsCost 32 ≤ sa)
    (hdh3f : (e.dh3 == List.replicate 32 0#8) = false)
    (hctRestLen : ctRest.length = 1568)
    (hB35 : (e.stackLive secBuf 128#64 ∗
        ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2 ++ e.dh3) ∗
        ptsToUninit (secBuf + 128#64) 64 ∗
        PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
        PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
        ptsToU64 (e.paramsPtr + 216#64) e.dqP 3168#64 ∗
        ptsToU64 (e.paramsPtr + 224#64) e.dqP e.ctBoxPtr ∗
        ptsToU8 (e.paramsPtr + 232#64) e.dqP 0#8 ∗
        ptsTo (e.paramsPtr + 233#64) e.dqP opkPad ∗
        ptsToU64 e.ctBoxPtr e.dqCt ctBuf ∗
        ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt 1569#64 ∗
        ptsTo ctBuf e.dqCt (8#8 :: ctRest) ∗
        m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗ Frame) ⊢
      (e.mc).wpBlk 35 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr,
        Val.int .w64 (e.ab 0 + 4864#64), Val.int .w64 secBuf,
        Val.int .w64 ctBuf, Val.int .w64 128#64]) :
    (e.stackLive secBuf 96#64 ∗
      ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2) ∗
      ptsToUninit (secBuf + 96#64) 96 ∗
      PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
      PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
      ptsToU64 (e.paramsPtr + 216#64) e.dqP 3168#64 ∗
      ptsToU64 (e.paramsPtr + 224#64) e.dqP e.ctBoxPtr ∗
      ptsToU8 (e.paramsPtr + 232#64) e.dqP 0#8 ∗
      ptsTo (e.paramsPtr + 233#64) e.dqP opkPad ∗
      ptsToU64 e.ctBoxPtr e.dqCt ctBuf ∗
      ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt 1569#64 ∗
      ptsTo ctBuf e.dqCt (8#8 :: ctRest) ∗
      m.Heap pa sa ∗ Frame) ⊢
    (e.mc).wpBlk 11 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr,
      Val.int .w64 (e.ab 0 + 4864#64), Val.int .w64 secBuf, Val.int .w64 96#64] := by
  have _ := kpkSecBuf
  dsimp only [SsEnv.stackLive]
  have habSp := uninit_split (e.ab 0 + 32#64) 24 4808 (by omega)
  have hsecSp := uninit_split (secBuf + 96#64) 32 64 (by omega)
  rw [bv64_add_add] at habSp hsecSp
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit (e.ab 0 + 32#64) 4832 ∗ ptsToUninit (secBuf + 96#64) 96 ∗ _) ?_
  refine Entails.trans (sepConj_mono habSp (sepConj_mono_left _ hsecSp)) ?_
  have h_ab32_24 : (e.ab 0 + 32#64).toNat + 24 ≤ 2 ^ 64 := e.ab0_bnd 32 24 (by omega)
  refine Entails.trans ?_ (wpBlockTerm_enter_from
    ((ss_l2_block_eq 11 (by decide) (by decide)).trans (by v4_reduce_l2_block)))
  prog_steps_block
  have hCallAgr3 := e.hExtCalls (ssExt_calls_calcAgr pl F kyberDecaps m (e.ab 0 + 32#64)
    (e.paramsPtr + 96#64) (e.paramsPtr + 160#64) e.dqP e.dqP e.ourSpkKp.privateKey e.theirEk pa sa)
  dsimp only [calcAgrV4Spec] at hCallAgr3
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_sret (P := MidProg.empty)
    (sretPtr := e.ab 0 + 32#64) (xs := [e.paramsPtr + 96#64, e.paramsPtr + 160#64])
    rfl hCallAgr3 rfl rfl
    (F := ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
      ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 96#64 ∗
      ptsToUninit (e.ab 0 + 56#64) 4808 ∗
      ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2) ∗
      ptsToUninit (secBuf + 96#64) 32 ∗ ptsToUninit (secBuf + 128#64) 64 ∗
      ptsToU64 (e.paramsPtr + 216#64) e.dqP 3168#64 ∗
      ptsToU64 (e.paramsPtr + 224#64) e.dqP e.ctBoxPtr ∗
      ptsToU8 (e.paramsPtr + 232#64) e.dqP 0#8 ∗
      ptsTo (e.paramsPtr + 233#64) e.dqP opkPad ∗
      ptsToU64 e.ctBoxPtr e.dqCt ctBuf ∗
      ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt 1569#64 ∗
      ptsTo ctBuf e.dqCt (8#8 :: ctRest) ∗ Frame) ?_ ?_
  · refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨rfl, rfl, rfl, h_ab32_24, hpa32, hsa32⟩ Entails.rfl))
    sep_perm
  refine Entails.trans (by sep_perm :
    _ ⊢ CurveAgreementResultOwn m.Heap m.Block pa sa (e.ab 0 + 32#64)
          e.ourSpkKp.privateKey e.theirEk ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (by unfold CurveAgreementResultOwn; exact Entails.rfl)) ?_
  dsimp only; rw [hdh3f]; simp only [Bool.false_eq_true, ite_false]
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun _ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ RustBoxSliceOwn m.Block ((e.ab 0 + 32#64) + 8#64) .full e.dh3 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (by unfold RustBoxSliceOwn; exact Entails.rfl)) ?_
  refine sepExists_elim_left fun dh3Buf => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, _, hdh3Ne, hdh3Bnd⟩ => ?_
  have hdh1Len : e.dh1.length = 32 := (x25519Ref _ _).toList_length
  have hdh2Len : e.dh2.length = 32 := (x25519Ref _ _).toList_length
  have hdh3Len : e.dh3.length = 32 := (x25519Ref _ _).toList_length
  simp only [bv64_add_add, BitVec.reduceAdd, hdh3Len, show (32 : Nat) ≠ 0 by omega, ite_false, ite_true]
  have hsec96Bnd : (secBuf + 96#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  prog_steps_block
  refine Entails.trans ?_ (wpBlockTerm_enter_from
    ((ss_l2_block_eq 21 (by decide) (by decide)).trans (by v4_reduce_l2_block)))
  prog_steps_block
  refine Entails.trans ?_ (wpBlockTerm_enter_from
    ((ss_l2_block_eq 22 (by decide) (by decide)).trans (by v4_reduce_l2_block)))
  prog_steps_block
  refine Entails.trans ?_ (wpBlockTerm_enter_from
    ((ss_l2_block_eq 23 (by decide) (by decide)).trans (by v4_reduce_l2_block)))
  prog_steps_block
  have hCallMc3 := e.hExtCalls (ssExt_calls_memcpy pl F kyberDecaps m .full e.dh3 32)
  dsimp only [memcpyV4Spec] at hCallMc3
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (P := MidProg.empty)
    (xs := [secBuf + 96#64, dh3Buf, 32#64]) rfl hCallMc3 rfl rfl
    (F := ptsTo (e.ab 0 + 32#64) .full (leBytes64 0#64) ∗
      ptsTo (e.ab 0 + 40#64) .full (leBytes64 dh3Buf) ∗
      ptsTo (e.ab 0 + 48#64) .full (leBytes64 32#64) ∗
      m.Block dh3Buf 32 ∗
      m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗
      ptsToUninit (e.ab 0) 8 ∗ ptsTo (e.ab 0 + 8#64) .full (leBytes64 192#64) ∗
      ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 96#64 ∗
      ptsToUninit (e.ab 0 + 56#64) 4808 ∗
      ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2) ∗
      ptsToUninit (secBuf + 128#64) 64 ∗
      PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
      PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
      ptsToU64 (e.paramsPtr + 216#64) e.dqP 3168#64 ∗
      ptsToU64 (e.paramsPtr + 224#64) e.dqP e.ctBoxPtr ∗
      ptsToU8 (e.paramsPtr + 232#64) e.dqP 0#8 ∗
      ptsTo (e.paramsPtr + 233#64) e.dqP opkPad ∗
      ptsToU64 e.ctBoxPtr e.dqCt ctBuf ∗
      ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt 1569#64 ∗
      ptsTo ctBuf e.dqCt (8#8 :: ctRest) ∗ Frame) ?_ fun _r3 => ?_
  · refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨rfl, hdh3Len, hsec96Bnd, hdh3Bnd⟩ Entails.rfl))
    dsimp only [ptsToU64]; sep_perm
  prog_steps_block
  have hCallFr3 := e.hExtCalls (ssExt_calls_dealloc pl F kyberDecaps m dh3Buf 32
    (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
  dsimp only [deallocV4Spec] at hCallFr3
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := MidProg.empty)
    (xs := [dh3Buf, 32#64, 1#64]) rfl hCallFr3 rfl rfl
    (F := ptsTo (e.ab 0 + 24#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int .w64 128#64)) ∗
      ptsTo (secBuf + 96#64) .full e.dh3 ∗
      ptsToUninit (e.ab 0) 8 ∗ ptsTo (e.ab 0 + 8#64) .full (leBytes64 192#64) ∗
      ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗
      ptsToUninit (e.ab 0 + 32#64) 4832 ∗
      ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2) ∗
      ptsToUninit (secBuf + 128#64) 64 ∗
      PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
      PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
      ptsToU64 (e.paramsPtr + 216#64) e.dqP 3168#64 ∗
      ptsToU64 (e.paramsPtr + 224#64) e.dqP e.ctBoxPtr ∗
      ptsToU8 (e.paramsPtr + 232#64) e.dqP 0#8 ∗
      ptsTo (e.paramsPtr + 233#64) e.dqP opkPad ∗
      ptsToU64 e.ctBoxPtr e.dqCt ctBuf ∗
      ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt 1569#64 ∗
      ptsTo ctBuf e.dqCt (8#8 :: ctRest) ∗ Frame) ?_ ?_
  · dsimp only
    have hf32 := forget_dh_sret24 (e.ab 0 + 32#64) 0#64 dh3Buf 32#64
    have hm32 := uninit_merge (e.ab 0 + 32#64) 24 4808 (by omega)
    simp only [bv64_add_add, BitVec.reduceAdd] at hf32 hm32
    refine Entails.trans (by dsimp only [ptsToU64]; sep_cancel :
      _ ⊢ ptsTo dh3Buf .full e.dh3 ∗
        (ptsToU64 (e.ab 0 + 32#64) .full 0#64 ∗
          ptsToU64 (e.ab 0 + 40#64) .full dh3Buf ∗
          ptsToU64 (e.ab 0 + 48#64) .full 32#64) ∗
        (ptsTo (e.ab 0 + 24#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int .w64 128#64)) ∗
          ptsTo (secBuf + 96#64) .full e.dh3 ∗
          m.Block dh3Buf 32 ∗
          m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗
          ptsToUninit (e.ab 0) 8 ∗ ptsTo (e.ab 0 + 8#64) .full (leBytes64 192#64) ∗
          ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗
          ptsToUninit (e.ab 0 + 56#64) 4808 ∗
          ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2) ∗
          ptsToUninit (secBuf + 128#64) 64 ∗
          PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
          PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
          ptsToU64 (e.paramsPtr + 216#64) e.dqP 3168#64 ∗
          ptsToU64 (e.paramsPtr + 224#64) e.dqP e.ctBoxPtr ∗
          ptsToU8 (e.paramsPtr + 232#64) e.dqP 0#8 ∗
          ptsTo (e.paramsPtr + 233#64) e.dqP opkPad ∗
          ptsToU64 e.ctBoxPtr e.dqCt ctBuf ∗
          ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt 1569#64 ∗
          ptsTo ctBuf e.dqCt (8#8 :: ctRest) ∗ Frame)) ?_
    refine Entails.trans (sepConj_mono (forget_ptsTo dh3Buf e.dh3 32 hdh3Len)
      (sepConj_mono_left _ hf32)) ?_
    refine Entails.trans (ProofLib.Arm64.V5.bupd_pair Entails.rfl (bupd_frame_r _ _)) (bupd_mono ?_)
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (e.ab 0 + 32#64) 24 ∗ ptsToUninit (e.ab 0 + 56#64) 4808) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hm32) ?_
    refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨rfl, hdh3Ne⟩ Entails.rfl))
    sep_perm
  have hctSplit : ptsTo ctBuf e.dqCt (8#8 :: ctRest) =
      (ptsToU8 ctBuf e.dqCt 8#8 ∗ ptsTo (ctBuf + 1#64) e.dqCt ctRest) :=
    ptsTo_cons_eq (by rw [hctRestLen]; omega)
  rw [hctSplit]
  prog_steps_block
  refine Entails.trans ?_ (wpBlockTerm_enter_from
    ((ss_l2_block_eq 24 (by decide) (by decide)).trans (by v4_reduce_l2_block)))
  prog_steps_block
  refine Entails.trans ?_ (wpBlockTerm_enter_from
    ((ss_l2_block_eq 31 (by decide) (by decide)).trans (by v4_reduce_l2_block)))
  prog_steps_block
  refine Entails.trans ?_ (wpBlockTerm_enter_from
    ((ss_l2_block_eq 32 (by decide) (by decide)).trans (by v4_reduce_l2_block)))
  prog_steps_block
  refine Entails.trans ?_ (wpBlockTerm_enter_from
    ((ss_l2_block_eq 33 (by decide) (by decide)).trans (by v4_reduce_l2_block)))
  prog_steps_block
  refine Entails.trans ?_ (wpBlockTerm_enter_from
    ((ss_l2_block_eq 34 (by decide) (by decide)).trans (by v4_reduce_l2_block)))
  prog_steps_block
  have hmerge3 : (ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2) ∗
      ptsTo (secBuf + 96#64) .full e.dh3) ⊢
      ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2 ++ e.dh3) := by
    rw [show (96#64 : BitVec 64) =
          BitVec.ofNat 64 (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2).length by
        simp [hdh1Len, hdh2Len]]
    have hm := merge_sec_32 secBuf (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2) e.dh3
      (by simp [hdh1Len, hdh2Len]) hdh3Len
    simpa only [List.append_assoc] using hm
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
  refine Entails.trans (by
    rw [hctSplit]; dsimp only [ptsToU64, ptsToU8]
    sep_cancel :
    _ ⊢ (ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2) ∗
          ptsTo (secBuf + 96#64) .full e.dh3) ∗
        (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
          ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 128#64 ∗
          ptsToUninit (e.ab 0 + 32#64) 4832 ∗ ptsToUninit (secBuf + 128#64) 64 ∗
          PrivateKeyAt (e.paramsPtr + 96#64) e.dqP e.ourSpkKp.privateKey ∗
          PublicKeyAt (e.paramsPtr + 160#64) e.dqP e.theirEk ∗
          ptsToU64 (e.paramsPtr + 216#64) e.dqP 3168#64 ∗
          ptsToU64 (e.paramsPtr + 224#64) e.dqP e.ctBoxPtr ∗
          ptsToU8 (e.paramsPtr + 232#64) e.dqP 0#8 ∗
          ptsTo (e.paramsPtr + 233#64) e.dqP opkPad ∗
          ptsToU64 e.ctBoxPtr e.dqCt ctBuf ∗
          ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt 1569#64 ∗
          ptsTo ctBuf e.dqCt (8#8 :: ctRest) ∗
          m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗ Frame)) ?_
  refine Entails.trans (sepConj_mono_left _ hmerge3) (Entails.trans ?_ hB35)
  dsimp only [SsEnv.stackLive]; sep_perm

set_option maxHeartbeats 400000 in
/-- `B35 → B36 → B37`: copy `kpkSec` and `ctRest` onto stack, run `kyber1024::decapsulate`,
allocate 32 B `ssBuf`, copy `ss` to `ssBuf`, jump to `B37`. -/
private theorem ss_b35_to_b37 (e : SsEnv ctx m F kyberDecaps acceptRes)
    (hdecapsLen : ∀ dk ct, dk.length = 3168 → ct.length = 1568 → (kyberDecaps dk ct).length = 32)
    (secBuf kpkSecBuf ctBuf : BitVec 64) (ctRest : List (BitVec 8))
    (pa sa : Nat) (Frame : SepProp)
    (hpa32 : mallocPhysCost 32 ≤ pa) (hsa32 : mallocSlotsCost 32 ≤ sa)
    (hkpkLen : e.kpkSec.length = 3168) (hctRestLen : ctRest.length = 1568)
    (hkpkBufBnd : kpkSecBuf.toNat + 3168 ≤ 2 ^ 64)
    (hctRestBufBnd : (ctBuf + 1#64).toNat + 1568 ≤ 2 ^ 64)
    (hTerm : Kyber1024DecapsTerminates e.kpkSec)
    (hB37 : ∀ (ssBuf : BitVec 64), ssBuf ≠ 0#64 → ssBuf.toNat + 32 ≤ 2 ^ 64 →
      (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
        ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 128#64 ∗
        ptsToUninit (e.ab 0 + 32#64) 4736 ∗
        ptsTo (e.ab 0 + 4768#64) .full (kyberDecaps e.kpkSec ctRest) ∗
        ptsToUninit (e.ab 0 + 4800#64) 64 ∗
        ptsTo ssBuf .full (leBytes128 (word128OfBytesLE (kyberDecaps e.kpkSec ctRest) 0)) ∗
        ptsTo (ssBuf + 16#64) .full (leBytes128 (word128OfBytesLE (kyberDecaps e.kpkSec ctRest) 16)) ∗
        m.Block ssBuf 32 ∗
        m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗
        ptsToU64 (e.paramsPtr + 208#64) e.dqP kpkSecBuf ∗
        ptsTo kpkSecBuf e.dqP e.kpkSec ∗
        ptsTo (ctBuf + 1#64) e.dqCt ctRest ∗ Frame) ⊢
      (e.mc).wpBlk 37 [Val.int .w64 ssBuf, Val.int .w64 e.sretPtr, Val.int .w64 192#64,
        Val.int .w64 (e.ab 0 + 4864#64), Val.int .w64 secBuf, Val.int .w64 (e.ab 0 + 32#64),
        Val.int .w64 128#64]) :
    (e.stackLive secBuf 128#64 ∗
      ptsToU64 (e.paramsPtr + 208#64) e.dqP kpkSecBuf ∗
      ptsTo kpkSecBuf e.dqP e.kpkSec ∗
      ptsTo (ctBuf + 1#64) e.dqCt ctRest ∗
      m.Heap pa sa ∗ Frame) ⊢
    (e.mc).wpBlk 35 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr,
      Val.int .w64 (e.ab 0 + 4864#64), Val.int .w64 secBuf,
      Val.int .w64 ctBuf, Val.int .w64 128#64] := by
  dsimp only [SsEnv.stackLive]
  cases hkpk : e.kpkSec with
  | nil => simp [hkpk] at hkpkLen
  | cons k0 kRest =>
    cases hctr : ctRest with
    | nil => simp [hctr] at hctRestLen
    | cons c1 cRest =>
      have hkRestLen : kRest.length = 3167 := by simp [hkpk] at hkpkLen; omega
      have hcRestLen : cRest.length = 1567 := by simp [hctr] at hctRestLen; omega
      have hkSplit : ptsTo kpkSecBuf e.dqP (k0 :: kRest) ⊢
          ptsToU8 kpkSecBuf e.dqP k0 ∗ ptsTo (kpkSecBuf + 1#64) e.dqP kRest := by
        rw [ptsTo_cons_eq (by rw [hkRestLen]; omega)]; dsimp only [ptsToU8]; exact Entails.rfl
      have hcSplit : ptsTo (ctBuf + 1#64) e.dqCt (c1 :: cRest) ⊢
          ptsToU8 (ctBuf + 1#64) e.dqCt c1 ∗ ptsTo (ctBuf + 2#64) e.dqCt cRest := by
        rw [ptsTo_cons_eq (by rw [hcRestLen]; omega), bv64_add_add]; dsimp only [ptsToU8]; exact Entails.rfl
      have hscrSp : ptsToUninit (e.ab 0 + 32#64) 4832 ⊢
          ptsToUninit (e.ab 0 + 32#64) 1 ∗ ptsToUninit (e.ab 0 + 33#64) 3167 ∗
          ptsToUninit (e.ab 0 + 3200#64) 1 ∗ ptsToUninit (e.ab 0 + 3201#64) 1567 ∗
          ptsToUninit (e.ab 0 + 4768#64) 32 ∗ ptsToUninit (e.ab 0 + 4800#64) 64 := by
        have s1 := uninit_split (e.ab 0 + 32#64) 1 4831 (by omega)
        have s2 := uninit_split (e.ab 0 + 33#64) 3167 1664 (by omega)
        have s3 := uninit_split (e.ab 0 + 3200#64) 1 1663 (by omega)
        have s4 := uninit_split (e.ab 0 + 3201#64) 1567 96 (by omega)
        have s5 := uninit_split (e.ab 0 + 4768#64) 32 64 (by omega)
        rw [bv64_add_add] at s1 s2 s3 s4 s5
        exact Entails.trans s1 (sepConj_mono_right _ (Entails.trans s2 (sepConj_mono_right _
          (Entails.trans s3 (sepConj_mono_right _ (Entails.trans s4 (sepConj_mono_right _ s5)))))))
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsTo kpkSecBuf e.dqP (k0 :: kRest) ∗ ptsTo (ctBuf + 1#64) e.dqCt (c1 :: cRest) ∗
            ptsToUninit (e.ab 0 + 32#64) 4832 ∗ _) ?_
      refine Entails.trans (sepConj_mono hkSplit (sepConj_mono hcSplit (sepConj_mono_left _ hscrSp))) ?_
      have h32Orr : (e.ab 0 + 32#64) ||| 1#64 = e.ab 0 + 33#64 := by
        rw [orr_one_of_align16 _ (bv64_ab0_align16 (e.ab 0) 32 e.hab_bnd e.hab_mod16 rfl (by omega)), bv64_add_add]; rfl
      have h3200Orr : (e.ab 0 + 3200#64) ||| 1#64 = e.ab 0 + 3201#64 := by
        rw [orr_one_of_align16 _ (bv64_ab0_align16 (e.ab 0) 3200 e.hab_bnd e.hab_mod16 rfl (by omega)), bv64_add_add]; rfl
      have h_ab33 : (e.ab 0 + 33#64).toNat + 3167 ≤ 2 ^ 64 := e.ab0_bnd 33 3167 (by omega)
      have h_kpk1 : (kpkSecBuf + 1#64).toNat + 3167 ≤ 2 ^ 64 := bv64_add1_bnd kpkSecBuf 3168 (by omega) hkpkBufBnd
      have h_ab3201 : (e.ab 0 + 3201#64).toNat + 1567 ≤ 2 ^ 64 := e.ab0_bnd 3201 1567 (by omega)
      have h_ct2 : (ctBuf + 2#64).toNat + 1567 ≤ 2 ^ 64 := by
        have h1 := bv64_add1_bnd (ctBuf + 1#64) 1568 (by omega) hctRestBufBnd; rwa [bv64_add_add] at h1
      refine Entails.trans ?_ (wpBlockTerm_enter_from
        ((ss_l2_block_eq 35 (by decide) (by decide)).trans (by v4_reduce_l2_block)))
      prog_steps_block
      rw [h32Orr]
      have hCallMcK := e.hExtCalls (ssExt_calls_memcpy pl F kyberDecaps m e.dqP kRest 3167)
      dsimp only [memcpyV4Spec] at hCallMcK
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (P := MidProg.empty)
        (xs := [e.ab 0 + 33#64, kpkSecBuf + 1#64, 3167#64]) rfl hCallMcK rfl rfl
        (F := ptsTo (e.ab 0 + 32#64) .full (Val.encodeLE ProofLib.V4.MemW.w8 (Val.int .w8 k0)) ∗
          ptsToU8 kpkSecBuf e.dqP k0 ∗ ptsToU8 (ctBuf + 1#64) e.dqCt c1 ∗
          ptsTo (ctBuf + 2#64) e.dqCt cRest ∗
          ptsToUninit (e.ab 0 + 3200#64) 1 ∗ ptsToUninit (e.ab 0 + 3201#64) 1567 ∗
          ptsToUninit (e.ab 0 + 4768#64) 32 ∗ ptsToUninit (e.ab 0 + 4800#64) 64 ∗
          ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
          ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 128#64 ∗
          ptsTo (e.paramsPtr + 208#64) e.dqP (leBytes64 kpkSecBuf) ∗ m.Heap pa sa ∗ Frame) ?_ fun _r1 => ?_
      · refine Entails.trans ?_ (sepConj_mono_left _
          (pure_sepConj_intro_left ⟨rfl, hkRestLen, h_ab33, h_kpk1⟩ Entails.rfl))
        dsimp only [ptsToU64]; sep_perm
      prog_steps_block
      rw [h3200Orr]
      have hCallMcC := e.hExtCalls (ssExt_calls_memcpy pl F kyberDecaps m e.dqCt cRest 1567)
      dsimp only [memcpyV4Spec] at hCallMcC
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (P := MidProg.empty)
        (xs := [e.ab 0 + 3201#64, ctBuf + 2#64, 1567#64]) rfl hCallMcC rfl rfl
        (F := ptsTo (e.ab 0 + 3200#64) .full (Val.encodeLE ProofLib.V4.MemW.w8 (Val.int .w8 c1)) ∗
          ptsTo (e.ab 0 + 33#64) .full kRest ∗ ptsTo (kpkSecBuf + 1#64) e.dqP kRest ∗
          ptsTo (e.ab 0 + 32#64) .full (Val.encodeLE ProofLib.V4.MemW.w8 (Val.int .w8 k0)) ∗
          ptsToU8 kpkSecBuf e.dqP k0 ∗ ptsToU8 (ctBuf + 1#64) e.dqCt c1 ∗
          ptsToUninit (e.ab 0 + 4768#64) 32 ∗ ptsToUninit (e.ab 0 + 4800#64) 64 ∗
          ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
          ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 128#64 ∗
          ptsTo (e.paramsPtr + 208#64) e.dqP (leBytes64 kpkSecBuf) ∗ m.Heap pa sa ∗ Frame) ?_ fun _r2 => ?_
      · dsimp only
        refine Entails.trans ?_ (sepConj_mono_left _
          (pure_sepConj_intro_left ⟨rfl, hcRestLen, h_ab3201, h_ct2⟩ Entails.rfl))
        sep_cancel
      prog_steps_block
      have hkCopyJoin : (ptsTo (e.ab 0 + 32#64) .full [k0] ∗ ptsTo (e.ab 0 + 33#64) .full kRest) ⊢
          ptsTo (e.ab 0 + 32#64) .full (k0 :: kRest) := by
        rw [ptsTo_cons_eq (p := e.ab 0 + 32#64) (b := k0) (tl := kRest) (by rw [hkRestLen]; omega), bv64_add_add]
        dsimp only [ptsToU8]; exact Entails.rfl
      have hcCopyJoin : (ptsTo (e.ab 0 + 3200#64) .full [c1] ∗ ptsTo (e.ab 0 + 3201#64) .full cRest) ⊢
          ptsTo (e.ab 0 + 3200#64) .full (c1 :: cRest) := by
        rw [ptsTo_cons_eq (p := e.ab 0 + 3200#64) (b := c1) (tl := cRest) (by rw [hcRestLen]; omega), bv64_add_add]
        dsimp only [ptsToU8]; exact Entails.rfl
      have hkSrcJoin : (ptsToU8 kpkSecBuf e.dqP k0 ∗ ptsTo (kpkSecBuf + 1#64) e.dqP kRest) ⊢
          ptsTo kpkSecBuf e.dqP (k0 :: kRest) := by
        rw [ptsTo_cons_eq (by rw [hkRestLen]; omega)]; dsimp only [ptsToU8]; exact Entails.rfl
      have hcSrcJoin : (ptsToU8 (ctBuf + 1#64) e.dqCt c1 ∗ ptsTo (ctBuf + 2#64) e.dqCt cRest) ⊢
          ptsTo (ctBuf + 1#64) e.dqCt (c1 :: cRest) := by
        rw [ptsTo_cons_eq (by rw [hcRestLen]; omega), bv64_add_add]; dsimp only [ptsToU8]; exact Entails.rfl
      dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
      refine Entails.trans (by
        dsimp only [ptsToU8, ptsToU64]
        sep_cancel :
        _ ⊢ (ptsTo (e.ab 0 + 32#64) .full [k0] ∗ ptsTo (e.ab 0 + 33#64) .full kRest) ∗
          (ptsTo (e.ab 0 + 3200#64) .full [c1] ∗ ptsTo (e.ab 0 + 3201#64) .full cRest) ∗
          (ptsToU8 kpkSecBuf e.dqP k0 ∗ ptsTo (kpkSecBuf + 1#64) e.dqP kRest) ∗
          (ptsToU8 (ctBuf + 1#64) e.dqCt c1 ∗ ptsTo (ctBuf + 2#64) e.dqCt cRest) ∗
          (ptsToUninit (e.ab 0 + 4768#64) 32 ∗ ptsToUninit (e.ab 0 + 4800#64) 64 ∗
            ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
            ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 128#64 ∗
            ptsToU64 (e.paramsPtr + 208#64) e.dqP kpkSecBuf ∗ m.Heap pa sa ∗ Frame)) ?_
      refine Entails.trans (sepConj_mono hkCopyJoin (sepConj_mono hcCopyJoin
        (sepConj_mono hkSrcJoin (sepConj_mono_left _ hcSrcJoin)))) ?_
      rw [← hkpk, ← hctr]
      have h_ab32 := e.ab0_bnd 32 3168 (by omega)
      have h_ab3200 := e.ab0_bnd 3200 1568 (by omega)
      have h_ab4768 := e.ab0_bnd 4768 32 (by omega)
      have hCallDec := e.hExtCalls (ssExt_calls_decaps pl F kyberDecaps m
        (e.ab 0 + 32#64) (e.ab 0 + 3200#64) (e.ab 0 + 4768#64) .full .full e.kpkSec ctRest hTerm)
      dsimp only [decapsTermV4Spec] at hCallDec
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_sret (P := MidProg.empty)
        (sretPtr := e.ab 0 + 4768#64) (xs := [e.ab 0 + 32#64, e.ab 0 + 3200#64])
        rfl hCallDec rfl rfl
        (F := ptsToUninit (e.ab 0 + 4800#64) 64 ∗
          ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
          ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 128#64 ∗
          ptsToU64 (e.paramsPtr + 208#64) e.dqP kpkSecBuf ∗
          ptsTo kpkSecBuf e.dqP e.kpkSec ∗ ptsTo (ctBuf + 1#64) e.dqCt ctRest ∗
          m.Heap pa sa ∗ Frame) ?_ ?_
      · refine Entails.trans ?_ (sepConj_mono_left _
          (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hkpkLen, hctRestLen, h_ab32, h_ab3200, h_ab4768⟩ Entails.rfl))
        sep_perm
      have hscrForget : (ptsTo (e.ab 0 + 32#64) .full e.kpkSec ∗
            ptsTo (e.ab 0 + 3200#64) .full ctRest) ⊢ |==> ptsToUninit (e.ab 0 + 32#64) 4736 := by
        have hf1 := forget_ptsTo (e.ab 0 + 32#64) e.kpkSec 3168 hkpkLen
        have hf2 := forget_ptsTo (e.ab 0 + 3200#64) ctRest 1568 hctRestLen
        refine Entails.trans (ProofLib.Arm64.V5.bupd_pair hf1 hf2) (bupd_mono ?_)
        have hm := uninit_merge (e.ab 0 + 32#64) 3168 1568 (by omega)
        rwa [bv64_add_add] at hm
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := MidProg.empty) (xs := [])
        rfl (e.hExtCalls (ssExt_calls_noAllocShim pl F kyberDecaps m)) rfl rfl
        (F := ptsToUninit (e.ab 0 + 32#64) 4736 ∗
          ptsTo (e.ab 0 + 4768#64) .full (kyberDecaps e.kpkSec ctRest) ∗
          ptsToUninit (e.ab 0 + 4800#64) 64 ∗
          ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
          ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 128#64 ∗
          ptsToU64 (e.paramsPtr + 208#64) e.dqP kpkSecBuf ∗
          ptsTo kpkSecBuf e.dqP e.kpkSec ∗ ptsTo (ctBuf + 1#64) e.dqCt ctRest ∗
          m.Heap pa sa ∗ Frame) ?_ ?_
      · refine Entails.trans (by sep_perm :
          _ ⊢ (ptsTo (e.ab 0 + 32#64) .full e.kpkSec ∗ ptsTo (e.ab 0 + 3200#64) .full ctRest) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ hscrForget) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
        sep_perm
      prog_steps_block
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (P := MidProg.empty) (xs := [32#64, 1#64])
        rfl (e.hExtCalls (ssExt_calls_rdlAlloc pl F kyberDecaps m pa sa)) rfl rfl
        (F := ptsToUninit (e.ab 0 + 32#64) 4736 ∗
          ptsTo (e.ab 0 + 4768#64) .full (kyberDecaps e.kpkSec ctRest) ∗
          ptsToUninit (e.ab 0 + 4800#64) 64 ∗
          ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
          ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 128#64 ∗
          ptsToU64 (e.paramsPtr + 208#64) e.dqP kpkSecBuf ∗
          ptsTo kpkSecBuf e.dqP e.kpkSec ∗ ptsTo (ctBuf + 1#64) e.dqCt ctRest ∗ Frame) ?_ fun ssBuf => ?_
      · refine Entails.trans ?_ (sepConj_mono_left _
          (pure_sepConj_intro_left ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
            hpa32, hsa32⟩ Entails.rfl))
        sep_perm
      dsimp only
      simp only [show (32#64 : BitVec 64).toNat = 32 from rfl]
      refine Entails.trans (by sep_perm :
        _ ⊢ ⌜ssBuf ≠ 0#64 ∧ ssBuf.toNat % 16 = 0 ∧ ssBuf.toNat + 32 ≤ Arm64.USER_VA_LIMIT ∧
              ssBuf.toNat + 32 ≤ 2 ^ 64⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ⟨hssNe, _, _, hssBnd⟩ => ?_
      prog_steps_block
      simp only [hssNe, beq_iff_eq, ite_false]
      -- Enter B36
      set ss := kyberDecaps e.kpkSec ctRest
      have hss32 : ss.length = 32 := hdecapsLen e.kpkSec ctRest hkpkLen hctRestLen
      have hssSplit : ptsTo (e.ab 0 + 4768#64) .full ss =
          (ptsTo (e.ab 0 + 4768#64) .full (leBytes128 (word128OfBytesLE ss 0)) ∗
            ptsTo (e.ab 0 + 4784#64) .full (leBytes128 (word128OfBytesLE ss 16))) := by
        conv_lhs =>
          rw [← leBytes128_pair_of_len32 hss32,
            ptsTo_append (addr := e.ab 0 + 4768#64) (by simp [AtomSep.Pure.leBytes128_length]),
            AtomSep.Pure.leBytes128_length, bv64_add_add]
        simp only [BitVec.reduceAdd]
      have hssBufSp := uninit_split ssBuf 16 16 (by omega)
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsToUninit ssBuf 32 ∗ ptsTo (e.ab 0 + 4768#64) .full ss ∗ _) ?_
      refine Entails.trans (sepConj_mono hssBufSp (by rw [hssSplit]; exact Entails.rfl)) ?_
      refine Entails.trans ?_ (wpBlockTerm_enter_from
        ((ss_l2_block_eq 36 (by decide) (by decide)).trans (by v4_reduce_l2_block)))
      prog_steps_block
      dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.as64]
      refine Entails.trans ?_ (hB37 ssBuf hssNe hssBnd)
      rw [hssSplit]; dsimp only [ptsToU64]; sep_cancel

private def padEnv : Nat → (Nat → Val) → List Val → List Val
  | 0, _, tl => tl
  | n + 1, f, tl => f n :: padEnv n f tl

private theorem list_eq_padEnv_take_drop (n : Nat) (env : List Val) (h : n ≤ env.length) :
    env = padEnv n (fun i => (env.take n).getD (n - 1 - i) (.int .w64 0#64)) (env.drop n) := by
  have h1 : env = env.take n ++ env.drop n := (List.take_append_drop n env).symm
  have hlen : (env.take n).length = n := List.length_take_of_le h
  have aux : ∀ (k : Nat) (xs tl : List Val), xs.length = k →
      xs ++ tl = padEnv k (fun i => xs.getD (k - 1 - i) (.int .w64 0#64)) tl := by
    intro k
    induction k with
    | zero => intro xs tl hxs; cases xs with | nil => rfl | cons _ _ => simp at hxs
    | succ k ih =>
      intro xs tl hxs
      cases xs with
      | nil => simp at hxs
      | cons a rest =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hxs
        simp only [List.cons_append, padEnv, Nat.add_sub_cancel, Nat.sub_self, List.getD_cons_zero]
        congr 1
        rw [ih rest tl hxs]
        have hcongr : ∀ (m : Nat) (f g : Nat → Val), (∀ i < m, f i = g i) →
            padEnv m f tl = padEnv m g tl := by
          intro m; induction m with
          | zero => intros; rfl
          | succ m ihm =>
            intro f g hfg; simp only [padEnv]
            rw [hfg m (Nat.lt_succ_self m), ihm f g (fun i hi => hfg i (Nat.lt_succ_of_lt hi))]
        apply hcongr
        intro i hi
        have hidx : k - i = (k - 1 - i) + 1 := by omega
        rw [hidx]; rfl
  conv_lhs => rw [h1]
  exact aux n (env.take n) (env.drop n) hlen

private theorem ss_wpOps_append {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {ops1 ops2 : List Op} {env : List Val} {k : List Val → SepProp} :
    wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) (ops1 ++ ops2) env k =
    wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) ops1 env
      (fun env' => wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) ops2 env' k) :=
  ProofLib.V4.wpOps_append _ _ _ _ _ _ _ _ _ _

private theorem ss_wpOps_padEnv {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {ops : List Op} {env : List Val} {k : List Val → SepProp} {Pre : SepProp}
    (n : Nat) (h : n ≤ env.length)
    (hwp : Pre ⊢ wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) ops
      (padEnv n (fun i => (env.take n).getD (n - 1 - i) (.int .w64 0#64)) (env.drop n)) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) ops env k := by
  conv_rhs => rw [list_eq_padEnv_take_drop n env h]
  exact hwp

private theorem ss_decode_zero128 :
    Val.as128 (Val.decodeLE ProofLib.V4.MemW.w128
      (List.take ProofLib.V4.MemW.w128.bytes (List.drop 0 (leBytes128 0#128)))) = 0#128 := by
  decide +kernel

private theorem ss_symAddr_eval (e : SsEnv ctx m F kyberDecaps acceptRes) (s : SymId) :
    (progArch arm64V4Arch .erased MidProg.empty e.ext { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr e.ext s =
      ssSymAddr pl s := by
  change e.ext.symAddr s = ssSymAddr pl s
  rw [e.hSymAddr]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
/-- `B38 → B39 → B45`: shuffle `okm` into `sretPtr + 4..100`, pack `PqxdhAcceptResultOwn`,
reclaim frame & `secBuf`, deallocate `secBuf`, and return. -/
private theorem ss_b38_to_ret (e : SsEnv ctx m F kyberDecaps acceptRes)
    (secBuf : BitVec 64) (secrets okm : List (BitVec 8)) (pa sa : Nat)
    (w32 w48 w96 w112 z0 z1 z2 z3 z4 z5 sr0 sr1 sr2 sr3 sr4 sr5 : BitVec 128)
    (Frame : SepProp)
    (hokmEq : okm = hkdfExpand F (hkdfExtract F none secrets) pqxdhInfoBytes 96)
    (hsecNe : secBuf ≠ 0#64)
    (hFrameForget : (ptsToUninit (e.ab 0 + 32#64) 96 ∗ ptsToUninit (e.ab 0 + 3200#64) 96 ∗
        ptsTo (e.ab 0 + 4848#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)) ∗
        Frame) ⊢
      |==> (ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf 192 ∗ e.paramsAndCt))
    (hOkPost : (PqxdhAcceptResultOwn m.Block e.sretPtr .full (.ok (pqxdhDeriveKeys F secrets)) ∗
      e.paramsAndCt ∗ m.Heap pa sa) ⊢ e.retPost []) :
    (ptsTo (e.ab 0 + 32#64) .full (leBytes128 w32) ∗
      ptsTo (e.ab 0 + 48#64) .full (leBytes128 w48) ∗
      ptsTo (e.ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
      ptsTo (e.ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
      ptsTo (e.ab 0 + 96#64) .full (leBytes128 w96) ∗
      ptsTo (e.ab 0 + 112#64) .full (leBytes128 w112) ∗
      ptsTo (e.ab 0 + 3200#64) .full (leBytes128 z0) ∗
      ptsTo (e.ab 0 + 3216#64) .full (leBytes128 z1) ∗
      ptsTo (e.ab 0 + 3232#64) .full (leBytes128 z2) ∗
      ptsTo (e.ab 0 + 3248#64) .full (leBytes128 z3) ∗
      ptsTo (e.ab 0 + 3264#64) .full (leBytes128 z4) ∗
      ptsTo (e.ab 0 + 3280#64) .full (leBytes128 z5) ∗
      ptsTo (e.ab 0 + 4848#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)) ∗
      ptsToU32 e.sretPtr .full 0#32 ∗
      ptsTo (e.sretPtr + 4#64) .full (leBytes128 sr0) ∗
      ptsTo (e.sretPtr + 20#64) .full (leBytes128 sr1) ∗
      ptsTo (e.sretPtr + 36#64) .full (leBytes128 sr2) ∗
      ptsTo (e.sretPtr + 52#64) .full (leBytes128 sr3) ∗
      ptsTo (e.sretPtr + 68#64) .full (leBytes128 sr4) ∗
      ptsTo (e.sretPtr + 84#64) .full (leBytes128 sr5) ∗
      ptsToU32 (e.sretPtr + 100#64) .full 0#32 ∗
      m.Block secBuf 192 ∗ m.Heap pa sa ∗ Frame) ⊢
    (e.mc).wpBlk 38
      [Val.int .w64 e.sretPtr, Val.int .w64 192#64, Val.int .w64 secBuf,
       Val.int .w64 (e.ab 0 + 32#64),
       Val.v128 (word128OfBytesLE (okm.take 32) 16),
       Val.v128 (word128OfBytesLE (okm.take 32) 0),
       Val.v128 (word128OfBytesLE ((okm.drop 64).take 32) 0)] := by
  refine Entails.trans ?_ (wpBlockTerm_enter_from
    ((ss_l2_block_eq 38 (by decide) (by decide)).trans (by v4_reduce_l2_block)))
  prog_steps_block
  have hpackOk := pack_sret_ok m.Block e.sretPtr F secrets okm hokmEq e.hsret104
  have hAbs39 := ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false
    (A := arm64V4Arch) (P := MidProg.empty) (ext := e.ext) (cfg := { tlsBase := 0#64 })
    (fn := ss_l2) (ab := e.ab) (post := (e.mc).post) (tailPost := (e.mc).tailPost)
    (onExit := fun o _ => onExit o) (fuel := 2) (blkId := 39)
    (args := [Val.int .w64 192#64, Val.int .w64 secBuf]) ss_b39_absorbs_bupd
  have hfA := forget_16x6 (e.ab 0 + 32#64)
    (word128OfBytesLE (okm.take 32) 0) (word128OfBytesLE (okm.take 32) 16)
    (word128OfBytesLE ((okm.drop 32).take 32) 0) (word128OfBytesLE ((okm.drop 32).take 32) 16)
    (word128OfBytesLE ((okm.drop 64).take 32) 0) (word128OfBytesLE ((okm.drop 64).take 32) 16)
  have hfB := forget_16x6 (e.ab 0 + 3200#64)
    (word128OfBytesLE (okm.take 32) 0) (word128OfBytesLE (okm.take 32) 16)
    (word128OfBytesLE ((okm.drop 64).take 32) 0) (word128OfBytesLE ((okm.drop 64).take 32) 16)
    (word128OfBytesLE ((okm.drop 32).take 32) 0) (word128OfBytesLE ((okm.drop 32).take 32) 16)
  simp only [bv64_add_add, BitVec.reduceAdd] at hfA hfB
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128]
  refine Entails.trans (by sep_perm :
    _ ⊢ ((ptsTo (e.ab 0 + 32#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
            ptsTo (e.ab 0 + 48#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
            ptsTo (e.ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
            ptsTo (e.ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
            ptsTo (e.ab 0 + 96#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
            ptsTo (e.ab 0 + 112#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16))) ∗
          (ptsTo (e.ab 0 + 3200#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
            ptsTo (e.ab 0 + 3216#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
            ptsTo (e.ab 0 + 3232#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
            ptsTo (e.ab 0 + 3248#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)) ∗
            ptsTo (e.ab 0 + 3264#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
            ptsTo (e.ab 0 + 3280#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16))) ∗
          (ptsTo (e.ab 0 + 4848#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)) ∗
            Frame)) ∗
        (ptsToU32 e.sretPtr .full 0#32 ∗
          ptsTo (e.sretPtr + 4#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
          ptsTo (e.sretPtr + 20#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
          ptsTo (e.sretPtr + 36#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
          ptsTo (e.sretPtr + 52#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)) ∗
          ptsTo (e.sretPtr + 68#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
          ptsTo (e.sretPtr + 84#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
          ptsToU32 (e.sretPtr + 100#64) .full 0#32) ∗
        m.Block secBuf 192 ∗ m.Heap pa sa) ?_
  have hmergeF :
      ((ptsTo (e.ab 0 + 32#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
        ptsTo (e.ab 0 + 48#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
        ptsTo (e.ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
        ptsTo (e.ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
        ptsTo (e.ab 0 + 96#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
        ptsTo (e.ab 0 + 112#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16))) ∗
      (ptsTo (e.ab 0 + 3200#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
        ptsTo (e.ab 0 + 3216#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
        ptsTo (e.ab 0 + 3232#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
        ptsTo (e.ab 0 + 3248#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)) ∗
        ptsTo (e.ab 0 + 3264#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
        ptsTo (e.ab 0 + 3280#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16))) ∗
      (ptsTo (e.ab 0 + 4848#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)) ∗
        Frame)) ⊢
      |==> (ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf 192 ∗ e.paramsAndCt) := by
    refine Entails.trans (ProofLib.Arm64.V5.bupd_pair hfA (ProofLib.Arm64.V5.bupd_pair hfB (bupd_intro _))) ?_
    exact AtomSep.bupd_bind hFrameForget
  refine Entails.trans (sepConj_mono hmergeF (sepConj_mono_left _ hpackOk)) ?_
  refine Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) hAbs39)
  refine Entails.trans ?_ (ss_b39_dealloc_ret e secBuf pa sa hsecNe)
  have hwand : (PqxdhAcceptResultOwn m.Block e.sretPtr .full (.ok (pqxdhDeriveKeys F secrets)) ∗ e.paramsAndCt) ⊢
      (m.Heap pa sa -∗ e.retPost []) := by
    apply sepImp_intro; exact Entails.trans (by sep_perm) hOkPost
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗ m.Heap pa sa ∗
      (PqxdhAcceptResultOwn m.Block e.sretPtr .full (.ok (pqxdhDeriveKeys F secrets)) ∗ e.paramsAndCt)) ?_
  exact sepConj_mono (bupd_intro _)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hwand)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
private theorem ss_b37_tail (e : SsEnv ctx m F kyberDecaps acceptRes)
    (sretBs : List (BitVec 8)) (secBuf ssBuf : BitVec 64)
    (secrets okm hmBs hmBs2 : List (BitVec 8)) (pa sa : Nat)
    (w32_0 w48_0 : BitVec 128) (Fhold : SepProp) (f : Nat → Val)
    (hokmEq : okm = hkdfExpand F (hkdfExtract F none secrets) pqxdhInfoBytes 96)
    (hsecNe : secBuf ≠ 0#64)
    (hFrameForget' : (ptsToUninit (e.ab 0 + 32#64) 96 ∗ ptsToUninit (e.ab 0 + 3200#64) 96 ∗
      ptsTo (e.ab 0 + 4848#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)) ∗
      (Fhold ∗
        ptsTo (e.ab 0 + 4768#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
        ptsTo (e.ab 0 + 4784#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
        ptsTo (e.ab 0 + 4800#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
        ptsTo (e.ab 0 + 4816#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
        ptsTo (e.ab 0 + 4832#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)))) ⊢
      |==> (ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf 192 ∗ e.paramsAndCt))
    (hOkPost : (PqxdhAcceptResultOwn m.Block e.sretPtr .full (.ok (pqxdhDeriveKeys F secrets)) ∗
      e.paramsAndCt ∗ m.Heap pa sa) ⊢ e.retPost []) :
    (ptsTo (e.ab 0 + 32#64) .full (leBytes128 w32_0) ∗
      ptsTo (e.ab 0 + 48#64) .full (leBytes128 w48_0) ∗
      ptsTo (e.ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE hmBs 0)) ∗
      ptsTo (e.ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE hmBs 16)) ∗
      ptsTo (e.ab 0 + 96#64) .full (leBytes128 (word128OfBytesLE hmBs 32)) ∗
      ptsTo (e.ab 0 + 112#64) .full (leBytes128 (word128OfBytesLE hmBs 48)) ∗
      ptsTo (e.ab 0 + 3200#64) .full (leBytes128 (word128OfBytesLE hmBs2 0)) ∗
      ptsTo (e.ab 0 + 3216#64) .full (leBytes128 (word128OfBytesLE hmBs2 16)) ∗
      ptsTo (e.ab 0 + 3232#64) .full (leBytes128 (word128OfBytesLE hmBs2 32)) ∗
      ptsTo (e.ab 0 + 3248#64) .full (leBytes128 (word128OfBytesLE hmBs2 48)) ∗
      ptsTo (e.ab 0 + 3264#64) .full (leBytes128 (word128OfBytesLE hmBs2 64)) ∗
      ptsTo (e.ab 0 + 3280#64) .full (leBytes128 (word128OfBytesLE hmBs2 80)) ∗
      ptsTo (e.ab 0 + 4768#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
      ptsTo (e.ab 0 + 4784#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
      ptsTo (e.ab 0 + 4800#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
      ptsTo (e.ab 0 + 4816#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
      ptsTo (e.ab 0 + 4832#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
      ptsTo (e.ab 0 + 4848#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)) ∗
      ptsToU32 e.sretPtr .full (word32OfBytesLE (sretBs.take 4) 0) ∗
      ptsTo (e.sretPtr + 4#64) .full (leBytes128 (word128OfBytesLE ((sretBs.drop 4).take 16) 0)) ∗
      ptsTo (e.sretPtr + 20#64) .full (leBytes128 (word128OfBytesLE ((sretBs.drop 20).take 16) 0)) ∗
      ptsTo (e.sretPtr + 36#64) .full (leBytes128 (word128OfBytesLE ((sretBs.drop 36).take 16) 0)) ∗
      ptsTo (e.sretPtr + 52#64) .full (leBytes128 (word128OfBytesLE ((sretBs.drop 52).take 16) 0)) ∗
      ptsTo (e.sretPtr + 68#64) .full (leBytes128 (word128OfBytesLE ((sretBs.drop 68).take 16) 0)) ∗
      ptsTo (e.sretPtr + 84#64) .full (leBytes128 (word128OfBytesLE ((sretBs.drop 84).take 16) 0)) ∗
      ptsToU32 (e.sretPtr + 100#64) .full (word32OfBytesLE (sretBs.drop 100) 0) ∗
      m.Block secBuf 192 ∗ m.Heap pa sa ∗ Fhold) ⊢
    wpOps (progArch arm64V4Arch .erased MidProg.empty e.ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased e.ext { tlsBase := 0#64 } e.ab (fun o _ => onExit o)
      ssB37_tailOps
      (padEnv 93 f
        [Val.int .w64 128#64, Val.int .w64 (e.ab 0 + 32#64), Val.int .w64 secBuf,
         Val.int .w64 (e.ab 0 + 4864#64), Val.int .w64 192#64, Val.int .w64 e.sretPtr,
         Val.int .w64 ssBuf])
      (fun env' => wpTerm
        (progArch arm64V4Arch .erased MidProg.empty e.ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased e.ext 37
        (wpBlockTerm
          (progArch arm64V4Arch .erased MidProg.empty e.ext { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased e.ext { tlsBase := 0#64 } ss_l2 e.ab (e.mc).post (e.mc).tailPost (fun o _ => onExit o))
        (e.mc).post (e.mc).tailPost (Term.br 38 [143, 142, 140, 139, 7, 4, 10]) env') := by
  dsimp only [ssB37_tailOps, padEnv]
  rw [(by v4_reduce_l2_block : smallSubgroupAccept_l2.blocks[37]? = some _)]
  dsimp only [List.drop]
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE]
  rw [ss_decode_zero128]
  refine Entails.trans ?_ (ss_b38_to_ret e secBuf secrets okm pa sa
    0#128 0#128 (word128OfBytesLE hmBs 32) (word128OfBytesLE hmBs 48)
    0#128 0#128 0#128 0#128 (word128OfBytesLE hmBs2 64) (word128OfBytesLE hmBs2 80)
    (word128OfBytesLE ((sretBs.drop 4).take 16) 0) (word128OfBytesLE ((sretBs.drop 20).take 16) 0)
    (word128OfBytesLE ((sretBs.drop 36).take 16) 0) (word128OfBytesLE ((sretBs.drop 52).take 16) 0)
    (word128OfBytesLE ((sretBs.drop 68).take 16) 0) (word128OfBytesLE ((sretBs.drop 84).take 16) 0)
    (Fhold ∗
      ptsTo (e.ab 0 + 4768#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
      ptsTo (e.ab 0 + 4784#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
      ptsTo (e.ab 0 + 4800#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
      ptsTo (e.ab 0 + 4816#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
      ptsTo (e.ab 0 + 4832#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)))
    hokmEq hsecNe hFrameForget' hOkPost)
  dsimp only [ptsToU32]; sep_perm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
private theorem ss_b37_mid (e : SsEnv ctx m F kyberDecaps acceptRes)
    (sretBs : List (BitVec 8)) (hsretBs : sretBs.length = 104)
    (secBuf ssBuf : BitVec 64) (secrets prk okm : List (BitVec 8)) (pa sa : Nat)
    (Frame : SepProp) (f : Nat → Val)
    (hprkLen : prk.length = 32)
    (hokmEq : okm = hkdfExpand F (hkdfExtract F none secrets) pqxdhInfoBytes 96)
    (hokmDef : okm = hkdfExpand F prk pqxdhInfoBytes 96)
    (hokmLen : okm.length = 96)
    (hsecNe : secBuf ≠ 0#64)
    (hro362Bnd : (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id).toNat + 46 ≤ 2 ^ 64)
    (hFrameForget : ∀ (bufPad bufPad2 : List (BitVec 8)),
      let hmBs := hmacSha256Bytes F prk [] bufPad
      let hmBs2 := hmacSha256Bytes F prk [] bufPad2
      (ptsToUninit (e.ab 0 + 32#64) 96 ∗ ptsToUninit (e.ab 0 + 3200#64) 96 ∗
        (ptsTo (e.ab 0 + 128#64) .full (leBytes128 (word128OfBytesLE hmBs 64)) ∗
          ptsTo (e.ab 0 + 144#64) .full (leBytes128 (word128OfBytesLE hmBs 80)) ∗
          ptsTo (e.ab 0 + 160#64) .full (leBytes128 (word128OfBytesLE hmBs 96)) ∗
          ptsTo (e.ab 0 + 176#64) .full (leBytes128 (word128OfBytesLE hmBs 112)) ∗
          ptsTo (e.ab 0 + 192#64) .full (leBytes128 (word128OfBytesLE hmBs 128)) ∗
          ptsTo (e.ab 0 + 3296#64) .full (leBytes128 (word128OfBytesLE hmBs2 96)) ∗
          ptsTo (e.ab 0 + 3312#64) .full (leBytes128 (word128OfBytesLE hmBs2 112)) ∗
          ptsTo (e.ab 0 + 3328#64) .full (leBytes128 (word128OfBytesLE hmBs2 128)) ∗
          ptsTo (e.ab 0 + 4768#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
          ptsTo (e.ab 0 + 4784#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
          ptsTo (e.ab 0 + 4800#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
          ptsTo (e.ab 0 + 4816#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
          ptsTo (e.ab 0 + 4832#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
          ptsTo (e.ab 0 + 4848#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)) ∗
          ptsTo secBuf .full secrets ∗ Frame)) ⊢
        |==> (ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf 192 ∗ e.paramsAndCt))
    (hOkPost : (PqxdhAcceptResultOwn m.Block e.sretPtr .full (.ok (pqxdhDeriveKeys F secrets)) ∗
      e.paramsAndCt ∗ m.Heap pa sa) ⊢ e.retPost []) :
    (HmacSha256Own F (e.ab 0 + 64#64) prk [] ∗
      ptsTo (e.ab 0 + 32#64) .full prk ∗
      ptsToUninit (e.ab 0 + 3200#64) 144 ∗
      ptsTo (e.ab 0 + 4768#64) .full (leBytes128 0#128) ∗
      ptsTo (e.ab 0 + 4784#64) .full (leBytes128 0#128) ∗
      ptsTo (e.ab 0 + 4800#64) .full (leBytes128 0#128) ∗
      ptsTo (e.ab 0 + 4816#64) .full (leBytes128 0#128) ∗
      ptsTo (e.ab 0 + 4832#64) .full (leBytes128 0#128) ∗
      ptsTo (e.ab 0 + 4848#64) .full (leBytes128 0#128) ∗
      ptsTo secBuf .full secrets ∗
      m.Block secBuf 192 ∗ ptsTo e.sretPtr .full sretBs ∗
      m.Heap pa sa ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded pqxdhInfoBytes ∗
      Frame) ⊢
    wpOps (progArch arm64V4Arch .erased MidProg.empty e.ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased e.ext { tlsBase := 0#64 } e.ab (fun o _ => onExit o)
      (ssB37_midOps ++ ssB37_tailOps)
      (padEnv 35 f
        [Val.int .w64 128#64, Val.int .w64 (e.ab 0 + 32#64), Val.int .w64 secBuf,
         Val.int .w64 (e.ab 0 + 4864#64), Val.int .w64 192#64, Val.int .w64 e.sretPtr,
         Val.int .w64 ssBuf])
      (fun env' => wpTerm
        (progArch arm64V4Arch .erased MidProg.empty e.ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased e.ext 37
        (wpBlockTerm
          (progArch arm64V4Arch .erased MidProg.empty e.ext { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased e.ext { tlsBase := 0#64 } ss_l2 e.ab (e.mc).post (e.mc).tailPost (fun o _ => onExit o))
        (e.mc).post (e.mc).tailPost (Term.br 38 [143, 142, 140, 139, 7, 4, 10]) env') := by
  set ro362 := pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id
  rw [ss_wpOps_append]
  dsimp only [ssB37_midOps, padEnv]
  rw [(by v4_reduce_l2_block : smallSubgroupAccept_l2.blocks[37]? = some _)]
  dsimp only [List.drop, List.take]
  refine Entails.trans (sepConj_mono_left _ (by dsimp only [HmacSha256Own, HmacSha256At]; exact Entails.rfl)) ?_
  refine sepExists_elim_left fun bufPad => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, _, hbufPad⟩ => ?_
  set hmBs := hmacSha256Bytes F prk [] bufPad with hhmBsDef
  have hhmBsLen : hmBs.length = 144 := hmacSha256Bytes_length F prk [] bufPad hbufPad
  clear_value hmBs
  rw [split_hmac144_9_single (e.ab 0 + 64#64) hmBs hhmBsLen]
  have h3200Sp := uninit_split_16x9 (e.ab 0 + 3200#64)
  simp only [bv64_add_add, BitVec.reduceAdd] at h3200Sp ⊢
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo (e.ab 0 + 32#64) .full prk ∗ ptsToUninit (e.ab 0 + 3200#64) 144 ∗
      (ptsTo (e.ab 0 + 4768#64) .full (leBytes128 0#128) ∗
        ptsTo (e.ab 0 + 4784#64) .full (leBytes128 0#128) ∗
        ptsTo (e.ab 0 + 4800#64) .full (leBytes128 0#128) ∗
        ptsTo (e.ab 0 + 4816#64) .full (leBytes128 0#128) ∗
        ptsTo (e.ab 0 + 4832#64) .full (leBytes128 0#128) ∗
        ptsTo (e.ab 0 + 4848#64) .full (leBytes128 0#128) ∗
        ptsTo secBuf .full secrets ∗ m.Block secBuf 192 ∗ ptsTo e.sretPtr .full sretBs ∗
        m.Heap pa sa ∗ ptsTo ro362 .discarded pqxdhInfoBytes ∗ Frame) ∗ _) ?_
  generalize hFmid : (ptsTo (e.ab 0 + 4768#64) .full (leBytes128 0#128) ∗
    ptsTo (e.ab 0 + 4784#64) .full (leBytes128 0#128) ∗
    ptsTo (e.ab 0 + 4800#64) .full (leBytes128 0#128) ∗
    ptsTo (e.ab 0 + 4816#64) .full (leBytes128 0#128) ∗
    ptsTo (e.ab 0 + 4832#64) .full (leBytes128 0#128) ∗
    ptsTo (e.ab 0 + 4848#64) .full (leBytes128 0#128) ∗
    ptsTo secBuf .full secrets ∗ m.Block secBuf 192 ∗ ptsTo e.sretPtr .full sretBs ∗
    m.Heap pa sa ∗ ptsTo ro362 .discarded pqxdhInfoBytes ∗ Frame) = Fmid
  refine Entails.trans (sepConj_mono (pqxdh_b67_split_prk (e.ab 0) prk hprkLen) (sepConj_mono_left _ h3200Sp)) ?_
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.as64]
  subst hFmid
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (e.ab 0 + 3200#64) .full (leBytes128 (word128OfBytesLE hmBs 0)) ∗
          ptsTo (e.ab 0 + 3216#64) .full (leBytes128 (word128OfBytesLE hmBs 16)) ∗
          ptsTo (e.ab 0 + 3232#64) .full (leBytes128 (word128OfBytesLE hmBs 32)) ∗
          ptsTo (e.ab 0 + 3248#64) .full (leBytes128 (word128OfBytesLE hmBs 48)) ∗
          ptsTo (e.ab 0 + 3264#64) .full (leBytes128 (word128OfBytesLE hmBs 64)) ∗
          ptsTo (e.ab 0 + 3280#64) .full (leBytes128 (word128OfBytesLE hmBs 80)) ∗
          ptsTo (e.ab 0 + 3296#64) .full (leBytes128 (word128OfBytesLE hmBs 96)) ∗
          ptsTo (e.ab 0 + 3312#64) .full (leBytes128 (word128OfBytesLE hmBs 112)) ∗
          ptsTo (e.ab 0 + 3328#64) .full (leBytes128 (word128OfBytesLE hmBs 128))) ∗
        (ptsTo (e.ab 0 + 4768#64) .full (leBytes128 0#128) ∗
          ptsTo (e.ab 0 + 4784#64) .full (leBytes128 0#128) ∗
          ptsTo (e.ab 0 + 4800#64) .full (leBytes128 0#128) ∗
          ptsTo (e.ab 0 + 4816#64) .full (leBytes128 0#128) ∗
          ptsTo (e.ab 0 + 4832#64) .full (leBytes128 0#128) ∗
          ptsTo (e.ab 0 + 4848#64) .full (leBytes128 0#128)) ∗ _) ?_
  refine Entails.trans (sepConj_mono (by rw [hhmBsDef]; exact pqxdh_b67_repack_hmac F (e.ab 0) prk bufPad e.hab_bnd e.hab_mod16 hbufPad)
    (sepConj_mono_left _ (by
      have hj := join_zero128_x6 (e.ab 0 + 4768#64); simp only [bv64_add_add, BitVec.reduceAdd] at hj; exact hj))) ?_
  rw [ss_symAddr_eval e 7]; simp only [ssSymAddr]
  have h_ab3200_al4 : (e.ab 0 + 3200#64).toNat % 4 = 0 := by
    have h16 := bv64_ab0_align16 (e.ab 0) 3200 e.hab_bnd e.hab_mod16 rfl (by omega); omega
  have h_ab3200_144 := e.ab0_bnd 3200 144 (by omega)
  have h_ab32_16 := e.ab0_bnd 32 16 (by omega)
  have h_ab4768_96 := e.ab0_bnd 4768 96 (by omega)
  have hinfo46 : pqxdhInfoBytes.length = 46 := LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhInfoBytes_length
  have hinfoBnd : ro362.toNat + pqxdhInfoBytes.length ≤ 2 ^ 64 := by rw [hinfo46]; exact hro362Bnd
  have hinfoLt : pqxdhInfoBytes.length < 2 ^ 59 := by rw [hinfo46]; omega
  have hinfoBv : (46#64 : BitVec 64) = BitVec.ofNat 64 pqxdhInfoBytes.length := by rw [hinfo46]
  rw [hinfoBv]
  have hExpand := e.hExtCalls (ssExt_calls_hkdfExpand pl F kyberDecaps m (e.ab 0 + 3200#64)
    (e.ab 0 + 32#64) ro362 (e.ab 0 + 4768#64) .full .full .discarded prk pqxdhInfoBytes 96 pa sa)
  dsimp only [hkdfExpandV4Spec] at hExpand
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1_bupd (P := MidProg.empty)
    (xs := [e.ab 0 + 3200#64, e.ab 0 + 32#64, e.ab 0 + 4768#64, 96#64])
    rfl hExpand rfl rfl
    (F := ptsTo (e.ab 0 + 48#64) .full (leBytes128 (word128OfBytesLE (prk.drop 16) 0)) ∗
      ptsTo (e.ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE hmBs 0)) ∗
      ptsTo (e.ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE hmBs 16)) ∗
      ptsTo (e.ab 0 + 96#64) .full (leBytes128 (word128OfBytesLE hmBs 32)) ∗
      ptsTo (e.ab 0 + 112#64) .full (leBytes128 (word128OfBytesLE hmBs 48)) ∗
      ptsTo (e.ab 0 + 128#64) .full (leBytes128 (word128OfBytesLE hmBs 64)) ∗
      ptsTo (e.ab 0 + 144#64) .full (leBytes128 (word128OfBytesLE hmBs 80)) ∗
      ptsTo (e.ab 0 + 160#64) .full (leBytes128 (word128OfBytesLE hmBs 96)) ∗
      ptsTo (e.ab 0 + 176#64) .full (leBytes128 (word128OfBytesLE hmBs 112)) ∗
      ptsTo (e.ab 0 + 192#64) .full (leBytes128 (word128OfBytesLE hmBs 128)) ∗
      ptsTo secBuf .full secrets ∗ m.Block secBuf 192 ∗ ptsTo e.sretPtr .full sretBs ∗
      Frame) ?_ fun _rx => ?_
  · have hokmUninit : ptsTo (e.ab 0 + 4768#64) .full
        (leBytes128 0#128 ++ leBytes128 0#128 ++ leBytes128 0#128 ++
         leBytes128 0#128 ++ leBytes128 0#128 ++ leBytes128 0#128) ⊢
        |==> ptsToUninit (e.ab 0 + 4768#64) 96 :=
      forget_ptsTo (e.ab 0 + 4768#64) _ 96 (by simp [AtomSep.Pure.leBytes128_length])
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsTo (e.ab 0 + 4768#64) .full
          (leBytes128 0#128 ++ leBytes128 0#128 ++ leBytes128 0#128 ++
           leBytes128 0#128 ++ leBytes128 0#128 ++ leBytes128 0#128) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hokmUninit) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, by omega, by omega, h_ab3200_al4, h_ab3200_144,
        h_ab32_16, hinfoBnd, hinfoLt, h_ab4768_96⟩ Entails.rfl))
    dsimp only [ptsToU64, ro362]
    rw [show (e.ab 0 + 32#64) + 8#64 = e.ab 0 + 40#64 by rw [bv64_add_add]; rfl]
    sep_perm
  dsimp only [ProofLib.V4.wpOps]
  rw [← hokmDef]
  refine Entails.trans (by sep_perm :
    _ ⊢ HmacSha256At F (e.ab 0 + 3200#64) .full prk [] ∗
      (ptsToU64 (e.ab 0 + 32#64) .full ro362 ∗ ptsToU64 ((e.ab 0 + 32#64) + 8#64) .full (BitVec.ofNat 64 pqxdhInfoBytes.length)) ∗
      ptsTo (e.ab 0 + 4768#64) .full okm ∗
      ptsTo e.sretPtr .full sretBs ∗ _) ?_
  refine Entails.trans (sepConj_mono (by unfold HmacSha256At; exact Entails.rfl)
    (sepConj_mono (join_u64_pair_to_u128 (e.ab 0 + 32#64) _ _)
      (sepConj_mono_right _ (sepConj_mono_left _ (ptsTo_sret_split_ok e.sretPtr sretBs hsretBs))))) ?_
  refine sepExists_elim_left fun bufPad2 => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, _, hbufPad2⟩ => ?_
  set hmBs2 := hmacSha256Bytes F prk [] bufPad2 with hhmBs2Def
  have hhmBs2Len : hmBs2.length = 144 := hmacSha256Bytes_length F prk [] bufPad2 hbufPad2
  clear_value hmBs2
  rw [split_hmac144_9_single (e.ab 0 + 3200#64) hmBs2 hhmBs2Len,
      split_okm96 (e.ab 0 + 4768#64) okm hokmLen]
  simp only [bv64_add_add, BitVec.reduceAdd]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (e.ab 0 + 128#64) .full (leBytes128 (word128OfBytesLE hmBs 64)) ∗
          ptsTo (e.ab 0 + 144#64) .full (leBytes128 (word128OfBytesLE hmBs 80)) ∗
          ptsTo (e.ab 0 + 160#64) .full (leBytes128 (word128OfBytesLE hmBs 96)) ∗
          ptsTo (e.ab 0 + 176#64) .full (leBytes128 (word128OfBytesLE hmBs 112)) ∗
          ptsTo (e.ab 0 + 192#64) .full (leBytes128 (word128OfBytesLE hmBs 128)) ∗
          ptsTo (e.ab 0 + 3296#64) .full (leBytes128 (word128OfBytesLE hmBs2 96)) ∗
          ptsTo (e.ab 0 + 3312#64) .full (leBytes128 (word128OfBytesLE hmBs2 112)) ∗
          ptsTo (e.ab 0 + 3328#64) .full (leBytes128 (word128OfBytesLE hmBs2 128)) ∗
          ptsTo secBuf .full secrets ∗ Frame) ∗
        (m.Block secBuf 192 ∗ m.Heap pa sa) ∗ _) ?_
  generalize hFhold : (ptsTo (e.ab 0 + 128#64) .full (leBytes128 (word128OfBytesLE hmBs 64)) ∗
    ptsTo (e.ab 0 + 144#64) .full (leBytes128 (word128OfBytesLE hmBs 80)) ∗
    ptsTo (e.ab 0 + 160#64) .full (leBytes128 (word128OfBytesLE hmBs 96)) ∗
    ptsTo (e.ab 0 + 176#64) .full (leBytes128 (word128OfBytesLE hmBs 112)) ∗
    ptsTo (e.ab 0 + 192#64) .full (leBytes128 (word128OfBytesLE hmBs 128)) ∗
    ptsTo (e.ab 0 + 3296#64) .full (leBytes128 (word128OfBytesLE hmBs2 96)) ∗
    ptsTo (e.ab 0 + 3312#64) .full (leBytes128 (word128OfBytesLE hmBs2 112)) ∗
    ptsTo (e.ab 0 + 3328#64) .full (leBytes128 (word128OfBytesLE hmBs2 128)) ∗
    ptsTo secBuf .full secrets ∗ Frame) = Fhold
  have hFrameForget' : (ptsToUninit (e.ab 0 + 32#64) 96 ∗ ptsToUninit (e.ab 0 + 3200#64) 96 ∗
      ptsTo (e.ab 0 + 4848#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)) ∗
      (Fhold ∗
        ptsTo (e.ab 0 + 4768#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
        ptsTo (e.ab 0 + 4784#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
        ptsTo (e.ab 0 + 4800#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
        ptsTo (e.ab 0 + 4816#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
        ptsTo (e.ab 0 + 4832#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)))) ⊢
      |==> (ptsToUninit (e.ab 0) 4864 ∗ ptsToUninit secBuf 192 ∗ e.paramsAndCt) := by
    rw [← hFhold, hhmBsDef, hhmBs2Def]
    refine Entails.trans ?_ (hFrameForget bufPad bufPad2); sep_perm
  apply ss_wpOps_padEnv 93
  · simp
  dsimp only [List.drop]
  refine Entails.trans ?_ (ss_b37_tail e sretBs secBuf ssBuf secrets okm hmBs hmBs2 pa sa
    (word128OfBytesLE (leBytes64 ro362 ++ leBytes64 (BitVec.ofNat 64 pqxdhInfoBytes.length)) 0)
    (word128OfBytesLE (prk.drop 16) 0)
    Fhold _ hokmEq hsecNe hFrameForget' hOkPost)
  sep_cancel

private theorem ss_b37_forget_frame (base secBuf : BitVec 64)
    (secrets hmBs hmBs2 okm : List (BitVec 8)) (P : SepProp)
    (hsecretsLen : secrets.length = 160) :
    (ptsToUninit (base + 32#64) 96 ∗ ptsToUninit (base + 3200#64) 96 ∗
      (ptsTo (base + 128#64) .full (leBytes128 (word128OfBytesLE hmBs 64)) ∗
        ptsTo (base + 144#64) .full (leBytes128 (word128OfBytesLE hmBs 80)) ∗
        ptsTo (base + 160#64) .full (leBytes128 (word128OfBytesLE hmBs 96)) ∗
        ptsTo (base + 176#64) .full (leBytes128 (word128OfBytesLE hmBs 112)) ∗
        ptsTo (base + 192#64) .full (leBytes128 (word128OfBytesLE hmBs 128)) ∗
        ptsTo (base + 3296#64) .full (leBytes128 (word128OfBytesLE hmBs2 96)) ∗
        ptsTo (base + 3312#64) .full (leBytes128 (word128OfBytesLE hmBs2 112)) ∗
        ptsTo (base + 3328#64) .full (leBytes128 (word128OfBytesLE hmBs2 128)) ∗
        ptsTo (base + 4768#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
        ptsTo (base + 4784#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
        ptsTo (base + 4800#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
        ptsTo (base + 4816#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
        ptsTo (base + 4832#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
        ptsTo (base + 4848#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)) ∗
        ptsTo secBuf .full secrets ∗
        ptsToUninit base 8 ∗ ptsToU64 (base + 8#64) .full 192#64 ∗
        ptsToU64 (base + 16#64) .full secBuf ∗ ptsToU64 (base + 24#64) .full 160#64 ∗
        ptsToUninit (base + 208#64) 2992 ∗ ptsToUninit (base + 3344#64) 1424 ∗
        ptsToUninit (secBuf + 160#64) 32 ∗ P)) ⊢
      |==> (ptsToUninit base 4864 ∗ ptsToUninit secBuf 192 ∗ P) := by
  have hsecForget : (ptsTo secBuf .full secrets ∗ ptsToUninit (secBuf + 160#64) 32) ⊢
      |==> ptsToUninit secBuf 192 := by
    have hf := forget_ptsTo secBuf secrets 160 hsecretsLen
    refine Entails.trans (sepConj_mono_left _ hf) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    exact uninit_merge secBuf 160 32 (by omega)
  have habHdrForget : (ptsToUninit base 8 ∗ ptsToU64 (base + 8#64) .full 192#64 ∗
      ptsToU64 (base + 16#64) .full secBuf ∗ ptsToU64 (base + 24#64) .full 160#64) ⊢
      |==> ptsToUninit base 32 := by
    have f1 := forget_dh_sret24 (base + 8#64) 192#64 secBuf 160#64
    simp only [bv64_add_add, BitVec.reduceAdd] at f1
    refine Entails.trans (sepConj_mono_right _ f1) (Entails.trans (AtomSep.bupd_frame_l _ _) (bupd_mono ?_))
    exact uninit_merge base 8 24 (by omega)
  have h128Forget : (ptsTo (base + 128#64) .full (leBytes128 (word128OfBytesLE hmBs 64)) ∗
      ptsTo (base + 144#64) .full (leBytes128 (word128OfBytesLE hmBs 80)) ∗
      ptsTo (base + 160#64) .full (leBytes128 (word128OfBytesLE hmBs 96)) ∗
      ptsTo (base + 176#64) .full (leBytes128 (word128OfBytesLE hmBs 112)) ∗
      ptsTo (base + 192#64) .full (leBytes128 (word128OfBytesLE hmBs 128))) ⊢
      |==> ptsToUninit (base + 128#64) 80 := by
    have f6 := forget_ptsTo (base + 128#64) (leBytes128 (word128OfBytesLE hmBs 64)) 16 (AtomSep.Pure.leBytes128_length _)
    have f7 := forget_ptsTo (base + 144#64) (leBytes128 (word128OfBytesLE hmBs 80)) 16 (AtomSep.Pure.leBytes128_length _)
    have f8 := forget_ptsTo (base + 160#64) (leBytes128 (word128OfBytesLE hmBs 96)) 16 (AtomSep.Pure.leBytes128_length _)
    have f9 := forget_ptsTo (base + 176#64) (leBytes128 (word128OfBytesLE hmBs 112)) 16 (AtomSep.Pure.leBytes128_length _)
    have f10 := forget_ptsTo (base + 192#64) (leBytes128 (word128OfBytesLE hmBs 128)) 16 (AtomSep.Pure.leBytes128_length _)
    refine Entails.trans (ProofLib.Arm64.V5.bupd_pair f6 (ProofLib.Arm64.V5.bupd_pair f7
      (ProofLib.Arm64.V5.bupd_pair f8 (ProofLib.Arm64.V5.bupd_pair f9 f10)))) (bupd_mono ?_)
    have m4 := uninit_merge (base + 176#64) 16 16 (by omega)
    have m3 := uninit_merge (base + 160#64) 16 32 (by omega)
    have m2 := uninit_merge (base + 144#64) 16 48 (by omega)
    have m1 := uninit_merge (base + 128#64) 16 64 (by omega)
    simp only [bv64_add_add, BitVec.reduceAdd] at m4 m3 m2 m1
    exact Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _
      (Entails.trans (sepConj_mono_right _ m4) m3)) m2)) m1
  have h3296Forget : (ptsTo (base + 3296#64) .full (leBytes128 (word128OfBytesLE hmBs2 96)) ∗
      ptsTo (base + 3312#64) .full (leBytes128 (word128OfBytesLE hmBs2 112)) ∗
      ptsTo (base + 3328#64) .full (leBytes128 (word128OfBytesLE hmBs2 128))) ⊢
      |==> ptsToUninit (base + 3296#64) 48 := by
    have fa := forget_ptsTo (base + 3296#64) (leBytes128 (word128OfBytesLE hmBs2 96)) 16 (AtomSep.Pure.leBytes128_length _)
    have fb := forget_ptsTo (base + 3312#64) (leBytes128 (word128OfBytesLE hmBs2 112)) 16 (AtomSep.Pure.leBytes128_length _)
    have fc := forget_ptsTo (base + 3328#64) (leBytes128 (word128OfBytesLE hmBs2 128)) 16 (AtomSep.Pure.leBytes128_length _)
    refine Entails.trans (ProofLib.Arm64.V5.bupd_pair fa (ProofLib.Arm64.V5.bupd_pair fb fc)) (bupd_mono ?_)
    have m2 := uninit_merge (base + 3312#64) 16 16 (by omega)
    have m1 := uninit_merge (base + 3296#64) 16 32 (by omega)
    simp only [bv64_add_add, BitVec.reduceAdd] at m2 m1
    exact Entails.trans (sepConj_mono_right _ m2) m1
  have h4768Forget := forget_16x6 (base + 4768#64)
    (word128OfBytesLE (okm.take 32) 0) (word128OfBytesLE (okm.take 32) 16)
    (word128OfBytesLE ((okm.drop 32).take 32) 0) (word128OfBytesLE ((okm.drop 32).take 32) 16)
    (word128OfBytesLE ((okm.drop 64).take 32) 0) (word128OfBytesLE ((okm.drop 64).take 32) 16)
  simp only [bv64_add_add, BitVec.reduceAdd] at h4768Forget
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit base 8 ∗ ptsToU64 (base + 8#64) .full 192#64 ∗
          ptsToU64 (base + 16#64) .full secBuf ∗ ptsToU64 (base + 24#64) .full 160#64) ∗
        (ptsTo (base + 128#64) .full (leBytes128 (word128OfBytesLE hmBs 64)) ∗
          ptsTo (base + 144#64) .full (leBytes128 (word128OfBytesLE hmBs 80)) ∗
          ptsTo (base + 160#64) .full (leBytes128 (word128OfBytesLE hmBs 96)) ∗
          ptsTo (base + 176#64) .full (leBytes128 (word128OfBytesLE hmBs 112)) ∗
          ptsTo (base + 192#64) .full (leBytes128 (word128OfBytesLE hmBs 128))) ∗
        (ptsTo (base + 3296#64) .full (leBytes128 (word128OfBytesLE hmBs2 96)) ∗
          ptsTo (base + 3312#64) .full (leBytes128 (word128OfBytesLE hmBs2 112)) ∗
          ptsTo (base + 3328#64) .full (leBytes128 (word128OfBytesLE hmBs2 128))) ∗
        (ptsTo (base + 4768#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
          ptsTo (base + 4784#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
          ptsTo (base + 4800#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
          ptsTo (base + 4816#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
          ptsTo (base + 4832#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
          ptsTo (base + 4848#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16))) ∗
        (ptsTo secBuf .full secrets ∗ ptsToUninit (secBuf + 160#64) 32) ∗
        (ptsToUninit (base + 32#64) 96 ∗ ptsToUninit (base + 208#64) 2992 ∗
          ptsToUninit (base + 3200#64) 96 ∗ ptsToUninit (base + 3344#64) 1424 ∗ P)) ?_
  refine Entails.trans (ProofLib.Arm64.V5.bupd_pair habHdrForget
    (ProofLib.Arm64.V5.bupd_pair h128Forget
      (ProofLib.Arm64.V5.bupd_pair h3296Forget
        (ProofLib.Arm64.V5.bupd_pair h4768Forget
          (ProofLib.Arm64.V5.bupd_pair hsecForget (bupd_intro _)))))) (bupd_mono ?_)
  have u1 := uninit_merge (base + 3344#64) 1424 96 (by omega)
  have u2 := uninit_merge (base + 3296#64) 48 1520 (by omega)
  have u3 := uninit_merge (base + 3200#64) 96 1568 (by omega)
  have u4 := uninit_merge (base + 208#64) 2992 1664 (by omega)
  have u5 := uninit_merge (base + 128#64) 80 4656 (by omega)
  have u6 := uninit_merge (base + 32#64) 96 4736 (by omega)
  have u7 := uninit_merge base 32 4832 (by omega)
  simp only [bv64_add_add, BitVec.reduceAdd] at u1 u2 u3 u4 u5 u6 u7
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit base 32 ∗ ptsToUninit (base + 32#64) 96 ∗ ptsToUninit (base + 128#64) 80 ∗
          ptsToUninit (base + 208#64) 2992 ∗ ptsToUninit (base + 3200#64) 96 ∗
          ptsToUninit (base + 3296#64) 48 ∗ ptsToUninit (base + 3344#64) 1424 ∗
          ptsToUninit (base + 4768#64) 96) ∗ (ptsToUninit secBuf 192 ∗ P)) ?_
  exact sepConj_mono_left _ (Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _
    (Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _
      (Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _ u1) u2)) u3)) u4)) u5)) u6)) u7)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
private theorem ss_b37_to_ret (e : SsEnv ctx m F kyberDecaps acceptRes)
    (sretBs : List (BitVec 8)) (hsretBs : sretBs.length = 104)
    (secBuf ssBuf : BitVec 64) (secPre ss : List (BitVec 8)) (pa sa : Nat)
    (hsecPre128 : secPre.length = 128) (hss32 : ss.length = 32)
    (hsecNe : secBuf ≠ 0#64) (hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hssNe : ssBuf ≠ 0#64)
    (hro362Bnd : (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id).toNat + 46 ≤ 2 ^ 64)
    (hOkPost : (PqxdhAcceptResultOwn m.Block e.sretPtr .full (.ok (pqxdhDeriveKeys F (secPre ++ ss))) ∗
      e.paramsAndCt ∗ m.Heap pa sa) ⊢ e.retPost []) :
    (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
      ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 128#64 ∗
      ptsToUninit (e.ab 0 + 32#64) 4736 ∗
      ptsTo (e.ab 0 + 4768#64) .full ss ∗
      ptsToUninit (e.ab 0 + 4800#64) 64 ∗
      ptsTo ssBuf .full (leBytes128 (word128OfBytesLE ss 0)) ∗
      ptsTo (ssBuf + 16#64) .full (leBytes128 (word128OfBytesLE ss 16)) ∗
      m.Block ssBuf 32 ∗
      ptsTo secBuf .full secPre ∗ ptsToUninit (secBuf + 128#64) 64 ∗
      m.Block secBuf 192 ∗ ptsTo e.sretPtr .full sretBs ∗
      m.Heap pa sa ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded pqxdhInfoBytes ∗
      e.paramsAndCt) ⊢
    (e.mc).wpBlk 37 [Val.int .w64 ssBuf, Val.int .w64 e.sretPtr, Val.int .w64 192#64,
      Val.int .w64 (e.ab 0 + 4864#64), Val.int .w64 secBuf, Val.int .w64 (e.ab 0 + 32#64),
      Val.int .w64 128#64] := by
  have hsecSp : ptsToUninit (secBuf + 128#64) 64 ⊢
      ptsToUninit (secBuf + 128#64) 16 ∗ ptsToUninit (secBuf + 144#64) 16 ∗
      ptsToUninit (secBuf + 160#64) 32 := by
    have s1 := uninit_split (secBuf + 128#64) 16 48 (by omega)
    have s2 := uninit_split (secBuf + 144#64) 16 32 (by omega)
    rw [bv64_add_add] at s1 s2
    exact Entails.trans s1 (sepConj_mono_right _ s2)
  have hscrSp : ptsToUninit (e.ab 0 + 32#64) 4736 ⊢
      ptsToUninit (e.ab 0 + 32#64) 176 ∗ ptsToUninit (e.ab 0 + 208#64) 2992 ∗
      ptsToUninit (e.ab 0 + 3200#64) 144 ∗ ptsToUninit (e.ab 0 + 3344#64) 1424 := by
    have s1 := uninit_split (e.ab 0 + 32#64) 176 4560 (by omega)
    have s2 := uninit_split (e.ab 0 + 208#64) 2992 1568 (by omega)
    have s3 := uninit_split (e.ab 0 + 3200#64) 144 1424 (by omega)
    rw [bv64_add_add] at s1 s2 s3
    exact Entails.trans s1 (sepConj_mono_right _ (Entails.trans s2 (sepConj_mono_right _ s3)))
  have h4800Sp := PqxdhAcceptTail.uninit_split_16x4 (e.ab 0 + 4800#64)
  simp only [bv64_add_add, BitVec.reduceAdd] at h4800Sp
  have h4768Sp : ptsTo (e.ab 0 + 4768#64) .full ss =
      (ptsTo (e.ab 0 + 4768#64) .full (leBytes128 (word128OfBytesLE ss 0)) ∗
        ptsTo (e.ab 0 + 4784#64) .full (leBytes128 (word128OfBytesLE ss 16))) := by
    conv_lhs =>
      rw [← leBytes128_pair_of_len32 hss32,
        ptsTo_append (addr := e.ab 0 + 4768#64) (by simp [AtomSep.Pure.leBytes128_length]),
        AtomSep.Pure.leBytes128_length, bv64_add_add]
    simp only [BitVec.reduceAdd]
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit (secBuf + 128#64) 64 ∗ ptsToUninit (e.ab 0 + 32#64) 4736 ∗
        ptsToUninit (e.ab 0 + 4800#64) 64 ∗ ptsTo (e.ab 0 + 4768#64) .full ss ∗ _) ?_
  refine Entails.trans (sepConj_mono hsecSp (sepConj_mono hscrSp
    (sepConj_mono h4800Sp (by rw [h4768Sp]; exact Entails.rfl)))) ?_
  refine Entails.trans ?_ (wpBlockTerm_enter_from ss_l2_block_37)
  rw [List.append_assoc, ss_wpOps_append]
  dsimp only [ssB37_preOps]
  rw [(by v4_reduce_l2_block : smallSubgroupAccept_l2.blocks[37]? = some _)]
  dsimp only [List.set, List.take]
  prog_steps_block
  have hCallFrSs := e.hExtCalls (ssExt_calls_dealloc pl F kyberDecaps m ssBuf 32 pa sa)
  dsimp only [deallocV4Spec] at hCallFrSs
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := MidProg.empty)
    (xs := [ssBuf, 32#64, 1#64]) rfl hCallFrSs rfl rfl
    (F := ptsTo (e.ab 0 + 24#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int .w64 160#64)) ∗
      ptsTo (secBuf + 144#64) .full (Val.encodeLE ProofLib.V4.MemW.w128 (Val.v128 (word128OfBytesLE ss 16))) ∗
      ptsTo (secBuf + 128#64) .full (Val.encodeLE ProofLib.V4.MemW.w128 (Val.v128 (word128OfBytesLE ss 0))) ∗
      ptsToUninit (secBuf + 160#64) 32 ∗
      ptsToUninit (e.ab 0 + 32#64) 176 ∗ ptsToUninit (e.ab 0 + 208#64) 2992 ∗
      ptsToUninit (e.ab 0 + 3200#64) 144 ∗ ptsToUninit (e.ab 0 + 3344#64) 1424 ∗
      ptsToUninit (e.ab 0 + 4800#64) 16 ∗ ptsToUninit (e.ab 0 + 4816#64) 16 ∗
      ptsToUninit (e.ab 0 + 4832#64) 16 ∗ ptsToUninit (e.ab 0 + 4848#64) 16 ∗
      ptsTo (e.ab 0 + 4768#64) .full (leBytes128 (word128OfBytesLE ss 0)) ∗
      ptsTo (e.ab 0 + 4784#64) .full (leBytes128 (word128OfBytesLE ss 16)) ∗
      ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
      ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗
      ptsTo secBuf .full secPre ∗ m.Block secBuf 192 ∗ ptsTo e.sretPtr .full sretBs ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded pqxdhInfoBytes ∗
      e.paramsAndCt) ?_ ?_
  · have hssF : (ptsTo ssBuf .full (leBytes128 (word128OfBytesLE ss 0)) ∗
        ptsTo (ssBuf + 16#64) .full (leBytes128 (word128OfBytesLE ss 16))) ⊢
        |==> ptsToUninit ssBuf 32 := by
      have f1 := forget_ptsTo ssBuf (leBytes128 (word128OfBytesLE ss 0)) 16 (AtomSep.Pure.leBytes128_length _)
      have f2 := forget_ptsTo (ssBuf + 16#64) (leBytes128 (word128OfBytesLE ss 16)) 16 (AtomSep.Pure.leBytes128_length _)
      refine Entails.trans (ProofLib.Arm64.V5.bupd_pair f1 f2) (bupd_mono ?_)
      exact uninit_merge ssBuf 16 16 (by omega)
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo ssBuf .full (leBytes128 (word128OfBytesLE ss 0)) ∗
            ptsTo (ssBuf + 16#64) .full (leBytes128 (word128OfBytesLE ss 16))) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hssF) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hssNe⟩ Entails.rfl))
    sep_perm
  prog_steps_block
  have hsecApp : (ptsTo secBuf .full secPre ∗
      ptsTo (secBuf + 128#64) .full (leBytes128 (word128OfBytesLE ss 0)) ∗
      ptsTo (secBuf + 144#64) .full (leBytes128 (word128OfBytesLE ss 16))) ⊢
      ptsTo secBuf .full (secPre ++ ss) := by
    have hssJoin : (ptsTo (secBuf + 128#64) .full (leBytes128 (word128OfBytesLE ss 0)) ∗
        ptsTo (secBuf + 144#64) .full (leBytes128 (word128OfBytesLE ss 16))) ⊢
        ptsTo (secBuf + 128#64) .full ss := by
      conv_rhs =>
        rw [← leBytes128_pair_of_len32 hss32,
          ptsTo_append (addr := secBuf + 128#64) (by simp [AtomSep.Pure.leBytes128_length]),
          AtomSep.Pure.leBytes128_length, bv64_add_add]
      simp only [BitVec.reduceAdd]; exact Entails.rfl
    refine Entails.trans (sepConj_mono_right _ hssJoin) ?_
    rw [show (128#64 : BitVec 64) = BitVec.ofNat 64 secPre.length by rw [hsecPre128]]
    exact merge_sec_32 secBuf secPre ss (by omega) hss32
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.as64]
  have h_ab32_al4 : (e.ab 0 + 32#64).toNat % 4 = 0 := by
    have h16 := bv64_ab0_align16 (e.ab 0) 32 e.hab_bnd e.hab_mod16 rfl (by omega); omega
  have h_ab32_176 := e.ab0_bnd 32 176 (by omega)
  have hsecretsLen : (secPre ++ ss).length = 160 := by rw [List.length_append, hsecPre128, hss32]
  have hCallExt := e.hExtCalls (ssExt_calls_hkdfExtract pl F kyberDecaps m
    (e.ab 0 + 32#64) secBuf .full (secPre ++ ss) pa sa)
  dsimp only [hkdfExtractNoneV4Spec] at hCallExt
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 (P := MidProg.empty)
    (xs := [e.ab 0 + 32#64, 0#64, secBuf, 160#64]) rfl hCallExt rfl rfl
    (F := ptsTo (e.ab 0 + 4768#64) .full (leBytes128 0#128) ∗
      ptsTo (e.ab 0 + 4784#64) .full (leBytes128 0#128) ∗
      ptsTo (e.ab 0 + 4800#64) .full (leBytes128 0#128) ∗
      ptsTo (e.ab 0 + 4816#64) .full (leBytes128 0#128) ∗
      ptsTo (e.ab 0 + 4832#64) .full (leBytes128 0#128) ∗
      ptsTo (e.ab 0 + 4848#64) .full (leBytes128 0#128) ∗
      ptsToUninit (e.ab 0 + 3200#64) 144 ∗
      ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
      ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 160#64 ∗
      ptsToUninit (e.ab 0 + 208#64) 2992 ∗ ptsToUninit (e.ab 0 + 3344#64) 1424 ∗
      ptsToUninit (secBuf + 160#64) 32 ∗ m.Block secBuf 192 ∗ ptsTo e.sretPtr .full sretBs ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded pqxdhInfoBytes ∗
      e.paramsAndCt) ?_ ?_
  · refine Entails.trans (by
      dsimp only [ptsToU64]
      sep_perm :
      _ ⊢ (ptsTo secBuf .full secPre ∗
            ptsTo (secBuf + 128#64) .full (leBytes128 (word128OfBytesLE ss 0)) ∗
            ptsTo (secBuf + 144#64) .full (leBytes128 (word128OfBytesLE ss 16))) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hsecApp) ?_
    refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨rfl, rfl, rfl, by rw [hsecretsLen],
        h_ab32_al4, h_ab32_176, by rw [hsecretsLen]; omega, by rw [hsecretsLen]; omega⟩ Entails.rfl))
    dsimp only [ptsToU64]; sep_perm
  dsimp only [ProofLib.V4.wpOps]
  rw [show (e.ab 0 + 32#64) + 32#64 = e.ab 0 + 64#64 by rw [bv64_add_add]; rfl]
  set prk := hkdfExtractRawBytes F none (secPre ++ ss)
  have hprkLen : prk.length = 32 := hkdfExtractRawBytes_length F none (secPre ++ ss)
  have hprkEq : prk = hkdfExtract F none (secPre ++ ss) := by
    have h1 := hkdfExtractRawBytes_eq_hkdfExtract F none (by simp) (secPre ++ ss)
    rw [show prk = hkdfExtractRawBytes F none (secPre ++ ss) from rfl, h1]; rfl
  set okm := hkdfExpand F prk pqxdhInfoBytes 96
  have hokmLen : okm.length = 96 := hkdfExpand_96_length F prk pqxdhInfoBytes
  have hokmEq : okm = hkdfExpand F (hkdfExtract F none (secPre ++ ss)) pqxdhInfoBytes 96 := by
    rw [← hprkEq]
  apply ss_wpOps_padEnv 35
  · simp
  dsimp only [List.drop]
  refine Entails.trans ?_ (ss_b37_mid e sretBs hsretBs secBuf ssBuf (secPre ++ ss) prk okm pa sa
    (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
      ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 160#64 ∗
      ptsToUninit (e.ab 0 + 208#64) 2992 ∗ ptsToUninit (e.ab 0 + 3344#64) 1424 ∗
      ptsToUninit (secBuf + 160#64) 32 ∗ e.paramsAndCt)
    _ hprkLen hokmEq rfl hokmLen hsecNe hro362Bnd
    (fun bufPad bufPad2 => ss_b37_forget_frame (e.ab 0) secBuf (secPre ++ ss)
      (hmacSha256Bytes F prk [] bufPad) (hmacSha256Bytes F prk [] bufPad2) okm e.paramsAndCt hsecretsLen)
    hOkPost)
  sep_perm

end SsPhases

/-! ## 4. Main Happy-Path `AbiCallOk` Theorem -/

/-- Straight-line happy-path `AbiCallOk` for `Historical/SmallSubgroup`
`smallSubgroupAcceptAtom` (`B0 → B1..B4 → B6..B9 → B11..B39 → B45`). -/
theorem small_subgroup_accept_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (hdecapsLen : ∀ dk ct,
      dk.length = 3168 → ct.length = 1568 → (kyberDecaps dk ct).length = 32)
    (hcode : ctx ⊢ CodeAtomLoaded smallSubgroupAcceptAtom pl)
    (hnoVen : ∀ off, pl.veneerAt smallSubgroupAcceptAtom.id off = none)
    (hro362 : ctx ⊢ RODataAtomLoaded
      lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl)
    (halloc : ∀ pa sa,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hdealloc : ∀ ptr sz pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr sz pa sa m.freeStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx
      rustNoAllocShimSpec)
    (hagr : ∀ sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa,
      AbiCallOk onExit (pl.symAddr privateKeyCalculateAgreementSym) ctx
        (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr
          dqSk dqPk sk pk pa sa))
    (hdecaps : ∀ skP ctP outP dqSk dqCt sk ct,
      AbiCallOk onExit (pl.symAddr kyber1024DecapsulateSym) ctx
        (kyberDecapsTermCallSpec kyberDecaps 65536 skP ctP outP dqSk dqCt sk ct))
    (hmemcpy : ∀ dq src,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src))
    (hexp : ∀ hkdfP infoCellP infoP okmP dqH dqC dqI prk info okmLen pa sa,
      AbiCallOk onExit (pl.atomAddr hkdfExpandMultiInfoAtom.id) ctx
        (hkdfExpandMultiInfoSpec F (m.Heap pa sa) hkdfP infoCellP infoP okmP
          dqH dqC dqI prk info okmLen))
    (hext : ∀ outP saltP ikmP dqS dqI salt? ikm pa sa,
      AbiCallOk onExit (pl.atomAddr hkdfExtractAtom.id) ctx
        (hkdfExtractSpec F (m.Heap pa sa) outP saltP ikmP dqS dqI salt? ikm))
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail : Nat)
    (hhappy : SmallSubgroupHappyDom ourIdSk ourSpkKp theirIk theirEk
      kpkSec ctBs ourOpkKp) :
    AbiCallOk onExit (pl.atomAddr smallSubgroupAcceptAtom.id) ctx
      (pqxdhAcceptSpecOf true
        (smallSubgroupAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk
          kpkSec ctBs ourOpkKp)
        m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
        ourOpkKp selfSess physAvail slotsAvail
        pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed
        (4944 + pqxdhAcceptSubStack m)) := by
  rcases hhappy with ⟨hdh1f, hdh2f, hdh3f, rfl, hkpk3168, ctRest, hctEq, hct1568⟩
  have hExt := ssExt_sound m F kyberDecaps halloc hdealloc hshim hagr hdecaps hmemcpy hexp hext
  have hLower := ss_lowerSound m F kyberDecaps hcode hnoVen
  set acceptRes := smallSubgroupAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk
    kpkSec ctBs none
  refine pqxdh_v5_lift_accept_ok m (pl.atomAddr smallSubgroupAcceptAtom.id) ss_l2
    (ssExt pl F kyberDecaps m) (ssStackOf m) smallSubgroupAccept_cc
    (FrameChunksAbLayout ssHints.frameSize ssHints.chunks) true acceptRes
    sretPtr paramsPtr ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk
    kpkPub kpkSec ctBs none selfSess physAvail slotsAvail
    hExt hLower ssL2_allocas (fun _ h => ss_ab0_mod16 h) rfl rfl ?_
  intro sretBs ab hsretBs hab_bnd hab_mod16 hsretAl hsret104 hterm_imp hpa0 hsa0 retPost
  have hterm : Kyber1024DecapsTerminates kpkSec := hterm_imp rfl
  let e : SsEnv ctx m F kyberDecaps acceptRes := {
    ext := ssExt pl F kyberDecaps m
    ab := ab
    sretPtr := sretPtr
    paramsPtr := paramsPtr
    ctBoxPtr := ctBoxPtr
    dqP := dqP
    dqCt := dqCt
    ourIk := ourIk
    ourIdSk := ourIdSk
    ourSpkKp := ourSpkKp
    theirIk := theirIk
    theirEk := theirEk
    kpkPub := kpkPub
    kpkSec := kpkSec
    ctBs := ctBs
    selfSess := selfSess
    physAvail := physAvail
    slotsAvail := slotsAvail
    retPost := retPost
    hSymAddr := rfl
    hExtCalls := fun h => h
    hab_bnd := hab_bnd
    hab_mod16 := hab_mod16
    hsretAl := hsretAl
    hsret104 := hsret104
    hpa0 := hpa0
    hsa0 := hsa0
    hOkPost := fun sec pa sa hres hpa hsa => by
      dsimp only [retPost, ProofLib.Arm64.V4.Bridges.matchGprList]
      rw [← hres]
      refine Entails.trans ?_ (AtomSep.sepExists_intro _ pa)
      refine Entails.trans ?_ (AtomSep.sepExists_intro _ sa)
      exact pure_sepConj_intro_left ⟨hpa, hsa⟩ (by sep_perm) }
  have hdh1Len : e.dh1.length = 32 := (x25519Ref _ _).toList_length
  have hdh2Len : e.dh2.length = 32 := (x25519Ref _ _).toList_length
  have hdh3Len : e.dh3.length = 32 := (x25519Ref _ _).toList_length
  have heval_ok : acceptRes = .ok (pqxdhDeriveKeys F
      ((List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2 ++ e.dh3) ++ kyberDecaps kpkSec ctRest)) := by
    dsimp only [acceptRes, smallSubgroupAcceptEval, SsEnv.dh1, SsEnv.dh2, SsEnv.dh3, e]
    rw [hdh1f, hdh2f, hdh3f, hctEq]
    simp [hct1568, hkpk3168]
  -- Introduce ROData for pqxdhInfoBytes
  refine Entails.trans (sepConj_mono_left _
    (Entails.trans (intro_ro_pqxdhInfo_atom hro362)
      (by sep_cancel : (ctx ∗ ⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id).toNat + 46 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded pqxdhInfoBytes) ⊢
        (⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id).toNat + 46 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded pqxdhInfoBytes)))) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hro362Bnd => ?_
  -- Unpack RecipientParamsOwn, KemKeyPairOwn, OptKeyPairAt none, and RustBoxSliceOwn (kpkSec, ctBs)
  refine Entails.trans (by sep_perm :
    _ ⊢ RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP ourIk ourIdSk ourSpkKp theirIk theirEk
          kpkPub kpkSec none selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (by unfold RecipientParamsOwn; exact Entails.rfl)) ?_
  refine sepExists_elim_left fun pad6 => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hpar304, hpad6⟩ => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ IdentityKeyPairAt paramsPtr dqP ourIk ourIdSk ∗
        KeyPairAt (paramsPtr + 64#64) dqP ourSpkKp ∗
        IdentityKeyAt (paramsPtr + 128#64) dqP theirIk ∗
        KemKeyPairOwn m.Block (paramsPtr + 192#64) dqP kpkPub kpkSec ∗
        OptKeyPairAt (paramsPtr + 232#64) dqP none ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗ _) ?_
  refine Entails.trans (sepConj_mono (by unfold IdentityKeyPairAt IdentityKeyAt; exact Entails.rfl)
    (sepConj_mono (by unfold KeyPairAt; exact Entails.rfl)
      (sepConj_mono (by unfold IdentityKeyAt; exact Entails.rfl)
        (sepConj_mono (by unfold KemKeyPairOwn; exact Entails.rfl)
          (sepConj_mono_left _ (by unfold OptKeyPairAt; dsimp only; exact Entails.rfl)))))) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜(paramsPtr + 192#64).toNat + 32 ≤ 2 ^ 64 ∧ kpkPub.length = 1568 ∧ kpkSec.length = 3168⌝ ∗
        ⌜paramsPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗ ⌜(paramsPtr + 64#64).toNat + 64 ≤ 2 ^ 64⌝ ∗
        (∃ₛ opkPad, ⌜(paramsPtr + 232#64).toNat + 65 ≤ 2 ^ 64 ∧ opkPad.length = 64⌝ ∗
          ptsToU8 (paramsPtr + 232#64) dqP 0#8 ∗ ptsTo ((paramsPtr + 232#64) + 1#64) dqP opkPad) ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hkp32, hek1568, _⟩ => ?_
  refine pure_sepConj_elim_left fun _ => ?_
  refine pure_sepConj_elim_left fun _ => ?_
  refine sepExists_elim_left fun opkPad => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hopk65, hopkPad⟩ => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ RustBoxSliceOwn m.Block ((paramsPtr + 192#64) + 16#64) dqP kpkSec ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗ _) ?_
  refine Entails.trans (sepConj_mono (by unfold RustBoxSliceOwn; exact Entails.rfl)
    (sepConj_mono_left _ (by unfold RustBoxSliceOwn; exact Entails.rfl))) ?_
  refine sepExists_elim_left fun kpkSecBuf => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hkSecBox16, hkSecLt, hkSecNe, hkSecBnd⟩ => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (∃ₛ ctBuf, ⌜ctBoxPtr.toNat + 16 ≤ 2 ^ 64 ∧ ctBs.length < 2 ^ 63 ∧
          ctBuf ≠ 0#64 ∧ ctBuf.toNat + ctBs.length ≤ 2 ^ 64⌝ ∗
          ptsToU64 ctBoxPtr dqCt ctBuf ∗
          ptsToU64 (ctBoxPtr + 8#64) dqCt (BitVec.ofNat 64 ctBs.length) ∗
          (if ctBs.length = 0 then emp
           else ptsTo ctBuf dqCt ctBs ∗ (if dqCt = .full then m.Block ctBuf ctBs.length else emp))) ∗ _) ?_
  refine sepExists_elim_left fun ctBuf => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hctBox16, hctLt, hctNe, hctBnd⟩ => ?_
  have hctLen : ctBs.length = 1569 := by rw [hctEq, List.length_cons, hct1568]
  have hctRestBufBnd : (ctBuf + 1#64).toNat + 1568 ≤ 2 ^ 64 :=
    bv64_add1_bnd ctBuf 1569 (by omega) (by rw [hctLen] at hctBnd; exact hctBnd)
  simp only [hkpk3168, hctLen, show (3168 : Nat) ≠ 0 by omega, show (1569 : Nat) ≠ 0 by omega,
    ite_false, bv64_add_add, BitVec.reduceAdd] at hkSecBox16 hkSecNe hkSecBnd hctBnd ⊢
  rw [hctEq]
  -- Chain B0..B6 → B6..B11 → B11..B35 → B35..B37 → B37..B45
  change _ ⊢ (e.mc).wpBlk 0 [Val.int .w64 e.sretPtr, Val.int .w64 e.paramsPtr]
  refine Entails.trans (by sep_perm) (ss_b0_to_b6 e sretBs
    (PublicKeyAt paramsPtr dqP ourIk.publicKey ∗
      PrivateKeyAt (paramsPtr + 32#64) dqP ourIdSk ∗
      PublicKeyAt (paramsPtr + 64#64) dqP ourSpkKp.publicKey ∗
      PublicKeyAt (paramsPtr + 160#64) dqP theirEk ∗
      RustBoxSliceOwn m.Block (paramsPtr + 192#64) dqP kpkPub ∗
      ptsToU64 (paramsPtr + 208#64) dqP kpkSecBuf ∗
      ptsToU64 (paramsPtr + 216#64) dqP 3168#64 ∗
      ptsTo kpkSecBuf dqP kpkSec ∗
      (if dqP = .full then m.Block kpkSecBuf 3168 else emp) ∗
      ptsToU64 (paramsPtr + 224#64) dqP ctBoxPtr ∗
      ptsToU8 (paramsPtr + 232#64) dqP 0#8 ∗
      ptsTo (paramsPtr + 233#64) dqP opkPad ∗
      ptsToU8 (paramsPtr + 297#64) dqP (if selfSess then 1#8 else 0#8) ∗
      ptsTo (paramsPtr + 298#64) dqP pad6 ∗
      ptsToU64 ctBoxPtr dqCt ctBuf ∗
      ptsToU64 (ctBoxPtr + 8#64) dqCt 1569#64 ∗
      ptsTo ctBuf dqCt (8#8 :: ctRest) ∗
      (if dqCt = .full then m.Block ctBuf 1569 else emp) ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded pqxdhInfoBytes)
    hdh1f fun secBuf hsecNe hsecBnd => ?_)
  refine Entails.trans (bupd_mono ?_)
    (ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (A := arm64V4Arch) (P := MidProg.empty)
      (ext := e.ext) (cfg := { tlsBase := 0#64 }) (fn := ss_l2) (ab := e.ab)
      (post := (e.mc).post) (tailPost := (e.mc).tailPost) (onExit := fun o _ => onExit o)
      (fuel := 4) (blkId := 6) ss_b6_absorbs_bupd)
  have hpa2_32 : mallocPhysCost 32 ≤ physAvail - mallocPhysCost 192 - mallocPhysCost 32 := by
    unfold pqxdhAcceptPhysNeed at hpa0; omega
  have hsa2_32 : mallocSlotsCost 32 ≤ slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 := by
    unfold pqxdhAcceptSlotsNeed at hsa0; omega
  refine Entails.trans (by sep_perm) (ss_b6_to_b11 e secBuf
    (physAvail - mallocPhysCost 192 - mallocPhysCost 32)
    (slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32)
    (m.Block secBuf 192 ∗ ptsTo sretPtr .full sretBs ∗
      PublicKeyAt paramsPtr dqP ourIk.publicKey ∗
      PublicKeyAt (paramsPtr + 64#64) dqP ourSpkKp.publicKey ∗
      PrivateKeyAt (paramsPtr + 96#64) dqP ourSpkKp.privateKey ∗
      PublicKeyAt (paramsPtr + 128#64) dqP theirIk.publicKey ∗
      RustBoxSliceOwn m.Block (paramsPtr + 192#64) dqP kpkPub ∗
      ptsToU64 (paramsPtr + 208#64) dqP kpkSecBuf ∗
      ptsToU64 (paramsPtr + 216#64) dqP 3168#64 ∗
      ptsTo kpkSecBuf dqP kpkSec ∗
      (if dqP = .full then m.Block kpkSecBuf 3168 else emp) ∗
      ptsToU64 (paramsPtr + 224#64) dqP ctBoxPtr ∗
      ptsToU8 (paramsPtr + 232#64) dqP 0#8 ∗
      ptsTo (paramsPtr + 233#64) dqP opkPad ∗
      ptsToU8 (paramsPtr + 297#64) dqP (if selfSess then 1#8 else 0#8) ∗
      ptsTo (paramsPtr + 298#64) dqP pad6 ∗
      ptsToU64 ctBoxPtr dqCt ctBuf ∗
      ptsToU64 (ctBoxPtr + 8#64) dqCt 1569#64 ∗
      ptsTo ctBuf dqCt (8#8 :: ctRest) ∗
      (if dqCt = .full then m.Block ctBuf 1569 else emp) ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded pqxdhInfoBytes)
    hsecBnd hpa2_32 hsa2_32 hdh2f ?_)
  refine Entails.trans (bupd_mono ?_)
    (ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (A := arm64V4Arch) (P := MidProg.empty)
      (ext := e.ext) (cfg := { tlsBase := 0#64 }) (fn := ss_l2) (ab := e.ab)
      (post := (e.mc).post) (tailPost := (e.mc).tailPost) (onExit := fun o _ => onExit o)
      (fuel := 4) (blkId := 11) ss_b11_absorbs_bupd)
  have hpa3_32 : mallocPhysCost 32 ≤
      physAvail - mallocPhysCost 192 - mallocPhysCost 32 - mallocPhysCost 32 := by
    unfold pqxdhAcceptPhysNeed at hpa0; omega
  have hsa3_32 : mallocSlotsCost 32 ≤
      slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 - mallocSlotsCost 32 := by
    unfold pqxdhAcceptSlotsNeed at hsa0; omega
  refine Entails.trans (by sep_perm) (ss_b11_to_b35 e secBuf kpkSecBuf ctBuf ctRest opkPad
    (physAvail - mallocPhysCost 192 - mallocPhysCost 32 - mallocPhysCost 32)
    (slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 - mallocSlotsCost 32)
    (m.Block secBuf 192 ∗ ptsTo sretPtr .full sretBs ∗
      PublicKeyAt paramsPtr dqP ourIk.publicKey ∗
      PrivateKeyAt (paramsPtr + 32#64) dqP ourIdSk ∗
      PublicKeyAt (paramsPtr + 64#64) dqP ourSpkKp.publicKey ∗
      PublicKeyAt (paramsPtr + 128#64) dqP theirIk.publicKey ∗
      RustBoxSliceOwn m.Block (paramsPtr + 192#64) dqP kpkPub ∗
      ptsToU64 (paramsPtr + 208#64) dqP kpkSecBuf ∗
      ptsTo kpkSecBuf dqP kpkSec ∗
      (if dqP = .full then m.Block kpkSecBuf 3168 else emp) ∗
      ptsToU8 (paramsPtr + 297#64) dqP (if selfSess then 1#8 else 0#8) ∗
      ptsTo (paramsPtr + 298#64) dqP pad6 ∗
      (if dqCt = .full then m.Block ctBuf 1569 else emp) ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded pqxdhInfoBytes)
    hsecBnd hpa3_32 hsa3_32 hdh3f hct1568 ?_)
  have hpa4_32 : mallocPhysCost 32 ≤
      physAvail - mallocPhysCost 192 - mallocPhysCost 32 - mallocPhysCost 32 - mallocPhysCost 32 := by
    unfold pqxdhAcceptPhysNeed at hpa0; omega
  have hsa4_32 : mallocSlotsCost 32 ≤
      slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 - mallocSlotsCost 32 - mallocSlotsCost 32 := by
    unfold pqxdhAcceptSlotsNeed at hsa0; omega
  have hctSplit0 : ptsTo ctBuf dqCt (8#8 :: ctRest) =
      (ptsToU8 ctBuf dqCt 8#8 ∗ ptsTo (ctBuf + 1#64) dqCt ctRest) :=
    ptsTo_cons_eq (by rw [hct1568]; omega)
  rw [hctSplit0]
  refine Entails.trans (by sep_perm) (ss_b35_to_b37 e hdecapsLen secBuf kpkSecBuf ctBuf ctRest
    (physAvail - mallocPhysCost 192 - mallocPhysCost 32 - mallocPhysCost 32 - mallocPhysCost 32)
    (slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 - mallocSlotsCost 32 - mallocSlotsCost 32)
    (ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2 ++ e.dh3) ∗
      ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192 ∗ ptsTo sretPtr .full sretBs ∗
      PublicKeyAt paramsPtr dqP ourIk.publicKey ∗
      PrivateKeyAt (paramsPtr + 32#64) dqP ourIdSk ∗
      PublicKeyAt (paramsPtr + 64#64) dqP ourSpkKp.publicKey ∗
      PrivateKeyAt (paramsPtr + 96#64) dqP ourSpkKp.privateKey ∗
      PublicKeyAt (paramsPtr + 128#64) dqP theirIk.publicKey ∗
      PublicKeyAt (paramsPtr + 160#64) dqP theirEk ∗
      RustBoxSliceOwn m.Block (paramsPtr + 192#64) dqP kpkPub ∗
      ptsToU64 (paramsPtr + 216#64) dqP 3168#64 ∗
      (if dqP = .full then m.Block kpkSecBuf 3168 else emp) ∗
      ptsToU64 (paramsPtr + 224#64) dqP ctBoxPtr ∗
      ptsToU8 (paramsPtr + 232#64) dqP 0#8 ∗
      ptsTo (paramsPtr + 233#64) dqP opkPad ∗
      ptsToU8 (paramsPtr + 297#64) dqP (if selfSess then 1#8 else 0#8) ∗
      ptsTo (paramsPtr + 298#64) dqP pad6 ∗
      ptsToU64 ctBoxPtr dqCt ctBuf ∗
      ptsToU64 (ctBoxPtr + 8#64) dqCt 1569#64 ∗
      ptsToU8 ctBuf dqCt 8#8 ∗
      (if dqCt = .full then m.Block ctBuf 1569 else emp) ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded pqxdhInfoBytes)
    hpa4_32 hsa4_32 hkpk3168 hct1568 hkSecBnd hctRestBufBnd hterm fun ssBuf hssNe _ => ?_)
  -- Repack e.paramsAndCt before entering B37
  have hrepackAll :
      (PublicKeyAt paramsPtr dqP ourIk.publicKey ∗
        PrivateKeyAt (paramsPtr + 32#64) dqP ourIdSk ∗
        PublicKeyAt (paramsPtr + 64#64) dqP ourSpkKp.publicKey ∗
        PrivateKeyAt (paramsPtr + 96#64) dqP ourSpkKp.privateKey ∗
        PublicKeyAt (paramsPtr + 128#64) dqP theirIk.publicKey ∗
        PublicKeyAt (paramsPtr + 160#64) dqP theirEk ∗
        RustBoxSliceOwn m.Block (paramsPtr + 192#64) dqP kpkPub ∗
        ptsToU64 (paramsPtr + 208#64) dqP kpkSecBuf ∗
        ptsToU64 (paramsPtr + 216#64) dqP 3168#64 ∗
        ptsTo kpkSecBuf dqP kpkSec ∗
        (if dqP = .full then m.Block kpkSecBuf 3168 else emp) ∗
        ptsToU64 (paramsPtr + 224#64) dqP ctBoxPtr ∗
        ptsToU8 (paramsPtr + 232#64) dqP 0#8 ∗
        ptsTo (paramsPtr + 233#64) dqP opkPad ∗
        ptsToU8 (paramsPtr + 297#64) dqP (if selfSess then 1#8 else 0#8) ∗
        ptsTo (paramsPtr + 298#64) dqP pad6 ∗
        ptsToU64 ctBoxPtr dqCt ctBuf ∗
        ptsToU64 (ctBoxPtr + 8#64) dqCt 1569#64 ∗
        ptsToU8 ctBuf dqCt 8#8 ∗ ptsTo (ctBuf + 1#64) dqCt ctRest ∗
        (if dqCt = .full then m.Block ctBuf 1569 else emp)) ⊢
      e.paramsAndCt := by
    have hboxSec := pqxdh_repack_box m.Block (paramsPtr + 208#64) kpkSecBuf dqP kpkSec
      hkSecBox16 (by omega) hkSecNe (by omega) (by omega)
    simp only [bv64_add_add, BitVec.reduceAdd, hkpk3168] at hboxSec
    have hkem := pqxdh_repack_kem m.Block (paramsPtr + 192#64) dqP kpkPub kpkSec hkp32 hek1568 hkpk3168
    simp only [bv64_add_add, BitVec.reduceAdd] at hkem
    have hboxCt : (ptsToU64 ctBoxPtr dqCt ctBuf ∗ ptsToU64 (ctBoxPtr + 8#64) dqCt 1569#64 ∗
        ptsToU8 ctBuf dqCt 8#8 ∗ ptsTo (ctBuf + 1#64) dqCt ctRest ∗
        (if dqCt = .full then m.Block ctBuf 1569 else emp)) ⊢
        RustBoxSliceOwn m.Block ctBoxPtr dqCt (8#8 :: ctRest) := by
      refine Entails.trans (by rw [hctSplit0]; sep_perm :
        _ ⊢ ptsToU64 ctBoxPtr dqCt ctBuf ∗ ptsToU64 (ctBoxPtr + 8#64) dqCt 1569#64 ∗
            ptsTo ctBuf dqCt (8#8 :: ctRest) ∗ (if dqCt = .full then m.Block ctBuf 1569 else emp)) ?_
      simpa only [List.length_cons, hct1568] using
        pqxdh_repack_box m.Block ctBoxPtr ctBuf dqCt (8#8 :: ctRest)
          hctBox16 (by simp [hct1568]) hctNe (by simp [hct1568]; omega) (by simp)
    have hidKp : (PublicKeyAt paramsPtr dqP ourIk.publicKey ∗
        PrivateKeyAt (paramsPtr + 32#64) dqP ourIdSk) ⊢
        IdentityKeyPairAt paramsPtr dqP ourIk ourIdSk := by
      unfold IdentityKeyPairAt IdentityKeyAt; exact pure_sepConj_intro_left (by omega) Entails.rfl
    have hspkKp : (PublicKeyAt (paramsPtr + 64#64) dqP ourSpkKp.publicKey ∗
        PrivateKeyAt (paramsPtr + 96#64) dqP ourSpkKp.privateKey) ⊢
        KeyPairAt (paramsPtr + 64#64) dqP ourSpkKp := by
      unfold KeyPairAt
      have h64 : (paramsPtr + 64#64).toNat + 64 ≤ 2 ^ 64 := by bv_omega
      rw [show (paramsPtr + 64#64) + 32#64 = paramsPtr + 96#64 by rw [bv64_add_add]; rfl]
      exact pure_sepConj_intro_left h64 Entails.rfl
    have hopt : (ptsToU8 (paramsPtr + 232#64) dqP 0#8 ∗ ptsTo (paramsPtr + 233#64) dqP opkPad) ⊢
        OptKeyPairAt (paramsPtr + 232#64) dqP none := by
      unfold OptKeyPairAt
      refine Entails.trans ?_ (AtomSep.sepExists_intro _ opkPad)
      rw [show (paramsPtr + 232#64) + 1#64 = paramsPtr + 233#64 by rw [bv64_add_add]; rfl]
      exact pure_sepConj_intro_left ⟨hopk65, hopkPad⟩ Entails.rfl
    have houter := pqxdh_repack_params_outer m.Block paramsPtr ctBoxPtr dqP ourIk ourIdSk ourSpkKp
      theirIk theirEk kpkPub kpkSec pad6 none selfSess hpar304 hpad6
    dsimp only [SsEnv.paramsAndCt, e]
    rw [hctEq]
    refine Entails.trans (by sep_perm :
      _ ⊢ (PublicKeyAt paramsPtr dqP ourIk.publicKey ∗ PrivateKeyAt (paramsPtr + 32#64) dqP ourIdSk) ∗
          (PublicKeyAt (paramsPtr + 64#64) dqP ourSpkKp.publicKey ∗
            PrivateKeyAt (paramsPtr + 96#64) dqP ourSpkKp.privateKey) ∗
          PublicKeyAt (paramsPtr + 128#64) dqP theirIk.publicKey ∗
          PublicKeyAt (paramsPtr + 160#64) dqP theirEk ∗
          (RustBoxSliceOwn m.Block (paramsPtr + 192#64) dqP kpkPub ∗
            (ptsToU64 (paramsPtr + 208#64) dqP kpkSecBuf ∗ ptsToU64 (paramsPtr + 216#64) dqP 3168#64 ∗
              ptsTo kpkSecBuf dqP kpkSec ∗ (if dqP = .full then m.Block kpkSecBuf 3168 else emp))) ∗
          ptsToU64 (paramsPtr + 224#64) dqP ctBoxPtr ∗
          (ptsToU8 (paramsPtr + 232#64) dqP 0#8 ∗ ptsTo (paramsPtr + 233#64) dqP opkPad) ∗
          ptsToU8 (paramsPtr + 297#64) dqP (if selfSess then 1#8 else 0#8) ∗
          ptsTo (paramsPtr + 298#64) dqP pad6 ∗
          (ptsToU64 ctBoxPtr dqCt ctBuf ∗ ptsToU64 (ctBoxPtr + 8#64) dqCt 1569#64 ∗
            ptsToU8 ctBuf dqCt 8#8 ∗ ptsTo (ctBuf + 1#64) dqCt ctRest ∗
            (if dqCt = .full then m.Block ctBuf 1569 else emp))) ?_
    refine Entails.trans (sepConj_mono hidKp (sepConj_mono hspkKp (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono (Entails.trans (sepConj_mono_right _ hboxSec) hkem)
        (sepConj_mono_right _ (sepConj_mono hopt (sepConj_mono_right _
          (sepConj_mono_right _ hboxCt))))))))) ?_
    dsimp only [IdentityKeyAt] at houter
    refine Entails.trans (by sep_perm) (sepConj_mono_left _ houter)
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full 192#64 ∗
          ptsToU64 (e.ab 0 + 16#64) .full secBuf ∗ ptsToU64 (e.ab 0 + 24#64) .full 128#64 ∗
          ptsToUninit (e.ab 0 + 32#64) 4736 ∗
          ptsTo (e.ab 0 + 4768#64) .full (kyberDecaps kpkSec ctRest) ∗
          ptsToUninit (e.ab 0 + 4800#64) 64 ∗
          ptsTo ssBuf .full (leBytes128 (word128OfBytesLE (kyberDecaps kpkSec ctRest) 0)) ∗
          ptsTo (ssBuf + 16#64) .full (leBytes128 (word128OfBytesLE (kyberDecaps kpkSec ctRest) 16)) ∗
          m.Block ssBuf 32 ∗
          ptsTo secBuf .full (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2 ++ e.dh3) ∗
          ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192 ∗
          ptsTo sretPtr .full sretBs ∗
          m.Heap (physAvail - mallocPhysCost 192 - mallocPhysCost 32 - mallocPhysCost 32 - mallocPhysCost 32 - mallocPhysCost 32)
            (slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 - mallocSlotsCost 32 - mallocSlotsCost 32 - mallocSlotsCost 32) ∗
          ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) .discarded pqxdhInfoBytes) ∗
        (PublicKeyAt paramsPtr dqP ourIk.publicKey ∗
          PrivateKeyAt (paramsPtr + 32#64) dqP ourIdSk ∗
          PublicKeyAt (paramsPtr + 64#64) dqP ourSpkKp.publicKey ∗
          PrivateKeyAt (paramsPtr + 96#64) dqP ourSpkKp.privateKey ∗
          PublicKeyAt (paramsPtr + 128#64) dqP theirIk.publicKey ∗
          PublicKeyAt (paramsPtr + 160#64) dqP theirEk ∗
          RustBoxSliceOwn m.Block (paramsPtr + 192#64) dqP kpkPub ∗
          ptsToU64 (paramsPtr + 208#64) dqP kpkSecBuf ∗
          ptsToU64 (paramsPtr + 216#64) dqP 3168#64 ∗
          ptsTo kpkSecBuf dqP kpkSec ∗
          (if dqP = .full then m.Block kpkSecBuf 3168 else emp) ∗
          ptsToU64 (paramsPtr + 224#64) dqP ctBoxPtr ∗
          ptsToU8 (paramsPtr + 232#64) dqP 0#8 ∗
          ptsTo (paramsPtr + 233#64) dqP opkPad ∗
          ptsToU8 (paramsPtr + 297#64) dqP (if selfSess then 1#8 else 0#8) ∗
          ptsTo (paramsPtr + 298#64) dqP pad6 ∗
          ptsToU64 ctBoxPtr dqCt ctBuf ∗
          ptsToU64 (ctBoxPtr + 8#64) dqCt 1569#64 ∗
          ptsToU8 ctBuf dqCt 8#8 ∗ ptsTo (ctBuf + 1#64) dqCt ctRest ∗
          (if dqCt = .full then m.Block ctBuf 1569 else emp)))
    (Entails.trans (sepConj_mono_right _ hrepackAll) ?_)
  refine Entails.trans (by sep_perm) (ss_b37_to_ret e sretBs hsretBs secBuf ssBuf
    (List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2 ++ e.dh3) (kyberDecaps kpkSec ctRest)
    (physAvail - mallocPhysCost 192 - mallocPhysCost 32 - mallocPhysCost 32 - mallocPhysCost 32 - mallocPhysCost 32)
    (slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 - mallocSlotsCost 32 - mallocSlotsCost 32 - mallocSlotsCost 32)
    (by simp [hdh1Len, hdh2Len, hdh3Len]) (hdecapsLen kpkSec ctRest hkpk3168 hct1568)
    hsecNe hsecBnd hssNe hro362Bnd
    (Entails.trans (by dsimp only [SsEnv.paramsAndCt, e]; sep_perm)
      (e.hOkPost ((List.replicate 32 0xff#8 ++ e.dh1 ++ e.dh2 ++ e.dh3) ++ kyberDecaps kpkSec ctRest)
        (physAvail - mallocPhysCost 192 - mallocPhysCost 32 - mallocPhysCost 32 - mallocPhysCost 32 - mallocPhysCost 32)
        (slotsAvail - mallocSlotsCost 192 - mallocSlotsCost 32 - mallocSlotsCost 32 - mallocSlotsCost 32 - mallocSlotsCost 32)
        heval_ok
        (by dsimp only [e]; unfold pqxdhAcceptPhysNeed at hpa0 ⊢; omega)
        (by dsimp only [e]; unfold pqxdhAcceptSlotsNeed at hsa0 ⊢; omega))))

end BugInjection.Proofs.Computational.Tier1a.SmallSubgroupAccept
