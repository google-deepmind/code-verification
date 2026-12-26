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
public import LibsignalBinary.Proofs.Protocol.AllocGrow
public import LibsignalBinary.Proofs.Protocol.CoreCurve
public import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a
public import LibsignalBinary.Proofs.Protocol.Pqxdh2
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a
public import GeneratedLean.ProtocolAtoms
public import BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant
public import BugInjection.Proofs.Computational.Tier1a.MutantAtoms
import ProofLib.Arm64.V5
import GeneratedLean.VDec.BugV5Bug02AcceptDecomp
import GeneratedLean.VDec.ProtoV5PqxdhAcceptDecomp
import BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail
import BugInjection.Proofs.Computational.Tier1a.V5Patch

/-!
# ProofLib V5 Proof for `Natural/Bug02` `<Pqxdh as Handshake>::accept`

Proves `bug02_accept_ok` over the canonical mutant `CodeAtom`
`bug02AcceptAtom` (`MutantAtoms`), which omits the 32-byte `0xFF` domain
separation prefix (`secCap = 160`, `secPre = dh1 ++ dh2 ++ dh3`).

Steps `B0..B5` directly in ProofLib V5 against `bug02L2Fixed` (a single-call
`cc 7` refinement of `BugV5Bug02AcceptDecomp.bug02Accept_l1` passing all 4
live registers `[x0, x1, x3, x4]` to `hkdfExtract`), then transfers `B9..ret`
from `PqxdhAcceptTail` (`pqxdh_v5_b9_to_b14`, `pqxdh_v5_b14_to_b28`,
`pqxdh_v5_b37_to_ret`) via a block-level simulation over `wpBlockTerm_ind`.
-/

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.Bug02Accept

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac Entails SepPersistent SepProp bupd_frame_l bupd_frame_r bupd_intro
  bupd_mono bupd_sepConj emp emp_sepConj ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  pure_sepConj_elim_left sepConj_assoc sepConj_comm sepConj_emp sepConj_mono
  sepExists_intro sepForall_elim sepForall_intro sepImp_elim sepImp_intro
)
open AtomSep.ABI.V2 (
  AtomVeneersLoaded CallSig FnSpecAt atomVeneersLoaded_of_noVeneers fnSpecAt_of_abiCallOk
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair PrivateKey PublicKey ShaCompress
  SignalProtocolError
)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.RFC7748 (x25519Ref)
open GeneratedLean.VDec.BugV5Bug02AcceptDecomp (
  bug02Accept_cc bug02Accept_ccTable bug02Accept_hints bug02Accept_l1
  bug02Accept_no_tpidr
)
open GeneratedLean.VDec.ProtoV5PqxdhAcceptDecomp (
  pqxdhAccept_ccTable pqxdhAccept_l2
)
open LibsignalBinary.Generated.Protocol (
  cst16_off4d0Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  vecAppendElementsAtom vecAppendElementsSpec
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurveAgreementResultOwn privateKeyCalculateAgreementSpec
  privateKeyCalculateAgreementSym
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  HkdfSaltMem HkdfSaltRegs hkdfExtractAtom hkdfExtractRawBytes hkdfExtractSpec
)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (HmacSha256Own)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt IdentityKeyPairAt KeyPairAt PrivateKeyAt PublicKeyAt RustBoxSliceOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  hkdfExpandMultiInfoAtom hkdfExpandMultiInfoSpec kyberDecapsTermCallSpec
  publicKeyIsCanonicalPure publicKeyIsCanonicalSpec
)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.Placement (kyber1024DecapsulateSym)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  RecipientParamsOwn pqxdhDeriveKeys pqxdhInfoBytes publicKeyIsCanonicalSym
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (PqxdhAcceptResultOwn)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
open BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant (
  pqxdhAcceptSpecOf
)
open BugInjection.Proofs.Computational.Tier1a.MutantAtoms (bug02AcceptAtom)
open BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail (
  PqxdhV5MutEnv bv64_add_add bv64_and1_of_trunc32 calcAgrV4Spec deallocV4Spec
  decapsTermV4Spec forget_b0_stack forget_dh_sret24 forget_ptsTo hkdfExpandV4Spec
  hkdfExtractV4Spec intro_ro_pqxdhInfo_atom isCanonV4Spec memcpyV4Spec
  noAllocShimV4Spec pqxdhMutExt pqxdhMutExt_sound pqxdhMutStackOf
  pqxdhMutSymAddr pqxdh_repack_params_outer pqxdh_v5_b14_to_b28
  pqxdh_v5_b37_to_ret pqxdh_v5_b9_to_b14 pqxdh_v5_lift_accept_ok rdlAllocV4Spec
  sepExists_elim_left uninit_merge uninit_split vecAppendV4Spec
  wpBlockTerm_enter_from
)
open BugInjection.Proofs.Computational.Tier1a.V5Patch (
  abiLowerSoundTermNoTpidrWith_raiseFn v4TermSuccs
)
open ProofLib.Arm64.V4 (
  Arm64AbiLowerSoundTermNoTpidrWith Arm64EnvCtx Arm64Loc FrameChunksAbLayout
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith arm64V4Arch callConvToCallSig?
  checkArm64Atom
)
open ProofLib.Arm64.V4.Bridges (matchGprList mkV4GprSpec)
open ProofLib.Arm64.V5 (Arm64ExtSound machEnvCtx)
open ProofLib.Core.V5 (
  MidProg progArch wpBlockTerm_bupd_of_absorbs_false
)
open ProofLib.V4 (
  AllocaId BlockId CallConv CallConvId CallConvTable Op SymId Term V4Block
  V4CallSpec V4Fn Val envGet envGetList wpBlockStep wpBlockTerm wpBlockTerm_ind
  wpBlockTerm_unfold wpFnTerm wpOp wpOp_mono wpOps wpTerm
)
open ProofLib.V4.L2 (raiseFn)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rustAllocSym rustDeallocSym rustNoAllocShimSpec
  rustNoAllocShimSym
)

/-! ## 1. Pure Evaluator & Happy-Path Domain -/

/-- Pure `Natural/Bug02` `accept` evaluator (omits the 32-byte `0xFF` prefix). -/
@[expose] public def bug02AcceptEval (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) :
    Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)) :=
  if !publicKeyIsCanonicalPure theirEk then
    .error (.invalidMessage .preKey .decryptionFailed)
  else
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
            | none => some (dh1 ++ dh2 ++ dh3)
            | some opk =>
              let dh4 := (x25519Ref opk.privateKey.bytes theirEk.bytes).toList
              if dh4 == List.replicate 32 0#8 then none
              else some (dh1 ++ dh2 ++ dh3 ++ dh4)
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

/-- Happy-path domain for `bug02_accept_ok` (`theirEk` canonical, `opk = none`,
non-zero `DH1..DH3`, valid 1569B Kyber ciphertext and 3168B secret key). -/
@[expose] public def Bug02HappyDom (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) : Prop :=
  publicKeyIsCanonicalPure theirEk = true ∧
  ((x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ==
      List.replicate 32 0#8) = false ∧
  ((x25519Ref ourIdSk.bytes theirEk.bytes).toList ==
      List.replicate 32 0#8) = false ∧
  ((x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList ==
      List.replicate 32 0#8) = false ∧
  ourOpkKp = none ∧
  kpkSec.length = 3168 ∧
  ∃ ctRest : List (BitVec 8), ctBs = 8#8 :: ctRest ∧ ctRest.length = 1568

/-! ## 2. Patched V5 IR (`cc 7` 4-Arg `hkdfExtract`) & `Arm64EnvCtx` -/

private def bug02Cc7Fixed : CallConv Arm64Loc where
  argLocs := [.x 0, .x 1, .x 3, .x 4]
  retLocs := []
  preservedLocs := bug02Accept_cc.preservedLocs
  argTys := [.int .w64, .int .w64, .int .w64, .int .w64]
  retTys := []
  stackAlign := 16
  callerReturnSlot := false

private def bug02CcTableFixed : CallConvTable Arm64Loc :=
  ⟨fun c => if c == 7 then some bug02Cc7Fixed else bug02Accept_ccTable.lookup c⟩

private def bug02B43Fixed : V4Block :=
  match bug02Accept_l1.blocks[43]? with
  | some blk => { blk with ops := blk.ops.set 43 (.call 10 7 [19, 14, 12, 17]) }
  | none => { params := [], ops := [], term := .unreachable }

private def bug02L1Fixed : V4Fn :=
  { bug02Accept_l1 with blocks := bug02Accept_l1.blocks.set 43 bug02B43Fixed }

private def bug02L2Fixed : V4Fn :=
  raiseFn .erased bug02L1Fixed {}

private def bug02SymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 10 => pl.atomAddr hkdfExtractAtom.id
  | 11 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id
  | 12 => pl.atomAddr hkdfExpandMultiInfoAtom.id
  | 13 => pqxdhMutSymAddr pl 10
  | 14 => pqxdhMutSymAddr pl 11
  | 15 => pqxdhMutSymAddr pl 12
  | s => pqxdhMutSymAddr pl s

/-- 4-argument (`[x0, x1, x3, x4]`, 0-return) V4 call spec for `hkdfExtract` with `salt? = none`
(leaving dead `x2` unconstrained, matching `bug02Cc7Fixed`). -/
private def hkdfExtractNoneV4Spec (ccId : CallConvId) (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (outPtr ikmPtr : BitVec 64)
    (dqIkm : Dfrac) (ikm : List (BitVec 8)) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 4 0
    (fun xs => match xs with
      | [x0, x1, x3, x4] =>
        ⌜x0 = outPtr ∧ x1 = 0#64 ∧ x3 = ikmPtr ∧ x4 = BitVec.ofNat 64 ikm.length ∧
          outPtr.toNat % 4 = 0 ∧ outPtr.toNat + 176 ≤ 2 ^ 64 ∧
          ikmPtr.toNat + ikm.length ≤ 2 ^ 64 ∧ ikm.length < 2 ^ 59⌝ ∗
        ptsToUninit outPtr 176 ∗ ptsTo ikmPtr dqIkm ikm ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ =>
      let prk := hkdfExtractRawBytes F none ikm
      ptsTo outPtr .full prk ∗ HmacSha256Own F (outPtr + 32#64) prk [] ∗
      ptsTo ikmPtr dqIkm ikm ∗ heap pa sa)

private def bug02Ext {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) : Arm64EnvCtx :=
  let e0 : Arm64EnvCtx := Arm64EnvCtx.empty (bug02SymAddr pl) bug02CcTableFixed
  let e1 := e0.withCallFam 0 1 (fun (p : BitVec 64 × Dfrac × PublicKey) =>
    isCanonV4Spec 1 p.1 p.2.1 p.2.2)
  let e2 := e1.withCall 1 2 (noAllocShimV4Spec 2)
  let e3 := e2.withCallFam 2 3 (fun (p : Nat × Nat) =>
    rdlAllocV4Spec 3 m.Heap m.Block p.1 p.2)
  let e4 := e3.withCallFam 3 4
    (fun (p : BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × PrivateKey × PublicKey × Nat × Nat) =>
      calcAgrV4Spec 4 m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2)
  let e5 := e4.withCallFam 4 5 (fun (p : Dfrac × List (BitVec 8) × Nat) =>
    memcpyV4Spec 5 p.1 p.2.1 p.2.2)
  let e6 := e5.withCallFam 5 6 (fun (p : BitVec 64 × Nat × Nat × Nat) =>
    deallocV4Spec 6 m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2)
  let e7 := e6.withCallFam 8 5
    (fun (p : BitVec 64 × BitVec 64 × Dfrac × Nat × List (BitVec 8) × List (BitVec 8) × Nat × Nat) =>
      vecAppendV4Spec 5 m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2)
  let e8 := e7.withCallFam 9 4
    (fun (p : { q : BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × List (BitVec 8) × List (BitVec 8) //
        Kyber1024DecapsTerminates q.2.2.2.2.2.1 }) =>
      decapsTermV4Spec 4 kyberDecaps p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1
        p.1.2.2.2.2.2.1 p.1.2.2.2.2.2.2)
  let e9 := e8.withCallFam 10 7
    (fun (p : BitVec 64 × BitVec 64 × Dfrac × List (BitVec 8) × Nat × Nat) =>
      hkdfExtractNoneV4Spec 7 F m.Heap p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
  e9.withCallFam 12 8
    (fun (p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Dfrac × Dfrac × Dfrac × List (BitVec 8) × List (BitVec 8) × Nat × Nat × Nat) =>
      hkdfExpandV4Spec 8 F m.Heap p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2)

private theorem fnSpecAt_hkdfExtractNone {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (outPtr ikmPtr : BitVec 64) (dqIkm : Dfrac) (ikm : List (BitVec 8)) (pa sa : Nat)
    (sig : CallSig) (hSig : callConvToCallSig? bug02Cc7Fixed (pqxdhAcceptSubStack m) .sysv = some sig)
    (hext : AbiCallOk onExit (pl.atomAddr hkdfExtractAtom.id) ctx
      (hkdfExtractSpec F (m.Heap pa sa) outPtr 0#64 ikmPtr .full dqIkm none ikm)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr hkdfExtractAtom.id)
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig
        (hkdfExtractNoneV4Spec 7 F m.Heap outPtr ikmPtr dqIkm ikm pa sa)) := by
  have hStack : 5072 ≤ pqxdhAcceptSubStack m := by unfold pqxdhAcceptSubStack; omega
  have hSigEq : callConvToCallSig? bug02Cc7Fixed (pqxdhAcceptSubStack m) .sysv =
      some { argLocs := [.x 0, .x 1, .x 3, .x 4], retLocs := [],
             stackNeed := pqxdhAcceptSubStack m, flavor := .sysv } := by
    rfl
  rw [hSigEq, Option.some.injEq] at hSig
  subst hSig
  have hAbi : AbiCallOk onExit (pl.atomAddr hkdfExtractAtom.id) ctx
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec
        { argLocs := [.x 0, .x 1, .x 3, .x 4], retLocs := [],
          stackNeed := pqxdhAcceptSubStack m, flavor := .sysv }
        (hkdfExtractNoneV4Spec 7 F m.Heap outPtr ikmPtr dqIkm ikm pa sa)).toAbiSpec := by
    rw [ProofLib.Arm64.V4.V4CallSpec.toCallSpec_toAbiSpec_eq hSigEq]
    refine hext.conseq hStack (fun rb => ?_) (fun _ _ => ?_)
    · dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, hkdfExtractNoneV4Spec, mkV4GprSpec,
        matchGprList, hkdfExtractSpec, HkdfSaltRegs, HkdfSaltMem, bug02Cc7Fixed]
      simp only [emp_sepConj]
      exact Entails.rfl
    · dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, hkdfExtractNoneV4Spec, mkV4GprSpec,
        matchGprList, hkdfExtractSpec, HkdfSaltMem, bug02Cc7Fixed]
      simp only [emp_sepConj]
      exact Entails.rfl
  exact fnSpecAt_of_abiCallOk hAbi

private theorem bug02Ext_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    (hcan : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.symAddr publicKeyIsCanonicalSym) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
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
        (hkdfExtractSpec F (m.Heap pa sa) outP saltP ikmP dqS dqI salt? ikm))
    (happend : ∀ selfP otherP dq cap bs other pa sa,
      AbiCallOk onExit (pl.atomAddr vecAppendElementsAtom.id) ctx
        (vecAppendElementsSpec m.Heap m.Block selfP otherP dq cap bs other pa sa
          (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed)))) :
    Arm64ExtSound onExit ctx (bug02Ext pl F kyberDecaps m) (pqxdhMutStackOf m) .sysv := by
  have hpq := pqxdhMutExt_sound m F kyberDecaps halloc hdealloc hshim hcan hagr
    hdecaps hmemcpy hexp hext happend
  intro s cId c sig sp hCall hCc hSig
  unfold bug02Ext at hCall hCc
  simp only [Arm64EnvCtx.withCallFam, Arm64EnvCtx.withCall, Arm64EnvCtx.empty] at hCall hCc
  rcases hCall with
      ⟨rfl, rfl, p, rfl⟩ | ⟨rfl, rfl, p, rfl⟩ | ⟨rfl, rfl, p, rfl⟩ | ⟨rfl, rfl, p, rfl⟩ |
      ⟨rfl, rfl, p, rfl⟩ | ⟨rfl, rfl, p, rfl⟩ | ⟨rfl, rfl, p, rfl⟩ | ⟨rfl, rfl, p, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, p, rfl⟩ | hFalse
  · exact hpq 15 10 c sig (hkdfExpandV4Spec 10 F m.Heap
      p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2)
      (PqxdhAcceptTail.pqxdhMutExt_calls_hkdfExpand pl F kyberDecaps m
        p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2)
      hCc hSig
  · have hcEq : c = bug02Cc7Fixed := Option.some.inj hCc.symm
    subst hcEq
    exact fnSpecAt_hkdfExtractNone m F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
      sig hSig (hext p.1 0#64 p.2.1 .full p.2.2.1 none p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
  · exact hpq 9 4 c sig _ (PqxdhAcceptTail.pqxdhMutExt_calls_decaps pl F kyberDecaps m
      p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2.1 p.1.2.2.2.2.2.2 p.2)
      hCc hSig
  · exact hpq 8 5 c sig _ (PqxdhAcceptTail.pqxdhMutExt_calls_vecAppend pl F kyberDecaps m
      p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2)
      hCc hSig
  · exact hpq 5 6 c sig _ (PqxdhAcceptTail.pqxdhMutExt_calls_dealloc pl F kyberDecaps m
      p.1 p.2.1 p.2.2.1 p.2.2.2) hCc hSig
  · exact hpq 4 5 c sig _ (PqxdhAcceptTail.pqxdhMutExt_calls_memcpy pl F kyberDecaps m
      p.1 p.2.1 p.2.2) hCc hSig
  · exact hpq 3 4 c sig _ (PqxdhAcceptTail.pqxdhMutExt_calls_calcAgr pl F kyberDecaps m
      p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2) hCc hSig
  · exact hpq 2 3 c sig _ (PqxdhAcceptTail.pqxdhMutExt_calls_rdlAlloc pl F kyberDecaps m
      p.1 p.2) hCc hSig
  · exact hpq 1 2 c sig _ (PqxdhAcceptTail.pqxdhMutExt_calls_noAllocShim pl F kyberDecaps m)
      hCc hSig
  · exact hpq 0 1 c sig _ (PqxdhAcceptTail.pqxdhMutExt_calls_isCanon pl F kyberDecaps m
      p.1 p.2.1 p.2.2) hCc hSig
  · exact False.elim hFalse

/-! ## 3. `B9..ret` Simulation Transfer `(pqxdhMutExt, pqxdhAccept_l2) ⊢ (bug02Ext, bug02L2Fixed)` -/

private def bug02OpNoHiSym : Op → Bool
  | .call s _ _ => s < 10
  | .callInd _ _ _ => false
  | .pure (.symAddr s _) _ => s < 10
  | _ => true

private def bug02BlockNoHiSym (blk : V4Block) : Bool :=
  blk.ops.all bug02OpNoHiSym

private def isB9Reach : BlockId → Bool :=
  fun b => ([9, 15, 10, 19, 16, 61, 11, 24, 20, 22, 17, 12, 13, 57, 25, 21, 23, 18, 14, 58, 59,
    26, 62, 27, 28, 30, 31, 29, 37, 35, 32, 46, 38, 36, 48, 33, 56, 47, 39, 52, 49, 51, 34, 50,
    40, 53, 55, 41, 54, 66, 42, 63, 43, 67, 44, 45] : List BlockId).contains b

private def isPqDeadCallBlock (b : BlockId) : Bool :=
  b == 61 || b == 62 || b == 63 || b == 66

private def bug02SimIdx (rho : List (Option Nat)) (i : Nat) : Option Nat :=
  (rho[i]?).join

private def bug02SimArgs (rho : List (Option Nat)) (xs ys : List Nat) : Bool :=
  xs.map (bug02SimIdx rho) == ys.map some

private def bug02IsZeroAt (zs : List Bool) (i : Nat) : Bool :=
  zs.getD i false

private def bug02SimOpOk (rho : List (Option Nat)) (zs : List Bool) : Op → Op → Bool
  | .call 13 9 [a0, a1, _, a3, a4], .call 10 7 [b0, b1, b3, b4] =>
    bug02IsZeroAt zs a1 &&
    bug02SimIdx rho a0 == some b0 && bug02SimIdx rho a1 == some b1 &&
    bug02SimIdx rho a3 == some b3 && bug02SimIdx rho a4 == some b4
  | .call 15 10 args1, .call 12 8 args2 =>
    bug02SimArgs rho args1 args2
  | .pure (.symAddr 14 off1) args1, .pure (.symAddr 11 off2) args2 =>
    off1 == off2 && bug02SimArgs rho args1 args2
  | .pure p1 args1, .pure p2 args2 =>
    !(match p1 with | .symAddr s _ => s ≥ 10 | _ => false) &&
    p1 == p2 && bug02SimArgs rho args1 args2
  | .load w1 a1, .load w2 a2 =>
    w1 == w2 && bug02SimIdx rho a1 == some a2
  | .store w1 a1 v1, .store w2 a2 v2 =>
    w1 == w2 && bug02SimIdx rho a1 == some a2 && bug02SimIdx rho v1 == some v2
  | _, _ => false

private def bug02NextRho (rho : List (Option Nat)) : Op → Op → List (Option Nat)
  | .call 13 9 _, .call 10 7 _ => none :: rho
  | .pure _ _, .pure _ _ => some 0 :: rho.map (Option.map (· + 1))
  | .load _ _, .load _ _ => some 0 :: rho.map (Option.map (· + 1))
  | .store _ _ _, .store _ _ _ => rho
  | .call 15 10 _, .call 12 8 _ => some 0 :: rho.map (Option.map (· + 1))
  | _, _ => rho

private def bug02NextZs (zs : List Bool) : Op → List Bool
  | .pure (.const .w64 c) [] => (c == 0#64) :: zs
  | .pure (.bin .or .w64) [u, v] => (bug02IsZeroAt zs u && bug02IsZeroAt zs v) :: zs
  | .pure _ _ => false :: zs
  | .load _ _ => false :: zs
  | .store _ _ _ => zs
  | .call 13 9 _ => false :: zs
  | .call 15 10 _ => false :: zs
  | _ => zs

private def bug02SimOpsOk (t1 t2 : Term) : List (Option Nat) → List Bool → List Op → List Op → Bool
  | rho, _, [], [] =>
    match t1, t2 with
    | .br tgt1 args1, .br tgt2 args2 =>
      tgt1 == 44 && tgt2 == 44 && bug02SimArgs rho args1 args2
    | _, _ => false
  | rho, zs, op1 :: ops1, op2 :: ops2 =>
    bug02SimOpOk rho zs op1 op2 &&
    bug02SimOpsOk t1 t2 (bug02NextRho rho op1 op2) (bug02NextZs zs op1) ops1 ops2
  | _, _, _, _ => false

private def b43InitRho : List (Option Nat) :=
  [none, some 13, some 11, some 14, some 15, some 16, some 17]

private def opsLeadToDeadCall : List Op → Bool
  | [] => false
  | .call s _ _ :: _ => s == 10 || s == 11 || s == 12
  | .pure _ _ :: rest => opsLeadToDeadCall rest
  | .undef _ :: rest => opsLeadToDeadCall rest
  | _ => false

private def opsLeadToAnyCall : List Op → Bool
  | [] => false
  | .call _ _ _ :: _ => true
  | .pure _ _ :: rest => opsLeadToAnyCall rest
  | .undef _ :: rest => opsLeadToAnyCall rest
  | _ => false

private theorem bug02_b67_sim_ok :
    (match pqxdhAccept_l2.blocks[67]?, bug02L2Fixed.blocks[43]? with
    | some b67, some b43 =>
      b67.ops.head? == some (.undef (.int .w64)) &&
      bug02SimOpsOk b67.term b43.term b43InitRho [] (b67.ops.drop 1) (b43.ops.drop 16)
    | _, _ => false) = true := by
  decide +kernel

private theorem bug02_b43_prefix_ok :
    (match pqxdhAccept_l2.blocks[43]?, bug02L2Fixed.blocks[43]? with
    | some b43p, some b43b =>
      b43b.ops.take 16 == b43p.ops &&
      bug02BlockNoHiSym b43p &&
      b43p.term == .br 67 [17, 16, 15, 14, 11, 13]
    | _, _ => false) = true := by
  decide +kernel

private theorem bug02_b9Reach_ok :
    (pqxdhAccept_l2.blocks.zipIdx.all fun p =>
      let b := p.2; let blk := p.1
      if !isB9Reach b then true
      else if b == 43 || b == 67 then true
      else if isPqDeadCallBlock b then
        opsLeadToDeadCall blk.ops &&
        (match bug02L2Fixed.blocks[b]? with
        | some blk2 => opsLeadToAnyCall blk2.ops
        | none => false)
      else
        (bug02L2Fixed.blocks[b]? == some blk) &&
        bug02BlockNoHiSym blk &&
        (match blk.term with | .switch _ _ _ | .tailCall _ _ _ | .tailCallInd _ _ _ => false | _ => true) &&
        (v4TermSuccs blk.term).all (fun s => isB9Reach s && s != 67)) = true := by
  decide +kernel

private def sepTop : SepProp := ∃ₛ (P : SepProp), P

private theorem entails_sepTop (P : SepProp) : P ⊢ sepTop :=
  sepExists_intro (fun Q => Q) P

private theorem sepImp_pure_elim {φ : Prop} {P : SepProp} (h : φ) : (⌜φ⌝ -∗ P) ⊢ P :=
  Entails.trans (AtomSep.pure_sepConj_intro_right h Entails.rfl) (sepImp_elim Entails.rfl)

private theorem bug02Ext_calls_of_pqxdh {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} {sym : SymId} {cc : CallConvId} {spec : V4CallSpec SepProp}
    (hsym : sym < 10)
    (h : (pqxdhMutExt pl F kyberDecaps m).calls sym cc spec) :
    (bug02Ext pl F kyberDecaps m).calls sym cc spec := by
  unfold pqxdhMutExt at h
  unfold bug02Ext
  simp only [Arm64EnvCtx.withCallFam, Arm64EnvCtx.withCall, Arm64EnvCtx.empty] at h ⊢
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | h8
  · exact absurd hsym (by decide)
  · exact absurd hsym (by decide)
  · exact .inr (.inr h8)

private theorem pqxdhExt_no_dead_calls {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} {sym : SymId} {cc : CallConvId} {spec : V4CallSpec SepProp}
    (hsym : sym = 10 ∨ sym = 11 ∨ sym = 12) :
    ¬ (pqxdhMutExt pl F kyberDecaps m).calls sym cc spec := by
  intro h
  unfold pqxdhMutExt at h
  simp only [Arm64EnvCtx.withCallFam, Arm64EnvCtx.withCall, Arm64EnvCtx.empty] at h
  rcases hsym with rfl | rfl | rfl <;>
    (rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | hFalse <;> first | exact False.elim hFalse | cases h)

private theorem wpOp_call_elim_prog {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {s : SymId} {c : CallConvId} {args : List ProofLib.V4.VarId} {env : List Val} {k : List Val → SepProp} :
    wpOp (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.call s c args) env k ⊢
    ProofLib.Core.V5.wpProgCall arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o)
      s c (envGetList env args) (fun rv => k (rv.reverse ++ env)) := by
  dsimp only [wpOp, progArch, ProofLib.Core.V5.midArch]
  refine AtomSep.sepExists_elim fun spec => pure_sepConj_elim_left fun hSpec => ?_
  refine Entails.trans (sepConj_mono (hSpec (envGetList env args)) Entails.rfl) ?_
  rw [sepConj_comm]
  refine Entails.trans (ProofLib.Core.V5.wpProgCall_frame_l arm64V4Arch .erased MidProg.empty ext cfg
    (fun o _ => onExit o) (ProofLib.Arm64.V5.arm64WpSyscall_frame_l .erased cfg (fun o _ => onExit o))
    s c (envGetList env args) (spec.post (envGetList env args)) _) ?_
  refine ProofLib.Core.V5.wpProgCall_mono arm64V4Arch .erased MidProg.empty ext cfg
    (fun o _ => onExit o) fun rv => ?_
  exact Entails.trans (sepConj_mono (sepForall_elim _ rv) Entails.rfl) (sepImp_elim Entails.rfl)

private theorem wpOp_call_intro_prog {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {s : SymId} {c : CallConvId} {args : List ProofLib.V4.VarId} {env : List Val} {k : List Val → SepProp} :
    ProofLib.Core.V5.wpProgCall arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o)
      s c (envGetList env args) (fun rv => k (rv.reverse ++ env)) ⊢
    wpOp (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.call s c args) env k := by
  dsimp only [wpOp, progArch, ProofLib.Core.V5.midArch]
  let spec : V4CallSpec SepProp :=
    { cc := c
      pre := fun vs => ProofLib.Core.V5.wpProgCall arm64V4Arch .erased MidProg.empty ext cfg
        (fun o _ => onExit o) s c vs (fun rv => k (rv.reverse ++ env))
      post := fun _ rv => k (rv.reverse ++ env) }
  refine Entails.trans ?_ (sepExists_intro _ spec)
  refine AtomSep.pure_sepConj_intro_left (fun _ => Entails.rfl) ?_
  refine Entails.trans (by rw [sepConj_emp]; exact Entails.rfl)
    (sepConj_mono Entails.rfl (sepForall_intro fun rv => sepImp_intro (by rw [emp_sepConj]; exact Entails.rfl)))

private theorem wpOps_call_bupd_elim {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {s : SymId} {c : CallConvId} {args : List ProofLib.V4.VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} :
    (|==> wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.call s c args :: rest) env k) ⊢
    wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.call s c args :: rest) env k := by
  have hb : (|==> ProofLib.Core.V5.wpProgCall arm64V4Arch .erased MidProg.empty ext cfg
      (fun o _ => onExit o) s c (envGetList env args)
      (fun rv => wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) rest (rv.reverse ++ env) k)) ⊢
    ProofLib.Core.V5.wpProgCall arm64V4Arch .erased MidProg.empty ext cfg
      (fun o _ => onExit o) s c (envGetList env args)
      (fun rv => wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) rest (rv.reverse ++ env) k) :=
    ProofLib.Core.V5.wpProgCall_bupd_elim arm64V4Arch .erased MidProg.empty ext cfg
      (fun o _ => onExit o) s c (envGetList env args) _
  dsimp only [wpOps]
  exact Entails.trans (bupd_mono (wpOp_call_elim_prog (k := fun env' =>
      wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) rest env' k)))
    (Entails.trans hb (wpOp_call_intro_prog (k := fun env' =>
      wpOps (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) rest env' k)))

private theorem wpProgCall_empty_ext_mono {onExit : ProcessOutcome → Prop}
    {ext1 ext2 : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {s1 s2 : SymId} {c1 c2 : CallConvId} {vs1 vs2 : List Val} {k1 k2 : List Val → SepProp}
    (hCall : ∀ spec, ext1.calls s1 c1 spec →
      (spec.pre vs1 ∗ (∀ₛ rv, spec.post vs1 rv -∗ k1 rv)) ⊢
      ∃ₛ spec2, ⌜ext2.calls s2 c2 spec2⌝ ∗ spec2.pre vs2 ∗ (∀ₛ rv, spec2.post vs2 rv -∗ k2 rv)) :
    ProofLib.Core.V5.wpProgCall arm64V4Arch .erased MidProg.empty ext1 cfg (fun o _ => onExit o)
      s1 c1 vs1 k1 ⊢
    ProofLib.Core.V5.wpProgCall arm64V4Arch .erased MidProg.empty ext2 cfg (fun o _ => onExit o)
      s2 c2 vs2 k2 := by
  refine Entails.trans (ProofLib.Core.V5.wpProgCall_elim arm64V4Arch .erased MidProg.empty ext1 cfg
    (fun o _ => onExit o) s1 c1 vs1 k1) ?_
  refine Entails.trans ?_ (ProofLib.Core.V5.wpProgCall_unfold arm64V4Arch .erased MidProg.empty ext2 cfg
    (fun o _ => onExit o) s2 c2 vs2 k2)
  dsimp only [ProofLib.Core.V5.wpProgCallStep, MidProg.empty]
  refine ProofLib.V4.uninitBupd_mono arm64V4Arch.logic ?_
  refine AtomSep.sepExists_elim fun spec => ?_
  refine pure_sepConj_elim_left fun hSpec => ?_
  exact hCall spec hSpec

private theorem bug02SymAddr_eq_pqxdh (pl : LinkPlacement) (s : SymId) (hs : s < 10) :
    bug02SymAddr pl s = pqxdhMutSymAddr pl s := by
  unfold bug02SymAddr
  split <;> first | rfl | exact absurd hs (by decide)

private theorem wpOp_bug02_of_pqxdh {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {op : Op} {env : List Val} {k1 k2 : List Val → SepProp}
    (hop : bug02OpNoHiSym op = true)
    (hk : ∀ e, k1 e ⊢ k2 e) :
    wpOp (progArch arm64V4Arch .erased MidProg.empty (pqxdhMutExt pl F kyberDecaps m)
        { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (pqxdhMutExt pl F kyberDecaps m) { tlsBase := 0#64 } ab (fun o _ => onExit o) op env k1 ⊢
    wpOp (progArch arm64V4Arch .erased MidProg.empty (bug02Ext pl F kyberDecaps m)
        { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (bug02Ext pl F kyberDecaps m) { tlsBase := 0#64 } ab (fun o _ => onExit o) op env k2 := by
  cases op with
  | pure p args =>
    cases p with
    | symAddr s off =>
      have hs : s < 10 := by simpa [bug02OpNoHiSym] using hop
      have hSym := bug02SymAddr_eq_pqxdh pl s hs
      change k1 (Val.int .w64 (pqxdhMutSymAddr pl s + BitVec.ofInt 64 off) :: env) ⊢
        k2 (Val.int .w64 (bug02SymAddr pl s + BitVec.ofInt 64 off) :: env)
      rw [hSym]; exact hk _
    | bin bop w =>
      by_cases hdiv : bop.isDiv = true
      · simp only [wpOp, ProofLib.V4.evalCorePureOp, hdiv, ↓reduceIte]
        exact sepConj_mono Entails.rfl (hk _)
      · simp only [wpOp, ProofLib.V4.evalCorePureOp, hdiv]
        exact hk _
    | _ =>
      exact hk _
  | call s c args =>
    have hs : s < 10 := by simpa [bug02OpNoHiSym] using hop
    refine Entails.trans wpOp_call_elim_prog (Entails.trans ?_ wpOp_call_intro_prog)
    refine wpProgCall_empty_ext_mono fun spec hSpec => ?_
    refine Entails.trans ?_ (sepExists_intro _ spec)
    exact AtomSep.pure_sepConj_intro_left (bug02Ext_calls_of_pqxdh hs hSpec)
      (sepConj_mono Entails.rfl (sepForall_intro fun rv => sepImp_intro
        (Entails.trans (sepConj_mono (sepForall_elim _ rv) Entails.rfl)
          (Entails.trans (sepImp_elim Entails.rfl) (hk _)))))
  | callInd _ _ _ => simp [bug02OpNoHiSym] at hop
  | _ =>
    have hEq : ∀ (op' : Op),
        (match op' with | .pure _ _ | .call _ _ _ | .callInd _ _ _ => False | _ => True) →
        wpOp (progArch arm64V4Arch .erased MidProg.empty (pqxdhMutExt pl F kyberDecaps m)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (pqxdhMutExt pl F kyberDecaps m) { tlsBase := 0#64 } ab (fun o _ => onExit o) op' env k1 =
        wpOp (progArch arm64V4Arch .erased MidProg.empty (bug02Ext pl F kyberDecaps m)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (bug02Ext pl F kyberDecaps m) { tlsBase := 0#64 } ab (fun o _ => onExit o) op' env k1 := by
      intro op' h'; cases op' <;> first | exact False.elim h' | rfl
    rw [hEq _ trivial]
    exact wpOp_mono (progArch arm64V4Arch .erased MidProg.empty (bug02Ext pl F kyberDecaps m)
        { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (bug02Ext pl F kyberDecaps m) { tlsBase := 0#64 } ab (fun _ _ h => h) _ env hk

private theorem wpOps_bug02_of_pqxdh {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64} :
    ∀ (ops : List Op) (env : List Val) (k1 k2 : List Val → SepProp),
      ops.all bug02OpNoHiSym = true →
      (∀ e, k1 e ⊢ k2 e) →
      wpOps (progArch arm64V4Arch .erased MidProg.empty (pqxdhMutExt pl F kyberDecaps m)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (pqxdhMutExt pl F kyberDecaps m) { tlsBase := 0#64 } ab (fun o _ => onExit o) ops env k1 ⊢
      wpOps (progArch arm64V4Arch .erased MidProg.empty (bug02Ext pl F kyberDecaps m)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (bug02Ext pl F kyberDecaps m) { tlsBase := 0#64 } ab (fun o _ => onExit o) ops env k2
  | [], env, _, _, _, hk => hk env
  | op :: ops, env, k1, k2, hall, hk => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    exact wpOp_bug02_of_pqxdh hall.1 fun e => wpOps_bug02_of_pqxdh ops e k1 k2 hall.2 hk

private theorem wpOps_pqxdh_dead_call {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64} :
    ∀ (ops : List Op) (env : List Val) (k : List Val → SepProp),
      opsLeadToDeadCall ops = true →
      wpOps (progArch arm64V4Arch .erased MidProg.empty (pqxdhMutExt pl F kyberDecaps m)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (pqxdhMutExt pl F kyberDecaps m) { tlsBase := 0#64 } ab (fun o _ => onExit o) ops env k ⊢
      ProofLib.V4.uninitBupd arm64V4Arch.logic ⌜False⌝
  | [], _, _, h => by simp [opsLeadToDeadCall] at h
  | op :: ops, env, k, h => by
    cases op with
    | call s c args =>
      have hs : s = 10 ∨ s = 11 ∨ s = 12 := by
        simp only [opsLeadToDeadCall, Bool.or_eq_true, beq_iff_eq] at h
        rcases h with (h1 | h2) | h3
        · exact .inl h1
        · exact .inr (.inl h2)
        · exact .inr (.inr h3)
      refine Entails.trans wpOp_call_elim_prog ?_
      refine Entails.trans (ProofLib.Core.V5.wpProgCall_elim arm64V4Arch .erased MidProg.empty
        (pqxdhMutExt pl F kyberDecaps m) { tlsBase := 0#64 } (fun o _ => onExit o) s c _ _) ?_
      dsimp only [ProofLib.Core.V5.wpProgCallStep, MidProg.empty]
      refine ProofLib.V4.uninitBupd_mono arm64V4Arch.logic ?_
      exact AtomSep.sepExists_elim fun spec =>
        pure_sepConj_elim_left fun hSpec => False.elim (pqxdhExt_no_dead_calls hs hSpec)
    | pure p args =>
      cases p with
      | bin bop w =>
        by_cases hdiv : bop.isDiv = true
        · simp only [wpOps, wpOp, hdiv, ↓reduceIte]
          change (emp ∗ _) ⊢ _
          rw [emp_sepConj]
          exact wpOps_pqxdh_dead_call ops _ k (by simpa [opsLeadToDeadCall] using h)
        · simp only [wpOps, wpOp, hdiv]
          exact wpOps_pqxdh_dead_call ops _ k (by simpa [opsLeadToDeadCall] using h)
      | _ =>
        exact wpOps_pqxdh_dead_call ops _ k (by simpa [opsLeadToDeadCall] using h)
    | undef ty =>
      change (∀ₛ v : Val, ⌜v.ty = ty⌝ -∗ _) ⊢ _
      have hty : (Val.default ty).ty = ty := by cases ty <;> rfl
      refine Entails.trans (sepForall_elim _ (Val.default ty))
        (Entails.trans (sepImp_pure_elim hty) ?_)
      exact wpOps_pqxdh_dead_call ops _ k (by simpa [opsLeadToDeadCall] using h)
    | _ => simp [opsLeadToDeadCall] at h

private theorem wpOps_of_uninitBupd_false {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64} :
    ∀ (ops : List Op) (env : List Val) (k : List Val → SepProp),
      opsLeadToAnyCall ops = true →
      ProofLib.V4.uninitBupd arm64V4Arch.logic ⌜False⌝ ⊢
      wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) ops env k
  | [], _, _, h => by simp [opsLeadToAnyCall] at h
  | op :: ops, env, k, h => by
    cases op with
    | call s c args =>
      refine Entails.trans ?_ wpOp_call_intro_prog
      refine Entails.trans ?_ (ProofLib.Core.V5.wpProgCall_unfold arm64V4Arch .erased MidProg.empty
        ext { tlsBase := 0#64 } (fun o _ => onExit o) s c _ _)
      dsimp only [ProofLib.Core.V5.wpProgCallStep, MidProg.empty]
      refine ProofLib.V4.uninitBupd_mono arm64V4Arch.logic ?_
      exact Entails.trans (by rw [sepConj_emp]; exact Entails.rfl) (pure_sepConj_elim_left False.elim)
    | pure p args =>
      cases p with
      | bin bop w =>
        by_cases hdiv : bop.isDiv = true
        · simp only [wpOps, wpOp, hdiv, ↓reduceIte]
          change _ ⊢ (emp ∗ _)
          rw [emp_sepConj]
          exact wpOps_of_uninitBupd_false ops _ k (by simpa [opsLeadToAnyCall] using h)
        · simp only [wpOps, wpOp, hdiv]
          exact wpOps_of_uninitBupd_false ops _ k (by simpa [opsLeadToAnyCall] using h)
      | _ =>
        exact wpOps_of_uninitBupd_false ops _ k (by simpa [opsLeadToAnyCall] using h)
    | undef ty =>
      change _ ⊢ (∀ₛ v : Val, ⌜v.ty = ty⌝ -∗ _)
      refine sepForall_intro fun v => sepImp_intro ?_
      rw [sepConj_comm]
      refine pure_sepConj_elim_left fun _ => ?_
      exact wpOps_of_uninitBupd_false ops _ k (by simpa [opsLeadToAnyCall] using h)
    | _ => simp [opsLeadToAnyCall] at h

private def EnvRel (rho : List (Option Nat)) (zs : List Bool) (env1 env2 : List Val) : Prop :=
  (∀ i j, bug02SimIdx rho i = some j → envGet env1 i = envGet env2 j) ∧
  (∀ i, bug02IsZeroAt zs i = true → envGet env1 i = Val.int .w64 0#64)

private theorem envGetList_of_envRel {rho : List (Option Nat)} {zs : List Bool}
    {env1 env2 : List Val} (hRel : EnvRel rho zs env1 env2) :
    ∀ {xs ys : List Nat},
      bug02SimArgs rho xs ys = true →
      envGetList env1 xs = envGetList env2 ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [bug02SimArgs, List.map_cons, beq_iff_eq, List.cons.injEq] at h
    simp only [envGetList, List.map_cons, List.cons.injEq]
    exact ⟨hRel.1 x y h.1, envGetList_of_envRel hRel (by simp [bug02SimArgs, h.2])⟩
  | [], _ :: _, h => by simp [bug02SimArgs] at h
  | _ :: _, [], h => by simp [bug02SimArgs] at h

private theorem envRel_cons_same {rho : List (Option Nat)} {zs : List Bool}
    {env1 env2 : List Val} (v : Val) (bz : Bool)
    (hbz : bz = true → v = Val.int .w64 0#64)
    (hRel : EnvRel rho zs env1 env2) :
    EnvRel (some 0 :: rho.map (Option.map (· + 1))) (bz :: zs) (v :: env1) (v :: env2) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    cases i with
    | zero =>
      simp only [bug02SimIdx, List.getElem?_cons_zero, Option.join] at hij
      cases hij; rfl
    | succ i' =>
      simp only [bug02SimIdx, List.getElem?_cons_succ, List.getElem?_map] at hij
      cases hget : rho[i']? with
      | none => simp [hget] at hij
      | some o =>
        cases o with
        | none => simp [hget] at hij
        | some j' =>
          simp only [hget, Option.map_some, Option.join] at hij
          cases hij
          exact hRel.1 i' j' (by simp [bug02SimIdx, hget])
  · intro i hi
    cases i with
    | zero => exact hbz (by simpa [bug02IsZeroAt] using hi)
    | succ i' => exact hRel.2 i' (by simpa [bug02IsZeroAt] using hi)

private theorem envRel_cons_none {rho : List (Option Nat)} {zs : List Bool}
    {env1 env2 : List Val} (v : Val)
    (hRel : EnvRel rho zs env1 env2) :
    EnvRel (none :: rho) (false :: zs) (v :: env1) env2 := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    cases i with
    | zero => simp [bug02SimIdx] at hij
    | succ i' => exact hRel.1 i' j (by simpa [bug02SimIdx] using hij)
  · intro i hi
    cases i with
    | zero => simp [bug02IsZeroAt] at hi
    | succ i' => exact hRel.2 i' (by simpa [bug02IsZeroAt] using hi)

private theorem bug02SimOpOk_call_cases {rho : List (Option Nat)} {zs : List Bool}
    {s1 s2 : SymId} {c1 c2 : CallConvId} {args1 args2 : List ProofLib.V4.VarId}
    (h : bug02SimOpOk rho zs (.call s1 c1 args1) (.call s2 c2 args2) = true) :
    (∃ a0 a1 a2 a3 a4 b0 b1 b3 b4,
      s1 = 13 ∧ c1 = 9 ∧ args1 = [a0, a1, a2, a3, a4] ∧
      s2 = 10 ∧ c2 = 7 ∧ args2 = [b0, b1, b3, b4] ∧
      bug02IsZeroAt zs a1 = true ∧
      bug02SimIdx rho a0 = some b0 ∧ bug02SimIdx rho a1 = some b1 ∧
      bug02SimIdx rho a3 = some b3 ∧ bug02SimIdx rho a4 = some b4) ∨
    (s1 = 15 ∧ c1 = 10 ∧ s2 = 12 ∧ c2 = 8 ∧ bug02SimArgs rho args1 args2 = true) := by
  unfold bug02SimOpOk at h
  split at h
  · rename_i a0 a1 a2 a3 a4 b0 b1 b3 b4 heq1 heq2
    cases heq1; cases heq2
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨hz1, h0⟩, h1⟩, h3⟩, h4⟩
    exact .inl ⟨a0, a1, a2, a3, a4, b0, b1, b3, b4, rfl, rfl, rfl, rfl, rfl, rfl, hz1, h0, h1, h3, h4⟩
  · rename_i args1' args2' heq1 heq2
    cases heq1; cases heq2
    exact .inr ⟨rfl, rfl, rfl, rfl, h⟩
  all_goals simp_all

private theorem wpOp_sim_rho {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {rho : List (Option Nat)} {zs : List Bool} {op1 op2 : Op} {env1 env2 : List Val}
    {k1 k2 : List Val → SepProp}
    (hSim : bug02SimOpOk rho zs op1 op2 = true)
    (hRel : EnvRel rho zs env1 env2)
    (hk : ∀ e1 e2, EnvRel (bug02NextRho rho op1 op2) (bug02NextZs zs op1) e1 e2 → k1 e1 ⊢ k2 e2) :
    wpOp (progArch arm64V4Arch .erased MidProg.empty (pqxdhMutExt pl F kyberDecaps m)
        { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (pqxdhMutExt pl F kyberDecaps m) { tlsBase := 0#64 } ab (fun o _ => onExit o) op1 env1 k1 ⊢
    wpOp (progArch arm64V4Arch .erased MidProg.empty (bug02Ext pl F kyberDecaps m)
        { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (bug02Ext pl F kyberDecaps m) { tlsBase := 0#64 } ab (fun o _ => onExit o) op2 env2 k2 := by
  cases op1 with
  | pure p1 args1 =>
    cases op2 with
    | pure p2 args2 =>
      cases p1 with
      | symAddr s1 off1 =>
        cases p2 with
        | symAddr s2 off2 =>
          by_cases h14 : s1 = 14
          · subst h14
            by_cases h11 : s2 = 11
            · subst h11
              simp only [bug02SimOpOk, Bool.and_eq_true, beq_iff_eq] at hSim
              rcases hSim with ⟨rfl, _⟩
              have hSym : bug02SymAddr pl 11 = pqxdhMutSymAddr pl 14 := rfl
              change k1 (Val.int .w64 (pqxdhMutSymAddr pl 14 + BitVec.ofInt 64 off1) :: env1) ⊢
                k2 (Val.int .w64 (bug02SymAddr pl 11 + BitVec.ofInt 64 off1) :: env2)
              rw [hSym]
              exact hk _ _ (envRel_cons_same _ false (by simp) hRel)
            · have hfalse : bug02SimOpOk rho zs (.pure (.symAddr 14 off1) args1) (.pure (.symAddr s2 off2) args2) = false := by
                unfold bug02SimOpOk; simp [h11]
              rw [hfalse] at hSim; cases hSim
          · have hSim' : (!(decide (s1 ≥ 10)) &&
                (ProofLib.V4.CorePureOp.symAddr s1 off1 == ProofLib.V4.CorePureOp.symAddr s2 off2) &&
                bug02SimArgs rho args1 args2) = true := by
              unfold bug02SimOpOk at hSim
              simpa [h14] using hSim
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
              Nat.not_le, beq_iff_eq, ProofLib.V4.CorePureOp.symAddr.injEq] at hSim'
            rcases hSim' with ⟨⟨hs10, rfl, rfl⟩, _⟩
            have hSym := bug02SymAddr_eq_pqxdh pl s1 hs10
            change k1 (Val.int .w64 (pqxdhMutSymAddr pl s1 + BitVec.ofInt 64 off1) :: env1) ⊢
              k2 (Val.int .w64 (bug02SymAddr pl s1 + BitVec.ofInt 64 off1) :: env2)
            rw [hSym]
            exact hk _ _ (envRel_cons_same _ false (by simp) hRel)
        | _ =>
          by_cases h14 : s1 = 14
          · subst h14; simp [bug02SimOpOk] at hSim
          · unfold bug02SimOpOk at hSim; simp at hSim
      | const w c =>
        simp only [bug02SimOpOk, Bool.not_false, Bool.true_and, Bool.and_eq_true, beq_iff_eq] at hSim
        rcases hSim with ⟨rfl, hArgs⟩
        have hVals := envGetList_of_envRel hRel hArgs
        change k1 (Val.int w c :: env1) ⊢ k2 (Val.int w c :: env2)
        cases w with
        | w64 =>
          cases args1 with
          | nil =>
            refine hk _ _ (envRel_cons_same _ (c == 0#64) (fun h => ?_) hRel)
            have hc : c = 0#64 := beq_iff_eq.mp h
            subst hc; rfl
          | cons _ _ =>
            exact hk _ _ (envRel_cons_same _ false (by simp) hRel)
        | _ =>
          exact hk _ _ (envRel_cons_same _ false (by simp) hRel)
      | bin bop w =>
        simp only [bug02SimOpOk, Bool.not_false, Bool.true_and, Bool.and_eq_true, beq_iff_eq] at hSim
        rcases hSim with ⟨rfl, hArgs⟩
        have hVals := envGetList_of_envRel hRel hArgs
        dsimp only [wpOp, ProofLib.V4.evalCorePureOp]
        rw [hVals]
        by_cases hOr : bop = .or ∧ w = .w64
        · rcases hOr with ⟨rfl, rfl⟩
          rw [show ProofLib.V4.BinOp.or.isDiv = false from rfl]
          simp only [Bool.false_eq_true, ↓reduceIte]
          match args1 with
          | [u, v] =>
            refine hk _ _ (envRel_cons_same _ _ (fun h => ?_) hRel)
            simp only [Bool.and_eq_true] at h
            have hu := hRel.2 u h.1
            have hv := hRel.2 v h.2
            rw [← hVals]
            simp only [envGetList, List.map, ProofLib.V4.argAt, hu, hv, ProofLib.V4.evalBinOp]
            rfl
          | [] | [_] | _ :: _ :: _ :: _ =>
            exact hk _ _ (envRel_cons_same _ false (by simp) hRel)
        · have hNext : bug02NextZs zs (.pure (.bin bop w) args1) = false :: zs := by
            cases bop <;> cases w <;> first | exact absurd ⟨rfl, rfl⟩ hOr | rfl
          by_cases hdiv : bop.isDiv = true
          · simp only [hdiv, ↓reduceIte]
            refine sepConj_mono Entails.rfl ?_
            rw [hNext] at hk
            exact hk _ _ (envRel_cons_same _ false (by simp) hRel)
          · simp only [hdiv]
            rw [hNext] at hk
            exact hk _ _ (envRel_cons_same _ false (by simp) hRel)
      | _ =>
        simp only [bug02SimOpOk, Bool.not_false, Bool.true_and, Bool.and_eq_true, beq_iff_eq] at hSim
        rcases hSim with ⟨rfl, hArgs⟩
        have hVals := envGetList_of_envRel hRel hArgs
        change k1 (ProofLib.V4.evalCorePureOp (pqxdhMutSymAddr pl) ab 0#64 _ (envGetList env1 args1) :: env1) ⊢
          k2 (ProofLib.V4.evalCorePureOp (bug02SymAddr pl) ab 0#64 _ (envGetList env2 args2) :: env2)
        rw [hVals]
        exact hk _ _ (envRel_cons_same _ false (by simp) hRel)
    | _ => simp [bug02SimOpOk] at hSim
  | load w1 a1 =>
    cases op2 with
    | load w2 a2 =>
      simp only [bug02SimOpOk, Bool.and_eq_true, beq_iff_eq] at hSim
      rcases hSim with ⟨rfl, ha⟩
      have hAddr : envGet env1 a1 = envGet env2 a2 := hRel.1 a1 a2 ha
      change wpOp (progArch arm64V4Arch .erased MidProg.empty (bug02Ext pl F kyberDecaps m)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (bug02Ext pl F kyberDecaps m) { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.load w1 a1) env1 k1 ⊢ _
      simp only [wpOp, hAddr]
      refine sepConj_mono Entails.rfl (ProofLib.V4.uninitBupd_mono arm64V4Arch.logic (AtomSep.sepOr_elim ?_ ?_))
      · refine Entails.trans ?_ (AtomSep.sepOr_intro_left _ _)
        refine AtomSep.sepExists_mono fun dq => AtomSep.sepExists_mono fun bs =>
          sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepImp_intro
            (Entails.trans (sepImp_elim Entails.rfl) (hk _ _ (envRel_cons_same _ false (by simp) hRel)))))
      · refine Entails.trans ?_ (AtomSep.sepOr_intro_right _ _)
        refine sepConj_mono Entails.rfl (sepForall_intro fun bs => sepImp_intro
          (Entails.trans (sepConj_mono (sepForall_elim _ bs) Entails.rfl)
            (Entails.trans (sepImp_elim Entails.rfl) (sepImp_intro (Entails.trans (sepImp_elim Entails.rfl)
              (hk _ _ (envRel_cons_same _ false (by simp) hRel)))))))
    | _ => simp [bug02SimOpOk] at hSim
  | store w1 a1 v1 =>
    cases op2 with
    | store w2 a2 v2 =>
      simp only [bug02SimOpOk, Bool.and_eq_true, beq_iff_eq] at hSim
      rcases hSim with ⟨⟨rfl, ha⟩, hv⟩
      have hAddr : envGet env1 a1 = envGet env2 a2 := hRel.1 a1 a2 ha
      have hVal : envGet env1 v1 = envGet env2 v2 := hRel.1 v1 v2 hv
      simp only [wpOp, hAddr, hVal]
      refine sepConj_mono Entails.rfl (bupd_mono (sepConj_mono Entails.rfl
        (sepImp_intro (Entails.trans (sepImp_elim Entails.rfl) (hk _ _ hRel)))))
    | _ => simp [bug02SimOpOk] at hSim
  | call s1 c1 args1 =>
    cases op2 with
    | call s2 c2 args2 =>
      rcases bug02SimOpOk_call_cases hSim with
        ⟨a0, a1, a2, a3, a4, b0, b1, b3, b4, rfl, rfl, rfl, rfl, rfl, rfl, hz1, h0, h1, h3, h4⟩ |
        ⟨rfl, rfl, rfl, rfl, hArgs⟩
      · have hv0 := hRel.1 a0 b0 h0
        have hv1 := hRel.1 a1 b1 h1
        have hv3 := hRel.1 a3 b3 h3
        have hv4 := hRel.1 a4 b4 h4
        have ha1Zero : envGet env1 a1 = Val.int .w64 0#64 := hRel.2 a1 hz1
        have hb1Zero : envGet env2 b1 = Val.int .w64 0#64 := hv1.symm.trans ha1Zero
        refine Entails.trans wpOp_call_elim_prog (Entails.trans ?_ wpOp_call_intro_prog)
        refine wpProgCall_empty_ext_mono fun spec hSpec => ?_
        unfold pqxdhMutExt at hSpec
        simp only [Arm64EnvCtx.withCallFam, Arm64EnvCtx.withCall, Arm64EnvCtx.empty] at hSpec
        rcases hSpec with ⟨hFalse, _⟩ | ⟨_, _, p, rfl⟩ | ⟨hFalse, _⟩ | ⟨hFalse, _⟩ |
          ⟨hFalse, _⟩ | ⟨hFalse, _⟩ | ⟨hFalse, _⟩ | ⟨hFalse, _⟩ | ⟨hFalse, _⟩ | ⟨hFalse, _⟩ |
          hFalse
        · cases hFalse
        · rcases p with ⟨outPtr, saltPtr, ikmPtr, dqSalt, dqIkm, salt?, ikm, pa, sa⟩
          simp only [envGetList, List.map, hv0, hv1, hv3, hv4, hb1Zero]
          cases h0' : envGet env2 b0 with
          | int w0 x0 =>
            cases w0 with
            | w64 =>
              cases h2' : envGet env1 a2 with
              | int w2 x2 =>
                cases w2 with
                | w64 =>
                  cases h3' : envGet env2 b3 with
                  | int w3 x3 =>
                    cases w3 with
                    | w64 =>
                      cases h4' : envGet env2 b4 with
                      | int w4 x4 =>
                        cases w4 with
                        | w64 =>
                          cases salt? with
                          | some salt =>
                            dsimp only [hkdfExtractV4Spec, mkV4GprSpec, matchGprList, HkdfSaltRegs]
                            rw [sepConj_assoc]
                            refine pure_sepConj_elim_left fun h => ?_
                            exact False.elim (h.2.1.2.1 h.2.1.1.symm)
                          | none =>
                            refine Entails.trans ?_ (sepExists_intro _
                              (hkdfExtractNoneV4Spec 7 F m.Heap outPtr ikmPtr dqIkm ikm pa sa))
                            have hCall2 : (bug02Ext pl F kyberDecaps m).calls 10 7
                                (hkdfExtractNoneV4Spec 7 F m.Heap outPtr ikmPtr dqIkm ikm pa sa) :=
                              .inr (.inl ⟨rfl, rfl, ⟨outPtr, ikmPtr, dqIkm, ikm, pa, sa⟩, rfl⟩)
                            refine AtomSep.pure_sepConj_intro_left hCall2 ?_
                            dsimp only [hkdfExtractV4Spec, hkdfExtractNoneV4Spec, mkV4GprSpec,
                              matchGprList, HkdfSaltRegs, HkdfSaltMem]
                            simp only [emp_sepConj]
                            refine sepConj_mono Entails.rfl (sepForall_intro fun rv => ?_)
                            cases rv with
                            | nil =>
                              refine sepImp_intro ?_
                              refine Entails.trans (sepConj_mono (sepForall_elim _ [Val.int .w64 0#64]) Entails.rfl) ?_
                              dsimp only [matchGprList, HkdfSaltMem]
                              refine Entails.trans (sepImp_elim Entails.rfl) ?_
                              exact hk (Val.int .w64 0#64 :: env1) env2 (envRel_cons_none _ hRel)
                            | cons _ _ =>
                              refine sepImp_intro ?_
                              dsimp only [matchGprList]
                              rw [sepConj_comm]
                              exact pure_sepConj_elim_left False.elim
                        | _ => dsimp [hkdfExtractV4Spec, mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
                      | _ => dsimp [hkdfExtractV4Spec, mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
                    | _ => dsimp [hkdfExtractV4Spec, mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
                  | _ => dsimp [hkdfExtractV4Spec, mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
                | _ => dsimp [hkdfExtractV4Spec, mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
              | _ => dsimp [hkdfExtractV4Spec, mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
            | _ => dsimp [hkdfExtractV4Spec, mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
          | _ => dsimp [hkdfExtractV4Spec, mkV4GprSpec, matchGprList]; exact pure_sepConj_elim_left False.elim
        all_goals (first | exact False.elim hFalse | cases hFalse)
      · have hVals := envGetList_of_envRel hRel hArgs
        refine Entails.trans wpOp_call_elim_prog (Entails.trans ?_ wpOp_call_intro_prog)
        rw [hVals]
        refine wpProgCall_empty_ext_mono fun spec hSpec => ?_
        unfold pqxdhMutExt at hSpec
        simp only [Arm64EnvCtx.withCallFam, Arm64EnvCtx.withCall, Arm64EnvCtx.empty] at hSpec
        rcases hSpec with ⟨_, _, p, rfl⟩ | ⟨hFalse, _⟩ | ⟨hFalse, _⟩ | ⟨hFalse, _⟩ |
          ⟨hFalse, _⟩ | ⟨hFalse, _⟩ | ⟨hFalse, _⟩ | ⟨hFalse, _⟩ | ⟨hFalse, _⟩ | ⟨hFalse, _⟩ |
          hFalse
        · rcases p with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
          refine Entails.trans ?_ (sepExists_intro _
            (hkdfExpandV4Spec 8 F m.Heap a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11))
          have hCall2 : (bug02Ext pl F kyberDecaps m).calls 12 8
              (hkdfExpandV4Spec 8 F m.Heap a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) :=
            .inl ⟨rfl, rfl, ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩, rfl⟩
          refine AtomSep.pure_sepConj_intro_left hCall2 ?_
          refine sepConj_mono Entails.rfl (sepForall_intro fun rv => sepImp_intro ?_)
          cases rv with
          | cons r0 rt =>
            cases rt with
            | nil =>
              refine Entails.trans (sepConj_mono (sepForall_elim _ [r0]) Entails.rfl) ?_
              refine Entails.trans (sepImp_elim Entails.rfl) ?_
              exact hk (r0 :: env1) (r0 :: env2) (envRel_cons_same r0 false (by simp) hRel)
            | cons r1 rt' =>
              have hFalsePost : (hkdfExpandV4Spec 8 F m.Heap a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11).post
                  (envGetList env2 args2) (r0 :: r1 :: rt') ⊢ ⌜False⌝ := by
                dsimp only [hkdfExpandV4Spec, mkV4GprSpec]
                generalize envGetList env2 args2 = xs
                cases xs with
                | nil => exact Entails.rfl
                | cons x0 xs1 =>
                  cases x0 <;> try exact Entails.rfl
                  rename_i w0 _; cases w0 <;> try exact Entails.rfl
                  cases xs1 with
                  | nil => exact Entails.rfl
                  | cons x1 xs2 =>
                    cases x1 <;> try exact Entails.rfl
                    rename_i w1 _; cases w1 <;> try exact Entails.rfl
                    cases xs2 with
                    | nil => exact Entails.rfl
                    | cons x2 xs3 =>
                      cases x2 <;> try exact Entails.rfl
                      rename_i w2 _; cases w2 <;> try exact Entails.rfl
                      cases xs3 with
                      | nil => exact Entails.rfl
                      | cons x3 xs4 =>
                        cases x3 <;> try exact Entails.rfl
                        rename_i w3 _; cases w3 <;> try exact Entails.rfl
                        cases xs4 with
                        | nil =>
                          dsimp only [matchGprList]
                          cases r0 <;> try exact Entails.rfl
                          rename_i wr _; cases wr <;> exact Entails.rfl
                        | cons _ _ => exact Entails.rfl
              refine Entails.trans (sepConj_mono Entails.rfl hFalsePost) ?_
              rw [sepConj_comm]
              exact pure_sepConj_elim_left False.elim
          | nil =>
            have hFalsePost : (hkdfExpandV4Spec 8 F m.Heap a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11).post
                (envGetList env2 args2) [] ⊢ ⌜False⌝ := by
              dsimp only [hkdfExpandV4Spec, mkV4GprSpec]
              generalize envGetList env2 args2 = xs
              cases xs with
              | nil => exact Entails.rfl
              | cons x0 xs1 =>
                cases x0 <;> try exact Entails.rfl
                rename_i w0 _; cases w0 <;> try exact Entails.rfl
                cases xs1 with
                | nil => exact Entails.rfl
                | cons x1 xs2 =>
                  cases x1 <;> try exact Entails.rfl
                  rename_i w1 _; cases w1 <;> try exact Entails.rfl
                  cases xs2 with
                  | nil => exact Entails.rfl
                  | cons x2 xs3 =>
                    cases x2 <;> try exact Entails.rfl
                    rename_i w2 _; cases w2 <;> try exact Entails.rfl
                    cases xs3 with
                    | nil => exact Entails.rfl
                    | cons x3 xs4 =>
                      cases x3 <;> try exact Entails.rfl
                      rename_i w3 _; cases w3 <;> try exact Entails.rfl
                      cases xs4 <;> exact Entails.rfl
            refine Entails.trans (sepConj_mono Entails.rfl hFalsePost) ?_
            rw [sepConj_comm]
            exact pure_sepConj_elim_left False.elim
        all_goals (first | exact False.elim hFalse | cases hFalse)
    | _ => simp [bug02SimOpOk] at hSim
  | _ => simp [bug02SimOpOk] at hSim

private theorem wpOps_sim_rho {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {j44 : List Val → SepProp} :
    ∀ (rho : List (Option Nat)) (zs : List Bool) (ops1 ops2 : List Op)
      (env1 env2 : List Val) (t1 t2 : Term),
      bug02SimOpsOk t1 t2 rho zs ops1 ops2 = true →
      EnvRel rho zs env1 env2 →
      wpOps (progArch arm64V4Arch .erased MidProg.empty (pqxdhMutExt pl F kyberDecaps m)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (pqxdhMutExt pl F kyberDecaps m) { tlsBase := 0#64 } ab (fun o _ => onExit o) ops1 env1
        (fun e1 => wpTerm (progArch arm64V4Arch .erased MidProg.empty (pqxdhMutExt pl F kyberDecaps m)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (pqxdhMutExt pl F kyberDecaps m) 67
          (fun b vs => if b == 44 then j44 vs else sepTop) post tailPost t1 e1) ⊢
      wpOps (progArch arm64V4Arch .erased MidProg.empty (bug02Ext pl F kyberDecaps m)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (bug02Ext pl F kyberDecaps m) { tlsBase := 0#64 } ab (fun o _ => onExit o) ops2 env2
        (fun e2 => wpTerm (progArch arm64V4Arch .erased MidProg.empty (bug02Ext pl F kyberDecaps m)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (bug02Ext pl F kyberDecaps m) 43
          (fun b vs => if b == 44 then j44 vs else sepTop) post tailPost t2 e2)
  | rho, zs, [], [], env1, env2, t1, t2, hSim, hRel => by
    cases t1 <;> cases t2 <;> simp [bug02SimOpsOk] at hSim
    rcases hSim with ⟨⟨rfl, rfl⟩, hArgs⟩
    have hVals := envGetList_of_envRel hRel hArgs
    simp only [wpOps, wpTerm, beq_self_eq_true, ↓reduceIte, hVals]
    exact Entails.rfl
  | rho, zs, op1 :: ops1, op2 :: ops2, env1, env2, t1, t2, hSim, hRel => by
    simp only [bug02SimOpsOk, Bool.and_eq_true] at hSim
    exact wpOp_sim_rho hSim.1 hRel fun e1 e2 hRel' =>
      wpOps_sim_rho (bug02NextRho rho op1 op2) (bug02NextZs zs op1) ops1 ops2 e1 e2 t1 t2
        hSim.2 hRel'
  | _, _, [], _ :: _, _, _, _, _, hSim, _ => by simp [bug02SimOpsOk] at hSim
  | _, _, _ :: _, [], _, _, _, _, hSim, _ => by simp [bug02SimOpsOk] at hSim

private theorem wpOps_append_arm64 {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64} :
    ∀ (ops1 ops2 : List Op) (env : List Val) (k : List Val → SepProp),
      wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) (ops1 ++ ops2) env k =
      wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) ops1 env
        (fun env' => wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) ops2 env' k)
  | [], _, _, _ => rfl
  | op :: ops1, ops2, env, k => by
    simp only [List.cons_append, wpOps]
    congr 1; funext e; exact wpOps_append_arm64 ops1 ops2 e k

private theorem bug02_transfer_from_pqxdh_b9 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {args : List Val} :
    wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (pqxdhMutExt pl F kyberDecaps m)
        { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (pqxdhMutExt pl F kyberDecaps m) { tlsBase := 0#64 } pqxdhAccept_l2 ab
      post tailPost (fun o _ => onExit o) 9 args ⊢
    wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (bug02Ext pl F kyberDecaps m)
        { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (bug02Ext pl F kyberDecaps m) { tlsBase := 0#64 } bug02L2Fixed ab
      post tailPost (fun o _ => onExit o) 9 args := by
  let arch1 := progArch arm64V4Arch .erased MidProg.empty (pqxdhMutExt pl F kyberDecaps m)
    { tlsBase := 0#64 } (fun o _ => onExit o)
  let arch2 := progArch arm64V4Arch .erased MidProg.empty (bug02Ext pl F kyberDecaps m)
    { tlsBase := 0#64 } (fun o _ => onExit o)
  let wp2 : BlockId → List Val → SepProp :=
    wpBlockTerm arch2 .erased (bug02Ext pl F kyberDecaps m) { tlsBase := 0#64 } bug02L2Fixed ab
      post tailPost (fun o _ => onExit o)
  let b67Cont : List Val → SepProp := fun vs =>
    match bug02L2Fixed.blocks[43]? with
    | some b43 =>
      ∀ₛ env2 : List Val,
        ⌜vs = envGetList env2 [17, 16, 15, 14, 11, 13]⌝ -∗
        wpOps arch2 .erased (bug02Ext pl F kyberDecaps m) { tlsBase := 0#64 } ab (fun o _ => onExit o)
          (b43.ops.drop 16) env2
          (fun e2 => wpTerm arch2 .erased (bug02Ext pl F kyberDecaps m) 43 wp2 post tailPost b43.term e2)
    | none => sepTop
  let Φ : BlockId → List Val → SepProp := fun b vs =>
    if isB9Reach b then
      if b == 67 then b67Cont vs else wp2 b vs
    else sepTop
  have hInd := wpBlockTerm_ind arch1 .erased (pqxdhMutExt pl F kyberDecaps m) { tlsBase := 0#64 }
    pqxdhAccept_l2 ab post tailPost (fun o _ => onExit o) Φ (fun b vs => ?_) 9 args
  · exact hInd
  · by_cases hReach : isB9Reach b = true
    · simp only [Φ, hReach, ↓reduceIte]
      cases hBlk : pqxdhAccept_l2.blocks[b]? with
      | none =>
        simp only [wpBlockStep, hBlk]
        exact pure_sepConj_elim_left False.elim |> Entails.trans (by rw [sepConj_emp]; exact Entails.rfl)
      | some blk =>
        simp only [wpBlockStep, hBlk]
        change (emp ∗ _) ⊢ _
        rw [emp_sepConj]
        by_cases h67 : b = 67
        · subst h67
          simp only [beq_self_eq_true, ↓reduceIte, b67Cont]
          have hSim := bug02_b67_sim_ok
          rw [hBlk] at hSim
          cases h43 : bug02L2Fixed.blocks[43]? with
          | none => simp [h43] at hSim
          | some b43 =>
            simp only [h43, Bool.and_eq_true, beq_iff_eq] at hSim
            rcases hSim with ⟨hHd, hSimOps⟩
            cases hOps : blk.ops with
            | nil => simp [hOps] at hHd
            | cons op0 opsRest =>
              simp only [hOps, List.head?_cons, Option.some.injEq] at hHd
              subst hHd
              simp only [hOps, List.drop_succ_cons, List.drop_zero] at hSimOps
              refine sepForall_intro fun env2 => sepImp_intro ?_
              rw [sepConj_comm]
              refine pure_sepConj_elim_left fun hvs => ?_
              subst hvs
              -- Instantiate Op.undef (.int .w64) with Val.int .w64 0#64
              change (∀ₛ v : Val, ⌜v.ty = .int .w64⌝ -∗ _) ⊢ _
              refine Entails.trans (sepForall_elim _ (Val.int .w64 0#64))
                (Entails.trans (sepImp_pure_elim rfl) ?_)
              have hInitRel : EnvRel b43InitRho []
                  (Val.int .w64 0#64 :: (envGetList env2 [17, 16, 15, 14, 11, 13]).reverse) env2 := by
                refine ⟨fun i j hij => ?_, fun i hi => by simp [bug02IsZeroAt] at hi⟩
                match i with
                | 0 => simp [b43InitRho, bug02SimIdx] at hij
                | 1 => simp [b43InitRho, bug02SimIdx] at hij; subst hij; rfl
                | 2 => simp [b43InitRho, bug02SimIdx] at hij; subst hij; rfl
                | 3 => simp [b43InitRho, bug02SimIdx] at hij; subst hij; rfl
                | 4 => simp [b43InitRho, bug02SimIdx] at hij; subst hij; rfl
                | 5 => simp [b43InitRho, bug02SimIdx] at hij; subst hij; rfl
                | 6 => simp [b43InitRho, bug02SimIdx] at hij; subst hij; rfl
                | n + 7 => simp [b43InitRho, bug02SimIdx] at hij
              have hSimRes := wpOps_sim_rho (onExit := onExit) (pl := pl) (F := F)
                (kyberDecaps := kyberDecaps) (m := m) (ab := ab) (post := post)
                (tailPost := tailPost) (j44 := wp2 44)
                b43InitRho [] opsRest (b43.ops.drop 16)
                (Val.int .w64 0#64 :: (envGetList env2 [17, 16, 15, 14, 11, 13]).reverse) env2
                blk.term b43.term (by simpa [hOps] using hSimOps) hInitRel
              -- Align jump functions: blk.term is `br 44 _`, so Φ = (if · == 44 then wp2 44 else sepTop)
              have h44Reach : isB9Reach 44 = true := by decide
              have ht67 : blk.term = .br 44 [134, 133, 131, 130, 10, 7, 0, 13] := by
                have h := (by decide +kernel :
                  pqxdhAccept_l2.blocks[67]?.map V4Block.term =
                    some (.br 44 [134, 133, 131, 130, 10, 7, 0, 13]))
                rw [hBlk] at h; exact Option.some.inj h
              have ht43 : b43.term = .br 44 [144, 143, 141, 138, 10, 7, 0, 13] := by
                have h := (by decide +kernel :
                  bug02L2Fixed.blocks[43]?.map V4Block.term =
                    some (.br 44 [144, 143, 141, 138, 10, 7, 0, 13]))
                rw [h43] at h; exact Option.some.inj h
              refine Entails.trans (wpOps_mono_k ?_) (Entails.trans hSimRes (wpOps_mono_k ?_))
              · intro e1
                simp only [wpTerm, ht67, h44Reach, ↓reduceIte]
                exact Entails.rfl
              · intro e2
                simp only [wpTerm, ht43, beq_self_eq_true, ↓reduceIte]
                exact Entails.rfl
        · simp only [show (b == 67) = false from beq_false_of_ne h67]
          by_cases h43 : b = 43
          · subst h43
            have hPre := bug02_b43_prefix_ok
            rw [hBlk] at hPre
            cases h43b : bug02L2Fixed.blocks[43]? with
            | none => simp [h43b] at hPre
            | some b43 =>
              simp only [h43b, Bool.and_eq_true, beq_iff_eq] at hPre
              rcases hPre with ⟨⟨hTake, hNoHi⟩, hTerm43⟩
              refine Entails.trans ?_ (wpBlockTerm_unfold arch2 .erased
                (bug02Ext pl F kyberDecaps m) { tlsBase := 0#64 } bug02L2Fixed ab post tailPost
                (fun o _ => onExit o) 43 vs)
              simp only [wpBlockStep, h43b]
              change _ ⊢ (emp ∗ _)
              rw [emp_sepConj]
              rw [← List.take_append_drop 16 b43.ops, wpOps_append_arm64, hTake]
              refine wpOps_bug02_of_pqxdh blk.ops vs.reverse _ _ hNoHi fun e => ?_
              simp only [wpTerm, hTerm43, show isB9Reach 67 = true by decide,
                beq_self_eq_true, ↓reduceIte, b67Cont, h43b]
              refine Entails.trans (sepForall_elim _ e) (sepImp_pure_elim rfl)
          · have hall := List.all_eq_true.mp bug02_b9Reach_ok (blk, b)
              (by simp [List.mem_zipIdx_iff_getElem?, hBlk])
            simp only [hReach, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              show (b == 43) = false from beq_false_of_ne h43,
              show (b == 67) = false from beq_false_of_ne h67, Bool.or_false] at hall
            by_cases hDead : isPqDeadCallBlock b = true
            · simp only [hDead, ↓reduceIte, Bool.and_eq_true] at hall
              rcases hall with ⟨hDead1, hDead2⟩
              cases hBlk2 : bug02L2Fixed.blocks[b]? with
              | none => simp [hBlk2] at hDead2
              | some blk2 =>
                simp only [hBlk2] at hDead2
                refine Entails.trans ?_ (wpBlockTerm_unfold arch2 .erased
                  (bug02Ext pl F kyberDecaps m) { tlsBase := 0#64 } bug02L2Fixed ab post tailPost
                  (fun o _ => onExit o) b vs)
                simp only [wpBlockStep, hBlk2]
                change _ ⊢ (emp ∗ _)
                rw [emp_sepConj]
                exact Entails.trans (wpOps_pqxdh_dead_call blk.ops vs.reverse _ hDead1)
                  (wpOps_of_uninitBupd_false blk2.ops vs.reverse _ hDead2)
            · simp only [Bool.not_eq_true] at hDead
              simp only [hDead, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hall
              rcases hall with ⟨⟨⟨hEqBlk, hNoHi⟩, hNoSw⟩, hSuccs⟩
              refine Entails.trans ?_ (wpBlockTerm_unfold arch2 .erased
                (bug02Ext pl F kyberDecaps m) { tlsBase := 0#64 } bug02L2Fixed ab post tailPost
                (fun o _ => onExit o) b vs)
              simp only [wpBlockStep, hEqBlk]
              change _ ⊢ (emp ∗ _)
              rw [emp_sepConj]
              refine wpOps_bug02_of_pqxdh blk.ops vs.reverse _ _ hNoHi fun e => ?_
              -- Transfer wpTerm across identical terminator since every successor is in B9Reach \ {67}
              cases ht : blk.term with
              | br tgt targs =>
                have hs := List.all_eq_true.mp hSuccs tgt (by simp [v4TermSuccs, ht])
                simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
                simp only [wpTerm, hs.1, ↓reduceIte, beq_false_of_ne hs.2]
                exact Entails.rfl
              | condBr c tb ta fb fa =>
                have hst := List.all_eq_true.mp hSuccs tb (by simp [v4TermSuccs, ht])
                have hsf := List.all_eq_true.mp hSuccs fb (by simp [v4TermSuccs, ht])
                simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hst hsf
                simp only [wpTerm]
                refine sepConj_mono Entails.rfl ?_
                split
                · simp only [hst.1, ↓reduceIte, beq_false_of_ne hst.2]; exact Entails.rfl
                · simp only [hsf.1, ↓reduceIte, beq_false_of_ne hsf.2]; exact Entails.rfl
              | ret vals => exact Entails.rfl
              | unreachable => exact Entails.rfl
              | switch _ _ _ | tailCall _ _ _ | tailCallInd _ _ _ =>
                simp [ht] at hNoSw
    · simp only [Φ, Bool.eq_false_iff.mpr hReach, Bool.false_eq_true, ↓reduceIte]
      exact entails_sepTop _
where
  wpOps_mono_k {ext : Arm64EnvCtx} {ops : List Op} {env : List Val} {k1 k2 : List Val → SepProp}
      (hk : ∀ e, k1 e ⊢ k2 e) :
      wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) ops env k1 ⊢
      wpOps (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) ops env k2 := by
    induction ops generalizing env with
    | nil => exact hk env
    | cons op rest ih =>
      exact wpOp_mono (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 }
          (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } ab (fun _ _ h => h) op env (fun e => @ih e)

/-! ## 4. Atom Bridge Certification & Main Happy-Path `AbiCallOk` Theorem -/

private theorem bug02Fixed_atom_ok :
    checkArm64Atom bug02AcceptAtom bug02CcTableFixed bug02Accept_hints bug02L1Fixed = true := by
  decide +kernel

private theorem bug02_lowerSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded bug02AcceptAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug02AcceptAtom.id off = none) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr bug02AcceptAtom.id) ctx
      (machEnvCtx onExit ctx (bug02Ext pl F kyberDecaps m) (pqxdhMutStackOf m) .sysv)
      bug02Accept_cc (4944 + pqxdhAcceptSubStack m) .sysv
      (FrameChunksAbLayout bug02Accept_hints.frameSize bug02Accept_hints.chunks) bug02L2Fixed := by
  have hven : ctx ⊢ AtomVeneersLoaded bug02AcceptAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers hnoVen)
  have hframeEq : bug02Accept_hints.frameSize + pqxdhAcceptSubStack m =
      4944 + pqxdhAcceptSubStack m := rfl
  refine abiLowerSoundTermNoTpidrWith_raiseFn ?_
  rw [← hframeEq]
  refine arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit bug02AcceptAtom pl ctx
    bug02CcTableFixed bug02Accept_cc bug02Accept_hints bug02L1Fixed
    (machEnvCtx onExit ctx (bug02Ext pl F kyberDecaps m) (pqxdhMutStackOf m) .sysv)
    (pqxdhAcceptSubStack m) (fun d => pqxdhMutStackOf m d.sym)
    rfl
    (by intro l hl; dsimp only [Arm64Loc.aapcs64Preserved, bug02Accept_cc] at hl ⊢; simp_all)
    hcode hven bug02Fixed_atom_ok bug02Accept_no_tpidr
    (fun _ _ => Nat.le_refl _)
    (hCalls := ?_) (hDataRefs := ?_) (hSyms := ?_)
    (hTailTop := Or.inr (Or.inl (by decide)))
  · intro desc calleeCc sig spec hmem hlk hsig hcall
    dsimp only [bug02Accept_hints] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨rfl, ?_⟩ <;>
      · have hFn := ProofLib.Arm64.V5.machEnvCtx_fnSpecAt (ext := bug02Ext pl F kyberDecaps m)
          (stackOf := pqxdhMutStackOf m) (flavor := .sysv) hlk hsig hcall
        convert hFn using 2
        simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
          AtomSep.ObjLink.LinkPlacement.targetBase, bug02Ext,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rfl
  · intro desc hmem
    dsimp only [bug02Accept_hints] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    simp only [machEnvCtx, bug02Ext,
      AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  · intro desc hmem
    dsimp only [bug02Accept_hints] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;>
      (simp only [machEnvCtx, bug02Ext,
        AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl)

private theorem bug02_ab0_mod16 {ab : AllocaId → BitVec 64}
    (hab : FrameChunksAbLayout bug02Accept_hints.frameSize bug02Accept_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 :=
  PqxdhAcceptTail.ab0_mod16_of_pqxdh_layout hab

private theorem bug02_b1_absorbs_bupd :
    ProofLib.Core.V5.blockAbsorbsBupd bug02L2Fixed 2 1 false = true := by decide

private theorem bug02_b9_absorbs_bupd :
    ProofLib.Core.V5.blockAbsorbsBupd bug02L2Fixed 2 9 false = true := by decide

private theorem pqxdh_b14_absorbs_bupd :
    ProofLib.Core.V5.blockAbsorbsBupd pqxdhAccept_l2 2 14 false = true := by decide

/-- Straight-line happy-path `AbiCallOk` for `Natural/Bug02` `bug02AcceptAtom`
(`B0..B5` directly, then `B9..ret` transferred from `PqxdhAcceptTail` with
`secCap := 160`). -/
public theorem bug02_accept_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (hdecapsLen : ∀ dk ct,
      dk.length = 3168 → ct.length = 1568 → (kyberDecaps dk ct).length = 32)
    (hcode : ctx ⊢ CodeAtomLoaded bug02AcceptAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug02AcceptAtom.id off = none)
    (_hro400 : ctx ⊢ RODataAtomLoaded
      lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom pl)
    (_hro4d0 : ctx ⊢ RODataAtomLoaded cst16_off4d0Atom pl)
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
    (hcan : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.symAddr publicKeyIsCanonicalSym) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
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
    (happend : ∀ selfP otherP dq cap bs other pa sa,
      AbiCallOk onExit (pl.atomAddr vecAppendElementsAtom.id) ctx
        (vecAppendElementsSpec m.Heap m.Block selfP otherP dq cap bs other
          pa sa (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed))))
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail : Nat)
    (hhappy : Bug02HappyDom ourIdSk ourSpkKp theirIk theirEk
      kpkSec ctBs ourOpkKp) :
    AbiCallOk onExit (pl.atomAddr bug02AcceptAtom.id) ctx
      (pqxdhAcceptSpecOf true
        (bug02AcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk
          kpkSec ctBs ourOpkKp)
        m.Heap m.Block sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
        ourOpkKp selfSess physAvail slotsAvail
        pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed
        (4944 + pqxdhAcceptSubStack m)) := by
  rcases hhappy with
    ⟨hcanT, hdh1f, hdh2f, hdh3f, rfl, hkpk3168, ctRest, hctEq, hct1568⟩
  have hExt := bug02Ext_sound m F kyberDecaps halloc hdealloc hshim hcan hagr
    hdecaps hmemcpy hexp hext happend
  have hLower := bug02_lowerSound m F kyberDecaps hcode hnoVen
  refine pqxdh_v5_lift_accept_ok m (pl.atomAddr bug02AcceptAtom.id) bug02L2Fixed
    (bug02Ext pl F kyberDecaps m) (pqxdhMutStackOf m) bug02Accept_cc
    (FrameChunksAbLayout bug02Accept_hints.frameSize bug02Accept_hints.chunks)
    true
    (bug02AcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs none)
    sretPtr paramsPtr ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk
    kpkPub kpkSec ctBs none selfSess physAvail slotsAvail
    hExt hLower rfl (fun _ h => bug02_ab0_mod16 h) rfl rfl ?_
  intro sretBs ab hsretBs hab_bnd hab_mod16 hsretAl hsret104 hterm_imp hpa0 hsa0 retPost
  have hterm : Kyber1024DecapsTerminates kpkSec := hterm_imp rfl
  set dh1 := (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList
  have hdh1_len : dh1.length = 32 := (x25519Ref _ _).toList_length
  have hpa160 : mallocPhysCost 160 ≤ mallocPhysCost 192 := by decide
  have hsa160 : mallocSlotsCost 160 ≤ mallocSlotsCost 192 := by decide
  have hpa160_le : mallocPhysCost 160 ≤ physAvail := by
    unfold pqxdhAcceptPhysNeed at hpa0; omega
  have hsa160_le : mallocSlotsCost 160 ≤ slotsAvail := by
    unfold pqxdhAcceptSlotsNeed at hsa0; omega
  have heval_ok : bug02AcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk
      kpkSec ctBs none =
      .ok (pqxdhDeriveKeys F
        (((dh1 ++ (x25519Ref ourIdSk.bytes theirEk.bytes).toList) ++
          (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList) ++
          kyberDecaps kpkSec ctRest)) := by
    unfold bug02AcceptEval; rw [hcanT, hctEq]; dsimp only
    rw [show (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList =
          dh1 from rfl, hdh1f, hdh2f, hdh3f]
    simp [hct1568, hkpk3168]
  -- Extract rodata362 from ctx
  refine Entails.trans (sepConj_mono (intro_ro_pqxdhInfo_atom hro362) Entails.rfl) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id).toNat + 46 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun hro362Bnd => ?_
  let ro362 := ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
    .discarded pqxdhInfoBytes
  -- Drop ctx (already in hExt/hLower)
  refine Entails.trans (by sep_cancel :
    _ ⊢ ptsToUninit (ab 0) 4864 ∗ ptsTo sretPtr .full sretBs ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec none selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        m.Heap physAvail slotsAvail ∗ ro362) ?_
  -- Build PqxdhV5MutEnv for B9..ret on (pqxdhMutExt, pqxdhAccept_l2) with secCap = 160
  let e : PqxdhV5MutEnv ctx m F kyberDecaps
      (bug02AcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs none) := {
    ext := pqxdhMutExt pl F kyberDecaps m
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
    ourOpkKp := none
    selfSess := selfSess
    physAvail := physAvail
    slotsAvail := slotsAvail
    secCap := 160
    hsecCap := Or.inr rfl
    retPost := retPost
    extra := ro362
    hSymAddr := rfl
    hExtCalls := id
    hab_bnd := hab_bnd
    hab_mod16 := hab_mod16
    hsretAl := hsretAl
    hsret104 := hsret104
    hpa0 := hpa0
    hsa0 := hsa0
    hErrPost := fun err _ _ hErr _ _ => by rw [heval_ok] at hErr; cases hErr
    hOkPost := fun sec pa sa hOk hpa hsa => by
      dsimp only [retPost, matchGprList]
      rw [← hOk]
      refine Entails.trans ?_ (sepExists_intro _ pa)
      refine Entails.trans ?_ (sepExists_intro _ sa)
      exact AtomSep.pure_sepConj_intro_left ⟨hpa, hsa⟩ (by sep_perm)
  }
  have hab0_768 : (ab 0 + 768#64).toNat + 8 ≤ 2 ^ 64 := e.ab0_bnd 768 8 (by decide)
  -- Unfold wpFnTerm to wpBlockTerm at B0
  change _ ⊢ wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (bug02Ext pl F kyberDecaps m)
      { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased (bug02Ext pl F kyberDecaps m) { tlsBase := 0#64 } bug02L2Fixed ab
    (e.mc).post (e.mc).tailPost (fun o _ => onExit o) 0
    [Val.int .w64 sretPtr, Val.int .w64 paramsPtr]
  -- B0: is_canonical(theirEk)
  refine Entails.trans ?_ (wpBlockTerm_enter_from (by v4_reduce_l2_block : bug02L2Fixed.blocks[0]? = some _))
  dsimp only [RecipientParamsOwn]
  refine Entails.trans (by sep_perm :
    _ ⊢ (∃ₛ pad6 : List (BitVec 8), ⌜paramsPtr.toNat + 304 ≤ 2 ^ 64 ∧ pad6.length = 6⌝ ∗
      IdentityKeyPairAt paramsPtr dqP ourIk ourIdSk ∗ KeyPairAt (paramsPtr + 0x40#64) dqP ourSpkKp ∗
      IdentityKeyAt (paramsPtr + 0x80#64) dqP theirIk ∗ PublicKeyAt (paramsPtr + 0xa0#64) dqP theirEk ∗
      LibsignalBinary.Proofs.Protocol.DefsLayout.KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
      ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
      LibsignalBinary.Proofs.Protocol.Pqxdh1a.OptKeyPairAt (paramsPtr + 0xe8#64) dqP none ∗
      ptsToU8 (paramsPtr + 0x129#64) dqP (if selfSess then 1#8 else 0#8) ∗
      ptsTo (paramsPtr + 0x12a#64) dqP pad6) ∗ _) ?_
  refine sepExists_elim_left fun pad6 => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜paramsPtr.toNat + 304 ≤ 2 ^ 64 ∧ pad6.length = 6⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hpar304, hpad6⟩ => ?_
  have hPar160 : (paramsPtr + 0xa0#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0) 4864 ∗ _) ?_
  refine Entails.trans (sepConj_mono
    (Entails.trans (uninit_split (ab 0) 768 4096 (by decide))
      (sepConj_mono Entails.rfl (uninit_split (ab 0 + 768#64) 8 4088 (by decide))))
    Entails.rfl) ?_
  prog_steps_block
  have hCallCan : (bug02Ext pl F kyberDecaps m).calls 0 1 (isCanonV4Spec 1 (paramsPtr + 0xa0#64) dqP theirEk) :=
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, ⟨paramsPtr + 0xa0#64, dqP, theirEk⟩, rfl⟩)))))))))
  prog_ext_call! hCallCan => canRet
  refine Entails.trans (by sep_perm : _ ⊢ ⌜canRet.truncate 32 = if publicKeyIsCanonicalPure theirEk then 1#32 else 0#32⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun hcanRet => ?_
  have hcanBr : ((canRet &&& 1#64) == 0#64) = false := by
    rw [bv64_and1_of_trunc32 canRet _ hcanRet, hcanT]; rfl
  prog_steps_block
  simp only [hcanBr, Bool.false_eq_true, ↓reduceIte]
  -- Absorb |==> from forget_b0_stack into B1
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0) 768 ∗ ptsTo (ab 0 + 768#64) .full (leBytes64 0#64) ∗
         ptsToUninit (ab 0 + 776#64) 4088) ∗ _) ?_
  refine Entails.trans (sepConj_mono (forget_b0_stack (ab 0)) Entails.rfl) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine Entails.trans (bupd_mono ?_)
    (wpBlockTerm_bupd_of_absorbs_false (A := arm64V4Arch) bug02_b1_absorbs_bupd)
  -- B1: noAllocShim + alloc(160, 1)
  refine Entails.trans ?_ (wpBlockTerm_enter_from (by v4_reduce_l2_block : bug02L2Fixed.blocks[1]? = some _))
  have hCallShim : (bug02Ext pl F kyberDecaps m).calls 1 2 (noAllocShimV4Spec 2) :=
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))))))))
  prog_ext_call! hCallShim => _
  prog_steps_block
  have hCallAlloc : (bug02Ext pl F kyberDecaps m).calls 2 3 (rdlAllocV4Spec 3 m.Heap m.Block physAvail slotsAvail) :=
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, ⟨physAvail, slotsAvail⟩, rfl⟩)))))))
  prog_ext_call! hCallAlloc => secBuf
  simp only [show (160#64).toNat = 160 from rfl]
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜secBuf ≠ 0#64 ∧ secBuf.toNat % 16 = 0 ∧ secBuf.toNat + 160 ≤ Arm64.USER_VA_LIMIT ∧
          secBuf.toNat + 160 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hsecNe, _, _, hsecBnd⟩ => ?_
  prog_steps_block
  simp only [hsecNe, beq_iff_eq, ↓reduceIte]
  -- B2: write Vec header (160, secBuf, 0) + DH1 calcAgr
  set pa1 := physAvail - mallocPhysCost 160
  set sa1 := slotsAvail - mallocSlotsCost 160
  have hpa1_32 : mallocPhysCost 32 ≤ pa1 := by
    unfold pqxdhAcceptPhysNeed at hpa0; omega
  have hsa1_32 : mallocSlotsCost 32 ≤ sa1 := by
    unfold pqxdhAcceptSlotsNeed at hsa0; omega
  refine Entails.trans ?_ (wpBlockTerm_enter_from (by v4_reduce_l2_block : bug02L2Fixed.blocks[2]? = some _))
  -- Split ab 0 into 8, 8, 8, 8, 24 (sret at +32), 4808
  have hSplit : ptsToUninit (ab 0) 4864 ⊢
      ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
      ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 24 ∗ ptsToUninit (ab 0 + 56#64) 4808 := by
    have h1 := uninit_split (ab 0) 8 4856 (by decide)
    have h2 := uninit_split (ab 0 + 8#64) 8 4848 (by decide)
    have h3 := uninit_split (ab 0 + 16#64) 8 4840 (by decide)
    have h4 := uninit_split (ab 0 + 24#64) 8 4832 (by decide)
    have h5 := uninit_split (ab 0 + 32#64) 24 4808 (by decide)
    simp only [bv64_add_add] at h2 h3 h4 h5
    exact Entails.trans h1 (sepConj_mono Entails.rfl (Entails.trans h2 (sepConj_mono Entails.rfl
      (Entails.trans h3 (sepConj_mono Entails.rfl (Entails.trans h4 (sepConj_mono Entails.rfl h5)))))))
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0) 4864 ∗ _) ?_
  refine Entails.trans (sepConj_mono hSplit Entails.rfl) ?_
  -- Expose ourSpkKp.privateKey at paramsPtr + 0x60 and theirIk.publicKey at paramsPtr + 0x80
  dsimp only [KeyPairAt, IdentityKeyAt]
  have hsp1_eq : (paramsPtr + 0x40#64) + 32#64 = paramsPtr + 0x60#64 := by bv_omega
  rw [hsp1_eq]
  have hab32_24 : (ab 0 + 32#64).toNat + 24 ≤ 2 ^ 64 := e.ab0_bnd 32 24 (by decide)
  have hab8_8 : (ab 0 + 8#64).toNat + 8 ≤ 2 ^ 64 := e.ab0_bnd 8 8 (by decide)
  have hab16_8 : (ab 0 + 16#64).toNat + 8 ≤ 2 ^ 64 := e.ab0_bnd 16 8 (by decide)
  have hab24_8 : (ab 0 + 24#64).toNat + 8 ≤ 2 ^ 64 := e.ab0_bnd 24 8 (by decide)
  prog_steps_block
  have hCallAgr : (bug02Ext pl F kyberDecaps m).calls 3 4
      (calcAgrV4Spec 4 m (ab 0 + 32#64) (paramsPtr + 0x60#64) (paramsPtr + 0x80#64)
        dqP dqP ourSpkKp.privateKey theirIk.publicKey pa1 sa1) :=
    .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, ⟨ab 0 + 32#64, paramsPtr + 0x60#64,
      paramsPtr + 0x80#64, dqP, dqP, ourSpkKp.privateKey, theirIk.publicKey, pa1, sa1⟩, rfl⟩))))))
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 32#64) 24 ∗ PrivateKeyAt (paramsPtr + 0x60#64) dqP ourSpkKp.privateKey ∗
         PublicKeyAt (paramsPtr + 0x80#64) dqP theirIk.publicKey ∗ m.Heap pa1 sa1) ∗ _) ?_
  refine Entails.trans (sepConj_mono
    (show ptsToUninit (ab 0 + 32#64) 24 ∗ PrivateKeyAt (paramsPtr + 0x60#64) dqP ourSpkKp.privateKey ∗
        PublicKeyAt (paramsPtr + 0x80#64) dqP theirIk.publicKey ∗ m.Heap pa1 sa1 ⊢
        (calcAgrV4Spec 4 m (ab 0 + 32#64) (paramsPtr + 0x60#64) (paramsPtr + 0x80#64)
          dqP dqP ourSpkKp.privateKey theirIk.publicKey pa1 sa1).pre
          [Val.int .w64 (paramsPtr + 0x60#64), Val.int .w64 (paramsPtr + 0x80#64), Val.int .w64 (ab 0 + 32#64)] from
      AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, rfl, hab32_24, hpa1_32, hsa1_32⟩ Entails.rfl)
    Entails.rfl) ?_
  prog_ext_call hCallAgr
  · exact Entails.rfl
  intro rets
  cases rets with
  | cons _ _ =>
    dsimp only [calcAgrV4Spec, ProofLib.Arm64.V5.mkV4SretSpec, mkV4GprSpec, matchGprList]
    exact pure_sepConj_elim_left False.elim
  | nil =>
  dsimp only [calcAgrV4Spec, ProofLib.Arm64.V5.mkV4SretSpec, mkV4GprSpec, matchGprList,
    List.reverse, List.reverseAux]
  -- Unpack CurveAgreementResultOwn (dh1 != 0)
  dsimp only [CurveAgreementResultOwn]
  rw [show (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList = dh1 from rfl, hdh1f]
  simp only [Bool.false_eq_true, ↓reduceIte]
  dsimp only [RustBoxSliceOwn]
  rw [hdh1_len]
  simp only [show (32 : Nat) ≠ 0 by decide, ↓reduceIte]
  refine Entails.trans (by sep_perm :
    _ ⊢ (∃ₛ dh1Buf : BitVec 64,
      ⌜(ab 0 + 32#64 + 8#64).toNat + 16 ≤ 2 ^ 64 ∧ 32 < 2 ^ 63 ∧
        dh1Buf ≠ 0#64 ∧ dh1Buf.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToU64 (ab 0 + 32#64 + 8#64) .full dh1Buf ∗
      ptsToU64 ((ab 0 + 32#64 + 8#64) + 8#64) .full (BitVec.ofNat 64 32) ∗
      ptsTo dh1Buf .full dh1 ∗ m.Block dh1Buf 32) ∗ _) ?_
  refine sepExists_elim_left fun dh1Buf => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜(ab 0 + 32#64 + 8#64).toNat + 16 ≤ 2 ^ 64 ∧ 32 < 2 ^ 63 ∧
      dh1Buf ≠ 0#64 ∧ dh1Buf.toNat + 32 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨_, _, hdh1Ne, hdh1Bnd⟩ => ?_
  simp only [bv64_add_add, show (32#64 + 8#64 : BitVec 64) = 40#64 from rfl,
    show (40#64 + 8#64 : BitVec 64) = 48#64 from rfl]
  prog_steps_block
  -- B3 -> B4 -> B5
  refine Entails.trans ?_ (wpBlockTerm_enter_from (by v4_reduce_l2_block : bug02L2Fixed.blocks[3]? = some _))
  prog_steps_block
  refine Entails.trans ?_ (wpBlockTerm_enter_from (by v4_reduce_l2_block : bug02L2Fixed.blocks[4]? = some _))
  prog_steps_block
  refine Entails.trans ?_ (wpBlockTerm_enter_from (by v4_reduce_l2_block : bug02L2Fixed.blocks[5]? = some _))
  -- Split secBuf (160) -> 32 + 128 for memcpy
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit secBuf 160 ∗ _) ?_
  refine Entails.trans (sepConj_mono (uninit_split secBuf 32 128 (by decide)) Entails.rfl) ?_
  prog_steps_block
  have hCallMcpy : (bug02Ext pl F kyberDecaps m).calls 4 5 (memcpyV4Spec 5 .full dh1 32) :=
    .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, ⟨.full, dh1, 32⟩, rfl⟩)))))
  have hsec32 : secBuf.toNat + 32 ≤ 2 ^ 64 := by omega
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit secBuf 32 ∗ ptsTo dh1Buf .full dh1) ∗ _) ?_
  refine Entails.trans (sepConj_mono
    (show ptsToUninit secBuf 32 ∗ ptsTo dh1Buf .full dh1 ⊢
        (memcpyV4Spec 5 .full dh1 32).pre
          [Val.int .w64 secBuf, Val.int .w64 dh1Buf, Val.int .w64 32#64] from
      AtomSep.pure_sepConj_intro_left ⟨rfl, hdh1_len, hsec32, hdh1Bnd⟩ Entails.rfl)
    Entails.rfl) ?_
  prog_ext_call hCallMcpy
  · exact Entails.rfl
  intro mcpyRets
  cases mcpyRets with
  | nil =>
    dsimp only [memcpyV4Spec, mkV4GprSpec, matchGprList]
    exact pure_sepConj_elim_left False.elim
  | cons r0 rt =>
    cases rt with
    | cons _ _ =>
      dsimp only [memcpyV4Spec, mkV4GprSpec, matchGprList]
      cases r0 <;> try exact pure_sepConj_elim_left False.elim
      rename_i wr _; cases wr <;> exact pure_sepConj_elim_left False.elim
    | nil =>
      cases r0 with
      | int wr _ =>
        cases wr with
        | w64 =>
          dsimp only [memcpyV4Spec, mkV4GprSpec, matchGprList]
          prog_steps_block
          -- Forget dh1Buf bytes before dealloc
          set pa2 := pa1 - mallocPhysCost 32
          set sa2 := sa1 - mallocSlotsCost 32
          refine Entails.trans (by sep_perm : _ ⊢ ptsTo dh1Buf .full dh1 ∗ _) ?_
          refine Entails.trans (sepConj_mono (forget_ptsTo dh1Buf dh1 32 hdh1_len) Entails.rfl) ?_
          refine Entails.trans (bupd_frame_r _ _) ?_
          have hCallDealloc : (bug02Ext pl F kyberDecaps m).calls 5 6 (deallocV4Spec 6 m.Heap m.Block dh1Buf 32 pa2 sa2) :=
            .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, ⟨dh1Buf, 32, pa2, sa2⟩, rfl⟩))))
          -- Absorb |==> into dealloc call
          refine Entails.trans (bupd_mono ?_) wpOps_call_bupd_elim
          refine Entails.trans (by sep_perm :
            _ ⊢ (ptsToUninit dh1Buf 32 ∗ m.Block dh1Buf 32 ∗ m.Heap pa2 sa2) ∗ _) ?_
          refine Entails.trans (sepConj_mono
            (show ptsToUninit dh1Buf 32 ∗ m.Block dh1Buf 32 ∗ m.Heap pa2 sa2 ⊢
                (deallocV4Spec 6 m.Heap m.Block dh1Buf 32 pa2 sa2).pre
                  [Val.int .w64 dh1Buf, Val.int .w64 32#64, Val.int .w64 1#64] from
              AtomSep.pure_sepConj_intro_left ⟨rfl, hdh1Ne⟩ Entails.rfl)
            Entails.rfl) ?_
          prog_ext_call hCallDealloc
          · exact Entails.rfl
          intro deallocRets
          cases deallocRets with
          | cons _ _ =>
            dsimp only [deallocV4Spec, mkV4GprSpec, matchGprList]
            exact pure_sepConj_elim_left False.elim
          | nil =>
          dsimp only [deallocV4Spec, mkV4GprSpec, matchGprList]
          -- Forget ab0+32..56 and merge back to stackLive secBuf 32#64, then transfer B9 from pqxdhAccept_l2!
          refine Entails.trans (by sep_perm :
            _ ⊢ (ptsToU64 (ab 0 + 32#64) .full 0#64 ∗ ptsToU64 (ab 0 + 40#64) .full dh1Buf ∗
                 ptsToU64 (ab 0 + 48#64) .full 32#64) ∗ _) ?_
          refine Entails.trans (sepConj_mono (by
            have hf24 := forget_dh_sret24 (ab 0 + 32#64) 0#64 dh1Buf 32#64
            simp only [bv64_add_add, show (32#64 + 8#64 : BitVec 64) = 40#64 from rfl,
              show (32#64 + 16#64 : BitVec 64) = 48#64 from rfl] at hf24; exact hf24) Entails.rfl) ?_
          refine Entails.trans (bupd_frame_r _ _) ?_
          refine Entails.trans (bupd_mono ?_)
            (wpBlockTerm_bupd_of_absorbs_false (A := arm64V4Arch) bug02_b9_absorbs_bupd)
          -- Merge ab 0 + 32 (24) + ab 0 + 56 (4808) -> ab 0 + 32 (4832), then apply transfer!
          refine Entails.trans (by sep_perm :
            _ ⊢ (ptsToUninit (ab 0 + 32#64) 24 ∗ ptsToUninit (ab 0 + 56#64) 4808) ∗ _) ?_
          refine Entails.trans (sepConj_mono (by
            have hm := uninit_merge (ab 0 + 32#64) 24 4808 (by decide)
            simp only [bv64_add_add, show (32#64 + 24#64 : BitVec 64) = 56#64 from rfl] at hm; exact hm) Entails.rfl) ?_
          refine Entails.trans ?_ (bug02_transfer_from_pqxdh_b9 (onExit := onExit) (pl := pl)
            (F := F) (kyberDecaps := kyberDecaps) (m := m) (ab := ab)
            (post := (e.mc).post) (tailPost := (e.mc).tailPost))
          -- Now on (pqxdhMutExt, pqxdhAccept_l2) at B9! Apply pqxdh_v5_b9_to_b14 -> pqxdh_v5_b14_to_b28 -> pqxdh_v5_b37_to_ret!
          -- Expose ourIdSk at paramsPtr + 32 (from IdentityKeyPairAt) and theirEk at paramsPtr + 160
          dsimp only [IdentityKeyPairAt]
          have hpa2_32 : mallocPhysCost 32 ≤ pa2 := by
            unfold pqxdhAcceptPhysNeed at hpa0; omega
          have hsa2_32 : mallocSlotsCost 32 ≤ sa2 := by
            unfold pqxdhAcceptSlotsNeed at hsa0; omega
          have hB9 := pqxdh_v5_b9_to_b14 e pqxdhAccept_l2 (fun _ _ => rfl)
            secBuf dh1 pa2 sa2
            (ptsTo sretPtr .full sretBs ∗ m.Block secBuf 160 ∗
              PublicKeyAt paramsPtr dqP ourIk.publicKey ∗
              PublicKeyAt (paramsPtr + 0x40#64) dqP ourSpkKp.publicKey ∗
              PrivateKeyAt (paramsPtr + 0x60#64) dqP ourSpkKp.privateKey ∗
              PublicKeyAt (paramsPtr + 0x80#64) dqP theirIk.publicKey ∗
              LibsignalBinary.Proofs.Protocol.DefsLayout.KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
              ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
              LibsignalBinary.Proofs.Protocol.Pqxdh1a.OptKeyPairAt (paramsPtr + 0xe8#64) dqP none ∗
              ptsToU8 (paramsPtr + 0x129#64) dqP (if selfSess then 1#8 else 0#8) ∗
              ptsTo (paramsPtr + 0x12a#64) dqP pad6 ∗
              RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗ ro362)
            (by dsimp only [e]; omega) (by dsimp only [e]; exact hsecBnd) hpa2_32 hsa2_32
            (fun h => by dsimp only [PqxdhV5MutEnv.dh2, e] at h; rw [hdh2f] at h; cases h)
            (fun _ => ?_)
          · rw [hdh1_len] at hB9
            refine Entails.trans ?_ hB9
            dsimp only [PqxdhV5MutEnv.stackLive, e, ptsToU64, IdentityKeyAt, RustBoxSliceOwn]
            simp only [show (24 + 4808 : Nat) = 4832 from rfl,
              show ∀ v : BitVec 64, Val.encodeLE .w64 (.int .w64 v) = leBytes64 v from fun _ => rfl]
            sep_cancel
          · refine Entails.trans (bupd_mono ?_)
              (wpBlockTerm_bupd_of_absorbs_false (A := arm64V4Arch) pqxdh_b14_absorbs_bupd)
            set pa3 := pa2 - mallocPhysCost 32
            set sa3 := sa2 - mallocSlotsCost 32
            have hpa3_32 : mallocPhysCost 32 ≤ pa3 := by
              unfold pqxdhAcceptPhysNeed at hpa0; omega
            have hsa3_32 : mallocSlotsCost 32 ≤ sa3 := by
              unfold pqxdhAcceptSlotsNeed at hsa0; omega
            have hdh2_len : e.dh2.length = 32 := (x25519Ref _ _).toList_length
            have hB14 := pqxdh_v5_b14_to_b28 e pqxdhAccept_l2 (fun _ _ => rfl)
              secBuf (dh1 ++ e.dh2) pa3 sa3
              (ptsTo sretPtr .full sretBs ∗ m.Block secBuf 160 ∗
                PublicKeyAt paramsPtr dqP ourIk.publicKey ∗
                PrivateKeyAt (paramsPtr + 32#64) dqP ourIdSk ∗
                PublicKeyAt (paramsPtr + 0x40#64) dqP ourSpkKp.publicKey ∗
                PublicKeyAt (paramsPtr + 0x80#64) dqP theirIk.publicKey ∗
                LibsignalBinary.Proofs.Protocol.DefsLayout.KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
                ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
                ptsToU8 (paramsPtr + 0x129#64) dqP (if selfSess then 1#8 else 0#8) ∗
                ptsTo (paramsPtr + 0x12a#64) dqP pad6 ∗
                RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗ ro362)
              (by dsimp only [e]; simp [hdh1_len]) (by dsimp only [e]; exact hsecBnd)
              hpa3_32 hsa3_32
              (fun h => by dsimp only [PqxdhV5MutEnv.dh3, e] at h; rw [hdh3f] at h; cases h)
              (fun _ _ => ?_)
              (fun _ _ h => by dsimp only [e] at h; cases h)
            · refine Entails.trans ?_ hB14
              sep_perm
            · set pa4 := pa3 - mallocPhysCost 32
              set sa4 := sa3 - mallocSlotsCost 32
              have hdh3_len : e.dh3.length = 32 := (x25519Ref _ _).toList_length
              have hB37 := pqxdh_v5_b37_to_ret e hdecapsLen sretBs hsretBs secBuf
                ((dh1 ++ e.dh2) ++ e.dh3) pa4 sa4
                (Or.inl (by dsimp only [e]; simp [hdh1_len]))
                (by dsimp only [e, pa4, pa3, pa2, pa1]; unfold pqxdhAcceptPhysNeed at hpa0 ⊢; omega)
                (by dsimp only [e, sa4, sa3, sa2, sa1]; unfold pqxdhAcceptSlotsNeed at hsa0 ⊢; omega)
                (by dsimp only [pa4, pa3, pa2, pa1]; unfold pqxdhAcceptPhysNeed at hpa0; omega)
                (by dsimp only [sa4, sa3, sa2, sa1]; unfold pqxdhAcceptSlotsNeed at hsa0; omega)
                hsecNe (by dsimp only [e]; exact hsecBnd) hro362Bnd
                Entails.rfl
                (fun err herr => by
                  have hct : e.ctBs = 8#8 :: ctRest := hctEq
                  rw [hct] at herr
                  simp [hct1568] at herr)
                (fun ctRest' hct' hct1568' => by
                  have hct : e.ctBs = 8#8 :: ctRest := hctEq
                  have hcr : ctRest' = ctRest := by rw [hct] at hct'; cases hct'; rfl
                  subst hcr
                  exact ⟨hterm, heval_ok⟩)
              refine Entails.trans ?_ hB37
              -- Repack RecipientParamsOwn via pqxdh_repack_params_outer
              have hRepack := pqxdh_repack_params_outer m.Block paramsPtr ctBoxPtr dqP
                ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec pad6 none selfSess hpar304 hpad6
              have hLen96 : ((dh1 ++ e.dh2) ++ e.dh3).length = 96 := by simp [hdh1_len, hdh2_len, hdh3_len]
              have hSub96 : e.secCap - ((dh1 ++ e.dh2) ++ e.dh3).length = 64 := by dsimp only [e]; rw [hLen96]
              rw [hSub96, hLen96]
              dsimp only [PqxdhV5MutEnv.paramsAndCt, e]
              refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                  (sepConj_mono Entails.rfl (sepConj_mono (sepConj_mono hRepack Entails.rfl) Entails.rfl)))))))
              dsimp only [IdentityKeyPairAt, KeyPairAt, IdentityKeyAt]
              rw [hsp1_eq]
              refine Entails.trans
                (AtomSep.pure_sepConj_intro_left (by omega : paramsPtr.toNat + 64 ≤ 2 ^ 64)
                  (AtomSep.pure_sepConj_intro_left (by bv_omega : (paramsPtr + 64#64).toNat + 64 ≤ 2 ^ 64)
                    Entails.rfl)) ?_
              sep_perm
        | _ =>
          dsimp only [memcpyV4Spec, mkV4GprSpec, matchGprList]
          exact pure_sepConj_elim_left False.elim
      | _ =>
        dsimp only [memcpyV4Spec, mkV4GprSpec, matchGprList]
        exact pure_sepConj_elim_left False.elim

end BugInjection.Proofs.Computational.Tier1a.Bug02Accept
