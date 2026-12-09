/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHkdf1 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynPqxdh.AcceptDefs
public import BugInjection.Proofs.Computational.SynPqxdh.Bug10AcceptDecomp
import BugInjection.Proofs.Computational.SynPqxdh.AcceptVDecHelpers
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.AbiBridge
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand
import LibsignalBinary.Proofs.Protocol.Pqxdh3VDecBase
import LibsignalBinary.Proofs.Protocol.SessionClone0
import GeneratedLean.ProtocolAtoms

/-!
# Straight-Line VDec Proof of `Synthetic/Bug10` `<Pqxdh as Handshake>::accept` (`SynPqxdh.Bug10Accept`)

Verifies the happy-path `AbiCallOk` contract (`bug10_pqxdh_accept_atom_ok` and
`bug10_pqxdh_accept_sym_ok`) for `synthetic-pqxdh-kem-ss-omitted`'s 1576-byte `Pqxdh::accept`
under `bug10AcceptPre`, proving that the mutated binary decapsulates Kyber-1024 and discards
the shared secret `ss`, passing only the 128-byte `0xff^32 ‖ dh1 ‖ dh2 ‖ dh3` buffer to
`hkdf::extract`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynPqxdh.Bug10Accept

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  pers_dup sepConj_assoc sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Common (fpInv recoverXEven edSmul)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpy_uninit_sym_ok memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec
)
open VerifiedLibraries.RustStd (rustAllocSym rustDeallocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.HKDF (hkdfExpand)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.Top (runtime_satisfies)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolPqxdhCanonPlacement ProtocolCoreCtx ProtocolCryptoCtx
  ProtocolMergedRoCtx kyber1024DecapsulateSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustBoxSliceOwn KemKeyPairOwn ChainKeyAt PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt IdentityKeyPairAt
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (EdPointRep ProtocolExtCrypto)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  publicKeyIsCanonicalAtom publicKeyIsCanonicalPure publicKeyIsCanonicalSpec
  kyberDecapsTermCallSpec hkdfExpandMultiInfoAtom hkdfExpandMultiInfoSpec ProtocolExtSupplement
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  privateKeyCalculateAgreementSym CurveAgreementResultOwn
  privateKeyCalculateAgreementSpec private_key_calculate_agreement_sym_ok
)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (
  HmacSha256At HmacSha256Own hmacSha256Bytes hmacSha256Bytes_length
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  HkdfSaltMem hkdfExtractAtom hkdfExtractSpec hkdfExtractRawBytes
  hkdfExtractRawBytes_length hkdf_extract_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand (hkdf_expand_multi_info_atom_ok)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  pqxdhAcceptSym publicKeyIsCanonicalSym OptKeyPairAt HandshakeKeysAt RecipientParamsOwn
  pqxdhInfoBytes pqxdhDeriveKeys hkdfExpand_96_length pqxdhBobPreDecapsOk
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  PqxdhAcceptResultOwn dealloc_no_refund_ok
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
open LibsignalBinary.Proofs.Protocol.Pqxdh3VDecBase (
  uninit_split uninit_merge uninit_merge_off forget_ptsTo forget_u64
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp)
open BugInjection.Proofs.Computational.SynPqxdh.AcceptDefs (
  bug10AcceptPre bug10AcceptEval bug10AcceptEval_of_pre bug10PreDecapsOk_of_pre pqxdhAcceptSpecWith
)
open BugInjection.Proofs.Computational.SynPqxdh.AcceptVDecHelpers (
  orr_one_of_align16 ff32_eq_qpair split_hmac144_9_single split_uninit144_9
  split_sret104 split_okm96 pack_sret_ok intro_ro_pqxdhInfo_atom abiCallOk_absorb_ctx
)
open BugInjection.Proofs.Computational.SynPqxdh.Bug10AcceptDecomp (
  bug10PqxdhAcceptMachCFG bug10PqxdhAcceptHints bug10PqxdhAcceptIR
  bug10PqxdhAccept_decompiled bug10PqxdhAccept_all64 bug10PqxdhAccept_noVen
)
open VDec.IR (CalleeEnv IRCallSpec IRReachesCore Val)
open VDec.Lift (
  calleeEnvOfList calleeAbiEnv_ofList CalleeAbiEnv
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_abi_sret calleeEntryOk_data
  abiCallSpec abiCallSpecSret
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
)

attribute [local irreducible] fpInv recoverXEven edSmul
attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

abbrev bug10PqxdhAcceptAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom

/-! ## 1. Callee Environment (`bug10AcceptCallees` & `bug10AcceptCallees_ok`) -/

private def bug10AcceptCallees {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) : CalleeEnv :=
  calleeEnvOfList pl bug10PqxdhAcceptMachCFG.symSigs [
    fun s => ∃ pa sa : Nat,
      s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed),
    fun s => ∃ (ptr : BitVec 64) (req pa sa : Nat),
      s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => ∃ (pkPtr : BitVec 64) (dq : Dfrac) (pk : PublicKey),
      s = abiCallSpec 1 1 (publicKeyIsCanonicalSpec pkPtr dq pk),
    fun s => ∃ (sretPtr skPtr pkPtr : BitVec 64) (dqSk dqPk : Dfrac)
        (sk : PrivateKey) (pk : PublicKey) (pa sa : Nat),
      s = abiCallSpecSret 2 0
        (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa),
    fun s => ∃ (skPtr ctPtr outPtr : BitVec 64) (dqSk dqCt : Dfrac) (sk ct : List (BitVec 8)),
      s = abiCallSpecSret 2 0
        (kyberDecapsTermCallSpec kyberDecaps 65536 skPtr ctPtr outPtr dqSk dqCt sk ct),
    fun s => ∃ (dq : Dfrac) (src : List (BitVec 8)),
      s = abiCallSpec 3 1 (memcpyUninitSpec dq src),
    fun _ => False,
    fun s => ∃ (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64)
        (dqHkdf dqCell dqInfo : Dfrac) (prk info : List (BitVec 8)) (okmLen pa sa : Nat),
      s = abiCallSpec 4 1 (hkdfExpandMultiInfoSpec F (m.Heap pa sa)
        hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen),
    fun s => ∃ (outPtr saltPtr ikmPtr : BitVec 64) (dqSalt dqIkm : Dfrac)
        (salt? : Option (List (BitVec 8))) (ikm : List (BitVec 8)) (pa sa : Nat),
      s = abiCallSpec 5 1 (hkdfExtractSpec F (m.Heap pa sa)
        outPtr saltPtr ikmPtr dqSalt dqIkm salt? ikm),
    fun _ => False, fun _ => False, fun _ => False, fun _ => False
  ]

private theorem bug10AcceptCallees_symAddr_13 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) :
    (bug10AcceptCallees pl F kyberDecaps m).symAddr 13 =
      pl.atomAddr
        CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId := by
  simp [bug10AcceptCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, bug10PqxdhAcceptMachCFG,
    AtomSep.ObjLink.LinkPlacement.targetBase]

private theorem bug10AcceptCallees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {Rep : EdPointRep}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hnoVen : ∀ off, pl.veneerAt bug10PqxdhAcceptAtom.id off = none)
    (haddr_exp : pl.atomAddr
      CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId =
      pl.atomAddr hkdfExpandMultiInfoAtom.id)
    (haddr_ext : pl.atomAddr
      CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId =
      pl.atomAddr hkdfExtractAtom.id)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk)) :
    CalleeAbiEnv onExit bug10PqxdhAcceptAtom pl ctx (pqxdhAcceptSubStack m)
      bug10PqxdhAcceptMachCFG.symSigs (bug10AcceptCallees pl F kyberDecaps m)
      bug10PqxdhAcceptMachCFG.sretSyms := by
  have hnv : ∀ {sym},
      ∀ r ∈ bug10PqxdhAcceptAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.target = sym →
        pl.veneerAt bug10PqxdhAcceptAtom.id r.offset = none :=
    fun {_} => bug10PqxdhAccept_noVen pl (fun off _ => hnoVen off)
  have hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
    fun dq srcBs =>
      AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
        (memcpy_uninit_sym_ok dq srcBs hpl.runtime.sym_memcpy)
  apply calleeAbiEnv_ofList; intro i sym hget
  match i with
  | 0 =>
    cases hget
    exact calleeEntryOk_abi (symId := 0) (symName := rustAllocSym) rfl hnv
      fun _ ⟨pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [rdlAllocSpec, pqxdhAcceptSubStack]; omega,
          rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm⟩
  | 1 =>
    cases hget
    exact calleeEntryOk_abi (symId := 1) (symName := rustDeallocSym) rfl hnv
      fun _ ⟨ptr, req, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [freeBlockNoRefundSpec, pqxdhAcceptSubStack]; omega,
          dealloc_no_refund_ok m ptr req pa sa hpl hrt hm⟩
  | 2 =>
    cases hget
    exact calleeEntryOk_abi (symId := 2) (symName := rustNoAllocShimSym) rfl hnv
      fun _ hs =>
        ⟨_, hs, {}, by dsimp only [rustNoAllocShimSpec, pqxdhAcceptSubStack]; omega,
          rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt⟩
  | 3 =>
    cases hget
    exact calleeEntryOk_abi (symId := 3) (symName := publicKeyIsCanonicalSym) rfl hnv
      fun _ ⟨pkPtr, dq, pk, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [publicKeyIsCanonicalSpec, pqxdhAcceptSubStack]; omega,
          by rw [show pl.symAddr publicKeyIsCanonicalSym = pl.atomAddr publicKeyIsCanonicalAtom.id
                from hplCanon.sym_22]
             exact hcanon pkPtr dq pk⟩
  | 4 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 4) (symName := privateKeyCalculateAgreementSym) rfl hnv
      fun _ ⟨sretPtr, skPtr, pkPtr, dqSk, dqPk, sk, pk, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [privateKeyCalculateAgreementSpec, pqxdhAcceptSubStack]; omega,
          private_key_calculate_agreement_sym_ok m sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa
            hpl (runtime_satisfies hpl.runtime) hextCrypto hcore hro hrt hm
            hextSupp.subtle_black_box_dalek_ok⟩
  | 5 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 5) (symName := kyber1024DecapsulateSym) rfl hnv
      fun _ ⟨skPtr, ctPtr, outPtr, dqSk, dqCt, sk, ct, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [kyberDecapsTermCallSpec, pqxdhAcceptSubStack]; omega,
          hextSupp.kyber_decaps_term_ok skPtr ctPtr outPtr dqSk dqCt sk ct⟩
  | 6 =>
    cases hget
    exact calleeEntryOk_abi (symId := 6) (symName := "memcpy") rfl hnv
      fun _ ⟨dq, src, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [memcpyUninitSpec, pqxdhAcceptSubStack]; omega,
          hmemcpy dq src⟩
  | 7 => cases hget; exact calleeEntryOk_data
  | 8 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 8)
      (calleeId := CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId)
      (by decide) hnv
      fun _ ⟨hkdfPtr, infoCellPtr, infoPtr, okmPtr, dqHkdf, dqCell, dqInfo, prk, info, okmLen, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [hkdfExpandMultiInfoSpec, pqxdhAcceptSubStack]; omega, by
          rw [haddr_exp]
          exact hkdf_expand_multi_info_atom_ok F (m.Heap pa sa) hkdfPtr infoCellPtr infoPtr okmPtr
            dqHkdf dqCell dqInfo prk info okmLen hcrypto hpl.no_veneers
            (hextCrypto.sha256_compress_ok pa sa) hmemcpy hmemset⟩
  | 9 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 9)
      (calleeId := CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId)
      (by decide) hnv
      fun _ ⟨outPtr, saltPtr, ikmPtr, dqSalt, dqIkm, salt?, ikm, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [hkdfExtractSpec, pqxdhAcceptSubStack]; omega, by
          rw [haddr_ext]
          exact hkdf_extract_atom_ok F (m.Heap pa sa) outPtr saltPtr ikmPtr dqSalt dqIkm salt? ikm
            hcrypto hpl.no_veneers (hextCrypto.sha256_compress_ok pa sa) hmemcpy hmemset⟩
  | 10 | 11 | 12 | 13 => cases hget; exact calleeEntryOk_data
  | n + 14 => simp at hget

/-! ## 3. Straight-Line Happy-Path `AbiCallOk` Theorem (`bug10_pqxdh_accept_atom_ok`) -/

set_option maxHeartbeats 1200000 in
/-- Layout-generic happy-path `AbiCallOk` contract for `Synthetic/Bug10`'s mutated
`<Pqxdh as Handshake>::accept`. -/
theorem bug10_pqxdh_accept_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {Rep : EdPointRep}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpNeed : pqxdhAcceptPhysNeed ≤ physNeed)
    (hsNeed : pqxdhAcceptSlotsNeed ≤ slotsNeed)
    (hstack : 4944 + pqxdhAcceptSubStack m ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded bug10PqxdhAcceptAtom pl)
    (hro362 : ctx ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl)
    (haddr_exp : pl.atomAddr
      CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId =
      pl.atomAddr hkdfExpandMultiInfoAtom.id)
    (haddr_ext : pl.atomAddr
      CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId =
      pl.atomAddr hkdfExtractAtom.id)
    (haddr_ro362 : pl.atomAddr
      CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId =
      pl.atomAddr
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
    (hnoVen : ∀ off, pl.veneerAt bug10PqxdhAcceptAtom.id off = none)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk)) :
    AbiCallOk onExit (pl.atomAddr bug10PqxdhAcceptAtom.id) ctx
      (pqxdhAcceptSpecWith m.Heap m.Block bug10AcceptPre pqxdhBobPreDecapsOk
        (bug10AcceptEval F kyberDecaps) sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine AbiCallOk.conseq
    (spec := pqxdhAcceptSpecWith m.Heap m.Block bug10AcceptPre pqxdhBobPreDecapsOk
      (bug10AcceptEval F kyberDecaps) sretPtr paramsPtr ctBoxPtr dqP dqCt
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
      physAvail slotsAvail pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed (4944 + pqxdhAcceptSubStack m))
    hstack
    (fun _ => by
      dsimp only [pqxdhAcceptSpecWith]
      refine pure_sepConj_elim_left fun ⟨h8, h0, hal, h104, hpre, hterm, hpa, hsa⟩ => ?_
      exact pure_sepConj_intro_left
        ⟨h8, h0, hal, h104, hpre, hterm, Nat.le_trans hpNeed hpa, Nat.le_trans hsNeed hsa⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [pqxdhAcceptSpecWith]
      refine AtomSep.sepExists_mono fun pa => AtomSep.sepExists_mono fun sa => ?_
      refine pure_sepConj_elim_left fun ⟨hpa, hsa⟩ => ?_
      exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl)
    ?_
  apply abiCallOk_absorb_ctx
  have hcallees := bug10AcceptCallees_ok F kyberDecaps m hpl hplCanon hnoVen haddr_exp haddr_ext
    hextCrypto hextSupp hcore hcrypto hro hrt hm hmemset hcanon
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
    bug10PqxdhAcceptAtom bug10PqxdhAcceptMachCFG bug10PqxdhAcceptHints bug10PqxdhAcceptIR
    (bug10AcceptCallees pl F kyberDecaps m) _ 1 0 (pqxdhAcceptSubStack m)
    hcode bug10PqxdhAccept_decompiled bug10PqxdhAccept_all64 rfl rfl rfl
    (by dsimp only [pqxdhAcceptSpecWith]; rfl)
    ⟨fun _ => rfl, fun _ _ => rfl⟩ hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
  intro ab args hallBnd
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
  · dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret,
      VDec.Lift.packArgsAux, Option.elim, pqxdhAcceptSpecWith]
    exact VDec.IR.IRReaches.conseq (by sep_perm) (VDec.IR.IRReaches.pure_left False.elim)
  · cases v0 <;>
    · dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret,
        VDec.Lift.packArgsAux, Option.elim, pqxdhAcceptSpecWith]
      exact VDec.IR.IRReaches.conseq (by sep_perm) (VDec.IR.IRReaches.pure_left False.elim)
  swap
  · cases v0 <;>
    · dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret,
        VDec.Lift.packArgsAux, Option.elim, pqxdhAcceptSpecWith]
      try (cases v1 <;> dsimp only [VDec.Lift.packArgsAux, Option.elim])
      all_goals exact VDec.IR.IRReaches.conseq (by sep_perm) (VDec.IR.IRReaches.pure_left False.elim)
  · cases v0 with
    | i32 _ | v128 _ | flags _ =>
      dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret,
        VDec.Lift.packArgsAux, Option.elim, pqxdhAcceptSpecWith]
      exact VDec.IR.IRReaches.conseq (by sep_perm) (VDec.IR.IRReaches.pure_left False.elim)
    | i64 a8 =>
      cases v1 with
      | i32 _ | v128 _ | flags _ =>
        dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret,
          VDec.Lift.packArgsAux, Option.elim, pqxdhAcceptSpecWith]
        exact VDec.IR.IRReaches.conseq (by sep_perm) (VDec.IR.IRReaches.pure_left False.elim)
      | i64 a0 =>
        dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret,
          VDec.Lift.packArgsAux, Option.elim, pqxdhAcceptSpecWith, VDec.IR.allocasUninit,
          bug10PqxdhAcceptIR]
        ir_pure_left ⟨h8, h0, _, hsret104, hpre, hterm_imp, hpa0, hsa0⟩
        change a8 = sretPtr at h8; change a0 = paramsPtr at h0; subst a8; subst a0
        have hterm : Kyber1024DecapsTerminates kpkSec := hterm_imp (bug10PreDecapsOk_of_pre hpre)
        have heval_ok := bug10AcceptEval_of_pre (F := F) (kyberDecaps := kyberDecaps) (kpkSec := kpkSec) hpre
        obtain ⟨hcan, hdh1f, hdh2f, hdh3f, hopk, ctRest, hct, hct1568⟩ := hpre
        subst hopk; subst hct
        have hab_bnd : (ab 0).toNat + 4856 ≤ 2 ^ 64 :=
          Nat.le_trans (hallBnd.1 0 4856 rfl).2 (by decide)
        have hab_mod16 : (ab 0).toNat % 16 = 8 :=
          hallBnd.2.mod16 (off := 8) (by decide)
        have ab0_bnd : ∀ (off len : Nat), off + len ≤ 4856 → (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 :=
          fun off len h => by bv_omega
        have h192_le : mallocPhysCost 192 ≤ physAvail ∧ mallocSlotsCost 192 ≤ slotsAvail := by
          unfold pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed at *; omega
        -- `B0`: `is_canonical(theirEk)`
        ir_enter
        ir_sep_apply (uninit_split (ab 0) 760 4096 (by decide))
        ir_sep_apply (uninit_split (ab 0 + 760#64) 8 4088 (by decide))
        simp only [BitVec.add_assoc]
        ir_steps
        ir_sep_apply (forget_u64 (ab 0 + 760#64) 0#64)
        ir_sep_apply (uninit_merge_off (ab 0) 760 8 4088 (by decide))
        ir_sep_apply (uninit_merge (ab 0) 760 4096 (by decide))
        dsimp only [RecipientParamsOwn]
        ir_exists pad6; ir_pure_left ⟨hpar304, hpad6⟩
        ir_call (publicKeyIsCanonicalSpec (paramsPtr + 0xa0#64) dqP theirEk) with canRet
        · ir_pure_left hcanRet
          simp only [hcan, ↓reduceIte] at hcanRet
          ir_steps
          ir_branch hbz
          · exfalso
            have h0 : (BitVec.truncate 32 canRet).getLsbD 0 = (1#32 : BitVec 32).getLsbD 0 :=
              congrArg (·.getLsbD 0) hcanRet
            simp only [BitVec.truncate, BitVec.getLsbD_setWidth] at h0
            have hb0 : canRet.getLsbD 0 = true := by simpa using h0
            rw [hb0] at hbz; cases hbz
          · -- `B1`: `rust_alloc(192, 1)`
            ir_enter
            ir_call rustNoAllocShimSpec
            ir_steps
            ir_call (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed) with secBuf
            · ir_pure_left ⟨hsecNe, _, _, hsecBnd⟩
              have hsec192 : secBuf.toNat + 192 ≤ 2 ^ 64 := by simpa using hsecBnd
              ir_steps
              ir_branch hoom
              · exfalso; simp [hsecNe] at hoom
              · -- `B2`: init `0xff^32` + `dh1`
                set pa1 := physAvail - mallocPhysCost 192
                set sa1 := slotsAvail - mallocSlotsCost 192
                have hpa1_32 : mallocPhysCost 32 ≤ pa1 := by unfold pqxdhAcceptPhysNeed at *; omega
                have hsa1_32 : mallocSlotsCost 32 ≤ sa1 := by unfold pqxdhAcceptSlotsNeed at *; omega
                ir_enter
                ir_sep_apply (uninit_split (ab 0) 24 4832 (by decide))
                ir_sep_apply (uninit_split (ab 0) 16 8 (by decide))
                ir_sep_apply (uninit_split (ab 0 + 24#64) 24 4808 (by decide))
                ir_sep_apply (uninit_split secBuf 32 160 (by decide))
                dsimp only [KeyPairAt, IdentityKeyAt]
                ir_pure_left _
                simp only [BitVec.add_assoc]
                ir_steps
                ir_call (abiCallSpecSret 2 0 (privateKeyCalculateAgreementSpec m (ab 0 + 24#64)
                    (paramsPtr + 0x60#64) (paramsPtr + 0x80#64) dqP dqP
                    ourSpkKp.privateKey theirIk.publicKey pa1 sa1))
                · dsimp only [CurveAgreementResultOwn]
                  set dh1 := (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList
                  have hdh1_len : dh1.length = 32 := (x25519Ref _ _).toList_length
                  simp only [hdh1f, Bool.false_eq_true, ↓reduceIte]
                  ir_pure_left _
                  dsimp only [RustBoxSliceOwn]
                  ir_exists dh1Buf; ir_pure_left ⟨_, _, hdh1Ne, hdh1Bnd⟩
                  simp only [hdh1_len, show ¬(32 = 0) by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
                  ir_steps
                  ir_branch heq1
                  · exfalso; revert heq1; decide
                  · ir_enter; ir_steps
                    ir_branch hcs1
                    · exfalso; revert hcs1; decide
                    · ir_enter
                      ir_branch hdh1z'
                      · exfalso; simp at hdh1z'
                      · -- `B5`: `memcpy` `dh1` + `dealloc` `dh1Buf`
                        ir_enter
                        ir_sep_apply (uninit_split (secBuf + 32#64) 32 128 (by decide))
                        simp only [BitVec.add_assoc]
                        ir_call (memcpyUninitSpec .full dh1)
                        · ir_pure_left _; ir_steps
                          ir_sep_apply (forget_ptsTo dh1Buf dh1 32 hdh1_len)
                          set pa2 := pa1 - mallocPhysCost 32
                          set sa2 := sa1 - mallocSlotsCost 32
                          ir_call (freeBlockNoRefundSpec m.Heap m.Block dh1Buf 32 pa2 sa2 m.freeStackNeed)
                          · -- `B9`: `dh2`
                            have hpa2_32 : mallocPhysCost 32 ≤ pa2 := by unfold pqxdhAcceptPhysNeed at *; omega
                            have hsa2_32 : mallocSlotsCost 32 ≤ sa2 := by unfold pqxdhAcceptSlotsNeed at *; omega
                            ir_steps; ir_enter
                            ir_sep_apply (forget_u64 (ab 0 + 24#64) 0#64)
                            ir_sep_apply (forget_u64 (ab 0 + 32#64) dh1Buf)
                            ir_sep_apply (forget_u64 (ab 0 + 40#64) 32#64)
                            ir_sep_apply (uninit_merge_off (ab 0) 24 8 8 (by decide))
                            ir_sep_apply (uninit_merge_off (ab 0) 24 16 8 (by decide))
                            dsimp only [IdentityKeyPairAt]
                            ir_pure_left _
                            ir_call (abiCallSpecSret 2 0 (privateKeyCalculateAgreementSpec m (ab 0 + 24#64)
                                (paramsPtr + 0x20#64) (paramsPtr + 0xa0#64) dqP dqP
                                ourIdSk theirEk pa2 sa2))
                            · dsimp only [CurveAgreementResultOwn]
                              set dh2 := (x25519Ref ourIdSk.bytes theirEk.bytes).toList
                              have hdh2_len : dh2.length = 32 := (x25519Ref _ _).toList_length
                              simp only [hdh2f, Bool.false_eq_true, ↓reduceIte]
                              ir_pure_left _
                              dsimp only [RustBoxSliceOwn]
                              ir_exists dh2Buf; ir_pure_left ⟨_, _, hdh2Ne, hdh2Bnd⟩
                              simp only [hdh2_len, show ¬(32 = 0) by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
                              ir_steps
                              ir_branch heq2
                              · exfalso; revert heq2; decide
                              · ir_enter; ir_steps
                                ir_branch hhi2
                                · exfalso; revert hhi2; decide
                                · ir_enter
                                  ir_branch hdh2z'
                                  · exfalso; simp at hdh2z'
                                  · -- `B12`: `memcpy` `dh2` + `dealloc` `dh2Buf`
                                    ir_enter
                                    ir_sep_apply (uninit_split (secBuf + 64#64) 32 96 (by decide))
                                    simp only [BitVec.add_assoc]
                                    ir_call (memcpyUninitSpec .full dh2)
                                    · ir_pure_left _; ir_steps
                                      ir_sep_apply (forget_ptsTo dh2Buf dh2 32 hdh2_len)
                                      set pa3 := pa2 - mallocPhysCost 32
                                      set sa3 := sa2 - mallocSlotsCost 32
                                      ir_call (freeBlockNoRefundSpec m.Heap m.Block dh2Buf 32 pa3 sa3 m.freeStackNeed)
                                      · -- `B14`: `dh3`
                                        have hpa3_32 : mallocPhysCost 32 ≤ pa3 := by unfold pqxdhAcceptPhysNeed at *; omega
                                        have hsa3_32 : mallocSlotsCost 32 ≤ sa3 := by unfold pqxdhAcceptSlotsNeed at *; omega
                                        ir_steps; ir_enter
                                        ir_sep_apply (forget_u64 (ab 0 + 24#64) 0#64)
                                        ir_sep_apply (forget_u64 (ab 0 + 32#64) dh2Buf)
                                        ir_sep_apply (forget_u64 (ab 0 + 40#64) 32#64)
                                        ir_sep_apply (uninit_merge_off (ab 0) 24 8 8 (by decide))
                                        ir_sep_apply (uninit_merge_off (ab 0) 24 16 8 (by decide))
                                        ir_call (abiCallSpecSret 2 0 (privateKeyCalculateAgreementSpec m (ab 0 + 24#64)
                                            (paramsPtr + 0x60#64) (paramsPtr + 0xa0#64) dqP dqP
                                            ourSpkKp.privateKey theirEk pa3 sa3))
                                        · dsimp only [CurveAgreementResultOwn]
                                          set dh3 := (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList
                                          have hdh3_len : dh3.length = 32 := (x25519Ref _ _).toList_length
                                          simp only [hdh3f, Bool.false_eq_true, ↓reduceIte]
                                          ir_pure_left _
                                          dsimp only [RustBoxSliceOwn]
                                          ir_exists dh3Buf; ir_pure_left ⟨_, _, hdh3Ne, hdh3Bnd⟩
                                          simp only [hdh3_len, show ¬(32 = 0) by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
                                          ir_steps
                                          ir_branch hne3
                                          · ir_enter; ir_steps
                                            ir_branch hhi3
                                            · exfalso; revert hhi3; decide
                                            · ir_enter
                                              ir_branch hdh3z'
                                              · exfalso; simp at hdh3z'
                                              · -- `B28`: `memcpy` `dh3` + `dealloc` `dh3Buf` + check `opk = none`
                                                ir_enter
                                                ir_sep_apply (uninit_split (secBuf + 96#64) 32 64 (by decide))
                                                simp only [BitVec.add_assoc]
                                                ir_call (memcpyUninitSpec .full dh3)
                                                · ir_pure_left _; ir_steps
                                                  ir_sep_apply (forget_ptsTo dh3Buf dh3 32 hdh3_len)
                                                  set pa4 := pa3 - mallocPhysCost 32
                                                  set sa4 := sa3 - mallocSlotsCost 32
                                                  ir_call (freeBlockNoRefundSpec m.Heap m.Block dh3Buf 32 pa4 sa4 m.freeStackNeed)
                                                  · ir_sep_apply (forget_u64 (ab 0 + 24#64) 0#64)
                                                    ir_sep_apply (forget_u64 (ab 0 + 32#64) dh3Buf)
                                                    ir_sep_apply (forget_u64 (ab 0 + 40#64) 32#64)
                                                    ir_sep_apply (uninit_merge_off (ab 0) 24 8 8 (by decide))
                                                    ir_sep_apply (uninit_merge_off (ab 0) 24 16 8 (by decide))
                                                    ir_sep_apply (uninit_merge_off (ab 0) 24 24 4808 (by decide))
                                                    set sec128 := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3
                                                    have hsec128_len : sec128.length = 128 := by
                                                      simp [sec128, hdh1_len, hdh2_len, hdh3_len]
                                                    have hmerge128 :
                                                        (ptsTo secBuf .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
                                                          ptsTo (secBuf + 16#64) .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
                                                          ptsTo (secBuf + 32#64) .full dh1 ∗
                                                          ptsTo (secBuf + 64#64) .full dh2 ∗
                                                          ptsTo (secBuf + 96#64) .full dh3) ⊢
                                                        ptsTo secBuf .full sec128 := by
                                                      have h0 : (ptsTo secBuf .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
                                                          ptsTo (secBuf + 16#64) .full (leBytes128 0xffffffffffffffffffffffffffffffff#128)) =
                                                          ptsTo secBuf .full (List.replicate 32 0xff#8) := by
                                                        rw [← ff32_eq_qpair, ptsTo_append (addr := secBuf) (by decide)]; rfl
                                                      have h1 := (ptsTo_append (addr := secBuf) (dq := .full) (bs1 := List.replicate 32 0xff#8) (bs2 := dh1) (by simp [hdh1_len])).symm
                                                      have h2 := (ptsTo_append (addr := secBuf) (dq := .full) (bs1 := List.replicate 32 0xff#8 ++ dh1) (bs2 := dh2) (by simp [hdh1_len, hdh2_len])).symm
                                                      have h3 := (ptsTo_append (addr := secBuf) (dq := .full) (bs1 := List.replicate 32 0xff#8 ++ dh1 ++ dh2) (bs2 := dh3) (by simp [hdh1_len, hdh2_len, hdh3_len])).symm
                                                      simp only [List.length_replicate, List.length_append, hdh1_len, hdh2_len] at h1 h2 h3
                                                      sep_rw [h0]; sep_rw [h1]; sep_rw [h2]; sep_rw [h3]; exact Entails.rfl
                                                    ir_sep_apply hmerge128
                                                    dsimp only [OptKeyPairAt]
                                                    ir_exists pad64; ir_pure_left hpad64
                                                    ir_steps
                                                    ir_branch hopk_eq
                                                    · exfalso; revert hopk_eq; decide
                                                    · -- `B29 -> B37 -> B38 -> B39 -> B40 -> B41`
                                                      ir_enter; ir_steps; ir_enter
                                                      ir_exists ctPtr; ir_pure_left ⟨hctBox16, _, hctNe, hctBnd⟩
                                                      have hctLen1569 : (8#8 :: ctRest).length = 1569 := by simp [hct1568]
                                                      simp only [hctLen1569, show ¬(1569 = 0) by decide, ↓reduceIte]
                                                      ir_steps
                                                      ir_branch hctz
                                                      · exfalso; revert hctz; decide
                                                      · ir_enter
                                                        rcases hct_eq : ctRest with _ | ⟨c0, cTail⟩
                                                        · simp [hct_eq] at hct1568
                                                        have hcTail1567 : cTail.length = 1567 := by
                                                          rw [hct_eq] at hct1568; simpa using hct1568
                                                        have hsp_ct : ptsTo ctPtr dqCt (8#8 :: c0 :: cTail) =
                                                            (ptsToU8 ctPtr dqCt 8#8 ∗ ptsToU8 (ctPtr + 1#64) dqCt c0 ∗
                                                              ptsTo (ctPtr + 2#64) dqCt cTail) := by
                                                          have h1 := ptsTo_append (addr := ctPtr) (dq := dqCt) (bs1 := [8#8]) (bs2 := c0 :: cTail) (by simp [hcTail1567])
                                                          have h2 := ptsTo_append (addr := ctPtr + 1#64) (dq := dqCt) (bs1 := [c0]) (bs2 := cTail) (by simp [hcTail1567])
                                                          rw [show (8#8 :: c0 :: cTail) = [8#8] ++ (c0 :: cTail) from rfl, h1,
                                                              show ([8#8] : List (BitVec 8)).length = 1 from rfl,
                                                              show (c0 :: cTail) = [c0] ++ cTail from rfl, h2,
                                                              show ([c0] : List (BitVec 8)).length = 1 from rfl,
                                                              show (ctPtr + 1#64) + 1#64 = ctPtr + 2#64 by bv_omega]; rfl
                                                        ir_sep_rw [hsp_ct]
                                                        ir_steps
                                                        ir_branch hb0ne
                                                        · exfalso; revert hb0ne; decide
                                                        · ir_enter; ir_steps
                                                          ir_branch hlenNe
                                                          · exfalso; revert hlenNe; decide
                                                          · ir_enter
                                                            dsimp only [KemKeyPairOwn]
                                                            ir_pure_left ⟨hkem, hkpkPub, hkpkSec⟩
                                                            ir_sep_apply (show RustBoxSliceOwn m.Block ((paramsPtr + 0xc0#64) + 16#64) dqP kpkSec ⊢
                                                                AtomSep.sepExists fun bufPtr =>
                                                                  ⌜((paramsPtr + 0xc0#64) + 16#64).toNat + 16 ≤ 2 ^ 64 ∧
                                                                    kpkSec.length < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧
                                                                    bufPtr.toNat + kpkSec.length ≤ 2 ^ 64⌝ ∗
                                                                  ptsToU64 ((paramsPtr + 0xc0#64) + 16#64) dqP bufPtr ∗
                                                                  ptsToU64 (((paramsPtr + 0xc0#64) + 16#64) + 8#64) dqP (BitVec.ofNat 64 kpkSec.length) ∗
                                                                  (if kpkSec.length = 0 then emp else ptsTo bufPtr dqP kpkSec ∗
                                                                    (if dqP = .full then m.Block bufPtr kpkSec.length else emp)) from Entails.rfl)
                                                            ir_exists kpkSecPtr; ir_pure_left ⟨hkSecBox, hkSecLt63, hkSecNe, hkSecBnd⟩
                                                            simp only [hkpkSec, show ¬(3168 = 0) by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
                                                            ir_steps
                                                            ir_branch hskNe
                                                            · exfalso; revert hskNe; decide
                                                            · -- `B41`: copy `kpkSec`, copy `ctRest`, `decaps`, zero 96B, `hkdf::extract(secBuf, 128)`
                                                              ir_enter
                                                              rcases hk_eq : kpkSec with _ | ⟨k0, kTail⟩
                                                              · simp [hk_eq] at hkpkSec
                                                              have hkTail3167 : kTail.length = 3167 := by
                                                                rw [hk_eq] at hkpkSec; simpa using hkpkSec
                                                              have hsp_kpk : ptsTo kpkSecPtr dqP (k0 :: kTail) =
                                                                  (ptsToU8 kpkSecPtr dqP k0 ∗ ptsTo (kpkSecPtr + 1#64) dqP kTail) := by
                                                                have h := ptsTo_append (addr := kpkSecPtr) (dq := dqP) (bs1 := [k0]) (bs2 := kTail) (by simp [hkTail3167])
                                                                simpa [ptsToU8] using h
                                                              have hsp_stk : ptsToUninit (ab 0 + 24#64) 4832 =
                                                                  (ptsToUninit (ab 0 + 24#64) 1 ∗ ptsToUninit (ab 0 + 25#64) 3167 ∗
                                                                    ptsToUninit (ab 0 + 3192#64) 1 ∗ ptsToUninit (ab 0 + 3193#64) 1567 ∗
                                                                    ptsToUninit (ab 0 + 4760#64) 32 ∗ ptsToUninit (ab 0 + 4792#64) 64) := by
                                                                rw [ptsToUninit_add (addr := ab 0 + 24#64) (m := 1) (n := 4831) (by decide),
                                                                    ptsToUninit_add (addr := ab 0 + 24#64 + 1#64) (m := 3167) (n := 1664) (by decide),
                                                                    ptsToUninit_add (addr := ab 0 + 24#64 + 1#64 + 3167#64) (m := 1) (n := 1663) (by decide),
                                                                    ptsToUninit_add (addr := ab 0 + 24#64 + 1#64 + 3167#64 + 1#64) (m := 1567) (n := 96) (by decide),
                                                                    ptsToUninit_add (addr := ab 0 + 24#64 + 1#64 + 3167#64 + 1#64 + 1567#64) (m := 32) (n := 64) (by decide)]
                                                                simp only [BitVec.add_assoc, BitVec.reduceAdd]
                                                              ir_sep_rw [hsp_kpk]; ir_sep_rw [hsp_stk]
                                                              have hal24 : (ab 0 + 24#64).toNat % 16 = 0 := by bv_omega
                                                              have hal3192 : (ab 0 + 3192#64).toNat % 16 = 0 := by bv_omega
                                                              ir_steps
                                                              rw [show (ab 0 + BitVec.ofInt 64 24) ||| 1#64 = ab 0 + 25#64 from by
                                                                rw [show BitVec.ofInt 64 24 = 24#64 from rfl, orr_one_of_align16 _ hal24]; bv_omega]
                                                              ir_call (memcpyUninitSpec dqP kTail)
                                                              · ir_pure_left _; ir_steps
                                                                rw [show (ab 0 + BitVec.ofInt 64 3192) ||| 1#64 = ab 0 + 3193#64 from by
                                                                  rw [show BitVec.ofInt 64 3192 = 3192#64 from rfl, orr_one_of_align16 _ hal3192]; bv_omega]
                                                                ir_call (memcpyUninitSpec dqCt cTail)
                                                                · ir_pure_left _; ir_steps
                                                                  rw [show BitVec.truncate 8 (BitVec.zeroExtend 32 k0) = k0 by bv_omega,
                                                                      show BitVec.truncate 8 (BitVec.zeroExtend 32 c0) = c0 by bv_omega]
                                                                  have hm_kpk_stk : (ptsToU8 (ab 0 + 24#64) .full k0 ∗ ptsTo (ab 0 + 25#64) .full kTail) =
                                                                      ptsTo (ab 0 + 24#64) .full (k0 :: kTail) := by
                                                                    have h := ptsTo_append (addr := ab 0 + 24#64) (dq := .full) (bs1 := [k0]) (bs2 := kTail) (by simp [hkTail3167])
                                                                    simpa [ptsToU8, BitVec.add_assoc] using h.symm
                                                                  have hm_ct_stk : (ptsToU8 (ab 0 + 3192#64) .full c0 ∗ ptsTo (ab 0 + 3193#64) .full cTail) =
                                                                      ptsTo (ab 0 + 3192#64) .full (c0 :: cTail) := by
                                                                    have h := ptsTo_append (addr := ab 0 + 3192#64) (dq := .full) (bs1 := [c0]) (bs2 := cTail) (by simp [hcTail1567])
                                                                    simpa [ptsToU8, BitVec.add_assoc] using h.symm
                                                                  ir_sep_rw [hm_kpk_stk]; ir_sep_rw [hm_ct_stk]
                                                                  ir_sep_rw [← hsp_kpk]; ir_sep_rw [← hsp_ct]
                                                                  ir_call (abiCallSpecSret 2 0 (kyberDecapsTermCallSpec kyberDecaps 65536
                                                                      (ab 0 + 24#64) (ab 0 + 3192#64) (ab 0 + 4760#64) .full .full (k0 :: kTail) (c0 :: cTail)))
                                                                  · have hss32 : (kyberDecaps (k0 :: kTail) (c0 :: cTail)).length = 32 :=
                                                                      hextCrypto.decaps_len _ _ (by simp [hkTail3167]) (by simp [hcTail1567])
                                                                    ir_call rustNoAllocShimSpec
                                                                    ir_sep_apply (forget_ptsTo (ab 0 + 24#64) (k0 :: kTail) 3168 (by simp [hkTail3167]))
                                                                    ir_sep_apply (forget_ptsTo (ab 0 + 3192#64) (c0 :: cTail) 1568 (by simp [hcTail1567]))
                                                                    ir_sep_apply (forget_ptsTo (ab 0 + 4760#64) (kyberDecaps (k0 :: kTail) (c0 :: cTail)) 32 hss32)
                                                                    ir_sep_apply (uninit_merge_off (ab 0) 4760 32 64 (by decide))
                                                                    ir_sep_apply (uninit_split (ab 0 + 4760#64) 16 80 (by decide))
                                                                    ir_sep_apply (uninit_split (ab 0 + 4776#64) 16 64 (by decide))
                                                                    ir_sep_apply (uninit_split (ab 0 + 4792#64) 16 48 (by decide))
                                                                    ir_sep_apply (uninit_split (ab 0 + 4808#64) 16 32 (by decide))
                                                                    ir_sep_apply (uninit_split (ab 0 + 4824#64) 16 16 (by decide))
                                                                    ir_sep_apply (uninit_split (ab 0 + 24#64) 176 2992 (by decide))
                                                                    ir_steps
                                                                    ir_undef uSalt
                                                                    ir_sep_apply (show ctx ⊢ ctx ∗ HkdfSaltMem 0#64 .full none by dsimp only [HkdfSaltMem]; sep_perm)
                                                                    ir_call (hkdfExtractSpec F (m.Heap pa4 sa4) (ab 0 + 24#64) 0#64 secBuf .full .full none sec128)
                                                                    · set prk := hkdfExtractRawBytes F none sec128
                                                                      have hprk32 : prk.length = 32 := hkdfExtractRawBytes_length F none sec128
                                                                      dsimp only [HmacSha256Own, HmacSha256At]
                                                                      ir_exists bufPad; ir_pure_left ⟨_, _, hbufPad⟩
                                                                      have h_hmac_addr : ptsTo ((ab 0 + 24#64) + 32#64) .full (hmacSha256Bytes F prk [] bufPad) =
                                                                          ptsTo (ab 0 + 56#64) .full (hmacSha256Bytes F prk [] bufPad) := by
                                                                        rw [show (ab 0 + 24#64) + 32#64 = ab 0 + 56#64 by bv_omega]
                                                                      ir_sep_rw [h_hmac_addr]
                                                                      set hmacBs := hmacSha256Bytes F prk [] bufPad
                                                                      have hhmac144 : hmacBs.length = 144 := hmacSha256Bytes_length F prk [] bufPad hbufPad
                                                                      ir_sep_rw [split_hmac144_9_single (ab 0 + 56#64) hmacBs hhmac144]
                                                                      ir_sep_apply (uninit_split (ab 0 + 3192#64) 144 1424 (by decide))
                                                                      ir_sep_rw [split_uninit144_9 (ab 0 + 3192#64)]
                                                                      ir_sep_apply (forget_ptsTo (ab 0 + 24#64) prk 32 hprk32)
                                                                      ir_sep_apply (uninit_split (ab 0 + 24#64) 16 16 (by decide))
                                                                      ir_sep_apply (forget_ptsTo secBuf sec128 128 hsec128_len)
                                                                      ir_sep_apply (uninit_merge secBuf 128 64 (by decide))
                                                                      ir_steps
                                                                      rw [bug10AcceptCallees_symAddr_13, haddr_ro362]
                                                                      -- `B42`: `hkdf::expand_multi_info` (96B)
                                                                      ir_enter; ir_steps
                                                                      simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
                                                                      have hpack_hmac :
                                                                          (ptsTo (ab 0 + 3192#64) .full (leBytes128 (word128OfBytesLE hmacBs 0)) ∗
                                                                            ptsTo (ab 0 + 3208#64) .full (leBytes128 (word128OfBytesLE hmacBs 16)) ∗
                                                                            ptsTo (ab 0 + 3224#64) .full (leBytes128 (word128OfBytesLE hmacBs 32)) ∗
                                                                            ptsTo (ab 0 + 3240#64) .full (leBytes128 (word128OfBytesLE hmacBs 48)) ∗
                                                                            ptsTo (ab 0 + 3256#64) .full (leBytes128 (word128OfBytesLE hmacBs 64)) ∗
                                                                            ptsTo (ab 0 + 3272#64) .full (leBytes128 (word128OfBytesLE hmacBs 80)) ∗
                                                                            ptsTo (ab 0 + 3288#64) .full (leBytes128 (word128OfBytesLE hmacBs 96)) ∗
                                                                            ptsTo (ab 0 + 3304#64) .full (leBytes128 (word128OfBytesLE hmacBs 112)) ∗
                                                                            ptsTo (ab 0 + 3320#64) .full (leBytes128 (word128OfBytesLE hmacBs 128))) ⊢
                                                                          HmacSha256At F (ab 0 + 3192#64) .full prk [] := by
                                                                        dsimp only [HmacSha256At]
                                                                        refine Entails.trans ?_ (sepExists_intro _ bufPad)
                                                                        rw [show hmacSha256Bytes F prk [] bufPad = hmacBs from rfl,
                                                                            split_hmac144_9_single (ab 0 + 3192#64) hmacBs hhmac144]
                                                                        simp only [BitVec.add_assoc, BitVec.reduceAdd]
                                                                        exact pure_sepConj_intro_left ⟨by bv_omega, ab0_bnd 3192 144 (by decide), hbufPad⟩ Entails.rfl
                                                                      ir_sep_apply hpack_hmac
                                                                      ir_sep_apply (forget_ptsTo (ab 0 + 4760#64) (leBytes128 0#128) 16 (by simp [AtomSep.Pure.leBytes128_length]))
                                                                      ir_sep_apply (forget_ptsTo (ab 0 + 4776#64) (leBytes128 0#128) 16 (by simp [AtomSep.Pure.leBytes128_length]))
                                                                      ir_sep_apply (forget_ptsTo (ab 0 + 4792#64) (leBytes128 0#128) 16 (by simp [AtomSep.Pure.leBytes128_length]))
                                                                      ir_sep_apply (forget_ptsTo (ab 0 + 4808#64) (leBytes128 0#128) 16 (by simp [AtomSep.Pure.leBytes128_length]))
                                                                      ir_sep_apply (forget_ptsTo (ab 0 + 4824#64) (leBytes128 0#128) 16 (by simp [AtomSep.Pure.leBytes128_length]))
                                                                      ir_sep_apply (forget_ptsTo (ab 0 + 4840#64) (leBytes128 0#128) 16 (by simp [AtomSep.Pure.leBytes128_length]))
                                                                      ir_sep_apply (uninit_merge_off (ab 0) 4760 16 16 (by decide))
                                                                      ir_sep_apply (uninit_merge_off (ab 0) 4760 32 16 (by decide))
                                                                      ir_sep_apply (uninit_merge_off (ab 0) 4760 48 16 (by decide))
                                                                      ir_sep_apply (uninit_merge_off (ab 0) 4760 64 16 (by decide))
                                                                      ir_sep_apply (uninit_merge_off (ab 0) 4760 80 16 (by decide))
                                                                      ir_sep_apply (intro_ro_pqxdhInfo_atom hro362)
                                                                      ir_pure_left hinfoBnd
                                                                      ir_call (hkdfExpandMultiInfoSpec F (m.Heap pa4 sa4)
                                                                        (ab 0 + 3192#64) (ab 0 + 24#64)
                                                                        (pl.atomAddr LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
                                                                        (ab 0 + 4760#64) .full .full .discarded prk pqxdhInfoBytes 96)
                                                                      · set okm := hkdfExpand F prk pqxdhInfoBytes 96
                                                                        have hokm96 : okm.length = 96 := hkdfExpand_96_length F prk pqxdhInfoBytes
                                                                        ir_sep_apply (forget_u64 (ab 0 + 24#64) (pl.atomAddr LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id))
                                                                        ir_sep_apply (forget_u64 (ab 0 + 32#64) (BitVec.zeroExtend 64 46#32))
                                                                        ir_sep_apply (uninit_merge_off (ab 0) 24 8 8 (by decide))
                                                                        ir_sep_apply (forget_ptsTo (ab 0 + 56#64) (leBytes128 (word128OfBytesLE hmacBs 0)) 16 (by simp [AtomSep.Pure.leBytes128_length]))
                                                                        ir_sep_apply (forget_ptsTo (ab 0 + 72#64) (leBytes128 (word128OfBytesLE hmacBs 16)) 16 (by simp [AtomSep.Pure.leBytes128_length]))
                                                                        ir_sep_apply (forget_ptsTo (ab 0 + 88#64) (leBytes128 (word128OfBytesLE hmacBs 32)) 16 (by simp [AtomSep.Pure.leBytes128_length]))
                                                                        ir_sep_apply (forget_ptsTo (ab 0 + 104#64) (leBytes128 (word128OfBytesLE hmacBs 48)) 16 (by simp [AtomSep.Pure.leBytes128_length]))
                                                                        ir_sep_apply (forget_ptsTo (ab 0 + 120#64) (leBytes128 (word128OfBytesLE hmacBs 64)) 16 (by simp [AtomSep.Pure.leBytes128_length]))
                                                                        ir_sep_apply (forget_ptsTo (ab 0 + 136#64) (leBytes128 (word128OfBytesLE hmacBs 80)) 16 (by simp [AtomSep.Pure.leBytes128_length]))
                                                                        ir_sep_apply (forget_ptsTo (ab 0 + 152#64) (leBytes128 (word128OfBytesLE hmacBs 96)) 16 (by simp [AtomSep.Pure.leBytes128_length]))
                                                                        ir_sep_apply (forget_ptsTo (ab 0 + 168#64) (leBytes128 (word128OfBytesLE hmacBs 112)) 16 (by simp [AtomSep.Pure.leBytes128_length]))
                                                                        ir_sep_apply (forget_ptsTo (ab 0 + 184#64) (leBytes128 (word128OfBytesLE hmacBs 128)) 16 (by simp [AtomSep.Pure.leBytes128_length]))
                                                                        have hforget_hmac : HmacSha256At F (ab 0 + 3192#64) .full prk [] ⊢
                                                                            |==> ptsToUninit (ab 0 + 3192#64) 144 := by
                                                                          dsimp only [HmacSha256At]
                                                                          exact sepExists_elim fun bp =>
                                                                            pure_sepConj_elim_left fun ⟨_, _, hbp⟩ =>
                                                                              forget_ptsTo _ _ 144 (hmacSha256Bytes_length F prk [] bp hbp)
                                                                        ir_sep_apply hforget_hmac
                                                                        ir_sep_apply (uninit_split (ab 0 + 3192#64) 16 128 (by decide))
                                                                        ir_sep_apply (uninit_split (ab 0 + 3208#64) 16 112 (by decide))
                                                                        ir_sep_apply (uninit_split (ab 0 + 3224#64) 16 96 (by decide))
                                                                        ir_sep_apply (uninit_split (ab 0 + 3240#64) 16 80 (by decide))
                                                                        ir_sep_apply (uninit_split (ab 0 + 3256#64) 16 64 (by decide))
                                                                        ir_sep_apply (uninit_split (ab 0 + 3272#64) 16 48 (by decide))
                                                                        ir_sep_rw [split_okm96 (ab 0 + 4760#64) okm hokm96]
                                                                        ir_sep_rw [split_sret104 sretPtr]
                                                                        simp only [BitVec.add_assoc, show (8 + 8 : Nat) = 16 from rfl,
                                                                          show (24 : BitVec 64) + 16 = 40 from rfl,
                                                                          show (4760 : BitVec 64) + 16 = 4776 from rfl,
                                                                          show (4760 : BitVec 64) + 32 = 4792 from rfl,
                                                                          show (4760 : BitVec 64) + 48 = 4808 from rfl,
                                                                          show (4760 : BitVec 64) + 64 = 4824 from rfl,
                                                                          show (4760 : BitVec 64) + 80 = 4840 from rfl]
                                                                        -- Finish `B42 -> B43 -> B44 -> B57 -> B58`
                                                                        ir_steps; ir_enter; ir_steps
                                                                        ir_branch h192z
                                                                        · exfalso; revert h192z; decide
                                                                        · ir_enter; ir_steps; ir_enter; ir_steps
                                                                          ir_call (freeBlockNoRefundSpec m.Heap m.Block secBuf 192 pa4 sa4 m.freeStackNeed)
                                                                          · ir_sep_apply (forget_u64 (ab 0) (BitVec.zeroExtend 64 192#32))
                                                                            ir_sep_apply (forget_u64 (ab 0 + 8#64) secBuf)
                                                                            ir_sep_apply (forget_u64 (ab 0 + 16#64) (BitVec.zeroExtend 64 32#32 + (64#64 + 32#64)))
                                                                            ir_sep_apply (uninit_merge (ab 0) 8 8 (by decide))
                                                                            ir_sep_apply (uninit_merge (ab 0) 16 8 (by decide))
                                                                            simp only [AtomSep.Pure.word128OfBytesLE_leBytes128,
                                                                              show (16 + 8 : Nat) = 24 from rfl,
                                                                              show (24 : BitVec 64) + 176 = 200 from rfl,
                                                                              show (3272 : BitVec 64) + 16 = 3288 from rfl,
                                                                              show (3192 : BitVec 64) + 144 = 3336 from rfl]
                                                                            ir_alloca_reclaim (ab 0) 4856
                                                                              [24, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2992,
                                                                               16, 16, 16, 16, 16, 16, 48, 1424, 16, 16, 16, 16, 16, 16]
                                                                            have hpack := pack_sret_ok m.Block sretPtr F sec128 okm rfl hsret104
                                                                            ir_sep_apply hpack
                                                                            rw [← heval_ok]
                                                                            ir_steps; ir_enter
                                                                            -- Repack `RecipientParamsOwn` and `RustBoxSliceOwn`
                                                                            change _ ⊢
                                                                              (AtomSep.sepExists fun pa => AtomSep.sepExists fun sa =>
                                                                                ⌜physAvail - pqxdhAcceptPhysNeed ≤ pa ∧
                                                                                  slotsAvail - pqxdhAcceptSlotsNeed ≤ sa⌝ ∗
                                                                                PqxdhAcceptResultOwn m.Block sretPtr .full
                                                                                  (bug10AcceptEval F kyberDecaps ourIdSk ourSpkKp
                                                                                    theirIk theirEk (k0 :: kTail) (8#8 :: c0 :: cTail) none) ∗
                                                                                RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
                                                                                  ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub (k0 :: kTail) none selfSess ∗
                                                                                RustBoxSliceOwn m.Block ctBoxPtr dqCt (8#8 :: c0 :: cTail) ∗
                                                                                m.Heap pa sa) ∗
                                                                              ptsToUninit (ab 0) 4856 ∗ emp
                                                                            have hpa4 : physAvail - pqxdhAcceptPhysNeed ≤ pa4 := by
                                                                              unfold pqxdhAcceptPhysNeed at *; omega
                                                                            have hsa4 : slotsAvail - pqxdhAcceptSlotsNeed ≤ sa4 := by
                                                                              unfold pqxdhAcceptSlotsNeed at *; omega
                                                                            have hrepack_kpkSec :
                                                                                (ptsToU64 (paramsPtr + 0xd0#64) dqP kpkSecPtr ∗
                                                                                  ptsToU64 (paramsPtr + 0xd8#64) dqP 3168#64 ∗
                                                                                  ptsTo kpkSecPtr dqP (k0 :: kTail) ∗
                                                                                  (if dqP = .full then m.Block kpkSecPtr 3168 else emp)) ⊢
                                                                                RustBoxSliceOwn m.Block ((paramsPtr + 0xc0#64) + 16#64) dqP (k0 :: kTail) := by
                                                                              dsimp only [RustBoxSliceOwn]
                                                                              refine Entails.trans ?_ (sepExists_intro _ kpkSecPtr)
                                                                              have hl : (k0 :: kTail).length = 3168 := by simp [hkTail3167]
                                                                              simp only [BitVec.add_assoc, BitVec.reduceAdd, hl, show ¬(3168 = 0) by decide, ↓reduceIte]
                                                                              exact pure_sepConj_intro_left ⟨by simpa [BitVec.add_assoc] using hkSecBox, by decide, hkSecNe, by rw [← hkpkSec]; exact hkSecBnd⟩ (by sep_frame)
                                                                            have hrepack_rp :
                                                                                (IdentityKeyAt paramsPtr dqP ourIk ∗
                                                                                  PrivateKeyAt (paramsPtr + 0x20#64) dqP ourIdSk ∗
                                                                                  PublicKeyAt (paramsPtr + 0x40#64) dqP ourSpkKp.publicKey ∗
                                                                                  PrivateKeyAt (paramsPtr + 0x60#64) dqP ourSpkKp.privateKey ∗
                                                                                  PublicKeyAt (paramsPtr + 0x80#64) dqP theirIk.publicKey ∗
                                                                                  PublicKeyAt (paramsPtr + 0xa0#64) dqP theirEk ∗
                                                                                  RustBoxSliceOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub ∗
                                                                                  RustBoxSliceOwn m.Block ((paramsPtr + 0xc0#64) + 16#64) dqP (k0 :: kTail) ∗
                                                                                  ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
                                                                                  ptsToU8 (paramsPtr + 0xe8#64) dqP 0#8 ∗
                                                                                  ptsTo ((paramsPtr + 0xe8#64) + 1#64) dqP pad64 ∗
                                                                                  ptsToU8 (paramsPtr + 0x129#64) dqP (if selfSess then 1#8 else 0#8) ∗
                                                                                  ptsTo (paramsPtr + 0x12a#64) dqP pad6) ⊢
                                                                                RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
                                                                                  ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub (k0 :: kTail) none selfSess := by
                                                                              dsimp only [RecipientParamsOwn, IdentityKeyPairAt, KeyPairAt, IdentityKeyAt, KemKeyPairOwn, OptKeyPairAt]
                                                                              refine Entails.trans ?_ (sepExists_intro _ pad6)
                                                                              refine pure_sepConj_intro_left ⟨hpar304, hpad6⟩ ?_
                                                                              rw [pure_eq_emp (by bv_omega : paramsPtr.toNat + 64 ≤ 2 ^ 64), emp_sepConj,
                                                                                  pure_eq_emp (by bv_omega : (paramsPtr + 0x40#64).toNat + 64 ≤ 2 ^ 64), emp_sepConj,
                                                                                  pure_eq_emp ⟨hkem, hkpkPub, by simp [hkTail3167]⟩, emp_sepConj]
                                                                              simp only [BitVec.add_assoc, BitVec.reduceAdd]
                                                                              sep_frame
                                                                              refine Entails.trans ?_ (sepExists_intro _ pad64)
                                                                              exact pure_sepConj_intro_left hpad64 Entails.rfl
                                                                            have hrepack_ct :
                                                                                (ptsToU64 ctBoxPtr dqCt ctPtr ∗
                                                                                  ptsToU64 (ctBoxPtr + 8#64) dqCt 1569#64 ∗
                                                                                  ptsTo ctPtr dqCt (8#8 :: c0 :: cTail) ∗
                                                                                  (if dqCt = .full then m.Block ctPtr 1569 else emp)) ⊢
                                                                                RustBoxSliceOwn m.Block ctBoxPtr dqCt (8#8 :: c0 :: cTail) := by
                                                                              dsimp only [RustBoxSliceOwn]
                                                                              refine Entails.trans ?_ (sepExists_intro _ ctPtr)
                                                                              have hl : (8#8 :: c0 :: cTail).length = 1569 := by simp [hcTail1567]
                                                                              simp only [hl, show ¬(1569 = 0) by decide, ↓reduceIte]
                                                                              exact pure_sepConj_intro_left ⟨hctBox16, by decide, hctNe, by rw [← hctLen1569]; exact hctBnd⟩ (by sep_frame)
                                                                            dsimp only [HkdfSaltMem]
                                                                            sep_rw [hrepack_kpkSec, hrepack_rp, hrepack_ct]
                                                                            sep_frame
                                                                            refine Entails.trans ?_ (sepExists_intro _ pa4)
                                                                            refine Entails.trans ?_ (sepExists_intro _ sa4)
                                                                            refine pure_sepConj_intro_left ⟨hpa4, hsa4⟩ ?_
                                                                            rw [hk_eq, hct_eq]
                                                                            sep_cancel
                                                                      · exact ⟨rfl, rfl, rfl, rfl, by decide, by decide,
                                                                          by bv_omega, ab0_bnd 3192 144 (by decide),
                                                                          ab0_bnd 24 16 (by decide), hinfoBnd, by decide,
                                                                          ab0_bnd 4760 96 (by decide)⟩
                                                                    · exact ⟨rfl, rfl, rfl, by rw [hsec128_len]; rfl,
                                                                        by bv_omega, ab0_bnd 24 176 (by decide),
                                                                        by omega, by omega⟩
                                                                  · exact ⟨rfl, rfl, rfl, by simp [hkTail3167], by simp [hcTail1567],
                                                                      by rw [← hk_eq]; exact hterm,
                                                                      ab0_bnd 24 3168 (by decide), ab0_bnd 3192 1568 (by decide),
                                                                      ab0_bnd 4760 32 (by decide)⟩
                                                                · exact ⟨by rw [hcTail1567]; rfl, ab0_bnd 3193 1567 (by decide), by bv_omega⟩
                                                              · exact ⟨by rw [hkTail3167]; rfl, ab0_bnd 25 3167 (by decide),
                                                                  by rw [hk_eq] at hkSecBnd; simp only [List.length_cons, hkTail3167] at hkSecBnd; bv_omega⟩
                                                · exact ⟨by rw [hdh3_len]; rfl, by bv_omega, by bv_omega⟩
                                          · exfalso; revert hne3; decide
                                        · exact ⟨rfl, rfl, rfl, ab0_bnd 24 24 (by decide), hpa3_32, hsa3_32⟩
                                    · exact ⟨by rw [hdh2_len]; rfl, by bv_omega, by bv_omega⟩
                            · exact ⟨rfl, rfl, rfl, ab0_bnd 24 24 (by decide), hpa2_32, hsa2_32⟩
                        · exact ⟨by rw [hdh1_len]; rfl, by bv_omega, by bv_omega⟩
                · exact ⟨rfl, rfl, rfl, ab0_bnd 24 24 (by decide), hpa1_32, hsa1_32⟩
            · exact ⟨by decide, by decide, by decide, by decide, h192_le.1, h192_le.2⟩
        · exact ⟨rfl, by bv_omega⟩

/-- Symbol-addressed wrapper of `bug10_pqxdh_accept_atom_ok`. -/
theorem bug10_pqxdh_accept_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {Rep : EdPointRep}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpNeed : pqxdhAcceptPhysNeed ≤ physNeed)
    (hsNeed : pqxdhAcceptSlotsNeed ≤ slotsNeed)
    (hstack : 4944 + pqxdhAcceptSubStack m ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hsym : pl.symAddr pqxdhAcceptSym = pl.atomAddr bug10PqxdhAcceptAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded bug10PqxdhAcceptAtom pl)
    (hro362 : ctx ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl)
    (haddr_exp : pl.atomAddr
      CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId =
      pl.atomAddr hkdfExpandMultiInfoAtom.id)
    (haddr_ext : pl.atomAddr
      CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId =
      pl.atomAddr hkdfExtractAtom.id)
    (haddr_ro362 : pl.atomAddr
      CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId =
      pl.atomAddr
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
    (hnoVen : ∀ off, pl.veneerAt bug10PqxdhAcceptAtom.id off = none)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk)) :
    AbiCallOk onExit (pl.symAddr pqxdhAcceptSym) ctx
      (pqxdhAcceptSpecWith m.Heap m.Block bug10AcceptPre pqxdhBobPreDecapsOk
        (bug10AcceptEval F kyberDecaps) sretPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [hsym]
  exact bug10_pqxdh_accept_atom_ok F kyberDecaps m sretPtr paramsPtr ctBoxPtr dqP dqCt
    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
    physAvail slotsAvail physNeed slotsNeed stackNeed hpNeed hsNeed hstack
    hpl hplCanon hcode hro362 haddr_exp haddr_ext haddr_ro362 hnoVen
    hextCrypto hextSupp hcore hcrypto hro hrt hm hmemset hcanon

end BugInjection.Proofs.Computational.SynPqxdh.Bug10Accept
