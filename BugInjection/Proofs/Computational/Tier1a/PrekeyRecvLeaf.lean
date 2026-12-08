/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Crypto.Curve25519.Edwards
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
public import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
public import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
public import LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol
public import LibsignalBinary.Proofs.Cli.MainBridge8
public import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
public import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom
public import BugInjection.Proofs.Computational.Tier1a.RecvMutPure
public import BugInjection.Proofs.Computational.Tier1a.Witnesses
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CoreVerify1
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.Pqxdh1a
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Protocol.SessionMutators1

/-!
# Turnkey Image-Free Fresh-Bob PreKey Leaf Helpers

Image-free (`0` `GeneratedLean.BugInjectionMutant*`, `0` `Symbolic.*`) wrappers
built once over `PrekeyRecvDom` + `RecvMutPure`:
1. `cliExtProtocol_recv_pqxdhPatch` (`Bug03` & `Bug31`),
   `cliExtProtocol_recv_smallSubgroup` (`SmallSubgroup`), and
   `cliExtProtocol_recv_bug02` (`Bug02`) — discharge `CliExtProtocol` directly
   from `PrekeyRecvDom.cliExtProtocol_recv_pqxdhMut`.
2. Turnkey pure+domain evaluation bridges (`bug19_prekey_bridge`,
   `bug03_prekey_bridge`, `smallSubgroup_prekey_bridge`, `bug31_prekey_bridge`,
   `bug02_prekey_bridge`, `bug22_prekey_bridge`) so every live real-ELF
   `DisproofComputational.lean` leaf is a 10-line theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf

open Arm64.Process (ProcessOutcome initFsState)
open AtomSep (
  AbiCallOk Dfrac Entails GName SepPersistent SepProp emp
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair PrivateKey PublicKey SignalProtocolError
)
open CryptoGames.MLKEM (kyber1024Decaps)
open CryptoVerification.E2E (wirePrekey)
open CryptoVerification.SignalSession (
  Inputs Outcome OutcomeMatchesProcess cliProcessInputs filesOf partyAddress
  pqRecvInputs realCrypto realPEParams realPqxdhPrims
)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolCodecsCtx ProtocolCoreCtx ProtocolCryptoCtx ProtocolAllocDropCtx
  ProtocolPqxdhCanonCtx ProtocolPqxdhCanonPlacement ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (
  EdwardsTorsionFreeCtx EdwardsTorsionFreePlacement
)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (pqxdhAcceptSym)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolConsumeMkCtx ProtocolFindRecvChainCtx
  ProtocolHandshakeKeysDeriveCtx ProtocolInitBobSessionCtx ProtocolMkgGenCtx
  ProtocolRootKeyCreateChainCtx ProtocolSetSessionStateCtx
)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  protocolExtRoCtx_to_mergedRo
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliStartupPlacement_of_full nonProtocol_to_protocolExtRo
  nonProtocol_to_runtime
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  CliRuntimeFmtCtx CliRuntimeFmtPlacement mainCtx_to_loaded mainCtx_to_mCtx
)
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStackMax)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortPre CliAbortTidEnv CliMainStartupCtx
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  SessionDataBounded SessionDataParts sessionDataBounded_of_parts
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (cliExecEval cliExecPre)
open BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant (
  pqxdhBobEvalOf
)
open BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail (
  pqxdhPatchAcceptEval pqxdhPatchPreDecapsOk
)
open BugInjection.Proofs.Computational.Tier1a.Bug03And31Accept (
  PatchKind pqxdh_patch_accept_ok
)
open BugInjection.Proofs.Computational.Tier1a.SmallSubgroupAcceptDecomp (
  smallSubgroupAcceptAtom
)
open BugInjection.Proofs.Computational.Tier1a.SmallSubgroupAccept (
  SmallSubgroupHappyDom smallSubgroupAcceptEval small_subgroup_accept_ok
)
open BugInjection.Proofs.Computational.Tier1a.Bug02AcceptDecomp (
  bug02AcceptAtom
)
open BugInjection.Proofs.Computational.Tier1a.Bug02Accept (
  Bug02HappyDom bug02AcceptEval bug02_accept_ok
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec (
  recvMutStoresSpqrOps recvPrekeyOnlyHrmOps
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom (
  bug02_spqrRecvNoHdrDom_bool bug03_spqrRecvNoHdrDom_bool
  bug22ConsumeMk_seed_len_lt bug31_spqrRecvNoHdrDom_bool
  cleanMsg0_spqrRecvNoHdrDom_bool cliExec_freshBob_prekey_bridge
  cliExtProtocol_recv_pqxdhMut cliRecvProtocolExtSupp pqxdhDeriveKeys_lengths
  recvBug19Ops recvBug22Ops recvPqxdhMutOps sessionDataParts_hsTryDecrypt_bug22
  sessionDataParts_of_pqxdhBobEval smallSubgroup_spqrRecvNoHdrDom_bool
  spqrRecvNoHdrDom_of_bobSd
)
open BugInjection.Proofs.Computational.Tier1a.FastPEParams (partyAddrsAB)
open BugInjection.Proofs.Computational.Tier1a.RecvMutPure (
  abSendAddrs_eq_partyAddrsAB aliceAddrDev aliceAddrName aliceIk0 bobAddrDev
  bobAddrName bobIdSk0 bobIk0 bobOpkKp0 bobSpkKp0
  bug02AcceptEvalFast bug02AcceptEvalFast_eq bug02TryFast bug02TryFast_isErr
  bug02_cleanMsg0_happyDom bug03TryFast bug03TryFast_isOk
  bug19CreateChainEvalFast_eq bug19TryFast bug19TryFast_isErr
  bug22SessBytesFast bug22SessBytesFast_isSome bug22SessBytesFast_ne_clean
  bug31TryFast bug31TryFast_isErr cleanPksm0 cleanPksm0_eq cleanPksmOpk0
  cleanPksmOpk0_eq createChainEvalFast_eq evalBobFast evalIsSelfSend_false_of_iks
  evalTryDecryptHsFast_eq highBitPksm highBitPksm_eq hrmIsErr hrmIsOk mkBobSd
  pqxdhAcceptEvalFast pqxdhAcceptEvalFast_eq pqxdhPatchAcceptEvalFast
  pqxdhPatchAcceptEvalFast_eq smallSubgroupAcceptEvalFast
  smallSubgroupAcceptEvalFast_eq smallSubgroupTryFast smallSubgroupTryFast_isOk
  smallSubgroup_highBit_happyDom spqrInitB2AFast_eq
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  bobSt0 bobSt0Opk bobSt0Opk_inSpecDomain bobSt0_inSpecDomain cleanMsg0
  cleanMsgOpk0 highBitMsg0 kpk9 opk3Priv recvCoins0
)

/-! ## 1. `CliExtProtocol` Constructors for Mutated `Pqxdh::accept` Bugs -/

/-- `bobPre` predicate for `SmallSubgroup` (independent of `kSec` contents). -/
def smallSubgroupBobPre (_oIk : IdentityKey) (oSk : PrivateKey)
    (oSpk : KeyPair) (tIk : IdentityKey) (tEk : PublicKey)
    (ct : List (BitVec 8)) (oOpk : Option KeyPair) : Prop :=
  ∀ kSec, kSec.length = 3168 →
    SmallSubgroupHappyDom oSk oSpk tIk tEk kSec ct oOpk

/-- `bobPre` predicate for `Natural/Bug02` (independent of `kSec` contents). -/
def bug02BobPre (_oIk : IdentityKey) (oSk : PrivateKey) (oSpk : KeyPair)
    (tIk : IdentityKey) (tEk : PublicKey) (ct : List (BitVec 8))
    (oOpk : Option KeyPair) : Prop :=
  ∀ kSec, kSec.length = 3168 →
    Bug02HappyDom oSk oSpk tIk tEk kSec ct oOpk

/-- `CliProtocolModelOps` for `Bug03` (`k = .bug03`) and `Bug31` (`k = .bug31`). -/
noncomputable def recvPatchOps (k : PatchKind) : CliProtocolModelOps :=
  recvPqxdhMutOps (pqxdhPatchPreDecapsOk k.checkIk k.dh4Ik)
    (fun _ _ _ _ _ _ _ => True)
    (pqxdhPatchAcceptEval k.checkIk k.dh4Ik realCrypto.F kyber1024Decaps)

/-- `CliProtocolModelOps` for `Historical/SmallSubgroup`. -/
noncomputable def recvSmallSubgroupOps : CliProtocolModelOps :=
  recvPqxdhMutOps (fun _ _ _ _ _ _ _ => true) smallSubgroupBobPre
    (smallSubgroupAcceptEval realCrypto.F kyber1024Decaps)

/-- `CliProtocolModelOps` for `Natural/Bug02`. -/
noncomputable def recvBug02Ops : CliProtocolModelOps :=
  recvPqxdhMutOps (fun _ _ _ _ _ _ _ => true) bug02BobPre
    (bug02AcceptEval realCrypto.F kyber1024Decaps)

/-- Turnkey zero-excuse `CliExtProtocol` for `Natural/Bug03` and `Natural/Bug31`. -/
theorem cliExtProtocol_recv_pqxdhPatch (k : PatchKind) {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes
      tdataBytes)
    (hload : LoadedCtx ⊢
      CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hset_ctx : LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (hfind_ctx : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (hderive_ctx : LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (hbob_ctx : LoadedCtx ⊢ ProtocolInitBobSessionCtx pl)
    (hrc_ctx : LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx pl)
    (hmkg_ctx : LoadedCtx ⊢ ProtocolMkgGenCtx pl)
    (hcmk_ctx : LoadedCtx ⊢ ProtocolConsumeMkCtx pl)
    (hroLoc : LoadedCtx ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx pl)
    (hfmt_load : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hsym_acc : pl.symAddr pqxdhAcceptSym = pl.atomAddr k.atom.id)
    (hcode_acc : LoadedCtx ⊢ CodeAtomLoaded k.atom pl)
    (hnoVen_acc : ∀ off, pl.veneerAt k.atom.id off = none)
    (hro400 : LoadedCtx ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom
      pl)
    (hro4d0 : LoadedCtx ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.cst16_off4d0Atom pl)
    (hro362 : LoadedCtx ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
      pl)
    (hcanonCtx : LoadedCtx ⊢ ProtocolPqxdhCanonCtx pl)
    (htfCtx : LoadedCtx ⊢ EdwardsTorsionFreeCtx pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl := by exact {})
    (hplTf : EdwardsTorsionFreePlacement pl := by exact {}) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i P
      phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 i phdrAddr
      entryAddr tp phnum lseFlag featWord
    let abortPre := CliAbortPre (CliAbortTidEnv pl P tp tdataBytes)
    CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K
      (recvPatchOps k) abortPre :=
  cliExtProtocol_recv_pqxdhMut
    (pqxdhPatchPreDecapsOk k.checkIk k.dh4Ik) (fun _ _ _ _ _ _ _ => True)
    (pqxdhPatchAcceptEval k.checkIk k.dh4Ik realCrypto.F kyber1024Decaps)
    hfull hplFmt hrt hwire htls hload hprot hset_ctx hfind_ctx hcodecs
    hderive_ctx hbob_ctx hrc_ctx hmkg_ctx hcmk_ctx hroLoc hfmt_load
    fun sretAccPtr paramsPtr ctBoxPtr dqP dqCt oIk oSk oSpk tIk tEk kPub kSec
        ctBs oOpk selfS pa sa _ _ => by
      let hpl := cliStartupPlacement_of_full hfull
      let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 i phdrAddr
        entryAddr tp phnum lseFlag featWord
      have hnp : mainCtx ⊢
          CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
        mainCtx_to_loaded hload
      have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
      have hcrypto :=
        LibsignalBinary.Proofs.Cli.LinkExtSpqrSend.cliProtocolExtCrypto_of_nonProtocol
          hfull i P sp0 γ hnp hm_ctx
      have hsupp := cliRecvProtocolExtSupp (onExit := onExit) hfull hwire hnp
      have hcore : mainCtx ⊢ ProtocolCoreCtx pl := mainCtx_to_loaded hprot.core
      have hrt_ctx := nonProtocol_to_runtime hnp
      have hsha :=
        LibsignalBinary.Proofs.Cli.LinkExtSpqrSend.cli_sha256_compress_of_nonProtocol
          hfull i P sp0 γ hnp hm_ctx
      have hmc :=
        LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.cli_memcpy_uninit_of_nonProtocol
          (onExit := onExit) hfull hnp
      have hms_ :=
        LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.cli_memset_uninit_of_nonProtocol
          (onExit := onExit) hfull hnp
      rw [hsym_acc]
      exact pqxdh_patch_accept_ok k realCrypto.F kyber1024Decaps m
        sretAccPtr paramsPtr ctBoxPtr dqP dqCt oIk oSk oSpk tIk tEk kPub kSec
        ctBs oOpk selfS pa sa _ _ _ (Nat.le_refl _) (Nat.le_refl _)
        (Nat.le_refl _) (mainCtx_to_loaded hcode_acc) hnoVen_acc
        (mainCtx_to_loaded hro400) (mainCtx_to_loaded hro4d0)
        (mainCtx_to_loaded hro362) hcrypto.decaps_len
        (fun pa' sa' => hrt.rust_alloc_ok m pa' sa' hrt_ctx hm_ctx)
        (fun ptr sz pa' sa' =>
          LibsignalBinary.Proofs.Protocol.SessionMutators1.dealloc_no_refund_in_runtime_ctx
            m ptr sz pa' sa' hfull.protocolFull.core hrt_ctx hm_ctx)
        (hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx)
        (fun pkP dq pk =>
          LibsignalBinary.Proofs.Protocol.CoreVerify1.public_key_is_canonical_sym_ok
            (Rep := LibsignalBinary.Proofs.Crypto.Curve25519.Top.Ed51Rep) pkP dq pk
            hfull.protocolFull.core hplCanon (mainCtx_to_loaded hcanonCtx)
            hcrypto.mont_to_ed_ok
            (fun ptPtr dqPt pt Pt =>
              hcrypto.ed_torsion_free_ok ptPtr dqPt pt Pt hplTf
                (mainCtx_to_loaded htfCtx)))
        (fun sr skP pkP dqSk dqPk sk pk pa' sa' =>
          LibsignalBinary.Proofs.Protocol.CoreCurve.private_key_calculate_agreement_sym_ok
            m sr skP pkP dqSk dqPk sk pk pa' sa' hfull.protocolFull.core hrt
            hcrypto hcore
            (protocolExtRoCtx_to_mergedRo (nonProtocol_to_protocolExtRo hnp))
            hrt_ctx hm_ctx hsupp.subtle_black_box_dalek_ok)
        hsupp.kyber_decaps_term_ok hmc
        (fun hp icp ip op dqH dqC dqI prk info okmLen pa' sa' =>
          LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand.hkdf_expand_multi_info_atom_ok
            realCrypto.F (m.Heap pa' sa') hp icp ip op dqH dqC dqI prk info
            okmLen (mainCtx_to_loaded hprot.crypto)
            hfull.protocolFull.core.no_veneers (hsha pa' sa') hmc hms_)
        (fun op sp ip dqS dqI salt? ikm pa' sa' =>
          LibsignalBinary.Proofs.Protocol.CryptoHkdf1.hkdf_extract_atom_ok
            realCrypto.F (m.Heap pa' sa') op sp ip dqS dqI salt? ikm
            (mainCtx_to_loaded hprot.crypto) hfull.protocolFull.core.no_veneers
            (hsha pa' sa') hmc hms_)
        (fun selfP otherP dq cap bs other pa' sa' =>
          LibsignalBinary.Proofs.Protocol.AllocGrow.vec_append_elements_atom_ok
            m selfP otherP dq cap bs other pa' sa' hfull.protocolFull.core
            (mainCtx_to_loaded hprot.allocDrop) (mainCtx_to_loaded hcanonCtx)
            hrt_ctx hm_ctx)

/-- Turnkey zero-excuse `CliExtProtocol` for `Historical/SmallSubgroup`. -/
theorem cliExtProtocol_recv_smallSubgroup {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes
      tdataBytes)
    (hload : LoadedCtx ⊢
      CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hset_ctx : LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (hfind_ctx : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (hderive_ctx : LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (hbob_ctx : LoadedCtx ⊢ ProtocolInitBobSessionCtx pl)
    (hrc_ctx : LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx pl)
    (hmkg_ctx : LoadedCtx ⊢ ProtocolMkgGenCtx pl)
    (hcmk_ctx : LoadedCtx ⊢ ProtocolConsumeMkCtx pl)
    (hroLoc : LoadedCtx ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx pl)
    (hfmt_load : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hsym_acc : pl.symAddr pqxdhAcceptSym =
      pl.atomAddr smallSubgroupAcceptAtom.id)
    (hcode_acc : LoadedCtx ⊢ CodeAtomLoaded smallSubgroupAcceptAtom pl)
    (hnoVen_acc : ∀ off, pl.veneerAt smallSubgroupAcceptAtom.id off = none)
    (hro362 : LoadedCtx ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
      pl) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i P
      phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 i phdrAddr
      entryAddr tp phnum lseFlag featWord
    let abortPre := CliAbortPre (CliAbortTidEnv pl P tp tdataBytes)
    CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K
      recvSmallSubgroupOps abortPre :=
  cliExtProtocol_recv_pqxdhMut
    (fun _ _ _ _ _ _ _ => true) smallSubgroupBobPre
    (smallSubgroupAcceptEval realCrypto.F kyber1024Decaps)
    hfull hplFmt hrt hwire htls hload hprot hset_ctx hfind_ctx hcodecs
    hderive_ctx hbob_ctx hrc_ctx hmkg_ctx hcmk_ctx hroLoc hfmt_load
    fun sretAccPtr paramsPtr ctBoxPtr dqP dqCt oIk oSk oSpk tIk tEk kPub kSec
        ctBs oOpk selfS pa sa hbp hk3168 => by
      let hpl := cliStartupPlacement_of_full hfull
      let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 i phdrAddr
        entryAddr tp phnum lseFlag featWord
      have hnp : mainCtx ⊢
          CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
        mainCtx_to_loaded hload
      have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
      have hcrypto :=
        LibsignalBinary.Proofs.Cli.LinkExtSpqrSend.cliProtocolExtCrypto_of_nonProtocol
          hfull i P sp0 γ hnp hm_ctx
      have hsupp := cliRecvProtocolExtSupp (onExit := onExit) hfull hwire hnp
      have hcore : mainCtx ⊢ ProtocolCoreCtx pl := mainCtx_to_loaded hprot.core
      have hrt_ctx := nonProtocol_to_runtime hnp
      have hsha :=
        LibsignalBinary.Proofs.Cli.LinkExtSpqrSend.cli_sha256_compress_of_nonProtocol
          hfull i P sp0 γ hnp hm_ctx
      have hmc :=
        LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.cli_memcpy_uninit_of_nonProtocol
          (onExit := onExit) hfull hnp
      have hms_ :=
        LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.cli_memset_uninit_of_nonProtocol
          (onExit := onExit) hfull hnp
      rw [hsym_acc]
      exact small_subgroup_accept_ok m realCrypto.F kyber1024Decaps
        hcrypto.decaps_len (mainCtx_to_loaded hcode_acc) hnoVen_acc
        (mainCtx_to_loaded hro362)
        (fun pa' sa' => hrt.rust_alloc_ok m pa' sa' hrt_ctx hm_ctx)
        (fun ptr sz pa' sa' =>
          LibsignalBinary.Proofs.Protocol.SessionMutators1.dealloc_no_refund_in_runtime_ctx
            m ptr sz pa' sa' hfull.protocolFull.core hrt_ctx hm_ctx)
        (hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx)
        (fun sr skP pkP dqSk dqPk sk pk pa' sa' =>
          LibsignalBinary.Proofs.Protocol.CoreCurve.private_key_calculate_agreement_sym_ok
            m sr skP pkP dqSk dqPk sk pk pa' sa' hfull.protocolFull.core hrt
            hcrypto hcore
            (protocolExtRoCtx_to_mergedRo (nonProtocol_to_protocolExtRo hnp))
            hrt_ctx hm_ctx hsupp.subtle_black_box_dalek_ok)
        hsupp.kyber_decaps_term_ok hmc
        (fun hp icp ip op dqH dqC dqI prk info okmLen pa' sa' =>
          LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand.hkdf_expand_multi_info_atom_ok
            realCrypto.F (m.Heap pa' sa') hp icp ip op dqH dqC dqI prk info
            okmLen (mainCtx_to_loaded hprot.crypto)
            hfull.protocolFull.core.no_veneers (hsha pa' sa') hmc hms_)
        (fun op sp ip dqS dqI salt? ikm pa' sa' =>
          LibsignalBinary.Proofs.Protocol.CryptoHkdf1.hkdf_extract_atom_ok
            realCrypto.F (m.Heap pa' sa') op sp ip dqS dqI salt? ikm
            (mainCtx_to_loaded hprot.crypto) hfull.protocolFull.core.no_veneers
            (hsha pa' sa') hmc hms_)
        sretAccPtr paramsPtr ctBoxPtr dqP dqCt oIk oSk oSpk tIk tEk kPub kSec
        ctBs oOpk selfS pa sa (hbp kSec hk3168)

/-- Turnkey zero-excuse `CliExtProtocol` for `Natural/Bug02`. -/
theorem cliExtProtocol_recv_bug02 {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes
      tdataBytes)
    (hload : LoadedCtx ⊢
      CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hset_ctx : LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (hfind_ctx : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (hderive_ctx : LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (hbob_ctx : LoadedCtx ⊢ ProtocolInitBobSessionCtx pl)
    (hrc_ctx : LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx pl)
    (hmkg_ctx : LoadedCtx ⊢ ProtocolMkgGenCtx pl)
    (hcmk_ctx : LoadedCtx ⊢ ProtocolConsumeMkCtx pl)
    (hroLoc : LoadedCtx ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx pl)
    (hfmt_load : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hsym_acc : pl.symAddr pqxdhAcceptSym = pl.atomAddr bug02AcceptAtom.id)
    (hcode_acc : LoadedCtx ⊢ CodeAtomLoaded bug02AcceptAtom pl)
    (hnoVen_acc : ∀ off, pl.veneerAt bug02AcceptAtom.id off = none)
    (hro400 : LoadedCtx ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom
      pl)
    (hro4d0 : LoadedCtx ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.cst16_off4d0Atom pl)
    (hro362 : LoadedCtx ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
      pl)
    (hcanonCtx : LoadedCtx ⊢ ProtocolPqxdhCanonCtx pl)
    (htfCtx : LoadedCtx ⊢ EdwardsTorsionFreeCtx pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl := by exact {})
    (hplTf : EdwardsTorsionFreePlacement pl := by exact {}) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i P
      phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 i phdrAddr
      entryAddr tp phnum lseFlag featWord
    let abortPre := CliAbortPre (CliAbortTidEnv pl P tp tdataBytes)
    CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K
      recvBug02Ops abortPre :=
  cliExtProtocol_recv_pqxdhMut
    (fun _ _ _ _ _ _ _ => true) bug02BobPre
    (bug02AcceptEval realCrypto.F kyber1024Decaps)
    hfull hplFmt hrt hwire htls hload hprot hset_ctx hfind_ctx hcodecs
    hderive_ctx hbob_ctx hrc_ctx hmkg_ctx hcmk_ctx hroLoc hfmt_load
    fun sretAccPtr paramsPtr ctBoxPtr dqP dqCt oIk oSk oSpk tIk tEk kPub kSec
        ctBs oOpk selfS pa sa hbp hk3168 => by
      let hpl := cliStartupPlacement_of_full hfull
      let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 i phdrAddr
        entryAddr tp phnum lseFlag featWord
      have hnp : mainCtx ⊢
          CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
        mainCtx_to_loaded hload
      have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
      have hcrypto :=
        LibsignalBinary.Proofs.Cli.LinkExtSpqrSend.cliProtocolExtCrypto_of_nonProtocol
          hfull i P sp0 γ hnp hm_ctx
      have hsupp := cliRecvProtocolExtSupp (onExit := onExit) hfull hwire hnp
      have hcore : mainCtx ⊢ ProtocolCoreCtx pl := mainCtx_to_loaded hprot.core
      have hrt_ctx := nonProtocol_to_runtime hnp
      have hsha :=
        LibsignalBinary.Proofs.Cli.LinkExtSpqrSend.cli_sha256_compress_of_nonProtocol
          hfull i P sp0 γ hnp hm_ctx
      have hmc :=
        LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.cli_memcpy_uninit_of_nonProtocol
          (onExit := onExit) hfull hnp
      have hms_ :=
        LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.cli_memset_uninit_of_nonProtocol
          (onExit := onExit) hfull hnp
      rw [hsym_acc]
      exact bug02_accept_ok m realCrypto.F kyber1024Decaps hcrypto.decaps_len
        (mainCtx_to_loaded hcode_acc) hnoVen_acc
        (mainCtx_to_loaded hro400) (mainCtx_to_loaded hro4d0)
        (mainCtx_to_loaded hro362)
        (fun pa' sa' => hrt.rust_alloc_ok m pa' sa' hrt_ctx hm_ctx)
        (fun ptr sz pa' sa' =>
          LibsignalBinary.Proofs.Protocol.SessionMutators1.dealloc_no_refund_in_runtime_ctx
            m ptr sz pa' sa' hfull.protocolFull.core hrt_ctx hm_ctx)
        (hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx)
        (fun pkP dq pk =>
          LibsignalBinary.Proofs.Protocol.CoreVerify1.public_key_is_canonical_sym_ok
            (Rep := LibsignalBinary.Proofs.Crypto.Curve25519.Top.Ed51Rep) pkP dq pk
            hfull.protocolFull.core hplCanon (mainCtx_to_loaded hcanonCtx)
            hcrypto.mont_to_ed_ok
            (fun ptPtr dqPt pt Pt =>
              hcrypto.ed_torsion_free_ok ptPtr dqPt pt Pt hplTf
                (mainCtx_to_loaded htfCtx)))
        (fun sr skP pkP dqSk dqPk sk pk pa' sa' =>
          LibsignalBinary.Proofs.Protocol.CoreCurve.private_key_calculate_agreement_sym_ok
            m sr skP pkP dqSk dqPk sk pk pa' sa' hfull.protocolFull.core hrt
            hcrypto hcore
            (protocolExtRoCtx_to_mergedRo (nonProtocol_to_protocolExtRo hnp))
            hrt_ctx hm_ctx hsupp.subtle_black_box_dalek_ok)
        hsupp.kyber_decaps_term_ok hmc
        (fun hp icp ip op dqH dqC dqI prk info okmLen pa' sa' =>
          LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand.hkdf_expand_multi_info_atom_ok
            realCrypto.F (m.Heap pa' sa') hp icp ip op dqH dqC dqI prk info
            okmLen (mainCtx_to_loaded hprot.crypto)
            hfull.protocolFull.core.no_veneers (hsha pa' sa') hmc hms_)
        (fun op sp ip dqS dqI salt? ikm pa' sa' =>
          LibsignalBinary.Proofs.Protocol.CryptoHkdf1.hkdf_extract_atom_ok
            realCrypto.F (m.Heap pa' sa') op sp ip dqS dqI salt? ikm
            (mainCtx_to_loaded hprot.crypto) hfull.protocolFull.core.no_veneers
            (hsha pa' sa') hmc hms_)
        (fun selfP otherP dq cap bs other pa' sa' =>
          LibsignalBinary.Proofs.Protocol.AllocGrow.vec_append_elements_atom_ok
            m selfP otherP dq cap bs other pa' sa' hfull.protocolFull.core
            (mainCtx_to_loaded hprot.allocDrop) (mainCtx_to_loaded hcanonCtx)
            hrt_ctx hm_ctx)
        sretAccPtr paramsPtr ctBoxPtr dqP dqCt oIk oSk oSpk tIk tEk kPub kSec
        ctBs oOpk selfS pa sa (hbp kSec hk3168)

/-! ## 2. Turnkey Pure + Domain PreKey Evaluation Bridges -/

private theorem pkMeta_of_canonical
    {pm : CryptoGames.LibsignalSessionApi.PreKeySignalMessage}
    {m : CryptoVerification.E2E.PreKeyMessageFields}
    (hparse : CryptoVerification.SignalSession.Cli.RunProofs.Pksm.pksmParse
      m.bytes = some pm)
    (hin : m.inner.length < 2 ^ 64)
    (hinner : (match CryptoGames.LibsignalSession.SignalMessage.tryFrom
        CryptoVerification.LibsignalProtoCodec.protoSignalCodec m.inner with
      | .ok sm => sm.messageVersion == 4#8
      | .error _ => false) = true)
    (hcap : (wirePrekey :: m.bytes).length ≤
      CryptoVerification.SignalSession.stdinCapBytes) :
    LibsignalBinary.Proofs.Cli.Spec.pkToE? pm = some m ∧
    pm.message.messageVersion = 4#8 ∧
    (wirePrekey :: m.bytes).length ≤
      CryptoVerification.SignalSession.stdinCapBytes := by
  cases htry : CryptoGames.LibsignalSession.SignalMessage.tryFrom
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec m.inner with
  | error _ => rw [htry] at hinner; cases hinner
  | ok inner =>
    rw [htry] at hinner; simp only [beq_iff_eq] at hinner
    obtain ⟨pm', hparse', hpk', hmsg', _⟩ :=
      (LibsignalBinary.Proofs.Cli.MainBridge5.pksmParse_canonical_bytes m hin).2
        inner htry
    have hpm : pm' = pm := Option.some.inj (hparse'.symm.trans hparse)
    subst hpm
    exact ⟨hpk', by rw [hmsg']; exact hinner, hcap⟩

private theorem preKeyMsg_bytes_len_le
    (m : CryptoVerification.E2E.PreKeyMessageFields)
    (h1 : (CryptoGames.LibsignalSessionApi.Prost.uint32Field 1 m.opkId).length ≤ 16)
    (h5 : (CryptoGames.LibsignalSessionApi.Prost.uint32Field 5
      (some m.regId)).length ≤ 16)
    (h6 : (CryptoGames.LibsignalSessionApi.Prost.uint32Field 6
      (some m.spkId)).length ≤ 16)
    (h7 : (CryptoGames.LibsignalSessionApi.Prost.uint32Field 7
      (some m.kpkId)).length ≤ 16)
    (h4 : (CryptoGames.LibsignalSessionApi.Prost.varint m.inner.length).length ≤ 16)
    (hin : m.inner.length ≤ 100000) :
    (wirePrekey :: m.bytes).length ≤
      CryptoVerification.SignalSession.stdinCapBytes := by
  simp only [CryptoVerification.E2E.PreKeyMessageFields.bytes,
    CryptoGames.LibsignalSessionApi.ProtoPreKeySignalMessage.encode,
    CryptoGames.LibsignalSessionApi.Prost.bytesField,
    CryptoVerification.E2E.djbKey, CryptoVerification.E2E.kyberKey,
    List.length_cons, List.length_append, List.Vector.toList_length]
  have hk2 : (CryptoGames.LibsignalSessionApi.Prost.key 2 2).length +
      (CryptoGames.LibsignalSessionApi.Prost.varint (32 + 1)).length ≤ 16 := by
    decide +kernel
  have hk3 : (CryptoGames.LibsignalSessionApi.Prost.key 3 2).length +
      (CryptoGames.LibsignalSessionApi.Prost.varint (32 + 1)).length ≤ 16 := by
    decide +kernel
  have hk4 : (CryptoGames.LibsignalSessionApi.Prost.key 4 2).length ≤ 16 := by
    decide +kernel
  have hk8 : (CryptoGames.LibsignalSessionApi.Prost.key 8 2).length +
      (CryptoGames.LibsignalSessionApi.Prost.varint (1568 + 1)).length ≤ 16 := by
    decide +kernel
  have hcap : CryptoVerification.SignalSession.stdinCapBytes = 1048576 := rfl
  omega

private theorem inner0_tryFrom_v4 :
    (match CryptoGames.LibsignalSession.SignalMessage.tryFrom
        CryptoVerification.LibsignalProtoCodec.protoSignalCodec
        Witnesses.inner0Bytes with
      | .ok sm => sm.messageVersion == 4#8
      | .error _ => false) = true := by
  decide +kernel

private theorem innerOpk0_tryFrom_v4 :
    (match CryptoGames.LibsignalSession.SignalMessage.tryFrom
        CryptoVerification.LibsignalProtoCodec.protoSignalCodec
        Witnesses.innerOpk0Bytes with
      | .ok sm => sm.messageVersion == 4#8
      | .error _ => false) = true := by
  decide +kernel

private theorem cleanPksm0_meta :
    LibsignalBinary.Proofs.Cli.Spec.pkToE? cleanPksm0 = some cleanMsg0 ∧
    cleanPksm0.message.messageVersion = 4#8 ∧
    (wirePrekey :: cleanMsg0.bytes).length ≤
      CryptoVerification.SignalSession.stdinCapBytes :=
  pkMeta_of_canonical cleanPksm0_eq (by decide) inner0_tryFrom_v4
    (preKeyMsg_bytes_len_le cleanMsg0 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide))

private theorem highBitPksm_meta :
    LibsignalBinary.Proofs.Cli.Spec.pkToE? highBitPksm = some highBitMsg0 ∧
    highBitPksm.message.messageVersion = 4#8 ∧
    (wirePrekey :: highBitMsg0.bytes).length ≤
      CryptoVerification.SignalSession.stdinCapBytes :=
  pkMeta_of_canonical highBitPksm_eq (by decide) inner0_tryFrom_v4
    (preKeyMsg_bytes_len_le highBitMsg0 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide))

private theorem cleanPksmOpk0_meta :
    LibsignalBinary.Proofs.Cli.Spec.pkToE? cleanPksmOpk0 = some cleanMsgOpk0 ∧
    cleanPksmOpk0.message.messageVersion = 4#8 ∧
    (wirePrekey :: cleanMsgOpk0.bytes).length ≤
      CryptoVerification.SignalSession.stdinCapBytes :=
  pkMeta_of_canonical cleanPksmOpk0_eq (by decide) innerOpk0_tryFrom_v4
    (preKeyMsg_bytes_len_le cleanMsgOpk0 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide))

private theorem ite_err_eq_ok {α β : Type} {p : Prop} [Decidable p]
    {e : α} {t : Except α β} {x : β}
    (h : (if p then .error e else t) = .ok x) : t = .ok x := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; cases h
  · simp only [hp, ↓reduceIte] at h; exact h

private theorem pqxdhDeriveKeys_eq_lengths
    {F : CryptoGames.LibsignalSession.ShaCompress}
    {secrets rk pqr : List (BitVec 8)} {ck : ChainKey}
    (h : LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhDeriveKeys F secrets =
      (rk, ck, pqr)) :
    rk.length = 32 ∧ pqr.length = 32 := by
  have hl := pqxdhDeriveKeys_lengths F secrets
  rw [h] at hl; exact hl

private theorem pqxdhAcceptEval_lengths {oSk : PrivateKey} {oSpk : KeyPair}
    {tIk : IdentityKey} {tEk : PublicKey} {kSec ctBs : List (BitVec 8)}
    {oOpk : Option KeyPair} {rk : List (BitVec 8)} {ck : ChainKey}
    {pqr : List (BitVec 8)}
    (h : LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhAcceptEval realCrypto.F
        kyber1024Decaps oSk oSpk tIk tEk kSec ctBs oOpk = .ok (rk, ck, pqr)) :
    rk.length = 32 ∧ pqr.length = 32 := by
  unfold LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhAcceptEval at h
  have h := ite_err_eq_ok h
  have h := ite_err_eq_ok h
  have h := ite_err_eq_ok h
  have h := ite_err_eq_ok h
  cases oOpk with
  | none =>
    dsimp only at h
    cases ctBs with
    | nil => cases h
    | cons _ _ =>
      dsimp only at h
      have h := ite_err_eq_ok h
      have h := ite_err_eq_ok h
      injection h with h'; exact pqxdhDeriveKeys_eq_lengths h'
  | some opk =>
    dsimp only at h
    by_cases h4 : ((CryptoGames.RFC7748.x25519Ref opk.privateKey.bytes
        tEk.bytes).toList == List.replicate 32 0#8) = true
    · simp only [h4, ↓reduceIte] at h; cases h
    · simp only [h4] at h
      cases ctBs with
      | nil => cases h
      | cons _ _ =>
        dsimp only at h
        have h := ite_err_eq_ok h
        have h := ite_err_eq_ok h
        injection h with h'; exact pqxdhDeriveKeys_eq_lengths h'

private theorem pqxdhPatchAcceptEval_lengths {ci di : Bool} {oSk : PrivateKey}
    {oSpk : KeyPair} {tIk : IdentityKey} {tEk : PublicKey}
    {kSec ctBs : List (BitVec 8)} {oOpk : Option KeyPair}
    {rk : List (BitVec 8)} {ck : ChainKey} {pqr : List (BitVec 8)}
    (h : pqxdhPatchAcceptEval ci di realCrypto.F kyber1024Decaps oSk oSpk
        tIk tEk kSec ctBs oOpk = .ok (rk, ck, pqr)) :
    rk.length = 32 ∧ pqr.length = 32 := by
  unfold pqxdhPatchAcceptEval at h
  have h := ite_err_eq_ok h
  have h := ite_err_eq_ok h
  have h := ite_err_eq_ok h
  have h := ite_err_eq_ok h
  cases oOpk with
  | none =>
    dsimp only at h
    cases ctBs with
    | nil => cases h
    | cons _ _ =>
      dsimp only at h
      have h := ite_err_eq_ok h
      have h := ite_err_eq_ok h
      injection h with h'; exact pqxdhDeriveKeys_eq_lengths h'
  | some opk =>
    dsimp only at h
    by_cases h4 : ((CryptoGames.RFC7748.x25519Ref opk.privateKey.bytes
        (if di = true then tIk.publicKey else tEk).bytes).toList ==
        List.replicate 32 0#8) = true
    · simp only [h4, ↓reduceIte] at h; cases h
    · simp only [h4] at h
      cases ctBs with
      | nil => cases h
      | cons _ _ =>
        dsimp only at h
        have h := ite_err_eq_ok h
        have h := ite_err_eq_ok h
        injection h with h'; exact pqxdhDeriveKeys_eq_lengths h'

private theorem smallSubgroupAcceptEval_lengths {oSk : PrivateKey}
    {oSpk : KeyPair} {tIk : IdentityKey} {tEk : PublicKey}
    {kSec ctBs : List (BitVec 8)} {oOpk : Option KeyPair}
    {rk : List (BitVec 8)} {ck : ChainKey} {pqr : List (BitVec 8)}
    (h : smallSubgroupAcceptEval realCrypto.F kyber1024Decaps oSk oSpk
        tIk tEk kSec ctBs oOpk = .ok (rk, ck, pqr)) :
    rk.length = 32 ∧ pqr.length = 32 := by
  unfold smallSubgroupAcceptEval at h
  have h := ite_err_eq_ok h
  have h := ite_err_eq_ok h
  have h := ite_err_eq_ok h
  cases oOpk with
  | none =>
    dsimp only at h
    cases ctBs with
    | nil => cases h
    | cons _ _ =>
      dsimp only at h
      have h := ite_err_eq_ok h
      have h := ite_err_eq_ok h
      have h := ite_err_eq_ok h
      injection h with h'; exact pqxdhDeriveKeys_eq_lengths h'
  | some opk =>
    dsimp only at h
    by_cases h4 : ((CryptoGames.RFC7748.x25519Ref opk.privateKey.bytes
        tEk.bytes).toList == List.replicate 32 0#8) = true
    · simp only [h4, ↓reduceIte] at h; cases h
    · simp only [h4] at h
      cases ctBs with
      | nil => cases h
      | cons _ _ =>
        dsimp only at h
        have h := ite_err_eq_ok h
        have h := ite_err_eq_ok h
        have h := ite_err_eq_ok h
        injection h with h'; exact pqxdhDeriveKeys_eq_lengths h'

private theorem bug02AcceptEval_lengths {oSk : PrivateKey} {oSpk : KeyPair}
    {tIk : IdentityKey} {tEk : PublicKey} {kSec ctBs : List (BitVec 8)}
    {oOpk : Option KeyPair} {rk : List (BitVec 8)} {ck : ChainKey}
    {pqr : List (BitVec 8)}
    (h : bug02AcceptEval realCrypto.F kyber1024Decaps oSk oSpk
        tIk tEk kSec ctBs oOpk = .ok (rk, ck, pqr)) :
    rk.length = 32 ∧ pqr.length = 32 := by
  unfold bug02AcceptEval at h
  have h := ite_err_eq_ok h
  have h := ite_err_eq_ok h
  have h := ite_err_eq_ok h
  have h := ite_err_eq_ok h
  cases oOpk with
  | none =>
    dsimp only at h
    cases ctBs with
    | nil => cases h
    | cons _ _ =>
      dsimp only at h
      have h := ite_err_eq_ok h
      have h := ite_err_eq_ok h
      have h := ite_err_eq_ok h
      injection h with h'; exact pqxdhDeriveKeys_eq_lengths h'
  | some opk =>
    dsimp only at h
    by_cases h4 : ((CryptoGames.RFC7748.x25519Ref opk.privateKey.bytes
        tEk.bytes).toList == List.replicate 32 0#8) = true
    · simp only [h4, ↓reduceIte] at h; cases h
    · simp only [h4] at h
      cases ctBs with
      | nil => cases h
      | cons _ _ =>
        dsimp only at h
        have h := ite_err_eq_ok h
        have h := ite_err_eq_ok h
        have h := ite_err_eq_ok h
        injection h with h'; exact pqxdhDeriveKeys_eq_lengths h'

private theorem applyTrProto_trSessionAfter_of {pops : CliProtocolModelOps}
    (hsa : pops.trSessionAfter = cliProtocolOps.trSessionAfter)
    (tr : CryptoGames.LibsignalSession.TripleRatchet (List (BitVec 8)))
    (sd : LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoSessionData) :
    LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto tr
      (pops.trSessionAfter sd) =
    LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto tr sd := by
  rw [hsa]
  change LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto tr
    (LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trSessionAfter sd) = _
  unfold LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trSessionAfter
  split_ifs
  · cases LibsignalBinary.Proofs.Protocol.TripleRatchet10a.protoOptSenderChainDecode
      sd.senderChain <;> rfl
  · rfl

private theorem spqrRecvNoHdrDom_of_pops (pops : CliProtocolModelOps)
    (htrEx : pops.trExtract = cliProtocolOps.trExtract)
    (hspqr : pops.spqrRecvTerminates =
      BugInjection.Proofs.Computational.Tier1a.SpqrRecvNoDecaps.SpqrRecvNoHdrDom)
    {sd : LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoSessionData}
    {msgBs : List (BitVec 8)}
    (hbool : PrekeyRecvExec.spqrRecvNoHdrDomBool sd.pqRatchetState msgBs = true) :
    ∀ selfS tr, pops.trExtract sd selfS = .ok tr →
      pops.spqrRecvTerminates tr.pqrState msgBs := by
  rw [htrEx, hspqr]
  exact spqrRecvNoHdrDom_of_bobSd hbool

private theorem trExtract_inv_of_bobParts {pops : CliProtocolModelOps}
    (htrEx : pops.trExtract = cliProtocolOps.trExtract)
    {sd : LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoSessionData}
    (ht : LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight.TopStateTight
      realCrypto.F realPqxdhPrims.K sd.pqRatchetState)
    (hrc : sd.receiverChains = []) :
    ∀ selfS tr, pops.trExtract sd selfS = .ok tr →
      LibsignalBinary.Proofs.Cli.MainBridge3.RcsSeedInv tr.ratchet.receiverChains ∧
      LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight.TopStateTight
        realCrypto.F realPqxdhPrims.K tr.pqrState := by
  rw [htrEx]
  intro selfS tr htr
  change LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trExtract sd selfS =
    .ok tr at htr
  unfold LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trExtract at htr
  split_ifs at htr with h32
  · cases hsc : LibsignalBinary.Proofs.Protocol.TripleRatchet10a.protoOptSenderChainDecode
        sd.senderChain with
    | error _ => rw [hsc] at htr; cases htr
    | ok optSc =>
      rw [hsc] at htr; dsimp only at htr
      cases hl : LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.decodeIdentityKey
          sd.localIdentityPublic with
      | error _ => rw [hl] at htr; cases htr
      | ok localIk =>
        rw [hl] at htr; dsimp only at htr
        cases hr : LibsignalBinary.Proofs.Protocol.TripleRatchet4.protoRemoteIkDecode
            sd.remoteIdentityPublic with
        | error _ => rw [hr] at htr; cases htr
        | ok optR =>
          rw [hr] at htr
          cases optR with
          | none => cases htr
          | some remoteIk =>
            injection htr with htr'; subst htr'
            exact ⟨by simp [hrc, LibsignalBinary.Proofs.Cli.MainBridge3.RcsSeedInv], ht⟩

private theorem bobSd_of_spqrBool {accFast acc :
    PrivateKey → KeyPair → IdentityKey → PublicKey →
    List (BitVec 8) → List (BitVec 8) → Option KeyPair →
    Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8))}
    (hacc_eq : accFast = acc)
    (hlen : ∀ oSk oSpk tIk tEk kSec ctBs oOpk rk ck pqr,
      acc oSk oSpk tIk tEk kSec ctBs oOpk = .ok (rk, ck, pqr) →
      rk.length = 32 ∧ pqr.length = 32)
    (theirEk : PublicKey) (ctBs : List (BitVec 8)) (opk : Option KeyPair)
    (msgPq : List (BitVec 8))
    (hbool : (match evalBobFast accFast theirEk ctBs opk with
      | .ok sd => PrekeyRecvExec.spqrRecvNoHdrDomBool sd.pqRatchetState msgPq
      | .error _ => false) = true) :
    ∃ bobSd,
      (pqxdhBobEvalOf acc LibsignalBinary.Proofs.Cli.LinkBudgets.cliSpqrInitB2A
        bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 theirEk kpk9.pub.toList
        kpk9.sec.toList ctBs opk false bobSpkKp0).map mkBobSd = .ok bobSd ∧
      (SessionDataParts bobSd ∧
        LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight.TopStateTight
          realCrypto.F realPqxdhPrims.K bobSd.pqRatchetState ∧
        bobSd.sessionVersion = 4#32 ∧ bobSd.receiverChains = []) ∧
      bobSd.localIdentityPublic = bobIk0.serialize ∧
      bobSd.remoteIdentityPublic = aliceIk0.serialize ∧
      PrekeyRecvExec.spqrRecvNoHdrDomBool bobSd.pqRatchetState msgPq = true ∧
      evalBobFast accFast theirEk ctBs opk = .ok bobSd := by
  cases hbob : evalBobFast accFast theirEk ctBs opk with
  | error e => rw [hbob] at hbool; cases hbool
  | ok bobSd =>
    rw [hbob] at hbool
    have hbob_real : (pqxdhBobEvalOf acc
        LibsignalBinary.Proofs.Cli.LinkBudgets.cliSpqrInitB2A
        bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 theirEk kpk9.pub.toList
        kpk9.sec.toList ctBs opk false bobSpkKp0).map mkBobSd = .ok bobSd := by
      have h1 := hbob
      unfold evalBobFast at h1
      rw [hacc_eq, funext (fun u => funext (fun k => spqrInitB2AFast_eq u k))] at h1
      exact h1
    cases hraw : pqxdhBobEvalOf acc
        LibsignalBinary.Proofs.Cli.LinkBudgets.cliSpqrInitB2A
        bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 theirEk kpk9.pub.toList
        kpk9.sec.toList ctBs opk false bobSpkKp0 with
    | error e => rw [hraw] at hbob_real; cases hbob_real
    | ok sd0 =>
      rw [hraw] at hbob_real
      injection hbob_real with hmk
      obtain ⟨hp, ht, hv, hrc, hlik, hrik⟩ :=
        sessionDataParts_of_pqxdhBobEval (rReg := 1111#32) (lReg := 2222#32) hraw
          (fun _ _ _ h => hlen _ _ _ _ _ _ _ _ _ _ h)
      refine ⟨bobSd, by simp only [Except.map, hmk], ?_, ?_, ?_, hbool, rfl⟩
      · subst hmk; exact ⟨hp, ht, hv, hrc⟩
      · subst hmk; exact hlik
      · subst hmk; exact hrik

/-- `Natural/Bug19`: `cliExecPre` + mutant rejects `cleanMsg0` (`exit 1`). -/
theorem bug19_prekey_bridge :
    let inp := pqRecvInputs realPEParams bobSt0 (wirePrekey :: cleanMsg0.bytes)
      recvCoins0
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := recvPrekeyOnlyHrmOps recvBug19Ops recvMutStoresSpqrOps
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyDom
        realCrypto.F realPqxdhPrims.K recvBug19Ops recvMutStoresSpqrOps)
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyEval
        realCrypto.F realPqxdhPrims.K recvBug19Ops recvMutStoresSpqrOps)
      (hrmStackMax recvBug19Ops recvMutStoresSpqrOps)
    cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
      fs0.entries (CryptoGames.HMAC.keyToBytes32 recvCoins0)
      (wirePrekey :: cleanMsg0.bytes) ∧
    cliExecEval (cliRunEval hops) (.recv (partyAddress .A)) fs0
      (CryptoGames.HMAC.keyToBytes32 recvCoins0)
      (wirePrekey :: cleanMsg0.bytes) = .exited 1 [] (filesOf inp.files) := by
  obtain ⟨bobSd, hbob_eq, hbob_parts, hlik, hrik, hspqr_b, hbob_fast⟩ :=
    bobSd_of_spqrBool pqxdhAcceptEvalFast_eq
      (fun _ _ _ _ _ _ _ _ _ _ h => pqxdhAcceptEval_lengths h)
      ⟨Witnesses.baseKey0⟩
      (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0)
      none cleanPksm0.message.pqRatchet cleanMsg0_spqrRecvNoHdrDom_bool
  have htry_eq : LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
      realCrypto.F realPqxdhPrims.K recvBug19Ops bobSd cleanPksm0.message
      .preKey aliceAddrName (aliceAddrDev.zeroExtend 32)
      bobAddrName (bobAddrDev.zeroExtend 32)
      (CryptoGames.HMAC.keyToBytes32 recvCoins0) = .err := by
    have h1 := evalTryDecryptHsFast_eq (pops := recvBug19Ops) rfl rfl
      bug19CreateChainEvalFast_eq rfl rfl rfl rfl bobSd cleanPksm0.message .preKey
      aliceAddrName (aliceAddrDev.zeroExtend 32)
      bobAddrName (bobAddrDev.zeroExtend 32)
      abSendAddrs_eq_partyAddrsAB (evalIsSelfSend_false_of_iks hlik hrik)
      (CryptoGames.HMAC.keyToBytes32 recvCoins0)
    have h2 := bug19TryFast_isErr
    unfold bug19TryFast at h2
    rw [hbob_fast] at h2
    dsimp only at h2
    rw [← h1]
    rw [show recvBug19Ops.consumeMkEval =
      CryptoGames.LibsignalSession.RatchetState.consumeMessageKey from rfl]
    cases hres : RecvMutPure.evalTryDecryptHsFast
        RecvMutPure.bug19CreateChainEvalFast
        CryptoGames.LibsignalSession.RatchetState.consumeMessageKey bobSd
        cleanPksm0.message .preKey partyAddrsAB false
        (CryptoGames.HMAC.keyToBytes32 recvCoins0) with
    | err => rfl
    | ok _ => rw [hres] at h2; cases h2
    | panic => rw [hres] at h2; cases h2
  rw [show Witnesses.baseKey0 = cleanMsg0.baseKey from rfl,
      show Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0 =
        cleanMsg0.kyberCt.toList from rfl,
      show (none : Option KeyPair) = (cleanMsg0.opkId.map fun _ => bobOpkKp0) from rfl]
    at hbob_eq
  obtain ⟨hpre, heval⟩ := cliExec_freshBob_prekey_bridge (pops := recvBug19Ops)
    (st := bobSt0) rfl rfl rfl rfl bobSt0_inSpecDomain rfl rfl
    rfl recvCoins0 cleanPksm0_meta.2.2 cleanPksm0_eq cleanPksm0_meta.1
    rfl rfl rfl rfl cleanPksm0_meta.2.1 (fun _ h => by cases h)
    trivial trivial trivial trivial rfl
    (fun _ _ _ _ _ _ _ _ => trivial) rfl rfl rfl rfl rfl (fun _ h => h)
    trivial hbob_eq hbob_parts
    (spqrRecvNoHdrDom_of_pops recvBug19Ops rfl rfl hspqr_b)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ h => by rw [htry_eq] at h; cases h)
  rw [htry_eq] at heval
  exact ⟨hpre, heval⟩

/-- `Natural/Bug03`: `cliExecPre` + mutant accepts `highBitMsg0` (`exit 0`). -/
theorem bug03_prekey_bridge :
    let inp := pqRecvInputs realPEParams bobSt0 (wirePrekey :: highBitMsg0.bytes)
      recvCoins0
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := recvPrekeyOnlyHrmOps (recvPatchOps .bug03) recvMutStoresSpqrOps
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyDom
        realCrypto.F realPqxdhPrims.K (recvPatchOps .bug03) recvMutStoresSpqrOps)
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyEval
        realCrypto.F realPqxdhPrims.K (recvPatchOps .bug03) recvMutStoresSpqrOps)
      (hrmStackMax (recvPatchOps .bug03) recvMutStoresSpqrOps)
    cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
      fs0.entries (CryptoGames.HMAC.keyToBytes32 recvCoins0)
      (wirePrekey :: highBitMsg0.bytes) ∧
    ∃ out fs,
      cliExecEval (cliRunEval hops) (.recv (partyAddress .A)) fs0
        (CryptoGames.HMAC.keyToBytes32 recvCoins0)
        (wirePrekey :: highBitMsg0.bytes) = .exited 0 out fs := by
  obtain ⟨bobSd, hbob_eq, hbob_parts, hlik, hrik, hspqr_b, hbob_fast⟩ :=
    bobSd_of_spqrBool (pqxdhPatchAcceptEvalFast_eq true false)
      (fun _ _ _ _ _ _ _ _ _ _ h => pqxdhPatchAcceptEval_lengths h)
      ⟨Witnesses.highBitBaseKey0⟩
      (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0)
      none highBitPksm.message.pqRatchet bug03_spqrRecvNoHdrDom_bool
  have htry_ok : ∃ pt sd'',
      LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
        realCrypto.F realPqxdhPrims.K (recvPatchOps .bug03) bobSd
        highBitPksm.message .preKey aliceAddrName
        (aliceAddrDev.zeroExtend 32) bobAddrName
        (bobAddrDev.zeroExtend 32)
        (CryptoGames.HMAC.keyToBytes32 recvCoins0) = .ok (pt, sd'') := by
    have h1 := evalTryDecryptHsFast_eq (pops := recvPatchOps .bug03) rfl rfl
      createChainEvalFast_eq rfl rfl rfl rfl bobSd highBitPksm.message .preKey
      aliceAddrName (aliceAddrDev.zeroExtend 32)
      bobAddrName (bobAddrDev.zeroExtend 32)
      abSendAddrs_eq_partyAddrsAB (evalIsSelfSend_false_of_iks hlik hrik)
      (CryptoGames.HMAC.keyToBytes32 recvCoins0)
    have h2 := bug03TryFast_isOk
    unfold bug03TryFast at h2
    rw [hbob_fast] at h2
    dsimp only at h2
    rw [← h1]
    rw [show (recvPatchOps .bug03).consumeMkEval =
      CryptoGames.LibsignalSession.RatchetState.consumeMessageKey from rfl]
    cases hres : RecvMutPure.evalTryDecryptHsFast RecvMutPure.createChainEvalFast
        CryptoGames.LibsignalSession.RatchetState.consumeMessageKey bobSd
        highBitPksm.message .preKey partyAddrsAB false
        (CryptoGames.HMAC.keyToBytes32 recvCoins0) with
    | ok v => exact ⟨v.1, v.2, rfl⟩
    | err => rw [hres] at h2; cases h2
    | panic => rw [hres] at h2; cases h2
  obtain ⟨pt, sd'', htry_eq⟩ := htry_ok
  rw [show pqxdhPatchAcceptEval true false =
        pqxdhPatchAcceptEval PatchKind.bug03.checkIk PatchKind.bug03.dh4Ik from rfl,
      show Witnesses.highBitBaseKey0 = highBitMsg0.baseKey from rfl,
      show Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0 =
        highBitMsg0.kyberCt.toList from rfl,
      show (none : Option KeyPair) = (highBitMsg0.opkId.map fun _ => bobOpkKp0) from rfl]
    at hbob_eq
  obtain ⟨hpre, heval⟩ := cliExec_freshBob_prekey_bridge
    (pops := recvPatchOps .bug03) (st := bobSt0) rfl rfl rfl rfl
    bobSt0_inSpecDomain rfl rfl rfl recvCoins0
    highBitPksm_meta.2.2 highBitPksm_eq highBitPksm_meta.1 rfl rfl rfl rfl
    highBitPksm_meta.2.1 (fun _ h => by cases h)
    trivial trivial trivial trivial rfl (fun _ _ _ _ _ _ _ _ => trivial) rfl rfl
    rfl rfl rfl (fun _ h => h) trivial hbob_eq hbob_parts
    (spqrRecvNoHdrDom_of_pops (recvPatchOps .bug03) rfl rfl hspqr_b)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun pt' sd' h =>
      sessionDataBounded_of_parts
        (LibsignalBinary.Proofs.Cli.MainBridge3.sessionDataParts_hsTryDecrypt
          (pops := recvPatchOps .bug03)
          hbob_parts.1
          (trExtract_inv_of_bobParts (pops := recvPatchOps .bug03) rfl
            hbob_parts.2.1 hbob_parts.2.2.2)
          (fun tr' => applyTrProto_trSessionAfter_of (pops := recvPatchOps .bug03)
            rfl tr' bobSd)
          rfl h rfl))
  rw [htry_eq] at heval
  obtain ⟨serBs, _, hres⟩ := heval
  exact ⟨hpre, pt, _, hres.1⟩

/-- `Historical/SmallSubgroup`: `cliExecPre` + mutant accepts `highBitMsg0`
(`exit 0`). -/
theorem smallSubgroup_prekey_bridge :
    let inp := pqRecvInputs realPEParams bobSt0 (wirePrekey :: highBitMsg0.bytes)
      recvCoins0
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := recvPrekeyOnlyHrmOps recvSmallSubgroupOps recvMutStoresSpqrOps
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyDom
        realCrypto.F realPqxdhPrims.K recvSmallSubgroupOps recvMutStoresSpqrOps)
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyEval
        realCrypto.F realPqxdhPrims.K recvSmallSubgroupOps recvMutStoresSpqrOps)
      (hrmStackMax recvSmallSubgroupOps recvMutStoresSpqrOps)
    cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
      fs0.entries (CryptoGames.HMAC.keyToBytes32 recvCoins0)
      (wirePrekey :: highBitMsg0.bytes) ∧
    ∃ out fs,
      cliExecEval (cliRunEval hops) (.recv (partyAddress .A)) fs0
        (CryptoGames.HMAC.keyToBytes32 recvCoins0)
        (wirePrekey :: highBitMsg0.bytes) = .exited 0 out fs := by
  obtain ⟨bobSd, hbob_eq, hbob_parts, hlik, hrik, hspqr_b, hbob_fast⟩ :=
    bobSd_of_spqrBool smallSubgroupAcceptEvalFast_eq
      (fun _ _ _ _ _ _ _ _ _ _ h => smallSubgroupAcceptEval_lengths h)
      ⟨Witnesses.highBitBaseKey0⟩
      (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0)
      none highBitPksm.message.pqRatchet smallSubgroup_spqrRecvNoHdrDom_bool
  have hbp : smallSubgroupBobPre bobIk0 bobIdSk0 bobSpkKp0 aliceIk0
      ⟨highBitMsg0.baseKey⟩ (8#8 :: highBitMsg0.kyberCt.toList) none := by
    intro kSec hk
    have h0 := smallSubgroup_highBit_happyDom
    rcases h0 with ⟨h1, h2, h3, h4, _, h6⟩
    exact ⟨h1, h2, h3, h4, hk, h6⟩
  have htry_ok : ∃ pt sd'',
      LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
        realCrypto.F realPqxdhPrims.K recvSmallSubgroupOps bobSd
        highBitPksm.message .preKey aliceAddrName
        (aliceAddrDev.zeroExtend 32) bobAddrName
        (bobAddrDev.zeroExtend 32)
        (CryptoGames.HMAC.keyToBytes32 recvCoins0) = .ok (pt, sd'') := by
    have h1 := evalTryDecryptHsFast_eq (pops := recvSmallSubgroupOps) rfl rfl
      createChainEvalFast_eq rfl rfl rfl rfl bobSd highBitPksm.message .preKey
      aliceAddrName (aliceAddrDev.zeroExtend 32)
      bobAddrName (bobAddrDev.zeroExtend 32)
      abSendAddrs_eq_partyAddrsAB (evalIsSelfSend_false_of_iks hlik hrik)
      (CryptoGames.HMAC.keyToBytes32 recvCoins0)
    have h2 := smallSubgroupTryFast_isOk
    unfold smallSubgroupTryFast at h2
    rw [hbob_fast] at h2
    dsimp only at h2
    rw [← h1]
    rw [show recvSmallSubgroupOps.consumeMkEval =
      CryptoGames.LibsignalSession.RatchetState.consumeMessageKey from rfl]
    cases hres : RecvMutPure.evalTryDecryptHsFast RecvMutPure.createChainEvalFast
        CryptoGames.LibsignalSession.RatchetState.consumeMessageKey bobSd
        highBitPksm.message .preKey partyAddrsAB false
        (CryptoGames.HMAC.keyToBytes32 recvCoins0) with
    | ok v => exact ⟨v.1, v.2, rfl⟩
    | err => rw [hres] at h2; cases h2
    | panic => rw [hres] at h2; cases h2
  obtain ⟨pt, sd'', htry_eq⟩ := htry_ok
  rw [show Witnesses.highBitBaseKey0 = highBitMsg0.baseKey from rfl,
      show Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0 =
        highBitMsg0.kyberCt.toList from rfl,
      show (none : Option KeyPair) = (highBitMsg0.opkId.map fun _ => bobOpkKp0) from rfl]
    at hbob_eq
  obtain ⟨hpre, heval⟩ := cliExec_freshBob_prekey_bridge
    (pops := recvSmallSubgroupOps) (st := bobSt0) rfl rfl rfl rfl
    bobSt0_inSpecDomain rfl rfl rfl recvCoins0
    highBitPksm_meta.2.2 highBitPksm_eq highBitPksm_meta.1 rfl rfl rfl rfl
    highBitPksm_meta.2.1 (fun _ h => by cases h)
    trivial trivial trivial trivial rfl (fun _ _ _ _ _ _ _ _ => trivial) rfl rfl
    rfl rfl rfl (fun _ h => h) hbp hbob_eq hbob_parts
    (spqrRecvNoHdrDom_of_pops recvSmallSubgroupOps rfl rfl hspqr_b)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun pt' sd' h =>
      sessionDataBounded_of_parts
        (LibsignalBinary.Proofs.Cli.MainBridge3.sessionDataParts_hsTryDecrypt
          (pops := recvSmallSubgroupOps)
          hbob_parts.1
          (trExtract_inv_of_bobParts (pops := recvSmallSubgroupOps) rfl
            hbob_parts.2.1 hbob_parts.2.2.2)
          (fun tr' => applyTrProto_trSessionAfter_of (pops := recvSmallSubgroupOps)
            rfl tr' bobSd)
          rfl h rfl))
  rw [htry_eq] at heval
  obtain ⟨serBs, _, hres⟩ := heval
  exact ⟨hpre, pt, _, hres.1⟩

/-- `Natural/Bug31`: `cliExecPre` + mutant rejects `cleanMsgOpk0` (`exit 1`). -/
theorem bug31_prekey_bridge :
    let inp := pqRecvInputs realPEParams bobSt0Opk
      (wirePrekey :: cleanMsgOpk0.bytes) recvCoins0
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := recvPrekeyOnlyHrmOps (recvPatchOps .bug31) recvMutStoresSpqrOps
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyDom
        realCrypto.F realPqxdhPrims.K (recvPatchOps .bug31) recvMutStoresSpqrOps)
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyEval
        realCrypto.F realPqxdhPrims.K (recvPatchOps .bug31) recvMutStoresSpqrOps)
      (hrmStackMax (recvPatchOps .bug31) recvMutStoresSpqrOps)
    cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
      fs0.entries (CryptoGames.HMAC.keyToBytes32 recvCoins0)
      (wirePrekey :: cleanMsgOpk0.bytes) ∧
    cliExecEval (cliRunEval hops) (.recv (partyAddress .A)) fs0
      (CryptoGames.HMAC.keyToBytes32 recvCoins0)
      (wirePrekey :: cleanMsgOpk0.bytes) = .exited 1 [] (filesOf inp.files) := by
  obtain ⟨bobSd, hbob_eq, hbob_parts, hlik, hrik, hspqr_b, hbob_fast⟩ :=
    bobSd_of_spqrBool (pqxdhPatchAcceptEvalFast_eq false true)
      (fun _ _ _ _ _ _ _ _ _ _ h => pqxdhPatchAcceptEval_lengths h)
      ⟨Witnesses.baseKey0⟩
      (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0)
      (some bobOpkKp0) cleanPksmOpk0.message.pqRatchet
      bug31_spqrRecvNoHdrDom_bool
  have htry_eq : LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
      realCrypto.F realPqxdhPrims.K (recvPatchOps .bug31) bobSd
      cleanPksmOpk0.message .preKey aliceAddrName
      (aliceAddrDev.zeroExtend 32) bobAddrName
      (bobAddrDev.zeroExtend 32)
      (CryptoGames.HMAC.keyToBytes32 recvCoins0) = .err := by
    have h1 := evalTryDecryptHsFast_eq (pops := recvPatchOps .bug31) rfl rfl
      createChainEvalFast_eq rfl rfl rfl rfl bobSd cleanPksmOpk0.message .preKey
      aliceAddrName (aliceAddrDev.zeroExtend 32)
      bobAddrName (bobAddrDev.zeroExtend 32)
      abSendAddrs_eq_partyAddrsAB (evalIsSelfSend_false_of_iks hlik hrik)
      (CryptoGames.HMAC.keyToBytes32 recvCoins0)
    have h2 := bug31TryFast_isErr
    unfold bug31TryFast at h2
    rw [hbob_fast] at h2
    dsimp only at h2
    rw [← h1]
    rw [show (recvPatchOps .bug31).consumeMkEval =
      CryptoGames.LibsignalSession.RatchetState.consumeMessageKey from rfl]
    cases hres : RecvMutPure.evalTryDecryptHsFast RecvMutPure.createChainEvalFast
        CryptoGames.LibsignalSession.RatchetState.consumeMessageKey bobSd
        cleanPksmOpk0.message .preKey partyAddrsAB false
        (CryptoGames.HMAC.keyToBytes32 recvCoins0) with
    | err => rfl
    | ok _ => rw [hres] at h2; cases h2
    | panic => rw [hres] at h2; cases h2
  rw [show pqxdhPatchAcceptEval false true =
        pqxdhPatchAcceptEval PatchKind.bug31.checkIk PatchKind.bug31.dh4Ik from rfl,
      show Witnesses.baseKey0 = cleanMsgOpk0.baseKey from rfl,
      show Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0 =
        cleanMsgOpk0.kyberCt.toList from rfl,
      show some bobOpkKp0 = (cleanMsgOpk0.opkId.map fun _ => bobOpkKp0) from rfl]
    at hbob_eq
  obtain ⟨hpre, heval⟩ := cliExec_freshBob_prekey_bridge
    (pops := recvPatchOps .bug31) (st := bobSt0Opk) (m := cleanMsgOpk0)
    (pm := cleanPksmOpk0) rfl rfl rfl rfl
    bobSt0Opk_inSpecDomain rfl rfl rfl recvCoins0
    cleanPksmOpk0_meta.2.2 cleanPksmOpk0_eq cleanPksmOpk0_meta.1 rfl rfl rfl rfl
    cleanPksmOpk0_meta.2.1 (fun j hj => by injection hj with hj'; subst hj'; rfl)
    trivial trivial trivial trivial rfl (fun _ _ _ _ _ _ _ _ => trivial) rfl rfl
    rfl rfl rfl (fun _ h => h) trivial hbob_eq hbob_parts
    (spqrRecvNoHdrDom_of_pops (recvPatchOps .bug31) rfl rfl hspqr_b)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ h => by rw [htry_eq] at h; cases h)
  rw [htry_eq] at heval
  exact ⟨hpre, heval⟩

/-- `Natural/Bug02`: `cliExecPre` + mutant rejects `cleanMsg0` (`exit 1`). -/
theorem bug02_prekey_bridge :
    let inp := pqRecvInputs realPEParams bobSt0 (wirePrekey :: cleanMsg0.bytes)
      recvCoins0
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := recvPrekeyOnlyHrmOps recvBug02Ops recvMutStoresSpqrOps
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyDom
        realCrypto.F realPqxdhPrims.K recvBug02Ops recvMutStoresSpqrOps)
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyEval
        realCrypto.F realPqxdhPrims.K recvBug02Ops recvMutStoresSpqrOps)
      (hrmStackMax recvBug02Ops recvMutStoresSpqrOps)
    cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
      fs0.entries (CryptoGames.HMAC.keyToBytes32 recvCoins0)
      (wirePrekey :: cleanMsg0.bytes) ∧
    cliExecEval (cliRunEval hops) (.recv (partyAddress .A)) fs0
      (CryptoGames.HMAC.keyToBytes32 recvCoins0)
      (wirePrekey :: cleanMsg0.bytes) = .exited 1 [] (filesOf inp.files) := by
  obtain ⟨bobSd, hbob_eq, hbob_parts, hlik, hrik, hspqr_b, hbob_fast⟩ :=
    bobSd_of_spqrBool bug02AcceptEvalFast_eq
      (fun _ _ _ _ _ _ _ _ _ _ h => bug02AcceptEval_lengths h)
      ⟨Witnesses.baseKey0⟩
      (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0)
      none cleanPksm0.message.pqRatchet bug02_spqrRecvNoHdrDom_bool
  have hbp : bug02BobPre bobIk0 bobIdSk0 bobSpkKp0 aliceIk0
      ⟨cleanMsg0.baseKey⟩ (8#8 :: cleanMsg0.kyberCt.toList) none := by
    intro kSec hk
    have h0 := bug02_cleanMsg0_happyDom
    rcases h0 with ⟨h1, h2, h3, h4, h5, _, h7⟩
    exact ⟨h1, h2, h3, h4, h5, hk, h7⟩
  have htry_eq : LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
      realCrypto.F realPqxdhPrims.K recvBug02Ops bobSd cleanPksm0.message
      .preKey aliceAddrName (aliceAddrDev.zeroExtend 32)
      bobAddrName (bobAddrDev.zeroExtend 32)
      (CryptoGames.HMAC.keyToBytes32 recvCoins0) = .err := by
    have h1 := evalTryDecryptHsFast_eq (pops := recvBug02Ops) rfl rfl
      createChainEvalFast_eq rfl rfl rfl rfl bobSd cleanPksm0.message .preKey
      aliceAddrName (aliceAddrDev.zeroExtend 32)
      bobAddrName (bobAddrDev.zeroExtend 32)
      abSendAddrs_eq_partyAddrsAB (evalIsSelfSend_false_of_iks hlik hrik)
      (CryptoGames.HMAC.keyToBytes32 recvCoins0)
    have h2 := bug02TryFast_isErr
    unfold bug02TryFast at h2
    rw [hbob_fast] at h2
    dsimp only at h2
    rw [← h1]
    rw [show recvBug02Ops.consumeMkEval =
      CryptoGames.LibsignalSession.RatchetState.consumeMessageKey from rfl]
    cases hres : RecvMutPure.evalTryDecryptHsFast RecvMutPure.createChainEvalFast
        CryptoGames.LibsignalSession.RatchetState.consumeMessageKey bobSd
        cleanPksm0.message .preKey partyAddrsAB false
        (CryptoGames.HMAC.keyToBytes32 recvCoins0) with
    | err => rfl
    | ok _ => rw [hres] at h2; cases h2
    | panic => rw [hres] at h2; cases h2
  rw [show Witnesses.baseKey0 = cleanMsg0.baseKey from rfl,
      show Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0 =
        cleanMsg0.kyberCt.toList from rfl,
      show (none : Option KeyPair) = (cleanMsg0.opkId.map fun _ => bobOpkKp0) from rfl]
    at hbob_eq
  obtain ⟨hpre, heval⟩ := cliExec_freshBob_prekey_bridge (pops := recvBug02Ops)
    (st := bobSt0) rfl rfl rfl rfl bobSt0_inSpecDomain rfl rfl
    rfl recvCoins0 cleanPksm0_meta.2.2 cleanPksm0_eq cleanPksm0_meta.1
    rfl rfl rfl rfl cleanPksm0_meta.2.1 (fun _ h => by cases h)
    trivial trivial trivial trivial rfl
    (fun _ _ _ _ _ _ _ _ => trivial) rfl rfl rfl rfl rfl (fun _ h => h)
    hbp hbob_eq hbob_parts
    (spqrRecvNoHdrDom_of_pops recvBug02Ops rfl rfl hspqr_b)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ h => by rw [htry_eq] at h; cases h)
  rw [htry_eq] at heval
  exact ⟨hpre, heval⟩

end BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf
