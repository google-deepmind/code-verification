/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSend1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs
import LibsignalBinary.Proofs.Cli.SpqrSendDefs
import LibsignalBinary.Proofs.Cli.SpqrSendEncryptLayout
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Cli.AutoCliEngine
import LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5OtrEncryptCoinsDecomp

/-!
# Verification of `<OutgoingTripleRatchet>::encrypt::<Coins>` (`Cli.SpqrSendEncrypt`)

Proves via ProofLib V5 (`cliOtrEncryptCoins_l1` with outgoing stack-argument bridging
for `SignalMessage::new`) the terminating `AbiCallOk` contract (`otr_encrypt_coins_atom_ok`), the
`SampleNTT` divergence propagation theorem (`otr_encrypt_coins_reaches_stuck`), and the
`index = 0xffff_ffff` chain-key overflow panic theorem (`otr_encrypt_coins_index_max_panic`) for
`otrEncryptCoinsAtom` (`219` instructions, `876` bytes) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendEncrypt

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches ExecAt
  CodeAtomLoaded StackBelow regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
  pure_sepConj_intro_left pure_sepConj_elim_left sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers CallSig CallSpec FnSpecAt)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.AES256 (aes256Enc)
open CryptoGames.CBC (blockToBytesLE)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (Salt bytesToKey32)
open CryptoGames.Ratchet (chainHmac chainKeySeed)
open CryptoGames.LibsignalSession (
  ShaCompress ChainKey MessageKeyGenerator SignalMessage OutgoingTripleRatchet aesCbcEncrypt
)
open CryptoVerification.LibsignalSpqrV1 (
  Error spqrDeps spqrHkdfWith spqrV1 send sendPanicsB MlKem Send
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own OptVecU8Own PublicKeyAt KeyPairAt IdentityKeyAt ChainKeyAt
  OutgoingTripleRatchetOwn SignalMessageOwn SignalMessageResultOwn
)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv featuresAesStorageSym)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (aes256CbcEncryptSpec)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  spqrSendCoinsAtom otrEncryptCoinsAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx
  spqrErrorFmtSym chainKeyMessageKeysSym chainKeyNextChainKeySym
  messageKeyGenGenerateKeysSym signalMessageNewSym aes256CbcEncryptSym allocFormatInnerSym
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrErrorOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  SendResultOwn SpqrSendSampleNttTerminates SampleNttStuckPost
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (
  coinsTapePad spqrSendTapeAfter
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  SpqrSendMlKemOk spqrSendNextPtrAfter spqrSendCoinsSpec otrEncryptPureWith otrEncryptCoinsSpec
  MessageKeysAt OtrValidAddrs CliSpqrSendBudgets CliSpqrSendExtDeps SignalMessageBuilder MkgGenerator
  chainKeyMessageKeysCallSpec messageKeyGenGenerateKeysCallSpec chainKeyNextChainKeyCallSpec
  signalMessageNewCallSpec allocFmtFormatInnerErrSpec
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure (
  sendPanicsPureB_of_sendPanicsB spqrSend_dichotomy maxOverSpqrMsgLen le_maxOverSpqrMsgLen
  otrEncryptPhysNeed otrEncryptSlotsNeed otrEncryptStackNeed otrEncrypt_outLen_bounds
  ofNat64_eq_zero_iff cmn1_niche_eq_zero cmn1_ne_zero_of_lt_pow63
  aesCbcEncResultOwn_mk_eq keyToBytes32_len blockToBytesLE_len ctext_length_eq_outLen
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptLayout (
  freeBlockNoRefundSpec dealloc_block_no_refund_ok
  OptVecU8Rest optVecU8Own_to_u64_q0 optVecU8Own_of_u64_q0 VecU8TailOwn vecU8_backing_split_read
  SignalMessageBackings signalMessageOwn_to_chunks signalMessageOwn_of_chunks
  SpqrErrorRest spqrErrorOwn_to_chunks spqrErrorOwn_of_chunks spqrErrorOwn_to_raw24
  signalMessageResultOwn_error_invalidState
)
open LibsignalBinary.Generated.Cli (
  str1_1_off567Atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_81Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_83Atom libsignal_cli_ratchet_cst16_off60Atom
)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (leBytes64_word64_exact)
open LibsignalBinary.Proofs.Cli.SpqrSend1a (
  CliSpqrSendPanicExtDeps chainKeyNextChainKeyPanicSpec
)
open LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams (spqrSend_fmt_bounded)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)
open ProofLib.V4 (SymId CallConvId AllocaId Val V4CallSpec wpBlockTerm wpFnTerm)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx FrameChunksAbLayout aapcs64CallConv aapcs64Sret arm64V4Arch
  frameChunksCallerSp frameChunksCallerSp_eq_ab0
  Arm64AbiLowerSoundTermNoTpidrWithTailAlloca
  arm64AtomBridge_abiLowerSoundTermNoTpidrWithSp
  callConvToCallSig?
)
open ProofLib.Arm64.V4.Bridges (
  mkV4GprSpec matchGprList callConvToCallSig?_aapcs64Sret
)
open ProofLib.Core.V5 (MidProg progArch midAllocaRes)
open ProofLib.Arm64.V5 (
  mkV4SretSpec Arm64ExtSound Arm64ExtSoundAtSp arm64ExtSound_empty arm64ExtSoundAtSp_of_extSound
  arm64ExtSound_withCallFam_abiCallOk_gpr arm64ExtSound_withCallFam_sret
  arm64ExtSoundAtSp_withCall_sretWithSp
  fnSpecAt_toCallSpecAtSp_ofCallSpecSretWithSp FnSpecAt.ofAbiCallOk_sret_withSp
  V4CallSpec.ofCallSpecSretWithSp
  machEnvCtxAtSp machEnvCtxAtSp_fnSpecAt
  abiCallOk_of_wpFnTerm_noTpidrWithSp
  aapcs64GprVals
)
open GeneratedLean.VDec.CliV5OtrEncryptCoinsDecomp (
  cliOtrEncryptCoins_cc cliOtrEncryptCoins_ccTable cliOtrEncryptCoins_hints
  cliOtrEncryptCoins_l1 cliOtrEncryptCoins_atom_ok
)

/-! ## 1. V5 Bridge, Outgoing-Stack-Arg Adapters, & Memory Helpers -/

section V5Infra

attribute [local irreducible]
  SpqrOnceStorageInv maxOverSpqrMsgLen
  ChainKey.messageKeys MessageKeyGenerator.generateKeys
  aesCbcEncrypt SignalMessage.new

private theorem ctx_otr_encrypt_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded otrEncryptCoinsAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

private def otrEncryptSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr spqrSendCoinsAtom.id
  | 1 => pl.symAddr chainKeyMessageKeysSym
  | 2 => pl.symAddr messageKeyGenGenerateKeysSym
  | 3 => pl.symAddr aes256CbcEncryptSym
  | 4 => pl.symAddr signalMessageNewSym
  | 5 => pl.symAddr chainKeyNextChainKeySym
  | 6 => pl.symAddr rustDeallocSym
  | 7 => pl.symAddr spqrErrorFmtSym
  | 8 => pl.atomAddr str1_1_off567Atom.id
  | 9 => pl.symAddr allocFormatInnerSym
  | 10 => pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_81Atom.id
  | 11 => pl.symAddr "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER"
  | 12 => pl.atomAddr libsignal_cli_ratchet_cst16_off60Atom.id
  | 13 => pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_83Atom.id
  | _ => pl.atomAddr otrEncryptCoinsAtom.id

private theorem arm64ExtSoundAtSp_withCallFam_sretWithSp {α : Type _}
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {callerSp : BitVec 64}
    {sym : SymId} {ccId : CallConvId} {nArgs : Nat} {sn : α → Nat} {specFam : α → CallSpec}
    (hPrev : Arm64ExtSoundAtSp onExit ctx ext stackOf callerSp .sysv)
    (hCc : ext.callConvs.lookup ccId = some (aapcs64Sret nArgs))
    (hSigEq : ∀ x, (specFam x).sig = (CallSig.sret nArgs (sn x) .sysv).withSp)
    (hStack : ∀ x, sn x ≤ stackOf sym)
    (hFn : ∀ x, ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (specFam x))
    (hA : nArgs ≤ 8 := by omega) :
    Arm64ExtSoundAtSp onExit ctx
      (ext.withCallFam sym ccId fun x => V4CallSpec.ofCallSpecSretWithSp ccId nArgs callerSp (specFam x))
      stackOf callerSp .sysv := by
  intro s cId c sig sp hCall hLk hSig
  rcases hCall with ⟨rfl, rfl, x, rfl⟩ | hOld
  · change ext.callConvs.lookup cId = some c at hLk
    rw [hCc] at hLk; cases hLk
    rw [callConvToCallSig?_aapcs64Sret nArgs (stackOf s) .sysv hA] at hSig; cases hSig
    exact fnSpecAt_toCallSpecAtSp_ofCallSpecSretWithSp (hSigEq x) (hStack x) (hFn x) hA
  · exact hPrev s cId c sig sp hOld hLk hSig

private theorem cliOtrEncryptCoins_noTls :
    ProofLib.Arm64.V4.fnUsesTlsBase cliOtrEncryptCoins_l1 = false := by
  decide +kernel

private theorem cliOtrEncryptCoins_noTailCall :
    ∀ (ab : AllocaId → BitVec 64) (desc : ProofLib.Arm64.V4.Arm64AtomCalleeDesc)
      (_calleeCc : ProofLib.V4.CallConv Arm64Loc) (_sig : CallSig) (_spec : V4CallSpec SepProp),
      FrameChunksAbLayout cliOtrEncryptCoins_hints.frameSize cliOtrEncryptCoins_hints.chunks ab →
      (∃ b ∈ cliOtrEncryptCoins_l1.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
      False := by
  intro _ _ _ _ _ _ h
  exact ProofLib.Arm64.V4.no_tailCall_of_blocks_all (by decide +kernel) h

private theorem resolveTarget_symbol_zero (pl : LinkPlacement) (s : String) :
    pl.resolveTarget (.sym s false) 0 = pl.symAddr s := by
  simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]

private theorem resolveTarget_atom_zero (pl : LinkPlacement) (id : AtomSep.ObjLink.AtomId) :
    pl.resolveTarget (.atom id 0) 0 = pl.atomAddr id := by
  simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]

private theorem otrEncryptCoins_abiCallOk_of_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    {extFn : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {stackOf : SymId → Nat} {maxCallee : Nat} {abiSpec : AbiSpec}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hStackLe : ∀ d ∈ cliOtrEncryptCoins_hints.callees, stackOf d.sym ≤ maxCallee)
    (hSymAddr : ∀ ab, (extFn ab).symAddr = otrEncryptSymAddr pl)
    (hCcTable : ∀ ab, (extFn ab).callConvs = cliOtrEncryptCoins_ccTable)
    (hExt : ∀ ab, FrameChunksAbLayout cliOtrEncryptCoins_hints.frameSize cliOtrEncryptCoins_hints.chunks ab →
      Arm64ExtSoundAtSp onExit ctx (extFn ab) stackOf (ab 0) .sysv)
    (hStackNeed : 640 + maxCallee ≤ abiSpec.stackNeed)
    (preFn : List (BitVec 64) → SepProp)
    (postFn : List (BitVec 64) → SepProp)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn [rb.x0, rb.x1, rb.x2, rb.x3, rb.x4, rb.x5])
    (hPost : ∀ rb rb' : MachineRegs, postFn [rb.x0, rb.x1, rb.x2, rb.x3, rb.x4, rb.x5] ⊢ abiSpec.post rb rb')
    (hWp : ∀ (x0 x1 x2 x3 x4 x5 : BitVec 64) (ab : AllocaId → BitVec 64),
      FrameChunksAbLayout cliOtrEncryptCoins_hints.frameSize cliOtrEncryptCoins_hints.chunks ab →
      (preFn [x0, x1, x2, x3, x4, x5] ∗
        midAllocaRes arm64V4Arch.logic cliOtrEncryptCoins_l1.allocas ab) ⊢
        wpFnTerm (progArch arm64V4Arch .erased MidProg.empty (extFn ab) { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (extFn ab) { tlsBase := 0#64 } cliOtrEncryptCoins_l1 ab
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic cliOtrEncryptCoins_l1.allocas ab ∗
            matchGprList 0 rets fun _ => postFn [x0, x1, x2, x3, x4, x5]))
          (fun rets => |==> matchGprList 0 rets fun _ => postFn [x0, x1, x2, x3, x4, x5])
          (fun o _ => onExit o)
          [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4, .int .w64 x5]) :
    AbiCallOk onExit (pl.atomAddr otrEncryptCoinsAtom.id) ctx abiSpec := by
  have hcode := ctx_otr_encrypt_code hctx
  have hVen : ctx ⊢ AtomVeneersLoaded otrEncryptCoinsAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (atomVeneersLoaded_of_noVeneers (hpl.no_veneers otrEncryptCoinsAtom.id))
  have hSpEq : ∀ ab, frameChunksCallerSp cliOtrEncryptCoins_hints.frameSize
      cliOtrEncryptCoins_hints.chunks ab = ab 0 := fun _ => frameChunksCallerSp_eq_ab0 (by decide)
  have hLowerL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWithSp
    onExit otrEncryptCoinsAtom pl ctx cliOtrEncryptCoins_ccTable cliOtrEncryptCoins_cc
    cliOtrEncryptCoins_hints cliOtrEncryptCoins_l1
    (fun ab => machEnvCtxAtSp onExit ctx (extFn ab) stackOf (ab 0) .sysv)
    maxCallee (fun d => stackOf d.sym) rfl (fun _ h => h) hcode hVen
    cliOtrEncryptCoins_atom_ok hStackLe
    (by
      intro ab desc calleeCc sig spec hLay _ hMem hLk hSig hCall
      have hLk' : (extFn ab).callConvs.lookup desc.ccId = some calleeCc := by
        rw [hCcTable ab]; exact hLk
      rw [hSpEq ab]
      simp only [cliOtrEncryptCoins_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (have hFn := machEnvCtxAtSp_fnSpecAt hLk' hSig hCall
         rw [hSymAddr ab] at hFn
         first | rw [resolveTarget_symbol_zero] | rw [resolveTarget_atom_zero]
         exact ⟨rfl, hFn⟩))
    cliOtrEncryptCoins_noTls
    (fun ab desc calleeCc sig spec hLay hTail _ _ _ _ =>
      False.elim (cliOtrEncryptCoins_noTailCall ab desc calleeCc sig spec hLay hTail))
    (by
      intro ab desc _ hMem
      change (extFn ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = _
      rw [hSymAddr ab]
      simp only [cliOtrEncryptCoins_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl <;>
        (first | rw [resolveTarget_symbol_zero] | rw [resolveTarget_atom_zero]
         exact BitVec.add_zero _))
    (hSyms := by
      intro ab desc _ hMem
      change (extFn ab).symAddr desc.sym = _
      rw [hSymAddr ab]
      simp only [cliOtrEncryptCoins_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl <;>
        ((first | rw [resolveTarget_symbol_zero] | rw [resolveTarget_atom_zero]); rfl))
  let v4Spec : V4CallSpec SepProp := mkV4GprSpec 0 6 0 preFn (fun xs _ => postFn xs)
  have hMatchElim :
      ∀ (n : Nat) (vals : List Val) (P : List (BitVec 64) → SepProp) (R : SepProp) (Q : List Val → SepProp),
        (∀ xs : List (BitVec 64), xs.length = n → (P xs ∗ R) ⊢ Q (xs.map (Val.int .w64))) →
        (matchGprList n vals P ∗ R) ⊢ Q vals := by
    intro n
    induction n with
    | zero =>
      intro vals P R Q h
      cases vals with
      | nil => exact h [] rfl
      | cons _ _ => exact pure_sepConj_elim_left False.elim
    | succ n ih =>
      intro vals P R Q h
      cases vals with
      | nil => exact pure_sepConj_elim_left False.elim
      | cons v rest =>
        cases v with
        | int w x =>
          cases w with
          | w64 =>
            exact ih rest (fun vs => P (x :: vs)) R (fun vs => Q (.int .w64 x :: vs))
              (fun vs hlen => h (x :: vs) (by simp [hlen]))
          | _ => exact pure_sepConj_elim_left False.elim
        | _ => exact pure_sepConj_elim_left False.elim
  have hOkV4 := abiCallOk_of_wpFnTerm_noTpidrWithSp (spec := v4Spec) hExt hLowerL1 (by
    intro args ab hAb
    dsimp only [v4Spec, mkV4GprSpec]
    refine hMatchElim 6 args preFn _
      (fun a => wpFnTerm (progArch arm64V4Arch .erased MidProg.empty (extFn ab) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (extFn ab) { tlsBase := 0#64 } cliOtrEncryptCoins_l1 ab
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic cliOtrEncryptCoins_l1.allocas ab ∗
          matchGprList 6 a fun xs => matchGprList 0 rets fun _ => postFn xs))
        (fun rets => |==> matchGprList 6 a fun xs => matchGprList 0 rets fun _ => postFn xs)
        (fun o _ => onExit o) a)
      (fun xs hlen => ?_)
    match xs, hlen with
    | [x0, x1, x2, x3, x4, x5], _ =>
      dsimp only [List.map, matchGprList]
      exact hWp x0 x1 x2 x3 x4 x5 ab hAb)
  refine AbiCallOk.conseq hStackNeed (fun rb => ?_) (fun rb rb' => ?_) hOkV4
  · change abiSpec.pre rb ⊢ matchGprList 6 [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2,
      .int .w64 rb.x3, .int .w64 rb.x4, .int .w64 rb.x5] preFn
    exact hPre rb
  · change matchGprList 6 [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2,
      .int .w64 rb.x3, .int .w64 rb.x4, .int .w64 rb.x5] (fun xs => matchGprList 0 [] fun _ => postFn xs) ⊢
      abiSpec.post rb rb'
    exact hPost rb rb'

private theorem frameLayout_ab0_mod16 {ab : AllocaId → BitVec 64}
    (h : FrameChunksAbLayout cliOtrEncryptCoins_hints.frameSize cliOtrEncryptCoins_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  rcases h with ⟨sp0, hsp16, rfl⟩
  change (sp0 + (-640#64)).toNat % 16 = 0
  bv_omega

private theorem leBytes128_word128_exact {xs : List (BitVec 8)} (h : xs.length = 16) :
    leBytes128 (word128OfBytesLE xs 0) = xs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

private theorem encodeLE_decodeLE_exact (w : ProofLib.V4.MemW) {bs : List (BitVec 8)}
    (hLen : bs.length = w.bytes) :
    Val.encodeLE w (Val.decodeLE w (List.take w.bytes (List.drop 0 bs))) = bs := by
  simp only [List.drop_zero, ← hLen, List.take_length]
  exact ProofLib.V4.Val.encodeLE_decodeLE w hLen

private theorem split_uninit (p : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64 := by decide) :
    ptsToUninit p (m + n) = (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) :=
  ptsToUninit_add h

private theorem split_uninit_at (p : BitVec 64) (off m n : Nat) (h : m + n ≤ 2 ^ 64 := by decide) :
    ptsToUninit (p + BitVec.ofNat 64 off) (m + n) =
    (ptsToUninit (p + BitVec.ofNat 64 off) m ∗ ptsToUninit (p + BitVec.ofNat 64 (off + m)) n) := by
  rw [ptsToUninit_add h, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem add_off_toNat_le {p : BitVec 64} {bound : Nat} (hp : p.toNat + bound ≤ 2 ^ 64)
    (off sz : Nat) (hle : off + sz ≤ bound := by decide) :
    (p + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  by_cases hsz : sz = 0
  · subst hsz; exact Nat.le_of_lt (BitVec.isLt _)
  · have h : (p + BitVec.ofNat 64 off).toNat = p.toNat + off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    omega

private theorem add_off_mod8 {p : BitVec 64} {bound : Nat} (hp : p.toNat + bound ≤ 2 ^ 64)
    (hm : p.toNat % 16 = 0) (off : Nat) (hlt : off < bound := by decide)
    (ho : off % 8 = 0 := by decide) :
    (p + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have h : (p + BitVec.ofNat 64 off).toNat = p.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  omega

private theorem add_off_mod4 {p : BitVec 64} {bound : Nat} (hp : p.toNat + bound ≤ 2 ^ 64)
    (hm : p.toNat % 16 = 0) (off : Nat) (hlt : off < bound := by decide)
    (ho : off % 4 = 0 := by decide) :
    (p + BitVec.ofNat 64 off).toNat % 4 = 0 := by
  have h : (p + BitVec.ofNat 64 off).toNat = p.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  omega

private theorem pull_pure_frame {P Q F : SepProp} {φ : Prop} (hφ : φ)
    (h : P ⊢ Q ∗ F) : P ⊢ (⌜φ⌝ ∗ Q) ∗ F :=
  Entails.trans h (sepConj_mono_left _ (pure_sepConj_intro_left hφ Entails.rfl))

private theorem ptsTo_dup_bound {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} (hne : bs ≠ []) :
    ptsTo addr dq bs ⊢ ⌜addr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo addr dq bs := by
  refine Entails.trans (AtomSep.assert_pure_left (AtomSep.ptsTo_va_bound hne)) ?_
  exact pure_sepConj_elim_left (fun h =>
    pure_sepConj_intro_left (by simp only [USER_VA_LIMIT] at h; omega) Entails.rfl)

private theorem merge_u64_pair (p a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) = ptsTo p .full (leBytes64 a ++ leBytes64 b) := by
  unfold ptsToU64
  rw [ptsTo_append (by simp)]
  rfl

private theorem elim_bupd_call {P : MidProg} {ext : Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp} {Pre : SepProp}
    (h : Pre ⊢ |==> ProofLib.V4.wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
      (.call sym cc argVars :: rest) env k) :
    Pre ⊢ ProofLib.V4.wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
      (.call sym cc argVars :: rest) env k :=
  Entails.trans h (ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCall P ext cfg ab onExit sym cc argVars rest env k).elim_bupd

private theorem elim_bupd_store {P : MidProg} {ext : Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : ProofLib.V4.MemW} {addrVar valVar : ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp} {Pre : SepProp}
    (h : Pre ⊢ |==> ProofLib.V4.wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
      (.store w addrVar valVar :: rest) env k) :
    Pre ⊢ ProofLib.V4.wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
      (.store w addrVar valVar :: rest) env k :=
  Entails.trans h (ProofLib.Arm64.V5.instElimBupdArm64WpOpsStore P ext cfg ab onExit w addrVar valVar rest env k).elim_bupd

private theorem elim_bupd_load {P : MidProg} {ext : Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : ProofLib.V4.MemW} {addrVar : ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp} {Pre : SepProp}
    (h : Pre ⊢ |==> ProofLib.V4.wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
      (.load w addrVar :: rest) env k) :
    Pre ⊢ ProofLib.V4.wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
      (.load w addrVar :: rest) env k :=
  Entails.trans h (ProofLib.Arm64.V5.instElimBupdArm64ProgWpOpsLoad P ext cfg ab onExit w addrVar rest env k).elim_bupd

private theorem wpOps_call_materialize_uninit {P : MidProg} {ext : Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {Pre R : SepProp} (addr : BitVec 64) (len : Nat)
    (hpull : Pre ⊢ ptsToUninit addr len ∗ R)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ R) ⊢
        ProofLib.V4.wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
          (.call sym cc argVars :: rest) env k) :
    Pre ⊢ ProofLib.V4.wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.call sym cc argVars :: rest) env k :=
  Entails.trans hpull
    ((ProofLib.Core.V5.instElimUninitWpOpsProgCall arm64V4Arch P ext cfg ab onExit sym cc argVars rest env k).elim_uninit
      addr len R h)

private def otrEncryptStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (B : CliSpqrSendBudgets) (m : MallocngIface onExit pl) (sendStackNeed : Nat) : SymId → Nat
  | 0 => sendStackNeed
  | 1 => B.ckMessageKeysStack
  | 2 => B.mkgGenerateKeysStack
  | 3 => 4336 + Nat.max 256 (Nat.max m.mallocStackNeed B.aesInitStack)
  | 4 => B.signalMsgNewStack
  | 5 => B.ckNextChainKeyStack
  | 6 => m.freeStackNeed
  | 9 => B.fmtInnerStack
  | _ => 0

private def otrEncryptMaxCallee {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (B : CliSpqrSendBudgets) (m : MallocngIface onExit pl) (sendStackNeed : Nat) : Nat :=
  Nat.max sendStackNeed
    (Nat.max B.fmtInnerStack
      (Nat.max B.ckMessageKeysStack
        (Nat.max B.mkgGenerateKeysStack
          (Nat.max (4336 + Nat.max 256 (Nat.max m.mallocStackNeed B.aesInitStack))
            (Nat.max B.signalMsgNewStack
              (Nat.max B.ckNextChainKeyStack m.freeStackNeed))))))

private theorem otrEncryptStackOf_le {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (B : CliSpqrSendBudgets) (m : MallocngIface onExit pl) (sendStackNeed : Nat) :
    ∀ d ∈ cliOtrEncryptCoins_hints.callees,
      otrEncryptStackOf B m sendStackNeed d.sym ≤ otrEncryptMaxCallee B m sendStackNeed := by
  intro d hd
  simp only [cliOtrEncryptCoins_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [otrEncryptStackOf, otrEncryptMaxCallee]; simp only [Nat.max_eq_max]; omega)

private def abiGprPre (spec : AbiSpec) : List (BitVec 64) → SepProp
  | [x0, x1] => spec.pre { (default : MachineRegs) with x0, x1 }
  | [x0, x1, x2] => spec.pre { (default : MachineRegs) with x0, x1, x2 }
  | _ => ⌜False⌝

private def abiSretPre (spec : AbiSpec) (sretPtr : BitVec 64) : List (BitVec 64) → SepProp
  | [x0] => spec.pre { (default : MachineRegs) with x0, x8 := sretPtr }
  | [x0, x1] => spec.pre { (default : MachineRegs) with x0, x1, x8 := sretPtr }
  | [x0, x1, x2, x3, x4, x5] =>
      spec.pre { (default : MachineRegs) with x0, x1, x2, x3, x4, x5, x8 := sretPtr }
  | _ => ⌜False⌝

private def smNewPre (spec : AbiSpec) (sretPtr : BitVec 64) : List (BitVec 64) → BitVec 64 → SepProp
  | [x0, x1, x2, x3, x4, x5, x6, x7], sp =>
      spec.pre { (default : MachineRegs) with x0, x1, x2, x3, x4, x5, x6, x7, x8 := sretPtr, sp }
  | _, _ => ⌜False⌝

private def smNewPost (spec : AbiSpec) (sretPtr : BitVec 64) : List (BitVec 64) → BitVec 64 → SepProp
  | [x0, x1, x2, x3, x4, x5, x6, x7], sp =>
      spec.post { (default : MachineRegs) with x0, x1, x2, x3, x4, x5, x6, x7, x8 := sretPtr, sp } default
  | _, _ => ⌜False⌝

private def smNewCallSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {F : ShaCompress} {m : MallocngIface onExit pl} {B : CliSpqrSendBudgets}
    {smBuild : SignalMessageBuilder}
    (localAddrOptPtr remoteAddrPtr selfPtr : BitVec 64)
    (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (ab : AllocaId → BitVec 64)
    (p : BitVec 256 × List (BitVec 8) × List (BitVec 8) × BitVec 64 × BitVec 64 × Nat × Nat) :
    CallSpec :=
  let (macKey, ct, pqMsg, ctPtr, pqMsgPtr, pa, sa) := p
  let abi := signalMessageNewCallSpec F m.Heap m.Block
    (ab 0 + 120#64) localAddrOptPtr remoteAddrPtr (ab 0 + 352#64)
    ctPtr (selfPtr + 88#64) (selfPtr + 120#64) pqMsgPtr (ab 0 + 232#64)
    .full .full .full .full .full .full
    otr.sessionVersion macKey addrOwn serializedAddrs
    otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter
    ct pqMsg otr.localIdentityKey otr.remoteIdentityKey
    pa sa (B.signalMsgNewPhys ct.length pqMsg.length)
    (B.signalMsgNewSlots ct.length pqMsg.length) B.signalMsgNewStack smBuild
  { sig := (CallSig.sret 8 B.signalMsgNewStack .sysv).withSp
    pre := fun args =>
      smNewPre abi (CallSpec.a64 args 0) ((args.drop 1 |>.take 8).map AtomSep.ABI.V2.AbiVal.as64)
        (CallSpec.a64 args 9)
    post := fun args _ =>
      smNewPost abi (CallSpec.a64 args 0) ((args.drop 1 |>.take 8).map AtomSep.ABI.V2.AbiVal.as64)
        (CallSpec.a64 args 9) }

private def otrEncryptBaseExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (smBuild : SignalMessageBuilder) (mkgGen : MkgGenerator) (allowMlKem : Prop)
    (selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr : BitVec 64)
    (dqPt dqTape : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (ptext : List (BitVec 8)) (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (tape : List (BitVec 8)) (physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed : Nat)
    (ab : AllocaId → BitVec 64) : Arm64EnvCtx :=
  let e0 := Arm64EnvCtx.empty (otrEncryptSymAddr pl) cliOtrEncryptCoins_ccTable
  let e1 := e0.withCallFam 0 1 (fun sretS : BitVec 64 =>
    let abi := spqrSendCoinsSpec pl F K m.Heap m.Block sretS selfPtr nextPtr .full dqTape
      otr.pqrState tape physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed allowMlKem
    mkV4GprSpec 1 2 0 (abiGprPre abi) (fun _ _ => abi.post default default))
  let e2 := e1.withCallFam 1 2 (fun p : Nat × Nat =>
    let abi := chainKeyMessageKeysCallSpec F m.Heap m.Block (selfPtr + 0x98#64) (ab 0 + 232#64)
      .full otr.senderChainKey p.1 p.2 B.ckMessageKeysStack
    mkV4SretSpec 2 1 (abiSretPre abi) (fun _ _ => abi.post default default))
  let e3 := e2.withCallFam 2 3 (fun p : Salt × Nat × Nat =>
    let abi := messageKeyGenGenerateKeysCallSpec F m.Heap m.Block (ab 0 + 232#64) (ab 0 + 496#64)
      (ab 0 + 88#64) (otr.senderChainKey.messageKeys F) p.1 p.2.1 p.2.2 B.mkgGenerateKeysStack mkgGen
    mkV4SretSpec 3 2 (abiSretPre abi) (fun _ _ => abi.post default default))
  let e4 := e3.withCallFam 3 4 (fun p : List (BitVec 8) × List (BitVec 8) × Nat × Nat =>
    let abi := aes256CbcEncryptSpec pl m.Heap m.Block (ab 0 + 176#64) ptPtr (ab 0 + 88#64)
      (ab 0 + 152#64) dqPt .full .full ptext p.1 p.2.1 MAX_MALLOC_REQ p.2.2.1 p.2.2.2
      m.mallocStackNeed B.aesInitStack
    mkV4SretSpec 4 6 (abiSretPre abi) (fun _ _ => abi.post default default))
  e4.withCallFam 4 5 (fun p =>
    V4CallSpec.ofCallSpecSretWithSp 5 8 (ab 0)
      (smNewCallSpec (m := m) (F := F) (B := B) (smBuild := smBuild)
        localAddrOptPtr remoteAddrPtr selfPtr otr addrOwn serializedAddrs ab p))

private theorem otrEncryptBaseExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets}
    {smBuild : SignalMessageBuilder} {mkgGen : MkgGenerator} {allowMlKem : Prop}
    (hext : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild True mkgGen allowMlKem)
    (selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr : BitVec 64)
    (dqPt dqTape : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (ptext : List (BitVec 8)) (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (tape : List (BitVec 8)) (physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed : Nat)
    (haddr : OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs addrOwn)
    (hsend_ok : ∀ sretS : BitVec 64,
      AbiCallOk onExit (pl.atomAddr spqrSendCoinsAtom.id) ctx
        (spqrSendCoinsSpec pl F K m.Heap m.Block sretS selfPtr nextPtr .full dqTape
          otr.pqrState tape physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed allowMlKem))
    (ab : AllocaId → BitVec 64) :
    Arm64ExtSoundAtSp onExit ctx
      (otrEncryptBaseExt m F K B smBuild mkgGen allowMlKem selfPtr ptPtr localAddrOptPtr
        remoteAddrPtr nextPtr dqPt dqTape otr ptext addrOwn serializedAddrs tape
        physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed ab)
      (otrEncryptStackOf B m sendStackNeed) (ab 0) .sysv := by
  have h0 := arm64ExtSound_empty (onExit := onExit) (ctx := ctx)
    (otrEncryptSymAddr pl) cliOtrEncryptCoins_ccTable (otrEncryptStackOf B m sendStackNeed) (flavor := .sysv)
  have h1 := arm64ExtSound_withCallFam_abiCallOk_gpr h0 (sym := 0) (ccId := 1) (nArgs := 2) (nRets := 0)
    (preFn := fun sretS => abiGprPre (spqrSendCoinsSpec pl F K m.Heap m.Block sretS selfPtr nextPtr .full dqTape
      otr.pqrState tape physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed allowMlKem))
    (postFn := fun sretS _ _ => (spqrSendCoinsSpec pl F K m.Heap m.Block sretS selfPtr nextPtr .full dqTape
      otr.pqrState tape physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed allowMlKem).post default default)
    (by rfl) (fun _ => Nat.le_refl _)
    (fun sretS rb => by dsimp only [abiGprPre, aapcs64GprVals, spqrSendCoinsSpec]; exact Entails.rfl)
    (fun _ _ _ => Entails.rfl) hsend_ok
  have h2 := arm64ExtSound_withCallFam_sret h1 (sym := 1) (ccId := 2) (nArgs := 1)
    (preFn := fun p : Nat × Nat => abiSretPre (chainKeyMessageKeysCallSpec F m.Heap m.Block (selfPtr + 0x98#64)
      (ab 0 + 232#64) .full otr.senderChainKey p.1 p.2 B.ckMessageKeysStack))
    (postFn := fun p _ _ => (chainKeyMessageKeysCallSpec F m.Heap m.Block (selfPtr + 0x98#64)
      (ab 0 + 232#64) .full otr.senderChainKey p.1 p.2 B.ckMessageKeysStack).post default default)
    (by rfl) (fun _ => Nat.le_refl _)
    (fun p rb => by dsimp only [abiSretPre, aapcs64GprVals, chainKeyMessageKeysCallSpec]; exact Entails.rfl)
    (fun _ _ _ => Entails.rfl)
    (fun p => hext.ck_message_keys_ok trivial (selfPtr + 0x98#64) (ab 0 + 232#64) .full otr.senderChainKey p.1 p.2)
  have h3 := arm64ExtSound_withCallFam_sret h2 (sym := 2) (ccId := 3) (nArgs := 2)
    (preFn := fun p : Salt × Nat × Nat => abiSretPre (messageKeyGenGenerateKeysCallSpec F m.Heap m.Block
      (ab 0 + 232#64) (ab 0 + 496#64) (ab 0 + 88#64) (otr.senderChainKey.messageKeys F) p.1 p.2.1 p.2.2
      B.mkgGenerateKeysStack mkgGen))
    (postFn := fun p _ _ => (messageKeyGenGenerateKeysCallSpec F m.Heap m.Block
      (ab 0 + 232#64) (ab 0 + 496#64) (ab 0 + 88#64) (otr.senderChainKey.messageKeys F) p.1 p.2.1 p.2.2
      B.mkgGenerateKeysStack mkgGen).post default default)
    (by rfl) (fun _ => Nat.le_refl _)
    (fun p rb => by dsimp only [abiSretPre, aapcs64GprVals, messageKeyGenGenerateKeysCallSpec]; exact Entails.rfl)
    (fun _ _ _ => Entails.rfl)
    (fun p => hext.mkg_generate_keys_ok trivial (ab 0 + 232#64) (ab 0 + 496#64) (ab 0 + 88#64)
      (otr.senderChainKey.messageKeys F) p.1 p.2.1 p.2.2)
  have h4 := arm64ExtSound_withCallFam_sret h3 (sym := 3) (ccId := 4) (nArgs := 6)
    (preFn := fun p : List (BitVec 8) × List (BitVec 8) × Nat × Nat => abiSretPre
      (aes256CbcEncryptSpec pl m.Heap m.Block (ab 0 + 176#64) ptPtr (ab 0 + 88#64) (ab 0 + 152#64)
        dqPt .full .full ptext p.1 p.2.1 MAX_MALLOC_REQ p.2.2.1 p.2.2.2 m.mallocStackNeed B.aesInitStack))
    (postFn := fun p _ _ => (aes256CbcEncryptSpec pl m.Heap m.Block (ab 0 + 176#64) ptPtr (ab 0 + 88#64)
      (ab 0 + 152#64) dqPt .full .full ptext p.1 p.2.1 MAX_MALLOC_REQ p.2.2.1 p.2.2.2
      m.mallocStackNeed B.aesInitStack).post default default)
    (by rfl) (fun _ => Nat.le_refl _)
    (fun p rb => by dsimp only [abiSretPre, aapcs64GprVals, aes256CbcEncryptSpec]; exact Entails.rfl)
    (fun _ _ _ => Entails.rfl)
    (fun p => hext.aes256_cbc_encrypt_ok (ab 0 + 176#64) ptPtr (ab 0 + 88#64) (ab 0 + 152#64)
      dqPt .full .full ptext p.1 p.2.1 p.2.2.1 p.2.2.2)
  refine arm64ExtSoundAtSp_withCallFam_sretWithSp (arm64ExtSoundAtSp_of_extSound h4)
    (sym := 4) (ccId := 5) (nArgs := 8) (sn := fun _ => B.signalMsgNewStack)
    (by rfl) (fun _ => rfl) (fun _ => Nat.le_refl _) (fun p => ?_)
  rcases p with ⟨macKey, ct, pqMsg, ctPtr, pqMsgPtr, pa, sa⟩
  exact FnSpecAt.ofAbiCallOk_sret_withSp (Nat.le_refl _) _ _
    (fun rb => by dsimp only [smNewPre, aapcs64GprVals, signalMessageNewCallSpec]; exact Entails.rfl)
    (fun rb rb' => by dsimp only [smNewPost, aapcs64GprVals, signalMessageNewCallSpec]; exact Entails.rfl)
    (hext.signal_message_new_ok trivial (ab 0 + 120#64) localAddrOptPtr remoteAddrPtr (ab 0 + 352#64)
      ctPtr (selfPtr + 88#64) (selfPtr + 120#64) pqMsgPtr (ab 0 + 232#64)
      .full .full .full .full .full .full
      otr.sessionVersion macKey addrOwn serializedAddrs
      otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter
      ct pqMsg otr.localIdentityKey otr.remoteIdentityKey pa sa haddr)

private theorem otrEncrypt_err_blk9_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {B : CliSpqrSendBudgets}
    {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64} {postRet tailPost : List Val → SepProp}
    {sretPtr remoteAddrPtr : BitVec 64} {err : Error} {tail40 : List (BitVec 8)}
    {pa1 sa1 : Nat} {R_frame : SepProp}
    (hSym : ext.symAddr = otrEncryptSymAddr pl)
    (hAbBnd : (ab 0).toNat + 544 ≤ 2 ^ 64)
    (hAb16 : (ab 0).toNat % 16 = 0)
    (hsret_bnd : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (htail40 : tail40.length = 40)
    (hpa1 : B.fmtInnerPhys ≤ pa1) (hsa1 : B.fmtInnerSlots ≤ sa1)
    (hCallFmt : ext.calls 9 3 (mkV4SretSpec 3 2
      (abiSretPre (allocFmtFormatInnerErrSpec pl m.Heap m.Block (pl.atomAddr str1_1_off567Atom.id)
        (ab 0 + 352#64) (ab 0 + 176#64) (ab 0 + 96#64) .full err pa1 sa1 B.fmtInnerPhys B.fmtInnerSlots B.fmtInnerStack))
      (fun _ _ => (allocFmtFormatInnerErrSpec pl m.Heap m.Block (pl.atomAddr str1_1_off567Atom.id)
        (ab 0 + 352#64) (ab 0 + 176#64) (ab 0 + 96#64) .full err pa1 sa1 B.fmtInnerPhys B.fmtInnerSlots B.fmtInnerStack).post default default)))
    (hPost : ∀ (pa2 sa2 : Nat), pa1 - B.fmtInnerPhys ≤ pa2 → sa1 - B.fmtInnerSlots ≤ sa2 →
      (|==> (midAllocaRes arm64V4Arch.logic cliOtrEncryptCoins_l1.allocas ab ∗
        SignalMessageResultOwn m.Block sretPtr .full (.error .invalidState) ∗
        m.Heap pa2 sa2 ∗ R_frame)) ⊢ postRet []) :
    (ptsToUninit (ab 0) 80 ∗ ptsTo (ab 0 + 80#64) .full (Val.encodeLE .w64 (.int .w64 remoteAddrPtr)) ∗
      ptsToUninit (ab 0 + 88#64) 88 ∗ ptsToUninit (ab 0 + 176#64) 56 ∗
      ptsToU64 (ab 0 + 232#64) .full vecNoneNicheWord ∗
      SpqrErrorOwn (ab 0 + 240#64) .full err ∗ ptsTo (ab 0 + 264#64) .full tail40 ∗
      ptsToUninit (ab 0 + 304#64) 240 ∗
      ptsToUninit sretPtr 120 ∗ m.Heap pa1 sa1 ∗ R_frame) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } cliOtrEncryptCoins_l1 ab postRet tailPost (fun o _ => onExit o) 9
        [.int .w64 sretPtr, .int .w64 (ab 0 + 232#64), .int .w64 (ab 0 + 544#64)] := by
  sep_rw [spqrErrorOwn_to_chunks (ab 0 + 240#64) err]
  ipm enter as [[exists c0, exists c1, [pure hc01, hC0, hC1, hErrRest]],
    hA0, hA80, hA88, hA176, hNiche, hTail40, hA304, hSret, hHeap, hFrame]
  rcases hc01 with ⟨hc0, hc1⟩
  ipm exit
  rw [show (ab 0 + 240#64) + 16#64 = ab 0 + 256#64 by bv_omega]
  have hS88 : ptsToUninit (ab 0 + 88#64) 88 =
      (ptsToUninit (ab 0 + 88#64) 8 ∗ ptsToUninit (ab 0 + 96#64) 24 ∗ ptsToUninit (ab 0 + 120#64) 56) := by
    rw [split_uninit (ab 0 + 88#64) 8 80, show (ab 0 + 88#64) + 8#64 = ab 0 + 96#64 by bv_omega,
        split_uninit (ab 0 + 96#64) 24 56, show (ab 0 + 96#64) + 24#64 = ab 0 + 120#64 by bv_omega]
  have hS176 : ptsToUninit (ab 0 + 176#64) 56 =
      (ptsToUninit (ab 0 + 176#64) 16 ∗ ptsToUninit (ab 0 + 192#64) 8 ∗ ptsToUninit (ab 0 + 200#64) 32) := by
    rw [split_uninit (ab 0 + 176#64) 16 40, show (ab 0 + 176#64) + 16#64 = ab 0 + 192#64 by bv_omega,
        split_uninit (ab 0 + 192#64) 8 32, show (ab 0 + 192#64) + 8#64 = ab 0 + 200#64 by bv_omega]
  have hS304 : ptsToUninit (ab 0 + 304#64) 240 =
      (ptsToUninit (ab 0 + 304#64) 48 ∗ ptsToUninit (ab 0 + 352#64) 8 ∗ ptsToUninit (ab 0 + 360#64) 8 ∗
        ptsToUninit (ab 0 + 368#64) 176) := by
    rw [split_uninit (ab 0 + 304#64) 48 192, show (ab 0 + 304#64) + 48#64 = ab 0 + 352#64 by bv_omega,
        split_uninit (ab 0 + 352#64) 8 184, show (ab 0 + 352#64) + 8#64 = ab 0 + 360#64 by bv_omega,
        split_uninit (ab 0 + 360#64) 8 176, show (ab 0 + 360#64) + 8#64 = ab 0 + 368#64 by bv_omega]
  have hSymProg : ∀ s, (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr ext s =
      otrEncryptSymAddr pl s := fun s => by rw [← hSym]; rfl
  rw [hS88, hS176, hS304]
  prog_enter; prog_steps_block
  simp only [hSymProg, otrEncryptSymAddr]
  rw [encodeLE_decodeLE_exact .w128 hc0, encodeLE_decodeLE_exact .w64 hc1]
  dsimp only [Val.encodeLE, Val.as64]
  have hArgsJoin :
      (ptsTo (ab 0 + 352#64) .full (leBytes64 (ab 0 + 176#64)) ∗
       ptsTo (ab 0 + 360#64) .full (leBytes64 (pl.symAddr spqrErrorFmtSym))) =
      ptsTo (ab 0 + 352#64) .full (leBytes64 (ab 0 + 176#64) ++ leBytes64 (pl.symAddr spqrErrorFmtSym)) := by
    have h := merge_u64_pair (ab 0 + 352#64) (ab 0 + 176#64) (pl.symAddr spqrErrorFmtSym)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
  have hErrPack :
      (ptsTo (ab 0 + 176#64) .full c0 ∗ ptsTo (ab 0 + 192#64) .full c1 ∗ SpqrErrorRest err (c0 ++ c1)) ⊢
      SpqrErrorOwn (ab 0 + 176#64) .full err := by
    rw [show ab 0 + 192#64 = (ab 0 + 176#64) + 16#64 by bv_omega]
    exact spqrErrorOwn_of_chunks (ab 0 + 176#64) err c0 c1 (by bv_omega) hc0 hc1
  have hSretSplit : ptsToUninit sretPtr 120 =
      (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 16#64) 16 ∗
        ptsToUninit (sretPtr + 32#64) 8 ∗ ptsToUninit (sretPtr + 40#64) 8 ∗
        ptsToUninit (sretPtr + 48#64) 8 ∗ ptsToUninit (sretPtr + 56#64) 64) := by
    rw [split_uninit sretPtr 8 112, split_uninit_at sretPtr 8 8 104,
        split_uninit_at sretPtr 16 16 88, split_uninit_at sretPtr 32 8 80,
        split_uninit_at sretPtr 40 8 72, split_uninit_at sretPtr 48 8 64]
  rw [hSretSplit]
  sep_rw [Entails.of_eq hArgsJoin, hErrPack]
  refine wpOps_call_materialize_uninit (sretPtr + 56#64) 64 (by sep_frame; exact Entails.rfl) fun tail64 htail64 => ?_
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_sret
    (xs := [pl.atomAddr str1_1_off567Atom.id, ab 0 + 352#64]) (sretPtr := ab 0 + 96#64)
    rfl hCallFmt (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) rfl
  · dsimp only [abiSretPre, allocFmtFormatInnerErrSpec]
    apply pull_pure_frame ⟨rfl, rfl, rfl, add_off_mod8 hAbBnd hAb16 352, add_off_toNat_le hAbBnd 352 16,
      add_off_mod8 hAbBnd hAb16 96, add_off_toNat_le hAbBnd 96 24, hpa1, hsa1⟩
    sep_cancel; exact Entails.rfl
  · dsimp only [allocFmtFormatInnerErrSpec]
    ipm enter as [[exists fmtBytes, exists pa2, exists sa2, [pure hFmtPost, hFmtVec, hArgsBack, hErrBack, hHeap2]], hRest]
    rcases hFmtPost with ⟨hpa2, hsa2⟩
    ipm exit
    sep_rw [spqrErrorOwn_to_raw24 (ab 0 + 176#64) err]
    dsimp only [RustVecU8Own]
    ipm enter as [[exists errBs, [pure herrBs, hErrRaw]], drop,
      [exists fmtCap, exists fmtPtr, [pure hFmtHdr, hFCap, hFPtr, hFLen, hFBack]], hRest]
    rcases hFmtHdr with ⟨_, hfmtLe, hfmtLt63, hfmtNe, hfmtBnd⟩
    ipm exit
    rw [show (ab 0 + 96#64) + 8#64 = ab 0 + 104#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd],
        show (ab 0 + 96#64) + 16#64 = ab 0 + 112#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
    have hFmtPair := merge_u64_pair (ab 0 + 96#64) (BitVec.ofNat 64 fmtCap) fmtPtr
    rw [show (ab 0 + 96#64) + 8#64 = ab 0 + 104#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]] at hFmtPair
    sep_rw [Entails.of_eq hFmtPair]
    prog_steps_block
    prog_enter; prog_steps_block
    simp only [hSymProg, otrEncryptSymAddr, ↓reduceIte]
    rw [ProofLib.V4.Val.encodeLE_decodeLE .w128 (by simp : (leBytes64 (BitVec.ofNat 64 fmtCap) ++ leBytes64 fmtPtr).length = 16)]
    dsimp only [Val.encodeLE, Val.as64]
    have hPair16 : ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 fmtCap) ++ leBytes64 fmtPtr) =
        (ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 fmtCap) ∗ ptsToU64 (sretPtr + 24#64) .full fmtPtr) := by
      rw [← merge_u64_pair]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hTail16 :
        (ptsTo (sretPtr + 40#64) .full (leBytes64 (pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_81Atom.id)) ∗
         ptsTo (sretPtr + 48#64) .full (leBytes64 7#64)) =
        ptsTo (sretPtr + 40#64) .full (leBytes64 (pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_81Atom.id) ++ leBytes64 7#64) := by
      have h := merge_u64_pair (sretPtr + 40#64) (pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_81Atom.id) 7#64
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
    have hFmtVecPack :
        (ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 fmtCap) ∗
         ptsToU64 (sretPtr + 24#64) .full fmtPtr ∗
         ptsTo (sretPtr + 32#64) .full (leBytes64 (BitVec.ofNat 64 fmtBytes.length)) ∗
         (if fmtCap = 0 then emp
          else ptsTo fmtPtr .full fmtBytes ∗
            ptsToUninit (fmtPtr + BitVec.ofNat 64 fmtBytes.length) (fmtCap - fmtBytes.length) ∗
            m.Block fmtPtr fmtCap)) ⊢
        RustVecU8Own m.Block (sretPtr + 0x10#64) .full fmtBytes := by
      unfold RustVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ fmtCap)
      refine Entails.trans ?_ (sepExists_intro _ fmtPtr)
      simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
      exact pure_sepConj_intro_left ⟨add_off_toNat_le hsret_bnd 16 24, hfmtLe, hfmtLt63, hfmtNe, hfmtBnd⟩ Entails.rfl
    have hSmErr :
        (ptsTo sretPtr .full (leBytes64 18446744073709551615#64) ∗
         ptsTo (sretPtr + 8#64) .full (leBytes64 0x8000000000000001#64) ∗
         RustVecU8Own m.Block (sretPtr + 0x10#64) .full fmtBytes ∗
         ptsTo (sretPtr + 40#64) .full (leBytes64 (pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_81Atom.id) ++ leBytes64 7#64) ∗
         ptsTo (sretPtr + 56#64) .full tail64) ⊢
        SignalMessageResultOwn m.Block sretPtr .full (.error .invalidState) :=
      signalMessageResultOwn_error_invalidState m.Block sretPtr fmtBytes _ tail64 hsret_bnd (by simp) htail64
    sep_rw [Entails.of_eq hPair16, Entails.of_eq hTail16, hFmtVecPack, hSmErr]
    refine Entails.trans ?_ (hPost pa2 sa2 hpa2 hsa2)
    prog_reclaim
    sep_cancel

private theorem split_ptsTo_16_16 {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hlen : bs.length = 32) :
    ptsTo p dq bs = (ptsTo p dq (bs.take 16) ∗ ptsTo (p + 16#64) dq (bs.drop 16)) := by
  have heq : bs = bs.take 16 ++ bs.drop 16 := (List.take_append_drop 16 bs).symm
  conv_lhs => rw [heq]
  rw [ptsTo_append (by simp [hlen])]
  simp [hlen]

private theorem otrEncrypt_ok_blk1_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {F : ShaCompress} {B : CliSpqrSendBudgets}
    {mkgGen : MkgGenerator}
    {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64} {postRet tailPost : List Val → SepProp}
    {sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr stPtr : BitVec 64}
    {dqPt : Dfrac} {otr : OutgoingTripleRatchet (List (BitVec 8))}
    {ptext : List (BitVec 8)} {s : Send} {pqrKey : Salt} {stCap pa1 sa1 : Nat} {R_frame : SepProp}
    (hAbBnd : (ab 0).toNat + 544 ≤ 2 ^ 64) (hAb16 : (ab 0).toNat % 16 = 0)
    (hpt_bnd : ptPtr.toNat + ptext.length < 2 ^ 64) (hpt_len : ptext.length < 2 ^ 30)
    (hskey : s.key = pqrKey.map List.Vector.toList)
    (hpa1 : mallocPhysCost 32 + mallocPhysCost ((ptext.length / 16 + 1) * 16) ≤ pa1)
    (hsa1 : mallocSlotsCost 32 + mallocSlotsCost ((ptext.length / 16 + 1) * 16) ≤ sa1)
    (hCall1 : ∀ pa sa, ext.calls 1 2 (mkV4SretSpec 2 1
      (abiSretPre (chainKeyMessageKeysCallSpec F m.Heap m.Block (selfPtr + 0x98#64) (ab 0 + 232#64)
        .full otr.senderChainKey pa sa B.ckMessageKeysStack))
      (fun _ _ => (chainKeyMessageKeysCallSpec F m.Heap m.Block (selfPtr + 0x98#64) (ab 0 + 232#64)
        .full otr.senderChainKey pa sa B.ckMessageKeysStack).post default default)))
    (hCall2 : ∀ pa sa, ext.calls 2 3 (mkV4SretSpec 3 2
      (abiSretPre (messageKeyGenGenerateKeysCallSpec F m.Heap m.Block (ab 0 + 232#64) (ab 0 + 496#64)
        (ab 0 + 88#64) (otr.senderChainKey.messageKeys F) pqrKey pa sa B.mkgGenerateKeysStack mkgGen))
      (fun _ _ => (messageKeyGenGenerateKeysCallSpec F m.Heap m.Block (ab 0 + 232#64) (ab 0 + 496#64)
        (ab 0 + 88#64) (otr.senderChainKey.messageKeys F) pqrKey pa sa B.mkgGenerateKeysStack mkgGen).post default default)))
    (hCall3 : ∀ keyBs ivBs pa sa, ext.calls 3 4 (mkV4SretSpec 4 6
      (abiSretPre (aes256CbcEncryptSpec pl m.Heap m.Block (ab 0 + 176#64) ptPtr (ab 0 + 88#64)
        (ab 0 + 152#64) dqPt .full .full ptext keyBs ivBs MAX_MALLOC_REQ pa sa m.mallocStackNeed B.aesInitStack))
      (fun _ _ => (aes256CbcEncryptSpec pl m.Heap m.Block (ab 0 + 176#64) ptPtr (ab 0 + 88#64)
        (ab 0 + 152#64) dqPt .full .full ptext keyBs ivBs MAX_MALLOC_REQ pa sa m.mallocStackNeed B.aesInitStack).post default default)))
    (hCont :
      let mks := mkgGen (otr.senderChainKey.messageKeys F) pqrKey
      let outLen := (ptext.length / 16 + 1) * 16
      let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
      ∀ (outPtr msgPtr : BitVec 64) (msgCap pa3 sa3 : Nat),
        outPtr ≠ 0#64 → outPtr.toNat + outLen ≤ 2 ^ 64 →
        msgPtr ≠ 0#64 → s.msg.length ≤ msgCap → msgCap < 2 ^ 63 → msgPtr.toNat + msgCap ≤ 2 ^ 64 →
        pa1 - mallocPhysCost 32 - mallocPhysCost outLen ≤ pa3 →
        sa1 - mallocSlotsCost 32 - mallocSlotsCost outLen ≤ sa3 →
        (ptsToUninit (ab 0) 48 ∗
          ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 s.state.length) ∗
          ptsToU64 (ab 0 + 56#64) .full stPtr ∗
          ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 stCap) ∗
          ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 msgCap) ∗
          ptsToU64 (ab 0 + 80#64) .full remoteAddrPtr ∗
          ptsTo (ab 0 + 88#64) .full (keyToBytes32 mks.cipherKey) ∗
          ptsTo (ab 0 + 120#64) .full (keyToBytes32 mks.macKey) ∗
          ptsTo (ab 0 + 152#64) .full (blockToBytesLE mks.iv) ∗
          ptsToU32 (ab 0 + 168#64) .full mks.counter ∗
          ptsToUninit (ab 0 + 172#64) 4 ∗
          ptsToU64 (ab 0 + 176#64) .full (BitVec.ofNat 64 outLen) ∗
          ptsToU64 (ab 0 + 184#64) .full outPtr ∗
          ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 outLen) ∗
          ptsToUninit (ab 0 + 200#64) 32 ∗
          ptsToUninit (ab 0 + 232#64) 120 ∗
          ptsToUninit (ab 0 + 352#64) 192 ∗
          ptsTo outPtr .full ctext ∗ m.Block outPtr outLen ∗
          (if msgCap = 0 then emp
           else ptsTo msgPtr .full s.msg ∗
             ptsToUninit (msgPtr + BitVec.ofNat 64 s.msg.length) (msgCap - s.msg.length) ∗
             m.Block msgPtr msgCap) ∗
          ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗
          ptsTo ptPtr dqPt ptext ∗
          ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8 ∗
          m.Heap pa3 sa3 ∗ R_frame) ⊢
          wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
            .erased ext { tlsBase := 0#64 } cliOtrEncryptCoins_l1 ab postRet tailPost (fun o _ => onExit o) 2
            [.int .w64 sretPtr, .int .w64 (ab 0 + 232#64), .int .w64 (ab 0 + 544#64),
             .int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 outLen), .int .w64 remoteAddrPtr,
             .int .w64 localAddrOptPtr, .int .w64 msgPtr, .int .w64 (ab 0 + 88#64),
             .int .w64 (BitVec.ofNat 64 s.msg.length)]) :
    (ptsToUninit (ab 0) 80 ∗ ptsTo (ab 0 + 80#64) .full (Val.encodeLE .w64 (.int .w64 remoteAddrPtr)) ∗
      ptsToUninit (ab 0 + 88#64) 144 ∗
      ptsToU64 (ab 0 + 232#64) .full (BitVec.ofNat 64 stCap) ∗
      ptsToU64 (ab 0 + 240#64) .full stPtr ∗
      ptsToU64 (ab 0 + 248#64) .full (BitVec.ofNat 64 s.state.length) ∗
      RustVecU8Own m.Block (ab 0 + 256#64) .full s.msg ∗
      OptVecU8Own m.Block (ab 0 + 280#64) .full s.key ∗
      ptsToUninit (ab 0 + 304#64) 240 ∗
      ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗
      ptsTo ptPtr dqPt ptext ∗ AesHwStorageInv pl ∗
      m.Heap pa1 sa1 ∗ R_frame) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } cliOtrEncryptCoins_l1 ab postRet tailPost (fun o _ => onExit o) 1
        [.int .w64 sretPtr, .int .w64 (ab 0 + 232#64), .int .w64 (ab 0 + 544#64),
         .int .w64 (BitVec.ofNat 64 stCap), .int .w64 selfPtr,
         .int .w64 (BitVec.ofNat 64 ptext.length), .int .w64 ptPtr,
         .int .w64 remoteAddrPtr, .int .w64 localAddrOptPtr] := by
  let outLen := (ptext.length / 16 + 1) * 16
  obtain ⟨_, hout_lt63, hout_max, _⟩ := otrEncrypt_outLen_bounds hpt_len
  rw [hskey]
  sep_rw [optVecU8Own_to_u64_q0 m.Block (ab 0 + 280#64) (pqrKey.map List.Vector.toList)]
  dsimp only [RustVecU8Own]
  ipm enter as [[exists kw0, exists kbs16, [pure hk16, hKw0, hKbs16, hKRest]],
    hA0, hA80, hA88, hStCap, hStPtr, hStLen,
    [exists msgCap, exists msgPtr, [pure hMsgHdr, hMCap, hMPtr, hMLen, hMBack]],
    hA304, hCk, hPt, hAesHw, hHeap, hFrame]
  rcases hMsgHdr with ⟨_, hmsgLe, hmsgLt63, hmsgNe, hmsgBnd⟩
  ipm exit
  simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  have hS0 : ptsToUninit (ab 0) 80 =
      (ptsToUninit (ab 0) 48 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
        ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8) := by
    rw [split_uninit (ab 0) 48 32, split_uninit_at (ab 0) 48 8 24,
        split_uninit_at (ab 0) 56 8 16, split_uninit_at (ab 0) 64 8 8]
  have hS88 : ptsToUninit (ab 0 + 88#64) 144 =
      (ptsToUninit (ab 0 + 88#64) 84 ∗ ptsToUninit (ab 0 + 172#64) 4 ∗
        ptsToUninit (ab 0 + 176#64) 24 ∗ ptsToUninit (ab 0 + 200#64) 32) := by
    rw [split_uninit_at (ab 0) 88 84 60, split_uninit_at (ab 0) 172 4 56,
        split_uninit_at (ab 0) 176 24 32]
  have hS304 : ptsToUninit (ab 0 + 304#64) 240 =
      (ptsToUninit (ab 0 + 304#64) 16 ∗ ptsToUninit (ab 0 + 320#64) 32 ∗
        ptsToUninit (ab 0 + 352#64) 144 ∗ ptsToUninit (ab 0 + 496#64) 8 ∗
        ptsToUninit (ab 0 + 504#64) 16 ∗ ptsToUninit (ab 0 + 520#64) 24) := by
    rw [split_uninit_at (ab 0) 304 16 224, split_uninit_at (ab 0) 320 32 192,
        split_uninit_at (ab 0) 352 144 48, split_uninit_at (ab 0) 496 8 40,
        split_uninit_at (ab 0) 504 16 24]
  rw [hS0, hS88, hS304]
  prog_enter; prog_steps_block
  rw [encodeLE_decodeLE_exact .w128 hk16]
  dsimp only [Val.encodeLE, Val.as64]
  have hOptKeyPack :
      (ptsTo (ab 0 + 496#64) .full (leBytes64 kw0) ∗ ptsTo (ab 0 + 504#64) .full kbs16 ∗
        OptVecU8Rest m.Block (pqrKey.map List.Vector.toList) kw0 kbs16) ⊢
      OptVecU8Own m.Block (ab 0 + 496#64) .full (pqrKey.map List.Vector.toList) := by
    have h := optVecU8Own_of_u64_q0 m.Block (ab 0 + 496#64) (pqrKey.map List.Vector.toList) kw0 kbs16
      (add_off_toNat_le hAbBnd 496 24)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64] at h ⊢; exact h
  have hReclaim88 :
      (ptsToU64 (ab 0 + 232#64) .full (BitVec.ofNat 64 stCap) ∗
       ptsToU64 (ab 0 + 240#64) .full stPtr ∗
       ptsToU64 (ab 0 + 248#64) .full (BitVec.ofNat 64 s.state.length) ∗
       ptsToU64 (ab 0 + 256#64) .full (BitVec.ofNat 64 msgCap) ∗
       ptsToU64 (ab 0 + 264#64) .full msgPtr ∗
       ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 s.msg.length) ∗
       ptsToU64 (ab 0 + 280#64) .full kw0 ∗
       ptsTo (ab 0 + 288#64) .full kbs16 ∗
       ptsToUninit (ab 0 + 304#64) 16) ⊢
      |==> ptsToUninit (ab 0 + 232#64) 88 := by
    have h1 := ptsTo_uninit_of_full (ab 0 + 232#64) (leBytes64 (BitVec.ofNat 64 stCap))
    have h2 := ptsTo_uninit_of_full (ab 0 + 240#64) (leBytes64 stPtr)
    have h3 := ptsTo_uninit_of_full (ab 0 + 248#64) (leBytes64 (BitVec.ofNat 64 s.state.length))
    have h4 := ptsTo_uninit_of_full (ab 0 + 256#64) (leBytes64 (BitVec.ofNat 64 msgCap))
    have h5 := ptsTo_uninit_of_full (ab 0 + 264#64) (leBytes64 msgPtr)
    have h6 := ptsTo_uninit_of_full (ab 0 + 272#64) (leBytes64 (BitVec.ofNat 64 s.msg.length))
    have h7 := ptsTo_uninit_of_full (ab 0 + 280#64) (leBytes64 kw0)
    have h8 := ptsTo_uninit_of_full (ab 0 + 288#64) kbs16
    simp only [hk16] at h8
    change (ptsTo (ab 0 + 232#64) .full _ ∗ ptsTo (ab 0 + 240#64) .full _ ∗
      ptsTo (ab 0 + 248#64) .full _ ∗ ptsTo (ab 0 + 256#64) .full _ ∗
      ptsTo (ab 0 + 264#64) .full _ ∗ ptsTo (ab 0 + 272#64) .full _ ∗
      ptsTo (ab 0 + 280#64) .full _ ∗ ptsTo (ab 0 + 288#64) .full _ ∗
      ptsToUninit (ab 0 + 304#64) 16) ⊢ _
    have hlen8 : ∀ x : BitVec 64, (leBytes64 x).length = 8 := fun _ => by simp
    rw [hlen8] at h1 h2 h3 h4 h5 h6 h7
    sep_rw [h1, h2, h3, h4, h5, h6, h7, h8]
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    have hM : ptsToUninit (ab 0 + 232#64) 88 =
        (ptsToUninit (ab 0 + 232#64) 8 ∗ ptsToUninit (ab 0 + 240#64) 8 ∗
         ptsToUninit (ab 0 + 248#64) 8 ∗ ptsToUninit (ab 0 + 256#64) 8 ∗
         ptsToUninit (ab 0 + 264#64) 8 ∗ ptsToUninit (ab 0 + 272#64) 8 ∗
         ptsToUninit (ab 0 + 280#64) 8 ∗ ptsToUninit (ab 0 + 288#64) 16 ∗
         ptsToUninit (ab 0 + 304#64) 16) := by
      rw [split_uninit_at (ab 0) 232 8 80, split_uninit_at (ab 0) 240 8 72,
          split_uninit_at (ab 0) 248 8 64, split_uninit_at (ab 0) 256 8 56,
          split_uninit_at (ab 0) 264 8 48, split_uninit_at (ab 0) 272 8 40,
          split_uninit_at (ab 0) 280 8 32, split_uninit_at (ab 0) 288 16 16]
    rw [hM]; sep_cancel
  refine elim_bupd_call ?_
  sep_rw [hOptKeyPack, hReclaim88]
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_sret (xs := [selfPtr + 0x98#64]) (sretPtr := ab 0 + 232#64)
    rfl (hCall1 pa1 sa1) (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) rfl
  · dsimp only [abiSretPre, chainKeyMessageKeysCallSpec]
    apply pull_pure_frame ⟨rfl, rfl, add_off_mod8 hAbBnd hAb16 232, add_off_toNat_le hAbBnd 232 88, by omega, by omega⟩
    sep_cancel; exact Entails.rfl
  · dsimp only [chainKeyMessageKeysCallSpec]
    ipm enter as [[exists pa2, exists sa2, [pure hpa2, hMkg, hCk, hHeap2]], hRest]
    rcases hpa2 with ⟨hpa2, hsa2⟩
    ipm exit
    prog_steps_block
    apply ProofLib.Arm64.V5.wpProgOps_call_ext_sret (xs := [ab 0 + 232#64, ab 0 + 496#64]) (sretPtr := ab 0 + 88#64)
      rfl (hCall2 pa2 sa2) (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) rfl
    · dsimp only [abiSretPre, messageKeyGenGenerateKeysCallSpec]
      apply pull_pure_frame ⟨rfl, rfl, rfl, add_off_mod8 hAbBnd hAb16 496, add_off_toNat_le hAbBnd 496 24, add_off_toNat_le hAbBnd 88 84⟩
      sep_cancel; exact Entails.rfl
    · dsimp only [messageKeyGenGenerateKeysCallSpec]
      ipm enter as [[exists pa2', exists sa2', [pure hpa2', hMks, hMkgUninit, hOptUninit, hHeap2']], hRest]
      rcases hpa2' with ⟨hpa2', hsa2'⟩
      ipm exit
      let mks := mkgGen (otr.senderChainKey.messageKeys F) pqrKey
      dsimp only [MessageKeysAt]
      ipm enter as [drop, [[[[pure hMksBnd, hCkBytes, hMacBytes, hIvBytes, hCtr], hMkgUninit], hOptUninit], hHeap2'], hRest]
      ipm exit
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_steps_block
      apply ProofLib.Arm64.V5.wpProgOps_call_ext_sret
        (xs := [ptPtr, BitVec.ofNat 64 ptext.length, ab 0 + 88#64, 32#64, ab 0 + 152#64, 16#64]) (sretPtr := ab 0 + 176#64)
        rfl (hCall3 (keyToBytes32 mks.cipherKey) (blockToBytesLE mks.iv) pa2' sa2')
        (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) rfl
      · dsimp only [abiSretPre, aes256CbcEncryptSpec]
        apply pull_pure_frame ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, keyToBytes32_len _, blockToBytesLE_len _,
          hout_lt63, hout_max, hpt_bnd, by omega, by omega⟩
        sep_cancel; exact Entails.rfl
      · dsimp only [aes256CbcEncryptSpec]
        rw [aesCbcEncResultOwn_mk_eq]
        let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
        have hct_len : ctext.length = outLen := ctext_length_eq_outLen mks.cipherKey mks.iv ptext
        ipm enter as [[[exists outPtr, [pure houtNe, hOutCap, hOutPtr, hOutLen, hOutBlk, hOutBytes]],
          hPt, hCkBytes, hIvBytes, hAes1, hHeap3], hRest]
        ipm exit
        have hOutVa : ptsTo outPtr .full ctext ⊢ ⌜outPtr.toNat + outLen ≤ 2 ^ 64⌝ ∗ ptsTo outPtr .full ctext := by
          have hne : ctext ≠ [] := by intro he; rw [he] at hct_len; simp [outLen] at hct_len
          rw [← hct_len]; exact ptsTo_dup_bound hne
        sep_rw [hOutVa]
        ipm enter as [pure houtBnd, hOutBytes, hRest]
        ipm exit
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        prog_steps_block
        have hOutNeNiche : (BitVec.ofNat 64 outLen + 1#64 == 0#64) = false :=
          cmn1_ne_zero_of_lt_pow63 hout_lt63
        prog_branch_false
        have hM232 : (ptsToUninit (ab 0 + 232#64) 88 ∗ ptsToUninit (ab 0 + 320#64) 32) =
            ptsToUninit (ab 0 + 232#64) 120 := by
          rw [split_uninit_at (ab 0) 232 88 32]
        have hM352 : (ptsToUninit (ab 0 + 352#64) 144 ∗ ptsToUninit (ab 0 + 496#64) 24 ∗
            ptsToUninit (ab 0 + 520#64) 24) = ptsToUninit (ab 0 + 352#64) 192 := by
          rw [split_uninit_at (ab 0) 352 144 48, split_uninit_at (ab 0) 496 24 24]
        sep_rw [Entails.of_eq hM232, Entails.of_eq hM352]
        refine Entails.trans ?_
          (hCont outPtr msgPtr msgCap (pa2' - mallocPhysCost outLen) (sa2' - mallocSlotsCost outLen)
            houtNe houtBnd hmsgNe hmsgLe hmsgLt63 hmsgBnd (by dsimp only [outLen]; omega) (by dsimp only [outLen]; omega))
        dsimp only [ptsToU64]; sep_cancel

private theorem otrEncrypt_ok_blk2_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {F : ShaCompress} {B : CliSpqrSendBudgets}
    {smBuild : SignalMessageBuilder} {mkgGen : MkgGenerator}
    {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64} {postRet tailPost : List Val → SepProp}
    {sretPtr selfPtr localAddrOptPtr remoteAddrPtr outPtr msgPtr : BitVec 64}
    {otr : OutgoingTripleRatchet (List (BitVec 8))}
    {ptext : List (BitVec 8)} {addrOwn : SepProp} {serializedAddrs : Option (List (BitVec 8))}
    {s : Send} {pqrKey : Salt} {msgCap pa3 sa3 : Nat} {R_frame : SepProp}
    (hAbBnd : (ab 0).toNat + 544 ≤ 2 ^ 64) (hAb16 : (ab 0).toNat % 16 = 0)
    (hself_bnd : selfPtr.toNat + 200 ≤ 2 ^ 64)
    (hpt_len : ptext.length < 2 ^ 30) (hmsg_len : s.msg.length ≤ 64)
    (houtBnd : outPtr.toNat + (ptext.length / 16 + 1) * 16 ≤ 2 ^ 64)
    (hmsgLe : s.msg.length ≤ msgCap) (hmsgBnd : msgPtr.toNat + msgCap ≤ 2 ^ 64)
    (hpa3 : B.signalMsgNewPhys ((ptext.length / 16 + 1) * 16) s.msg.length ≤ pa3)
    (hsa3 : B.signalMsgNewSlots ((ptext.length / 16 + 1) * 16) s.msg.length ≤ sa3)
    (hCall4 : ∀ macKey ct pqMsg ctPtr pqMsgPtr pa sa, ext.calls 4 5
      (V4CallSpec.ofCallSpecSretWithSp 5 8 (ab 0)
        (smNewCallSpec (m := m) (F := F) (B := B) (smBuild := smBuild)
          localAddrOptPtr remoteAddrPtr selfPtr otr addrOwn serializedAddrs ab
          (macKey, ct, pqMsg, ctPtr, pqMsgPtr, pa, sa))))
    (hCont :
      let mks := mkgGen (otr.senderChainKey.messageKeys F) pqrKey
      let outLen := (ptext.length / 16 + 1) * 16
      let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
      let sm := smBuild otr.sessionVersion mks.macKey serializedAddrs
        otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter ctext
        otr.localIdentityKey otr.remoteIdentityKey s.msg
      ∀ (smCap pa4 sa4 : Nat) (c0 c1 c2 c3 c4 c5 c6 : List (BitVec 8)),
        smCap < 2 ^ 63 →
        c0.length = 16 → c1.length = 16 → c2.length = 16 → c3.length = 16 →
        c4.length = 16 → c5.length = 16 → c6.length = 16 →
        pa3 - B.signalMsgNewPhys outLen s.msg.length ≤ pa4 →
        sa3 - B.signalMsgNewSlots outLen s.msg.length ≤ sa4 →
        (ptsTo (ab 0) .full (leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 outLen) ++
            leBytes64 (selfPtr + 88#64) ++ leBytes64 (selfPtr + 120#64) ++
            leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 s.msg.length)) ∗
          ptsToUninit (ab 0 + 88#64) 88 ∗
          ptsTo (ab 0 + 176#64) .full c0 ∗ ptsTo (ab 0 + 192#64) .full c1 ∗
          ptsTo (ab 0 + 208#64) .full c2 ∗ ptsToUninit (ab 0 + 224#64) 8 ∗
          ptsToU64 (ab 0 + 232#64) .full (BitVec.ofNat 64 smCap) ∗
          ptsTo (ab 0 + 240#64) .full c0 ∗ ptsTo (ab 0 + 256#64) .full c1 ∗
          ptsTo (ab 0 + 272#64) .full c2 ∗ ptsTo (ab 0 + 288#64) .full c3 ∗
          ptsTo (ab 0 + 304#64) .full c4 ∗ ptsTo (ab 0 + 320#64) .full c5 ∗
          ptsTo (ab 0 + 336#64) .full c6 ∗
          ptsToUninit (ab 0 + 352#64) 192 ∗
          SignalMessageBackings m.Block sm sm.addresses smCap c0 c1 c2 c3 c4 c5 c6 ∗
          ptsTo outPtr .full ctext ∗
          ptsTo msgPtr .full s.msg ∗ VecU8TailOwn m.Block msgPtr msgCap s.msg.length ∗
          KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
          IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗
          IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
          ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗
          ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter ∗
          ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion ∗
          addrOwn ∗ m.Heap pa4 sa4 ∗ R_frame) ⊢
          wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
            .erased ext { tlsBase := 0#64 } cliOtrEncryptCoins_l1 ab postRet tailPost (fun o _ => onExit o) 3
            [.int .w64 sretPtr, .int .w64 (ab 0 + 232#64), .int .w64 (ab 0 + 544#64),
             .int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 outLen), .int .w64 outPtr,
             .int .w64 (BitVec.ofNat 64 smCap), .int .w64 msgPtr]) :
    let mks := mkgGen (otr.senderChainKey.messageKeys F) pqrKey
    let outLen := (ptext.length / 16 + 1) * 16
    let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
    (ptsToUninit (ab 0) 48 ∗
      ptsTo (ab 0 + 88#64) .full (keyToBytes32 mks.cipherKey) ∗
      ptsTo (ab 0 + 120#64) .full (keyToBytes32 mks.macKey) ∗
      ptsTo (ab 0 + 152#64) .full (blockToBytesLE mks.iv) ∗
      ptsToU32 (ab 0 + 168#64) .full mks.counter ∗
      ptsToUninit (ab 0 + 172#64) 4 ∗
      ptsToU64 (ab 0 + 176#64) .full (BitVec.ofNat 64 outLen) ∗
      ptsToU64 (ab 0 + 184#64) .full outPtr ∗
      ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 outLen) ∗
      ptsToUninit (ab 0 + 200#64) 32 ∗
      ptsToUninit (ab 0 + 232#64) 120 ∗
      ptsToUninit (ab 0 + 352#64) 192 ∗
      ptsTo outPtr .full ctext ∗
      (if msgCap = 0 then emp
       else ptsTo msgPtr .full s.msg ∗
         ptsToUninit (msgPtr + BitVec.ofNat 64 s.msg.length) (msgCap - s.msg.length) ∗
         m.Block msgPtr msgCap) ∗
      KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
      IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗
      IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
      ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗
      ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter ∗
      ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion ∗
      addrOwn ∗ m.Heap pa3 sa3 ∗ R_frame) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } cliOtrEncryptCoins_l1 ab postRet tailPost (fun o _ => onExit o) 2
        [.int .w64 sretPtr, .int .w64 (ab 0 + 232#64), .int .w64 (ab 0 + 544#64),
         .int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 outLen), .int .w64 remoteAddrPtr,
         .int .w64 localAddrOptPtr, .int .w64 msgPtr, .int .w64 (ab 0 + 88#64),
         .int .w64 (BitVec.ofNat 64 s.msg.length)] := by
  intro mks outLen ctext
  obtain ⟨_, _, _, hout_sm⟩ := otrEncrypt_outLen_bounds hpt_len
  have hct_len : ctext.length = outLen := ctext_length_eq_outLen mks.cipherKey mks.iv ptext
  have hS0 : ptsToUninit (ab 0) 48 =
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
        ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8) := by
    rw [split_uninit (ab 0) 8 40, split_uninit_at (ab 0) 8 8 32, split_uninit_at (ab 0) 16 8 24,
        split_uninit_at (ab 0) 24 8 16, split_uninit_at (ab 0) 32 8 8]
  have hS200 : ptsToUninit (ab 0 + 200#64) 32 =
      (ptsToUninit (ab 0 + 200#64) 8 ∗ ptsToUninit (ab 0 + 208#64) 16 ∗ ptsToUninit (ab 0 + 224#64) 8) := by
    rw [split_uninit_at (ab 0) 200 8 24, split_uninit_at (ab 0) 208 16 8]
  have hS352 : ptsToUninit (ab 0 + 352#64) 192 =
      (ptsToUninit (ab 0 + 352#64) 16 ∗ ptsToUninit (ab 0 + 368#64) 16 ∗ ptsToUninit (ab 0 + 384#64) 160) := by
    rw [split_uninit_at (ab 0) 352 16 176, split_uninit_at (ab 0) 368 16 160]
  rw [hS0, hS200, hS352]
  dsimp only [KeyPairAt, PublicKeyAt, ChainKeyAt]
  sep_rw [show ptsTo (selfPtr + 0x18#64) .full otr.senderRatchetKey.publicKey.bytes.toList =
      (ptsTo (selfPtr + 0x18#64) .full (otr.senderRatchetKey.publicKey.bytes.toList.take 16) ∗
       ptsTo (selfPtr + 0x28#64) .full (otr.senderRatchetKey.publicKey.bytes.toList.drop 16)) from by
    have h := split_ptsTo_16_16 (p := selfPtr + 0x18#64) (dq := .full)
      (bs := otr.senderRatchetKey.publicKey.bytes.toList) otr.senderRatchetKey.publicKey.bytes.toList_length
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h]
  have hSrkTk : (otr.senderRatchetKey.publicKey.bytes.toList.take 16).length = 16 := by
    simp [otr.senderRatchetKey.publicKey.bytes.toList_length]
  have hSrkDr : (otr.senderRatchetKey.publicKey.bytes.toList.drop 16).length = 16 := by
    simp [otr.senderRatchetKey.publicKey.bytes.toList_length]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter; prog_steps_block
  rw [encodeLE_decodeLE_exact .w128 hSrkTk, encodeLE_decodeLE_exact .w128 hSrkDr]
  dsimp only [Val.encodeLE, Val.as64]
  have hStackArgsJoin :
      (ptsTo (ab 0) .full (leBytes64 outPtr) ∗
       ptsTo (ab 0 + 8#64) .full (leBytes64 (BitVec.ofNat 64 outLen)) ∗
       ptsTo (ab 0 + 16#64) .full (leBytes64 (selfPtr + 88#64)) ∗
       ptsTo (ab 0 + 24#64) .full (leBytes64 (selfPtr + 120#64)) ∗
       ptsTo (ab 0 + 32#64) .full (leBytes64 msgPtr) ∗
       ptsTo (ab 0 + 40#64) .full (leBytes64 (BitVec.ofNat 64 s.msg.length))) =
      ptsTo (ab 0) .full (leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 outLen) ++
        leBytes64 (selfPtr + 88#64) ++ leBytes64 (selfPtr + 120#64) ++
        leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 s.msg.length)) := by
    simp only [List.append_assoc]
    rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp),
        ptsTo_append (by simp), ptsTo_append (by simp)]
    have hl : ∀ x : BitVec 64, (leBytes64 x).length = 8 := fun _ => by simp
    simp only [hl, BitVec.add_assoc, BitVec.reduceAdd]
  have hSrkCopyPack :
      (ptsTo (ab 0 + 352#64) .full (otr.senderRatchetKey.publicKey.bytes.toList.take 16) ∗
       ptsTo (ab 0 + 368#64) .full (otr.senderRatchetKey.publicKey.bytes.toList.drop 16)) ⊢
      PublicKeyAt (ab 0 + 352#64) .full otr.senderRatchetKey.publicKey := by
    unfold PublicKeyAt
    have h := split_ptsTo_16_16 (p := ab 0 + 352#64) (dq := .full)
      (bs := otr.senderRatchetKey.publicKey.bytes.toList) otr.senderRatchetKey.publicKey.bytes.toList_length
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
    rw [h]; exact pure_sepConj_intro_left (add_off_toNat_le hAbBnd 352 32) Entails.rfl
  have hMsgSplit := vecU8_backing_split_read m.Block msgPtr msgCap s.msg hmsgLe
  sep_rw [Entails.of_eq hStackArgsJoin, hSrkCopyPack, hMsgSplit]
  prog_ext_call (hCall4 mks.macKey ctext s.msg outPtr msgPtr pa3 sa3)
  · dsimp only [V4CallSpec.ofCallSpecSretWithSp, V4CallSpec.pre, mkV4GprSpec, mkV4SretSpec, matchGprList,
      smNewCallSpec, smNewPre, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, List.reverse,
      List.reverseAux, List.map, List.take, List.drop, List.append, signalMessageNewCallSpec]
    simp only [List.nil_append, List.cons_append, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
      CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
    apply pull_pure_frame ⟨True.intro, True.intro, True.intro, True.intro, True.intro, True.intro,
      by simp, by simp, True.intro,
      by omega, add_off_toNat_le hAbBnd 120 32,
      by rw [hct_len]; exact houtBnd, by omega,
      add_off_mod8 hAbBnd hAb16 232, add_off_toNat_le hAbBnd 232 120,
      by rw [hct_len]; exact hout_sm hmsg_len, by rw [hct_len]; exact hpa3, by rw [hct_len]; exact hsa3⟩
    rw [hct_len]; sep_cancel; exact Entails.rfl
  · intro rets; cases rets with
    | cons _ _ => exact pure_sepConj_elim_left False.elim
    | nil =>
      dsimp only [V4CallSpec.ofCallSpecSretWithSp, V4CallSpec.post, mkV4GprSpec, mkV4SretSpec, matchGprList,
        smNewCallSpec, smNewPost, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64, List.reverse,
        List.reverseAux, List.map, List.take, List.drop, List.append, List.nil_append, signalMessageNewCallSpec]
      simp only [List.nil_append, List.cons_append, List.drop_succ_cons, List.drop_zero,
        List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
        CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
      ipm enter as [[exists pa4, exists sa4, [pure hpa4, hSmRes, hStackArgsBack, hMacBack, hSrkCopyBack,
        hCtBack, hLikBack, hRikBack, hMsgBack, hAddrBack, hHeap4]], hRest]
      rcases hpa4 with ⟨hpa4, hsa4⟩
      ipm exit
      let sm := smBuild otr.sessionVersion mks.macKey serializedAddrs
        otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter ctext
        otr.localIdentityKey otr.remoteIdentityKey s.msg
      dsimp only [SignalMessageResultOwn]
      sep_rw [signalMessageOwn_to_chunks m.Block (ab 0 + 232#64) sm sm.addresses]
      ipm enter as [[exists smCap, exists c0, exists c1, exists c2, exists c3, exists c4, exists c5, exists c6,
        [pure hSmCh, hSmCap, hC0, hC1, hC2, hC3, hC4, hC5, hC6, hSmBack]], hRest]
      rcases hSmCh with ⟨hsmLt63, hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩
      ipm exit
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hReclaim176 :
          (ptsToU64 (ab 0 + 176#64) .full (BitVec.ofNat 64 outLen) ∗
           ptsToU64 (ab 0 + 184#64) .full outPtr ∗
           ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 outLen) ∗
           ptsToUninit (ab 0 + 200#64) 8) ⊢
          |==> (ptsToUninit (ab 0 + 176#64) 16 ∗ ptsToUninit (ab 0 + 192#64) 16) := by
        have h1 := ptsTo_uninit_of_full (ab 0 + 176#64) (leBytes64 (BitVec.ofNat 64 outLen))
        have h2 := ptsTo_uninit_of_full (ab 0 + 184#64) (leBytes64 outPtr)
        have h3 := ptsTo_uninit_of_full (ab 0 + 192#64) (leBytes64 (BitVec.ofNat 64 outLen))
        have hl : ∀ x : BitVec 64, (leBytes64 x).length = 8 := fun _ => by simp
        rw [hl] at h1 h2 h3
        change (ptsTo (ab 0 + 176#64) .full _ ∗ ptsTo (ab 0 + 184#64) .full _ ∗
          ptsTo (ab 0 + 192#64) .full _ ∗ ptsToUninit (ab 0 + 200#64) 8) ⊢ _
        sep_rw [h1, h2, h3]
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        rw [split_uninit_at (ab 0) 176 8 8, split_uninit_at (ab 0) 192 8 8]
        sep_cancel
      have hReclaimMks :
          (ptsTo (ab 0 + 88#64) .full (keyToBytes32 mks.cipherKey) ∗
           ptsTo (ab 0 + 120#64) .full (keyToBytes32 mks.macKey) ∗
           ptsTo (ab 0 + 152#64) .full (blockToBytesLE mks.iv) ∗
           ptsToU32 (ab 0 + 168#64) .full mks.counter ∗
           ptsToUninit (ab 0 + 172#64) 4) ⊢
          |==> ptsToUninit (ab 0 + 88#64) 88 := by
        have h1 := ptsTo_uninit_of_full (ab 0 + 88#64) (keyToBytes32 mks.cipherKey)
        have h2 := ptsTo_uninit_of_full (ab 0 + 120#64) (keyToBytes32 mks.macKey)
        have h3 := ptsTo_uninit_of_full (ab 0 + 152#64) (blockToBytesLE mks.iv)
        have h4 := ptsTo_uninit_of_full (ab 0 + 168#64) (leBytes32 mks.counter)
        rw [keyToBytes32_len] at h1 h2; rw [blockToBytesLE_len] at h3
        rw [show (leBytes32 mks.counter).length = 4 by simp] at h4
        change (ptsTo (ab 0 + 88#64) .full _ ∗ ptsTo (ab 0 + 120#64) .full _ ∗
          ptsTo (ab 0 + 152#64) .full _ ∗ ptsTo (ab 0 + 168#64) .full _ ∗
          ptsToUninit (ab 0 + 172#64) 4) ⊢ _
        sep_rw [h1, h2, h3, h4]
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        rw [split_uninit_at (ab 0) 88 32 56, split_uninit_at (ab 0) 120 32 24,
            split_uninit_at (ab 0) 152 16 8, split_uninit_at (ab 0) 168 4 4]
        sep_cancel
      have hReclaim352 :
          (PublicKeyAt (ab 0 + 352#64) .full otr.senderRatchetKey.publicKey ∗
           ptsToUninit (ab 0 + 384#64) 160) ⊢
          |==> ptsToUninit (ab 0 + 352#64) 192 := by
        unfold PublicKeyAt
        ipm enter as [[pure _, hPk], h384]; ipm exit
        have h1 := ptsTo_uninit_of_full (ab 0 + 352#64) otr.senderRatchetKey.publicKey.bytes.toList
        rw [otr.senderRatchetKey.publicKey.bytes.toList_length] at h1
        sep_rw [h1]
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        rw [split_uninit_at (ab 0) 352 32 160]
        sep_cancel
      prog_steps_block
      refine elim_bupd_store ?_
      sep_rw [hReclaim176, hReclaimMks, hReclaim352]
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      prog_steps_block
      rw [encodeLE_decodeLE_exact .w128 hc0, encodeLE_decodeLE_exact .w128 hc1, encodeLE_decodeLE_exact .w128 hc2]
      have hSmNeNiche : (BitVec.ofNat 64 smCap + 1#64 == 0#64) = false :=
        cmn1_ne_zero_of_lt_pow63 hsmLt63
      prog_branch_false
      have hSrkSelf :
          (ptsTo (selfPtr + 0x18#64) .full (otr.senderRatchetKey.publicKey.bytes.toList.take 16) ∗
           ptsTo (selfPtr + 0x28#64) .full (otr.senderRatchetKey.publicKey.bytes.toList.drop 16)) =
          ptsTo (selfPtr + 0x18#64) .full otr.senderRatchetKey.publicKey.bytes.toList := by
        have h := (split_ptsTo_16_16 (p := selfPtr + 0x18#64) (dq := .full)
          (bs := otr.senderRatchetKey.publicKey.bytes.toList) otr.senderRatchetKey.publicKey.bytes.toList_length).symm
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
      have hCkRepack :
          (ptsTo (selfPtr + 0x98#64) .full (keyToBytes32 otr.senderChainKey.key) ∗
           ptsToU32 (selfPtr + 0xb8#64) .full otr.senderChainKey.index) ⊢
          ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey := by
        unfold ChainKeyAt; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        exact pure_sepConj_intro_left (add_off_toNat_le hself_bnd 0x98 36) Entails.rfl
      have hKpClean :
          (ptsTo (selfPtr + 0x18#64) .full otr.senderRatchetKey.publicKey.bytes.toList ∗
           LibsignalBinary.Proofs.Protocol.DefsLayout.PrivateKeyAt (selfPtr + 0x38#64) .full otr.senderRatchetKey.privateKey) ⊢
          KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey := by
        unfold KeyPairAt PublicKeyAt; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        exact pure_sepConj_intro_left (add_off_toNat_le hself_bnd 0x18 64)
          (sepConj_mono_left _ (pure_sepConj_intro_left (add_off_toNat_le hself_bnd 0x18 32) Entails.rfl))
      sep_rw [Entails.of_eq hSrkSelf, hCkRepack, hKpClean]
      refine Entails.trans ?_
        (hCont smCap pa4 sa4 c0 c1 c2 c3 c4 c5 c6 hsmLt63 hc0 hc1 hc2 hc3 hc4 hc5 hc6
          (by rw [hct_len] at hpa4; exact hpa4) (by rw [hct_len] at hsa4; exact hsa4))
      rw [hct_len]; sep_cancel

private theorem otrEncrypt_ok_blk5_to_ret_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {postRet tailPost : List Val → SepProp}
    {sretPtr selfPtr outPtr msgPtr stPtr remoteAddrPtr oldPtr : BitVec 64}
    {sm : SignalMessage} {s : Send} {ctext : List (BitVec 8)}
    {c0 c1 c2 c3 c4 c5 c6 : List (BitVec 8)}
    {stCap msgCap smCap outLen oldCap oldLen pa4 sa4 : Nat} {ab232 R_frame : SepProp}
    (hAbBnd : (ab 0).toNat + 544 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 120 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 200 ≤ 2 ^ 64)
    (hout_pos : 0 < outLen) (hout_lt64 : outLen < 2 ^ 64)
    (houtNe : outPtr ≠ 0#64) (hct_len : ctext.length = outLen)
    (hmsgNe : msgPtr ≠ 0#64) (hmsgLe : s.msg.length ≤ msgCap) (hmsgLt63 : msgCap < 2 ^ 63)
    (hstLe : s.state.length ≤ stCap) (hstLt63 : stCap < 2 ^ 63) (hstNe : stPtr ≠ 0#64)
    (hstBnd : stPtr.toNat + stCap ≤ 2 ^ 64)
    (hc0 : c0.length = 16) (hc1 : c1.length = 16) (hc2 : c2.length = 16)
    (hc3 : c3.length = 16) (hc4 : c4.length = 16) (hc5 : c5.length = 16) (hc6 : c6.length = 16)
    (h232 : ab232 ⊢ |==> ptsToUninit (ab 0 + 232#64) 40)
    (hCall6 : ∀ ptr req pa sa, ext.calls 6 6 (mkV4GprSpec 6 3 0
      (abiGprPre (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed))
      (fun _ _ => (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed).post default default)))
    (hPost :
      (|==> (midAllocaRes arm64V4Arch.logic cliOtrEncryptCoins_l1.allocas ab ∗
        SignalMessageResultOwn m.Block sretPtr .full (.ok (sm, sm.addresses)) ∗
        RustVecU8Own m.Block selfPtr .full s.state ∗
        m.Heap pa4 sa4 ∗ R_frame)) ⊢ postRet []) :
    (ptsTo (ab 0) .full (leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 outLen) ++
        leBytes64 (selfPtr + 88#64) ++ leBytes64 (selfPtr + 120#64) ++
        leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 s.msg.length)) ∗
      ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 s.state.length) ∗
      ptsToU64 (ab 0 + 56#64) .full stPtr ∗
      ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 stCap) ∗
      ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 msgCap) ∗
      ptsToU64 (ab 0 + 80#64) .full remoteAddrPtr ∗
      ptsToUninit (ab 0 + 88#64) 88 ∗
      ptsTo (ab 0 + 176#64) .full c0 ∗
      ptsTo (ab 0 + 192#64) .full c1 ∗
      ptsTo (ab 0 + 208#64) .full c2 ∗
      ptsToUninit (ab 0 + 224#64) 8 ∗
      ab232 ∗
      ptsTo (ab 0 + 272#64) .full c2 ∗
      ptsTo (ab 0 + 288#64) .full c3 ∗
      ptsTo (ab 0 + 304#64) .full c4 ∗
      ptsTo (ab 0 + 320#64) .full c5 ∗
      ptsTo (ab 0 + 336#64) .full c6 ∗
      ptsToUninit (ab 0 + 352#64) 32 ∗
      ptsTo (ab 0 + 384#64) .full c3 ∗
      ptsTo (ab 0 + 400#64) .full c4 ∗
      ptsTo (ab 0 + 416#64) .full c5 ∗
      ptsTo (ab 0 + 432#64) .full c6 ∗
      ptsTo (ab 0 + 448#64) .full c0 ∗
      ptsTo (ab 0 + 464#64) .full c1 ∗
      ptsTo (ab 0 + 480#64) .full c2 ∗
      ptsToUninit (ab 0 + 496#64) 48 ∗
      ptsToUninit sretPtr 120 ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
      ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
      ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 oldLen) ∗
      (if stCap = 0 then emp
       else ptsTo stPtr .full s.state ∗
         ptsToUninit (stPtr + BitVec.ofNat 64 s.state.length) (stCap - s.state.length) ∗
         m.Block stPtr stCap) ∗
      SignalMessageBackings m.Block sm sm.addresses smCap c0 c1 c2 c3 c4 c5 c6 ∗
      ptsTo outPtr .full ctext ∗ m.Block outPtr outLen ∗
      ptsTo msgPtr .full s.msg ∗ VecU8TailOwn m.Block msgPtr msgCap s.msg.length ∗
      m.Heap pa4 sa4 ∗ R_frame) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } cliOtrEncryptCoins_l1 ab postRet tailPost (fun o _ => onExit o) 5
        [.int .w64 sretPtr, .int .w64 (ab 0 + 544#64), .int .w64 selfPtr,
         .int .w64 (BitVec.ofNat 64 outLen), .int .w64 outPtr,
         .int .w64 (BitVec.ofNat 64 smCap), .int .w64 msgPtr] := by
  have hSretSplit : ptsToUninit sretPtr 120 =
      (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16 ∗ ptsToUninit (sretPtr + 24#64) 16 ∗
       ptsToUninit (sretPtr + 40#64) 16 ∗ ptsToUninit (sretPtr + 56#64) 16 ∗
       ptsToUninit (sretPtr + 72#64) 16 ∗ ptsToUninit (sretPtr + 88#64) 16 ∗
       ptsToUninit (sretPtr + 104#64) 16) := by
    rw [split_uninit sretPtr 8 112, split_uninit_at sretPtr 8 16 96,
        split_uninit_at sretPtr 24 16 80, split_uninit_at sretPtr 40 16 64,
        split_uninit_at sretPtr 56 16 48, split_uninit_at sretPtr 72 16 32,
        split_uninit_at sretPtr 88 16 16]
  rw [hSretSplit]
  prog_enter; prog_steps_block
  rw [encodeLE_decodeLE_exact .w128 hc0, encodeLE_decodeLE_exact .w128 hc1,
      encodeLE_decodeLE_exact .w128 hc2, encodeLE_decodeLE_exact .w128 hc3,
      encodeLE_decodeLE_exact .w128 hc4, encodeLE_decodeLE_exact .w128 hc5,
      encodeLE_decodeLE_exact .w128 hc6]
  dsimp only [Val.encodeLE, Val.as64]
  have hOutNe0 : (BitVec.ofNat 64 outLen == 0#64) = false := by
    rw [Bool.eq_false_iff, ne_eq, ofNat64_eq_zero_iff hout_lt64]; omega
  prog_branch_false
  prog_enter; prog_steps_block
  have hOutForget : ptsTo outPtr .full ctext ⊢ |==> ptsToUninit outPtr outLen := by
    rw [← hct_len]; exact ptsTo_uninit_of_full outPtr ctext
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd
    (xs := [outPtr, BitVec.ofNat 64 outLen, 1#64])
    rfl (hCall6 outPtr outLen pa4 sa4) (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) rfl
  · dsimp only [abiGprPre, freeBlockNoRefundSpec]
    sep_rw [hOutForget]
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    apply pull_pure_frame ⟨rfl, houtNe⟩
    sep_cancel; exact Entails.rfl
  · dsimp only [freeBlockNoRefundSpec]
    prog_steps_block
    have hPackState :
        (ptsTo selfPtr .full (leBytes64 (BitVec.ofNat 64 stCap)) ∗
         ptsTo (selfPtr + 8#64) .full (leBytes64 stPtr) ∗
         ptsTo (selfPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 s.state.length)) ∗
         (if stCap = 0 then emp
          else ptsTo stPtr .full s.state ∗
            ptsToUninit (stPtr + BitVec.ofNat 64 s.state.length) (stCap - s.state.length) ∗
            m.Block stPtr stCap)) ⊢
        RustVecU8Own m.Block selfPtr .full s.state := by
      unfold RustVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ stCap)
      refine Entails.trans ?_ (sepExists_intro _ stPtr)
      dsimp only [ptsToU64]; simp only [↓reduceIte]
      exact pure_sepConj_intro_left ⟨by omega, hstLe, hstLt63, hstNe, hstBnd⟩ Entails.rfl
    have hPackSm :
        (ptsTo sretPtr .full (leBytes64 (BitVec.ofNat 64 smCap)) ∗
         ptsTo (sretPtr + 8#64) .full c0 ∗ ptsTo (sretPtr + 24#64) .full c1 ∗
         ptsTo (sretPtr + 40#64) .full c2 ∗ ptsTo (sretPtr + 56#64) .full c3 ∗
         ptsTo (sretPtr + 72#64) .full c4 ∗ ptsTo (sretPtr + 88#64) .full c5 ∗
         ptsTo (sretPtr + 104#64) .full c6 ∗
         SignalMessageBackings m.Block sm sm.addresses smCap c0 c1 c2 c3 c4 c5 c6) ⊢
        SignalMessageResultOwn m.Block sretPtr .full (.ok (sm, sm.addresses)) := by
      dsimp only [SignalMessageResultOwn]
      have h := signalMessageOwn_of_chunks m.Block sretPtr sm sm.addresses smCap c0 c1 c2 c3 c4 c5 c6 hsret_bnd hc3 hc4
      dsimp only [ptsToU64] at h; exact h
    have hReclaim544 :
        (ptsTo (ab 0) .full (leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 outLen) ++
          leBytes64 (selfPtr + 88#64) ++ leBytes64 (selfPtr + 120#64) ++
          leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 s.msg.length)) ∗
         ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 s.state.length) ∗
         ptsToU64 (ab 0 + 56#64) .full stPtr ∗
         ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 stCap) ∗
         ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 msgCap) ∗
         ptsToU64 (ab 0 + 80#64) .full remoteAddrPtr ∗
         ptsToUninit (ab 0 + 88#64) 88 ∗
         ptsTo (ab 0 + 176#64) .full c0 ∗ ptsTo (ab 0 + 192#64) .full c1 ∗
         ptsTo (ab 0 + 208#64) .full c2 ∗ ptsToUninit (ab 0 + 224#64) 8 ∗
         ab232 ∗
         ptsTo (ab 0 + 272#64) .full c2 ∗ ptsTo (ab 0 + 288#64) .full c3 ∗
         ptsTo (ab 0 + 304#64) .full c4 ∗ ptsTo (ab 0 + 320#64) .full c5 ∗
         ptsTo (ab 0 + 336#64) .full c6 ∗ ptsToUninit (ab 0 + 352#64) 32 ∗
         ptsTo (ab 0 + 384#64) .full c3 ∗ ptsTo (ab 0 + 400#64) .full c4 ∗
         ptsTo (ab 0 + 416#64) .full c5 ∗ ptsTo (ab 0 + 432#64) .full c6 ∗
         ptsTo (ab 0 + 448#64) .full c0 ∗ ptsTo (ab 0 + 464#64) .full c1 ∗
         ptsTo (ab 0 + 480#64) .full c2 ∗ ptsToUninit (ab 0 + 496#64) 48) ⊢
        |==> ptsToUninit (ab 0) 544 := by
      have hf : ∀ (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat),
          bs.length = n → ptsTo p .full bs ⊢ |==> ptsToUninit p n := fun p bs _ h => by
        rw [← h]; exact ptsTo_uninit_of_full p bs
      have hl8 : ∀ x : BitVec 64, (leBytes64 x).length = 8 := fun _ => by simp
      have h48 : ptsTo (ab 0) .full (leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 outLen) ++
          leBytes64 (selfPtr + 88#64) ++ leBytes64 (selfPtr + 120#64) ++
          leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 s.msg.length)) ⊢ |==> ptsToUninit (ab 0) 48 := by
        simpa [List.length_append, hl8] using ptsTo_uninit_of_full (ab 0)
          (leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 outLen) ++
           leBytes64 (selfPtr + 88#64) ++ leBytes64 (selfPtr + 120#64) ++
           leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 s.msg.length))
      have hf8 : ∀ (p x : BitVec 64), ptsTo p .full (leBytes64 x) ⊢ |==> ptsToUninit p 8 := fun p x =>
        hf p (leBytes64 x) 8 (hl8 x)
      dsimp only [ptsToU64]
      sep_rw [h48, h232, hf8 (ab 0 + 48#64) (BitVec.ofNat 64 s.state.length), hf8 (ab 0 + 56#64) stPtr,
        hf8 (ab 0 + 64#64) (BitVec.ofNat 64 stCap), hf8 (ab 0 + 72#64) (BitVec.ofNat 64 msgCap),
        hf8 (ab 0 + 80#64) remoteAddrPtr,
        hf (ab 0 + 176#64) c0 16 hc0, hf (ab 0 + 192#64) c1 16 hc1, hf (ab 0 + 208#64) c2 16 hc2,
        hf (ab 0 + 272#64) c2 16 hc2, hf (ab 0 + 288#64) c3 16 hc3, hf (ab 0 + 304#64) c4 16 hc4,
        hf (ab 0 + 320#64) c5 16 hc5, hf (ab 0 + 336#64) c6 16 hc6,
        hf (ab 0 + 384#64) c3 16 hc3, hf (ab 0 + 400#64) c4 16 hc4, hf (ab 0 + 416#64) c5 16 hc5,
        hf (ab 0 + 432#64) c6 16 hc6, hf (ab 0 + 448#64) c0 16 hc0, hf (ab 0 + 464#64) c1 16 hc1,
        hf (ab 0 + 480#64) c2 16 hc2]
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      rw [split_uninit (ab 0) 48 496, split_uninit_at (ab 0) 48 8 488, split_uninit_at (ab 0) 56 8 480,
          split_uninit_at (ab 0) 64 8 472, split_uninit_at (ab 0) 72 8 464, split_uninit_at (ab 0) 80 8 456,
          split_uninit_at (ab 0) 88 88 368, split_uninit_at (ab 0) 176 16 352, split_uninit_at (ab 0) 192 16 336,
          split_uninit_at (ab 0) 208 16 320, split_uninit_at (ab 0) 224 8 312, split_uninit_at (ab 0) 232 40 272,
          split_uninit_at (ab 0) 272 16 256, split_uninit_at (ab 0) 288 16 240, split_uninit_at (ab 0) 304 16 224,
          split_uninit_at (ab 0) 320 16 208, split_uninit_at (ab 0) 336 16 192, split_uninit_at (ab 0) 352 32 160,
          split_uninit_at (ab 0) 384 16 144, split_uninit_at (ab 0) 400 16 128, split_uninit_at (ab 0) 416 16 112,
          split_uninit_at (ab 0) 432 16 96, split_uninit_at (ab 0) 448 16 80, split_uninit_at (ab 0) 464 16 64,
          split_uninit_at (ab 0) 480 16 48]
      sep_cancel
    have hMidAlloca : ptsToUninit (ab 0) 544 ⊢ midAllocaRes arm64V4Arch.logic cliOtrEncryptCoins_l1.allocas ab := by
      change ptsToUninit (ab 0) 544 ⊢ ⌜(ab 0).toNat + 544 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 544 ∗ emp
      exact pure_sepConj_intro_left hAbBnd (by sep_cancel)
    by_cases hmsg0 : msgCap = 0
    · have hMsgEq0 : (BitVec.ofNat 64 msgCap == 0#64) = true := (ofNat64_eq_zero_iff (by omega)).mpr hmsg0
      prog_branch_true
      prog_enter; prog_steps_block
      sep_rw [hPackState, hPackSm]
      refine Entails.trans ?_ hPost
      have hMsgDrop : ptsTo msgPtr .full s.msg ⊢ emp := by
        have hnil : s.msg = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hnil]; exact Entails.trans (by sep_cancel) Entails.rfl
      sep_rw [hReclaim544, hMsgDrop, hMidAlloca]
      simp only [hmsg0, VecU8TailOwn, ↓reduceIte]
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      sep_cancel
    · have hMsgNe0 : (BitVec.ofNat 64 msgCap == 0#64) = false := by
        rw [Bool.eq_false_iff, ne_eq, ofNat64_eq_zero_iff (by omega)]; exact hmsg0
      prog_branch_false
      prog_enter; prog_steps_block
      prog_enter; prog_steps_block
      have hMsgDealloc :
          (ptsTo msgPtr .full s.msg ∗ VecU8TailOwn m.Block msgPtr msgCap s.msg.length) ⊢
          |==> (ptsToUninit msgPtr msgCap ∗ m.Block msgPtr msgCap) := by
        unfold VecU8TailOwn; simp only [hmsg0, ↓reduceIte]
        have h1 := ptsTo_uninit_of_full msgPtr s.msg
        sep_rw [h1]
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        have hM : ptsToUninit msgPtr msgCap =
            (ptsToUninit msgPtr s.msg.length ∗
             ptsToUninit (msgPtr + BitVec.ofNat 64 s.msg.length) (msgCap - s.msg.length)) := by
          have := ptsToUninit_add (addr := msgPtr) (m := s.msg.length) (n := msgCap - s.msg.length) (by omega)
          rwa [Nat.add_sub_of_le hmsgLe] at this
        rw [hM]; sep_cancel
      apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd
        (xs := [msgPtr, BitVec.ofNat 64 msgCap, 1#64])
        rfl (hCall6 msgPtr msgCap pa4 sa4) (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) rfl
      · dsimp only [abiGprPre, freeBlockNoRefundSpec]
        sep_rw [hMsgDealloc]
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        apply pull_pure_frame ⟨rfl, hmsgNe⟩
        sep_cancel; exact Entails.rfl
      · dsimp only [freeBlockNoRefundSpec]
        prog_steps_block
        sep_rw [hPackState, hPackSm]
        refine Entails.trans ?_ hPost
        sep_rw [hReclaim544, hMidAlloca]
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        sep_cancel

private theorem otrEncrypt_ok_blk3_to_ret_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {F : ShaCompress}
    {B : CliSpqrSendBudgets} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {postRet tailPost : List Val → SepProp}
    {sretPtr selfPtr outPtr msgPtr stPtr remoteAddrPtr : BitVec 64}
    {otr : OutgoingTripleRatchet (List (BitVec 8))} {sm : SignalMessage} {s : Send}
    {ctext c0 c1 c2 c3 c4 c5 c6 : List (BitVec 8)}
    {stCap msgCap smCap outLen pa4 sa4 : Nat} {R_frame : SepProp}
    (hAbBnd : (ab 0).toNat + 544 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 120 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 200 ≤ 2 ^ 64)
    (hidx_ne : otr.senderChainKey.index ≠ BitVec.allOnes 32)
    (hout_pos : 0 < outLen) (hout_lt64 : outLen < 2 ^ 64)
    (houtNe : outPtr ≠ 0#64) (hct_len : ctext.length = outLen)
    (hmsgNe : msgPtr ≠ 0#64) (hmsgLe : s.msg.length ≤ msgCap) (hmsgLt63 : msgCap < 2 ^ 63)
    (hstLe : s.state.length ≤ stCap) (hstLt63 : stCap < 2 ^ 63) (hstNe : stPtr ≠ 0#64)
    (hstBnd : stPtr.toNat + stCap ≤ 2 ^ 64)
    (hc0 : c0.length = 16) (hc1 : c1.length = 16) (hc2 : c2.length = 16)
    (hc3 : c3.length = 16) (hc4 : c4.length = 16) (hc5 : c5.length = 16) (hc6 : c6.length = 16)
    (hCall5 : ext.calls 5 2 (mkV4SretSpec 2 1
      (abiSretPre (chainKeyNextChainKeyCallSpec F m.Heap (selfPtr + 0x98#64) (ab 0 + 232#64)
        .full otr.senderChainKey pa4 sa4 B.ckNextChainKeyStack))
      (fun _ _ => (chainKeyNextChainKeyCallSpec F m.Heap (selfPtr + 0x98#64) (ab 0 + 232#64)
        .full otr.senderChainKey pa4 sa4 B.ckNextChainKeyStack).post default default)))
    (hCall6 : ∀ ptr req pa sa, ext.calls 6 6 (mkV4GprSpec 6 3 0
      (abiGprPre (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed))
      (fun _ _ => (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed).post default default)))
    (hPost :
      let nextCk : ChainKey :=
        ⟨bytesToKey32 (chainHmac F otr.senderChainKey.key chainKeySeed), otr.senderChainKey.index + 1⟩
      (|==> (midAllocaRes arm64V4Arch.logic cliOtrEncryptCoins_l1.allocas ab ∗
        SignalMessageResultOwn m.Block sretPtr .full (.ok (sm, sm.addresses)) ∗
        RustVecU8Own m.Block selfPtr .full s.state ∗
        ChainKeyAt (selfPtr + 0x98#64) .full nextCk ∗
        m.Heap pa4 sa4 ∗ R_frame)) ⊢ postRet []) :
    (ptsTo (ab 0) .full (leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 outLen) ++
        leBytes64 (selfPtr + 88#64) ++ leBytes64 (selfPtr + 120#64) ++
        leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 s.msg.length)) ∗
      ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 s.state.length) ∗
      ptsToU64 (ab 0 + 56#64) .full stPtr ∗
      ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 stCap) ∗
      ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 msgCap) ∗
      ptsToU64 (ab 0 + 80#64) .full remoteAddrPtr ∗
      ptsToUninit (ab 0 + 88#64) 88 ∗
      ptsTo (ab 0 + 176#64) .full c0 ∗
      ptsTo (ab 0 + 192#64) .full c1 ∗
      ptsTo (ab 0 + 208#64) .full c2 ∗
      ptsToUninit (ab 0 + 224#64) 8 ∗
      ptsToU64 (ab 0 + 232#64) .full (BitVec.ofNat 64 smCap) ∗
      ptsTo (ab 0 + 240#64) .full c0 ∗
      ptsTo (ab 0 + 256#64) .full c1 ∗
      ptsTo (ab 0 + 272#64) .full c2 ∗
      ptsTo (ab 0 + 288#64) .full c3 ∗
      ptsTo (ab 0 + 304#64) .full c4 ∗
      ptsTo (ab 0 + 320#64) .full c5 ∗
      ptsTo (ab 0 + 336#64) .full c6 ∗
      ptsToUninit (ab 0 + 352#64) 192 ∗
      ptsToUninit sretPtr 120 ∗
      RustVecU8Own m.Block selfPtr .full otr.pqrState ∗
      ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗
      (if stCap = 0 then emp
       else ptsTo stPtr .full s.state ∗
         ptsToUninit (stPtr + BitVec.ofNat 64 s.state.length) (stCap - s.state.length) ∗
         m.Block stPtr stCap) ∗
      SignalMessageBackings m.Block sm sm.addresses smCap c0 c1 c2 c3 c4 c5 c6 ∗
      ptsTo outPtr .full ctext ∗ m.Block outPtr outLen ∗
      ptsTo msgPtr .full s.msg ∗ VecU8TailOwn m.Block msgPtr msgCap s.msg.length ∗
      m.Heap pa4 sa4 ∗ R_frame) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } cliOtrEncryptCoins_l1 ab postRet tailPost (fun o _ => onExit o) 3
        [.int .w64 sretPtr, .int .w64 (ab 0 + 232#64), .int .w64 (ab 0 + 544#64),
         .int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 outLen), .int .w64 outPtr,
         .int .w64 (BitVec.ofNat 64 smCap), .int .w64 msgPtr] := by
  have hS352 : ptsToUninit (ab 0 + 352#64) 192 =
      (ptsToUninit (ab 0 + 352#64) 32 ∗ ptsToUninit (ab 0 + 384#64) 16 ∗
       ptsToUninit (ab 0 + 400#64) 16 ∗ ptsToUninit (ab 0 + 416#64) 16 ∗
       ptsToUninit (ab 0 + 432#64) 16 ∗ ptsToUninit (ab 0 + 448#64) 16 ∗
       ptsToUninit (ab 0 + 464#64) 16 ∗ ptsToUninit (ab 0 + 480#64) 16 ∗
       ptsToUninit (ab 0 + 496#64) 48) := by
    rw [split_uninit_at (ab 0) 352 32 160, split_uninit_at (ab 0) 384 16 144,
        split_uninit_at (ab 0) 400 16 128, split_uninit_at (ab 0) 416 16 112,
        split_uninit_at (ab 0) 432 16 96, split_uninit_at (ab 0) 448 16 80,
        split_uninit_at (ab 0) 464 16 64, split_uninit_at (ab 0) 480 16 48]
  rw [hS352]
  prog_enter; prog_steps_block
  rw [encodeLE_decodeLE_exact .w128 hc0, encodeLE_decodeLE_exact .w128 hc1,
      encodeLE_decodeLE_exact .w128 hc2, encodeLE_decodeLE_exact .w128 hc3,
      encodeLE_decodeLE_exact .w128 hc4, encodeLE_decodeLE_exact .w128 hc5,
      encodeLE_decodeLE_exact .w128 hc6]
  have hReclaim40 :
      (ptsToU64 (ab 0 + 232#64) .full (BitVec.ofNat 64 smCap) ∗
       ptsTo (ab 0 + 240#64) .full c0 ∗ ptsTo (ab 0 + 256#64) .full c1) ⊢
      |==> (ptsToUninit (ab 0 + 232#64) 36 ∗ ptsToUninit (ab 0 + 268#64) 4) := by
    have h1 := ptsTo_uninit_of_full (ab 0 + 232#64) (leBytes64 (BitVec.ofNat 64 smCap))
    have h2 := ptsTo_uninit_of_full (ab 0 + 240#64) c0
    have h3 := ptsTo_uninit_of_full (ab 0 + 256#64) c1
    rw [show (leBytes64 (BitVec.ofNat 64 smCap)).length = 8 by simp] at h1
    rw [hc0] at h2; rw [hc1] at h3
    change (ptsTo (ab 0 + 232#64) .full _ ∗ ptsTo (ab 0 + 240#64) .full _ ∗ ptsTo (ab 0 + 256#64) .full _) ⊢ _
    sep_rw [h1, h2, h3]
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    have hM : (ptsToUninit (ab 0 + 232#64) 36 ∗ ptsToUninit (ab 0 + 268#64) 4) =
        (ptsToUninit (ab 0 + 232#64) 8 ∗ ptsToUninit (ab 0 + 240#64) 16 ∗ ptsToUninit (ab 0 + 256#64) 16) := by
      rw [← split_uninit_at (ab 0) 232 36 4, split_uninit_at (ab 0) 232 8 32, split_uninit_at (ab 0) 240 16 16]
    rw [hM]; sep_cancel
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_sret_bupd
    (xs := [selfPtr + 0x98#64]) (sretPtr := ab 0 + 232#64)
    rfl hCall5 (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) rfl
  · dsimp only [abiSretPre, chainKeyNextChainKeyCallSpec]
    sep_rw [hReclaim40]
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    apply pull_pure_frame ⟨rfl, rfl, hidx_ne, add_off_toNat_le hAbBnd 232 36⟩
    sep_cancel; exact Entails.rfl
  · dsimp only [chainKeyNextChainKeyCallSpec]
    let nextCk : ChainKey :=
      ⟨bytesToKey32 (chainHmac F otr.senderChainKey.key chainKeySeed), otr.senderChainKey.index + 1⟩
    sep_rw [show RustVecU8Own m.Block selfPtr .full otr.pqrState ⊢
        RustVecU8Own m.Block selfPtr .full otr.pqrState from Entails.rfl]
    dsimp only [ChainKeyAt, RustVecU8Own]
    ipm enter as [[exists oldCap, exists oldPtr, [pure hOldHdr, hOldCap, hOldPtr, hOldLen, hOldBack]],
      [pure hNextBnd, hNextK, hNextI], [pure hOldCkBnd, hOldCkK, hOldCkI], hHeap4, hRest]
    rcases hOldHdr with ⟨_, holdLe, holdLt63, holdNe, holdBnd⟩
    ipm exit
    sep_rw [show ptsTo (ab 0 + 232#64) .full (keyToBytes32 nextCk.key) =
        (ptsTo (ab 0 + 232#64) .full ((keyToBytes32 nextCk.key).take 16) ∗
         ptsTo (ab 0 + 248#64) .full ((keyToBytes32 nextCk.key).drop 16)) from by
      have h := split_ptsTo_16_16 (p := ab 0 + 232#64) (dq := .full) (bs := keyToBytes32 nextCk.key) (keyToBytes32_len _)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h]
    sep_rw [show ptsTo (selfPtr + 0x98#64) .full (keyToBytes32 otr.senderChainKey.key) =
        (ptsTo (selfPtr + 0x98#64) .full ((keyToBytes32 otr.senderChainKey.key).take 16) ∗
         ptsTo (selfPtr + 0xa8#64) .full ((keyToBytes32 otr.senderChainKey.key).drop 16)) from by
      have h := split_ptsTo_16_16 (p := selfPtr + 0x98#64) (dq := .full)
        (bs := keyToBytes32 otr.senderChainKey.key) (keyToBytes32_len _)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h]
    have hNkTk : ((keyToBytes32 nextCk.key).take 16).length = 16 := by simp [keyToBytes32_len]
    have hNkDr : ((keyToBytes32 nextCk.key).drop 16).length = 16 := by simp [keyToBytes32_len]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block
    rw [encodeLE_decodeLE_exact .w128 hNkTk, encodeLE_decodeLE_exact .w128 hNkDr]
    dsimp only [Val.encodeLE, Val.as64, Val.asInt]
    have hPackNextCk :
        (ptsTo (selfPtr + 0x98#64) .full ((keyToBytes32 nextCk.key).take 16) ∗
         ptsTo (selfPtr + 0xa8#64) .full ((keyToBytes32 nextCk.key).drop 16) ∗
         ptsTo (selfPtr + 0xb8#64) .full (leBytes32 nextCk.index)) ⊢
        ChainKeyAt (selfPtr + 0x98#64) .full nextCk := by
      unfold ChainKeyAt
      have h := (split_ptsTo_16_16 (p := selfPtr + 0x98#64) (dq := .full)
        (bs := keyToBytes32 nextCk.key) (keyToBytes32_len _)).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
      sep_rw [Entails.of_eq h]; dsimp only [ptsToU32]
      exact pure_sepConj_intro_left (add_off_toNat_le hself_bnd 0x98 36) Entails.rfl
    have hReclaimNextCk :
        (ptsTo (ab 0 + 232#64) .full ((keyToBytes32 nextCk.key).take 16) ∗
         ptsTo (ab 0 + 248#64) .full ((keyToBytes32 nextCk.key).drop 16) ∗
         ptsToU32 (ab 0 + 264#64) .full nextCk.index ∗
         ptsToUninit (ab 0 + 268#64) 4) ⊢
        |==> ptsToUninit (ab 0 + 232#64) 40 := by
      have h1 := ptsTo_uninit_of_full (ab 0 + 232#64) ((keyToBytes32 nextCk.key).take 16)
      have h2 := ptsTo_uninit_of_full (ab 0 + 248#64) ((keyToBytes32 nextCk.key).drop 16)
      have h3 := ptsTo_uninit_of_full (ab 0 + 264#64) (leBytes32 nextCk.index)
      rw [hNkTk] at h1; rw [hNkDr] at h2; rw [show (leBytes32 nextCk.index).length = 4 by simp] at h3
      change (ptsTo (ab 0 + 232#64) .full _ ∗ ptsTo (ab 0 + 248#64) .full _ ∗
        ptsTo (ab 0 + 264#64) .full _ ∗ ptsToUninit (ab 0 + 268#64) 4) ⊢ _
      sep_rw [h1, h2, h3]
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      rw [split_uninit_at (ab 0) 232 16 24, split_uninit_at (ab 0) 248 16 8, split_uninit_at (ab 0) 264 4 4]
      sep_cancel
    have hPostBlk5 :
        (|==> (midAllocaRes arm64V4Arch.logic cliOtrEncryptCoins_l1.allocas ab ∗
          SignalMessageResultOwn m.Block sretPtr .full (.ok (sm, sm.addresses)) ∗
          RustVecU8Own m.Block selfPtr .full s.state ∗
          m.Heap pa4 sa4 ∗ ChainKeyAt (selfPtr + 0x98#64) .full nextCk ∗ R_frame)) ⊢ postRet [] :=
      Entails.trans (AtomSep.bupd_mono (by sep_cancel)) hPost
    have hBlk5 := otrEncrypt_ok_blk5_to_ret_wp (m := m) (ext := ext) (ab := ab)
      (postRet := postRet) (tailPost := tailPost)
      (sretPtr := sretPtr) (selfPtr := selfPtr) (outPtr := outPtr) (msgPtr := msgPtr)
      (stPtr := stPtr) (remoteAddrPtr := remoteAddrPtr) (oldPtr := oldPtr)
      (sm := sm) (s := s) (ctext := ctext)
      (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) (c5 := c5) (c6 := c6)
      (stCap := stCap) (msgCap := msgCap) (smCap := smCap) (outLen := outLen)
      (oldCap := oldCap) (oldLen := otr.pqrState.length) (pa4 := pa4) (sa4 := sa4)
      (R_frame := ChainKeyAt (selfPtr + 0x98#64) .full nextCk ∗ R_frame)
      hAbBnd hsret_bnd hself_bnd hout_pos hout_lt64 houtNe hct_len hmsgNe hmsgLe hmsgLt63
      hstLe hstLt63 hstNe hstBnd hc0 hc1 hc2 hc3 hc4 hc5 hc6 hReclaimNextCk hCall6 hPostBlk5
    by_cases hold0 : oldCap = 0
    · have hOldEq0 : (BitVec.ofNat 64 oldCap == 0#64) = true := (ofNat64_eq_zero_iff (by omega)).mpr hold0
      prog_branch_true
      simp only [hold0, ↓reduceIte] at hBlk5 ⊢
      sep_rw [hPackNextCk]
      refine Entails.trans ?_ hBlk5
      sep_cancel
    · have hOldNe0 : (BitVec.ofNat 64 oldCap == 0#64) = false := by
        rw [Bool.eq_false_iff, ne_eq, ofNat64_eq_zero_iff (by omega)]; exact hold0
      prog_branch_false
      simp only [hold0, ↓reduceIte]
      prog_enter; prog_steps_block
      have hOldDealloc :
          (ptsTo oldPtr .full otr.pqrState ∗
           ptsToUninit (oldPtr + BitVec.ofNat 64 otr.pqrState.length) (oldCap - otr.pqrState.length)) ⊢
          |==> ptsToUninit oldPtr oldCap := by
        have h1 := ptsTo_uninit_of_full oldPtr otr.pqrState
        sep_rw [h1]
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        have hM : ptsToUninit oldPtr oldCap =
            (ptsToUninit oldPtr otr.pqrState.length ∗
             ptsToUninit (oldPtr + BitVec.ofNat 64 otr.pqrState.length) (oldCap - otr.pqrState.length)) := by
          have := ptsToUninit_add (addr := oldPtr) (m := otr.pqrState.length) (n := oldCap - otr.pqrState.length) (by omega)
          rwa [Nat.add_sub_of_le holdLe] at this
        rw [hM]; sep_cancel
      apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd
        (xs := [oldPtr, BitVec.ofNat 64 oldCap, 1#64])
        rfl (hCall6 oldPtr oldCap pa4 sa4) (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) rfl
      · dsimp only [abiGprPre, freeBlockNoRefundSpec]
        sep_rw [hOldDealloc]
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        apply pull_pure_frame ⟨rfl, holdNe⟩
        sep_cancel; exact Entails.rfl
      · dsimp only [freeBlockNoRefundSpec]
        wp_erased_term
        sep_rw [hPackNextCk]
        refine Entails.trans ?_ hBlk5
        sep_cancel

private theorem arm64ExtSoundAtSp_withCallFam_of_sret
    {α : Type _} {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {callerSp : BitVec 64}
    {sym : SymId} {ccId : CallConvId} {nArgs : Nat} {abiSpec : α → AbiSpec}
    {preFn postFn : α → BitVec 64 → List (BitVec 64) → SepProp}
    (hPrev : Arm64ExtSoundAtSp onExit ctx ext stackOf callerSp .sysv)
    (hCc : ext.callConvs.lookup ccId = some (aapcs64Sret nArgs))
    (hStack : ∀ x, (abiSpec x).stackNeed ≤ stackOf sym)
    (hPre : ∀ x rb, preFn x rb.x8 (aapcs64GprVals nArgs rb) ⊢ (abiSpec x).pre rb)
    (hPost : ∀ x rb rb', (abiSpec x).post rb rb' ⊢ postFn x rb.x8 (aapcs64GprVals nArgs rb))
    (hOk : ∀ x, AbiCallOk onExit (ext.symAddr sym) ctx (abiSpec x) .sysv)
    (hA : nArgs ≤ 8 := by decide) :
    Arm64ExtSoundAtSp onExit ctx
      (ext.withCallFam sym ccId (fun x => mkV4SretSpec ccId nArgs (preFn x) (postFn x)))
      stackOf callerSp .sysv := by
  have hSingle := arm64ExtSound_withCallFam_sret
    (arm64ExtSound_empty ext.symAddr ext.callConvs stackOf (flavor := .sysv))
    hCc hStack hPre hPost hOk hA
  intro sym' ccId' cc' sig' spec' hCall hLk hSig
  rcases hCall with ⟨hs, hc, x, hsp⟩ | hOld
  · exact arm64ExtSoundAtSp_of_extSound hSingle sym' ccId' cc' sig' spec' (Or.inl ⟨hs, hc, x, hsp⟩) hLk hSig
  · exact hPrev sym' ccId' cc' sig' spec' hOld hLk hSig

private theorem arm64ExtSoundAtSp_withCallFam_of_gpr
    {α : Type _} {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {callerSp : BitVec 64}
    {sym : SymId} {ccId : CallConvId} {nArgs nRets : Nat} {abiSpec : α → AbiSpec}
    {preFn : α → List (BitVec 64) → SepProp} {postFn : α → List (BitVec 64) → List (BitVec 64) → SepProp}
    (hPrev : Arm64ExtSoundAtSp onExit ctx ext stackOf callerSp .sysv)
    (hCc : ext.callConvs.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hStack : ∀ x, (abiSpec x).stackNeed ≤ stackOf sym)
    (hPre : ∀ x rb, preFn x (aapcs64GprVals nArgs rb) ⊢ (abiSpec x).pre rb)
    (hPost : ∀ x rb rb', (abiSpec x).post rb rb' ⊢ postFn x (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb'))
    (hOk : ∀ x, AbiCallOk onExit (ext.symAddr sym) ctx (abiSpec x) .sysv)
    (hA : nArgs ≤ 8 := by decide) (hR : nRets ≤ 8 := by decide) :
    Arm64ExtSoundAtSp onExit ctx
      (ext.withCallFam sym ccId (fun x => mkV4GprSpec ccId nArgs nRets (preFn x) (postFn x)))
      stackOf callerSp .sysv := by
  have hSingle := arm64ExtSound_withCallFam_abiCallOk_gpr
    (arm64ExtSound_empty ext.symAddr ext.callConvs stackOf (flavor := .sysv))
    hCc hStack hPre hPost hOk hA hR
  intro sym' ccId' cc' sig' spec' hCall hLk hSig
  rcases hCall with ⟨hs, hc, x, hsp⟩ | hOld
  · exact arm64ExtSoundAtSp_of_extSound hSingle sym' ccId' cc' sig' spec' (Or.inl ⟨hs, hc, x, hsp⟩) hLk hSig
  · exact hPrev sym' ccId' cc' sig' spec' hOld hLk hSig

end V5Infra

/-! ## 2. `SampleNTT` Divergence Propagation (`otr_encrypt_coins_reaches_stuck`) -/

theorem otr_encrypt_coins_reaches_stuck
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl}
    (F : ShaCompress)
    (hpl : CliSpqrSendPlacement pl)
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (rb : MachineRegs)
    (sretPtr selfPtr ptPtr _localAddrOptPtr _remoteAddrPtr nextPtr : BitVec 64)
    (dqPt dqTape : Dfrac)
    (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (ptext : List (BitVec 8))
    (addrOwn : SepProp)
    (tape : List (BitVec 8))
    (physAvail slotsAvail sendStuckStack cap : Nat)
    (sendStuckPhys sendStuckSlots : Nat → Nat := fun _ => 0)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 640 + sendStuckStack ≤ cap)
    (hx1 : rb.x1 = selfPtr)
    (hself_al : selfPtr.toNat % 8 = 0)
    (hself_bnd : selfPtr.toNat + 200 ≤ 2 ^ 64)
    (hpqr_len : otr.pqrState.length ≤ 300000)
    (hdiv : ¬ SpqrSendSampleNttTerminates F otr.pqrState (coinsTapePad tape))
    (hpa : sendStuckPhys otr.pqrState.length ≤ physAvail := by omega)
    (hsa : sendStuckSlots otr.pqrState.length ≤ slotsAvail := by omega)
    (hsend_stuck :
      ∀ (rbS : MachineRegs) (sretS stateHdrPtr nextPtr : BitVec 64)
        (dqState dqTape : Dfrac) (stateBs tape : List (BitVec 8)) (pa sa : Nat),
        rbS.sp.toNat % 16 = 0 →
        rbS.x0 = sretS → rbS.x1 = stateHdrPtr →
        sretS.toNat % 8 = 0 → sretS.toNat + 0x48 ≤ 2 ^ 64 →
        stateHdrPtr.toNat % 8 = 0 → stateHdrPtr.toNat + 24 ≤ 2 ^ 64 →
        stateBs.length ≤ 300000 →
        ¬ SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape) →
        sendStuckPhys stateBs.length ≤ pa →
        sendStuckSlots stateBs.length ≤ sa →
        Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id)
          (ctx ∗ regsOwn rbS ∗ StackBelow rbS.sp sendStuckStack ∗
            ptsToUninit sretS 0x48 ∗
            RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
            CoinsState pl dqTape nextPtr tape ∗
            m.Heap pa sa)
          (SampleNttStuckPost pl)) :
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToUninit sretPtr 120 ∗
        OutgoingTripleRatchetOwn m.Block selfPtr .full otr ∗
        ptsTo ptPtr dqPt ptext ∗
        addrOwn ∗
        CoinsState pl dqTape nextPtr tape ∗
        (AesHwStorageInv pl ∗ SpqrOnceStorageInv pl) ∗
        m.Heap physAvail slotsAvail)
      (SampleNttStuckPost pl) := by
  let K : SepProp := ∀ₛ pc', SampleNttStuckPost pl pc' -∗ ExecAt onExit pc'
  let sendStuckAbi (sretS : BitVec 64) : AbiSpec :=
    { stackNeed := sendStuckStack
      pre := fun rbS =>
        ⌜rbS.x0 = sretS ∧ rbS.x1 = selfPtr ∧ sretS.toNat % 8 = 0 ∧ sretS.toNat + 0x48 ≤ 2 ^ 64⌝ ∗
        ptsToUninit sretS 0x48 ∗
        RustVecU8Own m.Block selfPtr .full otr.pqrState ∗
        CoinsState pl dqTape nextPtr tape ∗
        m.Heap physAvail slotsAvail ∗ K
      post := fun _ _ => ⌜False⌝ }
  have hSendStuckOk : ∀ sretS : BitVec 64,
      AbiCallOk onExit (pl.atomAddr spqrSendCoinsAtom.id) ctx (sendStuckAbi sretS) := by
    intro sretS
    rw [AbiCallOk.def_iff]
    intro rbS capS hspS hcapS
    dsimp only [sendStuckAbi] at hcapS ⊢
    refine Reaches.mono_pre (by sep_perm :
        _ ⊢ ⌜rbS.x0 = sretS ∧ rbS.x1 = selfPtr ∧ sretS.toNat % 8 = 0 ∧ sretS.toNat + 0x48 ≤ 2 ^ 64⌝ ∗
          (ctx ∗ regsOwn rbS ∗ StackBelow rbS.sp capS ∗ ptsToUninit sretS 0x48 ∗
            RustVecU8Own m.Block selfPtr .full otr.pqrState ∗
            CoinsState pl dqTape nextPtr tape ∗ m.Heap physAvail slotsAvail) ∗ K) ?_
    refine Reaches.pure_left fun ⟨hx0S, hx1S, hsretAl, hsretBnd⟩ => ?_
    have hExec := Reaches.iff_execAt.mp
      (hsend_stuck rbS sretS selfPtr nextPtr .full dqTape otr.pqrState tape physAvail slotsAvail
        hspS hx0S hx1S hsretAl hsretBnd hself_al (by omega) hpqr_len hdiv hpa hsa)
    refine Reaches.of_execAt _ ?_
    refine Entails.trans ?_ hExec
    sep_rw [AtomSep.stackBelow_shrink (sp := rbS.sp) (need := sendStuckStack) (cap := capS) hcapS]
    sep_cancel
  let sendPreFn (sretS : BitVec 64) : List (BitVec 64) → SepProp
    | [x0, x1] =>
        ⌜x0 = sretS ∧ x1 = selfPtr ∧ sretS.toNat % 8 = 0 ∧ sretS.toNat + 0x48 ≤ 2 ^ 64⌝ ∗
        ptsToUninit sretS 0x48 ∗
        RustVecU8Own m.Block selfPtr .full otr.pqrState ∗
        CoinsState pl dqTape nextPtr tape ∗
        m.Heap physAvail slotsAvail ∗ K
    | _ => ⌜False⌝
  let stackOf : SymId → Nat := fun _ => sendStuckStack
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty (otrEncryptSymAddr pl) cliOtrEncryptCoins_ccTable).withCallFam 0 1
      (fun sretS => mkV4GprSpec 1 2 0 (sendPreFn sretS) (fun _ _ => ⌜False⌝))
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (arm64ExtSound_empty (otrEncryptSymAddr pl) cliOtrEncryptCoins_ccTable stackOf)
      (by rfl) (fun _ => Nat.le_refl _)
      (fun sretS rbS => by dsimp only [sendPreFn, aapcs64GprVals, sendStuckAbi]; exact Entails.rfl)
      (fun _ _ _ => Entails.rfl) hSendStuckOk
  let entryAbi : AbiSpec :=
    { stackNeed := 640 + sendStuckStack
      pre := fun rb0 =>
        ⌜rb0.x1 = selfPtr⌝ ∗
        OutgoingTripleRatchetOwn m.Block selfPtr .full otr ∗
        CoinsState pl dqTape nextPtr tape ∗
        m.Heap physAvail slotsAvail ∗ K
      post := fun _ _ => ⌜False⌝ }
  let entryPreFn : List (BitVec 64) → SepProp
    | [_, x1, _, _, _, _] =>
        ⌜x1 = selfPtr⌝ ∗
        OutgoingTripleRatchetOwn m.Block selfPtr .full otr ∗
        CoinsState pl dqTape nextPtr tape ∗
        m.Heap physAvail slotsAvail ∗ K
    | _ => ⌜False⌝
  have hOk : AbiCallOk onExit (pl.atomAddr otrEncryptCoinsAtom.id) ctx entryAbi := by
    refine otrEncryptCoins_abiCallOk_of_wp (extFn := fun _ => ext) (stackOf := stackOf)
      (maxCallee := sendStuckStack) hpl hctx (fun _ _ => Nat.le_refl _)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => arm64ExtSoundAtSp_of_extSound hExt)
      (Nat.le_refl _) entryPreFn (fun _ => ⌜False⌝)
      (fun rb0 => by dsimp only [entryAbi, entryPreFn]; exact Entails.rfl)
      (fun _ _ => Entails.rfl) ?_
    intro x0 x1 x2 x3 x4 x5 ab hLay
    have hab16 := frameLayout_ab0_mod16 hLay
    dsimp only [entryPreFn]
    prog_alloca_split (ab 0) into [80, 8, 144, 72, 240]
    ipm enter as [[pure hx1Eq, hOtr, hCoins, hHeap, hK], [pure hAbBnd, [hA0, hA80, hA88, hA232, hA304], drop]]
    subst x1
    ipm exit
    sep_rw [show OutgoingTripleRatchetOwn m.Block selfPtr .full otr ⊢
        ∃ₛ pad : List (BitVec 8), ⌜selfPtr.toNat + 200 ≤ 2 ^ 64 ∧ pad.length = 7⌝ ∗
          RustVecU8Own m.Block selfPtr .full otr.pqrState ∗
          KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
          IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗
          IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
          ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗
          ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter ∗
          ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion ∗
          ptsTo (selfPtr + 0xc1#64) .full pad from Entails.rfl]
    ipm enter as [[exists pad, [pure _, hPqr, hRestOtr]], hRest]
    ipm exit
    prog_enter; prog_steps_block
    prog_ext_call! (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ 0 1 _ (ab 0 + 232#64)) => _
    · exact ⟨rfl, rfl, by bv_omega, by bv_omega⟩
    · ipm enter as [pure hF, _]; exact hF.elim
  rw [Reaches.iff_execAt]
  have hReach := (AbiCallOk.def_iff.mp hOk) rb cap hsp hcap
  have hExec := Reaches.to_execAt hReach (fun pc' => by
    ipm enter as [pure _, [exists rb', [pure _, _, _, pure hF]]]; exact hF.elim)
  refine Entails.trans ?_ hExec
  dsimp only [entryAbi]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_intro_left hx1 Entails.rfl))))
  sep_cancel

/-! ## 3. Terminating `AbiCallOk` & `index = 0xffff_ffff` Panic Contracts -/

theorem otr_encrypt_coins_atom_ok_of_send
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets} {smBuild : SignalMessageBuilder} {mkgGen : MkgGenerator} {allowMlKem : Prop}
    (hpl : CliSpqrSendPlacement pl)
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hmctx : ctx ⊢ m.Ctx)
    (hrctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild True mkgGen allowMlKem)
    (sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr : BitVec 64)
    (dqPt dqTape : Dfrac)
    (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (ptext : List (BitVec 8))
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (tape : List (BitVec 8))
    (physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed : Nat)
    (haddr : OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs addrOwn)
    (hsend_ok :
      ∀ sretS : BitVec 64,
        AbiCallOk onExit (pl.atomAddr spqrSendCoinsAtom.id) ctx
          (spqrSendCoinsSpec pl F K m.Heap m.Block sretS selfPtr nextPtr .full dqTape
            otr.pqrState tape physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed allowMlKem)) :
    AbiCallOk onExit (pl.atomAddr otrEncryptCoinsAtom.id) ctx
      (otrEncryptCoinsSpec pl F K m.Heap m.Block sretPtr selfPtr ptPtr localAddrOptPtr
        remoteAddrPtr nextPtr dqPt dqTape otr ptext addrOwn serializedAddrs tape
        physAvail slotsAvail
        (otrEncryptPhysNeed B sendPhysNeed ptext.length)
        (otrEncryptSlotsNeed B sendSlotsNeed ptext.length)
        (otrEncryptStackNeed B m sendStackNeed) smBuild mkgGen allowMlKem) := by
  let FmtErr := { e : Error // match e with | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576 | _ => True }
  let extFn (ab : AllocaId → BitVec 64) : Arm64EnvCtx :=
    let base := otrEncryptBaseExt m F K B smBuild mkgGen allowMlKem
      selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr dqPt dqTape otr ptext
      addrOwn serializedAddrs tape physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed ab
    let e5 := base.withCallFam 5 2 (fun p : Nat × Nat =>
      let abi := chainKeyNextChainKeyCallSpec F m.Heap (selfPtr + 0x98#64) (ab 0 + 232#64)
        .full otr.senderChainKey p.1 p.2 B.ckNextChainKeyStack
      mkV4SretSpec 2 1 (abiSretPre abi) (fun _ _ => abi.post default default))
    let e6 := e5.withCallFam 6 6 (fun p : BitVec 64 × Nat × Nat × Nat =>
      let abi := freeBlockNoRefundSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed
      mkV4GprSpec 6 3 0 (abiGprPre abi) (fun _ _ => abi.post default default))
    e6.withCallFam 9 3 (fun p : FmtErr × Nat × Nat =>
      let abi := allocFmtFormatInnerErrSpec pl m.Heap m.Block (pl.atomAddr str1_1_off567Atom.id)
        (ab 0 + 352#64) (ab 0 + 176#64) (ab 0 + 96#64) .full p.1.1 p.2.1 p.2.2
        B.fmtInnerPhys B.fmtInnerSlots B.fmtInnerStack
      mkV4SretSpec 3 2 (abiSretPre abi) (fun _ _ => abi.post default default))
  have hExt : ∀ ab, FrameChunksAbLayout cliOtrEncryptCoins_hints.frameSize cliOtrEncryptCoins_hints.chunks ab →
      Arm64ExtSoundAtSp onExit ctx (extFn ab) (otrEncryptStackOf B m sendStackNeed) (ab 0) .sysv := by
    intro ab _
    have hBase := otrEncryptBaseExt_sound hext selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr
      dqPt dqTape otr ptext addrOwn serializedAddrs tape physAvail slotsAvail
      sendPhysNeed sendSlotsNeed sendStackNeed haddr hsend_ok ab
    have h5 := arm64ExtSoundAtSp_withCallFam_of_sret hBase (sym := 5) (ccId := 2) (nArgs := 1)
      (preFn := fun p : Nat × Nat => abiSretPre (chainKeyNextChainKeyCallSpec F m.Heap (selfPtr + 0x98#64)
        (ab 0 + 232#64) .full otr.senderChainKey p.1 p.2 B.ckNextChainKeyStack))
      (postFn := fun p _ _ => (chainKeyNextChainKeyCallSpec F m.Heap (selfPtr + 0x98#64)
        (ab 0 + 232#64) .full otr.senderChainKey p.1 p.2 B.ckNextChainKeyStack).post default default)
      (by rfl) (fun _ => Nat.le_refl _)
      (fun p rb => by dsimp only [abiSretPre, aapcs64GprVals, chainKeyNextChainKeyCallSpec]; exact Entails.rfl)
      (fun _ _ _ => Entails.rfl)
      (fun p => hext.ck_next_chain_key_ok trivial (selfPtr + 0x98#64) (ab 0 + 232#64) .full otr.senderChainKey p.1 p.2)
    have h6 := arm64ExtSoundAtSp_withCallFam_of_gpr h5 (sym := 6) (ccId := 6) (nArgs := 3) (nRets := 0)
      (preFn := fun p : BitVec 64 × Nat × Nat × Nat =>
        abiGprPre (freeBlockNoRefundSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed))
      (postFn := fun p _ _ => (freeBlockNoRefundSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed).post default default)
      (by rfl) (fun _ => Nat.le_refl _)
      (fun p rb => by dsimp only [abiGprPre, aapcs64GprVals, freeBlockNoRefundSpec]; exact Entails.rfl)
      (fun _ _ _ => Entails.rfl)
      (fun p => dealloc_block_no_refund_ok m hext.runtime hrctx hmctx p.1 p.2.1 p.2.2.1 p.2.2.2)
    exact arm64ExtSoundAtSp_withCallFam_of_sret h6 (sym := 9) (ccId := 3) (nArgs := 2)
      (preFn := fun p : FmtErr × Nat × Nat => abiSretPre (allocFmtFormatInnerErrSpec pl m.Heap m.Block
        (pl.atomAddr str1_1_off567Atom.id) (ab 0 + 352#64) (ab 0 + 176#64) (ab 0 + 96#64) .full p.1.1 p.2.1 p.2.2
        B.fmtInnerPhys B.fmtInnerSlots B.fmtInnerStack))
      (postFn := fun p _ _ => (allocFmtFormatInnerErrSpec pl m.Heap m.Block (pl.atomAddr str1_1_off567Atom.id)
        (ab 0 + 352#64) (ab 0 + 176#64) (ab 0 + 96#64) .full p.1.1 p.2.1 p.2.2
        B.fmtInnerPhys B.fmtInnerSlots B.fmtInnerStack).post default default)
      (by rfl) (fun _ => Nat.le_refl _)
      (fun p rb => by dsimp only [abiSretPre, aapcs64GprVals, allocFmtFormatInnerErrSpec]; exact Entails.rfl)
      (fun _ _ _ => Entails.rfl)
      (fun p => hext.fmt_inner_err_ok (pl.atomAddr str1_1_off567Atom.id) (ab 0 + 352#64) (ab 0 + 176#64)
        (ab 0 + 96#64) .full p.1.1 p.2.1 p.2.2 rfl p.1.2)
  let spec := otrEncryptCoinsSpec pl F K m.Heap m.Block sretPtr selfPtr ptPtr localAddrOptPtr
    remoteAddrPtr nextPtr dqPt dqTape otr ptext addrOwn serializedAddrs tape
    physAvail slotsAvail
    (otrEncryptPhysNeed B sendPhysNeed ptext.length)
    (otrEncryptSlotsNeed B sendSlotsNeed ptext.length)
    (otrEncryptStackNeed B m sendStackNeed) smBuild mkgGen allowMlKem
  let preFn : List (BitVec 64) → SepProp
    | [x0, x1, x2, x3, x4, x5] => spec.pre { (default : MachineRegs) with x0, x1, x2, x3, x4, x5 }
    | _ => ⌜False⌝
  refine otrEncryptCoins_abiCallOk_of_wp (extFn := extFn)
    (stackOf := otrEncryptStackOf B m sendStackNeed)
    (maxCallee := otrEncryptMaxCallee B m sendStackNeed) hpl hctx
    (otrEncryptStackOf_le B m sendStackNeed) (fun _ => rfl) (fun _ => rfl) hExt
    (by dsimp only [spec, otrEncryptCoinsSpec, otrEncryptStackNeed, otrEncryptMaxCallee]; exact Nat.le_refl _)
    preFn (fun _ => spec.post default default)
    (fun rb => by dsimp only [preFn, spec, otrEncryptCoinsSpec]; exact Entails.rfl)
    (fun _ _ => Entails.rfl) ?_
  intro x0 x1 x2 x3 x4 x5 ab hLay
  have hAb16 := frameLayout_ab0_mod16 hLay
  dsimp only [preFn, spec, otrEncryptCoinsSpec]
  prog_alloca_split (ab 0) into [80, 8, 144, 72, 240]
  ipm enter as [[pure hPre, hSret, hOtr, hPt, hAddr, hCoins, [hAesHw, hSpqrOnce], hHeap],
    [pure hAbBnd, [hA0, hA80, hA88, hA232, hA304], drop]]
  rcases hPre with ⟨hx0, hx1, hx2, hx3, hx4, hx5,
    _hsret_al, hsret_bnd, hself_al, hself_bnd, hpt_bnd, hpt_len, hpqr_len, htight,
    hidx_ne, hterm, hnp, hmlkem, hpa, hsa⟩
  subst x0 x1 x2 x3 x4 x5
  ipm exit
  sep_rw [show OutgoingTripleRatchetOwn m.Block selfPtr .full otr ⊢
      ∃ₛ pad : List (BitVec 8), ⌜selfPtr.toNat + 200 ≤ 2 ^ 64 ∧ pad.length = 7⌝ ∗
        RustVecU8Own m.Block selfPtr .full otr.pqrState ∗
        KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
        IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗
        IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
        ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗
        ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter ∗
        ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion ∗
        ptsTo (selfPtr + 0xc1#64) .full pad from Entails.rfl]
  ipm enter as [[exists pad, [pure hOtrInfo, hPqr, hKp, hLik, hRik, hCk, hPrevCtr, hVer, hPad]], hRest]
  rcases hOtrInfo with ⟨_, hpad7⟩
  ipm exit
  have hCall0 : (extFn ab).calls 0 1 (mkV4GprSpec 1 2 0
      (abiGprPre (spqrSendCoinsSpec pl F K m.Heap m.Block (ab 0 + 232#64) selfPtr nextPtr .full dqTape
        otr.pqrState tape physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed allowMlKem))
      (fun _ _ => (spqrSendCoinsSpec pl F K m.Heap m.Block (ab 0 + 232#64) selfPtr nextPtr .full dqTape
        otr.pqrState tape physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed allowMlKem).post default default)) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 232#64, rfl⟩)))))))
  have hCall1 : ∀ pa sa, (extFn ab).calls 1 2 (mkV4SretSpec 2 1
      (abiSretPre (chainKeyMessageKeysCallSpec F m.Heap m.Block (selfPtr + 0x98#64) (ab 0 + 232#64)
        .full otr.senderChainKey pa sa B.ckMessageKeysStack))
      (fun _ _ => (chainKeyMessageKeysCallSpec F m.Heap m.Block (selfPtr + 0x98#64) (ab 0 + 232#64)
        .full otr.senderChainKey pa sa B.ckMessageKeysStack).post default default)) := fun pa sa =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, (pa, sa), rfl⟩))))))
  have hCall2 : ∀ pqrKey pa sa, (extFn ab).calls 2 3 (mkV4SretSpec 3 2
      (abiSretPre (messageKeyGenGenerateKeysCallSpec F m.Heap m.Block (ab 0 + 232#64) (ab 0 + 496#64)
        (ab 0 + 88#64) (otr.senderChainKey.messageKeys F) pqrKey pa sa B.mkgGenerateKeysStack mkgGen))
      (fun _ _ => (messageKeyGenGenerateKeysCallSpec F m.Heap m.Block (ab 0 + 232#64) (ab 0 + 496#64)
        (ab 0 + 88#64) (otr.senderChainKey.messageKeys F) pqrKey pa sa B.mkgGenerateKeysStack mkgGen).post default default)) :=
    fun pqrKey pa sa => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, (pqrKey, pa, sa), rfl⟩)))))
  have hCall3 : ∀ keyBs ivBs pa sa, (extFn ab).calls 3 4 (mkV4SretSpec 4 6
      (abiSretPre (aes256CbcEncryptSpec pl m.Heap m.Block (ab 0 + 176#64) ptPtr (ab 0 + 88#64)
        (ab 0 + 152#64) dqPt .full .full ptext keyBs ivBs MAX_MALLOC_REQ pa sa m.mallocStackNeed B.aesInitStack))
      (fun _ _ => (aes256CbcEncryptSpec pl m.Heap m.Block (ab 0 + 176#64) ptPtr (ab 0 + 88#64)
        (ab 0 + 152#64) dqPt .full .full ptext keyBs ivBs MAX_MALLOC_REQ pa sa m.mallocStackNeed B.aesInitStack).post default default)) :=
    fun keyBs ivBs pa sa => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, (keyBs, ivBs, pa, sa), rfl⟩))))
  have hCall4 : ∀ macKey ct pqMsg ctPtr pqMsgPtr pa sa, (extFn ab).calls 4 5
      (V4CallSpec.ofCallSpecSretWithSp 5 8 (ab 0)
        (smNewCallSpec (m := m) (F := F) (B := B) (smBuild := smBuild)
          localAddrOptPtr remoteAddrPtr selfPtr otr addrOwn serializedAddrs ab
          (macKey, ct, pqMsg, ctPtr, pqMsgPtr, pa, sa))) :=
    fun macKey ct pqMsg ctPtr pqMsgPtr pa sa =>
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, (macKey, ct, pqMsg, ctPtr, pqMsgPtr, pa, sa), rfl⟩)))
  have hCall5 : ∀ pa sa, (extFn ab).calls 5 2 (mkV4SretSpec 2 1
      (abiSretPre (chainKeyNextChainKeyCallSpec F m.Heap (selfPtr + 0x98#64) (ab 0 + 232#64)
        .full otr.senderChainKey pa sa B.ckNextChainKeyStack))
      (fun _ _ => (chainKeyNextChainKeyCallSpec F m.Heap (selfPtr + 0x98#64) (ab 0 + 232#64)
        .full otr.senderChainKey pa sa B.ckNextChainKeyStack).post default default)) :=
    fun pa sa => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, (pa, sa), rfl⟩))
  have hCall6 : ∀ ptr req pa sa, (extFn ab).calls 6 6 (mkV4GprSpec 6 3 0
      (abiGprPre (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed))
      (fun _ _ => (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed).post default default)) :=
    fun ptr req pa sa => Or.inr (Or.inl ⟨rfl, rfl, (ptr, req, pa, sa), rfl⟩)
  have hCall9 : ∀ (err : Error)
      (hbnd : match err with | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576 | _ => True)
      (pa sa : Nat),
      (extFn ab).calls 9 3 (mkV4SretSpec 3 2
        (abiSretPre (allocFmtFormatInnerErrSpec pl m.Heap m.Block (pl.atomAddr str1_1_off567Atom.id)
          (ab 0 + 352#64) (ab 0 + 176#64) (ab 0 + 96#64) .full err pa sa B.fmtInnerPhys B.fmtInnerSlots B.fmtInnerStack))
        (fun _ _ => (allocFmtFormatInnerErrSpec pl m.Heap m.Block (pl.atomAddr str1_1_off567Atom.id)
          (ab 0 + 352#64) (ab 0 + 176#64) (ab 0 + 96#64) .full err pa sa B.fmtInnerPhys B.fmtInnerSlots B.fmtInnerStack).post default default)) :=
    fun err hbnd pa sa => Or.inl ⟨rfl, rfl, (⟨err, hbnd⟩, pa, sa), rfl⟩
  simp only [otrEncryptPhysNeed, otrEncryptSlotsNeed, Nat.max_def] at hpa hsa
  have hpaFmt : sendPhysNeed + B.fmtInnerPhys ≤ physAvail := by split at hpa <;> omega
  have hpaOk : sendPhysNeed + (mallocPhysCost 32 + mallocPhysCost ((ptext.length / 16 + 1) * 16) +
      maxOverSpqrMsgLen (B.signalMsgNewPhys ((ptext.length / 16 + 1) * 16))) ≤ physAvail := by
    split at hpa <;> omega
  have hsaFmt : sendSlotsNeed + B.fmtInnerSlots ≤ slotsAvail := by split at hsa <;> omega
  have hsaOk : sendSlotsNeed + (mallocSlotsCost 32 + mallocSlotsCost ((ptext.length / 16 + 1) * 16) +
      maxOverSpqrMsgLen (B.signalMsgNewSlots ((ptext.length / 16 + 1) * 16))) ≤ slotsAvail := by
    split at hsa <;> omega
  have hpaPostFmt : physAvail - otrEncryptPhysNeed B sendPhysNeed ptext.length ≤
      physAvail - sendPhysNeed - B.fmtInnerPhys := by
    simp only [otrEncryptPhysNeed, Nat.max_def]; split <;> omega
  have hsaPostFmt : slotsAvail - otrEncryptSlotsNeed B sendSlotsNeed ptext.length ≤
      slotsAvail - sendSlotsNeed - B.fmtInnerSlots := by
    simp only [otrEncryptSlotsNeed, Nat.max_def]; split <;> omega
  have hpaPostOk : physAvail - otrEncryptPhysNeed B sendPhysNeed ptext.length ≤
      physAvail - sendPhysNeed - mallocPhysCost 32 - mallocPhysCost ((ptext.length / 16 + 1) * 16) -
        maxOverSpqrMsgLen (B.signalMsgNewPhys ((ptext.length / 16 + 1) * 16)) := by
    simp only [otrEncryptPhysNeed, Nat.max_def]; split <;> omega
  have hsaPostOk : slotsAvail - otrEncryptSlotsNeed B sendSlotsNeed ptext.length ≤
      slotsAvail - sendSlotsNeed - mallocSlotsCost 32 - mallocSlotsCost ((ptext.length / 16 + 1) * 16) -
        maxOverSpqrMsgLen (B.signalMsgNewSlots ((ptext.length / 16 + 1) * 16)) := by
    simp only [otrEncryptSlotsNeed, Nat.max_def]; split <;> omega
  prog_enter; prog_steps_block
  apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 (xs := [ab 0 + 232#64, selfPtr])
    rfl hCall0 (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) rfl
  · dsimp only [abiGprPre, spqrSendCoinsSpec]
    apply pull_pure_frame ⟨rfl, rfl, add_off_mod8 hAbBnd hAb16 232, add_off_toNat_le hAbBnd 232 0x48,
      hself_al, by omega, hpqr_len, htight, hterm, sendPanicsPureB_of_sendPanicsB hnp, hmlkem,
      by omega, by omega⟩
    sep_cancel; exact Entails.rfl
  · dsimp only [spqrSendCoinsSpec]
    ipm enter as [[exists pa1, exists sa1, [pure hpa1, hSendRes, hPqr, hCoins, hSpqrOnce, hHeap1]], hRest]
    rcases hpa1 with ⟨hpa1, hsa1⟩
    ipm exit
    rcases spqrSend_dichotomy hnp with ⟨err, herr, hnone⟩ | ⟨s, pqrKey, hok, _, hskey, hsome, hmsg_len⟩
    · rw [herr]; dsimp only [SendResultOwn]
      ipm enter as [drop, [[[[[exists tail40, [pure hTailInfo, hNiche, hErr, hTail40]], hPqr], hCoins], hSpqrOnce], hHeap1], hRest]
      rcases hTailInfo with ⟨_, htail40⟩
      ipm exit
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_steps_block
      have hNicheZero := cmn1_niche_eq_zero
      prog_branch_true
      have hS88 : ptsToUninit (ab 0 + 88#64) 144 =
          (ptsToUninit (ab 0 + 88#64) 88 ∗ ptsToUninit (ab 0 + 176#64) 56) := by
        rw [split_uninit_at (ab 0) 88 88 56]
      rw [hS88]
      refine Entails.trans ?_ (otrEncrypt_err_blk9_wp (m := m) (B := B) (ext := extFn ab) (ab := ab)
        (sretPtr := sretPtr) (remoteAddrPtr := remoteAddrPtr) (err := err) (tail40 := tail40)
        (pa1 := pa1) (sa1 := sa1)
        (R_frame := RustVecU8Own m.Block selfPtr .full otr.pqrState ∗
          KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
          IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗
          IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
          ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗
          ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter ∗
          ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion ∗
          ptsTo (selfPtr + 0xc1#64) .full pad ∗
          ptsTo ptPtr dqPt ptext ∗ addrOwn ∗
          CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape)
            (spqrSendTapeAfter F K otr.pqrState tape) ∗
          AesHwStorageInv pl ∗ SpqrOnceStorageInv pl)
        rfl hAbBnd hAb16 hsret_bnd htail40 (by omega) (by omega)
        (hCall9 err (by have h := spqrSend_fmt_bounded F K otr.pqrState (coinsTapePad tape) herr; cases err <;> exact h) pa1 sa1) ?_)
      · sep_cancel
      · intro pa2 sa2 hpa2 hsa2
        refine AtomSep.bupd_mono ?_
        dsimp only [matchGprList]
        have hPureErr : otrEncryptPureWith F K smBuild otr ptext serializedAddrs (coinsTapePad tape) mkgGen =
            .error .invalidState := by
          unfold otrEncryptPureWith; rw [hnone]
        rw [hPureErr]; dsimp only
        sep_rw [show AesHwStorageInv pl ⊢ ∃ₛ v : BitVec 8,
            ptsToU8 (pl.symAddr featuresAesStorageSym) .full v ∗ ⌜v = 0xff#8 ∨ v = 1#8⌝ from
          AtomSep.sepConj_elim_left _ _]
        ipm enter as [[exists aesSt, [hAesU8, pure haesSt]], hRest]
        ipm exit
        have hOtrRepack :
            (RustVecU8Own m.Block selfPtr .full otr.pqrState ∗
             KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
             IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗
             IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
             ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗
             ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter ∗
             ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion ∗
             ptsTo (selfPtr + 0xc1#64) .full pad) ⊢
            OutgoingTripleRatchetOwn m.Block selfPtr .full otr := by
          unfold OutgoingTripleRatchetOwn
          refine Entails.trans ?_ (sepExists_intro _ pad)
          exact pure_sepConj_intro_left ⟨hself_bnd, hpad7⟩ Entails.rfl
        sep_rw [hOtrRepack]
        refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ pa2))
        refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ sa2))
        refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ aesSt))
        refine Entails.trans ?_ (sepConj_mono_right _
          (pure_sepConj_intro_left ⟨by omega, by omega, haesSt⟩ Entails.rfl))
        sep_cancel
    · rw [hok]; dsimp only [SendResultOwn, SpqrSendDefs.SpqrByteVecOwn, SpqrSendDefs.SpqrOptByteVecOwn]
      ipm enter as [drop, [[[[[pure _, hStVec, hMsgVec, hKeyOpt], hPqr], hCoins], hSpqrOnce], hHeap1], hRest]
      ipm exit
      sep_rw [show RustVecU8Own m.Block (ab 0 + 232#64) .full s.state ⊢
          ∃ₛ stCap : Nat, ∃ₛ stPtr : BitVec 64,
            ⌜(ab 0 + 232#64).toNat + 24 ≤ 2 ^ 64 ∧ s.state.length ≤ stCap ∧ stCap < 2 ^ 63 ∧
              stPtr ≠ 0#64 ∧ stPtr.toNat + stCap ≤ 2 ^ 64⌝ ∗
            ptsToU64 (ab 0 + 232#64) .full (BitVec.ofNat 64 stCap) ∗
            ptsToU64 (ab 0 + 232#64 + 8#64) .full stPtr ∗
            ptsToU64 (ab 0 + 232#64 + 16#64) .full (BitVec.ofNat 64 s.state.length) ∗
            (if stCap = 0 then emp
             else ptsTo stPtr .full s.state ∗
               ptsToUninit (stPtr + BitVec.ofNat 64 s.state.length) (stCap - s.state.length) ∗
               m.Block stPtr stCap) from by
        unfold RustVecU8Own; simp only [↓reduceIte]; exact Entails.rfl]
      ipm enter as [[exists stCap, exists stPtr, [pure hStHdr, hStCap, hStPtr, hStLen, hStBack]], hRest]
      rcases hStHdr with ⟨_, hstLe, hstLt63, hstNe, hstBnd⟩
      ipm exit
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_steps_block
      have hStNeNiche : (BitVec.ofNat 64 stCap + 1#64 == 0#64) = false := cmn1_ne_zero_of_lt_pow63 hstLt63
      prog_branch_false
      have hOutBounds := otrEncrypt_outLen_bounds hpt_len
      have hSmPhysMax := le_maxOverSpqrMsgLen (B.signalMsgNewPhys ((ptext.length / 16 + 1) * 16)) hmsg_len
      have hSmSlotsMax := le_maxOverSpqrMsgLen (B.signalMsgNewSlots ((ptext.length / 16 + 1) * 16)) hmsg_len
      refine Entails.trans ?_ (otrEncrypt_ok_blk1_wp (m := m) (F := F) (B := B) (mkgGen := mkgGen)
        (ext := extFn ab) (ab := ab) (sretPtr := sretPtr) (selfPtr := selfPtr) (ptPtr := ptPtr)
        (localAddrOptPtr := localAddrOptPtr) (remoteAddrPtr := remoteAddrPtr) (stPtr := stPtr)
        (dqPt := dqPt) (otr := otr) (ptext := ptext) (s := s) (pqrKey := pqrKey)
        (stCap := stCap) (pa1 := pa1) (sa1 := sa1)
        (R_frame := ptsToUninit sretPtr 120 ∗
          RustVecU8Own m.Block selfPtr .full otr.pqrState ∗
          KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
          IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗
          IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
          ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter ∗
          ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion ∗
          ptsTo (selfPtr + 0xc1#64) .full pad ∗
          (if stCap = 0 then emp
           else ptsTo stPtr .full s.state ∗
             ptsToUninit (stPtr + BitVec.ofNat 64 s.state.length) (stCap - s.state.length) ∗
             m.Block stPtr stCap) ∗
          addrOwn ∗
          CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape)
            (spqrSendTapeAfter F K otr.pqrState tape) ∗
          SpqrOnceStorageInv pl)
        hAbBnd hAb16 hpt_bnd hpt_len hskey (by omega) (by omega)
        hCall1 (hCall2 pqrKey) hCall3 ?_)
      · sep_cancel
      · dsimp only
        intro outPtr msgPtr msgCap pa3 sa3 houtNe houtBnd hmsgNe hmsgLe hmsgLt63 hmsgBnd hpa3 hsa3
        refine Entails.trans ?_ (otrEncrypt_ok_blk2_wp (m := m) (F := F) (B := B) (smBuild := smBuild)
          (mkgGen := mkgGen) (ext := extFn ab) (ab := ab) (sretPtr := sretPtr) (selfPtr := selfPtr)
          (localAddrOptPtr := localAddrOptPtr) (remoteAddrPtr := remoteAddrPtr)
          (outPtr := outPtr) (msgPtr := msgPtr) (otr := otr) (ptext := ptext)
          (addrOwn := addrOwn) (serializedAddrs := serializedAddrs) (s := s) (pqrKey := pqrKey)
          (msgCap := msgCap) (pa3 := pa3) (sa3 := sa3)
          (R_frame := ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 s.state.length) ∗
            ptsToU64 (ab 0 + 56#64) .full stPtr ∗
            ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 stCap) ∗
            ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 msgCap) ∗
            ptsToU64 (ab 0 + 80#64) .full remoteAddrPtr ∗
            ptsToUninit sretPtr 120 ∗
            RustVecU8Own m.Block selfPtr .full otr.pqrState ∗
            ptsTo (selfPtr + 0xc1#64) .full pad ∗
            (if stCap = 0 then emp
             else ptsTo stPtr .full s.state ∗
               ptsToUninit (stPtr + BitVec.ofNat 64 s.state.length) (stCap - s.state.length) ∗
               m.Block stPtr stCap) ∗
            m.Block outPtr ((ptext.length / 16 + 1) * 16) ∗
            ptsTo ptPtr dqPt ptext ∗
            ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8 ∗
            CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape)
              (spqrSendTapeAfter F K otr.pqrState tape) ∗
            SpqrOnceStorageInv pl)
          hAbBnd hAb16 hself_bnd hpt_len hmsg_len houtBnd hmsgLe hmsgBnd (by omega) (by omega)
          hCall4 ?_)
        · sep_cancel
        · dsimp only
          intro smCap pa4 sa4 c0 c1 c2 c3 c4 c5 c6 _hsmLt63 hc0 hc1 hc2 hc3 hc4 hc5 hc6 hpa4 hsa4
          let mks := mkgGen (otr.senderChainKey.messageKeys F) pqrKey
          let outLen := (ptext.length / 16 + 1) * 16
          let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
          let sm := smBuild otr.sessionVersion mks.macKey serializedAddrs
            otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter ctext
            otr.localIdentityKey otr.remoteIdentityKey s.msg
          refine Entails.trans ?_ (otrEncrypt_ok_blk3_to_ret_wp (m := m) (F := F) (B := B)
            (ext := extFn ab) (ab := ab) (sretPtr := sretPtr) (selfPtr := selfPtr)
            (outPtr := outPtr) (msgPtr := msgPtr) (stPtr := stPtr) (remoteAddrPtr := remoteAddrPtr)
            (otr := otr) (sm := sm) (s := s) (ctext := ctext)
            (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) (c5 := c5) (c6 := c6)
            (stCap := stCap) (msgCap := msgCap) (smCap := smCap) (outLen := outLen)
            (pa4 := pa4) (sa4 := sa4)
            (R_frame := KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
              IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗
              IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
              ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter ∗
              ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion ∗
              ptsTo (selfPtr + 0xc1#64) .full pad ∗
              ptsTo ptPtr dqPt ptext ∗ addrOwn ∗
              ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8 ∗
              CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape)
                (spqrSendTapeAfter F K otr.pqrState tape) ∗
              SpqrOnceStorageInv pl)
            hAbBnd hsret_bnd hself_bnd hidx_ne hOutBounds.1 (by omega) houtNe
            (ctext_length_eq_outLen mks.cipherKey mks.iv ptext)
            hmsgNe hmsgLe hmsgLt63 hstLe hstLt63 hstNe hstBnd
            hc0 hc1 hc2 hc3 hc4 hc5 hc6 (hCall5 pa4 sa4) hCall6 ?_)
          · sep_cancel
          · dsimp only
            refine AtomSep.bupd_mono ?_
            dsimp only [matchGprList]
            let nextCk : ChainKey :=
              ⟨bytesToKey32 (chainHmac F otr.senderChainKey.key chainKeySeed), otr.senderChainKey.index + 1⟩
            let otr' : OutgoingTripleRatchet (List (BitVec 8)) :=
              { otr with senderChainKey := nextCk, pqrState := s.state }
            have hPureOk : otrEncryptPureWith F K smBuild otr ptext serializedAddrs (coinsTapePad tape) mkgGen =
                .ok (sm, otr') := by
              unfold otrEncryptPureWith; rw [hsome]
            rw [hPureOk]; dsimp only
            have hOtr'Pack :
                (RustVecU8Own m.Block selfPtr .full s.state ∗
                 KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
                 IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗
                 IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
                 ChainKeyAt (selfPtr + 0x98#64) .full nextCk ∗
                 ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter ∗
                 ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion ∗
                 ptsTo (selfPtr + 0xc1#64) .full pad) ⊢
                OutgoingTripleRatchetOwn m.Block selfPtr .full otr' := by
              unfold OutgoingTripleRatchetOwn
              refine Entails.trans ?_ (sepExists_intro _ pad)
              exact pure_sepConj_intro_left ⟨hself_bnd, hpad7⟩ Entails.rfl
            sep_rw [hOtr'Pack]
            refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ pa4))
            refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ sa4))
            refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ 1#8))
            refine Entails.trans ?_ (sepConj_mono_right _
              (pure_sepConj_intro_left ⟨by omega, by omega, Or.inr rfl⟩ Entails.rfl))
            sep_cancel

theorem otr_encrypt_coins_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets} {smBuild : SignalMessageBuilder} {mkgGen : MkgGenerator} {allowMlKem : Prop}
    (hpl : CliSpqrSendPlacement pl)
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hmctx : ctx ⊢ m.Ctx)
    (hrctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild True mkgGen allowMlKem)
    (sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr : BitVec 64)
    (dqPt dqTape : Dfrac)
    (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (ptext : List (BitVec 8))
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (tape : List (BitVec 8))
    (physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed : Nat)
    (haddr : OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs addrOwn)
    (hsend_ok :
      ∀ (sretS stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
        (stateBs tape : List (BitVec 8)) (pa sa : Nat),
        AbiCallOk onExit (pl.atomAddr spqrSendCoinsAtom.id) ctx
          (spqrSendCoinsSpec pl F K m.Heap m.Block sretS stateHdrPtr nextPtr dqState dqTape
            stateBs tape pa sa sendPhysNeed sendSlotsNeed sendStackNeed allowMlKem)) :
    AbiCallOk onExit (pl.atomAddr otrEncryptCoinsAtom.id) ctx
      (otrEncryptCoinsSpec pl F K m.Heap m.Block sretPtr selfPtr ptPtr localAddrOptPtr
        remoteAddrPtr nextPtr dqPt dqTape otr ptext addrOwn serializedAddrs tape
        physAvail slotsAvail
        (otrEncryptPhysNeed B sendPhysNeed ptext.length)
        (otrEncryptSlotsNeed B sendSlotsNeed ptext.length)
        (otrEncryptStackNeed B m sendStackNeed) smBuild mkgGen allowMlKem) :=
  otr_encrypt_coins_atom_ok_of_send hpl hctx hmctx hrctx hext
    sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr dqPt dqTape otr ptext
    addrOwn serializedAddrs tape physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed haddr
    fun sretS => hsend_ok sretS selfPtr nextPtr .full dqTape otr.pqrState tape physAvail slotsAvail

theorem otr_encrypt_coins_index_max_panic
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets} {smBuild : SignalMessageBuilder} {mkgGen : MkgGenerator} {allowMlKem : Prop}
    {callocStack hookStack : Nat} {abortPre : SepProp}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hext : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild True mkgGen allowMlKem)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre True allowMlKem)
    (rb : MachineRegs) (sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr : BitVec 64)
    (dqPt dqTape : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8))) (ptext : List (BitVec 8))
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8))) (tape : List (BitVec 8))
    (physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed cap : Nat)
    (haddr : OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs addrOwn)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : otrEncryptStackNeed B m sendStackNeed ≤ cap)
    (hx0 : rb.x0 = sretPtr) (hx1 : rb.x1 = selfPtr) (hx2 : rb.x2 = ptPtr)
    (hx3 : rb.x3 = BitVec.ofNat 64 ptext.length) (hx4 : rb.x4 = localAddrOptPtr) (hx5 : rb.x5 = remoteAddrPtr)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 200 ≤ 2 ^ 64)
    (hpt_bnd : ptPtr.toNat + ptext.length < 2 ^ 64) (hpt_len : ptext.length < 2 ^ 30)
    (hpqr_len : otr.pqrState.length ≤ 300000) (htight : TopStateTight F K otr.pqrState)
    (hterm : SpqrSendSampleNttTerminates F otr.pqrState (coinsTapePad tape))
    (hnp : sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = false)
    (hsome : ((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true)
    (hidx_max : otr.senderChainKey.index = BitVec.allOnes 32)
    (hpa : otrEncryptPhysNeed B sendPhysNeed ptext.length ≤ physAvail)
    (hsa : otrEncryptSlotsNeed B sendSlotsNeed ptext.length ≤ slotsAvail)
    (hmlkem : SpqrSendMlKemOk F allowMlKem otr.pqrState)
    (hsend_ok : ∀ sretS : BitVec 64, AbiCallOk onExit (pl.atomAddr spqrSendCoinsAtom.id) ctx
      (spqrSendCoinsSpec pl F K m.Heap m.Block sretS selfPtr nextPtr .full dqTape
        otr.pqrState tape physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed allowMlKem)) :
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 120 ∗
        OutgoingTripleRatchetOwn m.Block selfPtr .full otr ∗ ptsTo ptPtr dqPt ptext ∗ addrOwn ∗
        CoinsState pl dqTape nextPtr tape ∗ (AesHwStorageInv pl ∗ SpqrOnceStorageInv pl) ∗
        m.Heap physAvail slotsAvail ∗ abortPre) (fun _ => ⌜False⌝) := by
  let extFn (ab : AllocaId → BitVec 64) : Arm64EnvCtx :=
    let base := otrEncryptBaseExt m F K B smBuild mkgGen allowMlKem
      selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr dqPt dqTape otr ptext
      addrOwn serializedAddrs tape physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed ab
    base.withCallFam 5 2 (fun p : Nat × Nat =>
      let abi := chainKeyNextChainKeyPanicSpec m.Heap (selfPtr + 0x98#64) (ab 0 + 232#64)
        .full otr.senderChainKey abortPre p.1 p.2 B.ckNextChainKeyStack
      mkV4SretSpec 2 1 (abiSretPre abi) (fun _ _ => ⌜False⌝))
  have hExt : ∀ ab, FrameChunksAbLayout cliOtrEncryptCoins_hints.frameSize cliOtrEncryptCoins_hints.chunks ab →
      Arm64ExtSoundAtSp onExit ctx (extFn ab) (otrEncryptStackOf B m sendStackNeed) (ab 0) .sysv := by
    intro ab _
    have hBase := otrEncryptBaseExt_sound hext selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr
      dqPt dqTape otr ptext addrOwn serializedAddrs tape physAvail slotsAvail
      sendPhysNeed sendSlotsNeed sendStackNeed haddr hsend_ok ab
    exact arm64ExtSoundAtSp_withCallFam_of_sret hBase (sym := 5) (ccId := 2) (nArgs := 1)
      (preFn := fun p : Nat × Nat => abiSretPre (chainKeyNextChainKeyPanicSpec m.Heap (selfPtr + 0x98#64)
        (ab 0 + 232#64) .full otr.senderChainKey abortPre p.1 p.2 B.ckNextChainKeyStack))
      (postFn := fun _ _ _ => ⌜False⌝)
      (by rfl) (fun _ => Nat.le_refl _)
      (fun p rb => by dsimp only [abiSretPre, aapcs64GprVals, chainKeyNextChainKeyPanicSpec]; exact Entails.rfl)
      (fun _ _ _ => Entails.rfl)
      (fun p => pdeps.ck_next_chain_key_panic trivial (selfPtr + 0x98#64) (ab 0 + 232#64)
        .full otr.senderChainKey p.1 p.2)
  let entryAbi : AbiSpec :=
    { stackNeed := otrEncryptStackNeed B m sendStackNeed
      pre := fun rb0 =>
        ⌜rb0.x0 = sretPtr ∧ rb0.x1 = selfPtr ∧ rb0.x2 = ptPtr ∧
          rb0.x3 = BitVec.ofNat 64 ptext.length ∧ rb0.x4 = localAddrOptPtr ∧ rb0.x5 = remoteAddrPtr⌝ ∗
        ptsToUninit sretPtr 120 ∗
        OutgoingTripleRatchetOwn m.Block selfPtr .full otr ∗ ptsTo ptPtr dqPt ptext ∗ addrOwn ∗
        CoinsState pl dqTape nextPtr tape ∗ (AesHwStorageInv pl ∗ SpqrOnceStorageInv pl) ∗
        m.Heap physAvail slotsAvail ∗ abortPre
      post := fun _ _ => ⌜False⌝ }
  let entryPreFn : List (BitVec 64) → SepProp
    | [x0, x1, x2, x3, x4, x5] => entryAbi.pre { (default : MachineRegs) with x0, x1, x2, x3, x4, x5 }
    | _ => ⌜False⌝
  have hOk : AbiCallOk onExit (pl.atomAddr otrEncryptCoinsAtom.id) ctx entryAbi := by
    refine otrEncryptCoins_abiCallOk_of_wp (extFn := extFn)
      (stackOf := otrEncryptStackOf B m sendStackNeed)
      (maxCallee := otrEncryptMaxCallee B m sendStackNeed) hpl hctx
      (otrEncryptStackOf_le B m sendStackNeed) (fun _ => rfl) (fun _ => rfl) hExt
      (by dsimp only [entryAbi, otrEncryptStackNeed, otrEncryptMaxCallee]; exact Nat.le_refl _)
      entryPreFn (fun _ => ⌜False⌝)
      (fun rb0 => by dsimp only [entryAbi, entryPreFn]; exact Entails.rfl)
      (fun _ _ => Entails.rfl) ?_
    intro x0 x1 x2 x3 x4 x5 ab hLay
    have hAb16 := frameLayout_ab0_mod16 hLay
    dsimp only [entryPreFn, entryAbi]
    prog_alloca_split (ab 0) into [80, 8, 144, 72, 240]
    ipm enter as [[pure hPre, hSret, hOtr, hPt, hAddr, hCoins, [hAesHw, hSpqrOnce], hHeap, hAbort],
      [pure hAbBnd, [hA0, hA80, hA88, hA232, hA304], drop]]
    rcases hPre with ⟨hx0', hx1', hx2', hx3', hx4', hx5'⟩
    subst x0 x1 x2 x3 x4 x5
    ipm exit
    sep_rw [show OutgoingTripleRatchetOwn m.Block selfPtr .full otr ⊢
        ∃ₛ pad : List (BitVec 8), ⌜selfPtr.toNat + 200 ≤ 2 ^ 64 ∧ pad.length = 7⌝ ∗
          RustVecU8Own m.Block selfPtr .full otr.pqrState ∗
          KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
          IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗
          IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
          ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗
          ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter ∗
          ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion ∗
          ptsTo (selfPtr + 0xc1#64) .full pad from Entails.rfl]
    ipm enter as [[exists pad, [pure _, hPqr, hKp, hLik, hRik, hCk, hPrevCtr, hVer, hPad]], hRest]
    ipm exit
    have hCall0 : (extFn ab).calls 0 1 (mkV4GprSpec 1 2 0
        (abiGprPre (spqrSendCoinsSpec pl F K m.Heap m.Block (ab 0 + 232#64) selfPtr nextPtr .full dqTape
          otr.pqrState tape physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed allowMlKem))
        (fun _ _ => (spqrSendCoinsSpec pl F K m.Heap m.Block (ab 0 + 232#64) selfPtr nextPtr .full dqTape
          otr.pqrState tape physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed allowMlKem).post default default)) :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 232#64, rfl⟩)))))
    have hCall1 : ∀ pa sa, (extFn ab).calls 1 2 (mkV4SretSpec 2 1
        (abiSretPre (chainKeyMessageKeysCallSpec F m.Heap m.Block (selfPtr + 0x98#64) (ab 0 + 232#64)
          .full otr.senderChainKey pa sa B.ckMessageKeysStack))
        (fun _ _ => (chainKeyMessageKeysCallSpec F m.Heap m.Block (selfPtr + 0x98#64) (ab 0 + 232#64)
          .full otr.senderChainKey pa sa B.ckMessageKeysStack).post default default)) := fun pa sa =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, (pa, sa), rfl⟩))))
    have hCall2 : ∀ pqrKey pa sa, (extFn ab).calls 2 3 (mkV4SretSpec 3 2
        (abiSretPre (messageKeyGenGenerateKeysCallSpec F m.Heap m.Block (ab 0 + 232#64) (ab 0 + 496#64)
          (ab 0 + 88#64) (otr.senderChainKey.messageKeys F) pqrKey pa sa B.mkgGenerateKeysStack mkgGen))
        (fun _ _ => (messageKeyGenGenerateKeysCallSpec F m.Heap m.Block (ab 0 + 232#64) (ab 0 + 496#64)
          (ab 0 + 88#64) (otr.senderChainKey.messageKeys F) pqrKey pa sa B.mkgGenerateKeysStack mkgGen).post default default)) :=
      fun pqrKey pa sa => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, (pqrKey, pa, sa), rfl⟩)))
    have hCall3 : ∀ keyBs ivBs pa sa, (extFn ab).calls 3 4 (mkV4SretSpec 4 6
        (abiSretPre (aes256CbcEncryptSpec pl m.Heap m.Block (ab 0 + 176#64) ptPtr (ab 0 + 88#64)
          (ab 0 + 152#64) dqPt .full .full ptext keyBs ivBs MAX_MALLOC_REQ pa sa m.mallocStackNeed B.aesInitStack))
        (fun _ _ => (aes256CbcEncryptSpec pl m.Heap m.Block (ab 0 + 176#64) ptPtr (ab 0 + 88#64)
          (ab 0 + 152#64) dqPt .full .full ptext keyBs ivBs MAX_MALLOC_REQ pa sa m.mallocStackNeed B.aesInitStack).post default default)) :=
      fun keyBs ivBs pa sa => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, (keyBs, ivBs, pa, sa), rfl⟩))
    have hCall4 : ∀ macKey ct pqMsg ctPtr pqMsgPtr pa sa, (extFn ab).calls 4 5
        (V4CallSpec.ofCallSpecSretWithSp 5 8 (ab 0)
          (smNewCallSpec (m := m) (F := F) (B := B) (smBuild := smBuild)
            localAddrOptPtr remoteAddrPtr selfPtr otr addrOwn serializedAddrs ab
            (macKey, ct, pqMsg, ctPtr, pqMsgPtr, pa, sa))) :=
      fun macKey ct pqMsg ctPtr pqMsgPtr pa sa =>
        Or.inr (Or.inl ⟨rfl, rfl, (macKey, ct, pqMsg, ctPtr, pqMsgPtr, pa, sa), rfl⟩)
    have hCall5 : ∀ pa sa, (extFn ab).calls 5 2 (mkV4SretSpec 2 1
        (abiSretPre (chainKeyNextChainKeyPanicSpec m.Heap (selfPtr + 0x98#64) (ab 0 + 232#64)
          .full otr.senderChainKey abortPre pa sa B.ckNextChainKeyStack))
        (fun _ _ => ⌜False⌝)) :=
      fun pa sa => Or.inl ⟨rfl, rfl, (pa, sa), rfl⟩
    simp only [otrEncryptPhysNeed, otrEncryptSlotsNeed, Nat.max_def] at hpa hsa
    have hpaOk : sendPhysNeed + (mallocPhysCost 32 + mallocPhysCost ((ptext.length / 16 + 1) * 16) +
        maxOverSpqrMsgLen (B.signalMsgNewPhys ((ptext.length / 16 + 1) * 16))) ≤ physAvail := by
      split at hpa <;> omega
    have hsaOk : sendSlotsNeed + (mallocSlotsCost 32 + mallocSlotsCost ((ptext.length / 16 + 1) * 16) +
        maxOverSpqrMsgLen (B.signalMsgNewSlots ((ptext.length / 16 + 1) * 16))) ≤ slotsAvail := by
      split at hsa <;> omega
    prog_enter; prog_steps_block
    apply ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 (xs := [ab 0 + 232#64, selfPtr])
      rfl hCall0 (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) rfl
    · dsimp only [abiGprPre, spqrSendCoinsSpec]
      apply pull_pure_frame ⟨rfl, rfl, add_off_mod8 hAbBnd hAb16 232, add_off_toNat_le hAbBnd 232 0x48,
        hself_al, by omega, hpqr_len, htight, hterm, sendPanicsPureB_of_sendPanicsB hnp, hmlkem,
        by omega, by omega⟩
      sep_cancel; exact Entails.rfl
    · dsimp only [spqrSendCoinsSpec]
      ipm enter as [[exists pa1, exists sa1, [pure hpa1, hSendRes, hPqr, hCoins, hSpqrOnce, hHeap1]], hRest]
      rcases hpa1 with ⟨hpa1, hsa1⟩
      ipm exit
      rcases spqrSend_dichotomy hnp with ⟨_, _, hnone⟩ | ⟨s, pqrKey, hok, _, hskey, _, hmsg_len⟩
      · simp [hnone] at hsome
      · rw [hok]; dsimp only [SendResultOwn, SpqrSendDefs.SpqrByteVecOwn, SpqrSendDefs.SpqrOptByteVecOwn]
        ipm enter as [drop, [[[[[pure _, hStVec, hMsgVec, hKeyOpt], hPqr], hCoins], hSpqrOnce], hHeap1], hRest]
        ipm exit
        sep_rw [show RustVecU8Own m.Block (ab 0 + 232#64) .full s.state ⊢
            ∃ₛ stCap : Nat, ∃ₛ stPtr : BitVec 64,
              ⌜(ab 0 + 232#64).toNat + 24 ≤ 2 ^ 64 ∧ s.state.length ≤ stCap ∧ stCap < 2 ^ 63 ∧
                stPtr ≠ 0#64 ∧ stPtr.toNat + stCap ≤ 2 ^ 64⌝ ∗
              ptsToU64 (ab 0 + 232#64) .full (BitVec.ofNat 64 stCap) ∗
              ptsToU64 (ab 0 + 232#64 + 8#64) .full stPtr ∗
              ptsToU64 (ab 0 + 232#64 + 16#64) .full (BitVec.ofNat 64 s.state.length) ∗
              (if stCap = 0 then emp
               else ptsTo stPtr .full s.state ∗
                 ptsToUninit (stPtr + BitVec.ofNat 64 s.state.length) (stCap - s.state.length) ∗
                 m.Block stPtr stCap) from by
          unfold RustVecU8Own; simp only [↓reduceIte]; exact Entails.rfl]
        ipm enter as [[exists stCap, exists stPtr, [pure hStHdr, hStCap, hStPtr, hStLen, hStBack]], hRest]
        rcases hStHdr with ⟨_, _, hstLt63, _, _⟩
        ipm exit
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        prog_steps_block
        have hStNeNiche : (BitVec.ofNat 64 stCap + 1#64 == 0#64) = false := cmn1_ne_zero_of_lt_pow63 hstLt63
        prog_branch_false
        have hSmPhysMax := le_maxOverSpqrMsgLen (B.signalMsgNewPhys ((ptext.length / 16 + 1) * 16)) hmsg_len
        have hSmSlotsMax := le_maxOverSpqrMsgLen (B.signalMsgNewSlots ((ptext.length / 16 + 1) * 16)) hmsg_len
        refine Entails.trans ?_ (otrEncrypt_ok_blk1_wp (m := m) (F := F) (B := B) (mkgGen := mkgGen)
          (ext := extFn ab) (ab := ab) (sretPtr := sretPtr) (selfPtr := selfPtr) (ptPtr := ptPtr)
          (localAddrOptPtr := localAddrOptPtr) (remoteAddrPtr := remoteAddrPtr) (stPtr := stPtr)
          (dqPt := dqPt) (otr := otr) (ptext := ptext) (s := s) (pqrKey := pqrKey)
          (stCap := stCap) (pa1 := pa1) (sa1 := sa1)
          (R_frame := KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
            IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗
            IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
            ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter ∗
            ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion ∗
            addrOwn ∗ abortPre)
          hAbBnd hAb16 hpt_bnd hpt_len hskey (by omega) (by omega)
          hCall1 (hCall2 pqrKey) hCall3 ?_)
        · sep_cancel
        · dsimp only
          intro outPtr msgPtr msgCap pa3 sa3 _houtNe houtBnd _hmsgNe hmsgLe _hmsgLt63 hmsgBnd hpa3 hsa3
          refine Entails.trans ?_ (otrEncrypt_ok_blk2_wp (m := m) (F := F) (B := B) (smBuild := smBuild)
            (mkgGen := mkgGen) (ext := extFn ab) (ab := ab) (sretPtr := sretPtr) (selfPtr := selfPtr)
            (localAddrOptPtr := localAddrOptPtr) (remoteAddrPtr := remoteAddrPtr)
            (outPtr := outPtr) (msgPtr := msgPtr) (otr := otr) (ptext := ptext)
            (addrOwn := addrOwn) (serializedAddrs := serializedAddrs) (s := s) (pqrKey := pqrKey)
            (msgCap := msgCap) (pa3 := pa3) (sa3 := sa3)
            (R_frame := abortPre)
            hAbBnd hAb16 hself_bnd hpt_len hmsg_len houtBnd hmsgLe hmsgBnd (by omega) (by omega)
            hCall4 ?_)
          · sep_cancel
          · dsimp only
            intro smCap pa4 sa4 c0 c1 c2 c3 c4 c5 c6 _hsmLt63 hc0 hc1 hc2 hc3 hc4 hc5 hc6 _hpa4 _hsa4
            have hS352 : ptsToUninit (ab 0 + 352#64) 192 =
                (ptsToUninit (ab 0 + 352#64) 32 ∗ ptsToUninit (ab 0 + 384#64) 16 ∗
                 ptsToUninit (ab 0 + 400#64) 16 ∗ ptsToUninit (ab 0 + 416#64) 16 ∗
                 ptsToUninit (ab 0 + 432#64) 16 ∗ ptsToUninit (ab 0 + 448#64) 16 ∗
                 ptsToUninit (ab 0 + 464#64) 16 ∗ ptsToUninit (ab 0 + 480#64) 16 ∗
                 ptsToUninit (ab 0 + 496#64) 48) := by
              rw [split_uninit_at (ab 0) 352 32 160, split_uninit_at (ab 0) 384 16 144,
                  split_uninit_at (ab 0) 400 16 128, split_uninit_at (ab 0) 416 16 112,
                  split_uninit_at (ab 0) 432 16 96, split_uninit_at (ab 0) 448 16 80,
                  split_uninit_at (ab 0) 464 16 64, split_uninit_at (ab 0) 480 16 48]
            rw [hS352]
            prog_enter; prog_steps_block
            have hReclaim36 :
                (ptsToU64 (ab 0 + 232#64) .full (BitVec.ofNat 64 smCap) ∗
                 ptsTo (ab 0 + 240#64) .full c0 ∗ ptsTo (ab 0 + 256#64) .full c1) ⊢
                |==> (ptsToUninit (ab 0 + 232#64) 36 ∗ ptsToUninit (ab 0 + 268#64) 4) := by
              have h1 := ptsTo_uninit_of_full (ab 0 + 232#64) (leBytes64 (BitVec.ofNat 64 smCap))
              have h2 := ptsTo_uninit_of_full (ab 0 + 240#64) c0
              have h3 := ptsTo_uninit_of_full (ab 0 + 256#64) c1
              rw [show (leBytes64 (BitVec.ofNat 64 smCap)).length = 8 by simp] at h1
              rw [hc0] at h2; rw [hc1] at h3
              change (ptsTo (ab 0 + 232#64) .full _ ∗ ptsTo (ab 0 + 240#64) .full _ ∗ ptsTo (ab 0 + 256#64) .full _) ⊢ _
              sep_rw [h1, h2, h3]
              refine Entails.trans ?_ (AtomSep.bupd_intro _)
              have hM : (ptsToUninit (ab 0 + 232#64) 36 ∗ ptsToUninit (ab 0 + 268#64) 4) =
                  (ptsToUninit (ab 0 + 232#64) 8 ∗ ptsToUninit (ab 0 + 240#64) 16 ∗ ptsToUninit (ab 0 + 256#64) 16) := by
                rw [← split_uninit_at (ab 0) 232 36 4, split_uninit_at (ab 0) 232 8 32, split_uninit_at (ab 0) 240 16 16]
              rw [hM]; sep_cancel
            apply ProofLib.Arm64.V5.wpProgOps_call_ext_sret_bupd
              (xs := [selfPtr + 0x98#64]) (sretPtr := ab 0 + 232#64)
              rfl (hCall5 pa4 sa4) (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) rfl
            · dsimp only [abiSretPre, chainKeyNextChainKeyPanicSpec]
              sep_rw [hReclaim36]
              refine Entails.trans ?_ (AtomSep.bupd_intro _)
              apply pull_pure_frame ⟨rfl, rfl, hidx_max, add_off_toNat_le hAbBnd 232 36⟩
              sep_cancel; exact Entails.rfl
            · exact pure_sepConj_elim_left False.elim
  have hReach := (AbiCallOk.def_iff.mp hOk) rb cap hsp hcap
  refine Reaches.mono_post (fun _ => ?_) (Reaches.mono_pre ?_ hReach)
  · ipm enter as [pure _, [exists rb', [pure _, _, _, pure hF]]]; exact hF.elim
  · dsimp only [entryAbi]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨hx0, hx1, hx2, hx3, hx4, hx5⟩ Entails.rfl))))
    sep_cancel

end LibsignalBinary.Proofs.Cli.SpqrSendEncrypt
