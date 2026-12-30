/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2e -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b
import ProofLib.Core.V5
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `message_decrypt_prekey` Stage A Part 2f (`Cli.HandshakeDecryptPrekeyFront2f`)

ProofLib V5 proof of:
- `RecipientParameters` staging (`b193 -> b194`)
- `IdentityKey::is_same_account` + `initialize_bob_session` (including `SampleNttExcuseCtx`
  discharge) + `b195` (`Ok -> b120`) / `b223` (`Err -> retPost []`)
- Composed `mdp_ppi_id_kp_and_bob_b97` (`b97 -> b120 / retPost []`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2f

open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64 (
  FsTree leBytes32 leBytes64 leBytes128 word32OfBytesLE word64OfBytesLE word128OfBytesLE
)
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk StackBelow Reaches
  emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fsTreeOwn
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left pers_dup ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (AllocaId Val wpOps)
open ProofLib.Arm64.V4 (arm64V4Arch)
open ProofLib.Core.V5 (MidProg progArch)
open ProofLib.Arm64.V5 (aapcs64GprVals)
open GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp (
  cliHsMsgDecryptPrekey_l1 cliHsMsgDecryptPrekey_hints
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey IdentityKey KeyPair SignalProtocolError)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word SignalProtocolErrorAnyOwn RustBoxSliceOwn
  PublicKeyAt PrivateKeyAt IdentityKeyAt IdentityKeyPairAt KeyPairAt KemKeyPairOwn
  ProtoSessionData SessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  SampleNttExcuseCtx SampleNttStuckPost reaches_of_sampleNttStuck
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliAddressOwn OptKeyPairAt PreKeySignalMessageOwn RecipientParamsOwn
  PollReadyVecResultOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  getIdentityKeyPairFutVtAtom getLocalRegistrationIdFutVtAtom
  cliAddressOwn_to_protocolAddressOwn protocolAddressOwn_to_cliAddressOwn
  DirValidRead idKeyPairFileBytes evalGetIdentityKeyPair BoxedFuture16SelfOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  initializeBobSessionSym SessionStructureResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool identityKeyIsSameAccountSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (initializeBobSessionSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  reloc_keyPair relocHead_speAny relocHead_sessionStructure split_ptsTo_word64
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpEnv MdpHab MdpArgs MdpArgsValid
  mdpSymAddr mdpMcs mdpEnvCtx mdpWpBlock mdpWpOps
  mdpCheckCalleeGpr mdpCheckCalleeSret mdpCheckIndGpr mdpCheckIndSret
  mdpRegsOfGprs mdpRegsOfSret
  mdp_wp_abi_0 mdp_wp_abi_1 mdp_wp_abi_2 mdp_wp_abi_sret
  mdp_wp_ind_0 mdp_wp_ind_1 mdp_wp_ind_2 mdp_wp_ind_sret
  mdp_envs_rhs mdp_wpBlock_elimBupd_of_pures_load instMdpElimUninitWpOpsLoad sepImp_mp_swap
  ab0_bound ab0_mod8 u_split u_split_ab u_reclaim8 forget_ptsTo_len
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (MdpArgsBlock)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b (u_reclaim4 u_reclaim16)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c (mdp_materialize_post)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  HeldCtx MdpPpiEnv u_reclaim1 split_tail40_words5
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b (
  spe_err_to_any split_4_to_3_1 split_4_to_1_3 join_3_4_to_7
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2e (
  split_ptsTo32_dq split_ptsTo65_qwords4_u8 reloc_kemKeyPair reloc_optKeyPair
  pksm_lens_bob forget_recipientParams_keep_kem pack_recipientParams
  mdp_bob_err_b223 mdp_bob_ok_b195 mdp_id_kp_poll_b97
)

/-! ## 1. Local V5 Helpers & `initialize_bob_session` Stuck-Case `AbiCallOk` Wrapper -/

local instance instMdpElimBupdWpOpsStore {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {w : ProofLib.V4.MemW} {addrVar valVar : ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List ProofLib.V4.Val} {k : List ProofLib.V4.Val → SepProp} :
    AtomSep.IPM.ElimBupd
      (ProofLib.V4.wpOps
        (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased ProofLib.Core.V5.MidProg.empty
          (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.store w addrVar valVar :: rest) env k) :=
  ProofLib.Arm64.V5.instElimBupdArm64WpOpsStore ProofLib.Core.V5.MidProg.empty
    (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } ab (fun o _ => onExit o)
    w addrVar valVar rest env k

private theorem uninit_merge_0 (p : BitVec 64) (m n k : Nat)
    (h : m + n = k := by decide) (hbnd : k ≤ 2 ^ 64 := by decide) :
    (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) = ptsToUninit p k := by
  have h0 := uninit_merge_off p 0 m n m k (by omega) h (by omega)
  simpa using h0

private theorem leBytes128_pair32_eq (p : BitVec 64) {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
     ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0)) =
    ptsTo p .full bs :=
  (split_ptsTo32_dq p .full hlen).symm

private def initializeBobSessionStuckSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bobPreDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey → List (BitVec 8) → Option KeyPair → Bool)
    (sretPtr pPtr ctBoxPtr rKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (oIk : IdentityKey) (oSk : PrivateKey) (oSpk : KeyPair) (tIk : IdentityKey) (tEk : PublicKey)
    (kPub kSec ctBs : List (BitVec 8)) (oOpk : Option KeyPair) (selfS : Bool) (rKp : KeyPair)
    (pa sa physNeed slotsNeed stackNeed : Nat) : AbiSpec :=
  { stackNeed := stackNeed
    pre := fun rb =>
      ⌜rb.x8 = sretPtr ∧ rb.x0 = pPtr ∧ rb.x1 = rKpPtr ∧
       sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
       bobPreDecapsOk oIk oSk oSpk tIk tEk ctBs oOpk = true ∧
       ¬ Kyber1024DecapsTerminates kSec ∧
       physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
      ptsToUninit sretPtr 344 ∗
      RecipientParamsOwn block pPtr ctBoxPtr dqP oIk oSk oSpk tIk tEk kPub kSec oOpk selfS ∗
      RustBoxSliceOwn block ctBoxPtr dqCt ctBs ∗
      KeyPairAt rKpPtr dqRkp rKp ∗
      heap pa sa
    post := fun _ _ => ⌜False⌝ }

private theorem initialize_bob_session_stuck_abi {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortP : SepProp}
    (hp : CliExtProtocol onExit pl ctx m F K pops abortP) (hexc : pops.allowSampleNttExcuse)
    (sretPtr pPtr ctBoxPtr rKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (oIk : IdentityKey) (oSk : PrivateKey) (oSpk : KeyPair) (tIk : IdentityKey) (tEk : PublicKey)
    (kPub kSec ctBs : List (BitVec 8)) (oOpk : Option KeyPair) (selfS : Bool) (rKp : KeyPair)
    (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr initializeBobSessionSym) ctx
      (initializeBobSessionStuckSpec m.Heap m.Block pops.bobPreDecapsOk
        sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS rKp
        pa sa pops.callPhys pops.callSlots pops.callStack) := by
  intro rb cap hsp hcap
  dsimp only [initializeBobSessionStuckSpec] at hcap ⊢
  refine Reaches.mono_pre (by
    rw [pers_dup ctx]
    have h1 := hp.excuseCtx hexc
    exact Entails.trans (by sep_perm) (sepConj_mono_left _ h1) :
    ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ _ ⊢
      SampleNttExcuseCtx onExit pl ∗ (⌜rb.x8 = sretPtr ∧ rb.x0 = pPtr ∧ rb.x1 = rKpPtr ∧
        sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
        pops.bobPreDecapsOk oIk oSk oSpk tIk tEk ctBs oOpk = true ∧
        ¬ Kyber1024DecapsTerminates kSec ∧
        pops.callPhys ≤ pa ∧ pops.callSlots ≤ sa⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 344 ∗
          RecipientParamsOwn m.Block pPtr ctBoxPtr dqP oIk oSk oSpk tIk tEk kPub kSec oOpk selfS ∗
          RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗ KeyPairAt rKpPtr dqRkp rKp ∗ m.Heap pa sa))) ?_
  refine Reaches.mono_pre (by sep_perm) ?_
  apply Reaches.assert_pure (φ := rb.x8 = sretPtr ∧ rb.x0 = pPtr ∧ rb.x1 = rKpPtr ∧
    sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
    pops.bobPreDecapsOk oIk oSk oSpk tIk tEk ctBs oOpk = true ∧
    ¬ Kyber1024DecapsTerminates kSec ∧ pops.callPhys ≤ pa ∧ pops.callSlots ≤ sa)
    (by sep_frame)
  rintro ⟨hx8, hx0, hx1, hal, h344, hpre, hnt, hpa, hsa⟩
  have hcall := hp.initialize_bob_session_stuck hexc rb sretPtr pPtr ctBoxPtr rKpPtr
    dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS rKp pa sa cap
    hsp hcap hx8 hx0 hx1 hal h344 hpre hnt hpa hsa
  refine Reaches.mono_pre (by sep_cancel)
    (Reaches.bind (Reaches.frame (SampleNttExcuseCtx onExit pl) hcall) fun pc' =>
      reaches_of_sampleNttStuck (pl := pl) (R := emp) (by rw [sepConj_emp]; sep_perm))

private theorem neg1_add1_ne_zero {w : BitVec 64} (hne : w ≠ vecNoneNicheWord) :
    (w + 1#64 == 0#64) = false := by
  rw [beq_eq_false_iff_ne]; intro h; apply hne
  have : w = -1#64 := by bv_omega
  exact this

/-! ## 2. `b193 -> b194 -> b195 / b223`: `RecipientParameters` Staging, `is_same_account`, & `initialize_bob_session` -/

set_option maxHeartbeats 800000 in
/-- Steps `b193 -> b194` in isolation over only the memory slots touched by `b193`. -/
private theorem mdp_b193_to_b194 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (_E : MdpEnv ctx m F K pops sops abortP)
    {ab : AllocaId → BitVec 64} (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) (dqCt : Dfrac) (pm : PreKeySignalMessage)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (kemBs opkBs : List (BitVec 8))
    (a0 a1 a2 a3 a4 a5 a6 a63 : BitVec 8) (skHead7 : List (BitVec 8))
    (wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55 : BitVec 64)
    (hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64)
    (hlKem : kemBs.length = 32) (hlOpk : opkBs.length = 65)
    (hfold_ik : (ptsTo (a.futPtr + 0x798#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 7#64) .full wMid0 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 15#64) .full wMid1 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 23#64) .full wMid2 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 31#64) .full wMid3) ⊢
      ptsTo (a.futPtr + 0x798#64) .full ourIk.publicKey.bytes.toList ∗
      ptsTo ((a.futPtr + 0x798#64) + 32#64) .full skHead7)
    (hfold_sk : (ptsTo ((a.futPtr + 0x798#64) + 32#64) .full skHead7 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 39#64) .full wMid4 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 47#64) .full wMid5 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 55#64) .full w55 ∗
      ptsToU8 ((a.futPtr + 0x798#64) + 63#64) .full a63) ⊢
      ptsTo ((a.futPtr + 0x798#64) + 32#64) .full ourIdSk.bytes.toList) :
    (ptsToU64 (a.futPtr + 0x468#64) .full a.ctPtr ∗
     ptsToU64 (a.futPtr + 0x470#64) .full a.remoteAddrPtr ∗
     ptsToU64 (a.futPtr + 0x478#64) .full a.localAddrPtr ∗
     ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗
     KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
     ptsTo (a.futPtr + 0x3d8#64) .full kemBs ∗
     ptsTo (a.futPtr + 0x4b0#64) .full opkBs ∗
     ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗
     ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗
     PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
     IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
     ptsToU64 (ab 0 + 0x70#64) .full wMid0 ∗
     ptsToU64 (ab 0 + 0x88#64) .full wMid2 ∗
     ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
     ptsToU64 (ab 0 + 0xb0#64) .full wMid5 ∗
     ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
     ptsToU64 (ab 0 + 0xd0#64) .full wMid3 ∗
     ptsTo (ab 0 + 0x3d8#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
     ptsToUninit (ab 0 + 0x3f0#64) 65 ∗
     ptsToUninit (ab 0 + 0x570#64) 32 ∗
     ptsToUninit (ab 0 + 0x6b0#64) 32 ∗
     ptsToUninit (ab 0 + 0x7f0#64) 32 ∗
     ptsToUninit (ab 0 + 0x940#64) 64 ∗
     ptsToUninit (ab 0 + 0xaa0#64) 64 ∗
     ptsToU64 (ab 0 + 0xc00#64) .full w55 ∗
     ptsToU8 (ab 0 + 0xc08#64) .full a63 ∗
     ((ptsToU64 (a.futPtr + 0x468#64) .full a.ctPtr ∗
       ptsToU64 (a.futPtr + 0x470#64) .full a.remoteAddrPtr ∗
       ptsToU64 (a.futPtr + 0x478#64) .full a.localAddrPtr ∗
       ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗
       KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
       ptsTo (a.futPtr + 0x3d8#64) .full kemBs ∗
       ptsTo (a.futPtr + 0x4b0#64) .full opkBs ∗
       ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
       IdentityKeyAt (a.futPtr + 0x798#64) .full ourIk ∗
       ptsTo (a.futPtr + 0x7b8#64) .full ourIdSk.bytes.toList ∗
       PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
       IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
       ptsToU64 (ab 0 + 0x70#64) .full wMid0 ∗
       ptsToU64 (ab 0 + 0x88#64) .full wMid2 ∗
       ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
       ptsToU64 (ab 0 + 0xb0#64) .full wMid5 ∗
       ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
       ptsToU64 (ab 0 + 0xd0#64) .full wMid3 ∗
       ptsTo (ab 0 + 0x3d8#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
       ptsToU128 (ab 0 + 0x3f0#64) .full (word128OfBytesLE opkBs 0) ∗
       ptsToU128 (ab 0 + 0x400#64) .full (word128OfBytesLE (opkBs.drop 16) 0) ∗
       ptsToU128 (ab 0 + 0x410#64) .full (word128OfBytesLE (opkBs.drop 32) 0) ∗
       ptsToU128 (ab 0 + 0x420#64) .full (word128OfBytesLE (opkBs.drop 48) 0) ∗
       ptsToU8 (ab 0 + 0x430#64) .full (opkBs.getD 64 0#8) ∗
       ptsToU128 (ab 0 + 0x570#64) .full (word128OfBytesLE kemBs 0) ∗
       ptsToU128 (ab 0 + 0x580#64) .full (word128OfBytesLE (kemBs.drop 16) 0) ∗
       ptsToU128 (ab 0 + 0x6b0#64) .full (word128OfBytesLE pm.identityKey.publicKey.bytes.toList 0) ∗
       ptsToU128 (ab 0 + 0x6c0#64) .full (word128OfBytesLE (pm.identityKey.publicKey.bytes.toList.drop 16) 0) ∗
       ptsToU128 (ab 0 + 0x7f0#64) .full (word128OfBytesLE pm.baseKey.bytes.toList 0) ∗
       ptsToU128 (ab 0 + 0x800#64) .full (word128OfBytesLE (pm.baseKey.bytes.toList.drop 16) 0) ∗
       ptsToU128 (ab 0 + 0x940#64) .full (word128OfBytesLE ourIk.publicKey.bytes.toList 0) ∗
       ptsToU128 (ab 0 + 0x950#64) .full (word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0) ∗
       ptsToU128 (ab 0 + 0x960#64) .full (word128OfBytesLE ourIdSk.bytes.toList 0) ∗
       ptsToU128 (ab 0 + 0x970#64) .full (word128OfBytesLE (ourIdSk.bytes.toList.drop 16) 0) ∗
       ptsToU128 (ab 0 + 0xaa0#64) .full (word128OfBytesLE ourSpkKp.publicKey.bytes.toList 0) ∗
       ptsToU128 (ab 0 + 0xab0#64) .full (word128OfBytesLE (ourSpkKp.publicKey.bytes.toList.drop 16) 0) ∗
       ptsToU128 (ab 0 + 0xac0#64) .full (word128OfBytesLE ourSpkKp.privateKey.bytes.toList 0) ∗
       ptsToU128 (ab 0 + 0xad0#64) .full (word128OfBytesLE (ourSpkKp.privateKey.bytes.toList.drop 16) 0) ∗
       ptsToU64 (ab 0 + 0xc00#64) .full w55 ∗
       ptsToU8 (ab 0 + 0xc08#64) .full a63) -∗
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 194
        [.int .w64 (a.futPtr + 0x798#64), .int .w64 a.localAddrPtr, .int .w64 (a.ctPtr + 0xc8#64),
         .int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64), .int .w64 a.cxPtr,
         .int .w64 (ab 0 + 3216#64), .int .w64 (a.futPtr + 0x398#64),
         .int .w64 (a.ctPtr + 0x90#64), .int .w64 (ab 0 + 0xaa0#64),
         .int .w64 (ab 0 + 0x940#64), .int .w64 a.remoteAddrPtr])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 193
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 wMid4, .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
       .int .w64 (a.futPtr + 0x2c8#64), .int .w64 wMid1] := by
  ipm enter as [he13, he14, he15, hf488, hspk, hkem_bs, hopk_bs, hf4f1, uf798_40,
                hbk, htik, hs70, hs88, hs90, hsb0, hsc8, hsd0, h3d8_7,
                hu3f0_65, hu570_32, hu6b0_32, hu7f0_32, hu940_64, huaa0_64, hsc00, hsc08, hk]
  ipm have [pure _hspk_b, [pure _hspk_pb, hspk_pk], [pure _hspk_sb, hspk_sk]] consuming [hspk] by
    (show KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ⊢ _ from by
      unfold KeyPairAt PublicKeyAt PrivateKeyAt; exact Entails.rfl)
  ipm have [pure hbk_b, hbk_bs] consuming [hbk] by
    (show PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ⊢ _ from by
      unfold PublicKeyAt; exact Entails.rfl)
  ipm have [pure htik_b, htik_bs] consuming [htik] by
    (show IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ⊢ _ from by
      unfold IdentityKeyAt PublicKeyAt; exact Entails.rfl)
  have hspk_pk_sp := split_ptsTo32_dq (a.futPtr + 0x398#64) .full ourSpkKp.publicKey.bytes.2
  have hspk_sk_sp := split_ptsTo32_dq ((a.futPtr + 0x398#64) + 32#64) .full ourSpkKp.privateKey.bytes.2
  have hkem_sp := split_ptsTo32_dq (a.futPtr + 0x3d8#64) .full hlKem
  have hopk_sp := split_ptsTo65_qwords4_u8 (a.futPtr + 0x4b0#64) hlOpk
  have hbk_sp := split_ptsTo32_dq (a.ctPtr + 0xa8#64) dqCt pm.baseKey.bytes.2
  have htik_sp := split_ptsTo32_dq (a.ctPtr + 0xc8#64) dqCt pm.identityKey.publicKey.bytes.2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hspk_pk_sp hspk_sk_sp hkem_sp hopk_sp hbk_sp htik_sp hfold_ik hfold_sk
  ipm have [hspk_pk0, hspk_pk1] consuming [hspk_pk] by Entails.of_eq hspk_pk_sp
  ipm have hspk_sk consuming [hspk_sk] by
    Entails.of_eq (congrArg (fun p => ptsTo p .full ourSpkKp.privateKey.bytes.toList)
      (by bv_omega : a.futPtr + 0x398#64 + 32#64 = a.futPtr + 0x3b8#64))
  ipm have [hspk_sk0, hspk_sk1] consuming [hspk_sk] by Entails.of_eq hspk_sk_sp
  ipm have [hkem0, hkem1] consuming [hkem_bs] by Entails.of_eq hkem_sp
  ipm have [hopk0, hopk1, hopk2, hopk3, hopk4] consuming [hopk_bs] by Entails.of_eq hopk_sp
  ipm have [hbk0, hbk1] consuming [hbk_bs] by Entails.of_eq hbk_sp
  ipm have [htik0, htik1] consuming [htik_bs] by Entails.of_eq htik_sp
  have h3d8_sp : ptsTo (ab 0 + 0x3d8#64) .full [a0, a1, a2, a3, a4, a5, a6] =
      (ptsToU32 (ab 0 + 0x3d8#64) .full (word32OfBytesLE [a0, a1, a2, a3] 0) ∗
       ptsTo (ab 0 + 0x3dc#64) .full [a4, a5, a6]) := by
    have h1 := ptsTo_append (addr := ab 0 + 0x3d8#64) (dq := .full) (bs1 := [a0, a1, a2, a3]) (bs2 := [a4, a5, a6]) (by simp)
    have h2 : ptsTo (ab 0 + 0x3d8#64) .full [a0, a1, a2, a3] = ptsToU32 (ab 0 + 0x3d8#64) .full (word32OfBytesLE [a0, a1, a2, a3] 0) := by
      dsimp only [ptsToU32]; rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp)]; rfl
    rw [show [a0, a1, a2, a3, a4, a5, a6] = [a0, a1, a2, a3] ++ [a4, a5, a6] from rfl, h1, h2,
        show BitVec.ofNat 64 ([a0, a1, a2, a3] : List (BitVec 8)).length = 4#64 from rfl,
        show (ab 0 + 0x3d8#64) + 4#64 = ab 0 + 0x3dc#64 by bv_omega]
  ipm have [h3d8_w, h3dc_3] consuming [h3d8_7] by Entails.of_eq h3d8_sp
  -- Split uf798_40 (64B) into 4 + 3 + 7*8 + 1
  ipm have [uf798_4, uf79c_r] consuming [uf798_40] by u_split_ab a.futPtr 0x798 4 60 0x79c
  ipm have [uf79c_3, uf79f_r] consuming [uf79c_r] by u_split_ab a.futPtr 0x79c 3 57 0x79f
  ipm have [uf79f_8, uf7a7_r] consuming [uf79f_r] by u_split_ab a.futPtr 0x79f 8 49 0x7a7
  ipm have [uf7a7_8, uf7af_r] consuming [uf7a7_r] by u_split_ab a.futPtr 0x7a7 8 41 0x7af
  ipm have [uf7af_8, uf7b7_r] consuming [uf7af_r] by u_split_ab a.futPtr 0x7af 8 33 0x7b7
  ipm have [uf7b7_8, uf7bf_r] consuming [uf7b7_r] by u_split_ab a.futPtr 0x7b7 8 25 0x7bf
  ipm have [uf7bf_8, uf7c7_r] consuming [uf7bf_r] by u_split_ab a.futPtr 0x7bf 8 17 0x7c7
  ipm have [uf7c7_8, uf7cf_r] consuming [uf7c7_r] by u_split_ab a.futPtr 0x7c7 8 9 0x7cf
  ipm have [uf7cf_8, uf7d7_1] consuming [uf7cf_r] by u_split_ab a.futPtr 0x7cf 8 1 0x7d7
  -- Split staging stack uninits
  ipm have [hu3f0_16, hu400_r] consuming [hu3f0_65] by u_split_ab (ab 0) 0x3f0 16 49 0x400
  ipm have [hu400_16, hu410_r] consuming [hu400_r] by u_split_ab (ab 0) 0x400 16 33 0x410
  ipm have [hu410_16, hu420_r] consuming [hu410_r] by u_split_ab (ab 0) 0x410 16 17 0x420
  ipm have [hu420_16, hu430_1] consuming [hu420_r] by u_split_ab (ab 0) 0x420 16 1 0x430
  ipm have [hu570_16, hu580_16] consuming [hu570_32] by u_split_ab (ab 0) 0x570 16 16 0x580
  ipm have [hu6b0_16, hu6c0_16] consuming [hu6b0_32] by u_split_ab (ab 0) 0x6b0 16 16 0x6c0
  ipm have [hu7f0_16, hu800_16] consuming [hu7f0_32] by u_split_ab (ab 0) 0x7f0 16 16 0x800
  ipm have [hu940_16, hu950_r] consuming [hu940_64] by u_split_ab (ab 0) 0x940 16 48 0x950
  ipm have [hu950_16, hu960_r] consuming [hu950_r] by u_split_ab (ab 0) 0x950 16 32 0x960
  ipm have [hu960_16, hu970_16] consuming [hu960_r] by u_split_ab (ab 0) 0x960 16 16 0x970
  ipm have [huaa0_16, huab0_r] consuming [huaa0_64] by u_split_ab (ab 0) 0xaa0 16 48 0xab0
  ipm have [huab0_16, huac0_r] consuming [huab0_r] by u_split_ab (ab 0) 0xab0 16 32 0xac0
  ipm have [huac0_16, huad0_16] consuming [huac0_r] by u_split_ab (ab 0) 0xac0 16 16 0xad0
  -- Phase 1
  v5_ipm_do (prog_enter; prog_steps)
  ipm have hf79f consuming [H] by (show _ ⊢ ptsToU64 (a.futPtr + 0x79f#64) .full wMid0 from Entails.rfl)
  ipm have hf798_w consuming [H1] by (show _ ⊢ ptsToU32 (a.futPtr + 0x798#64) .full (word32OfBytesLE [a0, a1, a2, a3] 0) from Entails.rfl)
  ipm have [hf798_3, hf79b_1] consuming [hf798_w] by Entails.of_eq (split_4_to_3_1 (a.futPtr + 0x798#64) a0 a1 a2 a3)
  ipm update uf79b_1 consuming [hf79b_1] by u_reclaim1 _ _
  ipm have uf79b_1 consuming [uf79b_1] by
    Entails.of_eq (congrArg (fun p => ptsToUninit p 1) (by bv_omega : (a.futPtr + 0x798#64) + 3#64 = a.futPtr + 0x79b#64))
  ipm have uf79b_4 consuming [uf79b_1, uf79c_3] by Entails.of_eq (uninit_merge_off a.futPtr 0x79b 1 3 0x79c 4)
  ipm have uf79b_4 consuming [uf79b_4] by
    Entails.of_eq (congrArg (fun p => ptsToUninit p 4) (by bv_omega : a.futPtr + 0x79b#64 = (a.futPtr + 0x798#64) + 3#64))
  ipm have [h3d8_3, h3db_1] consuming [h3d8_w] by Entails.of_eq (split_4_to_3_1 (ab 0 + 0x3d8#64) a0 a1 a2 a3)
  have h3db_eq : (ptsToU8 ((ab 0 + 0x3d8#64) + 3#64) .full a3 ∗ ptsTo (ab 0 + 0x3dc#64) .full [a4, a5, a6]) =
      ptsToU32 ((ab 0 + 0x380#64) + 0x5b#64) .full (word32OfBytesLE [a3, a4, a5, a6] 0) := by
    rw [show (ab 0 + 0x3d8#64) + 3#64 = ab 0 + 0x3db#64 by bv_omega,
        show (ab 0 + 0x380#64) + 0x5b#64 = ab 0 + 0x3db#64 by bv_omega,
        show ab 0 + 0x3dc#64 = (ab 0 + 0x3db#64) + 1#64 by bv_omega]
    exact (split_4_to_1_3 (ab 0 + 0x3db#64) a3 a4 a5 a6).symm
  ipm have h3db_w consuming [h3db_1, h3dc_3] by Entails.of_eq h3db_eq
  -- Phase 2
  v5_ipm_do prog_steps
  ipm have hf7bf consuming [H] by (show _ ⊢ ptsToU64 (a.futPtr + 0x7bf#64) .full wMid4 from Entails.rfl)
  ipm have hf7b7 consuming [H1] by (show _ ⊢ ptsToU64 (a.futPtr + 0x7b7#64) .full wMid3 from Entails.rfl)
  ipm have hf79b consuming [H11] by (show _ ⊢ ptsTo ((a.futPtr + 0x798#64) + 3#64) .full (leBytes32 (word32OfBytesLE [a3, a4, a5, a6] 0)) from Entails.rfl)
  ipm have hf7af consuming [H111] by (show _ ⊢ ptsToU64 (a.futPtr + 0x7af#64) .full wMid2 from Entails.rfl)
  ipm have hf7a7 consuming [H1111] by (show _ ⊢ ptsToU64 (a.futPtr + 0x7a7#64) .full wMid1 from Entails.rfl)
  ipm have hf798_7 consuming [hf798_3, hf79b] by Entails.of_eq (join_3_4_to_7 (a.futPtr + 0x798#64) a0 a1 a2 a3 a4 a5 a6)
  ipm have [hf_ourIk, hf_sk7] consuming [hf798_7, hf79f, hf7a7, hf7af, hf7b7] by hfold_ik
  have hik_sp := split_ptsTo32_dq (a.futPtr + 0x798#64) .full ourIk.publicKey.bytes.2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hik_sp
  ipm have [hf_ik0, hf_ik1] consuming [hf_ourIk] by Entails.of_eq hik_sp
  -- Phase 3
  v5_ipm_do prog_steps
  ipm have hs950 consuming [H] by (show _ ⊢ ptsToU128 (ab 0 + 0x950#64) .full (word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0) from Entails.rfl)
  ipm have hs940 consuming [H1] by (show _ ⊢ ptsToU128 (ab 0 + 0x940#64) .full (word128OfBytesLE ourIk.publicKey.bytes.toList 0) from Entails.rfl)
  ipm have hf7cf consuming [H11] by (show _ ⊢ ptsToU64 (a.futPtr + 0x7cf#64) .full w55 from Entails.rfl)
  ipm have hf7d7 consuming [H111] by (show _ ⊢ ptsToU8 (a.futPtr + 0x7d7#64) .full a63 from Entails.rfl)
  ipm have hf7c7 consuming [H1111] by (show _ ⊢ ptsToU64 (a.futPtr + 0x7c7#64) .full wMid5 from Entails.rfl)
  ipm have hf_ourSk consuming [hf_sk7, hf7bf, hf7c7, hf7cf, hf7d7] by hfold_sk
  have hsk_sp := split_ptsTo32_dq (a.futPtr + 0x7b8#64) .full ourIdSk.bytes.2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsk_sp
  ipm have [hf_sk0, hf_sk1] consuming [hf_ourSk] by Entails.of_eq hsk_sp
  -- Phase 4: reclaim hsc8 and hf4f1 and finish b193 -> b194!
  ipm update uc8_tmp consuming [hsc8] by u_reclaim8 _ _
  ipm update uf4f1_tmp consuming [hf4f1] by u_reclaim1 _ _
  v5_ipm_do prog_steps_block
  ipm have hs800 consuming [H] by (show _ ⊢ ptsToU128 (ab 0 + 0x800#64) .full (word128OfBytesLE (pm.baseKey.bytes.toList.drop 16) 0) from Entails.rfl)
  ipm have hs7f0 consuming [H1] by (show _ ⊢ ptsToU128 (ab 0 + 0x7f0#64) .full (word128OfBytesLE pm.baseKey.bytes.toList 0) from Entails.rfl)
  ipm have hs6c0 consuming [H11] by (show _ ⊢ ptsToU128 (ab 0 + 0x6c0#64) .full (word128OfBytesLE (pm.identityKey.publicKey.bytes.toList.drop 16) 0) from Entails.rfl)
  ipm have hs6b0 consuming [H111] by (show _ ⊢ ptsToU128 (ab 0 + 0x6b0#64) .full (word128OfBytesLE pm.identityKey.publicKey.bytes.toList 0) from Entails.rfl)
  ipm have hs580 consuming [H1111] by (show _ ⊢ ptsToU128 (ab 0 + 0x580#64) .full (word128OfBytesLE (kemBs.drop 16) 0) from Entails.rfl)
  ipm have hs570 consuming [H11111] by (show _ ⊢ ptsToU128 (ab 0 + 0x570#64) .full (word128OfBytesLE kemBs 0) from Entails.rfl)
  ipm have hs420 consuming [H111111] by (show _ ⊢ ptsToU128 (ab 0 + 0x420#64) .full (word128OfBytesLE (opkBs.drop 48) 0) from Entails.rfl)
  ipm have hs3f0 consuming [H1111111] by (show _ ⊢ ptsToU128 (ab 0 + 0x3f0#64) .full (word128OfBytesLE opkBs 0) from Entails.rfl)
  ipm have hs410 consuming [H11111111] by (show _ ⊢ ptsToU128 (ab 0 + 0x410#64) .full (word128OfBytesLE (opkBs.drop 32) 0) from Entails.rfl)
  ipm have hs400 consuming [H111111111] by (show _ ⊢ ptsToU128 (ab 0 + 0x400#64) .full (word128OfBytesLE (opkBs.drop 16) 0) from Entails.rfl)
  ipm have hsab0 consuming [H1111111111] by (show _ ⊢ ptsToU128 (ab 0 + 0xab0#64) .full (word128OfBytesLE (ourSpkKp.publicKey.bytes.toList.drop 16) 0) from Entails.rfl)
  ipm have hsaa0 consuming [H11111111111] by (show _ ⊢ ptsToU128 (ab 0 + 0xaa0#64) .full (word128OfBytesLE ourSpkKp.publicKey.bytes.toList 0) from Entails.rfl)
  ipm have hsad0 consuming [H111111111111] by (show _ ⊢ ptsToU128 (ab 0 + 0xad0#64) .full (word128OfBytesLE (ourSpkKp.privateKey.bytes.toList.drop 16) 0) from Entails.rfl)
  ipm have hsac0 consuming [H1111111111111] by (show _ ⊢ ptsToU128 (ab 0 + 0xac0#64) .full (word128OfBytesLE ourSpkKp.privateKey.bytes.toList 0) from Entails.rfl)
  ipm have hf4f1_0 consuming [H11111111111111] by (show _ ⊢ ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 from Entails.rfl)
  ipm have hs430 consuming [H111111111111111] by (show _ ⊢ ptsToU8 (ab 0 + 0x430#64) .full (opkBs.getD 64 0#8) from Entails.rfl)
  ipm have hs970 consuming [H1111111111111111] by (show _ ⊢ ptsToU128 (ab 0 + 0x970#64) .full (word128OfBytesLE (ourIdSk.bytes.toList.drop 16) 0) from Entails.rfl)
  ipm have hs960 consuming [H11111111111111111] by (show _ ⊢ ptsToU128 (ab 0 + 0x960#64) .full (word128OfBytesLE ourIdSk.bytes.toList 0) from Entails.rfl)
  ipm have hsc8_new consuming [H111111111111111111] by (show _ ⊢ ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr from Entails.rfl)
  -- Reassemble outputs
  ipm have h3db_w consuming [h3db_w] by
    Entails.of_eq (congrArg (fun p => ptsToU32 p .full (word32OfBytesLE [a3, a4, a5, a6] 0))
      (by bv_omega : (ab 0 + 0x380#64) + 0x5b#64 = (ab 0 + 0x3d8#64) + 3#64))
  ipm have h3d8_7' consuming [h3d8_3, h3db_w] by Entails.of_eq (join_3_4_to_7 (ab 0 + 0x3d8#64) a0 a1 a2 a3 a4 a5 a6)
  ipm have hkem_bs' consuming [hkem0, hkem1] by Entails.of_eq hkem_sp.symm
  ipm have hopk_bs' consuming [hopk0, hopk1, hopk2, hopk3, hopk4] by Entails.of_eq hopk_sp.symm
  ipm have h_ourIk_bs consuming [hf_ik0, hf_ik1] by Entails.of_eq hik_sp.symm
  ipm have h_ourSk_bs consuming [hf_sk0, hf_sk1] by Entails.of_eq hsk_sp.symm
  ipm have h_ourIk_at consuming [h_ourIk_bs] by
    (show ptsTo (a.futPtr + 0x798#64) .full ourIk.publicKey.bytes.toList ⊢ IdentityKeyAt (a.futPtr + 0x798#64) .full ourIk from by
      dsimp only [IdentityKeyAt, PublicKeyAt]; exact pure_sepConj_intro_left (by bv_omega) Entails.rfl)
  ipm have h_tik_bs consuming [htik0, htik1] by Entails.of_eq htik_sp.symm
  ipm have h_tik_at consuming [h_tik_bs] by
    (show ptsTo (a.ctPtr + 0xc8#64) dqCt pm.identityKey.publicKey.bytes.toList ⊢ IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey from by
      dsimp only [IdentityKeyAt, PublicKeyAt]; exact pure_sepConj_intro_left htik_b Entails.rfl)
  ipm have h_bk_bs consuming [hbk0, hbk1] by Entails.of_eq hbk_sp.symm
  ipm have h_bk_at consuming [h_bk_bs] by
    (show ptsTo (a.ctPtr + 0xa8#64) dqCt pm.baseKey.bytes.toList ⊢ PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey from by
      dsimp only [PublicKeyAt]; exact pure_sepConj_intro_left hbk_b Entails.rfl)
  ipm have h_spk_pk_bs consuming [hspk_pk0, hspk_pk1] by Entails.of_eq hspk_pk_sp.symm
  ipm have h_spk_sk_bs consuming [hspk_sk0, hspk_sk1] by Entails.of_eq hspk_sk_sp.symm
  ipm have hspk_kp consuming [h_spk_pk_bs, h_spk_sk_bs] by
    (show (ptsTo (a.futPtr + 0x398#64) .full ourSpkKp.publicKey.bytes.toList ∗ ptsTo (a.futPtr + 0x3b8#64) .full ourSpkKp.privateKey.bytes.toList) ⊢
        KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp from by
      dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      repeat rw [pure_eq_emp (by bv_omega)]
      simp only [emp_sepConj]; exact Entails.rfl)
  ipm have h_ourSk_bs consuming [h_ourSk_bs] by (show _ ⊢ ptsTo (a.futPtr + 0x7b8#64) .full ourIdSk.bytes.toList from Entails.rfl)
  ipm goal apply hyp hk
  ipm frame

set_option maxHeartbeats 1200000 in
/-- Steps `b193 -> b194`: reassembles `(ourIk, ourIdSk)` at `a.futPtr + 0x798`, stages all fields
onto `ab 0 + 0x3f0..0xaa0`, runs `IdentityKey::is_same_account` (`sym=28`), copies staged fields into
`RecipientParamsOwn (a.futPtr + 0x658)`, runs `initialize_bob_session` (`sym=29`, discharging
`¬ Kyber1024DecapsTerminates kpkSec` via `SampleNttExcuseCtx`), and routes:
- `.error` -> `b223` (`mdp_bob_err_b223`) -> `retPost []`;
- `.ok bobSd0` -> `b195` (`mdp_bob_ok_b195`) -> `b120`. -/
theorem mdp_bob_from_b193 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) {paI saI : Nat} {dqCt dqLoc dqRem : Dfrac}
    {lName rName : List (BitVec 8)} {lDev rDev : BitVec 8}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair} {ourOpkKp : Option KeyPair}
    {kpkPub kpkSec : List (BitVec 8)} {curr' : Option ProtoSessionData} {Frame : SepProp}
    {a0 a1 a2 a3 a4 a5 a6 a63 : BitVec 8} {skHead7 : List (BitVec 8)}
    {wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55 : BitVec 64}
    (ha : MdpArgsValid a)
    (hpa : 200000 + pops.callPhys ≤ paI) (hsa : 64 + pops.callSlots ≤ saI)
    (hkp : pm.kyberPayload = some kp)
    (hdec_ok : pops.allowSampleNttExcuse ∨ Kyber1024DecapsTerminates kpkSec)
    (hbobPre : pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kp.ciphertext ourOpkKp)
    (hfold_ik : (ptsTo (a.futPtr + 0x798#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 7#64) .full wMid0 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 15#64) .full wMid1 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 23#64) .full wMid2 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 31#64) .full wMid3) ⊢
      ptsTo (a.futPtr + 0x798#64) .full ourIk.publicKey.bytes.toList ∗
      ptsTo ((a.futPtr + 0x798#64) + 32#64) .full skHead7)
    (hfold_sk : (ptsTo ((a.futPtr + 0x798#64) + 32#64) .full skHead7 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 39#64) .full wMid4 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 47#64) .full wMid5 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 55#64) .full w55 ∗
      ptsToU8 ((a.futPtr + 0x798#64) + 63#64) .full a63) ⊢
      ptsTo ((a.futPtr + 0x798#64) + 32#64) .full ourIdSk.bytes.toList)
    (herr : ∀ (paE saE : Nat),
      (∃ err, pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
          kp.ciphertext ourOpkKp (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp = .error err) →
      paI - pops.callPhys ≤ paE → saI - pops.callSlots ≤ saE →
      PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
        ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit (ab 0) 3200 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
        m.Heap paE saE ∗ Frame ⊢ retPost [])
    (hok : ∀ (bobSd0 : ProtoSessionData) (localRegFut : BitVec 64) (paL saL : Nat),
      pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
         kp.ciphertext ourOpkKp (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp = .ok bobSd0 →
      paI - (200000 + pops.callPhys) ≤ paL → saI - (64 + pops.callSlots) ≤ saL →
      ctx ∗
        ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
        MdpPpiEnv pl a ∗
        KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
        ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
        ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
        ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
        ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
        SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd0 ∗
        ptsToU64 (a.futPtr + 0x650#64) .full (a.futPtr + 0x4f8#64) ∗
        ptsToUninit (a.futPtr + 0x658#64) 0xc0 ∗
        KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec ∗
        ptsToUninit (a.futPtr + 0x738#64) 0x50 ∗
        ptsToU64 (a.futPtr + 0x788#64) .full localRegFut ∗
        ptsToU64 (a.futPtr + 0x790#64) .full (pl.atomAddr getLocalRegistrationIdFutVtAtom.id) ∗
        ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗
        BoxedFuture16SelfOwn m.Block localRegFut a.identityStorePtr 0#8 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
        ptsToUninit (ab 0) 0x90 ∗
        ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToUninit (ab 0 + 0x98#64) 0x10 ∗
        ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
        ptsToUninit (ab 0 + 0xb0#64) 8 ∗
        ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
        ptsToUninit (ab 0 + 0xd0#64) 8 ∗
        ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
        m.Heap paL saL ∗ Frame ⊢
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 120
        [.int .w64 localRegFut, .int .w64 (pl.atomAddr getLocalRegistrationIdFutVtAtom.id),
         .int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
         .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
         .int .w64 (a.futPtr + 0x390#64), .int .w64 (a.futPtr + 0x4f2#64)]) :
    (ctx ∗
     ptsToUninit a.pollSretPtr 48 ∗
     ptsToUninit a.futPtr 0x70 ∗
     MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
     SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗
     ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
     ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
     ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
     MdpPpiEnv pl a ∗
     KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
     KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗
     ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗
     ptsToUninit (a.futPtr + 0x490#64) 0x20 ∗
     OptKeyPairAt (a.futPtr + 0x4b0#64) .full ourOpkKp ∗
     ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗
     ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
     ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
     PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
     CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
     CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
     ptsToUninit (ab 0) 0x70 ∗
     ptsToU64 (ab 0 + 0x70#64) .full wMid0 ∗
     ptsToUninit (ab 0 + 0x78#64) 0x10 ∗
     ptsToU64 (ab 0 + 0x88#64) .full wMid2 ∗
     ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
     ptsToUninit (ab 0 + 0x98#64) 0x10 ∗
     ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
     ptsToU64 (ab 0 + 0xb0#64) .full wMid5 ∗
     ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
     ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
     ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
     ptsToU64 (ab 0 + 0xd0#64) .full wMid3 ∗
     ptsToUninit (ab 0 + 0xd8#64) 0x300 ∗
     ptsTo (ab 0 + 0x3d8#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
     ptsToUninit (ab 0 + 0x3df#64) 0x821 ∗
     ptsToU64 (ab 0 + 0xc00#64) .full w55 ∗
     ptsToU8 (ab 0 + 0xc08#64) .full a63 ∗
     ptsToUninit (ab 0 + 0xc09#64) 0x77 ∗
     m.Heap paI saI ∗ Frame) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 193
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 wMid4, .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
       .int .w64 (a.futPtr + 0x2c8#64), .int .w64 wMid1] := by
  let selfSess := isSameAccountBool ourIk lName pm.identityKey rName
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have h3f0_al : (ab 0 + 0x3f0#64).toNat % 8 = 0 := ab0_mod8 hab (by decide) (by omega)
  have h3f0_344 : (ab 0 + 0x3f0#64).toNat + 344 ≤ 2 ^ 64 := ab0_bound hab (off := 0x3f0) (len := 344) (by omega)
  have hmc16 : mallocPhysCost 16 ≤ 132608 ∧ mallocSlotsCost 16 ≤ 32 := by
    unfold mallocPhysCost mallocSlotsCost VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD
    simp only [show 16 < 131052 by omega, ↓reduceIte]
    exact ⟨Nat.le_trans (Nat.min_le_right _ _) (by omega), by omega⟩
  ipm enter as [hctx, hsret, hf0, hargs, hrec, h250, h2c0, h2c1, henv, hspk, hkem,
                hf488, hf490, hopk, hf4f1, hf4f2, hf4f3, hpm, hloc, hrem,
                hu00_70, hs70, hu78_10, hs88, hs90, hu98_10, hsa8, hsb0, hsb8, hsc0, hsc8, hsd0,
                hud8_300, h3d8_7, hu3df_821, hsc00, hsc08, huc09_77,
                hheap, hframe]
  -- Relocate KemKeyPairOwn (0x3d8 -> 0x718) and OptKeyPairAt (0x4b0 -> 0x740), borrow pksm fields
  ipm have ⟨pure kemBs, pure hlKem, hkem_bs, hkem_w⟩ consuming [hkem] by
    reloc_kemKeyPair m.Block kpkPub kpkSec (a.futPtr + 0x3d8#64) (a.futPtr + 0x718#64) (by bv_omega)
  ipm have ⟨pure opkBs, pure hlOpk, hopk_bs, hopk_w⟩ consuming [hopk] by
    reloc_optKeyPair ourOpkKp (a.futPtr + 0x4b0#64) (a.futPtr + 0x740#64) (by bv_omega)
  ipm have [hct_box, hbk, htik, hpm_w] consuming [hpm] by
    pksm_lens_bob m.Block a.ctPtr dqCt pm kp innerAddrs hkp
  ipm have ⟨pure lDev32, pure hlDev, hloc_p⟩ consuming [hloc] by
    cliAddressOwn_to_protocolAddressOwn m.Block a.localAddrPtr dqLoc lName lDev
  ipm have ⟨pure rDev32, pure hrDev, hrem_p⟩ consuming [hrem] by
    cliAddressOwn_to_protocolAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev
  dsimp only [MdpPpiEnv]
  ipm have [he0, he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11, he12, he13, he14, he15, he16] from hyp henv
  -- Split futPtr + 0x4f3 and ab 0 + 0x3df for b193
  ipm have [uf4f3_165, uf658_r] consuming [hf4f3] by u_split_ab a.futPtr 0x4f3 0x165 0x180 0x658
  ipm have [uf658_130, uf788_r] consuming [uf658_r] by u_split_ab a.futPtr 0x658 0x130 0x50 0x788
  ipm have [uf788_10, uf798_40] consuming [uf788_r] by u_split_ab a.futPtr 0x788 0x10 0x40 0x798
  ipm have [hu3df_11, hu3f0_r] consuming [hu3df_821] by u_split_ab (ab 0) 0x3df 17 0x810 0x3f0
  ipm have [hu3f0_65, hu431_r] consuming [hu3f0_r] by u_split_ab (ab 0) 0x3f0 65 0x7cf 0x431
  ipm have [hu431_13f, hu570_r] consuming [hu431_r] by u_split_ab (ab 0) 0x431 0x13f 0x690 0x570
  ipm have [hu570_32, hu590_r] consuming [hu570_r] by u_split_ab (ab 0) 0x570 32 0x670 0x590
  ipm have [hu590_120, hu6b0_r] consuming [hu590_r] by u_split_ab (ab 0) 0x590 0x120 0x550 0x6b0
  ipm have [hu6b0_32, hu6d0_r] consuming [hu6b0_r] by u_split_ab (ab 0) 0x6b0 32 0x530 0x6d0
  ipm have [hu6d0_120, hu7f0_r] consuming [hu6d0_r] by u_split_ab (ab 0) 0x6d0 0x120 0x410 0x7f0
  ipm have [hu7f0_32, hu810_r] consuming [hu7f0_r] by u_split_ab (ab 0) 0x7f0 32 0x3f0 0x810
  ipm have [hu810_130, hu940_r] consuming [hu810_r] by u_split_ab (ab 0) 0x810 0x130 0x2c0 0x940
  ipm have [hu940_64, hu980_r] consuming [hu940_r] by u_split_ab (ab 0) 0x940 64 0x280 0x980
  ipm have [hu980_120, huaa0_r] consuming [hu980_r] by u_split_ab (ab 0) 0x980 0x120 0x160 0xaa0
  ipm have [huaa0_64, huae0_120] consuming [huaa0_r] by u_split_ab (ab 0) 0xaa0 64 0x120 0xae0
  -- Execute b193 -> b194 via isolated helper!
  have hb193 := mdp_b193_to_b194 E (ab := ab) retPost tailPost a dqCt pm ourIk ourIdSk ourSpkKp
    kemBs opkBs a0 a1 a2 a3 a4 a5 a6 a63 skHead7 wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55
    hfut_lt hlKem hlOpk hfold_ik hfold_sk
  dsimp only [mdpWpBlock] at hb193
  ipm goal apply by hb193
  ipm goal split left [he13]; · ipm goal exact he13
  ipm goal split left [he14]; · ipm goal exact he14
  ipm goal split left [he15]; · ipm goal exact he15
  ipm goal split left [hf488]; · ipm goal exact hf488
  ipm goal split left [hspk]; · ipm goal exact hspk
  ipm goal split left [hkem_bs]; · ipm goal exact hkem_bs
  ipm goal split left [hopk_bs]; · ipm goal exact hopk_bs
  ipm goal split left [hf4f1]; · ipm goal exact hf4f1
  ipm goal split left [uf798_40]; · ipm goal exact uf798_40
  ipm goal split left [hbk]; · ipm goal exact hbk
  ipm goal split left [htik]; · ipm goal exact htik
  ipm goal split left [hs70]; · ipm goal exact hs70
  ipm goal split left [hs88]; · ipm goal exact hs88
  ipm goal split left [hs90]; · ipm goal exact hs90
  ipm goal split left [hsb0]; · ipm goal exact hsb0
  ipm goal split left [hsc8]; · ipm goal exact hsc8
  ipm goal split left [hsd0]; · ipm goal exact hsd0
  ipm goal split left [h3d8_7]; · ipm goal exact h3d8_7
  ipm goal split left [hu3f0_65]; · ipm goal exact hu3f0_65
  ipm goal split left [hu570_32]; · ipm goal exact hu570_32
  ipm goal split left [hu6b0_32]; · ipm goal exact hu6b0_32
  ipm goal split left [hu7f0_32]; · ipm goal exact hu7f0_32
  ipm goal split left [hu940_64]; · ipm goal exact hu940_64
  ipm goal split left [huaa0_64]; · ipm goal exact huaa0_64
  ipm goal split left [hsc00]; · ipm goal exact hsc00
  ipm goal split left [hsc08]; · ipm goal exact hsc08
  ipm intro [he13, he14, he15, hf488, hspk_kp, hkem_bs, hopk_bs, hf4f1_0, h_ourIk_at, hf_ourSk,
             h_bk_at, h_tik_at, hs70, hs88, hs90, hsb0, hsc8_new, hsd0, h3d8_7,
             hs3f0, hs400, hs410, hs420, hs430, hs570, hs580, hs6b0, hs6c0, hs7f0, hs800,
             hs940, hs950, hs960, hs970, hsaa0, hsab0, hsac0, hsad0, hsc00, hsc08]
  -- Enter b194: call IdentityKey::is_same_account (sym=28 cc=16 4->1)!
  v5_ipm_do prog_enter
  mdp_exec 28, 16, 4, 1,
    E.hproto.identity_key_same_account_ok (a.futPtr + 0x798#64) a.localAddrPtr (a.ctPtr + 0xc8#64) a.remoteAddrPtr
      .full dqLoc dqCt dqRem ourIk lName lDev32 pm.identityKey rName rDev32,
    identityKeyIsSameAccountSpec, [h_ourIk_at, hloc_p, h_tik_at, hrem_p] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, rfl, rfl⟩
    ipm frame
  ipm intro pure rSa0; ipm intro [pure hrSa0, h_ourIk_at, hloc_p, h_tik_at, hrem_p]
  subst hrSa0
  -- Restore CliAddressOwn for local/remote and PreKeySignalMessageOwn? Wait: keep hct_box/hbk/htik for initialize_bob_session?
  -- Note: initialize_bob_session takes `RustBoxSliceOwn (a.ctPtr + 0x90)`, so we keep `hct_box` out until after initialize_bob_session!
  ipm have hloc_c consuming [hloc_p] by
    Entails.trans (protocolAddressOwn_to_cliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev32) (by rw [hlDev]; exact Entails.rfl)
  ipm have hrem_c consuming [hrem_p] by
    Entails.trans (protocolAddressOwn_to_cliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev32) (by rw [hrDev]; exact Entails.rfl)
  -- Split uf658_130 (0x130 = 304B) into RecipientParamsOwn slots + materialize 6B pad6 at a.futPtr + 0x782!
  ipm have [uf658_16, uf668_r] consuming [uf658_130] by u_split_ab a.futPtr 0x658 16 288 0x668
  ipm have [uf668_16, uf678_r] consuming [uf668_r] by u_split_ab a.futPtr 0x668 16 272 0x678
  ipm have [uf678_16, uf688_r] consuming [uf678_r] by u_split_ab a.futPtr 0x678 16 256 0x688
  ipm have [uf688_16, uf698_r] consuming [uf688_r] by u_split_ab a.futPtr 0x688 16 240 0x698
  ipm have [uf698_16, uf6a8_r] consuming [uf698_r] by u_split_ab a.futPtr 0x698 16 224 0x6a8
  ipm have [uf6a8_16, uf6b8_r] consuming [uf6a8_r] by u_split_ab a.futPtr 0x6a8 16 208 0x6b8
  ipm have [uf6b8_16, uf6c8_r] consuming [uf6b8_r] by u_split_ab a.futPtr 0x6b8 16 192 0x6c8
  ipm have [uf6c8_16, uf6d8_r] consuming [uf6c8_r] by u_split_ab a.futPtr 0x6c8 16 176 0x6d8
  ipm have [uf6d8_16, uf6e8_r] consuming [uf6d8_r] by u_split_ab a.futPtr 0x6d8 16 160 0x6e8
  ipm have [uf6e8_16, uf6f8_r] consuming [uf6e8_r] by u_split_ab a.futPtr 0x6e8 16 144 0x6f8
  ipm have [uf6f8_16, uf708_r] consuming [uf6f8_r] by u_split_ab a.futPtr 0x6f8 16 128 0x708
  ipm have [uf708_16, uf718_r] consuming [uf708_r] by u_split_ab a.futPtr 0x708 16 112 0x718
  ipm have [uf718_16, uf728_r] consuming [uf718_r] by u_split_ab a.futPtr 0x718 16 96 0x728
  ipm have [uf728_16, uf738_r] consuming [uf728_r] by u_split_ab a.futPtr 0x728 16 80 0x738
  ipm have [uf738_8, uf740_r] consuming [uf738_r] by u_split_ab a.futPtr 0x738 8 72 0x740
  ipm have [uf740_16, uf750_r] consuming [uf740_r] by u_split_ab a.futPtr 0x740 16 56 0x750
  ipm have [uf750_16, uf760_r] consuming [uf750_r] by u_split_ab a.futPtr 0x750 16 40 0x760
  ipm have [uf760_16, uf770_r] consuming [uf760_r] by u_split_ab a.futPtr 0x760 16 24 0x770
  ipm have [uf770_16, uf780_r] consuming [uf770_r] by u_split_ab a.futPtr 0x770 16 8 0x780
  ipm have [uf780_1, uf781_r] consuming [uf780_r] by u_split_ab a.futPtr 0x780 1 7 0x781
  ipm have [uf781_1, uf782_6] consuming [uf781_r] by u_split_ab a.futPtr 0x781 1 6 0x782
  -- Materialize 6B pad6 right before first load (`ldp q0, q1, [x23]`) via instMdpElimUninitWpOpsLoad!
  ipm goal apply by mdp_materialize_post (a.futPtr + 0x782#64) 6
  ipm goal split left [uf782_6]; · ipm goal exact uf782_6
  ipm intro pure pad6; ipm intro pure hl6; ipm intro hpad6
  -- Also reclaim ab 0 + 0x3f0..0x431 (65B) and all intermediate stack slots? Wait: b194 READS ab 0 + 0x3f0..0xaa0 first, THEN calls initialize_bob_session with sret = ab 0 + 0x3f0 (344B)!
  -- Step b194 up to `bl initialize_bob_session` (sym=29)!
  v5_ipm_do prog_steps
  -- Stores in reverse order:
  -- H (0x708, bk1), H1 (0x6f8, bk0), H11 (0x6e8, tik1), H111 (0x6d8, tik0),
  -- H1111 (0x728, kem1), H11111 (0x718, kem0), H111111 (0x740, opk0), H1111111 (0x760, opk2),
  -- H11111111 (0x750, opk1), H111111111 (0x6c8, spk_sk1), H1111111111 (0x6b8, spk_sk0),
  -- H11111111111 (0x780, opk4), H111111111111 (0x6a8, spk_pk1), H1111111111111 (0x698, spk_pk0),
  -- H11111111111111 (0x688, sk1), H111111111111111 (0x678, sk0), H1111111111111111 (0x770, opk3),
  -- H11111111111111111 (0x668, ik1), H111111111111111111 (0x658, ik0),
  -- H1111111111111111111 (0x738, ctPtr+0x90), H11111111111111111111 (0x781, selfSess)
  ipm have hf708 consuming [H] by (show _ ⊢ ptsToU128 (a.futPtr + 0x708#64) .full _ from Entails.rfl)
  ipm have hf6f8 consuming [H1] by (show _ ⊢ ptsToU128 (a.futPtr + 0x6f8#64) .full _ from Entails.rfl)
  ipm have hf6e8 consuming [H11] by (show _ ⊢ ptsToU128 (a.futPtr + 0x6e8#64) .full _ from Entails.rfl)
  ipm have hf6d8 consuming [H111] by (show _ ⊢ ptsToU128 (a.futPtr + 0x6d8#64) .full _ from Entails.rfl)
  ipm have hf728 consuming [H1111] by (show _ ⊢ ptsToU128 (a.futPtr + 0x728#64) .full _ from Entails.rfl)
  ipm have hf718 consuming [H11111] by (show _ ⊢ ptsToU128 (a.futPtr + 0x718#64) .full _ from Entails.rfl)
  ipm have hf740 consuming [H111111] by (show _ ⊢ ptsToU128 (a.futPtr + 0x740#64) .full _ from Entails.rfl)
  ipm have hf760 consuming [H1111111] by (show _ ⊢ ptsToU128 (a.futPtr + 0x760#64) .full _ from Entails.rfl)
  ipm have hf750 consuming [H11111111] by (show _ ⊢ ptsToU128 (a.futPtr + 0x750#64) .full _ from Entails.rfl)
  ipm have hf6c8 consuming [H111111111] by (show _ ⊢ ptsToU128 (a.futPtr + 0x6c8#64) .full _ from Entails.rfl)
  ipm have hf6b8 consuming [H1111111111] by (show _ ⊢ ptsToU128 (a.futPtr + 0x6b8#64) .full _ from Entails.rfl)
  ipm have hf780 consuming [H11111111111] by (show _ ⊢ ptsToU8 (a.futPtr + 0x780#64) .full _ from Entails.rfl)
  ipm have hf6a8 consuming [H111111111111] by (show _ ⊢ ptsToU128 (a.futPtr + 0x6a8#64) .full _ from Entails.rfl)
  ipm have hf698 consuming [H1111111111111] by (show _ ⊢ ptsToU128 (a.futPtr + 0x698#64) .full _ from Entails.rfl)
  ipm have hf688 consuming [H11111111111111] by (show _ ⊢ ptsToU128 (a.futPtr + 0x688#64) .full _ from Entails.rfl)
  ipm have hf678 consuming [H111111111111111] by (show _ ⊢ ptsToU128 (a.futPtr + 0x678#64) .full _ from Entails.rfl)
  ipm have hf770 consuming [H1111111111111111] by (show _ ⊢ ptsToU128 (a.futPtr + 0x770#64) .full _ from Entails.rfl)
  ipm have hf668 consuming [H11111111111111111] by (show _ ⊢ ptsToU128 (a.futPtr + 0x668#64) .full _ from Entails.rfl)
  ipm have hf658 consuming [H111111111111111111] by (show _ ⊢ ptsToU128 (a.futPtr + 0x658#64) .full _ from Entails.rfl)
  ipm have hf738 consuming [H1111111111111111111] by (show _ ⊢ ptsToU64 (a.futPtr + 0x738#64) .full (a.ctPtr + 0x90#64) from Entails.rfl)
  ipm have hf781 consuming [H11111111111111111111] by
    Entails.of_eq (show ptsTo (a.futPtr + 1921#64) .full
        (Val.encodeLE .w8 (.int .w8 (BitVec.truncate 8 (if selfSess = true then 1#64 else 0#64)))) =
        ptsToU8 (a.futPtr + 1921#64) .full (if selfSess then 1#8 else 0#8) by
      have hb : ∀ b : Bool, BitVec.truncate 8 (if b = true then 1#64 else 0#64) = (if b = true then 1#8 else 0#8) := by decide
      dsimp only [Val.encodeLE, Val.asInt, ptsToU8, selfSess]
      simp only [hb, ↓reduceDIte])
  dsimp only [Val.as128]
  -- Pack RecipientParamsOwn (a.futPtr + 0x658)!
  have hj_ik := (split_ptsTo32_dq (a.futPtr + 0x658#64) .full ourIk.publicKey.bytes.2).symm
  have hj_sk := (split_ptsTo32_dq (a.futPtr + 0x678#64) .full ourIdSk.bytes.2).symm
  have hj_sp := (split_ptsTo32_dq (a.futPtr + 0x698#64) .full ourSpkKp.publicKey.bytes.2).symm
  have hj_ss := (split_ptsTo32_dq (a.futPtr + 0x6b8#64) .full ourSpkKp.privateKey.bytes.2).symm
  have hj_ti := (split_ptsTo32_dq (a.futPtr + 0x6d8#64) .full pm.identityKey.publicKey.bytes.2).symm
  have hj_bk := (split_ptsTo32_dq (a.futPtr + 0x6f8#64) .full pm.baseKey.bytes.2).symm
  have hj_km := (split_ptsTo32_dq (a.futPtr + 0x718#64) .full hlKem).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hj_ik hj_sk hj_sp hj_ss hj_ti hj_bk hj_km
  ipm have hf_ik_all consuming [hf658, hf668] by Entails.of_eq hj_ik
  ipm have hf_sk_all consuming [hf678, hf688] by Entails.of_eq hj_sk
  ipm have hf_sp_all consuming [hf698, hf6a8] by Entails.of_eq hj_sp
  ipm have hf_ss_all consuming [hf6b8, hf6c8] by Entails.of_eq hj_ss
  ipm have hf_ti_all consuming [hf6d8, hf6e8] by Entails.of_eq hj_ti
  ipm have hf_bk_all consuming [hf6f8, hf708] by Entails.of_eq hj_bk
  ipm have hf_km_all consuming [hf718, hf728] by Entails.of_eq hj_km
  ipm have hkem_at consuming [hf_km_all, hkem_w] by sepImp_mp_swap _ _
  have hopk_jn := (split_ptsTo65_qwords4_u8 (a.futPtr + 0x740#64) hlOpk).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopk_jn
  ipm have hf_opk_all consuming [hf740, hf750, hf760, hf770, hf780] by Entails.of_eq hopk_jn
  ipm have hopk_at consuming [hf_opk_all, hopk_w] by sepImp_mp_swap _ _
  ipm have hrec_params consuming [hf_ik_all, hf_sk_all, hf_sp_all, hf_ss_all, hf_ti_all, hf_bk_all, hkem_at, hf738, hopk_at, hf781, hpad6] by
    pack_recipientParams m.Block a.futPtr a.ctPtr ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
      kpkPub kpkSec ourOpkKp selfSess pad6 hfut_lt hl6
  -- Reclaim ab 0 + 0x3f0..0x431 (65B) into ab 0 + 0x3f0 (344B sret for initialize_bob_session)!
  ipm update u3f0_16 consuming [hs3f0] by u_reclaim16 _ _
  ipm update u400_16 consuming [hs400] by u_reclaim16 _ _
  ipm update u410_16 consuming [hs410] by u_reclaim16 _ _
  ipm update u420_16 consuming [hs420] by u_reclaim16 _ _
  ipm update u430_1 consuming [hs430] by u_reclaim1 _ _
  ipm have u3f0_20 consuming [u3f0_16, u400_16] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 16 16 0x400 32)
  ipm have u3f0_30 consuming [u3f0_20, u410_16] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 32 16 0x410 48)
  ipm have u3f0_40 consuming [u3f0_30, u420_16] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 48 16 0x420 64)
  ipm have u3f0_41 consuming [u3f0_40, u430_1] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 64 1 0x430 65)
  ipm have [hu431_117, hu548_28] consuming [hu431_13f] by u_split_ab (ab 0) 0x431 0x117 0x28 0x548
  ipm have hu3f0_344 consuming [u3f0_41, hu431_117] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 65 0x117 0x431 344)
  -- Case split on termination of Kyber1024Decaps!
  by_cases hterm : (pops.bobPreDecapsOk ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kp.ciphertext ourOpkKp = true → Kyber1024DecapsTerminates kpkSec)
  · mdp_sret 29, 17, 2,
      E.hproto.initialize_bob_session_ok E.hmlkem (ab 0 + 0x3f0#64) (a.futPtr + 0x658#64)
        (a.ctPtr + 0x90#64) (a.futPtr + 0x398#64) .full dqCt .full
        ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec kp.ciphertext ourOpkKp
        selfSess ourSpkKp paI saI,
      initializeBobSessionSpec, [hu3f0_344, hrec_params, hct_box, hspk_kp, hheap] by
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, rfl, rfl, h3f0_al, h3f0_344, hterm, hbobPre, by omega, by omega⟩
      ipm frame
    ipm intro ⟨pure paB, pure saB, pure hpaB, hres_bob, hrec_params, hct_box, hspk_kp, hheap⟩
    -- Reassemble PreKeySignalMessageOwn
    have hpm_re :
        (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
         PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
         IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
         ((RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
           PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
           IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey) -∗
           PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs)) ⊢
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs :=
      Entails.trans (by sep_perm)
        (sepImp_mp_swap (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
          PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
          IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey) _)
    ipm have hpm_back consuming [hct_box, h_bk_at, h_tik_at, hpm_w] by hpm_re
    -- Reclaim all temp slots & RecipientParamsOwn (keeping KemKeyPairOwn at 0x718)!
    v5_ipm_do (repeat prog_pure)
    have hfrp := forget_recipientParams_keep_kem m.Block (a.futPtr + 0x658#64) (a.ctPtr + 0x90#64)
      ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec ourOpkKp selfSess
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfrp
    ipm update [uf658_c0, hkem_new, uf738_50] consuming [hrec_params] by hfrp
    -- Reclaim futPtr + 0x3d8 (32B), 0x488 (8B), 0x4b0 (65B), 0x798 (64B) and stack staging slots!
    ipm update uf3d8_20 consuming [hkem_bs] by forget_ptsTo_len (a.futPtr + 0x3d8#64) kemBs 32 hlKem
    ipm update uf488_8 consuming [hf488] by u_reclaim8 _ _
    ipm update uf4b0_65 consuming [hopk_bs] by forget_ptsTo_len (a.futPtr + 0x4b0#64) opkBs 65 hlOpk
    ipm have uf488_28 consuming [uf488_8, hf490] by Entails.of_eq (uninit_merge_off a.futPtr 0x488 8 0x20 0x490 0x28)
    ipm have uf488_69 consuming [uf488_28, uf4b0_65] by Entails.of_eq (uninit_merge_off a.futPtr 0x488 0x28 65 0x4b0 0x69)
    dsimp only [IdentityKeyAt, PublicKeyAt]
    ipm have [pure _, h_ourIk_bs'] from hyp h_ourIk_at
    ipm update uf798_32 consuming [h_ourIk_bs'] by forget_ptsTo_len (a.futPtr + 0x798#64) ourIk.publicKey.bytes.toList 32 ourIk.publicKey.bytes.2
    ipm update uf7b8_32 consuming [hf_ourSk] by forget_ptsTo_len (a.futPtr + 0x7b8#64) ourIdSk.bytes.toList 32 ourIdSk.bytes.2
    ipm have uf798_40' consuming [uf798_32, uf7b8_32] by Entails.of_eq (uninit_merge_off a.futPtr 0x798 32 32 0x7b8 0x40)
    -- Reclaim stack slots (0x70, 0x88, 0xb0, 0xd0, 0x3d8..0x3df, 0x570..0xc09)
    ipm update hu70_8 consuming [hs70] by u_reclaim8 _ _
    ipm update hu88_8 consuming [hs88] by u_reclaim8 _ _
    ipm update hub0_8 consuming [hsb0] by u_reclaim8 _ _
    ipm update hud0_8 consuming [hsd0] by u_reclaim8 _ _
    ipm update hu3d8_7 consuming [h3d8_7] by forget_ptsTo_len (ab 0 + 0x3d8#64) [a0, a1, a2, a3, a4, a5, a6] 7 rfl
    ipm have hud8_307 consuming [hud8_300, hu3d8_7] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x300 7 0x3d8 0x307)
    ipm have hud8_318 consuming [hud8_307, hu3df_11] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x307 17 0x3df 0x318)
    ipm update hu570_0 consuming [hs570] by u_reclaim16 _ _
    ipm update hu580_0 consuming [hs580] by u_reclaim16 _ _
    ipm update hu6b0_0 consuming [hs6b0] by u_reclaim16 _ _
    ipm update hu6c0_0 consuming [hs6c0] by u_reclaim16 _ _
    ipm update hu7f0_0 consuming [hs7f0] by u_reclaim16 _ _
    ipm update hu800_0 consuming [hs800] by u_reclaim16 _ _
    ipm update hu940_0 consuming [hs940] by u_reclaim16 _ _
    ipm update hu950_0 consuming [hs950] by u_reclaim16 _ _
    ipm update hu960_0 consuming [hs960] by u_reclaim16 _ _
    ipm update hu970_0 consuming [hs970] by u_reclaim16 _ _
    ipm update huaa0_0 consuming [hsaa0] by u_reclaim16 _ _
    ipm update huab0_0 consuming [hsab0] by u_reclaim16 _ _
    ipm update huac0_0 consuming [hsac0] by u_reclaim16 _ _
    ipm update huad0_0 consuming [hsad0] by u_reclaim16 _ _
    ipm update huc00_0 consuming [hsc00] by u_reclaim8 _ _
    ipm update huc08_0 consuming [hsc08] by u_reclaim1 _ _
    -- Merge 0x548..0xaa0 (0x558) and 0xaa0..0xbc0 (288B) and 0xbc0..0xc80 (0xc0)!
    ipm have m_a consuming [hu548_28, hu570_0] by Entails.of_eq (uninit_merge_off (ab 0) 0x548 0x28 16 0x570 0x38)
    ipm have m_b consuming [m_a, hu580_0] by Entails.of_eq (uninit_merge_off (ab 0) 0x548 0x38 16 0x580 0x48)
    ipm have m_c consuming [m_b, hu590_120] by Entails.of_eq (uninit_merge_off (ab 0) 0x548 0x48 0x120 0x590 0x168)
    ipm have m_d consuming [m_c, hu6b0_0] by Entails.of_eq (uninit_merge_off (ab 0) 0x548 0x168 16 0x6b0 0x178)
    ipm have m_e consuming [m_d, hu6c0_0] by Entails.of_eq (uninit_merge_off (ab 0) 0x548 0x178 16 0x6c0 0x188)
    ipm have m_f consuming [m_e, hu6d0_120] by Entails.of_eq (uninit_merge_off (ab 0) 0x548 0x188 0x120 0x6d0 0x2a8)
    ipm have m_g consuming [m_f, hu7f0_0] by Entails.of_eq (uninit_merge_off (ab 0) 0x548 0x2a8 16 0x7f0 0x2b8)
    ipm have m_h consuming [m_g, hu800_0] by Entails.of_eq (uninit_merge_off (ab 0) 0x548 0x2b8 16 0x800 0x2c8)
    ipm have m_i consuming [m_h, hu810_130] by Entails.of_eq (uninit_merge_off (ab 0) 0x548 0x2c8 0x130 0x810 0x3f8)
    ipm have m_j consuming [m_i, hu940_0] by Entails.of_eq (uninit_merge_off (ab 0) 0x548 0x3f8 16 0x940 0x408)
    ipm have m_k consuming [m_j, hu950_0] by Entails.of_eq (uninit_merge_off (ab 0) 0x548 0x408 16 0x950 0x418)
    ipm have m_l consuming [m_k, hu960_0] by Entails.of_eq (uninit_merge_off (ab 0) 0x548 0x418 16 0x960 0x428)
    ipm have m_m consuming [m_l, hu970_0] by Entails.of_eq (uninit_merge_off (ab 0) 0x548 0x428 16 0x970 0x438)
    ipm have hu548_558 consuming [m_m, hu980_120] by Entails.of_eq (uninit_merge_off (ab 0) 0x548 0x438 0x120 0x980 0x558)
    ipm have [huae0_e0, hubc0_40] consuming [huae0_120] by u_split_ab (ab 0) 0xae0 0xe0 0x40 0xbc0
    ipm have p_a consuming [huaa0_0, huab0_0] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 16 16 0xab0 32)
    ipm have p_b consuming [p_a, huac0_0] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 32 16 0xac0 48)
    ipm have p_c consuming [p_b, huad0_0] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 48 16 0xad0 64)
    ipm have huaa0_288 consuming [p_c, huae0_e0] by Entails.of_eq (uninit_merge_off (ab 0) 0xaa0 64 0xe0 0xae0 288)
    ipm have q_a consuming [hubc0_40, huc00_0] by Entails.of_eq (uninit_merge_off (ab 0) 0xbc0 0x40 8 0xc00 0x48)
    ipm have q_b consuming [q_a, huc08_0] by Entails.of_eq (uninit_merge_off (ab 0) 0xbc0 0x48 1 0xc08 0x49)
    ipm have hubc0_c0 consuming [q_b, huc09_77] by Entails.of_eq (uninit_merge_off (ab 0) 0xbc0 0x49 0x77 0xc09 0xc0)
    -- Case split on bobEval result!
    cases hbob : pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
        kp.ciphertext ourOpkKp selfSess ourSpkKp with
    | error err =>
      dsimp only [SessionStructureResultOwn]
      ipm have ⟨pure tail288, pure htail288, htag_neg1, hspe, htail288_pts⟩ from hyp hres_bob
      ipm have hspe_any consuming [hspe] by spe_err_to_any m.Block ((ab 0 + 0x3f0#64) + 8#64) err
      ipm have ⟨pure wSpe, pure bs40, pure hwSpe, hspe_w0, hspe_b40, hspe_w⟩ consuming [hspe_any] by
        relocHead_speAny m.Block ((ab 0 + 0x3f0#64) + 8#64) (a.futPtr + 0x250#64) (by bv_omega)
      have h40_sp := split_tail40_words5 (((ab 0 + 0x3f0#64) + 8#64) + 8#64) hwSpe.2
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40_sp
      ipm have hspe_w0 consuming [hspe_w0] by
        Entails.of_eq (congrArg (fun p => ptsToU64 p .full wSpe) (by bv_omega : (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64))
      ipm have hspe_b40 consuming [hspe_b40] by
        Entails.of_eq (congrArg (fun p => ptsTo p .full bs40) (by bv_omega : ((ab 0 + 0x3f0#64) + 8#64) + 8#64 = ab 0 + 0x400#64))
      ipm have [ht0, ht1, ht2, ht3, ht4] consuming [hspe_b40] by Entails.of_eq h40_sp
      -- Step b194 branch (vecNoneNicheWord + 1 == 0 -> true -> b223)!
      v5_ipm_do prog_steps_block
      simp only [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide, ↓reduceIte]
      -- Reclaim ab 0 + 0x3f0..0x548 (344B) and merge back into ab 0 + 0xd8 (0xba8) and futPtr + 0x4f3 (0x225) + 0x738 (0xa0)!
      have : ∀ args, AtomSep.IPM.ElimBupd
          (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
            { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
            { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 223 args) :=
        fun _ => ⟨ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (fuel := 16) (by decide +kernel)⟩
      ipm update u3f0_8 consuming [htag_neg1] by u_reclaim8 _ _
      ipm update u3f8_8 consuming [hspe_w0] by u_reclaim8 _ _
      ipm update u400_8 consuming [ht0] by u_reclaim8 _ _
      ipm update u408_8 consuming [ht1] by u_reclaim8 _ _
      ipm update u410_8 consuming [ht2] by u_reclaim8 _ _
      ipm update u418_8 consuming [ht3] by u_reclaim8 _ _
      ipm update u420_8 consuming [ht4] by u_reclaim8 _ _
      ipm have htail288_pts consuming [htail288_pts] by
        Entails.of_eq (congrArg (fun p => ptsTo p .full tail288) (by bv_omega : (ab 0 + 0x3f0#64) + 56#64 = ab 0 + 0x428#64))
      ipm update u428_288 consuming [htail288_pts] by forget_ptsTo_len (ab 0 + 0x428#64) tail288 288 htail288.2
      ipm have r0 consuming [hud8_318, u3f0_8] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x318 8 0x3f0 0x320)
      ipm have r1 consuming [r0, u3f8_8] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x320 8 0x3f8 0x328)
      ipm have r2 consuming [r1, u400_8] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x328 8 0x400 0x330)
      ipm have r3 consuming [r2, u408_8] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x330 8 0x408 0x338)
      ipm have r4 consuming [r3, u410_8] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x338 8 0x410 0x340)
      ipm have r5 consuming [r4, u418_8] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x340 8 0x418 0x348)
      ipm have r6 consuming [r5, u420_8] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x348 8 0x420 0x350)
      ipm have r7 consuming [r6, u428_288] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x350 288 0x428 0x470)
      ipm have r8 consuming [r7, hu548_558] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x470 0x558 0x548 0x9c8)
      ipm have r9 consuming [r8, huaa0_288] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x9c8 288 0xaa0 0xae8)
      ipm have hud8_all consuming [r9, hubc0_c0] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0xae8 0xc0 0xbc0 0xba8)
      ipm have uf4f3_225 consuming [uf4f3_165, uf658_c0] by Entails.of_eq (uninit_merge_off a.futPtr 0x4f3 0x165 0xc0 0x658 0x225)
      ipm have uf738_60 consuming [uf738_50, uf788_10] by Entails.of_eq (uninit_merge_off a.futPtr 0x738 0x50 0x10 0x788 0x60)
      ipm have uf738_a0 consuming [uf738_60, uf798_40'] by Entails.of_eq (uninit_merge_off a.futPtr 0x738 0x60 0x40 0x798 0xa0)
      have h223 := mdp_bob_err_b223 E ab retPost tailPost a (pa := paB) (sa := saB)
        (wSpe := wSpe) (bs40 := bs40) (curr' := curr') (ourSpkKp := ourSpkKp)
        (kpkPub := kpkPub) (kpkSec := kpkSec)
        (Frame := PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗ Frame)
        ha hwSpe.1.2 hwSpe.1.1 hwSpe.2
      dsimp only [mdpWpBlock, MdpPpiEnv] at h223
      ipm goal apply by h223
      ipm goal split left [hctx]; · ipm goal exact hctx
      ipm goal split left [hsret]; · ipm goal exact hsret
      ipm goal split left [hf0]; · ipm goal exact hf0
      ipm goal split left [hargs]; · ipm goal exact hargs
      ipm goal split left [hrec]; · ipm goal exact hrec
      ipm goal split left [h250]; · ipm goal exact h250
      ipm goal split left [h2c0]; · ipm goal exact h2c0
      ipm goal split left [h2c1]; · ipm goal exact h2c1
      ipm goal split left [he0, he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11, he12, he13, he14, he15, he16]; · ipm frame
      ipm goal split left [hspk_kp]; · ipm goal exact hspk_kp
      ipm goal split left [uf3d8_20]; · ipm goal exact uf3d8_20
      ipm goal split left [uf488_69]; · ipm goal exact uf488_69
      ipm goal split left [hf4f1_0]; · ipm goal exact hf4f1_0
      ipm goal split left [hf4f2]; · ipm goal exact hf4f2
      ipm goal split left [uf4f3_225]; · ipm goal exact uf4f3_225
      ipm goal split left [hkem_new]; · ipm goal exact hkem_new
      ipm goal split left [uf738_a0]; · ipm goal exact uf738_a0
      ipm goal split left [hu00_70]; · ipm goal exact hu00_70
      ipm goal split left [hu70_8]; · ipm goal exact hu70_8
      ipm goal split left [hu78_10]; · ipm goal exact hu78_10
      ipm goal split left [hu88_8]; · ipm goal exact hu88_8
      ipm goal split left [hs90]; · ipm goal exact hs90
      ipm goal split left [hu98_10]; · ipm goal exact hu98_10
      ipm goal split left [hsa8]; · ipm goal exact hsa8
      ipm goal split left [hub0_8]; · ipm goal exact hub0_8
      ipm goal split left [hsb8]; · ipm goal exact hsb8
      ipm goal split left [hsc0]; · ipm goal exact hsc0
      ipm goal split left [hsc8_new]; · ipm goal exact hsc8_new
      ipm goal split left [hud0_8]; · ipm goal exact hud0_8
      ipm goal split left [hud8_all]; · ipm goal exact hud8_all
      ipm goal split left [hheap]; · ipm goal exact hheap
      ipm goal split left [hspe_w]; ·
        ipm have hspe_w consuming [hspe_w] by
          Entails.of_eq (congrArg (fun p => (ptsToU64 (a.futPtr + 0x250#64) .full wSpe ∗ ptsTo p .full bs40) -∗
            SignalProtocolErrorAnyOwn m.Block (a.futPtr + 0x250#64) .full)
            (by bv_omega : a.futPtr + 0x250#64 + 8#64 = a.futPtr + 0x258#64))
        ipm goal exact hspe_w
      ipm goal split left [hpm_back, hloc_c, hrem_c, hframe]; · ipm frame
      ipm intro [e1, e2, e3, e4, e5, e6, e7]
      ipm have [e7a, e7b, e7c, e7d] from hyp e7
      ipm goal apply by herr paB saB ⟨err, hbob⟩ hpaB.1 hpaB.2
      ipm frame
    | ok bobSd0 =>
      dsimp only [SessionStructureResultOwn]
      ipm have ⟨pure w0, pure bs336, pure hw0, hss_w0, hss_336, hss_w⟩ consuming [hres_bob] by
        relocHead_sessionStructure m.Block bobSd0 (ab 0 + 0x3f0#64) (a.futPtr + 0x4f8#64) (by bv_omega)
      have h336_6 : ptsTo ((ab 0 + 0x3f0#64) + 8#64) .full bs336 =
          (ptsToU64 (ab 0 + 0x3f8#64) .full (word64OfBytesLE bs336 0) ∗
           ptsToU64 (ab 0 + 0x400#64) .full (word64OfBytesLE (bs336.drop 8) 0) ∗
           ptsToU64 (ab 0 + 0x408#64) .full (word64OfBytesLE (bs336.drop 16) 0) ∗
           ptsToU64 (ab 0 + 0x410#64) .full (word64OfBytesLE (bs336.drop 24) 0) ∗
           ptsToU64 (ab 0 + 0x418#64) .full (word64OfBytesLE (bs336.drop 32) 0) ∗
           ptsToU64 (ab 0 + 0x420#64) .full (word64OfBytesLE (bs336.drop 40) 0) ∗
           ptsTo (ab 0 + 0x428#64) .full (bs336.drop 48)) := by
        rw [show (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64 by bv_omega,
            split_ptsTo_word64 (ab 0 + 0x3f8#64) (n := 328) hw0.2,
            split_ptsTo_word64 ((ab 0 + 0x3f8#64) + 8#64) (n := 320) (by simp [hw0.2]),
            split_ptsTo_word64 (((ab 0 + 0x3f8#64) + 8#64) + 8#64) (n := 312) (by simp [hw0.2]),
            split_ptsTo_word64 ((((ab 0 + 0x3f8#64) + 8#64) + 8#64) + 8#64) (n := 304) (by simp [hw0.2]),
            split_ptsTo_word64 (((((ab 0 + 0x3f8#64) + 8#64) + 8#64) + 8#64) + 8#64) (n := 296) (by simp [hw0.2]),
            split_ptsTo_word64 ((((((ab 0 + 0x3f8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) (n := 288) (by simp [hw0.2])]
        simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
      ipm have [h3f8_w, h400_w, h408_w, h410_w, h418_w, h420_w, h428_t] consuming [hss_336] by Entails.of_eq h336_6
      -- Step b194 branch (w0 + 1 == 0 -> false -> b195)!
      v5_ipm_do prog_steps_block
      have hne_niche : w0 ≠ vecNoneNicheWord := by
        intro heq; have h := hw0.1; rw [heq] at h
        revert h; unfold LibsignalBinary.Proofs.Cli.RatchetEncrypt1.IsVecCapWord vecNoneNicheWord; decide
      rw [neg1_add1_ne_zero hne_niche]; simp only [Bool.false_eq_true, ↓reduceIte]
      -- Reassemble bs336 at ab 0 + 0x3f8, split futPtr + 0x4f3 (0x165) and 0x788 (0x10), apply mdp_bob_ok_b195!
      ipm have hss_336' consuming [h3f8_w, h400_w, h408_w, h410_w, h418_w, h420_w, h428_t] by Entails.of_eq h336_6.symm
      ipm have hss_336' consuming [hss_336'] by
        Entails.of_eq (congrArg (fun p => ptsTo p .full bs336) (by bv_omega : (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64))
      ipm have [uf4f3_5, uf4f8_r] consuming [uf4f3_165] by u_split_ab a.futPtr 0x4f3 5 0x160 0x4f8
      ipm have [uf4f8_158, uf650_8] consuming [uf4f8_r] by u_split_ab a.futPtr 0x4f8 0x158 8 0x650
      ipm have [uf788_8, uf790_8] consuming [uf788_10] by u_split_ab a.futPtr 0x788 8 8 0x790
      ipm have m_lo0 consuming [hu00_70, hu70_8] by Entails.of_eq (uninit_merge_0 (ab 0) 0x70 8 0x78)
      ipm have m_lo1 consuming [m_lo0, hu78_10] by Entails.of_eq (uninit_merge_0 (ab 0) 0x78 0x10 0x88)
      ipm have hu00_90' consuming [m_lo1, hu88_8] by Entails.of_eq (uninit_merge_0 (ab 0) 0x88 8 0x90)
      have h195 := mdp_bob_ok_b195 E hab retPost tailPost a (paB := paB) (saB := saB)
        (w0 := w0) (bs336 := bs336) (bobSd0 := bobSd0) (ourSpkKp := ourSpkKp)
        (kpkPub := kpkPub) (kpkSec := kpkSec)
        (Frame := ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
          ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
          ptsToUninit (ab 0) 0x90 ∗ ptsToUninit (ab 0 + 0x98#64) 0x10 ∗
          ptsToUninit (ab 0 + 0xb0#64) 8 ∗ ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
          ptsToUninit (ab 0 + 0xd0#64) 8 ∗ ptsToUninit (ab 0 + 0xd8#64) 0x318 ∗
          ptsToUninit (ab 0 + 0x548#64) 0x558 ∗ ptsToUninit (ab 0 + 0xbc0#64) 0xc0 ∗ Frame)
        ha (by omega) (by omega) hw0.2
      dsimp only [mdpWpBlock, MdpPpiEnv] at h195
      ipm goal apply by h195
      ipm goal split left [hctx]; · ipm goal exact hctx
      ipm goal split left [he0, he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11, he12, he13, he14, he15, he16]; · ipm frame
      ipm goal split left [hspk_kp]; · ipm goal exact hspk_kp
      ipm goal split left [uf3d8_20]; · ipm goal exact uf3d8_20
      ipm goal split left [uf4f8_158]; · ipm goal exact uf4f8_158
      ipm goal split left [uf650_8]; · ipm goal exact uf650_8
      ipm goal split left [uf658_c0]; · ipm goal exact uf658_c0
      ipm goal split left [hkem_new]; · ipm goal exact hkem_new
      ipm goal split left [uf738_50]; · ipm goal exact uf738_50
      ipm goal split left [uf788_8]; · ipm goal exact uf788_8
      ipm goal split left [uf790_8]; · ipm goal exact uf790_8
      ipm goal split left [uf798_40']; · ipm goal exact uf798_40'
      ipm goal split left [hs90]; · ipm goal exact hs90
      ipm goal split left [hsa8]; · ipm goal exact hsa8
      ipm goal split left [hsb8]; · ipm goal exact hsb8
      ipm goal split left [hsc8_new]; · ipm goal exact hsc8_new
      ipm goal split left [hss_w0]; · ipm goal exact hss_w0
      ipm goal split left [hss_336']; · ipm goal exact hss_336'
      ipm goal split left [huaa0_288]; · ipm goal exact huaa0_288
      ipm goal split left [hss_w]; ·
        ipm have hss_w consuming [hss_w] by
          Entails.of_eq (congrArg (fun p => (ptsToU64 (a.futPtr + 0x4f8#64) .full w0 ∗ ptsTo p .full bs336) -∗
            SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd0)
            (by bv_omega : a.futPtr + 0x4f8#64 + 8#64 = a.futPtr + 0x500#64))
        ipm goal exact hss_w
      ipm goal split left [hheap]; · ipm goal exact hheap
      ipm goal split left [hsret, hf0, hargs, hrec, h250, h2c0, h2c1, uf488_69, hf4f1_0, hf4f2, uf4f3_5,
                           hpm_back, hloc_c, hrem_c, hu00_90', hu98_10, hub0_8, hsc0, hud0_8, hud8_318,
                           hu548_558, hubc0_c0, hframe]; · ipm frame
      ipm intro pure localRegFut; ipm intro h120_in
      ipm have [o01, o02, o03, o04, o05, o06, o07, o08, o09, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21] from hyp h120_in
      ipm have [f01, f02, f03, f04, f05, f06, f07, f08, f09, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23] from hyp o21
      ipm have s_a consuming [f20, o18] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x318 344 0x3f0 0x470)
      ipm have s_b consuming [s_a, f21] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x470 0x558 0x548 0x9c8)
      ipm have s_c consuming [s_b, o19] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x9c8 288 0xaa0 0xae8)
      ipm have hud8_final consuming [s_c, f22] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0xae8 0xc0 0xbc0 0xba8)
      ipm have o02 consuming [o02] by (show _ ⊢ MdpPpiEnv pl a from Entails.rfl)
      have h120' := hok bobSd0 localRegFut (paB - mallocPhysCost 16) (saB - mallocSlotsCost 16) hbob (by omega) (by omega)
      dsimp only [mdpWpBlock] at h120'
      ipm goal apply by h120'
      ipm frame
  · -- Non-terminating ML-KEM decapsulation discharged via SampleNttExcuseCtx
    have ⟨hpre_ok, hnot_term⟩ :
        pops.bobPreDecapsOk ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kp.ciphertext ourOpkKp = true ∧
        ¬ Kyber1024DecapsTerminates kpkSec := Classical.not_imp.mp hterm
    have hexc : pops.allowSampleNttExcuse := hdec_ok.resolve_right hnot_term
    mdp_sret 29, 17, 2,
      initialize_bob_session_stuck_abi E.hproto hexc (ab 0 + 0x3f0#64) (a.futPtr + 0x658#64)
        (a.ctPtr + 0x90#64) (a.futPtr + 0x398#64) .full dqCt .full
        ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec kp.ciphertext ourOpkKp
        selfSess ourSpkKp paI saI,
      initializeBobSessionStuckSpec, [hu3f0_344, hrec_params, hct_box, hspk_kp, hheap] by
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, rfl, rfl, h3f0_al, h3f0_344, hpre_ok, hnot_term, by omega, by omega⟩
      ipm frame
    ipm intro [pure hFalse]; exact hFalse.elim

/-! ## 3. Composed `get_identity_key_pair` + Bob Session Init (`b97 -> b120 / retPost []`) -/

set_option maxHeartbeats 600000 in
/-- Composes `Front2e.mdp_id_kp_poll_b97` and `mdp_bob_from_b193` (`b97 -> b120 / retPost []`). -/
theorem mdp_ppi_id_kp_and_bob_b97 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) {pa sa : Nat} {idKpFut wB0 wD0 : BitVec 64}
    {dqCt dqLoc dqRem dqIdOwn dqFs : Dfrac} {tree : FsTree} {chIdOwn : DirChanges}
    {lName rName : List (BitVec 8)} {lDev rDev : BitVec 8}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourSpkKp : KeyPair} {ourOpkKp : Option KeyPair} {kpkPub kpkSec : List (BitVec 8)}
    {curr' : Option ProtoSessionData} {Frame : SepProp}
    (ha : MdpArgsValid a)
    (hpa : 200000 + pops.callPhys + sops.keyPollPhys ≤ pa)
    (hsa : 64 + pops.callSlots + sops.keyPollSlots ≤ sa)
    (hkp : pm.kyberPayload = some kp)
    (hdec_ok : pops.allowSampleNttExcuse ∨ Kyber1024DecapsTerminates kpkSec)
    (hbobPre : ∀ ourIk ourIdSk, evalGetIdentityKeyPair tree.entries chIdOwn = some (ourIk, ourIdSk) →
      pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kp.ciphertext ourOpkKp)
    (hv_id : DirValidRead tree [] chIdOwn idKeyPairFileBytes)
    (herr : ∀ (paE saE : Nat),
      (evalGetIdentityKeyPair tree.entries chIdOwn = none ∨
       ∃ ourIk ourIdSk err,
         evalGetIdentityKeyPair tree.entries chIdOwn = some (ourIk, ourIdSk) ∧
         pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
           kp.ciphertext ourOpkKp (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp = .error err) →
      pa - (pops.callPhys + sops.keyPollPhys) ≤ paE →
      sa - (pops.callSlots + sops.keyPollSlots) ≤ saE →
      (PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
       ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
       ptsToUninit (ab 0) 3200 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
       DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
       openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap paE saE ∗ Frame) ⊢ retPost [])
    (hok : ∀ (ourIk : IdentityKey) (ourIdSk : PrivateKey) (bobSd0 : ProtoSessionData)
        (localRegFut : BitVec 64) (paL saL : Nat),
      evalGetIdentityKeyPair tree.entries chIdOwn = some (ourIk, ourIdSk) →
      pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
        kp.ciphertext ourOpkKp (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp = .ok bobSd0 →
      pa - (200000 + pops.callPhys + sops.keyPollPhys) ≤ paL →
      sa - (64 + pops.callSlots + sops.keyPollSlots) ≤ saL →
      (ctx ∗
       ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x70 ∗
       MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗
       ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
       ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
       MdpPpiEnv pl a ∗
       KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
       ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
       ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
       ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
       ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
       ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
       SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd0 ∗
       ptsToU64 (a.futPtr + 0x650#64) .full (a.futPtr + 0x4f8#64) ∗
       ptsToUninit (a.futPtr + 0x658#64) 0xc0 ∗
       KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec ∗
       ptsToUninit (a.futPtr + 0x738#64) 0x50 ∗
       ptsToU64 (a.futPtr + 0x788#64) .full localRegFut ∗
       ptsToU64 (a.futPtr + 0x790#64) .full (pl.atomAddr getLocalRegistrationIdFutVtAtom.id) ∗
       ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗
       BoxedFuture16SelfOwn m.Block localRegFut a.identityStorePtr 0#8 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
       DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
       openatCap ∗ fsTreeOwn dqFs tree ∗
       ptsToUninit (ab 0) 0x90 ∗
       ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
       ptsToUninit (ab 0 + 0x98#64) 0x10 ∗
       ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
       ptsToUninit (ab 0 + 0xb0#64) 8 ∗
       ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
       ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
       ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
       ptsToUninit (ab 0 + 0xd0#64) 8 ∗
       ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
       m.Heap paL saL ∗ Frame) ⊢
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 120
        [.int .w64 localRegFut, .int .w64 (pl.atomAddr getLocalRegistrationIdFutVtAtom.id),
         .int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
         .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
         .int .w64 (a.futPtr + 0x390#64), .int .w64 (a.futPtr + 0x4f2#64)]) :
    (ctx ∗
     ptsToUninit a.pollSretPtr 48 ∗
     ptsToUninit a.futPtr 0x70 ∗
     MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
     SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗
     ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
     ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
     ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
     MdpPpiEnv pl a ∗
     KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
     KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗
     ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗
     ptsToUninit (a.futPtr + 0x490#64) 0x20 ∗
     OptKeyPairAt (a.futPtr + 0x4b0#64) .full ourOpkKp ∗
     ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗
     ptsToUninit (a.futPtr + 0x4f2#64) 1 ∗
     ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
     ptsToU64 (a.futPtr + 0x4f8#64) .full idKpFut ∗
     ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗
     ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
     BoxedFuture16SelfOwn m.Block idKpFut a.identityStorePtr 0#8 ∗
     PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
     CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
     CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
     DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
     openatCap ∗ fsTreeOwn dqFs tree ∗
     ptsToUninit (ab 0) 0x90 ∗
     ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
     ptsToUninit (ab 0 + 0x98#64) 0x10 ∗
     ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
     ptsToU64 (ab 0 + 0xb0#64) .full wB0 ∗
     ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
     ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
     ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
     ptsToU64 (ab 0 + 0xd0#64) .full wD0 ∗
     ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
     m.Heap pa sa ∗ Frame) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 97
      [.int .w64 idKpFut, .int .w64 (pl.atomAddr getIdentityKeyPairFutVtAtom.id),
       .int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
       .int .w64 (a.futPtr + 0x2c8#64), .int .w64 (a.futPtr + 0x390#64),
       .int .w64 (a.futPtr + 0x4f2#64)] := by
  ipm enter as [hctx, hsret, hf0, hargs, hrec, h250, h2c0, h2c1, henv, hspk, hkem,
                hf488, hf490, hopk, hf4f1, hf4f2, hf4f3, hf4f8, hf500, hf508, hbf,
                hpm, hloc, hrem, hdirId, hopen, hfs,
                hu00_90, hs90, hu98_10, hsa8, hsb0, hsb8, hsc0, hsc8, hsd0, hud8, hheap, hframe]
  have h97 := mdp_id_kp_poll_b97 E hab retPost tailPost a (pa := pa) (sa := sa)
    (idKpFut := idKpFut) (wB0 := wB0) (wD0 := wD0)
    (dqIdOwn := dqIdOwn) (dqFs := dqFs) (tree := tree) (chIdOwn := chIdOwn)
    (ourSpkKp := ourSpkKp) (ourOpkKp := ourOpkKp) (kpkPub := kpkPub) (kpkSec := kpkSec) (curr' := curr')
    (Frame := PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
      CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
      CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗ Frame)
    ha (by omega) (by omega) hv_id
    (fun paE saE hid_none hpaE hsaE => by
      ipm enter as [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
      ipm have [e10a, e10b, e10c, e10d] from hyp e10
      ipm goal apply by herr paE saE (Or.inl hid_none) (by omega) (by omega)
      ipm frame)
    (fun ourIk ourIdSk paI saI a0 a1 a2 a3 a4 a5 a6 a63 skHead7 wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55
        hid_some hpaI hsaI hfold_ik hfold_sk => by
      ipm enter as [s01, s02, s03, s04, s05, s06, s07, s08, s09, s10, s11, s12, s13, s14, s15, s16,
                    s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32,
                    s33, s34, s35, s36, s37, s38, s39, s40]
      ipm have [s40a, s40b, s40c, s40d] from hyp s40
      have h193 := mdp_bob_from_b193 E hab retPost tailPost a (paI := paI) (saI := saI)
        (dqCt := dqCt) (dqLoc := dqLoc) (dqRem := dqRem)
        (lName := lName) (rName := rName) (lDev := lDev) (rDev := rDev)
        (pm := pm) (kp := kp) (innerAddrs := innerAddrs)
        (ourIk := ourIk) (ourIdSk := ourIdSk) (ourSpkKp := ourSpkKp) (ourOpkKp := ourOpkKp)
        (kpkPub := kpkPub) (kpkSec := kpkSec) (curr' := curr')
        (Frame := DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ Frame)
        (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4) (a5 := a5) (a6 := a6) (a63 := a63)
        (skHead7 := skHead7) (wMid0 := wMid0) (wMid1 := wMid1) (wMid2 := wMid2)
        (wMid3 := wMid3) (wMid4 := wMid4) (wMid5 := wMid5) (w55 := w55)
        ha (by omega) (by omega) hkp hdec_ok (hbobPre ourIk ourIdSk hid_some) hfold_ik hfold_sk
        (fun paE saE ⟨err, hbob_err⟩ hpaE hsaE => by
          ipm enter as [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
          ipm have [e10a, e10b, e10c, e10d] from hyp e10
          ipm goal apply by herr paE saE (Or.inr ⟨ourIk, ourIdSk, err, hid_some, hbob_err⟩) (by omega) (by omega)
          ipm frame)
        (fun bobSd0 localRegFut paL saL hbob_ok hpaL hsaL => by
          ipm enter as [n01, n02, n03, n04, n05, n06, n07, n08, n09, n10, n11, n12, n13, n14, n15,
                        n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30,
                        n31, n32, n33, n34, n35, n36, n37, n38, n39, n40]
          have h120 := hok ourIk ourIdSk bobSd0 localRegFut paL saL hid_some hbob_ok (by omega) (by omega)
          dsimp only [mdpWpBlock] at h120
          ipm goal apply by h120
          ipm frame)
      dsimp only [mdpWpBlock] at h193
      ipm goal apply by h193
      ipm frame)
  dsimp only [mdpWpBlock] at h97
  ipm goal apply by h97
  ipm frame

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2f
