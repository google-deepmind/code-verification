/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 -- proof-setup: allow-public-import
import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3a
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3b
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3e
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f
import LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams

/-!
# `try_decrypt_with_state<Coins>` End-to-End Proof (`Cli.HandshakeTryDecrypt`)

Assembles Stages 1–4 into `try_decrypt_with_state_hrm_ok` (`tryDecryptWithStateSpec`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk emp ptsTo ptsToU8 ptsToU32
  ptsToU64 ptsToUninit regsOwn StackBelow Reaches emp_sepConj sepConj_emp sepConj_comm sepConj_mono_right
  sepExists_intro sepExists_mono sepImp_mp ptsTo_append ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.AES256 (aes256Dec)
open CryptoGames.CBC (blockToBytesLE bytesToBlock)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ShaCompress ChainKey RatchetState TripleRatchet SignalMessage MessageType MessageKeyGenerator aesCbcDecrypt)
open CryptoVerification.SessionModel (ChainsOk)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrDeps spqrHkdfWith recv recvKeyToSalt? recv_key_valid)
open LibsignalBinary.Generated.Cli (lanon_f338034f43cf1bed19add95adef97012_115Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliHwStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout (messageTypeByte RustVecU8Own RustBoxSliceOwn OptBoxSliceOwn
  PublicKeyAt IdentityKeyAt RatchetStateOwn TripleRatchetOwn ProtoSessionData SessionStructureOwn ProtocolAddressOwn SignalMessageOwn)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (serializeProtocolAddresses MessageKeyGenValOwn ConsumeMessageKeyResultOwn SpqrRecvResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (evalMkgGenerateKeys applyTrProto ratchetConsumeMessageKeySpec_frameX16 ratchetConsumeMessageKeySpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr protocolAddressFmtSpec_frameX16 protocolAddressFmtSpec_frameX30)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (reaches_bind_framed freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30)
open LibsignalBinary.Proofs.Cli.HandshakeBase (tryDecryptWithStateAtom reaches_pure_4th reaches_contradict_false)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (pure_eq_emp reaches_forget_ptsTo reaches_merge_uninit
  ofNat64_toNat ofNat64_eq_zero_iff ofNat64_add_one_ne_zero ptsToU64_pair_eq SimdCsEq simdCsEq_upd simdCsEq_v8_15)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (evalIsSelfSend evalDhRatchetStep evalTryDecryptWithState
  tryDecryptPhysCost tryDecryptSlotsCost tryDecryptWithStateSpec serializeProtocolAddresses_isSome dhRatchetStep_seed_len_lt consumeMessageKey_seed_len_lt)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (TryDecryptLoadedCtx hrm_ctx_try_decrypt_loaded td_ctx_code TryDecSavedGprs)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3a (simdCsEq_call try_decrypt_compute_self_send)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3b (hrm_dealloc_no_refund_ok absorb_pts leBytes128_eq16 readSlice_16_eq)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3e (try_decrypt_stage2)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 (tryDecInnerNeed TryDecErrPost OptVecBufOwn ProtocolAddrFmtOk
  SpqrRecvPanicOk TryDecExitPost errPost_to_exitPost okPost_to_exitPost
  pack_chainKey_2d0 unpack_vecU8_at vecU8_expose_slice split_64_4x16 mkg_tail64_eq try_decrypt_consume_mk_err try_decrypt_spqr_call_5e0)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f (try_decrypt_spqr_err try_decrypt_stage4_post_spqr)
open LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams (spqrRecv_not_invalidParams serviceIdParse_length_le_1048576)

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 protocolAddressFmtSpec_frameX16
  protocolAddressFmtSpec_frameX30 ratchetConsumeMessageKeySpec_frameX16 ratchetConsumeMessageKeySpec_frameX30

local syntax "r_abs" term:max term:max term:max term:max "(" tacticSeq ")" : tactic
local syntax "r_fgt" term:max term:max "(" tacticSeq ")" : tactic
local syntax "r_mrg" term:max term:max term:max term:max : tactic
macro_rules
  | `(tactic| r_abs $b $p $m $n ($hl)) => `(tactic| refine absorb_pts $b $p $m $n (by decide) (by (try simp only [BitVec.add_assoc]); try rfl) (by sep_frame; exact Entails.rfl) (by $hl) ?_)
  | `(tactic| r_fgt $p $n ($hl)) => `(tactic| refine reaches_forget_ptsTo $p $n (by sep_frame; exact Entails.rfl) (by $hl) ?_)
  | `(tactic| r_mrg $b $q $m $n) => `(tactic| refine reaches_merge_uninit $b $m $n (by decide) (by rw [show $b + BitVec.ofNat 64 $m = $q by (try simp only [BitVec.add_assoc]); try rfl]; sep_frame; exact Entails.rfl) ?_)

private def SmRest6Own (block : BitVec 64 → Nat → SepProp) (smPtr : BitVec 64) (dqSm : Dfrac)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad7 : List (BitVec 8)) : SepProp :=
  RustBoxSliceOwn block (smPtr + 0x18#64) dqSm sm.ciphertext ∗ RustBoxSliceOwn block (smPtr + 0x28#64) dqSm sm.serialized ∗
    OptBoxSliceOwn block (smPtr + 0x58#64) dqSm smAddrs ∗ ptsToU32 (smPtr + 0x6c#64) dqSm sm.previousCounter ∗
    ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion ∗ ptsTo (smPtr + 0x71#64) dqSm smPad7

private def Stage4Keep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (statePtr receiverPtr np' : BitVec 64) (dqR dqTape : Dfrac) (sdAfter : ProtoSessionData) (rNm : List (BitVec 8)) (rDv : BitVec 32) (tp' : List (BitVec 8)) : SepProp :=
  SessionStructureOwn m.Block statePtr .full sdAfter ∗ ProtocolAddressOwn m.Block receiverPtr dqR rNm rDv ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl

attribute [local irreducible] SmRest6Own Stage4Keep

private theorem pack_tr_rs2 (block : BitVec 64 → Nat → SepProp) (spF : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) (htop : spF.toNat + 1504 ≤ 2 ^ 64) :
    (RatchetStateOwn block (spF + 0x38#64) .full rs2 ∗ RustVecU8Own block (spF + 0xe8#64) .full tr.pqrState ∗
      IdentityKeyAt (spF + 0x100#64) .full tr.localIdentityKey ∗ IdentityKeyAt (spF + 0x120#64) .full tr.remoteIdentityKey) ⊢
      TripleRatchetOwn block (spF + 0x38#64) .full { tr with ratchet := rs2 } := by
  dsimp only [TripleRatchetOwn]; rw [pure_eq_emp (by bv_omega), emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem pack_sm_rest6 (block : BitVec 64 → Nat → SepProp) (smPtr : BitVec 64) (dqSm : Dfrac)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad7 : List (BitVec 8)) (h120 : smPtr.toNat + 120 ≤ 2 ^ 64) (hp7 : smPad7.length = 7) :
    (RustVecU8Own block smPtr dqSm sm.pqRatchet ∗ PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
      ptsTo (smPtr + 0x68#64) dqSm (leBytes32 sm.counter) ∗ SmRest6Own block smPtr dqSm sm smAddrs smPad7) ⊢ SignalMessageOwn block smPtr dqSm sm smAddrs := by
  unfold SmRest6Own; dsimp only [SignalMessageOwn, ptsToU32]; refine Entails.trans ?_ (sepExists_intro _ smPad7); rw [pure_eq_emp ⟨h120, hp7⟩, emp_sepConj]; sep_perm

private theorem consume_ok_isPanic_eq (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (tr : TripleRatchet (List (BitVec 8))) (rs1 rs2 : RatchetState) (ck : ChainKey) (mkg : MessageKeyGenerator)
    (sd : ProtoSessionData) (sm : SignalMessage) (msgType : MessageType)
    (sNm : List (BitVec 8)) (sDv : BitVec 32) (rNm : List (BitVec 8)) (rDv : BitVec 32) (tape : List (BitVec 8))
    (htr : pops.trExtract sd (evalIsSelfSend sd rNm sNm) = .ok tr)
    (hchain : ((tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some (some ck) ∧ rs1 = tr.ratchet) ∨
      ((tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none ∧ evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs1, ck)))
    (hmk : RatchetState.consumeMessageKey F sm.senderRatchetKey ck sm.counter msgType rs1 = (.ok mkg, rs2)) :
    (recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet).isPanic =
      (evalTryDecryptWithState F K pops sd sm msgType sNm sDv rNm rDv tape).isPanic := by
  have hbody : evalTryDecryptWithState F K pops sd sm msgType sNm sDv rNm rDv tape =
      match recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet with
      | .error (.panic _) => .panic | .error (.err _) => .err
      | .ok spqrOut => match recvKeyToSalt? spqrOut.key with
        | none => .panic
        | some salt =>
          let mks := evalMkgGenerateKeys F (.seed mkg) salt; let serAddrs := serializeProtocolAddresses uuidTryParse sNm sDv rNm rDv
          if !sm.verifyMacWithAddresses F serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey then .err
          else match aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey)) (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext with
            | none => .err
            | some pt =>
              let tr' : TripleRatchet (List (BitVec 8)) := { tr with ratchet := rs2, pqrState := spqrOut.state }
              .ok (pt, { applyTrProto tr' (pops.trSessionAfter sd) with pendingPreKey := none, pendingKyberPreKey := none }) := by
    unfold evalTryDecryptWithState; dsimp only; rw [htr]; dsimp only
    exact hchain.elim (fun ⟨hf, h⟩ => by subst h; simp only [hf, hmk]; rfl) (fun ⟨hf, hd⟩ => by simp only [hf, hd, hmk]; rfl)
  rw [hbody]; cases hs_r : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet with
  | error e => cases e <;> rfl
  | ok spqrOut =>
    have hkv := recv_key_valid (spqrDeps F K) F tr.pqrState sm.pqRatchet hs_r
    dsimp only; rw [(Option.some_get hkv).symm]; dsimp only; split <;> [rfl; split <;> rfl]

private theorem dhRatchetStep_mfj_eq {pops : CliProtocolModelOps} {rs rs' : RatchetState}
    {theirEk : CryptoGames.LibsignalSession.PublicKey} {tape : List (BitVec 8)} {ck : ChainKey}
    (hdh : evalDhRatchetStep pops rs theirEk tape = some (rs', ck)) :
    rs'.maxForwardJumps = rs.maxForwardJumps := by
  unfold evalDhRatchetStep at hdh
  cases hsc : rs.senderChain with
  | none => rw [hsc] at hdh; nomatch hdh
  | some oldSc =>
    rw [hsc] at hdh; dsimp only at hdh
    cases hc1 : pops.createChainEval (keyToBytes32 rs.rootKey) theirEk oldSc.ratchetKey.privateKey with
    | error _ => rw [hc1] at hdh; nomatch hdh
    | ok p1 =>
      rcases p1 with ⟨rk1Bs, recvCk⟩; rw [hc1] at hdh; dsimp only at hdh
      by_cases h32 : (tape.take 32).length = 32
      · rw [dite_eq_left h32] at hdh
        cases hc2 : pops.createChainEval rk1Bs theirEk _ with
        | error _ => rw [hc2] at hdh; nomatch hdh
        | ok p2 => rcases p2 with ⟨_, _⟩; rw [hc2] at hdh; injection hdh with hp; exact congrArg (RatchetState.maxForwardJumps ∘ Prod.fst) hp.symm
      · rw [dite_eq_right h32] at hdh; nomatch hdh

private def Stage4Facts (_F : ShaCompress) (_K : MlKem) (pops : CliProtocolModelOps) (rb0 : MachineRegs)
    (sretPtr senderPtr smPtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8))) (rs1 : RatchetState) (ck : ChainKey)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (smPad7 sNm rNm tape : List (BitVec 8)) (sDv rDv : BitVec 32) : Prop :=
  1504 ≤ rb0.sp.toNat ∧ (rb0.sp - 0x5e0#64).toNat % 16 = 0 ∧ (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64 ∧
    sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ senderPtr ≠ 0#64 ∧ smPtr ≠ 0#64 ∧ smPtr.toNat % 8 = 0 ∧ smPtr.toNat + 120 ≤ 2 ^ 64 ∧
    smPad7.length = 7 ∧ (serializeProtocolAddresses uuidTryParse sNm sDv rNm rDv).isSome = true ∧
    tr.pqrState.length ≤ 300000 ∧ sm.pqRatchet.length ≤ 2097152 ∧
    8 ≤ sm.serialized.length ∧ sm.serialized.length < 2 ^ 58 ∧ smAddrs = sm.addresses ∧
    ChainsOk rs1 ∧ rs1.maxForwardJumps ≤ 25000 ∧ sm.ciphertext.length ≤ MAX_MALLOC_REQ ∧
    pops.trPqrValid tr.pqrState ∧
    pops.trExtract sd (evalIsSelfSend sd rNm sNm) = .ok tr ∧
    (((tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some (some ck) ∧ rs1 = tr.ratchet) ∨
      ((tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none ∧ evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs1, ck)))

set_option maxHeartbeats 400000 in set_option maxRecDepth 65536 in
private theorem try_decrypt_stage4_spqr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp) (physAvail slotsAvail pa2 sa2 mkgCap : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ TryDecryptLoadedCtx pl) (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hspqr_panic : SpqrRecvPanicOk onExit pl ctx m F K pops abortPre) (rb0 rbF : MachineRegs)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr np' mkgPtr : BitVec 64) (pad4W msgTypeW32 : BitVec 32)
    (dqS dqR dqSm dqTape : Dfrac) (tail52 : List (BitVec 8)) (tr : TripleRatchet (List (BitVec 8))) (rs1 rs2 : RatchetState)
    (ck : ChainKey) (mkg : MessageKeyGenerator) (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (smPad7 sNm rNm tape tp' : List (BitVec 8)) (msgType : MessageType) (sessType : BitVec 64) (sDv rDv : BitVec 32)
    (hf4 : Stage4Facts F K pops rb0 sretPtr senderPtr smPtr tr rs1 ck sd sm smAddrs smPad7 sNm rNm tape sDv rDv)
    (ht52 : tail52.length = 52) (hmkg_le : mkg.seed.length ≤ mkgCap) (hmkg_63 : mkgCap < 2 ^ 63) (hmkg_nz : mkgPtr ≠ 0#64)
    (hmkg_bnd : mkgPtr.toNat + mkgCap ≤ 2 ^ 64) (hmkg_seed : mkg.seed.length < 2 ^ 61)
    (hpan_eq : (recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet).isPanic = (evalTryDecryptWithState F K pops sd sm msgType sNm sDv rNm rDv tape).isPanic)
    (hpa2 : pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length ≤ pa2)
    (hsa2 : pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length ≤ sa2)
    (hpa_rem2 : physAvail - (pops.consumeMkPhys + 5 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa2)
    (hsa_rem2 : slotsAvail - (pops.consumeMkSlots + 5 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa2)
    (hmk : RatchetState.consumeMessageKey F sm.senderRatchetKey ck sm.counter msgType rs1 = (.ok mkg, rs2))
    (hf_sp : rbF.sp = rb0.sp - 0x5e0#64) (hf_29 : rbF.x29 = (rb0.sp - 0x5e0#64) + 0x580#64) (hf_19 : rbF.x19 = sretPtr)
    (hf_20 : rbF.x20 = (rb0.sp - 0x5e0#64) + 0x140#64) (hf_21 : rbF.x21 = statePtr) (hf_22 : rbF.x22 = smPtr)
    (hf_23 : rbF.x23 = (rb0.sp - 0x5e0#64) + 0x500#64) (hf_24 : rbF.x24 = 1#64) (hf_25 : rbF.x25 = (rb0.sp - 0x5e0#64) + 0x190#64)
    (hf_26 : rbF.x26.truncate 32 = pad4W) (hf_simd : SimdCsEq rb0 rbF) :
    let spF := rb0.sp - 0x5e0#64; let raw64 := (leBytes64 (BitVec.ofNat 64 mkg.seed.length) ++ leBytes32 mkg.counter) ++ tail52
    let res := evalTryDecryptWithState F K pops sd sm msgType sNm sDv rNm rDv tape
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x5cc#64)
      (ctx ∗ regsOwn rbF ∗ StackBelow spF (tryDecInnerNeed m pops) ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0x10 ∗ ptsTo (spF + 0x10#64) .full (leBytes64 mkgPtr) ∗ ptsToUninit (spF + 0x18#64) 4 ∗
        ptsTo (spF + 0x1c#64) .full (leBytes32 msgTypeW32) ∗ ptsTo (spF + 0x20#64) .full (leBytes64 receiverPtr) ∗
        ptsTo (spF + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 mkgCap)) ∗ ptsTo (spF + 0x30#64) .full (leBytes64 senderPtr) ∗
        RatchetStateOwn m.Block (spF + 0x38#64) .full rs2 ∗ RustVecU8Own m.Block (spF + 0xe8#64) .full tr.pqrState ∗
        IdentityKeyAt (spF + 0x100#64) .full tr.localIdentityKey ∗ IdentityKeyAt (spF + 0x120#64) .full tr.remoteIdentityKey ∗
        ptsToUninit (spF + 0x140#64) 0x310 ∗ ptsTo (spF + 0x450#64) .full (raw64.take 16) ∗
        ptsTo (spF + 0x460#64) .full ((raw64.drop 16).take 16) ∗ ptsTo (spF + 0x470#64) .full ((raw64.drop 32).take 16) ∗
        ptsTo (spF + 0x480#64) .full (raw64.drop 48) ∗ ptsToUninit (spF + 0x490#64) 0x70 ∗ ptsToUninit (spF + 0x500#64) 0x30 ∗
        ptsToUninit (spF + 0x530#64) 0x50 ∗ OptVecBufOwn m.Block mkgPtr mkgCap mkg.seed ∗ TryDecSavedGprs spF rb0 ∗
        ProtocolAddressOwn m.Block senderPtr dqS sNm sDv ∗ RustVecU8Own m.Block smPtr dqSm sm.pqRatchet ∗
        PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗ ptsTo (smPtr + 0x68#64) dqSm (leBytes32 sm.counter) ∗
        SmRest6Own m.Block smPtr dqSm sm smAddrs smPad7 ∗ Stage4Keep m statePtr receiverPtr np' dqR dqTape (pops.trSessionAfter sd) rNm rDv tp' ∗
        m.Heap pa2 sa2 ∗ (if res.isPanic then abortPre else emp))
      (TryDecExitPost m F K pops abortPre rb0 sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
        dqS dqR dqSm dqTape sd sm smAddrs msgType sessType sNm sDv rNm rDv tape physAvail slotsAvail) := by
  intro spF raw64 res
  have ⟨hsp_bound, hsp_al, hsp_top, hsret48, hsend_nz, hsm_nz, hsm_al, hsm120, hsmPad7, hser_some, hpqr_len, hmsg_pq_len, hsm_ser_lo, hsm_ser_hi, hsm_addrs, _, _, hct_max, hpqr_val, htr, hchain⟩ := hf4
  rw [show rb0.sp - 1504#64 = spF from rfl] at *; have h64 : raw64.length = 64 := by simp [raw64, ht52]
  have hq0 : (raw64.take 16).length = 16 := by simp [h64]
  have hq1 : ((raw64.drop 16).take 16).length = 16 := by simp [h64]
  have hq2 : ((raw64.drop 32).take 16).length = 16 := by simp [h64]
  have hq3 : (raw64.drop 48).length = 16 := by simp [h64]
  have hrF : rbF = { rbF with sp := spF, x29 := spF + 0x580#64, x19 := sretPtr, x20 := spF + 0x140#64,
                              x21 := statePtr, x22 := smPtr, x23 := spF + 0x500#64, x24 := 1#64, x25 := spF + 0x190#64 } := by
    cases rbF; dsimp only at hf_sp hf_29 hf_19 hf_20 hf_21 hf_22 hf_23 hf_24 hf_25 ⊢; rw [hf_sp, hf_29, hf_19, hf_20, hf_21, hf_22, hf_23, hf_24, hf_25]
  rw [congrArg regsOwn hrF]; dsimp only [tryDecInnerNeed]; sym_steps to 0x5e0; sym_bind_regs rb5e0
  have h580_sub : (spF + 0x580#64) - 0x80#64 = spF + 0x500#64 := by bv_omega
  unfold Stage4Keep CliHwStorageInv
  refine Reaches.mono_pre (by dsimp only [tryDecInnerNeed]; sep_frame; exact Entails.rfl)
    (try_decrypt_spqr_call_5e0 m F K pops abortPre pa2 sa2 hpl hcode pext hspqr_panic rb5e0 spF smPtr dqSm tr.pqrState sm.pqRatchet
      res.isPanic _ _ hsp_al hsp_top hsm_nz hsm_al (by omega) hpqr_len hpqr_val hmsg_pq_len (by omega) (by omega) rfl rfl rfl
      (by dsimp [rb5e0]; exact h580_sub) hpan_eq fun hnp_s _ rbSpqr pa3 sa3 hcsS hspS hpa3 hsa3 => ?_)
  have hs_spqr := simdCsEq_call (simdCsEq_upd hf_simd rfl) hcsS; have h26S : rbSpqr.x26.truncate 32 = pad4W := hcsS.x26_eq ▸ hf_26
  refine reaches_apply_sub (pack_sm_rest6 m.Block smPtr dqSm sm smAddrs smPad7 hsm120 hsmPad7) (by sep_frame; exact Entails.rfl) ?_
  have hrS : rbSpqr = { rbSpqr with sp := spF, x29 := spF + 0x580#64, x19 := sretPtr, x20 := spF + 0x140#64, x21 := statePtr, x22 := smPtr,
                                    x23 := spF + 0x500#64, x24 := 1#64, x25 := spF + 0x190#64, x27 := spF + 0x38#64, x28 := spF + 0x500#64 } := by
    have h29 := hcsS.x29_eq; have h19 := hcsS.x19_eq; have h20 := hcsS.x20_eq; have h21 := hcsS.x21_eq; have h22 := hcsS.x22_eq
    have h23 := hcsS.x23_eq; have h24 := hcsS.x24_eq; have h25 := hcsS.x25_eq; have h27 := hcsS.x27_eq
    have h28 : rbSpqr.x28 = spF + 0x500#64 := hcsS.x28_eq.trans h580_sub; dsimp [rb5e0] at h29 h19 h20 h21 h22 h23 h24 h25 h27
    cases rbSpqr; dsimp only at hspS h29 h19 h20 h21 h22 h23 h24 h25 h27 h28 ⊢; rw [hspS, h29, h19, h20, h21, h22, h23, h24, h25, h27, h28]
  rw [congrArg regsOwn hrS]; dsimp only [tryDecInnerNeed]
  cases hspqr : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet with
  | error spqrE =>
    cases spqrE with
    | panic _ => exfalso; rw [hspqr] at hnp_s; exact hnp_s rfl
    | err spqrErr =>
      have hres_se : res = .err := by
        dsimp only [res]; unfold evalTryDecryptWithState; dsimp only; rw [htr]; dsimp only
        exact hchain.elim (fun ⟨hf, h⟩ => by subst h; simp [hf, hmk, hspqr]) (fun ⟨hf, hd⟩ => by simp [hf, hd, hmk, hspqr])
      dsimp only [SpqrRecvResultOwn]; sym_open_inv as ⟨tail16, _, ht16⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]; dsimp only [ptsToU64]
      sym_steps to 0x5ec; sym_branch; r_fgt (spF + 0x20#64) 8 (rfl); r_fgt (spF + 0x30#64) 8 (rfl)
      r_abs (spF + 0x140#64) (spF + 0x450#64) 0x310 16 (exact hq0); r_abs (spF + 0x140#64) (spF + 0x460#64) 0x320 16 (exact hq1)
      r_abs (spF + 0x140#64) (spF + 0x470#64) 0x330 16 (exact hq2); r_abs (spF + 0x140#64) (spF + 0x480#64) 0x340 16 (exact hq3)
      r_mrg (spF + 0x140#64) (spF + 0x490#64) 0x350 0x70; r_abs (spF + 0x140#64) (spF + 0x500#64) 0x3c0 8 (rfl)
      r_fgt (spF + 0x520#64) 16 (exact ht16); r_mrg (spF + 0x520#64) (spF + 0x530#64) 16 0x50
      refine reaches_apply_sub (pack_tr_rs2 m.Block spF tr rs2 hsp_top) (by sep_frame; exact Entails.rfl) ?_; sym_bind_regs rbSe
      exact Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU32, OptVecBufOwn, tryDecInnerNeed, CliHwStorageInv]; sep_frame)
        (try_decrypt_spqr_err m F K pops pa3 sa3 hpl hctx hcode hrt hm pext rb0 rbSe sretPtr mkgPtr mkgCap msgTypeW32 spqrErr mkg.seed { tr with ratchet := rs2 }
          (SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗ ProtocolAddressOwn m.Block senderPtr dqS sNm sDv ∗
            ProtocolAddressOwn m.Block receiverPtr dqR rNm rDv ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl) _
          hsp_bound hsp_al hsp_top hsret48 (spqrRecv_not_invalidParams F K tr.pqrState sm.pqRatchet hspqr) (by omega) (by omega) hmkg_le hmkg_63 hmkg_nz hmkg_bnd rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hs_spqr rfl)
          (fun pa' sa' hpa' hsa' => errPost_to_exitPost hres_se (by unfold tryDecryptPhysCost; omega) (by unfold tryDecryptSlotsCost; omega)))
  | ok spqrOut =>
    dsimp only [SpqrRecvResultOwn]; sym_open_inv as ⟨_⟩
    refine reaches_apply_sub (unpack_vecU8_at m.Block (spF + 0x500#64) spqrOut.state) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨spqrCap, spqrPtr, hspqr_le, hspqr_63, hspqr_nz, hspqr_bnd⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; dsimp only [ptsToU64]; sym_steps to 0x5ec; sym_branch hbr_se
    · rw [ofNat64_add_one_ne_zero hspqr_63] at hbr_se; cases hbr_se
    · have hkv := recv_key_valid (spqrDeps F K) F tr.pqrState sm.pqRatchet hspqr
      let salt := Option.get _ hkv; have hsalt : recvKeyToSalt? spqrOut.key = some salt := (Option.some_get hkv).symm
      have heval_base : evalTryDecryptWithState F K pops sd sm msgType sNm sDv rNm rDv tape =
          let mks := evalMkgGenerateKeys F (.seed mkg) salt; let serAddrs := serializeProtocolAddresses uuidTryParse sNm sDv rNm rDv
          if !sm.verifyMacWithAddresses F serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey then .err
          else match aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey)) (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext with
            | none => .err | some pt =>
              let tr' : TripleRatchet (List (BitVec 8)) := { tr with ratchet := rs2, pqrState := spqrOut.state }
              .ok (pt, { applyTrProto tr' (pops.trSessionAfter sd) with pendingPreKey := none, pendingKyberPreKey := none }) := by
        unfold evalTryDecryptWithState; dsimp only; rw [htr]; dsimp only
        exact hchain.elim (fun ⟨hf, h⟩ => by subst h; simp only [hf, hmk, hspqr, hsalt]; rfl) (fun ⟨hf, hd⟩ => by simp only [hf, hd, hmk, hspqr, hsalt]; rfl)
      sym_bind_regs rb5f0
      exact Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU32, OptVecBufOwn, tryDecInnerNeed]; sep_frame)
        (try_decrypt_stage4_post_spqr m F K pops pa3 sa3 hpl hctx hcode hrt hm pext rb0 rb5f0 sretPtr statePtr senderPtr receiverPtr smPtr
          mkgPtr spqrPtr mkgCap spqrCap pad4W msgTypeW32 dqS dqR dqSm tail52 tr rs2 mkg spqrOut salt sd sm smAddrs sNm sDv rNm rDv (CoinsState pl dqTape np' tp' ∗ SpqrOnceStorageInv pl) _
          hsp_bound hsp_al hsp_top hsret48 hsend_nz ht52 hmkg_le hmkg_63 hmkg_nz hmkg_bnd hmkg_seed hsalt hser_some hct_max hsm_ser_lo hsm_ser_hi hsm_addrs
          (by omega) (by omega) hspqr_le hspqr_63 hspqr_nz hspqr_bnd rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp [rb5f0]; exact h26S) rfl rfl (simdCsEq_upd hs_spqr rfl)
          (fun herr pa' sa' hpa' hsa' pc' => Entails.trans (by dsimp only [TryDecErrPost, CliHwStorageInv]; refine sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))); sep_perm)
            (errPost_to_exitPost (pa' := pa') (sa' := sa') (sdErr := pops.trSessionAfter sd) (np' := np') (tp' := tp') (by rw [heval_base]; rcases herr with hm | ⟨hm, hd⟩ <;> simp [hm]; rw [hd])
              (by unfold tryDecryptPhysCost; omega) (by unfold tryDecryptSlotsCost; omega) pc'))
          (fun pt pa' sa' hm hd hpa' hsa' => okPost_to_exitPost (np' := np') (tp' := tp') (by rw [heval_base]; simp [hm, hd])
            (by unfold tryDecryptPhysCost; omega) (by unfold tryDecryptSlotsCost; omega)))

set_option maxHeartbeats 400000 in set_option maxRecDepth 65536 in
private theorem try_decrypt_stage4_mkg_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp) (physAvail slotsAvail pa2 sa2 fmtCap : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ TryDecryptLoadedCtx pl) (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hspqr_panic : SpqrRecvPanicOk onExit pl ctx m F K pops abortPre) (rb0 rbMk : MachineRegs)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr np' fmtPtr : BitVec 64) (msgTypeW32 : BitVec 32)
    (dqS dqR dqSm dqTape : Dfrac) (fmtBytes : List (BitVec 8)) (tr : TripleRatchet (List (BitVec 8))) (rs1 rs2 : RatchetState)
    (ck : ChainKey) (mkg : MessageKeyGenerator) (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (smPad7 sNm rNm tape tp' : List (BitVec 8)) (msgType : MessageType) (sessType : BitVec 64) (sDv rDv : BitVec 32)
    (hf4 : Stage4Facts F K pops rb0 sretPtr senderPtr smPtr tr rs1 ck sd sm smAddrs smPad7 sNm rNm tape sDv rDv)
    (hfmt_le : fmtBytes.length ≤ fmtCap) (hfmt_63 : fmtCap < 2 ^ 63) (hfmt_nz : fmtPtr ≠ 0#64) (hfmt_bnd : fmtPtr.toNat + fmtCap ≤ 2 ^ 64)
    (hseed1 : ∀ rc ∈ rs1.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61)
    (hpa2 : pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length ≤ pa2)
    (hsa2 : pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length ≤ sa2)
    (hpa_rem2 : physAvail - (pops.consumeMkPhys + 5 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa2)
    (hsa_rem2 : slotsAvail - (pops.consumeMkSlots + 5 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa2)
    (hmk : RatchetState.consumeMessageKey F sm.senderRatchetKey ck sm.counter msgType rs1 = (.ok mkg, rs2))
    (hm_sp : rbMk.sp = rb0.sp - 0x5e0#64) (hm_29 : rbMk.x29 = (rb0.sp - 0x5e0#64) + 0x580#64) (hm_19 : rbMk.x19 = sretPtr)
    (hm_20 : rbMk.x20 = (rb0.sp - 0x5e0#64) + 0x140#64) (hm_21 : rbMk.x21 = statePtr) (hm_22 : rbMk.x22 = smPtr)
    (hm_23 : rbMk.x23 = (rb0.sp - 0x5e0#64) + 0x500#64) (hm_25 : rbMk.x25 = (rb0.sp - 0x5e0#64) + 0x190#64)
    (hm_27 : rbMk.x27 = fmtPtr) (hm_28 : rbMk.x28 = BitVec.ofNat 64 fmtCap) (hm_simd : SimdCsEq rb0 rbMk) :
    let spF := rb0.sp - 0x5e0#64; let res := evalTryDecryptWithState F K pops sd sm msgType sNm sDv rNm rDv tape
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x470#64)
      (ctx ∗ regsOwn rbMk ∗ StackBelow spF (tryDecInnerNeed m pops) ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0x1c ∗ ptsTo (spF + 0x1c#64) .full (leBytes32 msgTypeW32) ∗
        ptsTo (spF + 0x20#64) .full (leBytes64 receiverPtr) ∗ ptsTo (spF + 0x28#64) .full (leBytes32 sm.counter) ∗
        ptsToUninit (spF + 0x2c#64) 4 ∗ ptsTo (spF + 0x30#64) .full (leBytes64 senderPtr) ∗
        RatchetStateOwn m.Block (spF + 0x38#64) .full rs2 ∗ RustVecU8Own m.Block (spF + 0xe8#64) .full tr.pqrState ∗
        IdentityKeyAt (spF + 0x100#64) .full tr.localIdentityKey ∗ IdentityKeyAt (spF + 0x120#64) .full tr.remoteIdentityKey ∗
        ptsToUninit (spF + 0x140#64) 0x50 ∗ ConsumeMessageKeyResultOwn m.Block (spF + 0x190#64) .full (.ok (.seed mkg)) ∗
        ptsToUninit (spF + 0x1e8#64) 0x398 ∗ OptVecBufOwn m.Block fmtPtr fmtCap fmtBytes ∗ TryDecSavedGprs spF rb0 ∗
        ProtocolAddressOwn m.Block senderPtr dqS sNm sDv ∗ RustVecU8Own m.Block smPtr dqSm sm.pqRatchet ∗
        PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗ ptsTo (smPtr + 0x68#64) dqSm (leBytes32 sm.counter) ∗
        SmRest6Own m.Block smPtr dqSm sm smAddrs smPad7 ∗ Stage4Keep m statePtr receiverPtr np' dqR dqTape (pops.trSessionAfter sd) rNm rDv tp' ∗
        m.Heap pa2 sa2 ∗ (if res.isPanic then abortPre else emp))
      (TryDecExitPost m F K pops abortPre rb0 sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
        dqS dqR dqSm dqTape sd sm smAddrs msgType sessType sNm sDv rNm rDv tape physAvail slotsAvail) := by
  intro spF res; rw [show rb0.sp - 1504#64 = spF from rfl] at *
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htr, hchain⟩ := hf4
  have _ := hfmt_nz; have _ := hfmt_bnd; have hven5c8 := hpl.no_veneers tryDecryptWithStateAtom.id 0x5c8
  have hrMk : rbMk = { rbMk with sp := spF, x29 := spF + 0x580#64, x19 := sretPtr, x20 := spF + 0x140#64, x21 := statePtr,
                                 x22 := smPtr, x23 := spF + 0x500#64, x25 := spF + 0x190#64, x27 := fmtPtr, x28 := BitVec.ofNat 64 fmtCap } := by
    cases rbMk; dsimp only at hm_sp hm_29 hm_19 hm_20 hm_21 hm_22 hm_23 hm_25 hm_27 hm_28 ⊢; rw [hm_sp, hm_29, hm_19, hm_20, hm_21, hm_22, hm_23, hm_25, hm_27, hm_28]
  rw [congrArg regsOwn hrMk]; have hmkg_seed := consumeMessageKey_seed_len_lt F sm.senderRatchetKey ck sm.counter msgType hseed1 hmk
  have hpan_eq := consume_ok_isPanic_eq F K pops tr rs1 rs2 ck mkg sd sm msgType sNm sDv rNm rDv tape htr hchain hmk
  dsimp only [tryDecInnerNeed, ConsumeMessageKeyResultOwn, MessageKeyGenValOwn]; sym_open_inv as ⟨pad4, tail52, _, _, hp4, ht52⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; refine reaches_apply_sub (unpack_vecU8_at m.Block (spF + 0x198#64) mkg.seed) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨mkgCap, mkgPtr, hmkg_le, hmkg_63, hmkg_nz, hmkg_bnd⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  let pad4W := word32OfBytesLE pad4 0; have hp4_eq : pad4 = leBytes32 pad4W := by symm; dsimp [pad4W]; rw [Carbon.Pure.leBytes32_word32OfBytesLE (by simp [hp4])]; simp [hp4]
  rw [hp4_eq]; let raw64 := (leBytes64 (BitVec.ofNat 64 mkg.seed.length) ++ leBytes32 mkg.counter) ++ tail52
  have h64 : raw64.length = 64 := by simp [raw64, ht52]
  have hq0 : (raw64.take 16).length = 16 := by simp [h64]
  have hq1 : ((raw64.drop 16).take 16).length = 16 := by simp [h64]
  have hq2 : ((raw64.drop 32).take 16).length = 16 := by simp [h64]
  have hq3 : (raw64.drop 48).length = 16 := by simp [h64]
  have hmkg_hdr := ptsToU64_pair_eq (spF + 0x198#64) (BitVec.ofNat 64 mkgCap) mkgPtr; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmkg_hdr
  have hmkg_t := (mkg_tail64_eq spF mkg.seed.length mkg.counter ht52).trans (split_64_4x16 (spF + 0x1a8#64) h64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmkg_t
  sep_rw [Entails.of_eq hmkg_hdr, Entails.of_eq hmkg_t]
  have hs_sp1c : ptsToUninit spF 0x1c = (ptsToUninit spF 0x10 ∗ ptsToUninit (spF + 0x10#64) 8 ∗ ptsToUninit (spF + 0x18#64) 4) := by
    rw [show (0x1c : Nat) = 0x10 + (8 + 4) from rfl]; (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  r_fgt (spF + 0x28#64) 4 (rfl); r_mrg (spF + 0x28#64) (spF + 0x2c#64) 4 4
  have hs_1e8 : ptsToUninit (spF + 0x1e8#64) 0x398 = (ptsToUninit (spF + 0x1e8#64) 0x268 ∗ ptsToUninit (spF + 0x450#64) 32 ∗
      ptsToUninit (spF + 0x470#64) 32 ∗ ptsToUninit (spF + 0x490#64) 0x70 ∗ ptsToUninit (spF + 0x500#64) 32 ∗
      ptsToUninit (spF + 0x520#64) 0x10 ∗ ptsToUninit (spF + 0x530#64) 0x50) := by
    rw [show (0x398 : Nat) = 0x268 + (32 + (32 + (0x70 + (32 + (0x10 + 0x50))))) from rfl]; (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hs_sp1c, Entails.of_eq hs_1e8]; dsimp only [ptsToU32]
  sym_steps to 0x478; sym_branch; sym_steps to 0x5b8
  rw [readSlice_16_eq hq0, readSlice_16_eq hq1, readSlice_16_eq hq2, readSlice_16_eq hq3, leBytes128_eq16 hq0, leBytes128_eq16 hq1, leBytes128_eq16 hq2, leBytes128_eq16 hq3]
  have hs_450 := ptsTo_append (addr := spF + 0x450#64) (dq := .full) (bs1 := raw64.take 16) (bs2 := (raw64.drop 16).take 16) (by simp [hq0, hq1])
  have hs_470 := ptsTo_append (addr := spF + 0x470#64) (dq := .full) (bs1 := (raw64.drop 32).take 16) (bs2 := raw64.drop 48) (by simp [hq2, hq3])
  rw [hq0, show (spF + 0x450#64) + 16#64 = spF + 0x460#64 by bv_omega] at hs_450
  rw [hq2, show (spF + 0x470#64) + 16#64 = spF + 0x480#64 by bv_omega] at hs_470
  sep_rw [Entails.of_eq hs_450, Entails.of_eq hs_470]
  r_abs (spF + 0x140#64) (spF + 0x190#64) 0x50 4 (rfl); r_abs (spF + 0x140#64) (spF + 0x194#64) 0x54 4 (rfl)
  r_abs (spF + 0x140#64) (spF + 0x198#64) 0x58 16 (rfl); r_abs (spF + 0x140#64) (spF + 0x1a8#64) 0x68 16 (exact hq0)
  r_abs (spF + 0x140#64) (spF + 0x1b8#64) 0x78 16 (exact hq1); r_abs (spF + 0x140#64) (spF + 0x1c8#64) 0x88 16 (exact hq2)
  r_abs (spF + 0x140#64) (spF + 0x1d8#64) 0x98 16 (exact hq3); r_mrg (spF + 0x140#64) (spF + 0x1e8#64) 0xa8 0x268
  r_fgt (spF + 0x500#64) 32 (simp [hq0, hq1]); r_mrg (spF + 0x500#64) (spF + 0x520#64) 32 0x10
  sym_branch hfmt0
  · have hc0 := (ofNat64_eq_zero_iff (by omega)).mp hfmt0; subst hc0; dsimp only [OptVecBufOwn]; simp only [↓reduceIte, emp_sepConj]; sym_bind_regs rbF
    exact Reaches.mono_pre (by dsimp only [OptVecBufOwn, tryDecInnerNeed, res]; sep_frame)
      (try_decrypt_stage4_spqr m F K pops abortPre physAvail slotsAvail pa2 sa2 mkgCap hpl hctx hcode hrt hm pext hspqr_panic
        rb0 rbF sretPtr statePtr senderPtr receiverPtr smPtr nextPtr np' mkgPtr pad4W msgTypeW32 dqS dqR dqSm dqTape tail52 tr rs1 rs2
        ck mkg sd sm smAddrs smPad7 sNm rNm tape tp' msgType sessType sDv rDv hf4 ht52 hmkg_le hmkg_63 hmkg_nz hmkg_bnd hmkg_seed
        hpan_eq hpa2 hsa2 hpa_rem2 hsa_rem2 hmk rfl rfl (by dsimp [rbF]) (by dsimp [rbF]) (by dsimp [rbF]) (by dsimp [rbF])
        (by dsimp [rbF]) rfl (by dsimp [rbF]) (by dsimp [rbF]; bv_omega) (simdCsEq_v8_15 hm_simd))
  · have hc_ne : fmtCap ≠ 0 := fun h0 => by subst h0; simp at hfmt0
    dsimp only [OptVecBufOwn]; simp only [hc_ne, ↓reduceIte]; sym_steps to 0x5c8; r_fgt fmtPtr fmtBytes.length (rfl)
    refine reaches_merge_uninit fmtPtr fmtBytes.length (fmtCap - fmtBytes.length) (by omega) (by sep_frame; exact Entails.rfl) ?_
    rw [Nat.add_sub_of_le hfmt_le]; have htn : (BitVec.ofNat 64 fmtCap).toNat = fmtCap := ofNat64_toNat (by omega)
    sym_call (hrm_dealloc_no_refund_ok m fmtPtr fmtCap pa2 sa2 hpl hrt hm)
    have hs_fr := simdCsEq_call (simdCsEq_v8_15 hm_simd) ‹CalleeSavedPreserved _ _›; sym_bind_regs rbF
    exact Reaches.mono_pre (by dsimp only [OptVecBufOwn, tryDecInnerNeed, res]; sep_frame)
      (try_decrypt_stage4_spqr m F K pops abortPre physAvail slotsAvail pa2 sa2 mkgCap hpl hctx hcode hrt hm pext hspqr_panic
        rb0 rbF sretPtr statePtr senderPtr receiverPtr smPtr nextPtr np' mkgPtr pad4W msgTypeW32 dqS dqR dqSm dqTape tail52 tr rs1 rs2
        ck mkg sd sm smAddrs smPad7 sNm rNm tape tp' msgType sessType sDv rDv hf4 ht52 hmkg_le hmkg_63 hmkg_nz hmkg_bnd hmkg_seed
        hpan_eq hpa2 hsa2 hpa_rem2 hsa_rem2 hmk rfl (by dsimp [rbF]) (by dsimp [rbF]) (by dsimp [rbF]) (by dsimp [rbF]) (by dsimp [rbF])
        (by dsimp [rbF]) (by dsimp [rbF]) (by dsimp [rbF]) (by dsimp [rbF]; bv_omega) hs_fr)

set_option maxHeartbeats 400000 in set_option maxRecDepth 65536 in
private theorem try_decrypt_stage4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp) (physAvail slotsAvail pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ TryDecryptLoadedCtx pl) (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hfmt_ok : ProtocolAddrFmtOk onExit pl ctx m pops) (hspqr_panic : SpqrRecvPanicOk onExit pl ctx m F K pops abortPre)
    (rb0 rb4 : MachineRegs) (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr np' : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (rs1 : RatchetState) (ck : ChainKey)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (smPad7 sNm rNm tape tp' : List (BitVec 8)) (msgType : MessageType) (sessType : BitVec 64) (sDv rDv : BitVec 32)
    (hf4 : Stage4Facts F K pops rb0 sretPtr senderPtr smPtr tr rs1 ck sd sm smAddrs smPad7 sNm rNm tape sDv rDv) (_hsnd_len : sNm.length < 2 ^ 30)
    (hseed1 : ∀ rc ∈ rs1.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61)
    (hpa_need : pops.consumeMkPhys + pops.spqrRecvPhys + 3 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length ≤ pa)
    (hsa_need : pops.consumeMkSlots + pops.spqrRecvSlots + 3 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length ≤ sa)
    (hpa_rem : physAvail - (4 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa)
    (hsa_rem : slotsAvail - (4 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa)
    (hsp : rb4.sp = rb0.sp - 0x5e0#64) (hx29 : rb4.x29 = (rb0.sp - 0x5e0#64) + 0x580#64) (hx11 : rb4.x11 = (rb0.sp - 0x5e0#64) + 0x2c0#64)
    (hx19 : rb4.x19 = sretPtr) (hx20 : rb4.x20 = (rb0.sp - 0x5e0#64) + 0x140#64) (hx21 : rb4.x21 = statePtr) (hx22 : rb4.x22 = smPtr)
    (hx23 : rb4.x23 = (rb0.sp - 0x5e0#64) + 0x500#64) (hx24 : rb4.x24.truncate 8 = messageTypeByte msgType)
    (hx25 : rb4.x25 = (rb0.sp - 0x5e0#64) + 0x190#64) (hx28 : leBytes32 (rb4.x28.truncate 32) = ((keyToBytes32 ck.key).drop 16).take 4) (hsimd : SimdCsEq rb0 rb4) :
    let spF := rb0.sp - 0x5e0#64; let res := evalTryDecryptWithState F K pops sd sm msgType sNm sDv rNm rDv tape
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x3ec#64)
      (ctx ∗ regsOwn rb4 ∗ StackBelow spF (tryDecInnerNeed m pops) ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0x20 ∗ ptsToU64 (spF + 0x20#64) .full receiverPtr ∗ ptsToU32 (spF + 0x28#64) .full sm.counter ∗
        ptsToUninit (spF + 0x2c#64) 4 ∗ ptsToU64 (spF + 0x30#64) .full senderPtr ∗
        TripleRatchetOwn m.Block (spF + 0x38#64) .full { tr with ratchet := rs1 } ∗ ptsToUninit (spF + 0x140#64) 0x170 ∗
        ptsTo (spF + 0x2b0#64) .full ((keyToBytes32 ck.key).drop 20 ++ leBytes32 ck.index) ∗
        ptsTo (spF + 0x2c0#64) .full ((keyToBytes32 ck.key).take 16) ∗ ptsToUninit (spF + 0x2d0#64) 0x2b0 ∗
        TryDecSavedGprs spF rb0 ∗ ProtocolAddressOwn m.Block senderPtr dqS sNm sDv ∗
        RustVecU8Own m.Block smPtr dqSm sm.pqRatchet ∗ PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
        ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗ SmRest6Own m.Block smPtr dqSm sm smAddrs smPad7 ∗
        Stage4Keep m statePtr receiverPtr np' dqR dqTape (pops.trSessionAfter sd) rNm rDv tp' ∗ m.Heap pa sa ∗ (if res.isPanic then abortPre else emp))
      (TryDecExitPost m F K pops abortPre rb0 sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
        dqS dqR dqSm dqTape sd sm smAddrs msgType sessType sNm sDv rNm rDv tape physAvail slotsAvail) := by
  intro spF res
  have ⟨hsp_bound, hsp_al, hsp_top, hsret48, hsend_nz, hsm_nz, hsm_al, hsm120, hsmPad7, hser_some, _, _, _, _, _, hch_rs1, hmfj_rs1, _, _, htr, hchain⟩ := hf4
  rw [show rb0.sp - 1504#64 = spF from rfl] at *
  have hven438 := hpl.no_veneers tryDecryptWithStateAtom.id 0x438; have hven46c := hpl.no_veneers tryDecryptWithStateAtom.id 0x46c
  have hr4 : rb4 = { rb4 with sp := spF, x29 := spF + 0x580#64, x11 := spF + 0x2c0#64, x19 := sretPtr,
                              x20 := spF + 0x140#64, x21 := statePtr, x22 := smPtr, x23 := spF + 0x500#64, x25 := spF + 0x190#64 } := by
    cases rb4; dsimp only at hsp hx29 hx11 hx19 hx20 hx21 hx22 hx23 hx25 ⊢; rw [hsp, hx29, hx11, hx19, hx20, hx21, hx22, hx23, hx25]
  rw [congrArg regsOwn hr4]; dsimp only [tryDecInnerNeed, ptsToU64, ptsToU32]
  have hs_2d0 : ptsToUninit (spF + 0x2d0#64) 0x2b0 = (ptsToUninit (spF + 0x2d0#64) 16 ∗ ptsToUninit (spF + 0x2e0#64) 4 ∗
      ptsToUninit (spF + 0x2e4#64) 16 ∗ ptsToUninit (spF + 0x2f4#64) 0xdc ∗ ptsToUninit (spF + 0x3d0#64) 8 ∗ ptsToUninit (spF + 0x3d8#64) 8 ∗
      ptsToUninit (spF + 0x3e0#64) 8 ∗ ptsToUninit (spF + 0x3e8#64) 0x18 ∗ ptsToUninit (spF + 0x400#64) 8 ∗ ptsToUninit (spF + 0x408#64) 8 ∗
      ptsToUninit (spF + 0x410#64) 8 ∗ ptsToUninit (spF + 0x418#64) 0x168) := by
    rw [show (0x2b0 : Nat) = 16 + (4 + (16 + (0xdc + (8 + (8 + (8 + (0x18 + (8 + (8 + (8 + 0x168)))))))))) from rfl]; (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hk32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  have hck16 : ((keyToBytes32 ck.key).take 16).length = 16 := by simp [hk32]
  have hck16' : ((keyToBytes32 ck.key).drop 20 ++ leBytes32 ck.index).length = 16 := by simp [hk32]
  sep_rw [Entails.of_eq hs_2d0]; sym_steps to 0x438; rw [leBytes128_eq16 hck16, leBytes128_eq16 hck16', hx28]
  refine reaches_apply_sub (pack_chainKey_2d0 spF ck hsp_top) (by sep_frame; exact Entails.rfl) ?_
  r_abs (spF + 0x140#64) (spF + 0x2b0#64) 0x170 16 (exact hck16'); r_abs (spF + 0x140#64) (spF + 0x2c0#64) 0x180 16 (exact hck16)
  have h400_al : (spF + 0x400#64).toNat % 8 = 0 := by bv_omega
  have h400_24 : (spF + 0x400#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have h3d0_al : (spF + 0x3d0#64).toNat % 8 = 0 := by bv_omega
  have h3d0_24 : (spF + 0x3d0#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hvt115 : pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id = pl.atomAddr Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id ∨ pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id := Or.inr rfl
  have hsNm_le : sNm.length ≤ 1048576 := serviceIdParse_length_le_1048576
    (by unfold serializeProtocolAddresses at hser_some; cases h : serviceIdParse uuidTryParse sNm <;> simp [h, Bind.bind, Option.bind] at hser_some ⊢)
  sym_call (hfmt_ok senderPtr (spF + 0x400#64) (spF + 0x3d0#64) (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id) dqS sNm sDv pa sa)
  have hs_fmt := simdCsEq_call (simdCsEq_v8_15 hsimd) ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨pa1, sa1, fmtBytes, hx0_fmt, hpa1, hsa1⟩; sym_branch hbr_fmt
  · exfalso; rw [hx0_fmt] at hbr_fmt; simp at hbr_fmt
  · refine reaches_apply_sub (vecU8_expose_slice m.Block (spF + 0x3d0#64) fmtBytes) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨fmtCap, fmtPtr, hfmt_le, hfmt_63, hfmt_nz, hfmt_bnd⟩; dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hs_sp20 : ptsToUninit spF 0x20 = (ptsToUninit spF 0x1c ∗ ptsToUninit (spF + 0x1c#64) 4) := by rw [show (0x20 : Nat) = 0x1c + 4 from rfl, ptsToUninit_add (by decide)]
    have hs_140 : ptsToUninit (spF + 0x140#64) 0x190 = (ptsToUninit (spF + 0x140#64) 0x50 ∗ ptsToUninit (spF + 0x190#64) 0x58 ∗ ptsToUninit (spF + 0x1e8#64) 0xe8) := by
      rw [show (0x190 : Nat) = 0x50 + (0x58 + 0xe8) from rfl]; (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq hs_sp20, Entails.of_eq hs_140]; dsimp only [TripleRatchetOwn]; sym_open_inv as ⟨_⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x46c
    have h190_al : (spF + 0x190#64).toNat % 8 = 0 := by bv_omega
    have h190_58 : (spF + 0x190#64).toNat + 0x58 ≤ 2 ^ 64 := by bv_omega
    have hfmt_len63 : fmtBytes.length < 2 ^ 63 := by omega
    have hfmt_pbnd : fmtPtr.toNat + fmtBytes.length ≤ 2 ^ 64 := by omega
    have hctr_trunc : (BitVec.zeroExtend 64 (word32OfBytesLE (leBytes32 sm.counter) 0)).truncate 32 = sm.counter := by rw [Carbon.Pure.word32OfBytesLE_leBytes32]; bv_omega
    have hmt_trunc : (BitVec.zeroExtend 64 (rb4.x24.truncate 32)).truncate 8 = messageTypeByte msgType := by
      rw [show (BitVec.zeroExtend 64 (rb4.x24.truncate 32)).truncate 8 = rb4.x24.truncate 8 by bv_omega]; exact hx24
    have habort_split : (if res.isPanic then abortPre else emp) =
        ((if (RatchetState.consumeMessageKey F sm.senderRatchetKey ck sm.counter msgType rs1).1 = .error .panic then abortPre else emp) ∗
          (if (RatchetState.consumeMessageKey F sm.senderRatchetKey ck sm.counter msgType rs1).1 = .error .panic then emp else if res.isPanic then abortPre else emp)) := by
      by_cases hp : (RatchetState.consumeMessageKey F sm.senderRatchetKey ck sm.counter msgType rs1).1 = .error .panic
      · have hrp : res = .panic := by
          dsimp only [res]; unfold evalTryDecryptWithState; dsimp only; rw [htr]; dsimp only
          cases hmk0 : RatchetState.consumeMessageKey F sm.senderRatchetKey ck sm.counter msgType rs1 with
          | mk r0 rs2' =>
            rw [hmk0] at hp; dsimp only at hp; subst hp
            exact hchain.elim (fun ⟨hf, h⟩ => by subst h; rw [hf]; dsimp only; rw [hmk0])
              (fun ⟨hf, hd⟩ => by rw [hf]; dsimp only; rw [hd]; dsimp only; rw [hmk0])
        rw [show res.isPanic = true by rw [hrp]; rfl]; simp [hp]
      · simp [hp]
    sep_rw [Entails.of_eq habort_split]
    sym_call (pext.ratchet_consume_mk_ok (spF + 0x190#64) (spF + 0x38#64) (smPtr + 0x38#64) (spF + 0x2d0#64) fmtPtr dqSm .full .full rs1 sm.senderRatchetKey ck sm.counter msgType fmtBytes pa1 sa1)
    have hs_cmk := simdCsEq_call (simdCsEq_upd hs_fmt rfl) ‹CalleeSavedPreserved _ _›
    cases hmk : RatchetState.consumeMessageKey F sm.senderRatchetKey ck sm.counter msgType rs1 with
    | mk mkRes rs2 =>
      dsimp only
      by_cases hpan_mk : mkRes = .error .panic
      · simp only [hpan_mk, ↓reduceIte]
        exact reaches_contradict_false (by sep_frame)
      · simp only [hpan_mk, ↓reduceIte]; sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩
        refine reaches_apply_sub (by rw [sepConj_comm]; exact sepImp_mp _ _ :
            (ptsTo fmtPtr .full fmtBytes ∗ (ptsTo fmtPtr .full fmtBytes -∗ OptVecBufOwn m.Block fmtPtr fmtCap fmtBytes)) ⊢ OptVecBufOwn m.Block fmtPtr fmtCap fmtBytes) (by sep_frame; exact Entails.rfl) ?_
        r_mrg (spF + 0x1e8#64) (spF + 0x2d0#64) 0xe8 36; r_mrg (spF + 0x1e8#64) (spF + 0x2f4#64) 0x10c 0xdc
        r_abs (spF + 0x1e8#64) (spF + 0x3d0#64) 0x1e8 8 (rfl); r_abs (spF + 0x1e8#64) (spF + 0x3d8#64) 0x1f0 8 (rfl)
        r_abs (spF + 0x1e8#64) (spF + 0x3e0#64) 0x1f8 8 (rfl); r_mrg (spF + 0x1e8#64) (spF + 0x3e8#64) 0x200 0x18
        r_mrg (spF + 0x1e8#64) (spF + 0x400#64) 0x218 24; r_mrg (spF + 0x1e8#64) (spF + 0x418#64) 0x230 0x168
        cases mkRes with
        | error err =>
          have herr_np : err ≠ .panic := fun h => hpan_mk (h ▸ rfl)
          have hres_err : res = .err := by
            dsimp only [res]; unfold evalTryDecryptWithState; dsimp only; rw [htr]; dsimp only
            rcases hchain with ⟨hf, h⟩ | ⟨hf, hd⟩
            · subst h; rw [hf]; dsimp only; rw [hmk]; dsimp only; cases err <;> first | exact False.elim (herr_np rfl) | rfl
            · rw [hf]; dsimp only; rw [hd]; dsimp only; rw [hmk]; dsimp only; cases err <;> first | exact False.elim (herr_np rfl) | rfl
          rw [show res.isPanic = false by rw [hres_err]; rfl]; simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [Except.map, ConsumeMessageKeyResultOwn, ptsToU32]; sym_open_inv as ⟨pad4, tail32, _, _, hp4, ht32⟩
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x478; sym_branch
          r_abs spF (spF + 0x1c#64) 0x1c 4 (rfl); r_abs spF (spF + 0x20#64) 0x20 8 (rfl)
          r_abs spF (spF + 0x28#64) 0x28 4 (rfl); r_mrg spF (spF + 0x2c#64) 0x2c 4; r_abs spF (spF + 0x30#64) 0x30 8 (rfl)
          r_abs (spF + 0x140#64) (spF + 0x190#64) 0x50 4 (rfl); r_abs (spF + 0x140#64) (spF + 0x194#64) 0x54 4 (exact hp4)
          r_fgt (spF + 0x1c8#64) 32 (exact ht32); r_mrg (spF + 0x1c8#64) (spF + 0x1e8#64) 32 0x398
          refine reaches_apply_sub (pack_tr_rs2 m.Block spF tr rs2 hsp_top) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_apply_sub (pack_sm_rest6 m.Block smPtr dqSm sm smAddrs smPad7 hsm120 hsmPad7) (by sep_frame; exact Entails.rfl) ?_; sym_bind_regs rbMkE; unfold Stage4Keep
          exact Reaches.mono_pre (by dsimp only [tryDecInnerNeed]; sep_frame)
            (try_decrypt_consume_mk_err m pops pa2 sa2 hpl hctx hcode hrt hm rb0 rbMkE sretPtr fmtPtr fmtCap fmtBytes err { tr with ratchet := rs2 }
              (SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗ ProtocolAddressOwn m.Block senderPtr dqS sNm sDv ∗
                ProtocolAddressOwn m.Block receiverPtr dqR rNm rDv ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl) _
              hsp_bound hsp_al hsp_top hsret48 hfmt_le hfmt_63 hfmt_nz hfmt_bnd rfl (by dsimp [rbMkE]) (by dsimp [rbMkE]) (by dsimp [rbMkE])
              (by dsimp [rbMkE]) (by dsimp [rbMkE]) (by dsimp [rbMkE]) (simdCsEq_upd hs_cmk rfl)
              (errPost_to_exitPost hres_err (by unfold tryDecryptPhysCost; omega) (by unfold tryDecryptSlotsCost; omega)))
        | ok mkg =>
          sym_bind_regs rbMk
          exact Reaches.mono_pre (by dsimp only [Except.map, tryDecInnerNeed, res]; sep_frame)
            (try_decrypt_stage4_mkg_ok m F K pops abortPre physAvail slotsAvail pa2 sa2 fmtCap hpl hctx hcode hrt hm pext hspqr_panic
              rb0 rbMk sretPtr statePtr senderPtr receiverPtr smPtr nextPtr np' fmtPtr _ dqS dqR dqSm dqTape fmtBytes tr rs1 rs2 ck mkg
              sd sm smAddrs smPad7 sNm rNm tape tp' msgType sessType sDv rDv hf4 hfmt_le hfmt_63 hfmt_nz hfmt_bnd hseed1
              (by omega) (by omega) (by omega) (by omega) hmk rfl (by dsimp [rbMk]) (by dsimp [rbMk]) (by dsimp [rbMk]) (by dsimp [rbMk])
              (by dsimp [rbMk]) (by dsimp [rbMk]) (by dsimp [rbMk]) (by dsimp [rbMk]) (by dsimp [rbMk]) hs_cmk)

set_option maxHeartbeats 400000 in
/-- Narrow-context `AbiCallOk` contract for `try_decrypt_with_state<Coins>` (`tryDecryptWithStateAtom`),
requiring only the 6-atom `TryDecryptLoadedCtx` so byte-identical monomorphizations (`RatchetTryDecrypt`)
can transfer directly via a remapped `LinkPlacement`. -/
theorem try_decrypt_with_state_of_narrow_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ TryDecryptLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hfmt_ok : ProtocolAddrFmtOk onExit pl ctx m pops) (hspqr_panic : SpqrRecvPanicOk onExit pl ctx m F K pops abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64) (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32) (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
      (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
        sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl := td_ctx_code hctx
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  change Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id) _
    (TryDecExitPost m F K pops abortPre rb0 sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
      dqS dqR dqSm dqTape sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail)
  dsimp only [tryDecryptWithStateSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, _, _, hsret48, _, _, hsend_nz, _, _, _, hsm_nz, hsm_al, hsm_addrs, hbnd, hphys, hslots⟩ => ?_
  rcases hbnd with ⟨hloc_len, hrem_len, hsnd_len, hs_sid, hr_sid, hsm_ser_lo, hsm_ser_hi, hmsg_pq_len, hct_max, htr_all⟩
  have hser_some := serializeProtocolAddresses_isSome senderDev32 recipientDev32 hs_sid hr_sid
  have h1 := try_decrypt_compute_self_send m F K pops hpl hcode pext rb0 sretPtr statePtr senderPtr receiverPtr smPtr dqS dqR
    sd msgType sessType senderName senderDev32 recipientName recipientDev32 hsp0 hx0 hx1 hx2 hx3 hx4 hx5 hx6 hloc_len hrem_len
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) h1 ?_
  sym_open_inv as ⟨rb1, hsp_bound, hsp_al, hsp_top, h1_sp, h1_29, h1_19, h1_20, h1_21, h1_22, h1_23, h1_24, _, h1_28, h1_self, h1_simd⟩
  dsimp only [SignalMessageOwn]; sym_open_inv as ⟨smPad7, hsm120, hsmPad7⟩
  have hfold_sm6 : (RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
      RustBoxSliceOwn m.Block (smPtr + 0x28#64) dqSm sm.serialized ∗ OptBoxSliceOwn m.Block (smPtr + 0x58#64) dqSm smAddrs ∗
      ptsToU32 (smPtr + 0x6c#64) dqSm sm.previousCounter ∗ ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion ∗
      ptsTo (smPtr + 0x71#64) dqSm smPad7) ⊢ SmRest6Own m.Block smPtr dqSm sm smAddrs smPad7 := by unfold SmRest6Own; exact Entails.rfl
  refine reaches_apply_sub hfold_sm6 (by sep_frame; exact Entails.rfl) ?_
  let res := evalTryDecryptWithState F K pops sd sm msgType senderName senderDev32 recipientName recipientDev32 tape
  let selfS := evalIsSelfSend sd recipientName senderName
  refine Reaches.mono_pre (by sep_frame)
    (try_decrypt_stage2 m F K pops physAvail slotsAvail hpl hndef_mc hctx hcode hrt hm pext rb0 rb1 sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
      dqSm dqTape sd selfS sm.senderRatchetKey sm.counter msgType tape
      (ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗ ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        RustVecU8Own m.Block smPtr dqSm sm.pqRatchet ∗ SmRest6Own m.Block smPtr dqSm sm smAddrs smPad7 ∗
        CliHwStorageInv pl ∗ (if res.isPanic then abortPre else emp)) _
      hsp_bound hsp_al hsp_top hsret48 hsm120
      (fun tr htr =>
        have h := htr_all selfS tr htr
        ⟨h.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩)
      (by unfold tryDecryptPhysCost at hphys; omega) (by unfold tryDecryptSlotsCost at hslots; omega)
      h1_sp h1_29 h1_19 h1_20 h1_21 h1_22 h1_23 h1_24 h1_28 h1_self h1_simd
      (fun herr_s2 pa' sa' np' tp' hpa' hsa' pc' => ?_)
      (fun tr rs1 ck pa' sa' np' tp' rb4 htr hchain hpa' hsa' h4_sp h4_29 h4_11 h4_19 h4_20 h4_21 h4_22 h4_23 h4_24 h4_25 h4_28 h4_simd => ?_))
  · have hres_s2 : res = .err := by
      dsimp only [res, selfS] at herr_s2 ⊢; unfold evalTryDecryptWithState; dsimp only
      rcases herr_s2 with ⟨err, he⟩ | ⟨tr, htr, hfc | ⟨hfc, hdh⟩⟩ <;> [rw [he]; (rw [htr]; dsimp only; rw [hfc]); (rw [htr]; dsimp only; rw [hfc, hdh])]
    rw [show res.isPanic = false by rw [hres_s2]; rfl]; simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]
    have hpa0 : physAvail - tryDecryptPhysCost pops sm.ciphertext.length ≤ pa' := by unfold tryDecryptPhysCost; omega
    have hsa0 : slotsAvail - tryDecryptSlotsCost pops sm.ciphertext.length ≤ sa' := by unfold tryDecryptSlotsCost; omega
    refine Entails.trans ?_ (errPost_to_exitPost (np' := np') (tp' := tp') (sdErr := pops.trSessionAfter sd) hres_s2 hpa0 hsa0 pc')
    dsimp only [TryDecErrPost, ptsToU32]
    refine sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    sep_rw [pack_sm_rest6 m.Block smPtr dqSm sm smAddrs smPad7 hsm120 hsmPad7]; sep_perm
  · rcases htr_all selfS tr htr with ⟨_, hch_tr, hmfj_tr, hdh_ch, hpqr_len, hpqr_val, _, hseed0, _⟩
    have hch_rs1 : ChainsOk rs1 :=
      hchain.elim (fun ⟨_, h⟩ => h ▸ hch_tr) (fun ⟨_, hdh⟩ => hdh_ch rs1 ck hdh)
    have hmfj_rs1 : rs1.maxForwardJumps ≤ 25000 :=
      hchain.elim (fun ⟨_, h⟩ => h ▸ hmfj_tr rfl) (fun ⟨_, hdh⟩ => (dhRatchetStep_mfj_eq hdh).symm ▸ hmfj_tr rfl)
    have hseed1 : ∀ rc ∈ rs1.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61 :=
      hchain.elim (fun ⟨_, h⟩ => h ▸ hseed0) (fun ⟨_, hdh⟩ => dhRatchetStep_seed_len_lt hseed0 hdh)
    have hfold_keep : (SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl) ⊢
        Stage4Keep m statePtr receiverPtr np' dqR dqTape (pops.trSessionAfter sd) recipientName recipientDev32 tp' := by
      unfold Stage4Keep; exact Entails.rfl
    refine reaches_apply_sub hfold_keep (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by dsimp only [tryDecInnerNeed, res]; sep_frame)
      (try_decrypt_stage4 m F K pops abortPre physAvail slotsAvail pa' sa' hpl hctx hcode hrt hm pext hfmt_ok hspqr_panic rb0 rb4
        sretPtr statePtr senderPtr receiverPtr smPtr nextPtr np' dqS dqR dqSm dqTape tr rs1 ck sd sm smAddrs
        smPad7 senderName recipientName tape tp' msgType sessType senderDev32 recipientDev32
        ⟨hsp_bound, hsp_al, hsp_top, hsret48, hsend_nz, hsm_nz, hsm_al, hsm120, hsmPad7, hser_some, hpqr_len, hmsg_pq_len,
          hsm_ser_lo, hsm_ser_hi, hsm_addrs, hch_rs1, hmfj_rs1, hct_max, hpqr_val, htr, hchain⟩
        hsnd_len hseed1 (by unfold tryDecryptPhysCost at hphys; omega) (by unfold tryDecryptSlotsCost at hslots; omega)
        hpa' hsa' h4_sp h4_29 h4_11 h4_19 h4_20 h4_21 h4_22 h4_23 h4_24 h4_25 h4_28 h4_simd)

/-- Headline `AbiCallOk` contract for `try_decrypt_with_state<Coins>` (`tryDecryptWithStateAtom`). -/
theorem try_decrypt_with_state_hrm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hfmt_ok : ProtocolAddrFmtOk onExit pl ctx m pops) (hspqr_panic : SpqrRecvPanicOk onExit pl ctx m F K pops abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64) (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32) (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
      (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
        sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail) :=
  try_decrypt_with_state_of_narrow_ctx m F K pops abortPre hpl hndef_mc (hrm_ctx_try_decrypt_loaded hctx) hrt hm
    pext hfmt_ok hspqr_panic sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
    sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail

/-- Convenience wrapper instantiating `try_decrypt_with_state_hrm_ok` from `CliExtStoresSpqr`. -/
theorem try_decrypt_with_state_of_sdeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp) (hpl : CliHrmPlacement pl)
    (hndef_mc : pl.undefWeak "memcpy" = false := by rfl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre) (sdeps : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac) (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64) (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32) (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
      (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
        sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail) :=
  try_decrypt_with_state_hrm_ok m F K pops abortPre hpl hndef_mc hctx sdeps.runtimeCtx hm pext sdeps.protocol_addr_fmt_ok sdeps.spqr_recv_panic
    sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
    senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail

end LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt
