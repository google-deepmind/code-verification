/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2a -- proof-setup: allow-public-import
import LibsignalBinary.Specifications.Curve25519
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `libsignal_cli_handshake::initiate` Step 2b (`+0x0964..+0x0b68`) (`Cli.HandshakeInitiate2b2`)

Completes `dh3` and optional `dh4` X25519 `PrivateKey::calculate_agreement` calls (`+0x0964..+0x0b68`)
and assembles `initiate_step_75c_to_b68` for `libsignal_cli_handshake::initiate` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk CodeAtomLoaded StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU64 ptsToUninit emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepExists_intro ptsTo_append ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord PublicKeyAt PrivateKeyAt ProtoSessionData SessionRecordRawOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (OptPublicKeyAt PreKeyBundleData PollReadyUnitResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (privateKeyCalculateAgreementSpec_frameX16 privateKeyCalculateAgreementSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeInitiateAtom hrm_ctx_initiate hrm_memcpy_uninit_ok)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq simdCsEq_v8_15 pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_hrm_ctx reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (SavedRegs96)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (InitiateLocals InitiateWakerSlots mallocPhysCost_le_of_le_1600 mallocSlotsCost_le_32)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (regs_eq_of_fields simdCsEq_of_cs reaches_clean_ctx sepImp_mp_swap)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2a (InitiateParams75c)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2a (w1_and_ff_32 curveAgr_err_open curveAgr_ok_open dhStageEval dh_finish_err_153c reaches_mono_pre' step_and_x9_xzr_aec initiate_dh12_75c_to_964)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  privateKeyCalculateAgreementSpec_frameX16 privateKeyCalculateAgreementSpec_frameX30

@[local simp] private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl

@[local simp] private theorem word64_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp

@[local simp] private theorem word64_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

@[local simp] private theorem word32_leBytes32_0 (w : BitVec 32) :
    word32OfBytesLE (leBytes32 w) 0 = w := Carbon.Pure.word32OfBytesLE_leBytes32 w

/-! ## Combined Step 2 (`+0x075c..+0x0b68`): `secBuf` + `dh1..dh4` -/

set_option maxHeartbeats 400000 in
private theorem dh3_err_978 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {R : SepProp} {rb0 r : MachineRegs} {rem : Nat}
    {post : BitVec 64 → SepProp} (sretPtr secBuf : BitVec 64) {w1 w2 : BitVec 64}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hw1 : w1.truncate 8 = 3#8)
    (hsp : r.sp = rb0.sp - 7408#64) (hx19 : r.x19 = sretPtr)
    (hx23 : r.x23 = (rb0.sp - 7408#64) + 0x80#64) (hx29 : r.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 r)
    (hk : ∀ rE : MachineRegs,
      let spF := rb0.sp - 7408#64
      rE.sp = spF → rE.x1 = 192#64 → rE.x19 = sretPtr → rE.x23 = spF + 0x80#64 →
      rE.x25 = secBuf → rE.x26 = speTagBaseWord + 10#64 → SimdCsEq rb0 rE →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x153c#64)
        (ctx ∗ regsOwn rE ∗ StackBelow spF rem ∗
          ptsToU64 (spF + 0x1600#64) .full 1#64 ∗ ptsToU64 (spF + 0x1608#64) .full w1 ∗
          ptsToU64 (spF + 0x1610#64) .full w2 ∗
          ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗ R) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x978#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗
        ptsToU64 (spF + 0x1600#64) .full 1#64 ∗ ptsToU64 (spF + 0x1608#64) .full w1 ∗
        ptsToU64 (spF + 0x1610#64) .full w2 ∗
        ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗ R) post := by
  have hcode := hrm_ctx_initiate hctx; have _ := hsp0; have _ := hf_le; intro spF
  let r' : MachineRegs := { r with sp := spF, x19 := sretPtr, x23 := spF + 0x80#64, x29 := spF + 0x1c90#64 }
  rw [regs_eq_of_fields r r' (h19 := hx19) (h23 := hx23) (h29 := hx29) (hsp := hsp)]; dsimp only [r', spF]
  sym_steps to 0x990; rw [w1_and_ff_32 hw1]
  sym_steps to 0xaec
  refine step_and_x9_xzr_aec hcode ?_
  sym_steps to 0x153c; sym_bind_regs rE
  exact Reaches.mono_pre (by sep_perm)
    (hk rE rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 400000 in
private theorem dh4_err_a90 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {R : SepProp} {rb0 r : MachineRegs} {rem : Nat}
    {post : BitVec 64 → SepProp} (sretPtr secBuf : BitVec 64) {w1 w2 : BitVec 64}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hw1 : w1.truncate 8 = 3#8)
    (hsp : r.sp = rb0.sp - 7408#64) (hx19 : r.x19 = sretPtr)
    (hx29 : r.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r)
    (hk : ∀ rE : MachineRegs,
      let spF := rb0.sp - 7408#64
      rE.sp = spF → rE.x1 = 192#64 → rE.x19 = sretPtr → rE.x23 = spF + 0x80#64 →
      rE.x25 = secBuf → rE.x26 = speTagBaseWord + 10#64 → SimdCsEq rb0 rE →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x153c#64)
        (ctx ∗ regsOwn rE ∗ StackBelow spF rem ∗
          ptsToU64 (spF + 0x1600#64) .full 1#64 ∗ ptsToU64 (spF + 0x1608#64) .full w1 ∗
          ptsToU64 (spF + 0x1610#64) .full w2 ∗
          ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗ R) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xa90#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗
        ptsToU64 (spF + 0x1600#64) .full 1#64 ∗ ptsToU64 (spF + 0x1608#64) .full w1 ∗
        ptsToU64 (spF + 0x1610#64) .full w2 ∗
        ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗ R) post := by
  have hcode := hrm_ctx_initiate hctx; have _ := hcode; have _ := hsp0; have _ := hf_le; intro spF
  have h1600_44 : ptsToU64 (spF + 0x1600#64) .full 1#64 =
      (ptsTo (spF + 0x1600#64) .full (leBytes32 1#32) ∗
        ptsTo (spF + 0x1604#64) .full (leBytes32 0#32)) := by
    dsimp only [ptsToU64]
    have hs := ptsTo_append (addr := spF + 0x1600#64) (dq := .full)
      (bs1 := leBytes32 1#32) (bs2 := leBytes32 0#32) (by decide)
    rw [show leBytes64 1#64 = leBytes32 1#32 ++ leBytes32 0#32 by decide, hs,
      show BitVec.ofNat 64 (leBytes32 1#32).length = 4#64 from rfl,
      show (spF + 0x1600#64) + 4#64 = spF + 0x1604#64 by bv_omega]
  sep_rw [Entails.of_eq h1600_44]
  let r' : MachineRegs := { r with sp := spF, x19 := sretPtr, x29 := spF + 0x1c90#64 }
  rw [regs_eq_of_fields r r' (h19 := hx19) (h29 := hx29) (hsp := hsp)]; dsimp only [r', spF]
  sym_steps to 0xaa4; rw [w1_and_ff_32 hw1]
  sym_steps to 0x153c; sym_bind_regs rE
  sep_rw [Entails.of_eq h1600_44.symm]
  exact Reaches.mono_pre (by sep_perm)
    (hk rE rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 400000 in
private theorem initiate_dh4_a6c_to_b68 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Keep : SepProp} {rb0 rMid : MachineRegs} {rem pa4 sa4 : Nat} {post : BitVec 64 → SepProp}
    (sretPtr secBuf : BitVec 64)
    (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 4352 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hdh1 : ((x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList == List.replicate 32 0#8) = false)
    (hdh2 : ((x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList == List.replicate 32 0#8) = false)
    (hdh3 : ((x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList == List.replicate 32 0#8) = false)
    (hsec_ne : secBuf ≠ 0#64) (hsec_bnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hpa4 : 207872 ≤ pa4) (hsa4 : 32 ≤ sa4)
    (hsp : rMid.sp = rb0.sp - 7408#64) (hx19 : rMid.x19 = sretPtr)
    (hx20 : rMid.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rMid.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx22 : rMid.x22 = (rb0.sp - 7408#64) + 0x408#64) (hx23 : rMid.x23 = (rb0.sp - 7408#64) + 0x80#64)
    (hx26 : rMid.x26 = 128#64) (hx29 : rMid.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 rMid)
    (herr_k : ∀ (w1 w2 : BitVec 64) (rE : MachineRegs),
      let spF := rb0.sp - 7408#64
      dhStageEval ourIdSk baseKp bundle = none →
      rE.sp = spF → rE.x1 = 192#64 → rE.x19 = sretPtr → rE.x23 = spF + 0x80#64 →
      rE.x25 = secBuf → rE.x26 = speTagBaseWord + 10#64 → SimdCsEq rb0 rE →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x153c#64)
        (ctx ∗ regsOwn rE ∗ StackBelow spF rem ∗
          OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic ∗
          ptsToUninit (spF + 0x9a0#64) 32 ∗
          ptsToU64 (spF + 0x1600#64) .full 1#64 ∗ ptsToU64 (spF + 0x1608#64) .full w1 ∗
          ptsToU64 (spF + 0x1610#64) .full w2 ∗
          ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
          ptsToU64 (spF + 0x1c70#64) .full 128#64 ∗
          ptsToUninit secBuf 192 ∗ m.Heap pa4 sa4 ∗ Keep) post)
    (hok : ∀ dh4Opt pa5 sa5 (r7 : MachineRegs),
      let spF := rb0.sp - 7408#64
      let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
      let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
      let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
      let secPrefix := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Opt.getD []
      dhStageEval ourIdSk baseKp bundle = some (dh1, dh2, dh3, dh4Opt) →
      (secPrefix.length = 128 ∨ secPrefix.length = 160) →
      pa4 - 207872 ≤ pa5 → sa4 - 32 ≤ sa5 →
      r7.sp = spF → r7.x19 = sretPtr → r7.x20 = spF + 0x348#64 → r7.x21 = spF + 0x388#64 →
      r7.x22 = spF + 0x408#64 → r7.x23 = spF + 0x80#64 → r7.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r7 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xb68#64)
        (ctx ∗ regsOwn r7 ∗ StackBelow spF rem ∗
          OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic ∗
          ptsToUninit (spF + 0x9a0#64) 32 ∗
          ptsToUninit (spF + 0x1600#64) 24 ∗
          ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
          ptsToU64 (spF + 0x1c70#64) .full (BitVec.ofNat 64 secPrefix.length) ∗
          ptsTo secBuf .full secPrefix ∗
          ptsToUninit (secBuf + BitVec.ofNat 64 secPrefix.length) (192 - secPrefix.length) ∗
          m.Heap pa5 sa5 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
    let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
    let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xa6c#64)
      (ctx ∗ regsOwn rMid ∗ StackBelow spF rem ∗
        OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic ∗
        PrivateKeyAt (spF + 0x9a0#64) .full baseKp.privateKey ∗
        ptsToUninit (spF + 0x1600#64) 24 ∗
        ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
        ptsToU64 (spF + 0x1c70#64) .full 128#64 ∗
        ptsTo secBuf .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3) ∗
        ptsToUninit (secBuf + 128#64) 32 ∗ ptsToUninit (secBuf + 160#64) 32 ∗
        m.Heap pa4 sa4 ∗ Keep) post := by
  have hcode := hrm_ctx_initiate hctx
  have hv4 := hpl.no_veneers handshakeInitiateAtom.id 0xa8c
  have hv5 := hpl.no_veneers handshakeInitiateAtom.id 0xb24
  have hv6 := hpl.no_veneers handshakeInitiateAtom.id 0xb3c
  have _ := hcode; have _ := hsp0; have _ := hf_le; have _ := hrem; have _ := hsec_ne
  have _ := hv4; have _ := hv5; have _ := hv6
  intro spF dh1 dh2 dh3
  let rM' : MachineRegs := { rMid with sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x22 := spF + 0x408#64, x23 := spF + 0x80#64, x26 := 128#64, x29 := spF + 0x1c90#64 }
  rw [regs_eq_of_fields rMid rM' (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h23 := hx23) (h26 := hx26) (h29 := hx29) (hsp := hsp)]
  dsimp only [rM', spF]
  obtain hopk | ⟨opkPk, hopk⟩ : bundle.preKeyPublic = none ∨ ∃ opkPk, bundle.preKeyPublic = some opkPk := by
    cases bundle.preKeyPublic <;> simp
  · have hunf_opk : OptPublicKeyAt ((rb0.sp - 7408#64) + 0x438#64) .full bundle.preKeyPublic ⊢
        ∃ₛ tail32, ⌜((rb0.sp - 7408#64) + 0x438#64).toNat + 33 ≤ 2 ^ 64 ∧ tail32.length = 32⌝ ∗
          ptsToU8 ((rb0.sp - 7408#64) + 0x438#64) .full 0#8 ∗ ptsTo (((rb0.sp - 7408#64) + 0x438#64) + 1#64) .full tail32 := by
      rw [hopk]; exact Entails.rfl
    refine reaches_apply_sub hunf_opk (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨tail32, hopk_bnd, htail32⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0xb68; sym_bind_regs rOut
    have hopk_back : (ptsToU8 ((rb0.sp - 7408#64) + 0x438#64) .full 0#8 ∗ ptsTo ((rb0.sp - 7408#64) + 0x439#64) .full tail32) ⊢
        OptPublicKeyAt ((rb0.sp - 7408#64) + 0x438#64) .full bundle.preKeyPublic := by
      rw [hopk]; dsimp only [OptPublicKeyAt]; refine Entails.trans ?_ (sepExists_intro _ tail32)
      rw [pure_eq_emp ⟨hopk_bnd, htail32⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    refine reaches_apply_sub hopk_back (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (show PrivateKeyAt ((rb0.sp - 7408#64) + 0x9a0#64) .full baseKp.privateKey ⊢
        ⌜((rb0.sp - 7408#64) + 0x9a0#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo ((rb0.sp - 7408#64) + 0x9a0#64) .full baseKp.privateKey.bytes.toList from Entails.rfl)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨_⟩
    refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x9a0#64) 32 (bs := baseKp.privateKey.bytes.toList) (List.Vector.toList_length _) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (secBuf + 128#64) 32 32 (by decide)
      (by rw [show (secBuf + 128#64) + 32#64 = secBuf + 160#64 by rw [BitVec.add_assoc]; rfl]; sep_frame; exact Entails.rfl) ?_
    have hd_ev : dhStageEval ourIdSk baseKp bundle = some (dh1, dh2, dh3, none) := by
      dsimp only [dhStageEval]; rw [hdh1, hdh2, hdh3, hopk]; rfl
    have hl128 : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ (none : Option (List (BitVec 8))).getD []).length = 128 := by
      simp only [Option.getD, List.append_nil, List.length_append, List.length_replicate, dh1, dh2, dh3, List.Vector.toList_length]
    refine Reaches.mono_pre ?_
      (hok none pa4 sa4 rOut hd_ev (Or.inl hl128)
        (Nat.sub_le pa4 207872) (Nat.sub_le sa4 32) rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))
    rw [hl128]; simp only [Option.getD, List.append_nil, Nat.reduceSub, Nat.reduceAdd]; sep_perm
  · have hunf_opk : OptPublicKeyAt ((rb0.sp - 7408#64) + 0x438#64) .full bundle.preKeyPublic ⊢
        ⌜((rb0.sp - 7408#64) + 0x438#64).toNat + 33 ≤ 2 ^ 64⌝ ∗
          ptsToU8 ((rb0.sp - 7408#64) + 0x438#64) .full 1#8 ∗ PublicKeyAt (((rb0.sp - 7408#64) + 0x438#64) + 1#64) .full opkPk := by
      rw [hopk]; exact Entails.rfl
    refine reaches_apply_sub hunf_opk (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨hopk_bnd⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0xa8c
    have hmc4_pa : mallocPhysCost 32 ≤ pa4 := Nat.le_trans (mallocPhysCost_le_of_le_1600 (by decide)) hpa4
    have hmc4_sa : mallocSlotsCost 32 ≤ sa4 := Nat.le_trans (mallocSlotsCost_le_32 32) hsa4
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hproto.private_key_calc_agr_ok ((rb0.sp - 7408#64) + 0x1600#64)
      ((rb0.sp - 7408#64) + 0x9a0#64) ((rb0.sp - 7408#64) + 0x439#64) .full .full
      baseKp.privateKey opkPk pa4 sa4)
    have _ : True := by have _ := hmc4_pa; have _ := hmc4_sa; trivial
    clear hmc4_pa hmc4_sa
    have hcs4 := ‹CalleeSavedPreserved _ _›
    let dh4 := (x25519Ref baseKp.privateKey.bytes opkPk.bytes).toList
    cases hdh4 : dh4 == List.replicate 32 0#8
    · refine reaches_apply_sub (curveAgr_ok_open m.Heap m.Block pa4 sa4 ((rb0.sp - 7408#64) + 0x1600#64) baseKp.privateKey opkPk hdh4)
        (by sep_frame; exact Entails.rfl) ?_
      sym_open_inv as ⟨dh4Ptr, hdh4_ne, hdh4_bnd⟩; have _ := hdh4_ne; have _ := hdh4_bnd
      have h1600_44 : ptsToU64 ((rb0.sp - 7408#64) + 0x1600#64) .full 0#64 =
          (ptsTo ((rb0.sp - 7408#64) + 0x1600#64) .full (leBytes32 0#32) ∗
            ptsTo ((rb0.sp - 7408#64) + 0x1604#64) .full (leBytes32 0#32)) := by
        dsimp only [ptsToU64]
        have hs := ptsTo_append (addr := (rb0.sp - 7408#64) + 0x1600#64) (dq := .full)
          (bs1 := leBytes32 0#32) (bs2 := leBytes32 0#32) (by decide)
        rw [show leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 by decide, hs,
          show BitVec.ofNat 64 (leBytes32 0#32).length = 4#64 from rfl,
          show ((rb0.sp - 7408#64) + 0x1600#64) + 4#64 = (rb0.sp - 7408#64) + 0x1604#64 by bv_omega]
      sep_rw [Entails.of_eq h1600_44]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      (apply reaches_clean_ctx ctx; (case h => infer_instance))
      sym_steps to 0xb24; sym_bind_regs rM4
      have hl4len : dh4.length = 32 := List.Vector.toList_length _
      have hl4 : (32#64 : BitVec 64) = BitVec.ofNat 64 dh4.length := by rw [hl4len]
      have hdst_mc4 : rM4.x0.toNat + (BitVec.ofNat 64 dh4.length).toNat ≤ 2 ^ 64 := by rw [hl4len]; change rM4.x0.toNat + 32 ≤ 2 ^ 64; dsimp only [rM4]; bv_omega
      have hsrc_mc4 : rM4.x1.toNat + (BitVec.ofNat 64 dh4.length).toNat ≤ 2 ^ 64 := by rw [hl4len]; change rM4.x1.toNat + 32 ≤ 2 ^ 64; dsimp only [rM4]; omega
      have hlen_mc4 : dh4.length = (BitVec.ofNat 64 dh4.length).toNat := by rw [hl4len]; rfl
      rw [regs_eq_of_fields rM4 { rM4 with x2 := BitVec.ofNat 64 dh4.length } (h2 := hl4)]
      (apply reaches_clean_ctx ctx; (case h => infer_instance))
      sym_call (hrm_memcpy_uninit_ok .full dh4 hpl hctx)
      have hcsM4 := ‹CalleeSavedPreserved _ _›
      (apply reaches_clean_ctx ctx; (case h => infer_instance))
      sym_steps to 0xb3c
      refine reaches_forget_ptsTo_len dh4Ptr 32 (bs := dh4) hl4len (by sep_frame; exact Entails.rfl) ?_
      have hpa5_ge : pa4 - 207872 ≤ pa4 - mallocPhysCost 32 := Nat.sub_le_sub_left (mallocPhysCost_le_of_le_1600 (by decide)) pa4
      have hsa5_ge : sa4 - 32 ≤ sa4 - mallocSlotsCost 32 := Nat.sub_le_sub_left (mallocSlotsCost_le_32 32) sa4
      generalize hpa5_eq : pa4 - mallocPhysCost 32 = pa5 at hpa5_ge ⊢
      generalize hsa5_eq : sa4 - mallocSlotsCost 32 = sa5 at hsa5_ge ⊢
      clear hpa5_eq hsa5_eq
      (apply reaches_clean_ctx ctx; (case h => infer_instance))
      sym_call (dealloc_no_refund_in_hrm_ctx m dh4Ptr 32 pa5 sa5 hpl hs.runtimeCtx hm)
      have hcsD4 := ‹CalleeSavedPreserved _ _›
      (apply reaches_clean_ctx ctx; (case h => infer_instance))
      sym_steps to 0xb68; sym_bind_regs rOut
      sep_rw [Entails.of_eq h1600_44.symm]
      refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1600#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1608#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1610#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x1600#64) 8 8 (by decide)
        (by rw [show ((rb0.sp - 7408#64) + 0x1600#64) + 8#64 = (rb0.sp - 7408#64) + 0x1608#64 by rw [BitVec.add_assoc]; rfl]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x1600#64) 16 8 (by decide)
        (by rw [show ((rb0.sp - 7408#64) + 0x1600#64) + 16#64 = (rb0.sp - 7408#64) + 0x1610#64 by rw [BitVec.add_assoc]; rfl]; sep_frame; exact Entails.rfl) ?_
      have hopk_back : (ptsToU8 ((rb0.sp - 7408#64) + 0x438#64) .full 1#8 ∗ PublicKeyAt ((rb0.sp - 7408#64) + 0x439#64) .full opkPk) ⊢
          OptPublicKeyAt ((rb0.sp - 7408#64) + 0x438#64) .full bundle.preKeyPublic := by
        rw [hopk]; dsimp only [OptPublicKeyAt]; rw [pure_eq_emp hopk_bnd, emp_sepConj]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
      refine reaches_apply_sub hopk_back (by sep_frame; exact Entails.rfl) ?_
      refine reaches_apply_sub (show PrivateKeyAt ((rb0.sp - 7408#64) + 0x9a0#64) .full baseKp.privateKey ⊢
          ⌜((rb0.sp - 7408#64) + 0x9a0#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo ((rb0.sp - 7408#64) + 0x9a0#64) .full baseKp.privateKey.bytes.toList from Entails.rfl)
        (by sep_frame; exact Entails.rfl) ?_
      sym_open_inv as ⟨_⟩
      refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x9a0#64) 32 (bs := baseKp.privateKey.bytes.toList) (List.Vector.toList_length _) (by sep_frame; exact Entails.rfl) ?_
      have hjoin_sec4 : (ptsTo secBuf .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3) ∗ ptsTo (secBuf + 128#64) .full dh4) =
          ptsTo secBuf .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4) := by
        have j := (ptsTo_append (addr := secBuf) (dq := .full) (bs1 := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3) (bs2 := dh4)
          (by simp only [List.length_append, List.length_replicate, dh1, dh2, dh3, dh4, List.Vector.toList_length]; decide)).symm
        rw [show BitVec.ofNat 64 (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3).length = 128#64 by
          simp only [List.length_append, List.length_replicate, dh1, dh2, dh3, List.Vector.toList_length]] at j
        exact j
      sep_rw [Entails.of_eq hjoin_sec4]
      have hd_ev : dhStageEval ourIdSk baseKp bundle = some (dh1, dh2, dh3, some dh4) := by
        dsimp only [dhStageEval]; rw [hdh1, hdh2, hdh3, hopk]; simp only [Bool.false_eq_true, ↓reduceIte]
        change (if (dh4 == List.replicate 32 0#8) = true then none else some (dh1, dh2, dh3, some dh4)) = _; rw [hdh4]; rfl
      have hl160 : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ (some dh4).getD []).length = 160 := by
        simp only [Option.getD, List.length_append, List.length_replicate, dh1, dh2, dh3, dh4, List.Vector.toList_length]
      refine Reaches.mono_pre ?_
        (hok (some dh4) pa5 sa5 rOut hd_ev (Or.inr hl160)
          hpa5_ge hsa5_ge rfl rfl rfl rfl rfl rfl rfl
          (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs4) hcsM4) hcsD4))
      rw [hl160]; simp only [Option.getD, Nat.reduceSub, Nat.reduceAdd]; sep_perm
    · refine reaches_apply_sub (curveAgr_err_open m.Heap m.Block pa4 sa4 ((rb0.sp - 7408#64) + 0x1600#64) baseKp.privateKey opkPk hdh4)
        (by sep_frame; exact Entails.rfl) ?_
      sym_open_inv as ⟨w1, w2, hw1⟩; sym_bind_regs rErr4
      have hopk_back : (ptsToU8 ((rb0.sp - 7408#64) + 0x438#64) .full 1#8 ∗ PublicKeyAt ((rb0.sp - 7408#64) + 0x439#64) .full opkPk) ⊢
          OptPublicKeyAt ((rb0.sp - 7408#64) + 0x438#64) .full bundle.preKeyPublic := by
        rw [hopk]; dsimp only [OptPublicKeyAt]; rw [pure_eq_emp hopk_bnd, emp_sepConj]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
      refine reaches_apply_sub hopk_back (by sep_frame; exact Entails.rfl) ?_
      refine reaches_apply_sub (show PrivateKeyAt ((rb0.sp - 7408#64) + 0x9a0#64) .full baseKp.privateKey ⊢
          ⌜((rb0.sp - 7408#64) + 0x9a0#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo ((rb0.sp - 7408#64) + 0x9a0#64) .full baseKp.privateKey.bytes.toList from Entails.rfl)
        (by sep_frame; exact Entails.rfl) ?_
      sym_open_inv as ⟨_⟩
      refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x9a0#64) 32 (bs := baseKp.privateKey.bytes.toList) (List.Vector.toList_length _) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo_len secBuf 128 (bs := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3)
        (by simp only [List.length_append, List.length_replicate, dh1, dh2, dh3, List.Vector.toList_length]) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit secBuf 128 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit secBuf 160 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
      have hdn : dhStageEval ourIdSk baseKp bundle = none := by
        dsimp only [dhStageEval]; rw [hdh1, hdh2, hdh3, hopk]; simp only [Bool.false_eq_true, ↓reduceIte]
        change (if (dh4 == List.replicate 32 0#8) = true then none else some (dh1, dh2, dh3, some dh4)) = none; rw [hdh4]; rfl
      exact Reaches.mono_pre
        (by simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
        (dh4_err_a90 (rb0 := rb0) (r := rErr4) (rem := rem) (w2 := w2) sretPtr secBuf hctx hsp0 hf_le hw1 rfl rfl rfl
          (simdCsEq_of_cs hsimd hcs4)
          (fun rE he_sp he_1 he_19 he_23 he_25 he_26 he_simd =>
            reaches_mono_pre'
              (herr_k w1 w2 rE hdn he_sp he_1 he_19 he_23 he_25 he_26 he_simd)
              (by sep_perm)))

set_option maxHeartbeats 400000 in
private theorem initiate_dh3_964_to_a6c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Keep : SepProp} {rb0 r6 : MachineRegs} {rem pa3 sa3 : Nat} {post : BitVec 64 → SepProp}
    (sretPtr secBuf : BitVec 64)
    (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 4352 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hdh1 : ((x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList == List.replicate 32 0#8) = false)
    (hdh2 : ((x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList == List.replicate 32 0#8) = false)
    (hsec_ne : secBuf ≠ 0#64) (hsec_bnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hpa3 : 207872 ≤ pa3) (hsa3 : 32 ≤ sa3)
    (hsp : r6.sp = rb0.sp - 7408#64) (hx19 : r6.x19 = sretPtr)
    (hx20 : r6.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : r6.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx22 : r6.x22 = (rb0.sp - 7408#64) + 0x408#64) (hx23 : r6.x23 = (rb0.sp - 7408#64) + 0x80#64)
    (hx24 : r6.x24 = (rb0.sp - 7408#64) + 0x3e8#64) (hx25 : r6.x25 = secBuf)
    (hx26 : r6.x26 = 96#64) (hx29 : r6.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 r6)
    (herr_k : ∀ (w1 w2 : BitVec 64) (rE : MachineRegs),
      let spF := rb0.sp - 7408#64
      dhStageEval ourIdSk baseKp bundle = none →
      rE.sp = spF → rE.x1 = 192#64 → rE.x19 = sretPtr → rE.x23 = spF + 0x80#64 →
      rE.x25 = secBuf → rE.x26 = speTagBaseWord + 10#64 → SimdCsEq rb0 rE →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x153c#64)
        (ctx ∗ regsOwn rE ∗ StackBelow spF rem ∗
          PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
          ptsToUninit (spF + 0x9a0#64) 32 ∗
          ptsToU64 (spF + 0x1600#64) .full 1#64 ∗ ptsToU64 (spF + 0x1608#64) .full w1 ∗
          ptsToU64 (spF + 0x1610#64) .full w2 ∗
          ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
          ptsToU64 (spF + 0x1c70#64) .full 96#64 ∗
          ptsToUninit secBuf 192 ∗ m.Heap pa3 sa3 ∗ Keep) post)
    (hok : ∀ pa4 sa4 (rMid : MachineRegs),
      let spF := rb0.sp - 7408#64
      let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
      let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
      let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
      (dh3 == List.replicate 32 0#8) = false →
      pa3 - 207872 ≤ pa4 → sa3 - 32 ≤ sa4 →
      rMid.sp = spF → rMid.x19 = sretPtr → rMid.x20 = spF + 0x348#64 → rMid.x21 = spF + 0x388#64 →
      rMid.x22 = spF + 0x408#64 → rMid.x23 = spF + 0x80#64 → rMid.x26 = 128#64 →
      rMid.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rMid →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xa6c#64)
        (ctx ∗ regsOwn rMid ∗ StackBelow spF rem ∗
          PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
          PrivateKeyAt (spF + 0x9a0#64) .full baseKp.privateKey ∗
          ptsToUninit (spF + 0x1600#64) 24 ∗
          ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
          ptsToU64 (spF + 0x1c70#64) .full 128#64 ∗
          ptsTo secBuf .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3) ∗
          ptsToUninit (secBuf + 128#64) 32 ∗ ptsToUninit (secBuf + 160#64) 32 ∗
          m.Heap pa4 sa4 ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
    let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x964#64)
      (ctx ∗ regsOwn r6 ∗ StackBelow spF rem ∗
        PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
        PrivateKeyAt (spF + 0x9a0#64) .full baseKp.privateKey ∗
        ptsToUninit (spF + 0x1600#64) 24 ∗
        ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
        ptsToU64 (spF + 0x1c70#64) .full 96#64 ∗
        ptsTo secBuf .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2) ∗
        ptsToUninit (secBuf + 96#64) 96 ∗ m.Heap pa3 sa3 ∗ Keep) post := by
  have hcode := hrm_ctx_initiate hctx
  have hv1 := hpl.no_veneers handshakeInitiateAtom.id 0x974
  have hv2 := hpl.no_veneers handshakeInitiateAtom.id 0x9dc
  have hv3 := hpl.no_veneers handshakeInitiateAtom.id 0x9f4
  have _ := hcode; have _ := hrem; have _ := hsec_ne; have _ := hv1; have _ := hv2; have _ := hv3
  intro spF dh1 dh2
  let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
  have hsec96_sp : ptsToUninit (secBuf + 96#64) 96 =
      (ptsToUninit (secBuf + 96#64) 32 ∗ ptsToUninit (secBuf + 128#64) 32 ∗ ptsToUninit (secBuf + 160#64) 32) := by
    rw [ptsToUninit_add (addr := secBuf + 96#64) (m := 32) (n := 64) (by decide), show (secBuf + 96#64) + 32#64 = secBuf + 128#64 by bv_omega,
      ptsToUninit_add (addr := secBuf + 128#64) (m := 32) (n := 32) (by decide), show (secBuf + 128#64) + 32#64 = secBuf + 160#64 by bv_omega]
  sep_rw [Entails.of_eq hsec96_sp]
  let r6' : MachineRegs := { r6 with sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x22 := spF + 0x408#64, x23 := spF + 0x80#64, x24 := spF + 0x3e8#64, x25 := secBuf, x26 := 96#64, x29 := spF + 0x1c90#64 }
  rw [regs_eq_of_fields r6 r6' (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h23 := hx23) (h24 := hx24) (h25 := hx25) (h26 := hx26) (h29 := hx29) (hsp := hsp)]
  dsimp only [r6', spF]
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_steps to 0x974
  have hmc3_pa : mallocPhysCost 32 ≤ pa3 := Nat.le_trans (mallocPhysCost_le_of_le_1600 (by decide)) hpa3
  have hmc3_sa : mallocSlotsCost 32 ≤ sa3 := Nat.le_trans (mallocSlotsCost_le_32 32) hsa3
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hproto.private_key_calc_agr_ok ((rb0.sp - 7408#64) + 0x1600#64)
    ((rb0.sp - 7408#64) + 0x9a0#64) ((rb0.sp - 7408#64) + 0x3e8#64) .full .full
    baseKp.privateKey bundle.signedPreKeyPublic pa3 sa3)
  have _ : True := by have _ := hmc3_pa; have _ := hmc3_sa; trivial
  clear hmc3_pa hmc3_sa
  have hcs3 := ‹CalleeSavedPreserved _ _›
  cases hdh3 : dh3 == List.replicate 32 0#8
  · refine reaches_apply_sub (curveAgr_ok_open m.Heap m.Block pa3 sa3 ((rb0.sp - 7408#64) + 0x1600#64) baseKp.privateKey bundle.signedPreKeyPublic hdh3)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨dh3Ptr, hdh3_ne, hdh3_bnd⟩; have _ := hdh3_ne; have _ := hdh3_bnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0x9dc; sym_bind_regs rM3
    have hl3len : dh3.length = 32 := List.Vector.toList_length _
    have hl3 : (32#64 : BitVec 64) = BitVec.ofNat 64 dh3.length := by rw [hl3len]
    have hdst_mc3 : rM3.x0.toNat + (BitVec.ofNat 64 dh3.length).toNat ≤ 2 ^ 64 := by rw [hl3len]; change rM3.x0.toNat + 32 ≤ 2 ^ 64; dsimp only [rM3]; bv_omega
    have hsrc_mc3 : rM3.x1.toNat + (BitVec.ofNat 64 dh3.length).toNat ≤ 2 ^ 64 := by rw [hl3len]; change rM3.x1.toNat + 32 ≤ 2 ^ 64; dsimp only [rM3]; omega
    have hlen_mc3 : dh3.length = (BitVec.ofNat 64 dh3.length).toNat := by rw [hl3len]; rfl
    rw [regs_eq_of_fields rM3 { rM3 with x2 := BitVec.ofNat 64 dh3.length } (h2 := hl3)]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hrm_memcpy_uninit_ok .full dh3 hpl hctx)
    have hcsM3 := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0x9f4
    refine reaches_forget_ptsTo_len dh3Ptr 32 (bs := dh3) hl3len (by sep_frame; exact Entails.rfl) ?_
    have hpa4_ge : pa3 - 207872 ≤ pa3 - mallocPhysCost 32 := Nat.sub_le_sub_left (mallocPhysCost_le_of_le_1600 (by decide)) pa3
    have hsa4_ge : sa3 - 32 ≤ sa3 - mallocSlotsCost 32 := Nat.sub_le_sub_left (mallocSlotsCost_le_32 32) sa3
    generalize hpa4_eq : pa3 - mallocPhysCost 32 = pa4 at hpa4_ge ⊢
    generalize hsa4_eq : sa3 - mallocSlotsCost 32 = sa4 at hsa4_ge ⊢
    clear hpa4_eq hsa4_eq
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (dealloc_no_refund_in_hrm_ctx m dh3Ptr 32 pa4 sa4 hpl hs.runtimeCtx hm)
    have hcsD3 := ‹CalleeSavedPreserved _ _›
    refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1600#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1608#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x1610#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x1600#64) 8 8 (by decide)
      (by rw [show ((rb0.sp - 7408#64) + 0x1600#64) + 8#64 = (rb0.sp - 7408#64) + 0x1608#64 by rw [BitVec.add_assoc]; rfl]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x1600#64) 16 8 (by decide)
      (by rw [show ((rb0.sp - 7408#64) + 0x1600#64) + 16#64 = (rb0.sp - 7408#64) + 0x1610#64 by rw [BitVec.add_assoc]; rfl]; sep_frame; exact Entails.rfl) ?_
    have hjoin_sec3 : (ptsTo secBuf .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2) ∗ ptsTo (secBuf + 96#64) .full dh3) =
        ptsTo secBuf .full (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3) := by
      have j := (ptsTo_append (addr := secBuf) (dq := .full) (bs1 := List.replicate 32 0xff#8 ++ dh1 ++ dh2) (bs2 := dh3)
        (by simp only [List.length_append, List.length_replicate, dh1, dh2, dh3, List.Vector.toList_length]; decide)).symm
      rw [show BitVec.ofNat 64 (List.replicate 32 0xff#8 ++ dh1 ++ dh2).length = 96#64 by
        simp only [List.length_append, List.length_replicate, dh1, dh2, List.Vector.toList_length]] at j
      exact j
    sep_rw [Entails.of_eq hjoin_sec3]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0xa6c; sym_bind_regs rMid
    exact reaches_mono_pre'
      (hok pa4 sa4 rMid hdh3 hpa4_ge hsa4_ge rfl rfl rfl rfl rfl rfl rfl rfl
        (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcs3) hcsM3) hcsD3))
      (by simp only [Nat.reduceAdd]; sep_perm)
  · refine reaches_apply_sub (curveAgr_err_open m.Heap m.Block pa3 sa3 ((rb0.sp - 7408#64) + 0x1600#64) baseKp.privateKey bundle.signedPreKeyPublic hdh3)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨w1, w2, hw1⟩; sym_bind_regs rErr3
    refine reaches_apply_sub (show PrivateKeyAt ((rb0.sp - 7408#64) + 0x9a0#64) .full baseKp.privateKey ⊢
        ⌜((rb0.sp - 7408#64) + 0x9a0#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo ((rb0.sp - 7408#64) + 0x9a0#64) .full baseKp.privateKey.bytes.toList from Entails.rfl)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨_⟩
    refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x9a0#64) 32 (bs := baseKp.privateKey.bytes.toList) (List.Vector.toList_length _) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len secBuf 96 (bs := List.replicate 32 0xff#8 ++ dh1 ++ dh2)
      (by simp only [List.length_append, List.length_replicate, dh1, dh2, List.Vector.toList_length]) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit secBuf 96 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit secBuf 128 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit secBuf 160 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
    have hdn : dhStageEval ourIdSk baseKp bundle = none := by
      dsimp only [dhStageEval]; rw [hdh1, hdh2]; simp only [Bool.false_eq_true, ↓reduceIte]
      change (if (dh3 == List.replicate 32 0#8) = true then none else _) = none; rw [hdh3]; rfl
    exact Reaches.mono_pre
      (by simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
      (dh3_err_978 (rb0 := rb0) (r := rErr3) (rem := rem) (w2 := w2) sretPtr secBuf hctx hsp0 hf_le hw1 rfl rfl rfl rfl
        (simdCsEq_of_cs hsimd hcs3)
        (fun rE3 he_sp he_1 he_19 he_23 he_25 he_26 he_simd =>
          reaches_mono_pre'
            (herr_k w1 w2 rE3 hdn he_sp he_1 he_19 he_23 he_25 he_26 he_simd)
            (by sep_perm)))

set_option maxHeartbeats 400000 in
theorem initiate_step_75c_to_b68 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Frame Out : SepProp} {rb0 r5 : MachineRegs} {rem pa2 sa2 : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 4352 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hpa2 : 1039360 ≤ pa2) (hsa2 : 160 ≤ sa2)
    (hsp : r5.sp = rb0.sp - 7408#64) (hx19 : r5.x19 = sretPtr)
    (hx20 : r5.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : r5.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx22 : r5.x22 = (rb0.sp - 7408#64) + 0x408#64) (hx23 : r5.x23 = (rb0.sp - 7408#64) + 0x80#64)
    (hx24 : r5.x24 = (rb0.sp - 7408#64) + 0x3e8#64) (hx29 : r5.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 r5)
    (herr : dhStageEval ourIdSk baseKp bundle = none → ∀ pa' sa',
      pa2 - 1039360 ≤ pa' → sa2 - 160 ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr false ∗ m.Heap pa' sa' ∗ Frame ⊢ Out)
    (hok : ∀ dh1 dh2 dh3 dh4Opt (secBuf : BitVec 64) pa3 sa3 (r7 : MachineRegs),
      let spF := rb0.sp - 7408#64
      let secPrefix := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Opt.getD []
      dhStageEval ourIdSk baseKp bundle = some (dh1, dh2, dh3, dh4Opt) →
      (secPrefix.length = 128 ∨ secPrefix.length = 160) →
      secBuf ≠ 0#64 → secBuf.toNat + 192 ≤ 2 ^ 64 →
      pa2 - 1039360 ≤ pa3 → sa2 - 160 ≤ sa3 →
      r7.sp = spF → r7.x19 = sretPtr → r7.x20 = spF + 0x348#64 → r7.x21 = spF + 0x388#64 →
      r7.x22 = spF + 0x408#64 → r7.x23 = spF + 0x80#64 → r7.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r7 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xb68#64)
        (ctx ∗ regsOwn r7 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
          ptsToUninit spF 0x78 ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
          InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          InitiateWakerSlots pl spF ∗
          ptsToUninit (spF + 0x5f0#64) 0x1670 ∗
          ptsTo (spF + 0x1c60#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
          ptsToU64 (spF + 0x1c70#64) .full (BitVec.ofNat 64 secPrefix.length) ∗
          ptsToUninit (spF + 0x1c78#64) 0x18 ∗
          SavedRegs96 (spF + 0x1c90#64) rb0 ∗
          ptsTo secBuf .full secPrefix ∗
          ptsToUninit (secBuf + BitVec.ofNat 64 secPrefix.length) (192 - secPrefix.length) ∗
          m.Block secBuf 192 ∗ m.Heap pa3 sa3 ∗ Frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out)) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x75c#64)
      (ctx ∗ regsOwn r5 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0x78 ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa2 sa2 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hrm_ctx_initiate hctx
  have hv1 := hpl.no_veneers handshakeInitiateAtom.id 0x974
  have hv2 := hpl.no_veneers handshakeInitiateAtom.id 0x9dc
  have hv3 := hpl.no_veneers handshakeInitiateAtom.id 0x9f4
  have _ := hcode; have _ := hv1; have _ := hv2; have _ := hv3
  have hrem128 : 128 + m.freeStackNeed ≤ rem := by omega
  have h3_eq : 3 * 207872 = 623616 := by clear * -; omega
  have h5_eq : 5 * 207872 = 1039360 := by clear * -; omega
  obtain ⟨C, hC_le, hC1, hC3, hC5, hpa2_C, hpa2_3⟩ :
      ∃ C, (∀ x, 207872 ≤ x ↔ C ≤ x) ∧
        (∀ x y, x - 207872 ≤ y ↔ x - C ≤ y) ∧
        (∀ x y, x - 623616 ≤ y ↔ x - 3 * C ≤ y) ∧
        (∀ x y, x - 1039360 ≤ y ↔ x - 5 * C ≤ y) ∧
        5 * C ≤ pa2 ∧ 623616 ≤ pa2 :=
    ⟨207872, fun _ => Iff.rfl, fun _ _ => Iff.rfl,
      fun _ _ => by rw [h3_eq], fun _ _ => by rw [h5_eq],
      by rw [h5_eq]; exact hpa2, by clear * - hpa2; omega⟩
  clear h3_eq h5_eq hpa2
  intro spF
  refine initiate_dh12_75c_to_964 (rb0 := rb0) (r5 := r5) (rem := rem) (pa2 := pa2) (sa2 := sa2) (Frame := Frame)
    sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr
    ourIk ourIdSk baseKp bundle selfS prev curr hpl hctx hm hproto hs hsp0 hf_le hrem hsret_al hsret_48
    hkpk_len hpa2_3 (by omega)
    hsp hx19 hx20 hx21 hx22 hx23 hx24 hx29 hsimd
    (fun hn pa' sa' hp hs' => by
      clear hpa2_3; rw [hC3] at hp
      exact herr hn pa' sa' (hC5 _ _ |>.mpr (by omega)) (by omega))
    fun secBuf pa3 sa3 r6 hdh1 hdh2 hsec_ne hsec_bnd hpa3 hsa3 h6_sp h6_19 h6_20 h6_21 h6_22 h6_23 h6_24 h6_25 h6_26 h6_29 h6_simd => ?_
  clear hpa2_3; rw [hC3] at hpa3
  let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
  let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
  let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
  let KeepBase := ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x78 ∗
    ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗
    InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
    SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
    PrivateKeyAt (spF + 0x368#64) .full ourIdSk ∗
    PrivateKeyAt (spF + 0x3a8#64) .full baseKp.privateKey ∗
    PublicKeyAt (spF + 0x3c8#64) .full bundle.identityKey.publicKey ∗
    ((PrivateKeyAt (spF + 0x368#64) .full ourIdSk ∗
        PrivateKeyAt (spF + 0x3a8#64) .full baseKp.privateKey ∗
        PublicKeyAt (spF + 0x3c8#64) .full bundle.identityKey.publicKey ∗
        PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
        OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic) -∗
      InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) ∗
    InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x3b0 ∗
    ptsToUninit (spF + 0x9c0#64) 0xc40 ∗ ptsToUninit (spF + 0x1618#64) 0x648 ∗
    ptsToUninit (spF + 0x1c78#64) 0x18 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
    m.Block secBuf 192 ∗ Frame
  refine reaches_mono_pre'
    (initiate_dh3_964_to_a6c (rb0 := rb0) (r6 := r6) (rem := rem) (pa3 := pa3) (sa3 := sa3)
      (Keep := OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic ∗ KeepBase)
      sretPtr secBuf ourIdSk baseKp bundle
      hpl hctx hm hproto hs hsp0 hf_le hrem
      hdh1 hdh2 hsec_ne hsec_bnd (hC_le _ |>.mpr (by omega)) (by omega)
      h6_sp h6_19 h6_20 h6_21 h6_22 h6_23 h6_24 h6_25 h6_26 h6_29 h6_simd
      (fun w1 w2 rE3 hdn he_sp he_1 he_19 he_23 he_25 he_26 he_simd =>
        reaches_mono_pre'
          (dh_finish_err_153c (rb := rE3) (pa := pa3) (sa := sa3) (Frame := Frame)
            sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf
            w1 w2 96#64 ourIk ourIdSk baseKp bundle selfS prev curr
            hpl hctx hm hs hsp0 hf_le hrem128 hsret_al hsret_48 hkpk_len hsec_ne
            he_sp he_1 he_19 he_23 he_25 he_26 he_simd
            (herr hdn pa3 sa3 (hC5 _ _ |>.mpr (by omega)) (by omega)))
          (by dsimp only [spF, KeepBase]; sep_perm))
      (fun pa4 sa4 rMid hdh3 hpa4_ge hsa4_ge hm_sp hm_19 hm_20 hm_21 hm_22 hm_23 hm_26 hm_29 hm_simd => by
        rw [hC1] at hpa4_ge
        refine reaches_mono_pre'
          (initiate_dh4_a6c_to_b68 (rb0 := rb0) (rMid := rMid) (rem := rem) (pa4 := pa4) (sa4 := sa4)
            (Keep := PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗ KeepBase)
            sretPtr secBuf ourIdSk baseKp bundle
            hpl hctx hm hproto hs hsp0 hf_le hrem
            hdh1 hdh2 hdh3 hsec_ne hsec_bnd (hC_le _ |>.mpr (by omega)) (by omega)
            hm_sp hm_19 hm_20 hm_21 hm_22 hm_23 hm_26 hm_29 hm_simd
            (fun w1 w2 rE hdn he_sp he_1 he_19 he_23 he_25 he_26 he_simd =>
              reaches_mono_pre'
                (dh_finish_err_153c (rb := rE) (pa := pa4) (sa := sa4) (Frame := Frame)
                  sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf
                  w1 w2 128#64 ourIk ourIdSk baseKp bundle selfS prev curr
                  hpl hctx hm hs hsp0 hf_le hrem128 hsret_al hsret_48 hkpk_len hsec_ne
                  he_sp he_1 he_19 he_23 he_25 he_26 he_simd
                  (herr hdn pa4 sa4 (hC5 _ _ |>.mpr (by omega)) (by omega)))
                (by dsimp only [spF, KeepBase]; sep_perm))
            (fun dh4Opt pa5 sa5 r7 hd_ev hlen hpa5 hsa5 h7_sp h7_19 h7_20 h7_21 h7_22 h7_23 h7_29 h7_simd => by
              rw [hC1] at hpa5
              refine reaches_apply_sub (sepImp_mp_swap
                (PrivateKeyAt ((rb0.sp - 7408#64) + 0x368#64) .full ourIdSk ∗
                  PrivateKeyAt ((rb0.sp - 7408#64) + 0x3a8#64) .full baseKp.privateKey ∗
                  PublicKeyAt ((rb0.sp - 7408#64) + 0x3c8#64) .full bundle.identityKey.publicKey ∗
                  PublicKeyAt ((rb0.sp - 7408#64) + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
                  OptPublicKeyAt ((rb0.sp - 7408#64) + 0x438#64) .full bundle.preKeyPublic)
                (InitiateParams75c m (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS))
                (by dsimp only [spF, KeepBase]; sep_frame; exact Entails.rfl) ?_
              have h5f0_1670 : (ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x3b0 ∗
                  ptsToUninit ((rb0.sp - 7408#64) + 0x9a0#64) 32 ∗
                  ptsToUninit ((rb0.sp - 7408#64) + 0x9c0#64) 0xc40 ∗
                  ptsToUninit ((rb0.sp - 7408#64) + 0x1600#64) 24 ∗
                  ptsToUninit ((rb0.sp - 7408#64) + 0x1618#64) 0x648) ⊢
                  ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x1670 := by
                rw [ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0x5f0#64) (m := 0x3b0) (n := 0x12c0) (by decide), show ((rb0.sp - 7408#64) + 0x5f0#64) + 0x3b0#64 = (rb0.sp - 7408#64) + 0x9a0#64 by rw [BitVec.add_assoc]; rfl,
                  ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0x9a0#64) (m := 32) (n := 0x12a0) (by decide), show ((rb0.sp - 7408#64) + 0x9a0#64) + 32#64 = (rb0.sp - 7408#64) + 0x9c0#64 by rw [BitVec.add_assoc]; rfl,
                  ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0x9c0#64) (m := 0xc40) (n := 0x660) (by decide), show ((rb0.sp - 7408#64) + 0x9c0#64) + 0xc40#64 = (rb0.sp - 7408#64) + 0x1600#64 by rw [BitVec.add_assoc]; rfl,
                  ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0x1600#64) (m := 24) (n := 0x648) (by decide), show ((rb0.sp - 7408#64) + 0x1600#64) + 24#64 = (rb0.sp - 7408#64) + 0x1618#64 by rw [BitVec.add_assoc]; rfl]
                sep_perm
              refine reaches_apply_sub h5f0_1670 (by sep_frame; exact Entails.rfl) ?_
              exact reaches_mono_pre'
                (hok dh1 dh2 dh3 dh4Opt secBuf pa5 sa5 r7 hd_ev hlen hsec_ne hsec_bnd
                  (hC5 _ _ |>.mpr (by omega)) (by omega) h7_sp h7_19 h7_20 h7_21 h7_22 h7_23 h7_29 h7_simd)
                (by sep_perm)))
          (by dsimp only [spF, KeepBase]; sep_perm)))
    (by dsimp only [spF, KeepBase]; sep_perm)

end LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2
