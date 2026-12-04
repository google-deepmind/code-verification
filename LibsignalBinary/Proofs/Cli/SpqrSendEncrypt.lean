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
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendEncryptErr
import LibsignalBinary.Proofs.Cli.SpqrSendEncryptOkA1
import LibsignalBinary.Proofs.Cli.SpqrSendEncryptOkB
import LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight

/-!
# Verification of `<OutgoingTripleRatchet>::encrypt::<Coins>` (`Cli.SpqrSendEncrypt`)

Proves `0-sorry` the terminating `AbiCallOk` contract (`otr_encrypt_coins_atom_ok`) and the
`SampleNTT` divergence propagation theorem (`otr_encrypt_coins_reaches_stuck`) for
`otrEncryptCoinsAtom` (`219` instructions, `876` bytes) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendEncrypt

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk Reaches
  CodeAtomLoaded StackBelow regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  pure_sepConj_intro_left sepConj_assoc sepConj_mono_left sepExists_intro sepExists_sepConj_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.AES256 (aes256Enc)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.Ratchet (chainHmac chainKeySeed)
open CryptoGames.LibsignalSession (
  ShaCompress ChainKey MessageKeyGenerator SignalMessage OutgoingTripleRatchet aesCbcEncrypt
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (
  spqrDeps spqrHkdfWith spqrV1 send sendPanicsB MlKem
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own KeyPairAt IdentityKeyAt ChainKeyAt
  OutgoingTripleRatchetOwn SignalMessageResultOwn
)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv featuresAesStorageSym)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  spqrSendCoinsAtom otrEncryptCoinsAtom
  CliSpqrSendPlacement CliSpqrSendLoadedCtx
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  SendResultOwn SpqrSendSampleNttTerminates SampleNttStuckPost
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (
  coinsTapePad spqrSendTapeAfter step_atom_call26_enter
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  spqrSendNextPtrAfter spqrSendCoinsSpec otrEncryptPure otrEncryptCoinsSpec
  OtrValidAddrs CliSpqrSendBudgets CliSpqrSendExtDeps
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure (
  sendPanicsPureB_of_sendPanicsB spqrSend_dichotomy maxOverSpqrMsgLen
  otrEncryptPhysNeed otrEncryptSlotsNeed otrEncryptStackNeed
  cmn1_niche_eq_zero cmn1_ne_zero_of_lt_pow63
  SimdCalleeSavedPreserved simdCalleeSavedPreserved_refl simdCalleeSavedPreserved_trans
  simdCalleeSavedPreserved_step simdCalleeSavedPreserved_finish calleeSavedPreserved_of_simd_only
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptErr (otr_encrypt_err_step)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptOkA1 (reaches_trans_ctx_frame)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptOkB (otr_encrypt_ok_step)
open LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams (spqrSend_fmt_bounded)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)

attribute [local irreducible]
  SimdCalleeSavedPreserved SpqrOnceStorageInv
  maxOverSpqrMsgLen ChainKey.messageKeys MessageKeyGenerator.generateKeys
  aesCbcEncrypt SignalMessage.new

private theorem ctx_otr_encrypt_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded otrEncryptCoinsAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

/-! ## 1. `SampleNTT` Divergence Propagation (`otr_encrypt_coins_reaches_stuck`) -/

/-- When `¬ SpqrSendSampleNttTerminates F otr.pqrState (coinsTapePad tape)`, stepping
`otrEncryptCoinsAtom` (`0x000..0x044`) enters `spqrSendCoinsAtom` and propagates its
`SampleNttStuckPost pl` divergence witness. -/
theorem otr_encrypt_coins_reaches_stuck
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl}
    (F : ShaCompress)
    (hpl : CliSpqrSendPlacement pl)
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (rb : MachineRegs)
    (sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr : BitVec 64)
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
  have hcode : ctx ⊢ CodeAtomLoaded otrEncryptCoinsAtom pl := ctx_otr_encrypt_code hctx
  sym_open_inv [OutgoingTripleRatchetOwn]
  sym_stack_alloc 640
  sym_steps to 0x044
  sym_bind_regs rbCall
  let sp := rb.sp - 640#64
  let sretS := sp + 0xe8#64
  have hsp_sub : sp.toNat = rb.sp.toNat - 640 := by
    dsimp only [sp]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 640 ≤ rb.sp.toNat; omega)]
    rfl
  have hspS_al : rbCall.sp.toNat % 16 = 0 := by
    have hspEq : rbCall.sp = sp := by dsimp [rbCall, sp]; bv_omega
    rw [hspEq, hsp_sub]; omega
  have hsretS_al : sretS.toNat % 8 = 0 := by
    dsimp only [sretS, sp]; bv_omega
  have hsretS_bnd : sretS.toNat + 0x48 ≤ 2 ^ 64 := by
    dsimp only [sretS, sp]; bv_omega
  refine step_atom_call26_enter
    (atom := otrEncryptCoinsAtom) (off := 0x44)
    (r := { offset := 0x44, kind := .call26, target := .atom spqrSendCoinsAtom.id 0, addend := 0 })
    hcode (by decide) rfl rfl rfl
    (hpl.no_veneers otrEncryptCoinsAtom.id 0x44) (by decide) (by decide) ?_
  have htb : pl.targetBase (.atom spqrSendCoinsAtom.id 0) = pl.atomAddr spqrSendCoinsAtom.id := by
    simp [Carbon.ObjLink.LinkPlacement.targetBase]
  dsimp only
  rw [htb]
  let rbS : MachineRegs :=
    { rbCall with x30 := (pl.atomAddr otrEncryptCoinsAtom.id + BitVec.ofNat 64 0x44) + 4#64 }
  have hx0S : rbS.x0 = sretS := by dsimp [rbS, rbCall, sretS, sp]; bv_omega
  have hx1S : rbS.x1 = selfPtr := by dsimp [rbS, rbCall]; exact hx1
  have hspS_eq : rbS.sp = rbCall.sp := rfl
  have hstuck := hsend_stuck rbS sretS selfPtr nextPtr .full dqTape otr.pqrState tape
    physAvail slotsAvail (hspS_eq ▸ hspS_al) hx0S hx1S hsretS_al hsretS_bnd
    hself_al (by omega) hpqr_len hdiv hpa hsa
  refine Reaches.mono_pre ?_ hstuck
  have hspCall : rbCall.sp = sp := by dsimp [rbCall, sp]; bv_omega
  have hsret_carve : ptsToUninit (rb.sp - 640#64 + 88#64) 456 ⊢ ptsToUninit sretS 72 := by
    have h1 := Carbon.ptsToUninit_add (addr := rb.sp - 640#64 + 88#64) (m := 144) (n := 312)
      (by decide)
    have h2 := Carbon.ptsToUninit_add (addr := sretS) (m := 72) (n := 240) (by decide)
    have ha : (rb.sp - 640#64 + 88#64) + 144#64 = sretS := by dsimp [sretS, sp]; bv_omega
    rw [show (456 : Nat) = 144 + 312 from rfl, h1, ha,
      show (312 : Nat) = 72 + 240 from rfl, h2]
    sep_cancel
  dsimp only [rbS] at hspS_eq ⊢
  rw [hspCall]
  sep_rw [hsret_carve, Carbon.stackBelow_shrink (sp := sp) (need := sendStuckStack)
    (cap := cap - 640) (by omega)]
  sep_cancel

/-! ## 2. Terminating `AbiCallOk` Contract (`otr_encrypt_coins_atom_ok`) -/

private theorem reaches_open_single_vec {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (bs : List (BitVec 8))
    (hpull : P ⊢ RustVecU8Own block hdrPtr .full bs ∗ R)
    (hk : ∀ (cap : Nat) (bufPtr : BitVec 64),
      hdrPtr.toNat + 24 ≤ 2 ^ 64 →
      bs.length ≤ cap → cap < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      Reaches onExit pc
        (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          (if cap = 0 then emp
           else ptsTo bufPtr .full bs ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
             block bufPtr cap) ∗ R)
        post) :
    Reaches onExit pc P post := by
  have hopen : RustVecU8Own block hdrPtr .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          (if cap = 0 then emp
           else ptsTo bufPtr .full bs ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
             block bufPtr cap)) := by
    unfold RustVecU8Own
    simp only [↓reduceIte]
    exact Entails.rfl
  refine Reaches.mono_pre (Entails.trans hpull (sepConj_mono_left R hopen)) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun cap => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bufPtr => ?_
  rw [sepConj_assoc]
  exact Reaches.pure_left fun ⟨h1, h2, h3, h4, h5⟩ =>
    Reaches.mono_pre (by sep_perm) (hk cap bufPtr h1 h2 h3 h4 h5)

private theorem otr_encrypt_epilogue_step
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Q : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (rb0 rb2 : MachineRegs) (stackNeed : Nat)
    (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hsp0_bnd : 96 ≤ rb0.sp.toNat)
    (hsn : 640 ≤ stackNeed)
    (hrb2_sp : rb2.sp = rb0.sp - 96#64)
    (hsimd : SimdCalleeSavedPreserved rb0 rb2) :
    let sp1 := rb0.sp - 96#64
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x350#64)
      (ctx ∗ regsOwn rb2 ∗
        StackBelow sp1 ((stackNeed - 96 - 544) + 544) ∗
        ptsTo sp1 .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp1 + 16#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
        ptsTo (sp1 + 32#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
        ptsTo (sp1 + 48#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo (sp1 + 64#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo (sp1 + 80#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        Q)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗ Q) := by
  dsimp only
  have hcs02 := calleeSavedPreserved_of_simd_only hsimd
  have hsp1_al : (rb0.sp - 96#64).toNat % 16 = 0 := by bv_omega
  have hrb2_eq : rb2 = { rb2 with sp := rb0.sp - 96#64 } := by
    cases rb2; dsimp only at hrb2_sp ⊢; subst_vars; rfl
  rw [hrb2_eq, show (stackNeed - 96 - 544) + 544 = stackNeed - 96 by omega]
  have hcode : ctx ⊢ CodeAtomLoaded otrEncryptCoinsAtom pl := ctx_otr_encrypt_code hctx
  sym_steps to 0x368
  sym_stack_free
  sym_ret

set_option maxHeartbeats 400000 in
/-- Point-wise `AbiCallOk` contract for `<OutgoingTripleRatchet>::encrypt::<Coins>`
(`otrEncryptCoinsAtom`), assuming `spqrSendCoinsAtom` satisfies `spqrSendCoinsSpec` at `otr.pqrState`
for every stack `sret` slot `sretS`. -/
theorem otr_encrypt_coins_atom_ok_of_send
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets}
    (hpl : CliSpqrSendPlacement pl)
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hmctx : ctx ⊢ m.Ctx)
    (hrctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : CliSpqrSendExtDeps onExit pl ctx m F K B)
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
            otr.pqrState tape physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed)) :
    AbiCallOk onExit (pl.atomAddr otrEncryptCoinsAtom.id) ctx
      (otrEncryptCoinsSpec pl F K m.Heap m.Block sretPtr selfPtr ptPtr localAddrOptPtr
        remoteAddrPtr nextPtr dqPt dqTape otr ptext addrOwn serializedAddrs tape
        physAvail slotsAvail
        (otrEncryptPhysNeed B sendPhysNeed ptext.length)
        (otrEncryptSlotsNeed B sendSlotsNeed ptext.length)
        (otrEncryptStackNeed B m sendStackNeed)) := by
  have hcode : ctx ⊢ CodeAtomLoaded otrEncryptCoinsAtom pl := ctx_otr_encrypt_code hctx
  have hven44 := hpl.no_veneers otrEncryptCoinsAtom.id 0x44
  sym_open_inv [OutgoingTripleRatchetOwn] as ⟨pad7_otr⟩
  have hx0 : rb0.x0 = sretPtr := ‹_›
  have hx1 : rb0.x1 = selfPtr := ‹_›
  have hx2 : rb0.x2 = ptPtr := ‹_›
  have hx3 : rb0.x3 = BitVec.ofNat 64 ptext.length := ‹_›
  have hx4 : rb0.x4 = localAddrOptPtr := ‹_›
  have hx5 : rb0.x5 = remoteAddrPtr := ‹_›
  have hrb0_eq : rb0 = { rb0 with
      x0 := sretPtr, x1 := selfPtr, x2 := ptPtr,
      x3 := BitVec.ofNat 64 ptext.length, x4 := localAddrOptPtr,
      x5 := remoteAddrPtr } := by
    cases rb0; dsimp only at hx0 hx1 hx2 hx3 hx4 hx5 ⊢; subst_vars; rfl
  conv in regsOwn rb0 => rw [hrb0_eq]
  have hsret_al : sretPtr.toNat % 8 = 0 := by omega
  have hsret_bnd : sretPtr.toNat + 120 ≤ 2 ^ 64 := by omega
  have hself_al : selfPtr.toNat % 8 = 0 := by omega
  have hself_bnd : selfPtr.toNat + 200 ≤ 2 ^ 64 := by omega
  have hpt_bnd : ptPtr.toNat + ptext.length < 2 ^ 64 := by omega
  have hpt_len : ptext.length < 2 ^ 30 := by omega
  have hpqr_len : otr.pqrState.length ≤ 300000 := by omega
  have htight : TopStateTight F K otr.pqrState := ‹_›
  have hidx : otr.senderChainKey.index ≠ BitVec.allOnes 32 := ‹_›
  have hterm : SpqrSendSampleNttTerminates F otr.pqrState (coinsTapePad tape) := ‹_›
  have hnp : sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = false := ‹_›
  have hphys_in : otrEncryptPhysNeed B sendPhysNeed ptext.length ≤ physAvail := by omega
  have hslots_in : otrEncryptSlotsNeed B sendSlotsNeed ptext.length ≤ slotsAvail := by omega
  have hpad7 : pad7_otr.length = 7 := by omega
  have hnp_pure := sendPanicsPureB_of_sendPanicsB hnp
  have hsn640 : 640 ≤ otrEncryptStackNeed B m sendStackNeed := by
    unfold otrEncryptStackNeed; simp only [Nat.max_eq_max]; omega
  have hsendPhysOk : sendPhysNeed ≤ physAvail := by
    unfold otrEncryptPhysNeed at hphys_in; simp only [Nat.max_eq_max] at hphys_in; omega
  have hsendSlotsOk : sendSlotsNeed ≤ slotsAvail := by
    unfold otrEncryptSlotsNeed at hslots_in; simp only [Nat.max_eq_max] at hslots_in; omega
  have hself24 : selfPtr.toNat + 24 ≤ 2 ^ 64 := by omega
  sym_stack_alloc 96
  have hsp96 : 96 ≤ rb0.sp.toNat := by omega
  sym_steps to 0x01c
  sym_stack_alloc 544
  have hsp544 : 544 ≤ (rb0.sp - 96#64).toNat := by omega
  have hsp1_al : (rb0.sp - 96#64).toNat % 16 = 0 := by bv_omega
  sym_steps to 0x044
  have hsretS_al : (((rb0.sp - 96#64) - 544#64) + 0xe8#64).toNat % 8 = 0 := by bv_omega
  have hsretS_bnd : (((rb0.sp - 96#64) - 544#64) + 0xe8#64).toNat + 0x48 ≤ 2 ^ 64 := by bv_omega
  have hsendStackOk : sendStackNeed ≤ otrEncryptStackNeed B m sendStackNeed - 96 - 544 := by
    unfold otrEncryptStackNeed; simp only [Nat.max_eq_max]; omega
  sym_call (hsend_ok (((rb0.sp - 96#64) - 544#64) + 0xe8#64))
  have hsimd_send := simdCalleeSavedPreserved_step (simdCalleeSavedPreserved_refl rb0) hcs
  sym_open_inv as ⟨pa1, sa1⟩
  have hpa1_sub : physAvail - sendPhysNeed ≤ pa1 := by omega
  have hsa1_sub : slotsAvail - sendSlotsNeed ≤ sa1 := by omega
  let sp1 := rb0.sp - 96#64
  let remStack := otrEncryptStackNeed B m sendStackNeed - 96 - 544
  rcases spqrSend_dichotomy hnp with
    ⟨err, hsend_err, hspqr_none⟩ | ⟨s, pqrKey, hsend_ok_eq, _, hskey, hspqr_some, hmsg_len⟩
  · -- Error branch: `(send ...).1 = .error (.err err)`
    refine Reaches.mono_pre (by rw [hsend_err]; dsimp only [SendResultOwn]; exact Entails.rfl) ?_
    sym_open_inv as ⟨tail40⟩
    have htail40 : tail40.length = 40 := by omega
    refine Reaches.mono_pre (by
      rw [show (((rb0.sp - 96#64) - 544#64) + 0xe8#64) + 8#64 =
            ((rb0.sp - 96#64) - 544#64) + 0xf0#64 by rw [BitVec.add_assoc]; rfl,
        show (((rb0.sp - 96#64) - 544#64) + 0xe8#64) + 0x20#64 =
            ((rb0.sp - 96#64) - 544#64) + 0x108#64 by rw [BitVec.add_assoc]; rfl]
      exact Entails.rfl) ?_
    sym_steps to 0x050
    sym_branch hbr
    -- Taken (`0x1ec`): format error & return `Err(InvalidState)` (`false` branch auto-pruned)
    sym_bind_regs rbErr
    have hrem_fmt : B.fmtInnerStack ≤ remStack := by
      dsimp only [remStack]; unfold otrEncryptStackNeed; simp only [Nat.max_eq_max]; omega
    have hpa1_fmt : B.fmtInnerPhys ≤ pa1 := by
      unfold otrEncryptPhysNeed at hphys_in; simp only [Nat.max_eq_max] at hphys_in; omega
    have hsa1_fmt : B.fmtInnerSlots ≤ sa1 := by
      unfold otrEncryptSlotsNeed at hslots_in; simp only [Nat.max_eq_max] at hslots_in; omega
    refine reaches_trans_ctx_frame (by sep_frame; exact Entails.rfl)
      (otr_encrypt_err_step hpl hctx hext rbErr sp1 sretPtr remoteAddrPtr err tail40
        pa1 sa1 remStack hsp1_al hsp544 hrem_fmt rfl rfl rfl rfl
        hsret_al hsret_bnd htail40 hpa1_fmt hsa1_fmt
        (by
          have h := spqrSend_fmt_bounded F K otr.pqrState (coinsTapePad tape) hsend_err
          cases err with | invalidParams _ => exact h | _ => trivial))
      fun pc1 => ?_
    sym_open_inv [AesHwStorageInv] as ⟨rb2, pa2, sa2, aesSt⟩
    subst ‹pc1 = _›
    have hrb2_sp : rb2.sp = rb0.sp - 96#64 := ‹_›
    have hsimd_err : SimdCalleeSavedPreserved rbErr rb2 := ‹_›
    have hpa2_sub : pa1 - B.fmtInnerPhys ≤ pa2 := by omega
    have hsa2_sub : sa1 - B.fmtInnerSlots ≤ sa2 := by omega
    have haes_or : aesSt = 0xff#8 ∨ aesSt = 1#8 := ‹_›
    have hotr_repack :
        (RustVecU8Own m.Block selfPtr .full otr.pqrState ∗
          KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
          IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗
          IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
          ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗
          ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter ∗
          ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion ∗
          ptsTo (selfPtr + 0xc1#64) .full pad7_otr) ⊢
        OutgoingTripleRatchetOwn m.Block selfPtr .full otr := by
      unfold OutgoingTripleRatchetOwn
      refine Entails.trans ?_ (sepExists_intro _ pad7_otr)
      exact pure_sepConj_intro_left ⟨hself_bnd, hpad7⟩ Entails.rfl
    have hpa_fin : physAvail - otrEncryptPhysNeed B sendPhysNeed ptext.length ≤ pa2 := by
      unfold otrEncryptPhysNeed; simp only [Nat.max_eq_max]; omega
    have hsa_fin : slotsAvail - otrEncryptSlotsNeed B sendSlotsNeed ptext.length ≤ sa2 := by
      unfold otrEncryptSlotsNeed; simp only [Nat.max_eq_max]; omega
    have hpost_pack :
        (SignalMessageResultOwn m.Block sretPtr .full (.error .invalidState) ∗
          OutgoingTripleRatchetOwn m.Block selfPtr .full otr ∗
          ptsTo ptPtr dqPt ptext ∗
          addrOwn ∗
          CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape)
            (spqrSendTapeAfter F K otr.pqrState tape) ∗
          ptsToU8 (pl.symAddr featuresAesStorageSym) .full aesSt ∗
          SpqrOnceStorageInv pl ∗
          m.Heap pa2 sa2) ⊢
        (otrEncryptCoinsSpec pl F K m.Heap m.Block sretPtr selfPtr ptPtr localAddrOptPtr
          remoteAddrPtr nextPtr dqPt dqTape otr ptext addrOwn serializedAddrs tape
          physAvail slotsAvail
          (otrEncryptPhysNeed B sendPhysNeed ptext.length)
          (otrEncryptSlotsNeed B sendSlotsNeed ptext.length)
          (otrEncryptStackNeed B m sendStackNeed)).post rb0 rb0 := by
      dsimp only [otrEncryptCoinsSpec]
      unfold otrEncryptPure
      rw [hspqr_none]
      dsimp only
      refine Entails.trans ?_ (sepExists_intro _ pa2)
      refine Entails.trans ?_ (sepExists_intro _ sa2)
      refine Entails.trans ?_ (sepExists_intro _ aesSt)
      refine pure_sepConj_intro_left ⟨hpa_fin, hsa_fin, haes_or⟩ ?_
      sep_cancel
    refine Reaches.mono_pre ?_
      (otr_encrypt_epilogue_step hctx rb0 rb2 (otrEncryptStackNeed B m sendStackNeed)
        hsp hsp96 hsn640 hrb2_sp
        (simdCalleeSavedPreserved_trans
          (simdCalleeSavedPreserved_finish rbErr hsimd_send) hsimd_err))
    sep_rw [hotr_repack, hpost_pack]
    dsimp only [otrEncryptCoinsSpec]; sep_cancel
  · -- Success branch: `(send ...).1 = .ok s`
    refine Reaches.mono_pre (by rw [hsend_ok_eq]; dsimp only [SendResultOwn]; exact Entails.rfl) ?_
    refine reaches_open_single_vec m.Block (((rb0.sp - 96#64) - 544#64) + 0xe8#64) s.state
      (by sep_frame; exact Entails.rfl) ?_
    intro stCap stPtr _ hst_le hst_lt63 hst_ne hst_bnd
    refine Reaches.mono_pre (by
      rw [show (((rb0.sp - 96#64) - 544#64) + 0xe8#64) + 8#64 =
            ((rb0.sp - 96#64) - 544#64) + 0xf0#64 by rw [BitVec.add_assoc]; rfl,
        show (((rb0.sp - 96#64) - 544#64) + 0xe8#64) + 16#64 =
            ((rb0.sp - 96#64) - 544#64) + 0xf8#64 by rw [BitVec.add_assoc]; rfl,
        show (((rb0.sp - 96#64) - 544#64) + 0xe8#64) + 0x18#64 =
            ((rb0.sp - 96#64) - 544#64) + 0x100#64 by rw [BitVec.add_assoc]; rfl,
        show (((rb0.sp - 96#64) - 544#64) + 0xe8#64) + 0x30#64 =
            ((rb0.sp - 96#64) - 544#64) + 0x118#64 by rw [BitVec.add_assoc]; rfl]
      exact Entails.rfl) ?_
    sym_steps to 0x050
    sym_branch hbr
    · -- Impossible error jump (`stCap < 2 ^ 63` implies `stCap + 1 != 0`)
      rw [cmn1_ne_zero_of_lt_pow63 hst_lt63] at hbr; cases hbr
    · -- Fallthrough (`0x054`): full `Ok(s)` encrypt pipeline
      sym_bind_regs rbOk
      have hrem_ckmk : B.ckMessageKeysStack ≤ remStack := by
        dsimp only [remStack]; unfold otrEncryptStackNeed; simp only [Nat.max_eq_max]; omega
      have hrem_mkg : B.mkgGenerateKeysStack ≤ remStack := by
        dsimp only [remStack]; unfold otrEncryptStackNeed; simp only [Nat.max_eq_max]; omega
      have hrem_aes : 4336 + Nat.max 256 (Nat.max m.mallocStackNeed B.aesInitStack) ≤ remStack := by
        dsimp only [remStack]; unfold otrEncryptStackNeed; simp only [Nat.max_eq_max]; omega
      have hrem_sm : B.signalMsgNewStack ≤ remStack := by
        dsimp only [remStack]; unfold otrEncryptStackNeed; simp only [Nat.max_eq_max]; omega
      have hrem_nextck : B.ckNextChainKeyStack ≤ remStack := by
        dsimp only [remStack]; unfold otrEncryptStackNeed; simp only [Nat.max_eq_max]; omega
      have hrem_free : m.freeStackNeed ≤ remStack := by
        dsimp only [remStack]; unfold otrEncryptStackNeed; simp only [Nat.max_eq_max]; omega
      have hpa1_ok : mallocPhysCost 32 + mallocPhysCost ((ptext.length / 16 + 1) * 16) +
          maxOverSpqrMsgLen (B.signalMsgNewPhys ((ptext.length / 16 + 1) * 16)) ≤ pa1 := by
        unfold otrEncryptPhysNeed at hphys_in; simp only [Nat.max_eq_max] at hphys_in; omega
      have hsa1_ok : mallocSlotsCost 32 + mallocSlotsCost ((ptext.length / 16 + 1) * 16) +
          maxOverSpqrMsgLen (B.signalMsgNewSlots ((ptext.length / 16 + 1) * 16)) ≤ sa1 := by
        unfold otrEncryptSlotsNeed at hslots_in; simp only [Nat.max_eq_max] at hslots_in; omega
      refine reaches_trans_ctx_frame (by sep_frame; exact Entails.rfl)
        (otr_encrypt_ok_step hpl hctx hmctx hrctx hext rbOk sp1 sretPtr selfPtr ptPtr
          localAddrOptPtr remoteAddrPtr stPtr dqPt otr pad7_otr ptext addrOwn serializedAddrs
          s pqrKey stCap pa1 sa1 remStack
          hsp1_al hsp544 hrem_ckmk hrem_mkg hrem_aes hrem_sm hrem_nextck hrem_free
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          hsret_al hsret_bnd hself_al hself_bnd hpad7 hpt_bnd hpt_len hidx hskey
          hmsg_len hst_le hst_lt63 hst_ne hst_bnd hpa1_ok hsa1_ok haddr)
        fun pc1 => ?_
      sym_open_inv as ⟨rb2, pa5, sa5⟩
      subst ‹pc1 = _›
      have hrb2_sp : rb2.sp = rb0.sp - 96#64 := ‹_›
      have hsimd_ok : SimdCalleeSavedPreserved rbOk rb2 := ‹_›
      have hpa5_sub : pa1 - (mallocPhysCost 32 + mallocPhysCost ((ptext.length / 16 + 1) * 16) +
          maxOverSpqrMsgLen (B.signalMsgNewPhys ((ptext.length / 16 + 1) * 16))) ≤ pa5 := by omega
      have hsa5_sub : sa1 - (mallocSlotsCost 32 + mallocSlotsCost ((ptext.length / 16 + 1) * 16) +
          maxOverSpqrMsgLen (B.signalMsgNewSlots ((ptext.length / 16 + 1) * 16))) ≤ sa5 := by omega
      have hpa_fin : physAvail - otrEncryptPhysNeed B sendPhysNeed ptext.length ≤ pa5 := by
        unfold otrEncryptPhysNeed; simp only [Nat.max_eq_max]; omega
      have hsa_fin : slotsAvail - otrEncryptSlotsNeed B sendSlotsNeed ptext.length ≤ sa5 := by
        unfold otrEncryptSlotsNeed; simp only [Nat.max_eq_max]; omega
      let mks := (otr.senderChainKey.messageKeys F).generateKeys F pqrKey
      let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
      let sm := SignalMessage.new F protoSignalCodec otr.sessionVersion mks.macKey serializedAddrs
        otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter ctext
        otr.localIdentityKey otr.remoteIdentityKey s.msg
      let nextCk : ChainKey :=
        ⟨bytesToKey32 (chainHmac F otr.senderChainKey.key chainKeySeed),
         otr.senderChainKey.index + 1⟩
      let otr' : OutgoingTripleRatchet (List (BitVec 8)) :=
        { otr with senderChainKey := nextCk, pqrState := s.state }
      have hpost_pack :
          (SignalMessageResultOwn m.Block sretPtr .full (.ok (sm, serializedAddrs)) ∗
            OutgoingTripleRatchetOwn m.Block selfPtr .full otr' ∗
            ptsTo ptPtr dqPt ptext ∗
            addrOwn ∗
            CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape)
              (spqrSendTapeAfter F K otr.pqrState tape) ∗
            ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8 ∗
            SpqrOnceStorageInv pl ∗
            m.Heap pa5 sa5) ⊢
          (otrEncryptCoinsSpec pl F K m.Heap m.Block sretPtr selfPtr ptPtr localAddrOptPtr
            remoteAddrPtr nextPtr dqPt dqTape otr ptext addrOwn serializedAddrs tape
            physAvail slotsAvail
            (otrEncryptPhysNeed B sendPhysNeed ptext.length)
            (otrEncryptSlotsNeed B sendSlotsNeed ptext.length)
            (otrEncryptStackNeed B m sendStackNeed)).post rb0 rb0 := by
        dsimp only [otrEncryptCoinsSpec]
        unfold otrEncryptPure
        rw [hspqr_some]
        dsimp only
        refine Entails.trans ?_ (sepExists_intro _ pa5)
        refine Entails.trans ?_ (sepExists_intro _ sa5)
        refine Entails.trans ?_ (sepExists_intro _ 1#8)
        refine pure_sepConj_intro_left ⟨hpa_fin, hsa_fin, Or.inr rfl⟩ ?_
        sep_cancel
      refine Reaches.mono_pre ?_
        (otr_encrypt_epilogue_step hctx rb0 rb2 (otrEncryptStackNeed B m sendStackNeed)
          hsp hsp96 hsn640 hrb2_sp
          (simdCalleeSavedPreserved_trans
            (simdCalleeSavedPreserved_finish rbOk hsimd_send) hsimd_ok))
      sep_rw [hpost_pack]
      dsimp only [otrEncryptCoinsSpec]; sep_cancel

/-- Headline `AbiCallOk` contract for `<OutgoingTripleRatchet>::encrypt::<Coins>`
(`otrEncryptCoinsAtom`), parameterized over universally quantified `spqrSendCoinsAtom` correctness. -/
theorem otr_encrypt_coins_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets}
    (hpl : CliSpqrSendPlacement pl)
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hmctx : ctx ⊢ m.Ctx)
    (hrctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : CliSpqrSendExtDeps onExit pl ctx m F K B)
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
            stateBs tape pa sa sendPhysNeed sendSlotsNeed sendStackNeed)) :
    AbiCallOk onExit (pl.atomAddr otrEncryptCoinsAtom.id) ctx
      (otrEncryptCoinsSpec pl F K m.Heap m.Block sretPtr selfPtr ptPtr localAddrOptPtr
        remoteAddrPtr nextPtr dqPt dqTape otr ptext addrOwn serializedAddrs tape
        physAvail slotsAvail
        (otrEncryptPhysNeed B sendPhysNeed ptext.length)
        (otrEncryptSlotsNeed B sendSlotsNeed ptext.length)
        (otrEncryptStackNeed B m sendStackNeed)) :=
  otr_encrypt_coins_atom_ok_of_send hpl hctx hmctx hrctx hext
    sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr dqPt dqTape otr ptext
    addrOwn serializedAddrs tape physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed
    haddr
    fun sretS => hsend_ok sretS selfPtr nextPtr .full dqTape otr.pqrState tape physAvail slotsAvail

end LibsignalBinary.Proofs.Cli.SpqrSendEncrypt
