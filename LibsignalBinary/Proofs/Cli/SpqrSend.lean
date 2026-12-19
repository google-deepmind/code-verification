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
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendChainPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncode5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPanic -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSend1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendEncrypt
import LibsignalBinary.Proofs.Cli.SpqrSendVDecTop

/-!
# Top-Level `spqr::send::<Coins>` & `<OutgoingTripleRatchet>::encrypt::<Coins>` Contracts (`Cli.SpqrSend`)
Assembles `0-sorry` terminating `AbiCallOk`, `SampleNTT` divergence (`SampleNttStuckPost`), and
panic (`⌜False⌝`) contracts for `spqrSendCoinsAtom` and `otrEncryptCoinsAtom` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSend
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs StackBelow CodeAtomLoaded emp regsOwn ptsTo ptsToUninit Reaches sepConj_emp pure_sepConj_elim_left)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress OutgoingTripleRatchet)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrDeps spqrHkdfWith spqrV1 sendPanicsB sendPanicsPureB)
open CryptoVerification.SpqrV1Sync.SendTotal (Encaps1Total)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own OutgoingTripleRatchetOwn)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (SampleNttStuckPost sampleNttStuckPost_absorb)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsAtom otrEncryptCoinsAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SpqrSendSampleNttTerminates)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad step_atom_call26_enter)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (SpqrSendMlKemOk spqrSendCoinsSpec otrEncryptCoinsSpec OtrValidAddrs CliSpqrSendBudgets CliSpqrSendExtDeps SignalMessageBuilder MkgGenerator)
open LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1 (keysUnsampledArmPhys keysUnsampledArmSlots keysUnsampledArmStack)
open LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 (headerReceivedStuckPhys headerReceivedStuckSlots headerReceivedArmPhys headerReceivedArmSlots headerReceivedArmStack)
open LibsignalBinary.Proofs.Cli.SpqrSendChainPure (sendChainCalleeStack)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncode5 (spqrEncodeMaxPhysNeed spqrEncodeMaxSlotsNeed)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure (otrEncryptPhysNeed otrEncryptSlotsNeed otrEncryptStackNeed)
open LibsignalBinary.Proofs.Cli.SpqrSendEncrypt (otr_encrypt_coins_atom_ok otr_encrypt_coins_index_max_panic)
open LibsignalBinary.Proofs.Cli.SpqrSendPanic (sendPanicsB_eq_sendPanicsPureB spqrChainIntoPbMaxPhys)
open LibsignalBinary.Proofs.Cli.SpqrSend1a (CliSpqrSendPanicExtDeps spqr_send_coins_stuck)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecTop (spqr_send_coins_vdec_ok spqr_send_coins_vdec_panic)
attribute [local irreducible]
  CliSpqrSendLoadedCtx spqrChainIntoPbMaxPhys spqrEncodeMaxPhysNeed spqrEncodeMaxSlotsNeed
  TopStateTight SpqrSendSampleNttTerminates Encaps1Total OtrValidAddrs SpqrOnceStorageInv
set_option maxRecDepth 100000

/-! ## 1. Uniform Heap & Stack Budgets for `spqr::send::<Coins>` -/

/-- Uniform physical-page upper bound on `0x0c00..0x123c` chain + serialize + encode steps. -/
@[expose] def spqrSendChainMaxPhys (B : CliSpqrSendBudgets) (addEpochMaxPhys : Nat) : Nat :=
  B.chainFromVnPhys + addEpochMaxPhys + B.chainSendKeyPhys + spqrChainIntoPbMaxPhys + B.msgSerializePhys + B.statesIntoPbPhys + spqrEncodeMaxPhysNeed
/-- Uniform heap-slot upper bound on `0x0c00..0x123c` chain + serialize + encode steps. -/
@[expose] def spqrSendChainMaxSlots (B : CliSpqrSendBudgets) (addEpochMaxSlots : Nat) : Nat :=
  B.chainFromVnSlots + addEpochMaxSlots + B.chainSendKeySlots + 32 + B.msgSerializeSlots + B.statesIntoPbSlots + spqrEncodeMaxSlotsNeed
/-- Maximum physical-page arm budget across all 11 `States::send` variants. -/
@[expose] def spqrSendArmMaxPhys (B : CliSpqrSendBudgets) : Nat := Nat.max (keysUnsampledArmPhys B) (headerReceivedArmPhys B)
/-- Maximum heap-slot arm budget across all 11 `States::send` variants. -/
@[expose] def spqrSendArmMaxSlots (B : CliSpqrSendBudgets) : Nat := Nat.max (keysUnsampledArmSlots B) (headerReceivedArmSlots B)
/-- Uniform physical-page budget for `spqr::send::<Coins>` on `< 2 ^ 30`-byte states. -/
@[expose] def spqrSendPhysNeed (B : CliSpqrSendBudgets) (decodeMaxPhys addEpochMaxPhys : Nat) : Nat :=
  decodeMaxPhys + B.statesFromPbPhys + spqrSendArmMaxPhys B + spqrSendChainMaxPhys B addEpochMaxPhys
/-- Uniform heap-slot budget for `spqr::send::<Coins>` on `< 2 ^ 30`-byte states. -/
@[expose] def spqrSendSlotsNeed (B : CliSpqrSendBudgets) (decodeMaxSlots addEpochMaxSlots : Nat) : Nat :=
  decodeMaxSlots + B.statesFromPbSlots + spqrSendArmMaxSlots B + spqrSendChainMaxSlots B addEpochMaxSlots
/-- Uniform callee stack headroom below `rb.sp - 0x1f80` for `spqr::send::<Coins>`. -/
@[expose] def spqrSendCalleeStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets) (callocStack hookStack : Nat) : Nat :=
  Nat.max B.decodeStateStack (Nat.max B.statesFromPbStack (Nat.max (64 + B.nextChunkStack) (Nat.max (keysUnsampledArmStack m B)
    (Nat.max (headerReceivedArmStack m B callocStack) (Nat.max (272 + hookStack) (Nat.max (sendChainCalleeStack m B) (Nat.max m.mallocStackNeed 176)))))))
/-- Total downward stack budget (`0x1f80`-byte frame + callee headroom) for `spqr::send::<Coins>`. -/
@[expose] def spqrSendStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets) (callocStack hookStack : Nat) : Nat :=
  0x1f80 + spqrSendCalleeStack m B callocStack hookStack
private theorem spqrSendCalleeStack_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {B : CliSpqrSendBudgets} {callocStack hookStack calleeStack : Nat}
    (h : spqrSendCalleeStack m B callocStack hookStack ≤ calleeStack) :
    B.decodeStateStack ≤ calleeStack ∧ B.statesFromPbStack ≤ calleeStack ∧ 64 + B.nextChunkStack ≤ calleeStack ∧
    keysUnsampledArmStack m B ≤ calleeStack ∧ headerReceivedArmStack m B callocStack ≤ calleeStack ∧
    272 + hookStack ≤ calleeStack ∧ sendChainCalleeStack m B ≤ calleeStack ∧ m.mallocStackNeed ≤ calleeStack ∧
    176 ≤ calleeStack ∧ 256 + m.freeStackNeed ≤ calleeStack ∧ B.chainFromVnStack ≤ calleeStack ∧
    B.chainAddEpochStack ≤ calleeStack ∧ B.chainSendKeyStack ≤ calleeStack ∧ 80 ≤ calleeStack ∧
    Nat.max 48 callocStack ≤ calleeStack ∧ B.mlkemFromSeedStack ≤ calleeStack ∧ B.mlkemEncaps1Stack ≤ calleeStack := by
  unfold spqrSendCalleeStack at h
  simp only [Nat.max_le] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hch := h7; unfold sendChainCalleeStack at hch; simp only [Nat.max_le] at hch
  have hku := h4; unfold keysUnsampledArmStack at hku; simp only [Nat.max_le] at hku
  have hhr := h5; unfold headerReceivedArmStack at hhr; simp only [Nat.max_le] at hhr
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hch.1, hch.2.2.1, hch.2.2.2.1, hch.2.2.2.2.1, hhr.1,
    Nat.max_le.mpr ⟨hhr.2.1.1, hhr.2.1.2⟩, hku.2.1, hhr.2.2.1⟩

/-! ## 2. Terminating `AbiCallOk` & Panic Contracts for `spqr::send::<Coins>` -/

/-- Headline `AbiCallOk` contract for `spqr::send::<Coins>` (`spqrSendCoinsAtom`). -/
theorem spqr_send_coins_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    {smBuild : SignalMessageBuilder} {allowOtr : Prop} {mkgGen : MkgGenerator} {allowMlKem : Prop}
    (decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack : Nat) (abortPre : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild allowOtr mkgGen allowMlKem)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre allowOtr allowMlKem)
    (hdec_p : ∀ n, n ≤ 300000 → B.decodeStatePhys n ≤ decodeMaxPhys) (hdec_s : ∀ n, n ≤ 300000 → B.decodeStateSlots n ≤ decodeMaxSlots)
    (hadd_p : ∀ n, n ≤ 300000 → B.chainAddEpochPhys n ≤ addEpochMaxPhys) (hadd_s : ∀ n, n ≤ 300000 → B.chainAddEpochSlots n ≤ addEpochMaxSlots)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac) (stateBs tape : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr spqrSendCoinsAtom.id) ctx (spqrSendCoinsSpec pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail (spqrSendPhysNeed B decodeMaxPhys addEpochMaxPhys)
        (spqrSendSlotsNeed B decodeMaxSlots addEpochMaxSlots) (spqrSendStackNeed m B callocStack hookStack) allowMlKem) := by
  have _ := hlog_align
  exact spqr_send_coins_vdec_ok m F K B decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack abortPre
    hpl hctx hrt_ctx hm_ctx deps pdeps hdec_p hdec_s hadd_p hadd_s sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape physAvail slotsAvail

/-- `spqr::send::<Coins>` (`spqrSendCoinsAtom`) panics into `⌜False⌝` whenever `TopStateTight F K stateBs`, `SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape)`, and `sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) = true` hold. -/
theorem spqr_send_coins_panic {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (hK : Encaps1Total K) (B : CliSpqrSendBudgets) {smBuild : SignalMessageBuilder} {allowOtr : Prop} {mkgGen : MkgGenerator} {allowMlKem : Prop}
    (decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack : Nat) (abortPre : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild allowOtr mkgGen allowMlKem)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre allowOtr allowMlKem)
    (hdec_p : ∀ n, n ≤ 300000 → B.decodeStatePhys n ≤ decodeMaxPhys) (hdec_s : ∀ n, n ≤ 300000 → B.decodeStateSlots n ≤ decodeMaxSlots)
    (hadd_p : ∀ n, n ≤ 300000 → B.chainAddEpochPhys n ≤ addEpochMaxPhys) (hadd_s : ∀ n, n ≤ 300000 → B.chainAddEpochSlots n ≤ addEpochMaxSlots)
    (rb : MachineRegs) (sretPtr stateHdrPtr nextPtr : BitVec 64)
    (dqState dqTape : Dfrac) (stateBs tape : List (BitVec 8)) (pa0 sa0 cap : Nat) (hsp : rb.sp.toNat % 16 = 0)
    (hcap : spqrSendStackNeed m B callocStack hookStack ≤ cap) (hx0 : rb.x0 = sretPtr) (hx1 : rb.x1 = stateHdrPtr)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (hhdr_al : stateHdrPtr.toNat % 8 = 0) (hhdr_bnd : stateHdrPtr.toNat + 24 ≤ 2 ^ 64)
    (hlen : stateBs.length ≤ 300000) (htight : TopStateTight F K stateBs) (hterm : SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape))
    (hpan : sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) = true)
    (hpa : spqrSendPhysNeed B decodeMaxPhys addEpochMaxPhys ≤ pa0) (hsa : spqrSendSlotsNeed B decodeMaxSlots addEpochMaxSlots ≤ sa0)
    (hmlkem : SpqrSendMlKemOk F allowMlKem stateBs := by exact Or.inl trivial) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id) (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x48 ∗
        RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗ CoinsState pl dqTape nextPtr tape ∗ m.Heap pa0 sa0 ∗ SpqrOnceStorageInv pl ∗ abortPre)
      (fun _ => ⌜False⌝) :=
  spqr_send_coins_vdec_panic m F K hK B decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack abortPre
    hpl hctx hrt_ctx hm_ctx deps pdeps hdec_p hdec_s hadd_p hadd_s rb sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape pa0 sa0 cap
    hsp hcap hx0 hx1 hsret_al hsret_bnd hhdr_al hhdr_bnd hlen htight hterm hpan hpa hsa hmlkem

/-! ## 3. Top-Level `<OutgoingTripleRatchet>::encrypt::<Coins>` Contracts -/
private theorem ctx_otr_encrypt_code {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) : ctx ⊢ CodeAtomLoaded otrEncryptCoinsAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
private theorem reaches_frame_absorb {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Keep Frame : SepProp} {post : BitVec 64 → SepProp}
    (habsorb : ∀ (F : SepProp) (pc' : BitVec 64), (post pc' ∗ F) ⊢ post pc') (hcall : Reaches onExit pc Keep post) (hsplit : P ⊢ Keep ∗ Frame) : Reaches onExit pc P post :=
  Reaches.mono_post (habsorb Frame) (Reaches.mono_pre hsplit (Reaches.frame Frame hcall))
private theorem otr_encrypt_enter_spqr_send
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {post : BitVec 64 → SepProp} (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (rb : MachineRegs)
    (sretPtr selfPtr ptPtr nextPtr : BitVec 64) (dqPt dqTape : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8))) (ptext : List (BitVec 8))
    (addrOwn R_extra : SepProp) (tape : List (BitVec 8)) (physAvail slotsAvail sendStack cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 640 + sendStack ≤ cap)
    (hx1 : rb.x1 = selfPtr) (_hself_al : selfPtr.toNat % 8 = 0) (_hself_bnd : selfPtr.toNat + 200 ≤ 2 ^ 64)
    (habsorb : ∀ (Frame : SepProp) (pc' : BitVec 64), (post pc' ∗ Frame) ⊢ post pc') (hsend : ∀ (rbS : MachineRegs) (sretS : BitVec 64),
      rbS.sp.toNat % 16 = 0 → rbS.x0 = sretS → rbS.x1 = selfPtr → sretS.toNat % 8 = 0 → sretS.toNat + 0x48 ≤ 2 ^ 64 →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id) (ctx ∗ regsOwn rbS ∗ StackBelow rbS.sp sendStack ∗ ptsToUninit sretS 0x48 ∗
          RustVecU8Own m.Block selfPtr .full otr.pqrState ∗ CoinsState pl dqTape nextPtr tape ∗ m.Heap physAvail slotsAvail ∗ R_extra) post) :
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id) (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 120 ∗
        OutgoingTripleRatchetOwn m.Block selfPtr .full otr ∗ ptsTo ptPtr dqPt ptext ∗
        addrOwn ∗ CoinsState pl dqTape nextPtr tape ∗ AesHwStorageInv pl ∗ m.Heap physAvail slotsAvail ∗ R_extra) post := by
  have hcode := ctx_otr_encrypt_code hctx; sym_open_inv [OutgoingTripleRatchetOwn]; sym_stack_alloc 640; sym_steps to 0x044; sym_bind_regs rbCall
  let sp := rb.sp - 640#64; let sretS := sp + 0xe8#64
  have hsp_sub : sp.toNat = rb.sp.toNat - 640 := by
    dsimp only [sp]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 640 ≤ rb.sp.toNat; omega)]
    rfl
  have hspS_al : rbCall.sp.toNat % 16 = 0 := by
    have hspEq : rbCall.sp = sp := by dsimp [rbCall, sp]; bv_omega
    rw [hspEq, hsp_sub]; omega
  refine step_atom_call26_enter (atom := otrEncryptCoinsAtom) (off := 0x44)
    (r := { offset := 0x44, kind := .call26, target := .atom spqrSendCoinsAtom.id 0, addend := 0 })
    hcode (by decide) rfl rfl rfl (hpl.no_veneers otrEncryptCoinsAtom.id 0x44) (by decide) (by decide) ?_
  have htb : pl.targetBase (.atom spqrSendCoinsAtom.id 0) = pl.atomAddr spqrSendCoinsAtom.id := by
    simp [AtomSep.ObjLink.LinkPlacement.targetBase]
  dsimp only; rw [htb]; let rbS : MachineRegs := { rbCall with x30 := (pl.atomAddr otrEncryptCoinsAtom.id + BitVec.ofNat 64 0x44) + 4#64 }
  have hcall := hsend rbS sretS hspS_al (by dsimp [rbS, rbCall, sretS, sp]; bv_omega)
    (by dsimp [rbS, rbCall]; exact hx1) (by dsimp [sretS, sp]; bv_omega) (by dsimp [sretS, sp]; bv_omega)
  have hspCall : rbCall.sp = sp := by dsimp [rbCall, sp]; bv_omega
  have hsret_carve : ptsToUninit (rb.sp - 640#64 + 88#64) 456 ⊢ ptsToUninit sretS 72 ∗ emp := by
    have h1 := AtomSep.ptsToUninit_add (addr := rb.sp - 640#64 + 88#64) (m := 144) (n := 312) (by decide)
    have h2 := AtomSep.ptsToUninit_add (addr := sretS) (m := 72) (n := 240) (by decide)
    have ha : (rb.sp - 640#64 + 88#64) + 144#64 = sretS := by dsimp [sretS, sp]; bv_omega
    rw [show (456 : Nat) = 144 + 312 from rfl, h1, ha, show (312 : Nat) = 72 + 240 from rfl, h2, sepConj_emp]
    sep_cancel
  exact reaches_frame_absorb habsorb hcall (by
    dsimp only [rbS]; rw [hspCall]; sep_rw [Entails.trans hsret_carve (by rw [sepConj_emp]; exact Entails.rfl), AtomSep.stackBelow_shrink (sp := sp) (need := sendStack) (cap := cap - 640) (by omega)]; sep_cancel; exact Entails.rfl)

/-- Headline terminating `AbiCallOk` contract for `<OutgoingTripleRatchet>::encrypt::<Coins>` (`otrEncryptCoinsAtom`). -/
theorem otr_encrypt_coins_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    {smBuild : SignalMessageBuilder} {mkgGen : MkgGenerator} {allowMlKem : Prop}
    (decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack : Nat) (abortPre : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild True mkgGen allowMlKem)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre True allowMlKem)
    (hdec_p : ∀ n, n ≤ 300000 → B.decodeStatePhys n ≤ decodeMaxPhys) (hdec_s : ∀ n, n ≤ 300000 → B.decodeStateSlots n ≤ decodeMaxSlots)
    (hadd_p : ∀ n, n ≤ 300000 → B.chainAddEpochPhys n ≤ addEpochMaxPhys) (hadd_s : ∀ n, n ≤ 300000 → B.chainAddEpochSlots n ≤ addEpochMaxSlots)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr : BitVec 64) (dqPt dqTape : Dfrac)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (ptext : List (BitVec 8)) (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (haddr : OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs addrOwn) : AbiCallOk onExit (pl.atomAddr otrEncryptCoinsAtom.id) ctx
      (otrEncryptCoinsSpec pl F K m.Heap m.Block sretPtr selfPtr ptPtr localAddrOptPtr
        remoteAddrPtr nextPtr dqPt dqTape otr ptext addrOwn serializedAddrs tape physAvail slotsAvail
        (otrEncryptPhysNeed B (spqrSendPhysNeed B decodeMaxPhys addEpochMaxPhys) ptext.length)
        (otrEncryptSlotsNeed B (spqrSendSlotsNeed B decodeMaxSlots addEpochMaxSlots) ptext.length)
        (otrEncryptStackNeed B m (spqrSendStackNeed m B callocStack hookStack)) smBuild mkgGen allowMlKem) :=
  otr_encrypt_coins_atom_ok hpl hctx hm_ctx hrt_ctx deps sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr dqPt dqTape
    otr ptext addrOwn serializedAddrs tape physAvail slotsAvail
    (spqrSendPhysNeed B decodeMaxPhys addEpochMaxPhys) (spqrSendSlotsNeed B decodeMaxSlots addEpochMaxSlots)
    (spqrSendStackNeed m B callocStack hookStack) haddr (spqr_send_coins_ok m F K B decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots
      callocStack hookStack abortPre hpl hctx hrt_ctx hm_ctx deps pdeps hdec_p hdec_s hadd_p hadd_s hlog_align)

/-- `<OutgoingTripleRatchet>::encrypt::<Coins>` (`otrEncryptCoinsAtom`) reaches `SampleNttStuckPost pl` whenever `¬ SpqrSendSampleNttTerminates F otr.pqrState (coinsTapePad tape)`. -/
theorem otr_encrypt_coins_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    {smBuild : SignalMessageBuilder} {allowOtr : Prop} {mkgGen : MkgGenerator} {allowMlKem : Prop}
    (decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack : Nat) (abortPre : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild allowOtr mkgGen allowMlKem)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre allowOtr allowMlKem)
    (hdec_p : ∀ n, n ≤ 300000 → B.decodeStatePhys n ≤ decodeMaxPhys) (hdec_s : ∀ n, n ≤ 300000 → B.decodeStateSlots n ≤ decodeMaxSlots)
    (hmlkem : allowMlKem) (rb : MachineRegs)
    (sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr : BitVec 64) (dqPt dqTape : Dfrac)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (ptext : List (BitVec 8))
    (addrOwn : SepProp) (tape : List (BitVec 8)) (physAvail slotsAvail cap : Nat) (hsp : rb.sp.toNat % 16 = 0)
    (hcap : otrEncryptStackNeed B m (spqrSendStackNeed m B callocStack hookStack) ≤ cap) (_hx0 : rb.x0 = sretPtr) (hx1 : rb.x1 = selfPtr)
    (_hx2 : rb.x2 = ptPtr) (_hx3 : rb.x3 = BitVec.ofNat 64 ptext.length) (_hx4 : rb.x4 = localAddrOptPtr) (_hx5 : rb.x5 = remoteAddrPtr)
    (_hsret_al : sretPtr.toNat % 8 = 0) (_hsret_bnd : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 200 ≤ 2 ^ 64)
    (_hpt_bnd : ptPtr.toNat + ptext.length < 2 ^ 64) (_hpt_len : ptext.length < 2 ^ 30)
    (hpqr_len : otr.pqrState.length ≤ 300000) (htight : TopStateTight F K otr.pqrState)
    (hdiv : ¬ SpqrSendSampleNttTerminates F otr.pqrState (coinsTapePad tape))
    (hpa : otrEncryptPhysNeed B (spqrSendPhysNeed B decodeMaxPhys addEpochMaxPhys) ptext.length ≤ physAvail)
    (hsa : otrEncryptSlotsNeed B (spqrSendSlotsNeed B decodeMaxSlots addEpochMaxSlots) ptext.length ≤ slotsAvail) :
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id) (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 120 ∗
        OutgoingTripleRatchetOwn m.Block selfPtr .full otr ∗ ptsTo ptPtr dqPt ptext ∗
        addrOwn ∗ CoinsState pl dqTape nextPtr tape ∗ (AesHwStorageInv pl ∗ SpqrOnceStorageInv pl) ∗ m.Heap physAvail slotsAvail) (SampleNttStuckPost pl) := by
  let sendStack := spqrSendStackNeed m B callocStack hookStack
  have hcap640 : 640 + sendStack ≤ cap := by unfold otrEncryptStackNeed at hcap; simp only [Nat.max_eq_max] at hcap; omega
  obtain ⟨hs_dec, hs_fpb, _, _, _, _, _, _, _, _, _, _, _, hs_80, hs_cz, hs_fs, hs_ec⟩ :=
    spqrSendCalleeStack_bounds (Nat.le_refl (spqrSendCalleeStack m B callocStack hookStack))
  have hsn_stuck : 0x1f80 + Nat.max (Nat.max B.decodeStateStack B.statesFromPbStack)
      (Nat.max (Nat.max 80 callocStack) (Nat.max B.mlkemFromSeedStack B.mlkemEncaps1Stack)) ≤ sendStack :=
    Nat.add_le_add_left
      (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hs_dec, hs_fpb⟩,
        Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hs_80, Nat.le_trans (Nat.le_max_right 48 callocStack) hs_cz⟩,
          Nat.max_le.mpr ⟨hs_fs, hs_ec⟩⟩⟩) _
  have hpa_stuck : B.decodeStatePhys otr.pqrState.length + B.statesFromPbPhys + headerReceivedStuckPhys ≤ physAvail := by
    have h1 : B.decodeStatePhys otr.pqrState.length ≤ decodeMaxPhys := hdec_p otr.pqrState.length hpqr_len
    have h2 : headerReceivedStuckPhys ≤ headerReceivedArmPhys B := by
      unfold headerReceivedStuckPhys headerReceivedArmPhys
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))))
    have h3 : headerReceivedArmPhys B ≤ spqrSendArmMaxPhys B := Nat.le_max_right _ _
    have h4 : spqrSendPhysNeed B decodeMaxPhys addEpochMaxPhys ≤
        otrEncryptPhysNeed B (spqrSendPhysNeed B decodeMaxPhys addEpochMaxPhys) ptext.length :=
      Nat.le_add_right _ _
    have h5 : decodeMaxPhys + B.statesFromPbPhys + spqrSendArmMaxPhys B ≤
        spqrSendPhysNeed B decodeMaxPhys addEpochMaxPhys :=
      Nat.le_add_right _ _
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right h1 _) (Nat.le_trans h2 h3))
      (Nat.le_trans h5 (Nat.le_trans h4 hpa))
  have hsa_stuck : B.decodeStateSlots otr.pqrState.length + B.statesFromPbSlots + headerReceivedStuckSlots ≤ slotsAvail := by
    have h1 : B.decodeStateSlots otr.pqrState.length ≤ decodeMaxSlots := hdec_s otr.pqrState.length hpqr_len
    have h2 : headerReceivedStuckSlots ≤ headerReceivedArmSlots B := by
      unfold headerReceivedStuckSlots headerReceivedArmSlots
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))))
    have h3 : headerReceivedArmSlots B ≤ spqrSendArmMaxSlots B := Nat.le_max_right _ _
    have h4 : spqrSendSlotsNeed B decodeMaxSlots addEpochMaxSlots ≤
        otrEncryptSlotsNeed B (spqrSendSlotsNeed B decodeMaxSlots addEpochMaxSlots) ptext.length :=
      Nat.le_add_right _ _
    have h5 : decodeMaxSlots + B.statesFromPbSlots + spqrSendArmMaxSlots B ≤
        spqrSendSlotsNeed B decodeMaxSlots addEpochMaxSlots :=
      Nat.le_add_right _ _
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right h1 _) (Nat.le_trans h2 h3))
      (Nat.le_trans h5 (Nat.le_trans h4 hsa))
  refine Reaches.mono_pre (by sep_perm)
    (otr_encrypt_enter_spqr_send (m := m) hpl hctx rb sretPtr selfPtr ptPtr nextPtr dqPt dqTape
      otr ptext addrOwn (SpqrOnceStorageInv pl) tape physAvail slotsAvail sendStack cap hsp hcap640 hx1 hself_al hself_bnd
      (fun Frame pc' => sampleNttStuckPost_absorb pl pc' Frame)
      fun rbS sretS hspS hx0S hx1S hsretS_al hsretS_bnd =>
        Reaches.mono_post (fun pc' => sampleNttStuckPost_absorb pl pc' (SpqrOnceStorageInv pl))
          (Reaches.mono_pre (by sep_perm) (Reaches.frame (SpqrOnceStorageInv pl)
            (spqr_send_coins_stuck m F K B callocStack hookStack abortPre hpl hctx hrt_ctx deps pdeps hmlkem
              rbS sretS selfPtr nextPtr .full dqTape otr.pqrState tape physAvail slotsAvail sendStack
              hspS hsn_stuck hx0S hx1S hsretS_al hsretS_bnd hself_al (by omega) hpqr_len htight hdiv hpa_stuck hsa_stuck))))

/-- `<OutgoingTripleRatchet>::encrypt::<Coins>` (`otrEncryptCoinsAtom`) panics into `⌜False⌝` whenever either `spqr::send` panics (`sendPanicsB = true`) or `spqr::send` returns `Some` at `senderChainKey.index = 0xffff_ffff`. -/
theorem otr_encrypt_coins_panic {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (hK : Encaps1Total K) (B : CliSpqrSendBudgets) {smBuild : SignalMessageBuilder} {mkgGen : MkgGenerator} {allowMlKem : Prop}
    (decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack : Nat) (abortPre : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild True mkgGen allowMlKem)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre True allowMlKem)
    (hdec_p : ∀ n, n ≤ 300000 → B.decodeStatePhys n ≤ decodeMaxPhys) (hdec_s : ∀ n, n ≤ 300000 → B.decodeStateSlots n ≤ decodeMaxSlots)
    (hadd_p : ∀ n, n ≤ 300000 → B.chainAddEpochPhys n ≤ addEpochMaxPhys) (hadd_s : ∀ n, n ≤ 300000 → B.chainAddEpochSlots n ≤ addEpochMaxSlots)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide) (rb : MachineRegs)
    (sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr : BitVec 64) (dqPt dqTape : Dfrac)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (ptext : List (BitVec 8))
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8))) (tape : List (BitVec 8)) (physAvail slotsAvail cap : Nat)
    (haddr : OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs addrOwn) (hsp : rb.sp.toNat % 16 = 0)
    (hcap : otrEncryptStackNeed B m (spqrSendStackNeed m B callocStack hookStack) ≤ cap)
    (hx0 : rb.x0 = sretPtr) (hx1 : rb.x1 = selfPtr) (hx2 : rb.x2 = ptPtr) (hx3 : rb.x3 = BitVec.ofNat 64 ptext.length)
    (hx4 : rb.x4 = localAddrOptPtr) (hx5 : rb.x5 = remoteAddrPtr) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 200 ≤ 2 ^ 64)
    (hpt_bnd : ptPtr.toNat + ptext.length < 2 ^ 64) (hpt_len : ptext.length < 2 ^ 30)
    (hpqr_len : otr.pqrState.length ≤ 300000) (htight : TopStateTight F K otr.pqrState)
    (hterm : SpqrSendSampleNttTerminates F otr.pqrState (coinsTapePad tape))
    (hpan : sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨
      (((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true ∧ otr.senderChainKey.index = BitVec.allOnes 32))
    (hpa : otrEncryptPhysNeed B (spqrSendPhysNeed B decodeMaxPhys addEpochMaxPhys) ptext.length ≤ physAvail)
    (hsa : otrEncryptSlotsNeed B (spqrSendSlotsNeed B decodeMaxSlots addEpochMaxSlots) ptext.length ≤ slotsAvail)
    (hmlkem : SpqrSendMlKemOk F allowMlKem otr.pqrState := by exact Or.inl trivial) :
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id) (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 120 ∗
        OutgoingTripleRatchetOwn m.Block selfPtr .full otr ∗ ptsTo ptPtr dqPt ptext ∗
        addrOwn ∗ CoinsState pl dqTape nextPtr tape ∗ (AesHwStorageInv pl ∗ SpqrOnceStorageInv pl) ∗ m.Heap physAvail slotsAvail ∗ abortPre) (fun _ => ⌜False⌝) := by
  let sendPhys := spqrSendPhysNeed B decodeMaxPhys addEpochMaxPhys; let sendSlots := spqrSendSlotsNeed B decodeMaxSlots addEpochMaxSlots
  let sendStack := spqrSendStackNeed m B callocStack hookStack
  have _ := hsret_al; have _ := hsret_bnd
  have hsendPhysOk : sendPhys ≤ physAvail := by unfold otrEncryptPhysNeed at hpa; simp only [Nat.max_eq_max] at hpa; omega
  have hsendSlotsOk : sendSlots ≤ slotsAvail := by unfold otrEncryptSlotsNeed at hsa; simp only [Nat.max_eq_max] at hsa; omega
  by_cases hpan_b : sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true
  · have hpan_pure : sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true := by rwa [← sendPanicsB_eq_sendPanicsPureB]
    have hcap640 : 640 + sendStack ≤ cap := by unfold otrEncryptStackNeed at hcap; simp only [Nat.max_eq_max] at hcap; omega
    exact Reaches.mono_pre (by sep_perm) (otr_encrypt_enter_spqr_send hpl hctx rb sretPtr selfPtr ptPtr nextPtr dqPt dqTape
      otr ptext addrOwn (SpqrOnceStorageInv pl ∗ abortPre) tape physAvail slotsAvail sendStack cap hsp hcap640 hx1 hself_al hself_bnd
      (fun _ _ => pure_sepConj_elim_left False.elim) fun rbS sretS hspS hx0S hx1S hsretS_al hsretS_bnd =>
        spqr_send_coins_panic m F K hK B decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots
          callocStack hookStack abortPre hpl hctx hrt_ctx hm_ctx deps pdeps hdec_p hdec_s hadd_p hadd_s rbS sretS selfPtr nextPtr .full dqTape
          otr.pqrState tape physAvail slotsAvail sendStack hspS (Nat.le_refl _) hx0S hx1S hsretS_al hsretS_bnd hself_al (by omega)
          hpqr_len htight hterm hpan_pure hsendPhysOk hsendSlotsOk hmlkem)
  · have hnp : sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = false := Bool.eq_false_iff.mpr hpan_b
    obtain ⟨hsome, hidx_max⟩ := hpan.resolve_left hpan_b
    exact otr_encrypt_coins_index_max_panic hpl hctx deps pdeps rb sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr
      dqPt dqTape otr ptext addrOwn serializedAddrs tape physAvail slotsAvail sendPhys sendSlots sendStack cap haddr
      hsp hcap hx0 hx1 hx2 hx3 hx4 hx5 hself_al hself_bnd hpt_bnd hpt_len hpqr_len htight hterm hnp hsome hidx_max hpa hsa hmlkem
      (fun sretS => spqr_send_coins_ok m F K B decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots
        callocStack hookStack abortPre hpl hctx hrt_ctx hm_ctx deps pdeps hdec_p hdec_s hadd_p hadd_s hlog_align
        sretS selfPtr nextPtr .full dqTape otr.pqrState tape physAvail slotsAvail)

/-! ## 4. Bundled `CliSpqrSendContracts` Record -/

/-- Bundled machine-level contracts for `spqr::send::<Coins>` and `<OutgoingTripleRatchet>::encrypt::<Coins>` matching `CliExtStoresSpqr` (`ExtDepsStoresSpqr`). -/
structure CliSpqrSendContracts (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack : Nat) (abortPre : SepProp)
    (smBuild : SignalMessageBuilder := CryptoGames.LibsignalSession.SignalMessage.new F CryptoVerification.LibsignalProtoCodec.protoSignalCodec)
    (mkgGen : MkgGenerator := fun g s => g.generateKeys F s)
    (allowMlKem : Prop := True) : Prop where
  spqr_send_ok : ∀ (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac) (stateBs tape : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr spqrSendCoinsAtom.id) ctx (spqrSendCoinsSpec pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape pa sa (spqrSendPhysNeed B decodeMaxPhys addEpochMaxPhys) (spqrSendSlotsNeed B decodeMaxSlots addEpochMaxSlots) (spqrSendStackNeed m B callocStack hookStack) allowMlKem)
  otr_encrypt_coins_ok : ∀ (sr sfp ptp lap rap np : BitVec 64) (dqp dqt : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8)))
      (pt : List (BitVec 8)) (ao : SepProp) (sa_opt : Option (List (BitVec 8))) (tape : List (BitVec 8)) (pa sa : Nat),
      OtrValidAddrs m.Block lap rap sa_opt ao →
      AbiCallOk onExit (pl.atomAddr otrEncryptCoinsAtom.id) ctx (otrEncryptCoinsSpec pl F K m.Heap m.Block sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape pa sa
          (otrEncryptPhysNeed B (spqrSendPhysNeed B decodeMaxPhys addEpochMaxPhys) pt.length)
          (otrEncryptSlotsNeed B (spqrSendSlotsNeed B decodeMaxSlots addEpochMaxSlots) pt.length) (otrEncryptStackNeed B m (spqrSendStackNeed m B callocStack hookStack)) smBuild mkgGen allowMlKem)
  otr_encrypt_coins_stuck : allowMlKem →
      ∀ (rb : MachineRegs) (sr sfp ptp lap rap np : BitVec 64) (dqp dqt : Dfrac)
      (otr : OutgoingTripleRatchet (List (BitVec 8))) (pt : List (BitVec 8)) (ao : SepProp) (tape : List (BitVec 8)) (pa sa cap : Nat),
      rb.sp.toNat % 16 = 0 → otrEncryptStackNeed B m (spqrSendStackNeed m B callocStack hookStack) ≤ cap →
      rb.x0 = sr → rb.x1 = sfp → rb.x2 = ptp → rb.x3 = BitVec.ofNat 64 pt.length → rb.x4 = lap → rb.x5 = rap →
      sr.toNat % 8 = 0 → sr.toNat + 120 ≤ 2 ^ 64 → sfp.toNat % 8 = 0 → sfp.toNat + 200 ≤ 2 ^ 64 →
      ptp.toNat + pt.length < 2 ^ 64 → pt.length < 2 ^ 30 → otr.pqrState.length ≤ 300000 → TopStateTight F K otr.pqrState →
      ¬ SpqrSendSampleNttTerminates F otr.pqrState (coinsTapePad tape) →
      otrEncryptPhysNeed B (spqrSendPhysNeed B decodeMaxPhys addEpochMaxPhys) pt.length ≤ pa →
      otrEncryptSlotsNeed B (spqrSendSlotsNeed B decodeMaxSlots addEpochMaxSlots) pt.length ≤ sa →
      Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id) (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sr 120 ∗
          OutgoingTripleRatchetOwn m.Block sfp .full otr ∗ ptsTo ptp dqp pt ∗ ao ∗ CoinsState pl dqt np tape ∗ (AesHwStorageInv pl ∗ SpqrOnceStorageInv pl) ∗ m.Heap pa sa) (SampleNttStuckPost pl)
  otr_encrypt_coins_panic : ∀ (rb : MachineRegs) (sr sfp ptp lap rap np : BitVec 64) (dqp dqt : Dfrac)
      (otr : OutgoingTripleRatchet (List (BitVec 8))) (pt : List (BitVec 8)) (ao : SepProp) (sa_opt : Option (List (BitVec 8))) (tape : List (BitVec 8)) (pa sa cap : Nat),
      OtrValidAddrs m.Block lap rap sa_opt ao →
      rb.sp.toNat % 16 = 0 → otrEncryptStackNeed B m (spqrSendStackNeed m B callocStack hookStack) ≤ cap →
      rb.x0 = sr → rb.x1 = sfp → rb.x2 = ptp → rb.x3 = BitVec.ofNat 64 pt.length → rb.x4 = lap → rb.x5 = rap →
      sr.toNat % 8 = 0 → sr.toNat + 120 ≤ 2 ^ 64 → sfp.toNat % 8 = 0 → sfp.toNat + 200 ≤ 2 ^ 64 →
      ptp.toNat + pt.length < 2 ^ 64 → pt.length < 2 ^ 30 → otr.pqrState.length ≤ 300000 → TopStateTight F K otr.pqrState →
      SpqrSendSampleNttTerminates F otr.pqrState (coinsTapePad tape) →
      (sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨
        (((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true ∧ otr.senderChainKey.index = BitVec.allOnes 32)) →
      otrEncryptPhysNeed B (spqrSendPhysNeed B decodeMaxPhys addEpochMaxPhys) pt.length ≤ pa →
      otrEncryptSlotsNeed B (spqrSendSlotsNeed B decodeMaxSlots addEpochMaxSlots) pt.length ≤ sa →
      SpqrSendMlKemOk F allowMlKem otr.pqrState →
      Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id) (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sr 120 ∗
          OutgoingTripleRatchetOwn m.Block sfp .full otr ∗ ptsTo ptp dqp pt ∗ ao ∗ CoinsState pl dqt np tape ∗ (AesHwStorageInv pl ∗ SpqrOnceStorageInv pl) ∗ m.Heap pa sa ∗ abortPre) (fun _ => ⌜False⌝)
/-- Constructs `CliSpqrSendContracts` from `CliSpqrSendExtDeps` and `CliSpqrSendPanicExtDeps`. -/
theorem cliSpqrSendContracts_mk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (hK : Encaps1Total K) (B : CliSpqrSendBudgets)
    {smBuild : SignalMessageBuilder} {mkgGen : MkgGenerator} {allowMlKem : Prop}
    (decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack : Nat) (abortPre : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild True mkgGen allowMlKem)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre True allowMlKem)
    (hdec_p : ∀ n, n ≤ 300000 → B.decodeStatePhys n ≤ decodeMaxPhys) (hdec_s : ∀ n, n ≤ 300000 → B.decodeStateSlots n ≤ decodeMaxSlots)
    (hadd_p : ∀ n, n ≤ 300000 → B.chainAddEpochPhys n ≤ addEpochMaxPhys) (hadd_s : ∀ n, n ≤ 300000 → B.chainAddEpochSlots n ≤ addEpochMaxSlots)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide) :
    CliSpqrSendContracts onExit pl ctx m F K B decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack abortPre smBuild mkgGen allowMlKem :=
  { spqr_send_ok := spqr_send_coins_ok m F K B decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack abortPre hpl hctx hrt_ctx hm_ctx deps pdeps hdec_p hdec_s hadd_p hadd_s hlog_align
    otr_encrypt_coins_ok := otr_encrypt_coins_ok m F K B decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack abortPre hpl hctx hrt_ctx hm_ctx deps pdeps hdec_p hdec_s hadd_p hadd_s hlog_align
    otr_encrypt_coins_stuck := otr_encrypt_coins_stuck m F K B decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack abortPre hpl hctx hrt_ctx deps pdeps hdec_p hdec_s
    otr_encrypt_coins_panic := fun rb sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape pa sa cap
        haddr hsp hcap hx0 hx1 hx2 hx3 hx4 hx5 hsret_al hsret_bnd hself_al hself_bnd hpt_bnd hpt_len
        hpqr_len htight hterm hpan hpa hsa hmlkem =>
      otr_encrypt_coins_panic m F K hK B decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots
        callocStack hookStack abortPre hpl hctx hrt_ctx hm_ctx deps pdeps hdec_p hdec_s hadd_p hadd_s
        hlog_align rb sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape pa sa cap haddr hsp hcap
        hx0 hx1 hx2 hx3 hx4 hx5 hsret_al hsret_bnd hself_al hself_bnd hpt_bnd hpt_len hpqr_len
        htight hterm hpan hpa hsa hmlkem }

end LibsignalBinary.Proofs.Cli.SpqrSend
