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
import ProofLib.Arm64.V5
import ProofLib.Arm64.V4.Arm64WpSteps
import GeneratedLean.VDec.CliV5OtrEncryptCoinsDecomp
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
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs StackBelow emp regsOwn ptsTo ptsToUninit Reaches sepConj_emp pure_sepConj_elim_left pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (Val wpFnTerm V4CallSpec)
open ProofLib.Arm64.V4 (Arm64EnvCtx arm64V4Arch allocaRes)
open ProofLib.Arm64.V4.Bridges (abiCallOk_of_abiLowerSoundTermNoTpidrWith_conseq)
open GeneratedLean.VDec.CliV5OtrEncryptCoinsDecomp (cliOtrEncryptCoins_l2 cliOtrEncryptCoins_ccTable cliOtrEncryptCoins_hints cliOtrEncryptCoins_lowerSoundWith)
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
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad)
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
private theorem otr_encrypt_enter_spqr_send
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {post : BitVec 64 → SepProp} (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (rb : MachineRegs)
    (sretPtr selfPtr ptPtr nextPtr : BitVec 64) (dqPt dqTape : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8))) (ptext : List (BitVec 8))
    (addrOwn R_extra : SepProp) (tape : List (BitVec 8)) (physAvail slotsAvail sendStack cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 640 + sendStack ≤ cap)
    (hx1 : rb.x1 = selfPtr) (_hself_al : selfPtr.toNat % 8 = 0) (_hself_bnd : selfPtr.toNat + 200 ≤ 2 ^ 64)
    (_habsorb : ∀ (Frame : SepProp) (pc' : BitVec 64), (post pc' ∗ Frame) ⊢ post pc') (hsend : ∀ (rbS : MachineRegs) (sretS : BitVec 64),
      rbS.sp.toNat % 16 = 0 → rbS.x0 = sretS → rbS.x1 = selfPtr → sretS.toNat % 8 = 0 → sretS.toNat + 0x48 ≤ 2 ^ 64 →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id) (ctx ∗ regsOwn rbS ∗ StackBelow rbS.sp sendStack ∗ ptsToUninit sretS 0x48 ∗
          RustVecU8Own m.Block selfPtr .full otr.pqrState ∗ CoinsState pl dqTape nextPtr tape ∗ m.Heap physAvail slotsAvail ∗ R_extra) post) :
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id) (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 120 ∗
        OutgoingTripleRatchetOwn m.Block selfPtr .full otr ∗ ptsTo ptPtr dqPt ptext ∗
        addrOwn ∗ CoinsState pl dqTape nextPtr tape ∗ AesHwStorageInv pl ∗ m.Heap physAvail slotsAvail ∗ R_extra) post := by
  let K : SepProp := ∀ₛ pc', post pc' -∗ AtomSep.ExecAt onExit pc'
  let sendV4Spec : V4CallSpec SepProp :=
    { cc := 1
      pre := fun args => match args with
        | [.int .w64 sretS, .int .w64 selfPtr'] =>
          ⌜selfPtr' = selfPtr ∧ sretS.toNat % 8 = 0 ∧ sretS.toNat + 0x48 ≤ 2 ^ 64⌝ ∗
            ptsToUninit sretS 0x48 ∗ RustVecU8Own m.Block selfPtr .full otr.pqrState ∗
            CoinsState pl dqTape nextPtr tape ∗ m.Heap physAvail slotsAvail ∗ R_extra ∗ K
        | _ => ⌜False⌝
      post := fun _ _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun s =>
        match cliOtrEncryptCoins_hints.syms.find? (fun d => d.sym == s) with
        | some d => pl.resolveTarget d.target d.addend
        | none =>
          match cliOtrEncryptCoins_hints.dataRefs.find? (fun d => d.sym == s) with
          | some d => pl.resolveTarget d.target d.addend - BitVec.ofInt 64 d.symAddend
          | none => 0#64
      calls := fun s cc spec => s = 0 ∧ cc = 1 ∧ spec = sendV4Spec
      callsInd := fun _ _ _ => False
      callConvs := cliOtrEncryptCoins_ccTable }
  have hLower := cliOtrEncryptCoins_lowerSoundWith onExit pl ctx envCtx sendStack (fun _ => sendStack)
    (Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel))
    (Entails.trans (Entails.of_eq (sepConj_emp ctx).symm) (Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers otrEncryptCoinsAtom.id))))
    (fun _ _ => Nat.le_refl _) ?_ ?_ ?_
  · let outerSpec : AbiSpec :=
      { stackNeed := 640 + sendStack
        pre := fun r => ⌜r.x1 = selfPtr⌝ ∗ ptsToUninit sretPtr 120 ∗
          OutgoingTripleRatchetOwn m.Block selfPtr .full otr ∗ ptsTo ptPtr dqPt ptext ∗
          addrOwn ∗ CoinsState pl dqTape nextPtr tape ∗ AesHwStorageInv pl ∗
          m.Heap physAvail slotsAvail ∗ R_extra ∗ K
        post := fun _ _ => ⌜False⌝ }
    let v4Spec : V4CallSpec SepProp :=
      { cc := 0
        pre := fun args =>
          ⌜∃ v0 v2 v3 v4 v5 : BitVec 64,
            args = [.int .w64 v0, .int .w64 selfPtr, .int .w64 v2, .int .w64 v3, .int .w64 v4, .int .w64 v5]⌝ ∗
            ptsToUninit sretPtr 120 ∗
            OutgoingTripleRatchetOwn m.Block selfPtr .full otr ∗ ptsTo ptPtr dqPt ptext ∗
            addrOwn ∗ CoinsState pl dqTape nextPtr tape ∗ AesHwStorageInv pl ∗
            m.Heap physAvail slotsAvail ∗ R_extra ∗ K
        post := fun _ _ => ⌜False⌝ }
    have habi : AbiCallOk onExit (pl.atomAddr otrEncryptCoinsAtom.id) ctx outerSpec := by
      refine abiCallOk_of_abiLowerSoundTermNoTpidrWith_conseq (v4Spec := v4Spec) ?_ ?_ ?_ hLower ?_
      · exact Nat.le_refl _
      · intro r
        dsimp only [outerSpec, v4Spec]
        exact pure_sepConj_elim_left fun h1 =>
          pure_sepConj_intro_left ⟨r.x0, r.x2, r.x3, r.x4, r.x5, by rw [← h1]; rfl⟩ Entails.rfl
      · intro r r'; dsimp only [outerSpec, v4Spec]; exact Entails.rfl
      · intro args ab hLay
        dsimp only [v4Spec, wpFnTerm]
        conv_lhs => repeat rw [AtomSep.sepConj_assoc]
        refine pure_sepConj_elim_left ?_
        rintro ⟨v0, v2, v3, v4, v5, rfl⟩
        have hab_al : (ab 0).toNat % 16 = 0 := by
          rcases hLay with ⟨sp0, hsp0_al, rfl⟩
          change (sp0 + BitVec.ofInt 64 (-640)).toNat % 16 = 0
          bv_omega
        have halloca : allocaRes cliOtrEncryptCoins_l2.allocas ab =
            (⌜(ab 0).toNat + 544 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 544) := by
          change (⌜(ab 0).toNat + 544 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 544 ∗ emp)) = _
          rw [sepConj_emp]
        conv_lhs => rw [halloca]
        refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 544 ≤ 2 ^ 64⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun hab_bnd => ?_
        have hs1 := AtomSep.ptsToUninit_add (addr := ab 0) (m := 80) (n := 464) (by decide)
        have hs2 := AtomSep.ptsToUninit_add (addr := ab 0 + 80#64) (m := 8) (n := 456) (by decide)
        have hs3 := AtomSep.ptsToUninit_add (addr := ab 0 + 88#64) (m := 144) (n := 312) (by decide)
        have hs4 := AtomSep.ptsToUninit_add (addr := ab 0 + 232#64) (m := 72) (n := 240) (by decide)
        rw [show (ab 0 + 80#64) + 8#64 = ab 0 + 88#64 by bv_omega] at hs2
        rw [show (ab 0 + 88#64) + 144#64 = ab 0 + 232#64 by bv_omega] at hs3
        conv_lhs =>
          rw [show (544 : Nat) = 80 + 464 from rfl, hs1, show (464 : Nat) = 8 + 456 from rfl, hs2,
            show (456 : Nat) = 144 + 312 from rfl, hs3, show (312 : Nat) = 72 + 240 from rfl, hs4]
        prog_steps 4
        refine Entails.trans (by sep_perm : _ ⊢ OutgoingTripleRatchetOwn m.Block selfPtr .full otr ∗ _) ?_
        unfold OutgoingTripleRatchetOwn
        rw [AtomSep.sepExists_sepConj_left]
        refine AtomSep.sepExists_elim fun _ => ?_
        conv_lhs => repeat rw [AtomSep.sepConj_assoc]
        refine pure_sepConj_elim_left fun _ => ?_
        refine Entails.trans ?_
          (ProofLib.Arm64.V4.wpOps_cons_call_erased (spec := sendV4Spec) (P := emp) ⟨rfl, rfl, rfl⟩ ?_)
        · dsimp only [sendV4Spec, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          rw [sepConj_emp]
          refine Entails.trans ?_ (pure_sepConj_intro_left ⟨rfl,
            by change (ab 0 + 232#64).toNat % 8 = 0; bv_omega,
            by change (ab 0 + 232#64).toNat + 72 ≤ 2 ^ 64; bv_omega⟩ Entails.rfl)
          sep_cancel
        · intro _
          dsimp only [sendV4Spec]
          exact Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.pure_elim False.elim)
    have hcall := habi rb cap hsp hcap
    refine AtomSep.Reaches.iff_execAt.mpr ?_
    have hfalse := AtomSep.Reaches.to_execAt hcall (fun pc' =>
      pure_sepConj_elim_left (fun _ => AtomSep.sepExists_elim fun _ =>
        pure_sepConj_elim_left (fun _ => Entails.trans (AtomSep.sepConj_elim_right _ _)
          (Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.pure_elim False.elim)))))
    refine Entails.trans ?_ hfalse
    dsimp only [outerSpec]
    exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (pure_sepConj_intro_left hx1 Entails.rfl))))
  · intro desc calleeCc sig spec hmem hcc hsig hcall
    rcases hcall with ⟨hsym, hccId, rfl⟩
    simp only [cliOtrEncryptCoins_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | hmem
    · refine ⟨rfl, ?_⟩
      simp only [cliOtrEncryptCoins_ccTable] at hcc
      injection hcc with hcc; subst hcc
      refine AtomSep.ABI.V2.fnSpecAt_of_abiCallOk ?_
      have hflv : sig.flavor = .sysv := by
        simp only [ProofLib.Arm64.V4.callConvToCallSig?] at hsig
        injection hsig with hsig; subst hsig; rfl
      rw [ProofLib.Arm64.V4.V4CallSpec.toCallSpec_toAbiSpec_eq hsig]
      dsimp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec]
      rw [hflv]
      simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]
      intro rbS capS hspS hcapS
      dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, sendV4Spec, ProofLib.Arm64.V4.readCallConvArgs,
        List.map, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs] at hcapS ⊢
      refine AtomSep.Reaches.iff_execAt.mpr ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜rbS.x1 = selfPtr ∧ rbS.x0.toNat % 8 = 0 ∧ rbS.x0.toNat + 0x48 ≤ 2 ^ 64⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ⟨hx1S, hsret_alS, hsret_bndS⟩ => ?_
      have hs := AtomSep.Reaches.iff_execAt.mp (hsend rbS rbS.x0 hspS rfl hx1S hsret_alS hsret_bndS)
      rw [show (BitVec.ofInt 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
      refine Entails.trans ?_ hs
      refine Entails.trans (by sep_perm : _ ⊢
        (ctx ∗ regsOwn rbS ∗ StackBelow rbS.sp capS ∗ ptsToUninit rbS.x0 0x48 ∗
          RustVecU8Own m.Block selfPtr .full otr.pqrState ∗ CoinsState pl dqTape nextPtr tape ∗
          m.Heap physAvail slotsAvail ∗ R_extra ∗ K) ∗ _) (Entails.trans (AtomSep.sepConj_elim_left _ _) ?_)
      sep_rw [AtomSep.stackBelow_shrink (sp := rbS.sp) (need := sendStack) (cap := capS) hcapS]
      sep_perm
    · exfalso
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact absurd hsym (by decide)
  · intro desc hmem
    simp only [cliOtrEncryptCoins_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> rfl
  · intro desc hmem
    simp only [cliOtrEncryptCoins_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;>
      (change pl.resolveTarget _ _ - 0#64 + 0#64 = _; bv_omega)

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
