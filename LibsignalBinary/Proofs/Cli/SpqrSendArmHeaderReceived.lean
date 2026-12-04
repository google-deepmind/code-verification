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
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived2
import LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived3

/-!
# `States::HeaderReceived` Arm Top-Level Exports (`Cli.SpqrSendArmHeaderReceived`)

Exports `send_arm_header_received_cps`, `send_arm_header_received_ok`, and
`send_arm_header_received_reaches_stuck` (handling both normal termination to `SendChainAt0c00`
and `SampleNTT` divergence excuse propagation to `SampleNttStuckPost pl`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.RustStd (callocNonOomSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (V1Send V1State PqRatchetState spqrPolyApi spqrAuthApi MlKem)
open CryptoVerification.SpqrV1Sync.SendTotal (BOkTight)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsAtom CliSpqrSendPlacement
  CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets CliSpqrSendExtDeps)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (CliSpqrSendArmsExtraDeps SendChainAt0c00
  SendArmEntry)
open LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 (headerReceivedArmPhys
  headerReceivedArmSlots headerReceivedArmStack)
open LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived2 (header_received_phase1_to_0694)
open LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived3 (header_received_phase2_from_0694)

export LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 (
  headerReceivedStuckPhys headerReceivedStuckSlots
  headerReceivedArmPhys headerReceivedArmSlots headerReceivedArmStack
)
export LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 (
  headerReceived_send_unpack
)

/-- CPS arm transition for `States::HeaderReceived` (`0x0524..0x0944 -> 0x0c00`). -/
theorem send_arm_header_received_cps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
      calleeStack maxZeroReq callocStack : Nat)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState) (v1Pb : V1State)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F))
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (extra : CliSpqrSendArmsExtraDeps onExit pl ctx m B)
    (hstate_len : stateBs.length < 2 ^ 30)
    (hmax_zero : 2080 ≤ maxZeroReq)
    (hcalloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec m.Heap m.Block maxZeroReq pa sa callocStack))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hstack : headerReceivedArmStack m B callocStack ≤ calleeStack)
    (hbok0 : BOkTight (.headerReceived s))
    {post : BitVec 64 → SepProp}
    (hk : ∀ rbOut sOut, BOkTight sOut.state →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64)
        (ctx ∗ SendChainAt0c00 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
          calleeStack rb0 rbOut stPb sOut ∗ SpqrOnceStorageInv pl) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0524#64)
      (ctx ∗ SendArmEntry pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed
        (headerReceivedArmPhys B + chainAndEncodePhys)
        (headerReceivedArmSlots B + chainAndEncodeSlots)
        calleeStack rb0 rb stPb v1Pb (.headerReceived s) ∗ SpqrOnceStorageInv pl) post :=
  header_received_phase1_to_0694 F K m B sretPtr stateHdrPtr nextPtr dqState dqTape
    stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
    calleeStack maxZeroReq callocStack rb0 rb stPb v1Pb s
    hpl hctx hrt_ctx hm deps extra hstate_len hmax_zero hcalloc hstack hbok0
    fun rbMid ct1Vec esVec _ssVec enc0 enc1 chunk hsend_eq hnp hbok_out =>
      header_received_phase2_from_0694 F K m B sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
        calleeStack callocStack rb0 rbMid stPb s ct1Vec.toList esVec.toList _ _ enc0 enc1 chunk
        hpl hctx hrt_ctx hm deps extra hlog_align hstack hsend_eq hnp
        fun rbOut => hk rbOut _ hbok_out

end LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived
