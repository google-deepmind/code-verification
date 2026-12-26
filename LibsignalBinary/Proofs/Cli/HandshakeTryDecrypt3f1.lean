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
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import

/-!
# `try_decrypt_with_state<Coins>` External `fmt`/`spqr::recv` Hypotheses (`Cli.HandshakeTryDecrypt3f1`)

Defines `ProtocolAddrFmtOk` and `SpqrRecvPanicOk` for `tryDecryptWithStateAtom` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp ptsToUninit regsOwn StackBelow Reaches)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrDeps spqrHkdfWith recv)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (spqrRecvSym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (protocolAddressFmtSym protocolAddressFmtSpec)

/-- Bundled `<ProtocolAddress as Display>::fmt` `AbiCallOk` hypothesis. -/
@[expose] def ProtocolAddrFmtOk (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) : Prop :=
  ∀ addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa,
    AbiCallOk onExit (pl.symAddr protocolAddressFmtSym) ctx
      (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
        nameBytes dev32 pa sa pops.callPhys pops.callSlots pops.callStack)

/-- Bundled `spqr::recv` `.panic` -> `abortPre` divergence contract (`CliExtStoresSpqr.spqr_recv_panic`). -/
@[expose] def SpqrRecvPanicOk (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp) : Prop :=
  ∀ rb stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa cap,
    rb.sp.toNat % 16 = 0 → pops.callStack ≤ cap → rb.x0 = stPtr → rb.x1 = msgPtr → rb.x8 = sretPtr →
    stPtr ≠ 0#64 → stPtr.toNat % 8 = 0 → stPtr.toNat + 24 ≤ 2 ^ 64 →
    msgPtr ≠ 0#64 → msgPtr.toNat % 8 = 0 → msgPtr.toNat + 24 ≤ 2 ^ 64 →
    sretPtr ≠ 0#64 → sretPtr.toNat % 8 = 0 → sretPtr.toNat + 0x30 ≤ 2 ^ 64 →
    stBs.length ≤ 300000 → pops.trPqrValid stBs → msgBs.length ≤ 2097152 →
    (recv (spqrDeps F K) (spqrHkdfWith F) stBs msgBs).isPanic = true →
    pops.spqrRecvTerminates stBs msgBs → pops.spqrRecvPhys ≤ pa → pops.spqrRecvSlots ≤ sa →
    Reaches onExit (pl.symAddr spqrRecvSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x30 ∗
        RustVecU8Own m.Block stPtr dqSt stBs ∗ RustVecU8Own m.Block msgPtr dqMsg msgBs ∗
        SpqrOnceStorageInv pl ∗ m.Heap pa sa ∗ abortPre) (fun _ => ⌜False⌝)

end LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1
