/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Cli.Coins
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.StoresDrop1
public import LibsignalBinary.Proofs.Cli.HandshakeBase
public import LibsignalBinary.Proofs.Cli.HandshakeClone0
public import LibsignalBinary.Proofs.Cli.HandshakeDrops2
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1
import ProofLib.Arm64.IPM
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv

/-!
# MAC-Failure `try_decrypt_with_state<Coins>` Spec & Pure/SL Helpers (`WeakStateTryDecryptErr1`)

Exports `MacFailSpeOwn`, `TryDecryptMacFailPath`, `tryDecryptMacFailSpec`,
the bundled external environment `TdEnv`, and pure/separation-logic layout,
reclaim, and relocation lemmas supporting the ProofLib V5 proof of
`try_decrypt_with_state<Coins>` (`WeakStateTryDecryptErr`).
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep AtomSep.ObjLink AtomSep.IPM
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rdlAllocSpec)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (keyToBytes32_bytesToKey32)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey IdentityKey ChainKey SenderChain ReceiverChain
  RatchetState TripleRatchet SignalMessage MessageType MessageKeyGenerator
)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (MlKem Recv spqrDeps spqrHkdfWith recv recvKeyToSalt?)
open LibsignalBinary.Generated.Cli (
  lanon_f338034f43cf1bed19add95adef97012_5Atom lanon_f338034f43cf1bed19add95adef97012_5AtomId
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims
open LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.Cli.Coins
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (evalMkgGenerateKeys)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeDropGlueChainAtom)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  ofNat64_toNat RelocAt reloc_ptsTo reloc_pair reloc_vecU8
)
open LibsignalBinary.Proofs.Cli.HandshakeDrops2 (
  dropGlueChainSpec handshake_drop_glue_chain_of_code
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  evalIsSelfSend evalDhRatchetStep tryDecryptPhysCost tryDecryptSlotsCost
  tryDecryptStackNeed TryDecryptWithStateBounded
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (
  TryDecryptLoadedCtx td_ctx_drop_chain td_ctx_rodata5
  leBytes64_word64_exact leBytes128_word128_exact
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 (ProtocolAddrFmtOk)

/-! ## 0. `MacFailSpeOwn` & `TryDecryptMacFailPath` Spec -/

/-- Exact ownership of the tag-24 (`InvalidMessage`) string error returned by
`try_decrypt_with_state` when `verifyMac` fails (`tag = 24 ≠ 23 DuplicatedMessage`). -/
@[expose] def MacFailSpeOwn (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64) : SepProp :=
  ∃ₛ (strBs tail16 : List (BitVec 8)),
    SignalProtocolErrorValOwn block sretPtr .full (.withString 24 strBs tail16)

/-- Straight-line pure witness predicate characterizing the `Historical/WeakState`
first-attempt MAC-failure path through `try_decrypt_with_state`. -/
@[expose] def TryDecryptMacFailPath (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage) (msgType : MessageType)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) : Prop :=
  ∃ (localIk remoteIk : IdentityKey) (tr : TripleRatchet (List (BitVec 8)))
    (oldSc : SenderChain) (rk1 : List (BitVec 8)) (recvCk : ChainKey)
    (h32 : (tape.take 32).length = 32)
    (rk2 : List (BitVec 8)) (sendCk : ChainKey)
    (rs' : RatchetState) (mkg : MessageKeyGenerator) (rs2 : RatchetState)
    (spqrOut : Recv) (salt : CryptoGames.HKDF.Salt),
    decodeIdentityKey sd.localIdentityPublic = .ok localIk ∧
    sd.remoteIdentityPublic.isEmpty = false ∧
    decodeIdentityKey sd.remoteIdentityPublic = .ok remoteIk ∧
    pops.trExtract sd (evalIsSelfSend sd recipientName senderName) = .ok tr ∧
    tr.ratchet.receiverChains.length < 5 ∧
    (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none ∧
    tr.ratchet.senderChain = some oldSc ∧
    pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey
      oldSc.ratchetKey.privateKey = .ok (rk1, recvCk) ∧
    pops.createChainEval rk1 sm.senderRatchetKey
      ⟨clampScalar ⟨tape.take 32, h32⟩⟩ = .ok (rk2, sendCk) ∧
    evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs', recvCk) ∧
    pops.consumeMkEval F sm.senderRatchetKey recvCk sm.counter msgType rs' = (.ok mkg, rs2) ∧
    recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut ∧
    pops.spqrRecvTerminates tr.pqrState sm.pqRatchet ∧
    recvKeyToSalt? spqrOut.key = some salt ∧
    pops.verifyMacEval F sm
      (serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32)
      tr.remoteIdentityKey tr.localIdentityKey
      (evalMkgGenerateKeys F (.seed mkg) salt).macKey = false

/-- Strengthened `AbiSpec` for `try_decrypt_with_state<Coins>` on the MAC-failure
path: preserves `MacFailSpeOwn` (`tag = 24 ≠ 23`) instead of erasing the error
tag into `PollReadyVecResultOwn ... none`. -/
@[expose] def tryDecryptMacFailSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := tryDecryptStackNeed m pops
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = statePtr ∧ rb.x2 = senderPtr ∧ rb.x3 = receiverPtr ∧
      rb.x4 = smPtr ∧ rb.x5.truncate 8 = messageTypeByte msgType ∧ rb.x6 = sessType ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      statePtr ≠ 0#64 ∧ statePtr.toNat % 8 = 0 ∧
      senderPtr ≠ 0#64 ∧ senderPtr.toNat % 8 = 0 ∧
      receiverPtr ≠ 0#64 ∧ receiverPtr.toNat % 8 = 0 ∧
      smPtr ≠ 0#64 ∧ smPtr.toNat % 8 = 0 ∧
      smAddrs = sm.addresses ∧
      TryDecryptWithStateBounded F K pops sd sm senderName recipientName tape ∧
      TryDecryptMacFailPath F K pops sd sm msgType
        senderName senderDev32 recipientName recipientDev32 tape ∧
      tryDecryptPhysCost pops sm.ciphertext.length ≤ physAvail ∧
      tryDecryptSlotsCost pops sm.ciphertext.length ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    SessionStructureOwn m.Block statePtr .full sd ∗
    ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
    ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
    SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
    CoinsState pl dqTape nextPtr tape ∗
    CliHwStorageInv pl ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ (pa sa : Nat) (sdErr : ProtoSessionData) (np' : BitVec 64) (tp' : List (BitVec 8)),
      ⌜physAvail - tryDecryptPhysCost pops sm.ciphertext.length ≤ pa ∧
        slotsAvail - tryDecryptSlotsCost pops sm.ciphertext.length ≤ sa⌝ ∗
      MacFailSpeOwn m.Block sretPtr ∗
      SessionStructureOwn m.Block statePtr .full sdErr ∗
      ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
      ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
      SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
      CoinsState pl dqTape np' tp' ∗
      CliHwStorageInv pl ∗
      m.Heap pa sa

/-! ## 1. Stack-Frame Bounds, Spatial Split/Merge Helpers, & Allocator Contracts -/

@[expose] def tdMcs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) : Nat :=
  4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed

/-- V5 16-byte-aligned 1408-byte alloca base bounds for `cliTryDecryptHs_l2`. -/
abbrev TdAbOk (ab : Nat → BitVec 64) : Prop :=
  (ab 0).toNat % 16 = 0 ∧ (ab 0).toNat + 1408 ≤ 2 ^ 64

theorem hide_hyp {Q : SepProp} : Q ⊢ ∃ₛ K : SepProp, ⌜K ⊢ Q⌝ ∗ K :=
  Entails.trans (pure_sepConj_intro_left Entails.rfl Entails.rfl)
    (sepExists_intro (fun K => ⌜K ⊢ Q⌝ ∗ K) Q)

theorem u_split {p q : BitVec 64} {k m n : Nat} (hk : m + n = k)
    (hq : q = p + BitVec.ofNat 64 m) (hbnd : k ≤ 2 ^ 64 := by decide) :
    ptsToUninit p k ⊢ ptsToUninit p m ∗ ptsToUninit q n := by
  subst hk; subst hq; exact Entails.of_eq (ptsToUninit_split p m n hbnd)

theorem u_merge {p q : BitVec 64} {m n k : Nat} (hk : m + n = k)
    (hq : q = p + BitVec.ofNat 64 m) :
    (ptsToUninit p m ∗ ptsToUninit q n) ⊢ ptsToUninit p k := by
  subst hk; subst hq; exact ptsToUninit_merge

theorem u_split_ab0 {p : BitVec 64} {k m n : Nat} (hk : m + n = k := by rfl)
    (hbnd : k ≤ 2 ^ 64 := by decide) :
    ptsToUninit p k ⊢ ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n :=
  u_split hk rfl hbnd

theorem u_merge_ab0 {p : BitVec 64} {m n k : Nat} (hk : m + n = k := by rfl) :
    (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) ⊢ ptsToUninit p k :=
  u_merge hk rfl

theorem u_split_ab {p : BitVec 64} {off k m n off2 : Nat}
    (hk : m + n = k := by rfl) (ho : off + m = off2 := by rfl)
    (hbnd : k ≤ 2 ^ 64 := by decide) :
    ptsToUninit (p + BitVec.ofNat 64 off) k ⊢
      ptsToUninit (p + BitVec.ofNat 64 off) m ∗ ptsToUninit (p + BitVec.ofNat 64 off2) n :=
  u_split hk (by subst ho; rw [BitVec.add_assoc]; congr 1; exact BitVec.ofNat_add off m) hbnd

theorem u_merge_ab {p : BitVec 64} {off m n k off2 : Nat}
    (hk : m + n = k := by rfl) (ho : off + m = off2 := by rfl) :
    (ptsToUninit (p + BitVec.ofNat 64 off) m ∗ ptsToUninit (p + BitVec.ofNat 64 off2) n) ⊢
      ptsToUninit (p + BitVec.ofNat 64 off) k :=
  u_merge hk (by subst ho; rw [BitVec.add_assoc]; congr 1; exact BitVec.ofNat_add off m)

theorem ab_add (base : BitVec 64) {a b c : Nat}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 c := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]

theorem ptsTo_ab_add (base : BitVec 64) {a b c : Nat} {dq : Dfrac} {bs : List (BitVec 8)}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    ptsTo (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b) dq bs ⊢
      ptsTo (base + BitVec.ofNat 64 c) dq bs :=
  Entails.of_eq (congrArg (fun p => ptsTo p dq bs) (ab_add base h))

theorem ptsToU32_ab_add (base : BitVec 64) {a b c : Nat} {dq : Dfrac} {v : BitVec 32}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    ptsToU32 (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b) dq v ⊢
      ptsToU32 (base + BitVec.ofNat 64 c) dq v :=
  Entails.of_eq (congrArg (fun p => ptsToU32 p dq v) (ab_add base h))

theorem ptsToU64_ab_add (base : BitVec 64) {a b c : Nat} {dq : Dfrac} {v : BitVec 64}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    ptsToU64 (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b) dq v ⊢
      ptsToU64 (base + BitVec.ofNat 64 c) dq v :=
  Entails.of_eq (congrArg (fun p => ptsToU64 p dq v) (ab_add base h))

theorem ptsTo_ab_off_eq {base off1 off2 : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (h : off1 = off2 := by decide) :
    ptsTo (base + off1) dq bs ⊢ ptsTo (base + off2) dq bs :=
  Entails.of_eq (congrArg (fun o => ptsTo (base + o) dq bs) h)

theorem ptsTo_of_w128 {p : BitVec 64} {bs : List (BitVec 8)} (h16 : bs.length = 16) :
    ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ⊢ ptsTo p .full bs :=
  Entails.of_eq (congrArg (ptsTo p .full) (leBytes128_word128_exact h16))

theorem u_reclaim1 (p : BitVec 64) (b : BitVec 8) :
    ptsTo p .full [b] ⊢ |==> ptsToUninit p 1 := ptsTo_reclaim_len 1 rfl
theorem u_reclaim2 (p : BitVec 64) (w : BitVec 16) :
    ptsTo p .full (leBytes16 w) ⊢ |==> ptsToUninit p 2 := ptsTo_reclaim_len 2 (by simp [leBytes16])
theorem u_reclaim4 (p : BitVec 64) (w : BitVec 32) :
    ptsTo p .full (leBytes32 w) ⊢ |==> ptsToUninit p 4 := ptsTo_reclaim_len 4 (by simp [leBytes32])
theorem u_reclaim8 (p : BitVec 64) (w : BitVec 64) :
    ptsTo p .full (leBytes64 w) ⊢ |==> ptsToUninit p 8 := ptsTo_reclaim_len 8 (by simp [leBytes64])
theorem u_reclaim16 (p : BitVec 64) (w : BitVec 128) :
    ptsTo p .full (leBytes128 w) ⊢ |==> ptsToUninit p 16 := ptsTo_reclaim_len 16 (by simp [leBytes128])

@[expose] def tdAllocSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (req align physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = BitVec.ofNat 64 req ∧ rb.x1 = BitVec.ofNat 64 align ∧
      1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
      mallocPhysCost req ≤ physAvail ∧ mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧ rb'.x0.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb'.x0 req ∗ block rb'.x0 req ∗
    heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req)

theorem td_alloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (req align pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustAllocSym) ctx
      (tdAllocSpec m.Heap m.Block req align pa sa m.mallocStackNeed) := by
  intro rb cap hsp hcap; dsimp only [tdAllocSpec]
  refine Reaches.mono_pre (by sep_perm :
    _ ⊢ ⌜rb.x0 = BitVec.ofNat 64 req ∧ rb.x1 = BitVec.ofNat 64 align ∧
      1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
      mallocPhysCost req ≤ pa ∧ mallocSlotsCost req ≤ sa⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ m.Heap pa sa)) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, h1, hmax, ha16, hareq, hpa, hsa⟩ => ?_
  have hreq_eq : rb.x0.toNat = req := by rw [hx0, ofNat64_toNat (Nat.lt_of_le_of_lt hmax (by decide))]
  have hal_eq : rb.x1.toNat = align := by rw [hx1, ofNat64_toNat (by omega)]
  have hcall := rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm rb cap hsp hcap
  dsimp only [rdlAllocSpec] at hcall
  refine Reaches.mono_pre ?_ (Reaches.mono_post (fun _ => ?_) hcall)
  · have hpre : 1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ MAX_MALLOC_REQ ∧ rb.x1.toNat ≤ 16 ∧
        rb.x1.toNat ≤ rb.x0.toNat ∧ mallocPhysCost rb.x0.toNat ≤ pa ∧ mallocSlotsCost rb.x0.toNat ≤ sa :=
      ⟨by omega, by omega, by omega, by omega, by rwa [hreq_eq], by rwa [hreq_eq]⟩
    refine Entails.trans (by sep_perm : _ ⊢ m.Heap pa sa ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) ?_
    exact Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hpre Entails.rfl)) (by sep_perm)
  · refine sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    rw [hreq_eq]
    exact pure_sepConj_elim_left fun ⟨hnz, hal, _, hbnd⟩ => pure_sepConj_intro_left ⟨hnz, hal, hbnd⟩ Entails.rfl

theorem td_dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq
    (spec := VerifiedLibraries.Mallocng.freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

/-! ## 2. Bundled External Proof Environment (`TdEnv`) -/

/-- Bundled external proof context for `try_decrypt_with_state<Coins>` V5 helpers. -/
structure TdEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp) where
  hpl      : CliHrmPlacement pl
  hndef_mc : pl.undefWeak "memcpy" = false
  hctx     : ctx ⊢ TryDecryptLoadedCtx pl
  hrt      : ctx ⊢ RuntimeLoadedCtx pl
  hm       : ctx ⊢ m.Ctx
  pext     : CliExtProtocol onExit pl ctx m F K pops abortPre
  hfmt_ok  : ProtocolAddrFmtOk onExit pl ctx m pops
  hmlkem   : pops.allowMlKem

section TdEnvMethods
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
variable {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
variable {pops : CliProtocolModelOps} {abortPre : SepProp}
variable (E : TdEnv (ctx := ctx) m F K pops abortPre)
include E

theorem TdEnv.rodata5 :
    ctx ⊢ ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId) .discarded
      lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes :=
  Entails.trans (td_ctx_rodata5 E.hctx)
    (roDataAtomLoaded_noRelocs (atom := lanon_f338034f43cf1bed19add95adef97012_5Atom) (pl := pl) (by decide))

theorem TdEnv.dropChainOk (ptr : BitVec 64) (ch : ProtoChainData) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueChainAtom.id) ctx
      (dropGlueChainSpec m.Heap m.Block ptr ch pa sa m.freeStackNeed) :=
  handshake_drop_glue_chain_of_code m ptr ch pa sa E.hpl (td_ctx_drop_chain E.hctx) E.hrt E.hm

end TdEnvMethods

/-! ## 3. Shared Layout Abbrevs, Pure, Reclaim, & Relocation Helpers -/

/-- Shared stack layout of `tr` fields + `CreateChainResultOwn` at `ab 0 + 56..472` (V5 `+28` shift). -/
abbrev TdTrMid (block : BitVec 64 → Nat → SepProp) (b : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (rk1 : List (BitVec 8)) (recvCk : ChainKey) : SepProp :=
  VecProtoChainOwn block (b + 56#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
  OptSenderChainAt (b + 80#64) .full (some oldSc) ∗
  ptsTo (b + 184#64) .full (List.replicate 32 0#8) ∗
  ptsToU64 (b + 216#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
  ptsToU32 (b + 224#64) .full tr.ratchet.previousCounter ∗
  ptsToUninit (b + 228#64) 4 ∗
  RustVecU8Own block (b + 232#64) .full tr.pqrState ∗
  IdentityKeyAt (b + 256#64) .full tr.localIdentityKey ∗
  IdentityKeyAt (b + 288#64) .full tr.remoteIdentityKey ∗
  ptsToUninit (b + 320#64) 80 ∗
  CreateChainResultOwn block (b + 400#64) .full (.ok (rk1, recvCk))

/-- Shared unpacked `SignalMessage` fields at `smPtr`. -/
abbrev SmUnpacked (block : BitVec 64 → Nat → SepProp) (smPtr : BitVec 64) (dqSm : Dfrac)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (pad : List (BitVec 8)) : SepProp :=
  RustVecU8Own block smPtr dqSm sm.pqRatchet ∗
  RustBoxSliceOwn block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
  RustBoxSliceOwn block (smPtr + 0x28#64) dqSm sm.serialized ∗
  PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
  OptBoxSliceOwn block (smPtr + 0x58#64) dqSm smAddrs ∗
  ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
  ptsToU32 (smPtr + 0x6c#64) dqSm sm.previousCounter ∗
  ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion ∗
  ptsTo (smPtr + 0x71#64) dqSm pad

theorem vecBacking_full {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {cap : Nat} {bs : List (BitVec 8)} :
    (if cap = 0 then emp else ptsTo p .full bs ∗
      (if (Dfrac.full : Dfrac) = .full then
        ptsToUninit (p + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block p cap
       else emp)) =
    (if cap = 0 then emp else ptsTo p .full bs ∗
      ptsToUninit (p + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block p cap) := by
  simp only [↓reduceIte]

theorem mul_104_bv {n : Nat} (h : 104 * n < 2 ^ 64) :
    BitVec.ofNat 64 n * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) =
      BitVec.ofNat 64 (104 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, ofNat64_toNat (by omega),
      show (BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat = 104 from rfl,
      ofNat64_toNat h, Nat.mul_comm, Nat.mod_eq_of_lt h]

theorem ab0_bound {ab : Nat → BitVec 64} (hab : TdAbOk ab) :
    (ab 0).toNat + 1408 ≤ 2 ^ 64 := hab.2

theorem ab0_off_bound {ab : Nat → BitVec 64} (hab : TdAbOk ab)
    {off len : Nat} (hle : off + len ≤ 1408) :
    (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have h1408 := hab.2
  by_cases h0 : len = 0
  · subst h0; simp only [Nat.add_zero]; exact Nat.le_of_lt (ab 0 + BitVec.ofNat 64 off).isLt
  · rw [BitVec.toNat_add, ofNat64_toNat (by omega),
        Nat.mod_eq_of_lt (a := (ab 0).toNat + off) (by omega)]
    omega

theorem ab0_off_ne_zero {ab : Nat → BitVec 64} (hab : TdAbOk ab)
    {off : Nat} (hpos : 0 < off := by decide) (hle : off < 1408) :
    ab 0 + BitVec.ofNat 64 off ≠ 0#64 := by
  have h1408 := hab.2
  intro heq
  have hto : (ab 0 + BitVec.ofNat 64 off).toNat = 0 := by rw [heq]; rfl
  rw [BitVec.toNat_add, ofNat64_toNat (by omega),
      Nat.mod_eq_of_lt (a := (ab 0).toNat + off) (by omega)] at hto
  omega

theorem ab0_align8 {ab : Nat → BitVec 64} (hab : TdAbOk ab)
    {off : Nat} (hmod : off % 8 = 0 := by decide) (hle : off < 1408) :
    (ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have h1408 := hab.2
  have hm16 := hab.1
  rw [BitVec.toNat_add, ofNat64_toNat (by omega),
      Nat.mod_eq_of_lt (a := (ab 0).toNat + off) (by omega)]
  omega

theorem ptsTo_join_step {p q : BitVec 64} {dq : Dfrac} {a b : List (BitVec 8)}
    (hq : q = p + BitVec.ofNat 64 a.length) (hsum : a.length + b.length ≤ 2 ^ 64) :
    (ptsTo p dq a ∗ ptsTo q dq b) = ptsTo p dq (a ++ b) := by
  subst hq; exact (ptsTo_append hsum).symm

theorem reclaim_vec_backing {buf : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hle : bs.length ≤ cap) :
    (ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit buf cap := by
  ipm enter as [hbs, hun]
  ipm update hu1 consuming hbs by ptsTo_reclaim (addr := buf) (bs := bs)
  ipm have hall consuming [hu1, hun] by ptsToUninit_merge (addr := buf) (m := bs.length) (n := cap - bs.length)
  rw [Nat.add_sub_of_le hle]; ipm update intro; ipm goal exact hall

theorem reclaim_optSenderChain (p : BitVec 64) (sc : Option SenderChain) :
    OptSenderChainAt p .full sc ⊢ |==> ptsToUninit p 104 := by
  cases sc with
  | none =>
    dsimp only [OptSenderChainAt]; ipm enter as ⟨pad100, [pure hp, htag, hpad]⟩
    ipm update hu1 consuming htag by ptsToU32_to_uninit p 0#32
    ipm update hu2 consuming hpad by ptsTo_reclaim_len 100 hp.2
    ipm have hall consuming [hu1, hu2] by u_merge_ab0 (p := p) (m := 4) (n := 100) (k := 104) rfl
    ipm update intro; ipm goal exact hall
  | some s =>
    dsimp only [OptSenderChainAt, KeyPairAt, PublicKeyAt, PrivateKeyAt, ChainKeyAt]
    ipm enter as [pure _h0, htag, [[pure _h1, [[pure _h2, hpk], [pure _h3, hsk]]], [pure _h4, hck, hidx]]]
    ipm update hu0 consuming htag by ptsToU32_to_uninit p 1#32
    ipm update hu1 consuming hpk by ptsTo_reclaim_len 32 s.ratchetKey.publicKey.bytes.toList_length
    ipm update hu2 consuming hsk by ptsTo_reclaim_len 32 s.ratchetKey.privateKey.bytes.toList_length
    ipm update hu3 consuming hck by ptsTo_reclaim_len (bs := keyToBytes32 s.chainKey.key) 32 (by simp [keyToBytes32])
    ipm update hu4 consuming hidx by ptsToU32_to_uninit (p + 68#64 + 32#64) s.chainKey.index
    ipm have hu2 consuming hu2 by Entails.of_eq (congrArg (ptsToUninit · 32) (ab_add p (a := 4) (b := 32) (c := 36)))
    ipm have hu4 consuming hu4 by Entails.of_eq (congrArg (ptsToUninit · 4) (ab_add p (a := 68) (b := 32) (c := 100)))
    ipm have hu01 consuming [hu0, hu1] by u_merge_ab0 (p := p) (m := 4) (n := 32) (k := 36) rfl
    ipm have hu02 consuming [hu01, hu2] by u_merge_ab0 (p := p) (m := 36) (n := 32) (k := 68) rfl
    ipm have hu03 consuming [hu02, hu3] by u_merge_ab0 (p := p) (m := 68) (n := 32) (k := 100) rfl
    ipm have hall consuming [hu03, hu4] by u_merge_ab0 (p := p) (m := 100) (n := 4) (k := 104) rfl
    ipm update intro; ipm goal exact hall

theorem reclaim_tr_to_err_slots (block : BitVec 64 → Nat → SepProp) (ab : Nat → BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) :
    TripleRatchetOwn block (ab 0 + 56#64) .full tr ⊢
      |==> (VecProtoChainOwn block (ab 0 + 56#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
        ptsToUninit (ab 0 + 80#64) 152 ∗ RustVecU8Own block (ab 0 + 232#64) .full tr.pqrState ∗
        ptsToUninit (ab 0 + 256#64) 64) := by
  dsimp only [TripleRatchetOwn, RatchetStateOwn, IdentityKeyAt, PublicKeyAt]
  ipm enter as [pure _h0, ⟨pad, [pure hp, hrcs, hosc, hrk, hmfj, hpc, hpadP]⟩, hpqr, [pure _h2, hlik], [pure _h3, hrik]]
  ipm update huSc consuming hosc by reclaim_optSenderChain (ab 0 + 56#64 + 24#64) tr.ratchet.senderChain
  ipm update huRk consuming hrk by ptsTo_reclaim_len (bs := keyToBytes32 tr.ratchet.rootKey) 32 (by simp [keyToBytes32])
  ipm update huMfj consuming hmfj by ptsToU64_to_uninit (ab 0 + 56#64 + 160#64) (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)
  ipm update huPc consuming hpc by ptsToU32_to_uninit (ab 0 + 56#64 + 168#64) tr.ratchet.previousCounter
  ipm update huPad consuming hpadP by ptsTo_reclaim_len 4 hp.2
  ipm update huLik consuming hlik by ptsTo_reclaim_len 32 tr.localIdentityKey.publicKey.bytes.toList_length
  ipm update huRik consuming hrik by ptsTo_reclaim_len 32 tr.remoteIdentityKey.publicKey.bytes.toList_length
  rw [ab_add (ab 0) (a := 56) (b := 24) (c := 80), ab_add (ab 0) (a := 56) (b := 128) (c := 184),
      ab_add (ab 0) (a := 56) (b := 160) (c := 216), ab_add (ab 0) (a := 56) (b := 168) (c := 224),
      ab_add (ab 0) (a := 56) (b := 172) (c := 228), ab_add (ab 0) (a := 56) (b := 176) (c := 232),
      ab_add (ab 0) (a := 56) (b := 200) (c := 256), ab_add (ab 0) (a := 56) (b := 232) (c := 288)]
  ipm have hu1 consuming [huSc, huRk] by u_merge_ab (p := ab 0) (off := 80) (m := 104) (n := 32) (k := 136) (off2 := 184)
  ipm have hu2 consuming [hu1, huMfj] by u_merge_ab (p := ab 0) (off := 80) (m := 136) (n := 8) (k := 144) (off2 := 216)
  ipm have hu3 consuming [hu2, huPc] by u_merge_ab (p := ab 0) (off := 80) (m := 144) (n := 4) (k := 148) (off2 := 224)
  ipm have hu152 consuming [hu3, huPad] by u_merge_ab (p := ab 0) (off := 80) (m := 148) (n := 4) (k := 152) (off2 := 228)
  ipm have hu64 consuming [huLik, huRik] by u_merge_ab (p := ab 0) (off := 256) (m := 32) (n := 32) (k := 64) (off2 := 288)
  ipm update intro; ipm frame

theorem pack_tripleRatchet_ab0 (block : BitVec 64 → Nat → SepProp) (ab : Nat → BitVec 64)
    (hab : TdAbOk ab)
    (tr : TripleRatchet (List (BitVec 8))) (newPub : PublicKey) (newPriv : PrivateKey)
    (rk2Bs : List (BitVec 8)) (sendCk : ChainKey) (newRcs : List ReceiverChain)
    (prevCtr : BitVec 32) (pad4 : List (BitVec 8))
    (hrk2 : rk2Bs.length = 32) (hpad4 : pad4.length = 4) :
    (VecProtoChainOwn block (ab 0 + 56#64) .full (newRcs.map .ofReceiverChain) ∗
      ptsTo (ab 0 + 80#64) .full (leBytes32 1#32) ∗
      ptsTo (ab 0 + 84#64) .full newPub.bytes.toList ∗
      ptsTo (ab 0 + 116#64) .full newPriv.bytes.toList ∗
      ChainKeyAt (ab 0 + 148#64) .full sendCk ∗
      ptsTo (ab 0 + 184#64) .full rk2Bs ∗
      ptsToU64 (ab 0 + 216#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (ab 0 + 224#64) .full prevCtr ∗
      ptsTo (ab 0 + 228#64) .full pad4 ∗
      RustVecU8Own block (ab 0 + 232#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 256#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 288#64) .full tr.remoteIdentityKey) ⊢
    TripleRatchetOwn block (ab 0 + 56#64) .full
      { tr with ratchet :=
        { tr.ratchet with
          rootKey := bytesToKey32 rk2Bs
          senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
          receiverChains := newRcs
          previousCounter := prevCtr } } := by
  ipm enter as [hrcs, htag, hpk, hsk, hck, hrk2, hmfj, hpc, hpad, hpqr, hlik, hrik]
  dsimp only [TripleRatchetOwn, RatchetStateOwn, OptSenderChainAt, KeyPairAt, PublicKeyAt, PrivateKeyAt, ptsToU32]
  rw [keyToBytes32_bytesToKey32 hrk2,
      ab_add (ab 0) (a := 56) (b := 24) (c := 80) rfl, ab_add (ab 0) (a := 80) (b := 4) (c := 84) rfl,
      ab_add (ab 0) (a := 84) (b := 32) (c := 116) rfl, ab_add (ab 0) (a := 80) (b := 68) (c := 148) rfl,
      ab_add (ab 0) (a := 56) (b := 128) (c := 184) rfl, ab_add (ab 0) (a := 56) (b := 160) (c := 216) rfl,
      ab_add (ab 0) (a := 56) (b := 168) (c := 224) rfl, ab_add (ab 0) (a := 56) (b := 172) (c := 228) rfl,
      ab_add (ab 0) (a := 56) (b := 176) (c := 232) rfl, ab_add (ab 0) (a := 56) (b := 200) (c := 256) rfl,
      ab_add (ab 0) (a := 56) (b := 232) (c := 288) rfl]
  ipm goal split; · exact ab0_off_bound hab (off := 56) (len := 264) (by omega)
  ipm goal split right [hpqr, hlik, hrik]
  · ipm goal exists pad4; ipm goal split; · exact ⟨ab0_off_bound hab (off := 56) (len := 176) (by omega), hpad4⟩
    ipm goal split left [hrcs]; · ipm goal exact hrcs
    ipm goal split right [hrk2, hmfj, hpc, hpad]
    · ipm goal split; · exact ab0_off_bound hab (off := 80) (len := 104) (by omega)
      ipm goal split left [htag]; · ipm goal exact htag
      ipm goal split right [hck]
      · ipm goal split; · exact ab0_off_bound hab (off := 84) (len := 64) (by omega)
        ipm goal split left [hpk]; · ipm goal split; · exact ab0_off_bound hab (off := 84) (len := 32) (by omega)
                                     ipm goal exact hpk
        ipm goal split; · exact ab0_off_bound hab (off := 116) (len := 32) (by omega)
        ipm goal exact hsk
      · ipm goal exact hck
    · ipm frame
  · ipm frame

theorem list_take1_drop {α : Type} (l : List α) (k : Nat) (d : α) (hk : k < l.length) :
    (l.drop k).take 1 = [l.getD k d] := by
  rw [List.take_one_drop_eq_of_lt_length hk]; simp [List.getD, List.getElem?_eq_getElem hk]

theorem trunc16_zext32 (x : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 32 x) = x := by bv_omega
theorem zext64_trunc32 (w : BitVec 32) : (BitVec.zeroExtend 64 w).truncate 32 = w := by bv_omega

theorem leBytes16_word16_exact {bs : List (BitVec 8)} (h : bs.length = 2) :
    leBytes16 (word16OfBytesLE bs 0) = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp at h
  simp only [word16OfBytesLE, leBytes16, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.cons.injEq, and_true]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add, hi, decide_true, Bool.true_and, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      show ¬(8 + i < 8) by omega, ↓reduceIte, show 8 + i - 8 = i by omega]

theorem leBytes32_word32_exact {bs : List (BitVec 8)} (h : bs.length = 4) :
    leBytes32 (word32OfBytesLE bs 0) = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at h
  simp only [word32OfBytesLE, leBytes32, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add, hi, decide_true, Bool.true_and]
    split_ifs <;> try omega
    first | rfl | (congr 1; omega)

theorem word64_trunc8 {bs : List (BitVec 8)} (h8 : bs.length = 8) :
    (word64OfBytesLE bs 0).truncate 8 = bs.getD 0 0#8 := by
  rcases bs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h8
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [word64OfBytesLE, word32OfBytesLE, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    hi, show i < 8 + 8 + 8 + 8 by omega, decide_true, Bool.true_and, ↓reduceIte]

theorem extr64_8_bytes {r3 : List (BitVec 8)} {b22 : BitVec 8} (h8 : r3.length = 8) :
    BitVec.truncate 64 ((BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b22) ++ word64OfBytesLE r3 0) >>> 8) =
      word64OfBytesLE (r3.drop 1 ++ [b22]) 0 := by
  rcases r3 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h8
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append,
    word64OfBytesLE, word32OfBytesLE, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
    hi, decide_true, Bool.true_and]
  split_ifs <;> try omega
  all_goals first
    | (congr 1; omega)
    | (simp [show 8 + i - 64 = i - 32 - 8 - 8 - 8 by omega,
         show i - 32 - 8 - 8 - 8 < 64 by omega, show i - 32 - 8 - 8 - 8 < 32 by omega])

theorem ptsTo_split2 {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {n : Nat}
    (hn : n ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs = (ptsTo p dq (bs.take n) ∗ ptsTo (p + BitVec.ofNat 64 n) dq (bs.drop n)) := by
  conv_lhs => rw [← List.take_append_drop n bs]
  rw [ptsTo_append (by simp; omega), show (bs.take n).length = n by simp [hn]]

theorem reloc_tripleRatchet_word0 (block : BitVec 64 → Nat → SepProp)
    (tr : TripleRatchet (List (BitVec 8))) (src dst : BitVec 64) (hdst : dst.toNat + 264 ≤ 2 ^ 64) :
    TripleRatchetOwn block src .full tr ⊢
      ∃ₛ (w0 : BitVec 64) (tail256 : List (BitVec 8)),
        ⌜w0 ≠ vecNoneNicheWord ∧ tail256.length = 256⌝ ∗
        ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full tail256 ∗
        ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full tail256) -∗ TripleRatchetOwn block dst .full tr) := by
  dsimp only [TripleRatchetOwn, RatchetStateOwn, VecProtoChainOwn]
  ipm enter as [pure _hsrc, ⟨pad, [pure hpadP, ⟨cap, bp, [pure hvecP, hcap, hbp, hlen, hback]⟩, hsc, hrk, hmfj, hpc, hpad]⟩, hpqr, hlik, hrik]
  rcases hvecP with ⟨_, hle, hcap63, h104, hbnz, hbal, hbbnd⟩
  have hw0_ne : BitVec.ofNat 64 cap ≠ vecNoneNicheWord := by dsimp only [vecNoneNicheWord]; bv_omega
  let chs := tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
  let hdr16 := leBytes64 bp ++ leBytes64 (BitVec.ofNat 64 chs.length)
  have hr16 : RelocAt (fun p => ptsTo p .full hdr16) .full 16 := by
    simpa [show hdr16.length = 16 from rfl] using reloc_ptsTo .full hdr16
  have hr_rk : RelocAt (fun p => ptsTo p .full (keyToBytes32 tr.ratchet.rootKey)) .full 32 := by
    simpa [show (keyToBytes32 tr.ratchet.rootKey).length = 32 by simp [keyToBytes32]] using
      reloc_ptsTo .full (keyToBytes32 tr.ratchet.rootKey)
  have hr_mfj : RelocAt (fun p => ptsTo p .full (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps))) .full 8 := by
    simpa [show (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)).length = 8 from rfl] using
      reloc_ptsTo .full (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps))
  have hr_pc : RelocAt (fun p => ptsTo p .full (leBytes32 tr.ratchet.previousCounter)) .full 4 := by
    simpa [show (leBytes32 tr.ratchet.previousCounter).length = 4 from rfl] using
      reloc_ptsTo .full (leBytes32 tr.ratchet.previousCounter)
  have hr_pad : RelocAt (fun p => ptsTo p .full pad) .full 4 := by
    simpa [hpadP.2] using reloc_ptsTo .full pad
  have hr256 := reloc_pair hr16
    (reloc_pair (LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.reloc_optSenderChain .full tr.ratchet.senderChain)
      (reloc_pair hr_rk (reloc_pair hr_mfj (reloc_pair hr_pc
        (reloc_pair hr_pad (reloc_pair (reloc_vecU8 block .full tr.pqrState)
          (reloc_pair (LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.reloc_publicKey .full tr.localIdentityKey.publicKey)
            (LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.reloc_publicKey .full tr.remoteIdentityKey.publicKey))))))))
    (src + 8#64) (dst + 8#64) (by bv_omega)
  dsimp only at hr256
  have heq_f : ∀ p : BitVec 64,
      (ptsTo (p + 8#64) .full hdr16 ∗
        (OptSenderChainAt ((p + 8#64) + 16#64) .full tr.ratchet.senderChain ∗
          (ptsTo (((p + 8#64) + 16#64) + 104#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
            (ptsTo ((((p + 8#64) + 16#64) + 104#64) + 32#64) .full (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)) ∗
              (ptsTo (((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) .full (leBytes32 tr.ratchet.previousCounter) ∗
                (ptsTo ((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) .full pad ∗
                  (RustVecU8Own block (((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) + 4#64) .full tr.pqrState ∗
                    (PublicKeyAt ((((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) + 4#64) + 24#64) .full tr.localIdentityKey.publicKey ∗
                      PublicKeyAt (((((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) + 4#64) + 24#64) + 32#64) .full tr.remoteIdentityKey.publicKey)))))))) =
      (ptsToU64 (p + 8#64) .full bp ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
        OptSenderChainAt (p + 24#64) .full tr.ratchet.senderChain ∗
        ptsTo (p + 128#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
        ptsToU64 (p + 160#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (p + 168#64) .full tr.ratchet.previousCounter ∗
        ptsTo (p + 172#64) .full pad ∗ RustVecU8Own block (p + 176#64) .full tr.pqrState ∗
        IdentityKeyAt (p + 200#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (p + 232#64) .full tr.remoteIdentityKey) := by
    intro p; dsimp only [IdentityKeyAt, ptsToU64, ptsToU32, hdr16]
    rw [ptsTo_append (by simp [leBytes64]), show (leBytes64 bp).length = 8 from rfl]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  rw [heq_f src, heq_f dst] at hr256; simp only [Nat.reduceAdd] at hr256
  ipm have htail := combine [hbp, hlen, hsc, hrk, hmfj, hpc, hpad, hpqr, hlik, hrik]
  ipm have ⟨raw, [pure hraw, hsrc256, hwand256]⟩ consuming htail by hr256
  ipm goal exists (BitVec.ofNat 64 cap), raw
  ipm goal split; · exact ⟨hw0_ne, hraw⟩
  ipm goal split left [hcap]; · ipm goal exact hcap
  ipm goal split left [hsrc256]; · ipm goal exact hsrc256
  ipm intro [hdst0, hdst256]
  ipm have hd256 from hyp hwand256 with [hyp hdst256]
  ipm have [hdbp, hdlen, hdsc, hdrk, hdmfj, hdpc, hdpad, hdpqr, hdlik, hdrik] from hyp hd256
  ipm goal split; · exact hdst
  ipm goal split right [hdpqr, hdlik, hdrik]
  · ipm goal exists pad; ipm goal split; · exact ⟨by omega, hpadP.2⟩
    ipm goal split left [hdst0, hdbp, hdlen, hback]
    · ipm goal exists cap, bp; ipm goal split; · exact ⟨by omega, hle, hcap63, h104, hbnz, hbal, hbbnd⟩
      ipm frame
    · ipm frame
  · ipm frame

theorem unfold_tr_someSc_ab0 (block : BitVec 64 → Nat → SepProp) (b : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain) (hsc : tr.ratchet.senderChain = some oldSc) :
    TripleRatchetOwn block (b + 56#64) .full tr ⊢
      ∃ₛ pad : List (BitVec 8), ⌜pad.length = 4⌝ ∗
        VecProtoChainOwn block (b + 56#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
        ptsTo (b + 80#64) .full (leBytes32 1#32) ∗
        PublicKeyAt (b + 84#64) .full oldSc.ratchetKey.publicKey ∗
        ptsTo (b + 116#64) .full (oldSc.ratchetKey.privateKey.bytes.toList.take 16) ∗
        ptsTo (b + 132#64) .full (oldSc.ratchetKey.privateKey.bytes.toList.drop 16) ∗
        ChainKeyAt (b + 148#64) .full oldSc.chainKey ∗
        ptsTo (b + 184#64) .full ((keyToBytes32 tr.ratchet.rootKey).take 16) ∗
        ptsTo (b + 200#64) .full ((keyToBytes32 tr.ratchet.rootKey).drop 16) ∗
        ptsToU64 (b + 216#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (b + 224#64) .full tr.ratchet.previousCounter ∗
        ptsTo (b + 228#64) .full pad ∗
        RustVecU8Own block (b + 232#64) .full tr.pqrState ∗
        IdentityKeyAt (b + 256#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (b + 288#64) .full tr.remoteIdentityKey := by
  dsimp only [TripleRatchetOwn, RatchetStateOwn]
  ipm enter as [pure _hb264, ⟨pad, [pure hpadP, hrcs, hosc, hrk, hmfj, hpc, hpad]⟩, hpqr, hlik, hrik]
  rw [hsc]; dsimp only [OptSenderChainAt, KeyPairAt, PrivateKeyAt, ptsToU32]
  ipm have [pure _hb104, htag, [[pure _hb64, hpk, [pure _hb32, hsk]], hck]] from hyp hosc
  rw [ab_add b (a := 56) (b := 24) (c := 80), ab_add b (a := 80) (b := 4) (c := 84),
      ab_add b (a := 84) (b := 32) (c := 116), ab_add b (a := 80) (b := 68) (c := 148),
      ab_add b (a := 56) (b := 128) (c := 184), ab_add b (a := 56) (b := 160) (c := 216),
      ab_add b (a := 56) (b := 168) (c := 224), ab_add b (a := 56) (b := 172) (c := 228),
      ab_add b (a := 56) (b := 176) (c := 232), ab_add b (a := 56) (b := 200) (c := 256),
      ab_add b (a := 56) (b := 232) (c := 288)]
  have hsk32 : oldSc.ratchetKey.privateKey.bytes.toList.length = 32 :=
    oldSc.ratchetKey.privateKey.bytes.toList_length
  have hrk32 : (keyToBytes32 tr.ratchet.rootKey).length = 32 := by simp [keyToBytes32]
  rw [ptsTo_split2 (p := b + 116#64) (bs := oldSc.ratchetKey.privateKey.bytes.toList) (n := 16) (by omega) (by omega),
      ptsTo_split2 (p := b + 184#64) (bs := keyToBytes32 tr.ratchet.rootKey) (n := 16) (by omega) (by omega),
      ab_add b (a := 116) (b := 16) (c := 132), ab_add b (a := 184) (b := 16) (c := 200)]
  ipm goal exists pad; ipm goal split; · exact hpadP.2
  ipm frame

theorem ptsTo_split_208_16 (p : BitVec 64) (bs : List (BitVec 8)) (h256 : bs.length = 256) :
    ptsTo p .full (bs.drop 48) =
      (ptsTo p .full ((bs.drop 48).take 16) ∗
        ptsTo (p + 16#64) .full ((bs.drop 64).take 16) ∗
        ptsTo (p + 32#64) .full ((bs.drop 80).take 16) ∗
        ptsTo (p + 48#64) .full ((bs.drop 96).take 16) ∗
        ptsTo (p + 64#64) .full ((bs.drop 112).take 16) ∗
        ptsTo (p + 80#64) .full ((bs.drop 128).take 16) ∗
        ptsTo (p + 96#64) .full ((bs.drop 144).take 16) ∗
        ptsTo (p + 112#64) .full ((bs.drop 160).take 16) ∗
        ptsTo (p + 128#64) .full ((bs.drop 176).take 16) ∗
        ptsTo (p + 144#64) .full ((bs.drop 192).take 16) ∗
        ptsTo (p + 160#64) .full ((bs.drop 208).take 16) ∗
        ptsTo (p + 176#64) .full ((bs.drop 224).take 16) ∗
        ptsTo (p + 192#64) .full (bs.drop 240)) := by
  have hstep : ∀ k (q : BitVec 64), k + 16 ≤ 256 →
      ptsTo q .full (bs.drop k) =
        (ptsTo q .full ((bs.drop k).take 16) ∗ ptsTo (q + 16#64) .full (bs.drop (k + 16))) := by
    intro k q hk
    rw [ptsTo_split2 (bs := bs.drop k) (n := 16) (by simp [h256]; omega) (by simp [h256]; omega),
        List.drop_drop]
  iterate 12 (rw [hstep _ _ (by omega)]; simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd])

theorem ptsTo_split_208_16_ab0 (b : BitVec 64) (bs : List (BitVec 8)) (h256 : bs.length = 256) :
    ptsTo (b + 456#64) .full (bs.drop 48) =
      (ptsTo (b + 456#64) .full ((bs.drop 48).take 16) ∗
        ptsTo (b + 472#64) .full ((bs.drop 64).take 16) ∗
        ptsTo (b + 488#64) .full ((bs.drop 80).take 16) ∗
        ptsTo (b + 504#64) .full ((bs.drop 96).take 16) ∗
        ptsTo (b + 520#64) .full ((bs.drop 112).take 16) ∗
        ptsTo (b + 536#64) .full ((bs.drop 128).take 16) ∗
        ptsTo (b + 552#64) .full ((bs.drop 144).take 16) ∗
        ptsTo (b + 568#64) .full ((bs.drop 160).take 16) ∗
        ptsTo (b + 584#64) .full ((bs.drop 176).take 16) ∗
        ptsTo (b + 600#64) .full ((bs.drop 192).take 16) ∗
        ptsTo (b + 616#64) .full ((bs.drop 208).take 16) ∗
        ptsTo (b + 632#64) .full ((bs.drop 224).take 16) ∗
        ptsTo (b + 648#64) .full (bs.drop 240)) := by
  rw [ptsTo_split_208_16 (b + 456#64) bs h256]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem ptsTo_join_256_16L_w128_ab0 (b : BitVec 64) (bs : List (BitVec 8)) (h256 : bs.length = 256) :
    (((((((((((((((ptsTo (b + 64#64) .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
      ptsTo (b + 80#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0))) ∗
      ptsTo (b + 96#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 32).take 16) 0))) ∗
      ptsTo (b + 112#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 48).take 16) 0))) ∗
      ptsTo (b + 128#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0))) ∗
      ptsTo (b + 144#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 80).take 16) 0))) ∗
      ptsTo (b + 160#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 96).take 16) 0))) ∗
      ptsTo (b + 176#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 112).take 16) 0))) ∗
      ptsTo (b + 192#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 16) 0))) ∗
      ptsTo (b + 208#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 144).take 16) 0))) ∗
      ptsTo (b + 224#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 160).take 16) 0))) ∗
      ptsTo (b + 240#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 176).take 16) 0))) ∗
      ptsTo (b + 256#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 192).take 16) 0))) ∗
      ptsTo (b + 272#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 208).take 16) 0))) ∗
      ptsTo (b + 288#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 224).take 16) 0))) ∗
      ptsTo (b + 304#64) .full (leBytes128 (word128OfBytesLE (bs.drop 240) 0))) ⊢
      ptsTo (b + 64#64) .full bs :=
  Entails.of_eq (by
    have hcl : ∀ k, k + 16 ≤ 256 → ((bs.drop k).take 16).length = 16 := fun k hk => by simp [h256]; omega
    rw [leBytes128_word128_exact (by simp [h256] : (bs.take 16).length = 16),
        leBytes128_word128_exact (hcl 16 (by decide)), leBytes128_word128_exact (hcl 32 (by decide)),
        leBytes128_word128_exact (hcl 48 (by decide)), leBytes128_word128_exact (hcl 64 (by decide)),
        leBytes128_word128_exact (hcl 80 (by decide)), leBytes128_word128_exact (hcl 96 (by decide)),
        leBytes128_word128_exact (hcl 112 (by decide)), leBytes128_word128_exact (hcl 128 (by decide)),
        leBytes128_word128_exact (hcl 144 (by decide)), leBytes128_word128_exact (hcl 160 (by decide)),
        leBytes128_word128_exact (hcl 176 (by decide)), leBytes128_word128_exact (hcl 192 (by decide)),
        leBytes128_word128_exact (hcl 208 (by decide)), leBytes128_word128_exact (hcl 224 (by decide)),
        leBytes128_word128_exact (by simp [h256] : (bs.drop 240).length = 16)]
    simp only [sepConj_assoc]; symm
    rw [ptsTo_split2 (bs := bs) (n := 16) (by omega) (by omega),
        ptsTo_split2 (bs := bs.drop 16) (n := 16) (by simp [h256]) (by simp [h256]),
        ptsTo_split2 (bs := (bs.drop 16).drop 16) (n := 16) (by simp [h256]) (by simp [h256])]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]
    rw [ptsTo_split_208_16 (b + 112#64) bs h256]
    simp only [BitVec.add_assoc, BitVec.reduceAdd])

theorem ptsTo_split_1_30_1 (p : BitVec 64) (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    ptsTo p .full bs =
      (ptsTo p .full [bs.getD 0 0#8] ∗ ptsTo (p + 1#64) .full ((bs.drop 1).take 30) ∗
        ptsTo (p + 31#64) .full [bs.getD 31 0#8]) := by
  rw [ptsTo_split2 (bs := bs) (n := 1) (by omega) (by omega),
      ptsTo_split2 (bs := bs.drop 1) (n := 30) (by simp [h32]) (by simp [h32])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  have h0 : bs.take 1 = [bs.getD 0 0#8] := by simpa using list_take1_drop bs 0 0#8 (by omega)
  have h31 : bs.drop 31 = [bs.getD 31 0#8] := by
    rw [← List.take_of_length_le (show (bs.drop 31).length ≤ 1 by simp [h32])]
    exact list_take1_drop bs 31 0#8 (by omega)
  rw [h0, h31]

theorem and32_0xf8_clamp (b : BitVec 8) :
    (BitVec.zeroExtend 32 b &&& 0xf8#32).truncate 8 = b &&& 0xf8#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem bfm32_0_5_clamp (b : BitVec 8) :
    (Arm64.evalBitfield .W32 .BFM ((0x40#32).zeroExtend 64)
        ((BitVec.zeroExtend 32 b).zeroExtend 64) 0 5).truncate 8 =
      (b &&& 0x7f#8) ||| 0x40#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Arm64.evalBitfield]

theorem clampScalar_merge_1_30_1 (p : BitVec 64) (raw : List (BitVec 8)) (h32 : raw.length = 32) :
    ((ptsTo p .full [raw.getD 0 0#8 &&& 0xf8#8] ∗
      ptsTo (p + 1#64) .full ((raw.drop 1).take 30)) ∗
      ptsTo (p + 31#64) .full [(raw.getD 31 0#8 &&& 0x7f#8) ||| 0x40#8]) =
    ptsTo p .full (clampScalar ⟨raw, h32⟩).toList := by
  rw [ptsTo_join_step (by simp) (by simp [h32]), ptsTo_join_step (by simp [h32]) (by simp [h32])]
  congr 1
  apply List.ext_getElem (by simp [h32, (clampScalar ⟨raw, h32⟩).toList_length])
  intro i hi1 hi2
  have hi32 : i < 32 := by simp [(clampScalar ⟨raw, h32⟩).toList_length] at hi2; exact hi2
  unfold clampScalar
  simp only [List.Vector.toList_set, List.Vector.get, List.getElem_append, List.length_append,
    List.length_cons, List.length_nil, List.length_take, List.length_drop, h32, List.getElem_set]
  by_cases h0 : i = 0
  · subst h0; simp [List.getD, h32, List.Vector.set, List.Vector.toList]
  · by_cases h31 : i = 31
    · subst h31; simp [List.getD, h32]
    · simp only [show ¬(i < 1) by omega, show i < 0 + 1 + min 30 (32 - 1) by omega,
        ↓reduceDIte, List.getElem_take, List.getElem_drop, show 1 + (i - 1) = i by omega,
        List.Vector.set, List.Vector.toList, List.getElem_set]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem prevCtr_csinc_eq (idx : BitVec 32) :
    idx - (if Arm64.ConditionHolds .EQ (AtomSep.subPState idx 0#32) then 0#32 else 0#32 + 1#32) =
      (if idx == 0#32 then 0#32 else idx - 1#32) := by
  by_cases hz : idx = 0#32
  · subst hz; decide
  · have hf : Arm64.ConditionHolds .EQ (AtomSep.subPState idx 0#32) = false := by
      simp [Arm64.ConditionHolds, AtomSep.subPState, AtomSep.AddWithCarry]; bv_omega
    rw [hf, beq_eq_false_iff_ne.mpr hz]; simp

theorem coinsDraw_32_eq {tape : List (BitVec 8)} (h32 : 32 ≤ tape.length) :
    (coinsDraw tape 32).1 = tape.take 32 ∧ min tape.length 32 = 32 := by
  have hm : min tape.length 32 = 32 := Nat.min_eq_right h32
  refine ⟨?_, hm⟩; dsimp only [coinsDraw]; rw [hm, Nat.sub_self, List.replicate, List.append_nil]

theorem split_rk32_at (p : BitVec 64) (rk : List (BitVec 8)) (hrk : rk.length = 32) :
    ptsTo p .full rk ⊢
      ptsTo p .full (leBytes32 (word32OfBytesLE (rk.take 4) 0)) ∗
      ptsTo (p + 4#64) .full (leBytes64 (word64OfBytesLE ((rk.drop 4).take 8) 0)) ∗
      ptsTo (p + 12#64) .full ((rk.drop 12).take 16) ∗
      ptsTo (p + 28#64) .full (leBytes32 (word32OfBytesLE (rk.drop 28) 0)) :=
  Entails.of_eq (by
    rw [leBytes32_word32_exact (by simp [hrk]), leBytes64_word64_exact (by simp [hrk]),
        leBytes32_word32_exact (by simp [hrk]),
        ptsTo_split2 (bs := rk) (n := 4) (by omega) (by omega),
        ptsTo_split2 (bs := rk.drop 4) (n := 8) (by simp [hrk]) (by simp [hrk]),
        ptsTo_split2 (bs := (rk.drop 4).drop 8) (n := 16) (by simp [hrk]) (by simp [hrk])]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd])

theorem join_rk32_at (p : BitVec 64) (rk : List (BitVec 8)) (hrk : rk.length = 32) :
    (((ptsTo p .full (leBytes32 (word32OfBytesLE (rk.take 4) 0)) ∗
       ptsTo (p + 4#64) .full (leBytes64 (word64OfBytesLE ((rk.drop 4).take 8) 0))) ∗
      ptsTo (p + 12#64) .full ((rk.drop 12).take 16)) ∗
     ptsTo (p + 28#64) .full (leBytes32 (word32OfBytesLE (rk.drop 28) 0))) ⊢
    ptsTo p .full rk :=
  Entails.of_eq (by
    rw [leBytes32_word32_exact (by simp [hrk]), leBytes64_word64_exact (by simp [hrk]),
        leBytes32_word32_exact (by simp [hrk]),
        ptsTo_join_step (by simp [hrk]) (by simp [hrk]),
        ptsTo_join_step (by simp [hrk]) (by simp [hrk]),
        ptsTo_join_step (by simp [hrk]) (by simp [hrk])]
    congr 1
    rw [List.append_assoc, List.append_assoc,
        show rk.drop 28 = (rk.drop 12).drop 16 by rw [List.drop_drop], List.take_append_drop,
        show rk.drop 12 = (rk.drop 4).drop 8 by rw [List.drop_drop], List.take_append_drop,
        List.take_append_drop])

theorem split_ck36_at (p : BitVec 64) (ck : ChainKey) :
    (ptsTo p .full (keyToBytes32 ck.key) ∗ ptsTo (p + 32#64) .full (leBytes32 ck.index)) ⊢
      ptsTo p .full ((keyToBytes32 ck.key).take 16) ∗
      ptsTo (p + 16#64) .full (leBytes32 (word32OfBytesLE (((keyToBytes32 ck.key).drop 16).take 4) 0)) ∗
      ptsTo (p + 20#64) .full (((keyToBytes32 ck.key).drop 20) ++ leBytes32 ck.index) :=
  Entails.of_eq (by
    have hk32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
    rw [leBytes32_word32_exact (by simp [hk32]),
        ptsTo_split2 (bs := keyToBytes32 ck.key) (n := 16) (by omega) (by omega),
        ptsTo_split2 (bs := (keyToBytes32 ck.key).drop 16) (n := 4) (by simp [hk32]) (by simp [hk32]),
        ptsTo_append (addr := p + 20#64) (by simp [hk32, leBytes32]),
        show ((keyToBytes32 ck.key).drop 20).length = 12 by simp [hk32]]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc])

theorem pack_ck36_at (p : BitVec 64) (ck : ChainKey) (hb : p.toNat + 36 ≤ 2 ^ 64) :
    ((ptsTo p .full ((keyToBytes32 ck.key).take 16) ∗
      ptsTo (p + 16#64) .full (leBytes32 (word32OfBytesLE (((keyToBytes32 ck.key).drop 16).take 4) 0))) ∗
     ptsTo (p + 20#64) .full (((keyToBytes32 ck.key).drop 20) ++ leBytes32 ck.index)) ⊢
    ChainKeyAt p .full ck := by
  have hk32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  dsimp only [ChainKeyAt, ptsToU32]
  refine pure_sepConj_intro_left hb (Entails.of_eq (by
    rw [leBytes32_word32_exact (by simp [hk32]),
        ptsTo_append (addr := p + 20#64) (by simp [hk32, leBytes32]),
        show ((keyToBytes32 ck.key).drop 20).length = 12 by simp [hk32],
        show (p + 20#64) + 12#64 = p + 32#64 by bv_omega, ← sepConj_assoc,
        ptsTo_join_step (by simp [hk32]) (by simp [hk32]),
        ptsTo_join_step (by simp [hk32]) (by simp [hk32])]
    rw [List.append_assoc,
        show (keyToBytes32 ck.key).drop 20 = ((keyToBytes32 ck.key).drop 16).drop 4 by rw [List.drop_drop],
        List.take_append_drop, List.take_append_drop]))

@[expose] def IndepReloc (P : BitVec 64 → SepProp) (n : Nat) : Prop :=
  ∀ src : BitVec 64, P src ⊢ ∃ₛ (bs : List (BitVec 8)) (B : SepProp),
    ⌜bs.length = n ∧ ∀ dst : BitVec 64, dst.toNat + n ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ B ⊢ P dst)⌝ ∗
    ptsTo src .full bs ∗ B

theorem ireloc_ptsTo (bs : List (BitVec 8)) : IndepReloc (fun p => ptsTo p .full bs) bs.length := by
  intro src; ipm enter as h; ipm goal exists bs, emp
  ipm goal split; · exact ⟨rfl, fun _ _ => by rw [sepConj_emp]; exact Entails.rfl⟩
  ipm frame

theorem ireloc_congr {n : Nat} {P Q : BitVec 64 → SepProp} (heq : ∀ p, P p = Q p) (h : IndepReloc P n) :
    IndepReloc Q n := by
  intro src; rw [← heq src]
  ipm enter as hp; ipm have ⟨bs, B, [pure hP, hsrc, hB]⟩ consuming hp by h src
  ipm goal exists bs, B; ipm goal split; · exact ⟨hP.1, fun dst hd => heq dst ▸ hP.2 dst hd⟩
  ipm frame

theorem ireloc_pure {n : Nat} {P : BitVec 64 → SepProp} (h : IndepReloc P n) :
    IndepReloc (fun p => ⌜p.toNat + n ≤ 2 ^ 64⌝ ∗ P p) n := by
  intro src; dsimp only; ipm enter as [pure _h, hp]
  ipm have ⟨bs, B, [pure hP, hsrc, hB]⟩ consuming hp by h src
  ipm goal exists bs, B; ipm goal split; · exact ⟨hP.1, fun dst hd => pure_sepConj_intro_left hd (hP.2 dst hd)⟩
  ipm frame

theorem ireloc_exists {α : Sort _} {n : Nat} {F : α → BitVec 64 → SepProp} (h : ∀ x, IndepReloc (F x) n) :
    IndepReloc (fun p => ∃ₛ x, F x p) n := by
  intro src; dsimp only; ipm enter as ⟨x, hx⟩
  ipm have ⟨bs, B, [pure hP, hsrc, hB]⟩ consuming hx by h x src
  ipm goal exists bs, B
  ipm goal split; · exact ⟨hP.1, fun dst hd => Entails.trans (hP.2 dst hd) (sepExists_intro (fun y => F y dst) x)⟩
  ipm frame

theorem ireloc_pair {n1 n2 : Nat} {P1 P2 : BitVec 64 → SepProp} (hsum : n1 + n2 ≤ 2 ^ 64)
    (h1 : IndepReloc P1 n1) (h2 : IndepReloc P2 n2) :
    IndepReloc (fun p => P1 p ∗ P2 (p + BitVec.ofNat 64 n1)) (n1 + n2) := by
  intro src; dsimp only; ipm enter as [hp1, hp2]
  ipm have ⟨bs1, B1, [pure hP1, hs1, hB1]⟩ consuming hp1 by h1 src
  ipm have ⟨bs2, B2, [pure hP2, hs2, hB2]⟩ consuming hp2 by h2 (src + BitVec.ofNat 64 n1)
  rcases hP1 with ⟨hl1, hr1⟩; rcases hP2 with ⟨hl2, hr2⟩
  have hsum_eq : ∀ p : BitVec 64,
      (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 n1) .full bs2) = ptsTo p .full (bs1 ++ bs2) := fun p => by
    have ha := (ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by omega)).symm
    rwa [hl1] at ha
  ipm have hs12 consuming [hs1, hs2] by Entails.of_eq (hsum_eq src)
  ipm goal exists (bs1 ++ bs2), (B1 ∗ B2)
  ipm goal split
  · refine ⟨by simp [hl1, hl2], fun dst hd => ?_⟩
    have hdst2 : (dst + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
      by_cases hn2 : n2 = 0
      · subst hn2; simp only [Nat.add_zero]; exact Nat.le_of_lt (dst + BitVec.ofNat 64 n1).isLt
      · rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [← hsum_eq dst]; ipm enter as [[hd1, hd2], [hb1, hb2]]
    ipm have h1out consuming [hd1, hb1] by hr1 dst (by omega)
    ipm have h2out consuming [hd2, hb2] by hr2 _ hdst2
    ipm frame
  · ipm frame

theorem ireloc_hdr24 (w0 w1 w2 : BitVec 64) :
    IndepReloc (fun p => ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) 24 := by
  have hl : ∀ w, (leBytes64 w).length = 8 := fun _ => by simp
  have hp := ireloc_pair (by simp)
    (ireloc_pair (by simp) (ireloc_ptsTo (leBytes64 w0)) (ireloc_ptsTo (leBytes64 w1)))
    (ireloc_ptsTo (leBytes64 w2))
  refine ireloc_congr (fun p => ?_) hp; rw [hl, hl]; exact sepConj_assoc _ _ _

private theorem ireloc_vecHdr24 (w0 w1 w2 : BitVec 64) (φ : Prop) (H : SepProp) :
    IndepReloc (fun p => ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ φ⌝ ∗
      ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗ H) 24 := by
  intro src; dsimp only; ipm enter as [pure hP, h0, h1, h2, hH]
  ipm have h12 := combine [h1, h2]; ipm have hhdr := combine [h0, h12]
  ipm have ⟨raw, B, [pure hR, hsrc, hB]⟩ consuming hhdr by ireloc_hdr24 w0 w1 w2 src
  ipm goal exists raw, (B ∗ H)
  ipm goal split
  · refine ⟨hR.1, fun dst hd => ?_⟩
    ipm enter as [hdst, [hb, hh]]
    have hR2 := hR.2 dst hd; dsimp only at hR2
    ipm have [h0, h1, h2] consuming [hdst, hb] by hR2
    ipm goal split; · exact ⟨hd, hP.2⟩
    ipm frame
  · ipm frame

theorem ireloc_vecU8 (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) :
    IndepReloc (fun p => RustVecU8Own block p .full bs) 24 :=
  ireloc_exists fun _ => ireloc_exists fun _ => ireloc_vecHdr24 _ _ _ _ _

theorem ireloc_vecMk (block : BitVec 64 → Nat → SepProp) (mks : List ProtoMessageKeyData) :
    IndepReloc (fun p => VecProtoMessageKeyOwn block p .full mks) 24 :=
  ireloc_exists fun _ => ireloc_exists fun _ => ireloc_vecHdr24 _ _ _ _ _

theorem ireloc_optChainKey (block : BitVec 64 → Nat → SepProp) (opt : Option ProtoChainKeyData) :
    IndepReloc (fun p => OptProtoChainKeyOwn block p .full opt) 32 := by
  cases opt with
  | none =>
    dsimp only [OptProtoChainKeyOwn]; refine ireloc_exists fun tail => fun src => ?_
    ipm enter as [pure hP, hw, ht]
    have h := ireloc_pair (by simp) (ireloc_ptsTo (leBytes64 vecNoneNicheWord))
      (hP.2 ▸ ireloc_ptsTo tail : IndepReloc (fun q => ptsTo q .full tail) 24) src
    dsimp only at h
    ipm have ⟨raw, B, [pure hR, hsrc, hB]⟩ consuming [hw, ht] by h
    ipm goal exists raw, B
    ipm goal split; · exact ⟨hR.1, fun dst hd => pure_sepConj_intro_left ⟨hd, hP.2⟩ (hR.2 dst hd)⟩
    ipm frame
  | some ck =>
    dsimp only [OptProtoChainKeyOwn]; refine ireloc_exists fun pad => fun src => ?_
    ipm enter as [pure hP, hv, hi, hp]
    have h32 := ireloc_pair (by simp) (ireloc_vecU8 block ck.key)
      (ireloc_pair (by simp) (ireloc_ptsTo (leBytes32 ck.index))
        (hP.2 ▸ ireloc_ptsTo pad : IndepReloc (fun q => ptsTo q .full pad) 4)) src
    dsimp only at h32
    have heq : ∀ p, (RustVecU8Own block p .full ck.key ∗ ptsToU32 (p + 24#64) .full ck.index ∗
        ptsTo (p + 28#64) .full pad) =
        (RustVecU8Own block p .full ck.key ∗ ptsTo (p + 24#64) .full (leBytes32 ck.index) ∗
          ptsTo ((p + 24#64) + 4#64) .full pad) := fun p => by
      rw [show (p + 24#64) + 4#64 = p + 28#64 by bv_omega]; rfl
    ipm have hip := combine [hi, hp]; ipm have hin := combine [hv, hip]
    ipm have hin consuming hin by Entails.of_eq (heq src)
    ipm have ⟨raw, B, [pure hR, hsrc, hB]⟩ consuming hin by h32
    ipm goal exists raw, B
    ipm goal split; · exact ⟨hR.1, fun dst hd =>
      pure_sepConj_intro_left ⟨hd, hP.2⟩ (Entails.trans (hR.2 dst hd) (Entails.of_eq (heq dst).symm))⟩
    ipm frame

theorem ireloc_protoChain (block : BitVec 64 → Nat → SepProp) (ch : ProtoChainData) :
    IndepReloc (fun p => ProtoChainOwn block p .full ch) 104 := by
  dsimp only [ProtoChainOwn]
  have h104 := ireloc_pure (ireloc_pair (by decide)
    (ireloc_pair (by decide) (ireloc_pair (by decide)
      (ireloc_vecU8 block ch.senderRatchetKey) (ireloc_vecU8 block ch.senderRatchetKeyPrivate))
      (ireloc_vecMk block ch.messageKeys)) (ireloc_optChainKey block ch.chainKey))
  refine ireloc_congr (fun p => ?_) h104; simp only [Nat.reduceAdd, sepConj_assoc]

theorem ireloc_protoChainSlice (block : BitVec 64 → Nat → SepProp)
    (chs : List ProtoChainData) (hbnd : 104 * chs.length ≤ 2 ^ 64) :
    IndepReloc (fun p => ProtoChainSliceOwn block p .full chs) (104 * chs.length) := by
  induction chs with
  | nil =>
    intro src; dsimp only [ProtoChainSliceOwn, List.length_nil, Nat.mul_zero]
    ipm enter; ipm goal exists [], emp
    ipm goal split; · exact ⟨rfl, fun _ _ => by rw [ptsTo_nil, emp_sepConj]; exact Entails.rfl⟩
    rw [ptsTo_nil]; ipm frame
  | cons ch rest ih =>
    simp only [List.length_cons] at hbnd ⊢
    rw [show 104 * (rest.length + 1) = 104 + 104 * rest.length by omega]
    exact ireloc_pair (by omega) (ireloc_protoChain block ch) (ih (by omega))

theorem protoChainSlice_append_singleton (block : BitVec 64 → Nat → SepProp)
    (chs : List ProtoChainData) (basePtr : BitVec 64) (ch : ProtoChainData)
    (hlen : 104 * (chs.length + 1) < 2 ^ 64) :
    (ProtoChainSliceOwn block basePtr .full chs ∗
      ProtoChainOwn block (basePtr + BitVec.ofNat 64 (104 * chs.length)) .full ch) ⊢
    ProtoChainSliceOwn block basePtr .full (chs ++ [ch]) := by
  induction chs generalizing basePtr with
  | nil =>
    dsimp only [ProtoChainSliceOwn, List.length_nil, Nat.mul_zero, List.nil_append]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, emp_sepConj, sepConj_emp]; exact Entails.rfl
  | cons c rest ih =>
    simp only [List.length_cons, List.cons_append, ProtoChainSliceOwn] at hlen ⊢
    have haddr : basePtr + BitVec.ofNat 64 (104 * (rest.length + 1)) =
        (basePtr + 104#64) + BitVec.ofNat 64 (104 * rest.length) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), show (104#64 : BitVec 64).toNat = 104 from rfl,
          ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [haddr, sepConj_assoc]; exact sepConj_mono_right _ (ih (basePtr + 104#64) (by omega))

theorem vec_backing_split_ptsTo {block : BitVec 64 → Nat → SepProp}
    {buf : BitVec 64} {cap : Nat} {bs : List (BitVec 8)} (hle : bs.length ≤ cap) :
    (if cap = 0 then emp
      else ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) =
    (ptsTo buf .full bs ∗
      if cap = 0 then emp
      else ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) := by
  by_cases h0 : cap = 0
  · subst h0; have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil, ptsTo_nil]; simp
  · simp [h0]

theorem reloc_optVecU8 (block : BitVec 64 → Nat → SepProp) (opt : Option (List (BitVec 8))) :
    RelocAt (fun p => OptVecU8Own block p .full opt) .full 24 := by
  cases opt with
  | none =>
    intro src dst hdst; dsimp only [OptVecU8Own]
    refine sepExists_elim fun t16 => pure_sepConj_elim_left fun ⟨_, ht16⟩ => ?_
    have hr := reloc_pair (reloc_ptsTo .full (leBytes64 vecNoneNicheWord)) (reloc_ptsTo .full t16)
      src dst (by simp [leBytes64, ht16]; omega)
    dsimp only at hr; rw [show (leBytes64 vecNoneNicheWord).length = 8 from rfl] at hr
    refine Entails.trans (by dsimp only [ptsToU64]; exact Entails.rfl)
      (Entails.trans hr (sepExists_mono fun _ => ?_))
    rw [show 8 + t16.length = 24 by omega]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
    refine Entails.trans (sepImp_mp _ _) (Entails.trans ?_ (sepExists_intro _ t16))
    refine pure_sepConj_intro_left ⟨hdst, ht16⟩ ?_; dsimp only [ptsToU64]; exact Entails.rfl
  | some bs => exact reloc_vecU8 block .full bs

theorem reclaim_tr_from_parts (block : BitVec 64 → Nat → SepProp) (ab : Nat → BitVec 64)
    (hab : TdAbOk ab)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) :
    (((RatchetStateOwn block (ab 0 + 56#64) .full rs2 ∗
       RustVecU8Own block (ab 0 + 232#64) .full tr.pqrState) ∗
      IdentityKeyAt (ab 0 + 256#64) .full tr.localIdentityKey) ∗
     IdentityKeyAt (ab 0 + 288#64) .full tr.remoteIdentityKey) ⊢
      |==> (VecProtoChainOwn block (ab 0 + 56#64) .full (rs2.receiverChains.map .ofReceiverChain) ∗
        ptsToUninit (ab 0 + 80#64) 152 ∗ RustVecU8Own block (ab 0 + 232#64) .full tr.pqrState ∗
        ptsToUninit (ab 0 + 256#64) 64) := by
  refine Entails.trans ?_ (reclaim_tr_to_err_slots block ab { tr with ratchet := rs2 })
  dsimp only [TripleRatchetOwn]
  refine pure_sepConj_intro_left (ab0_off_bound hab (off := 56) (len := 264) (by omega)) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

theorem pack_rustVecU8_at (block : BitVec 64 → Nat → SepProp)
    (p bp : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hp24 : p.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap) (hc63 : cap < 2 ^ 63)
    (hbnz : bp ≠ 0#64) (hbbnd : cap ≠ 0 → bp.toNat + cap ≤ 2 ^ 64) :
    (((ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ ptsTo (p + 8#64) .full (leBytes64 bp)) ∗
      ptsTo (p + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length))) ∗
     (if cap = 0 then emp else ptsTo bp .full bs ∗
       ptsToUninit (bp + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bp cap)) ⊢
      RustVecU8Own block p .full bs := by
  ipm enter as [[[h0, h1], h2], hback]
  dsimp only [RustVecU8Own, ptsToU64]; ipm goal exists cap, bp
  ipm goal split; · exact ⟨hp24, hle, hc63, hbnz, if hc : cap = 0 then hc ▸ Nat.le_of_lt bp.isLt else hbbnd hc⟩
  ipm frame

theorem spe_macFail_wand (block : BitVec 64 → Nat → SepProp)
    (src sretPtr : BitVec 64) (strBs tail16 : List (BitVec 8))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (ht16 : tail16.length = 16) :
    (RustVecU8Own block src .full strBs ∗ ptsTo (src + 24#64) .full tail16) ⊢
      ∃ₛ tail40 : List (BitVec 8), ⌜tail40.length = 40⌝ ∗ ptsTo src .full tail40 ∗
        ((ptsToU64 sretPtr .full (speTagBaseWord + 24#64) ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗
          MacFailSpeOwn block sretPtr) := by
  have hr := reloc_vecU8 block .full strBs src (sretPtr + 8#64) (by bv_omega)
  refine Entails.trans (sepConj_mono_left _ hr) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun v24 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hv24 => ?_
  refine Entails.trans ?_ (sepExists_intro _ (v24 ++ tail16))
  refine pure_sepConj_intro_left (by simp [hv24, ht16]) ?_
  have hj_src : (ptsTo src .full v24 ∗ ptsTo (src + 24#64) .full tail16) = ptsTo src .full (v24 ++ tail16) :=
    ptsTo_join_step (by rw [hv24]) (by omega)
  refine Entails.trans (by rw [← hj_src]; sep_perm : _ ⊢ ptsTo src .full (v24 ++ tail16) ∗
    (ptsTo (sretPtr + 8#64) .full v24 -∗ RustVecU8Own block (sretPtr + 8#64) .full strBs)) ?_
  refine sepConj_mono_right _ (sepImp_intro ?_)
  have hj_dst : ptsTo (sretPtr + 8#64) .full (v24 ++ tail16) =
      (ptsTo (sretPtr + 8#64) .full v24 ∗ ptsTo (sretPtr + 32#64) .full tail16) :=
    (ptsTo_join_step (q := sretPtr + 32#64) (by rw [hv24]; bv_omega) (by omega)).symm
  rw [hj_dst]; dsimp only [MacFailSpeOwn]
  refine Entails.trans ?_ (sepExists_intro _ strBs)
  refine Entails.trans ?_ (sepExists_intro _ tail16)
  dsimp only [SignalProtocolErrorValOwn]
  refine pure_sepConj_intro_left ⟨hsret48, by decide, ht16⟩ ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 sretPtr .full (speTagBaseWord + 24#64) ∗
    ((ptsTo (sretPtr + 8#64) .full v24 -∗ RustVecU8Own block (sretPtr + 8#64) .full strBs) ∗
      ptsTo (sretPtr + 8#64) .full v24) ∗ ptsTo (sretPtr + 32#64) .full tail16) ?_
  exact sepConj_mono_right _ (sepConj_mono_left _ (sepImp_mp _ _))

end BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr1
