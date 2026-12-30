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
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Proofs.ConsumeMessageKey.ModelProofs.AdvanceAndFrame -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5FindRecvChainIdxDecomp
import GeneratedLean.VDec.ProtoV5TripleApplyDecomp
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.RatchetKeys1a
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2i
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2h2

/-!
# Unmodified-Protocol Ratchet Helpers (`SynRatchet.RatchetProtoHelpers`)

`RatchetStateOwnProto` / `TripleRatchetOwnProto` generalize `RatchetStateOwn` to arbitrary
`rcChs : List ProtoChainData` (allowing non-empty `senderRatchetKeyPrivate` under `Bug03`) and
verify `consume_message_key_zero_jump_proto_ok` and `tr_apply_to_session_state_proto_ok` directly
against the unmodified `Protocol` atoms via ProofLib V5.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynRatchet.RatchetProtoHelpers

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep
open AtomSep.Pure (
  leBytes128_length leBytes128_append leBytes128_word128OfBytesLE
  leBytes64_length leBytes64_word64OfBytesLE leBytes32_length
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement RODataAtomLoaded roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memsetUninitSpec)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  rustNoAllocShimSpec rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
)
open CryptoGames.HMAC (hmacWith keyToBytes32)
open CryptoGames.Ratchet (chainHmac messageKeySeed)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey ChainKey SenderChain ReceiverChain
  RatchetState TripleRatchet MessageType
)
open CryptoVerification.SessionModel.AdvanceAndFrame (step1)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCtx ProtocolFindRecvChainCst8Ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (sha256CompressBlocksCallSpec)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DropGlue
open LibsignalBinary.Proofs.Protocol.CoreCurve
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (hmacWith_length)
open LibsignalBinary.Proofs.Protocol.CryptoHmac
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (
  MessageKeyGenValOwn keyToBytes32_bytesToKey32_of_len32
)
open LibsignalBinary.Proofs.Protocol.SessionClone0
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  reaches_bind_framed leBytes128_pair_of_len32 dealloc_no_refund_in_runtime_ctx
  slt_one_eq_true_iff
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2h2
open LibsignalBinary.Proofs.Protocol.TripleRatchet1
open LibsignalBinary.Generated.Protocol (
  cst16_off1a0Atom cst16_off1b0Atom cst8_off38Atom cst16_off3b0Atom cst16_off3b0AtomId
)

/-! ## 1. Generalized `RatchetState` / `TripleRatchet` Spatial Layouts -/

/-- `176`-byte `RatchetState` whose `receiver_chains` holds arbitrary `ProtoChainData` entries
(allowing non-empty `senderRatchetKeyPrivate` under `Synthetic/Bug03`). -/
@[expose] def RatchetStateOwnProto (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (dq : Dfrac) (rs : RatchetState) (rcChs : List ProtoChainData) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 176 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
    VecProtoChainOwn block ptr dq rcChs ∗
    OptSenderChainAt (ptr + 0x18#64) dq rs.senderChain ∗
    ptsTo (ptr + 0x80#64) dq (keyToBytes32 rs.rootKey) ∗
    ptsToU64 (ptr + 0xa0#64) dq (BitVec.ofNat 64 rs.maxForwardJumps) ∗
    ptsToU32 (ptr + 0xa8#64) dq rs.previousCounter ∗
    ptsTo (ptr + 0xac#64) dq pad

/-- `264`-byte `TripleRatchet` carrying `RatchetStateOwnProto` with arbitrary `rcChs`. -/
@[expose] def TripleRatchetOwnProto (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (dq : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (rcChs : List ProtoChainData) : SepProp :=
  ⌜ptr.toNat + 264 ≤ 2 ^ 64⌝ ∗
  RatchetStateOwnProto block ptr dq tr.ratchet rcChs ∗
  RustVecU8Own block (ptr + 0xb0#64) dq tr.pqrState ∗
  IdentityKeyAt (ptr + 0xc8#64) dq tr.localIdentityKey ∗
  IdentityKeyAt (ptr + 0xe8#64) dq tr.remoteIdentityKey

/-- `rcChs` matches `rcs` on `senderRatchetKey` bytes (regardless of `senderRatchetKeyPrivate`). -/
@[expose] def RecvChainsMatchKeys (rcs : List ReceiverChain) (rcChs : List ProtoChainData) : Prop :=
  List.Forall₂ (fun rc ch => ch.senderRatchetKey = rc.senderRatchetKey.serialize) rcs rcChs

/-! ## 2. Shared Spatial Micro-Helpers -/

local macro "bv_add" : tactic => `(tactic| simp only [BitVec.add_assoc, BitVec.reduceAdd])
local macro "bv_add_at" "(" hs:ident,+ ")" : tactic => `(tactic| simp only [BitVec.add_assoc, BitVec.reduceAdd] at $hs*)

local macro "next_simd" h:ident "," hs:ident : tactic => `(tactic|
  have $h := simdCsEq_after_call ‹CalleeSavedPreserved _ _› $hs)

private abbrev ptsPair := LibsignalBinary.Proofs.Protocol.SessionClone0.ptsToU64_pair_eq

private theorem ptsTo_to_uninit {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hl : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst hl; exact ptsTo_uninit_of_full p bs

private theorem uninit_join_eq {p q : BitVec 64} {m n : Nat} (hq : q = p + BitVec.ofNat 64 m)
    (hb : m + n ≤ 2 ^ 64) : (ptsToUninit p m ∗ ptsToUninit q n) = ptsToUninit p (m + n) := by
  subst hq; exact (ptsToUninit_add hb).symm

private theorem ptsToUninit_split3 {p : BitVec 64} {a b c : Nat} (h : a + b + c ≤ 2 ^ 64) :
    ptsToUninit p (a + b + c) =
      (ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b ∗
        ptsToUninit (p + BitVec.ofNat 64 (a + b)) c) := by
  rw [ptsToUninit_add h, ptsToUninit_add (by omega), sepConj_assoc]

private theorem ptsToUninit_split4 {p : BitVec 64} {a b c d : Nat} (h : a + b + c + d ≤ 2 ^ 64) :
    ptsToUninit p (a + b + c + d) =
      (ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b ∗
        ptsToUninit (p + BitVec.ofNat 64 (a + b)) c ∗
        ptsToUninit (p + BitVec.ofNat 64 (a + b + c)) d) := by
  rw [ptsToUninit_add h, ptsToUninit_split3 (by omega)]; simp only [sepConj_assoc]

private theorem loadPairQ_32 {p : BitVec 64} {bs : List (BitVec 8)} (h32 : bs.length = 32) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) := by
  conv_lhs => rw [← leBytes128_pair_of_len32 h32]
  rw [ptsTo_append (by simp), leBytes128_length]

private theorem joinPairQ_32 (p : BitVec 64) {bs : List (BitVec 8)} (h32 : bs.length = 32) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
      ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) ⊢ ptsTo p .full bs :=
  Entails.of_eq (loadPairQ_32 h32).symm

private theorem orr1_eq_add1 {p : BitVec 64} (hal : p.toNat % 8 = 0) :
    (p ||| 1#64) = p + 1#64 := by
  have hlt := p.isLt
  have hadd : (p + 1#64).toNat = p.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  ext i hi; rw [BitVec.getElem_or]
  simp only [BitVec.getElem_eq_testBit_toNat, hadd, show (1#64 : BitVec 64).toNat = 1 from rfl]
  cases i with
  | zero => simp [show p.toNat % 2 = 0 by omega, show (p.toNat + 1) % 2 = 1 by omega]
  | succ j => simp [Nat.testBit_succ, show (p.toNat + 1) / 2 = p.toNat / 2 by omega]

private theorem rustVec_open (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (v : List (BitVec 8)) :
    RustVecU8Own block p .full v ⊢
      ∃ₛ cap : Nat, ∃ₛ buf : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ v.length ≤ cap ∧ cap < 2 ^ 63 ∧ buf ≠ 0#64 ∧ buf.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full buf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 v.length) ∗
        (if cap = 0 then emp else ptsTo buf .full v ∗
          ptsToUninit (buf + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block buf cap) := by
  unfold RustVecU8Own; simp only [↓reduceIte]; exact Entails.rfl

private theorem pack_rustVecU8 {block : BitVec 64 → Nat → SepProp}
    {hdrPtr buf : BitVec 64} {cap : Nat} {v : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : v.length ≤ cap) (h63 : cap < 2 ^ 63)
    (hne : buf ≠ 0#64) (hbnd : buf.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full buf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗
      (if cap = 0 then emp else ptsTo buf .full v ∗
        ptsToUninit (buf + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block buf cap)) ⊢
      RustVecU8Own block hdrPtr .full v := by
  have h := pack_rustVecU8Src (block := block) (ptr := hdrPtr) (bufPtr := buf) (dq := .full)
    (cap := cap) (bs := v) ⟨hhdr, hle, h63, hne, hbnd⟩
  simpa only [↓reduceIte] using h

private theorem pack_vecChain {block : BitVec 64 → Nat → SepProp}
    {hdrPtr buf : BitVec 64} {cap : Nat} {chs : List ProtoChainData}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : chs.length ≤ cap) (h63 : cap < 2 ^ 63)
    (h104 : 104 * cap < 2 ^ 63) (hne : buf ≠ 0#64) (hal : buf.toNat % 8 = 0)
    (hbnd : buf.toNat + 104 * cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full buf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
      (if cap = 0 then emp else ProtoChainSliceOwn block buf .full chs ∗
        ptsToUninit (buf + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) ∗
        block buf (104 * cap))) ⊢ VecProtoChainOwn block hdrPtr .full chs := by
  unfold VecProtoChainOwn
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ buf)
  refine pure_sepConj_intro_left ⟨hhdr, hle, h63, h104, hne, hal, hbnd⟩ ?_
  simp only [↓reduceIte]; sep_cancel

private theorem pack_rustVecU8_exact {block : BitVec 64 → Nat → SepProp}
    {hdrPtr buf : BitVec 64} {v : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (h63 : v.length < 2 ^ 63) (hnz : v.length ≠ 0)
    (hne : buf ≠ 0#64) (hbnd : buf.toNat + v.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 v.length) ∗ ptsToU64 (hdrPtr + 8#64) .full buf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗
      ptsTo buf .full v ∗ block buf v.length) ⊢
      RustVecU8Own block hdrPtr .full v := by
  refine Entails.trans ?_ (pack_rustVecU8 hhdr (Nat.le_refl _) h63 hne hbnd)
  simp only [hnz, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj]; sep_cancel

/-! ## 3. `find_receiver_chain_index` Over Arbitrary `rcChs` (`dqRs = .full`, ProofLib V5) -/

private def findReceiverChainIndexProtoSpec (block : BitVec 64 → Nat → SepProp)
    (bufPtr theirEkPtr : BitVec 64) (dqEk : Dfrac)
    (rcs : List ReceiverChain) (rcChs : List ProtoChainData) (theirEk : PublicKey) : AbiSpec where
  stackNeed := 384
  pre := fun rb =>
    ⌜rb.x0 = bufPtr ∧ rb.x1 = BitVec.ofNat 64 rcChs.length ∧ rb.x2 = theirEkPtr ∧
      RecvChainsMatchKeys rcs rcChs ∧
      104 * rcChs.length < 2 ^ 63 ∧
      (rcChs.length = 0 ∨ bufPtr.toNat + 104 * rcChs.length ≤ 2 ^ 64)⌝ ∗
    ProtoChainSliceOwn block bufPtr .full rcChs ∗
    PublicKeyAt theirEkPtr dqEk theirEk
  post := fun _ rb' =>
    ⌜FindIdxRetRegs rb' (rcs.findIdx? (fun c => c.senderRatchetKey == theirEk))⌝ ∗
    ProtoChainSliceOwn block bufPtr .full rcChs ∗
    PublicKeyAt theirEkPtr dqEk theirEk

#derive_abi_frames findReceiverChainIndexProtoSpec

section FindIdxProto

open ProofLib.V4 (AllocaId CallConv CallConvTable Val V4CallSpec wpFnTerm wpBlockTerm)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx Arm64AtomCalleeDesc Arm64DataRefDesc
  arm64V4Arch arm64CallConvTableOf aapcs64CallConv aapcs64Sret
  allocaRes fnUsesTlsBase
  Arm64AbiLowerSoundTermNoTpidrWith FrameChunksAbLayout
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
  abiCallOk_of_abiLowerSoundTermNoTpidrWith atomLiveVeneersLoaded_of_noVeneers
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (mkV4SretSpec)
open GeneratedLean.VDec.ProtoV5FindRecvChainIdxDecomp (
  protoFindRecvChainIdx_hints protoFindRecvChainIdx_l1 protoFindRecvChainIdx_l2
  protoFindRecvChainIdx_cert1 protoFindRecvChainIdx_cert2
)

private def findIdxCcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf [
    (0, aapcs64CallConv 3 2 0 0 false),
    (1, aapcs64CallConv 2 1 0 0 false),
    (2, aapcs64CallConv 2 0 0 0 true)
  ]

private def findIdxSymAddr (pl : LinkPlacement) : ProofLib.V4.SymId → BitVec 64
  | 0 => pl.atomAddr cst16_off1a0Atom.id
  | 1 => pl.atomAddr cst16_off1b0Atom.id
  | 2 => pl.atomAddr cst8_off38Atom.id
  | 3 => pl.symAddr maxLogLevelFilterSym
  | 4 => pl.atomAddr { unit := "libsignal_protocol", idx := 654 }
  | 5 => pl.atomAddr { unit := "libsignal_protocol", idx := 1284 }
  | _ => 0#64

private theorem findIdx_no_tls : fnUsesTlsBase protoFindRecvChainIdx_l1 = false := by
  decide +kernel

private theorem abiCallOk_conseq_ctx {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec target : AbiSpec}
    (hneed : spec.stackNeed ≤ target.stackNeed)
    (hpre : ∀ rb, ctx ∗ target.pre rb ⊢ spec.pre rb)
    (hpost : ∀ rb rb', spec.post rb rb' ⊢ target.post rb rb')
    (hok : AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx target := by
  rw [AbiCallOk.def_iff] at hok ⊢
  intro rb cap hsp hcap
  refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.sepConj_mono_right _
      (AtomSep.sepExists_elim fun rb' => Entails.trans
        (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
          (AtomSep.sepConj_mono_right _ (hpost rb rb'))))
        (sepExists_intro (fun rb' =>
          ⌜AtomSep.CalleeSavedPreservedFor AtomSep.AbiFlavor.sysv rb rb'⌝ ∗
          AtomSep.regsOwn rb' ∗ AtomSep.StackBelow rb.sp cap ∗ target.post rb rb') rb')))
      (hok rb cap hsp (Nat.le_trans hneed hcap))
  refine Entails.trans (AtomSep.sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
  refine Entails.trans (by sep_perm :
      (ctx ∗ ctx) ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗ target.pre rb ⊢
      ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗ (ctx ∗ target.pre rb)) ?_
  exact AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (hpre rb)))

private def eqV4Spec (ptrA theirEkPtr : BitVec 64) (dqEk : Dfrac) (pkA theirEk : PublicKey) : V4CallSpec SepProp :=
  mkV4GprSpec 1 2 1
    (fun xs => ⌜xs = [ptrA, theirEkPtr]⌝ ∗ PublicKeyAt ptrA .full pkA ∗ PublicKeyAt theirEkPtr dqEk theirEk)
    (fun _ rs => ⌜rs = [if pkA == theirEk then 1#64 else 0#64]⌝ ∗ PublicKeyAt ptrA .full pkA ∗ PublicKeyAt theirEkPtr dqEk theirEk)

private def deserV4Spec (sretPtr slicePtr : BitVec 64) (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4SretSpec 2 2
    (fun sp xs => ⌜sp = sretPtr ∧ xs = [slicePtr, BitVec.ofNat 64 bs.length] ∧
      bs.length < 2 ^ 63 ∧ sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      ptsToUninit sretPtr 40 ∗ ptsTo slicePtr .full bs)
    (fun _ _ => ptsTo slicePtr .full bs ∗ CurvePubKeyResultOwn sretPtr .full (PublicKey.deserialize bs))

private def findIdxEnvCtx (pl : LinkPlacement) (dqEk : Dfrac)
    (theirEkPtr : BitVec 64) (theirEk : PublicKey) : Arm64EnvCtx :=
  { symAddr := findIdxSymAddr pl
    callConvs := findIdxCcTable
    calls := fun sym ccId spec =>
      (sym = 0 ∧ ccId = 1 ∧ ∃ ptrA pkA, spec = eqV4Spec ptrA theirEkPtr dqEk pkA theirEk) ∨
      (sym = 1 ∧ ccId = 2 ∧ ∃ sretPtr slicePtr bs, spec = deserV4Spec sretPtr slicePtr bs)
    callsInd := fun _ _ _ => False }

private def findIdxRetPostProto (block : BitVec 64 → Nat → SepProp)
    (bufPtr theirEkPtr : BitVec 64) (dqEk : Dfrac)
    (rcs : List ReceiverChain) (rcChs : List ProtoChainData) (theirEk : PublicKey)
    (ab : AllocaId → BitVec 64) : List Val → SepProp := fun rets =>
  |==> ((⌜(ab 0).toNat + 192 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 192 ∗ emp) ∗
    ProofLib.Arm64.V4.Bridges.matchGprList 2 rets fun rs =>
      ⌜match rcs.findIdx? (fun c => c.senderRatchetKey == theirEk) with
        | some idx => rs = [1#64, BitVec.ofNat 64 idx]
        | none => ∃ u, rs = [0#64, u]⌝ ∗
      ProtoChainSliceOwn block bufPtr .full rcChs ∗
      PublicKeyAt theirEkPtr dqEk theirEk)

private theorem findIdx_ret_wp_proto {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp)
    (bufPtr theirEkPtr : BitVec 64) (dqEk : Dfrac)
    (rcs : List ReceiverChain) (rcChs : List ProtoChainData) (theirEk : PublicKey)
    (ab : AllocaId → BitVec 64) (hab0_bnd : (ab 0).toNat + 192 ≤ 2 ^ 64)
    (idxV tag : BitVec 64) (res : Option Nat)
    (htag : match res with | some i => tag = 1#64 ∧ idxV = BitVec.ofNat 64 i | none => tag = 0#64)
    (hres : res = rcs.findIdx? (fun c => c.senderRatchetKey == theirEk)) :
    (ProtoChainSliceOwn block bufPtr .full rcChs ∗
      PublicKeyAt theirEkPtr dqEk theirEk ∗ (|==> ptsToUninit (ab 0) 192)) ⊢
    wpBlockTerm arm64V4Arch .erased (findIdxEnvCtx pl dqEk theirEkPtr theirEk)
      { tlsBase := 0#64 } protoFindRecvChainIdx_l2 ab
      (findIdxRetPostProto block bufPtr theirEkPtr dqEk rcs rcChs theirEk ab)
      (findIdxRetPostProto block bufPtr theirEkPtr dqEk rcs rcChs theirEk ab)
      (fun out _ => onExit out) 8 [.int .w64 idxV, .int .w64 tag] := by
  prog_enter; prog_steps_block
  dsimp only [findIdxRetPostProto, ProofLib.Arm64.V4.Bridges.matchGprList]; rw [← hres]
  refine Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit (ab 0) 192) ∗
      (ProtoChainSliceOwn block bufPtr .full rcChs ∗ PublicKeyAt theirEkPtr dqEk theirEk)) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0) 192 ∗ emp) ∗
      (ProtoChainSliceOwn block bufPtr .full rcChs ∗ PublicKeyAt theirEkPtr dqEk theirEk)) ?_
  refine AtomSep.sepConj_mono (pure_sepConj_intro_left hab0_bnd Entails.rfl) (pure_sepConj_intro_left ?_ Entails.rfl)
  cases res with
  | none => exact ⟨idxV, by simp [htag]⟩
  | some i => rcases htag with ⟨rfl, rfl⟩; rfl

private theorem protoChainOwn_unpack_proto (block : BitVec 64 → Nat → SepProp) (curPtr : BitVec 64)
    (hdC : ProtoChainData) (hser33 : hdC.senderRatchetKey.length = 33) :
    ProtoChainOwn block curPtr .full hdC ⊢
    ∃ₛ pkBuf : BitVec 64,
      ⌜hdC.senderRatchetKey.length < 2 ^ 63 ∧
        pkBuf.toNat + hdC.senderRatchetKey.length ≤ 2 ^ 64⌝ ∗
      ptsToU64 (curPtr + 8#64) .full pkBuf ∗
      ptsToU64 (curPtr + 16#64) .full (BitVec.ofNat 64 hdC.senderRatchetKey.length) ∗
      ptsTo pkBuf .full hdC.senderRatchetKey ∗
      ((ptsToU64 (curPtr + 8#64) .full pkBuf ∗
        ptsToU64 (curPtr + 16#64) .full (BitVec.ofNat 64 hdC.senderRatchetKey.length) ∗
        ptsTo pkBuf .full hdC.senderRatchetKey) -∗
       ProtoChainOwn block curPtr .full hdC) := by
  have hunf : ProtoChainOwn block curPtr .full hdC =
      (⌜curPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
        (∃ₛ cap : Nat, ∃ₛ pBuf : BitVec 64,
          ⌜curPtr.toNat + 24 ≤ 2 ^ 64 ∧ hdC.senderRatchetKey.length ≤ cap ∧
            cap < 2 ^ 63 ∧ pBuf ≠ 0#64 ∧ pBuf.toNat + cap ≤ 2 ^ 64⌝ ∗
          ptsToU64 curPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (curPtr + 8#64) .full pBuf ∗
          ptsToU64 (curPtr + 16#64) .full (BitVec.ofNat 64 hdC.senderRatchetKey.length) ∗
          if cap = 0 then emp
          else ptsTo pBuf .full hdC.senderRatchetKey ∗
            if Dfrac.full = .full then
              ptsToUninit (pBuf + BitVec.ofNat 64 hdC.senderRatchetKey.length)
                (cap - hdC.senderRatchetKey.length) ∗ block pBuf cap
            else emp) ∗
        RustVecU8Own block (curPtr + 24#64) .full hdC.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn block (curPtr + 48#64) .full hdC.messageKeys ∗
        OptProtoChainKeyOwn block (curPtr + 72#64) .full hdC.chainKey) := rfl
  conv_lhs => rw [hunf]
  refine AtomSep.pure_sepConj_elim_left fun hcur104 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun pkCap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun pkBuf => ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
    (AtomSep.pure_sepConj_elim_left fun ⟨hcur24, hpkLe, hpk63, hpkNz, hpkBnd⟩ => ?_)
  have hpkCap_nz : pkCap ≠ 0 := by omega
  simp only [hpkCap_nz, ↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ pkBuf)
  refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (curPtr + 8#64) .full pkBuf ∗
         ptsToU64 (curPtr + 16#64) .full (BitVec.ofNat 64 hdC.senderRatchetKey.length) ∗
         ptsTo pkBuf .full hdC.senderRatchetKey) ∗
        (ptsToU64 curPtr .full (BitVec.ofNat 64 pkCap) ∗
         (ptsToUninit (pkBuf + BitVec.ofNat 64 hdC.senderRatchetKey.length)
           (pkCap - hdC.senderRatchetKey.length) ∗ block pkBuf pkCap) ∗
         RustVecU8Own block (curPtr + 24#64) .full hdC.senderRatchetKeyPrivate ∗
         VecProtoMessageKeyOwn block (curPtr + 48#64) .full hdC.messageKeys ∗
         OptProtoChainKeyOwn block (curPtr + 72#64) .full hdC.chainKey)) ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
  refine sepConj_mono_right _ (AtomSep.sepImp_intro ?_)
  rw [hunf]; refine pure_sepConj_intro_left hcur104 ?_
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pkCap))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pkBuf))
  simp only [hpkCap_nz, ↓reduceIte]
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hcur24, hpkLe, hpk63, hpkNz, hpkBnd⟩ Entails.rfl))
  sep_cancel

private theorem ab192_reclaim (p : BitVec 64) (pk : PublicKey) (pad7 : List (BitVec 8))
    (hpad7 : pad7.length = 7) :
    (ptsToUninit p 40 ∗ ptsToU8 (p + 40#64) .full 0#8 ∗
      ptsTo (p + 41#64) .full (pk.bytes.toList.take 16) ∗
      ptsTo (p + 57#64) .full (pk.bytes.toList.drop 16) ∗
      ptsTo (p + 73#64) .full pad7 ∗ PublicKeyAt (p + 80#64) .full pk ∗
      ptsToUninit (p + 112#64) 80) ⊢ |==> ptsToUninit p 192 := by
  have hl := pk.bytes.toList_length
  have hpk_sp : ptsTo (p + 41#64) .full pk.bytes.toList =
      (ptsTo (p + 41#64) .full (pk.bytes.toList.take 16) ∗ ptsTo (p + 57#64) .full (pk.bytes.toList.drop 16)) := by
    have ha := AtomSep.ptsTo_append (addr := p + 41#64) (dq := .full)
      (bs1 := pk.bytes.toList.take 16) (bs2 := pk.bytes.toList.drop 16) (by simp [hl])
    simp only [List.take_append_drop, List.length_take, hl, show min 16 32 = 16 from rfl,
      BitVec.add_assoc, BitVec.reduceAdd] at ha; exact ha
  have h1 : ptsToU8 (p + 40#64) .full 0#8 ⊢ |==> ptsToUninit (p + 40#64) 1 :=
    ptsTo_to_uninit (p := p + 40#64) (bs := [0#8]) (n := 1) rfl
  have h2 : ptsTo (p + 41#64) .full (pk.bytes.toList.take 16) ∗ ptsTo (p + 57#64) .full (pk.bytes.toList.drop 16) ⊢
      |==> ptsToUninit (p + 41#64) 32 := by
    rw [← hpk_sp]; exact ptsTo_to_uninit (p := p + 41#64) (bs := pk.bytes.toList) (n := 32) hl
  have h3 : ptsTo (p + 73#64) .full pad7 ⊢ |==> ptsToUninit (p + 73#64) 7 :=
    ptsTo_to_uninit (p := p + 73#64) (bs := pad7) (n := 7) hpad7
  have h4 : PublicKeyAt (p + 80#64) .full pk ⊢ |==> ptsToUninit (p + 80#64) 32 :=
    AtomSep.pure_sepConj_elim_left fun _ => ptsTo_to_uninit (p := p + 80#64) (bs := pk.bytes.toList) (n := 32) hl
  have bp := fun {A B C D : SepProp} (ha : A ⊢ |==> C) (hb : B ⊢ |==> D) =>
    Entails.trans (AtomSep.sepConj_mono ha hb) (AtomSep.bupd_sepConj C D)
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left _ (bp h1 (bp h2 (bp h3 h4))))
      (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)))
  conv_rhs =>
    rw [show (192 : Nat) = 112 + 80 from rfl, ptsToUninit_add (by decide),
        show (112 : Nat) = 80 + 32 from rfl, ptsToUninit_add (by decide),
        show (80 : Nat) = 40 + 40 from rfl, ptsToUninit_add (by decide),
        show (40 : Nat) = 33 + 7 from rfl, ptsToUninit_add (addr := p + 40#64) (by decide),
        show (33 : Nat) = 1 + 32 from rfl, ptsToUninit_add (addr := p + 40#64) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem findIdx_loop_wp_proto {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp)
    (bufPtr theirEkPtr : BitVec 64) (dqEk : Dfrac)
    (rcs : List ReceiverChain) (rcChs : List ProtoChainData) (theirEk : PublicKey)
    (ab : AllocaId → BitVec 64) (hab0_bnd : (ab 0).toNat + 192 ≤ 2 ^ 64)
    (remR : List ReceiverChain) (remC : List ProtoChainData)
    (hm : RecvChainsMatchKeys remR remC) :
    ∀ (idx : Nat) (curPtr logPage : BitVec 64) (Frame : SepProp),
      remC ≠ [] →
      104 * (idx + remC.length) < 2 ^ 63 →
      curPtr.toNat + 104 * remC.length ≤ 2 ^ 64 →
      findIdxFrom (fun c => c.senderRatchetKey == theirEk) idx remR =
        rcs.findIdx? (fun c => c.senderRatchetKey == theirEk) →
      (ProtoChainSliceOwn block curPtr .full remC ∗ Frame ⊢
        ProtoChainSliceOwn block bufPtr .full rcChs) →
      (ProtoChainSliceOwn block curPtr .full remC ∗ Frame ∗
        PublicKeyAt theirEkPtr dqEk theirEk ∗ (|==> ptsToUninit (ab 0) 192)) ⊢
      wpBlockTerm arm64V4Arch .erased (findIdxEnvCtx pl dqEk theirEkPtr theirEk)
        { tlsBase := 0#64 } protoFindRecvChainIdx_l2 ab
        (findIdxRetPostProto block bufPtr theirEkPtr dqEk rcs rcChs theirEk ab)
        (findIdxRetPostProto block bufPtr theirEkPtr dqEk rcs rcChs theirEk ab)
        (fun out _ => onExit out) 4
        [.int .w64 (BitVec.ofNat 64 idx), .int .w64 theirEkPtr, .int .w64 1#64,
         .int .w64 (curPtr + 16#64), .int .w64 (BitVec.ofNat 64 (104 * remC.length)),
         .int .w64 (ab 0 + 41#64), .int .w64 logPage] := by
  have hab0_sp2 : ptsToUninit (ab 0) 192 =
      (ptsToUninit (ab 0) 40 ∗ ptsToUninit (ab 0 + 40#64) 40 ∗
       ptsToUninit (ab 0 + 80#64) 32 ∗ ptsToUninit (ab 0 + 112#64) 80) := by
    conv_lhs =>
      rw [show (192 : Nat) = 112 + 80 from rfl, ptsToUninit_add (by decide),
          show (112 : Nat) = 80 + 32 from rfl, ptsToUninit_add (by decide),
          show (80 : Nat) = 40 + 40 from rfl, ptsToUninit_add (by decide)]
    simp only [sepConj_assoc]
  induction hm with
  | nil => intro _ _ _ _ hne; exact absurd rfl hne
  | @cons hdR hdC tlR tlC hkey htl ih =>
    intro idx curPtr logPage Frame _ h104_r hcur_r hfind_eq hframe
    have hser33 : hdC.senderRatchetKey.length = 33 := by
      rw [hkey]; rcases hdR.senderRatchetKey with ⟨⟨bs, hbs⟩⟩; simp [PublicKey.serialize, hbs]
    prog_enter; prog_pure_n 2
    refine Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit (ab 0) 192) ∗
        (ProtoChainSliceOwn block curPtr .full (hdC :: tlC) ∗ Frame ∗
          PublicKeyAt theirEkPtr dqEk theirEk)) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
    refine Entails.trans (AtomSep.bupd_mono ?_)
      (ProofLib.Arm64.V5.instElimBupdArm64WpOpsLoad _ _ _ _ _ _ _ _ _).elim_bupd
    simp only [ProtoChainSliceOwn]
    refine Entails.trans (by sep_perm : _ ⊢ ProtoChainOwn block curPtr .full hdC ∗
        (ProtoChainSliceOwn block (curPtr + 104#64) .full tlC ∗ Frame ∗
          PublicKeyAt theirEkPtr dqEk theirEk ∗ ptsToUninit (ab 0) 192)) ?_
    refine Entails.trans (sepConj_mono_left _ (protoChainOwn_unpack_proto block curPtr hdC hser33)) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun pkBuf => ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
      (AtomSep.pure_sepConj_elim_left fun ⟨hpk63, hpkBnd⟩ => ?_)
    let hdWand := (ptsToU64 (curPtr + 8#64) .full pkBuf ∗
      ptsToU64 (curPtr + 16#64) .full (BitVec.ofNat 64 hdC.senderRatchetKey.length) ∗
      ptsTo pkBuf .full hdC.senderRatchetKey) -∗
      ProtoChainOwn block curPtr .full hdC
    conv_lhs => rw [hab0_sp2]
    prog_steps_block
    have hDeserCall : (findIdxEnvCtx pl dqEk theirEkPtr theirEk).calls 1 2
        (deserV4Spec (ab 0 + 40#64) pkBuf hdC.senderRatchetKey) :=
      Or.inr ⟨rfl, rfl, ab 0 + 40#64, pkBuf, hdC.senderRatchetKey, rfl⟩
    let frameDeser : SepProp :=
      ptsToU64 (curPtr + 8#64) .full pkBuf ∗
      ptsToU64 (curPtr + 16#64) .full (BitVec.ofNat 64 hdC.senderRatchetKey.length) ∗
      hdWand ∗ ProtoChainSliceOwn block (curPtr + 104#64) .full tlC ∗
      Frame ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗
      ptsToUninit (ab 0) 40 ∗ ptsToUninit (ab 0 + 80#64) 32 ∗ ptsToUninit (ab 0 + 112#64) 80
    refine ProofLib.Arm64.V4.Bridges.wpOps_call_mkV4GprSpec_void_erased (F := frameDeser)
      (argBvs := [pkBuf, BitVec.ofNat 64 hdC.senderRatchetKey.length, ab 0 + 40#64])
      hDeserCall rfl rfl ?_ ?_
    · dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, hpk63, by bv_omega, hpkBnd⟩ Entails.rfl))
      dsimp only [frameDeser, hdWand]; sep_perm
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    rw [hkey, publicKey_deserialize_serialize]; dsimp only [CurvePubKeyResultOwn]
    refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ pad7 : List (BitVec 8), ⌜(ab 0 + 40#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
          ptsToU8 (ab 0 + 40#64) .full 0#8 ∗ PublicKeyAt (ab 0 + 40#64 + 1#64) .full hdR.senderRatchetKey ∗
          ptsTo (ab 0 + 40#64 + 33#64) .full pad7) ∗
        ptsTo pkBuf .full hdR.senderRatchetKey.serialize ∗ frameDeser) ?_
    rw [AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun pad7 =>
      Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (AtomSep.pure_sepConj_elim_left fun ⟨_, hpad7⟩ => ?_)
    prog_steps_block
    rw [show ab 0 + 40#64 + 1#64 = ab 0 + 41#64 by bv_omega, show ab 0 + 40#64 + 33#64 = ab 0 + 73#64 by bv_omega]
    have hunf_pk : PublicKeyAt (ab 0 + 41#64) .full hdR.senderRatchetKey =
        (⌜(ab 0 + 41#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0 + 41#64) .full hdR.senderRatchetKey.bytes.toList) := rfl
    conv_lhs => rw [hunf_pk]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0 + 41#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
        ptsToU8 (ab 0 + 40#64) .full 0#8 ∗ ptsTo (ab 0 + 41#64) .full hdR.senderRatchetKey.bytes.toList ∗
        ptsTo (ab 0 + 73#64) .full pad7 ∗ ptsTo pkBuf .full hdR.senderRatchetKey.serialize ∗ frameDeser) ?_
    refine AtomSep.pure_sepConj_elim_left fun _ => ?_
    have hl := hdR.senderRatchetKey.bytes.toList_length
    have hpk_sp : ptsTo (ab 0 + 41#64) .full hdR.senderRatchetKey.bytes.toList =
        (ptsTo (ab 0 + 41#64) .full (hdR.senderRatchetKey.bytes.toList.take 16) ∗
         ptsTo (ab 0 + 57#64) .full (hdR.senderRatchetKey.bytes.toList.drop 16)) := by
      have ha := AtomSep.ptsTo_append (addr := ab 0 + 41#64) (dq := .full)
        (bs1 := hdR.senderRatchetKey.bytes.toList.take 16) (bs2 := hdR.senderRatchetKey.bytes.toList.drop 16) (by simp [hl])
      simp only [List.take_append_drop, List.length_take, hl, show min 16 32 = 16 from rfl,
        BitVec.add_assoc, BitVec.reduceAdd] at ha; exact ha
    have htk_len : (hdR.senderRatchetKey.bytes.toList.take 16).length = 16 := by simp [hl]
    have hdr_len : (hdR.senderRatchetKey.bytes.toList.drop 16).length = 16 := by simp [hl]
    have hsp80 : ptsToUninit (ab 0 + 80#64) 32 = (ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16) := by
      rw [show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    dsimp only [frameDeser]; conv_lhs => rw [hpk_sp, hsp80]
    prog_enter; prog_steps_block
    let bsLo := ProofLib.V4.Val.encodeLE .w128 (ProofLib.V4.Val.decodeLE .w128
      (List.take ProofLib.V4.MemW.w128.bytes (List.drop 0 (hdR.senderRatchetKey.bytes.toList.take 16))))
    let bsHi := ProofLib.V4.Val.encodeLE .w128 (ProofLib.V4.Val.decodeLE .w128
      (List.take ProofLib.V4.MemW.w128.bytes (List.drop 0 (hdR.senderRatchetKey.bytes.toList.drop 16))))
    have hpack_pk80 : (ptsTo (ab 0 + 80#64) .full bsLo ∗ ptsTo (ab 0 + 96#64) .full bsHi) ⊢
        PublicKeyAt (ab 0 + 80#64) .full hdR.senderRatchetKey := by
      have h1 : bsLo = hdR.senderRatchetKey.bytes.toList.take 16 := by
        dsimp only [bsLo]; rw [List.drop_zero, List.take_of_length_le (by simp [htk_len]),
            ProofLib.V4.Val.encodeLE_decodeLE .w128 htk_len]
      have h2 : bsHi = hdR.senderRatchetKey.bytes.toList.drop 16 := by
        dsimp only [bsHi]; rw [List.drop_zero, List.take_of_length_le (by simp [hdr_len]),
            ProofLib.V4.Val.encodeLE_decodeLE .w128 hdr_len]
      have ha := AtomSep.ptsTo_append (addr := ab 0 + 80#64) (dq := .full)
        (bs1 := hdR.senderRatchetKey.bytes.toList.take 16) (bs2 := hdR.senderRatchetKey.bytes.toList.drop 16) (by simp [htk_len])
      simp only [List.take_append_drop, htk_len, BitVec.add_assoc, BitVec.reduceAdd] at ha
      rw [h1, h2, ← ha]; exact pure_sepConj_intro_left (by bv_omega) Entails.rfl
    have hEqCall : (findIdxEnvCtx pl dqEk theirEkPtr theirEk).calls 0 1
        (eqV4Spec (ab 0 + 80#64) theirEkPtr dqEk hdR.senderRatchetKey theirEk) :=
      Or.inl ⟨rfl, rfl, ab 0 + 80#64, hdR.senderRatchetKey, rfl⟩
    let frameEq : SepProp :=
      ptsToU64 (curPtr + 8#64) .full pkBuf ∗
      ptsToU64 (curPtr + 16#64) .full (BitVec.ofNat 64 hdC.senderRatchetKey.length) ∗
      ptsTo pkBuf .full hdC.senderRatchetKey ∗ hdWand ∗
      ProtoChainSliceOwn block (curPtr + 104#64) .full tlC ∗ Frame ∗
      ptsToUninit (ab 0) 40 ∗ ptsToU8 (ab 0 + 40#64) .full 0#8 ∗
      ptsTo (ab 0 + 41#64) .full (hdR.senderRatchetKey.bytes.toList.take 16) ∗
      ptsTo (ab 0 + 57#64) .full (hdR.senderRatchetKey.bytes.toList.drop 16) ∗
      ptsTo (ab 0 + 73#64) .full pad7 ∗ ptsToUninit (ab 0 + 112#64) 80
    refine ProofLib.Arm64.V4.Bridges.wpOps_call_mkV4GprSpec_ret64_erased
      (F := frameEq) (argBvs := [ab 0 + 80#64, theirEkPtr]) hEqCall rfl rfl ?_ fun eqRet => ?_
    · refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl (sepConj_mono_left _ hpack_pk80)))
      dsimp only [frameEq, bsLo, bsHi]; rw [hkey]; sep_perm
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
      (AtomSep.pure_sepConj_elim_left fun heqRet => ?_)
    simp only [List.cons.injEq, and_true] at heqRet; subst eqRet
    prog_steps_block
    have hrepack : (PublicKeyAt (ab 0 + 80#64) .full hdR.senderRatchetKey ∗ PublicKeyAt theirEkPtr dqEk theirEk) ∗ frameEq ⊢
        ProtoChainSliceOwn block (curPtr + 104#64) .full tlC ∗
        (ProtoChainOwn block curPtr .full hdC ∗ Frame) ∗
        PublicKeyAt theirEkPtr dqEk theirEk ∗ (|==> ptsToUninit (ab 0) 192) := by
      refine Entails.trans ?_ (sepConj_mono_right _ (AtomSep.sepConj_mono
        (sepConj_mono_left _ (AtomSep.sepImp_elim (P := hdWand) Entails.rfl))
        (sepConj_mono_right _ (ab192_reclaim (ab 0) hdR.senderRatchetKey pad7 hpad7))))
      dsimp only [frameEq]; sep_perm
    have hpack_all : (PublicKeyAt (ab 0 + 80#64) .full hdR.senderRatchetKey ∗ PublicKeyAt theirEkPtr dqEk theirEk) ∗ frameEq ⊢
        ProtoChainSliceOwn block bufPtr .full rcChs ∗
        PublicKeyAt theirEkPtr dqEk theirEk ∗ (|==> ptsToUninit (ab 0) 192) :=
      Entails.trans hrepack (Entails.trans (by sep_perm : _ ⊢
          ((ProtoChainOwn block curPtr .full hdC ∗
            ProtoChainSliceOwn block (curPtr + 104#64) .full tlC) ∗ Frame) ∗
          PublicKeyAt theirEkPtr dqEk theirEk ∗ (|==> ptsToUninit (ab 0) 192))
        (sepConj_mono_left _ (Entails.trans (by simp only [ProtoChainSliceOwn]; exact Entails.rfl) hframe)))
    cases hmatch : (hdR.senderRatchetKey == theirEk) with
    | true =>
      simp only [↓reduceIte]; prog_branch_true
      exact Entails.trans hpack_all
        (findIdx_ret_wp_proto block bufPtr theirEkPtr dqEk rcs rcChs theirEk ab hab0_bnd
          (BitVec.ofNat 64 idx) 1#64 (some idx) ⟨rfl, rfl⟩ (by rw [← hfind_eq]; simp [findIdxFrom, hmatch]))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; prog_branch_false; prog_enter; prog_steps_block
      cases htl with
      | nil =>
        simp only [List.length_cons, List.length_nil]; prog_branch_true; prog_enter
        refine ProofLib.V4.Tactics.wpOps_undef_erased (A := arm64V4Arch) fun v hv => ?_
        cases v with
        | int w u =>
          cases w with
          | w64 =>
            prog_steps_block
            exact Entails.trans hpack_all
              (findIdx_ret_wp_proto block bufPtr theirEkPtr dqEk rcs rcChs theirEk ab hab0_bnd
                u 0#64 none rfl (by rw [← hfind_eq]; simp [findIdxFrom, hmatch]))
          | _ => cases hv
        | _ => cases hv
      | @cons hdR2 hdC2 tlR2 tlC2 hkey2 htl2 =>
        have hne104 : BitVec.ofNat 64 (104 * (hdC :: hdC2 :: tlC2).length) ≠ 104#64 := by
          intro h0; have ht := congrArg BitVec.toNat h0
          have hlt : 104 * (hdC :: hdC2 :: tlC2).length < 2 ^ 64 := by simp at h104_r ⊢; omega
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, show (104#64 : BitVec 64).toNat = 104 from rfl] at ht
          simp at ht
        prog_branch_false
        rw [show BitVec.ofNat 64 (104 * (hdC :: hdC2 :: tlC2).length) - 104#64 = BitVec.ofNat 64 (104 * (hdC2 :: tlC2).length) by
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega,
            show BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) by bv_omega,
            show curPtr + 120#64 = (curPtr + 104#64) + 16#64 by bv_omega]
        exact Entails.trans hrepack
          (ih (idx + 1) (curPtr + 104#64) logPage (ProtoChainOwn block curPtr .full hdC ∗ Frame)
            (by simp) (by simp at h104_r ⊢; omega) (by simp at hcur_r ⊢; bv_omega)
            (by rw [← hfind_eq]; simp [findIdxFrom, hmatch])
            (Entails.trans (by simp only [ProtoChainSliceOwn]; sep_perm) hframe))

private theorem find_receiver_chain_index_proto_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (bufPtr theirEkPtr : BitVec 64) (dqEk : Dfrac)
    (rcs : List ReceiverChain) (rcChs : List ProtoChainData) (theirEk : PublicKey)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) :
    AbiCallOk onExit (pl.atomAddr findRecvChainIdxAtom.id) ctx
      (findReceiverChainIndexProtoSpec block bufPtr theirEkPtr dqEk rcs rcChs theirEk) := by
  have hPers : SepPersistent ctx := inferInstance
  have hcode : ctx ⊢ CodeAtomLoaded findRecvChainIdxAtom pl :=
    Entails.trans hfind (by unfold ProtocolFindRecvChainCtx; sep_cancel)
  have hven : ctx ⊢ ProofLib.Arm64.V4.AtomLiveVeneersLoaded findRecvChainIdxAtom protoFindRecvChainIdx_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (atomLiveVeneersLoaded_of_noVeneers (fun off => hpl.no_veneers findRecvChainIdxAtom.id off))
  have hro1a0 : ctx ⊢ RODataAtomLoaded cst16_off1a0Atom pl :=
    Entails.trans hro (Entails.trans (by unfold ProtocolMergedRoCtx; sep_cancel) (ro_alias_cst16_off1a0 hpl))
  have hro1b0 : ctx ⊢ RODataAtomLoaded cst16_off1b0Atom pl :=
    Entails.trans hfind (by unfold ProtocolFindRecvChainCtx; sep_cancel)
  have hro38 : ctx ⊢ ProtocolFindRecvChainCst8Ctx pl :=
    Entails.trans hfind (by unfold ProtocolFindRecvChainCtx; sep_cancel)
  have h1a0_pts : ctx ⊢ ptsTo (pl.atomAddr cst16_off1a0Atom.id) .discarded cst16_off1a0Atom.bytes :=
    Entails.trans hro1a0 (roDataAtomLoaded_noRelocs rfl (by decide))
  have h1b0_pts : ctx ⊢ ptsTo (pl.atomAddr cst16_off1b0Atom.id) .discarded cst16_off1b0Atom.bytes :=
    Entails.trans hro1b0 (roDataAtomLoaded_noRelocs rfl (by decide))
  let roCtx : SepProp :=
    ptsTo (pl.atomAddr cst16_off1a0Atom.id) .discarded cst16_off1a0Atom.bytes ∗
    ptsTo (pl.atomAddr cst16_off1b0Atom.id) .discarded cst16_off1b0Atom.bytes ∗
    ProtocolFindRecvChainCst8Ctx pl
  have hro_ctx : ctx ⊢ roCtx :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (AtomSep.sepConj_mono h1a0_pts (Entails.trans (Entails.of_eq (pers_dup ctx))
        (AtomSep.sepConj_mono h1b0_pts hro38)))
  let envCtx := findIdxEnvCtx pl dqEk theirEkPtr theirEk
  have hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
      (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec SepProp),
      desc ∈ protoFindRecvChainIdx_hints.callees →
      findIdxCcTable.lookup desc.ccId = some calleeCc →
      ProofLib.Arm64.V4.callConvToCallSig? calleeCc
        ((fun d : Arm64AtomCalleeDesc => if d.sym == 0 then 80 else 0) desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec)) := by
    intro desc calleeCc sig spec hd hcc hsig hcall
    simp only [protoFindRecvChainIdx_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp only [findIdxCcTable, arm64CallConvTableOf] at hcc
      have hcc' : calleeCc = aapcs64CallConv 2 1 0 0 false := by simpa using hcc.symm
      subst hcc'
      have hsig_eq : ProofLib.Arm64.V4.callConvToCallSig? (aapcs64CallConv 2 1 0 0 false) 80 .sysv =
          some (AtomSep.ABI.V2.CallSig.c 2 1 80 .sysv) := rfl
      have hsig' : sig = AtomSep.ABI.V2.CallSig.c 2 1 80 .sysv := Option.some.inj (hsig.symm.trans hsig_eq)
      subst hsig'
      rcases hcall with ⟨_, _, ptrA, pkA, rfl⟩ | ⟨h0, _⟩
      · refine ⟨rfl, ?_⟩
        have hfn := AtomSep.ABI.V2.FnSpecAt.ofAbiCallOk (ccId := 1) (nArgs := 2) (nRets := 1) (stackNeed := 80)
          (preFn := fun xs => ⌜xs = [ptrA, theirEkPtr]⌝ ∗ PublicKeyAt ptrA .full pkA ∗ PublicKeyAt theirEkPtr dqEk theirEk)
          (postFn := fun _ rs => ⌜rs = [if pkA == theirEk then 1#64 else 0#64]⌝ ∗ PublicKeyAt ptrA .full pkA ∗ PublicKeyAt theirEkPtr dqEk theirEk)
          (Nat.le_refl 80)
          (fun rb => by
            dsimp only [publicKeyEqSpec, ProofLib.Arm64.V5.aapcs64GprVals]
            exact AtomSep.pure_sepConj_elim_left fun h => by
              simp only [List.cons.injEq, and_true] at h
              exact pure_sepConj_intro_left h Entails.rfl)
          (fun _ rb' => by
            dsimp only [publicKeyEqSpec, ProofLib.Arm64.V5.aapcs64GprVals]
            exact AtomSep.pure_sepConj_elim_left fun h =>
              pure_sepConj_intro_left (by simp [h]) Entails.rfl)
          (public_key_eq_sym_ok ptrA theirEkPtr .full dqEk pkA theirEk hpl hcore hbb)
        simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget, publicKeyEqSym, eqV4Spec] using hfn
      · cases h0
    · simp only [findIdxCcTable, arm64CallConvTableOf] at hcc
      have hcc' : calleeCc = aapcs64Sret 2 := by simpa [aapcs64Sret] using hcc.symm
      subst hcc'
      have hsig_eq : ProofLib.Arm64.V4.callConvToCallSig? (aapcs64Sret 2) 0 .sysv =
          some (ProofLib.Arm64.V4.aapcs64SretCallSig 2 0 .sysv) := rfl
      have hsig' : sig = ProofLib.Arm64.V4.aapcs64SretCallSig 2 0 .sysv := Option.some.inj (hsig.symm.trans hsig_eq)
      subst hsig'
      rcases hcall with ⟨h1, _⟩ | ⟨_, _, sretPtr, slicePtr, bs, rfl⟩
      · cases h1
      · refine ⟨rfl, ?_⟩
        have hfn := AtomSep.ABI.V2.FnSpecAt.ofAbiCallOk_sret (ccId := 2) (nArgs := 2) (stackNeed := 0)
          (preFn := fun sp xs => ⌜sp = sretPtr ∧ xs = [slicePtr, BitVec.ofNat 64 bs.length] ∧
            bs.length < 2 ^ 63 ∧ sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
            ptsToUninit sretPtr 40 ∗ ptsTo slicePtr .full bs)
          (postFn := fun _ _ => ptsTo slicePtr .full bs ∗ CurvePubKeyResultOwn sretPtr .full (PublicKey.deserialize bs))
          (Nat.le_refl 0)
          (fun rb => by
            dsimp only [publicKeyDeserializeSpec, ProofLib.Arm64.V5.aapcs64GprVals]
            exact AtomSep.pure_sepConj_elim_left fun h => by
              rcases h with ⟨hsp, hxs, h1, h2, h3⟩
              simp only [List.cons.injEq, and_true] at hxs
              exact pure_sepConj_intro_left ⟨hsp, hxs.1, hxs.2, h1, h2, h3⟩ Entails.rfl)
          (fun _ _ => by dsimp only [publicKeyDeserializeSpec]; exact Entails.rfl)
          (public_key_deserialize_sym_ok (onExit := onExit) sretPtr slicePtr .full bs hpl hcore hlog hlog_align hlog_bnd)
        simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget, publicKeyDeserializeSym, deserV4Spec] using hfn
  have hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ protoFindRecvChainIdx_hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by
    intro desc hd
    simp only [protoFindRecvChainIdx_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [envCtx, findIdxEnvCtx, findIdxSymAddr, cst16_off1a0Atom, cst16_off1b0Atom, cst8_off38Atom,
        maxLogLevelFilterSym, AtomSep.ObjLink.LinkPlacement.resolveTarget] <;> rfl
  have hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr findRecvChainIdxAtom.id) ctx envCtx
      (aapcs64CallConv 3 2 0 0 false) (304 + 80) .sysv
      (FrameChunksAbLayout 304 protoFindRecvChainIdx_hints.chunks) protoFindRecvChainIdx_l2 :=
    Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := protoFindRecvChainIdx_l2)
      (fnLo := protoFindRecvChainIdx_l1) (hPers := hPers) rfl (Entails.refl ctx)
      (ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased ctx hPers protoFindRecvChainIdx_l1
        protoFindRecvChainIdx_l2 (ProofLib.V4.L2.L2Hints.canonical .erased)
        (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx) (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch)
        protoFindRecvChainIdx_cert2)
      (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit findRecvChainIdxAtom pl ctx
        findIdxCcTable (aapcs64CallConv 3 2 0 0 false) protoFindRecvChainIdx_hints protoFindRecvChainIdx_l1
        envCtx 80 (fun d => if d.sym == 0 then 80 else 0)
        rfl (by intro _ h; exact h) findIdx_no_tls hcode hven protoFindRecvChainIdx_cert1
        (by intro d hd; simp only [protoFindRecvChainIdx_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl <;> decide)
        hCalls hDataRefs)
  let v4Spec : V4CallSpec SepProp :=
    mkV4GprSpec 0 3 2
      (fun xs =>
        ⌜xs = [bufPtr, BitVec.ofNat 64 rcChs.length, theirEkPtr] ∧
          RecvChainsMatchKeys rcs rcChs ∧
          104 * rcChs.length < 2 ^ 63 ∧
          (rcChs.length = 0 ∨ bufPtr.toNat + 104 * rcChs.length ≤ 2 ^ 64)⌝ ∗
        roCtx ∗
        ProtoChainSliceOwn block bufPtr .full rcChs ∗
        PublicKeyAt theirEkPtr dqEk theirEk)
      (fun _ rs =>
        ⌜match rcs.findIdx? (fun c => c.senderRatchetKey == theirEk) with
          | some idx => rs = [1#64, BitVec.ofNat 64 idx]
          | none => ∃ u, rs = [0#64, u]⌝ ∗
        ProtoChainSliceOwn block bufPtr .full rcChs ∗
        PublicKeyAt theirEkPtr dqEk theirEk)
  have hOk : AbiCallOk onExit (pl.atomAddr findRecvChainIdxAtom.id) ctx
      (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec (aapcs64CallConv 3 2 0 0 false) (304 + 80) v4Spec) .sysv := by
    refine abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower ?_
    intro args ab hab
    dsimp only [v4Spec, mkV4GprSpec]
    let postQ : List Val → List Val → SepProp := fun vals rets =>
      |==> (allocaRes protoFindRecvChainIdx_l2.allocas ab ∗
        ProofLib.Arm64.V4.Bridges.matchGprList 3 vals fun _ =>
          ProofLib.Arm64.V4.Bridges.matchGprList 2 rets fun rs =>
            ⌜match rcs.findIdx? (fun c => c.senderRatchetKey == theirEk) with
              | some idx => rs = [1#64, BitVec.ofNat 64 idx]
              | none => ∃ u, rs = [0#64, u]⌝ ∗
            ProtoChainSliceOwn block bufPtr .full rcChs ∗
            PublicKeyAt theirEkPtr dqEk theirEk)
    refine ProofLib.Arm64.V4.Bridges.matchGprList_sep_elim3
      (Q := fun vals => wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } protoFindRecvChainIdx_l2 ab
        (postQ vals) (postQ vals) (fun out _ => onExit out) vals)
      fun a0 a1 a2 => ?_
    dsimp only [postQ, ProofLib.Arm64.V4.Bridges.matchGprList]
    have hab0_al : (ab 0).toNat % 16 = 0 := by
      rcases hab with ⟨sp0, hsp16, rfl⟩
      have heq : ProofLib.Arm64.V4.frameChunksAb sp0 304 protoFindRecvChainIdx_hints.chunks 0 = sp0 - 304#64 := by
        change sp0 + BitVec.ofInt 64 (-304) = sp0 - 304#64; bv_omega
      rw [heq]; bv_omega
    rw [show allocaRes protoFindRecvChainIdx_l2.allocas ab =
        (⌜(ab 0).toNat + 192 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 192 ∗ emp) from rfl]
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
      (AtomSep.pure_sepConj_elim_left fun ⟨hargs, hmatchAll, h104, hbufOr⟩ => ?_)
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 192 ≤ 2 ^ 64⌝ ∗ roCtx ∗
        ProtoChainSliceOwn block bufPtr .full rcChs ∗
        PublicKeyAt theirEkPtr dqEk theirEk ∗ ptsToUninit (ab 0) 192) ?_
    refine AtomSep.pure_sepConj_elim_left fun hab0_bnd => ?_
    simp only [List.cons.injEq, and_true] at hargs; rcases hargs with ⟨ha0, ha1, ha2⟩; subst a0 a1 a2
    prog_enter; prog_steps_block
    cases hmatchAll with
    | nil =>
      simp only [List.length_nil]; prog_branch_true; prog_enter
      refine ProofLib.V4.Tactics.wpOps_undef_erased (A := arm64V4Arch) fun v hv => ?_
      cases v with
      | int w u =>
        cases w with
        | w64 =>
          prog_steps_block
          refine Entails.trans ?_ (findIdx_ret_wp_proto block bufPtr theirEkPtr dqEk [] [] theirEk ab hab0_bnd u 0#64 none rfl rfl)
          exact Entails.trans (by sep_cancel : _ ⊢ ProtoChainSliceOwn block bufPtr .full [] ∗
            PublicKeyAt theirEkPtr dqEk theirEk ∗ ptsToUninit (ab 0) 192)
            (sepConj_mono_right _ (sepConj_mono_right _ (bupd_intro _)))
        | _ => cases hv
      | _ => cases hv
    | @cons rc ch rest rcsRest hhd_key htl_match =>
      have hlen_ne0 : BitVec.ofNat 64 (ch :: rcsRest).length ≠ 0#64 := by
        simp only [List.length_cons] at h104 ⊢; bv_omega
      prog_branch_false; prog_enter
      dsimp only [roCtx, ProtocolFindRecvChainCst8Ctx]
      refine Entails.trans (by sep_perm : _ ⊢
          (∃ₛ bs38 : List (BitVec 8), ⌜bs38.length = 8⌝ ∗ ptsTo (pl.atomAddr cst8_off38Atom.id) .discarded bs38) ∗
          ptsTo (pl.atomAddr cst16_off1a0Atom.id) .discarded cst16_off1a0Atom.bytes ∗
          ptsTo (pl.atomAddr cst16_off1b0Atom.id) .discarded cst16_off1b0Atom.bytes ∗
          ProtoChainSliceOwn block bufPtr .full (ch :: rcsRest) ∗
          PublicKeyAt theirEkPtr dqEk theirEk ∗ ptsToUninit (ab 0) 192) ?_
      rw [AtomSep.sepExists_sepConj_left]
      refine AtomSep.sepExists_elim fun bs38 =>
        Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (AtomSep.pure_sepConj_elim_left fun hbs38 => ?_)
      have hab0_sp1 : ptsToUninit (ab 0) 192 =
          (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 160) := by
        conv_lhs =>
          rw [show (192 : Nat) = 32 + 160 from rfl, ptsToUninit_add (by decide),
              show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide)]
        simp only [sepConj_assoc]
      have hsym0 : arm64V4Arch.symAddr envCtx 0 = pl.atomAddr cst16_off1a0Atom.id := rfl
      have hsym1 : arm64V4Arch.symAddr envCtx 1 = pl.atomAddr cst16_off1b0Atom.id := rfl
      have hsym2 : arm64V4Arch.symAddr envCtx 2 = pl.atomAddr cst8_off38Atom.id := rfl
      have h1a0_len : cst16_off1a0Atom.bytes.length = 16 := rfl
      have h1b0_len : cst16_off1b0Atom.bytes.length = 16 := rfl
      conv_lhs => rw [hab0_sp1, ← hsym0, ← hsym1, ← hsym2]
      prog_steps_block
      let b1b0 := ProofLib.V4.Val.encodeLE .w128 (ProofLib.V4.Val.decodeLE .w128
        (List.take ProofLib.V4.MemW.w128.bytes (List.drop 0 cst16_off1b0Atom.bytes)))
      let b1a0 := ProofLib.V4.Val.encodeLE .w128 (ProofLib.V4.Val.decodeLE .w128
        (List.take ProofLib.V4.MemW.w128.bytes (List.drop 0 cst16_off1a0Atom.bytes)))
      have hf_ab32 : (ptsTo (ab 0) .full b1b0 ∗ ptsTo (ab 0 + 16#64) .full b1a0 ∗
          ptsToUninit (ab 0 + 32#64) 160) ⊢ |==> ptsToUninit (ab 0) 192 := by
        refine Entails.trans (AtomSep.sepConj_mono (ptsTo_to_uninit (ProofLib.V4.Val.encodeLE_length .w128 _))
          (AtomSep.sepConj_mono (ptsTo_to_uninit (ProofLib.V4.Val.encodeLE_length .w128 _)) (bupd_intro _))) ?_
        refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _))
          (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono (by rw [hab0_sp1]; sep_perm)))
      rw [show ((ab 0 + 40#64) ||| 1#64) = ab 0 + 41#64 by rw [orr1_eq_add1 (by bv_omega)]; bv_omega,
          show BitVec.ofNat 64 (ch :: rcsRest).length * 104#64 = BitVec.ofNat 64 (104 * (ch :: rcsRest).length) by bv_omega]
      have hcurBnd : bufPtr.toNat + 104 * (ch :: rcsRest).length ≤ 2 ^ 64 := hbufOr.resolve_left (by simp)
      refine Entails.trans ?_
        (findIdx_loop_wp_proto block bufPtr theirEkPtr dqEk (rc :: rest) (ch :: rcsRest) theirEk ab hab0_bnd
          (rc :: rest) (ch :: rcsRest) (.cons hhd_key htl_match) 0 bufPtr _ emp (by simp) (by simpa using h104) hcurBnd
          (findIdxFrom_zero _ _) (by sep_cancel))
      refine Entails.trans (by sep_cancel :
        _ ⊢ ProtoChainSliceOwn block bufPtr .full (ch :: rcsRest) ∗ emp ∗
          PublicKeyAt theirEkPtr dqEk theirEk ∗
          (ptsTo (ab 0) .full b1b0 ∗ ptsTo (ab 0 + 16#64) .full b1a0 ∗ ptsToUninit (ab 0 + 32#64) 160)) ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hf_ab32))
  refine abiCallOk_conseq_ctx (spec := ProofLib.Arm64.V4.V4CallSpec.toAbiSpec (aapcs64CallConv 3 2 0 0 false) (304 + 80) v4Spec)
    (Nat.le_refl _) ?_ ?_ hOk
  · intro rb
    simp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec, mkV4GprSpec, findReceiverChainIndexProtoSpec,
      ProofLib.Arm64.V4.readCallConvArgs, aapcs64CallConv, ProofLib.Arm64.V4.aapcs64GprLocs,
      ProofLib.Arm64.V4.aapcs64VecLocs, ProofLib.Arm64.V4.mkArm64CallConv,
      ProofLib.Arm64.V4.Arm64Loc.readMachineRegs, ProofLib.Arm64.V4.Arm64Loc.x0,
      ProofLib.Arm64.V4.Arm64Loc.x1, ProofLib.Arm64.V4.Arm64Loc.x2,
      ProofLib.Arm64.V4.Bridges.matchGprList,
      List.map, List.take, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    refine Entails.trans (sepConj_mono_left _ hro_ctx) ?_
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hmatch, h104, hbuf⟩ => ?_
    exact pure_sepConj_intro_left ⟨by change [rb.x0, rb.x1, rb.x2] = _; simp [hx0, hx1, hx2], hmatch, h104, hbuf⟩ (by sep_perm)
  · intro _ rb'
    simp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec, mkV4GprSpec, findReceiverChainIndexProtoSpec, FindIdxRetRegs,
      ProofLib.Arm64.V4.readCallConvArgs, ProofLib.Arm64.V4.readCallConvRets,
      aapcs64CallConv, ProofLib.Arm64.V4.aapcs64GprLocs,
      ProofLib.Arm64.V4.aapcs64VecLocs, ProofLib.Arm64.V4.mkArm64CallConv,
      ProofLib.Arm64.V4.Arm64Loc.readMachineRegs, ProofLib.Arm64.V4.Arm64Loc.x0,
      ProofLib.Arm64.V4.Arm64Loc.x1, ProofLib.Arm64.V4.Arm64Loc.x2,
      ProofLib.Arm64.V4.Bridges.matchGprList,
      List.map, List.take, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    refine AtomSep.pure_sepConj_elim_left fun hres => pure_sepConj_intro_left ?_ Entails.rfl
    cases h : rcs.findIdx? (fun c => c.senderRatchetKey == theirEk) with
    | none => rw [h] at hres; rcases hres with ⟨u, hu⟩; simp at hu; exact hu.1
    | some idx => rw [h] at hres; simp at hres; exact hres

end FindIdxProto

/-! ## 4. Zero-Jump `RatchetState::consume_message_key` Over Arbitrary `rcChs` -/

attribute [local simp]
  hmacSha256Spec_frameX16 hmacSha256Spec_frameX30
  findReceiverChainIndexProtoSpec_frameX16 findReceiverChainIndexProtoSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

private theorem req_32_le_max : 32 ≤ MAX_MALLOC_REQ := by decide

/-- Zero-jump (`counter = ck.index`, `ck.index ≠ 0xffffffff`, `findReceiverChainIndex = some ci`)
spec for `RatchetState::consume_message_key` preserving `senderRatchetKeyPrivate` on all chains. -/
@[expose] def consumeMkZeroJumpProtoSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqAddr : Dfrac)
    (rs : RatchetState) (rcChs : List ProtoChainData) (theirEk : PublicKey)
    (ck : ChainKey) (msgType : MessageType) (addrStr : List (BitVec 8))
    (ci : Nat) (ch0 : ProtoChainData)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = rsPtr ∧ rb.x1 = theirEkPtr ∧ rb.x2 = ckPtr ∧
      rb.x3.truncate 32 = ck.index ∧ rb.x4.truncate 8 = messageTypeByte msgType ∧
      rb.x5 = addrStrPtr ∧ rb.x6 = BitVec.ofNat 64 addrStr.length ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      addrStr.length < 2 ^ 63 ∧ addrStrPtr.toNat + addrStr.length ≤ 2 ^ 64 ∧
      rs.maxForwardJumps < 2 ^ 64 ∧
      ck.index ≠ BitVec.allOnes 32 ∧
      RecvChainsMatchKeys rs.receiverChains rcChs ∧
      rs.findReceiverChainIndex theirEk = some ci ∧
      rcChs[ci]? = some ch0 ∧
      2 * mallocPhysCost 32 ≤ physAvail ∧ 2 * mallocSlotsCost 32 ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x58 ∗
    RatchetStateOwnProto block rsPtr .full rs rcChs ∗
    PublicKeyAt theirEkPtr dqEk theirEk ∗
    ChainKeyAt ckPtr .full ck ∗
    ptsTo addrStrPtr dqAddr addrStr ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ConsumeMessageKeyResultOwn block sretPtr .full (.ok (.seed (ck.messageKeys F))) ∗
    RatchetStateOwnProto block rsPtr .full rs
      (rcChs.set ci { ch0 with chainKey := some (.ofChainKey (step1 F ck)) }) ∗
    PublicKeyAt theirEkPtr dqEk theirEk ∗
    ptsToUninit ckPtr 36 ∗
    ptsTo addrStrPtr dqAddr addrStr ∗
    heap (physAvail - 2 * mallocPhysCost 32) (slotsAvail - 2 * mallocSlotsCost 32)

#derive_abi_frames consumeMkZeroJumpProtoSpec

private theorem vecProtoChain_payload_split_proto (block : BitVec 64 → Nat → SepProp)
    (rcBuf : BitVec 64) (rcCap : Nat) (rcChs : List ProtoChainData)
    (hrcLe : rcChs.length ≤ rcCap) :
    (if rcCap = 0 then emp
      else ProtoChainSliceOwn block rcBuf .full rcChs ∗
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * rcChs.length)) (104 * (rcCap - rcChs.length)) ∗
        block rcBuf (104 * rcCap)) =
    (ProtoChainSliceOwn block rcBuf .full rcChs ∗
      if rcCap = 0 then emp
      else ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * rcChs.length)) (104 * (rcCap - rcChs.length)) ∗
        block rcBuf (104 * rcCap)) := by
  by_cases hc0 : rcCap = 0
  · subst hc0; have hnil : rcChs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; simp [ProtoChainSliceOwn]
  · simp [hc0]

private structure ConsumeEnv (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] where
  m : MallocngIface onExit pl
  F : ShaCompress
  rb0 : MachineRegs
  sretPtr : BitVec 64
  ckPtr : BitVec 64
  ck : ChainKey
  pa : Nat
  sa : Nat
  stackRem : Nat
  hpl : ProtocolPlacementCore pl
  hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  hm : ctx ⊢ m.Ctx
  hhmac : ∀ paH saH outPtr keyPtr dataPtr dqKey dqData key data,
    AbiCallOk onExit (pl.atomAddr hmacSha256Atom.id) ctx
      (hmacSha256Spec F (m.Heap paH saH) outPtr keyPtr dataPtr dqKey dqData key data)
  hsp_bound : 480 ≤ rb0.sp.toNat
  hsp_al : (rb0.sp - 480#64).toNat % 16 = 0
  hst_hmac : 5120 ≤ stackRem
  hst_alloc : m.mallocStackNeed ≤ stackRem
  hpa2 : 2 * mallocPhysCost 32 ≤ pa
  hsa2 : 2 * mallocSlotsCost 32 ≤ sa
  hsret_al : sretPtr.toNat % 8 = 0
  hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64
  hckBnd : ckPtr.toNat + 36 ≤ 2 ^ 64

local macro "sym_forget" "(" p:term "," n:term "," hl:term ")" : tactic => `(tactic|
  refine reaches_forget_ptsTo $p $n (by sep_frame; exact Entails.rfl) $hl ?_)

local macro "sym_alloc_32" "(" m:term "," hpl:term "," hrt:term "," hm:term ","
    pa:term "," sa:term "," hp:term "," hs:term ","
    hsIn:ident "," hsOut:ident "," outBuf:ident "," hNe:ident "," hBd:ident ")" : tactic => `(tactic| (
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := $pa) (sa := $sa) (n := 32) (by decide) req_32_le_max $hp $hs
  sym_call (rust_alloc_in_runtime_ctx $m $pa $sa ($hpl).runtime $hrt $hm)
  have $hsOut := simdCsEq_after_call ‹CalleeSavedPreserved _ _› $hsIn
  sym_branch hbr_oom
  · simp only [beq_iff_eq] at hbr_oom
    simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
    exact reaches_contradict_false (by sep_cancel)
  let $outBuf := (‹MachineRegs›).x0
  rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 from rfl]
  refine reaches_strip_alloc_pure (o := $outBuf) (n := 32)
    (by sep_frame; exact Entails.rfl) fun $hNe _ $hBd => ?_))

private theorem hmac1_side {spF ckPtr : BitVec 64} {key : List (BitVec 8)} {b : BitVec 8}
    (hf : spF.toNat + 384 ≤ 2 ^ 64) (hck : ckPtr.toNat + 36 ≤ 2 ^ 64) (h32 : key.length = 32) :
    (spF + 256#64).toNat + 32 ≤ 2 ^ 64 ∧ ckPtr.toNat + key.length ≤ 2 ^ 64 ∧
    key.length < 2 ^ 60 ∧ (spF + 160#64).toNat + ([b] : List (BitVec 8)).length ≤ 2 ^ 64 ∧
    ([b] : List (BitVec 8)).length < 2 ^ 59 :=
  ⟨by bv_omega, by omega, by omega, by simp; bv_omega, by simp⟩

private abbrev ConsumeStackRest (spF sretPtr : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsToUninit spF 88 ∗ ptsToU64 (spF + 88#64) .full sretPtr ∗
  ptsToUninit (spF + 96#64) 64 ∗ ptsToUninit (spF + 192#64) 64 ∗
  ptsToUninit (spF + 256#64) 32 ∗ ptsToUninit (spF + 288#64) 96 ∗ ConsumeSavedRegs spF rb0

private abbrev ConsumePost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ConsumeEnv onExit pl ctx)
    (rsPost ekOwn R : SepProp) : BitVec 64 → SepProp := fun pc' =>
  ⌜pc' = E.rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved E.rb0 rb'⌝ ∗
    regsOwn rb' ∗ StackBelow E.rb0.sp (480 + E.stackRem) ∗
    (ConsumeMessageKeyResultOwn E.m.Block E.sretPtr .full (.ok (.seed (E.ck.messageKeys E.F))) ∗
      rsPost ∗ ekOwn ∗ ptsToUninit E.ckPtr 36 ∗
      E.m.Heap (E.pa - 2 * mallocPhysCost 32) (E.sa - 2 * mallocSlotsCost 32) ∗ R)

private theorem pack_rs_proto {block : BitVec 64 → Nat → SepProp} {rsPtr : BitVec 64}
    {rs : RatchetState} {rcChs : List ProtoChainData} {pad : List (BitVec 8)}
    (h176 : rsPtr.toNat + 176 ≤ 2 ^ 64) (hpad : pad.length = 4) :
    (VecProtoChainOwn block rsPtr .full rcChs ∗ OptSenderChainAt (rsPtr + 0x18#64) .full rs.senderChain ∗
      ptsTo (rsPtr + 0x80#64) .full (keyToBytes32 rs.rootKey) ∗
      ptsToU64 (rsPtr + 0xa0#64) .full (BitVec.ofNat 64 rs.maxForwardJumps) ∗
      ptsToU32 (rsPtr + 0xa8#64) .full rs.previousCounter ∗ ptsTo (rsPtr + 0xac#64) .full pad) ⊢
    RatchetStateOwnProto block rsPtr .full rs rcChs := by
  unfold RatchetStateOwnProto
  refine Entails.trans ?_ (sepExists_intro _ pad)
  exact pure_sepConj_intro_left ⟨h176, hpad⟩ Entails.rfl

private theorem pack_sret_seed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (sretPtr retBuf : BitVec 64) (ck : ChainKey)
    (pad4 tail52 : List (BitVec 8))
    (hal : sretPtr.toNat % 8 = 0) (hbnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hp4 : pad4.length = 4) (ht52 : tail52.length = 52)
    (hseed : (hmacWith F (keyToBytes32 ck.key) [0x01#8]).length = 32)
    (hne : retBuf ≠ 0#64) (hrb : retBuf.toNat + 32 ≤ 2 ^ 64) :
    (ptsToU32 sretPtr .full 1#32 ∗ ptsTo (sretPtr + 4#64) .full pad4 ∗
      ptsTo (sretPtr + 8#64) .full (leBytes64 32#64 ++ leBytes64 retBuf) ∗
      ptsToU64 (sretPtr + 24#64) .full 32#64 ∗ ptsToU32 (sretPtr + 32#64) .full ck.index ∗
      ptsTo (sretPtr + 36#64) .full tail52 ∗
      ptsTo retBuf .full (hmacWith F (keyToBytes32 ck.key) [0x01#8]) ∗ m.Block retBuf 32) ⊢
    ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed (ck.messageKeys F))) := by
  have hv := pack_vec32_full m (sretPtr + 8#64) retBuf
    (hmacWith F (keyToBytes32 ck.key) [0x01#8]) (by bv_omega) hseed hne hrb
  bv_add_at(hv)
  dsimp only [ConsumeMessageKeyResultOwn, MessageKeyGenValOwn, ChainKey.messageKeys, chainHmac, messageKeySeed]
  refine Entails.trans ?_ (sepExists_intro _ pad4); refine Entails.trans ?_ (sepExists_intro _ tail52)
  rw [pure_eq_emp ⟨hal, hbnd, hp4, ht52⟩, emp_sepConj]; sep_rw [hv]; sep_frame

private theorem pack_optCk_step1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (elemPtr newCkBuf : BitVec 64) (ck : ChainKey)
    (padCk : List (BitVec 8)) (h104 : elemPtr.toNat + 104 ≤ 2 ^ 64) (hpad : padCk.length = 4)
    (hbs : (hmacWith F (keyToBytes32 ck.key) [0x02#8]).length = 32)
    (hne : newCkBuf ≠ 0#64) (hbnd : newCkBuf.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo (elemPtr + 72#64) .full (leBytes64 32#64 ++ leBytes64 newCkBuf) ∗
      ptsToU64 (elemPtr + 88#64) .full 32#64 ∗
      ptsToU32 (elemPtr + 96#64) .full (step1 F ck).index ∗ ptsTo (elemPtr + 100#64) .full padCk ∗
      ptsTo newCkBuf .full (hmacWith F (keyToBytes32 ck.key) [0x02#8]) ∗ m.Block newCkBuf 32) ⊢
    OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full (some (.ofChainKey (step1 F ck))) := by
  have hk : keyToBytes32 (step1 F ck).key = hmacWith F (keyToBytes32 ck.key) [0x02#8] :=
    keyToBytes32_bytesToKey32_of_len32 hbs
  have hv := pack_vec32_full m (elemPtr + 72#64) newCkBuf (keyToBytes32 (step1 F ck).key)
    (by bv_omega) (by simp [keyToBytes32]) hne hbnd
  rw [hk] at hv; bv_add_at(hv)
  dsimp only [OptProtoChainKeyOwn, ProtoChainKeyData.ofChainKey]
  refine Entails.trans ?_ (sepExists_intro _ padCk)
  rw [pure_eq_emp ⟨by bv_omega, hpad⟩, emp_sepConj, hk]
  bv_add; sep_rw [hv]; sep_frame

private theorem consume_post_5d4_proto {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ConsumeEnv onExit pl ctx)
    (r5d4 : MachineRegs) (rsOwn ekOwn R : SepProp)
    (hsp : r5d4.sp = E.rb0.sp - 480#64) (hfp : r5d4.x29 = (E.rb0.sp - 480#64) + 384#64)
    (hx0 : r5d4.x0 = (E.rb0.sp - 480#64) + 256#64) (hx1 : r5d4.x1 = E.ckPtr)
    (hx2 : r5d4.x2 = BitVec.ofNat 64 (keyToBytes32 E.ck.key).length)
    (hx3 : r5d4.x3 = (E.rb0.sp - 480#64) + 160#64) (hx4 : r5d4.x4 = 1#64)
    (hx19 : r5d4.x19 = 1#64) (hx21 : r5d4.x21 = E.ckPtr)
    (hx27 : r5d4.x27 = (E.rb0.sp - 480#64) + 256#64) (hsimd : SimdCsEq E.rb0 r5d4) :
    let spF := E.rb0.sp - 480#64
    Reaches onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x5d4#64)
      (ctx ∗ regsOwn r5d4 ∗ StackBelow spF E.stackRem ∗ ptsToUninit E.sretPtr 0x58 ∗
        ConsumeStackRest spF E.sretPtr E.rb0 ∗
        ptsTo (spF + 160#64) .full [0x01#8] ∗ ptsToUninit (spF + 161#64) 31 ∗
        rsOwn ∗ ekOwn ∗ ptsTo E.ckPtr .full (keyToBytes32 E.ck.key) ∗
        ptsToU32 (E.ckPtr + 32#64) .full E.ck.index ∗
        E.m.Heap (E.pa - mallocPhysCost 32) (E.sa - mallocSlotsCost 32) ∗ R)
      (ConsumePost E rsOwn ekOwn R) := by
  rcases E with ⟨m, F, rb0, sretPtr, ckPtr, ck, pa, sa, stackRem, hpl, hcode, hrt, hm, hhmac,
    hsp_bound, hsp_al, hstack_hmac, hstack_alloc, hpa2, hsa2, hsret_al, hsret_bnd, hckBnd⟩
  intro spF
  have hsp_lt := rb0.sp.isLt
  have hf_bnd : spF.toNat + 384 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hkey32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  obtain ⟨hh2_p1, hh2_p2, hh2_p3, hh2_p4, hh2_p5⟩ := hmac1_side (b := 0x01#8) hf_bnd hckBnd hkey32
  have hven5d4 := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x5d4
  have hven5dc := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x5dc
  have hven5e8 := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x5e8
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hr5d4 : r5d4 = { r5d4 with
      sp := spF, x29 := spF + 384#64, x0 := spF + 256#64, x1 := ckPtr,
      x2 := BitVec.ofNat 64 (keyToBytes32 ck.key).length,
      x3 := spF + 160#64, x4 := 1#64, x19 := 1#64, x21 := ckPtr, x27 := spF + 256#64 } := by
    cases r5d4; dsimp only at *; rw [hsp, hfp, hx0, hx1, hx2, hx3, hx4, hx19, hx21, hx27]
  rw [hr5d4]; dsimp only [ConsumeStackRest, ConsumePost]
  sym_call (hhmac (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)
    (spF + 256#64) ckPtr (spF + 160#64) Dfrac.full Dfrac.full (keyToBytes32 ck.key) [0x01#8])
  next_simd hs6, hsimd
  sym_steps to 0x5dc; sym_call hshim
  next_simd hs7, hs6
  sym_steps to 0x5e8
  sym_alloc_32(m, hpl, hrt, hm, (pa - mallocPhysCost 32), (sa - mallocSlotsCost 32),
    (by rw [Nat.two_mul] at hpa2; omega), (by rw [Nat.two_mul] at hsa2; omega),
    hs7, hs8, retSeedBuf, hretNe, hretBnd)
  have hseed32 := hmacWith_length F (keyToBytes32 ck.key) [0x01#8]
  rw [ptsToUninit_split3 (p := sretPtr) (a := 4) (b := 4) (c := 80) (by decide),
      ptsToUninit_split4 (p := sretPtr + 8#64) (a := 16) (b := 8) (c := 4) (d := 52) (by decide)]
  bv_add
  refine reaches_mat_uninit (sretPtr + 4#64) 4 (by sep_frame; exact Entails.rfl) fun pad4 hpad4 => ?_
  refine reaches_mat_uninit (sretPtr + 36#64) 52 (by sep_frame; exact Entails.rfl) fun tail52 htail52 => ?_
  sym_steps to 0x7b0
  rw [leBytes128_pair_of_len32 hseed32,
      Nat.sub_sub pa, ← Nat.two_mul (mallocPhysCost 32),
      Nat.sub_sub sa, ← Nat.two_mul (mallocSlotsCost 32),
      show BitVec.truncate 32 1#64 = 1#32 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 from rfl]
  sym_forget(ckPtr, 32, hkey32)
  sym_forget(ckPtr + 32#64, 4, (by simp))
  refine reaches_merge_uninit ckPtr 32 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_forget(spF + 88#64, 8, (by simp))
  sym_forget(spF + 160#64, 1, (by simp))
  sym_forget(spF + 256#64, 32, hseed32)
  sep_rw [Entails.of_eq (merge_post_stack_384 spF),
    pack_sret_seed m F sretPtr retSeedBuf ck pad4 tail52 hsret_al hsret_bnd hpad4 htail52 hseed32 hretNe hretBnd]
  sym_bind_regs rbE
  exact Reaches.mono_pre (by sep_frame)
    (consume_epilogue_7b0 rb0 rbE stackRem
      (ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed (ck.messageKeys F))) ∗
        rsOwn ∗ ekOwn ∗ ptsToUninit ckPtr 36 ∗
        m.Heap (pa - 2 * mallocPhysCost 32) (sa - 2 * mallocSlotsCost 32) ∗ R)
      hcode hsp_bound hsp_al rfl (simdCsEq_v8_15 hs8))

private theorem consume_mid_50c_proto {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ConsumeEnv onExit pl ctx)
    (r50c : MachineRegs) (rsPtr theirEkPtr : BitVec 64) (dqEk : Dfrac)
    (rs : RatchetState) (rcChs : List ProtoChainData) (theirEk : PublicKey)
    (ci : Nat) (ch0 : ProtoChainData) (R : SepProp)
    (hfindIdx : ∀ bufPtr, AbiCallOk onExit (pl.atomAddr findRecvChainIdxAtom.id) ctx
      (findReceiverChainIndexProtoSpec E.m.Block bufPtr theirEkPtr dqEk rs.receiverChains rcChs theirEk))
    (hst_free : E.m.freeStackNeed ≤ E.stackRem) (hst_find : 384 ≤ E.stackRem)
    (hne_all : E.ck.index ≠ BitVec.allOnes 32)
    (hmatchKeys : RecvChainsMatchKeys rs.receiverChains rcChs)
    (hci_opt : rs.findReceiverChainIndex theirEk = some ci) (hch0 : rcChs[ci]? = some ch0)
    (hsp : r50c.sp = E.rb0.sp - 480#64) (hfp : r50c.x29 = (E.rb0.sp - 480#64) + 384#64)
    (hx21 : r50c.x21 = E.ckPtr) (hx23 : r50c.x23 = rsPtr) (hx26 : r50c.x26 = theirEkPtr)
    (hx27 : r50c.x27 = (E.rb0.sp - 480#64) + 256#64)
    (hw28 : r50c.x28.truncate 32 = E.ck.index) (hsimd : SimdCsEq E.rb0 r50c) :
    let spF := E.rb0.sp - 480#64
    Reaches onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x50c#64)
      (ctx ∗ regsOwn r50c ∗ StackBelow spF E.stackRem ∗ ptsToUninit E.sretPtr 0x58 ∗
        ConsumeStackRest spF E.sretPtr E.rb0 ∗ ptsToUninit (spF + 160#64) 32 ∗
        RatchetStateOwnProto E.m.Block rsPtr .full rs rcChs ∗
        PublicKeyAt theirEkPtr dqEk theirEk ∗
        ptsTo E.ckPtr .full (keyToBytes32 E.ck.key) ∗
        ptsToU32 (E.ckPtr + 32#64) .full E.ck.index ∗ E.m.Heap E.pa E.sa ∗ R)
      (ConsumePost E
        (RatchetStateOwnProto E.m.Block rsPtr .full rs
          (rcChs.set ci { ch0 with chainKey := some (.ofChainKey (step1 E.F E.ck)) }))
        (PublicKeyAt theirEkPtr dqEk theirEk) R) := by
  rcases E with ⟨m, F, rb0, sretPtr, ckPtr, ck, physAvail, slotsAvail, stackRem, hpl, hcode, hrt, hm, hhmac,
    hsp_bound, hsp_al, hst_hmac, hst_alloc, hpa2, hsa2, hsret_al, hsret_bnd, hckBnd⟩
  intro spF
  dsimp only [ConsumeStackRest, ConsumePost]
  have hsp_lt := rb0.sp.isLt
  have hf_bnd : spF.toNat + 384 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfp_sub : (spF + 384#64) - 128#64 = spF + 256#64 := by bv_omega
  have hkey32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  have hven528 := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x528
  have hven54c := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x54c
  have hven55c := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x55c
  have hven568 := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x568
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hsp160 : ptsToUninit (spF + 160#64) 32 =
      (ptsToUninit (spF + 160#64) 1 ∗ ptsToUninit (spF + 161#64) 31) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      ptsToUninit_add (addr := spF + 160#64) (m := 1) (n := 31) (by decide)
  sep_rw [Entails.of_eq hsp160]
  have hr50c : r50c = { r50c with
      sp := spF, x29 := spF + 384#64, x21 := ckPtr, x23 := rsPtr,
      x26 := theirEkPtr, x27 := spF + 256#64 } := by
    cases r50c; dsimp only at *; rw [hsp, hfp, hx21, hx23, hx26, hx27]
  rw [hr50c]; sym_steps to 0x528
  rw [hfp_sub,
      show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)) = 0x02#8 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) =
        BitVec.ofNat 64 (keyToBytes32 ck.key).length by rw [hkey32]; rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
  obtain ⟨hh1_p1, hh1_p2, hh1_p3, hh1_p4, hh1_p5⟩ := hmac1_side (b := 0x02#8) hf_bnd hckBnd hkey32
  sym_call (hhmac physAvail slotsAvail (spF + 256#64) ckPtr (spF + 160#64) Dfrac.full Dfrac.full
    (keyToBytes32 ck.key) [0x02#8])
  next_simd hs1, hsimd
  sym_forget(spF + 160#64, 1, (by simp))
  sep_rw [Entails.of_eq hsp160.symm]
  sym_steps to 0x530; sym_branch hovf
  · exfalso; rw [hw28] at hovf; simp only [beq_iff_eq] at hovf
    exact hne_all (by change ck.index = 0xffffffff#32; bv_omega)
  conv => enter [3]; conv in RatchetStateOwnProto _ _ _ _ _ => unfold RatchetStateOwnProto VecProtoChainOwn
  sym_open_inv as ⟨padRs2, rcCap, rcBuf, hrs176_2, hpadRs2, hrs24, hrcLe, hrc63, hrc104_63, hrcNz, hrcAl, hrcBnd⟩
  simp only [↓reduceIte]
  sep_rw [Entails.of_eq (vecProtoChain_payload_split_proto m.Block rcBuf rcCap rcChs hrcLe),
    Entails.of_eq (ptsPair (rsPtr + 8#64) rcBuf (BitVec.ofNat 64 rcChs.length))]
  have hbs2_32 : (hmacWith F (keyToBytes32 ck.key) [0x02#8]).length = 32 :=
    hmacWith_length F (keyToBytes32 ck.key) [0x02#8]
  sym_steps to 0x54c; rw [leBytes128_pair_of_len32 hbs2_32]
  have hf_p1 : 104 * rcChs.length < 2 ^ 63 := by omega
  have hf_p2 : rcChs.length = 0 ∨ rcBuf.toNat + 104 * rcChs.length ≤ 2 ^ 64 := by
    by_cases h0 : rcCap = 0 <;> [left; right] <;> omega
  sym_call (hfindIdx rcBuf)
  next_simd hs2, hs1
  sym_open_inv as ⟨hret_find⟩
  have hfind_eq : rs.receiverChains.findIdx? (fun c => c.senderRatchetKey == theirEk) =
      rs.findReceiverChainIndex theirEk := rfl
  rw [hfind_eq, hci_opt] at hret_find; obtain ⟨hx0_1, hx1_ci⟩ := hret_find
  have hci_lt : ci < rcChs.length := by
    have := findIdx_lt_length hci_opt; have := hmatchKeys.length_eq; omega
  have hrcCap_ne0 : ¬ rcCap = 0 := by omega
  simp only [hrcCap_ne0, ↓reduceIte]
  sym_steps to 0x554; sym_branch hne1; · exfalso; rw [hx0_1] at hne1; simp at hne1
  sym_steps to 0x55c; sym_call hshim
  next_simd hs3, hs2
  sym_steps to 0x568
  sym_alloc_32(m, hpl, hrt, hm, physAvail, slotsAvail, (by rw [Nat.two_mul] at hpa2; omega),
    (by rw [Nat.two_mul] at hsa2; omega), hs3, hs4, newCkBuf, hnewCkNe, hnewCkBnd)
  sym_steps to 0x580; sym_branch hhs_ci
  · exfalso; rw [hx1_ci] at hhs_ci
    have hlen_lt : rcChs.length < 2 ^ 63 := by omega
    simp only [decide_eq_true_eq] at hhs_ci; bv_omega
  rw [leBytes128_pair_of_len32 hbs2_32]
  sep_rw [Entails.of_eq (protoChainSliceOwn_split m.Block Dfrac.full rcChs rcBuf ci ch0 hch0)]
  dsimp only [ProtoChainOwn]; sym_open_inv as ⟨helem104⟩
  set elemPtr := rcBuf + BitVec.ofNat 64 (104 * ci)
  change elemPtr.toNat + 104 ≤ 2 ^ 64 at helem104
  have helemAl : elemPtr.toNat % 8 = 0 := by
    have hci104 : 104 * ci < 2 ^ 63 := by omega
    clear * - hrcAl hci104; dsimp only [elemPtr]; bv_omega
  sym_steps to 0x590; sym_bind_regs r590
  have hx19_590 : r590.x19 = elemPtr := by
    dsimp only [r590, elemPtr]; rw [hx1_ci]; congr 1
    exact mul_104_bv (n := ci) (by omega)
  have hw20_590 : r590.x20.truncate 32 = (step1 F ck).index := by
    dsimp only [r590, step1]; rw [hw28]; simp
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (drop_old_opt_ck_590 m rb0 r590 spF elemPtr ch0.chainKey
      (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32) stackRem
      hpl hcode hrt hm hsp_al hst_free helemAl helem104
      rfl rfl hx19_590 (simdCsEq_v8_15 hs4)) ?_
  sym_open_inv as ⟨r5a8, h5_sp, h5_fp, h5_19, h5_20, h5_21, h5_22, h5_27, hs5⟩
  have hw20_5 : r5a8.x20.truncate 32 = (step1 F ck).index := by rw [h5_20]; exact hw20_590
  sym_forget(spF + 160#64, 32, hbs2_32)
  sym_forget(spF + 256#64, 32, hbs2_32)
  sep_rw [Entails.of_eq hsp160]
  rw [ptsToUninit_split4 (p := elemPtr + 72#64) (a := 16) (b := 8) (c := 4) (d := 4) (by decide)]
  bv_add
  refine reaches_mat_uninit (elemPtr + 100#64) 4 (by sep_frame; exact Entails.rfl) fun padCk hpadCk => ?_
  have hr5 : r5a8 = { r5a8 with
      sp := spF, x29 := spF + 384#64, x19 := elemPtr,
      x21 := ckPtr, x22 := newCkBuf, x27 := spF + 256#64 } := by
    cases r5a8; dsimp only at *; rw [h5_sp, h5_fp, h5_19, h5_21, h5_22, h5_27]
  rw [hr5]; sym_steps to 0x5d4
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 from rfl, hw20_5]
  sep_rw [pack_optCk_step1 m F elemPtr newCkBuf ck padCk helem104 hpadCk hbs2_32 hnewCkNe hnewCkBnd]
  set chUpd : ProtoChainData := { ch0 with chainKey := some (.ofChainKey (step1 F ck)) }
  have hpack_elem : (RustVecU8Own m.Block elemPtr .full ch0.senderRatchetKey ∗
      RustVecU8Own m.Block (elemPtr + 24#64) .full ch0.senderRatchetKeyPrivate ∗
      VecProtoMessageKeyOwn m.Block (elemPtr + 48#64) .full ch0.messageKeys ∗
      OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full (some (.ofChainKey (step1 F ck)))) ⊢
      ProtoChainOwn m.Block elemPtr .full chUpd :=
    pure_sepConj_intro_left helem104 Entails.rfl
  have hpack_vc := pack_vecChain (block := m.Block) (hdrPtr := rsPtr) (buf := rcBuf)
    (cap := rcCap) (chs := rcChs.set ci chUpd) hrs24 (by rw [List.length_set]; exact hrcLe)
    hrc63 hrc104_63 hrcNz hrcAl hrcBnd
  rw [List.length_set] at hpack_vc; simp only [hrcCap_ne0, ↓reduceIte] at hpack_vc
  sep_rw [hpack_elem,
    Entails.of_eq (protoChainSliceOwn_set m.Block Dfrac.full rcChs rcBuf ci chUpd hci_lt),
    Entails.of_eq (ptsPair (rsPtr + 8#64) rcBuf (BitVec.ofNat 64 rcChs.length)).symm,
    hpack_vc, pack_rs_proto (block := m.Block) (rs := rs) hrs176_2 hpadRs2]
  rw [hfp_sub,
      show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 0x01#8 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
  sym_bind_regs r5d4
  have hpost := consume_post_5d4_proto
    ⟨m, F, rb0, sretPtr, ckPtr, ck, physAvail, slotsAvail, stackRem, hpl, hcode, hrt, hm, hhmac,
      hsp_bound, hsp_al, hst_hmac, hst_alloc, hpa2, hsa2, hsret_al, hsret_bnd, hckBnd⟩
    r5d4 (RatchetStateOwnProto m.Block rsPtr .full rs (rcChs.set ci chUpd))
    (PublicKeyAt theirEkPtr dqEk theirEk) R
    rfl rfl rfl rfl (by dsimp only [r5d4]; rw [hkey32]) rfl rfl rfl rfl rfl hs5
  exact Reaches.mono_pre (by dsimp only [ConsumeStackRest, ptsToU64]; sep_perm)
    (Reaches.mono_post (fun _ => sepConj_mono_right _ (AtomSep.sepExists_mono fun _ => by sep_perm)) hpost)

private theorem pack_saved_regs (spF : BitVec 64) (rb0 : MachineRegs) :
    (ptsTo (spF + 0x180#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (spF + 0x190#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
      ptsTo (spF + 0x1a0#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
      ptsTo (spF + 0x1b0#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
      ptsTo (spF + 0x1c0#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
      ptsTo (spF + 0x1d0#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
    ConsumeSavedRegs spF rb0 := Entails.rfl

/-- Zero-jump (`counter = ck.index`) contract for `RatchetState::consume_message_key` preserving
arbitrary `senderRatchetKeyPrivate` on all receiver chains. -/
theorem consume_message_key_zero_jump_proto_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqAddr : Dfrac)
    (rs : RatchetState) (rcChs : List ProtoChainData) (theirEk : PublicKey)
    (ck : ChainKey) (msgType : MessageType) (addrStr : List (BitVec 8))
    (ci : Nat) (ch0 : ProtoChainData)
    (physAvail slotsAvail stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsha : ∀ pa sa stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hstack : 480 + max 5120 (max m.mallocStackNeed m.freeStackNeed) ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) ctx
      (consumeMkZeroJumpProtoSpec F m.Heap m.Block sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
        dqEk dqAddr rs rcChs theirEk ck msgType addrStr ci ch0 physAvail slotsAvail stackNeed) := by
  dsimp only [ratchetConsumeMessageKeySym]; rw [hpl.sym_05]
  let stackRem := max 5120 (max m.mallocStackNeed m.freeStackNeed)
  refine AbiCallOk.conseq
    (spec := consumeMkZeroJumpProtoSpec F m.Heap m.Block sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
      dqEk dqAddr rs rcChs theirEk ck msgType addrStr ci ch0 physAvail slotsAvail (480 + stackRem))
    hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  have hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hmemcpy := fun dq srcBs => memcpy_in_rt (onExit := onExit) dq srcBs hpl hrt
  have hhmac := fun paH saH outPtr keyPtr dataPtr dqK dqD key data =>
    hmac_sha256_atom_ok F (m.Heap paH saH) outPtr keyPtr dataPtr dqK dqD key data
      hcrypto hpl.no_veneers (hsha paH saH) hmemcpy hmemset
  have hfindIdx := fun bufPtr =>
    find_receiver_chain_index_proto_ok m.Block bufPtr theirEkPtr dqEk rs.receiverChains rcChs
      theirEk hpl hcore hfind hro hlog hbb hlog_align hlog_bnd
  have hst_hmac : 5120 ≤ stackRem := Nat.le_max_left _ _
  have hst_alloc : m.mallocStackNeed ≤ stackRem :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hst_free : m.freeStackNeed ≤ stackRem :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hst_find : 384 ≤ stackRem := by omega
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0_al
  dsimp only [consumeMkZeroJumpProtoSpec]
  refine reaches_pure_4th fun ⟨hx8, hx0, hx1, hx2, hw3, hw4, hx5, hx6,
    hsret_al, hsret_bnd, _haddr63, _haddrBnd, hmaxJumps, hne_all, hmatchKeys, hci_opt, hch0,
    hpa2, hsa2⟩ => ?_
  have hr0 : rb0 = { rb0 with
      x8 := sretPtr, x0 := rsPtr, x1 := theirEkPtr, x2 := ckPtr,
      x5 := addrStrPtr, x6 := BitVec.ofNat 64 addrStr.length } := by
    cases rb0; dsimp only at *; rw [hx8, hx0, hx1, hx2, hx5, hx6]
  conv => enter [3]; conv in ChainKeyAt _ _ _ => unfold ChainKeyAt
  sym_open_inv as ⟨hckBnd⟩
  sym_stack_alloc 480
  have hsp_bound : 480 ≤ rb0.sp.toNat := ‹480 ≤ rb0.sp.toNat›
  have hsp_lt := rb0.sp.isLt; simp only [Nat.add_sub_cancel_left]
  conv in regsOwn rb0 => rw [hr0]
  sym_steps to 0x004
  set spF := rb0.sp - 480#64
  have hsp_tn : spF.toNat = rb0.sp.toNat - 480 := by dsimp only [spF]; bv_omega
  have hf_bnd : spF.toNat + 480 ≤ 2 ^ 64 := by omega
  have hsp_al : spF.toNat % 16 = 0 := by omega
  sep_rw [Entails.of_eq (split_entry_frame_480 spF)]
  sym_steps to 0x048; rw [hw3]
  sep_rw [pack_saved_regs spF rb0]
  sym_branch hhs_ctr; swap
  · exfalso; simp only [decide_eq_false_iff_not] at hhs_ctr; exact hhs_ctr (by bv_omega)
  conv => enter [3]; conv in RatchetStateOwnProto _ _ _ _ _ => unfold RatchetStateOwnProto
  sym_open_inv as ⟨padRs, hrs176, hpadRs⟩
  sym_steps to 0x18c
  sep_rw [pack_rs_proto (block := m.Block) (rs := rs) hrs176 hpadRs]
  sym_branch hhs_jmp; swap
  · exfalso; simp only [decide_eq_false_iff_not, BitVec.le_def, ofNat64_toNat hmaxJumps] at hhs_jmp
    exact hhs_jmp (by simp)
  sym_forget(spF + 128#64, 16, (by simp))
  sym_forget(spF + 148#64, 4, (by simp))
  sym_forget(spF + 152#64, 8, (by simp))
  sep_rw [Entails.of_eq (split_288_stack spF)]
  sym_bind_regs r288
  have hw20_288 : r288.x20.truncate 32 = ck.index := by dsimp only [r288]; simp
  have hw28_288 : r288.x28.truncate 32 = ck.index := by dsimp only [r288]; simp
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (reach_344_from_288 rb0 r288 spF ckPtr hcode hlog rfl rfl rfl (simdCsEq_refl rb0)) ?_
  sym_open_inv as ⟨r344, h3_sp, h3_fp, h3_21, h3_22, h3_23, h3_26, h3_27, h3_20, h3_28, hs344⟩
  have hx27_3 : r344.x27 = spF + 256#64 := by rw [h3_27]; dsimp only [r288]; bv_omega
  have hw20_3 : r344.x20.truncate 32 = ck.index := by rw [h3_20]; exact hw20_288
  have hw28_3 : r344.x28.truncate 32 = ck.index := by rw [h3_28]; exact hw28_288
  have hr3 : r344 = { r344 with
      sp := spF, x29 := spF + 384#64, x21 := ckPtr,
      x22 := sretPtr, x23 := rsPtr, x26 := theirEkPtr, x27 := spF + 256#64 } := by
    cases r344; dsimp only at *; rw [h3_sp, h3_fp, h3_21, h3_22, h3_23, h3_26, hx27_3]
  rw [hr3]; sym_steps to 0x34c
  sym_branch hhs_eq; swap; · exfalso; rw [hw28_3, hw20_3] at hhs_eq; simp at hhs_eq
  sym_forget(spF + 124#64, 4, (by simp))
  sep_rw [Entails.of_eq (merge_96_to_160 spF)]
  sym_bind_regs r50c
  have hmid := consume_mid_50c_proto
    ⟨m, F, rb0, sretPtr, ckPtr, ck, physAvail, slotsAvail, stackRem, hpl, hcode, hrt, hm, hhmac,
      hsp_bound, hsp_al, hst_hmac, hst_alloc, hpa2, hsa2, hsret_al, hsret_bnd, hckBnd⟩
    r50c rsPtr theirEkPtr dqEk rs rcChs theirEk ci ch0 (ptsTo addrStrPtr dqAddr addrStr)
    hfindIdx hst_free hst_find hne_all hmatchKeys hci_opt hch0
    rfl rfl rfl rfl rfl rfl hw28_3 (simdCsEq_v8_15 hs344)
  exact Reaches.mono_pre (by dsimp only [ConsumeStackRest, ptsToU64]; sep_perm)
    (Reaches.mono_post (fun _ => sepConj_mono_right _ (AtomSep.sepExists_mono fun _ => by sep_perm)) hmid)

/-! ## 5. `TripleRatchet::apply_to_session_state` Over Arbitrary `rcChs` (ProofLib V5) -/

/-- `TripleRatchet::apply_to_session_state` spec for `tr.ratchet.senderChain = some sc` and
arbitrary `rcChs : List ProtoChainData`, moving `rcChs` untouched into `sd.receiverChains`. -/
@[expose] def trApplyToSessionStateProtoSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rcChs : List ProtoChainData)
    (sd : ProtoSessionData) (sc : SenderChain)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = trPtr ∧ rb.x1 = statePtr ∧
      tr.ratchet.senderChain = some sc ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    TripleRatchetOwnProto block trPtr .full tr rcChs ∗
    SessionStructureOwn block statePtr .full sd ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      ptsToUninit trPtr 264 ∗
      SessionStructureOwn block statePtr .full { applyTrProto tr sd with receiverChains := rcChs } ∗
      heap pa sa

#derive_abi_frames trApplyToSessionStateProtoSpec

section ApplyProto

open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open GeneratedLean.VDec.ProtoV5TripleApplyDecomp (
  protoTripleApply_cc protoTripleApply_ccTable
  protoTripleApply_hints protoTripleApply_l2 protoTripleApply_lowerSoundWith
)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5

attribute [local irreducible]
  RustVecU8Own VecProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn IdentityKeyAt

private def TrSessionFrame (block : BitVec 64 → Nat → SepProp) (statePtr : BitVec 64)
    (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block statePtr .full sd.localIdentityPublic ∗
  RustVecU8Own block (statePtr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (statePtr + 0x60#64) .full sd.aliceBaseKey ∗
  OptPendingPreKeyOwn block (statePtr + 0xf8#64) .full sd.pendingPreKey ∗
  OptPendingKyberOwn block (statePtr + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (statePtr + 0x148#64) .full sd.sessionVersion ∗
  ptsToU32 (statePtr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (statePtr + 0x154#64) .full sd.localRegistrationId

private def TrRestFrameProto (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (trPtr statePtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8)))
    (rcChs : List ProtoChainData) (sd : ProtoSessionData) : SepProp :=
  ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes ∗
  VecProtoChainOwn block trPtr .full rcChs ∗
  RustVecU8Own block (trPtr + 0xb0#64) .full tr.pqrState ∗ ptsToUninit (trPtr + 0xc8#64) 64 ∗
  TrSessionFrame block statePtr sd ∗
  VecProtoChainOwn block (statePtr + 0x48#64) .full sd.receiverChains ∗
  RustVecU8Own block (statePtr + 0x78#64) .full sd.pqRatchetState

private def TrMidFrameProto (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ab0 trPtr statePtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8)))
    (rcChs : List ProtoChainData) (sd : ProtoSessionData) : SepProp :=
  TrRestFrameProto pl block trPtr statePtr tr rcChs sd ∗ ptsToUninit ab0 128 ∗
  ptsToUninit (trPtr + 0x18#64) 152 ∗
  RustVecU8Own block (statePtr + 0x30#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
  ptsToU32 (statePtr + 0x14c#64) .full tr.ratchet.previousCounter

private def TrB3FrameProto (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ab0 trPtr statePtr newRkBuf oldRkBuf : BitVec 64) (oldRkCap : Nat)
    (tr : TripleRatchet (List (BitVec 8))) (rcChs : List ProtoChainData)
    (sd : ProtoSessionData) (scBs : List (BitVec 8)) : SepProp :=
  TrRestFrameProto pl block trPtr statePtr tr rcChs sd ∗
  ptsTo ab0 .full scBs ∗ ptsToUninit (ab0 + 104#64) 24 ∗
  ptsTo (trPtr + 0x18#64) .full scBs ∗ ptsToUninit (trPtr + 0x80#64) 48 ∗
  ptsToU64 (statePtr + 0x30#64) .full (BitVec.ofNat 64 oldRkCap) ∗
  ptsToU64 (statePtr + 0x38#64) .full oldRkBuf ∗
  ptsToU64 (statePtr + 0x40#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
  ptsTo newRkBuf .full (keyToBytes32 tr.ratchet.rootKey) ∗ block newRkBuf 32 ∗
  OptProtoChainOwn block (statePtr + 0x90#64) .full sd.senderChain ∗
  ptsToU32 (statePtr + 0x14c#64) .full sd.previousCounter

private def ScWords (statePtr w21 w22 w23 w24 w25 : BitVec 64) (w28 : BitVec 32)
    (ckPad : List (BitVec 8)) : SepProp :=
  ptsToU64 (statePtr + 0x90#64) .full w21 ∗ ptsToU64 (statePtr + 0x98#64) .full w22 ∗
  ptsToU64 (statePtr + 0xa0#64) .full w21 ∗ ptsToU64 (statePtr + 0xa8#64) .full w23 ∗
  ptsToU64 (statePtr + 0xb0#64) .full w24 ∗ ptsToU64 (statePtr + 0xb8#64) .full w23 ∗
  ptsToU64 (statePtr + 0xc0#64) .full 0#64 ∗ ptsToU64 (statePtr + 0xc8#64) .full 8#64 ∗
  ptsToU64 (statePtr + 0xd0#64) .full 0#64 ∗ ptsToU64 (statePtr + 0xd8#64) .full 32#64 ∗
  ptsToU64 (statePtr + 0xe0#64) .full w25 ∗ ptsToU64 (statePtr + 0xe8#64) .full 32#64 ∗
  ptsToU32 (statePtr + 0xf0#64) .full w28 ∗ ptsTo (statePtr + 0xf4#64) .full ckPad

private theorem ofNat64_ne_zero {n : Nat} (h64 : n < 2 ^ 64) (hne : n ≠ 0) :
    (BitVec.ofNat 64 n == 0#64) = false :=
  Bool.eq_false_iff.mpr fun hz => hne ((ofNat64_eq_zero_iff h64).mp hz)

private theorem vecBuf_clear (ptr : BitVec 64) (cap : Nat) (v : List (BitVec 8))
    (hle : v.length ≤ cap) (hbd : ptr.toNat + cap ≤ 2 ^ 64) :
    (ptsTo ptr .full v ∗ ptsToUninit (ptr + BitVec.ofNat 64 v.length) (cap - v.length)) ⊢
      |==> ptsToUninit ptr cap :=
  Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full ptr v))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono (by
      rw [← ptsToUninit_add (by omega), Nat.add_sub_of_le hle]; exact Entails.rfl)))

private theorem forget_hdr24 (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 := by
  unfold ptsToU64
  have hcat : (ptsTo p .full (leBytes64 w0) ∗ ptsTo (p + 8#64) .full (leBytes64 w1) ∗
      ptsTo (p + 16#64) .full (leBytes64 w2)) =
      ptsTo p .full (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2) := by
    rw [List.append_assoc, ptsTo_append (by simp), leBytes64_length,
        ptsTo_append (by simp), leBytes64_length]
    bv_add
  rw [hcat]; exact ptsTo_to_uninit (by simp)

private theorem forget_ck32 (p w0 w1 w2 : BitVec 64) (w3 : BitVec 32)
    (pad : List (BitVec 8)) (hpad : pad.length = 4) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsToU32 (p + 24#64) .full w3 ∗ ptsTo (p + 28#64) .full pad) ⊢ |==> ptsToUninit p 32 := by
  unfold ptsToU64 ptsToU32
  have hcat : (ptsTo p .full (leBytes64 w0) ∗ ptsTo (p + 8#64) .full (leBytes64 w1) ∗
      ptsTo (p + 16#64) .full (leBytes64 w2) ∗ ptsTo (p + 24#64) .full (leBytes32 w3) ∗
      ptsTo (p + 28#64) .full pad) =
      ptsTo p .full (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes32 w3 ++ pad)))) := by
    repeat rw [ptsTo_append (by simp [hpad])]
    simp only [leBytes64_length, leBytes32_length, BitVec.add_assoc, BitVec.reduceAdd]
  rw [hcat]; exact ptsTo_to_uninit (by simp [hpad])

private theorem pack_rk32 {block : BitVec 64 → Nat → SepProp} {statePtr newRkBuf : BitVec 64}
    (rk : List (BitVec 8)) (hrk32 : rk.length = 32)
    (hrk24 : (statePtr + 0x30#64).toNat + 24 ≤ 2 ^ 64) (hne : newRkBuf ≠ 0#64) (hbd : newRkBuf.toNat + 32 ≤ 2 ^ 64) :
    (ptsToU64 (statePtr + 0x30#64) .full 32#64 ∗ ptsToU64 (statePtr + 0x38#64) .full newRkBuf ∗
      ptsToU64 (statePtr + 0x40#64) .full 32#64 ∗ ptsTo newRkBuf .full rk ∗ block newRkBuf 32) ⊢
      RustVecU8Own block (statePtr + 0x30#64) .full rk := by
  have h := pack_rustVecU8_exact (block := block) (hdrPtr := statePtr + 0x30#64) (buf := newRkBuf) (v := rk)
    hrk24 (by omega) (by omega) hne (by omega)
  rw [hrk32] at h; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h

private theorem pack_some_sc {block : BitVec 64 → Nat → SepProp}
    {statePtr pubBuf privBuf ckBuf : BitVec 64} {sc : SenderChain} {ckPad : List (BitVec 8)}
    (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64) (hckPad : ckPad.length = 4)
    (hpubNe : pubBuf ≠ 0#64) (hpubBd : pubBuf.toNat + 33 ≤ 2 ^ 64)
    (hprivNe : privBuf ≠ 0#64) (hprivBd : privBuf.toNat + 32 ≤ 2 ^ 64)
    (hckNe : ckBuf ≠ 0#64) (hckBd : ckBuf.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo pubBuf .full sc.ratchetKey.publicKey.serialize ∗ block pubBuf 33 ∗
      ptsTo privBuf .full sc.ratchetKey.privateKey.bytes.toList ∗ block privBuf 32 ∗
      ptsTo ckBuf .full (keyToBytes32 sc.chainKey.key) ∗ block ckBuf 32 ∗
      ScWords statePtr 33#64 pubBuf 32#64 privBuf ckBuf sc.chainKey.index ckPad) ⊢
      OptProtoChainOwn block (statePtr + 0x90#64) .full (some (.ofSenderChain sc)) := by
  have hpubLen : sc.ratchetKey.publicKey.serialize.length = 33 := by
    simp [PublicKey.serialize, sc.ratchetKey.publicKey.bytes.toList_length]
  have hprivLen := sc.ratchetKey.privateKey.bytes.toList_length
  have hckLen : (keyToBytes32 sc.chainKey.key).length = 32 := by simp [keyToBytes32]
  have hp1 := pack_rustVecU8_exact (block := block) (hdrPtr := statePtr + 0x90#64) (buf := pubBuf)
    (v := sc.ratchetKey.publicKey.serialize) (by bv_omega) (by omega) (by omega) hpubNe (by omega)
  have hp2 := pack_rustVecU8_exact (block := block) (hdrPtr := statePtr + 0xa8#64) (buf := privBuf)
    (v := sc.ratchetKey.privateKey.bytes.toList) (by bv_omega) (by omega) (by omega) hprivNe (by omega)
  have hp3 := pack_rustVecU8_exact (block := block) (hdrPtr := statePtr + 0xd8#64) (buf := ckBuf)
    (v := keyToBytes32 sc.chainKey.key) (by bv_omega) (by omega) (by omega) hckNe (by omega)
  have hmk : (ptsToU64 (statePtr + 0xc0#64) .full 0#64 ∗ ptsToU64 (statePtr + 0xc8#64) .full 8#64 ∗
      ptsToU64 (statePtr + 0xd0#64) .full 0#64) ⊢ VecProtoMessageKeyOwn block (statePtr + 0xc0#64) .full [] := by
    dsimp only [VecProtoMessageKeyOwn]
    refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 8#64)
    refine pure_sepConj_intro_left ⟨by bv_omega, by decide, by decide, by decide, by decide, by decide, by decide⟩ ?_
    simp only [↓reduceIte, List.length_nil, BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
  unfold OptProtoChainOwn ProtoChainOwn OptProtoChainKeyOwn ScWords
  dsimp only [ProtoChainData.ofSenderChain, ProtoChainKeyData.ofChainKey]
  rw [hpubLen] at hp1; rw [hprivLen] at hp2; rw [hckLen] at hp3
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp1 hp2 hp3 hmk ⊢
  refine pure_sepConj_intro_left (by bv_omega) ?_; sep_rw [hp1, hp2, hmk, hp3]
  have hck : (RustVecU8Own block (statePtr + 0xd8#64) .full (keyToBytes32 sc.chainKey.key) ∗
      ptsToU32 (statePtr + 0xf0#64) .full sc.chainKey.index ∗ ptsTo (statePtr + 0xf4#64) .full ckPad) ⊢
      ∃ₛ pad, ⌜(statePtr + 0xd8#64).toNat + 32 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
        RustVecU8Own block (statePtr + 0xd8#64) .full (keyToBytes32 sc.chainKey.key) ∗
        ptsToU32 (statePtr + 0xf0#64) .full sc.chainKey.index ∗ ptsTo (statePtr + 0xf4#64) .full pad := by
    refine Entails.trans ?_ (sepExists_intro _ ckPad)
    exact pure_sepConj_intro_left ⟨by bv_omega, hckPad⟩ Entails.rfl
  sep_rw [hck]; sep_cancel

private theorem vecChain_open (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (chs : List ProtoChainData) :
    VecProtoChainOwn block p .full chs ⊢
      ∃ₛ cap : Nat, ∃ₛ buf : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ chs.length ≤ cap ∧ cap < 2 ^ 63 ∧ 104 * cap < 2 ^ 63 ∧
          buf ≠ 0#64 ∧ buf.toNat % 8 = 0 ∧ buf.toNat + 104 * cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full buf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
        (if cap = 0 then emp else ProtoChainSliceOwn block buf .full chs ∗
          ptsToUninit (buf + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) ∗
          block buf (104 * cap)) := by
  unfold VecProtoChainOwn; simp only [↓reduceIte]; exact Entails.rfl

private theorem split_someScBytes {p : BitVec 64} (sc : SenderChain) (hp : p.toNat + 104 ≤ 2 ^ 64) :
    ptsTo p .full (someScBytes sc) =
      (ptsToU32 p .full 1#32 ∗ PublicKeyAt (p + 4#64) .full sc.ratchetKey.publicKey ∗
        PrivateKeyAt (p + 36#64) .full sc.ratchetKey.privateKey ∗
        ptsTo (p + 68#64) .full (keyToBytes32 sc.chainKey.key) ∗
        ptsToU32 (p + 100#64) .full sc.chainKey.index) := by
  have hp1 : (p + 4#64).toNat + 64 ≤ 2 ^ 64 := by bv_omega
  have hp2 : (p + 68#64).toNat + 36 ≤ 2 ^ 64 := by bv_omega
  have hp3 : (p + 4#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hp4 : (p + 36#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  rw [← optSenderChain_some_eq sc hp]
  dsimp only [OptSenderChainAt, LibsignalBinary.Proofs.Protocol.DefsLayout.KeyPairAt,
    ChainKeyAt, PublicKeyAt, PrivateKeyAt]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc,
    pure_eq_emp hp, pure_eq_emp hp1, pure_eq_emp hp2, pure_eq_emp hp3, pure_eq_emp hp4, emp_sepConj]

private theorem split_ptsTo_104 {p : BitVec 64} {bs : List (BitVec 8)} (h104 : bs.length = 104) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE bs 64)) ∗
       ptsTo (p + 80#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
       ptsToU64 (p + 96#64) .full (word64OfBytesLE bs 96)) := by
  unfold ptsToU64
  have step16 : ∀ (q : BitVec 64) (k : Nat), k + 16 ≤ 104 →
      ptsTo q .full (bs.drop k) =
        (ptsTo q .full ((bs.drop k).take 16) ∗ ptsTo (q + 16#64) .full (bs.drop (k + 16))) := by
    intro q k hk; conv_lhs => rw [← List.take_append_drop 16 (bs.drop k)]
    rw [ptsTo_append (by simp [h104]; omega), List.length_take_of_le (by simp [h104]; omega),
        List.drop_drop]
  repeat rw [leBytes128_word128OfBytesLE (by omega)]
  rw [leBytes64_word64OfBytesLE (by omega)]
  conv_lhs => rw [← List.drop_zero (l := bs)]
  rw [step16 p 0 (by decide), step16 _ 16 (by decide), step16 _ 32 (by decide),
      step16 _ 48 (by decide), step16 _ 64 (by decide), step16 _ 80 (by decide)]
  simp only [List.drop_zero, BitVec.add_assoc, BitVec.reduceAdd,
    show (bs.drop 96).take 8 = bs.drop 96 by rw [List.take_of_length_le (by simp [h104])]]

private theorem join_ptsTo_104 (p : BitVec 64) {bs : List (BitVec 8)} (h104 : bs.length = 104) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗ ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
     ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗ ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
     ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE bs 64)) ∗ ptsTo (p + 80#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
     ptsToU64 (p + 96#64) .full (word64OfBytesLE bs 96)) ⊢ ptsTo p .full bs :=
  Entails.of_eq (split_ptsTo_104 h104).symm

private theorem ab0_mod16_of_layout {ab : AllocaId → BitVec 64}
    (h : FrameChunksAbLayout protoTripleApply_hints.frameSize protoTripleApply_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  rcases h with ⟨sp0, hsp0, rfl⟩; change (sp0 + BitVec.ofInt 64 (-224)).toNat % 16 = 0; bv_omega
private theorem cst16_off3b0_bytes_eq : cst16_off3b0Atom.bytes = leBytes64 0#64 ++ leBytes64 32#64 := by decide +kernel
private theorem enc_dec_w128 {bs : List (BitVec 8)} (h : bs.length = 16) :
    Val.encodeLE .w128 (Val.decodeLE .w128 (List.take 16 (List.drop 0 bs))) = bs := by
  rw [List.drop_zero, List.take_of_length_le (by omega), Val.encodeLE_decodeLE .w128 h]
private theorem val_enc64 (w : BitVec 64) : Val.encodeLE .w64 (.int .w64 w) = leBytes64 w := by simp [Val.encodeLE, leBytes64, BitVec.extractLsb']
private theorem val_enc32 (w : BitVec 32) : Val.encodeLE .w32 (.int .w32 w) = leBytes32 w := by simp [Val.encodeLE, leBytes32, BitVec.extractLsb']
private theorem val_enc128 (w : BitVec 128) : Val.encodeLE .w128 (.v128 w) = leBytes128 w := by simp [Val.encodeLE, leBytes128, BitVec.extractLsb']

private theorem forget_u64_tail (p w : BitVec 64) (tail : List (BitVec 8)) (n : Nat)
    (hlen : tail.length = n) (hn : 8 + n ≤ 2 ^ 64) :
    (ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full tail) ⊢ |==> ptsToUninit p (8 + n) := by
  rw [show (ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full tail) = ptsTo p .full (leBytes64 w ++ tail) by
    unfold ptsToU64; simpa [leBytes64_length] using
      (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w) (bs2 := tail) (by simp [hlen]; omega)).symm]
  exact (show (leBytes64 w ++ tail).length = 8 + n by simp [hlen]) ▸ ptsTo_uninit_of_full p _

private theorem forget_ptsTo_merge {p q : BitVec 64} {bs : List (BitVec 8)} {m n : Nat}
    (hlen : bs.length = m) (hq : q = p + BitVec.ofNat 64 m) (hmn : m + n ≤ 2 ^ 64) :
    (ptsTo p .full bs ∗ ptsToUninit q n) ⊢ |==> ptsToUninit p (m + n) :=
  Entails.trans (sepConj_mono_left _ (hlen ▸ ptsTo_uninit_of_full p bs))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono (Entails.of_eq (uninit_join_eq hq hmn))))

private theorem forget_hdr24_merge_l {p : BitVec 64} (w0 w1 w2 : BitVec 64) :
    (ptsToUninit p 24 ∗ ptsToU64 (p + 24#64) .full w0 ∗ ptsToU64 (p + 32#64) .full w1 ∗
      ptsToU64 (p + 40#64) .full w2) ⊢ |==> ptsToUninit p 48 := by
  have hf := forget_hdr24 (p + 24#64) w0 w1 w2; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf
  refine Entails.trans (by sep_rw [hf]; sep_cancel : _ ⊢ |==> (ptsToUninit p 24 ∗ ptsToUninit (p + 24#64) 24))
    (bupd_mono (Entails.of_eq (uninit_join_eq (p := p) (m := 24) (n := 24) rfl (by decide))))

private theorem forget_sc_hdr24_ab {p : BitVec 64} {bs : List (BitVec 8)} (h104 : bs.length = 104) (w0 w1 w2 : BitVec 64) :
    (ptsTo p .full bs ∗ ptsToU64 (p + 104#64) .full w0 ∗ ptsToU64 (p + 112#64) .full w1 ∗
      ptsToU64 (p + 120#64) .full w2) ⊢ |==> ptsToUninit p 128 := by
  have hf2 := forget_hdr24 (p + 104#64) w0 w1 w2; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf2
  refine Entails.trans (by sep_rw [h104 ▸ ptsTo_uninit_of_full p bs, hf2]; sep_cancel : _ ⊢
    |==> (ptsToUninit p 104 ∗ ptsToUninit (p + 104#64) 24))
    (bupd_mono (Entails.of_eq (uninit_join_eq (p := p) (m := 104) (n := 24) rfl (by decide))))

private theorem forget_rk_rs_tail {trPtr : BitVec 64} (rs : RatchetState)
    (pad : List (BitVec 8)) (htr264 : trPtr.toNat + 264 ≤ 2 ^ 64) (hpad4 : pad.length = 4) :
    (ptsTo (trPtr + 0x80#64) .full (keyToBytes32 rs.rootKey) ∗ ptsToU64 (trPtr + 0xa0#64) .full (BitVec.ofNat 64 rs.maxForwardJumps) ∗
      ptsToU32 (trPtr + 0xa8#64) .full rs.previousCounter ∗ ptsTo (trPtr + 0xac#64) .full pad) ⊢ |==> ptsToUninit (trPtr + 0x80#64) 48 := by
  have hf1 : ptsTo (trPtr + 0x80#64) .full (keyToBytes32 rs.rootKey) ⊢ |==> ptsToUninit (trPtr + 0x80#64) 32 :=
    (show (keyToBytes32 rs.rootKey).length = 32 by simp [keyToBytes32]) ▸ ptsTo_uninit_of_full _ _
  refine Entails.trans (by sep_rw [hf1, tr_forget_rs_tail rs pad htr264 hpad4]; sep_cancel : _ ⊢
    |==> (ptsToUninit (trPtr + 0x80#64) 32 ∗ ptsToUninit (trPtr + 0xa0#64) 16))
    (bupd_mono (Entails.of_eq (uninit_join_eq (p := trPtr + 0x80#64) (m := 32) (n := 16) (by bv_omega) (by decide))))

private def trApplySymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"
  | 1 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"
  | 2 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
  | 3 => pl.symAddr "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize"
  | 4 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 5 => pl.atomAddr dropGlueVecMkAtom.id
  | 6 => pl.atomAddr cst16_off3b0AtomId
  | 7 => pl.atomAddr dropGlueVecChainAtom.id
  | 8 => pl.symAddr "memcpy"
  | 9 => pl.symAddr "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serialize"
  | 10 => pl.atomAddr trApplyToSessionStateAtom.id
  | _ => 0#64

section TrExt
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}

private def trApplyStackOf (m : MallocngIface onExit pl) : SymId → Nat
  | 0 => 0 | 1 => m.mallocStackNeed | 2 => m.freeStackNeed | 3 => 32 + m.mallocStackNeed
  | 5 => 48 + m.freeStackNeed | 7 => 96 + m.freeStackNeed | 8 => 0
  | 9 => 32 + m.mallocStackNeed | 10 => trApplyStackNeed m | _ => 0

private def noAllocV4Spec : V4CallSpec SepProp := mkV4GprSpec 1 0 0 (fun _ => emp) (fun _ _ => emp)
private def allocPre (m : MallocngIface onExit pl) (p : Nat × Nat) : List (BitVec 64) → SepProp
  | [req, align] => ⌜1 ≤ req.toNat ∧ req.toNat ≤ MAX_MALLOC_REQ ∧ align.toNat ≤ 16 ∧ align.toNat ≤ req.toNat ∧
      mallocPhysCost req.toNat ≤ p.1 ∧ mallocSlotsCost req.toNat ≤ p.2⌝ ∗ m.Heap p.1 p.2
  | _ => ⌜False⌝
private def allocPost (m : MallocngIface onExit pl) (p : Nat × Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [req, _], [ptr] => ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req.toNat ≤ Arm64.USER_VA_LIMIT ∧
      ptr.toNat + req.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit ptr req.toNat ∗ m.Block ptr req.toNat ∗
      m.Heap (p.1 - mallocPhysCost req.toNat) (p.2 - mallocSlotsCost req.toNat)
  | _, _ => ⌜False⌝
private def allocV4Spec (m : MallocngIface onExit pl) (p : Nat × Nat) : V4CallSpec SepProp := mkV4GprSpec 2 2 1 (allocPre m p) (allocPost m p)
private def deallocPre (m : MallocngIface onExit pl) (p : BitVec 64 × Nat × Nat × Nat) : List (BitVec 64) → SepProp
  | [x0, _, _] => ⌜x0 = p.1 ∧ p.1 ≠ 0#64⌝ ∗ ptsToUninit p.1 p.2.1 ∗ m.Block p.1 p.2.1 ∗ m.Heap p.2.2.1 p.2.2.2 | _ => ⌜False⌝
private def deallocPost (m : MallocngIface onExit pl) (p : BitVec 64 × Nat × Nat × Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [_, _, _], [] => m.Heap p.2.2.1 p.2.2.2 | _, _ => ⌜False⌝
private def deallocV4Spec (m : MallocngIface onExit pl) (p : BitVec 64 × Nat × Nat × Nat) : V4CallSpec SepProp := mkV4GprSpec 3 3 0 (deallocPre m p) (deallocPost m p)
private def pubSerPre (m : MallocngIface onExit pl) (p : BitVec 64 × Dfrac × PublicKey × Nat × Nat) : List (BitVec 64) → SepProp
  | [x0] => ⌜x0 = p.1 ∧ mallocPhysCost 33 ≤ p.2.2.2.1 ∧ mallocSlotsCost 33 ≤ p.2.2.2.2⌝ ∗ PublicKeyAt p.1 p.2.1 p.2.2.1 ∗ m.Heap p.2.2.2.1 p.2.2.2.2 | _ => ⌜False⌝
private def pubSerPost (m : MallocngIface onExit pl) (p : BitVec 64 × Dfrac × PublicKey × Nat × Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [_], [r0, r1] => PublicKeyAt p.1 p.2.1 p.2.2.1 ∗ BoxSliceRegsOwn m.Block r0 r1 p.2.2.1.serialize ∗
      m.Heap (p.2.2.2.1 - mallocPhysCost 33) (p.2.2.2.2 - mallocSlotsCost 33) | _, _ => ⌜False⌝
private def pubSerV4Spec (m : MallocngIface onExit pl) (p : BitVec 64 × Dfrac × PublicKey × Nat × Nat) : V4CallSpec SepProp := mkV4GprSpec 4 1 2 (pubSerPre m p) (pubSerPost m p)
private def dropMkPre (m : MallocngIface onExit pl) (p : BitVec 64 × List ProtoMessageKeyData × Nat × Nat) : List (BitVec 64) → SepProp
  | [x0] => ⌜x0 = p.1⌝ ∗ VecProtoMessageKeyOwn m.Block p.1 .full p.2.1 ∗ m.Heap p.2.2.1 p.2.2.2 | _ => ⌜False⌝
private def dropMkPost (m : MallocngIface onExit pl) (p : BitVec 64 × List ProtoMessageKeyData × Nat × Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [_], [] => ptsToUninit p.1 24 ∗ m.Heap p.2.2.1 p.2.2.2 | _, _ => ⌜False⌝
private def dropMkV4Spec (m : MallocngIface onExit pl) (p : BitVec 64 × List ProtoMessageKeyData × Nat × Nat) : V4CallSpec SepProp := mkV4GprSpec 6 1 0 (dropMkPre m p) (dropMkPost m p)
private def dropChainPre (m : MallocngIface onExit pl) (p : BitVec 64 × List ProtoChainData × Nat × Nat) : List (BitVec 64) → SepProp
  | [x0] => ⌜x0 = p.1⌝ ∗ VecProtoChainOwn m.Block p.1 .full p.2.1 ∗ m.Heap p.2.2.1 p.2.2.2 | _ => ⌜False⌝
private def dropChainPost (m : MallocngIface onExit pl) (p : BitVec 64 × List ProtoChainData × Nat × Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [_], [] => ptsToUninit p.1 24 ∗ m.Heap p.2.2.1 p.2.2.2 | _, _ => ⌜False⌝
private def dropChainV4Spec (m : MallocngIface onExit pl) (p : BitVec 64 × List ProtoChainData × Nat × Nat) : V4CallSpec SepProp := mkV4GprSpec 6 1 0 (dropChainPre m p) (dropChainPost m p)
private def memcpyPre (p : Dfrac × List (BitVec 8)) : List (BitVec 64) → SepProp
  | [dst, src, len] => ⌜p.2.length = len.toNat ∧ dst.toNat + len.toNat ≤ 2 ^ 64 ∧ src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst len.toNat ∗ ptsTo src p.1 p.2 | _ => ⌜False⌝
private def memcpyPost (p : Dfrac × List (BitVec 8)) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, src, _], [r0] => ptsTo dst .full p.2 ∗ ptsTo src p.1 p.2 ∗ ⌜r0 = dst⌝ | _, _ => ⌜False⌝
private def memcpyV4Spec (p : Dfrac × List (BitVec 8)) : V4CallSpec SepProp := mkV4GprSpec 7 3 1 (memcpyPre p) (memcpyPost p)
private def privSerPre (m : MallocngIface onExit pl) (p : BitVec 64 × BitVec 64 × Dfrac × CryptoGames.LibsignalSession.PrivateKey × Nat × Nat) (sret : BitVec 64) : List (BitVec 64) → SepProp
  | [x0] => ⌜sret = p.1 ∧ x0 = p.2.1 ∧ p.1.toNat + 24 ≤ 2 ^ 64 ∧ mallocPhysCost 32 ≤ p.2.2.2.2.1 ∧ mallocSlotsCost 32 ≤ p.2.2.2.2.2⌝ ∗
      ptsToUninit p.1 24 ∗ PrivateKeyAt p.2.1 p.2.2.1 p.2.2.2.1 ∗ m.Heap p.2.2.2.2.1 p.2.2.2.2.2 | _ => ⌜False⌝
private def privSerPost (m : MallocngIface onExit pl) (p : BitVec 64 × BitVec 64 × Dfrac × CryptoGames.LibsignalSession.PrivateKey × Nat × Nat) (_sret : BitVec 64) : List (BitVec 64) → SepProp
  | [_] => PrivateKeyAt p.2.1 p.2.2.1 p.2.2.2.1 ∗ RustVecU8Own m.Block p.1 .full p.2.2.2.1.bytes.toList ∗
      m.Heap (p.2.2.2.2.1 - mallocPhysCost 32) (p.2.2.2.2.2 - mallocSlotsCost 32) | _ => ⌜False⌝
private def privSerV4Spec (m : MallocngIface onExit pl) (p : BitVec 64 × BitVec 64 × Dfrac × CryptoGames.LibsignalSession.PrivateKey × Nat × Nat) : V4CallSpec SepProp := mkV4SretSpec 8 1 (privSerPre m p) (privSerPost m p)

private def trApplyExt (pl : LinkPlacement) (m : MallocngIface onExit pl) : Arm64EnvCtx :=
  ((((((((Arm64EnvCtx.empty (trApplySymAddr pl) protoTripleApply_ccTable
    |>.withCall 0 1 noAllocV4Spec) |>.withCallFam 1 2 (allocV4Spec m))
    |>.withCallFam 2 3 (deallocV4Spec m)) |>.withCallFam 3 4 (pubSerV4Spec m))
    |>.withCallFam 5 6 (dropMkV4Spec m)) |>.withCallFam 7 6 (dropChainV4Spec m))
    |>.withCallFam 8 7 memcpyV4Spec) |>.withCallFam 9 8 (privSerV4Spec m))

private theorem trApplyExt_noAlloc {m : MallocngIface onExit pl} : (trApplyExt pl m).calls 0 1 noAllocV4Spec := by
  repeat (first | exact Arm64EnvCtx.withCall_self _ _ _ _ | apply Arm64EnvCtx.withCallFam_prev)
private theorem trApplyExt_alloc {m : MallocngIface onExit pl} (pa sa : Nat) : (trApplyExt pl m).calls 1 2 (allocV4Spec m (pa, sa)) := by
  repeat (first | exact Arm64EnvCtx.withCallFam_self _ _ _ _ (pa, sa) | apply Arm64EnvCtx.withCallFam_prev)
private theorem trApplyExt_dealloc {m : MallocngIface onExit pl} (ptr : BitVec 64) (req pa sa : Nat) : (trApplyExt pl m).calls 2 3 (deallocV4Spec m (ptr, req, pa, sa)) := by
  repeat (first | exact Arm64EnvCtx.withCallFam_self _ _ _ _ (ptr, req, pa, sa) | apply Arm64EnvCtx.withCallFam_prev)
private theorem trApplyExt_pubSer {m : MallocngIface onExit pl} (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey) (pa sa : Nat) :
    (trApplyExt pl m).calls 3 4 (pubSerV4Spec m (pkPtr, dqPk, pk, pa, sa)) := by
  repeat (first | exact Arm64EnvCtx.withCallFam_self _ _ _ _ (pkPtr, dqPk, pk, pa, sa) | apply Arm64EnvCtx.withCallFam_prev)
private theorem trApplyExt_dropMk {m : MallocngIface onExit pl} (hdrPtr : BitVec 64) (mks : List ProtoMessageKeyData) (pa sa : Nat) :
    (trApplyExt pl m).calls 5 6 (dropMkV4Spec m (hdrPtr, mks, pa, sa)) := by
  repeat (first | exact Arm64EnvCtx.withCallFam_self _ _ _ _ (hdrPtr, mks, pa, sa) | apply Arm64EnvCtx.withCallFam_prev)
private theorem trApplyExt_dropChain {m : MallocngIface onExit pl} (hdrPtr : BitVec 64) (chs : List ProtoChainData) (pa sa : Nat) :
    (trApplyExt pl m).calls 7 6 (dropChainV4Spec m (hdrPtr, chs, pa, sa)) := by
  repeat (first | exact Arm64EnvCtx.withCallFam_self _ _ _ _ (hdrPtr, chs, pa, sa) | apply Arm64EnvCtx.withCallFam_prev)
private theorem trApplyExt_memcpy {m : MallocngIface onExit pl} (dq : Dfrac) (bs : List (BitVec 8)) : (trApplyExt pl m).calls 8 7 (memcpyV4Spec (dq, bs)) :=
  Arm64EnvCtx.withCallFam_prev <| Arm64EnvCtx.withCallFam_self _ _ _ _ (dq, bs)
private theorem trApplyExt_privSer {m : MallocngIface onExit pl} (sretPtr skPtr : BitVec 64) (dqSk : Dfrac) (sk : CryptoGames.LibsignalSession.PrivateKey) (pa sa : Nat) :
    (trApplyExt pl m).calls 9 8 (privSerV4Spec m (sretPtr, skPtr, dqSk, sk, pa, sa)) :=
  Arm64EnvCtx.withCallFam_self _ _ _ _ (sretPtr, skPtr, dqSk, sk, pa, sa)

private theorem trApplyExt_sound {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    Arm64ExtSound onExit ctx (trApplyExt pl m) (trApplyStackOf m) .sysv := by
  have h0 := arm64ExtSound_empty (onExit := onExit) (ctx := ctx) (flavor := .sysv)
    (trApplySymAddr pl) protoTripleApply_ccTable (trApplyStackOf m)
  have h1 := arm64ExtSound_withCall_abiCallOk_gpr h0 (sym := 0) (ccId := 1) (nArgs := 0) (nRets := 0)
    (abiSpec := rustNoAllocShimSpec) (preFn := fun _ => emp) (postFn := fun _ _ => emp)
    rfl (by dsimp [rustNoAllocShimSpec, trApplyStackOf]; omega) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt)
  have h2 := arm64ExtSound_withCallFam_abiCallOk_gpr h1 (sym := 1) (ccId := 2) (nArgs := 2) (nRets := 1)
    (abiSpec := fun p : Nat × Nat => rdlAllocSpec m.Heap m.Block p.1 p.2 m.mallocStackNeed)
    (preFn := allocPre m) (postFn := allocPost m) rfl (fun _ => by simp only [rdlAllocSpec, trApplyStackOf]; omega)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (fun p => rust_alloc_in_runtime_ctx m p.1 p.2 hpl.runtime hrt hm)
  have h3 := arm64ExtSound_withCallFam_abiCallOk_gpr h2 (sym := 2) (ccId := 3) (nArgs := 3) (nRets := 0)
    (abiSpec := fun p : BitVec 64 × Nat × Nat × Nat => freeBlockNoRefundSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed)
    (preFn := deallocPre m) (postFn := deallocPost m) rfl (fun _ => by simp only [freeBlockNoRefundSpec, trApplyStackOf]; omega)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (fun p => dealloc_no_refund_in_runtime_ctx m p.1 p.2.1 p.2.2.1 p.2.2.2 hpl hrt hm)
  have h4 := arm64ExtSound_withCallFam_abiCallOk_gpr h3 (sym := 3) (ccId := 4) (nArgs := 1) (nRets := 2)
    (abiSpec := fun p : BitVec 64 × Dfrac × PublicKey × Nat × Nat =>
      publicKeySerializeSpec m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (preFn := pubSerPre m) (postFn := pubSerPost m) rfl (fun _ => by simp only [publicKeySerializeSpec, trApplyStackOf]; omega)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (fun p => public_key_serialize_sym_ok m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 hpl rt hcore hrt hm)
  have h5 := arm64ExtSound_withCallFam_abiCallOk_gpr h4 (sym := 5) (ccId := 6) (nArgs := 1) (nRets := 0)
    (abiSpec := fun p : BitVec 64 × List ProtoMessageKeyData × Nat × Nat =>
      dropGlueVecMkSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed)
    (preFn := dropMkPre m) (postFn := dropMkPost m) rfl (fun _ => by simp only [dropGlueVecMkSpec, trApplyStackOf]; omega)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (fun p => drop_glue_vec_message_key_atom_ok m p.1 p.2.1 p.2.2.1 p.2.2.2 hpl hdrop hrt hm)
  have h6 := arm64ExtSound_withCallFam_abiCallOk_gpr h5 (sym := 7) (ccId := 6) (nArgs := 1) (nRets := 0)
    (abiSpec := fun p : BitVec 64 × List ProtoChainData × Nat × Nat =>
      dropGlueVecChainSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed)
    (preFn := dropChainPre m) (postFn := dropChainPost m) rfl (fun _ => by simp only [dropGlueVecChainSpec, trApplyStackOf]; omega)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (fun p => drop_glue_vec_chain_atom_ok m p.1 p.2.1 p.2.2.1 p.2.2.2 hpl hdrop hrt hm)
  have h7 := arm64ExtSound_withCallFam_abiCallOk_gpr h6 (sym := 8) (ccId := 7) (nArgs := 3) (nRets := 1)
    (abiSpec := fun p : Dfrac × List (BitVec 8) => memcpyUninitSpec p.1 p.2) (preFn := memcpyPre) (postFn := memcpyPost)
    rfl (fun _ => by simp only [memcpyUninitSpec, trApplyStackOf]; omega) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => memcpy_in_rt p.1 p.2 hpl hrt)
  exact arm64ExtSound_withCallFam_sret h7 (sym := 9) (ccId := 8) (nArgs := 1)
    (abiSpec := fun p : BitVec 64 × BitVec 64 × Dfrac × CryptoGames.LibsignalSession.PrivateKey × Nat × Nat =>
      privateKeySerializeSpec m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    (preFn := privSerPre m) (postFn := privSerPost m) rfl (fun _ => by simp only [privateKeySerializeSpec, trApplyStackOf]; omega)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (fun p => private_key_serialize_sym_ok m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 hpl rt hcore hrt hm)

private def trApplyProg : MidProg :=
  MidProg.add MidProg.empty 10
    { fn := protoTripleApply_l2, cc := 0, abPred := FrameChunksAbLayout protoTripleApply_hints.frameSize protoTripleApply_hints.chunks }

private theorem trApplyProg_linked {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    Arm64ProgLinked onExit ctx trApplyProg (trApplyExt pl m) (trApplyStackOf m) .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded trApplyToSessionStateAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded trApplyToSessionStateAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers trApplyToSessionStateAtom.id))
  refine (arm64ProgLinked_empty (trApplyExt_sound m hpl rt hcore hdrop hrt hm)).add (sym := 10) (cc := protoTripleApply_cc) rfl ?_
  intro envCtx hSymAddr _hInd hConvs hCallsEnv
  have hExtSym : (trApplyExt pl m).symAddr = trApplySymAddr pl := rfl
  have hExtConvs : (trApplyExt pl m).callConvs = protoTripleApply_ccTable := rfl
  refine protoTripleApply_lowerSoundWith onExit pl ctx envCtx (max (32 + m.mallocStackNeed) (96 + m.freeStackNeed))
    (fun d => trApplyStackOf m d.sym) hcode hven ?_ ?_ ?_
  · intro d hd; simp only [protoTripleApply_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [trApplyStackOf] <;> omega
  · intro desc calleeCc sig spec hmem hcc hsig hcall
    simp only [protoTripleApply_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp only at hcc hsig hcall ⊢; refine ⟨rfl, ?_⟩
      simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hCallsEnv _ _ _ _ _ (hExtConvs ▸ hcc) hsig hcall
  · intro desc hmem; simp only [protoTripleApply_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl; rw [hSymAddr, hExtSym]; simp [trApplySymAddr]

end TrExt

section TrBlocks
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
  {trPtr statePtr : BitVec 64} {tr : TripleRatchet (List (BitVec 8))} {rcChs : List ProtoChainData}
  {sd : ProtoSessionData} {sc : SenderChain}
  {physAvail slotsAvail physNeed slotsNeed : Nat}

private def trApplyV4SpecProto (m : MallocngIface onExit pl) (trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rcChs : List ProtoChainData)
    (sd : ProtoSessionData) (sc : SenderChain)
    (physAvail slotsAvail physNeed slotsNeed : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 0 2 0
    (fun | [a0, a1] => ⌜a0 = trPtr ∧ a1 = statePtr ∧ tr.ratchet.senderChain = some sc ∧
            physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
            TripleRatchetOwnProto m.Block trPtr .full tr rcChs ∗ SessionStructureOwn m.Block statePtr .full sd ∗
            m.Heap physAvail slotsAvail
         | _ => ⌜False⌝)
    (fun _ _ => ∃ₛ pa sa : Nat, ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      ptsToUninit trPtr 264 ∗ SessionStructureOwn m.Block statePtr .full { applyTrProto tr sd with receiverChains := rcChs } ∗ m.Heap pa sa)

private def trApplyPostProto (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (trPtr statePtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8))) (rcChs : List ProtoChainData)
    (sd : ProtoSessionData) (sc : SenderChain)
    (physAvail slotsAvail physNeed slotsNeed : Nat) : List Val → SepProp :=
  fun rets => |==> (midAllocaRes arm64V4Arch.logic protoTripleApply_l2.allocas ab ∗
    (trApplyV4SpecProto m trPtr statePtr tr rcChs sd sc physAvail slotsAvail physNeed slotsNeed).post
      [.int .w64 trPtr, .int .w64 statePtr] rets)

private abbrev trApplyCtxProto (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (trPtr statePtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8))) (rcChs : List ProtoChainData)
    (sd : ProtoSessionData) (sc : SenderChain)
    (physAvail slotsAvail physNeed slotsNeed : Nat) : MidBlockCtx arm64V4Arch .erased where
  prog := trApplyProg; ext := trApplyExt pl m; cfg := { tlsBase := 0#64 }; onExit := fun o _ => onExit o
  fn := protoTripleApply_l2; ab := ab
  post := trApplyPostProto m ab trPtr statePtr tr rcChs sd sc physAvail slotsAvail physNeed slotsNeed

private abbrev trBlkProto (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (trPtr statePtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8))) (rcChs : List ProtoChainData)
    (sd : ProtoSessionData) (sc : SenderChain)
    (physAvail slotsAvail physNeed slotsNeed : Nat) (bid : BlockId) (args : List Val) : SepProp :=
  (trApplyCtxProto m ab trPtr statePtr tr rcChs sd sc physAvail slotsAvail physNeed slotsNeed).wpBlk bid args

private theorem midAllocaRes_trApply (ab : AllocaId → BitVec 64) :
    midAllocaRes AtomSep.IPM.instIpmLogicAtomSep protoTripleApply_l2.allocas ab =
      (⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 128 ∗ emp) := rfl

private theorem apply_bupd_lhs {P Q R : SepProp} [h : AtomSep.IPM.ElimBupd R]
    (hupd : P ⊢ |==> Q) (hk : Q ⊢ R) : P ⊢ R :=
  Entails.trans hupd (Entails.trans (bupd_mono hk) h.elim_bupd)

private theorem elim_bupd_lhs {P R : SepProp} [h : AtomSep.IPM.ElimBupd R]
    (hk : P ⊢ R) : |==> P ⊢ R :=
  Entails.trans (bupd_mono hk) h.elim_bupd

private theorem hb16_proto_ok (hab0_bd : (ab 0).toNat + 128 ≤ 2 ^ 64) (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64)
    (w22 w21 w23 w24 w25 w28 : BitVec 64) (pa sa : Nat) (WandRes : SepProp)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa)
    (hwand : ∀ ckPad : List (BitVec 8), ckPad.length = 4 →
      (WandRes ∗ ScWords statePtr w21 w22 w23 w24 w25 (BitVec.truncate 32 w28) ckPad) ⊢
        OptProtoChainOwn m.Block (statePtr + 0x90#64) .full (tr.ratchet.senderChain.map .ofSenderChain)) :
    |==> (TrMidFrameProto pl m.Block (ab 0) trPtr statePtr tr rcChs sd ∗
      ptsToUninit (statePtr + 0x90#64) 104 ∗ WandRes ∗ m.Heap pa sa) ⊢
    trBlkProto m ab trPtr statePtr tr rcChs sd sc physAvail slotsAvail physNeed slotsNeed 16
      [.int .w64 trPtr, .int .w64 statePtr, .int .w64 w22, .int .w64 w21,
       .int .w64 w23, .int .w64 w24, .int .w64 w25, .int .w64 w28] := by
  prog_enter; refine elim_bupd_lhs ?_; dsimp only [TrMidFrameProto, TrRestFrameProto]
  prog_alloca_split (statePtr + 0x90#64) into [8, 8, 8, 8, 8, 8, 8, 8, 16, 8, 8, 4, 4]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block
  rw [show (progArch arm64V4Arch .erased trApplyProg (trApplyExt pl m) { tlsBase := 0#64 }
      (fun o _ => onExit o)).symAddr (trApplyExt pl m) 6 = pl.atomAddr cst16_off3b0AtomId from rfl, cst16_off3b0_bytes_eq]
  prog_steps_block 64
  rw [enc_dec_w128 (by simp), ← ptsPair (statePtr + 208#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_materialize (statePtr + 244#64); intro ckPad hckPad
  have hsc := hwand ckPad hckPad; dsimp only [ScWords, ptsToU64, ptsToU32] at hsc
  simp only [val_enc64, val_enc32, ptsToU64]
  refine Entails.trans (by sep_rw [hsc]; sep_perm) ?_
  prog_ext_call! (trApplyExt_dropChain (statePtr + 0x48#64) sd.receiverChains pa sa) => _; dsimp only
  ipm enter as [[hUnRc, hHeap], hScNew, hRo, hTrRc, hTrPqr, hTrC8, hSessF, hStPq, hAb0, hTr18, hStRk, hStPctr]
  ipm have exists rcCap, exists rcBuf, [pure hRcP, hTrRc0, hTrRc1, hTrRc2, hTrRcTail] consuming hTrRc by
    vecChain_open m.Block trPtr rcChs
  ipm have exists oldPqCap, exists oldPqBuf, [pure hOldPqP, hOldPq0, hOldPq1, hOldPq2, hOldPqTail] consuming hStPq by
    rustVec_open m.Block (statePtr + 0x78#64) sd.pqRatchetState
  rcases hRcP with ⟨_, hrcLe, hrc63, hrc104, hrcNe, hrcAl, hrcBnd⟩
  rcases hOldPqP with ⟨hpqState24, holdPqLe, holdPq63, holdPqNe, holdPqBnd⟩
  ipm have hTrRc01 consuming [hTrRc0, hTrRc1] by
    Entails.of_eq (ptsPair trPtr (BitVec.ofNat 64 rcCap) rcBuf)
  ipm exit; prog_alloca_split (statePtr + 0x48#64) into [16, 8]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block 32
  have hrc16 : (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf).length = 16 := by simp
  rw [Val.encodeLE_decodeLE .w128 hrc16, val_enc64, ← ptsPair (statePtr + 0x48#64),
      ← ptsPair trPtr]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hpack_rc := pack_vecChain (block := m.Block) (hdrPtr := statePtr + 0x48#64) (buf := rcBuf)
    (cap := rcCap) (chs := rcChs) (by bv_omega) hrcLe hrc63 hrc104 hrcNe hrcAl hrcBnd
  have hf_tr_rc := forget_hdr24 trPtr (BitVec.ofNat 64 rcCap) rcBuf (BitVec.ofNat 64 rcChs.length)
  have hf_pq := forget_hdr24 (statePtr + 0x78#64) (BitVec.ofNat 64 oldPqCap) oldPqBuf
    (BitVec.ofNat 64 sd.pqRatchetState.length)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_rc hf_pq
  let S18 : SepProp := TrSessionFrame m.Block statePtr sd ∗
    RustVecU8Own m.Block (statePtr + 0x30#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
    VecProtoChainOwn m.Block (statePtr + 0x48#64) .full rcChs ∗
    OptProtoChainOwn m.Block (statePtr + 0x90#64) .full (tr.ratchet.senderChain.map .ofSenderChain) ∗
    ptsToU32 (statePtr + 0x14c#64) .full tr.ratchet.previousCounter ∗ m.Heap pa sa
  let U18 : SepProp := ptsToUninit trPtr 24 ∗ ptsToUninit (trPtr + 0x18#64) 152 ∗ ptsToUninit (trPtr + 0xc8#64) 64
  have hb18 : |==> (ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded (leBytes64 0#64 ++ leBytes64 32#64) ∗
        ptsToUninit (ab 0) 128 ∗ U18 ∗ RustVecU8Own m.Block (trPtr + 0xb0#64) .full tr.pqrState ∗
        ptsToUninit (statePtr + 0x78#64) 24 ∗ S18) ⊢
      trBlkProto m ab trPtr statePtr tr rcChs sd sc physAvail slotsAvail physNeed slotsNeed 18
        [.int .w64 trPtr, .int .w64 (statePtr + 0x78#64)] := by
    prog_enter; ipm enter as [mod [hRo, hAb0, hU18, hTrPq, hUnPq, hS18]]
    ipm have exists pqCap, exists pqBuf, [pure hPqP, hPq0, hPq1, hPq2, hPqTail] consuming hTrPq by
      rustVec_open m.Block (trPtr + 0xb0#64) tr.pqrState
    rcases hPqP with ⟨_, hpqLe, hpq63, hpqNe, hpqBnd⟩
    ipm have hPq01 consuming [hPq0, hPq1] by
      Entails.of_eq (ptsPair (trPtr + 0xb0#64) (BitVec.ofNat 64 pqCap) pqBuf)
    ipm exit; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_alloca_split (statePtr + 0x78#64) into [16, 8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block 32
    have hpq16 : (leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqBuf).length = 16 := by simp
    rw [Val.encodeLE_decodeLE .w128 hpq16, val_enc64, ← ptsPair (statePtr + 0x78#64),
        ← ptsPair (trPtr + 0xb0#64)]
    have hpack_pq := pack_rustVecU8 (block := m.Block) (hdrPtr := statePtr + 0x78#64) (buf := pqBuf)
      (cap := pqCap) (v := tr.pqrState) hpqState24 hpqLe hpq63 hpqNe hpqBnd
    have hf_tr_pq := forget_hdr24 (trPtr + 0xb0#64) (BitVec.ofNat 64 pqCap) pqBuf (BitVec.ofNat 64 tr.pqrState.length)
    have hmerge_tr : (U18 ∗ ptsToUninit (trPtr + 0xb0#64) 24) ⊢ ptsToUninit trPtr 264 := by
      dsimp only [U18]
      refine Entails.trans (by sep_perm : _ ⊢ (((ptsToUninit trPtr 24 ∗ ptsToUninit (trPtr + 0x18#64) 152) ∗
        ptsToUninit (trPtr + 0xb0#64) 24) ∗ ptsToUninit (trPtr + 0xc8#64) 64)) (Entails.of_eq ?_)
      rw [uninit_join_eq (p := trPtr) (m := 24) (n := 152) rfl (by decide),
        uninit_join_eq (p := trPtr) (m := 176) (n := 24) rfl (by decide),
        uninit_join_eq (p := trPtr) (m := 200) (n := 64) rfl (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_pq hf_tr_pq ⊢
    dsimp only [trApplyPostProto, trApplyV4SpecProto, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
    rw [midAllocaRes_arm64_eq, show protoTripleApply_l2.allocas = [{ size := 128, align := 16 }] from rfl, allocaRes_singleton]
    sep_rw [hpack_pq]
    refine Entails.trans (by sep_rw [hf_tr_pq]; sep_cancel : _ ⊢
      |==> (ptsToUninit (ab 0) 128 ∗ S18 ∗ (U18 ∗ ptsToUninit (trPtr + 0xb0#64) 24) ∗
        RustVecU8Own m.Block (statePtr + 0x78#64) .full tr.pqrState)) (bupd_mono ?_)
    sep_rw [hmerge_tr]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hab0_bd Entails.rfl))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ pa))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ sa))
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl))
    dsimp only [S18]; unfold SessionStructureOwn TrSessionFrame applyTrProto
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hst344 Entails.rfl))))
    sep_cancel
  by_cases hc0 : oldPqCap = 0
  · subst hc0; prog_branch_true; refine Entails.trans ?_ hb18
    dsimp only [S18, U18]; simp only [↓reduceIte]; sep_rw [hpack_rc, hf_tr_rc, hf_pq]; sep_cancel
  · prog_branch_false by exact ofNat64_ne_zero (by omega) hc0
    prog_enter; prog_steps_block; simp only [hc0, ↓reduceIte]
    refine apply_bupd_lhs (by sep_rw [vecBuf_clear oldPqBuf oldPqCap sd.pqRatchetState holdPqLe holdPqBnd]; exact bupd_intro _) ?_
    prog_ext_call! (trApplyExt_dealloc oldPqBuf oldPqCap pa sa) => _; dsimp only; prog_steps 2
    refine Entails.trans ?_ hb18; dsimp only [S18, U18]; sep_rw [hpack_rc, hf_tr_rc, hf_pq]; sep_cancel

private theorem hb8_proto_ok (hab0_bd : (ab 0).toNat + 128 ≤ 2 ^ 64) (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64)
    (w22 w21 w23 w24 w25 w28 : BitVec 64) (pa sa : Nat) (WandRes : SepProp)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa)
    (hwand : ∀ ckPad : List (BitVec 8), ckPad.length = 4 →
      (WandRes ∗ ScWords statePtr w21 w22 w23 w24 w25 (BitVec.truncate 32 w28) ckPad) ⊢
        OptProtoChainOwn m.Block (statePtr + 0x90#64) .full (tr.ratchet.senderChain.map .ofSenderChain)) :
    |==> (TrMidFrameProto pl m.Block (ab 0) trPtr statePtr tr rcChs sd ∗
      OptProtoChainOwn m.Block (statePtr + 0x90#64) .full sd.senderChain ∗ WandRes ∗ m.Heap pa sa) ⊢
    trBlkProto m ab trPtr statePtr tr rcChs sd sc physAvail slotsAvail physNeed slotsNeed 8
      [.int .w64 trPtr, .int .w64 statePtr, .int .w64 w22, .int .w64 w21,
       .int .w64 w23, .int .w64 w24, .int .w64 w25, .int .w64 w28] := by
  let a8 : List Val := [.int .w64 trPtr, .int .w64 statePtr, .int .w64 w22, .int .w64 w21,
    .int .w64 w23, .int .w64 w24, .int .w64 w25, .int .w64 w28]
  let F8 : SepProp := TrMidFrameProto pl m.Block (ab 0) trPtr statePtr tr rcChs sd ∗ WandRes ∗ m.Heap pa sa
  have h16 : |==> (ptsToUninit (statePtr + 0x90#64) 104 ∗ F8) ⊢
      trBlkProto m ab trPtr statePtr tr rcChs sd sc physAvail slotsAvail physNeed slotsNeed 16 a8 :=
    Entails.trans (bupd_mono (by dsimp only [F8]; sep_perm))
      (hb16_proto_ok hab0_bd hst344 w22 w21 w23 w24 w25 w28 pa sa WandRes hpa hsa hwand)
  prog_enter; ipm enter as [mod [hMid, hOptSc, hW, hHeap]]
  cases hosc : sd.senderChain with
  | none =>
    ipm ctx unfold [OptProtoChainOwn]; ipm have exists tail96, [pure hT96P, hNiche, hTail96] from hyp hOptSc
    rcases hT96P with ⟨_, htail96⟩; ipm exit; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block; prog_branch_true by decide
    refine Entails.trans ?_ h16
    have hf := forget_u64_tail (statePtr + 0x90#64) vecNoneNicheWord tail96 96 htail96 (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf; dsimp only [F8]; sep_rw [hf]; sep_cancel
  | some oldCh =>
    ipm ctx unfold [OptProtoChainOwn, ProtoChainOwn]; ipm have [pure _, hPub, hPriv, hMk, hCk] from hyp hOptSc
    ipm have exists pCap, exists pBuf, [pure hPP, hP0, hP1, hP2, hPTail] consuming hPub by
      rustVec_open m.Block (statePtr + 0x90#64) oldCh.senderRatchetKey
    ipm have exists sCap, exists sBuf, [pure hSP, hS0, hS1, hS2, hSTail] consuming hPriv by
      rustVec_open m.Block (statePtr + 0x90#64 + 24#64) oldCh.senderRatchetKeyPrivate
    rcases hPP with ⟨_, hpLe, hp63, hpNe, hpBd⟩; rcases hSP with ⟨_, hsLe, hs63, hsNe, hsBd⟩
    ipm exit; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block; prog_branch_false by exact ofNat64_add_one_ne_zero hp63
    let F15 : SepProp := ptsToUninit (statePtr + 0x90#64) 48 ∗
      VecProtoMessageKeyOwn m.Block (statePtr + 0xc0#64) .full oldCh.messageKeys ∗ F8
    have hb15 : |==> (ptsToUninit (statePtr + 0xd8#64) 32 ∗ F15) ⊢
        trBlkProto m ab trPtr statePtr tr rcChs sd sc physAvail slotsAvail physNeed slotsNeed 15 a8 := by
      prog_enter; refine elim_bupd_lhs ?_; dsimp only [a8, F15, F8]; prog_steps_block
      prog_ext_call! (trApplyExt_dropMk (statePtr + 0xc0#64) oldCh.messageKeys pa sa) => _; dsimp only; prog_steps 2
      refine Entails.trans ?_ h16
      have hmerge : (ptsToUninit (statePtr + 0x90#64) 48 ∗ ptsToUninit (statePtr + 0xc0#64) 24 ∗
          ptsToUninit (statePtr + 0xd8#64) 32) ⊢ ptsToUninit (statePtr + 0x90#64) 104 := by
        refine Entails.trans (by sep_perm : _ ⊢ ((ptsToUninit (statePtr + 0x90#64) 48 ∗
          ptsToUninit (statePtr + 0xc0#64) 24) ∗ ptsToUninit (statePtr + 0xd8#64) 32)) (Entails.of_eq ?_)
        rw [uninit_join_eq (p := statePtr + 0x90#64) (m := 48) (n := 24) (by bv_omega) (by decide),
          uninit_join_eq (p := statePtr + 0x90#64) (m := 72) (n := 32) (by bv_omega) (by decide)]
      dsimp only [F8]; sep_rw [hmerge]; exact Entails.trans (by sep_cancel) (bupd_intro _)
    have hb13 : |==> (OptProtoChainKeyOwn m.Block (statePtr + 0xd8#64) .full oldCh.chainKey ∗ F15) ⊢
        trBlkProto m ab trPtr statePtr tr rcChs sd sc physAvail slotsAvail physNeed slotsNeed 13 a8 := by
      prog_enter; ipm enter as [mod [hCk', hF15]]
      cases hck : oldCh.chainKey with
      | none =>
        ipm ctx unfold [OptProtoChainKeyOwn]; ipm have exists t24, [pure hT24P, hCkNiche, hT24] from hyp hCk'
        rcases hT24P with ⟨_, ht24⟩; ipm exit; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        prog_steps_block; prog_branch_true by decide
        refine Entails.trans ?_ hb15
        have hf := forget_u64_tail (statePtr + 0xd8#64) vecNoneNicheWord t24 24 ht24 (by decide)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf; sep_rw [hf]; sep_cancel
      | some oldCk =>
        ipm ctx unfold [OptProtoChainKeyOwn]; ipm have exists ckP, [pure hCkPP, hCkVec, hCkIdx, hCkPad] from hyp hCk'
        rcases hCkPP with ⟨_, hckP⟩
        ipm have exists cCap, exists cBuf, [pure hCP, hC0, hC1, hC2, hCTail] consuming hCkVec by
          rustVec_open m.Block (statePtr + 0xd8#64) oldCk.key
        rcases hCP with ⟨_, hcLe, hc63, hcNe, hcBd⟩; ipm exit; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        prog_steps_block
        have hf_ck := forget_ck32 (statePtr + 0xd8#64) (BitVec.ofNat 64 cCap) cBuf (BitVec.ofNat 64 oldCk.key.length) oldCk.index ckP hckP
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf_ck
        by_cases hc0 : cCap = 0
        · subst hc0; prog_branch_true by decide
          refine Entails.trans ?_ hb15; simp only [↓reduceIte]; sep_rw [hf_ck]; sep_cancel
        · prog_branch_false by exact Bool.eq_false_iff.mpr fun hlt => hc0 ((slt_one_eq_true_iff hc63).mp hlt)
          prog_enter; prog_steps_block; simp only [hc0, ↓reduceIte]
          refine apply_bupd_lhs (by sep_rw [vecBuf_clear cBuf cCap oldCk.key hcLe hcBd]; exact bupd_intro _) ?_
          dsimp only [F15, F8]; prog_ext_call! (trApplyExt_dealloc cBuf cCap pa sa) => _; dsimp only; prog_steps 2
          refine Entails.trans ?_ hb15; dsimp only [F15, F8]; sep_rw [hf_ck]; sep_cancel
    have hb11 : |==> (ptsToUninit (statePtr + 0x90#64) 24 ∗ ptsToU64 (statePtr + 0xa8#64) .full (BitVec.ofNat 64 sCap) ∗
        ptsToU64 (statePtr + 0xb0#64) .full sBuf ∗ ptsToU64 (statePtr + 0xb8#64) .full (BitVec.ofNat 64 oldCh.senderRatchetKeyPrivate.length) ∗
        (if sCap = 0 then emp else ptsTo sBuf .full oldCh.senderRatchetKeyPrivate ∗
          ptsToUninit (sBuf + BitVec.ofNat 64 oldCh.senderRatchetKeyPrivate.length) (sCap - oldCh.senderRatchetKeyPrivate.length) ∗
          m.Block sBuf sCap) ∗
        VecProtoMessageKeyOwn m.Block (statePtr + 0xc0#64) .full oldCh.messageKeys ∗
        OptProtoChainKeyOwn m.Block (statePtr + 0xd8#64) .full oldCh.chainKey ∗ F8) ⊢
        trBlkProto m ab trPtr statePtr tr rcChs sd sc physAvail slotsAvail physNeed slotsNeed 11 a8 := by
      prog_enter; refine elim_bupd_lhs ?_; dsimp only [a8, F8]; prog_steps_block
      have hf_s := forget_hdr24_merge_l (p := statePtr + 0x90#64) (BitVec.ofNat 64 sCap) sBuf (BitVec.ofNat 64 oldCh.senderRatchetKeyPrivate.length)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf_s
      by_cases hc0 : sCap = 0
      · subst hc0; prog_branch_true; refine Entails.trans ?_ hb13; dsimp only [F15, F8]; simp only [↓reduceIte]; sep_rw [hf_s]; sep_cancel
      · prog_branch_false by exact ofNat64_ne_zero (by omega) hc0
        prog_enter; prog_steps_block; simp only [hc0, ↓reduceIte]
        refine apply_bupd_lhs (by sep_rw [vecBuf_clear sBuf sCap oldCh.senderRatchetKeyPrivate hsLe hsBd]; exact bupd_intro _) ?_
        prog_ext_call! (trApplyExt_dealloc sBuf sCap pa sa) => _; dsimp only; prog_steps 2
        refine Entails.trans ?_ hb13; dsimp only [F15, F8]; sep_rw [hf_s]; sep_cancel
    prog_enter; prog_steps_block
    have hf_p := forget_hdr24 (statePtr + 0x90#64) (BitVec.ofNat 64 pCap) pBuf (BitVec.ofNat 64 oldCh.senderRatchetKey.length)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf_p
    by_cases hc0 : pCap = 0
    · subst hc0; prog_branch_true; refine Entails.trans ?_ hb11; dsimp only [F8]; simp only [↓reduceIte]; sep_rw [hf_p]; sep_cancel
    · prog_branch_false by exact ofNat64_ne_zero (by omega) hc0
      prog_enter; prog_steps_block; simp only [hc0, ↓reduceIte]
      refine apply_bupd_lhs (by sep_rw [vecBuf_clear pBuf pCap oldCh.senderRatchetKey hpLe hpBd]; exact bupd_intro _) ?_
      prog_ext_call! (trApplyExt_dealloc pBuf pCap pa sa) => _; dsimp only; prog_steps 2
      refine Entails.trans ?_ hb11; dsimp only [F8]; sep_rw [hf_p]; sep_cancel

private theorem tr_apply_some_budget (avail need c32 c33 : Nat)
    (h1 : need ≤ avail) (h2 : 4 * c32 + 2 * c33 ≤ need) :
    ∃ p1 p2 p3 p4 p5 p6 : Nat,
      p1 = avail - c32 ∧ p2 = p1 - c33 ∧ p3 = p2 - c33 ∧ p4 = p3 - c32 ∧ p5 = p4 - c32 ∧ p6 = p5 - c32 ∧
      c33 ≤ p1 ∧ c33 ≤ p2 ∧ c32 ≤ p3 ∧ c32 ≤ p4 ∧ c32 ≤ p5 ∧ avail - need ≤ p6 := by
  refine ⟨avail - c32, avail - c32 - c33, avail - c32 - c33 - c33, avail - c32 - c33 - c33 - c32,
   avail - c32 - c33 - c33 - c32 - c32, avail - c32 - c33 - c33 - c32 - c32 - c32,
   rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp only [Nat.sub_sub]); omega)

private theorem hb4_some_proto_ok
    (hsc_case : tr.ratchet.senderChain = some sc)
    (hab0_bd : (ab 0).toNat + 128 ≤ 2 ^ 64) (hab0_mod16 : (ab 0).toNat % 16 = 0)
    (htr264 : trPtr.toNat + 264 ≤ 2 ^ 64) (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64)
    (hpa_need : physNeed ≤ physAvail) (hsa_need : slotsNeed ≤ slotsAvail)
    (hphys : trApplyPhysNeed ≤ physNeed) (hslots : trApplySlotsNeed ≤ slotsNeed) :
    (TrRestFrameProto pl m.Block trPtr statePtr tr rcChs sd ∗
      ptsTo (ab 0) .full (someScBytes sc) ∗ ptsToUninit (ab 0 + 104#64) 24 ∗
      ptsTo (trPtr + 0x18#64) .full (someScBytes sc) ∗ ptsToUninit (trPtr + 0x80#64) 48 ∗
      RustVecU8Own m.Block (statePtr + 0x30#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
      OptProtoChainOwn m.Block (statePtr + 0x90#64) .full sd.senderChain ∗
      ptsToU32 (statePtr + 0x14c#64) .full tr.ratchet.previousCounter ∗
      m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)) ⊢
    trBlkProto m ab trPtr statePtr tr rcChs sd sc physAvail slotsAvail physNeed slotsNeed
      4 [.int .w64 trPtr, .int .w64 statePtr,
        .int .w64 (BitVec.zeroExtend 64 tr.ratchet.previousCounter), .int .w64 (ab 0 + 128#64)] := by
  dsimp only [trApplyPhysNeed] at hphys; dsimp only [trApplySlotsNeed] at hslots
  rcases tr_apply_some_budget physAvail physNeed (mallocPhysCost 32) (mallocPhysCost 33) hpa_need hphys with
    ⟨pa1, pa2, pa3, pa4, pa5, pa6, hpa1, hpa2, hpa3, hpa4, hpa5, hpa6,
     hpa1_33, hpa2_33, hpa3_32, hpa4_32, hpa5_32, hpa6_le⟩
  rcases tr_apply_some_budget slotsAvail slotsNeed (mallocSlotsCost 32) (mallocSlotsCost 33) hsa_need hslots with
    ⟨sa1, sa2, sa3, sa4, sa5, sa6, hsa1, hsa2, hsa3, hsa4, hsa5, hsa6,
     hsa1_33, hsa2_33, hsa3_32, hsa4_32, hsa5_32, hsa6_le⟩
  rw [← hpa1, ← hsa1]
  have hpubLen : sc.ratchetKey.publicKey.serialize.length = 33 := by
    simp [PublicKey.serialize, sc.ratchetKey.publicKey.bytes.toList_length]
  have hprivLen : sc.ratchetKey.privateKey.bytes.toList.length = 32 := sc.ratchetKey.privateKey.bytes.toList_length
  have hckLen : (keyToBytes32 sc.chainKey.key).length = 32 := by simp [keyToBytes32]
  have hab0_104_bd : (ab 0 + 104#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  rw [split_someScBytes (p := ab 0) sc (by bv_omega)]
  prog_enter; prog_steps_block; rw [orr_4_of_align16 hab0_mod16]
  prog_ext_call! (trApplyExt_pubSer (ab 0 + 4#64) .full sc.ratchetKey.publicKey pa1 sa1) => (boxPubPtr, boxPubLen)
  dsimp only; rw [← hpa2, ← hsa2]
  ipm enter as [[hPkAb, hBoxPub, hHeap2], hRest4]; ipm ctx unfold [BoxSliceRegsOwn]
  ipm have [pure hBoxP, hBoxTail] from hyp hBoxPub; rcases hBoxP with ⟨_, hboxPtrNe, hboxPtrBd, hboxLenEq⟩
  rw [hpubLen] at hboxLenEq hboxPtrBd; subst hboxLenEq; ipm exit
  simp only [hpubLen, show (33 = 0) = False from by decide, ↓reduceIte]
  prog_steps_block; prog_enter; prog_steps_block
  prog_enter; prog_ext_call! trApplyExt_noAlloc => _; prog_steps_block
  prog_ext_call! (trApplyExt_alloc pa2 sa2) => newPubBuf
  dsimp only; rw [show (33#64).toNat = 33 from rfl, ← hpa3, ← hsa3]
  ipm enter as [[pure hP, hUn, hBlk, hHp], hR]; rcases hP with ⟨hnewPubNe, _, _, hnewPubBd⟩; ipm exit
  prog_steps_block; prog_branch_false by exact beq_false_of_ne hnewPubNe
  prog_enter; prog_steps_block
  rw [show ptsToUninit newPubBuf 33 = ptsToUninit newPubBuf (33#64).toNat from rfl]
  prog_ext_call! (trApplyExt_memcpy .full sc.ratchetKey.publicKey.serialize) => _mc1; dsimp only; prog_steps_block
  prog_ext_call! (trApplyExt_privSer (ab 0 + 104#64) (ab 0 + 36#64) .full sc.ratchetKey.privateKey pa3 sa3) => _
  dsimp only; rw [← hpa4, ← hsa4]
  ipm enter as [[hSkAb, hPrivVec, hHeap4], hRest21]
  ipm have exists privCap, exists privBuf, [pure hPrivP, hPr0, hPr1, hPr2, hPrTail] consuming hPrivVec by
    rustVec_open m.Block (ab 0 + 104#64) sc.ratchetKey.privateKey.bytes.toList
  rcases hPrivP with ⟨_, hprivLe, hpriv63, hprivNe, hprivBd⟩; rw [hprivLen] at hprivLe
  have hprivCapNe0 : privCap ≠ 0 := by omega
  ipm exit; simp only [BitVec.add_assoc, BitVec.reduceAdd, hprivLen, hprivCapNe0, ↓reduceIte]
  prog_steps_block; prog_enter; prog_steps_block
  prog_enter; prog_ext_call! trApplyExt_noAlloc => _; prog_steps_block
  prog_ext_call! (trApplyExt_alloc pa4 sa4) => newPrivBuf
  dsimp only; rw [show (32#64).toNat = 32 from rfl, ← hpa5, ← hsa5]
  ipm enter as [[pure hP, hUn, hBlk, hHp], hR]; rcases hP with ⟨hnewPrivNe, _, _, hnewPrivBd⟩; ipm exit
  prog_steps_block; prog_branch_false by exact beq_false_of_ne hnewPrivNe
  prog_enter; prog_steps_block
  rw [show ptsToUninit newPrivBuf 32 = ptsToUninit newPrivBuf (32#64).toNat from rfl]
  prog_ext_call! (trApplyExt_memcpy .full sc.ratchetKey.privateKey.bytes.toList) => _mc2
  · exact ⟨hprivLen, hnewPrivBd, by change privBuf.toNat + 32 ≤ 2 ^ 64; omega⟩
  dsimp only; prog_steps_block; prog_ext_call! trApplyExt_noAlloc => _; prog_steps_block
  prog_ext_call! (trApplyExt_alloc pa5 sa5) => newCkBuf
  dsimp only; rw [show (32#64).toNat = 32 from rfl, ← hpa6, ← hsa6]
  ipm enter as [[pure hP, hUn, hBlk, hHp], hR]; rcases hP with ⟨hnewCkNe, _, _, hnewCkBd⟩; ipm exit
  prog_steps_block; prog_branch_false by exact beq_false_of_ne hnewCkNe
  rw [split_someScBytes (p := trPtr + 0x18#64) sc (by bv_omega)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [loadPairQ_32 (p := trPtr + 92#64) hckLen]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_alloca_split newCkBuf into [16, 16]
  prog_enter; prog_steps_block 32; simp only [val_enc128]
  prog_branch_false by exact ofNat64_ne_zero (by omega) hprivCapNe0
  prog_enter; prog_steps_block
  have hclrPriv := vecBuf_clear privBuf privCap sc.ratchetKey.privateKey.bytes.toList (by omega) hprivBd
  rw [hprivLen] at hclrPriv; refine apply_bupd_lhs (by sep_rw [hclrPriv]; exact bupd_intro _) ?_
  prog_ext_call! (trApplyExt_dealloc privBuf privCap pa6 sa6) => _; dsimp only; prog_steps 2
  prog_enter; prog_steps_block; prog_enter; prog_steps_block
  refine apply_bupd_lhs (by sep_rw [hpubLen ▸ ptsTo_uninit_of_full boxPubPtr sc.ratchetKey.publicKey.serialize]; exact bupd_intro _) ?_
  prog_ext_call! (trApplyExt_dealloc boxPubPtr 33 pa6 sa6) => _; dsimp only; prog_steps 2
  let WandRes : SepProp := ptsTo newPubBuf .full sc.ratchetKey.publicKey.serialize ∗ m.Block newPubBuf 33 ∗
    ptsTo newPrivBuf .full sc.ratchetKey.privateKey.bytes.toList ∗ m.Block newPrivBuf 32 ∗
    ptsTo newCkBuf .full (keyToBytes32 sc.chainKey.key) ∗ m.Block newCkBuf 32
  have hwand : ∀ ckPad : List (BitVec 8), ckPad.length = 4 →
      (WandRes ∗ ScWords statePtr 33#64 newPubBuf 32#64 newPrivBuf newCkBuf
        (BitVec.truncate 32 (BitVec.zeroExtend 64 sc.chainKey.index)) ckPad) ⊢
      OptProtoChainOwn m.Block (statePtr + 0x90#64) .full (tr.ratchet.senderChain.map .ofSenderChain) := by
    intro ckPad hckPad
    rw [hsc_case, show BitVec.truncate 32 (BitVec.zeroExtend 64 sc.chainKey.index) = sc.chainKey.index by bv_solve]
    exact Entails.trans (by dsimp only [WandRes]; sep_perm)
      (pack_some_sc hst344 hckPad hnewPubNe hnewPubBd hnewPrivNe hnewPrivBd hnewCkNe hnewCkBd)
  refine Entails.trans ?_ (hb8_proto_ok hab0_bd hst344 newPubBuf 33#64 32#64 newPrivBuf newCkBuf
    (BitVec.zeroExtend 64 sc.chainKey.index) pa6 sa6 WandRes hpa6_le hsa6_le hwand)
  have hjoinTrCk := joinPairQ_32 (trPtr + 92#64) hckLen; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoinTrCk
  have hjoinTrSc := Entails.of_eq (split_someScBytes (p := trPtr + 0x18#64) sc (by bv_omega)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoinTrSc
  have hjoinAbSc := Entails.of_eq (split_someScBytes (p := ab 0) sc (by bv_omega)).symm
  have hf_tr := forget_ptsTo_merge (p := trPtr + 0x18#64) (q := trPtr + 0x80#64) (bs := someScBytes sc)
    (m := 104) (n := 48) (someScBytes_len sc) (by bv_omega) (by decide)
  have hf_ab := forget_sc_hdr24_ab (p := ab 0) (bs := someScBytes sc) (someScBytes_len sc)
    (BitVec.ofNat 64 privCap) privBuf 32#64
  dsimp only [TrMidFrameProto, WandRes]
  sep_rw [joinPairQ_32 newCkBuf hckLen, hjoinTrCk]; sep_rw [hjoinTrSc, hjoinAbSc]; sep_rw [hf_tr, hf_ab]; sep_cancel

private theorem tr_apply_b0_budget (avail need c32 c33 : Nat)
    (h1 : need ≤ avail) (h2 : 4 * c32 + 2 * c33 ≤ need) :
    c32 ≤ avail ∧ avail - need ≤ avail - c32 := by
  omega

private theorem val_eq_int64_of_ty {v : Val} (h : v.ty = .int .w64) :
    ∃ w : BitVec 64, v = .int .w64 w := by
  cases v with
  | int w x => cases w <;> simp [Val.ty] at h; exact ⟨x, rfl⟩
  | v128 _ => simp [Val.ty] at h
  | bool _ => simp [Val.ty] at h

private theorem step_undef64 {A : V4Arch SepProp}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (hL : A.logic = AtomSep.IPM.instIpmLogicAtomSep)
    (h : ∀ w : BitVec 64, P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.int .w64 w :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.undef (.int .w64) :: rest) env k := by
  have heq : ∀ Q, A.logic.Entails P Q = Entails P Q := fun Q => by rw [hL]; rfl
  rw [← heq]
  exact ProofLib.V4.Tactics.wpOps_undef_erased fun v hv => by
    rcases val_eq_int64_of_ty hv with ⟨w, rfl⟩
    rw [heq]; exact h w

private theorem hb0_proto_ok (padRs : List (BitVec 8)) (hpadRs4 : padRs.length = 4)
    (hsc_case : tr.ratchet.senderChain = some sc)
    (hab0_bd : (ab 0).toNat + 128 ≤ 2 ^ 64) (hab0_mod16 : (ab 0).toNat % 16 = 0)
    (htr264 : trPtr.toNat + 264 ≤ 2 ^ 64) (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64)
    (hpa_need : physNeed ≤ physAvail) (hsa_need : slotsNeed ≤ slotsAvail)
    (hphys : trApplyPhysNeed ≤ physNeed) (hslots : trApplySlotsNeed ≤ slotsNeed) :
    |==> (TrRestFrameProto pl m.Block trPtr statePtr tr rcChs sd ∗ ptsToUninit (ab 0) 128 ∗
      ptsTo (trPtr + 0x18#64) .full (someScBytes sc) ∗ ptsTo (trPtr + 0x80#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
      ptsToU64 (trPtr + 0xa0#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (trPtr + 0xa8#64) .full tr.ratchet.previousCounter ∗ ptsTo (trPtr + 0xac#64) .full padRs ∗
      RustVecU8Own m.Block (statePtr + 0x30#64) .full sd.rootKey ∗
      OptProtoChainOwn m.Block (statePtr + 0x90#64) .full sd.senderChain ∗
      ptsToU32 (statePtr + 0x14c#64) .full sd.previousCounter ∗ m.Heap physAvail slotsAvail) ⊢
    trBlkProto m ab trPtr statePtr tr rcChs sd sc physAvail slotsAvail physNeed slotsNeed
      0 [.int .w64 trPtr, .int .w64 statePtr] := by
  prog_enter; refine elim_bupd_lhs ?_
  have ⟨hpa0_32, _⟩ :=
    tr_apply_b0_budget physAvail physNeed (mallocPhysCost 32) (mallocPhysCost 33) hpa_need hphys
  have ⟨hsa0_32, _⟩ :=
    tr_apply_b0_budget slotsAvail slotsNeed (mallocSlotsCost 32) (mallocSlotsCost 33) hsa_need hslots
  have halloc0 : 1 ≤ (32#64).toNat ∧ (32#64).toNat ≤ MAX_MALLOC_REQ ∧
      (1#64).toNat ≤ 16 ∧ (1#64).toNat ≤ (32#64).toNat ∧
      mallocPhysCost (32#64).toNat ≤ physAvail ∧ mallocSlotsCost (32#64).toNat ≤ slotsAvail :=
    ⟨by decide, by decide, by decide, by decide, hpa0_32, hsa0_32⟩
  have hrkLen : (keyToBytes32 tr.ratchet.rootKey).length = 32 := by simp [keyToBytes32]
  have hscBs : (someScBytes sc).length = 104 := someScBytes_len sc
  rw [split_ptsTo_104 (p := trPtr + 0x18#64) hscBs]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_alloca_split (ab 0) into [16, 16, 16, 16, 16, 16, 8, 24]
  prog_steps_block 64; simp only [val_enc128]
  have hjoinAbSc := join_ptsTo_104 (ab 0) hscBs; simp only [ptsToU64] at hjoinAbSc
  have hjoinTrSc := join_ptsTo_104 (trPtr + 0x18#64) hscBs; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoinTrSc
  sep_rw [hjoinAbSc, hjoinTrSc]
  prog_ext_call! trApplyExt_noAlloc => _; prog_steps_block
  let F0 : SepProp := TrRestFrameProto pl m.Block trPtr statePtr tr rcChs sd ∗
    ptsTo (trPtr + 0x18#64) .full (someScBytes sc) ∗ ptsTo (ab 0) .full (someScBytes sc) ∗ ptsToUninit (ab 0 + 104#64) 24 ∗
    ptsTo (trPtr + 0x80#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
    ptsToU64 (trPtr + 0xa0#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
    ptsToU32 (trPtr + 0xa8#64) .full tr.ratchet.previousCounter ∗ ptsTo (trPtr + 0xac#64) .full padRs ∗
    RustVecU8Own m.Block (statePtr + 0x30#64) .full sd.rootKey ∗
    OptProtoChainOwn m.Block (statePtr + 0x90#64) .full sd.senderChain ∗
    ptsToU32 (statePtr + 0x14c#64) .full sd.previousCounter
  refine Entails.trans (by dsimp only [F0]; sep_cancel : _ ⊢ m.Heap physAvail slotsAvail ∗ F0) ?_
  prog_ext_call (trApplyExt_alloc physAvail slotsAvail) with F0
  · dsimp only [allocV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, allocPre]
    exact Entails.trans (by sep_cancel) (sepConj_mono_left _ (pure_sepConj_intro_left halloc0 Entails.rfl))
  intro rets
  have hdead : ∀ {Q : SepProp}, (⌜False⌝ ∗ F0) ⊢ Q := fun {_} => by
    ipm enter as [hF, _]; ipm have [pure h] from hyp hF; exact h.elim
  rcases rets with _ | ⟨⟨w, newRkBuf⟩ | _ | _, _ | _⟩
  case nil | cons.v128.nil | cons.bool.nil | cons.v128.cons | cons.bool.cons => exact hdead
  case cons.int.cons => cases w <;> exact hdead
  cases w
  case w8 | w16 | w32 => exact hdead
  dsimp only [allocV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, allocPost, F0,
    List.reverse, List.cons_append, List.nil_append]
  rw [show (32#64).toNat = 32 from rfl]
  ipm enter as [[pure hNewRkP, hNewRkUn, hNewRkBlk, hHeap1], hRest0]
  rcases hNewRkP with ⟨hnewRkNe, _, _, hnewRkBd⟩; ipm exit
  prog_steps_block; prog_branch_false by exact beq_false_of_ne hnewRkNe
  refine Entails.trans (by sep_rw [rustVec_open m.Block (statePtr + 0x30#64) sd.rootKey]; exact Entails.rfl) ?_
  ipm enter as [hOldRkAll, hRestRk]
  ipm have exists oldRkCap, exists oldRkBuf, [pure hOldRkP, hRk0, hRk1, hRk2, hRkTail] from hyp hOldRkAll
  rcases hOldRkP with ⟨holdRk24, holdRkLe, holdRk63, holdRkNe, holdRkBd⟩; ipm exit
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hb3 : ∀ u23 u24 u25 u28 : BitVec 64,
      |==> (TrB3FrameProto pl m.Block (ab 0) trPtr statePtr newRkBuf oldRkBuf oldRkCap tr rcChs sd (someScBytes sc) ∗
        m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)) ⊢
      trBlkProto m ab trPtr statePtr tr rcChs sd sc physAvail slotsAvail physNeed slotsNeed 3
        [.int .w64 trPtr, .int .w64 statePtr, .int .w64 (BitVec.zeroExtend 64 tr.ratchet.previousCounter),
         .int .w64 (ab 0 + 128#64), .int .w64 newRkBuf, .int .w64 u23, .int .w64 u24, .int .w64 u25, .int .w64 u28] := by
    intro u23 u24 u25 u28; prog_enter; refine elim_bupd_lhs ?_; dsimp only [TrB3FrameProto]
    have hpackRk := pack_rk32 (block := m.Block) (statePtr := statePtr) (newRkBuf := newRkBuf)
      (keyToBytes32 tr.ratchet.rootKey) hrkLen (by bv_omega) hnewRkNe hnewRkBd
    simp only [ptsToU64] at hpackRk
    rw [split_someScBytes (p := ab 0) sc (by bv_omega)]; prog_steps_block 64; simp only [val_enc32, val_enc64]
    refine Entails.trans ?_ (hb4_some_proto_ok hsc_case hab0_bd hab0_mod16 htr264 hst344 hpa_need hsa_need hphys hslots)
    sep_rw [hpackRk, Entails.of_eq (split_someScBytes (p := ab 0) sc (by bv_omega)).symm]; sep_cancel
  rw [loadPairQ_32 (p := trPtr + 0x80#64) hrkLen]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_alloca_split newRkBuf into [16, 16]; prog_enter
  refine step_undef64 rfl fun u23 => step_undef64 rfl fun u24 => step_undef64 rfl fun u25 => step_undef64 rfl fun u28 => ?_
  prog_steps_block 32; simp only [val_enc128]
  have hjoinTrRk := joinPairQ_32 (trPtr + 0x80#64) hrkLen; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoinTrRk
  have hf_rk := forget_rk_rs_tail tr.ratchet padRs htr264 hpadRs4
  sep_rw [joinPairQ_32 newRkBuf hrkLen, hjoinTrRk]
  by_cases hc0 : oldRkCap = 0
  · subst hc0; prog_branch_true; refine Entails.trans ?_ (hb3 u23 u24 u25 u28)
    dsimp only [TrB3FrameProto]; simp only [↓reduceIte]; sep_rw [hf_rk]; sep_cancel
  · prog_branch_false by exact ofNat64_ne_zero (by omega) hc0
    prog_enter
    refine step_undef64 rfl fun u23' => step_undef64 rfl fun u24' => step_undef64 rfl fun u25' => step_undef64 rfl fun u28' => ?_
    prog_steps_block; simp only [hc0, ↓reduceIte]
    refine apply_bupd_lhs (by sep_rw [vecBuf_clear oldRkBuf oldRkCap sd.rootKey holdRkLe holdRkBd]; exact bupd_intro _) ?_
    let F2 : SepProp := TrRestFrameProto pl m.Block trPtr statePtr tr rcChs sd ∗
      ptsTo (trPtr + 0x80#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
      ptsTo newRkBuf .full (keyToBytes32 tr.ratchet.rootKey) ∗ m.Block newRkBuf 32 ∗
      ptsTo (trPtr + 0x18#64) .full (someScBytes sc) ∗ ptsTo (ab 0) .full (someScBytes sc) ∗ ptsToUninit (ab 0 + 104#64) 24 ∗
      ptsToU64 (trPtr + 0xa0#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (trPtr + 0xa8#64) .full tr.ratchet.previousCounter ∗ ptsTo (trPtr + 0xac#64) .full padRs ∗
      OptProtoChainOwn m.Block (statePtr + 0x90#64) .full sd.senderChain ∗ ptsToU32 (statePtr + 0x14c#64) .full sd.previousCounter ∗
      ptsToU64 (statePtr + 0x30#64) .full (BitVec.ofNat 64 oldRkCap) ∗ ptsToU64 (statePtr + 0x38#64) .full oldRkBuf ∗
      ptsToU64 (statePtr + 0x40#64) .full (BitVec.ofNat 64 sd.rootKey.length)
    prog_ext_call (trApplyExt_dealloc oldRkBuf oldRkCap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)) with F2
    · dsimp only [deallocV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, deallocPre, F2]
      exact Entails.trans (by sep_cancel) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, holdRkNe⟩ Entails.rfl))
    intro rets; rcases rets with _ | ⟨_, _⟩; swap
    · dsimp only [deallocV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
      ipm enter as [hF, _]; ipm have [pure h] from hyp hF; exact h.elim
    dsimp only [deallocV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, deallocPost, F2, List.reverse, List.nil_append]
    prog_steps 2; refine Entails.trans ?_ (hb3 u23' u24' u25' u28'); dsimp only [TrB3FrameProto]; sep_rw [hf_rk]; sep_cancel

end TrBlocks

/-- `TripleRatchet::apply_to_session_state` (`P119`) generalized to arbitrary `rcChs`
(`senderChain = some sc`). -/
theorem tr_apply_to_session_state_proto_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rcChs : List ProtoChainData)
    (sd : ProtoSessionData) (sc : SenderChain)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hphys : trApplyPhysNeed ≤ physNeed := by omega)
    (hslots : trApplySlotsNeed ≤ slotsNeed := by omega)
    (hstack : trApplyStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr trApplyToSessionStateSym) ctx
      (trApplyToSessionStateProtoSpec m.Heap m.Block trPtr statePtr tr rcChs sd sc
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  dsimp only [trApplyToSessionStateSym]; rw [hpl.sym_39]
  have hcst3b0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes :=
    Entails.trans (Entails.trans (Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel))
      (ro_alias_cst16_off3b0 hpl)) (cst16_off3b0_extract pl)
  have hLinked := trApplyProg_linked m hpl rt hcore hrat hdrop hrt hm
  refine AbiCallOk.conseq (spec := V4CallSpec.toAbiSpec protoTripleApply_cc (trApplyStackOf m 10)
      (trApplyV4SpecProto m trPtr statePtr tr rcChs sd sc physAvail slotsAvail physNeed slotsNeed))
    (by dsimp [V4CallSpec.toAbiSpec, trApplyToSessionStateProtoSpec, trApplyStackOf]; exact hstack)
    (fun _ => by
      dsimp only [V4CallSpec.toAbiSpec, trApplyToSessionStateProtoSpec, trApplyV4SpecProto, mkV4GprSpec,
        readCallConvArgs, protoTripleApply_cc, List.map, Arm64Loc.readMachineRegs, ProofLib.Arm64.V4.Bridges.matchGprList]
      exact Entails.rfl)
    (fun _ _ => by
      dsimp only [V4CallSpec.toAbiSpec, trApplyToSessionStateProtoSpec, trApplyV4SpecProto, mkV4GprSpec,
        readCallConvArgs, readCallConvRets, protoTripleApply_cc, List.map, Arm64Loc.readMachineRegs, ProofLib.Arm64.V4.Bridges.matchGprList]
      exact Entails.rfl) ?_
  refine abiCallOk_of_wpProgCall_ctx (sym := 10) (ccId := 0) (tp := 0#64)
    (cc := protoTripleApply_cc) (sig := AtomSep.ABI.V2.CallSig.c 2 0 (trApplyStackOf m 10) .sysv)
    hLinked rfl (callConvToCallSig?_aapcs64C 2 0 (trApplyStackOf m 10) .sysv (by decide) (by decide)) ?_
  intro args
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _))
    (matchGprList_sep_elim2 (vals := args)
      (Q := fun a => wpProgCall arm64V4Arch .erased trApplyProg (trApplyExt pl m)
        { tlsBase := 0#64 } (fun o _ => onExit o) 10 0 a
        ((trApplyV4SpecProto m trPtr statePtr tr rcChs sd sc physAvail slotsAvail physNeed slotsNeed).post a))
      fun a0 a1 => ?_)
  dsimp only [TripleRatchetOwnProto, RatchetStateOwnProto, SessionStructureOwn]
  ipm enter as [[pure hArgs, hTr1, hSess1, hHeap], hCtx]
  rcases hArgs with ⟨ha0, ha1, hsc_init, hpa_need, hsa_need⟩; subst a0 a1
  ipm exit; prog_inline; intro ab habLayout
  have hab0_mod16 : (ab 0).toNat % 16 = 0 := ab0_mod16_of_layout habLayout
  rw [midAllocaRes_trApply]
  ipm enter as [[_, [[[hTr1, hSess1], hHeap], hCtx]], pure hab0_bd, hAb0, _]
  ipm have hRo consuming hCtx by hcst3b0
  ipm have [pure htr264, [exists padRs, [pure hPadPure, hRc, hSc, hRk, hMfj, hPctr, hPadRs]], hPqr, hIk1, hIk2] from hyp hTr1
  ipm have [pure hst344, hLik, hRik, hSRk, hSRc, hAbk, hSPq, hSSc, hPpk, hPkp, hSver, hSPctr, hRrid, hLrid] from hyp hSess1
  rcases hPadPure with ⟨_, hpadRs4⟩
  have hScEq : OptSenderChainAt (trPtr + 0x18#64) .full tr.ratchet.senderChain =
      ptsTo (trPtr + 0x18#64) .full (someScBytes sc) := by
    rw [hsc_init]; exact optSenderChain_some_eq (p := trPtr + 0x18#64) sc (by bv_omega)
  ipm have hScBs consuming hSc by Entails.of_eq hScEq; ipm exit
  exact Entails.trans (by dsimp only [TrRestFrameProto, TrSessionFrame]; sep_rw [tr_forget_iks tr htr264]; sep_cancel)
    (hb0_proto_ok padRs hpadRs4 hsc_init hab0_bd hab0_mod16 htr264 hst344 hpa_need hsa_need hphys hslots)

end ApplyProto

end BugInjection.Proofs.Computational.SynRatchet.RatchetProtoHelpers
