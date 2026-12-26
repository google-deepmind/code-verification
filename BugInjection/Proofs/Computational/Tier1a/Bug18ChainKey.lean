/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.CryptoHmac
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1a
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec
public import LibsignalBinary.Proofs.Cli.SpqrSend1a
import ProofLib.Arm64.V5
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5ChainKeyMsgKeysDecomp
import GeneratedLean.VDec.ProtoV5ChainKeyNextDecomp
import BugInjection.Proofs.Computational.Tier1a.V5Patch
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2i
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv

/-!
# `Natural/Bug18` Swapped-HMAC `ChainKey::{message_keys, next_chain_key}` (`Bug18ChainKey`)

Proves `0-sorry` `AbiCallOk` contracts for the `Natural/Bug18` mutated
`ChainKey::message_keys` (`144 B`, 4 instructions patched at offsets `32..47`)
and `ChainKey::next_chain_key` (`116 B`, 4 instructions patched at offsets
`32..47`) where `hmac_sha256` is called with `(&seed, &self.key)` instead of
`(&self.key, &seed)`. Uses **ProofLib V5** Tier 0 `MidProg` via
`V5Patch.checkArm64AtomNoTpidr_patch_block` over
`GeneratedLean.VDec.ProtoV5ChainKey{MsgKeys,Next}Decomp` and takes only
individual `CodeAtomLoaded` and callee `AbiCallOk` hypotheses (zero
`ProtocolRatchetPqxdhCtx` dependencies).
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Tier1a.Bug18ChainKey

open Arm64
open Arm64.Process (ProcessOutcome)
open BugInjection.Proofs.Computational.Tier1a.V5Patch (
  abiLowerSoundTermNoTpidrWith_raiseFn checkArm64AtomNoTpidr_patch_block
)
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails MachineRegs SepPersistent SepProp emp ptsTo
  ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_add
  pure_sepConj_intro_left sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro
)
open AtomSep.ObjLink (AtomId CodeAtom CodeAtomLoaded LinkPlacement)
open AtomSep.ABI.V2 (atomVeneersLoaded_of_noVeneers)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.HMAC (hmacWith keyToBytes32)
open CryptoGames.Ratchet (chainKeySeed messageKeySeed)
open CryptoGames.LibsignalSession (
  ChainKey MessageKeyGenerator ShaCompress
)
open GeneratedLean.VDec.ProtoV5ChainKeyMsgKeysDecomp (
  protoChainKeyMsgKeys_atom_no_tpidr_ok protoChainKeyMsgKeys_cc
  protoChainKeyMsgKeys_ccTable protoChainKeyMsgKeys_hints
  protoChainKeyMsgKeys_l1
)
open GeneratedLean.VDec.ProtoV5ChainKeyNextDecomp (
  protoChainKeyNext_atom_no_tpidr_ok protoChainKeyNext_cc
  protoChainKeyNext_ccTable protoChainKeyNext_hints
  protoChainKeyNext_l1
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (
  keyToBytes32_bytesToKey32
)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (hmacSha256Spec)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (hmacWith_length)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ChainKeyAt RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (
  MessageKeyGeneratorOwn chainKeyMessageKeysAtom chainKeyNextChainKeyAtom
  leBytes128_pair_of_len32
)
open ProofLib.V4 (
  AllocaId CallConv CallConvId CallConvTable Op SymId Term Ty V4Block V4CallSpec
  V4Fn Val
)
open ProofLib.V4.L2 (raiseFn)
open ProofLib.Arm64.V4 (
  Arm64AtomCalleeDesc Arm64AtomHints Arm64EnvCtx Arm64Loc FrameChunksAbLayout
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith checkArm64AtomNoTpidr
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg midAllocaRes)
open ProofLib.Arm64.V5
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rdlAllocSpec rustNoAllocShimSpec)

/-! ## 1. Mutated Pure Model & Specs -/

/-- `Natural/Bug18` swapped-argument `ChainKey::message_keys` pure model. -/
@[expose] def bug18MessageKeys (F : ShaCompress) (ck : ChainKey) : MessageKeyGenerator :=
  ⟨hmacWith F [messageKeySeed] (keyToBytes32 ck.key), ck.index⟩

/-- `Natural/Bug18` swapped-argument `ChainKey::next_chain_key` pure model. -/
@[expose] def bug18NextChainKey (F : ShaCompress) (ck : ChainKey) : ChainKey :=
  ⟨bytesToKey32 (hmacWith F [chainKeySeed] (keyToBytes32 ck.key)), ck.index + 1⟩

/-- `AbiSpec` for `Natural/Bug18` `ChainKey::message_keys`. -/
@[expose] def bug18MsgKeysCallSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre rb :=
    ⌜rb.x0 = ckPtr ∧ rb.x8 = sretPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 88 ≤ 2 ^ 64 ∧
      mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗
    ChainKeyAt ckPtr dqCk ck ∗
    ptsToUninit sretPtr 88 ∗
    heap physAvail slotsAvail
  post _ _ :=
    ∃ₛ pa', ∃ₛ sa',
      ⌜physAvail - mallocPhysCost 32 ≤ pa' ∧
        slotsAvail - mallocSlotsCost 32 ≤ sa'⌝ ∗
      MessageKeyGeneratorOwn block sretPtr .full (bug18MessageKeys F ck) ∗
      ChainKeyAt ckPtr dqCk ck ∗
      heap pa' sa'

/-- `AbiSpec` for `Natural/Bug18` `ChainKey::next_chain_key`. -/
@[expose] def bug18NextCkCallSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
    (pa sa stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre rb :=
    ⌜rb.x0 = ckPtr ∧ rb.x8 = sretPtr ∧
      ck.index ≠ BitVec.allOnes 32 ∧ sretPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗
    ChainKeyAt ckPtr dqCk ck ∗
    ptsToUninit sretPtr 36 ∗
    heap pa sa
  post _ _ :=
    ChainKeyAt ckPtr dqCk ck ∗
    ChainKeyAt sretPtr .full (bug18NextChainKey F ck) ∗
    heap pa sa

/-! ## 2. Byte-Patch Helpers -/

@[expose] def patchBytesAt (bs : List (BitVec 8)) (off : Nat)
    (patch : List (BitVec 8)) : List (BitVec 8) :=
  bs.take off ++ patch ++ bs.drop (off + patch.length)

private theorem patchBytesAt_length (bs : List (BitVec 8)) (off : Nat)
    (patch : List (BitVec 8)) (h : off + patch.length ≤ bs.length) :
    (patchBytesAt bs off patch).length = bs.length := by
  unfold patchBytesAt
  simp only [List.length_append, List.length_take, List.length_drop]; omega

private theorem patchBytesAt_getElem?_outside (bs : List (BitVec 8)) (off : Nat)
    (patch : List (BitVec 8)) (h : off + patch.length ≤ bs.length)
    (i : Nat) (ho : i < off ∨ off + patch.length ≤ i) :
    bs[i]? = (patchBytesAt bs off patch)[i]? := by
  unfold patchBytesAt
  have h1 : (bs.take off).length = off := by simp [List.length_take]; omega
  rcases ho with hlt | hge
  · rw [List.append_assoc, List.getElem?_append_left (by omega),
      List.getElem?_take_of_lt hlt]
  · rw [List.getElem?_append_right (by simp [h1]; omega), List.getElem?_drop,
      show off + patch.length + (i - (bs.take off ++ patch).length) = i by
        simp [List.length_append, h1]; omega]

/-! ## 3. Canonical Mutant Atoms & One-Block V5 Certificates -/

@[expose] def bug18MsgKeysPatch : List (BitVec 8) :=
  [0xa1#8, 0x73#8, 0x00#8, 0x91#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
   0xe3#8, 0x03#8, 0x14#8, 0xaa#8, 0x04#8, 0x04#8, 0x80#8, 0x52#8]

@[expose] def bug18MsgKeysCanonId : AtomId := ⟨"tier1a_canon", 180⟩

@[expose] def bug18MsgKeysAtom : CodeAtom :=
  { chainKeyMessageKeysAtom with
    id := bug18MsgKeysCanonId
    bytes := patchBytesAt chainKeyMessageKeysAtom.bytes 32 bug18MsgKeysPatch }

private theorem chainKeyMsgKeys_len :
    chainKeyMessageKeysAtom.bytes.length = 144 := by decide +kernel

private def bug18MsgKeys_l1_b0 : V4Block :=
  let b0 := protoChainKeyMsgKeys_l1.blocks[0]!
  { b0 with
    ops :=
      b0.ops.take 6 ++
      [ .pure (.const .w64 28#64) [],
        .pure (.bin .add .w64) [6, 0],
        .pure (.const .w32 1#32) [],
        .pure (.zext .w32 .w64) [0],
        .pure (.const .w64 0#64) [],
        .pure (.bin .or .w64) [0, 8],
        .pure (.const .w32 32#32) [],
        .pure (.zext .w32 .w64) [0] ] ++
      (b0.ops.drop 14).take 6 ++
      [ .call 0 1 [13, 11, 9, 7, 5] ] ++
      b0.ops.drop 21 }

private def bug18MsgKeys_l1 : V4Fn :=
  { protoChainKeyMsgKeys_l1 with
    blocks := protoChainKeyMsgKeys_l1.blocks.set 0 bug18MsgKeys_l1_b0 }

private def bug18MsgKeys_l2 : V4Fn :=
  raiseFn .erased bug18MsgKeys_l1 {}

private theorem bug18MsgKeys_l2_allocas :
    bug18MsgKeys_l2.allocas = [{ size := 32, align := 16 }, { size := 8 }] := rfl

private theorem bug18MsgKeys_ab01 {ab : AllocaId → BitVec 64}
    (h : FrameChunksAbLayout 80 protoChainKeyMsgKeys_hints.chunks ab) :
    ab 0 + 60#64 = ab 1 + 4#64 := by
  rcases h with ⟨sp0, _, rfl⟩
  change sp0 + (-80#64) + 60#64 = sp0 + (-24#64) + 4#64
  bv_omega

private theorem bug18MsgKeys_atom_no_tpidr_ok :
    checkArm64AtomNoTpidr bug18MsgKeysAtom protoChainKeyMsgKeys_ccTable
      protoChainKeyMsgKeys_hints bug18MsgKeys_l1 = true :=
  checkArm64AtomNoTpidr_patch_block 0 32 48 bug18MsgKeys_l1_b0
    protoChainKeyMsgKeys_atom_no_tpidr_ok rfl
    (patchBytesAt_length _ 32 _ (by rw [chainKeyMsgKeys_len]; decide)) rfl
    (fun i ho => patchBytesAt_getElem?_outside _ 32 _
      (by rw [chainKeyMsgKeys_len]; decide) i ho)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

@[expose] def bug18NextCkPatch : List (BitVec 8) :=
  [0xa1#8, 0x13#8, 0x00#8, 0xd1#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
   0xe3#8, 0x03#8, 0x14#8, 0xaa#8, 0x04#8, 0x04#8, 0x80#8, 0x52#8]

@[expose] def bug18NextCkCanonId : AtomId := ⟨"tier1a_canon", 181⟩

@[expose] def bug18NextCkAtom : CodeAtom :=
  { chainKeyNextChainKeyAtom with
    id := bug18NextCkCanonId
    bytes := patchBytesAt chainKeyNextChainKeyAtom.bytes 32 bug18NextCkPatch }

private theorem chainKeyNextCk_len :
    chainKeyNextChainKeyAtom.bytes.length = 116 := by decide +kernel

private def bug18NextCk_l1_b0 : V4Block :=
  let b0 := protoChainKeyNext_l1.blocks[0]!
  { b0 with
    ops :=
      b0.ops.take 8 ++
      [ .pure (.const .w64 4#64) [],
        .pure (.bin .sub .w64) [8, 0],
        .pure (.const .w32 1#32) [],
        .pure (.zext .w32 .w64) [0],
        .pure (.const .w64 0#64) [],
        .pure (.bin .or .w64) [0, 10],
        .pure (.const .w32 32#32) [],
        .pure (.zext .w32 .w64) [0] ] ++
      (b0.ops.drop 16).take 4 ++
      [ .call 0 1 [11, 9, 7, 5, 3] ] ++
      b0.ops.drop 21 }

private def bug18NextCk_l1 : V4Fn :=
  { protoChainKeyNext_l1 with
    blocks := protoChainKeyNext_l1.blocks.set 0 bug18NextCk_l1_b0 }

private def bug18NextCk_l2 : V4Fn :=
  raiseFn .erased bug18NextCk_l1 {}

private theorem bug18NextCk_l2_allocas :
    bug18NextCk_l2.allocas = [{ size := 48, align := 16 }] := rfl

private theorem bug18NextCk_atom_no_tpidr_ok :
    checkArm64AtomNoTpidr bug18NextCkAtom protoChainKeyNext_ccTable
      protoChainKeyNext_hints bug18NextCk_l1 = true :=
  checkArm64AtomNoTpidr_patch_block 0 32 48 bug18NextCk_l1_b0
    protoChainKeyNext_atom_no_tpidr_ok rfl
    (patchBytesAt_length _ 32 _ (by rw [chainKeyNextCk_len]; decide)) rfl
    (fun i ho => patchBytesAt_getElem?_outside _ 32 _
      (by rw [chainKeyNextCk_len]; decide) i ho)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## 4. V5 `AbiCallOk` Contracts (Zero `Protocol*Ctx` Dependencies) -/

private theorem abiCallOk_param {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {α : Type} (sn : Nat) (proj : MachineRegs → α) (specOf : α → AbiSpec)
    (hsn : ∀ a, (specOf a).stackNeed ≤ sn)
    (hok : ∀ a, AbiCallOk onExit entry ctx (specOf a) .sysv) :
    AbiCallOk onExit entry ctx
      { stackNeed := sn
        pre := fun rb => (specOf (proj rb)).pre rb
        post := fun rb rb' => (specOf (proj rb)).post rb rb' } .sysv :=
  fun rb cap hsp hcap => hok (proj rb) rb cap hsp (Nat.le_trans (hsn (proj rb)) hcap)

private theorem ptsTo_split32_2Q (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (h32 : bs.length = 32) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗
        ptsToU128 (p + 16#64) dq (word128OfBytesLE bs 16)) := by
  conv_lhs => rw [← leBytes128_pair_of_len32 h32]
  rw [ptsTo_append (by simp [Arm64.leBytes128])]; rfl

private theorem pack_rustVecU8_tight32 (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 32) (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64)
    (hne : bufPtr ≠ 0#64) (hbd : bufPtr.toNat + 32 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full 32#64 ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full 32#64 ∗ ptsTo bufPtr .full bs ∗
      block bufPtr 32) ⊢
    RustVecU8Own block hdrPtr .full bs := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ 32)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hhdr, by omega, by omega, hne, hbd⟩ ?_
  rw [hlen, ite_eq_right (by omega : (32 : Nat) ≠ 0), ite_eq_left rfl,
    Nat.sub_self, AtomSep.ptsToUninit_zero]
  sep_perm

theorem bug18_message_keys_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
    (physAvail slotsAvail stackNeed : Nat)
    (hstack : 80 + max 5120 m.mallocStackNeed ≤ stackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded bug18MsgKeysAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug18MsgKeysAtom.id off = none)
    (halloc : AbiCallOk onExit
      (pl.symAddr VerifiedLibraries.RustStd.rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed))
    (hshim : AbiCallOk onExit
      (pl.symAddr VerifiedLibraries.RustStd.rustNoAllocShimSym) ctx
      rustNoAllocShimSpec)
    (hhmac : ∀ dst kptr,
      AbiCallOk onExit
        (pl.atomAddr
          LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId)
        ctx
        (hmacSha256Spec F (m.Heap physAvail slotsAvail) dst kptr ckPtr
          .full dqCk [0x01#8] (keyToBytes32 ck.key))) :
    AbiCallOk onExit (pl.atomAddr bug18MsgKeysAtom.id) ctx
      (bug18MsgKeysCallSpec F m.Heap m.Block ckPtr sretPtr dqCk ck
        physAvail slotsAvail stackNeed) := by
  have hkey32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  have hseed32 : (hmacWith F [0x01#8] (keyToBytes32 ck.key)).length = 32 :=
    hmacWith_length F [0x01#8] (keyToBytes32 ck.key)
  let symAddr : SymId → BitVec 64 := fun s =>
    match s with
    | 0 => pl.atomAddr
        LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId
    | 1 => pl.symAddr VerifiedLibraries.RustStd.rustNoAllocShimSym
    | 2 => pl.symAddr VerifiedLibraries.RustStd.rustAllocSym
    | 3 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
    | 4 => pl.atomAddr bug18MsgKeysAtom.id
    | _ => 0#64
  let stackOf : SymId → Nat := fun s =>
    match s with
    | 0 => 5120
    | 1 => 0
    | 2 => m.mallocStackNeed
    | 3 => 0
    | 4 => 80 + max 5120 m.mallocStackNeed
    | _ => 0
  let ext0 : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr protoChainKeyMsgKeys_ccTable).withCall 0 1
      (mkV4GprSpec 1 5 1
        (fun xs => match xs with
          | [dst, kptr, klen, dptr, dlen] =>
            ⌜klen = 1#64 ∧ dptr = ckPtr ∧ dlen = 32#64 ∧
              dst.toNat + 32 ≤ 2 ^ 64 ∧ kptr.toNat + 1 ≤ 2 ^ 64 ∧ ckPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
            ptsToUninit dst 32 ∗ ptsTo kptr .full [0x01#8] ∗
            ptsTo ckPtr dqCk (keyToBytes32 ck.key) ∗ m.Heap physAvail slotsAvail
          | _ => ⌜False⌝)
        (fun xs _ => match xs with
          | [dst, kptr, _, _, _] =>
            ptsTo dst .full (hmacWith F [0x01#8] (keyToBytes32 ck.key)) ∗
            ptsTo kptr .full [0x01#8] ∗
            ptsTo ckPtr dqCk (keyToBytes32 ck.key) ∗ m.Heap physAvail slotsAvail
          | _ => ⌜False⌝))
  let ext1 : Arm64EnvCtx :=
    ext0.withCall 1 2 (mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp))
  let ext : Arm64EnvCtx :=
    ext1.withCall 2 3
      (mkV4GprSpec 3 2 1
        (fun xs => match xs with
          | [reqBv, alignBv] =>
            let req := reqBv.toNat
            let align := alignBv.toNat
            ⌜1 ≤ req ∧ req ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
              align ≤ 16 ∧ align ≤ req ∧
              mallocPhysCost req ≤ physAvail ∧ mallocSlotsCost req ≤ slotsAvail⌝ ∗
            m.Heap physAvail slotsAvail
          | _ => ⌜False⌝)
        (fun xs rs => match xs, rs with
          | [reqBv, _], [ptr] =>
            let req := reqBv.toNat
            ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
              ptr.toNat + req ≤ Arm64.USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
            ptsToUninit ptr req ∗ m.Block ptr req ∗
            m.Heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req)
          | _, _ => ⌜False⌝))
  have hHmacOk := abiCallOk_param (α := BitVec 64 × BitVec 64) 5120
    (fun rb => (rb.x0, rb.x1))
    (fun p => hmacSha256Spec F (m.Heap physAvail slotsAvail) p.1 p.2 ckPtr .full dqCk
      [0x01#8] (keyToBytes32 ck.key))
    (fun _ => Nat.le_refl _) (fun p => hhmac p.1 p.2)
  have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_empty symAddr protoChainKeyMsgKeys_ccTable stackOf)
      rfl (Nat.le_refl _)
      (fun rb => by
        dsimp only [hmacSha256Spec, aapcs64GprVals]
        refine AtomSep.pure_sepConj_elim_left fun ⟨h2, h3, h4, hdst, hkptr, hck⟩ => ?_
        refine pure_sepConj_intro_left
          ⟨rfl, rfl, by simpa using h2, h3, by simpa [hkey32] using h4,
            hdst, by simpa using hkptr, by decide, by simpa [hkey32] using hck,
            by simp [hkey32]⟩ Entails.rfl)
      (fun _ _ => Entails.rfl) hHmacOk
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr hExt0
      (sym := 1) (ccId := 2) (nArgs := 0) (nRets := 0)
      (abiSpec := rustNoAllocShimSpec)
      (preFn := fun _ => emp) (postFn := fun _ _ => emp)
      rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr hExt1
      (sym := 2) (ccId := 3) (nArgs := 2) (nRets := 1)
      rfl (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) halloc
  let P : MidProg := MidProg.add MidProg.empty 4
    { fn := bug18MsgKeys_l2, cc := 0,
      abPred := FrameChunksAbLayout 80 protoChainKeyMsgKeys_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    (arm64ProgLinked_empty hExtSound).add rfl fun envCtx _ _ _ hEnvCalls => by
      have hBoth := Bool.and_eq_true_iff.mp bug18MsgKeys_atom_no_tpidr_ok
      refine abiLowerSoundTermNoTpidrWith_raiseFn
        (arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit bug18MsgKeysAtom pl ctx
          protoChainKeyMsgKeys_ccTable protoChainKeyMsgKeys_cc protoChainKeyMsgKeys_hints
          bug18MsgKeys_l1 envCtx (max 5120 m.mallocStackNeed) (fun d => stackOf d.sym) rfl
          (fun _ h => h) hcode
          (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers hnoVen))
          hBoth.1 hBoth.2
          (by
            intro d hd; simp [protoChainKeyMsgKeys_hints] at hd
            rcases hd with rfl | rfl | rfl | rfl <;> simp [stackOf])
          (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
            intro d hd; simp [protoChainKeyMsgKeys_hints] at hd
            rcases hd with rfl | rfl | rfl | rfl <;>
              simp [symAddr, ext, ext1, ext0, Arm64EnvCtx.empty,
                LinkPlacement.isUndefWeakTarget,
                VerifiedLibraries.RustStd.rustAllocSym,
                VerifiedLibraries.RustStd.rustNoAllocShimSym])))
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun sret xs =>
    match xs with
    | [a0] =>
      ⌜a0 = ckPtr ∧ sret = sretPtr ∧
        sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 88 ≤ 2 ^ 64 ∧
        mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗
      ChainKeyAt ckPtr dqCk ck ∗ ptsToUninit sretPtr 88 ∗ m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : BitVec 64 → List (BitVec 64) → SepProp := fun _ _ =>
    ∃ₛ pa', ∃ₛ sa',
      ⌜physAvail - mallocPhysCost 32 ≤ pa' ∧
        slotsAvail - mallocSlotsCost 32 ≤ sa'⌝ ∗
      MessageKeyGeneratorOwn m.Block sretPtr .full (bug18MessageKeys F ck) ∗
      ChainKeyAt ckPtr dqCk ck ∗
      m.Heap pa' sa'
  refine abiCallOk_of_wpProgCall_sret_first (P := P) (ext := ext) (tp := 0#64)
    (sym := 4) (ccId := 0) (nArgs := 1) hLinked rfl hstack
    preFn postFn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro sret xs hlen
  match xs with
  | [a0] =>
    dsimp only [preFn]
    refine Entails.trans (by sep_perm :
      _ ⊢ ⌜a0 = ckPtr ∧ sret = sretPtr ∧
            sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 88 ≤ 2 ^ 64 ∧
            mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗
          ctx ∗ ChainKeyAt ckPtr dqCk ck ∗ ptsToUninit sretPtr 88 ∗ m.Heap physAvail slotsAvail) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨ha0, hsret, hsretAl, hsretBnd, hpa, hsa⟩ => ?_
    subst ha0 hsret
    prog_alloca_split sret into [4, 4, 28, 52]
    prog_materialize (sret + 4#64); intro pad4 hp4
    prog_materialize (sret + 36#64); intro tail52 ht52
    prog_inline
    intro ab hAb
    have hab01 : ab 0 + 60#64 = ab 1 + 4#64 := bug18MsgKeys_ab01 hAb
    rw [bug18MsgKeys_l2_allocas]
    dsimp only [postFn, ChainKeyAt, midAllocaRes,
      ProofLib.Core.V5.midAllocaResAux, ProofLib.V4.AllocaSlot.size,
      AtomSep.IPM.instIpmLogicAtomSep]
    refine Entails.trans (by sep_cancel :
      _ ⊢ ⌜a0.toNat + 36 ≤ 2 ^ 64⌝ ∗
          ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
          ⌜(ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗
          ptsTo a0 dqCk (keyToBytes32 ck.key) ∗
          ptsToU32 (a0 + 32#64) dqCk ck.index ∗
          ptsToUninit sret 4 ∗ ptsTo (sret + 4#64) .full pad4 ∗
          ptsToUninit (sret + 8#64) 28 ∗ ptsTo (sret + 36#64) .full tail52 ∗
          m.Heap physAvail slotsAvail ∗
          ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 1) 8) ?_
    refine AtomSep.pure_sepConj_elim_left fun hCkPure =>
      AtomSep.pure_sepConj_elim_left fun hAb0Pure =>
      AtomSep.pure_sepConj_elim_left fun hAb1Pure => ?_
    have hAb01Bnd : (ab 0 + 60#64).toNat + 1 ≤ 2 ^ 64 := by rw [hab01]; bv_omega
    prog_alloca_split (ab 1) into [4, 1, 3]
    rw [← hab01]
    prog_steps_block
    rw [show Val.encodeLE ProofLib.V4.MemW.w8 (Val.int ProofLib.V4.W.w8 1#8) =
      [0x01#8] from rfl]
    prog_ext_call! => _hret
    · exact ⟨rfl, rfl, rfl, hAb0Pure, hAb01Bnd, by omega⟩
    prog_steps_block
    prog_ext_call! => _
    prog_steps_block
    prog_ext_call! => newBuf
    rw [sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun ⟨hnewNe, _, _, hnewBnd⟩ => ?_
    rw [show (32#64 : BitVec 64).toNat = 32 from rfl] at hnewBnd ⊢
    prog_steps_block
    prog_branch_false
    rw [ptsTo_split32_2Q (ab 0) .full _ hseed32]
    prog_alloca_split newBuf into [16, 16]
    prog_alloca_split (sret + 8#64) into [8, 8, 8, 4]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block
    rw [← ptsTo_split32_2Q (ab 0) .full _ hseed32]
    dsimp only [Val.encodeLE, matchGprList, MessageKeyGeneratorOwn, bug18MessageKeys,
      messageKeySeed, ChainKeyAt]
    have hmerge :
        (ptsTo newBuf .full (leBytes128 (word128OfBytesLE (hmacWith F [0x01#8] (keyToBytes32 ck.key)) 0)) ∗
         ptsTo (newBuf + 16#64) .full (leBytes128 (word128OfBytesLE (hmacWith F [0x01#8] (keyToBytes32 ck.key)) 16))) =
        ptsTo newBuf .full (hmacWith F [0x01#8] (keyToBytes32 ck.key)) :=
      (ptsTo_split32_2Q newBuf .full _ hseed32).symm
    have htag : ptsTo sret .full (leBytes32 1#32) = ptsToU32 sret .full 1#32 := rfl
    have hcap : ptsTo (sret + 8#64) .full (leBytes64 32#64) = ptsToU64 (sret + 8#64) .full 32#64 := rfl
    have hptr : ptsTo (sret + 16#64) .full (leBytes64 newBuf) = ptsToU64 (sret + 16#64) .full newBuf := rfl
    have hlen64 : ptsTo (sret + 24#64) .full (leBytes64 32#64) = ptsToU64 (sret + 24#64) .full 32#64 := rfl
    have hctr : ptsTo (sret + 32#64) .full (leBytes32 ck.index) = ptsToU32 (sret + 32#64) .full ck.index := rfl
    sep_rw [hmerge, htag, hcap, hptr, hlen64, hctr,
      AtomSep.ptsTo_uninit_of_full (ab 0) (hmacWith F [0x01#8] (keyToBytes32 ck.key)),
      AtomSep.ptsTo_uninit_of_full (ab 0 + 60#64) [0x01#8]]
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    rw [hseed32, show ([0x01#8] : List (BitVec 8)).length = 1 from rfl]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hAb0Pure
      (sepConj_mono_right _ (pure_sepConj_intro_left hAb1Pure Entails.rfl))))
    refine Entails.trans ?_ (sepConj_mono_right _
      (sepExists_intro _ (physAvail - mallocPhysCost 32)))
    refine Entails.trans ?_ (sepConj_mono_right _
      (sepExists_intro _ (slotsAvail - mallocSlotsCost 32)))
    refine Entails.trans ?_ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
      (sepExists_intro _ pad4)))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
      (sepExists_intro _ tail52)))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨hsretAl, hsretBnd, hp4, ht52⟩ Entails.rfl)))
    have hvec := pack_rustVecU8_tight32 m.Block (sret + 8#64) newBuf
      (hmacWith F [0x01#8] (keyToBytes32 ck.key)) hseed32
      (by bv_omega) hnewNe hnewBnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hvec
    have hck : (ptsTo a0 dqCk (keyToBytes32 ck.key) ∗
        ptsToU32 (a0 + 32#64) dqCk ck.index) ⊢
        (⌜a0.toNat + 36 ≤ 2 ^ 64⌝ ∗ ptsTo a0 dqCk (keyToBytes32 ck.key) ∗
          ptsToU32 (a0 + 32#64) dqCk ck.index) :=
      pure_sepConj_intro_left hCkPure Entails.rfl
    sep_rw [hck, hvec]; sep_perm

theorem bug18_next_chain_key_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
    (pa sa stackNeed : Nat) (hstack : 5200 ≤ stackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded bug18NextCkAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug18NextCkAtom.id off = none)
    (hhmac : ∀ dst kptr,
      AbiCallOk onExit
        (pl.atomAddr
          LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId)
        ctx
        (hmacSha256Spec F (heap pa sa) dst kptr ckPtr
          .full dqCk [chainKeySeed] (keyToBytes32 ck.key))) :
    AbiCallOk onExit (pl.atomAddr bug18NextCkAtom.id) ctx
      (bug18NextCkCallSpec F heap ckPtr sretPtr dqCk ck pa sa stackNeed) := by
  have hkey32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  have hnext32 : (hmacWith F [chainKeySeed] (keyToBytes32 ck.key)).length = 32 :=
    hmacWith_length F [chainKeySeed] (keyToBytes32 ck.key)
  let symAddr : SymId → BitVec 64 := fun s =>
    match s with
    | 0 => pl.atomAddr
        LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId
    | 1 => pl.atomAddr
        LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_321AtomId
    | 2 => pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow"
    | 3 => pl.atomAddr bug18NextCkAtom.id
    | _ => 0#64
  let stackOf : SymId → Nat := fun s =>
    match s with
    | 0 => 5120
    | 2 => 0
    | 3 => 5200
    | _ => 0
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr protoChainKeyNext_ccTable).withCall 0 1
      (mkV4GprSpec 1 5 1
        (fun xs => match xs with
          | [dst, kptr, klen, dptr, dlen] =>
            ⌜klen = 1#64 ∧ dptr = ckPtr ∧ dlen = 32#64 ∧
              dst.toNat + 32 ≤ 2 ^ 64 ∧ kptr.toNat + 1 ≤ 2 ^ 64 ∧ ckPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
            ptsToUninit dst 32 ∗ ptsTo kptr .full [chainKeySeed] ∗
            ptsTo ckPtr dqCk (keyToBytes32 ck.key) ∗ heap pa sa
          | _ => ⌜False⌝)
        (fun xs _ => match xs with
          | [dst, kptr, _, _, _] =>
            ptsTo dst .full (hmacWith F [chainKeySeed] (keyToBytes32 ck.key)) ∗
            ptsTo kptr .full [chainKeySeed] ∗
            ptsTo ckPtr dqCk (keyToBytes32 ck.key) ∗ heap pa sa
          | _ => ⌜False⌝))
  have hHmacOk := abiCallOk_param (α := BitVec 64 × BitVec 64) 5120
    (fun rb => (rb.x0, rb.x1))
    (fun p => hmacSha256Spec F (heap pa sa) p.1 p.2 ckPtr .full dqCk
      [chainKeySeed] (keyToBytes32 ck.key))
    (fun _ => Nat.le_refl _) (fun p => hhmac p.1 p.2)
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_empty symAddr protoChainKeyNext_ccTable stackOf)
      rfl (Nat.le_refl _)
      (fun rb => by
        dsimp only [hmacSha256Spec, aapcs64GprVals]
        refine AtomSep.pure_sepConj_elim_left fun ⟨h2, h3, h4, hdst, hkptr, hck⟩ => ?_
        refine pure_sepConj_intro_left
          ⟨rfl, rfl, by simpa using h2, h3, by simpa [hkey32] using h4,
            hdst, by simpa using hkptr, by decide, by simpa [hkey32] using hck,
            by simp [hkey32]⟩ Entails.rfl)
      (fun _ _ => Entails.rfl) hHmacOk
  let P : MidProg := MidProg.add MidProg.empty 3
    { fn := bug18NextCk_l2, cc := 0,
      abPred := FrameChunksAbLayout 80 protoChainKeyNext_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    (arm64ProgLinked_empty hExtSound).add rfl fun envCtx hSym _ _ hEnvCalls => by
      have hBoth := Bool.and_eq_true_iff.mp bug18NextCk_atom_no_tpidr_ok
      refine abiLowerSoundTermNoTpidrWith_raiseFn
        (arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit bug18NextCkAtom pl ctx
          protoChainKeyNext_ccTable protoChainKeyNext_cc protoChainKeyNext_hints
          bug18NextCk_l1 envCtx 5120 (fun d => stackOf d.sym) rfl
          (fun _ h => h) hcode
          (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers hnoVen))
          hBoth.1 hBoth.2
          (by intro d hd; simp [protoChainKeyNext_hints] at hd; rcases hd with rfl | rfl <;> simp [stackOf])
          (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
            intro d hd; simp [protoChainKeyNext_hints] at hd
            rcases hd with rfl | rfl <;>
              simp [symAddr, ext, Arm64EnvCtx.empty, LinkPlacement.isUndefWeakTarget]))
          (hSyms := by
            intro d hd; simp [protoChainKeyNext_hints] at hd; subst hd
            simp [hSym, symAddr, ext, Arm64EnvCtx.empty]))
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun sret xs =>
    match xs with
    | [a0] =>
      ⌜a0 = ckPtr ∧ sret = sretPtr ∧
        ck.index ≠ BitVec.allOnes 32 ∧ sretPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗
      ChainKeyAt ckPtr dqCk ck ∗ ptsToUninit sretPtr 36 ∗ heap pa sa
    | _ => ⌜False⌝
  let postFn : BitVec 64 → List (BitVec 64) → SepProp := fun _ _ =>
    ChainKeyAt ckPtr dqCk ck ∗
    ChainKeyAt sretPtr .full (bug18NextChainKey F ck) ∗
    heap pa sa
  refine abiCallOk_of_wpProgCall_sret_first (P := P) (ext := ext) (tp := 0#64)
    (sym := 3) (ccId := 0) (nArgs := 1) hLinked rfl hstack
    preFn postFn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro sret xs hlen
  match xs with
  | [a0] =>
    prog_inline
    intro ab _hAb
    rw [bug18NextCk_l2_allocas]
    dsimp only [preFn, postFn, ChainKeyAt, midAllocaRes,
      ProofLib.Core.V5.midAllocaResAux, ProofLib.V4.AllocaSlot.size,
      AtomSep.IPM.instIpmLogicAtomSep]
    refine Entails.trans (by sep_cancel :
      _ ⊢ ⌜a0 = ckPtr ∧ sret = sretPtr ∧
            ck.index ≠ BitVec.allOnes 32 ∧ sretPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗
          ⌜ckPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗
          ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗
          ptsTo ckPtr dqCk (keyToBytes32 ck.key) ∗
          ptsToU32 (ckPtr + 32#64) dqCk ck.index ∗
          ptsToUninit sretPtr 36 ∗ heap pa sa ∗ ptsToUninit (ab 0) 48) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨ha0, hsret, hidxNe, hsret36⟩ =>
      AtomSep.pure_sepConj_elim_left fun hCkPure =>
      AtomSep.pure_sepConj_elim_left fun hAbPure => ?_
    subst ha0 hsret
    prog_alloca_split (ab 0) into [12, 32, 1, 3]
    prog_steps_block
    rw [show Val.encodeLE ProofLib.V4.MemW.w8 (Val.int ProofLib.V4.W.w8 2#8) =
      [chainKeySeed] from rfl]
    prog_ext_call! => _hret
    · exact ⟨rfl, rfl, rfl, by bv_omega, by bv_omega, by omega⟩
    prog_steps_block
    prog_branch_false
    rw [ptsTo_split32_2Q (ab 0 + 12#64) .full _ hnext32]
    prog_alloca_split sret into [16, 16, 4]
    prog_steps_block
    rw [← ptsTo_split32_2Q (ab 0 + 12#64) .full _ hnext32]
    dsimp only [Val.encodeLE, matchGprList, bug18NextChainKey]
    rw [keyToBytes32_bytesToKey32 hnext32]
    have hmerge :
        (ptsTo sret .full (leBytes128 (word128OfBytesLE (hmacWith F [chainKeySeed] (keyToBytes32 ck.key)) 0)) ∗
         ptsTo (sret + 16#64) .full (leBytes128 (word128OfBytesLE (hmacWith F [chainKeySeed] (keyToBytes32 ck.key)) 16))) =
        ptsTo sret .full (hmacWith F [chainKeySeed] (keyToBytes32 ck.key)) :=
      (ptsTo_split32_2Q sret .full _ hnext32).symm
    have hsret32 :
        ptsTo (sret + 32#64) .full (leBytes32 (ck.index + 1#32)) =
        ptsToU32 (sret + 32#64) .full (ck.index + 1) := rfl
    sep_rw [hmerge, hsret32,
      AtomSep.ptsTo_uninit_of_full (ab 0 + 12#64) (hmacWith F [chainKeySeed] (keyToBytes32 ck.key)),
      AtomSep.ptsTo_uninit_of_full (ab 0 + 44#64) [chainKeySeed]]
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    rw [hnext32, show ([chainKeySeed] : List (BitVec 8)).length = 1 from rfl]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hAbPure Entails.rfl))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
      (pure_sepConj_intro_left hCkPure Entails.rfl)))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
      (pure_sepConj_intro_left hsret36 Entails.rfl))))
    sep_perm

/-! ## 5. Panic Contract for `Bug18` `ChainKey::next_chain_key` (`u32::MAX`) -/

section PanicLoc

open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  CliPanicLocContracts PANIC_HOOK_STACK PanicConstLocationCtx
)
open LibsignalBinary.Proofs.Cli.SpqrSend1a (chainKeyNextChainKeyPanicSpec)
open LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux (
  panicConstAddAt_of_loc' reaches_false_of_call
)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom
  rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId
)

attribute [local simp]
  LibsignalBinary.Proofs.Protocol.CryptoHmac.hmacSha256Spec_frameX16
  LibsignalBinary.Proofs.Protocol.CryptoHmac.hmacSha256Spec_frameX30
  LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.panicConstAtSpec_frameX16
  LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.panicConstAtSpec_frameX30

/-- Location-aware `AbiCallOk` overflow panic contract for `bug18NextCkAtom`
at `ck.index = u32::MAX`, targeting `SpqrSend1a.chainKeyNextChainKeyPanicSpec`. -/
theorem bug18_next_chain_key_panic_loc_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp}
    (F : ShaCompress) (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac)
    (ck : ChainKey) (abortPre : SepProp) (pa sa stackNeed : Nat)
    (hstack : 80 + PANIC_HOOK_STACK ≤ stackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded bug18NextCkAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug18NextCkAtom.id off = none)
    (hloc321 : ctx ⊢ PanicConstLocationCtx
      (Arm64.Process.bytesOfString "attempt to add with overflow")
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom.id))
    (hhmac : ∀ dst kptr,
      AbiCallOk onExit (pl.atomAddr rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId) ctx
        (hmacSha256Spec F (heap pa sa) dst kptr ckPtr .full dqCk [chainKeySeed] (keyToBytes32 ck.key)))
    (hp : CliPanicLocContracts onExit pl ctx heap abortPre) :
    AbiCallOk onExit (pl.atomAddr bug18NextCkAtom.id) ctx
      (chainKeyNextChainKeyPanicSpec heap ckPtr sretPtr dqCk ck abortPre pa sa stackNeed) := by
  have hstk0 : 80 + Nat.max 5120 PANIC_HOOK_STACK ≤ stackNeed := by
    change 80 + max 5120 16384 ≤ stackNeed
    dsimp only [PANIC_HOOK_STACK] at hstack; omega
  refine AbiCallOk.conseq
    (spec := chainKeyNextChainKeyPanicSpec heap ckPtr sretPtr dqCk ck abortPre pa sa
      (80 + Nat.max 5120 PANIC_HOOK_STACK))
    hstk0 (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  have hven34 := hnoVen 0x34; have hven70 := hnoVen 0x70
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [chainKeyNextChainKeyPanicSpec]
  refine LibsignalBinary.Proofs.Protocol.SessionClone0.reaches_pure_4th
    fun ⟨hx0, hx8, hidxMax, _⟩ => ?_
  subst hx0 hx8
  conv => enter [3]; conv in ChainKeyAt _ _ _ => unfold ChainKeyAt
  refine AtomSep.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rb0.x0.toNat + 36 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ AtomSep.regsOwn rb0 ∗
        AtomSep.StackBelow rb0.sp (80 + Nat.max 5120 PANIC_HOOK_STACK) ∗
        ptsToUninit rb0.x8 36 ∗ ptsTo rb0.x0 dqCk (keyToBytes32 ck.key) ∗
        ptsToU32 (rb0.x0 + 0x20#64) dqCk ck.index ∗ heap pa sa ∗ abortPre)))
    (AtomSep.Reaches.pure_left fun _ => ?_)
  have hkey32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  have hkey32_bv : BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) =
      BitVec.ofNat 64 (keyToBytes32 ck.key).length := by rw [hkey32]; rfl
  have hseed1_bv : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) =
      BitVec.ofNat 64 ([chainKeySeed] : List (BitVec 8)).length := rfl
  sym_stack_alloc 80; sym_steps
  rw [show (rb0.sp - 80#64) + 48#64 - 4#64 = (rb0.sp - 80#64) + 44#64 by bv_omega]
  conv in AtomSep.regsOwn _ => rw [hkey32_bv, hseed1_bv]
  sym_call (hhmac ((rb0.sp - 80#64) + 12#64) ((rb0.sp - 80#64) + 44#64))
  sym_steps; sym_branch hbr_ovf
  · sym_steps
    sym_call (panicConstAddAt_of_loc' hloc321
      (stackNeed := Nat.max 5120 PANIC_HOOK_STACK) (Nat.le_max_right _ _) hp)
    exact reaches_false_of_call
  · exfalso; rw [hidxMax] at hbr_ovf; exact Bool.noConfusion hbr_ovf

end PanicLoc

end BugInjection.Proofs.Computational.Tier1a.Bug18ChainKey
