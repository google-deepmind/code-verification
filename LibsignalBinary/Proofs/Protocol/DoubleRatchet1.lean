/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5FindRecvChainKeyDecomp
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `RatchetState::find_receiver_chain_key` (`Protocol.DoubleRatchet1`)

Re-exports `Protocol.DoubleRatchet1a` (`P113`) and proves `0-sorry` ProofLib V5 (`MidProg`)
`AbiCallOk` contracts for `RatchetState::find_receiver_chain_key` (`P112`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.DoubleRatchet1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent
  Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add sepExists_intro pure_sepConj_intro_left
  emp_sepConj sepConj_assoc sepConj_mono_left bupd_intro
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (FnSpecAt fnSpecAt_iff_abiCallOk atomVeneersLoaded_of_noVeneers)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (PublicKey ChainKey ReceiverChain RatchetState)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx ProtocolMergedRoCtx
  maxLogLevelFilterSym subtleBlackBoxDalekSym
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolFindRecvChainCtx)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolFmtAndErrRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own PublicKeyAt ChainKeyAt
  ProtoChainData ProtoChainOwn OptProtoChainKeyOwn VecProtoChainOwn RatchetStateOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  subtleBlackBoxU8Spec publicKeyEqSym publicKeyDeserializeSym
  publicKeyEqSpec publicKeyDeserializeSpec
  public_key_eq_sym_ok public_key_deserialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp ofNat64_add_one_ne_zero mul_104_bv
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  findRecvChainIdxAtom ratchetFindRecvChainKeyAtom ratchetConsumeMessageKeyAtom
  ratchetFindRecvChainKeySym ratchetConsumeMessageKeySym
  FindRecvChainKeyResultOwn ConsumeMessageKeyResultOwn
  publicKey_deserialize_serialize protoChainSliceOwn_split findIdx_lt_length
  intro_ro_atom FindIdxRetRegs findReceiverChainIndexSpec
  find_receiver_chain_index_of_curve find_receiver_chain_index_atom_ok
)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_273Atom
)
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open GeneratedLean.VDec.ProtoV5FindRecvChainKeyDecomp (
  protoFindRecvChainKey_cc protoFindRecvChainKey_ccTable
  protoFindRecvChainKey_hints protoFindRecvChainKey_l2
  protoFindRecvChainKey_lowerSoundWith
)

public section

export LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  findRecvChainIdxAtom ratchetFindRecvChainKeyAtom ratchetConsumeMessageKeyAtom
  ratchetFindRecvChainKeySym ratchetConsumeMessageKeySym
)
export LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  FindRecvChainKeyResultOwn ConsumeMessageKeyResultOwn
  publicKey_deserialize_serialize protoChainSliceOwn_split findIdx_lt_length
)
export LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  intro_ro_atom FindIdxRetRegs findReceiverChainIndexSpec
  findReceiverChainIndexSpec_frameX16 findReceiverChainIndexSpec_frameX30
)
export LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  find_receiver_chain_index_of_curve find_receiver_chain_index_atom_ok
)

/-- `RatchetState::find_receiver_chain_key(rs @ x0, theirEk @ x1, sret @ x8 : 40 B)`
(`rfl`-identical to `Cli.ExtDepsProtocol3.ratchetFindRecvChainKeySpec`). -/
@[expose] def ratchetFindRecvChainKeySpec (block : BitVec 64 → Nat → SepProp)
    (sretPtr rsPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = rsPtr ∧ rb.x1 = theirEkPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 40 ∗
    RatchetStateOwn block rsPtr dqRs rs ∗
    PublicKeyAt theirEkPtr dqEk theirEk
  post := fun _ _ =>
    FindRecvChainKeyResultOwn sretPtr (rs.findReceiverChainKey theirEk).toOption ∗
    RatchetStateOwn block rsPtr dqRs rs ∗
    PublicKeyAt theirEkPtr dqEk theirEk

#derive_abi_frames ratchetFindRecvChainKeySpec

theorem list_len32_expand {bs : List (BitVec 8)} (h : bs.length = 32) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8,
      bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
            b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩

end

private def findRecvCkSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr findRecvChainIdxAtom.id
  | 1 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.id
  | 2 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_273Atom.id
  | 3 => pl.atomAddr ratchetFindRecvChainKeyAtom.id
  | _ => 0#64

private def findIdxV4Spec (block : BitVec 64 → Nat → SepProp)
    (theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rcs : List ReceiverChain) (theirEk : PublicKey) : V4CallSpec SepProp where
  cc := 1
  pre := fun args => match args with
    | [Val.int .w64 bufPtr, Val.int .w64 lenVal, Val.int .w64 ekPtr] =>
        ⌜lenVal = BitVec.ofNat 64 rcs.length ∧ ekPtr = theirEkPtr ∧
          104 * rcs.length < 2 ^ 63 ∧
          (rcs.length = 0 ∨ bufPtr.toNat + 104 * rcs.length ≤ 2 ^ 64)⌝ ∗
        DefsLayout.ProtoChainSliceOwn block bufPtr dqRs (rcs.map .ofReceiverChain) ∗
        PublicKeyAt theirEkPtr dqEk theirEk
    | _ => ⌜False⌝
  post := fun args rets => match args, rets with
    | [Val.int .w64 bufPtr, _, _], [Val.int .w64 rTag, Val.int .w64 rIdx] =>
        ⌜match rcs.findIdx? (fun c => c.senderRatchetKey == theirEk) with
          | none => rTag = 0#64
          | some idx => rTag = 1#64 ∧ rIdx = BitVec.ofNat 64 idx⌝ ∗
        DefsLayout.ProtoChainSliceOwn block bufPtr dqRs (rcs.map .ofReceiverChain) ∗
        PublicKeyAt theirEkPtr dqEk theirEk
    | _, _ => ⌜False⌝

private def findRecvCkExt (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rcs : List ReceiverChain) (theirEk : PublicKey) : Arm64EnvCtx :=
  ProofLib.Arm64.V5.Arm64EnvCtx.withCall
    (Arm64EnvCtx.empty (findRecvCkSymAddr pl) protoFindRecvChainKey_ccTable)
    0 1 (findIdxV4Spec block theirEkPtr dqRs dqEk rcs theirEk)

private def findRecvCkFn : MidFn :=
  { fn := protoFindRecvChainKey_l2
    cc := 0
    abPred := FrameChunksAbLayout protoFindRecvChainKey_hints.frameSize protoFindRecvChainKey_hints.chunks }

private def findRecvCkProg : MidProg :=
  MidProg.add MidProg.empty 3 findRecvCkFn

private def findRecvCkV4Spec (block : BitVec 64 → Nat → SepProp)
    (sretPtr rsPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) : V4CallSpec SepProp where
  cc := 0
  pre := fun args => match args with
    | [Val.int .w64 a8, Val.int .w64 a0, Val.int .w64 a1] =>
        ⌜a8 = sretPtr ∧ a0 = rsPtr ∧ a1 = theirEkPtr ∧
          sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
        ptsToUninit sretPtr 40 ∗
        RatchetStateOwn block rsPtr dqRs rs ∗
        PublicKeyAt theirEkPtr dqEk theirEk
    | _ => ⌜False⌝
  post := fun _ _ =>
    FindRecvChainKeyResultOwn sretPtr (rs.findReceiverChainKey theirEk).toOption ∗
    RatchetStateOwn block rsPtr dqRs rs ∗
    PublicKeyAt theirEkPtr dqEk theirEk

private theorem findRecvCk_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (theirEkPtr : BitVec 64)
    (dqRs dqEk : Dfrac) (rcs : List ReceiverChain) (theirEk : PublicKey)
    (stackNeed : Nat) (hstack : 464 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hpkEq : ∀ ptrA ptrB dqA dqB pkA pkB,
      AbiCallOk onExit (pl.symAddr publicKeyEqSym) ctx
        (publicKeyEqSpec ptrA ptrB dqA dqB pkA pkB))
    (hpkDeser : ∀ sretPtr slicePtr dqSlice bs,
      AbiCallOk onExit (pl.symAddr publicKeyDeserializeSym) ctx
        (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs)) :
    Arm64ProgLinked onExit ctx findRecvCkProg
      (findRecvCkExt pl block theirEkPtr dqRs dqEk rcs theirEk)
      (fun s => if s = 0 then stackNeed - 80 else stackNeed) .sysv := by
  have hExt : Arm64ExtSound onExit ctx (findRecvCkExt pl block theirEkPtr dqRs dqEk rcs theirEk)
      (fun s => if s = 0 then stackNeed - 80 else stackNeed) .sysv := by
    refine arm64ExtSound_withCall
      (arm64ExtSound_empty (findRecvCkSymAddr pl) protoFindRecvChainKey_ccTable _)
      (cc := aapcs64CallConv 3 2 0 0 false)
      (sig := AtomSep.ABI.V2.CallSig.c 3 2 (stackNeed - 80) .sysv) rfl rfl ?_
    rw [fnSpecAt_iff_abiCallOk,
      V4CallSpec.toCallSpec_toAbiSpec_eq (cc := aapcs64CallConv 3 2 0 0 false)
        (stackNeed := stackNeed - 80) (flavor := .sysv)
        (sig := AtomSep.ABI.V2.CallSig.c 3 2 (stackNeed - 80) .sysv) rfl _]
    change AbiCallOk onExit (pl.atomAddr findRecvChainIdxAtom.id) ctx _ .sysv
    rw [AbiCallOk.def_iff]; intro rb cap hsp hcap
    have hreach := (AbiCallOk.def_iff.mp
      (find_receiver_chain_index_of_curve block rb.x0 theirEkPtr dqRs dqEk rcs theirEk
        hpl hfind hro hpkEq hpkDeser)) rb cap hsp
      (by dsimp only [V4CallSpec.toAbiSpec] at hcap; dsimp only [findReceiverChainIndexSpec]; omega)
    refine AtomSep.Reaches.conseq ?_ ?_ hreach
    · refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_))
      change (⌜rb.x1 = BitVec.ofNat 64 rcs.length ∧ rb.x2 = theirEkPtr ∧
        104 * rcs.length < 2 ^ 63 ∧ (rcs.length = 0 ∨ rb.x0.toNat + 104 * rcs.length ≤ 2 ^ 64)⌝ ∗ _) ⊢ _
      exact AtomSep.pure_sepConj_elim_left fun ⟨hx1, hx2, hlen, hbuf⟩ =>
        pure_sepConj_intro_left ⟨rfl, hx1, hx2, hlen, hbuf⟩ Entails.rfl
    · intro pc'
      refine AtomSep.sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' => ?_)
      refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_))
      change (⌜FindIdxRetRegs rb' _⌝ ∗ _) ⊢ (⌜match rcs.findIdx? (fun c => c.senderRatchetKey == theirEk) with
        | none => rb'.x0 = 0#64 | some idx => rb'.x0 = 1#64 ∧ rb'.x1 = BitVec.ofNat 64 idx⌝ ∗ _)
      cases rcs.findIdx? (fun c => c.senderRatchetKey == theirEk) <;> exact Entails.rfl
  have hcode : ctx ⊢ CodeAtomLoaded ratchetFindRecvChainKeyAtom pl :=
    Entails.trans hfind (by unfold ProtocolFindRecvChainCtx; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded ratchetFindRecvChainKeyAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (cc := protoFindRecvChainKey_cc) rfl ?_
  intro envCtx hSym _ _ hCalls
  refine arm64NoTpidrWith_mono_stackNeed
    (by dsimp only [protoFindRecvChainKey_hints]; simp only [OfNat.ofNat_ne_zero, ↓reduceIte]; omega)
    (protoFindRecvChainKey_lowerSoundWith onExit pl ctx envCtx (stackNeed - 80)
      (fun _ => stackNeed - 80) hcode hven (fun _ _ => Nat.le_refl _) ?_ ?_)
  · intro desc calleeCc sig spec hmem hcc hsig hcall
    simp only [protoFindRecvChainKey_hints, List.mem_singleton] at hmem; subst hmem
    refine ⟨rfl, ?_⟩
    have haddr : pl.resolveTarget (.atom findRecvChainIdxAtom.id 0) 0 =
        (findRecvCkExt pl block theirEkPtr dqRs dqEk rcs theirEk).symAddr 0 := by
      simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, findRecvCkExt,
        ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, findRecvCkSymAddr]
    change ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.atom findRecvChainIdxAtom.id 0) 0) _
    rw [haddr]; exact hCalls 0 1 calleeCc sig spec hcc hsig hcall
  · intro desc hmem; rw [hSym]
    simp only [protoFindRecvChainKey_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;>
      simp [findRecvCkExt, ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty,
        findRecvCkSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase] <;> rfl

private theorem ptsTo_merge {dq : Dfrac} (p1 p2 : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (hp : p1 + BitVec.ofNat 64 bs1.length = p2) (hb : bs1.length + bs2.length ≤ 2 ^ 64) :
    (ptsTo p1 dq bs1 ∗ ptsTo p2 dq bs2) = ptsTo p1 dq (bs1 ++ bs2) := by
  subst hp; exact (ptsTo_append hb).symm

private theorem ck32_split (p : BitVec 64) (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    ptsTo p dq
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] =
    (ptsTo p dq [b0, b1, b2, b3] ∗ ptsTo (p + 4#64) dq [b4, b5] ∗ ptsTo (p + 6#64) dq [b6] ∗
      ptsTo (p + 7#64) dq [b7, b8, b9, b10, b11, b12, b13, b14] ∗
      ptsTo (p + 15#64) dq [b15, b16, b17, b18, b19, b20, b21, b22] ∗
      ptsTo (p + 23#64) dq [b23, b24, b25, b26, b27, b28, b29, b30] ∗
      ptsTo (p + 31#64) dq [b31]) := by
  symm
  rw [ptsTo_merge (p + 23#64) (p + 31#64) _ _ (by simp) (by simp),
      ptsTo_merge (p + 15#64) (p + 23#64) _ _ (by simp) (by simp),
      ptsTo_merge (p + 7#64) (p + 15#64) _ _ (by simp) (by simp),
      ptsTo_merge (p + 6#64) (p + 7#64) _ _ (by simp) (by simp),
      ptsTo_merge (p + 4#64) (p + 6#64) _ _ (by simp) (by simp),
      ptsTo_merge p (p + 4#64) _ _ (by simp) (by simp)]; rfl

private theorem le64_w64_8 (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8) :
    leBytes64 (word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0) = [x0, x1, x2, x3, x4, x5, x6, x7] := by
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := [x0, x1, x2, x3, x4, x5, x6, x7]) (off := 0) (by simp)]; rfl

private theorem w64_lo32_8 (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8) :
    leBytes32 (BitVec.truncate 32 (word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0)) = [x0, x1, x2, x3] := by
  have h := le64_w64_8 x0 x1 x2 x3 x4 x5 x6 x7; generalize word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0 = w at h ⊢
  simp only [leBytes64, leBytes32, List.cons.injEq, and_true] at h ⊢; rcases h with ⟨rfl, rfl, rfl, rfl, _, _, _, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_solve

private theorem w64_b4_8 (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8) :
    BitVec.truncate 8 (word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0 >>> 32) = x4 := by
  have h := le64_w64_8 x0 x1 x2 x3 x4 x5 x6 x7; generalize word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0 = w at h ⊢
  simp only [leBytes64, List.cons.injEq, and_true] at h; rcases h with ⟨_, _, _, _, rfl, _, _, _⟩; bv_solve

private theorem w64_b56_8 (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8) :
    leBytes16 (BitVec.truncate 16 (word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0 >>> 40)) = [x5, x6] := by
  have h := le64_w64_8 x0 x1 x2 x3 x4 x5 x6 x7; generalize word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0 = w at h ⊢
  simp only [leBytes64, leBytes16, List.cons.injEq, and_true] at h ⊢; rcases h with ⟨_, _, _, _, _, rfl, rfl, _⟩
  refine ⟨?_, ?_⟩ <;> bv_solve

private theorem w64_b7_8 (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8) :
    BitVec.truncate 8 (BitVec.truncate 32 (word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0 >>> 40) >>> 16) = x7 := by
  have h := le64_w64_8 x0 x1 x2 x3 x4 x5 x6 x7; generalize word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0 = w at h ⊢
  simp only [leBytes64, List.cons.injEq, and_true] at h; rcases h with ⟨_, _, _, _, _, _, _, rfl⟩; bv_solve

private theorem w64_ins32_4 (x0 x1 x2 x3 : BitVec 8) :
    leBytes64 (bvInsertBits 32 32 1#64 (BitVec.zeroExtend 64 (word32OfBytesLE [x0, x1, x2, x3] 0))) =
      leBytes32 1#32 ++ [x0, x1, x2, x3] := by
  have h32 : leBytes32 (word32OfBytesLE [x0, x1, x2, x3] 0) = [x0, x1, x2, x3] := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [x0, x1, x2, x3]) (off := 0) (by simp)]; rfl
  generalize word32OfBytesLE [x0, x1, x2, x3] 0 = w at h32 ⊢
  simp only [leBytes32, List.cons.injEq, and_true] at h32; rcases h32 with ⟨rfl, rfl, rfl, rfl⟩
  simp only [leBytes64, leBytes32, bvInsertBits, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_solve

private theorem merge_ck32_pieces (base : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    (ptsTo base .full (leBytes32 1#32 ++ [b0, b1, b2, b3]) ∗
      ptsTo (base + 8#64) .full [b4, b5, b6, b7, b8, b9, b10, b11] ∗
      ptsTo (base + 16#64) .full [b12, b13] ∗ ptsTo (base + 18#64) .full [b14] ∗
      ptsTo (base + 19#64) .full [b15, b16, b17, b18] ∗ ptsTo (base + 23#64) .full [b19] ∗
      ptsTo (base + 24#64) .full [b20, b21] ∗ ptsTo (base + 26#64) .full [b22] ∗
      ptsTo (base + 27#64) .full [b23, b24, b25, b26, b27, b28, b29, b30] ∗
      ptsTo (base + 35#64) .full [b31]) =
    (ptsToU32 base .full 1#32 ∗ ptsTo (base + 4#64) .full
        [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
         b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) := by
  have split0 : ptsTo base .full (leBytes32 1#32 ++ [b0, b1, b2, b3]) =
      (ptsToU32 base .full 1#32 ∗ ptsTo (base + 4#64) .full [b0, b1, b2, b3]) := by
    rw [ptsTo_append (addr := base) (dq := .full) (bs1 := leBytes32 1#32) (bs2 := [b0, b1, b2, b3]) (by simp),
        show (leBytes32 1#32).length = 4 by simp]; rfl
  rw [split0]; simp only [sepConj_assoc]
  rw [ptsTo_merge (base + 27#64) (base + 35#64) _ _ (by simp) (by simp),
      ptsTo_merge (base + 26#64) (base + 27#64) _ _ (by simp) (by simp),
      ptsTo_merge (base + 24#64) (base + 26#64) _ _ (by simp) (by simp),
      ptsTo_merge (base + 23#64) (base + 24#64) _ _ (by simp) (by simp),
      ptsTo_merge (base + 19#64) (base + 23#64) _ _ (by simp) (by simp),
      ptsTo_merge (base + 18#64) (base + 19#64) _ _ (by simp) (by simp),
      ptsTo_merge (base + 16#64) (base + 18#64) _ _ (by simp) (by simp),
      ptsTo_merge (base + 8#64) (base + 16#64) _ _ (by simp) (by simp),
      ptsTo_merge (base + 4#64) (base + 8#64) _ _ (by simp) (by simp)]; rfl

private theorem ab_rechunk (p : BitVec 64) (b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 : BitVec 8) :
    (ptsTo (p + 3#64) .full [b7, b8, b9, b10, b11, b12, b13, b14] ∗
      ptsTo (p + 2#64) .full [b6] ∗ ptsTo p .full [b4, b5]) =
    (ptsTo p .full [b4, b5, b6, b7, b8, b9, b10, b11] ∗ ptsTo (p + 8#64) .full [b12, b13, b14]) := by
  have h1 : (ptsTo p .full [b4, b5] ∗ ptsTo (p + 2#64) .full [b6] ∗
      ptsTo (p + 3#64) .full [b7, b8, b9, b10, b11, b12, b13, b14]) =
      ptsTo p .full [b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14] := by
    rw [ptsTo_merge (p + 2#64) (p + 3#64) _ _ (by simp) (by simp),
        ptsTo_merge p (p + 2#64) _ _ (by simp) (by simp)]; rfl
  have h2 : (ptsTo p .full [b4, b5, b6, b7, b8, b9, b10, b11] ∗ ptsTo (p + 8#64) .full [b12, b13, b14]) =
      ptsTo p .full [b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14] := by
    rw [ptsTo_merge p (p + 8#64) _ _ (by simp) (by simp)]; rfl
  rw [h2, ← h1]; sep_perm

private theorem ab_reclaim32 (p : BitVec 64) (bs0 bs8 bs16 bs24 : List (BitVec 8))
    (h0 : bs0.length = 8) (h8 : bs8.length = 3) (h16 : bs16.length = 8) (h24 : bs24.length = 1) :
    (ptsTo p .full bs0 ∗ ptsTo (p + 8#64) .full bs8 ∗ ptsToUninit (p + 11#64) 5 ∗
      ptsTo (p + 16#64) .full bs16 ∗ ptsTo (p + 24#64) .full bs24 ∗ ptsToUninit (p + 25#64) 7) ⊢
    |==> ptsToUninit p 32 := by
  have hu : ∀ {q : BitVec 64} {bs : List (BitVec 8)} {n : Nat}, bs.length = n → ptsTo q .full bs ⊢ |==> ptsToUninit q n :=
    fun h => h ▸ AtomSep.ptsTo_uninit_of_full _ _
  sep_rw [hu h0, hu h8, hu h16, hu h24]
  refine Entails.trans ?_ (bupd_intro _)
  conv_rhs =>
    rw [show (32 : Nat) = 25 + 7 from rfl, ptsToUninit_add (by decide),
        show (25 : Nat) = 24 + 1 from rfl, ptsToUninit_add (by decide),
        show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide),
        show (16 : Nat) = 11 + 5 from rfl, ptsToUninit_add (by decide),
        show (11 : Nat) = 8 + 3 from rfl, ptsToUninit_add (by decide)]
  sep_cancel

section Blocks

variable {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
  {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
  {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}

private theorem block5_ok (sretPtr : BitVec 64) (sretInit : List (BitVec 8)) (R : SepProp)
    (hsret40 : sretPtr.toNat + 40 ≤ 2 ^ 64) (hsretLen : sretInit.length = 40)
    (hpost : (FindRecvChainKeyResultOwn sretPtr (some none) ∗ R) ⊢ post []) :
    (ptsTo sretPtr .full sretInit ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        protoFindRecvChainKey_l2 ab post tailPost onExit 5 [Val.int .w64 sretPtr] := by
  rw [AtomSep.ptsTo_split_at (n := 4) (by omega) (by omega)]
  have htake : (sretInit.take 4).length = 4 := by simp [hsretLen]
  have hdrop : (sretInit.drop 4).length = 36 := by simp [hsretLen]
  prog_enter; prog_steps_block
  refine Entails.trans ?_ hpost; dsimp only [FindRecvChainKeyResultOwn]
  refine Entails.trans (by sep_cancel : _ ⊢
    ((ptsToU32 sretPtr .full 0#32 ∗ ptsTo (sretPtr + 4#64) .full (sretInit.drop 4)) ∗ R)) ?_
  refine sepConj_mono_left _ (Entails.trans ?_ (sepExists_intro _ (sretInit.drop 4)))
  exact pure_sepConj_intro_left ⟨hsret40, hdrop⟩ Entails.rfl

private theorem block6_ok (sretPtr roAddr : BitVec 64) (sretInit roBytes : List (BitVec 8)) (R : SepProp)
    (hsym1 : ext.symAddr 1 = roAddr) (hsret40 : sretPtr.toNat + 40 ≤ 2 ^ 64)
    (hsretLen : sretInit.length = 40) (hroNe : roAddr ≠ 0#64)
    (hroLen : roBytes.length = 26) (hroBnd : roAddr.toNat + 26 ≤ 2 ^ 64)
    (hpost : (FindRecvChainKeyResultOwn sretPtr none ∗ R) ⊢ post []) :
    (ptsTo sretPtr .full sretInit ∗ ptsTo roAddr .discarded roBytes ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        protoFindRecvChainKey_l2 ab post tailPost onExit 6 [Val.int .w64 sretPtr] := by
  have hsretSplit : ptsTo sretPtr .full sretInit =
      (ptsTo sretPtr .full (sretInit.take 4) ∗ ptsTo (sretPtr + 4#64) .full ((sretInit.drop 4).take 4) ∗
        ptsTo (sretPtr + 8#64) .full ((sretInit.drop 8).take 8) ∗
        ptsTo (sretPtr + 16#64) .full ((sretInit.drop 16).take 8) ∗
        ptsTo (sretPtr + 24#64) .full (sretInit.drop 24)) := by
    rw [AtomSep.ptsTo_split_at (n := 4) (by omega) (by omega),
        AtomSep.ptsTo_split_at (bs := sretInit.drop 4) (n := 4) (by simp [hsretLen]) (by simp [hsretLen]),
        AtomSep.ptsTo_split_at (bs := (sretInit.drop 4).drop 4) (n := 8) (by simp [hsretLen]) (by simp [hsretLen]),
        AtomSep.ptsTo_split_at (bs := ((sretInit.drop 4).drop 4).drop 8) (n := 8) (by simp [hsretLen]) (by simp [hsretLen])]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsretSplit]
  have hlen0 : (sretInit.take 4).length = 4 := by simp [hsretLen]
  have hlen8 : ((sretInit.drop 8).take 8).length = 8 := by simp [hsretLen]
  have hlen16 : ((sretInit.drop 16).take 8).length = 8 := by simp [hsretLen]
  prog_enter; prog_steps_block
  refine Entails.trans ?_ hpost
  have h1 : (progArch arm64V4Arch .erased P ext cfg onExit).symAddr ext 1 = roAddr := hsym1
  rw [h1]; dsimp only [Val.encodeLE, FindRecvChainKeyResultOwn]
  refine Entails.trans (by dsimp only [ptsToU32, ptsToU64]; sep_cancel : _ ⊢
    ((ptsToU32 sretPtr .full 2#32 ∗ ptsTo (sretPtr + 4#64) .full ((sretInit.drop 4).take 4) ∗
      ptsToU64 (sretPtr + 8#64) .full roAddr ∗ ptsToU64 (sretPtr + 16#64) .full 26#64 ∗
      ptsTo (sretPtr + 24#64) .full (sretInit.drop 24) ∗ ptsTo roAddr .discarded roBytes) ∗ R)) ?_
  refine sepConj_mono_left _ (Entails.trans ?_ (sepExists_intro _ ((sretInit.drop 4).take 4)))
  refine Entails.trans ?_ (sepExists_intro _ (sretInit.drop 24))
  refine Entails.trans ?_ (sepExists_intro _ roAddr)
  refine Entails.trans ?_ (sepExists_intro _ roBytes)
  rw [hroLen]; exact pure_sepConj_intro_left ⟨hsret40, by simp [hsretLen], by simp [hsretLen], hroNe, by omega, by omega⟩ Entails.rfl

private theorem block4_ok (elemPtr sretPtr ckBuf : BitVec 64) (sretInit : List (BitVec 8))
    (dqRs : Dfrac) (ck : ChainKey) (R : SepProp)
    (hsret40 : sretPtr.toNat + 40 ≤ 2 ^ 64) (hsretLen : sretInit.length = 40)
    (hpost : (|==> (ptsToUninit (ab 0) 32 ∗ FindRecvChainKeyResultOwn sretPtr (some (some ck)) ∗
        ptsToU64 (elemPtr + 80#64) dqRs ckBuf ∗ ptsToU32 (elemPtr + 96#64) dqRs ck.index ∗
        ptsTo ckBuf dqRs (keyToBytes32 ck.key) ∗ R)) ⊢ post []) :
    (ptsToUninit (ab 0) 32 ∗ ptsTo sretPtr .full sretInit ∗
      ptsToU64 (elemPtr + 80#64) dqRs ckBuf ∗ ptsToU32 (elemPtr + 96#64) dqRs ck.index ∗
      ptsTo ckBuf dqRs (keyToBytes32 ck.key) ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        protoFindRecvChainKey_l2 ab post tailPost onExit 4 [Val.int .w64 elemPtr, Val.int .w64 sretPtr] := by
  have hklen : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, hkEq⟩ :=
    list_len32_expand hklen
  rw [hkEq, ck32_split ckBuf dqRs b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31]
  let sretHold := ptsTo sretPtr .full sretInit
  change (ptsToUninit (ab 0) 32 ∗ sretHold ∗ _) ⊢ _
  prog_enter; prog_alloca_split (ab 0) into [2, 1, 8, 5, 8, 1, 7]; prog_steps_block
  dsimp only [sretHold]
  have hsretUninit : ptsTo sretPtr .full sretInit ⊢ |==> ptsToUninit sretPtr 40 := by
    rw [← hsretLen]; exact AtomSep.ptsTo_uninit_of_full sretPtr sretInit
  refine Entails.trans (by sep_rw [hsretUninit]; exact bupd_intro _ : _ ⊢ |==> _) ?_
  refine Entails.trans (AtomSep.bupd_mono ?_)
    (@instElimBupdWpOpsStore _ (progArch arm64V4Arch .erased P ext cfg onExit) ext cfg ab onExit _ _ _ _ _ _).elim_bupd
  prog_alloca_split sretPtr into [8, 8, 2, 1, 4, 1, 2, 1, 8, 1, 4]
  prog_steps_block
  rw [Val.encodeLE_decodeLE .w16 rfl, Val.encodeLE_decodeLE .w64 rfl,
      Val.encodeLE_decodeLE .w64 rfl, ProofLib.V4.Tactics.val_encodeLE_w8]
  sep_rw [ab_rechunk (ab 0) b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14]
  prog_steps_block
  refine Entails.trans ?_ hpost
  rw [Val.encodeLE_decodeLE .w64 rfl, Val.encodeLE_decodeLE .w64 rfl]
  simp only [Val.decodeLE, W.bits, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, ↓reduceDIte,
    ProofLib.V4.Tactics.val_encodeLE_w8, ProofLib.V4.Tactics.val_encodeLE_w16,
    w64_lo32_8, w64_b4_8, w64_b56_8, w64_b7_8, w64_ins32_4]
  sep_rw [← ck32_split ckBuf dqRs b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31]
  have hret :
      (ptsTo sretPtr .full (leBytes32 1#32 ++ [b0, b1, b2, b3]) ∗
        ptsTo (sretPtr + 8#64) .full [b4, b5, b6, b7, b8, b9, b10, b11] ∗
        ptsTo (sretPtr + 16#64) .full [b12, b13] ∗ ptsTo (sretPtr + 18#64) .full [b14] ∗
        ptsTo (sretPtr + 19#64) .full [b15, b16, b17, b18] ∗ ptsTo (sretPtr + 23#64) .full [b19] ∗
        ptsTo (sretPtr + 24#64) .full [b20, b21] ∗ ptsTo (sretPtr + 26#64) .full [b22] ∗
        ptsTo (sretPtr + 27#64) .full [b23, b24, b25, b26, b27, b28, b29, b30] ∗
        ptsTo (sretPtr + 35#64) .full [b31] ∗ ptsTo (sretPtr + 36#64) .full (leBytes32 ck.index)) ⊢
      FindRecvChainKeyResultOwn sretPtr (some (some ck)) := by
    dsimp only [FindRecvChainKeyResultOwn, ChainKeyAt]
    rw [hkEq, pure_eq_emp hsret40, emp_sepConj,
        pure_eq_emp (by bv_omega : (sretPtr + 4#64).toNat + 36 ≤ 2 ^ 64), emp_sepConj]
    sep_rw [merge_ck32_pieces sretPtr b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31]
    change _ ⊢ (ptsToU32 sretPtr .full 1#32 ∗ ptsTo (sretPtr + 4#64) .full _ ∗
      ptsTo (sretPtr + 4#64 + 32#64) .full (leBytes32 ck.index))
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
  sep_rw [hret]
  sep_rw [ab_reclaim32 (ab 0) [b4, b5, b6, b7, b8, b9, b10, b11] [b12, b13, b14]
    [b23, b24, b25, b26, b27, b28, b29, b30] [b31] rfl rfl rfl rfl]
  rw [← hkEq]; refine Entails.trans ?_ (bupd_intro _); sep_cancel

end Blocks

private theorem wand_mp (P Q : SepProp) : ((P -∗ Q) ∗ P) ⊢ Q :=
  AtomSep.sepImp_elim Entails.rfl

private theorem sep_focus_right {A B : SepProp} : (A ∗ B) ⊢ (B ∗ (B -∗ A ∗ B)) :=
  Entails.trans (by sep_perm) (AtomSep.sepConj_mono_right _ (AtomSep.sepImp_intro (by sep_perm)))

private abbrev RsFocus (block : BitVec 64 → Nat → SepProp) (rsPtr bufPtr : BitVec 64)
    (dqRs : Dfrac) (rs : RatchetState) : SepProp :=
  ptsToU64 (rsPtr + 8#64) dqRs bufPtr ∗
  ptsToU64 (rsPtr + 16#64) dqRs (BitVec.ofNat 64 rs.receiverChains.length) ∗
  DefsLayout.ProtoChainSliceOwn block bufPtr dqRs (rs.receiverChains.map .ofReceiverChain)

private theorem ratchetState_close (block : BitVec 64 → Nat → SepProp) (rsPtr bufPtr : BitVec 64)
    (dqRs : Dfrac) (rs : RatchetState) :
    ((RsFocus block rsPtr bufPtr dqRs rs -∗ RatchetStateOwn block rsPtr dqRs rs) ∗
      ptsToU64 (rsPtr + 8#64) dqRs bufPtr ∗
      ptsToU64 (rsPtr + 16#64) dqRs (BitVec.ofNat 64 rs.receiverChains.length) ∗
      DefsLayout.ProtoChainSliceOwn block bufPtr dqRs (rs.receiverChains.map .ofReceiverChain)) ⊢
      RatchetStateOwn block rsPtr dqRs rs :=
  AtomSep.sepImp_elim Entails.rfl

private theorem ratchetState_focus (block : BitVec 64 → Nat → SepProp)
    (rsPtr : BitVec 64) (dqRs : Dfrac) (rs : RatchetState) :
    RatchetStateOwn block rsPtr dqRs rs ⊢
      ∃ₛ bufPtr : BitVec 64,
        ⌜104 * rs.receiverChains.length < 2 ^ 63 ∧
          (rs.receiverChains.length = 0 ∨ bufPtr.toNat + 104 * rs.receiverChains.length ≤ 2 ^ 64)⌝ ∗
        ptsToU64 (rsPtr + 8#64) dqRs bufPtr ∗
        ptsToU64 (rsPtr + 16#64) dqRs (BitVec.ofNat 64 rs.receiverChains.length) ∗
        DefsLayout.ProtoChainSliceOwn block bufPtr dqRs (rs.receiverChains.map .ofReceiverChain) ∗
        (RsFocus block rsPtr bufPtr dqRs rs -∗ RatchetStateOwn block rsPtr dqRs rs) := by
  conv_lhs => dsimp only [RatchetStateOwn, VecProtoChainOwn]
  refine AtomSep.sepExists_elim fun padRs => AtomSep.pure_sepConj_elim_left fun ⟨hrs176, hpadRs⟩ => ?_
  conv_lhs => simp only [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun cap => AtomSep.sepExists_elim fun bufPtr => ?_
  conv_lhs => simp only [sepConj_assoc, List.length_map]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hrs24, hcap_le, hcap63, h104cap, hbufNz, hbufAl, hbufBnd⟩ => ?_
  have hbufOr : rs.receiverChains.length = 0 ∨ bufPtr.toNat + 104 * rs.receiverChains.length ≤ 2 ^ 64 := by
    by_cases hc : cap = 0 <;> [left; right] <;> omega
  let vecTail : SepProp := if dqRs = .full then
    ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * rs.receiverChains.length)) (104 * (cap - rs.receiverChains.length)) ∗
    block bufPtr (104 * cap) else emp
  have hslice_ext : (if cap = 0 then emp
      else DefsLayout.ProtoChainSliceOwn block bufPtr dqRs (rs.receiverChains.map .ofReceiverChain) ∗ vecTail) =
      (DefsLayout.ProtoChainSliceOwn block bufPtr dqRs (rs.receiverChains.map .ofReceiverChain) ∗
        if cap = 0 then emp else vecTail) := by
    by_cases hc : cap = 0
    · simp [hc, List.eq_nil_of_length_eq_zero (by omega : rs.receiverChains.length = 0), DefsLayout.ProtoChainSliceOwn]
    · simp only [hc, ↓reduceIte]
  rw [hslice_ext]
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨by omega, hbufOr⟩ ?_
  refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
    ptsToU64 (rsPtr + 8#64) dqRs bufPtr ∗ ptsToU64 (rsPtr + 16#64) dqRs (BitVec.ofNat 64 rs.receiverChains.length) ∗
    DefsLayout.ProtoChainSliceOwn block bufPtr dqRs (rs.receiverChains.map .ofReceiverChain) ∗ _) ?_
  refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_))
  refine AtomSep.sepImp_intro ?_; dsimp only [RsFocus, RatchetStateOwn, VecProtoChainOwn]
  refine Entails.trans ?_ (sepExists_intro _ padRs)
  refine pure_sepConj_intro_left ⟨hrs176, hpadRs⟩ ?_
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ cap))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ bufPtr))
  simp only [List.length_map]
  refine Entails.trans ?_ (sepConj_mono_left _
    (pure_sepConj_intro_left ⟨hrs24, hcap_le, hcap63, h104cap, hbufNz, hbufAl, hbufBnd⟩ Entails.rfl))
  rw [hslice_ext]; sep_cancel

private theorem protoChain_focus (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (rc : ReceiverChain) :
    ProtoChainOwn block p dq (.ofReceiverChain rc) ⊢
      OptProtoChainKeyOwn block (p + 72#64) dq (rc.chainKey.map .ofChainKey) ∗
      (OptProtoChainKeyOwn block (p + 72#64) dq (rc.chainKey.map .ofChainKey) -∗
        ProtoChainOwn block p dq (.ofReceiverChain rc)) := by
  dsimp only [ProtoChainOwn, ProtoChainData.ofReceiverChain]
  have heq : (⌜p.toNat + 104 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block p dq rc.senderRatchetKey.serialize ∗
      RustVecU8Own block (p + 24#64) dq [] ∗
      DefsLayout.VecProtoMessageKeyOwn block (p + 48#64) dq (rc.messageKeys.map .ofGenerator) ∗
      OptProtoChainKeyOwn block (p + 72#64) dq (rc.chainKey.map .ofChainKey)) =
      ((⌜p.toNat + 104 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block p dq rc.senderRatchetKey.serialize ∗
        RustVecU8Own block (p + 24#64) dq [] ∗
        DefsLayout.VecProtoMessageKeyOwn block (p + 48#64) dq (rc.messageKeys.map .ofGenerator)) ∗
       OptProtoChainKeyOwn block (p + 72#64) dq (rc.chainKey.map .ofChainKey)) := by sep_perm
  rw [heq]; exact sep_focus_right

private theorem optCk_none_focus (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (dq : Dfrac) :
    OptProtoChainKeyOwn block p dq none ⊢
      ptsToU64 p dq DefsLayout.vecNoneNicheWord ∗
      (ptsToU64 p dq DefsLayout.vecNoneNicheWord -∗ OptProtoChainKeyOwn block p dq none) := by
  dsimp only [OptProtoChainKeyOwn]
  refine AtomSep.sepExists_elim fun t => AtomSep.pure_sepConj_elim_left fun ht => ?_
  refine AtomSep.sepConj_mono_right _ (AtomSep.sepImp_intro ?_)
  refine Entails.trans ?_ (sepExists_intro _ t)
  exact pure_sepConj_intro_left ht (by sep_cancel)

private abbrev OptCkFocus (elemPtr ckBuf : BitVec 64) (dq : Dfrac) (ckCap : Nat) (ck : ChainKey) : SepProp :=
  ptsToU64 (elemPtr + 72#64) dq (BitVec.ofNat 64 ckCap) ∗ ptsToU64 (elemPtr + 80#64) dq ckBuf ∗
  ptsToU64 (elemPtr + 88#64) dq 32#64 ∗ ptsTo ckBuf dq (keyToBytes32 ck.key) ∗
  ptsToU32 (elemPtr + 96#64) dq ck.index

private theorem optCk_some_close (block : BitVec 64 → Nat → SepProp) (elemPtr ckBuf : BitVec 64)
    (dq : Dfrac) (ckCap : Nat) (ck : ChainKey) :
    ((OptCkFocus elemPtr ckBuf dq ckCap ck -∗
        OptProtoChainKeyOwn block (elemPtr + 72#64) dq (some (.ofChainKey ck))) ∗
      ptsToU64 (elemPtr + 72#64) dq (BitVec.ofNat 64 ckCap) ∗ ptsToU64 (elemPtr + 80#64) dq ckBuf ∗
      ptsToU64 (elemPtr + 88#64) dq 32#64 ∗ ptsTo ckBuf dq (keyToBytes32 ck.key) ∗
      ptsToU32 (elemPtr + 96#64) dq ck.index) ⊢
      OptProtoChainKeyOwn block (elemPtr + 72#64) dq (some (.ofChainKey ck)) :=
  AtomSep.sepImp_elim Entails.rfl

private theorem optCk_some_focus (block : BitVec 64 → Nat → SepProp) (elemPtr : BitVec 64)
    (dq : Dfrac) (ck : ChainKey) :
    OptProtoChainKeyOwn block (elemPtr + 72#64) dq (some (.ofChainKey ck)) ⊢
      ∃ₛ ckCap : Nat, ∃ₛ ckBuf : BitVec 64, ⌜32 ≤ ckCap ∧ ckCap < 2 ^ 63⌝ ∗
        ptsToU64 (elemPtr + 72#64) dq (BitVec.ofNat 64 ckCap) ∗ ptsToU64 (elemPtr + 80#64) dq ckBuf ∗
        ptsToU64 (elemPtr + 88#64) dq 32#64 ∗ ptsTo ckBuf dq (keyToBytes32 ck.key) ∗
        ptsToU32 (elemPtr + 96#64) dq ck.index ∗
        (OptCkFocus elemPtr ckBuf dq ckCap ck -∗
          OptProtoChainKeyOwn block (elemPtr + 72#64) dq (some (.ofChainKey ck))) := by
  have hklen : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  conv_lhs => dsimp only [OptProtoChainKeyOwn, DefsLayout.ProtoChainKeyData.ofChainKey, RustVecU8Own]
  refine AtomSep.sepExists_elim fun pad => AtomSep.pure_sepConj_elim_left fun ⟨hb32, hpad⟩ => ?_
  conv_lhs => simp only [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun ckCap => AtomSep.sepExists_elim fun ckBuf => ?_
  conv_lhs => simp only [sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun hv => ?_
  rw [hklen] at hv; have hne0 : ckCap ≠ 0 := by omega
  conv_lhs => simp only [hklen, hne0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans ?_ (sepExists_intro _ ckCap)
  refine Entails.trans ?_ (sepExists_intro _ ckBuf)
  refine pure_sepConj_intro_left ⟨hv.2.1, hv.2.2.1⟩ ?_
  refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢
    ptsToU64 (elemPtr + 72#64) dq (BitVec.ofNat 64 ckCap) ∗ ptsToU64 (elemPtr + 80#64) dq ckBuf ∗
    ptsToU64 (elemPtr + 88#64) dq 32#64 ∗ ptsTo ckBuf dq (keyToBytes32 ck.key) ∗
    ptsToU32 (elemPtr + 96#64) dq ck.index ∗ _) ?_
  refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
    (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_))))
  refine AtomSep.sepImp_intro ?_
  dsimp only [OptCkFocus, OptProtoChainKeyOwn, DefsLayout.ProtoChainKeyData.ofChainKey, RustVecU8Own]
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left ⟨hb32, hpad⟩ ?_
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ ckCap))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ ckBuf))
  simp only [hklen, hne0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hv Entails.rfl))
  sep_cancel

private theorem findRecvCk_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr rsPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey)
    (hfmtRo : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hro297Ne : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.id ≠ 0#64)
    (args : List Val) :
    (ctx ∗ (findRecvCkV4Spec block sretPtr rsPtr theirEkPtr dqRs dqEk rs theirEk).pre args) ⊢
      wpProgCall arm64V4Arch .erased findRecvCkProg
        (findRecvCkExt pl block theirEkPtr dqRs dqEk rs.receiverChains theirEk)
        { tlsBase := 0#64 } (fun o _ => onExit o) 3 0 args
        ((findRecvCkV4Spec block sretPtr rsPtr theirEkPtr dqRs dqEk rs theirEk).post args) := by
  dsimp only [findRecvCkV4Spec]; split
  case h_2 => ipm enter as [_, pure hf]; exact hf.elim
  case h_1 a8 a0 a1 =>
    have hro297_pts : ctx ⊢ ⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.id).toNat + 26 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.id) .discarded
          lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.bytes :=
      Entails.trans (intro_ro_atom lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom
          (Entails.trans hfmtRo (by unfold ProtocolFmtAndErrRoCtx; sep_cancel)))
        (Entails.trans (AtomSep.sepConj_elim_right _ _)
          (AtomSep.pure_sepConj_elim_left fun ⟨_, hbnd⟩ =>
            pure_sepConj_intro_left (by change _ + 26 ≤ _ at hbnd; omega) Entails.rfl))
    refine Entails.trans (sepConj_mono_left _ hro297_pts) ?_
    sep_rw [ratchetState_focus block rsPtr dqRs rs]
    rw [AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun bufPtr => ?_
    simp only [sepConj_assoc]
    ipm enter as [pure hbufPure, hBuf, hLen, hSlice, hRsW, pure hro297Bnd, hRo297, pure hargs, hSret, hEk]
    rcases hargs with ⟨rfl, rfl, rfl, hsretAl, hsret40⟩
    ipm update exists sretInit, [pure hsretLen, hSret] from hyp hSret
    ipm exit; refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    prog_inline; intro ab _; prog_enter; prog_steps_block
    prog_ext_call! => (rTag, rIdx)
    prog_steps_block; rw [sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun hret => ?_
    cases hidx : rs.receiverChains.findIdx? (fun c => c.senderRatchetKey == theirEk) with
    | none =>
      simp only [hidx] at hret; subst rTag; prog_branch
      sep_rw [ratchetState_close block a0 bufPtr dqRs rs]
      refine Entails.trans (by sep_cancel; exact Entails.rfl) (block5_ok a8 sretInit _ hsret40 hsretLen ?_)
      dsimp only [RatchetState.findReceiverChainKey, RatchetState.findReceiverChainIndex]
      rw [hidx]; dsimp only [Except.toOption]; refine Entails.trans ?_ (bupd_intro _); sep_cancel
    | some idx =>
      have hlt : idx < rs.receiverChains.length := findIdx_lt_length hidx
      have hget : rs.receiverChains[idx]? = some rs.receiverChains[idx] := List.getElem?_eq_getElem hlt
      have hget_map : (rs.receiverChains.map ProtoChainData.ofReceiverChain)[idx]? =
          some (.ofReceiverChain rs.receiverChains[idx]) := by simp [hget]
      simp only [hidx] at hret; rcases hret with ⟨rfl, rfl⟩
      prog_branch; prog_enter; prog_steps_block; prog_branch_false
      sep_rw [protoChainSliceOwn_split block dqRs _ bufPtr idx _ hget_map]
      generalize helem : bufPtr + BitVec.ofNat 64 (104 * idx) = elemPtr
      have hm104 : bufPtr + BitVec.ofNat 64 idx * 104#64 = elemPtr := by
        rw [← helem,
            show (104#64 : BitVec 64) = BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) from rfl,
            mul_104_bv (by omega)]
      sep_rw [protoChain_focus block elemPtr dqRs rs.receiverChains[idx]]
      cases hck : rs.receiverChains[idx].chainKey with
      | none =>
        simp only [Option.map]; sep_rw [optCk_none_focus block (elemPtr + 72#64) dqRs]
        prog_enter; prog_steps_block; rw [hm104]; prog_branch
        sep_rw [wand_mp (ptsToU64 (elemPtr + 72#64) dqRs DefsLayout.vecNoneNicheWord)
                  (OptProtoChainKeyOwn block (elemPtr + 72#64) dqRs none),
                wand_mp (OptProtoChainKeyOwn block (elemPtr + 72#64) dqRs none)
                  (ProtoChainOwn block elemPtr dqRs (.ofReceiverChain rs.receiverChains[idx]))]
        subst helem
        sep_rw [← protoChainSliceOwn_split block dqRs _ bufPtr idx _ hget_map,
                ratchetState_close block a0 bufPtr dqRs rs]
        refine Entails.trans (by sep_cancel; exact Entails.rfl)
          (block6_ok a8 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.id)
            sretInit lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.bytes _ rfl hsret40 hsretLen
            hro297Ne (by decide) hro297Bnd ?_)
        dsimp only [RatchetState.findReceiverChainKey, RatchetState.findReceiverChainIndex]
        rw [hidx]; dsimp only; rw [hget]; dsimp only; rw [hck]; dsimp only [Except.toOption]
        refine Entails.trans ?_ (bupd_intro _); sep_cancel
      | some ck =>
        simp only [Option.map]; sep_rw [optCk_some_focus block elemPtr dqRs ck]
        simp only [AtomSep.sepExists_sepConj_left]
        refine AtomSep.sepExists_elim fun ckCap => AtomSep.sepExists_elim fun ckBuf => ?_
        rw [sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨hck_le, hck_63⟩ => ?_
        prog_enter; prog_steps_block; rw [hm104]
        prog_branch_false; prog_enter; prog_steps_block
        have hab_eq : midAllocaRes AtomSep.IPM.instIpmLogicAtomSep findRecvCkFn.fn.allocas ab =
            (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp) := rfl
        sep_rw [hab_eq]
        refine AtomSep.pure_sepConj_elim_left fun hab32 => ?_
        refine Entails.trans (by sep_cancel; exact Entails.rfl)
          (block4_ok elemPtr a8 ckBuf sretInit dqRs ck _ hsret40 hsretLen ?_)
        refine AtomSep.bupd_mono ?_
        sep_rw [optCk_some_close block elemPtr ckBuf dqRs ckCap ck,
                wand_mp (OptProtoChainKeyOwn block (elemPtr + 72#64) dqRs (some (.ofChainKey ck)))
                  (ProtoChainOwn block elemPtr dqRs (.ofReceiverChain rs.receiverChains[idx]))]
        subst helem
        sep_rw [← protoChainSliceOwn_split block dqRs _ bufPtr idx _ hget_map,
                ratchetState_close block a0 bufPtr dqRs rs]
        dsimp only [RatchetState.findReceiverChainKey, RatchetState.findReceiverChainIndex]
        rw [hidx]; dsimp only; rw [hget]; dsimp only; rw [hck]; dsimp only [Except.toOption]
        rw [hab_eq]; sep_cancel

public section

/-- `RatchetState::find_receiver_chain_key` (`P112`) satisfies `ratchetFindRecvChainKeySpec`,
parameterized over the two `CoreCurve` callees (`publicKeyEqSym`, `publicKeyDeserializeSym`). -/
theorem ratchet_find_recv_chain_key_of_curve {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr rsPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (stackNeed : Nat)
    (hstack : 464 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hfmtRo : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hro297Ne : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.id ≠ 0#64 := by decide)
    (hpkEq : ∀ ptrA ptrB dqA dqB pkA pkB,
      AbiCallOk onExit (pl.symAddr publicKeyEqSym) ctx
        (publicKeyEqSpec ptrA ptrB dqA dqB pkA pkB))
    (hpkDeser : ∀ sretPtr slicePtr dqSlice bs,
      AbiCallOk onExit (pl.symAddr publicKeyDeserializeSym) ctx
        (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs)) :
    AbiCallOk onExit (pl.atomAddr ratchetFindRecvChainKeyAtom.id) ctx
      (ratchetFindRecvChainKeySpec block sretPtr rsPtr theirEkPtr dqRs dqEk rs theirEk stackNeed) := by
  have hLinked := findRecvCk_linked block theirEkPtr dqRs dqEk rs.receiverChains theirEk
    stackNeed hstack hpl hfind hro hpkEq hpkDeser
  have hOk := abiCallOk_of_wpProgCall_ctx (sym := 3) (ccId := 0) (cc := protoFindRecvChainKey_cc)
    (spec := findRecvCkV4Spec block sretPtr rsPtr theirEkPtr dqRs dqEk rs theirEk)
    hLinked rfl rfl
    (findRecvCk_wp block sretPtr rsPtr theirEkPtr dqRs dqEk rs theirEk hfmtRo hro297Ne)
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hOk

/-- `RatchetState::find_receiver_chain_key` (`P112`) atom-level contract (`0-sorry`). -/
theorem ratchet_find_recv_chain_key_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr rsPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (stackNeed : Nat)
    (hstack : 464 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hfmtRo : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hro297Ne : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.id ≠ 0#64 := by decide)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr ratchetFindRecvChainKeyAtom.id) ctx
      (ratchetFindRecvChainKeySpec block sretPtr rsPtr theirEkPtr dqRs dqEk rs theirEk stackNeed) :=
  ratchet_find_recv_chain_key_of_curve block sretPtr rsPtr theirEkPtr dqRs dqEk rs theirEk
    stackNeed hstack hpl hfind hro hfmtRo hro297Ne
    (fun ptrA ptrB dqA dqB pkA pkB =>
      public_key_eq_sym_ok ptrA ptrB dqA dqB pkA pkB hpl hcore hbb)
    (fun sretPtr slicePtr dqSlice bs =>
      public_key_deserialize_sym_ok sretPtr slicePtr dqSlice bs hpl hcore hlog hlog_align hlog_bnd)

/-- `RatchetState::find_receiver_chain_key` (`P112`) symbol-level contract (`0-sorry`). -/
theorem ratchet_find_recv_chain_key_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr rsPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (stackNeed : Nat)
    (hstack : 464 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hfmtRo : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hro297Ne : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.id ≠ 0#64 := by decide)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr ratchetFindRecvChainKeySym) ctx
      (ratchetFindRecvChainKeySpec block sretPtr rsPtr theirEkPtr dqRs dqEk rs theirEk stackNeed) := by
  unfold ratchetFindRecvChainKeySym
  rw [hpl.sym_06]
  exact ratchet_find_recv_chain_key_atom_ok block sretPtr rsPtr theirEkPtr dqRs dqEk rs theirEk
    stackNeed hstack hpl hcore hfind hro hfmtRo hlog hbb hro297Ne hlog_align hlog_bnd

end

end LibsignalBinary.Proofs.Protocol.DoubleRatchet1
