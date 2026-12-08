/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.FnSound
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.ProtoFindRecvChainKeyDecomp
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `RatchetState::find_receiver_chain_key` (`Protocol.DoubleRatchet1`)

Re-exports `Protocol.DoubleRatchet1a` (`P113`) and proves `0-sorry` VDec `AbiCallOk` contracts for
`RatchetState::find_receiver_chain_key` (`P112`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.DoubleRatchet1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent
  Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add sepExists_intro pure_sepConj_intro_left
  emp_sepConj sepConj_assoc sepConj_mono_left bupd_intro
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_noRelocs)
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
  pure_eq_emp ptsToU64_pair_eq ofNat64_add_one_ne_zero mul_104_bv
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
)
open VDec.IR (IRReaches)
open VDec.Lift (
  abiCallSpec abiCallSpecSret abiCallOk_conseq_bupd_ctx calleeEnvOfList calleeAbiEnv_ofList
  calleeEntryOk_abi_atom calleeEntryOk_data
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16 irFnOkWith_abiSret2
)
open GeneratedLean.VDec.ProtoFindRecvChainKeyDecomp (
  protoFindRecvChainKeyMachCFG protoFindRecvChainKeyHints protoFindRecvChainKeyIR
  protoFindRecvChainKey_decompiled protoFindRecvChainKey_all64
  protoFindRecvChainKey_ir_0 protoFindRecvChainKey_ir_1 protoFindRecvChainKey_ir_2
  protoFindRecvChainKey_ir_3 protoFindRecvChainKey_ir_4 protoFindRecvChainKey_ir_5
  protoFindRecvChainKey_ir_6
)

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

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

private theorem ptsTo_to_uninit {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hl : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst hl; exact AtomSep.ptsTo_uninit_of_full p bs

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
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> (try simp at h)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩

private theorem le16_trunc_zext_w16 (x0 x1 : BitVec 8) :
    leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (word16OfBytesLE [x0, x1] 0))) = [x0, x1] := by
  rw [show BitVec.truncate 16 (BitVec.zeroExtend 64 (word16OfBytesLE [x0, x1] 0)) = word16OfBytesLE [x0, x1] 0 by bv_omega,
      AtomSep.Pure.leBytes16_word16OfBytesLE (xs := [x0, x1]) (off := 0) (by simp)]; rfl

private theorem le32_w32_4 (x0 x1 x2 x3 : BitVec 8) :
    leBytes32 (word32OfBytesLE [x0, x1, x2, x3] 0) = [x0, x1, x2, x3] := by
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [x0, x1, x2, x3]) (off := 0) (by simp)]; rfl

private theorem le64_w64_8 (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8) :
    leBytes64 (word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0) = [x0, x1, x2, x3, x4, x5, x6, x7] := by
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := [x0, x1, x2, x3, x4, x5, x6, x7]) (off := 0) (by simp)]; rfl

private theorem w64_lo32_8 (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8) :
    leBytes32 (BitVec.truncate 32 (word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0)) = [x0, x1, x2, x3] := by
  have h := le64_w64_8 x0 x1 x2 x3 x4 x5 x6 x7
  generalize word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0 = w at h ⊢
  simp only [leBytes64, leBytes32, List.cons.injEq, and_true] at h ⊢
  rcases h with ⟨rfl, rfl, rfl, rfl, _, _, _, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]; try omega)

private theorem w64_b4_8 (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8) :
    BitVec.truncate 8 (word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0 >>> 32) = x4 := by
  have h := le64_w64_8 x0 x1 x2 x3 x4 x5 x6 x7
  generalize word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0 = w at h ⊢
  simp only [leBytes64, List.cons.injEq, and_true] at h
  rcases h with ⟨_, _, _, _, rfl, _, _, _⟩
  apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]

private theorem w64_b56_8 (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8) :
    leBytes16 (BitVec.truncate 16 (word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0 >>> 40)) = [x5, x6] := by
  have h := le64_w64_8 x0 x1 x2 x3 x4 x5 x6 x7
  generalize word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0 = w at h ⊢
  simp only [leBytes64, leBytes16, List.cons.injEq, and_true] at h ⊢
  rcases h with ⟨_, _, _, _, _, rfl, rfl, _⟩
  refine ⟨?_, ?_⟩ <;> (apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]; try omega)

private theorem w64_b7_8 (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8) :
    BitVec.truncate 8 (BitVec.truncate 32 (word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0 >>> 40) >>> 16) = x7 := by
  have h := le64_w64_8 x0 x1 x2 x3 x4 x5 x6 x7
  generalize word64OfBytesLE [x0, x1, x2, x3, x4, x5, x6, x7] 0 = w at h ⊢
  have hw := w.isLt
  simp only [leBytes64, List.cons.injEq, and_true] at h
  rcases h with ⟨_, _, _, _, _, _, _, rfl⟩
  apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]; try omega

private theorem ptsTo_merge (p1 p2 : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (hp : p1 + BitVec.ofNat 64 bs1.length = p2) (hb : bs1.length + bs2.length ≤ 2 ^ 64) :
    (ptsTo p1 .full bs1 ∗ ptsTo p2 .full bs2) = ptsTo p1 .full (bs1 ++ bs2) := by
  subst hp; exact (ptsTo_append hb).symm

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
    (ptsToU32 base .full 1#32 ∗
      ptsTo (base + 4#64) .full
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

private def findRecvCkCallees (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (dqRs dqEk : Dfrac) (theirEkPtr : BitVec 64) (theirEk : PublicKey) : VDec.IR.CalleeEnv :=
  calleeEnvOfList pl protoFindRecvChainKeyMachCFG.symSigs [
    fun s => ∃ bufPtr rcs, s = abiCallSpec 3 2 (findReceiverChainIndexSpec block bufPtr theirEkPtr dqRs dqEk rcs theirEk),
    fun _ => False,
    fun _ => False
  ]

set_option maxHeartbeats 400000 in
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
  have hcode : ctx ⊢ CodeAtomLoaded ratchetFindRecvChainKeyAtom pl :=
    Entails.trans hfind (by unfold ProtocolFindRecvChainCtx; sep_cancel)
  have hro297 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom pl :=
    Entails.trans hfmtRo (by unfold ProtocolFmtAndErrRoCtx; sep_cancel)
  have hro297_pts : ctx ⊢ ⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.id).toNat + 26 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.id) .discarded
        lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.bytes :=
    Entails.trans (intro_ro_atom lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom hro297)
      (Entails.trans (AtomSep.sepConj_elim_right _ _)
        (AtomSep.pure_sepConj_elim_left fun ⟨_, hbnd⟩ =>
          pure_sepConj_intro_left (by change _ + 26 ≤ _ at hbnd; omega) Entails.rfl))
  let roCtx := ⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.id).toNat + 26 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.id) .discarded
        lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.bytes
  let spec := ratchetFindRecvChainKeySpec block sretPtr rsPtr theirEkPtr dqRs dqEk rs theirEk stackNeed
  let specC : AbiSpec :=
    { stackNeed := spec.stackNeed
      pre := fun rb => roCtx ∗ spec.pre rb
      post := fun rb rb' => |==> spec.post rb rb' }
  let subStack := stackNeed - 80
  have hnoVen : ∀ r, r ∈ ratchetFindRecvChainKeyAtom.relocs →
      r.kind = Obj.RelocKind.call26 ∨ r.kind = Obj.RelocKind.jump26 →
      pl.veneerAt ratchetFindRecvChainKeyAtom.id r.offset = none :=
    fun r _ _ => hpl.no_veneers ratchetFindRecvChainKeyAtom.id r.offset
  have hcallees : VDec.Lift.CalleeAbiEnv onExit ratchetFindRecvChainKeyAtom pl ctx subStack
      protoFindRecvChainKeyMachCFG.symSigs (findRecvCkCallees pl block dqRs dqEk theirEkPtr theirEk)
      protoFindRecvChainKeyMachCFG.sretSyms := by
    refine calleeAbiEnv_ofList fun i _ h => ?_
    match i with
    | 0 => cases h; exact calleeEntryOk_abi_atom rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨bufPtr, rcs, hs⟩ =>
        ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [findReceiverChainIndexSpec, subStack]; omega,
          find_receiver_chain_index_of_curve block bufPtr theirEkPtr dqRs dqEk rcs theirEk hpl hfind hro hpkEq hpkDeser⟩
    | 1 => cases h; exact calleeEntryOk_data
    | 2 => cases h; exact calleeEntryOk_data
    | _ + 3 => simp at h
  have hsym1 : (findRecvCkCallees pl block dqRs dqEk theirEkPtr theirEk).symAddr 1 =
      pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.id := by
    simp [findRecvCkCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, protoFindRecvChainKeyMachCFG,
      lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom]
  refine abiCallOk_conseq_bupd_ctx (spec := specC) (Nat.le_refl _)
    (fun _ => Entails.trans (sepConj_mono_left _ hro297_pts) Entails.rfl) (fun _ _ => Entails.rfl) ?_
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
    ratchetFindRecvChainKeyAtom protoFindRecvChainKeyMachCFG protoFindRecvChainKeyHints protoFindRecvChainKeyIR
    (findRecvCkCallees pl block dqRs dqEk theirEkPtr theirEk) specC 2 0 subStack
    hcode protoFindRecvChainKey_decompiled protoFindRecvChainKey_all64 rfl rfl rfl
    (by dsimp only [specC, spec, ratchetFindRecvChainKeySpec, subStack, protoFindRecvChainKeyHints]; omega)
    ⟨fun _ => rfl, fun _ _ => rfl⟩ hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by omega))
  refine irFnOkWith_abiSret2 fun ab sretA a0 a1 hab => ?_
  rw [show VDec.IR.allocasUninit ab protoFindRecvChainKeyIR.allocas 0 = ptsToUninit (ab 0) 32 ∗ emp from rfl]
  dsimp only [specC, spec, ratchetFindRecvChainKeySpec, roCtx]
  ir_pure_left hro297Bnd
  ir_pure_left ⟨hx8, hx0, hx1, hsretAl, hsret40⟩; subst sretA a0 a1
  dsimp only [RatchetStateOwn, VecProtoChainOwn]
  ir_exists padRs; ir_pure_left ⟨hrs176, hpadRs⟩
  ir_exists cap; ir_exists bufPtr
  ir_pure_left ⟨hrs24, hcap_le, hcap63, h104cap, hbufNz, hbufAl, hbufBnd⟩
  simp only [List.length_map] at hcap_le ⊢
  have hpack_rs :
      (ptsToU64 rsPtr dqRs (BitVec.ofNat 64 cap) ∗ ptsToU64 (rsPtr + 8#64) dqRs bufPtr ∗
        ptsToU64 (rsPtr + 16#64) dqRs (BitVec.ofNat 64 rs.receiverChains.length) ∗
        (if cap = 0 then emp
         else DefsLayout.ProtoChainSliceOwn block bufPtr dqRs (rs.receiverChains.map .ofReceiverChain) ∗
           (if dqRs = .full then
              ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * rs.receiverChains.length)) (104 * (cap - rs.receiverChains.length)) ∗
              block bufPtr (104 * cap)
            else emp)) ∗
        DefsLayout.OptSenderChainAt (rsPtr + 0x18#64) dqRs rs.senderChain ∗
        ptsTo (rsPtr + 0x80#64) dqRs (keyToBytes32 rs.rootKey) ∗
        ptsToU64 (rsPtr + 0xa0#64) dqRs (BitVec.ofNat 64 rs.maxForwardJumps) ∗
        ptsToU32 (rsPtr + 0xa8#64) dqRs rs.previousCounter ∗ ptsTo (rsPtr + 0xac#64) dqRs padRs) ⊢
      RatchetStateOwn block rsPtr dqRs rs := by
    dsimp only [RatchetStateOwn, VecProtoChainOwn]
    refine Entails.trans ?_ (sepExists_intro _ padRs)
    refine pure_sepConj_intro_left ⟨hrs176, hpadRs⟩ ?_
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ cap))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ bufPtr))
    simp only [List.length_map]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hrs24, hcap_le, hcap63, h104cap, hbufNz, hbufAl, hbufBnd⟩ Entails.rfl))
    sep_cancel
  have hbufOr : rs.receiverChains.length = 0 ∨ bufPtr.toNat + 104 * rs.receiverChains.length ≤ 2 ^ 64 := by
    by_cases hc : cap = 0
    · left; omega
    · right; omega
  have hslice_ext :
      (if cap = 0 then emp
       else DefsLayout.ProtoChainSliceOwn block bufPtr dqRs (rs.receiverChains.map .ofReceiverChain) ∗
         (if dqRs = .full then
            ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * rs.receiverChains.length)) (104 * (cap - rs.receiverChains.length)) ∗
            block bufPtr (104 * cap)
          else emp)) =
      (DefsLayout.ProtoChainSliceOwn block bufPtr dqRs (rs.receiverChains.map .ofReceiverChain) ∗
       if cap = 0 then emp
       else if dqRs = .full then
            ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * rs.receiverChains.length)) (104 * (cap - rs.receiverChains.length)) ∗
            block bufPtr (104 * cap)
          else emp) := by
    by_cases hc : cap = 0
    · have hnil : rs.receiverChains = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [hc, hnil, DefsLayout.ProtoChainSliceOwn]
    · simp only [hc, ↓reduceIte]
  ir_sep_rw [hslice_ext]
  ir_blk protoFindRecvChainKey_ir_0
  ir_call (findReceiverChainIndexSpec block bufPtr theirEkPtr dqRs dqEk rs.receiverChains theirEk) with rTag rIdx
  swap; · exact ⟨rfl, rfl, rfl, by omega, hbufOr⟩
  ir_pure_left hret
  ir_steps
  cases hidx : rs.receiverChains.findIdx? (fun c => c.senderRatchetKey == theirEk) with
  | none =>
    simp only [hidx, FindIdxRetRegs] at hret
    subst rTag
    ir_branch hne; swap; · exfalso; revert hne; decide
    have hsret_sp : ptsToUninit sretPtr 40 = (ptsToUninit sretPtr 4 ∗ ptsToUninit (sretPtr + 4#64) 36) :=
      ptsToUninit_add (addr := sretPtr) (m := 4) (n := 36) (by decide)
    ir_sep_rw [hsret_sp]
    ir_materialize_uninit (sretPtr + 4#64), tail36, htail36
    ir_blk protoFindRecvChainKey_ir_5
    ir_sep_rw [← hslice_ext]
    ir_sep_apply hpack_rs
    dsimp only [VDec.Lift.abiCallPostSret, specC, spec, ratchetFindRecvChainKeySpec,
      RatchetState.findReceiverChainKey, RatchetState.findReceiverChainIndex]
    rw [hidx]
    dsimp only [Except.toOption, FindRecvChainKeyResultOwn]
    refine Entails.trans (by sep_cancel : _ ⊢
      ((ptsToU32 sretPtr .full 0#32 ∗ ptsTo (sretPtr + 4#64) .full tail36) ∗
        (RatchetStateOwn block rsPtr dqRs rs ∗ PublicKeyAt theirEkPtr dqEk theirEk)) ∗
      (ptsToUninit (ab 0) 32 ∗ emp)) (sepConj_mono_left _ ?_)
    refine Entails.trans ?_ (bupd_intro _)
    refine sepConj_mono_left _ ?_
    refine Entails.trans ?_ (sepExists_intro _ tail36)
    exact pure_sepConj_intro_left ⟨hsret40, htail36⟩ Entails.rfl
  | some idx =>
    have hlt : idx < rs.receiverChains.length := findIdx_lt_length hidx
    have hget : rs.receiverChains[idx]? = some rs.receiverChains[idx] := List.getElem?_eq_getElem hlt
    have hget_map : (rs.receiverChains.map ProtoChainData.ofReceiverChain)[idx]? =
        some (.ofReceiverChain rs.receiverChains[idx]) := by simp [hget]
    simp only [hidx, FindIdxRetRegs] at hret ⊢
    rcases hret with ⟨rfl, rfl⟩
    ir_branch hne; · exfalso; revert hne; decide
    ir_blk protoFindRecvChainKey_ir_1
    ir_branch hcs
    · exfalso
      have hlen64 : rs.receiverChains.length < 2 ^ 64 := by omega
      have h1 : (BitVec.ofNat 64 idx).toNat < (BitVec.ofNat 64 rs.receiverChains.length).toNat := by
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlen64]; exact hlt
      rw [AtomSep.subPState_c] at hcs
      simp only [BitVec.le_def, decide_eq_true_eq] at hcs; omega
    rw [protoChainSliceOwn_split block dqRs _ bufPtr idx _ hget_map]
    generalize helem : bufPtr + BitVec.ofNat 64 (104 * idx) = elemPtr
    dsimp only [ProtoChainOwn, ProtoChainData.ofReceiverChain]
    ir_pure_left helem104
    have hm104 : bufPtr + BitVec.ofNat 64 idx * BitVec.zeroExtend 64 104#32 = elemPtr := by
      rw [← helem,
          show BitVec.zeroExtend 64 (104#32 : BitVec 32) = BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) from rfl,
          mul_104_bv (by omega)]
    cases hck : rs.receiverChains[idx].chainKey with
    | none =>
      simp only [Option.map, OptProtoChainKeyOwn]
      ir_exists tailCk24; ir_pure_left ⟨hck32_bnd, htail24⟩
      ir_blk protoFindRecvChainKey_ir_2
      rw [hm104]; simp only [BitVec.add_assoc]; ir_steps
      ir_branch hbeq; swap; · exfalso; revert hbeq; decide
      have hsret_sp : ptsToUninit sretPtr 40 = (ptsToUninit sretPtr 4 ∗ ptsToUninit (sretPtr + 4#64) 4 ∗
          ptsToUninit (sretPtr + 8#64) 16 ∗ ptsToUninit (sretPtr + 24#64) 16) := by
        conv_lhs =>
          rw [show (40 : Nat) = 24 + 16 from rfl, ptsToUninit_add (by decide),
              show (24 : Nat) = 8 + 16 from rfl, ptsToUninit_add (by decide),
              show (8 : Nat) = 4 + 4 from rfl, ptsToUninit_add (by decide)]
        simp only [sepConj_assoc]
      ir_sep_rw [hsret_sp]
      ir_materialize_uninit (sretPtr + 4#64), pad4, hpad4
      ir_materialize_uninit (sretPtr + 24#64), tail16, htail16
      ir_blk protoFindRecvChainKey_ir_6
      rw [hsym1]; simp only [BitVec.add_assoc]
      have hpack_elem : (RustVecU8Own block elemPtr dqRs rs.receiverChains[idx].senderRatchetKey.serialize ∗
          RustVecU8Own block (elemPtr + 24#64) dqRs [] ∗
          DefsLayout.VecProtoMessageKeyOwn block (elemPtr + 48#64) dqRs (rs.receiverChains[idx].messageKeys.map .ofGenerator) ∗
          ptsToU64 (elemPtr + 72#64) dqRs DefsLayout.vecNoneNicheWord ∗
          ptsTo (elemPtr + 80#64) dqRs tailCk24) ⊢
          ProtoChainOwn block elemPtr dqRs (.ofReceiverChain rs.receiverChains[idx]) := by
        dsimp only [ProtoChainOwn, ProtoChainData.ofReceiverChain]
        rw [hck]; dsimp only [Option.map, OptProtoChainKeyOwn]
        refine pure_sepConj_intro_left helem104 ?_
        have hopt : (ptsToU64 (elemPtr + 72#64) dqRs DefsLayout.vecNoneNicheWord ∗ ptsTo (elemPtr + 80#64) dqRs tailCk24) ⊢
            ∃ₛ t : List (BitVec 8), ⌜(elemPtr + 72#64).toNat + 32 ≤ 2 ^ 64 ∧ t.length = 24⌝ ∗
              ptsToU64 (elemPtr + 72#64) dqRs DefsLayout.vecNoneNicheWord ∗ ptsTo ((elemPtr + 72#64) + 8#64) dqRs t := by
          refine Entails.trans ?_ (sepExists_intro _ tailCk24)
          refine pure_sepConj_intro_left ⟨hck32_bnd, htail24⟩ ?_
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
        sep_rw [hopt]; sep_cancel
      ir_sep_apply hpack_elem
      subst helem
      ir_sep_rw [← protoChainSliceOwn_split block dqRs _ bufPtr idx _ hget_map, ← hslice_ext]
      ir_sep_apply hpack_rs
      dsimp only [VDec.Lift.abiCallPostSret, specC, spec, ratchetFindRecvChainKeySpec,
        RatchetState.findReceiverChainKey, RatchetState.findReceiverChainIndex]
      rw [hidx]; dsimp only; rw [hget]; dsimp only; rw [hck]
      dsimp only [Except.toOption, FindRecvChainKeyResultOwn]
      refine Entails.trans (by sep_cancel : _ ⊢
        ((ptsToU32 sretPtr .full 2#32 ∗ ptsTo (sretPtr + 4#64) .full pad4 ∗
          ptsToU64 (sretPtr + 8#64) .full (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.id) ∗
          ptsToU64 (sretPtr + 16#64) .full (BitVec.zeroExtend 64 26#32) ∗
          ptsTo (sretPtr + 24#64) .full tail16 ∗
          ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.id) .discarded
            lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.bytes) ∗
          (RatchetStateOwn block rsPtr dqRs rs ∗ PublicKeyAt theirEkPtr dqEk theirEk)) ∗
        (ptsToUninit (ab 0) 32 ∗ emp)) (sepConj_mono_left _ ?_)
      refine Entails.trans ?_ (bupd_intro _)
      refine sepConj_mono_left _ ?_
      refine Entails.trans ?_ (sepExists_intro _ pad4)
      refine Entails.trans ?_ (sepExists_intro _ tail16)
      refine Entails.trans ?_ (sepExists_intro _ (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.id))
      refine Entails.trans ?_ (sepExists_intro _ lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.bytes)
      have hlen26 : lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom.bytes.length = 26 := by decide
      rw [show BitVec.zeroExtend 64 (26#32 : BitVec 32) = 26#64 from rfl, hlen26]
      exact pure_sepConj_intro_left
        ⟨hsret40, hpad4, htail16, hro297Ne, by decide, by rw [← hlen26]; exact hro297Bnd⟩ Entails.rfl
    | some ck =>
      simp only [Option.map, OptProtoChainKeyOwn, DefsLayout.ProtoChainKeyData.ofChainKey]
      ir_exists padCk4; ir_pure_left ⟨hck32_bnd, hpadCk4⟩
      have hunfold_ck : RustVecU8Own block (elemPtr + 72#64) dqRs (keyToBytes32 ck.key) =
          (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
            ⌜(elemPtr + 72#64).toNat + 24 ≤ 2 ^ 64 ∧ (keyToBytes32 ck.key).length ≤ cap ∧
              cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
            ptsToU64 (elemPtr + 72#64) dqRs (BitVec.ofNat 64 cap) ∗
            ptsToU64 (elemPtr + 72#64 + 8#64) dqRs bufPtr ∗
            ptsToU64 (elemPtr + 72#64 + 16#64) dqRs (BitVec.ofNat 64 (keyToBytes32 ck.key).length) ∗
            if cap = 0 then emp
            else ptsTo bufPtr dqRs (keyToBytes32 ck.key) ∗
              if dqRs = .full then
                ptsToUninit (bufPtr + BitVec.ofNat 64 (keyToBytes32 ck.key).length) (cap - (keyToBytes32 ck.key).length) ∗
                block bufPtr cap
              else emp) := rfl
      ir_sep_rw [hunfold_ck]
      ir_exists ckCap; ir_exists ckBuf; ir_pure_left ⟨hck24_bnd, hck_le, hck_63, hck_nz, hck_bnd⟩
      have hklen : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
      have hckCap_ne0 : ckCap ≠ 0 := by omega
      simp only [hklen, hckCap_ne0, ↓reduceIte]
      ir_blk protoFindRecvChainKey_ir_2
      rw [hm104]; simp only [BitVec.add_assoc]; ir_steps
      ir_branch hbeq; · exfalso; simp [ofNat64_add_one_ne_zero hck_63] at hbeq
      ir_blk protoFindRecvChainKey_ir_3
      ir_branch hne32; · exfalso; revert hne32; decide
      obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
        b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, hkEq⟩ :=
        list_len32_expand hklen
      rw [hkEq]
      have hsret_hold : ptsToUninit sretPtr 40 = (ptsToUninit sretPtr 35 ∗ ptsToUninit (sretPtr + 35#64) 1 ∗ ptsToUninit (sretPtr + 36#64) 4) := by
        conv_lhs =>
          rw [show (40 : Nat) = 36 + 4 from rfl, ptsToUninit_add (by decide),
              show (36 : Nat) = 35 + 1 from rfl, ptsToUninit_add (by decide)]
        simp only [sepConj_assoc]
      ir_sep_rw [hsret_hold]
      let holdB35 := ptsToUninit (sretPtr + 35#64) 1
      ir_sep_rw [show ptsToUninit (sretPtr + 35#64) 1 = holdB35 from rfl]
      ir_blk protoFindRecvChainKey_ir_4
      -- Merge ab 0[0..2], ab 0[2..3], ab 0[3..11] so load .X64 at ab 0 + 0 succeeds
      have hm_ab : (ptsTo (ab 0) .full (leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (word16OfBytesLE [b4, b5] 0)))) ∗
          ptsTo (ab 0 + 2#64) .full [BitVec.truncate 8 (BitVec.zeroExtend 64 b6)] ∗
          ptsTo (ab 0 + 3#64) .full (leBytes64 (word64OfBytesLE [b7, b8, b9, b10, b11, b12, b13, b14] 0))) =
          ptsTo (ab 0) .full [b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14] := by
        rw [le16_trunc_zext_w16, show BitVec.truncate 8 (BitVec.zeroExtend 64 b6) = b6 by bv_omega, le64_w64_8,
            ptsTo_merge (ab 0 + 2#64) (ab 0 + 3#64) [b6] _ (by simp) (by simp),
            ptsTo_merge (ab 0) (ab 0 + 2#64) [b4, b5] _ (by simp) (by simp)]; rfl
      ir_sep_rw [hm_ab]
      ir_steps
      -- Forget ab 0 back to ptsToUninit (ab 0) 32 while still inside wpOps (blocked on holdB35)
      have hf_ab : (ptsTo (ab 0) .full [b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14] ∗
          ptsToUninit (ab 0 + 11#64) 5 ∗
          ptsTo (ab 0 + 16#64) .full (leBytes64 (word64OfBytesLE [b23, b24, b25, b26, b27, b28, b29, b30] 0)) ∗
          ptsTo (ab 0 + 24#64) .full [BitVec.truncate 8 (BitVec.zeroExtend 64 b31)] ∗
          ptsToUninit (ab 0 + 25#64) 7) ⊢ |==> ptsToUninit (ab 0) 32 := by
        sep_rw [ptsTo_to_uninit (p := ab 0) (bs := [b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]) (n := 11) rfl,
                ptsTo_to_uninit (p := ab 0 + 16#64) (bs := leBytes64 (word64OfBytesLE [b23, b24, b25, b26, b27, b28, b29, b30] 0)) (n := 8) (AtomSep.Pure.leBytes64_length _),
                ptsTo_to_uninit (p := ab 0 + 24#64) (bs := [BitVec.truncate 8 (BitVec.zeroExtend 64 b31)]) (n := 1) rfl]
        refine Entails.trans ?_ (bupd_intro _)
        conv_rhs =>
          rw [show (32 : Nat) = 25 + 7 from rfl, ptsToUninit_add (by decide),
              show (25 : Nat) = 24 + 1 from rfl, ptsToUninit_add (by decide),
              show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide),
              show (16 : Nat) = 11 + 5 from rfl, ptsToUninit_add (by decide)]
        sep_cancel
      ir_sep_apply hf_ab
      dsimp only [holdB35]
      ir_steps
      -- Repack elemPtr and RatchetStateOwn
      have hpack_elem : (RustVecU8Own block elemPtr dqRs rs.receiverChains[idx].senderRatchetKey.serialize ∗
          RustVecU8Own block (elemPtr + 24#64) dqRs [] ∗
          DefsLayout.VecProtoMessageKeyOwn block (elemPtr + 48#64) dqRs (rs.receiverChains[idx].messageKeys.map .ofGenerator) ∗
          ptsToU64 (elemPtr + 72#64) dqRs (BitVec.ofNat 64 ckCap) ∗
          ptsToU64 (elemPtr + 80#64) dqRs ckBuf ∗ ptsToU64 (elemPtr + 88#64) dqRs 32#64 ∗
          ptsTo ckBuf dqRs [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
            b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] ∗
          (if dqRs = .full then ptsToUninit (ckBuf + 32#64) (ckCap - 32) ∗ block ckBuf ckCap else emp) ∗
          ptsToU32 (elemPtr + 96#64) dqRs ck.index ∗ ptsTo (elemPtr + 100#64) dqRs padCk4) ⊢
          ProtoChainOwn block elemPtr dqRs (.ofReceiverChain rs.receiverChains[idx]) := by
        dsimp only [ProtoChainOwn, ProtoChainData.ofReceiverChain]
        rw [hck]; dsimp only [Option.map, OptProtoChainKeyOwn, DefsLayout.ProtoChainKeyData.ofChainKey]
        refine pure_sepConj_intro_left helem104 ?_
        have hopt : (ptsToU64 (elemPtr + 72#64) dqRs (BitVec.ofNat 64 ckCap) ∗
            ptsToU64 (elemPtr + 80#64) dqRs ckBuf ∗ ptsToU64 (elemPtr + 88#64) dqRs 32#64 ∗
            ptsTo ckBuf dqRs [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
              b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] ∗
            (if dqRs = .full then ptsToUninit (ckBuf + 32#64) (ckCap - 32) ∗ block ckBuf ckCap else emp) ∗
            ptsToU32 (elemPtr + 96#64) dqRs ck.index ∗ ptsTo (elemPtr + 100#64) dqRs padCk4) ⊢
            ∃ₛ p : List (BitVec 8), ⌜(elemPtr + 72#64).toNat + 32 ≤ 2 ^ 64 ∧ p.length = 4⌝ ∗
              RustVecU8Own block (elemPtr + 72#64) dqRs (keyToBytes32 ck.key) ∗
              ptsToU32 ((elemPtr + 72#64) + 24#64) dqRs ck.index ∗ ptsTo ((elemPtr + 72#64) + 28#64) dqRs p := by
          refine Entails.trans ?_ (sepExists_intro _ padCk4)
          refine pure_sepConj_intro_left ⟨hck32_bnd, hpadCk4⟩ ?_
          dsimp only [RustVecU8Own]
          refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ ckCap))
          refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ ckBuf))
          simp only [hckCap_ne0, ↓reduceIte, hkEq, BitVec.add_assoc, BitVec.reduceAdd]
          refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hck24_bnd, hck_le, hck_63, hck_nz, hck_bnd⟩ Entails.rfl))
          sep_cancel
        sep_rw [hopt]; sep_cancel
      ir_sep_apply hpack_elem
      subst helem
      ir_sep_rw [← protoChainSliceOwn_split block dqRs _ bufPtr idx _ hget_map, ← hslice_ext]
      ir_sep_apply hpack_rs
      dsimp only [VDec.Lift.abiCallPostSret, specC, spec, ratchetFindRecvChainKeySpec,
        RatchetState.findReceiverChainKey, RatchetState.findReceiverChainIndex]
      rw [hidx]; dsimp only; rw [hget]; dsimp only; rw [hck]
      dsimp only [Except.toOption, FindRecvChainKeyResultOwn, ChainKeyAt,
        ptsToU64, ptsToU32, AtomSep.ptsToU16, AtomSep.ptsToU8, List.take, List.drop, List.headD]
      simp only [hkEq, Nat.reduceMod, le64_w64_8, w64_lo32_8, w64_b4_8, w64_b56_8, w64_b7_8,
        BitVec.add_assoc, BitVec.reduceAdd]
      have hb31 : [BitVec.truncate 8 (BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.zeroExtend 32 b31)))] = [b31] := by
        congr 1; apply BitVec.eq_of_toNat_eq; simp
      rw [hb31]
      refine Entails.trans (by sep_cancel : _ ⊢
        ((ptsTo sretPtr .full (leBytes64 (BitVec.zeroExtend 64 1#32 ||| (BitVec.zeroExtend 64 (word32OfBytesLE [b0, b1, b2, b3] 0) <<< 32))) ∗
          ptsTo (sretPtr + 8#64) .full [b4, b5, b6, b7, b8, b9, b10, b11] ∗
          ptsTo (sretPtr + 16#64) .full [b12, b13] ∗ ptsTo (sretPtr + 18#64) .full [b14] ∗
          ptsTo (sretPtr + 19#64) .full [b15, b16, b17, b18] ∗ ptsTo (sretPtr + 23#64) .full [b19] ∗
          ptsTo (sretPtr + 24#64) .full [b20, b21] ∗ ptsTo (sretPtr + 26#64) .full [b22] ∗
          ptsTo (sretPtr + 27#64) .full [b23, b24, b25, b26, b27, b28, b29, b30] ∗
          ptsTo (sretPtr + 35#64) .full [b31] ∗
          ptsTo (sretPtr + 36#64) .full (leBytes32 ck.index)) ∗
          (RatchetStateOwn block rsPtr dqRs rs ∗ PublicKeyAt theirEkPtr dqEk theirEk)) ∗
        (ptsToUninit (ab 0) 32 ∗ emp)) (sepConj_mono_left _ ?_)
      have hlo8 : leBytes64 (BitVec.zeroExtend 64 1#32 ||| (BitVec.zeroExtend 64 (word32OfBytesLE [b0, b1, b2, b3] 0) <<< 32)) =
          leBytes32 1#32 ++ [b0, b1, b2, b3] := by
        have h32 := le32_w32_4 b0 b1 b2 b3
        generalize word32OfBytesLE [b0, b1, b2, b3] 0 = w at h32 ⊢
        simp only [leBytes32, List.cons.injEq, and_true] at h32
        rcases h32 with ⟨rfl, rfl, rfl, rfl⟩
        simp only [leBytes64, leBytes32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext i hi; rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> (try omega) <;> simp)
      rw [hlo8]
      refine Entails.trans ?_ (bupd_intro _)
      refine sepConj_mono_left _ ?_
      rw [pure_eq_emp hsret40, emp_sepConj, pure_eq_emp (by bv_omega : (sretPtr + 4#64).toNat + 36 ≤ 2 ^ 64), emp_sepConj]
      sep_rw [merge_ck32_pieces sretPtr b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
        b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31]
      sep_cancel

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

end LibsignalBinary.Proofs.Protocol.DoubleRatchet1
