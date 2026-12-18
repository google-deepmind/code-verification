/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm4a -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.FnSound
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.ProtoPksmNewDecomp
meta import Lean

/-!
# `PreKeySignalMessage::new` End-to-End Verification (`P033`, `Protocol.CodecsPksm5`)

Completes the `0-sorry` VDec verification of `P033` `PreKeySignalMessage::new` (`549` words at
`pksmNewAtom` / `pksmNewSym`) in [LibsignalBinary](../../../README.md), proving
`pksm_new_atom_ok`, `pksm_new_sym_ok`, and `pksm_new_sym_need_ok` against
`CodecsPksm1.pksmNewSpec` (`rfl`-identical to `Cli.ExtDepsProtocol1.pksmNewSpec`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm5

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac Entails SepProp SepPersistent
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
  bupd_mono sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists sepExists_intro sepExists_elim sepExists_mono
  sepImp_mp pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
open CryptoGames.LibsignalSession (PublicKey IdentityKey SignalMessage versionByte)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage ProtoPreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCoreCtx)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own RustBoxSliceOwn OptBoxSliceOwn PublicKeyAt IdentityKeyAt SignalMessageOwn
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  vecU8ClonePhysCost vecU8CloneSlotsCost max_malloc_req_lt_pow63 memcpy_in_rt
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn publicKeySerializeSpec public_key_serialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  VecU8CapOwn ProtocolProstPrimitives prostEncodeVarintCapSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  WireVecSlot OptWireVecSlotAt OptU32WordAt
  ProtoWirePreKeySignalMessageHdr ProtoWirePreKeySignalMessageAt
  protoWirePreKeySignalMessageEncodedLen
  wirePreKeySignalMessageEncodedLenSpec wire_prekey_signal_message_encoded_len_ctx_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (
  prostBytesField_eq_spqr prostUint32Field_eq_spqr
  vecU8CapOwn_open_push1 vecU8CapOwn_close_push1
  vecU8CapOwn_open_copy vecU8CapOwn_close_copy
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (
  pksmNewAtom pksmNewSym OptPreKeyIdAt OptKyberPayloadOwn
  PreKeySignalMessageOwn PreKeySignalMessageResultOwn pksmBuild pksmNewSpec
  protoWirePreKeySignalMessageEncodedLen_eq
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm4a (
  pksmProtoMsg optKyberLen optKyberClonePhys optKyberCloneSlots
  pksmNewPhysCost pksmNewSlotsCost pksmNewPhysNeed pksmNewSlotsNeed pksmNewStackNeed
  PksmNewBounded pubKey_serialize_len idKey_serialize_len
  pksmProtoMsg_encode_len_bound pksmNewPhysCost_le_need pksmNewSlotsCost_le_need
  cmn1_false_of_lt63 freeBlockNoRefundSpec dealloc_no_refund_in_runtime_ctx
  reloc_signalMessage reloc_optKyberPayload pack_optPreKeyId pack_optU32WordAt
  pack_boxSlice_nonempty ptsToU32_pair_eq
)
open VDec.IR (CalleeEnv IRReaches IRCallSpec Val)
open VDec.Lift (
  abiCallSpec calleeEnvOfList calleeAbiEnvTail_ofList
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOkTail_data
  stackArgsOwn fnAbiBridgeStack_of_fixed liftFnAtom_sound_tail_stack
  checkFnDecompiled_withMaxCalleeStack allBlockIn64_withMaxCalleeStack
)
open GeneratedLean.VDec.ProtoPksmNewDecomp (
  protoPksmNewMachCFG protoPksmNewHints protoPksmNewIR protoPksmNew_decompiled protoPksmNew_all64
  protoPksmNew_ir_0 protoPksmNew_ir_1 protoPksmNew_ir_4 protoPksmNew_ir_5 protoPksmNew_ir_6 protoPksmNew_ir_7 protoPksmNew_ir_8 protoPksmNew_ir_9
  protoPksmNew_ir_10 protoPksmNew_ir_13 protoPksmNew_ir_14 protoPksmNew_ir_15 protoPksmNew_ir_16 protoPksmNew_ir_17 protoPksmNew_ir_18 protoPksmNew_ir_21
  protoPksmNew_ir_22 protoPksmNew_ir_23 protoPksmNew_ir_24 protoPksmNew_ir_25 protoPksmNew_ir_26 protoPksmNew_ir_27 protoPksmNew_ir_28 protoPksmNew_ir_29
  protoPksmNew_ir_30 protoPksmNew_ir_31 protoPksmNew_ir_32 protoPksmNew_ir_33 protoPksmNew_ir_34 protoPksmNew_ir_35 protoPksmNew_ir_36 protoPksmNew_ir_37
  protoPksmNew_ir_38 protoPksmNew_ir_39 protoPksmNew_ir_40 protoPksmNew_ir_41 protoPksmNew_ir_42 protoPksmNew_ir_43 protoPksmNew_ir_44 protoPksmNew_ir_45
  protoPksmNew_ir_46 protoPksmNew_ir_47 protoPksmNew_ir_48 protoPksmNew_ir_49 protoPksmNew_ir_50 protoPksmNew_ir_55 protoPksmNew_ir_56 protoPksmNew_ir_57
  protoPksmNew_ir_58 protoPksmNew_ir_59 protoPksmNew_ir_60 protoPksmNew_ir_61 protoPksmNew_ir_62 protoPksmNew_ir_63)

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

private meta def isNatLikeType (ty : Lean.Expr) : Bool :=
  let h := ty.cleanupAnnotations.getAppFn
  h.isConstOf ``Nat || h.isConstOf ``Int || h.isConstOf ``Fin || h.isConstOf ``BitVec

private meta partial def isArithProp (ty : Lean.Expr) : Bool :=
  let ty := ty.cleanupAnnotations
  let h := ty.getAppFn
  if h.isConstOf ``Eq || h.isConstOf ``Ne || h.isConstOf ``LE.le ||
     h.isConstOf ``LT.lt || h.isConstOf ``GE.ge || h.isConstOf ``GT.gt then
    let args := ty.getAppArgs
    args.size >= 1 && isNatLikeType args[0]!
  else if h.isConstOf ``Not then
    let args := ty.getAppArgs
    args.size == 1 && isArithProp args[0]!
  else if h.isConstOf ``And || h.isConstOf ``Or then
    let args := ty.getAppArgs
    args.size == 2 && (isArithProp args[0]! || isArithProp args[1]!)
  else false

private meta def fvarsOverlap (a b : Lean.FVarIdSet) : Bool :=
  a.any fun fv => b.contains fv

private meta def pmOmegaCore (g : Lean.MVarId) : Lean.MetaM Unit := do
  if (← Lean.Meta.withReducibleAndInstances do
      let saved ← Lean.saveState
      try g.assumption; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  if (← Lean.Meta.withReducible do
      let saved ← Lean.saveState
      try g.refl; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  let isFalseGoal := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations.isConstOf ``False
  let g ← if isFalseGoal then pure g else do
    let some g' ← g.falseOrByContra | return
    pure g'
  g.withContext do
    let type ← g.getType
    let lctx ← Lean.getLCtx
    let tryFacts (facts : List Lean.Expr) : Lean.MetaM Bool := do
      let saved ← Lean.saveState
      try
        let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
        Lean.Elab.Tactic.Omega.omega facts g'.mvarId! {}
        let prf ← Lean.instantiateMVars g'
        g.assign prf
        return true
      catch _ =>
        Lean.restoreState saved
        return false
    let mut negFVar? : Option Lean.FVarId := none
    if !isFalseGoal then
      for decl in lctx do
        if decl.isImplementationDetail then continue
        negFVar? := some decl.fvarId
    let mut cands : Array (Lean.Expr × Lean.FVarIdSet × Bool) := #[]
    for decl in lctx do
      if decl.isImplementationDetail then continue
      if some decl.fvarId == negFVar? then continue
      let ty ← Lean.instantiateMVars decl.type
      if !(← Lean.Meta.isProp ty) then continue
      if !isArithProp ty then continue
      let fvs := (Lean.collectFVars {} ty).fvarSet
      let isAnd := ty.cleanupAnnotations.getAppFn.isConstOf ``And
      cands := cands.push (decl.toExpr, fvs, !isAnd)
    if let some negFVar := negFVar? then
      let negExpr := Lean.mkFVar negFVar
      let negTy ← Lean.instantiateMVars (← Lean.Meta.inferType negExpr)
      if (← tryFacts [negExpr]) then return
      let seed0 := (Lean.collectFVars {} negTy).fvarSet
      let mut t1a : Array Lean.Expr := #[negExpr]
      let mut t1b : Array Lean.Expr := #[negExpr]
      let mut fvs1 := seed0
      for (e, fvs, nonAnd) in cands do
        if fvarsOverlap fvs seed0 then
          t1b := t1b.push e
          if nonAnd then t1a := t1a.push e
          fvs1 := fvs.foldl (init := fvs1) fun acc fv => acc.insert fv
      if t1a.size > 1 && (← tryFacts t1a.toList) then return
      if t1b.size > t1a.size && (← tryFacts t1b.toList) then return
      let mut t2 : Array Lean.Expr := #[negExpr]
      for (e, fvs, _) in cands do
        if fvarsOverlap fvs fvs1 then
          t2 := t2.push e
      if t2.size > t1b.size && (← tryFacts t2.toList) then return
      let mut t3 : Array Lean.Expr := #[negExpr]
      for (e, _, _) in cands do
        t3 := t3.push e
      if (← tryFacts t3.toList) then return
    else
      let mut t3 : Array Lean.Expr := #[]
      for (e, _, _) in cands do
        t3 := t3.push e
      if t3.size > 0 && (← tryFacts t3.toList) then return
    let allHyps := (← Lean.getLocalHyps).toList
    let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
    Lean.Elab.Tactic.Omega.omega allHyps g'.mvarId! {}
    let prf ← Lean.instantiateMVars g'
    g.assign prf

local elab "pm_omega" : tactic => Lean.Elab.Tactic.liftMetaFinishingTactic pmOmegaCore

private theorem bv_off_bnd {p : BitVec 64} {M len : Nat} {off : BitVec 64}
    (hb : p.toNat + M ≤ 2 ^ 64) (ho : off.toNat + len ≤ M) :
    (p + off).toNat + len ≤ 2 ^ 64 := by
  by_cases hl : len = 0
  · subst hl; have := (p + off).isLt; pm_omega
  · rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by pm_omega : p.toNat + off.toNat < 2 ^ 64)]; pm_omega

local macro "pm_bv_omega" : tactic => `(tactic| first
  | (simp only [BitVec.add_assoc]; rfl)
  | (apply bv_off_bnd; assumption; decide)
  | (simp only [BitVec.add_assoc]; apply bv_off_bnd; assumption; decide)
  | (simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; pm_omega)
  | bv_omega)

/-! ## 1. Pure & Spatial Helpers -/

private def opkMatches (opkId : Option (BitVec 32)) (t v : BitVec 32) : Prop :=
  match opkId with
  | none => t = 0#32
  | some id => t = 1#32 ∧ v = id

private def optKyberBufOwn (block : BitVec 64 → Nat → SepProp) (kpClonePtr : BitVec 64)
    (kyberOpt : Option KyberPayload) : SepProp :=
  match kyberOpt with
  | none => emp
  | some kp => if kp.ciphertext.length = 0 then emp else ptsTo kpClonePtr .full kp.ciphertext ∗ block kpClonePtr kp.ciphertext.length

private theorem ofNat64_bit63_false {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n)[63] = false := by
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)]
  exact Nat.testBit_lt_two_pow h

private theorem trunc32_zext64 (w : BitVec 32) :
    (w.zeroExtend 64).truncate 32 = w := BitVec.setWidth_setWidth_of_le w (by decide)

private theorem sub1_slt_false (x : BitVec 64) (h1 : 1 ≤ x.toNat) (h2 : x.toNat < 2 ^ 63) :
    ((AtomSep.subPState x 1#64).n != (AtomSep.subPState x 1#64).v) = false := by
  have hlt : ((AtomSep.subPState x 1#64).n != (AtomSep.subPState x 1#64).v) = BitVec.slt x 1#64 :=
    AtomSep.conditionHolds_LT_sub x 1#64
  rw [hlt, BitVec.slt, BitVec.toInt_eq_toNat_cond, show (1#64 : BitVec 64).toInt = 1 from rfl]
  simp only [show 2 * x.toNat < 2 ^ 64 by pm_omega, ↓reduceIte, decide_eq_false_iff_not]; pm_omega

private theorem prostKey_eq {tag wt : Nat} {b : BitVec 8}
    (hlt : 8 * tag + wt < 128) (hb : BitVec.ofNat 8 (8 * tag + wt) = b) :
    CryptoGames.LibsignalSessionApi.Prost.key tag wt = [b] := by
  unfold CryptoGames.LibsignalSessionApi.Prost.key
  rw [CryptoGames.LibsignalSessionApi.Prost.varint]; simp [hlt, hb]

private theorem bv64_add_bound (p : BitVec 64) (a b cap : Nat)
    (h1 : p.toNat + cap ≤ 2 ^ 64) (h2 : a + b ≤ cap) :
    (p + BitVec.ofNat 64 a).toNat + b ≤ 2 ^ 64 := by
  by_cases hb : b = 0
  · subst hb; have := (p + BitVec.ofNat 64 a).isLt; pm_omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by pm_omega : p.toNat + a < 2 ^ 64)]; pm_omega

private theorem abiCallPre_freeBlockNoRefund
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr len align : BitVec 64) (req pa sa sn : Nat) :
    VDec.Lift.abiCallPre (freeBlockNoRefundSpec heap block ptr req pa sa sn) 3
      [.i64 ptr, .i64 len, .i64 align] =
      (⌜ptr = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap pa sa) := rfl

private theorem abiCallPost_freeBlockNoRefund
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req pa sa sn : Nat) (args : List Val) :
    VDec.Lift.abiCallPost (freeBlockNoRefundSpec heap block ptr req pa sa sn) args 0 [] =
      heap pa sa := rfl

private theorem u64_pack_u32 (lo hi : BitVec 32) :
    leBytes64 (lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 32)) =
      leBytes32 lo ++ leBytes32 hi := by
  apply List.ext_getElem
  · simp [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length]
  · intro i hi1 _
    have hi8 : i < 8 := by simpa [AtomSep.Pure.leBytes64_length] using hi1
    interval_cases i <;> simp [leBytes64, leBytes32] <;>
      (ext j hj; interval_cases j <;> simp)

private theorem u32_pair_of_pack (p : BitVec 64) (lo hi : BitVec 32) :
    ptsToU64 p .full (lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 32)) =
      (ptsToU32 p .full lo ∗ ptsToU32 (p + 4#64) .full hi) := by
  unfold ptsToU64 ptsToU32
  rw [u64_pack_u32, ptsTo_append (by simp [AtomSep.Pure.leBytes32_length]),
      AtomSep.Pure.leBytes32_length]

private theorem ptsTo_split32_2Q (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (hl : bs.length = 32) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗ ptsToU128 (p + 16#64) dq (word128OfBytesLE bs 16)) := by
  unfold ptsToU128
  conv_lhs => rw [← List.take_append_drop 16 bs]
  rw [ptsTo_append (by simp [hl]), List.length_take_of_le (by pm_omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by pm_omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by pm_omega),
      List.drop_zero, show (bs.drop 16).take 16 = bs.drop 16 from List.take_of_length_le (by simp [hl])]

private theorem ptsTo_split24_QX (p : BitVec 64) (bs : List (BitVec 8)) (hl : bs.length = 24) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗ ptsToU64 (p + 16#64) .full (word64OfBytesLE bs 16)) := by
  unfold ptsToU128 ptsToU64
  conv_lhs => rw [← List.take_append_drop 16 bs]
  rw [ptsTo_append (by simp [hl]), List.length_take_of_le (by pm_omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by pm_omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by pm_omega),
      List.drop_zero, show (bs.drop 16).take 8 = bs.drop 16 from List.take_of_length_le (by simp [hl])]

private theorem ptsTo_split120_qs (p : BitVec 64) (bs : List (BitVec 8)) (hl : bs.length = 120) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗ ptsToU128 (p + 16#64) .full (word128OfBytesLE bs 16) ∗
       ptsToU128 (p + 32#64) .full (word128OfBytesLE bs 32) ∗ ptsToU128 (p + 48#64) .full (word128OfBytesLE bs 48) ∗
       ptsToU128 (p + 64#64) .full (word128OfBytesLE bs 64) ∗ ptsToU128 (p + 80#64) .full (word128OfBytesLE bs 80) ∗
       ptsToU128 (p + 96#64) .full (word128OfBytesLE bs 96) ∗ ptsToU64 (p + 112#64) .full (word64OfBytesLE bs 112)) := by
  have step16 : ∀ (q : BitVec 64) (k : Nat) (hk : k + 16 ≤ bs.length),
      ptsTo q .full (bs.drop k) =
        (ptsToU128 q .full (word128OfBytesLE bs k) ∗ ptsTo (q + 16#64) .full (bs.drop (k + 16))) := by
    intro q k hk; unfold ptsToU128
    conv_lhs => rw [← List.take_append_drop 16 (bs.drop k)]
    rw [ptsTo_append (by simp [List.length_take, List.length_drop]; pm_omega),
        List.length_take_of_le (by simp [List.length_drop]; pm_omega),
        List.drop_drop, AtomSep.Pure.leBytes128_word128OfBytesLE (by pm_omega)]
  have h0 : bs = bs.drop 0 := by simp
  conv_lhs => rw [h0]
  rw [step16 p 0 (by pm_omega), step16 (p + 16#64) 16 (by pm_omega),
      step16 (p + 16#64 + 16#64) 32 (by pm_omega), step16 (p + 16#64 + 16#64 + 16#64) 48 (by pm_omega),
      step16 (p + 16#64 + 16#64 + 16#64 + 16#64) 64 (by pm_omega),
      step16 (p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) 80 (by pm_omega),
      step16 (p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) 96 (by pm_omega)]
  unfold ptsToU64
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by pm_omega),
      show (bs.drop 112).take 8 = bs.drop 112 from List.take_of_length_le (by simp [hl])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem bv64_sub_ofNat (a b : Nat) (ha : a < 2 ^ 63) (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : a % 2 ^ 64 = a := Nat.mod_eq_of_lt (by pm_omega)
  have h2 : b % 2 ^ 64 = b := Nat.mod_eq_of_lt (by pm_omega)
  have h3 : (a - b) % 2 ^ 64 = a - b := Nat.mod_eq_of_lt (by pm_omega)
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1, h2, h3,
      show (2 ^ 64 - b + a) % 2 ^ 64 = (2 ^ 64 + (a - b)) % 2 ^ 64 by congr 1; pm_omega,
      Nat.add_mod_left, h3]

private theorem pksm_sub_ne_zero (cap len : Nat) (hcap : cap < 2 ^ 63) (hlt : len < cap) :
    (BitVec.ofNat 64 cap == BitVec.ofNat 64 len) = false := by
  rw [beq_eq_false_iff_ne]; intro h
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega),
      Nat.mod_eq_of_lt (by pm_omega)] at ht; pm_omega

private theorem pksm_append_bytes_check (cap len n : Nat) (hcap : cap < 2 ^ 63) (hle : len + n ≤ cap) :
    ((AtomSep.subPState (BitVec.ofNat 64 n) (BitVec.ofNat 64 cap - BitVec.ofNat 64 len)).c &&
      !(BitVec.ofNat 64 n == BitVec.ofNat 64 cap - BitVec.ofNat 64 len)) = false := by
  rw [bv64_sub_ofNat cap len hcap (by pm_omega), VDec.IR.subPState_c_eq_decide,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by pm_omega), Nat.mod_eq_of_lt (by pm_omega)]
  by_cases heq : n = cap - len
  · simp [heq]
  · simp [show ¬(cap - len ≤ n) by pm_omega]

private theorem pksm_ls_equal_check (n : Nat) :
    ((AtomSep.subPState (BitVec.ofNat 64 n) (BitVec.ofNat 64 n)).c &&
      !(BitVec.ofNat 64 n == BitVec.ofNat 64 n)) = false := by simp

private theorem pksm_ver_byte_trunc (w0 : BitVec 64) :
    BitVec.truncate 8 (4#32 ||| (w0.truncate 32 <<< 4)) = versionByte (w0.truncate 8) := by
  unfold versionByte CryptoGames.LibsignalSession.currentVersion
  ext i hi; interval_cases i <;> simp

private theorem pksm_ver_trunc8 (w0 : BitVec 64) :
    (w0.truncate 32).truncate 8 = w0.truncate 8 := by
  ext i hi; simp

private theorem pksm_zext32_trunc32 (w : BitVec 64) :
    ((w.truncate 32).zeroExtend 64).truncate 32 = w.truncate 32 := by
  ext i hi; simp

/-! ## 2. VDec Callee Environment for `P033` `PreKeySignalMessage::new` -/

private def pksmNewCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : CalleeEnv :=
  calleeEnvOfList pl protoPksmNewMachCFG.symSigs [
    -- 0: __rust_alloc
    fun s => ∃ pa sa, s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed),
    -- 1: __rust_dealloc (normal + tail call)
    fun s => ∃ ptr size pa sa,
      s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed),
    -- 2: __rust_realloc (dead)
    fun _ => False,
    -- 3: __rust_no_alloc_shim_is_unstable_v2
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    -- 4: PublicKey::serialize
    fun s => ∃ pkPtr dq pk pa sa, s = abiCallSpec 1 2 (publicKeySerializeSpec m pkPtr dq pk pa sa),
    -- 5: memcpy
    fun s => ∃ dq srcBs, s = abiCallSpec 3 1 (memcpyUninitSpec dq srcBs),
    -- 6: prost::encoding::encode_varint
    fun s => ∃ val vecPtr bufPtr cap bs,
      s = abiCallSpec 2 1 (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs),
    -- 7: RawVec::grow_one (dead)
    fun _ => False,
    -- 8: proto::wire::PreKeySignalMessage::encoded_len
    fun s => ∃ ptr dq hdr, s = abiCallSpec 1 1 (wirePreKeySignalMessageEncodedLenSpec ptr dq hdr)
  ]

private theorem pksm_new_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (subStack : Nat) (hsub : Nat.max 48 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed) ≤ subStack)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    VDec.Lift.CalleeAbiEnvTail onExit pksmNewAtom pl ctx subStack (368 + subStack)
      protoPksmNewMachCFG.symSigs (pksmNewCallees m) protoPksmNewMachCFG.sretSyms := by
  have hnoVen : ∀ r, r ∈ pksmNewAtom.relocs →
      r.kind = Arm64.Obj.RelocKind.call26 ∨ r.kind = Arm64.Obj.RelocKind.jump26 →
      pl.veneerAt pksmNewAtom.id r.offset = none :=
    fun r _ _ => hpl.no_veneers pksmNewAtom.id r.offset
  have hleTail : subStack ≤ 368 + subStack := by pm_omega
  simp only [Nat.max_le] at hsub
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
    fun dq srcBs => memcpy_in_rt dq srcBs hpl hrt
  refine calleeAbiEnvTail_ofList fun i _ h => ?_
  match i with
  | 0 =>
    cases h
    exact (calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk)
      fun _ ⟨pa, sa, hs⟩ =>
        ⟨rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
          by dsimp [rdlAllocSpec]; pm_omega, rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm⟩).toTail hleTail
  | 1 =>
    cases h
    exact (calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk)
      fun _ ⟨ptr, size, pa, sa, hs⟩ =>
        ⟨freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed, hs,
          ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [freeBlockNoRefundSpec]; pm_omega,
          dealloc_no_refund_in_runtime_ctx m ptr size pa sa hpl hrt hm⟩).toTail hleTail
  | 2 => cases h; exact calleeEntryOkTail_data
  | 3 =>
    cases h
    exact (calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk)
      fun _ hs => ⟨rustNoAllocShimSpec, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
        by dsimp [rustNoAllocShimSpec]; pm_omega, hshim⟩).toTail hleTail
  | 4 =>
    cases h
    exact (calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk)
      fun _ ⟨pkPtr, dq, pk, pa, sa, hs⟩ =>
        ⟨publicKeySerializeSpec m pkPtr dq pk pa sa, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
          by dsimp [publicKeySerializeSpec]; pm_omega,
          public_key_serialize_sym_ok m pkPtr dq pk pa sa hpl rt hcore hrt hm⟩).toTail hleTail
  | 5 =>
    cases h
    exact (calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk)
      fun _ ⟨dq, srcBs, hs⟩ =>
        ⟨memcpyUninitSpec dq srcBs, hs, {}, by dsimp [memcpyUninitSpec]; pm_omega, hmemcpy dq srcBs⟩).toTail hleTail
  | 6 =>
    cases h
    exact (calleeEntryOk_abi_atom rfl (fun r hr hk _ => hnoVen r hr hk)
      fun _ ⟨val, vecPtr, bufPtr, cap, bs, hs⟩ =>
        ⟨prostEncodeVarintCapSpec val vecPtr bufPtr cap bs, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
          by dsimp [prostEncodeVarintCapSpec]; pm_omega, prost.encode_varint_cap_ok val vecPtr bufPtr cap bs⟩).toTail hleTail
  | 7 => cases h; exact calleeEntryOkTail_data
  | 8 =>
    cases h
    exact (calleeEntryOk_abi_atom rfl (fun r hr hk _ => hnoVen r hr hk)
      fun _ ⟨ptr, dq, hdr, hs⟩ =>
        ⟨wirePreKeySignalMessageEncodedLenSpec ptr dq hdr, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
          by dsimp [wirePreKeySignalMessageEncodedLenSpec]; pm_omega,
          wire_prekey_signal_message_encoded_len_ctx_ok ptr dq hdr hcodecs⟩).toTail hleTail
  | _ + 9 => cases h

/-! ## 3. Core `P033` `PreKeySignalMessage::new` Proof via VDec (`0-sorry`) -/

set_option maxHeartbeats 1600000 in
/-- `P033`: `PreKeySignalMessage::new` satisfies `pksmNewSpec` at `pl.atomAddr pksmNewAtom.id`. -/
theorem pksm_new_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr : BitVec 64) (dqBk dqIk : Dfrac) (ver : BitVec 8)
    (regId : BitVec 32) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (kyberOpt : Option KyberPayload) (baseKey : PublicKey) (ik : IdentityKey) (sm : SignalMessage)
    (innerAddrs : Option (List (BitVec 8))) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hbnd : PksmNewBounded kyberOpt sm)
    (hphys_cost : pksmNewPhysCost regId opkId spkId kyberOpt baseKey ik sm ≤ physNeed)
    (hslots_cost : pksmNewSlotsCost regId opkId spkId kyberOpt baseKey ik sm ≤ slotsNeed)
    (hstk : pksmNewStackNeed m ≤ stackNeed) :
    AbiCallOk onExit (pl.atomAddr pksmNewAtom.id) ctx
      (pksmNewSpec m.Heap m.Block pksmBuild sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk
        ver regId opkId spkId kyberOpt baseKey ik sm innerAddrs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmNewAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)
  let mcs := stackNeed - 368
  let hintsMcs := { protoPksmNewHints with layout := { protoPksmNewHints.layout with maxCalleeStack := mcs } }
  let abiSpec := pksmNewSpec m.Heap m.Block pksmBuild sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk
    ver regId opkId spkId kyberOpt baseKey ik sm innerAddrs
    physAvail slotsAvail physNeed slotsNeed stackNeed
  let irSpec : IRCallSpec :=
    { pre := fun args =>
        ∃ₛ w0 w1 w2 w3 w4 : BitVec 64,
          ⌜args = [.i64 sretPtr, .i64 w0, .i64 w1, .i64 w2, .i64 w3, .i64 w4,
                   .i64 kyberOptPtr, .i64 baseKeyPtr, .i64 ikPtr, .i64 smPtr] ∧
            w0.truncate 8 = ver ∧ w1.truncate 32 = regId ∧
            opkMatches opkId (w2.truncate 32) (w3.truncate 32) ∧
            w4.truncate 32 = spkId ∧
            sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 248 ≤ 2 ^ 64 ∧
            physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
          ptsToUninit sretPtr 248 ∗
          OptKyberPayloadOwn m.Block kyberOptPtr .full kyberOpt ∗
          PublicKeyAt baseKeyPtr dqBk baseKey ∗
          IdentityKeyAt ikPtr dqIk ik ∗
          SignalMessageOwn m.Block smPtr .full sm innerAddrs ∗
          m.Heap physAvail slotsAvail
      post := fun _ rv =>
        ⌜rv = []⌝ ∗
        ∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          PreKeySignalMessageResultOwn m.Block sretPtr .full
            ((pksmBuild ver regId opkId spkId kyberOpt baseKey ik sm).map (·, innerAddrs)) ∗
          ptsToUninit kyberOptPtr 24 ∗
          PublicKeyAt baseKeyPtr dqBk baseKey ∗
          IdentityKeyAt ikPtr dqIk ik ∗
          ptsToUninit smPtr 120 ∗
          m.Heap pa sa }
  have hentryBin : hintsMcs.blockIns[protoPksmNewMachCFG.entry]? =
      some (protoPksmNewHints.blockIns[0]'(by decide)) := rfl
  have hstack1 : ∀ sp : BitVec 64, ptsToU64 sp .full smPtr = stackArgsOwn sp .full [smPtr] := fun sp => by
    dsimp only [stackArgsOwn, VDec.Lift.stackArgsOwnAux]; simp only [BitVec.add_zero, sepConj_emp]
  have hbridge : VDec.Lift.FnAbiBridgeStack hintsMcs
      (protoPksmNewHints.blockIns[0]'(by decide)) irSpec abiSpec := by
    refine fnAbiBridgeStack_of_fixed (retCount := 0) .full [smPtr] rfl
      (by simp only [List.length_cons, List.length_nil]; decide) rfl
      (by dsimp only [abiSpec, pksmNewSpec, mcs, hintsMcs, protoPksmNewHints]; unfold pksmNewStackNeed at hstk; pm_omega)
      (fun rb0 => ?_) (fun rb0 rb' _ => ?_)
    · dsimp only [abiSpec, pksmNewSpec, irSpec, VDec.Lift.readEntryLocValsStack, protoPksmNewHints]
      refine pure_sepConj_elim_left fun ⟨hx8, hx0, hx1, hopk, hx4, hx5, hx6, hx7, _hsp8, hsAl, hs248, hp, hs⟩ => ?_
      refine Entails.trans (by rw [hstack1]; sep_perm) (sepConj_mono_right _ ?_)
      refine Entails.trans ?_ (sepExists_intro _ rb0.x0)
      refine Entails.trans ?_ (sepExists_intro _ rb0.x1)
      refine Entails.trans ?_ (sepExists_intro _ rb0.x2)
      refine Entails.trans ?_ (sepExists_intro _ rb0.x3)
      refine Entails.trans ?_ (sepExists_intro _ rb0.x4)
      refine pure_sepConj_intro_left ⟨?_, hx0, hx1, by cases opkId <;> exact hopk, hx4, hsAl, hs248, hp, hs⟩ (by sep_perm)
      change ([Val.i64 rb0.x8, Val.i64 rb0.x0, Val.i64 rb0.x1, Val.i64 rb0.x2, Val.i64 rb0.x3,
        Val.i64 rb0.x4, Val.i64 rb0.x5, Val.i64 rb0.x6, Val.i64 rb0.x7, Val.i64 smPtr] : List Val) = _
      simp only [hx8, hx5, hx6, hx7]
    · dsimp only [abiSpec, pksmNewSpec, irSpec, VDec.Lift.readCallRetVals]
      rw [← hstack1]
      refine Entails.trans (sepConj_mono_right _ (pure_sepConj_elim_left fun _ => Entails.rfl)) ?_
      rw [AtomSep.sepExists_sepConj_right]
      refine sepExists_mono fun pa => ?_
      rw [AtomSep.sepExists_sepConj_right]
      refine sepExists_mono fun sa => ?_
      sep_cancel
  refine liftFnAtom_sound_tail_stack pksmNewAtom protoPksmNewMachCFG
    hintsMcs protoPksmNewIR (pksmNewCallees m)
    irSpec abiSpec (protoPksmNewHints.blockIns[0]'(by decide)) hcode
    (checkFnDecompiled_withMaxCalleeStack mcs protoPksmNew_decompiled)
    (allBlockIn64_withMaxCalleeStack mcs protoPksmNew_all64)
    hentryBin
    (pksm_new_callees_ok m prost mcs (by unfold pksmNewStackNeed at hstk; pm_omega) hpl rt hcore hcodecs hrt hm)
    hbridge ?_
  intro ab args
  dsimp only [irSpec]
  rw [show VDec.IR.allocasUninit ab protoPksmNewIR.allocas 0 = ptsToUninit (ab 0) 236 ∗ emp from rfl]
  ir_exists w0; ir_exists w1; ir_exists w2; ir_exists w3; ir_exists w4
  ir_pure_left ⟨hargs, hw0, hw1, hopk, hw4, hsAl, hs248, hpaNeed, hsaNeed⟩
  subst hargs
  ir_sep_apply (show ptsToUninit (ab 0) 236 ⊢ ⌜(ab 0).toNat + 236 ≤ Arm64.USER_VA_LIMIT⌝ ∗ ptsToUninit (ab 0) 236 from
    (AtomSep.sepAnd_intro (AtomSep.ptsToUninit_va_bound (by decide)) Entails.rfl).trans
      (Entails.of_eq (AtomSep.pers_and_eq_sepConj _ _)))
  ir_pure_left hab0_va
  have hab0_bd : (ab 0).toNat + 236 ≤ 2 ^ 64 := by
    dsimp [Arm64.USER_VA_LIMIT] at hab0_va; pm_omega
  have hmax63 := max_malloc_req_lt_pow63
  let pm := pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm
  set wireLen := pm.encode.length
  set cap := 1 + wireLen
  have hcap_max : cap ≤ MAX_MALLOC_REQ := pksmProtoMsg_encode_len_bound regId opkId spkId kyberOpt baseKey ik sm hbnd
  have hsm_max : sm.serialized.length ≤ MAX_MALLOC_REQ := by unfold PksmNewBounded at hbnd; pm_omega
  have hkp_max : optKyberLen kyberOpt ≤ MAX_MALLOC_REQ := by unfold PksmNewBounded at hbnd; pm_omega
  set pa4 := physAvail - optKyberClonePhys kyberOpt - mallocPhysCost 33 - mallocPhysCost 33 -
    vecU8ClonePhysCost sm.serialized - mallocPhysCost cap
  set sa4 := slotsAvail - optKyberCloneSlots kyberOpt - mallocSlotsCost 33 - mallocSlotsCost 33 -
    vecU8CloneSlotsCost sm.serialized - mallocSlotsCost cap
  have hpa4_min : physAvail - physNeed ≤ pa4 := by
    dsimp only [pa4, cap, wireLen, pm]; dsimp only [pksmNewPhysCost] at hphys_cost; pm_omega
  have hsa4_min : slotsAvail - slotsNeed ≤ sa4 := by
    dsimp only [sa4, cap, wireLen, pm]; dsimp only [pksmNewSlotsCost] at hslots_cost; pm_omega
  let postGoal : List Val → SepProp := fun rv =>
    (⌜rv = []⌝ ∗ ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PreKeySignalMessageResultOwn m.Block sretPtr .full
        ((pksmBuild ver regId opkId spkId kyberOpt baseKey ik sm).map (·, innerAddrs)) ∗
      ptsToUninit kyberOptPtr 24 ∗ PublicKeyAt baseKeyPtr dqBk baseKey ∗
      IdentityKeyAt ikPtr dqIk ik ∗ ptsToUninit smPtr 120 ∗ m.Heap pa sa) ∗
    VDec.IR.allocasUninit ab protoPksmNewIR.allocas 0
  let tailGoal : List Val → SepProp := fun rv =>
    ⌜rv = []⌝ ∗ ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PreKeySignalMessageResultOwn m.Block sretPtr .full
        ((pksmBuild ver regId opkId spkId kyberOpt baseKey ik sm).map (·, innerAddrs)) ∗
      ptsToUninit kyberOptPtr 24 ∗ PublicKeyAt baseKeyPtr dqBk baseKey ∗
      IdentityKeyAt ikPtr dqIk ik ∗ ptsToUninit smPtr 120 ∗ m.Heap pa sa
  let ver32 := w0.truncate 32
  let opkTag32 := w2.truncate 32
  let opkVal32 := w3.truncate 32
  -- Stage 4: B55..B63 — pack 248B PreKeySignalMessage at sretPtr, free temp buffers (kp, bk, ik, sm)
  have hb55_pack : ∀ (bkSerPtr ikSerPtr smClonePtr kpClonePtr serPtr : BitVec 64)
      (kybCapWord : BitVec 64) (kpIdWord : BitVec 32),
      bkSerPtr ≠ 0#64 → bkSerPtr.toNat + 33 ≤ 2 ^ 64 →
      ikSerPtr ≠ 0#64 → ikSerPtr.toNat + 33 ≤ 2 ^ 64 →
      (sm.serialized.length = 0 → smClonePtr = 1#64) →
      (sm.serialized.length ≠ 0 → smClonePtr ≠ 0#64 ∧ smClonePtr.toNat + sm.serialized.length ≤ 2 ^ 64) →
      (kyberOpt = none → kybCapWord = vecNoneNicheWord) →
      (∀ kp, kyberOpt = some kp → kybCapWord = BitVec.ofNat 64 kp.ciphertext.length ∧
        kpIdWord = kp.preKeyId ∧
        (kp.ciphertext.length = 0 → kpClonePtr = 1#64) ∧
        (kp.ciphertext.length ≠ 0 → kpClonePtr ≠ 0#64 ∧ kpClonePtr.toNat + kp.ciphertext.length ≤ 2 ^ 64)) →
      serPtr ≠ 0#64 → serPtr.toNat + cap ≤ 2 ^ 64 →
      IRReaches protoPksmNewIR (pksmNewCallees m) ab postGoal 55
        [.i64 baseKeyPtr, .i64 kybCapWord, .i64 ikPtr,
         .i64 (opkTag32.zeroExtend 64), .i64 (opkVal32.zeroExtend 64), .i64 smClonePtr,
         .i32 regId, .i64 (spkId.zeroExtend 64), .i64 serPtr,
         .i64 (BitVec.ofNat 64 cap), .i64 33#64, .i64 33#64, .i64 bkSerPtr,
         .i64 (BitVec.ofNat 64 sm.serialized.length), .i64 ikSerPtr]
        (ptsToU32 (ab 0) .full ver32 ∗ ptsToUninit (ab 0 + 4#64) 8 ∗
          ptsToU64 (ab 0 + 12#64) .full kpClonePtr ∗ ptsToUninit (ab 0 + 20#64) 8 ∗
          ptsToU64 (ab 0 + 28#64) .full sretPtr ∗ ptsToUninit (ab 0 + 36#64) 8 ∗
          ptsToU64 (ab 0 + 44#64) .full smPtr ∗ ptsToU64 (ab 0 + 52#64) .full kyberOptPtr ∗
          ptsToUninit (ab 0 + 60#64) 176 ∗
          ptsToUninit sretPtr 248 ∗
          OptKyberPayloadOwn m.Block kyberOptPtr .full kyberOpt ∗
          PublicKeyAt baseKeyPtr dqBk baseKey ∗
          IdentityKeyAt ikPtr dqIk ik ∗
          SignalMessageOwn m.Block smPtr .full sm innerAddrs ∗
          ptsTo bkSerPtr .full baseKey.serialize ∗ m.Block bkSerPtr 33 ∗
          ptsTo ikSerPtr .full ik.serialize ∗ m.Block ikSerPtr 33 ∗
          (if sm.serialized.length = 0 then emp else ptsTo smClonePtr .full sm.serialized ∗ m.Block smClonePtr sm.serialized.length) ∗
          optKyberBufOwn m.Block kpClonePtr kyberOpt ∗
          ptsTo serPtr .full (versionByte ver :: pm.encode) ∗ m.Block serPtr cap ∗
          m.Heap pa4 sa4)
        (tailPost := tailGoal) := by
    intro bkSerPtr ikSerPtr smClonePtr kpClonePtr serPtr kybCapWord kpIdWord
      hbkNe hbkBd hikNe hikBd hsm0 hsmNz hkp0 hkpSome hserNe hserBd
    -- Relocate SignalMessageOwn (120B) smPtr -> sretPtr, OptKyberPayloadOwn (24B) kyberOptPtr -> sretPtr + 0x90
    ir_sep_apply (reloc_signalMessage m.Block .full sm innerAddrs smPtr sretPtr (by pm_omega))
    ir_exists rawSm; ir_pure_left hrawSm
    ir_sep_apply (reloc_optKyberPayload m.Block .full kyberOpt kyberOptPtr (sretPtr + 0x90#64) (by pm_bv_omega))
    ir_exists rawKyb; ir_pure_left hrawKyb
    ir_sep_rw [show PublicKeyAt baseKeyPtr dqBk baseKey = (⌜baseKeyPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo baseKeyPtr dqBk baseKey.bytes.toList) from rfl]
    ir_pure_left hbkAtBd
    ir_sep_rw [show IdentityKeyAt ikPtr dqIk ik = (⌜ikPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo ikPtr dqIk ik.publicKey.bytes.toList) from rfl]
    ir_pure_left hikAtBd
    ir_sep_rw [ptsTo_split32_2Q baseKeyPtr dqBk baseKey.bytes.toList baseKey.bytes.toList_length]
    ir_sep_rw [ptsTo_split32_2Q ikPtr dqIk ik.publicKey.bytes.toList ik.publicKey.bytes.toList_length]
    ir_sep_rw [ptsTo_split120_qs smPtr rawSm hrawSm]
    ir_sep_rw [ptsTo_split24_QX kyberOptPtr rawKyb hrawKyb]
    ir_alloca_split sretPtr, [16, 16, 16, 16, 16, 16, 16, 8, 8, 8, 8, 16, 8, 16, 16, 16, 16, 8, 1, 7]
    ir_materialize_uninit (sretPtr + 241#64), pad7, hpad7
    ir_blk protoPksmNew_ir_55
    -- Reassemble rawSm at sretPtr, rawKyb at sretPtr + 0x90, baseKey at sretPtr + 0xa8, ik at sretPtr + 0xc8
    have hsm_re : (ptsToU128 sretPtr .full (word128OfBytesLE rawSm 0) ∗ ptsToU128 (sretPtr + 16#64) .full (word128OfBytesLE rawSm 16) ∗
        ptsToU128 (sretPtr + 32#64) .full (word128OfBytesLE rawSm 32) ∗ ptsToU128 (sretPtr + 48#64) .full (word128OfBytesLE rawSm 48) ∗
        ptsToU128 (sretPtr + 64#64) .full (word128OfBytesLE rawSm 64) ∗ ptsToU128 (sretPtr + 80#64) .full (word128OfBytesLE rawSm 80) ∗
        ptsToU128 (sretPtr + 96#64) .full (word128OfBytesLE rawSm 96) ∗ ptsToU64 (sretPtr + 112#64) .full (word64OfBytesLE rawSm 112)) =
        ptsTo sretPtr .full rawSm := (ptsTo_split120_qs sretPtr rawSm hrawSm).symm
    have hkyb_re : (ptsToU128 (sretPtr + 0x90#64) .full (word128OfBytesLE rawKyb 0) ∗
        ptsToU64 (sretPtr + 0xa0#64) .full (word64OfBytesLE rawKyb 16)) =
        ptsTo (sretPtr + 0x90#64) .full rawKyb := by
      rw [ptsTo_split24_QX (sretPtr + 0x90#64) rawKyb hrawKyb, show (sretPtr + 0x90#64) + 16#64 = sretPtr + 0xa0#64 by pm_bv_omega]
    have hbk_re : (ptsToU128 (sretPtr + 0xa8#64) .full (word128OfBytesLE baseKey.bytes.toList 0) ∗
        ptsToU128 (sretPtr + 0xb8#64) .full (word128OfBytesLE baseKey.bytes.toList 16)) =
        ptsTo (sretPtr + 0xa8#64) .full baseKey.bytes.toList := by
      rw [ptsTo_split32_2Q (sretPtr + 0xa8#64) .full baseKey.bytes.toList baseKey.bytes.toList_length,
        show (sretPtr + 0xa8#64) + 16#64 = sretPtr + 0xb8#64 by pm_bv_omega]
    have hik_re : (ptsToU128 (sretPtr + 0xc8#64) .full (word128OfBytesLE ik.publicKey.bytes.toList 0) ∗
        ptsToU128 (sretPtr + 0xd8#64) .full (word128OfBytesLE ik.publicKey.bytes.toList 16)) =
        ptsTo (sretPtr + 0xc8#64) .full ik.publicKey.bytes.toList := by
      rw [ptsTo_split32_2Q (sretPtr + 0xc8#64) .full ik.publicKey.bytes.toList ik.publicKey.bytes.toList_length,
        show (sretPtr + 0xc8#64) + 16#64 = sretPtr + 0xd8#64 by pm_bv_omega]
    -- Helper: B57..B63 cleanup (free bkSerPtr, ikSerPtr, smClonePtr)
    have hb57_clean : IRReaches protoPksmNewIR (pksmNewCallees m) ab postGoal 57
        [.i64 33#64, .i64 33#64, .i64 bkSerPtr, .i64 (BitVec.ofNat 64 sm.serialized.length),
         .i64 ikSerPtr, .i64 smClonePtr]
        (ptsToUninit (ab 0) 236 ∗
          PreKeySignalMessageResultOwn m.Block sretPtr .full
            ((pksmBuild ver regId opkId spkId kyberOpt baseKey ik sm).map (·, innerAddrs)) ∗
          ptsToUninit kyberOptPtr 24 ∗ PublicKeyAt baseKeyPtr dqBk baseKey ∗
          IdentityKeyAt ikPtr dqIk ik ∗ ptsToUninit smPtr 120 ∗
          ptsTo bkSerPtr .full baseKey.serialize ∗ m.Block bkSerPtr 33 ∗
          ptsTo ikSerPtr .full ik.serialize ∗ m.Block ikSerPtr 33 ∗
          (if sm.serialized.length = 0 then emp else ptsTo smClonePtr .full sm.serialized ∗ m.Block smClonePtr sm.serialized.length) ∗
          m.Heap pa4 sa4) (tailPost := tailGoal) := by
      ir_blk protoPksmNew_ir_57
      ir_branch hbk33
      · exfalso; revert hbk33; decide
      · ir_blk protoPksmNew_ir_58
        ir_sep_apply (show ptsTo bkSerPtr .full baseKey.serialize ⊢ |==> ptsToUninit bkSerPtr 33 by
          rw [← pubKey_serialize_len baseKey]; exact ptsTo_uninit_of_full _ _)
        ir_call (freeBlockNoRefundSpec m.Heap m.Block bkSerPtr 33 pa4 sa4 m.freeStackNeed)
        ir_steps
        ir_blk protoPksmNew_ir_59
        ir_branch hik33
        · exfalso; revert hik33; decide
        · ir_blk protoPksmNew_ir_60
          ir_sep_apply (show ptsTo ikSerPtr .full ik.serialize ⊢ |==> ptsToUninit ikSerPtr 33 by
            rw [← idKey_serialize_len ik]; exact ptsTo_uninit_of_full _ _)
          ir_call (freeBlockNoRefundSpec m.Heap m.Block ikSerPtr 33 pa4 sa4 m.freeStackNeed)
          ir_steps
          ir_blk protoPksmNew_ir_61
          by_cases hsm_0 : sm.serialized.length = 0
          · simp only [hsm_0, ↓reduceIte]
            ir_branch hsm_br
            · ir_blk protoPksmNew_ir_63
              dsimp only [postGoal, VDec.IR.allocasUninit, protoPksmNewIR]
              refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
              refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pa4))
              refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ sa4))
              refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpa4_min, hsa4_min⟩ Entails.rfl))
              sep_cancel
            · exfalso; simp at hsm_br
          · have hsm_nz : (BitVec.ofNat 64 sm.serialized.length == 0#64) = false := by
              rw [beq_eq_false_iff_ne]; intro h
              have ht := congrArg BitVec.toNat h
              rw [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by pm_omega)] at ht; pm_omega
            simp only [hsm_0, ↓reduceIte]
            ir_branch hsm_br
            · exfalso; simp [hsm_nz] at hsm_br
            · ir_sep_apply (ptsTo_uninit_of_full smClonePtr sm.serialized)
              ir_blk protoPksmNew_ir_62
              dsimp only [VDec.IR.wpTerm, VDec.IR.envGetList, VDec.IR.envGet, List.getD, protoPksmNewIR, VDec.IR.allocasUninit]
              refine ⟨abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block smClonePtr sm.serialized.length pa4 sa4 m.freeStackNeed),
                PreKeySignalMessageResultOwn m.Block sretPtr .full
                  ((pksmBuild ver regId opkId spkId kyberOpt baseKey ik sm).map (·, innerAddrs)) ∗
                ptsToUninit kyberOptPtr 24 ∗ PublicKeyAt baseKeyPtr dqBk baseKey ∗
                IdentityKeyAt ikPtr dqIk ik ∗ ptsToUninit smPtr 120,
                ⟨smClonePtr, sm.serialized.length, pa4, sa4, rfl⟩, ?_, ?_⟩
              · dsimp only [VDec.Lift.abiCallSpec]
                rw [abiCallPre_freeBlockNoRefund, AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
                refine pure_sepConj_intro_left ⟨rfl, (hsmNz hsm_0).1⟩ ?_
                sep_cancel
              · intro rv
                cases rv with
                | nil =>
                  dsimp only [tailGoal, VDec.Lift.abiCallSpec]
                  rw [abiCallPost_freeBlockNoRefund]
                  refine pure_sepConj_intro_left rfl ?_
                  refine Entails.trans ?_ (sepExists_intro _ pa4)
                  refine Entails.trans ?_ (sepExists_intro _ sa4)
                  refine pure_sepConj_intro_left ⟨hpa4_min, hsa4_min⟩ ?_
                  sep_cancel
                | cons _ _ =>
                  dsimp only [VDec.Lift.abiCallSpec, VDec.Lift.abiCallPost]
                  exact pure_sepConj_elim_left False.elim
    -- Assemble PreKeySignalMessageResultOwn inside both branches of B55's kyber free check
    have hpack_all :
        (ptsTo sretPtr .full rawSm ∗ (ptsTo sretPtr .full rawSm -∗ SignalMessageOwn m.Block sretPtr .full sm innerAddrs) ∗
         ptsTo (sretPtr + 0x90#64) .full rawKyb ∗ (ptsTo (sretPtr + 0x90#64) .full rawKyb -∗ OptKyberPayloadOwn m.Block (sretPtr + 0x90#64) .full kyberOpt) ∗
         ptsToU64 (sretPtr + 0x78#64) .full (opkTag32.zeroExtend 64 ||| (opkVal32.zeroExtend 64 <<< 32)) ∗
         ptsToU64 (sretPtr + 0x80#64) .full serPtr ∗ ptsToU64 (sretPtr + 0x88#64) .full (BitVec.ofNat 64 cap) ∗
         ptsTo serPtr .full (versionByte ver :: pm.encode) ∗ m.Block serPtr cap ∗
         ptsTo (sretPtr + 0xa8#64) .full baseKey.bytes.toList ∗
         ptsTo (sretPtr + 0xc8#64) .full ik.publicKey.bytes.toList ∗
         ptsToU64 (sretPtr + 0xe8#64) .full (regId.zeroExtend 64 ||| (spkId.zeroExtend 64 <<< 32)) ∗
         ptsToU8 (sretPtr + 0xf0#64) .full ver ∗ ptsTo (sretPtr + 0xf1#64) .full pad7) ⊢
        PreKeySignalMessageResultOwn m.Block sretPtr .full
          ((pksmBuild ver regId opkId spkId kyberOpt baseKey ik sm).map (·, innerAddrs)) := by
      dsimp only [pksmBuild, PreKeySignalMessage.new, PreKeySignalMessageResultOwn, PreKeySignalMessageOwn, Except.map]
      refine Entails.trans ?_ (sepExists_intro _ pad7)
      refine pure_sepConj_intro_left ⟨hs248, hpad7⟩ ?_
      have hsm_mp := sepImp_mp (ptsTo sretPtr .full rawSm) (SignalMessageOwn m.Block sretPtr .full sm innerAddrs)
      have hkyb_mp := sepImp_mp (ptsTo (sretPtr + 0x90#64) .full rawKyb) (OptKyberPayloadOwn m.Block (sretPtr + 0x90#64) .full kyberOpt)
      have hopk_own : ptsToU64 (sretPtr + 0x78#64) .full (opkTag32.zeroExtend 64 ||| (opkVal32.zeroExtend 64 <<< 32)) ⊢
          OptPreKeyIdAt (sretPtr + 0x78#64) .full opkId := by
        rw [u32_pair_of_pack, ptsToU32_pair_eq]
        exact pack_optPreKeyId (sretPtr + 0x78#64) opkTag32 opkVal32 opkId (by pm_bv_omega) (by cases opkId <;> exact hopk)
      have hser_len : (versionByte ver :: pm.encode).length = cap := by simp [cap, wireLen]; pm_omega
      have hser_own : (ptsToU64 (sretPtr + 0x80#64) .full serPtr ∗ ptsToU64 (sretPtr + 0x88#64) .full (BitVec.ofNat 64 cap) ∗
          ptsTo serPtr .full (versionByte ver :: pm.encode) ∗ m.Block serPtr cap) ⊢
          RustBoxSliceOwn m.Block (sretPtr + 0x80#64) .full (versionByte ver :: pm.encode) := by
        rw [← hser_len]
        have hpair : (ptsToU64 (sretPtr + 0x80#64) .full serPtr ∗ ptsToU64 (sretPtr + 0x88#64) .full (BitVec.ofNat 64 (versionByte ver :: pm.encode).length)) =
            ptsTo (sretPtr + 0x80#64) .full (leBytes64 serPtr ++ leBytes64 (BitVec.ofNat 64 (versionByte ver :: pm.encode).length)) := by
          unfold ptsToU64; rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length,
            show (sretPtr + 0x80#64) + 8#64 = sretPtr + 0x88#64 by pm_bv_omega]
        rw [← AtomSep.sepConj_assoc, hpair]
        exact pack_boxSlice_nonempty (sretPtr + 0x80#64) serPtr (versionByte ver :: pm.encode) (by pm_bv_omega) (by simp) (by pm_omega) hserNe (by rw [hser_len]; exact hserBd)
      have hbk_own : ptsTo (sretPtr + 0xa8#64) .full baseKey.bytes.toList ⊢ PublicKeyAt (sretPtr + 0xa8#64) .full baseKey :=
        pure_sepConj_intro_left (by pm_bv_omega) Entails.rfl
      have hik_own : ptsTo (sretPtr + 0xc8#64) .full ik.publicKey.bytes.toList ⊢ IdentityKeyAt (sretPtr + 0xc8#64) .full ik := by
        unfold IdentityKeyAt PublicKeyAt; exact pure_sepConj_intro_left (by pm_bv_omega) Entails.rfl
      have hreg_own : ptsToU64 (sretPtr + 0xe8#64) .full (regId.zeroExtend 64 ||| (spkId.zeroExtend 64 <<< 32)) =
          (ptsToU32 (sretPtr + 0xe8#64) .full regId ∗ ptsToU32 (sretPtr + 0xec#64) .full spkId) := by
        rw [u32_pair_of_pack, show (sretPtr + 0xe8#64) + 4#64 = sretPtr + 0xec#64 by pm_bv_omega]
      sep_rw [hsm_mp, hkyb_mp, hopk_own, hser_own, hbk_own, hik_own, Entails.of_eq hreg_own]; sep_perm
    have hsm_un : ptsTo smPtr .full rawSm ⊢ |==> ptsToUninit smPtr 120 := by
      rw [← hrawSm]; exact ptsTo_uninit_of_full _ _
    have hkyb_un : ptsTo kyberOptPtr .full rawKyb ⊢ |==> ptsToUninit kyberOptPtr 24 := by
      rw [← hrawKyb]; exact ptsTo_uninit_of_full _ _
    -- B55 condBr: slt (kybCapWord - 1) 0 (i.e. kybCapWord == 0 or -1 -> B57, else B56 free kpClonePtr -> B57)
    rcases Option.eq_none_or_eq_some kyberOpt with hkp | ⟨kp, hkp⟩
    · rw [hkp0 hkp]
      ir_branch hkp_free
      · ir_sep_rw [← ptsTo_split32_2Q baseKeyPtr dqBk baseKey.bytes.toList baseKey.bytes.toList_length,
          ← ptsTo_split32_2Q ikPtr dqIk ik.publicKey.bytes.toList ik.publicKey.bytes.toList_length,
          ← ptsTo_split120_qs smPtr rawSm hrawSm, ← ptsTo_split24_QX kyberOptPtr rawKyb hrawKyb,
          hsm_re, hkyb_re, hbk_re, hik_re]
        rw [pksm_ver_trunc8, hw0, trunc32_zext64, pksm_zext32_trunc32, pksm_zext32_trunc32]
        ir_sep_apply hpack_all; ir_sep_apply hsm_un; ir_sep_apply hkyb_un
        ir_sep_apply (show ptsTo baseKeyPtr dqBk baseKey.bytes.toList ⊢ PublicKeyAt baseKeyPtr dqBk baseKey from pure_sepConj_intro_left hbkAtBd Entails.rfl)
        ir_sep_apply (show ptsTo ikPtr dqIk ik.publicKey.bytes.toList ⊢ IdentityKeyAt ikPtr dqIk ik from by unfold IdentityKeyAt PublicKeyAt; exact pure_sepConj_intro_left hikAtBd Entails.rfl)
        ir_alloca_reclaim (ab 0), 236
        exact IRReaches.conseq (by simp only [optKyberBufOwn, hkp]; sep_cancel) hb57_clean
      · exfalso; revert hkp_free; decide
    · obtain ⟨hcapEq, _, _, hkpNz⟩ := hkpSome kp hkp
      rw [hcapEq]
      by_cases hkl0 : kp.ciphertext.length = 0
      · rw [hkl0]
        ir_branch hkp_free
        · ir_sep_rw [← ptsTo_split32_2Q baseKeyPtr dqBk baseKey.bytes.toList baseKey.bytes.toList_length,
            ← ptsTo_split32_2Q ikPtr dqIk ik.publicKey.bytes.toList ik.publicKey.bytes.toList_length,
            ← ptsTo_split120_qs smPtr rawSm hrawSm, ← ptsTo_split24_QX kyberOptPtr rawKyb hrawKyb,
            hsm_re, hkyb_re, hbk_re, hik_re]
          rw [pksm_ver_trunc8, hw0, trunc32_zext64, pksm_zext32_trunc32, pksm_zext32_trunc32]
          ir_sep_apply hpack_all; ir_sep_apply hsm_un; ir_sep_apply hkyb_un
          ir_sep_apply (show ptsTo baseKeyPtr dqBk baseKey.bytes.toList ⊢ PublicKeyAt baseKeyPtr dqBk baseKey from pure_sepConj_intro_left hbkAtBd Entails.rfl)
          ir_sep_apply (show ptsTo ikPtr dqIk ik.publicKey.bytes.toList ⊢ IdentityKeyAt ikPtr dqIk ik from by unfold IdentityKeyAt PublicKeyAt; exact pure_sepConj_intro_left hikAtBd Entails.rfl)
          ir_alloca_reclaim (ab 0), 236
          exact IRReaches.conseq (by simp only [optKyberBufOwn, hkp, hkl0, ↓reduceIte]; sep_cancel) hb57_clean
        · exfalso; revert hkp_free; decide
      · have hkl63 : kp.ciphertext.length < 2 ^ 63 := by dsimp only [optKyberLen] at hkp_max; rw [hkp] at hkp_max; dsimp only at hkp_max; pm_omega
        ir_branch hkp_free
        · exfalso
          have hv : (BitVec.ofNat 64 kp.ciphertext.length).toNat = kp.ciphertext.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)]
          rw [sub1_slt_false _ (by pm_omega) (by pm_omega)] at hkp_free; cases hkp_free
        · ir_sep_rw [← ptsTo_split32_2Q baseKeyPtr dqBk baseKey.bytes.toList baseKey.bytes.toList_length,
            ← ptsTo_split32_2Q ikPtr dqIk ik.publicKey.bytes.toList ik.publicKey.bytes.toList_length,
            ← ptsTo_split120_qs smPtr rawSm hrawSm, ← ptsTo_split24_QX kyberOptPtr rawKyb hrawKyb,
            hsm_re, hkyb_re, hbk_re, hik_re]
          rw [pksm_ver_trunc8, hw0, trunc32_zext64, pksm_zext32_trunc32, pksm_zext32_trunc32]
          ir_sep_apply hpack_all; ir_sep_apply hsm_un; ir_sep_apply hkyb_un
          ir_sep_apply (show ptsTo baseKeyPtr dqBk baseKey.bytes.toList ⊢ PublicKeyAt baseKeyPtr dqBk baseKey from pure_sepConj_intro_left hbkAtBd Entails.rfl)
          ir_sep_apply (show ptsTo ikPtr dqIk ik.publicKey.bytes.toList ⊢ IdentityKeyAt ikPtr dqIk ik from by unfold IdentityKeyAt PublicKeyAt; exact pure_sepConj_intro_left hikAtBd Entails.rfl)
          ir_blk protoPksmNew_ir_56
          ir_sep_rw [show optKyberBufOwn m.Block kpClonePtr kyberOpt =
              (ptsTo kpClonePtr .full kp.ciphertext ∗ m.Block kpClonePtr kp.ciphertext.length) by simp [optKyberBufOwn, hkp, hkl0]]
          ir_sep_apply (ptsTo_uninit_of_full kpClonePtr kp.ciphertext)
          ir_call (freeBlockNoRefundSpec m.Heap m.Block kpClonePtr kp.ciphertext.length pa4 sa4 m.freeStackNeed)
          swap; · exact ⟨rfl, (hkpNz hkl0).1⟩
          ir_steps
          ir_alloca_reclaim (ab 0), 236
          exact IRReaches.conseq (by sep_cancel) hb57_clean
  -- Stage 2+3: B17..B50 — build ProtoWirePreKeySignalMessage, encoded_len, alloc serPtr, encode 8 fields -> B55
  have hb17_wire : ∀ (bkSerPtr ikSerPtr smClonePtr kpClonePtr : BitVec 64)
      (kybCapWord : BitVec 64) (kybFlagWord kpIdWord : BitVec 32),
      bkSerPtr ≠ 0#64 → bkSerPtr.toNat + 33 ≤ 2 ^ 64 →
      ikSerPtr ≠ 0#64 → ikSerPtr.toNat + 33 ≤ 2 ^ 64 →
      (sm.serialized.length = 0 → smClonePtr = 1#64) →
      (sm.serialized.length ≠ 0 → smClonePtr ≠ 0#64 ∧ smClonePtr.toNat + sm.serialized.length ≤ 2 ^ 64) →
      (kyberOpt = none → kybCapWord = vecNoneNicheWord ∧ kybFlagWord = 0#32) →
      (∀ kp, kyberOpt = some kp → kybCapWord = BitVec.ofNat 64 kp.ciphertext.length ∧
        kybFlagWord = 1#32 ∧ kpIdWord = kp.preKeyId ∧
        (kp.ciphertext.length = 0 → kpClonePtr = 1#64) ∧
        (kp.ciphertext.length ≠ 0 → kpClonePtr ≠ 0#64 ∧ kpClonePtr.toNat + kp.ciphertext.length ≤ 2 ^ 64)) →
      IRReaches protoPksmNewIR (pksmNewCallees m) ab postGoal 17
        [.i64 (BitVec.zeroExtend 64 1#32), .i64 (regId.zeroExtend 64), .i64 33#64, .i64 ikSerPtr,
         .i64 (opkVal32.zeroExtend 64), .i64 kybCapWord, .i64 33#64, .i64 bkSerPtr,
         .i64 (BitVec.ofNat 64 sm.serialized.length), .i64 smClonePtr, .i64 ikPtr]
        (ptsToU32 (ab 0) .full ver32 ∗ ptsToU32 (ab 0 + 4#64) .full spkId ∗
          ptsToU32 (ab 0 + 8#64) .full kpIdWord ∗ ptsToU64 (ab 0 + 12#64) .full kpClonePtr ∗
          ptsToU64 (ab 0 + 20#64) .full baseKeyPtr ∗
          ptsToU64 (ab 0 + 28#64) .full sretPtr ∗
          ptsToU32 (ab 0 + 36#64) .full kybFlagWord ∗ ptsToU32 (ab 0 + 40#64) .full opkTag32 ∗
          ptsToU64 (ab 0 + 44#64) .full smPtr ∗ ptsToU64 (ab 0 + 52#64) .full kyberOptPtr ∗
          ptsToUninit (ab 0 + 60#64) 176 ∗
          ptsToUninit sretPtr 248 ∗
          OptKyberPayloadOwn m.Block kyberOptPtr .full kyberOpt ∗
          PublicKeyAt baseKeyPtr dqBk baseKey ∗
          IdentityKeyAt ikPtr dqIk ik ∗
          SignalMessageOwn m.Block smPtr .full sm innerAddrs ∗
          ptsTo bkSerPtr .full baseKey.serialize ∗ m.Block bkSerPtr 33 ∗
          ptsTo ikSerPtr .full ik.serialize ∗ m.Block ikSerPtr 33 ∗
          (if sm.serialized.length = 0 then emp else ptsTo smClonePtr .full sm.serialized ∗ m.Block smClonePtr sm.serialized.length) ∗
          optKyberBufOwn m.Block kpClonePtr kyberOpt ∗
          m.Heap (physAvail - optKyberClonePhys kyberOpt - mallocPhysCost 33 - mallocPhysCost 33 - vecU8ClonePhysCost sm.serialized)
                 (slotsAvail - optKyberCloneSlots kyberOpt - mallocSlotsCost 33 - mallocSlotsCost 33 - vecU8CloneSlotsCost sm.serialized))
        (tailPost := tailGoal) := by
    intro bkSerPtr ikSerPtr smClonePtr kpClonePtr kybCapWord kybFlagWord kpIdWord
      hbkNe hbkBd hikNe hikBd hsm0 hsmNz hkp0 hkpSome
    let hdr : ProtoWirePreKeySignalMessageHdr :=
      { kyberCiphertext := kyberOpt.map fun kp => ⟨kp.ciphertext.length, kpClonePtr, kp.ciphertext.length⟩
        baseKey := some ⟨33, bkSerPtr, 33⟩
        identityKey := some ⟨33, ikSerPtr, 33⟩
        message := some ⟨sm.serialized.length, smClonePtr, sm.serialized.length⟩
        registrationId := some regId
        preKeyId := opkId
        signedPreKeyId := some spkId
        kyberPreKeyId := kyberOpt.map (·.preKeyId) }
    have hwire_eq : protoWirePreKeySignalMessageEncodedLen hdr = wireLen := by
      refine protoWirePreKeySignalMessageEncodedLen_eq hdr pm rfl
        (by simp [hdr, pm, pksmProtoMsg, pubKey_serialize_len])
        (by simp [hdr, pm, pksmProtoMsg, idKey_serialize_len])
        (by simp [hdr, pm, pksmProtoMsg]) rfl rfl rfl (by cases kyberOpt <;> rfl)
        (fun v hv => by simp [pm, pksmProtoMsg] at hv; subst hv; rw [pubKey_serialize_len]; decide)
        (fun v hv => by simp [pm, pksmProtoMsg] at hv; subst hv; rw [idKey_serialize_len]; decide)
        (fun v hv => by simp [pm, pksmProtoMsg] at hv; subst hv; pm_omega)
        (fun v hv => by
          rcases Option.eq_none_or_eq_some kyberOpt with hkp | ⟨kp, hkp⟩
          · simp [pm, pksmProtoMsg, hkp] at hv
          · simp [pm, pksmProtoMsg, hkp] at hv; subst hv; dsimp only [optKyberLen] at hkp_max; rw [hkp] at hkp_max; dsimp only at hkp_max; pm_omega)
    ir_alloca_split (ab 0 + 60#64), [16, 16, 16, 16, 16, 16, 8, 8, 8, 8, 48]
    ir_sep_rw [← u32_pair_of_pack (ab 0 + 36#64) kybFlagWord opkTag32]
    ir_blk protoPksmNew_ir_17
    ir_sep_rw [u32_pair_of_pack (ab 0 + 36#64) kybFlagWord opkTag32]
    have hhdr_at :
        (ptsToU64 (ab 0 + 60#64) .full kybCapWord ∗ ptsToU64 (ab 0 + 60#64 + 8#64) .full kpClonePtr ∗
         ptsToU64 (ab 0 + 60#64 + 16#64) .full kybCapWord ∗
         ptsToU64 (ab 0 + 60#64 + 16#64 + 8#64) .full 33#64 ∗ ptsToU64 (ab 0 + 60#64 + 32#64) .full bkSerPtr ∗
         ptsToU64 (ab 0 + 60#64 + 32#64 + 8#64) .full 33#64 ∗
         ptsToU64 (ab 0 + 60#64 + 48#64) .full 33#64 ∗ ptsToU64 (ab 0 + 60#64 + 48#64 + 8#64) .full ikSerPtr ∗
         ptsToU64 (ab 0 + 60#64 + 64#64) .full 33#64 ∗
         ptsToU64 (ab 0 + 60#64 + 64#64 + 8#64) .full (BitVec.ofNat 64 sm.serialized.length) ∗
         ptsToU64 (ab 0 + 60#64 + 80#64) .full smClonePtr ∗
         ptsToU64 (ab 0 + 60#64 + 80#64 + 8#64) .full (BitVec.ofNat 64 sm.serialized.length) ∗
         ptsToU64 (ab 0 + 60#64 + 96#64) .full (1#64 ||| (regId.zeroExtend 64 <<< 32)) ∗
         ptsToU64 (ab 0 + 60#64 + 104#64) .full (opkTag32.zeroExtend 64 ||| (opkVal32.zeroExtend 64 <<< 32)) ∗
         ptsToU64 (ab 0 + 60#64 + 112#64) .full (1#64 ||| (spkId.zeroExtend 64 <<< 32)) ∗
         ptsToU64 (ab 0 + 60#64 + 120#64) .full (kybFlagWord.zeroExtend 64 ||| (kpIdWord.zeroExtend 64 <<< 32))) ⊢
        ProtoWirePreKeySignalMessageAt (ab 0 + 60#64) .full hdr := by
      unfold ProtoWirePreKeySignalMessageAt
      refine pure_sepConj_intro_left (by pm_bv_omega) ?_
      have h1 : (ptsToU64 (ab 0 + 60#64) .full kybCapWord ∗ ptsToU64 (ab 0 + 60#64 + 8#64) .full kpClonePtr ∗
          ptsToU64 (ab 0 + 60#64 + 16#64) .full kybCapWord) ⊢
          OptWireVecSlotAt (ab 0 + 60#64) .full hdr.kyberCiphertext := by
        rcases Option.eq_none_or_eq_some kyberOpt with hkp | ⟨kp, hkp⟩
        · dsimp only [hdr]; rw [hkp, (hkp0 hkp).1]; dsimp only [Option.map, OptWireVecSlotAt]
          refine Entails.trans ?_ (sepExists_intro _ (leBytes64 kpClonePtr ++ leBytes64 vecNoneNicheWord))
          refine pure_sepConj_intro_left ⟨by pm_bv_omega, by simp [AtomSep.Pure.leBytes64_length]⟩ ?_
          unfold ptsToU64; rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length,
            show (ab 0 + 60#64 + 8#64) + 8#64 = ab 0 + 60#64 + 16#64 by pm_bv_omega]; sep_perm
        · dsimp only [hdr]; rw [hkp, (hkpSome kp hkp).1]; dsimp only [Option.map, OptWireVecSlotAt]
          have hkl63 : kp.ciphertext.length < 2 ^ 63 := by dsimp only [optKyberLen] at hkp_max; rw [hkp] at hkp_max; dsimp only at hkp_max; pm_omega
          exact pure_sepConj_intro_left ⟨by pm_bv_omega, hkl63, hkl63⟩ Entails.rfl
      have h2 : (ptsToU64 (ab 0 + 60#64 + 16#64 + 8#64) .full 33#64 ∗ ptsToU64 (ab 0 + 60#64 + 32#64) .full bkSerPtr ∗
          ptsToU64 (ab 0 + 60#64 + 32#64 + 8#64) .full 33#64) ⊢
          OptWireVecSlotAt (ab 0 + 60#64 + 0x18#64) .full hdr.baseKey := by
        dsimp only [hdr, OptWireVecSlotAt]
        rw [show ab 0 + 60#64 + 0x18#64 = ab 0 + 60#64 + 16#64 + 8#64 by pm_bv_omega,
            show (ab 0 + 60#64 + 16#64 + 8#64) + 8#64 = ab 0 + 60#64 + 32#64 by pm_bv_omega,
            show (ab 0 + 60#64 + 16#64 + 8#64) + 16#64 = ab 0 + 60#64 + 32#64 + 8#64 by pm_bv_omega]
        exact pure_sepConj_intro_left ⟨by pm_bv_omega, by decide, by decide⟩ Entails.rfl
      have h3 : (ptsToU64 (ab 0 + 60#64 + 48#64) .full 33#64 ∗ ptsToU64 (ab 0 + 60#64 + 48#64 + 8#64) .full ikSerPtr ∗
          ptsToU64 (ab 0 + 60#64 + 64#64) .full 33#64) ⊢
          OptWireVecSlotAt (ab 0 + 60#64 + 0x30#64) .full hdr.identityKey := by
        dsimp only [hdr, OptWireVecSlotAt]
        rw [show (0x30#64 : BitVec 64) = 48#64 from rfl,
            show (ab 0 + 60#64 + 48#64) + 16#64 = ab 0 + 60#64 + 64#64 by pm_bv_omega]
        exact pure_sepConj_intro_left ⟨by pm_bv_omega, by decide, by decide⟩ Entails.rfl
      have h4 : (ptsToU64 (ab 0 + 60#64 + 64#64 + 8#64) .full (BitVec.ofNat 64 sm.serialized.length) ∗
          ptsToU64 (ab 0 + 60#64 + 80#64) .full smClonePtr ∗
          ptsToU64 (ab 0 + 60#64 + 80#64 + 8#64) .full (BitVec.ofNat 64 sm.serialized.length)) ⊢
          OptWireVecSlotAt (ab 0 + 60#64 + 0x48#64) .full hdr.message := by
        dsimp only [hdr, OptWireVecSlotAt]
        rw [show ab 0 + 60#64 + 0x48#64 = ab 0 + 60#64 + 64#64 + 8#64 by pm_bv_omega,
            show (ab 0 + 60#64 + 64#64 + 8#64) + 8#64 = ab 0 + 60#64 + 80#64 by pm_bv_omega,
            show (ab 0 + 60#64 + 64#64 + 8#64) + 16#64 = ab 0 + 60#64 + 80#64 + 8#64 by pm_bv_omega]
        exact pure_sepConj_intro_left ⟨by pm_bv_omega, by pm_omega, by pm_omega⟩ Entails.rfl
      have h5 : ptsToU64 (ab 0 + 60#64 + 96#64) .full (1#64 ||| (regId.zeroExtend 64 <<< 32)) ⊢
          OptU32WordAt (ab 0 + 60#64 + 0x60#64) .full hdr.registrationId := by
        rw [show (0x60#64 : BitVec 64) = 96#64 from rfl,
            show (1#64 : BitVec 64) = (1#32 : BitVec 32).zeroExtend 64 from rfl, u32_pair_of_pack, ptsToU32_pair_eq]
        exact pack_optU32WordAt (ab 0 + 60#64 + 96#64) 1#32 regId (some regId) (by pm_bv_omega) ⟨rfl, rfl⟩
      have h6 : ptsToU64 (ab 0 + 60#64 + 104#64) .full (opkTag32.zeroExtend 64 ||| (opkVal32.zeroExtend 64 <<< 32)) ⊢
          OptU32WordAt (ab 0 + 60#64 + 0x68#64) .full hdr.preKeyId := by
        rw [show (0x68#64 : BitVec 64) = 104#64 from rfl, u32_pair_of_pack, ptsToU32_pair_eq]
        exact pack_optU32WordAt (ab 0 + 60#64 + 104#64) opkTag32 opkVal32 opkId (by pm_bv_omega) (by cases opkId <;> exact hopk)
      have h7 : ptsToU64 (ab 0 + 60#64 + 112#64) .full (1#64 ||| (spkId.zeroExtend 64 <<< 32)) ⊢
          OptU32WordAt (ab 0 + 60#64 + 0x70#64) .full hdr.signedPreKeyId := by
        rw [show (0x70#64 : BitVec 64) = 112#64 from rfl,
            show (1#64 : BitVec 64) = (1#32 : BitVec 32).zeroExtend 64 from rfl, u32_pair_of_pack, ptsToU32_pair_eq]
        exact pack_optU32WordAt (ab 0 + 60#64 + 112#64) 1#32 spkId (some spkId) (by pm_bv_omega) ⟨rfl, rfl⟩
      have h8 : ptsToU64 (ab 0 + 60#64 + 120#64) .full (kybFlagWord.zeroExtend 64 ||| (kpIdWord.zeroExtend 64 <<< 32)) ⊢
          OptU32WordAt (ab 0 + 60#64 + 0x78#64) .full hdr.kyberPreKeyId := by
        rw [show (0x78#64 : BitVec 64) = 120#64 from rfl, u32_pair_of_pack, ptsToU32_pair_eq]
        refine pack_optU32WordAt (ab 0 + 60#64 + 120#64) kybFlagWord kpIdWord (kyberOpt.map (·.preKeyId)) (by pm_bv_omega) ?_
        rcases Option.eq_none_or_eq_some kyberOpt with hkp | ⟨kp, hkp⟩
        · rw [hkp]; exact (hkp0 hkp).2
        · rw [hkp]; exact ⟨(hkpSome kp hkp).2.1, (hkpSome kp hkp).2.2.1⟩
      sep_rw [h1, h2, h3, h4, h5, h6, h7, h8]; sep_perm
    rw [trunc32_zext64, trunc32_zext64, show BitVec.zeroExtend 64 (1#32 : BitVec 32) = 1#64 from rfl]
    ir_sep_apply hhdr_at
    ir_call (wirePreKeySignalMessageEncodedLenSpec (ab 0 + 60#64) .full hdr) with wlen1
    swap; · exact ⟨rfl, by pm_omega⟩
    ir_pure_left hw1eq; subst wlen1; rw [hwire_eq]
    ir_steps
    have hwl63 : wireLen < 2 ^ 63 := by dsimp only [cap] at hcap_max; pm_omega
    ir_branch hov1
    · exfalso
      rw [AtomSep.addPState_c, BitVec.toNat_ofNat (x := wireLen),
        show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by pm_omega : wireLen < 2 ^ 64)] at hov1
      simp at hov1; pm_omega
    · ir_blk protoPksmNew_ir_18
      have hcap_eq : BitVec.ofNat 64 wireLen + 1#64 = BitVec.ofNat 64 cap := by
        dsimp only [cap]; rw [Nat.add_comm 1 wireLen]; simp [BitVec.ofNat_add]
      rw [hcap_eq]
      have hbit63 : (BitVec.ofNat 64 cap)[63] = false := ofNat64_bit63_false (by pm_omega)
      ir_branch hbit
      · ir_blk protoPksmNew_ir_21
        ir_call rustNoAllocShimSpec
        ir_steps
        have hcap_toNat : (BitVec.ofNat 64 cap).toNat = cap := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)]
        ir_call (rdlAllocSpec m.Heap m.Block
          (physAvail - optKyberClonePhys kyberOpt - mallocPhysCost 33 - mallocPhysCost 33 - vecU8ClonePhysCost sm.serialized)
          (slotsAvail - optKyberCloneSlots kyberOpt - mallocSlotsCost 33 - mallocSlotsCost 33 - vecU8CloneSlotsCost sm.serialized)
          m.mallocStackNeed) with serPtr
        swap; · exact ⟨by rw [hcap_toNat]; pm_omega, by rw [hcap_toNat]; exact hcap_max,
          by decide, by rw [hcap_toNat]; change 1 ≤ cap; pm_omega,
          by rw [hcap_toNat]; dsimp only [pksmNewPhysCost] at hphys_cost; dsimp only [cap, wireLen, pm] at *; pm_omega,
          by rw [hcap_toNat]; dsimp only [pksmNewSlotsCost] at hslots_cost; dsimp only [cap, wireLen, pm] at *; pm_omega⟩
        simp only [hcap_toNat]
        ir_pure_left ⟨hserNe, _, _, hserBd⟩
        ir_steps; ir_branch hoom_ser
        · exfalso; simp [hserNe] at hoom_ser
        · -- B22: init Vec header at ab 0 + 188..212, store version byte, call encoded_len again
          ir_alloca_split (ab 0 + 188#64), [16, 8, 24]
          have hser_sp1 := ptsToUninit_add (addr := serPtr) (m := 1) (n := cap - 1) (by pm_omega)
          rw [show 1 + (cap - 1) = cap by pm_omega] at hser_sp1
          ir_sep_rw [hser_sp1]
          ir_blk protoPksmNew_ir_22
          rw [show ab 0 + BitVec.ofInt 64 236 + 18446744073709551568#64 = ab 0 + 188#64 by pm_bv_omega,
              show ab 0 + BitVec.ofInt 64 236 + 18446744073709551584#64 = ab 0 + 204#64 by pm_bv_omega]
          ir_call (wirePreKeySignalMessageEncodedLenSpec (ab 0 + 60#64) .full hdr) with wlen2
          swap; · exact ⟨rfl, by pm_omega⟩
          ir_pure_left hw2eq; subst wlen2; rw [hwire_eq]
          ir_steps
          ir_branch hhi
          · exfalso
            rw [VDec.IR.subPState_c_eq_decide, BitVec.toNat_ofNat (x := wireLen),
              Nat.mod_eq_of_lt (by pm_omega : wireLen < 2 ^ 64)] at hhi
            simp at hhi
            exact hhi.2 (by rw [show wireLen = 9223372036854775806 by dsimp only [cap] at hcap_max; pm_omega])
          · -- Reclaim ProtoWirePreKeySignalMessageAt (ab 0 + 60..188 -> ptsToUninit 128) & build VecU8CapOwn
            rw [pksm_ver_byte_trunc, hw0]
            have hvec0 : (ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 cap) ∗
                ptsToU64 (ab 0 + 196#64) .full serPtr ∗ ptsToU64 (ab 0 + 204#64) .full 1#64 ∗
                ptsToU8 serPtr .full (versionByte ver) ∗ ptsToUninit (serPtr + 1#64) (cap - 1)) ⊢
                VecU8CapOwn (ab 0 + 188#64) serPtr cap [versionByte ver] := by
              unfold VecU8CapOwn ptsToU8
              rw [show (ab 0 + 188#64) + 8#64 = ab 0 + 196#64 by pm_bv_omega,
                  show (ab 0 + 188#64) + 16#64 = ab 0 + 204#64 by pm_bv_omega]
              exact pure_sepConj_intro_left ⟨by pm_bv_omega, by simp; pm_omega, by pm_omega, by pm_omega, hserNe, hserBd⟩ Entails.rfl
            ir_sep_apply hvec0
            have hopt24 : ∀ (p : BitVec 64) (s : Option WireVecSlot), OptWireVecSlotAt p .full s ⊢ |==> ptsToUninit p 24 := by
              intro p s; cases s with
              | none =>
                dsimp only [OptWireVecSlotAt]; refine sepExists_elim fun t => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
                have h1 := ptsTo_uninit_of_full p (leBytes64 vecNoneNicheWord)
                have h2 := ptsTo_uninit_of_full (p + 8#64) t
                rw [AtomSep.Pure.leBytes64_length] at h1; rw [ht] at h2
                exact Entails.trans (sepConj_mono h1 h2) (Entails.trans (AtomSep.bupd_sepConj _ _)
                  (bupd_mono (Entails.of_eq (ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide)).symm)))
              | some v =>
                dsimp only [OptWireVecSlotAt]; refine pure_sepConj_elim_left fun _ => ?_
                have h1 := ptsTo_uninit_of_full p (leBytes64 (BitVec.ofNat 64 v.cap))
                have h2 := ptsTo_uninit_of_full (p + 8#64) (leBytes64 v.bufPtr)
                have h3 := ptsTo_uninit_of_full (p + 16#64) (leBytes64 (BitVec.ofNat 64 v.len))
                rw [AtomSep.Pure.leBytes64_length] at h1 h2 h3
                have hm1 : (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) ⊢ ptsToUninit (p + 8#64) 16 := by
                  have := (ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by decide)).symm
                  rw [BitVec.add_assoc] at this; exact Entails.of_eq this
                have h23 := Entails.trans (sepConj_mono h2 h3) (Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono hm1))
                exact Entails.trans (sepConj_mono h1 h23) (Entails.trans (AtomSep.bupd_sepConj _ _)
                  (bupd_mono (Entails.of_eq (ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide)).symm)))
            have hopt8 : ∀ (p : BitVec 64) (o : Option (BitVec 32)), OptU32WordAt p .full o ⊢ |==> ptsToUninit p 8 := by
              intro p o; cases o with
              | none =>
                dsimp only [OptU32WordAt]; refine sepExists_elim fun t => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
                have h1 := ptsTo_uninit_of_full p (leBytes32 0#32); have h2 := ptsTo_uninit_of_full (p + 4#64) t
                rw [AtomSep.Pure.leBytes32_length] at h1; rw [ht] at h2
                exact Entails.trans (sepConj_mono h1 h2) (Entails.trans (AtomSep.bupd_sepConj _ _)
                  (bupd_mono (Entails.of_eq (ptsToUninit_add (addr := p) (m := 4) (n := 4) (by decide)).symm)))
              | some v =>
                dsimp only [OptU32WordAt]; refine pure_sepConj_elim_left fun _ => ?_
                have h1 := ptsTo_uninit_of_full p (leBytes32 1#32); have h2 := ptsTo_uninit_of_full (p + 4#64) (leBytes32 v)
                rw [AtomSep.Pure.leBytes32_length] at h1 h2
                exact Entails.trans (sepConj_mono h1 h2) (Entails.trans (AtomSep.bupd_sepConj _ _)
                  (bupd_mono (Entails.of_eq (ptsToUninit_add (addr := p) (m := 4) (n := 4) (by decide)).symm)))
            ir_sep_rw [show ProtoWirePreKeySignalMessageAt (ab 0 + 60#64) .full hdr =
              (⌜(ab 0 + 60#64).toNat + 0x80 ≤ 2 ^ 64⌝ ∗
                OptWireVecSlotAt (ab 0 + 60#64) .full hdr.kyberCiphertext ∗
                OptWireVecSlotAt (ab 0 + 60#64 + 0x18#64) .full hdr.baseKey ∗
                OptWireVecSlotAt (ab 0 + 60#64 + 0x30#64) .full hdr.identityKey ∗
                OptWireVecSlotAt (ab 0 + 60#64 + 0x48#64) .full hdr.message ∗
                OptU32WordAt (ab 0 + 60#64 + 0x60#64) .full hdr.registrationId ∗
                OptU32WordAt (ab 0 + 60#64 + 0x68#64) .full hdr.preKeyId ∗
                OptU32WordAt (ab 0 + 60#64 + 0x70#64) .full hdr.signedPreKeyId ∗
                OptU32WordAt (ab 0 + 60#64 + 0x78#64) .full hdr.kyberPreKeyId) from rfl]
            ir_pure_left _
            ir_sep_apply (hopt24 (ab 0 + 60#64) hdr.kyberCiphertext)
            ir_sep_apply (hopt24 (ab 0 + 60#64 + 0x18#64) hdr.baseKey)
            ir_sep_apply (hopt24 (ab 0 + 60#64 + 0x30#64) hdr.identityKey)
            ir_sep_apply (hopt24 (ab 0 + 60#64 + 0x48#64) hdr.message)
            ir_sep_apply (hopt8 (ab 0 + 60#64 + 0x60#64) hdr.registrationId)
            ir_sep_apply (hopt8 (ab 0 + 60#64 + 0x68#64) hdr.preKeyId)
            ir_sep_apply (hopt8 (ab 0 + 60#64 + 0x70#64) hdr.signedPreKeyId)
            ir_sep_apply (hopt8 (ab 0 + 60#64 + 0x78#64) hdr.kyberPreKeyId)
            ir_alloca_reclaim (ab 0 + 60#64), 128
            -- Prefix sequence bs0..bs8 for the 8 protobuf fields
            set bs0 : List (BitVec 8) := [versionByte ver]
            set bs1 : List (BitVec 8) := bs0 ++ CryptoGames.LibsignalSessionApi.Prost.uint32Field 1 opkId
            set bs2 : List (BitVec 8) := bs1 ++ CryptoGames.LibsignalSessionApi.Prost.bytesField 2 (some baseKey.serialize)
            set bs3 : List (BitVec 8) := bs2 ++ CryptoGames.LibsignalSessionApi.Prost.bytesField 3 (some ik.serialize)
            set bs4 : List (BitVec 8) := bs3 ++ CryptoGames.LibsignalSessionApi.Prost.bytesField 4 (some sm.serialized)
            set bs5 : List (BitVec 8) := bs4 ++ CryptoGames.LibsignalSessionApi.Prost.uint32Field 5 (some regId)
            set bs6 : List (BitVec 8) := bs5 ++ CryptoGames.LibsignalSessionApi.Prost.uint32Field 6 (some spkId)
            set bs7 : List (BitVec 8) := bs6 ++ CryptoGames.LibsignalSessionApi.Prost.uint32Field 7 (kyberOpt.map (·.preKeyId))
            set bs8 : List (BitVec 8) := bs7 ++ CryptoGames.LibsignalSessionApi.Prost.bytesField 8 (kyberOpt.map (·.ciphertext))
            have hbs8_eq : bs8 = versionByte ver :: pm.encode := by
              dsimp only [bs8, bs7, bs6, bs5, bs4, bs3, bs2, bs1, bs0, pm, pksmProtoMsg]
              unfold ProtoPreKeySignalMessage.encode; simp [List.append_assoc]
            have hbs8_len : bs8.length = cap := by rw [hbs8_eq]; simp [cap, wireLen]; pm_omega
            -- Helper: B50 -> B55 (after all 8 fields encoded!)
            have hb50_fin : IRReaches protoPksmNewIR (pksmNewCallees m) ab postGoal 50
                [.i64 (BitVec.ofNat 64 cap), .i64 (BitVec.ofNat 64 cap), .i64 baseKeyPtr,
                 .i64 kybCapWord, .i64 ikPtr, .i64 (opkTag32.zeroExtend 64), .i64 (opkVal32.zeroExtend 64),
                 .i64 smClonePtr, .i32 regId, .i64 (spkId.zeroExtend 64),
                 .i64 33#64, .i64 33#64, .i64 bkSerPtr, .i64 (BitVec.ofNat 64 sm.serialized.length), .i64 ikSerPtr]
                (ptsToU32 (ab 0) .full ver32 ∗ ptsToUninit (ab 0 + 4#64) 8 ∗
                  ptsToU64 (ab 0 + 12#64) .full kpClonePtr ∗ ptsToUninit (ab 0 + 20#64) 8 ∗
                  ptsToU64 (ab 0 + 28#64) .full sretPtr ∗ ptsToUninit (ab 0 + 36#64) 8 ∗
                  ptsToU64 (ab 0 + 44#64) .full smPtr ∗ ptsToU64 (ab 0 + 52#64) .full kyberOptPtr ∗
                  ptsToUninit (ab 0 + 60#64) 136 ∗
                  ptsToU64 (ab 0 + 196#64) .full serPtr ∗
                  ptsToUninit (ab 0 + 204#64) 32 ∗ ptsToUninit sretPtr 248 ∗
                  OptKyberPayloadOwn m.Block kyberOptPtr .full kyberOpt ∗
                  PublicKeyAt baseKeyPtr dqBk baseKey ∗ IdentityKeyAt ikPtr dqIk ik ∗
                  SignalMessageOwn m.Block smPtr .full sm innerAddrs ∗
                  ptsTo bkSerPtr .full baseKey.serialize ∗ m.Block bkSerPtr 33 ∗
                  ptsTo ikSerPtr .full ik.serialize ∗ m.Block ikSerPtr 33 ∗
                  (if sm.serialized.length = 0 then emp else ptsTo smClonePtr .full sm.serialized ∗ m.Block smClonePtr sm.serialized.length) ∗
                  optKyberBufOwn m.Block kpClonePtr kyberOpt ∗
                  ptsTo serPtr .full (versionByte ver :: pm.encode) ∗ m.Block serPtr cap ∗ m.Heap pa4 sa4)
                (tailPost := tailGoal) := by
              ir_blk protoPksmNew_ir_50
              ir_branch hre_br
              · ir_alloca_reclaim (ab 0 + 60#64), 176
                exact IRReaches.conseq (by sep_cancel)
                  (hb55_pack bkSerPtr ikSerPtr smClonePtr kpClonePtr serPtr kybCapWord kpIdWord
                    hbkNe hbkBd hikNe hikBd hsm0 hsmNz (fun h => (hkp0 h).1)
                    (fun kp h => ⟨(hkpSome kp h).1, (hkpSome kp h).2.2.1, (hkpSome kp h).2.2.2.1, (hkpSome kp h).2.2.2.2⟩)
                    hserNe hserBd)
              · exfalso; simp at hre_br
            -- Helper: B28..B50 (fields 2..8 after optional field 1 preKeyId!)
            have hb28_rest : IRReaches protoPksmNewIR (pksmNewCallees m) ab postGoal 28
                [.i64 (BitVec.ofNat 64 bs1.length), .i64 33#64, .i64 bkSerPtr, .i64 33#64, .i64 ikSerPtr,
                 .i64 (BitVec.ofNat 64 sm.serialized.length), .i64 smClonePtr, .i32 regId,
                 .i64 (spkId.zeroExtend 64), .i64 kybCapWord, .i64 ikPtr, .i64 (opkTag32.zeroExtend 64),
                 .i64 (opkVal32.zeroExtend 64)]
                (ptsToU32 (ab 0) .full ver32 ∗ ptsToUninit (ab 0 + 4#64) 4 ∗
                  ptsToU32 (ab 0 + 8#64) .full kpIdWord ∗ ptsToU64 (ab 0 + 12#64) .full kpClonePtr ∗
                  ptsToU64 (ab 0 + 20#64) .full baseKeyPtr ∗
                  ptsToU64 (ab 0 + 28#64) .full sretPtr ∗
                  ptsToU32 (ab 0 + 36#64) .full kybFlagWord ∗ ptsToUninit (ab 0 + 40#64) 4 ∗
                  ptsToU64 (ab 0 + 44#64) .full smPtr ∗ ptsToU64 (ab 0 + 52#64) .full kyberOptPtr ∗
                  ptsToUninit (ab 0 + 60#64) 128 ∗ VecU8CapOwn (ab 0 + 188#64) serPtr cap bs1 ∗
                  ptsToUninit (ab 0 + 212#64) 24 ∗ ptsToUninit sretPtr 248 ∗
                  OptKyberPayloadOwn m.Block kyberOptPtr .full kyberOpt ∗
                  PublicKeyAt baseKeyPtr dqBk baseKey ∗ IdentityKeyAt ikPtr dqIk ik ∗
                  SignalMessageOwn m.Block smPtr .full sm innerAddrs ∗
                  ptsTo bkSerPtr .full baseKey.serialize ∗ m.Block bkSerPtr 33 ∗
                  ptsTo ikSerPtr .full ik.serialize ∗ m.Block ikSerPtr 33 ∗
                  (if sm.serialized.length = 0 then emp else ptsTo smClonePtr .full sm.serialized ∗ m.Block smClonePtr sm.serialized.length) ∗
                  optKyberBufOwn m.Block kpClonePtr kyberOpt ∗
                  m.Block serPtr cap ∗ m.Heap pa4 sa4)
                (tailPost := tailGoal) := by
              -- Field 2: baseKey (tag 0x12, 33B) B28 -> B29 -> B30 -> B31 -> B32
              have hbk33 := pubKey_serialize_len baseKey
              have hik33 := idKey_serialize_len ik
              have hf2_eq : CryptoGames.LibsignalSessionApi.Prost.bytesField 2 (some baseKey.serialize) =
                  [0x12#8] ++ encodeVarint 33#64 ++ baseKey.serialize := by
                rw [prostBytesField_eq_spqr (prostKey_eq (by decide) rfl) (by rw [hbk33]; decide), hbk33]
              have hbs1_lt : bs1.length < cap := by
                have : bs2.length ≤ bs8.length := by dsimp only [bs8, bs7, bs6, bs5, bs4, bs3]; simp only [List.length_append]; pm_omega
                dsimp only [bs2] at this; rw [hf2_eq] at this; simp only [List.length_append, hbk33] at this; pm_omega
              ir_sep_apply (vecU8CapOwn_open_push1 (ab 0 + 188#64) serPtr cap bs1 (by pm_omega))
              ir_pure_left _
              ir_blk protoPksmNew_ir_28
              ir_branch hb28_br
              · exfalso; simp [pksm_sub_ne_zero cap bs1.length (by pm_omega) hbs1_lt] at hb28_br
              · ir_blk protoPksmNew_ir_29
                rw [show BitVec.ofNat 64 bs1.length + 1#64 = BitVec.ofNat 64 (bs1.length + 1) by simp [BitVec.ofNat_add]]
                ir_sep_apply (vecU8CapOwn_close_push1 (ab 0 + 188#64) serPtr cap bs1 0x12#8 (by pm_bv_omega) (by pm_omega) (by pm_omega) hserNe hserBd)
                have hf2_len : (bs1 ++ [0x12#8]).length + (encodeVarint 33#64).length + 33 ≤ cap := by
                  have : bs2.length ≤ bs8.length := by dsimp only [bs8, bs7, bs6, bs5, bs4, bs3]; simp only [List.length_append]; pm_omega
                  dsimp only [bs2] at this; rw [hf2_eq] at this; simp only [List.length_append, hbk33] at this ⊢; pm_omega
                ir_call (prostEncodeVarintCapSpec 33#64 (ab 0 + 188#64) serPtr cap (bs1 ++ [0x12#8])) with _ev2
                swap; · exact ⟨rfl, rfl, by pm_omega⟩
                set bs1a := (bs1 ++ [0x12#8]) ++ encodeVarint 33#64
                ir_sep_apply (vecU8CapOwn_open_copy (ab 0 + 188#64) serPtr cap 33 bs1a (by dsimp only [bs1a]; simp only [List.length_append] at hf2_len ⊢; pm_omega))
                ir_pure_left _
                ir_steps
                ir_branch hb29_br
                · exfalso
                  rw [pksm_append_bytes_check cap bs1a.length 33 (by pm_omega) (by dsimp only [bs1a]; simp only [List.length_append] at hf2_len ⊢; pm_omega)] at hb29_br
                  exact Bool.noConfusion hb29_br
                · ir_blk protoPksmNew_ir_30
                  ir_branch hb30_br
                  · exfalso; revert hb30_br; decide
                  · ir_blk protoPksmNew_ir_31
                    ir_call (memcpyUninitSpec .full baseKey.serialize) with _mc2
                    swap; · exact ⟨by rw [hbk33]; rfl, bv64_add_bound serPtr bs1a.length 33 cap hserBd (by dsimp only [bs1a]; simp only [List.length_append] at hf2_len ⊢; pm_omega), by exact hbkBd⟩
                    ir_pure_left _
                    ir_steps
                    rw [show BitVec.ofNat 64 bs1a.length + 33#64 = BitVec.ofNat 64 (bs1a.length + baseKey.serialize.length) by rw [hbk33]; simp [BitVec.ofNat_add]]
                    ir_sep_rw [show ptsToUninit (serPtr + BitVec.ofNat 64 (bs1a.length + 33)) (cap - (bs1a.length + 33)) =
                        ptsToUninit (serPtr + BitVec.ofNat 64 (bs1a.length + baseKey.serialize.length)) (cap - (bs1a.length + baseKey.serialize.length)) by rw [hbk33]]
                    ir_sep_apply (vecU8CapOwn_close_copy (ab 0 + 188#64) serPtr cap bs1a baseKey.serialize (by pm_bv_omega)
                      (by dsimp only [bs1a]; rw [hbk33]; simp only [List.length_append] at hf2_len ⊢; pm_omega) (by pm_omega) (by pm_omega) hserNe hserBd)
                    have hbs2_app : bs1a ++ baseKey.serialize = bs2 := by dsimp only [bs1a, bs2]; rw [hf2_eq]; simp [List.append_assoc]
                    rw [hbs2_app, show bs1a.length + baseKey.serialize.length = bs2.length by rw [← List.length_append, hbs2_app]]
                    -- Field 3: identityKey (tag 0x1a, 33B) B32 -> B33 -> B34 -> B35 -> B36
                    have hf3_eq : CryptoGames.LibsignalSessionApi.Prost.bytesField 3 (some ik.serialize) =
                        [0x1a#8] ++ encodeVarint 33#64 ++ ik.serialize := by
                      rw [prostBytesField_eq_spqr (prostKey_eq (by decide) rfl) (by rw [hik33]; decide), hik33]
                    have hbs2_lt : bs2.length < cap := by
                      have : bs3.length ≤ bs8.length := by dsimp only [bs8, bs7, bs6, bs5, bs4]; simp only [List.length_append]; pm_omega
                      dsimp only [bs3] at this; rw [hf3_eq] at this; simp only [List.length_append, hik33] at this; pm_omega
                    ir_blk protoPksmNew_ir_32
                    ir_branch hb32_br
                    · exfalso; simp [pksm_sub_ne_zero cap bs2.length (by pm_omega) hbs2_lt] at hb32_br
                    · ir_sep_apply (vecU8CapOwn_open_push1 (ab 0 + 188#64) serPtr cap bs2 (by pm_omega))
                      ir_pure_left _
                      ir_blk protoPksmNew_ir_33
                      rw [show BitVec.ofNat 64 bs2.length + 1#64 = BitVec.ofNat 64 (bs2.length + 1) by simp [BitVec.ofNat_add]]
                      ir_sep_apply (vecU8CapOwn_close_push1 (ab 0 + 188#64) serPtr cap bs2 0x1a#8 (by pm_bv_omega) (by pm_omega) (by pm_omega) hserNe hserBd)
                      have hf3_len : (bs2 ++ [0x1a#8]).length + (encodeVarint 33#64).length + 33 ≤ cap := by
                        have : bs3.length ≤ bs8.length := by dsimp only [bs8, bs7, bs6, bs5, bs4]; simp only [List.length_append]; pm_omega
                        dsimp only [bs3] at this; rw [hf3_eq] at this; simp only [List.length_append, hik33] at this ⊢; pm_omega
                      ir_call (prostEncodeVarintCapSpec 33#64 (ab 0 + 188#64) serPtr cap (bs2 ++ [0x1a#8])) with _ev3
                      swap; · exact ⟨rfl, rfl, by pm_omega⟩
                      set bs2a := (bs2 ++ [0x1a#8]) ++ encodeVarint 33#64
                      ir_sep_apply (vecU8CapOwn_open_copy (ab 0 + 188#64) serPtr cap 33 bs2a (by dsimp only [bs2a]; simp only [List.length_append] at hf3_len ⊢; pm_omega))
                      ir_pure_left _
                      ir_steps
                      ir_branch hb33_br
                      · exfalso
                        rw [pksm_append_bytes_check cap bs2a.length 33 (by pm_omega) (by dsimp only [bs2a]; simp only [List.length_append] at hf3_len ⊢; pm_omega)] at hb33_br
                        exact Bool.noConfusion hb33_br
                      · ir_blk protoPksmNew_ir_34
                        ir_branch hb34_br
                        · exfalso; revert hb34_br; decide
                        · ir_blk protoPksmNew_ir_35
                          ir_call (memcpyUninitSpec .full ik.serialize) with _mc3
                          swap; · exact ⟨by rw [hik33]; rfl, bv64_add_bound serPtr bs2a.length 33 cap hserBd (by dsimp only [bs2a]; simp only [List.length_append] at hf3_len ⊢; pm_omega), by exact hikBd⟩
                          ir_pure_left _
                          ir_steps
                          rw [show BitVec.ofNat 64 bs2a.length + 33#64 = BitVec.ofNat 64 (bs2a.length + ik.serialize.length) by rw [hik33]; simp [BitVec.ofNat_add]]
                          ir_sep_rw [show ptsToUninit (serPtr + BitVec.ofNat 64 (bs2a.length + 33)) (cap - (bs2a.length + 33)) =
                              ptsToUninit (serPtr + BitVec.ofNat 64 (bs2a.length + ik.serialize.length)) (cap - (bs2a.length + ik.serialize.length)) by rw [hik33]]
                          ir_sep_apply (vecU8CapOwn_close_copy (ab 0 + 188#64) serPtr cap bs2a ik.serialize (by pm_bv_omega)
                            (by dsimp only [bs2a]; rw [hik33]; simp only [List.length_append] at hf3_len ⊢; pm_omega) (by pm_omega) (by pm_omega) hserNe hserBd)
                          have hbs3_app : bs2a ++ ik.serialize = bs3 := by dsimp only [bs2a, bs3]; rw [hf3_eq]; simp [List.append_assoc]
                          rw [hbs3_app, show bs2a.length + ik.serialize.length = bs3.length by rw [← List.length_append, hbs3_app]]
                          -- Field 4: message (tag 0x22, sm.serialized) B36 -> B37 -> B38 (-> B39) -> B40
                          have hf4_eq : CryptoGames.LibsignalSessionApi.Prost.bytesField 4 (some sm.serialized) =
                              [0x22#8] ++ encodeVarint (BitVec.ofNat 64 sm.serialized.length) ++ sm.serialized :=
                            prostBytesField_eq_spqr (prostKey_eq (by decide) rfl) (by pm_omega)
                          have hbs3_lt : bs3.length < cap := by
                            have : bs4.length ≤ bs8.length := by dsimp only [bs8, bs7, bs6, bs5]; simp only [List.length_append]; pm_omega
                            dsimp only [bs4] at this; rw [hf4_eq] at this; simp only [List.length_append, List.length_cons, List.length_nil] at this; pm_omega
                          ir_blk protoPksmNew_ir_36
                          ir_branch hb36_br
                          · exfalso; simp [pksm_sub_ne_zero cap bs3.length (by pm_omega) hbs3_lt] at hb36_br
                          · ir_sep_apply (vecU8CapOwn_open_push1 (ab 0 + 188#64) serPtr cap bs3 (by pm_omega))
                            ir_pure_left _
                            ir_blk protoPksmNew_ir_37
                            rw [show BitVec.ofNat 64 bs3.length + 1#64 = BitVec.ofNat 64 (bs3.length + 1) by simp [BitVec.ofNat_add]]
                            ir_sep_apply (vecU8CapOwn_close_push1 (ab 0 + 188#64) serPtr cap bs3 0x22#8 (by pm_bv_omega) (by pm_omega) (by pm_omega) hserNe hserBd)
                            have hf4_len : (bs3 ++ [0x22#8]).length + (encodeVarint (BitVec.ofNat 64 sm.serialized.length)).length + sm.serialized.length ≤ cap := by
                              have : bs4.length ≤ bs8.length := by dsimp only [bs8, bs7, bs6, bs5]; simp only [List.length_append]; pm_omega
                              dsimp only [bs4] at this; rw [hf4_eq] at this; simp only [List.length_append] at this ⊢; pm_omega
                            ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 sm.serialized.length) (ab 0 + 188#64) serPtr cap (bs3 ++ [0x22#8])) with _ev4
                            swap; · exact ⟨rfl, rfl, by pm_omega⟩
                            set bs3a := (bs3 ++ [0x22#8]) ++ encodeVarint (BitVec.ofNat 64 sm.serialized.length)
                            ir_sep_apply (vecU8CapOwn_open_copy (ab 0 + 188#64) serPtr cap sm.serialized.length bs3a
                              (by dsimp only [bs3a]; simp only [List.length_append] at hf4_len ⊢; pm_omega))
                            ir_pure_left _
                            ir_steps
                            ir_branch hb37_br
                            · exfalso
                              rw [pksm_append_bytes_check cap bs3a.length sm.serialized.length (by pm_omega)
                                (by dsimp only [bs3a]; simp only [List.length_append] at hf4_len ⊢; pm_omega)] at hb37_br
                              exact Bool.noConfusion hb37_br
                            · -- Factor B40 (fields 5..8)
                              have hb40_rest : IRReaches protoPksmNewIR (pksmNewCallees m) ab postGoal 40
                                  [.i64 (BitVec.ofNat 64 cap), .i64 (BitVec.ofNat 64 bs4.length),
                                   .i32 regId, .i64 (spkId.zeroExtend 64), .i64 kybCapWord,
                                   .i64 ikPtr, .i64 (opkTag32.zeroExtend 64), .i64 (opkVal32.zeroExtend 64),
                                   .i64 smClonePtr, .i64 33#64, .i64 33#64, .i64 bkSerPtr,
                                   .i64 (BitVec.ofNat 64 sm.serialized.length), .i64 ikSerPtr]
                                  (ptsToU32 (ab 0) .full ver32 ∗ ptsToUninit (ab 0 + 4#64) 4 ∗
                                    ptsToU32 (ab 0 + 8#64) .full kpIdWord ∗ ptsToU64 (ab 0 + 12#64) .full kpClonePtr ∗
                                    ptsToU64 (ab 0 + 20#64) .full baseKeyPtr ∗
                                    ptsToU64 (ab 0 + 28#64) .full sretPtr ∗
                                    ptsToU32 (ab 0 + 36#64) .full kybFlagWord ∗ ptsToUninit (ab 0 + 40#64) 4 ∗
                                    ptsToU64 (ab 0 + 44#64) .full smPtr ∗ ptsToU64 (ab 0 + 52#64) .full kyberOptPtr ∗
                                    ptsToUninit (ab 0 + 60#64) 128 ∗ VecU8CapOwn (ab 0 + 188#64) serPtr cap bs4 ∗
                                    ptsToUninit (ab 0 + 212#64) 24 ∗ ptsToUninit sretPtr 248 ∗
                                    OptKyberPayloadOwn m.Block kyberOptPtr .full kyberOpt ∗
                                    PublicKeyAt baseKeyPtr dqBk baseKey ∗ IdentityKeyAt ikPtr dqIk ik ∗
                                    SignalMessageOwn m.Block smPtr .full sm innerAddrs ∗
                                    ptsTo bkSerPtr .full baseKey.serialize ∗ m.Block bkSerPtr 33 ∗
                                    ptsTo ikSerPtr .full ik.serialize ∗ m.Block ikSerPtr 33 ∗
                                    (if sm.serialized.length = 0 then emp else ptsTo smClonePtr .full sm.serialized ∗ m.Block smClonePtr sm.serialized.length) ∗
                                    optKyberBufOwn m.Block kpClonePtr kyberOpt ∗
                                    m.Block serPtr cap ∗ m.Heap pa4 sa4)
                                  (tailPost := tailGoal) := by
                                -- Field 5: registrationId (0x28) B40 -> B41
                                have hf5_eq : CryptoGames.LibsignalSessionApi.Prost.uint32Field 5 (some regId) =
                                    [0x28#8] ++ encodeVarint (regId.zeroExtend 64) := prostUint32Field_eq_spqr (prostKey_eq (by decide) rfl) regId
                                have hbs4_lt : bs4.length < cap := by
                                  have : bs5.length ≤ bs8.length := by dsimp only [bs8, bs7, bs6]; simp only [List.length_append]; pm_omega
                                  dsimp only [bs5] at this; rw [hf5_eq] at this; simp only [List.length_append, List.length_cons, List.length_nil] at this; pm_omega
                                ir_blk protoPksmNew_ir_40
                                ir_branch hb40_br
                                · exfalso; simp [pksm_sub_ne_zero cap bs4.length (by pm_omega) hbs4_lt] at hb40_br
                                · ir_sep_apply (vecU8CapOwn_open_push1 (ab 0 + 188#64) serPtr cap bs4 (by pm_omega))
                                  ir_pure_left _
                                  ir_blk protoPksmNew_ir_41
                                  rw [show BitVec.ofNat 64 bs4.length + 1#64 = BitVec.ofNat 64 (bs4.length + 1) by simp [BitVec.ofNat_add]]
                                  ir_sep_apply (vecU8CapOwn_close_push1 (ab 0 + 188#64) serPtr cap bs4 0x28#8 (by pm_bv_omega) (by pm_omega) (by pm_omega) hserNe hserBd)
                                  have hbs5_le : (bs4 ++ [0x28#8]).length + (encodeVarint (regId.zeroExtend 64)).length ≤ cap := by
                                    have : bs5.length ≤ bs8.length := by dsimp only [bs8, bs7, bs6]; simp only [List.length_append]; pm_omega
                                    dsimp only [bs5] at this; rw [hf5_eq] at this; simp only [List.length_append] at this ⊢; pm_omega
                                  ir_call (prostEncodeVarintCapSpec (regId.zeroExtend 64) (ab 0 + 188#64) serPtr cap (bs4 ++ [0x28#8])) with _ev5
                                  swap; · exact ⟨by pm_bv_omega, rfl, hbs5_le⟩
                                  rw [show (bs4 ++ [0x28#8]) ++ encodeVarint (regId.zeroExtend 64) = bs5 by dsimp only [bs5]; rw [hf5_eq]; simp [List.append_assoc]]
                                  -- Field 6: signedPreKeyId (0x30) B41 -> B42
                                  have hf6_eq : CryptoGames.LibsignalSessionApi.Prost.uint32Field 6 (some spkId) =
                                      [0x30#8] ++ encodeVarint (spkId.zeroExtend 64) := prostUint32Field_eq_spqr (prostKey_eq (by decide) rfl) spkId
                                  have hbs5_lt : bs5.length < cap := by
                                    have : bs6.length ≤ bs8.length := by dsimp only [bs8, bs7]; simp only [List.length_append]; pm_omega
                                    dsimp only [bs6] at this; rw [hf6_eq] at this; simp only [List.length_append, List.length_cons, List.length_nil] at this; pm_omega
                                  ir_sep_apply (vecU8CapOwn_open_push1 (ab 0 + 188#64) serPtr cap bs5 (by pm_omega))
                                  ir_pure_left _
                                  ir_steps
                                  ir_branch hb41_br
                                  · exfalso; simp [pksm_sub_ne_zero cap bs5.length (by pm_omega) hbs5_lt] at hb41_br
                                  · ir_blk protoPksmNew_ir_42
                                    rw [show BitVec.ofNat 64 bs5.length + 1#64 = BitVec.ofNat 64 (bs5.length + 1) by simp [BitVec.ofNat_add]]
                                    ir_sep_apply (vecU8CapOwn_close_push1 (ab 0 + 188#64) serPtr cap bs5 0x30#8 (by pm_bv_omega) (by pm_omega) (by pm_omega) hserNe hserBd)
                                    have hbs6_le : (bs5 ++ [0x30#8]).length + (encodeVarint (spkId.zeroExtend 64)).length ≤ cap := by
                                      have : bs6.length ≤ bs8.length := by dsimp only [bs8, bs7]; simp only [List.length_append]; pm_omega
                                      dsimp only [bs6] at this; rw [hf6_eq] at this; simp only [List.length_append] at this ⊢; pm_omega
                                    ir_call (prostEncodeVarintCapSpec (spkId.zeroExtend 64) (ab 0 + 188#64) serPtr cap (bs5 ++ [0x30#8])) with _ev6
                                    swap; · exact ⟨by pm_bv_omega, rfl, hbs6_le⟩
                                    rw [show (bs5 ++ [0x30#8]) ++ encodeVarint (spkId.zeroExtend 64) = bs6 by dsimp only [bs6]; rw [hf6_eq]; simp [List.append_assoc]]
                                    ir_steps
                                    -- Fields 7 & 8: kyberPreKeyId (0x38) & kyberCiphertext (0x42)
                                    rcases Option.eq_none_or_eq_some kyberOpt with hkp | ⟨kp, hkp⟩
                                    · obtain ⟨hcapN, hflagN⟩ := hkp0 hkp
                                      have hbs7_eq : bs7 = bs6 := by dsimp only [bs7]; simp [hkp, CryptoGames.LibsignalSessionApi.Prost.uint32Field]
                                      have hbs8_eq6 : bs8 = bs6 := by dsimp only [bs8]; rw [hbs7_eq]; simp [hkp, CryptoGames.LibsignalSessionApi.Prost.bytesField]
                                      rw [hflagN, hcapN]
                                      ir_branch hb42_br
                                      · ir_sep_rw [show VecU8CapOwn (ab 0 + 188#64) serPtr cap bs6 =
                                          (⌜(ab 0 + 188#64).toNat + 24 ≤ 2 ^ 64 ∧ bs6.length ≤ cap ∧ 0 < cap ∧ cap < 2 ^ 63 ∧ serPtr ≠ 0#64 ∧ serPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
                                          ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ab 0 + 188#64 + 8#64) .full serPtr ∗
                                          ptsToU64 (ab 0 + 188#64 + 16#64) .full (BitVec.ofNat 64 bs6.length) ∗
                                          ptsTo serPtr .full bs6 ∗ ptsToUninit (serPtr + BitVec.ofNat 64 bs6.length) (cap - bs6.length)) from rfl]
                                        ir_pure_left _
                                        rw [show bs6 = versionByte ver :: pm.encode by rw [← hbs8_eq6, hbs8_eq],
                                            show (versionByte ver :: pm.encode).length = cap by simp [cap, wireLen]; pm_omega,
                                            Nat.sub_self, AtomSep.ptsToUninit_zero]
                                        ir_blk protoPksmNew_ir_45
                                        ir_branch hb45_br
                                        · ir_sep_rw [show ptsToU64 (ab 0 + 188#64 + 8#64) .full serPtr = ptsToU64 (ab 0 + 196#64) .full serPtr by congr 1; pm_bv_omega]
                                          ir_alloca_reclaim (ab 0 + 4#64), 8
                                          ir_alloca_reclaim (ab 0 + 20#64), 8
                                          ir_alloca_reclaim (ab 0 + 36#64), 8
                                          ir_alloca_reclaim (ab 0 + 60#64), 136
                                          ir_alloca_reclaim (ab 0 + 204#64), 32
                                          rw [← hcapN]
                                          exact IRReaches.conseq (by sep_cancel) hb50_fin
                                        · exfalso; revert hb45_br; decide
                                      · exfalso; revert hb42_br; decide
                                    · obtain ⟨hcapS, hflagS, hkpIdEq, _, hkpNz⟩ := hkpSome kp hkp
                                      rw [hflagS, hcapS]
                                      ir_branch hb42_br
                                      · exfalso; revert hb42_br; decide
                                      · -- B43 -> B44: Field 7 (kyberPreKeyId, 0x38)
                                        have hf7_eq : CryptoGames.LibsignalSessionApi.Prost.uint32Field 7 (some kp.preKeyId) =
                                            [0x38#8] ++ encodeVarint (kp.preKeyId.zeroExtend 64) := prostUint32Field_eq_spqr (prostKey_eq (by decide) rfl) kp.preKeyId
                                        have hf8_eq : CryptoGames.LibsignalSessionApi.Prost.bytesField 8 (some kp.ciphertext) =
                                            [0x42#8] ++ encodeVarint (BitVec.ofNat 64 kp.ciphertext.length) ++ kp.ciphertext :=
                                          prostBytesField_eq_spqr (prostKey_eq (by decide) rfl) (by dsimp only [optKyberLen] at hkp_max; rw [hkp] at hkp_max; dsimp only at hkp_max; pm_omega)
                                        have hbs6_lt : bs6.length < cap := by
                                          have : bs7.length ≤ bs8.length := by dsimp only [bs8]; simp only [List.length_append]; pm_omega
                                          dsimp only [bs7] at this; rw [hkp] at this; dsimp only [Option.map] at this
                                          rw [hf7_eq] at this; simp only [List.length_append, List.length_cons, List.length_nil] at this; pm_omega
                                        ir_sep_apply (vecU8CapOwn_open_push1 (ab 0 + 188#64) serPtr cap bs6 (by pm_omega))
                                        ir_pure_left _
                                        ir_blk protoPksmNew_ir_43
                                        ir_branch hb43_br
                                        · exfalso; simp [pksm_sub_ne_zero cap bs6.length (by pm_omega) hbs6_lt] at hb43_br
                                        · ir_blk protoPksmNew_ir_44
                                          rw [show BitVec.ofNat 64 bs6.length + 1#64 = BitVec.ofNat 64 (bs6.length + 1) by simp [BitVec.ofNat_add], hkpIdEq]
                                          ir_sep_apply (vecU8CapOwn_close_push1 (ab 0 + 188#64) serPtr cap bs6 0x38#8 (by pm_bv_omega) (by pm_omega) (by pm_omega) hserNe hserBd)
                                          have hbs7_le : (bs6 ++ [0x38#8]).length + (encodeVarint (kp.preKeyId.zeroExtend 64)).length ≤ cap := by
                                            have : bs7.length ≤ bs8.length := by dsimp only [bs8]; simp only [List.length_append]; pm_omega
                                            dsimp only [bs7] at this; rw [hkp] at this; dsimp only [Option.map] at this
                                            rw [hf7_eq] at this; simp only [List.length_append] at this ⊢; pm_omega
                                          ir_call (prostEncodeVarintCapSpec (kp.preKeyId.zeroExtend 64) (ab 0 + 188#64) serPtr cap (bs6 ++ [0x38#8])) with _ev7
                                          swap; · exact ⟨rfl, rfl, hbs7_le⟩
                                          ir_steps
                                          rw [show (bs6 ++ [0x38#8]) ++ encodeVarint (kp.preKeyId.zeroExtend 64) = bs7 by
                                            dsimp only [bs7]; rw [hkp]; dsimp only [Option.map]; rw [hf7_eq]; simp [List.append_assoc]]
                                          -- B45 -> B46 -> B47 -> B48 (-> B49) -> B50: Field 8 (kyberCiphertext, 0x42)
                                          have hbs7_lt : bs7.length < cap := by
                                            have : bs8.length = bs7.length + (CryptoGames.LibsignalSessionApi.Prost.bytesField 8 (some kp.ciphertext)).length := by
                                              dsimp only [bs8]; rw [hkp]; dsimp only [Option.map]; rw [List.length_append]
                                            rw [hf8_eq] at this; simp only [List.length_append, List.length_cons, List.length_nil] at this; pm_omega
                                          ir_sep_apply (vecU8CapOwn_open_push1 (ab 0 + 188#64) serPtr cap bs7 (by pm_omega))
                                          ir_pure_left _
                                          ir_blk protoPksmNew_ir_45
                                          have hkl63 : kp.ciphertext.length < 2 ^ 63 := by dsimp only [optKyberLen] at hkp_max; rw [hkp] at hkp_max; dsimp only at hkp_max; pm_omega
                                          ir_branch hb45_br
                                          · exfalso; simp [cmn1_false_of_lt63 hkl63] at hb45_br
                                          · ir_blk protoPksmNew_ir_46
                                            ir_branch hb46_br
                                            · exfalso; simp [pksm_sub_ne_zero cap bs7.length (by pm_omega) hbs7_lt] at hb46_br
                                            · ir_blk protoPksmNew_ir_47
                                              rw [show BitVec.ofNat 64 bs7.length + 1#64 = BitVec.ofNat 64 (bs7.length + 1) by simp [BitVec.ofNat_add]]
                                              ir_sep_apply (vecU8CapOwn_close_push1 (ab 0 + 188#64) serPtr cap bs7 0x42#8 (by pm_bv_omega) (by pm_omega) (by pm_omega) hserNe hserBd)
                                              have hf8_len : (bs7 ++ [0x42#8]).length + (encodeVarint (BitVec.ofNat 64 kp.ciphertext.length)).length + kp.ciphertext.length ≤ cap := by
                                                have : bs8.length = bs7.length + (CryptoGames.LibsignalSessionApi.Prost.bytesField 8 (some kp.ciphertext)).length := by
                                                  dsimp only [bs8]; rw [hkp]; dsimp only [Option.map]; rw [List.length_append]
                                                rw [hf8_eq] at this; simp only [List.length_append] at this ⊢; pm_omega
                                              ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 kp.ciphertext.length) (ab 0 + 188#64) serPtr cap (bs7 ++ [0x42#8])) with _ev8
                                              swap; · exact ⟨rfl, rfl, by pm_omega⟩
                                              set bs7a := (bs7 ++ [0x42#8]) ++ encodeVarint (BitVec.ofNat 64 kp.ciphertext.length)
                                              ir_sep_apply (vecU8CapOwn_open_copy (ab 0 + 188#64) serPtr cap kp.ciphertext.length bs7a
                                                (by dsimp only [bs7a]; simp only [List.length_append] at hf8_len ⊢; pm_omega))
                                              ir_pure_left _
                                              ir_steps
                                              ir_branch hb47_br
                                              · exfalso
                                                rw [pksm_append_bytes_check cap bs7a.length kp.ciphertext.length (by pm_omega)
                                                  (by dsimp only [bs7a]; simp only [List.length_append] at hf8_len ⊢; pm_omega)] at hb47_br
                                                exact Bool.noConfusion hb47_br
                                              · ir_blk protoPksmNew_ir_48
                                                by_cases hkl0 : kp.ciphertext.length = 0
                                                · have hkp_nil : kp.ciphertext = [] := List.eq_nil_of_length_eq_zero hkl0
                                                  ir_branch hb48_br
                                                  · have hbs8_fin : bs7a = versionByte ver :: pm.encode := by
                                                      rw [← hbs8_eq]; dsimp only [bs7a, bs8]; rw [hkp]; dsimp only [Option.map]
                                                      rw [hf8_eq, hkp_nil]; simp [List.append_assoc]
                                                    ir_sep_rw [show ptsToUninit (serPtr + BitVec.ofNat 64 bs7a.length) kp.ciphertext.length = emp by rw [hkl0, AtomSep.ptsToUninit_zero],
                                                        show ptsToUninit (serPtr + BitVec.ofNat 64 (bs7a.length + kp.ciphertext.length)) (cap - (bs7a.length + kp.ciphertext.length)) = emp by
                                                          rw [hkl0, Nat.add_zero, hbs8_fin, show (versionByte ver :: pm.encode).length = cap by simp [cap, wireLen]; pm_omega, Nat.sub_self, AtomSep.ptsToUninit_zero]]
                                                    rw [hbs8_fin, show (versionByte ver :: pm.encode).length = cap by simp [cap, wireLen]; pm_omega]
                                                    ir_sep_rw [show ptsToU64 (ab 0 + 188#64 + 8#64) .full serPtr = ptsToU64 (ab 0 + 196#64) .full serPtr by congr 1; pm_bv_omega]
                                                    ir_alloca_reclaim (ab 0 + 4#64), 8
                                                    ir_alloca_reclaim (ab 0 + 20#64), 8
                                                    ir_alloca_reclaim (ab 0 + 36#64), 8
                                                    ir_alloca_reclaim (ab 0 + 60#64), 136
                                                    ir_alloca_reclaim (ab 0 + 204#64), 32
                                                    rw [← hcapS]
                                                    exact IRReaches.conseq (by sep_cancel) hb50_fin
                                                  · exfalso; simp [hkl0] at hb48_br
                                                · have hkp_nz : (BitVec.ofNat 64 kp.ciphertext.length == 0#64) = false := by
                                                    rw [beq_eq_false_iff_ne]; intro h
                                                    have ht := congrArg BitVec.toNat h
                                                    rw [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by pm_omega)] at ht; pm_omega
                                                  ir_branch hb48_br
                                                  · exfalso; simp [hkp_nz] at hb48_br
                                                  · ir_blk protoPksmNew_ir_49
                                                    have hkp_toNat : (BitVec.ofNat 64 kp.ciphertext.length).toNat = kp.ciphertext.length := by
                                                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)]
                                                    ir_sep_rw [show optKyberBufOwn m.Block kpClonePtr kyberOpt =
                                                        (ptsTo kpClonePtr .full kp.ciphertext ∗ m.Block kpClonePtr kp.ciphertext.length) by simp [optKyberBufOwn, hkp, hkl0]]
                                                    ir_sep_rw [show ptsToUninit (serPtr + BitVec.ofNat 64 bs7a.length) kp.ciphertext.length =
                                                        ptsToUninit (serPtr + BitVec.ofNat 64 bs7a.length) (BitVec.ofNat 64 kp.ciphertext.length).toNat by rw [hkp_toNat]]
                                                    ir_call (memcpyUninitSpec .full kp.ciphertext) with _mc8
                                                    swap; · exact ⟨by rw [hkp_toNat], by rw [hkp_toNat]; exact bv64_add_bound serPtr bs7a.length kp.ciphertext.length cap hserBd (by dsimp only [bs7a]; simp only [List.length_append] at hf8_len ⊢; pm_omega), by rw [hkp_toNat]; exact (hkpNz hkl0).2⟩
                                                    ir_pure_left _
                                                    ir_steps
                                                    rw [show BitVec.ofNat 64 bs7a.length + BitVec.ofNat 64 kp.ciphertext.length = BitVec.ofNat 64 (bs7a.length + kp.ciphertext.length) by simp [BitVec.ofNat_add]]
                                                    have hbs8_fin : bs7a ++ kp.ciphertext = versionByte ver :: pm.encode := by
                                                      rw [← hbs8_eq]; dsimp only [bs7a, bs8]; rw [hkp]; dsimp only [Option.map]; rw [hf8_eq]; simp [List.append_assoc]
                                                    have hlen_cap : bs7a.length + kp.ciphertext.length = cap := by
                                                      rw [← List.length_append, hbs8_fin]; simp [cap, wireLen]; pm_omega
                                                    ir_sep_rw [show (ptsTo serPtr .full bs7a ∗ ptsTo (serPtr + BitVec.ofNat 64 bs7a.length) .full kp.ciphertext) =
                                                        ptsTo serPtr .full (versionByte ver :: pm.encode) by
                                                      conv_rhs => rw [← hbs8_fin, ptsTo_append (by pm_omega)]]
                                                    rw [hlen_cap, Nat.sub_self, AtomSep.ptsToUninit_zero]
                                                    ir_alloca_reclaim (ab 0 + 4#64), 8
                                                    ir_alloca_reclaim (ab 0 + 20#64), 8
                                                    ir_alloca_reclaim (ab 0 + 36#64), 8
                                                    ir_alloca_reclaim (ab 0 + 60#64), 136
                                                    ir_alloca_reclaim (ab 0 + 204#64), 32
                                                    rw [← hcapS]
                                                    exact IRReaches.conseq (by simp only [optKyberBufOwn, hkp, hkl0, ↓reduceIte]; sep_cancel) hb50_fin
                              -- Finish B38 (+ B39 if sm.serialized.length ≠ 0) -> hb40_rest
                              ir_blk protoPksmNew_ir_38
                              by_cases hsm_0 : sm.serialized.length = 0
                              · have hsm_nil : sm.serialized = [] := List.eq_nil_of_length_eq_zero hsm_0
                                ir_branch hb38_br
                                · have hbs4_app0 : bs3a = bs4 := by dsimp only [bs3a, bs4]; rw [hf4_eq, hsm_nil]; simp [List.append_assoc]
                                  ir_sep_rw [show ptsToUninit (serPtr + BitVec.ofNat 64 bs3a.length) sm.serialized.length = emp by rw [hsm_0, AtomSep.ptsToUninit_zero],
                                      show ptsToUninit (serPtr + BitVec.ofNat 64 (bs3a.length + sm.serialized.length)) (cap - (bs3a.length + sm.serialized.length)) =
                                        ptsToUninit (serPtr + BitVec.ofNat 64 bs4.length) (cap - bs4.length) by rw [hsm_0, Nat.add_zero, hbs4_app0]]
                                  rw [hbs4_app0]
                                  ir_sep_apply (show (ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 cap) ∗
                                      ptsToU64 (ab 0 + 188#64 + 8#64) .full serPtr ∗
                                      ptsToU64 (ab 0 + 188#64 + 16#64) .full (BitVec.ofNat 64 bs4.length) ∗
                                      ptsTo serPtr .full bs4 ∗
                                      ptsToUninit (serPtr + BitVec.ofNat 64 bs4.length) (cap - bs4.length)) ⊢
                                      VecU8CapOwn (ab 0 + 188#64) serPtr cap bs4 by
                                    unfold VecU8CapOwn
                                    exact pure_sepConj_intro_left ⟨by pm_bv_omega, by rw [← hbs4_app0]; dsimp only [bs3a]; simp only [List.length_append] at hf4_len ⊢; pm_omega, by pm_omega, by pm_omega, hserNe, hserBd⟩ Entails.rfl)
                                  exact IRReaches.conseq (by sep_cancel) hb40_rest
                                · exfalso; simp [hsm_0] at hb38_br
                              · have hsm_nz : (BitVec.ofNat 64 sm.serialized.length == 0#64) = false := by
                                  rw [beq_eq_false_iff_ne]; intro h
                                  have ht := congrArg BitVec.toNat h
                                  rw [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by pm_omega)] at ht; pm_omega
                                ir_branch hb38_br
                                · exfalso; simp [hsm_nz] at hb38_br
                                · ir_blk protoPksmNew_ir_39
                                  have hsm_toNat : (BitVec.ofNat 64 sm.serialized.length).toNat = sm.serialized.length := by
                                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)]
                                  ir_sep_rw [show (if sm.serialized.length = 0 then emp else ptsTo smClonePtr .full sm.serialized ∗ m.Block smClonePtr sm.serialized.length) =
                                      (ptsTo smClonePtr .full sm.serialized ∗ m.Block smClonePtr sm.serialized.length) by simp [hsm_0]]
                                  ir_sep_rw [show ptsToUninit (serPtr + BitVec.ofNat 64 bs3a.length) sm.serialized.length =
                                      ptsToUninit (serPtr + BitVec.ofNat 64 bs3a.length) (BitVec.ofNat 64 sm.serialized.length).toNat by rw [hsm_toNat]]
                                  ir_call (memcpyUninitSpec .full sm.serialized) with _mc4
                                  swap; · exact ⟨by rw [hsm_toNat], by rw [hsm_toNat]; exact bv64_add_bound serPtr bs3a.length sm.serialized.length cap hserBd (by dsimp only [bs3a]; simp only [List.length_append] at hf4_len ⊢; pm_omega), by rw [hsm_toNat]; exact (hsmNz hsm_0).2⟩
                                  ir_pure_left _
                                  ir_steps
                                  rw [show BitVec.ofNat 64 bs3a.length + BitVec.ofNat 64 sm.serialized.length = BitVec.ofNat 64 (bs3a.length + sm.serialized.length) by simp [BitVec.ofNat_add]]
                                  ir_sep_apply (vecU8CapOwn_close_copy (ab 0 + 188#64) serPtr cap bs3a sm.serialized (by pm_bv_omega)
                                    (by dsimp only [bs3a]; simp only [List.length_append] at hf4_len ⊢; pm_omega) (by pm_omega) (by pm_omega) hserNe hserBd)
                                  have hbs4_app : bs3a ++ sm.serialized = bs4 := by dsimp only [bs3a, bs4]; rw [hf4_eq]; simp [List.append_assoc]
                                  rw [hbs4_app, show bs3a.length + sm.serialized.length = bs4.length by rw [← List.length_append, hbs4_app]]
                                  exact IRReaches.conseq (by simp [hsm_0]; sep_cancel) hb40_rest
            -- B23..B27: Field 1 (optional preKeyId, tag 0x08) -> hb28_rest
            ir_alloca_reclaim (ab 0 + 4#64), 4
            ir_alloca_reclaim (ab 0 + 40#64), 4
            ir_blk protoPksmNew_ir_23
            rw [pksm_zext32_trunc32]
            rcases Option.eq_none_or_eq_some opkId with hopkC | ⟨id, hopkC⟩
            · rw [hopkC] at hopk; dsimp only [opkMatches] at hopk
              have hbs1_eq0 : bs1 = bs0 := by dsimp only [bs1]; simp [hopkC, CryptoGames.LibsignalSessionApi.Prost.uint32Field]
              rw [hopk]
              ir_branch hb23_br
              · ir_blk protoPksmNew_ir_27
                rw [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = BitVec.ofNat 64 bs1.length by rw [hbs1_eq0]; rfl,
                    ← hbs1_eq0]
                exact IRReaches.conseq (by sep_cancel) hb28_rest
              · exfalso; revert hb23_br; decide
            · rw [hopkC] at hopk; dsimp only [opkMatches] at hopk; obtain ⟨htag1, hval1⟩ := hopk
              rw [htag1]
              have hf1_eq : CryptoGames.LibsignalSessionApi.Prost.uint32Field 1 (some id) =
                  [0x08#8] ++ encodeVarint (id.zeroExtend 64) := prostUint32Field_eq_spqr (prostKey_eq (by decide) rfl) id
              have hbs0_lt : bs0.length < cap := by
                have : bs1.length ≤ bs8.length := by dsimp only [bs8, bs7, bs6, bs5, bs4, bs3, bs2]; simp only [List.length_append]; pm_omega
                dsimp only [bs1, bs0] at this; rw [hopkC, hf1_eq] at this
                dsimp only [bs0]
                simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢; pm_omega
              ir_branch hb23_br
              · exfalso; revert hb23_br; decide
              · ir_sep_apply (vecU8CapOwn_open_push1 (ab 0 + 188#64) serPtr cap bs0 (by pm_omega))
                ir_pure_left _
                ir_blk protoPksmNew_ir_24
                ir_branch hb24_br
                · exfalso; simp [pksm_sub_ne_zero cap 1 (by pm_omega) hbs0_lt] at hb24_br
                · ir_blk protoPksmNew_ir_25
                  rw [show bs0.length = 1 from rfl]
                  ir_blk protoPksmNew_ir_26
                  rw [show BitVec.zeroExtend 64 1#32 + 1#64 = BitVec.ofNat 64 (bs0.length + 1) from rfl,
                      show (1 + 1 : Nat) = bs0.length + 1 from rfl]
                  ir_sep_rw [show ptsToU8 (serPtr + 1#64) .full 0x08#8 =
                      ptsTo (serPtr + BitVec.ofNat 64 bs0.length) .full [0x08#8] from rfl]
                  ir_sep_apply (vecU8CapOwn_close_push1 (ab 0 + 188#64) serPtr cap bs0 0x08#8 (by pm_bv_omega) (by pm_omega) (by pm_omega) hserNe hserBd)
                  have hbs1_le : (bs0 ++ [0x08#8]).length + (encodeVarint (id.zeroExtend 64)).length ≤ cap := by
                    have : bs1.length ≤ bs8.length := by dsimp only [bs8, bs7, bs6, bs5, bs4, bs3, bs2]; simp only [List.length_append]; pm_omega
                    dsimp only [bs1] at this; rw [hopkC, hf1_eq] at this; simp only [List.length_append] at this ⊢; pm_omega
                  ir_call (prostEncodeVarintCapSpec (id.zeroExtend 64) (ab 0 + 188#64) serPtr cap (bs0 ++ [0x08#8])) with _ev1
                  swap; · exact ⟨by dsimp only [opkVal32]; rw [trunc32_zext64, hval1], rfl, hbs1_le⟩
                  rw [show (bs0 ++ [0x08#8]) ++ encodeVarint (id.zeroExtend 64) = bs1 by
                    dsimp only [bs1]; rw [hopkC, hf1_eq]; simp [List.append_assoc]]
                  ir_sep_rw [show VecU8CapOwn (ab 0 + 188#64) serPtr cap bs1 =
                    (⌜(ab 0 + 188#64).toNat + 24 ≤ 2 ^ 64 ∧ bs1.length ≤ cap ∧ 0 < cap ∧ cap < 2 ^ 63 ∧ serPtr ≠ 0#64 ∧ serPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
                    ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ab 0 + 196#64) .full serPtr ∗
                    ptsToU64 (ab 0 + 204#64) .full (BitVec.ofNat 64 bs1.length) ∗
                    ptsTo serPtr .full bs1 ∗ ptsToUninit (serPtr + BitVec.ofNat 64 bs1.length) (cap - bs1.length)) by
                    unfold VecU8CapOwn; rw [show (ab 0 + 188#64) + 8#64 = ab 0 + 196#64 by pm_bv_omega, show (ab 0 + 188#64) + 16#64 = ab 0 + 204#64 by pm_bv_omega]]
                  ir_pure_left hvec1p
                  ir_steps
                  ir_sep_apply (show (ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ab 0 + 196#64) .full serPtr ∗
                      ptsToU64 (ab 0 + 204#64) .full (BitVec.ofNat 64 bs1.length) ∗ ptsTo serPtr .full bs1 ∗
                      ptsToUninit (serPtr + BitVec.ofNat 64 bs1.length) (cap - bs1.length)) ⊢ VecU8CapOwn (ab 0 + 188#64) serPtr cap bs1 by
                    unfold VecU8CapOwn; rw [show (ab 0 + 188#64) + 8#64 = ab 0 + 196#64 by pm_bv_omega, show (ab 0 + 188#64) + 16#64 = ab 0 + 204#64 by pm_bv_omega]
                    exact pure_sepConj_intro_left hvec1p Entails.rfl)
                  exact IRReaches.conseq (by sep_cancel) hb28_rest
      · exfalso; simp [hbit63] at hbit
  -- Stage 1: B10..B16 — serialize baseKey & ik, clone sm.serialized -> hb17_wire
  have hb10_ser : ∀ (kpClonePtr : BitVec 64) (kybCapWord : BitVec 64) (kybFlagWord kpIdWord : BitVec 32),
      (kyberOpt = none → kybCapWord = vecNoneNicheWord ∧ kybFlagWord = 0#32) →
      (∀ kp, kyberOpt = some kp → kybCapWord = BitVec.ofNat 64 kp.ciphertext.length ∧
        kybFlagWord = 1#32 ∧ kpIdWord = kp.preKeyId ∧
        (kp.ciphertext.length = 0 → kpClonePtr = 1#64) ∧
        (kp.ciphertext.length ≠ 0 → kpClonePtr ≠ 0#64 ∧ kpClonePtr.toNat + kp.ciphertext.length ≤ 2 ^ 64)) →
      IRReaches protoPksmNewIR (pksmNewCallees m) ab postGoal 10
        [.i64 baseKeyPtr, .i64 ikPtr, .i64 (ver32.zeroExtend 64), .i64 (spkId.zeroExtend 64),
         .i64 (opkVal32.zeroExtend 64), .i64 (regId.zeroExtend 64), .i64 kybCapWord]
        (ptsToUninit (ab 0) 8 ∗ ptsToU32 (ab 0 + 8#64) .full kpIdWord ∗
          ptsToU64 (ab 0 + 12#64) .full kpClonePtr ∗ ptsToUninit (ab 0 + 20#64) 8 ∗
          ptsToU64 (ab 0 + 28#64) .full sretPtr ∗
          ptsToU32 (ab 0 + 36#64) .full kybFlagWord ∗ ptsToU32 (ab 0 + 40#64) .full opkTag32 ∗
          ptsToU64 (ab 0 + 44#64) .full smPtr ∗ ptsToU64 (ab 0 + 52#64) .full kyberOptPtr ∗
          ptsToUninit (ab 0 + 60#64) 176 ∗ ptsToUninit sretPtr 248 ∗
          OptKyberPayloadOwn m.Block kyberOptPtr .full kyberOpt ∗
          PublicKeyAt baseKeyPtr dqBk baseKey ∗ IdentityKeyAt ikPtr dqIk ik ∗
          SignalMessageOwn m.Block smPtr .full sm innerAddrs ∗
          optKyberBufOwn m.Block kpClonePtr kyberOpt ∗
          m.Heap (physAvail - optKyberClonePhys kyberOpt) (slotsAvail - optKyberCloneSlots kyberOpt))
        (tailPost := tailGoal) := by
    intro kpClonePtr kybCapWord kybFlagWord kpIdWord hkp0 hkpSome
    -- Open SignalMessageOwn to access sm.serialized header at smPtr + 0x28..0x38
    ir_sep_rw [show SignalMessageOwn m.Block smPtr .full sm innerAddrs =
      (∃ₛ smPad : List (BitVec 8), ⌜smPtr.toNat + 120 ≤ 2 ^ 64 ∧ smPad.length = 7⌝ ∗
        RustVecU8Own m.Block smPtr .full sm.pqRatchet ∗
        RustBoxSliceOwn m.Block (smPtr + 0x18#64) .full sm.ciphertext ∗
        RustBoxSliceOwn m.Block (smPtr + 0x28#64) .full sm.serialized ∗
        PublicKeyAt (smPtr + 0x38#64) .full sm.senderRatchetKey ∗
        OptBoxSliceOwn m.Block (smPtr + 0x58#64) .full innerAddrs ∗
        ptsToU32 (smPtr + 0x68#64) .full sm.counter ∗ ptsToU32 (smPtr + 0x6c#64) .full sm.previousCounter ∗
        ptsToU8 (smPtr + 0x70#64) .full sm.messageVersion ∗ ptsTo (smPtr + 0x71#64) .full smPad) from rfl]
    ir_exists smPad; ir_pure_left ⟨hsm120, hsmPad⟩
    ir_sep_rw [show RustBoxSliceOwn m.Block (smPtr + 0x28#64) .full sm.serialized =
      (∃ₛ smBufPtr : BitVec 64,
        ⌜(smPtr + 0x28#64).toNat + 16 ≤ 2 ^ 64 ∧ sm.serialized.length < 2 ^ 63 ∧ smBufPtr ≠ 0#64 ∧ smBufPtr.toNat + sm.serialized.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 (smPtr + 0x28#64) .full smBufPtr ∗ ptsToU64 (smPtr + 0x28#64 + 8#64) .full (BitVec.ofNat 64 sm.serialized.length) ∗
        (if sm.serialized.length = 0 then emp else ptsTo smBufPtr .full sm.serialized ∗ m.Block smBufPtr sm.serialized.length)) by
        unfold RustBoxSliceOwn; simp only [↓reduceIte]]
    ir_exists smBufPtr; ir_pure_left ⟨hsmSerHdr, hsmSer63, hsmBufNe, hsmBufBd⟩
    ir_sep_rw [show ptsToU64 (smPtr + 0x28#64 + 8#64) .full (BitVec.ofNat 64 sm.serialized.length) =
        ptsToU64 (smPtr + 0x30#64) .full (BitVec.ofNat 64 sm.serialized.length) by rw [show (smPtr + 0x28#64) + 8#64 = smPtr + 0x30#64 by pm_bv_omega]]
    ir_blk protoPksmNew_ir_10
    ir_call (publicKeySerializeSpec m baseKeyPtr dqBk baseKey (physAvail - optKyberClonePhys kyberOpt) (slotsAvail - optKyberCloneSlots kyberOpt)) with bkSerPtr bkSerLen
    swap; · exact ⟨rfl, by dsimp only [pksmNewPhysCost] at hphys_cost; pm_omega, by dsimp only [pksmNewSlotsCost] at hslots_cost; pm_omega⟩
    ir_sep_rw [show BoxSliceRegsOwn m.Block bkSerPtr bkSerLen baseKey.serialize =
      (⌜baseKey.serialize.length < 2 ^ 63 ∧ bkSerPtr ≠ 0#64 ∧ bkSerPtr.toNat + baseKey.serialize.length ≤ 2 ^ 64 ∧
        bkSerLen = BitVec.ofNat 64 baseKey.serialize.length⌝ ∗
      (if baseKey.serialize.length = 0 then emp else ptsTo bkSerPtr .full baseKey.serialize ∗ m.Block bkSerPtr baseKey.serialize.length)) from rfl]
    ir_pure_left ⟨_, hbkNe, hbkBd, hbkLen⟩
    rw [pubKey_serialize_len baseKey] at hbkBd hbkLen ⊢; subst hbkLen; simp only [show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
    ir_steps
    ir_sep_rw [show IdentityKeyAt ikPtr dqIk ik = PublicKeyAt ikPtr dqIk ik.publicKey from rfl]
    ir_call (publicKeySerializeSpec m ikPtr dqIk ik.publicKey
      (physAvail - optKyberClonePhys kyberOpt - mallocPhysCost 33) (slotsAvail - optKyberCloneSlots kyberOpt - mallocSlotsCost 33)) with ikSerPtr ikSerLen
    swap; · exact ⟨rfl, by dsimp only [pksmNewPhysCost] at hphys_cost; pm_omega, by dsimp only [pksmNewSlotsCost] at hslots_cost; pm_omega⟩
    ir_sep_rw [show BoxSliceRegsOwn m.Block ikSerPtr ikSerLen ik.publicKey.serialize =
      (⌜ik.publicKey.serialize.length < 2 ^ 63 ∧ ikSerPtr ≠ 0#64 ∧ ikSerPtr.toNat + ik.publicKey.serialize.length ≤ 2 ^ 64 ∧
        ikSerLen = BitVec.ofNat 64 ik.publicKey.serialize.length⌝ ∗
      (if ik.publicKey.serialize.length = 0 then emp else ptsTo ikSerPtr .full ik.publicKey.serialize ∗ m.Block ikSerPtr ik.publicKey.serialize.length)) from rfl]
    ir_pure_left ⟨_, hikNe, hikBd, hikLen⟩
    rw [pubKey_serialize_len ik.publicKey] at hikBd hikLen ⊢; subst hikLen; simp only [show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
    ir_steps
    have hsm_bit63 : (BitVec.ofNat 64 sm.serialized.length)[63] = false := ofNat64_bit63_false (by pm_omega)
    ir_branch hsm63
    · ir_blk protoPksmNew_ir_13
      rw [trunc32_zext64, trunc32_zext64]
      have hrepack_sm :
          (RustVecU8Own m.Block smPtr .full sm.pqRatchet ∗
           RustBoxSliceOwn m.Block (smPtr + 0x18#64) .full sm.ciphertext ∗
           ptsToU64 (smPtr + 0x28#64) .full smBufPtr ∗
           ptsToU64 (smPtr + 0x30#64) .full (BitVec.ofNat 64 sm.serialized.length) ∗
           (if sm.serialized.length = 0 then emp else ptsTo smBufPtr .full sm.serialized ∗ m.Block smBufPtr sm.serialized.length) ∗
           PublicKeyAt (smPtr + 0x38#64) .full sm.senderRatchetKey ∗
           OptBoxSliceOwn m.Block (smPtr + 0x58#64) .full innerAddrs ∗
           ptsToU32 (smPtr + 0x68#64) .full sm.counter ∗ ptsToU32 (smPtr + 0x6c#64) .full sm.previousCounter ∗
           ptsToU8 (smPtr + 0x70#64) .full sm.messageVersion ∗ ptsTo (smPtr + 0x71#64) .full smPad) ⊢
          SignalMessageOwn m.Block smPtr .full sm innerAddrs := by
        unfold SignalMessageOwn RustBoxSliceOwn
        refine Entails.trans ?_ (sepExists_intro _ smPad)
        refine pure_sepConj_intro_left ⟨hsm120, hsmPad⟩ ?_
        have hbox : (ptsToU64 (smPtr + 0x28#64) .full smBufPtr ∗ ptsToU64 (smPtr + 0x30#64) .full (BitVec.ofNat 64 sm.serialized.length) ∗
            (if sm.serialized.length = 0 then emp else ptsTo smBufPtr .full sm.serialized ∗ m.Block smBufPtr sm.serialized.length)) ⊢
            (∃ₛ b : BitVec 64, ⌜(smPtr + 0x28#64).toNat + 16 ≤ 2 ^ 64 ∧ sm.serialized.length < 2 ^ 63 ∧ b ≠ 0#64 ∧ b.toNat + sm.serialized.length ≤ 2 ^ 64⌝ ∗
              ptsToU64 (smPtr + 0x28#64) .full b ∗ ptsToU64 (smPtr + 0x28#64 + 8#64) .full (BitVec.ofNat 64 sm.serialized.length) ∗
              (if sm.serialized.length = 0 then emp else ptsTo b .full sm.serialized ∗ (if (Dfrac.full : Dfrac) = .full then m.Block b sm.serialized.length else emp))) := by
          refine Entails.trans ?_ (sepExists_intro _ smBufPtr)
          rw [show (smPtr + 0x28#64) + 8#64 = smPtr + 0x30#64 by pm_bv_omega]
          simp only [↓reduceIte]
          exact pure_sepConj_intro_left ⟨hsmSerHdr, hsmSer63, hsmBufNe, hsmBufBd⟩ Entails.rfl
        sep_rw [hbox]; sep_perm
      by_cases hsm_0 : sm.serialized.length = 0
      · ir_branch hsm_br
        · ir_sep_rw [u32_pair_of_pack (ab 0) ver32 spkId]
          ir_blk protoPksmNew_ir_16
          ir_sep_apply hrepack_sm
          ir_sep_rw [show PublicKeyAt ikPtr dqIk ik.publicKey = IdentityKeyAt ikPtr dqIk ik from rfl]
          have hcost0 : vecU8ClonePhysCost sm.serialized = 0 ∧ vecU8CloneSlotsCost sm.serialized = 0 := by
            simp [vecU8ClonePhysCost, vecU8CloneSlotsCost, hsm_0]
          exact IRReaches.conseq (by simp only [hsm_0, hcost0.1, hcost0.2, Nat.sub_zero, ↓reduceIte]; sep_cancel)
            (hb17_wire bkSerPtr ikSerPtr (BitVec.zeroExtend 64 1#32) kpClonePtr kybCapWord kybFlagWord kpIdWord
              hbkNe hbkBd hikNe hikBd (fun _ => rfl) (fun h => absurd hsm_0 h) hkp0 hkpSome)
        · exfalso; simp [hsm_0] at hsm_br
      · have hsm_nz : (BitVec.ofNat 64 sm.serialized.length == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro h
          have ht := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by pm_omega)] at ht; pm_omega
        ir_branch hsm_br
        · exfalso; simp [hsm_nz] at hsm_br
        · ir_sep_rw [u32_pair_of_pack (ab 0) ver32 spkId]
          ir_blk protoPksmNew_ir_14
          ir_call rustNoAllocShimSpec
          ir_steps
          have hsm_toNat : (BitVec.ofNat 64 sm.serialized.length).toNat = sm.serialized.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)]
          have hcostNz : vecU8ClonePhysCost sm.serialized = mallocPhysCost sm.serialized.length ∧
              vecU8CloneSlotsCost sm.serialized = mallocSlotsCost sm.serialized.length := by
            simp [vecU8ClonePhysCost, vecU8CloneSlotsCost, hsm_0]
          ir_call (rdlAllocSpec m.Heap m.Block
            (physAvail - optKyberClonePhys kyberOpt - mallocPhysCost 33 - mallocPhysCost 33)
            (slotsAvail - optKyberCloneSlots kyberOpt - mallocSlotsCost 33 - mallocSlotsCost 33)
            m.mallocStackNeed) with smClonePtr
          swap; · exact ⟨by rw [hsm_toNat]; pm_omega, by rw [hsm_toNat]; exact hsm_max,
            by decide, by rw [hsm_toNat]; change 1 ≤ sm.serialized.length; pm_omega,
            by rw [hsm_toNat]; dsimp only [pksmNewPhysCost] at hphys_cost; rw [hcostNz.1] at hphys_cost; pm_omega,
            by rw [hsm_toNat]; dsimp only [pksmNewSlotsCost] at hslots_cost; rw [hcostNz.2] at hslots_cost; pm_omega⟩
          simp only [hsm_toNat]
          ir_pure_left ⟨hsmClNe, _, _, hsmClBd⟩
          ir_steps; ir_branch hoom_sm
          · exfalso; simp [hsmClNe] at hoom_sm
          · ir_blk protoPksmNew_ir_15
            ir_sep_rw [show (if sm.serialized.length = 0 then emp else ptsTo smBufPtr .full sm.serialized ∗ m.Block smBufPtr sm.serialized.length) =
                (ptsTo smBufPtr .full sm.serialized ∗ m.Block smBufPtr sm.serialized.length) by simp [hsm_0]]
            ir_sep_rw [show ptsToUninit smClonePtr sm.serialized.length =
                ptsToUninit smClonePtr (BitVec.ofNat 64 sm.serialized.length).toNat by rw [hsm_toNat]]
            ir_call (memcpyUninitSpec .full sm.serialized) with _mcSm
            ir_pure_left _
            ir_steps
            simp only [trunc32_zext64]
            ir_sep_rw [show (ptsTo smBufPtr .full sm.serialized ∗ m.Block smBufPtr sm.serialized.length) =
                (if sm.serialized.length = 0 then emp else ptsTo smBufPtr .full sm.serialized ∗ m.Block smBufPtr sm.serialized.length) by simp [hsm_0]]
            ir_sep_apply hrepack_sm
            ir_sep_rw [show PublicKeyAt ikPtr dqIk ik.publicKey = IdentityKeyAt ikPtr dqIk ik from rfl]
            exact IRReaches.conseq (by simp only [hsm_0, hcostNz.1, hcostNz.2, ↓reduceIte]; sep_cancel)
              (hb17_wire bkSerPtr ikSerPtr smClonePtr kpClonePtr kybCapWord kybFlagWord kpIdWord
                hbkNe hbkBd hikNe hikBd (fun h => absurd h hsm_0) (fun _ => ⟨hsmClNe, hsmClBd⟩) hkp0 hkpSome)
    · exfalso; simp [hsm_bit63] at hsm63
  -- Stage 0: B0..B9 — inspect kyberOptPtr, clone kyberOpt.ciphertext if some -> hb10_ser
  ir_alloca_split (ab 0), [8, 4, 8, 8, 8, 4, 4, 8, 8, 176]
  rcases Option.eq_none_or_eq_some kyberOpt with hkp | ⟨kp, hkp⟩
  · ir_sep_rw [show OptKyberPayloadOwn m.Block kyberOptPtr .full kyberOpt =
      (∃ₛ t16 : List (BitVec 8), ⌜kyberOptPtr.toNat + 24 ≤ 2 ^ 64 ∧ t16.length = 16⌝ ∗
        ptsToU64 kyberOptPtr .full 0#64 ∗ ptsTo (kyberOptPtr + 8#64) .full t16) by rw [hkp]; rfl]
    ir_exists t16; ir_pure_left ⟨hk24, ht16⟩
    ir_blk protoPksmNew_ir_0
    rw [hw1, hw4]
    ir_branch hb0_kp
    · ir_materialize_uninit (ab 0 + 8#64), padKpId, hpadKpId
      ir_materialize_uninit (ab 0 + 12#64), padKpPtr, hpadKpPtr
      ir_sep_rw [show ptsTo (ab 0 + 8#64) .full padKpId = ptsToU32 (ab 0 + 8#64) .full (word32OfBytesLE padKpId 0) by
        unfold ptsToU32; rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by pm_omega), List.drop_zero, List.take_of_length_le (by pm_omega)]]
      ir_sep_rw [show ptsTo (ab 0 + 12#64) .full padKpPtr = ptsToU64 (ab 0 + 12#64) .full (word64OfBytesLE padKpPtr 0) by
        unfold ptsToU64; rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by pm_omega), List.drop_zero, List.take_of_length_le (by pm_omega)]]
      ir_blk protoPksmNew_ir_4
      have hrepack_kp : (ptsToU64 kyberOptPtr .full 0#64 ∗ ptsTo (kyberOptPtr + 8#64) .full t16) ⊢
          OptKyberPayloadOwn m.Block kyberOptPtr .full kyberOpt := by
        rw [hkp]; unfold OptKyberPayloadOwn
        refine Entails.trans ?_ (sepExists_intro _ t16)
        exact pure_sepConj_intro_left ⟨hk24, ht16⟩ Entails.rfl
      ir_sep_apply hrepack_kp
      exact IRReaches.conseq (by rw [hkp]; simp only [optKyberBufOwn, optKyberClonePhys, optKyberCloneSlots, Nat.sub_zero]; sep_cancel)
        (hb10_ser (word64OfBytesLE padKpPtr 0) vecNoneNicheWord 0#32 (word32OfBytesLE padKpId 0)
          (fun _ => ⟨rfl, rfl⟩) (fun _ hs => by rw [hkp] at hs; cases hs))
    · exfalso; revert hb0_kp; decide
  · ir_sep_rw [show OptKyberPayloadOwn m.Block kyberOptPtr .full kyberOpt =
      (∃ₛ pad4 : List (BitVec 8), ⌜kyberOptPtr.toNat + 24 ≤ 2 ^ 64 ∧ pad4.length = 4⌝ ∗
        RustBoxSliceOwn m.Block kyberOptPtr .full kp.ciphertext ∗
        ptsToU32 (kyberOptPtr + 16#64) .full kp.preKeyId ∗ ptsTo (kyberOptPtr + 20#64) .full pad4) by rw [hkp]; rfl]
    ir_exists pad4; ir_pure_left ⟨hk24, hpad4⟩
    ir_sep_rw [show RustBoxSliceOwn m.Block kyberOptPtr .full kp.ciphertext =
      (∃ₛ kpBufPtr : BitVec 64,
        ⌜kyberOptPtr.toNat + 16 ≤ 2 ^ 64 ∧ kp.ciphertext.length < 2 ^ 63 ∧ kpBufPtr ≠ 0#64 ∧ kpBufPtr.toNat + kp.ciphertext.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 kyberOptPtr .full kpBufPtr ∗ ptsToU64 (kyberOptPtr + 8#64) .full (BitVec.ofNat 64 kp.ciphertext.length) ∗
        (if kp.ciphertext.length = 0 then emp else ptsTo kpBufPtr .full kp.ciphertext ∗ m.Block kpBufPtr kp.ciphertext.length)) by
        unfold RustBoxSliceOwn; simp only [↓reduceIte]]
    ir_exists kpBufPtr; ir_pure_left ⟨hk16, hkp63, hkpBufNe, hkpBufBd⟩
    ir_blk protoPksmNew_ir_0
    rw [hw1, hw4]
    ir_branch hb0_kp
    · exfalso; simp [beq_iff_eq] at hb0_kp; exact hkpBufNe hb0_kp
    · ir_blk protoPksmNew_ir_1
      have hkp_bit63 : (BitVec.ofNat 64 kp.ciphertext.length)[63] = false := ofNat64_bit63_false (by pm_omega)
      ir_branch hb1_63
      · ir_blk protoPksmNew_ir_5
        have hrepack_kp : (ptsToU64 kyberOptPtr .full kpBufPtr ∗ ptsToU64 (kyberOptPtr + 8#64) .full (BitVec.ofNat 64 kp.ciphertext.length) ∗
            (if kp.ciphertext.length = 0 then emp else ptsTo kpBufPtr .full kp.ciphertext ∗ m.Block kpBufPtr kp.ciphertext.length) ∗
            ptsToU32 (kyberOptPtr + 16#64) .full kp.preKeyId ∗ ptsTo (kyberOptPtr + 20#64) .full pad4) ⊢
            OptKyberPayloadOwn m.Block kyberOptPtr .full kyberOpt := by
          rw [hkp]; unfold OptKyberPayloadOwn RustBoxSliceOwn
          refine Entails.trans ?_ (sepExists_intro _ pad4)
          refine pure_sepConj_intro_left ⟨hk24, hpad4⟩ ?_
          have hbox : (ptsToU64 kyberOptPtr .full kpBufPtr ∗ ptsToU64 (kyberOptPtr + 8#64) .full (BitVec.ofNat 64 kp.ciphertext.length) ∗
              (if kp.ciphertext.length = 0 then emp else ptsTo kpBufPtr .full kp.ciphertext ∗ m.Block kpBufPtr kp.ciphertext.length)) ⊢
              (∃ₛ b : BitVec 64, ⌜kyberOptPtr.toNat + 16 ≤ 2 ^ 64 ∧ kp.ciphertext.length < 2 ^ 63 ∧ b ≠ 0#64 ∧ b.toNat + kp.ciphertext.length ≤ 2 ^ 64⌝ ∗
                ptsToU64 kyberOptPtr .full b ∗ ptsToU64 (kyberOptPtr + 8#64) .full (BitVec.ofNat 64 kp.ciphertext.length) ∗
                (if kp.ciphertext.length = 0 then emp else ptsTo b .full kp.ciphertext ∗ (if (Dfrac.full : Dfrac) = .full then m.Block b kp.ciphertext.length else emp))) := by
            refine Entails.trans ?_ (sepExists_intro _ kpBufPtr)
            simp only [↓reduceIte]
            exact pure_sepConj_intro_left ⟨hk16, hkp63, hkpBufNe, hkpBufBd⟩ Entails.rfl
          sep_rw [hbox]; sep_perm
        by_cases hkl0 : kp.ciphertext.length = 0
        · ir_branch hb5_kp
          · ir_blk protoPksmNew_ir_8
            ir_blk protoPksmNew_ir_9
            ir_sep_apply hrepack_kp
            have hc0 : optKyberClonePhys (some kp) = 0 ∧ optKyberCloneSlots (some kp) = 0 := by
              simp [optKyberClonePhys, optKyberCloneSlots, vecU8ClonePhysCost, vecU8CloneSlotsCost, hkl0]
            exact IRReaches.conseq (by rw [hkp]; simp only [optKyberBufOwn, hkl0, hc0.1, hc0.2, Nat.sub_zero, ↓reduceIte]; sep_cancel)
              (hb10_ser 1#64 (BitVec.ofNat 64 kp.ciphertext.length) 1#32 kp.preKeyId
                (fun hn => by rw [hkp] at hn; cases hn)
                (fun kp2 hs => by rw [hkp] at hs; cases hs; exact ⟨rfl, rfl, rfl, fun _ => rfl, fun h => absurd hkl0 h⟩))
          · exfalso; simp [hkl0] at hb5_kp
        · have hkp_nz : (BitVec.ofNat 64 kp.ciphertext.length == 0#64) = false := by
            rw [beq_eq_false_iff_ne]; intro h
            have ht := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by pm_omega)] at ht; pm_omega
          ir_branch hb5_kp
          · exfalso; simp [hkp_nz] at hb5_kp
          · ir_blk protoPksmNew_ir_6
            ir_call rustNoAllocShimSpec
            ir_steps
            have hkp_toNat : (BitVec.ofNat 64 kp.ciphertext.length).toNat = kp.ciphertext.length := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)]
            have hcNz : optKyberClonePhys (some kp) = mallocPhysCost kp.ciphertext.length ∧
                optKyberCloneSlots (some kp) = mallocSlotsCost kp.ciphertext.length := by
              simp [optKyberClonePhys, optKyberCloneSlots, vecU8ClonePhysCost, vecU8CloneSlotsCost, hkl0]
            ir_call (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed) with kpClonePtr
            swap; · exact ⟨by rw [hkp_toNat]; pm_omega, by rw [hkp_toNat]; dsimp only [optKyberLen] at hkp_max; rw [hkp] at hkp_max; exact hkp_max,
              by decide, by rw [hkp_toNat]; change 1 ≤ kp.ciphertext.length; pm_omega,
              by rw [hkp_toNat]; dsimp only [pksmNewPhysCost] at hphys_cost; rw [hkp, hcNz.1] at hphys_cost; pm_omega,
              by rw [hkp_toNat]; dsimp only [pksmNewSlotsCost] at hslots_cost; rw [hkp, hcNz.2] at hslots_cost; pm_omega⟩
            simp only [hkp_toNat]
            ir_pure_left ⟨hkpClNe, _, _, hkpClBd⟩
            ir_steps; ir_branch hoom_kp
            · exfalso; simp [hkpClNe] at hoom_kp
            · ir_blk protoPksmNew_ir_7
              ir_sep_rw [show (if kp.ciphertext.length = 0 then emp else ptsTo kpBufPtr .full kp.ciphertext ∗ m.Block kpBufPtr kp.ciphertext.length) =
                  (ptsTo kpBufPtr .full kp.ciphertext ∗ m.Block kpBufPtr kp.ciphertext.length) by simp [hkl0]]
              ir_sep_rw [show ptsToUninit kpClonePtr kp.ciphertext.length =
                  ptsToUninit kpClonePtr (BitVec.ofNat 64 kp.ciphertext.length).toNat by rw [hkp_toNat]]
              ir_call (memcpyUninitSpec .full kp.ciphertext) with _mcKp
              ir_pure_left _
              ir_steps
              ir_blk protoPksmNew_ir_9
              simp only [trunc32_zext64]
              ir_sep_rw [show (ptsTo kpBufPtr .full kp.ciphertext ∗ m.Block kpBufPtr kp.ciphertext.length) =
                  (if kp.ciphertext.length = 0 then emp else ptsTo kpBufPtr .full kp.ciphertext ∗ m.Block kpBufPtr kp.ciphertext.length) by simp [hkl0]]
              ir_sep_apply hrepack_kp
              ir_alloca_reclaim (ab 0 + 20#64), 8
              exact IRReaches.conseq (by rw [hkp]; simp only [optKyberBufOwn, hkl0, hcNz.1, hcNz.2, ↓reduceIte]; sep_cancel)
                (hb10_ser kpClonePtr (BitVec.ofNat 64 kp.ciphertext.length) 1#32 kp.preKeyId
                  (fun hn => by rw [hkp] at hn; cases hn)
                  (fun kp2 hs => by rw [hkp] at hs; cases hs; exact ⟨rfl, rfl, rfl, fun h => absurd h hkl0, fun _ => ⟨hkpClNe, hkpClBd⟩⟩))
      · exfalso; simp [hkp_bit63] at hb1_63

/-- Symbol-addressed `AbiCallOk` for `P033` `PreKeySignalMessage::new` at `pl.symAddr pksmNewSym`
(via `hpl.sym_20`), discharging `CodecsPksm1.pksmNewSpec`. -/
theorem pksm_new_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr : BitVec 64) (dqBk dqIk : Dfrac) (ver : BitVec 8)
    (regId : BitVec 32) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (kyberOpt : Option KyberPayload) (baseKey : PublicKey) (ik : IdentityKey) (sm : SignalMessage)
    (innerAddrs : Option (List (BitVec 8))) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hbnd : PksmNewBounded kyberOpt sm)
    (hphys_cost : pksmNewPhysCost regId opkId spkId kyberOpt baseKey ik sm ≤ physNeed)
    (hslots_cost : pksmNewSlotsCost regId opkId spkId kyberOpt baseKey ik sm ≤ slotsNeed)
    (hstk : pksmNewStackNeed m ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr pksmNewSym) ctx
      (pksmNewSpec m.Heap m.Block pksmBuild sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk
        ver regId opkId spkId kyberOpt baseKey ik sm innerAddrs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr pksmNewSym = pl.atomAddr pksmNewAtom.id from hpl.sym_20]
  exact pksm_new_atom_ok m prost sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk ver regId opkId spkId
    kyberOpt baseKey ik sm innerAddrs physAvail slotsAvail physNeed slotsNeed stackNeed hpl rt hcore hcodecs hrt hm hbnd hphys_cost hslots_cost hstk

/-- Uniform-budget corollary for `PreKeySignalMessage::new` at `pl.symAddr pksmNewSym` taking
`pksmNewPhysNeed kyberOpt sm ≤ physNeed` and `pksmNewSlotsNeed ≤ slotsNeed`. -/
theorem pksm_new_sym_need_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr : BitVec 64) (dqBk dqIk : Dfrac) (ver : BitVec 8)
    (regId : BitVec 32) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (kyberOpt : Option KyberPayload) (baseKey : PublicKey) (ik : IdentityKey) (sm : SignalMessage)
    (innerAddrs : Option (List (BitVec 8))) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hbnd : PksmNewBounded kyberOpt sm) (hphys_need : pksmNewPhysNeed kyberOpt sm ≤ physNeed)
    (hslots_need : pksmNewSlotsNeed ≤ slotsNeed) (hstk : pksmNewStackNeed m ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr pksmNewSym) ctx
      (pksmNewSpec m.Heap m.Block pksmBuild sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk
        ver regId opkId spkId kyberOpt baseKey ik sm innerAddrs physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  pksm_new_sym_ok m prost sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk ver regId opkId spkId
    kyberOpt baseKey ik sm innerAddrs physAvail slotsAvail physNeed slotsNeed stackNeed hpl rt hcore hcodecs hrt hm hbnd
    (Nat.le_trans (pksmNewPhysCost_le_need regId opkId spkId kyberOpt baseKey ik sm hbnd) hphys_need)
    (Nat.le_trans (pksmNewSlotsCost_le_need regId opkId spkId kyberOpt baseKey ik sm) hslots_need) hstk

end LibsignalBinary.Proofs.Protocol.CodecsPksm5
