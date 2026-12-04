/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.VDec.SubtleCtEqCurveDecomp
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges

/-!
# `libsignal-core::curve` Leaf Verification (`LibsignalBinary.Proofs.Protocol.CoreCurve`)
Proves `0-sorry` layout-generic `AbiCallOk` contracts for the 9 Curve25519 leaf atoms in
`ProtocolCoreCtx` (`LibsignalBinary`).
-/
set_option autoImplicit false
set_option linter.unusedTactic false
public section
namespace LibsignalBinary.Proofs.Protocol.CoreCurve
open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon ( SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches CalleeSavedPreserved StackBelow regsOwn emp ptsTo ptsToU8 ptsToU64 ptsToUninit CodeAtomLoaded RODataAtomLoaded sepExists sepExists_intro sepExists_elim sepExists_mono sepConj_mono sepConj_mono_left sepConj_mono_right pure_sepConj_elim_left pure_sepConj_intro_left ptsTo_append ptsToUninit_add ptsTo_uninit_of_full pers_dup )
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd ( rustAllocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30 )
open CryptoGames.RFC7748 (x25519 x25519Ref)
open CryptoGames.LibsignalSession ( ShaCompress PublicKey PrivateKey KeyPair SignalProtocolError djbType )
open LibsignalBinary.Generated.Protocol ( cst32Atom rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsam87zzszM7h_14libsignal_coreAtom rNvXs6_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKeyNtNtCs2kXltWtc1W_4core3cmp9PartialEq2eqAtom rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey11deserializeAtom rNvXs4_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreementAtom rNvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB5_7KeyPair23from_public_and_privateAtom rNvXs5_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve7KeyPairNtB5_12KeyPairSerde23from_public_and_privateAtom )
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement ( ProtocolPlacementCore ProtocolCoreCtx ProtocolMergedRoCtx maxLogLevelFilterSym subtleBlackBoxDalekSym x25519DiffieHellmanSym x25519SharedSecretDropSym x25519StaticSecretDropSym )
open LibsignalBinary.Proofs.Protocol.DefsLayout ( speTagBaseWord isSpeCopyTag RustBoxSliceOwn RustVecU8Own PublicKeyAt PrivateKeyAt KeyPairAt SpeRuntimeVal SpeMatchesModel SignalProtocolErrorValOwn SignalProtocolErrorOwn )
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto ( EdPointRep ProtocolExtCrypto x25519DhCallSpec_frameX16 x25519DhCallSpec_frameX30 x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30 )
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges (x25519_clampScalarBytes)
abbrev ctEqAtom := rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsam87zzszM7h_14libsignal_coreAtom
@[expose] def publicKeyEqSym : String := "_RNvXs6_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKeyNtNtCs2kXltWtc1W_4core3cmp9PartialEq2eq"
@[expose] def publicKeyDeserializeSym : String := "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey11deserialize"
@[expose] def publicKeyTryFromSym : String := "_RNvXs4_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_from"
@[expose] def publicKeySerializeSym : String := "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize"
@[expose] def privateKeySerializeSym : String := "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serialize"
@[expose] def privateKeyCalculateAgreementSym : String := "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
@[expose] def curveKeyPairFromPubPrivSym : String := "_RNvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB5_7KeyPair23from_public_and_private"
@[expose] def curveKeyPairSerdeFromPubPrivSym : String := "_RNvXs5_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve7KeyPairNtB5_12KeyPairSerde23from_public_and_private"
/-- AAPCS64 contract for `subtle::black_box::<u8>(x: u8) -> u8`. -/
@[expose] def subtleBlackBoxU8Spec : AbiSpec := { stackNeed := (16), pre := (fun _ => emp), post := (fun rb rb' => ⌜rb'.x0 = (rb.x0.truncate 8).zeroExtend 64⌝) }
theorem subtleBlackBoxU8Spec_frameX16 : subtleBlackBoxU8Spec.FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem subtleBlackBoxU8Spec_frameX30 : subtleBlackBoxU8Spec.FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
/-- 32-byte slice constant-time equality `<[u8] as subtle::ConstantTimeEq>::ct_eq` (`x0 = ptrA`,
`x1 = ptrB`). -/
@[expose] def ctEq32Spec (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (bsA bsB : List (BitVec 8)) : AbiSpec where
  stackNeed := 64
  pre := fun rb => ⌜rb.x0 = ptrA ∧ rb.x1 = ptrB ∧ bsA.length = 32 ∧ bsB.length = 32 ∧ ptrA.toNat + 32 ≤ 2 ^ 64 ∧ ptrB.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB
  post := fun _ rb' => ⌜rb'.x0 = if bsA == bsB then 1#64 else 0#64⌝ ∗
    ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB
theorem ctEq32Spec_frameX16 (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (bsA bsB : List (BitVec 8)) : (ctEq32Spec ptrA ptrB dqA dqB bsA bsB).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem ctEq32Spec_frameX30 (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (bsA bsB : List (BitVec 8)) : (ctEq32Spec ptrA ptrB dqA dqB bsA bsB).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
attribute [local simp] subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30 ctEq32Spec_frameX16 ctEq32Spec_frameX30 rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30 x25519DhCallSpec_frameX16 x25519DhCallSpec_frameX30 x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
private theorem list_len32_expand {bs : List (BitVec 8)} (h : bs.length = 32) : ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31, bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] :=
  LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq.list_len32_expand h

private abbrev cryptoCtEqAtom := LibsignalBinary.Generated.Crypto.rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
private def ctEqCallees (pl : LinkPlacement) : VDec.IR.CalleeEnv :=
  VDec.Lift.calleeEnvOfList pl GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveMachCFG.symSigs
    [fun s => s = VDec.Lift.abiCallSpec 1 1 subtleBlackBoxU8Spec]
private theorem ir_csinc_ne_bb (a b : BitVec 8) :
    ((if Arm64.ConditionHolds .NE (Carbon.subPState (a.zeroExtend 32) (b.zeroExtend 32)) then
        0#32 else 0#32 + 1#32).zeroExtend 64 |>.truncate 8 |>.zeroExtend 64) = if a == b then 1#64 else 0#64 := by
  simp only [Arm64.ConditionHolds, Carbon.subPState_z]
  by_cases h : a = b
  · subst h; simp
  · have hne : (a.zeroExtend 32 : BitVec 32) ≠ b.zeroExtend 32 := fun heq => h (by simpa using congrArg (BitVec.truncate 8) heq)
    simp [h, hne]
private theorem ir_and32_ite32 (c1 c2 : Bool) : ((if c1 then (1#32 : BitVec 32) else 0#32) &&& (if c2 then (1#32 : BitVec 32) else 0#32)) = if (c1 && c2) then 1#32 else 0#32 := by cases c1 <;> cases c2 <;> rfl
private theorem ir_and32_ite64 (c1 c2 : Bool) : ((if c1 then (1#64 : BitVec 64) else 0#64).truncate 32 &&& (if c2 then (1#64 : BitVec 64) else 0#64).truncate 32) = if (c1 && c2) then 1#32 else 0#32 := by cases c1 <;> cases c2 <;> rfl
private theorem ir_trunc32_zext64_ite (c : Bool) : ((if c then (1#32 : BitVec 32) else 0#32).zeroExtend 64).truncate 32 = if c then 1#32 else 0#32 := by cases c <;> rfl
private theorem ir_trunc32_ite64 (c : Bool) : (if c then (1#64 : BitVec 64) else 0#64).truncate 32 = if c then 1#32 else 0#32 := by cases c <;> rfl
private theorem ir_and32_imm1_bb (c : Bool) : ((((if c then (1#32 : BitVec 32) else 0#32) &&& 1#32).zeroExtend 64).truncate 8).zeroExtend 64 = if c then 1#64 else 0#64 := by cases c <;> rfl
private theorem list_beq_cons (a b : BitVec 8) (xs ys : List (BitVec 8)) : ((a :: xs) == (b :: ys)) = ((a == b) && (xs == ys)) := rfl
private theorem list_beq_nil : (([] : List (BitVec 8)) == []) = true := rfl
private theorem ptsTo_singleton_eq_u8 (p : BitVec 64) (dq : Dfrac) (b : BitVec 8) : ptsTo p dq [b] = Carbon.ptsToU8 p dq b := rfl
set_option maxHeartbeats 800000 in
private theorem ct_eq_ir_ok (pl : LinkPlacement) (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (bsA bsB : List (BitVec 8)) :
    VDec.IR.IRFnOk GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveIR
      (ctEqCallees pl) (VDec.Lift.abiCallSpec 2 1 (ctEq32Spec ptrA ptrB dqA dqB bsA bsB)) := by
  intro allocaBase args
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
  · exact VDec.IR.IRReaches.pure_left False.elim
  · cases v0 <;> exact VDec.IR.IRReaches.pure_left False.elim
  · cases v0 with
    | i32 _ | v128 _ | flags _ => exact VDec.IR.IRReaches.pure_left False.elim
    | i64 x0 => cases v1 with
      | i32 _ | v128 _ | flags _ => exact VDec.IR.IRReaches.pure_left False.elim
      | i64 x1 =>
        dsimp only [GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveIR, VDec.IR.allocasUninit, VDec.Lift.abiCallSpec]
        rw [VDec.Lift.abiCallPre_2, Carbon.sepConj_emp]; dsimp only [ctEq32Spec]
        apply VDec.IR.IRReaches.pure_left; rintro ⟨hx0, hx1, hlenA, hlenB, _, _⟩; subst x0 x1
        rcases list_len32_expand hlenA with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, rfl⟩
        rcases list_len32_expand hlenB with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩
        rw [LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq.ptsTo_bytes32_eq ptrA dqA, LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq.ptsTo_bytes32_eq ptrB dqB]
        simp only [LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq.ptsToBytes32, ptsTo_singleton_eq_u8]
        ir_enter
        repeat (
          ir_steps
          apply VDec.IR.wpOps_call1 (spec := VDec.Lift.abiCallSpec 1 1 subtleBlackBoxU8Spec) rfl
            (by dsimp only [VDec.IR.envGetList, VDec.IR.envGet, VDec.Lift.abiCallSpec, VDec.Lift.abiCallPre,
                  subtleBlackBoxU8Spec]
                exact Carbon.Entails.of_eq (Carbon.emp_sepConj _).symm)
          intro _
          dsimp only [VDec.IR.envGetList, VDec.IR.envGet, VDec.Lift.abiCallSpec, VDec.Lift.abiCallPost,
            subtleBlackBoxU8Spec]
          rw [VDec.Lift.regsOfArgs_1]
          apply VDec.IR.wpOps.pure_left; intro _)
        ir_steps
        ir_enter
        repeat (
          ir_steps
          apply VDec.IR.wpOps_call1 (spec := VDec.Lift.abiCallSpec 1 1 subtleBlackBoxU8Spec) rfl
            (by dsimp only [VDec.IR.envGetList, VDec.IR.envGet, VDec.Lift.abiCallSpec, VDec.Lift.abiCallPre,
                  subtleBlackBoxU8Spec]
                exact Carbon.Entails.of_eq (Carbon.emp_sepConj _).symm)
          intro _
          dsimp only [VDec.IR.envGetList, VDec.IR.envGet, VDec.Lift.abiCallSpec, VDec.Lift.abiCallPost,
            subtleBlackBoxU8Spec]
          rw [VDec.Lift.regsOfArgs_1]
          apply VDec.IR.wpOps.pure_left; intro _)
        ir_steps
        refine ⟨VDec.Lift.abiCallSpec 1 1 subtleBlackBoxU8Spec, _, rfl,
          by dsimp only [VDec.IR.envGetList, VDec.IR.envGet, VDec.Lift.abiCallSpec, VDec.Lift.abiCallPre,
               subtleBlackBoxU8Spec]
             exact Carbon.Entails.of_eq (Carbon.emp_sepConj _).symm,
          fun retVals => ?_⟩
        rcases retVals with _ | ⟨r0 | _ | _ | _, _ | _⟩ <;>
          try (dsimp only [VDec.Lift.abiCallSpec, VDec.Lift.abiCallPost]; exact pure_sepConj_elim_left False.elim)
        dsimp only [VDec.IR.envGetList, VDec.IR.envGet, VDec.Lift.abiCallSpec, VDec.Lift.abiCallPost,
          subtleBlackBoxU8Spec]
        rw [VDec.Lift.regsOfArgs_1]
        apply pure_sepConj_elim_left; intro hr0
        rw [Carbon.sepConj_emp]
        refine pure_sepConj_intro_left ?_ (by sep_perm)
        simp only [ir_csinc_ne_bb] at *
        set_option linter.unusedSimpArgs false in
        simp only [*, ir_and32_ite64, ir_and32_ite32, ir_trunc32_zext64_ite, ir_trunc32_ite64,
          ir_and32_imm1_bb, list_beq_cons, list_beq_nil, Bool.and_true, Bool.and_assoc]
  · dsimp only [GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveIR, VDec.IR.allocasUninit, VDec.Lift.abiCallSpec, VDec.Lift.abiCallPre]
    cases v0 <;> cases v1 <;> exact VDec.IR.IRReaches.pure_left False.elim
/-- `ctEqAtom` (`<[u8] as subtle::ConstantTimeEq>::ct_eq` in `libsignal-core`) satisfies
`ctEq32Spec` (`0-sorry`). -/
theorem ct_eq_32_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (bsA bsB : List (BitVec 8)) (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded ctEqAtom pl) (hbb_sym : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) : AbiCallOk onExit (pl.atomAddr ctEqAtom.id) ctx (ctEq32Spec ptrA ptrB dqA dqB bsA bsB) := by
  let pl' := Carbon.ObjLink.rebindPlSym pl ctEqAtom.id cryptoCtEqAtom.id
  have hcode' : ctx ⊢ CodeAtomLoaded cryptoCtEqAtom pl' := Entails.trans hcode (Carbon.ObjLink.codeAtomLoaded_rebindSym (hbytes := rfl) (hrelocs := rfl))
  have hres := VDec.Lift.liftFnAtom_abi_sound_withMaxCalleeStack (onExit := onExit) (pl := pl') (ctx := ctx)
    cryptoCtEqAtom GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveMachCFG
    GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveHints GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurveIR
    (ctEqCallees pl') (ctEq32Spec ptrA ptrB dqA dqB bsA bsB) 2 1 16 hcode'
    GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurve_decompiled GeneratedLean.VDec.SubtleCtEqCurveDecomp.subtleCtEqCurve_all64
    rfl rfl rfl rfl {}
    (VDec.Lift.calleeAbiEnv_1 (VDec.Lift.calleeEntryOk_abi rfl
      (fun r _ _ _ => by simp only [pl', Carbon.ObjLink.rebindPlSym_veneerAt_self]; exact hpl.no_veneers ctEqAtom.id r.offset)
      (fun _ h => ⟨subtleBlackBoxU8Spec, h, {}, Nat.le_refl _, hbb_sym⟩)))
    (ct_eq_ir_ok pl' ptrA ptrB dqA dqB bsA bsB)
  simpa only [pl', Carbon.ObjLink.rebindPlSym_atomAddr_self] using hres
@[expose] def publicKeyEqSpec (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (pkA pkB : PublicKey) : AbiSpec := { stackNeed := (80), pre := (fun rb => ⌜rb.x0 = ptrA ∧ rb.x1 = ptrB⌝ ∗ PublicKeyAt ptrA dqA pkA ∗ PublicKeyAt ptrB dqB pkB), post := (fun _ rb' => ⌜rb'.x0 = if pkA == pkB then 1#64 else 0#64⌝ ∗ PublicKeyAt ptrA dqA pkA ∗ PublicKeyAt ptrB dqB pkB) }
theorem publicKeyEqSpec_frameX16 (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (pkA pkB : PublicKey) : (publicKeyEqSpec ptrA ptrB dqA dqB pkA pkB).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem publicKeyEqSpec_frameX30 (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (pkA pkB : PublicKey) : (publicKeyEqSpec ptrA ptrB dqA dqB pkA pkB).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
private theorem publicKey_beq_eq_toList (pkA pkB : PublicKey) : (pkA.bytes.toList == pkB.bytes.toList) = (pkA == pkB) := by
  by_cases h : pkA = pkB
  · subst h; simp
  · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne]; intro hl; apply h
    cases pkA with | mk vA => cases pkB with | mk vB => congr 1; exact List.Vector.eq vA vB hl
theorem public_key_eq_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (pkA pkB : PublicKey) (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) : AbiCallOk onExit (pl.atomAddr rNvXs6_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKeyNtNtCs2kXltWtc1W_4core3cmp9PartialEq2eqAtom.id) ctx (publicKeyEqSpec ptrA ptrB dqA dqB pkA pkB) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvXs6_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKeyNtNtCs2kXltWtc1W_4core3cmp9PartialEq2eqAtom pl := Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel); have hcode_ct : ctx ⊢ CodeAtomLoaded ctEqAtom pl := Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel); have hven := hpl.no_veneers rNvXs6_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKeyNtNtCs2kXltWtc1W_4core3cmp9PartialEq2eqAtom.id 0x8; have hct := ct_eq_32_atom_ok ptrA ptrB dqA dqB pkA.bytes.toList pkB.bytes.toList hpl hcode_ct hbb; apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [publicKeyEqSpec, PublicKeyAt]; sym_open_inv as ⟨hx0, hx1, hbndA, hbndB⟩; sym_stack_alloc 16; sym_steps; have hpure_ct : rb.x0 = ptrA ∧ rb.x1 = ptrB ∧ pkA.bytes.toList.length = 32 ∧ pkB.bytes.toList.length = 32 ∧ ptrA.toNat + 32 ≤ 2 ^ 64 ∧ ptrB.toNat + 32 ≤ 2 ^ 64 := ⟨hx0, hx1, pkA.bytes.toList_length, pkB.bytes.toList_length, hbndA, hbndB⟩; sym_call hct; sym_open_inv as ⟨hret⟩; rw [publicKey_beq_eq_toList] at hret; sym_steps; sym_stack_free; sym_ret
  by_cases h : pkA = pkB <;> simp [h, hret]
theorem public_key_eq_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (pkA pkB : PublicKey) (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) : AbiCallOk onExit (pl.symAddr publicKeyEqSym) ctx (publicKeyEqSpec ptrA ptrB dqA dqB pkA pkB) := by rw [show pl.symAddr publicKeyEqSym = _ from hpl.sym_58]; exact public_key_eq_atom_ok ptrA ptrB dqA dqB pkA pkB hpl hcore hbb
@[expose] def BoxSliceRegsOwn (block : BitVec 64 → Nat → SepProp) (ptrReg lenReg : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜bs.length < 2 ^ 63 ∧ ptrReg ≠ 0#64 ∧ ptrReg.toNat + bs.length ≤ 2 ^ 64 ∧ lenReg = BitVec.ofNat 64 bs.length⌝ ∗
  (if bs.length = 0 then emp else ptsTo ptrReg .full bs ∗ block ptrReg bs.length)
@[expose] def CurvePubKeyResultOwn (sretPtr : BitVec 64) (dq : Dfrac) (res : Except SignalProtocolError PublicKey) : SepProp :=
  match res with
  | .ok pk => ∃ₛ pad7 : List (BitVec 8), ⌜sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗ ptsToU8 sretPtr dq 0#8 ∗ PublicKeyAt (sretPtr + 1#64) dq pk ∗ ptsTo (sretPtr + 33#64) dq pad7
  | .error .noKeyTypeIdentifier => ∃ₛ pad7 : List (BitVec 8), ∃ₛ tail24 : List (BitVec 8), ⌜sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail24.length = 24⌝ ∗ ptsToU8 sretPtr dq 1#8 ∗ ptsTo (sretPtr + 1#64) dq pad7 ∗ ptsToU64 (sretPtr + 8#64) dq 0#64 ∗ ptsTo (sretPtr + 16#64) dq tail24
  | .error (.badKeyType t) => ∃ₛ pad7 : List (BitVec 8), ∃ₛ tail30 : List (BitVec 8), ⌜sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail30.length = 30⌝ ∗ ptsToU8 sretPtr dq 1#8 ∗ ptsTo (sretPtr + 1#64) dq pad7 ∗ ptsTo (sretPtr + 8#64) dq [1#8, t] ∗ ptsTo (sretPtr + 10#64) dq tail30
  | .error (.badKeyLength n) => ∃ₛ pad7 : List (BitVec 8), ∃ₛ tail16 : List (BitVec 8), ⌜sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail16.length = 16⌝ ∗ ptsToU8 sretPtr dq 1#8 ∗ ptsTo (sretPtr + 1#64) dq pad7 ∗ ptsToU64 (sretPtr + 8#64) dq 2#64 ∗ ptsToU64 (sretPtr + 16#64) dq (BitVec.ofNat 64 n) ∗ ptsTo (sretPtr + 24#64) dq tail16
  | .error _ => ⌜False⌝
@[expose] def publicKeyDeserializeSpec (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) : AbiSpec := { stackNeed := (0), pre := (fun rb => ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 63 ∧ sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 40 ∗ ptsTo slicePtr dqSlice bs), post := (fun _ _ => ptsTo slicePtr dqSlice bs ∗ CurvePubKeyResultOwn sretPtr .full (PublicKey.deserialize bs)) }
theorem publicKeyDeserializeSpec_frameX16 (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : (publicKeyDeserializeSpec sretPtr slicePtr dq bs).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem publicKeyDeserializeSpec_frameX30 (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : (publicKeyDeserializeSpec sretPtr slicePtr dq bs).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
private theorem reaches_mat_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp} (hperm : P ⊢ ptsToUninit addr len ∗ R) (hk : ∀ pad : List (BitVec 8), pad.length = len → Reaches onExit pc (ptsTo addr .full pad ∗ R) post) : Reaches onExit pc P post := Reaches.mono_pre hperm (Reaches.materialize_uninit addr len hk)
private theorem reaches_demote_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} (addr : BitVec 64) (len : Nat) {bs : List (BitVec 8)} {post : BitVec 64 → SepProp} (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = len) (hk : Reaches onExit pc (ptsToUninit addr len ∗ R) post) : Reaches onExit pc P post := by subst hlen; exact Reaches.mono_pre hperm (Reaches.bupd_left (Entails.trans (sepConj_mono (ptsTo_uninit_of_full addr bs) Entails.rfl) (Carbon.bupd_frame_r _ R)) hk)
private theorem ofNat64_ne_zero {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) : BitVec.ofNat 64 n ≠ 0#64 := by intro heq; have ht := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht; exact Nat.ne_of_gt hpos ht
private theorem byte_eq_of_zext32 {b c : BitVec 8} (h : BitVec.zeroExtend 32 b = BitVec.zeroExtend 32 c) : b = c := by
  ext i hi; simpa [hi, show i < 32 by omega] using congrArg (fun x => x.getLsbD i) h
private theorem byte_eq_of_zext64 {b c : BitVec 8} (h : BitVec.zeroExtend 64 b = BitVec.zeroExtend 64 c) : b = c := by
  ext i hi; simpa [hi, show i < 64 by omega] using congrArg (fun x => x.getLsbD i) h
private theorem zext64_trunc8 (b : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by revert b; decide
private def wit_of_ne {x : BitVec 64} (_ : x ≠ 0#64) : BitVec 64 := x
private theorem trunc32_zext64 (w : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 w) = w := by bv_omega
private theorem trunc16_zext64 (w : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 64 w) = w := by bv_omega
private theorem le16_w16 (b0 b1 : BitVec 8) (rest : List (BitVec 8)) : Arm64.leBytes16 (Arm64.word16OfBytesLE (b0 :: b1 :: rest) 0) = [b0, b1] := Carbon.Pure.leBytes16_word16OfBytesLE (xs := b0 :: b1 :: rest) (off := 0) (by simp)
private theorem le32_w32 (b0 b1 b2 b3 : BitVec 8) (rest : List (BitVec 8)) : Arm64.leBytes32 (Arm64.word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: rest) 0) = [b0, b1, b2, b3] := Carbon.Pure.leBytes32_word32OfBytesLE (xs := b0 :: b1 :: b2 :: b3 :: rest) (off := 0) (by simp)
private theorem le64_w64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (rest : List (BitVec 8)) : Arm64.leBytes64 (Arm64.word64OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 0) = [b0, b1, b2, b3, b4, b5, b6, b7] := Carbon.Pure.leBytes64_word64OfBytesLE (xs := b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) (off := 0) (by simp)
private theorem le128_w128 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) (rest : List (BitVec 8)) : Arm64.leBytes128 (Arm64.word128OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: rest) 0) = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] :=
  Carbon.Pure.leBytes128_word128OfBytesLE
    (xs := b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: rest) (off := 0) (by simp)
private theorem w32_off4 (a0 a1 a2 a3 : BitVec 8) (rest : List (BitVec 8)) : Arm64.word32OfBytesLE (a0 :: a1 :: a2 :: a3 :: rest) 4 = Arm64.word32OfBytesLE rest 0 := rfl
private theorem w64_off8 (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 8) (rest : List (BitVec 8)) : Arm64.word64OfBytesLE (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest) 8 = Arm64.word64OfBytesLE rest 0 := rfl
private theorem w128_off16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : BitVec 8) (rest : List (BitVec 8)) : Arm64.word128OfBytesLE (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: rest) 16 = Arm64.word128OfBytesLE rest 0 := rfl
private theorem len_leBytes64 (w : BitVec 64) : (Arm64.leBytes64 w).length = 8 := rfl
private theorem leBytes128_lo32 {bs : List (BitVec 8)} (h : bs.length = 32) : Arm64.leBytes128 (Arm64.word128OfBytesLE bs 0) = bs.take 16 := by rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega)]; simp
private theorem leBytes128_hi32 {bs : List (BitVec 8)} (h : bs.length = 32) : Arm64.leBytes128 (Arm64.word128OfBytesLE bs 16) = bs.drop 16 := by rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.take_of_length_le (by simp [h])]
private theorem leBytes128_pair32 {bs : List (BitVec 8)} (h : bs.length = 32) : Arm64.leBytes128 (Arm64.word128OfBytesLE bs 0) ++ Arm64.leBytes128 (Arm64.word128OfBytesLE bs 16) = bs := by rw [leBytes128_lo32 h, leBytes128_hi32 h, List.take_append_drop]
private theorem uninit_40_ok {p : BitVec 64} : ptsToUninit p 40 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 16 ∗ ptsToUninit (p + 17#64) 16 ∗ ptsToUninit (p + 33#64) 7) := by rw [ptsToUninit_add (addr := p) (m := 1) (n := 39) (by decide), ptsToUninit_add (addr := p + 1#64) (m := 16) (n := 23) (by decide), ptsToUninit_add (addr := p + 1#64 + 16#64) (m := 16) (n := 7) (by decide)]; simp only [BitVec.add_assoc]; rfl
private theorem uninit_40_e0 {p : BitVec 64} : ptsToUninit p 40 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 7 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 24) := by rw [ptsToUninit_add (addr := p) (m := 1) (n := 39) (by decide), ptsToUninit_add (addr := p + 1#64) (m := 7) (n := 32) (by decide), ptsToUninit_add (addr := p + 1#64 + 7#64) (m := 8) (n := 24) (by decide)]; simp only [BitVec.add_assoc]; rfl
private theorem uninit_40_e1 {p : BitVec 64} : ptsToUninit p 40 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 7 ∗ ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 1 ∗ ptsToUninit (p + 10#64) 30) := by rw [ptsToUninit_add (addr := p) (m := 1) (n := 39) (by decide), ptsToUninit_add (addr := p + 1#64) (m := 7) (n := 32) (by decide), ptsToUninit_add (addr := p + 1#64 + 7#64) (m := 1) (n := 31) (by decide), ptsToUninit_add (addr := p + 1#64 + 7#64 + 1#64) (m := 1) (n := 30) (by decide)]; simp only [BitVec.add_assoc]; rfl
private theorem uninit_40_e2 {p : BitVec 64} : ptsToUninit p 40 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 7 ∗ ptsToUninit (p + 8#64) 16 ∗ ptsToUninit (p + 24#64) 16) := by rw [ptsToUninit_add (addr := p) (m := 1) (n := 39) (by decide), ptsToUninit_add (addr := p + 1#64) (m := 7) (n := 32) (by decide), ptsToUninit_add (addr := p + 1#64 + 7#64) (m := 16) (n := 16) (by decide)]; simp only [BitVec.add_assoc]; rfl
private theorem deserialize_body_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (atom : Carbon.ObjLink.CodeAtom) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0) (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) (heq_atom : atom = rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey11deserializeAtom ∨ atom = rNvXs4_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom) : AbiCallOk onExit (pl.atomAddr atom.id) ctx (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs) := by
  have hlog_align' : (pl.symAddr "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER").toNat % 8 = 0 := hlog_align; have hlog_bnd' : (pl.symAddr "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER").toNat + 8 ≤ 2 ^ 64 := hlog_bnd; have hlog_pts : ctx ⊢ ptsTo (pl.symAddr "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER") .discarded (leBytes64 0#64) := hlog; rcases heq_atom with rfl | rfl <;> {
    apply AbiCallOk.of_exact_stack; intro rb _hsp
    dsimp only [publicKeyDeserializeSpec]; sym_open_inv as ⟨hx8, hx0, hx1, hlen63, hsret40, hslice_bnd⟩; subst hx8 hx0; cases bs with
    | nil =>
      dsimp only [PublicKey.deserialize, CurvePubKeyResultOwn, List.length_nil] at hx1 ⊢
      rw [uninit_40_e0]; refine reaches_mat_uninit (rb.x8 + 1#64) 7 (by sep_cancel; exact Entails.rfl) fun pad7 hpad7 => ?_; refine reaches_mat_uninit (rb.x8 + 16#64) 24 (by sep_cancel; exact Entails.rfl) fun tail24 htail24 => ?_; sym_branch hcbz
      · sym_steps; have h1b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := rfl; rw [h1b]; sym_ret
        refine Entails.trans ?_ (Carbon.bupd_intro _); sep_cancel; refine Entails.trans ?_ (sepExists_intro _ pad7); refine Entails.trans ?_ (sepExists_intro _ tail24); dsimp only [ptsToU8, ptsToU64]; sep_cancel
        (try simp_all); (try omega); (try bv_omega); (try decide)
      · exfalso; simp [hx1] at hcbz
    | cons b0 rest =>
      have hlen_pos : 0 < (b0 :: rest).length := by simp
      have hx1_ne : BitVec.ofNat 64 (b0 :: rest).length ≠ 0#64 := ofNat64_ne_zero hlen_pos (by omega); have hcons_pts : ptsTo rb.x0 dqSlice (b0 :: rest) = (ptsTo rb.x0 dqSlice [b0] ∗ ptsTo (rb.x0 + 1#64) dqSlice rest) := (by change ptsTo rb.x0 dqSlice ([b0] ++ rest) = _; rw [ptsTo_append (by simp at hslice_bnd ⊢; omega)]; rfl); rw [hcons_pts]; by_cases hb0 : b0 = djbType
      · subst hb0; by_cases h32 : 32 ≤ rest.length
        · have hdes : PublicKey.deserialize (djbType :: rest) = .ok ⟨⟨rest.take 32, by simp [List.length_take, Nat.min_eq_left h32]⟩⟩ := by
            simp [PublicKey.deserialize, h32]
          have l32 : (rest.take 32).length = 32 := by simp [h32]
          have hrest32 : ptsTo (rb.x0 + 1#64) dqSlice rest = (ptsTo (rb.x0 + 1#64) dqSlice (rest.take 32) ∗ ptsTo (rb.x0 + 33#64) dqSlice (rest.drop 32)) := by
            conv => lhs; rw [← List.take_append_drop 32 rest]
            rw [ptsTo_append (by simp [l32] at hslice_bnd ⊢; omega), l32]; simp only [BitVec.add_assoc]; rfl
          rw [hdes, uninit_40_ok, hrest32]; refine reaches_mat_uninit (rb.x8 + 33#64) 7 (by sep_cancel; exact Entails.rfl) fun pad7 hpad7 => ?_
          have hjoin32 : (ptsTo (rb.x8 + 1#64) .full ((rest.take 32).take 16) ∗ ptsTo (rb.x8 + 17#64) .full ((rest.take 32).drop 16)) = ptsTo (rb.x8 + 1#64) .full (rest.take 32) := by
            conv => rhs; rw [← List.take_append_drop 16 (rest.take 32)]
            have lt16 : ((rest.take 32).take 16).length = 16 := by simp [l32]
            rw [ptsTo_append (by simp [l32] at hsret40 ⊢), lt16]; simp only [BitVec.add_assoc]; rfl
          have h0b : BitVec.truncate 8 0#64 = 0#8 := rfl; sym_branch hcbz
          · exfalso; simp [hx1] at hcbz; exact hx1_ne hcbz
          · sym_steps; sym_branch hhs
            · exfalso; have hlt63 : rest.length < 2 ^ 63 := by simp at hlen63; omega
              simp [hx1] at hhs; omega
            · sym_branch hcbz9
              · sym_steps; rw [leBytes128_lo32 l32, leBytes128_hi32 l32, h0b]; sep_rw [Entails.of_eq hjoin32]; sym_ret
                refine Entails.trans ?_ (Carbon.bupd_intro _); dsimp only [CurvePubKeyResultOwn, PublicKeyAt, ptsToU8, List.Vector.toList]; sep_cancel; refine Entails.trans ?_ (sepExists_intro _ pad7); sep_cancel
                (try simp_all); (try omega); (try bv_omega); (try decide)
              · sym_step; apply Carbon.Reaches.with_ctx_ptsTo_discarded hlog_pts; sym_step
                apply Carbon.Reaches.drop_discarded_after_regs; sym_steps
                rw [leBytes128_lo32 l32, leBytes128_hi32 l32, h0b]; sep_rw [Entails.of_eq hjoin32]; sym_ret
                refine Entails.trans ?_ (Carbon.bupd_intro _); dsimp only [CurvePubKeyResultOwn, PublicKeyAt, ptsToU8, List.Vector.toList]; sep_cancel; refine Entails.trans ?_ (sepExists_intro _ pad7); sep_cancel
                (try simp_all); (try omega); (try bv_omega); (try decide)
        · have hdes : PublicKey.deserialize (djbType :: rest) = .error (.badKeyLength (rest.length + 1)) := by simp [PublicKey.deserialize, h32]
          rw [hdes, uninit_40_e2]; refine reaches_mat_uninit (rb.x8 + 1#64) 7 (by sep_cancel; exact Entails.rfl) fun pad7 hpad7 => ?_; refine reaches_mat_uninit (rb.x8 + 24#64) 16 (by sep_cancel; exact Entails.rfl) fun tail16 htail16 => ?_; sym_branch hcbz
          · exfalso; simp [hx1] at hcbz; exact hx1_ne hcbz
          · sym_steps; sym_branch hhs
            · sym_steps; have h1b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := rfl; have h2w : BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 := rfl; rw [h1b, h2w, hx1]; have hstp : ptsTo (rb.x8 + 8#64) .full (leBytes64 2#64 ++ leBytes64 (BitVec.ofNat 64 (djbType :: rest).length)) = (ptsToU64 (rb.x8 + 8#64) .full 2#64 ∗ ptsToU64 (rb.x8 + 16#64) .full (BitVec.ofNat 64 (rest.length + 1))) := (by have hlen_eq : (djbType :: rest).length = rest.length + 1 := rfl; rw [hlen_eq, ptsTo_append (by simp at hsret40 ⊢; try bv_omega)]; simp only [len_leBytes64, BitVec.add_assoc]; rfl); rw [hstp]; sym_ret
              refine Entails.trans ?_ (Carbon.bupd_intro _); dsimp only [CurvePubKeyResultOwn, ptsToU8]; sep_cancel; refine Entails.trans ?_ (sepExists_intro _ pad7); refine Entails.trans ?_ (sepExists_intro _ tail16); sep_cancel
              (try simp_all); (try omega); (try bv_omega); (try decide)
            · exfalso; simp [hx1] at hhs; omega
      · have hdes : PublicKey.deserialize (b0 :: rest) = .error (.badKeyType b0) := by
          simp [PublicKey.deserialize, hb0]
        rw [hdes, uninit_40_e1]; refine reaches_mat_uninit (rb.x8 + 1#64) 7 (by sep_cancel; exact Entails.rfl) fun pad7 hpad7 => ?_; refine reaches_mat_uninit (rb.x8 + 10#64) 30 (by sep_cancel; exact Entails.rfl) fun tail30 htail30 => ?_; sym_branch hcbz
        · exfalso; simp [hx1] at hcbz; exact hx1_ne hcbz
        · sym_steps; sym_branch hne5
          · sym_steps; have h1b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := rfl; simp only [h1b, zext64_trunc8]; have h89 : (ptsTo (rb.x8 + 8#64) .full [1#8] ∗ ptsTo (rb.x8 + 9#64) .full [b0]) = ptsTo (rb.x8 + 8#64) .full [1#8, b0] := (by change _ = ptsTo (rb.x8 + 8#64) .full ([1#8] ++ [b0]); rw [ptsTo_append (by simp at hsret40 ⊢; try bv_omega)]; simp only [List.length_singleton, BitVec.add_assoc]; (try rfl)); sep_rw [Entails.of_eq h89]; sym_ret
            refine Entails.trans ?_ (Carbon.bupd_intro _); dsimp only [CurvePubKeyResultOwn, ptsToU8]; sep_cancel; refine Entails.trans ?_ (sepExists_intro _ pad7); refine Entails.trans ?_ (sepExists_intro _ tail30); sep_cancel
            (try simp_all); (try omega); (try bv_omega); (try decide)
          · exfalso; simp only [bne_eq_false_iff_eq] at hne5; exact hb0 (byte_eq_of_zext32 hne5)
  }
theorem public_key_deserialize_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey11deserializeAtom.id)
      ctx (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs) :=
  deserialize_body_ok _ sretPtr slicePtr dqSlice bs
    (Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)) hlog hlog_align hlog_bnd (Or.inl rfl)
theorem public_key_deserialize_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr publicKeyDeserializeSym) ctx
      (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs) := by
  rw [show pl.symAddr publicKeyDeserializeSym = _ from hpl.sym_21]; exact public_key_deserialize_atom_ok sretPtr slicePtr dqSlice bs hcore hlog hlog_align hlog_bnd
theorem public_key_try_from_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs4_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom.id)
      ctx (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs) :=
  deserialize_body_ok _ sretPtr slicePtr dqSlice bs
    (Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)) hlog hlog_align hlog_bnd (Or.inr rfl)
theorem public_key_try_from_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr publicKeyTryFromSym) ctx
      (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs) := by
  rw [show pl.symAddr publicKeyTryFromSym = _ from hpl.sym_55]; exact public_key_try_from_atom_ok sretPtr slicePtr dqSlice bs hcore hlog hlog_align hlog_bnd
@[expose] def publicKeySerializeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey) (physAvail slotsAvail : Nat) : AbiSpec := { stackNeed := (32 + m.mallocStackNeed), pre := (fun rb => ⌜rb.x0 = pkPtr ∧ mallocPhysCost 33 ≤ physAvail ∧ mallocSlotsCost 33 ≤ slotsAvail⌝ ∗ PublicKeyAt pkPtr dqPk pk ∗ m.Heap physAvail slotsAvail), post := (fun _ rb' => PublicKeyAt pkPtr dqPk pk ∗ BoxSliceRegsOwn m.Block rb'.x0 rb'.x1 pk.serialize ∗ m.Heap (physAvail - mallocPhysCost 33) (slotsAvail - mallocSlotsCost 33)) }
theorem publicKeySerializeSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey) (physAvail slotsAvail : Nat) : (publicKeySerializeSpec m pkPtr dqPk pk physAvail slotsAvail).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem publicKeySerializeSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey) (physAvail slotsAvail : Nat) : (publicKeySerializeSpec m pkPtr dqPk pk physAvail slotsAvail).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem public_key_serialize_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom.id) ctx (publicKeySerializeSpec m pkPtr dqPk pk physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom pl := Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel); have v10 := hpl.no_veneers rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom.id 0x10; have v1c := hpl.no_veneers rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom.id 0x1c; have hshim := rt.rust_no_alloc_shim_ok (onExit := onExit) hrt; have halloc := rt.rust_alloc_ok m physAvail slotsAvail hrt hm; apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [publicKeySerializeSpec, PublicKeyAt]; sym_open_inv as ⟨hx0, hphys, hslots, hpk32⟩; subst hx0; sym_stack_alloc 32; stack_frame split (rb.sp - 32#64) [16, 8, 8]; sym_steps; sym_call hshim; sym_steps
  have hpure_alloc : 1 ≤ (33#64 : BitVec 64).toNat ∧ (33#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧ (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (33#64 : BitVec 64).toNat ∧ mallocPhysCost (33#64 : BitVec 64).toNat ≤ physAvail ∧ mallocSlotsCost (33#64 : BitVec 64).toNat ≤ slotsAvail :=
    ⟨by decide, by decide, by decide, by decide, hphys, hslots⟩
  sym_call halloc; sym_open_inv as ⟨hbuf_ne, _, _, hbuf_bnd⟩; sym_branch hoom
  · exfalso; simp [hbuf_ne] at hoom
  · have hpk_len : pk.bytes.toList.length = 32 := pk.bytes.toList_length
    have huninit33 : ∀ p : BitVec 64, ptsToUninit p 33 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 16 ∗ ptsToUninit (p + 17#64) 16) := fun p => by
      rw [ptsToUninit_add (addr := p) (m := 1) (n := 32) (by decide), ptsToUninit_add (addr := p + 1#64) (m := 16) (n := 16) (by decide)]; simp only [BitVec.add_assoc]; rfl
    have h33n : (BitVec.zeroExtend 64 (BitVec.truncate 32 33#64)).toNat = 33 := rfl; rw [h33n] at hbuf_bnd ⊢; rw [huninit33]; sym_steps
    have h5b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 5#64)) = 5#8 := rfl; rw [leBytes128_lo32 hpk_len, leBytes128_hi32 hpk_len, h5b]
    have hjoin_ser : ∀ p : BitVec 64, p.toNat + 33 ≤ 2 ^ 64 → (ptsTo p .full [5#8] ∗ ptsTo (p + 1#64) .full (pk.bytes.toList.take 16) ∗ ptsTo (p + 17#64) .full (pk.bytes.toList.drop 16)) = ptsTo p .full pk.serialize := by
      intro p hp
      have l1 : (pk.bytes.toList.take 16).length = 16 := by simp [hpk_len]
      have hser : pk.serialize = [5#8] ++ (pk.bytes.toList.take 16 ++ pk.bytes.toList.drop 16) := (by simp [PublicKey.serialize, djbType, List.take_append_drop]); rw [hser, ptsTo_append (by simp [hpk_len] at hp ⊢), List.length_singleton, ptsTo_append (by simp [hpk_len] at hp ⊢), l1]; simp only [BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq (hjoin_ser _ hbuf_bnd)]; stack_frame join (rb.sp - 32#64); sym_stack_free; dsimp only [BoxSliceRegsOwn]
    have hser_len : pk.serialize.length = 33 := by simp [PublicKey.serialize, hpk_len]
    simp only [hser_len, show ¬(33 = 0) by decide, ↓reduceIte]
    sym_ret; exact ⟨hbuf_ne, by omega⟩
theorem public_key_serialize_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx (publicKeySerializeSpec m pkPtr dqPk pk physAvail slotsAvail) := by rw [show pl.symAddr publicKeySerializeSym = _ from hpl.sym_25]; exact public_key_serialize_atom_ok m pkPtr dqPk pk physAvail slotsAvail hpl rt hcore hrt hm
@[expose] def privateKeySerializeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr skPtr : BitVec 64) (dqSk : Dfrac) (sk : PrivateKey) (physAvail slotsAvail : Nat) : AbiSpec := { stackNeed := (32 + m.mallocStackNeed), pre := (fun rb => ⌜rb.x8 = sretPtr ∧ rb.x0 = skPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗ ptsToUninit sretPtr 24 ∗ PrivateKeyAt skPtr dqSk sk ∗ m.Heap physAvail slotsAvail), post := (fun _ _ => PrivateKeyAt skPtr dqSk sk ∗ RustVecU8Own m.Block sretPtr .full sk.bytes.toList ∗ m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)) }
theorem privateKeySerializeSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr skPtr : BitVec 64) (dqSk : Dfrac) (sk : PrivateKey) (physAvail slotsAvail : Nat) : (privateKeySerializeSpec m sretPtr skPtr dqSk sk physAvail slotsAvail).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem privateKeySerializeSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr skPtr : BitVec 64) (dqSk : Dfrac) (sk : PrivateKey) (physAvail slotsAvail : Nat) : (privateKeySerializeSpec m sretPtr skPtr dqSk sk physAvail slotsAvail).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem private_key_serialize_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr skPtr : BitVec 64) (dqSk : Dfrac) (sk : PrivateKey) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom.id) ctx (privateKeySerializeSpec m sretPtr skPtr dqSk sk physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom pl := Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel); have v14 := hpl.no_veneers rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom.id 0x14; have v20 := hpl.no_veneers rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom.id 0x20; have hshim := rt.rust_no_alloc_shim_ok (onExit := onExit) hrt; have halloc := rt.rust_alloc_ok m physAvail slotsAvail hrt hm; apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [privateKeySerializeSpec, PrivateKeyAt]; sym_open_inv as ⟨hx8, hx0, hsret24, hphys, hslots, hsk32⟩; subst hx8 hx0; sym_stack_alloc 32; stack_frame split (rb.sp - 32#64) [16, 16]; sym_steps; sym_call hshim; sym_steps
  have hpure_alloc : 1 ≤ (32#64 : BitVec 64).toNat ∧ (32#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧ (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (32#64 : BitVec 64).toNat ∧ mallocPhysCost (32#64 : BitVec 64).toNat ≤ physAvail ∧ mallocSlotsCost (32#64 : BitVec 64).toNat ≤ slotsAvail :=
    ⟨by decide, by decide, by decide, by decide, hphys, hslots⟩
  sym_call halloc; sym_open_inv as ⟨hbuf_ne, _, _, hbuf_bnd⟩; sym_branch hoom
  · exfalso; simp [hbuf_ne] at hoom
  · have hsk_len : sk.bytes.toList.length = 32 := sk.bytes.toList_length; have h32n : (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 := rfl; rw [h32n] at hbuf_bnd ⊢
    rw [ptsToUninit_add (addr := rb.x8) (m := 16) (n := 8) (by decide)]; sym_steps; have h32w : BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 := rfl; rw [leBytes128_pair32 hsk_len, h32w]
    have hsret_split : ∀ b : BitVec 64, ptsTo rb.x8 .full (leBytes64 32#64 ++ leBytes64 b) = (ptsToU64 rb.x8 .full 32#64 ∗ ptsToU64 (rb.x8 + 8#64) .full b) := fun b => by
      rw [ptsTo_append (by simp at hsret24 ⊢; try bv_omega)]; simp only [len_leBytes64]; rfl
    rw [hsret_split]; stack_frame join (rb.sp - 32#64); sym_stack_free; sym_ret
    refine Entails.trans ?_ (Carbon.bupd_intro _); dsimp only [RustVecU8Own, ptsToU64]; sep_cancel; refine Entails.trans ?_ (sepExists_intro _ 32); refine Entails.trans ?_ (sepExists_intro _ rb_ret.x0); simp only [hsk_len, show ¬(32 = 0) by decide, ↓reduceIte, Nat.sub_self, Carbon.ptsToUninit_zero]
    sep_cancel; all_goals (try repeat' apply And.intro); all_goals ((try assumption); (try exact hbuf_ne); (try exact hbuf_bnd); (try rfl); (try simp only [List.length_cons, List.length_nil]); (try omega); (try bv_omega); (try decide))
theorem private_key_serialize_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr skPtr : BitVec 64) (dqSk : Dfrac) (sk : PrivateKey) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr privateKeySerializeSym) ctx (privateKeySerializeSpec m sretPtr skPtr dqSk sk physAvail slotsAvail) := by rw [show pl.symAddr privateKeySerializeSym = _ from hpl.sym_37]; exact private_key_serialize_atom_ok m sretPtr skPtr dqSk sk physAvail slotsAvail hpl rt hcore hrt hm
@[expose] def CurveAgreementResultOwn (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail : Nat) (sretPtr : BitVec 64) (sk : PrivateKey) (pk : PublicKey) : SepProp :=
  let dhBytes := (x25519Ref sk.bytes pk.bytes).toList
  if dhBytes == List.replicate 32 0#8 then
    ∃ₛ pad15 : List (BitVec 8), ⌜sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ pad15.length = 15⌝ ∗ ptsToU64 sretPtr .full 1#64 ∗ ptsTo (sretPtr + 8#64) .full (3#8 :: pad15) ∗ heap physAvail slotsAvail
  else
    ⌜sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToU64 sretPtr .full 0#64 ∗ RustBoxSliceOwn block (sretPtr + 8#64) .full dhBytes ∗ heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)
@[expose] def privateKeyCalculateAgreementSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr skPtr pkPtr : BitVec 64) (dqSk dqPk : Dfrac) (sk : PrivateKey) (pk : PublicKey) (physAvail slotsAvail : Nat) : AbiSpec := { stackNeed := (4256 + m.mallocStackNeed), pre := (fun rb => ⌜rb.x8 = sretPtr ∧ rb.x0 = skPtr ∧ rb.x1 = pkPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗ ptsToUninit sretPtr 24 ∗ PrivateKeyAt skPtr dqSk sk ∗ PublicKeyAt pkPtr dqPk pk ∗ m.Heap physAvail slotsAvail), post := (fun _ _ => PrivateKeyAt skPtr dqSk sk ∗ PublicKeyAt pkPtr dqPk pk ∗ CurveAgreementResultOwn m.Heap m.Block physAvail slotsAvail sretPtr sk pk) }
theorem privateKeyCalculateAgreementSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr skPtr pkPtr : BitVec 64) (dqSk dqPk : Dfrac) (sk : PrivateKey) (pk : PublicKey) (physAvail slotsAvail : Nat) : (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr dqSk dqPk sk pk physAvail slotsAvail).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem privateKeyCalculateAgreementSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr skPtr pkPtr : BitVec 64) (dqSk dqPk : Dfrac) (sk : PrivateKey) (pk : PublicKey) (physAvail slotsAvail : Nat) : (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr dqSk dqPk sk pk physAvail slotsAvail).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
private def ctEq32ZeroSpec (pl : LinkPlacement) (ptrA : BitVec 64) (dqA : Dfrac) (bsA : List (BitVec 8)) : AbiSpec := { stackNeed := (64), pre := (fun rb => ⌜rb.x0 = ptrA ∧ rb.x1 = pl.atomAddr cst32Atom.id ∧ bsA.length = 32 ∧ ptrA.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo ptrA dqA bsA), post := (fun _ rb' => ⌜rb'.x0 = if bsA == List.replicate 32 0#8 then 1#64 else 0#64⌝ ∗ ptsTo ptrA dqA bsA) }
private theorem ctEq32ZeroSpec_frameX16 (pl : LinkPlacement) (ptrA : BitVec 64) (dqA : Dfrac) (bsA : List (BitVec 8)) : (ctEq32ZeroSpec pl ptrA dqA bsA).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
private theorem ctEq32ZeroSpec_frameX30 (pl : LinkPlacement) (ptrA : BitVec 64) (dqA : Dfrac) (bsA : List (BitVec 8)) : (ctEq32ZeroSpec pl ptrA dqA bsA).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
attribute [local simp] ctEq32ZeroSpec_frameX16 ctEq32ZeroSpec_frameX30
private theorem cst32_extract (pl : LinkPlacement) : RODataAtomLoaded cst32Atom pl ⊢ ⌜(pl.atomAddr cst32Atom.id).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr cst32Atom.id) .discarded (List.replicate 32 0#8) := by
  refine Entails.trans (Carbon.assert_pure_left (Carbon.ObjLink.roDataAtomLoaded_bounds cst32Atom pl)) ?_
  apply pure_sepConj_elim_left; intro ⟨_, hb48⟩
  have hsz : cst32Atom.size = 32 := by decide
  have hbs : cst32Atom.bytes = List.replicate 32 0#8 := by decide
  rw [hsz] at hb48; exact pure_sepConj_intro_left (by omega)
    (by rw [← hbs]; exact Carbon.ObjLink.roDataAtomLoaded_noRelocs (by decide) (by decide))
private theorem ct_eq_32_zero_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (ptrA : BitVec 64) (dqA : Dfrac) (bsA : List (BitVec 8)) (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded ctEqAtom pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) : AbiCallOk onExit (pl.atomAddr ctEqAtom.id) ctx (ctEq32ZeroSpec pl ptrA dqA bsA) := by
  have hcst : ctx ⊢ ⌜(pl.atomAddr cst32Atom.id).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr cst32Atom.id) .discarded (List.replicate 32 0#8) := Entails.trans hro (Entails.trans (by unfold ProtocolMergedRoCtx; sep_cancel) (cst32_extract pl)); have hdup : ctx ⊢ ctx ∗ (⌜(pl.atomAddr cst32Atom.id).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr cst32Atom.id) .discarded (List.replicate 32 0#8)) := Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ hcst); have hbase := ct_eq_32_atom_ok ptrA (pl.atomAddr cst32Atom.id) dqA .discarded bsA
    (List.replicate 32 0#8) hpl hcode hbb
  intro rb cap hsp hcap; dsimp only [ctEq32ZeroSpec]; refine Reaches.mono_pre (Entails.trans (sepConj_mono_left _ hdup) ?_)
    (Reaches.mono_post ?_ (hbase rb cap hsp hcap))
  · dsimp only [ctEq32Spec]; sep_cancel; refine ⟨?_, ?_, ?_, by decide, ?_, ?_⟩ <;> tauto
  · intro pc'; dsimp only [ctEq32Spec]; apply sepConj_mono_right; apply sepExists_mono; intro rb'; sep_cancel
private theorem clamp_lo_eval (b : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b &&& 1065151889656#64))) = b &&& 0xf8#8 := by revert b; decide
private theorem clamp_hi_eval (b : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) ||| BitVec.zeroExtend 64 b &&& BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1)))) = (b &&& 0x7f#8) ||| 0x40#8 := by revert b; decide
private theorem trunc8_zero : BitVec.truncate 8 0#64 = 0#8 := rfl
private theorem mask_4095_bit (k : Fin 64) : (4095#64 : BitVec 64)[k.1] = decide (k.1 < 12) := by revert k; decide
private theorem adrp_add_lo12 (x : BitVec 64) : (x &&& 0xfffffffffffff000#64) + BitVec.zeroExtend 64 (BitVec.truncate 12 x) = x := by
  have h12 : BitVec.zeroExtend 64 (BitVec.truncate 12 x) = Arm64.Obj.lo12Of x := (by ext i hi; simp [Arm64.Obj.lo12Of, hi]; rw [mask_4095_bit ⟨i, hi⟩, Bool.and_comm]); rw [h12]; exact Carbon.Pure.pageOf_add_lo12Of x
local macro "norm_slice" : tactic => `(tactic|
  (try conv in (ptsTo _ .full (Carbon.Pure.writeSlice _ _ _)) =>
    arg 3
    (conv =>
      arg 3
      dsimp only [Carbon.Pure.readSlice, List.drop, List.take]; (try simp only [trunc8_zero, trunc32_zext64, trunc16_zext64, zext64_trunc8, w32_off4, w64_off8, w128_off16, le16_w16, le32_w32, le64_w64, le128_w128, clamp_lo_eval, clamp_hi_eval, List.cons_append, List.nil_append]))
    dsimp only [Carbon.Pure.writeSlice, List.length_cons, List.length_nil, List.drop, List.take, List.cons_append, List.nil_append]))
private theorem list_len65_init : ∀ {bs : List (BitVec 8)}, bs.length = 65 → ∃ (z : BitVec 8) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 : BitVec 8) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8), bs = [z, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] := by
  intro bs h; rcases bs with _ | ⟨z, bs1⟩; · simp at h
  have h64 : bs1.length = 64 := by simp at h; omega
  rcases list_len32_expand (bs := bs1.take 32) (by simp [h64]) with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, ha⟩; rcases list_len32_expand (bs := bs1.drop 32) (by simp [h64]) with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, hb⟩; refine ⟨z, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, ?_⟩
  rw [← List.take_append_drop 32 bs1, ha, hb]; rfl
private theorem code_calc_agr {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ ProtocolCoreCtx pl) : ctx ⊢ CodeAtomLoaded rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreementAtom pl := Entails.trans h (by unfold ProtocolCoreCtx; sep_cancel)
private theorem code_ct_eq {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ ProtocolCoreCtx pl) : ctx ⊢ CodeAtomLoaded ctEqAtom pl := Entails.trans h (by unfold ProtocolCoreCtx; sep_cancel)
set_option maxHeartbeats 400000 in
theorem private_key_calculate_agreement_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp} {F : ShaCompress} {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)} (m : MallocngIface onExit pl) (sretPtr skPtr pkPtr : BitVec 64) (dqSk dqPk : Dfrac) (sk : PrivateKey) (pk : PublicKey) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl) (crypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) : AbiCallOk onExit (pl.atomAddr rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreementAtom.id) ctx (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr dqSk dqPk sk pk physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreementAtom pl := Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel); have hcode_ct : ctx ⊢ CodeAtomLoaded ctEqAtom pl := Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel); have v54 := hpl.no_veneers rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreementAtom.id 0x54; have v64 := hpl.no_veneers rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreementAtom.id 0x64; have v74 := hpl.no_veneers rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreementAtom.id 0x74; have v90 := hpl.no_veneers rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreementAtom.id 0x90; have v9c := hpl.no_veneers rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreementAtom.id 0x9c; have vc0 := hpl.no_veneers rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreementAtom.id 0xc0; have hshim := rt.rust_no_alloc_shim_ok (onExit := onExit) hrt; have halloc := rt.rust_alloc_ok m physAvail slotsAvail hrt hm; apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [privateKeyCalculateAgreementSpec, PrivateKeyAt, PublicKeyAt]; sym_open_inv as ⟨hx8, hx0, hx1, hsret24, hphys, hslots, hsk32, hpk32⟩; subst hx8 hx0 hx1; have hsk_len : sk.bytes.toList.length = 32 := sk.bytes.toList_length; have hpk_len : pk.bytes.toList.length = 32 := pk.bytes.toList_length; rcases list_len32_expand hsk_len with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, hsk_eq⟩; rw [hsk_eq]; sym_stack_alloc 160; stack_frame split (rb.sp - 160#64) [32, 32, 32, 32, 16, 8, 8]; refine reaches_mat_uninit (rb.sp - 160#64) 32 (by sep_cancel; exact Entails.rfl) fun st0 hst0 => ?_; rcases list_len32_expand hst0 with ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, rfl⟩; sym_chunk_steps (latch := false) to 0x30; norm_slice; sym_chunk_steps (latch := false) to 0x44; norm_slice; sym_chunk_steps (latch := false) to 0x4c; norm_slice; sym_chunk_steps (latch := false) to 0x54; norm_slice; rw [leBytes128_pair32 hpk_len]
  have hcl_eq : [s0 &&& 0xf8#8, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, (s31 &&& 0x7f#8) ||| 0x40#8] = clampScalarBytes sk.bytes.toList := by rw [hsk_eq]; rfl
  rw [hcl_eq, ← hsk_eq]
  have hcl_len : (clampScalarBytes sk.bytes.toList).length = 32 := by simp [clampScalarBytes, hsk_len]
  have hdh_call := crypto.x25519_dh_ok (rb.sp - 160#64) (rb.sp - 160#64 + 96#64) (rb.sp - 160#64 + 64#64)
    .full .full (clampScalarBytes sk.bytes.toList) pk.bytes.toList
  have hx1_dh : rb.sp - 160#64 + 128#64 - 32#64 = rb.sp - 160#64 + 96#64 := by bv_omega
  have hb_dh0 : (rb.sp - 160#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hb_dh1 : (rb.sp - 160#64 + 96#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hb_dh2 : (rb.sp - 160#64 + 64#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hb_ct0 : (rb.sp - 160#64 + 32#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hx1_ct := adrp_add_lo12 (pl.atomAddr cst32Atom.id); sym_call hdh_call; rw [x25519_clampScalarBytes hsk_len pk.bytes.toList]; have hdh_eq : x25519 sk.bytes.toList pk.bytes.toList = (x25519Ref sk.bytes pk.bytes).toList := rfl; rw [hdh_eq]; dsimp only [CurveAgreementResultOwn]; have hdh_len : (x25519Ref sk.bytes pk.bytes).toList.length = 32 := (x25519Ref sk.bytes pk.bytes).toList_length
  generalize (x25519Ref sk.bytes pk.bytes).toList = dhBytes at hdh_len ⊢
  sym_steps; rw [leBytes128_pair32 hdh_len]; have hsh_drop := crypto.x25519_shared_drop_ok (rb.sp - 160#64 + 64#64) dhBytes; sym_call hsh_drop; sym_steps; have hct_call := ct_eq_32_zero_atom_ok (rb.sp - 160#64 + 32#64) .full dhBytes hpl hcode_ct hro hbb; sym_call hct_call; sym_open_inv as ⟨hct_ret⟩; have hst_drop := crypto.x25519_static_drop_ok (rb.sp - 160#64) (clampScalarBytes sk.bytes.toList); sym_steps; sym_branch hzero_br
  · have hdh_nz : (dhBytes == List.replicate 32 0#8) = false := by
      cases h : (dhBytes == List.replicate 32 0#8); · rfl
      · exfalso; have h' : (dhBytes == [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) = true := h; simp only [h'] at hct_ret; simp [hct_ret] at hzero_br
    rw [hdh_nz]; sym_call hshim; sym_steps
    have hpure_alloc : 1 ≤ (32#64 : BitVec 64).toNat ∧ (32#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧ (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (32#64 : BitVec 64).toNat ∧ mallocPhysCost (32#64 : BitVec 64).toNat ≤ physAvail ∧ mallocSlotsCost (32#64 : BitVec 64).toNat ≤ slotsAvail :=
      ⟨by decide, by decide, by decide, by decide, hphys, hslots⟩
    sym_call halloc; sym_open_inv as ⟨hbuf_ne, _, _, hbuf_bnd⟩
    let allocPtr := rb_ret.x0
    have halloc_ne : allocPtr ≠ 0#64 := hbuf_ne; sym_branch hoom
    · exfalso; simp [hbuf_ne] at hoom
    · have h32n : (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 := rfl; rw [h32n] at hbuf_bnd ⊢
      have halloc_bnd : allocPtr.toNat + 32 ≤ 2 ^ 64 := hbuf_bnd; rw [ptsToUninit_add (addr := rb.x8) (m := 8) (n := 16) (by decide)]; sym_steps; have h32w : BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 := rfl; rw [leBytes128_pair32 hdh_len, h32w]
      have hstp_box : ∀ b : BitVec 64, ptsTo (rb.x8 + 8#64) .full (leBytes64 b ++ leBytes64 32#64) = (ptsToU64 (rb.x8 + 8#64) .full b ∗ ptsToU64 (rb.x8 + 16#64) .full 32#64) := fun b => by
        rw [ptsTo_append (by simp at hsret24 ⊢; try bv_omega)]; simp only [len_leBytes64, BitVec.add_assoc]; rfl
      rw [hstp_box]
      have hpure_st : rb.sp - 160#64 = rb.sp - 160#64 ∧ (clampScalarBytes sk.bytes.toList).length = 32 ∧ (rb.sp - 160#64).toNat + 32 ≤ 2 ^ 64 := ⟨rfl, hcl_len, by bv_omega⟩
      sym_call hst_drop; sym_steps; have hu1 := ptsTo_uninit_of_full (rb.sp - 160#64 + 32#64) dhBytes; have hu2 := ptsTo_uninit_of_full (rb.sp - 160#64 + 96#64) pk.bytes.toList; rw [hdh_len] at hu1; rw [hpk_len] at hu2; sep_rw [hu1]; sep_rw [hu2]; stack_frame join (rb.sp - 160#64); sym_stack_free; sym_ret
      refine Entails.trans ?_ (Carbon.bupd_intro _); dsimp only [RustBoxSliceOwn, ptsToU64]; (try simp only [BitVec.add_assoc]); sep_cancel; refine Entails.trans ?_ (sepExists_intro _ allocPtr); dsimp only [allocPtr]; simp only [hdh_len, show ¬(32 = 0) by decide, ↓reduceIte]
      sep_cancel; all_goals (try repeat' apply And.intro); all_goals ((try assumption); (try exact halloc_ne); (try exact halloc_bnd); (try rfl); (try simp only [List.length_cons, List.length_nil, hdh_len]); (try omega); (try bv_omega); (try decide))
  · have hdh_z : (dhBytes == List.replicate 32 0#8) = true := by
      cases h : (dhBytes == List.replicate 32 0#8)
      · exfalso; have h' : (dhBytes == [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) = false := h; simp only [h'] at hct_ret; simp [hct_ret] at hzero_br
      · rfl
    rw [hdh_z]; rw [ptsToUninit_add (addr := rb.x8) (m := 8) (n := 16) (by decide), ptsToUninit_add (addr := rb.x8 + 8#64) (m := 1) (n := 15) (by decide)]; simp only [BitVec.add_assoc]; refine reaches_mat_uninit (rb.x8 + 9#64) 15 (by sep_cancel; exact Entails.rfl) fun pad15 hpad15 => ?_; sym_steps; have h3b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)) = 3#8 := rfl; have h1w : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl; rw [h3b, h1w]; have hjoin16 : (ptsTo (rb.x8 + 8#64) .full [3#8] ∗ ptsTo (rb.x8 + 9#64) .full pad15) = ptsTo (rb.x8 + 8#64) .full (3#8 :: pad15) := (by change _ = ptsTo (rb.x8 + 8#64) .full ([3#8] ++ pad15); rw [ptsTo_append (by simp [hpad15] at hsret24 ⊢; try bv_omega)]; simp only [List.length_singleton, BitVec.add_assoc]; (try rfl)); sep_rw [Entails.of_eq hjoin16]
    have hpure_st : rb.sp - 160#64 = rb.sp - 160#64 ∧ (clampScalarBytes sk.bytes.toList).length = 32 ∧ (rb.sp - 160#64).toNat + 32 ≤ 2 ^ 64 := ⟨rfl, hcl_len, by bv_omega⟩
    sym_call hst_drop; sym_steps; have hu1 := ptsTo_uninit_of_full (rb.sp - 160#64 + 32#64) dhBytes; have hu2 := ptsTo_uninit_of_full (rb.sp - 160#64 + 96#64) pk.bytes.toList; rw [hdh_len] at hu1; rw [hpk_len] at hu2; sep_rw [hu1]; sep_rw [hu2]; stack_frame join (rb.sp - 160#64); sym_stack_free; sym_ret
    refine Entails.trans ?_ (Carbon.bupd_intro _); sep_cancel; refine Entails.trans ?_ (sepExists_intro _ pad15); sep_cancel; all_goals (try repeat' apply And.intro); all_goals ((try assumption); (try exact hbuf_ne); (try rfl); (try simp only [List.length_cons, List.length_nil, hdh_len]); (try omega); (try bv_omega); (try decide))
theorem private_key_calculate_agreement_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp} {F : ShaCompress} {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)} (m : MallocngIface onExit pl) (sretPtr skPtr pkPtr : BitVec 64) (dqSk dqPk : Dfrac) (sk : PrivateKey) (pk : PublicKey) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl) (crypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) : AbiCallOk onExit (pl.symAddr privateKeyCalculateAgreementSym) ctx (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr dqSk dqPk sk pk physAvail slotsAvail) := by
  rw [show pl.symAddr privateKeyCalculateAgreementSym = _ from hpl.sym_36]; exact private_key_calculate_agreement_atom_ok m sretPtr skPtr pkPtr dqSk dqPk sk pk physAvail slotsAvail
    hpl rt crypto hcore hro hrt hm hbb
@[expose] def curveKeyPairDecode (pubBs privBs : List (BitVec 8)) : Except SignalProtocolError KeyPair :=
  match PublicKey.deserialize pubBs with
  | .error err => .error err
  | .ok pk =>
    if h : privBs.length = 32 then
      .ok ⟨pk, ⟨⟨clampScalarBytes privBs, by simp [clampScalarBytes, h]⟩⟩⟩
    else .error (.badKeyLength privBs.length)
@[expose] def CurveKeyPairResultOwn (sretPtr : BitVec 64) (dq : Dfrac) (res : Except SignalProtocolError KeyPair) : SepProp :=
  match res with
  | .ok kp => ∃ₛ pad7 : List (BitVec 8), ⌜sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗ ptsToU8 sretPtr dq 0#8 ∗ KeyPairAt (sretPtr + 1#64) dq kp ∗ ptsTo (sretPtr + 65#64) dq pad7
  | .error .noKeyTypeIdentifier => ∃ₛ pad7 : List (BitVec 8), ∃ₛ tail48 : List (BitVec 8), ⌜sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail48.length = 48⌝ ∗ ptsToU8 sretPtr dq 1#8 ∗ ptsTo (sretPtr + 1#64) dq pad7 ∗ ptsToU64 (sretPtr + 8#64) dq 0#64 ∗ ptsToU64 (sretPtr + 16#64) dq 0#64 ∗ ptsTo (sretPtr + 24#64) dq tail48
  | .error (.badKeyType t) => ∃ₛ pad7 : List (BitVec 8), ∃ₛ tail48 : List (BitVec 8), ∃ₛ extra : BitVec 64, ⌜sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail48.length = 48⌝ ∗ ptsToU8 sretPtr dq 1#8 ∗ ptsTo (sretPtr + 1#64) dq pad7 ∗ ptsToU64 (sretPtr + 8#64) dq (1#64 ||| (t.zeroExtend 64 <<< 8)) ∗ ptsToU64 (sretPtr + 16#64) dq extra ∗ ptsTo (sretPtr + 24#64) dq tail48
  | .error (.badKeyLength n) => ∃ₛ pad7 : List (BitVec 8), ∃ₛ pad7b : List (BitVec 8), ∃ₛ tail48 : List (BitVec 8), ⌜sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ pad7b.length = 7 ∧ tail48.length = 48⌝ ∗ ptsToU8 sretPtr dq 1#8 ∗ ptsTo (sretPtr + 1#64) dq pad7 ∗ ptsTo (sretPtr + 8#64) dq (2#8 :: pad7b) ∗ ptsToU64 (sretPtr + 16#64) dq (BitVec.ofNat 64 n) ∗ ptsTo (sretPtr + 24#64) dq tail48
  | .error _ => ⌜False⌝
@[expose] def curveKeyPairFromPubPrivSpec (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) : AbiSpec := { stackNeed := (192), pre := (fun rb => ⌜rb.x8 = sretPtr ∧ rb.x0 = pubPtr ∧ rb.x1 = BitVec.ofNat 64 pubBs.length ∧ rb.x2 = privPtr ∧ rb.x3 = BitVec.ofNat 64 privBs.length ∧ pubBs.length < 2 ^ 63 ∧ privBs.length < 2 ^ 63 ∧ sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ pubPtr.toNat + pubBs.length ≤ 2 ^ 64 ∧ privPtr.toNat + privBs.length ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 72 ∗ ptsTo pubPtr dqPub pubBs ∗ ptsTo privPtr dqPriv privBs), post := (fun _ _ => CurveKeyPairResultOwn sretPtr .full (curveKeyPairDecode pubBs privBs) ∗ ptsTo pubPtr dqPub pubBs ∗ ptsTo privPtr dqPriv privBs) }
theorem curveKeyPairFromPubPrivSpec_frameX16 (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) : (curveKeyPairFromPubPrivSpec sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem curveKeyPairFromPubPrivSpec_frameX30 (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) : (curveKeyPairFromPubPrivSpec sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
private theorem uninit_72_err {p : BitVec 64} : ptsToUninit p 72 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 7 ∗ ptsToUninit (p + 8#64) 16 ∗ ptsToUninit (p + 24#64) 48) := by rw [ptsToUninit_add (addr := p) (m := 1) (n := 71) (by decide), ptsToUninit_add (addr := p + 1#64) (m := 7) (n := 64) (by decide), ptsToUninit_add (addr := p + 1#64 + 7#64) (m := 16) (n := 48) (by decide)]; simp only [BitVec.add_assoc]; rfl
private theorem uninit_72_err_priv {p : BitVec 64} : ptsToUninit p 72 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 7 ∗ ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 7 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 48) := by rw [ptsToUninit_add (addr := p) (m := 1) (n := 71) (by decide), ptsToUninit_add (addr := p + 1#64) (m := 7) (n := 64) (by decide), ptsToUninit_add (addr := p + 1#64 + 7#64) (m := 1) (n := 63) (by decide), ptsToUninit_add (addr := p + 1#64 + 7#64 + 1#64) (m := 7) (n := 56) (by decide), ptsToUninit_add (addr := p + 1#64 + 7#64 + 1#64 + 7#64) (m := 8) (n := 48) (by decide)]; simp only [BitVec.add_assoc]; rfl
private theorem code_kp {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ ProtocolCoreCtx pl) : ctx ⊢ CodeAtomLoaded rNvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB5_7KeyPair23from_public_and_privateAtom pl := Entails.trans h (by unfold ProtocolCoreCtx; sep_cancel)
private theorem clamp32_eq (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 s28 s29 s30 s31 : BitVec 8) : clampScalarBytes [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31] = [s0 &&& 0xf8#8, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, (s31 &&& 0x7f#8) ||| 0x40#8] := rfl
private theorem kp_pub_split {p : BitVec 64} {dq : Dfrac} {rest : List (BitVec 8)} (h32 : 32 ≤ rest.length) (hbnd : p.toNat + (djbType :: rest).length ≤ 2 ^ 64) : ptsTo p dq (djbType :: rest) = (ptsTo p dq (djbType :: rest.take 32) ∗ ptsTo (p + 33#64) dq (rest.drop 32)) := by
  have l33 : (djbType :: rest.take 32).length = 33 := by simp [h32]
  conv => lhs; rw [show (djbType :: rest) = (djbType :: rest.take 32) ++ rest.drop 32 by simp [List.cons_append, List.take_append_drop]]
  rw [ptsTo_append (by simp [l33] at hbnd ⊢; omega), l33]
private theorem uninit_72_kp_ok {p : BitVec 64} : ptsToUninit p 72 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 32 ∗ ptsToUninit (p + 33#64) 32 ∗ ptsToUninit (p + 65#64) 7) := by rw [ptsToUninit_add (addr := p) (m := 1) (n := 71) (by decide), ptsToUninit_add (addr := p + 1#64) (m := 32) (n := 39) (by decide), ptsToUninit_add (addr := p + 1#64 + 32#64) (m := 32) (n := 7) (by decide)]; simp only [BitVec.add_assoc]; rfl
private theorem list_len1_expand {bs : List (BitVec 8)} (h : bs.length = 1) : ∃ b0, bs = [b0] := by
  rcases bs with _ | ⟨b0, _ | _⟩ <;> try (exfalso; simp at h; done)
  exact ⟨b0, rfl⟩
private theorem uninit_192_join {p : BitVec 64} : (ptsToUninit p 128 ∗ ptsToUninit (p + 128#64) 16 ∗ ptsToUninit (p + 144#64) 8 ∗ ptsToUninit (p + 152#64) 8 ∗ ptsToUninit (p + 160#64) 16 ∗ ptsToUninit (p + 176#64) 16) = ptsToUninit p 192 := by
  symm
  rw [ptsToUninit_add (addr := p) (m := 128) (n := 64) (by decide), ptsToUninit_add (addr := p + 128#64) (m := 16) (n := 48) (by decide), ptsToUninit_add (addr := p + 128#64 + 16#64) (m := 8) (n := 40) (by decide), ptsToUninit_add (addr := p + 128#64 + 16#64 + 8#64) (m := 8) (n := 32) (by decide), ptsToUninit_add (addr := p + 128#64 + 16#64 + 8#64 + 8#64) (m := 16) (n := 16) (by decide)]; simp only [BitVec.add_assoc]; rfl
private theorem intro_cur_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp} (hsplit : P ⊢ regsOwn r ∗ R) (hk : ∀ r0 : MachineRegs, r0 = r → Reaches onExit pc (regsOwn r ∗ R) post) : Reaches onExit pc P post := Reaches.mono_pre hsplit (hk r rfl)
set_option maxHeartbeats 400000 in
private theorem kp_tail_138 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (rb r : MachineRegs) (dqPub dqPriv : Dfrac) (rest : List (BitVec 8)) (oz : BitVec 8) (pad7 : List (BitVec 8)) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 s28 s29 s30 s31 : BitVec 8) (ob1 ob2 ob3 ob4 ob7 ob8 ob9 ob10 ob11 ob12 ob13 ob14 ob15 ob16 ob17 ob18 ob19 ob20 ob21 ob22 ob23 ob24 ob25 ob26 ob27 ob28 ob29 ob30 ob31 : BitVec 8) (hsp16 : rb.sp.toNat % 16 = 0) (hsp192 : 192 ≤ rb.sp.toNat) (hsret72 : rb.x8.toNat + 72 ≤ 2 ^ 64) (hpad7 : pad7.length = 7) (hd8 : r.simd.v8.truncate 64 = rb.simd.v8.truncate 64) (hd9 : r.simd.v9.truncate 64 = rb.simd.v9.truncate 64) (hd10 : r.simd.v10.truncate 64 = rb.simd.v10.truncate 64) (hd11 : r.simd.v11.truncate 64 = rb.simd.v11.truncate 64) (hd12 : r.simd.v12.truncate 64 = rb.simd.v12.truncate 64) (hd13 : r.simd.v13.truncate 64 = rb.simd.v13.truncate 64) (hd14 : r.simd.v14.truncate 64 = rb.simd.v14.truncate 64) (hd15 : r.simd.v15.truncate 64 = rb.simd.v15.truncate 64) (hcore : ctx ⊢ ProtocolCoreCtx pl) : let privBs := [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31]; let clamped := [s0 &&& 0xf8#8, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, (s31 &&& 0x7f#8) ||| 0x40#8]; let r' : MachineRegs := { r with sp := rb.sp - 192#64, x2 := rb.x2, x8 := rb.x8, x9 := 0#64, x10 := BitVec.zeroExtend 64 (Arm64.word32OfBytesLE [s1, s2, s3, s4] 0), x11 := BitVec.zeroExtend 64 s31, x12 := BitVec.zeroExtend 64 s7, x13 := BitVec.zeroExtend 64 (BitVec.truncate 32 64#64), x24 := rb.x24, x25 := rb.x25, x26 := rb.x26, x27 := rb.x27, x28 := rb.x28 };
    Reaches onExit (pl.atomAddr rNvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB5_7KeyPair23from_public_and_privateAtom.id + 312#64)
      (ctx ∗ regsOwn r' ∗ StackBelow (rb.sp - 192#64) 0 ∗ ptsToUninit (rb.sp - 192#64) 128 ∗ ptsTo (rb.sp - 192#64 + 128#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗ ptsTo (rb.sp - 192#64 + 144#64) .full (leBytes64 rb.x23) ∗ ptsToUninit (rb.sp - 192#64 + 152#64) 8 ∗ ptsTo (rb.sp - 192#64 + 160#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗ ptsTo (rb.sp - 192#64 + 176#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗ ptsTo rb.x8 .full [oz] ∗ ptsTo (rb.x8 + 1#64) .full (rest.take 32) ∗ ptsTo (rb.x8 + 33#64) .full [s0 &&& 0xf8#8, ob1, ob2, ob3, ob4, s5, s6, ob7, ob8, ob9, ob10, ob11, ob12, ob13, ob14, ob15, ob16, ob17, ob18, ob19, ob20, ob21, ob22, ob23, ob24, ob25, ob26, ob27, ob28, ob29, ob30, ob31] ∗ ptsTo (rb.x8 + 65#64) .full pad7 ∗ ptsTo rb.x0 dqPub (djbType :: rest) ∗ ptsTo rb.x2 dqPriv privBs)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 192 ∗ ((∃ₛ pad7' : List (BitVec 8), ⌜rb.x8.toNat + 72 ≤ 2 ^ 64 ∧ pad7'.length = 7⌝ ∗ ptsToU8 rb.x8 .full 0#8 ∗ (⌜(rb.x8 + 1#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ (⌜(rb.x8 + 1#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (rb.x8 + 1#64) .full (rest.take 32)) ∗ ⌜(rb.x8 + 1#64 + 32#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (rb.x8 + 1#64 + 32#64) .full clamped) ∗
          ptsTo (rb.x8 + 65#64) .full pad7') ∗ ptsTo rb.x0 dqPub (djbType :: rest) ∗ ptsTo rb.x2 dqPriv privBs)) := by
  intro privBs clamped r'; have hcode := code_kp hcore; dsimp only [privBs, r']; have hsp_sub_al : (rb.sp - 192#64).toNat % 16 = 0 := (by rw [BitVec.toNat_sub_of_le hsp192]; change (rb.sp.toNat - 192) % 16 = 0; omega); sym_chunk_steps (latch := false) to 0x140; norm_slice; sym_chunk_steps (latch := false) to 0x14c; norm_slice; sym_chunk_steps (latch := false) to 0x154; norm_slice; sym_chunk_steps (latch := false) to 0x158; norm_slice; sym_chunk_steps (latch := false) to 0x15c; norm_slice; sym_chunk_steps (latch := false) to 0x160; norm_slice; sym_chunk_steps (latch := false) to 0x19c; norm_slice; refine reaches_demote_at (rb.sp - 192#64 + 128#64) 16 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_demote_at (rb.sp - 192#64 + 144#64) 8 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_demote_at (rb.sp - 192#64 + 160#64) 16 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_demote_at (rb.sp - 192#64 + 176#64) 16 (by sep_cancel; exact Entails.rfl) rfl ?_; refine Reaches.mono_pre
    (by rw [← uninit_192_join (p := rb.sp - 192#64)]; sep_cancel; exact Entails.rfl)
    (Carbon.Reaches.free_stack_frame_uninit_eq (sp := rb.sp) (rem := 0) (frame := 192) (capOut := 192) hsp192 rfl ?_)
  (try have hadd192 : rb.sp - 192#64 + 192#64 = rb.sp := by bv_omega; rw [hadd192])
  sym_ret
  (try exact { sp_eq := rfl, x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
               x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, d8_eq := hd8, d9_eq := hd9, d10_eq := hd10,
               d11_eq := hd11, d12_eq := hd12, d13_eq := hd13, d14_eq := hd14, d15_eq := hd15 })
  refine Entails.trans ?_ (Carbon.bupd_intro _); dsimp only [ptsToU8, clamped]; (try simp only [BitVec.add_assoc]); sep_cancel; refine Entails.trans ?_ (sepExists_intro _ pad7); refine pure_sepConj_intro_left ⟨by omega, hpad7⟩ ?_; sep_cancel; all_goals bv_omega
set_option maxHeartbeats 400000 in
private theorem curve_key_pair_ok_eq33 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (rest privBs : List (BitVec 8)) (h32_eq : rest.length = 32) (hp32 : privBs.length = 32) (hcore : ctx ⊢ ProtocolCoreCtx pl) : AbiCallOk onExit (pl.atomAddr rNvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB5_7KeyPair23from_public_and_privateAtom.id) ctx (curveKeyPairFromPubPrivSpec sretPtr pubPtr privPtr dqPub dqPriv (djbType :: rest) privBs) := by
  have hcode := code_kp hcore
  have h32 : 32 ≤ rest.length := by omega
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [curveKeyPairFromPubPrivSpec]
  have hdec : curveKeyPairDecode (djbType :: rest) privBs = .ok ⟨⟨⟨rest.take 32, by simp [List.length_take, Nat.min_eq_left h32]⟩⟩, ⟨⟨clampScalarBytes privBs, by simp [clampScalarBytes, hp32]⟩⟩⟩ := (by simp [curveKeyPairDecode, PublicKey.deserialize, h32, hp32])
  rw [hdec]; dsimp only [CurveKeyPairResultOwn, KeyPairAt, PublicKeyAt, PrivateKeyAt, List.Vector.toList_mk]; rcases list_len32_expand hp32 with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, rfl⟩; rw [clamp32_eq]; sym_open_inv as ⟨hx8, hx0, hx1, hx2, hx3, hpub63, hpriv63, hsret72, hpub_bnd, hpriv_bnd⟩; subst hx8 hx0 hx2; sym_stack_alloc 192; stack_frame split (rb.sp - 192#64) [128, 16, 8, 8, 16, 16]
  have hx1_eq : rb.x1 = 33#64 := by rw [hx1, List.length_cons, h32_eq]
  have l33 : (djbType :: rest.take 32).length = 33 := by simp [h32]
  sep_rw [Entails.of_eq (kp_pub_split h32 hpub_bnd)]; sep_rw [Entails.of_eq uninit_72_kp_ok]; rcases list_len32_expand (bs := rest.take 32) (by simp [h32]) with ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, hrt⟩
  have hpub_con : ptsTo rb.x0 dqPub (djbType :: rest.take 32) = ptsTo rb.x0 dqPub (5#8 :: [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31]) := by rw [hrt]; rfl
  sep_rw [Entails.of_eq hpub_con]; refine reaches_mat_uninit (rb.x8 + 65#64) 7 (by sep_cancel; exact Entails.rfl) fun pad7 hpad7 => ?_; refine reaches_mat_uninit rb.x8 1 (by sep_cancel; exact Entails.rfl) fun out1 hout1 => ?_; rcases list_len1_expand hout1 with ⟨oz, rfl⟩; refine reaches_mat_uninit (rb.x8 + 1#64) 32 (by sep_cancel; exact Entails.rfl) fun outPub houtPub => ?_; rcases list_len32_expand houtPub with ⟨oa0, oa1, oa2, oa3, oa4, oa5, oa6, oa7, oa8, oa9, oa10, oa11, oa12, oa13, oa14, oa15, oa16, oa17, oa18, oa19, oa20, oa21, oa22, oa23, oa24, oa25, oa26, oa27, oa28, oa29, oa30, oa31, rfl⟩; refine reaches_mat_uninit (rb.x8 + 33#64) 32 (by sep_cancel; exact Entails.rfl) fun outPriv houtPriv => ?_; rcases list_len32_expand houtPriv with ⟨ob0, ob1, ob2, ob3, ob4, ob5, ob6, ob7, ob8, ob9, ob10, ob11, ob12, ob13, ob14, ob15, ob16, ob17, ob18, ob19, ob20, ob21, ob22, ob23, ob24, ob25, ob26, ob27, ob28, ob29, ob30, ob31, rfl⟩; sym_steps; sym_branch hcbz
  · exfalso; rw [hx1_eq] at hcbz; exact absurd hcbz (by decide)
  · sym_steps; sym_branch hhs
    · exfalso; rw [hx1_eq] at hhs; exact absurd hhs (by decide)
    · sym_branch hcbz9
      · sym_steps; sym_branch hne32
        · exfalso; simp [hx3] at hne32
        · sym_chunk_steps (latch := false) to 0x104; norm_slice; sym_chunk_steps (latch := false) to 0x10c; norm_slice; sym_chunk_steps (latch := false) to 0x114; norm_slice; sym_chunk_steps (latch := false) to 0x120; norm_slice; sym_chunk_steps (latch := false) to 0x128; norm_slice; sym_chunk_steps (latch := false) to 0x130; norm_slice; sym_chunk_steps (latch := false) to 0x138; norm_slice; sep_rw [Entails.of_eq hpub_con.symm]; sep_rw [Entails.of_eq (kp_pub_split h32 hpub_bnd).symm]
          have h1 : ptsTo (rb.x8 + 1#64) .full [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31] = ptsTo (rb.x8 + 1#64) .full (rest.take 32) := by rw [hrt]
          sep_rw [Entails.of_eq h1]; refine intro_cur_regs (by sep_cancel; exact Entails.rfl) fun rCur hrCur => ?_
          have hk := kp_tail_138 (onExit := onExit) rb rCur dqPub dqPriv rest oz pad7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 s28 s29 s30 s31 ob1 ob2 ob3 ob4 ob7 ob8 ob9 ob10 ob11 ob12 ob13 ob14 ob15 ob16 ob17 ob18 ob19 ob20 ob21 ob22 ob23 ob24 ob25 ob26 ob27 ob28 ob29 ob30 ob31 _hsp (by bv_omega) hsret72 hpad7 (by subst hrCur; rfl) (by subst hrCur; rfl) (by subst hrCur; rfl) (by subst hrCur; rfl) (by subst hrCur; rfl) (by subst hrCur; rfl) (by subst hrCur; rfl) (by subst hrCur; rfl) hcore; subst hrCur; dsimp only at hk; refine Reaches.mono_pre ?_ hk; sep_cancel
      · exfalso; rw [hx1_eq] at hcbz9; revert hcbz9; decide
set_option maxHeartbeats 400000 in
private theorem curve_key_pair_ok_gt33 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (rest privBs : List (BitVec 8)) (h32_gt : 32 < rest.length) (hp32 : privBs.length = 32) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0) (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) : AbiCallOk onExit (pl.atomAddr rNvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB5_7KeyPair23from_public_and_privateAtom.id) ctx (curveKeyPairFromPubPrivSpec sretPtr pubPtr privPtr dqPub dqPriv (djbType :: rest) privBs) := by
  have hcode := code_kp hcore
  have h32 : 32 ≤ rest.length := by omega
  have hlog_align' : (pl.symAddr "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER").toNat % 8 = 0 := hlog_align; have hlog_bnd' : (pl.symAddr "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER").toNat + 8 ≤ 2 ^ 64 := hlog_bnd; have hlog_pts : ctx ⊢ ptsTo (pl.symAddr "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER") .discarded (leBytes64 0#64) := hlog; apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [curveKeyPairFromPubPrivSpec]
  have hdec : curveKeyPairDecode (djbType :: rest) privBs = .ok ⟨⟨⟨rest.take 32, by simp [List.length_take, Nat.min_eq_left h32]⟩⟩, ⟨⟨clampScalarBytes privBs, by simp [clampScalarBytes, hp32]⟩⟩⟩ := (by simp [curveKeyPairDecode, PublicKey.deserialize, h32, hp32])
  rw [hdec]; dsimp only [CurveKeyPairResultOwn, KeyPairAt, PublicKeyAt, PrivateKeyAt, List.Vector.toList_mk]; rcases list_len32_expand hp32 with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, rfl⟩; rw [clamp32_eq]; sym_open_inv as ⟨hx8, hx0, hx1, hx2, hx3, hpub63, hpriv63, hsret72, hpub_bnd, hpriv_bnd⟩; subst hx8 hx0 hx2; sym_stack_alloc 192; stack_frame split (rb.sp - 192#64) [128, 16, 8, 8, 16, 16]
  have hlen_pos : 0 < (djbType :: rest).length := by simp
  have hx1_ne : BitVec.ofNat 64 (djbType :: rest).length ≠ 0#64 := ofNat64_ne_zero hlen_pos (by omega)
  have hlt63 : rest.length < 2 ^ 63 := by simp at hpub63; omega
  have hx1_nat : rb.x1.toNat = rest.length + 1 := (by rw [hx1, List.length_cons, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have l33 : (djbType :: rest.take 32).length = 33 := by simp [h32]
  sep_rw [Entails.of_eq (kp_pub_split h32 hpub_bnd)]; sep_rw [Entails.of_eq uninit_72_kp_ok]; rcases list_len32_expand (bs := rest.take 32) (by simp [h32]) with ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, hrt⟩
  have hpub_con : ptsTo rb.x0 dqPub (djbType :: rest.take 32) = ptsTo rb.x0 dqPub (5#8 :: [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31]) := by rw [hrt]; rfl
  sep_rw [Entails.of_eq hpub_con]; refine reaches_mat_uninit (rb.x8 + 65#64) 7 (by sep_cancel; exact Entails.rfl) fun pad7 hpad7 => ?_; refine reaches_mat_uninit rb.x8 1 (by sep_cancel; exact Entails.rfl) fun out1 hout1 => ?_; rcases list_len1_expand hout1 with ⟨oz, rfl⟩; refine reaches_mat_uninit (rb.x8 + 1#64) 32 (by sep_cancel; exact Entails.rfl) fun outPub houtPub => ?_; rcases list_len32_expand houtPub with ⟨oa0, oa1, oa2, oa3, oa4, oa5, oa6, oa7, oa8, oa9, oa10, oa11, oa12, oa13, oa14, oa15, oa16, oa17, oa18, oa19, oa20, oa21, oa22, oa23, oa24, oa25, oa26, oa27, oa28, oa29, oa30, oa31, rfl⟩; refine reaches_mat_uninit (rb.x8 + 33#64) 32 (by sep_cancel; exact Entails.rfl) fun outPriv houtPriv => ?_; rcases list_len32_expand houtPriv with ⟨ob0, ob1, ob2, ob3, ob4, ob5, ob6, ob7, ob8, ob9, ob10, ob11, ob12, ob13, ob14, ob15, ob16, ob17, ob18, ob19, ob20, ob21, ob22, ob23, ob24, ob25, ob26, ob27, ob28, ob29, ob30, ob31, rfl⟩; sym_steps; sym_branch hcbz
  · exfalso; simp [hx1] at hcbz; exact hx1_ne hcbz
  · sym_steps; sym_branch hhs
    · exfalso; simp [hx1] at hhs; omega
    · sym_branch hcbz9
      · exfalso
        have heq33 : rb.x1 = 33#64 := by clear hx1; simp at hcbz9; bv_omega
        have hv : rb.x1.toNat = 33 := by rw [heq33]; rfl
        omega
      · sym_step; apply Carbon.Reaches.with_ctx_ptsTo_discarded hlog_pts; sym_step
        apply Carbon.Reaches.drop_discarded_after_regs; sym_steps
        sym_branch hne32
        · exfalso; simp [hx3] at hne32
        · sym_chunk_steps (latch := false) to 0x104; norm_slice; sym_chunk_steps (latch := false) to 0x10c; norm_slice; sym_chunk_steps (latch := false) to 0x114; norm_slice; sym_chunk_steps (latch := false) to 0x120; norm_slice; sym_chunk_steps (latch := false) to 0x128; norm_slice; sym_chunk_steps (latch := false) to 0x130; norm_slice; sym_chunk_steps (latch := false) to 0x138; norm_slice; sep_rw [Entails.of_eq hpub_con.symm]; sep_rw [Entails.of_eq (kp_pub_split h32 hpub_bnd).symm]
          have h1 : ptsTo (rb.x8 + 1#64) .full [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31] = ptsTo (rb.x8 + 1#64) .full (rest.take 32) := by rw [hrt]
          sep_rw [Entails.of_eq h1]; refine intro_cur_regs (by sep_cancel; exact Entails.rfl) fun rCur hrCur => ?_
          have hk := kp_tail_138 (onExit := onExit) rb rCur dqPub dqPriv rest oz pad7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 s28 s29 s30 s31 ob1 ob2 ob3 ob4 ob7 ob8 ob9 ob10 ob11 ob12 ob13 ob14 ob15 ob16 ob17 ob18 ob19 ob20 ob21 ob22 ob23 ob24 ob25 ob26 ob27 ob28 ob29 ob30 ob31 _hsp (by bv_omega) hsret72 hpad7 (by subst hrCur; rfl) (by subst hrCur; rfl) (by subst hrCur; rfl) (by subst hrCur; rfl) (by subst hrCur; rfl) (by subst hrCur; rfl) (by subst hrCur; rfl) (by subst hrCur; rfl) hcore; subst hrCur; dsimp only at hk; refine Reaches.mono_pre ?_ hk; sep_cancel
private theorem curve_key_pair_ok_case {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (rest privBs : List (BitVec 8)) (h32 : 32 ≤ rest.length) (hp32 : privBs.length = 32) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0) (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) : AbiCallOk onExit (pl.atomAddr rNvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB5_7KeyPair23from_public_and_privateAtom.id) ctx (curveKeyPairFromPubPrivSpec sretPtr pubPtr privPtr dqPub dqPriv (djbType :: rest) privBs) := by
  rcases Nat.eq_or_lt_of_le h32 with h | h
  · exact curve_key_pair_ok_eq33 sretPtr pubPtr privPtr dqPub dqPriv rest privBs h.symm hp32 hcore
  · exact curve_key_pair_ok_gt33 sretPtr pubPtr privPtr dqPub dqPriv rest privBs h hp32 hcore hlog hlog_align hlog_bnd
set_option maxHeartbeats 400000 in
theorem curve_key_pair_from_public_and_private_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB5_7KeyPair23from_public_and_privateAtom.id)
      ctx (curveKeyPairFromPubPrivSpec sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs) := by
  by_cases h_ok : ∃ rest, pubBs = djbType :: rest ∧ 32 ≤ rest.length ∧ privBs.length = 32
  · rcases h_ok with ⟨rest, rfl, h32, hp32⟩; exact curve_key_pair_ok_case sretPtr pubPtr privPtr dqPub dqPriv rest privBs h32 hp32 hcore hlog hlog_align hlog_bnd
  have hcode := code_kp hcore; have hlog_align' : (pl.symAddr "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER").toNat % 8 = 0 := hlog_align; have hlog_bnd' : (pl.symAddr "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER").toNat + 8 ≤ 2 ^ 64 := hlog_bnd; have hlog_pts : ctx ⊢ ptsTo (pl.symAddr "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER") .discarded (leBytes64 0#64) := hlog; apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [curveKeyPairFromPubPrivSpec]; sym_open_inv as ⟨hx8, hx0, hx1, hx2, hx3, hpub63, hpriv63, hsret72, hpub_bnd, hpriv_bnd⟩; subst hx8 hx0 hx2; sym_stack_alloc 192; stack_frame split (rb.sp - 192#64) [128, 16, 8, 8, 16, 16]; cases pubBs with
  | nil =>
    dsimp only [curveKeyPairDecode, PublicKey.deserialize, CurveKeyPairResultOwn, List.length_nil] at hx1 ⊢
    rw [uninit_72_err]; refine reaches_mat_uninit (rb.x8 + 1#64) 7 (by sep_cancel; exact Entails.rfl) fun pad7 hpad7 => ?_; refine reaches_mat_uninit (rb.x8 + 24#64) 48 (by sep_cancel; exact Entails.rfl) fun tail48 htail48 => ?_; sym_steps; sym_branch hcbz
    · sym_steps; have h1b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := rfl; rw [hx1, h1b]; have hstp : ptsTo (rb.x8 + 8#64) .full (leBytes64 0#64 ++ leBytes64 0#64) = (ptsToU64 (rb.x8 + 8#64) .full 0#64 ∗ ptsToU64 (rb.x8 + 16#64) .full 0#64) := (by rw [ptsTo_append (by simp at hsret72 ⊢; try bv_omega)]; simp only [len_leBytes64, BitVec.add_assoc]; rfl); rw [hstp]; stack_frame join (rb.sp - 192#64); sym_stack_free; sym_ret
      refine Entails.trans ?_ (Carbon.bupd_intro _); sep_cancel; refine Entails.trans ?_ (sepExists_intro _ pad7); refine Entails.trans ?_ (sepExists_intro _ tail48); dsimp only [ptsToU8]; sep_cancel
      (try simp_all); (try omega); (try bv_omega); (try decide)
    · exfalso; simp [hx1] at hcbz
  | cons b0 rest =>
    have hlen_pos : 0 < (b0 :: rest).length := by simp
    have hx1_ne : BitVec.ofNat 64 (b0 :: rest).length ≠ 0#64 := ofNat64_ne_zero hlen_pos (by omega); by_cases hb0 : b0 = djbType
    · subst hb0; by_cases h32 : 32 ≤ rest.length
      · by_cases hp32 : privBs.length = 32
        · exfalso; exact h_ok ⟨rest, rfl, h32, hp32⟩
        · have hdec : curveKeyPairDecode (djbType :: rest) privBs = .error (.badKeyLength privBs.length) := by
            simp [curveKeyPairDecode, PublicKey.deserialize, h32, hp32]
          have hx3_ne32 : BitVec.ofNat 64 privBs.length ≠ 32#64 := by
            intro heq; apply hp32; have ht := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht
          have hcons_pts : ptsTo rb.x0 dqPub (djbType :: rest) = (ptsTo rb.x0 dqPub [5#8] ∗ ptsTo (rb.x0 + 1#64) dqPub rest) := (by change ptsTo rb.x0 dqPub ([5#8] ++ rest) = _; rw [ptsTo_append (by simp at hpub_bnd ⊢; omega)]; rfl); rw [hdec, hcons_pts, uninit_72_err_priv]; dsimp only [CurveKeyPairResultOwn]; refine reaches_mat_uninit (rb.x8 + 1#64) 7 (by sep_cancel; exact Entails.rfl) fun pad7 hpad7 => ?_; refine reaches_mat_uninit (rb.x8 + 9#64) 7 (by sep_cancel; exact Entails.rfl) fun pad7b hpad7b => ?_; refine reaches_mat_uninit (rb.x8 + 24#64) 48 (by sep_cancel; exact Entails.rfl) fun tail48 htail48 => ?_; have hjoin8 : (ptsTo (rb.x8 + 8#64) .full [2#8] ∗ ptsTo (rb.x8 + 9#64) .full pad7b) = ptsTo (rb.x8 + 8#64) .full (2#8 :: pad7b) := (by change _ = ptsTo (rb.x8 + 8#64) .full ([2#8] ++ pad7b); rw [ptsTo_append (by simp [hpad7b] at hsret72 ⊢; try bv_omega)]; simp only [List.length_singleton, BitVec.add_assoc]; (try rfl)); have h1b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := rfl; have h2b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)) = 2#8 := rfl; sym_steps; sym_branch hcbz
          · exfalso; simp [hx1] at hcbz; exact hx1_ne hcbz
          · sym_steps; sym_branch hhs
            · exfalso; have hlt63 : rest.length < 2 ^ 63 := by simp at hpub63; omega
              simp [hx1] at hhs; omega
            · sym_branch hcbz9
              · sym_steps; sym_branch hne32
                · sym_steps; rw [h1b, h2b, hx3]; sep_rw [Entails.of_eq hjoin8]; stack_frame join (rb.sp - 192#64); sym_stack_free; sym_ret
                  refine Entails.trans ?_ (Carbon.bupd_intro _); (try simp only [List.length_singleton, List.drop, BitVec.add_assoc]); sep_cancel; refine Entails.trans ?_ (sepExists_intro _ pad7); refine Entails.trans ?_ (sepExists_intro _ pad7b); refine Entails.trans ?_ (sepExists_intro _ tail48); dsimp only [ptsToU8]; sep_cancel
                  (try simp_all); (try omega); (try bv_omega); (try decide)
                · exfalso; simp [hx3] at hne32; exact hx3_ne32 hne32
              · sym_step; apply Carbon.Reaches.with_ctx_ptsTo_discarded hlog_pts; sym_step
                apply Carbon.Reaches.drop_discarded_after_regs; sym_steps
                sym_branch hne32
                · sym_steps; rw [h1b, h2b, hx3]; sep_rw [Entails.of_eq hjoin8]; stack_frame join (rb.sp - 192#64); sym_stack_free; sym_ret
                  refine Entails.trans ?_ (Carbon.bupd_intro _); (try simp only [List.length_singleton, List.drop, BitVec.add_assoc]); sep_cancel; refine Entails.trans ?_ (sepExists_intro _ pad7); refine Entails.trans ?_ (sepExists_intro _ pad7b); refine Entails.trans ?_ (sepExists_intro _ tail48); dsimp only [ptsToU8]; sep_cancel
                  (try simp_all); (try omega); (try bv_omega); (try decide)
                · exfalso; simp [hx3] at hne32; exact hx3_ne32 hne32
      · have hdec : curveKeyPairDecode (djbType :: rest) privBs = .error (.badKeyLength (rest.length + 1)) := by
          simp [curveKeyPairDecode, PublicKey.deserialize, h32]
        have hcons_pts : ptsTo rb.x0 dqPub (djbType :: rest) = (ptsTo rb.x0 dqPub [5#8] ∗ ptsTo (rb.x0 + 1#64) dqPub rest) := (by change ptsTo rb.x0 dqPub ([5#8] ++ rest) = _; rw [ptsTo_append (by simp at hpub_bnd ⊢; omega)]; rfl); rw [hdec, hcons_pts, uninit_72_err]; dsimp only [CurveKeyPairResultOwn]; refine reaches_mat_uninit (rb.x8 + 1#64) 7 (by sep_cancel; exact Entails.rfl) fun pad7 hpad7 => ?_; refine reaches_mat_uninit (rb.x8 + 24#64) 48 (by sep_cancel; exact Entails.rfl) fun tail48 htail48 => ?_; sym_steps; sym_branch hcbz
        · exfalso; simp [hx1] at hcbz; exact hx1_ne hcbz
        · sym_steps; sym_branch hhs
          · sym_steps; have h1b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := rfl; have h2w : BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 := rfl; rw [h1b, h2w, hx1]
            have hstp : ptsTo (rb.x8 + 8#64) .full (leBytes64 2#64 ++ leBytes64 (BitVec.ofNat 64 (djbType :: rest).length)) = (ptsTo (rb.x8 + 8#64) .full (2#8 :: List.replicate 7 0#8) ∗ ptsToU64 (rb.x8 + 16#64) .full (BitVec.ofNat 64 (rest.length + 1))) := by
              have hle2 : leBytes64 2#64 = 2#8 :: List.replicate 7 0#8 := by decide
              have hlen_eq : (djbType :: rest).length = rest.length + 1 := rfl; rw [hlen_eq, ptsTo_append (by simp at hsret72 ⊢; try bv_omega), hle2]; simp only [List.length_cons, List.length_replicate, BitVec.add_assoc]; rfl
            rw [hstp]; stack_frame join (rb.sp - 192#64); sym_stack_free; sym_ret
            refine Entails.trans ?_ (Carbon.bupd_intro _); (try simp only [List.length_singleton, List.drop, BitVec.add_assoc]); sep_cancel; refine Entails.trans ?_ (sepExists_intro _ pad7); refine Entails.trans ?_ (sepExists_intro _ (List.replicate 7 0#8)); refine Entails.trans ?_ (sepExists_intro _ tail48); dsimp only [ptsToU8]; sep_cancel
            (try simp_all); (try omega); (try bv_omega); (try decide)
          · exfalso; simp [hx1] at hhs; omega
    · have hdec : curveKeyPairDecode (b0 :: rest) privBs = .error (.badKeyType b0) := by
        simp [curveKeyPairDecode, PublicKey.deserialize, hb0]
      have hcons_pts : ptsTo rb.x0 dqPub (b0 :: rest) = (ptsTo rb.x0 dqPub [b0] ∗ ptsTo (rb.x0 + 1#64) dqPub rest) := (by change ptsTo rb.x0 dqPub ([b0] ++ rest) = _; rw [ptsTo_append (by simp at hpub_bnd ⊢; omega)]; rfl); rw [hdec, hcons_pts, uninit_72_err]; dsimp only [CurveKeyPairResultOwn]; refine reaches_mat_uninit (rb.x8 + 1#64) 7 (by sep_cancel; exact Entails.rfl) fun pad7 hpad7 => ?_; refine reaches_mat_uninit (rb.x8 + 24#64) 48 (by sep_cancel; exact Entails.rfl) fun tail48 htail48 => ?_; sym_steps; sym_branch hcbz
      · exfalso; simp [hx1] at hcbz; exact hx1_ne hcbz
      · sym_steps; sym_branch hne5
        · sym_steps; have h1b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := rfl; have h1w : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl; rw [h1b, h1w]
          have hstp : ∀ x : BitVec 64, ptsTo (rb.x8 + 8#64) .full (leBytes64 x ++ leBytes64 rb.x1) = (ptsToU64 (rb.x8 + 8#64) .full x ∗ ptsToU64 (rb.x8 + 16#64) .full rb.x1) := fun x => by
            rw [ptsTo_append (by simp at hsret72 ⊢; try bv_omega)]; simp only [len_leBytes64, BitVec.add_assoc]; rfl
          rw [hstp]; stack_frame join (rb.sp - 192#64); sym_stack_free; sym_ret
          refine Entails.trans ?_ (Carbon.bupd_intro _); (try simp only [List.length_singleton, List.drop, BitVec.add_assoc]); sep_cancel; refine Entails.trans ?_ (sepExists_intro _ pad7); refine Entails.trans ?_ (sepExists_intro _ tail48); refine Entails.trans ?_ (sepExists_intro _ rb.x1); dsimp only [ptsToU8]; sep_cancel
          (try simp_all); (try omega); (try bv_omega); (try decide)
        · exfalso; simp only [bne_eq_false_iff_eq] at hne5; exact hb0 (byte_eq_of_zext64 hne5)
theorem curve_key_pair_from_public_and_private_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr curveKeyPairFromPubPrivSym) ctx
      (curveKeyPairFromPubPrivSpec sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs) := by
  rw [show pl.symAddr curveKeyPairFromPubPrivSym = _ from hpl.sym_46]; exact curve_key_pair_from_public_and_private_atom_ok sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs
    hcore hlog hlog_align hlog_bnd
@[expose] def CurveKeyPairSerdeResultOwn (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64) (dq : Dfrac) (res : Except SignalProtocolError KeyPair) : SepProp :=
  match res with
  | .ok kp => ∃ₛ pad7 : List (BitVec 8), ⌜sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗ ptsToU8 sretPtr dq 0#8 ∗ KeyPairAt (sretPtr + 1#64) dq kp ∗ ptsTo (sretPtr + 65#64) dq pad7
  | .error err => ∃ₛ pad7 : List (BitVec 8), ∃ₛ tail16 : List (BitVec 8), ⌜sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail16.length = 16⌝ ∗ ptsToU8 sretPtr dq 1#8 ∗ ptsTo (sretPtr + 1#64) dq pad7 ∗ SignalProtocolErrorOwn block (sretPtr + 8#64) dq err ∗ ptsTo (sretPtr + 56#64) dq tail16
@[expose] def curveKeyPairSerdeFromPubPrivSpec (block : BitVec 64 → Nat → SepProp) (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) : AbiSpec := { stackNeed := (304), pre := (fun rb => ⌜rb.x8 = sretPtr ∧ rb.x0 = pubPtr ∧ rb.x1 = BitVec.ofNat 64 pubBs.length ∧ rb.x2 = privPtr ∧ rb.x3 = BitVec.ofNat 64 privBs.length ∧ pubBs.length < 2 ^ 63 ∧ privBs.length < 2 ^ 63 ∧ sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ pubPtr.toNat + pubBs.length ≤ 2 ^ 64 ∧ privPtr.toNat + privBs.length ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 72 ∗ ptsTo pubPtr dqPub pubBs ∗ ptsTo privPtr dqPriv privBs), post := (fun _ _ => CurveKeyPairSerdeResultOwn block sretPtr .full (curveKeyPairDecode pubBs privBs) ∗ ptsTo pubPtr dqPub pubBs ∗ ptsTo privPtr dqPriv privBs) }
theorem curveKeyPairSerdeFromPubPrivSpec_frameX16 (block : BitVec 64 → Nat → SepProp) (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) : (curveKeyPairSerdeFromPubPrivSpec block sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem curveKeyPairSerdeFromPubPrivSpec_frameX30 (block : BitVec 64 → Nat → SepProp) (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) : (curveKeyPairSerdeFromPubPrivSpec block sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
private theorem uninit_72_serde_err {p : BitVec 64} : ptsToUninit p 72 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 7 ∗ ptsToUninit (p + 8#64) 16 ∗ ptsToUninit (p + 24#64) 32 ∗ ptsToUninit (p + 56#64) 16) := by rw [ptsToUninit_add (addr := p) (m := 1) (n := 71) (by decide), ptsToUninit_add (addr := p + 1#64) (m := 7) (n := 64) (by decide), ptsToUninit_add (addr := p + 1#64 + 7#64) (m := 16) (n := 48) (by decide), ptsToUninit_add (addr := p + 1#64 + 7#64 + 16#64) (m := 32) (n := 16) (by decide)]; simp only [BitVec.add_assoc]; rfl
private theorem list_len8_expand : ∀ {bs : List (BitVec 8)}, bs.length = 8 → ∃ b0 b1 b2 b3 b4 b5 b6 b7, bs = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  intro bs h; rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at h; done)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
private theorem leBytes64_badKeyType (t : BitVec 8) : leBytes64 (1#64 ||| (t.zeroExtend 64 <<< 8)) = [1#8, t, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by revert t; decide
private theorem spe_copy_err_intro {block : BitVec 64 → Nat → SepProp} {P : SepProp} {ptr ptr16 : BitVec 64} {w1 w2 : BitVec 64} {mid32 : List (BitVec 8)} (tag : Nat) {err : SignalProtocolError} (hp : P ⊢ ptsTo ptr .full (leBytes64 w1 ++ leBytes64 w2) ∗ ptsTo ptr16 .full mid32) (hp16 : ptr16 = ptr + 16#64) (hptr : ptr.toNat + 48 ≤ 2 ^ 64) (hw1 : w1 = speTagBaseWord + BitVec.ofNat 64 tag) (htag : isSpeCopyTag tag = true) (hm : ∀ rv, (∀ pl40, rv ≠ .copy 23 pl40) → SpeMatchesModel rv err) (hne : tag ≠ 23) (hmid : mid32.length = 32) : P ⊢ SignalProtocolErrorOwn block ptr .full err := by
  refine Entails.trans hp ?_
  subst hp16 hw1; dsimp only [SignalProtocolErrorOwn]; refine Entails.trans ?_ (sepExists_intro _ (.copy tag (leBytes64 w2 ++ mid32))); refine pure_sepConj_intro_left (hm _ (fun _ h => by injection h with h'; exact hne h')) ?_
  dsimp only [SignalProtocolErrorValOwn, ptsToU64]; refine pure_sepConj_intro_left ⟨hptr, htag, by simp [Arm64.leBytes64, hmid]⟩ ?_
  rw [ptsTo_append (by simp at hptr ⊢; try bv_omega)]; simp only [len_leBytes64]; rw [ptsTo_append (bs1 := leBytes64 w2) (by simp [hmid] at hptr ⊢; try bv_omega)]; simp only [len_leBytes64, BitVec.add_assoc]; sep_cancel
private theorem curveKeyPairDecode_cases (pubBs privBs : List (BitVec 8)) : (∃ kp, curveKeyPairDecode pubBs privBs = .ok kp) ∨ curveKeyPairDecode pubBs privBs = .error .noKeyTypeIdentifier ∨ (∃ t, curveKeyPairDecode pubBs privBs = .error (.badKeyType t)) ∨ (∃ n, curveKeyPairDecode pubBs privBs = .error (.badKeyLength n)) := by
  unfold curveKeyPairDecode PublicKey.deserialize; cases pubBs with
  | nil => exact Or.inr (Or.inl rfl)
  | cons b0 rest =>
    by_cases hb0 : b0 = djbType
    · subst hb0; simp only [ne_eq, not_true_eq_false, ↓reduceIte]; by_cases h32 : 32 ≤ rest.length
      · simp only [h32, ↓reduceDIte]; by_cases hp : privBs.length = 32
        · simp only [hp, ↓reduceDIte]; exact Or.inl ⟨_, rfl⟩
        · simp only [hp, ↓reduceDIte]; exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
      · simp only [h32, ↓reduceDIte]; exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
    · simp only [ne_eq, hb0, not_false_eq_true, ↓reduceIte]; exact Or.inr (Or.inr (Or.inl ⟨b0, rfl⟩))
private theorem code_kp_serde {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ ProtocolCoreCtx pl) : ctx ⊢ CodeAtomLoaded rNvXs5_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve7KeyPairNtB5_12KeyPairSerde23from_public_and_privateAtom pl := Entails.trans h (by unfold ProtocolCoreCtx; sep_cancel)
set_option maxHeartbeats 400000 in
private theorem curve_key_pair_serde_ok_case {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) (kp : KeyPair) (hdec : curveKeyPairDecode pubBs privBs = .ok kp) (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0) (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) : AbiCallOk onExit (pl.atomAddr rNvXs5_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve7KeyPairNtB5_12KeyPairSerde23from_public_and_privateAtom.id) ctx (curveKeyPairSerdeFromPubPrivSpec block sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs) := by
  have hcode := code_kp_serde hcore; have v18 := hpl.no_veneers rNvXs5_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve7KeyPairNtB5_12KeyPairSerde23from_public_and_privateAtom.id 0x18; apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [curveKeyPairSerdeFromPubPrivSpec]; sym_open_inv as ⟨hx8, hx0, hx1, hx2, hx3, hpub63, hpriv63, hsret72, hpub_bnd, hpriv_bnd⟩; subst hx8 hx0 hx2; have hcallee := curve_key_pair_from_public_and_private_sym_ok (onExit := onExit) (rb.sp - 112#64 + 8#64)
    rb.x0 rb.x2 dqPub dqPriv pubBs privBs hpl hcore hlog hlog_align hlog_bnd
  sym_stack_alloc 112; stack_frame split (rb.sp - 112#64) [8, 72, 16, 8, 8]; sym_steps
  have hb_cal : (rb.sp - 112#64 + 8#64).toNat + 72 ≤ 2 ^ 64 := by bv_omega
  sym_call hcallee; rw [hdec]; dsimp only [CurveKeyPairResultOwn, CurveKeyPairSerdeResultOwn, KeyPairAt, PublicKeyAt, PrivateKeyAt]; sym_open_inv as ⟨pad7_in, _, hpad_in, _, _⟩; rcases list_len32_expand kp.publicKey.bytes.toList_length with ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, hpk_eq⟩; rcases list_len32_expand kp.privateKey.bytes.toList_length with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, hsk_eq⟩; rw [hpk_eq, hsk_eq, ptsToUninit_add (addr := rb.x8) (m := 65) (n := 7) (by decide)]; have hin65 : (ptsToU8 (rb.sp - 112#64 + 8#64) .full 0#8 ∗ ptsTo (rb.sp - 112#64 + 8#64 + 1#64) .full [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31] ∗ ptsTo (rb.sp - 112#64 + 8#64 + 1#64 + 32#64) .full [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31]) = ptsTo (rb.sp - 112#64 + 8#64) .full [0#8, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31] := (by dsimp only [ptsToU8]; change _ = ptsTo (rb.sp - 112#64 + 8#64) .full ([0#8] ++ ([p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31] ++ [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31])); rw [ptsTo_append (by simp), List.length_singleton, ptsTo_append (by simp)]; simp only [List.length_cons, List.length_nil, BitVec.add_assoc]; (try rfl))
  sep_rw [Entails.of_eq hin65]; refine reaches_mat_uninit (rb.sp - 112#64) 8 (by sep_cancel; exact Entails.rfl) fun sc0 hsc0 => ?_; rcases list_len8_expand hsc0 with ⟨c0, c1, c2, c3, c4, c5, c6, c7, rfl⟩; refine reaches_mat_uninit (rb.sp - 112#64 + 104#64) 8 (by sep_cancel; exact Entails.rfl) fun sc1 hsc1 => ?_; rcases list_len8_expand hsc1 with ⟨d0, d1, d2, d3, d4, d5, d6, d7, rfl⟩; refine reaches_mat_uninit (rb.x8 + 65#64) 7 (by sep_cancel; exact Entails.rfl) fun pad7 hpad7 => ?_; refine reaches_mat_uninit rb.x8 65 (by sep_cancel; exact Entails.rfl) fun out65 hout65 => ?_; rcases list_len65_init hout65 with ⟨oz, oa0, oa1, oa2, oa3, oa4, oa5, oa6, oa7, oa8, oa9, oa10, oa11, oa12, oa13, oa14, oa15, oa16, oa17, oa18, oa19, oa20, oa21, oa22, oa23, oa24, oa25, oa26, oa27, oa28, oa29, oa30, oa31, ob0, ob1, ob2, ob3, ob4, ob5, ob6, ob7, ob8, ob9, ob10, ob11, ob12, ob13, ob14, ob15, ob16, ob17, ob18, ob19, ob20, ob21, ob22, ob23, ob24, ob25, ob26, ob27, ob28, ob29, ob30, ob31, rfl⟩; sym_steps to 0x40; sym_chunk_steps (latch := false) to 0x50; norm_slice; sym_chunk_steps (latch := false) to 0x58; norm_slice; sym_chunk_steps (latch := false) to 0x60; norm_slice; sym_chunk_steps (latch := false) to 0x68; norm_slice; sym_chunk_steps (latch := false) to 0x70; norm_slice; sym_chunk_steps (latch := false) to 0x78; norm_slice; sym_chunk_steps (latch := false) to 0x80; norm_slice; sym_chunk_steps (latch := false) to 0x88; norm_slice; sym_chunk_steps (latch := false) to 0x90; norm_slice; sym_chunk_steps (latch := false) to 0x98; norm_slice; sym_chunk_steps (latch := false) to 0x9c; norm_slice; sym_chunk_steps (latch := false) to 0xa0; norm_slice; sym_chunk_steps (latch := false) to 0xa4; norm_slice; sym_chunk_steps (latch := false) to 0xb4; norm_slice
  have hout65_eq : ptsTo rb.x8 .full [0#8, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31] = (ptsToU8 rb.x8 .full 0#8 ∗ ptsTo (rb.x8 + 1#64) .full [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31] ∗ ptsTo (rb.x8 + 1#64 + 32#64) .full [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31]) := (by dsimp only [ptsToU8]; change ptsTo rb.x8 .full ([0#8] ++ ([p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31] ++ [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31])) = _; rw [ptsTo_append (by simp at hsret72 ⊢; try bv_omega), List.length_singleton, ptsTo_append (by simp at hsret72 ⊢; try bv_omega)]; simp only [List.length_cons, List.length_nil]; (try rfl)); refine reaches_demote_at (rb.sp - 112#64) 8 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_demote_at (rb.sp - 112#64 + 8#64) 65 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_demote_at (rb.sp - 112#64 + 8#64 + 65#64) 7 (by sep_cancel; exact Entails.rfl) hpad_in ?_; refine reaches_demote_at (rb.sp - 112#64 + 104#64) 8 (by sep_cancel; exact Entails.rfl) rfl ?_; have hj72 : (ptsToUninit (rb.sp - 112#64 + 8#64) 65 ∗ ptsToUninit (rb.sp - 112#64 + 8#64 + 65#64) 7) = ptsToUninit (rb.sp - 112#64 + 8#64) 72 := (ptsToUninit_add (addr := rb.sp - 112#64 + 8#64) (m := 65) (n := 7) (by bv_omega)).symm; dsimp only at hout65_eq; sep_rw [Entails.of_eq hj72]; sep_rw [Entails.of_eq hout65_eq]; stack_frame join (rb.sp - 112#64); sym_stack_free; sym_ret
  refine Entails.trans ?_ (Carbon.bupd_intro _); sep_cancel; refine Entails.trans ?_ (sepExists_intro _ pad7); refine pure_sepConj_intro_left ⟨by omega, hpad7⟩ ?_; (try simp only [BitVec.add_assoc]); sep_cancel; all_goals bv_omega
set_option maxHeartbeats 400000 in
theorem curve_key_pair_serde_from_public_and_private_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs5_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve7KeyPairNtB5_12KeyPairSerde23from_public_and_privateAtom.id)
      ctx (curveKeyPairSerdeFromPubPrivSpec block sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs) := by
  by_cases h_ok : ∃ kp, curveKeyPairDecode pubBs privBs = .ok kp
  · rcases h_ok with ⟨kp, hdec⟩; exact curve_key_pair_serde_ok_case block sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs kp hdec hpl hcore hlog hlog_align hlog_bnd
  have hcode := code_kp_serde hcore; have v18 := hpl.no_veneers rNvXs5_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve7KeyPairNtB5_12KeyPairSerde23from_public_and_privateAtom.id 0x18; apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [curveKeyPairSerdeFromPubPrivSpec]; sym_open_inv as ⟨hx8, hx0, hx1, hx2, hx3, hpub63, hpriv63, hsret72, hpub_bnd, hpriv_bnd⟩; subst hx8 hx0 hx2; have hcallee := curve_key_pair_from_public_and_private_sym_ok (onExit := onExit) (rb.sp - 112#64 + 8#64)
    rb.x0 rb.x2 dqPub dqPriv pubBs privBs hpl hcore hlog hlog_align hlog_bnd
  sym_stack_alloc 112; stack_frame split (rb.sp - 112#64) [8, 72, 16, 8, 8]; sym_steps
  have hb_cal : (rb.sp - 112#64 + 8#64).toNat + 72 ≤ 2 ^ 64 := by bv_omega
  sym_call hcallee; rcases curveKeyPairDecode_cases pubBs privBs with ⟨kp, hdec⟩ | hdec | ⟨t, hdec⟩ | ⟨n, hdec⟩
  · exfalso; exact h_ok ⟨kp, hdec⟩
  · rw [hdec]; dsimp only [CurveKeyPairResultOwn, CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7_in, tail48_in, _, hpad_in, htail_in⟩; rw [uninit_72_serde_err]; refine reaches_mat_uninit (rb.x8 + 1#64) 7 (by sep_cancel; exact Entails.rfl) fun pad7 hpad7 => ?_; refine reaches_mat_uninit (rb.x8 + 24#64) 32 (by sep_cancel; exact Entails.rfl) fun mid32 hmid32 => ?_; refine reaches_mat_uninit (rb.x8 + 56#64) 16 (by sep_cancel; exact Entails.rfl) fun tail16 htail16 => ?_
    have hle0 : ptsToU64 (rb.sp - 112#64 + 8#64 + 8#64) .full 0#64 = ptsTo (rb.sp - 112#64 + 16#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by
      have h0 : leBytes64 0#64 = [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by decide
      simp only [ptsToU64, h0, BitVec.add_assoc]; (try rfl)
    sep_rw [Entails.of_eq hle0]; sym_steps; dsimp only [ptsToU8, ptsToU64]; have hu0 := ptsTo_uninit_of_full (rb.sp - 112#64 + 8#64) [1#8]
    have hu1 := ptsTo_uninit_of_full (rb.sp - 112#64 + 8#64 + 1#64) pad7_in
    have hu2 := ptsTo_uninit_of_full (rb.sp - 112#64 + 16#64) [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]; have hu3 := ptsTo_uninit_of_full (rb.sp - 112#64 + 8#64 + 16#64) (leBytes64 0#64)
    have hu4 := ptsTo_uninit_of_full (rb.sp - 112#64 + 8#64 + 24#64) tail48_in
    sep_rw [hu0]; sep_rw [hu1]; sep_rw [hu2]; sep_rw [hu3]; sep_rw [hu4]; simp only [len_leBytes64, List.length_cons, List.length_nil, hpad_in, htail_in]; have hjoin72 : (ptsToUninit (rb.sp - 112#64 + 8#64) 1 ∗ ptsToUninit (rb.sp - 112#64 + 8#64 + 1#64) 7 ∗ ptsToUninit (rb.sp - 112#64 + 16#64) 8 ∗ ptsToUninit (rb.sp - 112#64 + 8#64 + 16#64) 8 ∗ ptsToUninit (rb.sp - 112#64 + 8#64 + 24#64) 48) = ptsToUninit (rb.sp - 112#64 + 8#64) 72 := (by rw [uninit_72_err, ptsToUninit_add (addr := rb.sp - 112#64 + 8#64 + 8#64) (m := 8) (n := 8) (by bv_omega)]; simp only [BitVec.add_assoc, Carbon.sepConj_assoc]; (try rfl)); sep_rw [Entails.of_eq hjoin72]; stack_frame join (rb.sp - 112#64); sym_stack_free; sym_ret
    refine Entails.trans ?_ (Carbon.bupd_intro _); sep_cancel; refine Entails.trans ?_ (sepExists_intro _ pad7); refine Entails.trans ?_ (sepExists_intro _ tail16); refine pure_sepConj_intro_left ⟨by omega, hpad7, htail16⟩ ?_; have h1b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := rfl
    (try dsimp only [ptsToU8]); rw [h1b]; (try simp only [BitVec.add_assoc])
    sep_cancel; refine spe_copy_err_intro 7 (ptr := rb.x8 + 8#64) (ptr16 := rb.x8 + 24#64) (by sep_cancel) ?_ ?_ ?_ (by decide) (fun _ h => h) (by decide) hmid32 <;> first | bv_omega | decide
  · rw [hdec]; dsimp only [CurveKeyPairResultOwn, CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7_in, tail48_in, extra_in, _, hpad_in, htail_in⟩; rw [uninit_72_serde_err]; refine reaches_mat_uninit (rb.x8 + 1#64) 7 (by sep_cancel; exact Entails.rfl) fun pad7 hpad7 => ?_; refine reaches_mat_uninit (rb.x8 + 24#64) 32 (by sep_cancel; exact Entails.rfl) fun mid32 hmid32 => ?_; refine reaches_mat_uninit (rb.x8 + 56#64) 16 (by sep_cancel; exact Entails.rfl) fun tail16 htail16 => ?_; have hlet : ptsToU64 (rb.sp - 112#64 + 8#64 + 8#64) .full (1#64 ||| (t.zeroExtend 64 <<< 8)) = ptsTo (rb.sp - 112#64 + 16#64) .full [1#8, t, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := (by simp only [ptsToU64, leBytes64_badKeyType, BitVec.add_assoc]; (try rfl)); sep_rw [Entails.of_eq hlet]; sym_steps; dsimp only [ptsToU8, ptsToU64]; have hu0 := ptsTo_uninit_of_full (rb.sp - 112#64 + 8#64) [1#8]
    have hu1 := ptsTo_uninit_of_full (rb.sp - 112#64 + 8#64 + 1#64) pad7_in
    have hu2 := ptsTo_uninit_of_full (rb.sp - 112#64 + 16#64) [1#8, t, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]; have hu3 := ptsTo_uninit_of_full (rb.sp - 112#64 + 8#64 + 16#64) (leBytes64 extra_in)
    have hu4 := ptsTo_uninit_of_full (rb.sp - 112#64 + 8#64 + 24#64) tail48_in
    sep_rw [hu0]; sep_rw [hu1]; sep_rw [hu2]; sep_rw [hu3]; sep_rw [hu4]; simp only [len_leBytes64, List.length_cons, List.length_nil, hpad_in, htail_in]; have hjoin72 : (ptsToUninit (rb.sp - 112#64 + 8#64) 1 ∗ ptsToUninit (rb.sp - 112#64 + 8#64 + 1#64) 7 ∗ ptsToUninit (rb.sp - 112#64 + 16#64) 8 ∗ ptsToUninit (rb.sp - 112#64 + 8#64 + 16#64) 8 ∗ ptsToUninit (rb.sp - 112#64 + 8#64 + 24#64) 48) = ptsToUninit (rb.sp - 112#64 + 8#64) 72 := (by rw [uninit_72_err, ptsToUninit_add (addr := rb.sp - 112#64 + 8#64 + 8#64) (m := 8) (n := 8) (by bv_omega)]; simp only [BitVec.add_assoc, Carbon.sepConj_assoc]; (try rfl)); sep_rw [Entails.of_eq hjoin72]; stack_frame join (rb.sp - 112#64); sym_stack_free; sym_ret
    refine Entails.trans ?_ (Carbon.bupd_intro _); sep_cancel; refine Entails.trans ?_ (sepExists_intro _ pad7); refine Entails.trans ?_ (sepExists_intro _ tail16); refine pure_sepConj_intro_left ⟨by omega, hpad7, htail16⟩ ?_; have h1b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := rfl
    (try dsimp only [ptsToU8]); rw [h1b]; (try simp only [BitVec.add_assoc])
    sep_cancel; refine spe_copy_err_intro 8 (ptr := rb.x8 + 8#64) (ptr16 := rb.x8 + 24#64) (by sep_cancel) ?_ ?_ ?_ (by decide) (fun _ h => h) (by decide) hmid32 <;> first | bv_omega | decide
  · rw [hdec]; dsimp only [CurveKeyPairResultOwn, CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7_in, pad7b_in, tail48_in, _, hpad_in, hpad7b_len, htail_in⟩; rw [uninit_72_serde_err]; refine reaches_mat_uninit (rb.x8 + 1#64) 7 (by sep_cancel; exact Entails.rfl) fun pad7 hpad7 => ?_; refine reaches_mat_uninit (rb.x8 + 24#64) 32 (by sep_cancel; exact Entails.rfl) fun mid32 hmid32 => ?_; refine reaches_mat_uninit (rb.x8 + 56#64) 16 (by sep_cancel; exact Entails.rfl) fun tail16 htail16 => ?_; have hsplit2 : ∀ p7 : List (BitVec 8), p7.length = 7 → ptsTo (rb.sp - 112#64 + 8#64 + 8#64) .full (2#8 :: p7) = (ptsTo (rb.sp - 112#64 + 16#64) .full [2#8] ∗ ptsTo (rb.sp - 112#64 + 17#64) .full p7) := (by intro p7 hp7; change ptsTo _ .full ([2#8] ++ p7) = _; rw [ptsTo_append (by simp [hp7]; try bv_omega)]; simp only [List.length_singleton, BitVec.add_assoc]; (try rfl)); sep_rw [Entails.of_eq (hsplit2 pad7b_in hpad7b_len)]; sym_steps; dsimp only [ptsToU8, ptsToU64]; have hu0 := ptsTo_uninit_of_full (rb.sp - 112#64 + 8#64) [1#8]
    have hu1 := ptsTo_uninit_of_full (rb.sp - 112#64 + 8#64 + 1#64) pad7_in
    have hu2a := ptsTo_uninit_of_full (rb.sp - 112#64 + 16#64) [2#8]
    have hu2b := ptsTo_uninit_of_full (rb.sp - 112#64 + 17#64) pad7b_in
    have hu3 := ptsTo_uninit_of_full (rb.sp - 112#64 + 8#64 + 16#64) (leBytes64 (BitVec.ofNat 64 n))
    have hu4 := ptsTo_uninit_of_full (rb.sp - 112#64 + 8#64 + 24#64) tail48_in
    sep_rw [hu0]; sep_rw [hu1]; sep_rw [hu2a]; sep_rw [hu2b]; sep_rw [hu3]; sep_rw [hu4]; simp only [len_leBytes64, List.length_cons, List.length_nil, hpad_in, hpad7b_len, htail_in]; have hjoin72 : (ptsToUninit (rb.sp - 112#64 + 8#64) 1 ∗ ptsToUninit (rb.sp - 112#64 + 8#64 + 1#64) 7 ∗ ptsToUninit (rb.sp - 112#64 + 16#64) 1 ∗ ptsToUninit (rb.sp - 112#64 + 17#64) 7 ∗ ptsToUninit (rb.sp - 112#64 + 8#64 + 16#64) 8 ∗ ptsToUninit (rb.sp - 112#64 + 8#64 + 24#64) 48) = ptsToUninit (rb.sp - 112#64 + 8#64) 72 := (by rw [uninit_72_err_priv]; simp only [BitVec.add_assoc]; (try rfl)); sep_rw [Entails.of_eq hjoin72]; stack_frame join (rb.sp - 112#64); sym_stack_free; sym_ret
    refine Entails.trans ?_ (Carbon.bupd_intro _); sep_cancel; refine Entails.trans ?_ (sepExists_intro _ pad7); refine Entails.trans ?_ (sepExists_intro _ tail16); refine pure_sepConj_intro_left ⟨by omega, hpad7, htail16⟩ ?_; have h1b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := rfl
    (try dsimp only [ptsToU8]); rw [h1b]; (try simp only [BitVec.add_assoc])
    sep_cancel; refine spe_copy_err_intro 9 (ptr := rb.x8 + 8#64) (ptr16 := rb.x8 + 24#64) (by sep_cancel) ?_ ?_ ?_ (by decide) (fun _ h => h) (by decide) hmid32 <;> first | bv_omega | decide
theorem curve_key_pair_serde_from_public_and_private_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr curveKeyPairSerdeFromPubPrivSym) ctx
      (curveKeyPairSerdeFromPubPrivSpec block sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs) := by
  rw [show pl.symAddr curveKeyPairSerdeFromPubPrivSym = _ from hpl.sym_57]; exact curve_key_pair_serde_from_public_and_private_atom_ok block sretPtr pubPtr privPtr dqPub dqPriv
    pubBs privBs hpl hcore hlog hlog_align hlog_bnd
end LibsignalBinary.Proofs.Protocol.CoreCurve
