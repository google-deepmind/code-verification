/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5Core01Decomp
import GeneratedLean.VDec.ProtoV5Core02Decomp
import GeneratedLean.VDec.ProtoV5Core03Decomp
import GeneratedLean.VDec.ProtoV5Core04Decomp
import GeneratedLean.VDec.ProtoV5Core05Decomp
import GeneratedLean.VDec.ProtoV5Core06Decomp
import GeneratedLean.VDec.ProtoV5Core07Decomp
import GeneratedLean.VDec.ProtoV5Core08Decomp
import GeneratedLean.VDec.ProtoV5Core09Decomp
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges
import LibsignalBinary.Proofs.Common.FastSep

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
open AtomSep ( SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches emp ptsTo ptsToU8 ptsToU64 ptsToUninit CodeAtomLoaded RODataAtomLoaded sepExists sepExists_intro sepExists_elim sepExists_mono sepConj_mono sepConj_mono_left sepConj_mono_right pure_sepConj_elim_left pure_sepConj_intro_left ptsTo_append ptsToUninit_add ptsTo_uninit_of_full pers_dup )
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd ( rustAllocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec )
open CryptoGames.RFC7748 (x25519 x25519Ref)
open CryptoGames.LibsignalSession ( ShaCompress PublicKey PrivateKey KeyPair SignalProtocolError djbType )
open LibsignalBinary.Generated.Protocol ( cst32Atom rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsam87zzszM7h_14libsignal_coreAtom rNvXs6_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKeyNtNtCs2kXltWtc1W_4core3cmp9PartialEq2eqAtom rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey11deserializeAtom rNvXs4_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreementAtom rNvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB5_7KeyPair23from_public_and_privateAtom rNvXs5_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve7KeyPairNtB5_12KeyPairSerde23from_public_and_privateAtom )
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement ( ProtocolPlacementCore ProtocolCoreCtx ProtocolMergedRoCtx maxLogLevelFilterSym subtleBlackBoxDalekSym x25519DiffieHellmanSym x25519SharedSecretDropSym x25519StaticSecretDropSym )
open LibsignalBinary.Proofs.Protocol.DefsLayout ( speTagBaseWord isSpeCopyTag RustBoxSliceOwn RustVecU8Own PublicKeyAt PrivateKeyAt KeyPairAt SpeRuntimeVal SpeMatchesModel SignalProtocolErrorValOwn SignalProtocolErrorOwn )
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto ( EdPointRep ProtocolExtCrypto )
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges (x25519_clampScalarBytes)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open scoped LibsignalBinary.Proofs.Common.FastSep

private theorem veneers_of_no_veneers {ctx : SepProp} {atom : AtomSep.ObjLink.CodeAtom}
    {pl : LinkPlacement} (hno : ∀ off, pl.veneerAt atom.id off = none) :
    ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded atom pl :=
  Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers hno)

private theorem live_veneers_of_no_live_calls {ctx : SepProp} {atom : AtomSep.ObjLink.CodeAtom}
    {hints : Arm64AtomHints} {pl : LinkPlacement}
    (hchk : atom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        !(hints.blocks.any fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
      else true) = true) :
    ctx ⊢ AtomLiveVeneersLoaded atom hints pl := by
  refine Entails.trans (by sep_cancel) (atomLiveVeneersLoaded_of_relocs ?_)
  intro r hr hk hlive
  exfalso
  have h1 := List.all_eq_true.mp hchk r hr
  have hk' : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hk with h | h <;> simp [h]
  simp only [hk', ↓reduceIte, Bool.not_eq_true'] at h1
  rcases hlive with ⟨b, hb, hnd, hlo, hhi⟩
  have h2 : (hints.blocks.any fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hlo, hhi]⟩
  rw [h2] at h1
  exact Bool.false_ne_true h1.symm

private theorem symAddrOf_entry_not_mem {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {ccTable : CallConvTable Arm64Loc} {flavor : AtomSep.AbiFlavor}
    {entrySym : SymId} {entryAddr : BitVec 64} {extraSymAddr : SymId → BitVec 64}
    (callees : List (Arm64ExtCallee onExit ctx ccTable flavor))
    (hNotMem : entrySym ∉ callees.map (·.sym)) :
    Arm64ExtCallee.symAddrOf entrySym entryAddr callees extraSymAddr entrySym = entryAddr := by
  induction callees with
  | nil => simp [Arm64ExtCallee.symAddrOf]
  | cons c cs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hNotMem
    simp only [Arm64ExtCallee.symAddrOf, List.foldr_cons, beq_eq_false_iff_ne.mpr hNotMem.1, Bool.false_eq_true, ↓reduceIte]
    exact ih hNotMem.2

private theorem stackOf_entry_not_mem {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {ccTable : CallConvTable Arm64Loc} {flavor : AtomSep.AbiFlavor}
    {entrySym : SymId} {entryStack : Nat}
    (callees : List (Arm64ExtCallee onExit ctx ccTable flavor))
    (hNotMem : entrySym ∉ callees.map (·.sym)) :
    Arm64ExtCallee.stackOf entrySym entryStack callees entrySym = entryStack := by
  induction callees with
  | nil => simp [Arm64ExtCallee.stackOf]
  | cons c cs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hNotMem
    simp only [Arm64ExtCallee.stackOf, List.foldr_cons, beq_eq_false_iff_ne.mpr hNotMem.1, Bool.false_eq_true, ↓reduceIte]
    exact ih hNotMem.2

private theorem abiCallOk_of_midFn_ext_extra {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc} {flavor : AtomSep.AbiFlavor}
    (sym : SymId) (ccId : CallConvId) (nArgs nRets : Nat)
    {entryAddr : BitVec 64} {abiSpec : AbiSpec} {abPred : (AllocaId → BitVec 64) → Prop}
    (fn : V4Fn) (callees : List (Arm64ExtCallee onExit ctx ccTable flavor))
    (extraSymAddr : SymId → BitVec 64) (entryStack : Nat)
    (preFn : List (BitVec 64) → SepProp) (postFn : List (BitVec 64) → List (BitVec 64) → SepProp)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn (aapcs64GprVals nArgs rb))
    (hPost : ∀ rb rb' : MachineRegs, postFn (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb') ⊢ abiSpec.post rb rb')
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = Arm64ExtCallee.symAddrOf sym entryAddr callees extraSymAddr →
      envCtx.callsInd = (fun _ _ _ => False) →
      envCtx.callConvs = ccTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : AtomSep.ABI.V2.CallSig) (sp : V4CallSpec SepProp),
        ccTable.lookup cId = some c →
        callConvToCallSig? c (Arm64ExtCallee.stackOf sym entryStack callees s) flavor = some sig →
        envCtx.calls s cId sp →
        ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
          (Arm64ExtCallee.symAddrOf sym entryAddr callees extraSymAddr s)
          (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit entryAddr ctx envCtx (aapcs64CallConv nArgs nRets 0 0 false) entryStack flavor abPred fn)
    (hWp : ∀ xs : List (BitVec 64), xs.length = nArgs →
      (ctx ∗ preFn xs) ⊢
        wpProgCall arm64V4Arch .erased
          (Arm64ExtCallee.progOf sym ccId fn abPred)
          (Arm64ExtCallee.envCtxOf sym entryAddr callees extraSymAddr)
          { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId
          (xs.map (Val.int .w64))
          (fun rets => matchGprList nRets rets fun rs => postFn xs rs))
    (hEntryCc : ccTable.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false) := by decide)
    (hStack : entryStack ≤ abiSpec.stackNeed := by first | exact Nat.le_refl _ | omega)
    (hNodup : (callees.map (·.sym)).Nodup := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret,
        Arm64ExtCallee.ofAbiCallOkSretFirst, Arm64ExtCallee.ofCallSpec, Arm64ExtCallee.ofCallSpecSret]
      decide)
    (hSelfNotIn : sym ∉ callees.map (·.sym) := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret,
        Arm64ExtCallee.ofAbiCallOkSretFirst, Arm64ExtCallee.ofCallSpec, Arm64ExtCallee.ofCallSpecSret]
      decide)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    AbiCallOk onExit entryAddr ctx abiSpec flavor := by
  have hLinked := arm64ProgLinked_midFn_ext (extraSymAddr := extraSymAddr) hEntryCc hNodup hSelfNotIn hLower
  have hStEq := stackOf_entry_not_mem (entrySym := sym) (entryStack := entryStack) callees hSelfNotIn
  have hRes := abiCallOk_of_wpProgCall_gpr (tp := 0#64) hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; exact hEntryCc)
    (by rw [hStEq]; exact hStack) preFn postFn hPre hPost hWp hA hR
  simpa [Arm64ExtCallee.envCtxOf_symAddr, symAddrOf_entry_not_mem callees hSelfNotIn] using hRes

private theorem abiCallOk_of_midFn_ext_sret_first_extra {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc} {flavor : AtomSep.AbiFlavor}
    (sym : SymId) (ccId : CallConvId) (nArgs : Nat)
    {cc : CallConv Arm64Loc} {entryAddr : BitVec 64} {abiSpec : AbiSpec}
    {abPred : (AllocaId → BitVec 64) → Prop}
    (fn : V4Fn) (callees : List (Arm64ExtCallee onExit ctx ccTable flavor))
    (extraSymAddr : SymId → BitVec 64) (entryStack : Nat)
    (preFn postFn : BitVec 64 → List (BitVec 64) → SepProp)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn rb.x8 (aapcs64GprVals nArgs rb))
    (hPost : ∀ rb rb' : MachineRegs, postFn rb.x8 (aapcs64GprVals nArgs rb) ⊢ abiSpec.post rb rb')
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = Arm64ExtCallee.symAddrOf sym entryAddr callees extraSymAddr →
      envCtx.callsInd = (fun _ _ _ => False) →
      envCtx.callConvs = ccTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : AtomSep.ABI.V2.CallSig) (sp : V4CallSpec SepProp),
        ccTable.lookup cId = some c →
        callConvToCallSig? c (Arm64ExtCallee.stackOf sym entryStack callees s) flavor = some sig →
        envCtx.calls s cId sp →
        ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
          (Arm64ExtCallee.symAddrOf sym entryAddr callees extraSymAddr s)
          (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit entryAddr ctx envCtx cc entryStack flavor abPred fn)
    (hWp : ∀ (sretPtr : BitVec 64) (xs : List (BitVec 64)), xs.length = nArgs →
      (ctx ∗ preFn sretPtr xs) ⊢
        wpProgCall arm64V4Arch .erased
          (Arm64ExtCallee.progOf sym ccId fn abPred)
          (Arm64ExtCallee.envCtxOf sym entryAddr callees extraSymAddr)
          { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId
          ((sretPtr :: xs).map (Val.int .w64))
          (fun rets => matchGprList 0 rets fun _ => postFn sretPtr xs))
    (hEntryCc : ccTable.lookup ccId = some cc := by decide)
    (hSig : callConvToCallSig? cc entryStack flavor = some (AtomSep.ABI.V2.CallSig.sret nArgs entryStack flavor) := by rfl)
    (hStack : entryStack ≤ abiSpec.stackNeed := by first | exact Nat.le_refl _ | omega)
    (hNodup : (callees.map (·.sym)).Nodup := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret,
        Arm64ExtCallee.ofAbiCallOkSretFirst, Arm64ExtCallee.ofCallSpec, Arm64ExtCallee.ofCallSpecSret]
      decide)
    (hSelfNotIn : sym ∉ callees.map (·.sym) := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret,
        Arm64ExtCallee.ofAbiCallOkSretFirst, Arm64ExtCallee.ofCallSpec, Arm64ExtCallee.ofCallSpecSret]
      decide)
    (hA : nArgs ≤ 8 := by omega) :
    AbiCallOk onExit entryAddr ctx abiSpec flavor := by
  have hLinked := arm64ProgLinked_midFn_ext (extraSymAddr := extraSymAddr) hEntryCc hNodup hSelfNotIn hLower
  have hStEq := stackOf_entry_not_mem (entrySym := sym) (entryStack := entryStack) callees hSelfNotIn
  have hRes := abiCallOk_of_wpProgCall_sret_first (tp := 0#64) hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; exact hEntryCc)
    (by rw [hStEq]; exact hStack) preFn postFn hPre hPost hWp (by rw [hStEq]; exact hSig) hA
  simpa [Arm64ExtCallee.envCtxOf_symAddr, symAddrOf_entry_not_mem callees hSelfNotIn] using hRes

private theorem val_encodeLE_decodeLE_w128 {bs : List (BitVec 8)} (h : bs.length = 16) :
    Val.encodeLE .w128 (Val.decodeLE .w128 (List.take MemW.w128.bytes (List.drop 0 bs))) = bs := by
  simp only [MemW.bytes, List.drop_zero, Val.decodeLE, Val.encodeLE]
  rw [List.take_of_length_le (by omega), AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
  simp [h]

private theorem ctx_extract_pers {ctx P Q R : SepProp} [SepPersistent ctx]
    (hP : ctx ⊢ P) (hCont : (ctx ∗ P ∗ Q) ⊢ R) : (ctx ∗ Q) ⊢ R := by
  refine Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ hP))) ?_
  exact Entails.trans (by sep_perm) hCont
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
#derive_abi_frames subtleBlackBoxU8Spec
/-- 32-byte slice constant-time equality `<[u8] as subtle::ConstantTimeEq>::ct_eq` (`x0 = ptrA`,
`x1 = ptrB`). -/ @[expose] def ctEq32Spec (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (bsA bsB : List (BitVec 8)) : AbiSpec where
  stackNeed := 64
  pre := fun rb => ⌜rb.x0 = ptrA ∧ rb.x1 = ptrB ∧ bsA.length = 32 ∧ bsB.length = 32 ∧ ptrA.toNat + 32 ≤ 2 ^ 64 ∧ ptrB.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB
  post := fun _ rb' => ⌜rb'.x0 = if bsA == bsB then 1#64 else 0#64⌝ ∗
    ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB
#derive_abi_frames ctEq32Spec
private def ctB1 (p : Bool) : BitVec 64 := if p then 1#64 else 0#64
private theorem ct_bb_byte (a b : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64
      (if (BitVec.zeroExtend 32 a != BitVec.zeroExtend 32 b) = true then 0#32 else 1#32))) = ctB1 (a == b) := by
  by_cases h : a = b
  · subst h; simp [ctB1]
  · have hne : (BitVec.zeroExtend 32 a != BitVec.zeroExtend 32 b) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h32; apply h
      have h1 := congrArg (BitVec.truncate 8) h32
      simpa using h1
    simp [ctB1, hne, beq_eq_false_iff_ne.mpr h]
private theorem trunc32_zext64_u8 (a : BitVec 8) : BitVec.truncate 32 (BitVec.zeroExtend 64 a) = BitVec.zeroExtend 32 a := by
  revert a; decide
private theorem ct_t32_and (p q : Bool) : BitVec.truncate 32 (ctB1 p) &&& BitVec.truncate 32 (ctB1 q) = BitVec.truncate 32 (ctB1 (p && q)) := by
  cases p <;> cases q <;> decide
private theorem ct_t32_and1 (p : Bool) : BitVec.truncate 32 (ctB1 p) &&& 1#32 = BitVec.truncate 32 (ctB1 p) := by
  cases p <;> decide
private theorem ct_zext64_t32 (p : Bool) : BitVec.zeroExtend 64 (BitVec.truncate 32 (ctB1 p)) = ctB1 p := by
  cases p <;> decide
private theorem ct_trunc8 (p : Bool) : BitVec.zeroExtend 64 (BitVec.truncate 8 (ctB1 p)) = ctB1 p := by
  cases p <;> decide
private theorem ct_select_b1 (a b : BitVec 8) :
    BitVec.zeroExtend 64 (if (BitVec.zeroExtend 32 a != BitVec.zeroExtend 32 b) = true then 0#32 else 1#32) = ctB1 (a == b) := by
  by_cases h : a = b
  · subst h; simp [ctB1]
  · have hne : (BitVec.zeroExtend 32 a != BitVec.zeroExtend 32 b) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h32; apply h
      have h1 := congrArg (BitVec.truncate 8) h32
      simpa using h1
    simp [ctB1, hne, beq_eq_false_iff_ne.mpr h]
private theorem ct_beq_32 {bsA bsB : List (BitVec 8)} (hA : bsA.length = 32) (hB : bsB.length = 32) :
    ((bsA[0] == bsB[0]) && (bsA[1] == bsB[1]) && (bsA[2] == bsB[2]) && (bsA[3] == bsB[3]) &&
      (bsA[4] == bsB[4]) && (bsA[5] == bsB[5]) && (bsA[6] == bsB[6]) && (bsA[7] == bsB[7]) &&
      (bsA[8] == bsB[8]) && (bsA[9] == bsB[9]) && (bsA[10] == bsB[10]) && (bsA[11] == bsB[11]) &&
      (bsA[12] == bsB[12]) && (bsA[13] == bsB[13]) && (bsA[14] == bsB[14]) && (bsA[15] == bsB[15]) &&
      (bsA[16] == bsB[16]) && (bsA[17] == bsB[17]) && (bsA[18] == bsB[18]) && (bsA[19] == bsB[19]) &&
      (bsA[20] == bsB[20]) && (bsA[21] == bsB[21]) && (bsA[22] == bsB[22]) && (bsA[23] == bsB[23]) &&
      (bsA[24] == bsB[24]) && (bsA[25] == bsB[25]) && (bsA[26] == bsB[26]) && (bsA[27] == bsB[27]) &&
      (bsA[28] == bsB[28]) && (bsA[29] == bsB[29]) && (bsA[30] == bsB[30]) && (bsA[31] == bsB[31])) = (bsA == bsB) := by
  rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h
    apply List.ext_getElem (by omega)
    intro i hi _
    have hi32 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
        i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
        i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
        i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
    rcases hi32 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  · intro h; subst h; simp
private abbrev ctBbSpec : V4CallSpec SepProp :=
  ProofLib.Arm64.V4.Bridges.mkV4GprSpec 1 1 1 (fun _ => emp) (fun xs rs => match xs, rs with | [x], [r] => ⌜r = (x.truncate 8).zeroExtend 64⌝ | _, _ => ⌜False⌝)
private theorem ct_step_bb {P_prog : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {argVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {Pre : SepProp} {x : BitVec 64}
    (hNone : P_prog.fns 0 = none) (hExt : ext.calls 0 1 ctBbSpec)
    (hArg : envGet env argVar = .int .w64 x)
    (hCont : Pre ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest (.int .w64 ((x.truncate 8).zeroExtend 64) :: env) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call 0 1 [argVar] :: rest) env k := by
  refine wpProgOps_call_ext_gpr1 hNone hExt (xs := [x]) (by dsimp only [envGetList, List.map]; rw [hArg]) rfl
    (F := Pre) (by sep_cancel) ?_
  intro r
  refine pure_sepConj_elim_left fun hr => ?_
  rw [hr]; exact hCont
private theorem ct_tail_bb {P_prog : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {argVar : VarId} {env : List Val}
    {Pre : SepProp} {x : BitVec 64}
    (hNone : P_prog.fns 0 = none) (hExt : ext.calls 0 1 ctBbSpec)
    (hArg : envGet env argVar = .int .w64 x)
    (hCont : Pre ⊢ tailPost [.int .w64 ((x.truncate 8).zeroExtend 64)]) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P_prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext blkId jump post tailPost (.tailCall 0 1 [argVar]) env := by
  refine wpProgTerm_tailCall_ext_gpr1 hNone hExt (xs := [x]) (by dsimp only [envGetList, List.map]; rw [hArg]) rfl
    (F := Pre) (by sep_cancel) ?_
  intro r
  refine pure_sepConj_elim_left fun hr => ?_
  rw [hr]; exact hCont
private theorem ct_eq_blk3 {P_prog : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {ptrA ptrB : BitVec 64} {dqA dqB : Dfrac} {bsA bsB : List (BitVec 8)}
    (p29 p0_28 : Bool) (hA32 : bsA.length = 32) (hB32 : bsB.length = 32)
    (hNone : P_prog.fns 0 = none) (hExt : ext.calls 0 1 ctBbSpec)
    (hBool : (p0_28 && p29 && (bsA[30] == bsB[30]) && (bsA[31] == bsB[31])) = (bsA == bsB)) :
    (ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P_prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } GeneratedLean.VDec.ProtoV5Core09Decomp.protoCore09_l2 ab
        (fun rets => matchGprList 1 rets fun rs => ⌜rs = [if bsA == bsB then 1#64 else 0#64]⌝ ∗ ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB)
        (fun rets => matchGprList 1 rets fun rs => ⌜rs = [if bsA == bsB then 1#64 else 0#64]⌝ ∗ ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB)
        (fun o _ => onExit o) 3
        [Val.int .w64 (ctB1 p29), Val.int .w64 (BitVec.zeroExtend 64 bsA[30]), Val.int .w64 ptrB, Val.int .w64 ptrA, Val.int .w64 (ctB1 p0_28)] := by
  repeat (
    prog_steps_block
    refine ct_step_bb hNone hExt rfl ?_
    repeat rw [trunc32_zext64_u8]
    rw [ct_bb_byte]
  )
  prog_steps_block
  refine ct_tail_bb hNone hExt rfl ?_
  dsimp only [matchGprList]
  refine pure_sepConj_intro_left ?_ Entails.rfl
  simp only [List.cons.injEq, and_true, ct_t32_and, ct_t32_and1, ct_zext64_t32, ct_trunc8]
  rw [show (p0_28 && (p29 && (bsA[30] == bsB[30]) && (bsA[31] == bsB[31]))) = (bsA == bsB) by
    simpa [Bool.and_assoc] using hBool]
  rfl
private theorem wpBlockTerm_args_eq {P_prog : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {fn : V4Fn} {ab : AllocaId → BitVec 64} {p tp : List Val → SepProp}
    {blkId : BlockId} {args1 args2 : List Val} {P : SepProp}
    (hEq : args1 = args2)
    (h : P ⊢ wpBlockTerm (progArch arm64V4Arch .erased P_prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } fn ab p tp (fun o _ => onExit o) blkId args2) :
    P ⊢ wpBlockTerm (progArch arm64V4Arch .erased P_prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } fn ab p tp (fun o _ => onExit o) blkId args1 := hEq ▸ h
private theorem ct_eq_blk2 {P_prog : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {ptrA ptrB : BitVec 64} {dqA dqB : Dfrac} {bsA bsB : List (BitVec 8)}
    (p19 p18 p0_17 : Bool) (hA32 : bsA.length = 32) (hB32 : bsB.length = 32)
    (hNone : P_prog.fns 0 = none) (hExt : ext.calls 0 1 ctBbSpec)
    (hBool : (p0_17 && p18 && p19 && (bsA[20] == bsB[20]) && (bsA[21] == bsB[21]) && (bsA[22] == bsB[22]) &&
      (bsA[23] == bsB[23]) && (bsA[24] == bsB[24]) && (bsA[25] == bsB[25]) && (bsA[26] == bsB[26]) &&
      (bsA[27] == bsB[27]) && (bsA[28] == bsB[28]) && (bsA[29] == bsB[29]) && (bsA[30] == bsB[30]) &&
      (bsA[31] == bsB[31])) = (bsA == bsB)) :
    (ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P_prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } GeneratedLean.VDec.ProtoV5Core09Decomp.protoCore09_l2 ab
        (fun rets => matchGprList 1 rets fun rs => ⌜rs = [if bsA == bsB then 1#64 else 0#64]⌝ ∗ ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB)
        (fun rets => matchGprList 1 rets fun rs => ⌜rs = [if bsA == bsB then 1#64 else 0#64]⌝ ∗ ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB)
        (fun o _ => onExit o) 2
        [Val.int .w64 (ctB1 p19), Val.int .w64 ptrB, Val.int .w64 ptrA, Val.int .w64 (ctB1 p18), Val.int .w64 (ctB1 p0_17)] := by
  repeat (
    prog_steps_block
    refine ct_step_bb hNone hExt rfl ?_
    repeat rw [trunc32_zext64_u8]
    first | rw [ct_bb_byte] | rw [ct_trunc8]
  )
  prog_steps_block
  refine wpBlockTerm_args_eq ?_ (ct_eq_blk3 (bsA[29] == bsB[29])
    (p0_17 && p18 && p19 && (bsA[20] == bsB[20]) && (bsA[21] == bsB[21]) && (bsA[22] == bsB[22]) &&
      (bsA[23] == bsB[23]) && (bsA[24] == bsB[24]) && (bsA[25] == bsB[25]) && (bsA[26] == bsB[26]) &&
      (bsA[27] == bsB[27]) && (bsA[28] == bsB[28]))
    hA32 hB32 hNone hExt hBool)
  refine congrArg₂ List.cons rfl (congrArg₂ List.cons rfl (congrArg₂ List.cons rfl (congrArg₂ List.cons rfl (congrArg₂ List.cons ?_ rfl))))
  simp only [ct_t32_and, ct_zext64_t32]
  congr 1; congr 1; grind
private theorem ct_eq_blk1 {P_prog : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {ptrA ptrB : BitVec 64} {dqA dqB : Dfrac} {bsA bsB : List (BitVec 8)}
    (p7_8 p0_6 : Bool) (hA32 : bsA.length = 32) (hB32 : bsB.length = 32)
    (hNone : P_prog.fns 0 = none) (hExt : ext.calls 0 1 ctBbSpec)
    (hBool : (p0_6 && p7_8 && (bsA[9] == bsB[9]) && (bsA[10] == bsB[10]) && (bsA[11] == bsB[11]) &&
      (bsA[12] == bsB[12]) && (bsA[13] == bsB[13]) && (bsA[14] == bsB[14]) && (bsA[15] == bsB[15]) &&
      (bsA[16] == bsB[16]) && (bsA[17] == bsB[17]) && (bsA[18] == bsB[18]) && (bsA[19] == bsB[19]) &&
      (bsA[20] == bsB[20]) && (bsA[21] == bsB[21]) && (bsA[22] == bsB[22]) && (bsA[23] == bsB[23]) &&
      (bsA[24] == bsB[24]) && (bsA[25] == bsB[25]) && (bsA[26] == bsB[26]) && (bsA[27] == bsB[27]) &&
      (bsA[28] == bsB[28]) && (bsA[29] == bsB[29]) && (bsA[30] == bsB[30]) && (bsA[31] == bsB[31])) = (bsA == bsB)) :
    (ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P_prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } GeneratedLean.VDec.ProtoV5Core09Decomp.protoCore09_l2 ab
        (fun rets => matchGprList 1 rets fun rs => ⌜rs = [if bsA == bsB then 1#64 else 0#64]⌝ ∗ ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB)
        (fun rets => matchGprList 1 rets fun rs => ⌜rs = [if bsA == bsB then 1#64 else 0#64]⌝ ∗ ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB)
        (fun o _ => onExit o) 1
        [Val.int .w64 (BitVec.zeroExtend 64 bsA[9]), Val.int .w64 (BitVec.zeroExtend 64 bsB[9]), Val.int .w64 ptrB, Val.int .w64 ptrA, Val.int .w64 (ctB1 p7_8), Val.int .w64 (ctB1 p0_6)] := by
  repeat (
    prog_steps_block
    refine ct_step_bb hNone hExt rfl ?_
    repeat rw [trunc32_zext64_u8]
    rw [ct_bb_byte]
  )
  prog_steps_block
  refine wpBlockTerm_args_eq ?_ (ct_eq_blk2 (bsA[19] == bsB[19])
    ((bsA[16] == bsB[16]) && (bsA[17] == bsB[17]) && (bsA[18] == bsB[18]))
    (p0_6 && p7_8 && (bsA[9] == bsB[9]) && (bsA[10] == bsB[10]) && (bsA[11] == bsB[11]) &&
      (bsA[12] == bsB[12]) && (bsA[13] == bsB[13]) && (bsA[14] == bsB[14]) && (bsA[15] == bsB[15]))
    hA32 hB32 hNone hExt (by simpa [Bool.and_assoc] using hBool))
  refine congrArg₂ List.cons ?_ (congrArg₂ List.cons rfl (congrArg₂ List.cons rfl (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl))))
  · simp only [ct_select_b1]
  · simp only [ct_t32_and, ct_zext64_t32]
  · simp only [ct_t32_and, ct_zext64_t32]
    congr 1; congr 1; grind
private theorem ct_eq_blk0 {P_prog : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {ptrA ptrB : BitVec 64} {dqA dqB : Dfrac} {bsA bsB : List (BitVec 8)}
    (hA32 : bsA.length = 32) (hB32 : bsB.length = 32)
    (hNone : P_prog.fns 0 = none) (hExt : ext.calls 0 1 ctBbSpec) :
    (ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P_prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } GeneratedLean.VDec.ProtoV5Core09Decomp.protoCore09_l2 ab
        (fun rets => matchGprList 1 rets fun rs => ⌜rs = [if bsA == bsB then 1#64 else 0#64]⌝ ∗ ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB)
        (fun rets => matchGprList 1 rets fun rs => ⌜rs = [if bsA == bsB then 1#64 else 0#64]⌝ ∗ ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB)
        (fun o _ => onExit o) 0
        [Val.int .w64 ptrA, Val.int .w64 ptrB] := by
  repeat (
    prog_steps_block
    refine ct_step_bb hNone hExt rfl ?_
    repeat rw [trunc32_zext64_u8]
    rw [ct_bb_byte]
  )
  prog_steps_block
  refine wpBlockTerm_args_eq ?_ (ct_eq_blk1
    ((bsA[7] == bsB[7]) && (bsA[8] == bsB[8]))
    ((bsA[0] == bsB[0]) && (bsA[1] == bsB[1]) && (bsA[2] == bsB[2]) && (bsA[3] == bsB[3]) &&
      (bsA[4] == bsB[4]) && (bsA[5] == bsB[5]) && (bsA[6] == bsB[6]))
    hA32 hB32 hNone hExt (by simpa only [Bool.and_assoc] using ct_beq_32 hA32 hB32))
  refine congrArg₂ List.cons rfl (congrArg₂ List.cons rfl (congrArg₂ List.cons rfl (congrArg₂ List.cons rfl (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)))))
  · simp only [ct_t32_and, ct_zext64_t32]
  · simp only [ct_t32_and, ct_zext64_t32]
    congr 1; congr 1; grind
/-- `ctEqAtom` (`<[u8] as subtle::ConstantTimeEq>::ct_eq` in `libsignal-core`) satisfies
`ctEq32Spec` (`0-sorry`). -/ theorem ct_eq_32_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (bsA bsB : List (BitVec 8)) (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded ctEqAtom pl) (hbb_sym : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) : AbiCallOk onExit (pl.atomAddr ctEqAtom.id) ctx (ctEq32Spec ptrA ptrB dqA dqB bsA bsB) := by
  exact abiCallOk_of_midFn_ext_extra
    (ccTable := GeneratedLean.VDec.ProtoV5Core09Decomp.protoCore09_ccTable) 1 0 2 1
    GeneratedLean.VDec.ProtoV5Core09Decomp.protoCore09_l2
    [ Arm64ExtCallee.ofAbiCallOk (ccTable := GeneratedLean.VDec.ProtoV5Core09Decomp.protoCore09_ccTable) 0 1 1 1
        (pl.symAddr subtleBlackBoxDalekSym)
        (fun _ => emp)
        (fun xs rs => match xs, rs with | [x], [r] => ⌜r = (x.truncate 8).zeroExtend 64⌝ | _, _ => ⌜False⌝)
        (fun _ => by dsimp only [subtleBlackBoxU8Spec]; exact Entails.rfl)
        (fun _ _ => by dsimp only [subtleBlackBoxU8Spec, aapcs64GprVals]; exact Entails.rfl)
        hbb_sym ]
    (fun _ => 0#64) 64
    (fun xs => ⌜xs = [ptrA, ptrB] ∧ bsA.length = 32 ∧ bsB.length = 32 ∧ ptrA.toNat + 32 ≤ 2 ^ 64 ∧ ptrB.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB)
    (fun _ rs => ⌜rs = [if bsA == bsB then 1#64 else 0#64]⌝ ∗ ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB)
    (fun rb => by dsimp only [ctEq32Spec]; simp only [aapcs64GprVals]; sep_cancel; simp_all)
    (fun _ _ => by dsimp only [ctEq32Spec]; simp only [aapcs64GprVals]; sep_cancel; simp_all)
    (fun envCtx _ _ _ hEnvCalls =>
      GeneratedLean.VDec.ProtoV5Core09Decomp.protoCore09_lowerSoundWith onExit pl ctx envCtx
        16 _ hcode (veneers_of_no_veneers (hpl.no_veneers _))
        (by intro d hd
            simp only [GeneratedLean.VDec.ProtoV5Core09Decomp.protoCore09_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            subst hd; rfl)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [GeneratedLean.VDec.ProtoV5Core09Decomp.protoCore09_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          exact ⟨rfl, rfl, by dsimp only [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]; simp [subtleBlackBoxDalekSym]⟩)))
    (fun xs hLen => by
      match xs with
      | [pA, pB] =>
        refine Entails.trans (by sep_perm) (pure_sepConj_elim_left (φ := [pA, pB] = [ptrA, ptrB] ∧ bsA.length = 32 ∧ bsB.length = 32 ∧ ptrA.toNat + 32 ≤ 2 ^ 64 ∧ ptrB.toNat + 32 ≤ 2 ^ 64) fun ⟨hEq, hA32, hB32, hAp, hBp⟩ => ?_)
        injection hEq with hpA hEq; injection hEq with hpB; subst pA pB
        prog_inline; intro ab _
        refine Entails.trans (by sep_cancel) (ct_eq_blk0 hA32 hB32 rfl (Or.inl ⟨rfl, rfl, rfl⟩))
      | [] | [_] | _ :: _ :: _ :: _ => simp at hLen)
@[expose] def publicKeyEqSpec (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (pkA pkB : PublicKey) : AbiSpec := { stackNeed := (80), pre := (fun rb => ⌜rb.x0 = ptrA ∧ rb.x1 = ptrB⌝ ∗ PublicKeyAt ptrA dqA pkA ∗ PublicKeyAt ptrB dqB pkB), post := (fun _ rb' => ⌜rb'.x0 = if pkA == pkB then 1#64 else 0#64⌝ ∗ PublicKeyAt ptrA dqA pkA ∗ PublicKeyAt ptrB dqB pkB) }
#derive_abi_frames publicKeyEqSpec
private theorem publicKey_beq_eq_toList (pkA pkB : PublicKey) : (pkA.bytes.toList == pkB.bytes.toList) = (pkA == pkB) := by
  by_cases h : pkA = pkB
  · subst h; simp
  · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne]; intro hl; apply h
    cases pkA with | mk vA => cases pkB with | mk vB => congr 1; exact List.Vector.eq vA vB hl
theorem public_key_eq_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (pkA pkB : PublicKey) (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) : AbiCallOk onExit (pl.atomAddr rNvXs6_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKeyNtNtCs2kXltWtc1W_4core3cmp9PartialEq2eqAtom.id) ctx (publicKeyEqSpec ptrA ptrB dqA dqB pkA pkB) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvXs6_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKeyNtNtCs2kXltWtc1W_4core3cmp9PartialEq2eqAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hcode_ct : ctx ⊢ CodeAtomLoaded ctEqAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hct := ct_eq_32_atom_ok ptrA ptrB dqA dqB pkA.bytes.toList pkB.bytes.toList hpl hcode_ct hbb
  refine abiCallOk_of_midFn_ext (ccTable := GeneratedLean.VDec.ProtoV5Core08Decomp.protoCore08_ccTable) 1 0 2 1
    GeneratedLean.VDec.ProtoV5Core08Decomp.protoCore08_l2
    [ Arm64ExtCallee.ofAbiCallOk (ccTable := GeneratedLean.VDec.ProtoV5Core08Decomp.protoCore08_ccTable) 0 1 2 1 (pl.atomAddr ctEqAtom.id)
        (fun xs => ⌜xs = [ptrA, ptrB] ∧ pkA.bytes.toList.length = 32 ∧ pkB.bytes.toList.length = 32 ∧ ptrA.toNat + 32 ≤ 2 ^ 64 ∧ ptrB.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo ptrA dqA pkA.bytes.toList ∗ ptsTo ptrB dqB pkB.bytes.toList)
        (fun _ rs => ⌜rs = [if pkA.bytes.toList == pkB.bytes.toList then 1#64 else 0#64]⌝ ∗ ptsTo ptrA dqA pkA.bytes.toList ∗ ptsTo ptrB dqB pkB.bytes.toList)
        (fun rb => by dsimp only [ctEq32Spec]; simp only [aapcs64GprVals]; sep_cancel; simp_all)
        (fun _ rb' => by dsimp only [ctEq32Spec]; simp only [aapcs64GprVals]; sep_cancel; simp_all)
        hct ]
    80
    (fun xs => ⌜xs = [ptrA, ptrB]⌝ ∗ PublicKeyAt ptrA dqA pkA ∗ PublicKeyAt ptrB dqB pkB)
    (fun _ rs => ⌜rs = [if pkA == pkB then 1#64 else 0#64]⌝ ∗ PublicKeyAt ptrA dqA pkA ∗ PublicKeyAt ptrB dqB pkB)
    (fun rb => by dsimp only [publicKeyEqSpec]; simp only [aapcs64GprVals]; sep_cancel; simp_all)
    (fun _ rb' => by dsimp only [publicKeyEqSpec]; simp only [aapcs64GprVals]; sep_cancel; simp_all)
    (fun envCtx _ _ _ hEnvCalls => by
      refine GeneratedLean.VDec.ProtoV5Core08Decomp.protoCore08_lowerSoundWith onExit pl ctx envCtx 64 _
        hcode (veneers_of_no_veneers (hpl.no_veneers _))
        (by intro d hd; simp only [GeneratedLean.VDec.ProtoV5Core08Decomp.protoCore08_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; exact le_refl 64)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [GeneratedLean.VDec.ProtoV5Core08Decomp.protoCore08_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          exact ⟨rfl, rfl, by simp [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, ctEqAtom]; rfl⟩)))
    (fun xs hLen => by
      match xs with
      | [a, b] =>
        dsimp only [PublicKeyAt]
        refine Entails.trans (by sep_perm) (pure_sepConj_elim_left (φ := [a, b] = [ptrA, ptrB]) fun hEq => ?_)
        injection hEq with ha hEq; injection hEq with hb; subst a b
        refine Entails.trans (by sep_perm) (pure_sepConj_elim_left (φ := ptrA.toNat + 32 ≤ 2 ^ 64) fun hbndA => ?_)
        refine Entails.trans (by sep_perm) (pure_sepConj_elim_left (φ := ptrB.toNat + 32 ≤ 2 ^ 64) fun hbndB => ?_)
        prog_inline; intro ab _; prog_steps
        prog_ext_call! => r0
        · exact ⟨rfl, pkA.bytes.toList_length, pkB.bytes.toList_length, hbndA, hbndB⟩
        · prog_steps
          dsimp only [matchGprList]
          change _ ⊢ _
          sep_cancel
          by_cases h : pkA = pkB <;> simp_all [publicKey_beq_eq_toList])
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
#derive_abi_frames publicKeyDeserializeSpec
private theorem ofNat64_ne_zero {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) : BitVec.ofNat 64 n ≠ 0#64 := by intro heq; have ht := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht; exact Nat.ne_of_gt hpos ht
private theorem byte_eq_of_zext32 {b c : BitVec 8} (h : BitVec.zeroExtend 32 b = BitVec.zeroExtend 32 c) : b = c := by
  ext i hi; simpa [hi, show i < 32 by omega] using congrArg (fun x => x.getLsbD i) h
private theorem byte_eq_of_zext64 {b c : BitVec 8} (h : BitVec.zeroExtend 64 b = BitVec.zeroExtend 64 c) : b = c := by
  ext i hi; simpa [hi, show i < 64 by omega] using congrArg (fun x => x.getLsbD i) h
private theorem len_leBytes64 (w : BitVec 64) : (Arm64.leBytes64 w).length = 8 := rfl
private theorem uninit_40_ok {p : BitVec 64} : ptsToUninit p 40 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 16 ∗ ptsToUninit (p + 17#64) 16 ∗ ptsToUninit (p + 33#64) 7) := by rw [ptsToUninit_add (addr := p) (m := 1) (n := 39) (by decide), ptsToUninit_add (addr := p + 1#64) (m := 16) (n := 23) (by decide), ptsToUninit_add (addr := p + 1#64 + 16#64) (m := 16) (n := 7) (by decide)]; simp only [BitVec.add_assoc]; rfl
private theorem uninit_40_e0 {p : BitVec 64} : ptsToUninit p 40 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 7 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 24) := by rw [ptsToUninit_add (addr := p) (m := 1) (n := 39) (by decide), ptsToUninit_add (addr := p + 1#64) (m := 7) (n := 32) (by decide), ptsToUninit_add (addr := p + 1#64 + 7#64) (m := 8) (n := 24) (by decide)]; simp only [BitVec.add_assoc]; rfl
private theorem uninit_40_e1 {p : BitVec 64} : ptsToUninit p 40 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 7 ∗ ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 1 ∗ ptsToUninit (p + 10#64) 30) := by rw [ptsToUninit_add (addr := p) (m := 1) (n := 39) (by decide), ptsToUninit_add (addr := p + 1#64) (m := 7) (n := 32) (by decide), ptsToUninit_add (addr := p + 1#64 + 7#64) (m := 1) (n := 31) (by decide), ptsToUninit_add (addr := p + 1#64 + 7#64 + 1#64) (m := 1) (n := 30) (by decide)]; simp only [BitVec.add_assoc]; rfl
private theorem uninit_40_e2 {p : BitVec 64} : ptsToUninit p 40 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 7 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 16) := by
  rw [ptsToUninit_add (addr := p) (m := 1) (n := 39) (by decide), ptsToUninit_add (addr := p + 1#64) (m := 7) (n := 32) (by decide), ptsToUninit_add (addr := p + 1#64 + 7#64) (m := 8) (n := 24) (by decide), ptsToUninit_add (addr := p + 1#64 + 7#64 + 8#64) (m := 8) (n := 16) (by decide)]; simp only [BitVec.add_assoc]; rfl

private theorem deserialize_v5_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc} {entryAddr : BitVec 64}
    {abPred : (AllocaId → BitVec 64) → Prop} (fn : V4Fn)
    (hfn : fn = GeneratedLean.VDec.ProtoV5Core02Decomp.protoCore02_l2 ∨ fn = GeneratedLean.VDec.ProtoV5Core07Decomp.protoCore07_l2)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (hlog : ctx ⊢ MaxLogOffCtx pl) (sr : BitVec 64) (xs : List (BitVec 64)) (hLen : xs.length = 2) :
    (ctx ∗ (⌜sr = sretPtr ∧ xs = [slicePtr, BitVec.ofNat 64 bs.length] ∧ bs.length < 2 ^ 63 ∧ sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 40 ∗ ptsTo slicePtr dqSlice bs)) ⊢
      wpProgCall arm64V4Arch .erased
        (Arm64ExtCallee.progOf 1 0 fn abPred)
        (Arm64ExtCallee.envCtxOf (ccTable := ccTable) (onExit := onExit) (ctx := ctx) (flavor := .sysv) 1 entryAddr [] (fun _ => pl.symAddr maxLogLevelFilterSym))
        { tlsBase := 0#64 } (fun o _ => onExit o) 1 0
        ((sr :: xs).map (Val.int .w64))
        (fun rets => matchGprList 0 rets fun _ => ptsTo slicePtr dqSlice bs ∗ CurvePubKeyResultOwn sretPtr .full (PublicKey.deserialize bs)) := by
  match xs with
  | [sp, len] =>
    refine Entails.trans (by sep_perm) (pure_sepConj_elim_left (φ := sr = sretPtr ∧ [sp, len] = [slicePtr, BitVec.ofNat 64 bs.length] ∧ bs.length < 2 ^ 63 ∧ sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64) fun ⟨hsr, hEq, hlen63, hsret40, hslice_bnd⟩ => ?_)
    injection hEq with hsp hEq; injection hEq with hlen; subst sr sp len
    refine ctx_extract_pers hlog ?_
    dsimp only [MaxLogOffCtx]
    rcases hfn with rfl | rfl <;> {
      cases bs with
      | nil =>
        dsimp only [PublicKey.deserialize, CurvePubKeyResultOwn, List.length_nil]
        rw [uninit_40_e0]
        prog_materialize (sretPtr + 1#64); intro pad7 hpad7
        prog_materialize (sretPtr + 16#64); intro tail24 htail24
        prog_inline; intro ab _; prog_steps
        dsimp only [matchGprList, ptsToU8, ptsToU64, Val.encodeLE]
        change _ ⊢ _
        refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ pad7))
        refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ tail24))
        refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hsret40, hpad7, htail24⟩ Entails.rfl))
        sep_cancel
      | cons b0 rest =>
        have hlen_pos : 0 < (b0 :: rest).length := by simp
        have hx1_ne : BitVec.ofNat 64 (b0 :: rest).length ≠ 0#64 := ofNat64_ne_zero hlen_pos (by omega)
        have hcons_pts : ptsTo slicePtr dqSlice (b0 :: rest) = (ptsTo slicePtr dqSlice [b0] ∗ ptsTo (slicePtr + 1#64) dqSlice rest) := by
          change ptsTo slicePtr dqSlice ([b0] ++ rest) = _; rw [ptsTo_append (by simp at hslice_bnd ⊢; omega)]; rfl
        rw [hcons_pts]
        by_cases hb0 : b0 = djbType
        · subst hb0
          by_cases h32 : 32 ≤ rest.length
          · have hdes : PublicKey.deserialize (djbType :: rest) = .ok ⟨⟨rest.take 32, by simp [List.length_take, Nat.min_eq_left h32]⟩⟩ := by
              simp [PublicKey.deserialize, h32]
            have l32 : (rest.take 32).length = 32 := by simp [h32]
            have hl16 : ((rest.take 32).take 16).length = 16 := by simp [l32]
            have hr16 : ((rest.take 32).drop 16).length = 16 := by simp [l32]
            have hrest32 : ptsTo (slicePtr + 1#64) dqSlice rest = (ptsTo (slicePtr + 1#64) dqSlice ((rest.take 32).take 16) ∗ ptsTo (slicePtr + 17#64) dqSlice ((rest.take 32).drop 16) ∗ ptsTo (slicePtr + 33#64) dqSlice (rest.drop 32)) := by
              conv => lhs; rw [← List.take_append_drop 32 rest]
              rw [ptsTo_append (by simp [l32] at hslice_bnd ⊢; omega), l32]
              conv => lhs; arg 1; rw [← List.take_append_drop 16 (rest.take 32)]
              rw [ptsTo_append (by simp [l32] at hslice_bnd ⊢), hl16]
              simp only [BitVec.add_assoc, AtomSep.sepConj_assoc]; rfl
            rw [hdes, uninit_40_ok, hrest32]
            have hjoin32 : (ptsTo (sretPtr + 1#64) .full ((rest.take 32).take 16) ∗ ptsTo (sretPtr + 17#64) .full ((rest.take 32).drop 16)) = ptsTo (sretPtr + 1#64) .full (rest.take 32) := by
              conv => rhs; rw [← List.take_append_drop 16 (rest.take 32)]
              rw [ptsTo_append (by simp [l32] at hsret40 ⊢), hl16]; simp only [BitVec.add_assoc]; rfl
            prog_materialize (sretPtr + 33#64); intro pad7 hpad7
            have hovf : evalOvfPred OvfPred.addU W.w64 (BitVec.ofNat 64 (djbType :: rest).length - 33#64) 32#64 = false := by
              simp only [evalOvfPred, W.bits, decide_eq_false_iff_not]
              have hle : 33 ≤ (djbType :: rest).length := by simp; omega
              have hmod : (BitVec.ofNat 64 (djbType :: rest).length).toNat = (djbType :: rest).length := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              bv_omega
            prog_inline; intro ab _
            prog_steps; prog_branch
            prog_steps; prog_branch
            prog_steps; simp only [hovf, Bool.false_eq_true, ↓reduceIte]
            prog_steps; prog_branch <;> {
              prog_steps
              rw [val_encodeLE_decodeLE_w128 hl16, val_encodeLE_decodeLE_w128 hr16]
              dsimp only [matchGprList, CurvePubKeyResultOwn, PublicKeyAt, ptsToU8, List.Vector.toList, Val.encodeLE]
              change _ ⊢ _
              rw [← hrest32, ← hcons_pts]
              refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ pad7))
              refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hsret40, hpad7⟩ Entails.rfl))
              refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left (by bv_omega) Entails.rfl))))
              rw [← hjoin32]
              sep_cancel
            }
          · have hdes : PublicKey.deserialize (djbType :: rest) = .error (.badKeyLength (rest.length + 1)) := by
              simp [PublicKey.deserialize, h32]
            rw [hdes, uninit_40_e2]
            have hovf : evalOvfPred OvfPred.addU W.w64 (BitVec.ofNat 64 (djbType :: rest).length - 33#64) 32#64 = true := by
              simp only [evalOvfPred, W.bits, decide_eq_true_eq]
              have hlt : (djbType :: rest).length < 33 := by simp; omega
              have hmod : (BitVec.ofNat 64 (djbType :: rest).length).toNat = (djbType :: rest).length := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              bv_omega
            prog_materialize (sretPtr + 1#64); intro pad7 hpad7
            prog_materialize (sretPtr + 24#64); intro tail16 htail16
            prog_inline; intro ab _
            prog_steps; prog_branch
            prog_steps; prog_branch
            prog_steps; simp only [hovf, ↓reduceIte]
            prog_steps
            dsimp only [matchGprList, CurvePubKeyResultOwn, ptsToU8, ptsToU64, Val.encodeLE]
            change _ ⊢ _
            rw [← hcons_pts]
            refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ pad7))
            refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ tail16))
            refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hsret40, hpad7, htail16⟩ Entails.rfl))
            simp only [List.length_cons]
            sep_cancel
        · have hdes : PublicKey.deserialize (b0 :: rest) = .error (.badKeyType b0) := by
            simp [PublicKey.deserialize, hb0]
          rw [hdes, uninit_40_e1]
          have hbne : (BitVec.zeroExtend 32 b0 != 5#32) = true := by
            simp only [bne_iff_ne, ne_eq]
            intro h5; exact hb0 (byte_eq_of_zext32 h5)
          prog_materialize (sretPtr + 1#64); intro pad7 hpad7
          prog_materialize (sretPtr + 10#64); intro tail30 htail30
          prog_inline; intro ab _
          prog_steps; prog_branch
          prog_steps; simp only [hbne, ↓reduceIte]
          prog_steps
          dsimp only [matchGprList, CurvePubKeyResultOwn, ptsToU8, Val.encodeLE]
          have h89 : (ptsTo (sretPtr + 8#64) .full [1#8] ∗ ptsTo (sretPtr + 9#64) .full [b0]) = ptsTo (sretPtr + 8#64) .full [1#8, b0] := by
            change _ = ptsTo (sretPtr + 8#64) .full ([1#8] ++ [b0])
            rw [ptsTo_append (by simp)]
            simp only [List.length_singleton, BitVec.add_assoc]; rfl
          change _ ⊢ _
          rw [← hcons_pts]
          refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ pad7))
          refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ tail30))
          refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hsret40, hpad7, htail30⟩ Entails.rfl))
          rw [← h89]
          sep_cancel
    }

theorem public_key_deserialize_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey11deserializeAtom.id)
      ctx (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs) := by
  have _ := And.intro hlog_align hlog_bnd
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey11deserializeAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  exact abiCallOk_of_midFn_ext_sret_first_extra
    (ccTable := GeneratedLean.VDec.ProtoV5Core02Decomp.protoCore02_ccTable)
    (cc := GeneratedLean.VDec.ProtoV5Core02Decomp.protoCore02_cc) 1 0 2
    GeneratedLean.VDec.ProtoV5Core02Decomp.protoCore02_l2 []
    (fun _ => pl.symAddr maxLogLevelFilterSym) 0
    (fun sr xs => ⌜sr = sretPtr ∧ xs = [slicePtr, BitVec.ofNat 64 bs.length] ∧ bs.length < 2 ^ 63 ∧ sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 40 ∗ ptsTo slicePtr dqSlice bs)
    (fun _ _ => ptsTo slicePtr dqSlice bs ∗ CurvePubKeyResultOwn sretPtr .full (PublicKey.deserialize bs))
    (fun rb => by dsimp only [publicKeyDeserializeSpec]; simp only [aapcs64GprVals]; sep_cancel; simp_all)
    (fun _ _ => Entails.rfl)
    (fun envCtx hSym _ _ _ =>
      GeneratedLean.VDec.ProtoV5Core02Decomp.protoCore02_lowerSoundWith_liveVeneers onExit pl ctx envCtx
        hcode (live_veneers_of_no_live_calls (by decide +kernel))
        (fun desc hd => by
          simp only [GeneratedLean.VDec.ProtoV5Core02Decomp.protoCore02_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd; rw [hSym]; dsimp only [Arm64ExtCallee.symAddrOf, List.foldr]; simp [maxLogLevelFilterSym]))
    (fun sr xs hLen => deserialize_v5_wp _ (Or.inl rfl) sretPtr slicePtr dqSlice bs hlog sr xs hLen)
theorem public_key_deserialize_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr publicKeyDeserializeSym) ctx
      (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs) := by
  rw [show pl.symAddr publicKeyDeserializeSym = _ from hpl.sym_21]; exact public_key_deserialize_atom_ok sretPtr slicePtr dqSlice bs hcore hlog hlog_align hlog_bnd
theorem public_key_try_from_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs4_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom.id)
      ctx (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs) := by
  have _ := And.intro hlog_align hlog_bnd
  have hcode : ctx ⊢ CodeAtomLoaded rNvXs4_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  exact abiCallOk_of_midFn_ext_sret_first_extra
    (ccTable := GeneratedLean.VDec.ProtoV5Core07Decomp.protoCore07_ccTable)
    (cc := GeneratedLean.VDec.ProtoV5Core07Decomp.protoCore07_cc) 1 0 2
    GeneratedLean.VDec.ProtoV5Core07Decomp.protoCore07_l2 []
    (fun _ => pl.symAddr maxLogLevelFilterSym) 0
    (fun sr xs => ⌜sr = sretPtr ∧ xs = [slicePtr, BitVec.ofNat 64 bs.length] ∧ bs.length < 2 ^ 63 ∧ sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 40 ∗ ptsTo slicePtr dqSlice bs)
    (fun _ _ => ptsTo slicePtr dqSlice bs ∗ CurvePubKeyResultOwn sretPtr .full (PublicKey.deserialize bs))
    (fun rb => by dsimp only [publicKeyDeserializeSpec]; simp only [aapcs64GprVals]; sep_cancel; simp_all)
    (fun _ _ => Entails.rfl)
    (fun envCtx hSym _ _ _ =>
      GeneratedLean.VDec.ProtoV5Core07Decomp.protoCore07_lowerSoundWith_liveVeneers onExit pl ctx envCtx
        hcode (live_veneers_of_no_live_calls (by decide +kernel))
        (fun desc hd => by
          simp only [GeneratedLean.VDec.ProtoV5Core07Decomp.protoCore07_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd; rw [hSym]; dsimp only [Arm64ExtCallee.symAddrOf, List.foldr]; simp [maxLogLevelFilterSym]))
    (fun sr xs hLen => deserialize_v5_wp _ (Or.inr rfl) sretPtr slicePtr dqSlice bs hlog sr xs hLen)
theorem public_key_try_from_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr publicKeyTryFromSym) ctx
      (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs) := by
  rw [show pl.symAddr publicKeyTryFromSym = _ from hpl.sym_55]; exact public_key_try_from_atom_ok sretPtr slicePtr dqSlice bs hcore hlog hlog_align hlog_bnd
@[expose] def publicKeySerializeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey) (physAvail slotsAvail : Nat) : AbiSpec := { stackNeed := (32 + m.mallocStackNeed), pre := (fun rb => ⌜rb.x0 = pkPtr ∧ mallocPhysCost 33 ≤ physAvail ∧ mallocSlotsCost 33 ≤ slotsAvail⌝ ∗ PublicKeyAt pkPtr dqPk pk ∗ m.Heap physAvail slotsAvail), post := (fun _ rb' => PublicKeyAt pkPtr dqPk pk ∗ BoxSliceRegsOwn m.Block rb'.x0 rb'.x1 pk.serialize ∗ m.Heap (physAvail - mallocPhysCost 33) (slotsAvail - mallocSlotsCost 33)) }
#derive_abi_frames publicKeySerializeSpec
private abbrev rdlAllocPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) (xs : List (BitVec 64)) : SepProp :=
  let req := (xs.headD 0#64).toNat
  let align := (xs.getD 1 0#64).toNat
  ⌜1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
    mallocPhysCost req ≤ physAvail ∧ mallocSlotsCost req ≤ slotsAvail⌝ ∗
  m.Heap physAvail slotsAvail

private abbrev rdlAllocPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) (xs rs : List (BitVec 64)) : SepProp :=
  let req := (xs.headD 0#64).toNat
  let ptr := rs.headD 0#64
  ⌜ptr ≠ 0#64 ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
  ptsToUninit ptr req ∗ m.Block ptr req ∗
  m.Heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req)

theorem public_key_serialize_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom.id) ctx (publicKeySerializeSpec m pkPtr dqPk pk physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hshim := rt.rust_no_alloc_shim_ok (onExit := onExit) hrt
  have halloc := rt.rust_alloc_ok m physAvail slotsAvail hrt hm
  refine abiCallOk_of_midFn_ext_extra (ccTable := GeneratedLean.VDec.ProtoV5Core03Decomp.protoCore03_ccTable) 3 0 1 2
    GeneratedLean.VDec.ProtoV5Core03Decomp.protoCore03_l2
    [ Arm64ExtCallee.ofAbiCallOk (ccTable := GeneratedLean.VDec.ProtoV5Core03Decomp.protoCore03_ccTable) 0 1 0 0 (pl.symAddr rustNoAllocShimSym)
        (fun _ => emp) (fun _ _ => emp) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim,
      Arm64ExtCallee.ofAbiCallOk (ccTable := GeneratedLean.VDec.ProtoV5Core03Decomp.protoCore03_ccTable) 1 2 2 1 (pl.symAddr rustAllocSym)
        (rdlAllocPre m physAvail slotsAvail) (rdlAllocPost m physAvail slotsAvail)
        (fun _ => by dsimp only [rdlAllocSpec, rdlAllocPre]; simp only [aapcs64GprVals, List.headD, List.getD]; exact Entails.rfl)
        (fun _ _ => by dsimp only [rdlAllocSpec, rdlAllocPost]; simp only [aapcs64GprVals, List.headD]; sep_cancel; tauto) halloc ]
    (fun _ => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error")
    (32 + m.mallocStackNeed)
    (fun xs => ⌜xs = [pkPtr] ∧ mallocPhysCost 33 ≤ physAvail ∧ mallocSlotsCost 33 ≤ slotsAvail⌝ ∗ PublicKeyAt pkPtr dqPk pk ∗ m.Heap physAvail slotsAvail)
    (fun _ rs => PublicKeyAt pkPtr dqPk pk ∗ BoxSliceRegsOwn m.Block (rs.headD 0#64) (rs.getD 1 0#64) pk.serialize ∗ m.Heap (physAvail - mallocPhysCost 33) (slotsAvail - mallocSlotsCost 33))
    (fun rb => by dsimp only [publicKeySerializeSpec]; simp only [aapcs64GprVals]; sep_cancel; simp_all)
    (fun _ _ => by dsimp only [publicKeySerializeSpec]; simp only [aapcs64GprVals, List.headD, List.getD]; exact Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      GeneratedLean.VDec.ProtoV5Core03Decomp.protoCore03_lowerSoundWith onExit pl ctx envCtx m.mallocStackNeed _
        hcode (veneers_of_no_veneers (hpl.no_veneers _))
        (by intro d hd; simp only [GeneratedLean.VDec.ProtoV5Core03Decomp.protoCore03_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl <;> simp only [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, rustNoAllocShimSpec, rdlAllocSpec, List.foldr] <;> norm_num)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [GeneratedLean.VDec.ProtoV5Core03Decomp.protoCore03_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl
          · exact ⟨rfl, rfl, by dsimp only [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]; simp [rustNoAllocShimSym]⟩
          · exact ⟨rfl, rfl, by dsimp only [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]; simp [rustAllocSym]⟩
          · exact ⟨rfl, rfl, by dsimp only [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]; simp⟩)))
    (fun xs hLen => by
      match xs with
      | [a] =>
        dsimp only [PublicKeyAt]
        refine Entails.trans (by sep_perm) (pure_sepConj_elim_left (φ := [a] = [pkPtr] ∧ mallocPhysCost 33 ≤ physAvail ∧ mallocSlotsCost 33 ≤ slotsAvail) fun ⟨hEq, hphys, hslots⟩ => ?_)
        injection hEq with ha; subst a
        refine Entails.trans (by sep_perm) (pure_sepConj_elim_left (φ := pkPtr.toNat + 32 ≤ 2 ^ 64) fun hpk32 => ?_)
        prog_inline; intro ab _; prog_steps
        prog_ext_call! => _
        prog_steps
        prog_ext_call! => ptr
        dsimp only [List.headD]
        refine Entails.trans (by sep_perm) (pure_sepConj_elim_left (φ := ptr ≠ 0#64 ∧ ptr.toNat + (33#64 : BitVec 64).toNat ≤ 2 ^ 64) fun ⟨hne, hbnd⟩ => ?_)
        have h33 : (33#64 : BitVec 64).toNat = 33 := rfl
        rw [h33] at hbnd ⊢
        prog_steps; prog_branch
        have hpk_len : pk.bytes.toList.length = 32 := pk.bytes.toList_length
        have hl16 : (pk.bytes.toList.take 16).length = 16 := by simp [hpk_len]
        have hr16 : (pk.bytes.toList.drop 16).length = 16 := by simp [hpk_len]
        have hpk_split : ptsTo pkPtr dqPk pk.bytes.toList = (ptsTo pkPtr dqPk (pk.bytes.toList.take 16) ∗ ptsTo (pkPtr + 16#64) dqPk (pk.bytes.toList.drop 16)) := by
          conv => lhs; rw [← List.take_append_drop 16 pk.bytes.toList]
          rw [ptsTo_append (by simp [hpk_len] at hpk32 ⊢), hl16]
        have hu_split : ptsToUninit ptr 33 = (ptsToUninit ptr 1 ∗ ptsToUninit (ptr + 1#64) 16 ∗ ptsToUninit (ptr + 17#64) 16) := by
          rw [ptsToUninit_add (addr := ptr) (m := 1) (n := 32) (by decide), ptsToUninit_add (addr := ptr + 1#64) (m := 16) (n := 16) (by decide)]; simp only [BitVec.add_assoc]; rfl
        rw [hpk_split, hu_split]
        prog_steps
        dsimp only [matchGprList, BoxSliceRegsOwn, List.headD, List.getD]
        rw [val_encodeLE_decodeLE_w128 hl16, val_encodeLE_decodeLE_w128 hr16]
        have hser_len : pk.serialize.length = 33 := by simp [PublicKey.serialize, hpk_len]
        have hjoin : (ptsTo ptr .full [5#8] ∗ ptsTo (ptr + 1#64) .full (pk.bytes.toList.take 16) ∗ ptsTo (ptr + 17#64) .full (pk.bytes.toList.drop 16)) = ptsTo ptr .full pk.serialize := by
          have hser : pk.serialize = [5#8] ++ (pk.bytes.toList.take 16 ++ pk.bytes.toList.drop 16) := by
            simp [PublicKey.serialize, djbType, List.take_append_drop]
          rw [hser, ptsTo_append (by simp [hpk_len] at hbnd ⊢), List.length_singleton, ptsTo_append (by simp [hpk_len] at hbnd ⊢), hl16]
          simp only [BitVec.add_assoc]; rfl
        change _ ⊢ _
        rw [← hpk_split]
        simp only [hser_len, show ¬(33 = 0) by decide, ↓reduceIte]
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨by decide, hne, hbnd, rfl⟩ Entails.rfl)))
        rw [← hjoin]
        sep_cancel)
theorem public_key_serialize_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx (publicKeySerializeSpec m pkPtr dqPk pk physAvail slotsAvail) := by rw [show pl.symAddr publicKeySerializeSym = _ from hpl.sym_25]; exact public_key_serialize_atom_ok m pkPtr dqPk pk physAvail slotsAvail hpl rt hcore hrt hm
@[expose] def privateKeySerializeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr skPtr : BitVec 64) (dqSk : Dfrac) (sk : PrivateKey) (physAvail slotsAvail : Nat) : AbiSpec := { stackNeed := (32 + m.mallocStackNeed), pre := (fun rb => ⌜rb.x8 = sretPtr ∧ rb.x0 = skPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗ ptsToUninit sretPtr 24 ∗ PrivateKeyAt skPtr dqSk sk ∗ m.Heap physAvail slotsAvail), post := (fun _ _ => PrivateKeyAt skPtr dqSk sk ∗ RustVecU8Own m.Block sretPtr .full sk.bytes.toList ∗ m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)) }
#derive_abi_frames privateKeySerializeSpec
theorem private_key_serialize_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr skPtr : BitVec 64) (dqSk : Dfrac) (sk : PrivateKey) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom.id) ctx (privateKeySerializeSpec m sretPtr skPtr dqSk sk physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hshim := rt.rust_no_alloc_shim_ok (onExit := onExit) hrt
  have halloc := rt.rust_alloc_ok m physAvail slotsAvail hrt hm
  refine abiCallOk_of_midFn_ext_sret_first_extra (ccTable := GeneratedLean.VDec.ProtoV5Core05Decomp.protoCore05_ccTable)
    (cc := GeneratedLean.VDec.ProtoV5Core05Decomp.protoCore05_cc) 3 0 1
    GeneratedLean.VDec.ProtoV5Core05Decomp.protoCore05_l2
    [ Arm64ExtCallee.ofAbiCallOk (ccTable := GeneratedLean.VDec.ProtoV5Core05Decomp.protoCore05_ccTable) 0 1 0 0 (pl.symAddr rustNoAllocShimSym)
        (fun _ => emp) (fun _ _ => emp) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim,
      Arm64ExtCallee.ofAbiCallOk (ccTable := GeneratedLean.VDec.ProtoV5Core05Decomp.protoCore05_ccTable) 1 2 2 1 (pl.symAddr rustAllocSym)
        (rdlAllocPre m physAvail slotsAvail) (rdlAllocPost m physAvail slotsAvail)
        (fun _ => by dsimp only [rdlAllocSpec, rdlAllocPre]; simp only [aapcs64GprVals, List.headD, List.getD]; exact Entails.rfl)
        (fun _ _ => by dsimp only [rdlAllocSpec, rdlAllocPost]; simp only [aapcs64GprVals, List.headD]; sep_cancel; tauto) halloc ]
    (fun _ => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error")
    (32 + m.mallocStackNeed)
    (fun sr xs => ⌜sr = sretPtr ∧ xs = [skPtr] ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗ ptsToUninit sretPtr 24 ∗ PrivateKeyAt skPtr dqSk sk ∗ m.Heap physAvail slotsAvail)
    (fun _ _ => PrivateKeyAt skPtr dqSk sk ∗ RustVecU8Own m.Block sretPtr .full sk.bytes.toList ∗ m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32))
    (fun rb => by dsimp only [privateKeySerializeSpec]; simp only [aapcs64GprVals]; sep_cancel; simp_all)
    (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      GeneratedLean.VDec.ProtoV5Core05Decomp.protoCore05_lowerSoundWith onExit pl ctx envCtx m.mallocStackNeed _
        hcode (veneers_of_no_veneers (hpl.no_veneers _))
        (by intro d hd; simp only [GeneratedLean.VDec.ProtoV5Core05Decomp.protoCore05_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl <;> simp only [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, rustNoAllocShimSpec, rdlAllocSpec, List.foldr] <;> norm_num)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [GeneratedLean.VDec.ProtoV5Core05Decomp.protoCore05_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl
          · exact ⟨rfl, rfl, by dsimp only [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]; simp [rustNoAllocShimSym]⟩
          · exact ⟨rfl, rfl, by dsimp only [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]; simp [rustAllocSym]⟩
          · exact ⟨rfl, rfl, by dsimp only [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]; simp⟩)))
    (fun sr xs hLen => by
      match xs with
      | [a] =>
        dsimp only [PrivateKeyAt]
        refine Entails.trans (by sep_perm) (pure_sepConj_elim_left (φ := sr = sretPtr ∧ [a] = [skPtr] ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail) fun ⟨hsr, hEq, hsret24, hphys, hslots⟩ => ?_)
        injection hEq with ha; subst sr a
        refine Entails.trans (by sep_perm) (pure_sepConj_elim_left (φ := skPtr.toNat + 32 ≤ 2 ^ 64) fun hsk32 => ?_)
        prog_inline; intro ab _; prog_steps
        prog_ext_call! => _
        prog_steps
        prog_ext_call! => ptr
        dsimp only [List.headD]
        refine Entails.trans (by sep_perm) (pure_sepConj_elim_left (φ := ptr ≠ 0#64 ∧ ptr.toNat + (32#64 : BitVec 64).toNat ≤ 2 ^ 64) fun ⟨hne, hbnd⟩ => ?_)
        have h32 : (32#64 : BitVec 64).toNat = 32 := rfl
        rw [h32] at hbnd ⊢
        prog_steps; prog_branch
        have hsk_len : sk.bytes.toList.length = 32 := sk.bytes.toList_length
        have hl16 : (sk.bytes.toList.take 16).length = 16 := by simp [hsk_len]
        have hr16 : (sk.bytes.toList.drop 16).length = 16 := by simp [hsk_len]
        have hsk_split : ptsTo skPtr dqSk sk.bytes.toList = (ptsTo skPtr dqSk (sk.bytes.toList.take 16) ∗ ptsTo (skPtr + 16#64) dqSk (sk.bytes.toList.drop 16)) := by
          conv => lhs; rw [← List.take_append_drop 16 sk.bytes.toList]
          rw [ptsTo_append (by simp [hsk_len] at hsk32 ⊢), hl16]
        have hu_sret : ptsToUninit sretPtr 24 = (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 16#64) 8) := by
          rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 16) (by decide), ptsToUninit_add (addr := sretPtr + 8#64) (m := 8) (n := 8) (by decide)]; simp only [BitVec.add_assoc]; rfl
        have hu_buf : ptsToUninit ptr 32 = (ptsToUninit ptr 16 ∗ ptsToUninit (ptr + 16#64) 16) := by
          rw [ptsToUninit_add (addr := ptr) (m := 16) (n := 16) (by decide)]
        rw [hsk_split, hu_sret, hu_buf]
        prog_steps
        dsimp only [matchGprList, RustVecU8Own]
        rw [val_encodeLE_decodeLE_w128 hl16, val_encodeLE_decodeLE_w128 hr16]
        have hjoin_sk : (ptsTo ptr .full (sk.bytes.toList.take 16) ∗ ptsTo (ptr + 16#64) .full (sk.bytes.toList.drop 16)) = ptsTo ptr .full sk.bytes.toList := by
          conv => rhs; rw [← List.take_append_drop 16 sk.bytes.toList]
          rw [ptsTo_append (by simp [hsk_len] at hbnd ⊢), hl16]
        change _ ⊢ _
        rw [← hsk_split]
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ 32)))
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ ptr)))
        simp only [hsk_len, show ¬(32 = 0) by decide, ↓reduceIte, Nat.sub_self, AtomSep.ptsToUninit_zero, ptsToU64]
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hsret24, by decide, by decide, hne, hbnd⟩ Entails.rfl)))
        rw [← hjoin_sk]
        sep_cancel)
theorem private_key_serialize_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr skPtr : BitVec 64) (dqSk : Dfrac) (sk : PrivateKey) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr privateKeySerializeSym) ctx (privateKeySerializeSpec m sretPtr skPtr dqSk sk physAvail slotsAvail) := by rw [show pl.symAddr privateKeySerializeSym = _ from hpl.sym_37]; exact private_key_serialize_atom_ok m sretPtr skPtr dqSk sk physAvail slotsAvail hpl rt hcore hrt hm
@[expose] def CurveAgreementResultOwn (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail : Nat) (sretPtr : BitVec 64) (sk : PrivateKey) (pk : PublicKey) : SepProp :=
  let dhBytes := (x25519Ref sk.bytes pk.bytes).toList
  if dhBytes == List.replicate 32 0#8 then
    ∃ₛ pad15 : List (BitVec 8), ⌜sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ pad15.length = 15⌝ ∗ ptsToU64 sretPtr .full 1#64 ∗ ptsTo (sretPtr + 8#64) .full (3#8 :: pad15) ∗ heap physAvail slotsAvail
  else
    ⌜sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToU64 sretPtr .full 0#64 ∗ RustBoxSliceOwn block (sretPtr + 8#64) .full dhBytes ∗ heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)
@[expose] def privateKeyCalculateAgreementSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr skPtr pkPtr : BitVec 64) (dqSk dqPk : Dfrac) (sk : PrivateKey) (pk : PublicKey) (physAvail slotsAvail : Nat) : AbiSpec := { stackNeed := (4256 + m.mallocStackNeed), pre := (fun rb => ⌜rb.x8 = sretPtr ∧ rb.x0 = skPtr ∧ rb.x1 = pkPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗ ptsToUninit sretPtr 24 ∗ PrivateKeyAt skPtr dqSk sk ∗ PublicKeyAt pkPtr dqPk pk ∗ m.Heap physAvail slotsAvail), post := (fun _ _ => PrivateKeyAt skPtr dqSk sk ∗ PublicKeyAt pkPtr dqPk pk ∗ CurveAgreementResultOwn m.Heap m.Block physAvail slotsAvail sretPtr sk pk) }
#derive_abi_frames privateKeyCalculateAgreementSpec
private def ctEq32ZeroSpec (pl : LinkPlacement) (ptrA : BitVec 64) (dqA : Dfrac) (bsA : List (BitVec 8)) : AbiSpec := { stackNeed := (64), pre := (fun rb => ⌜rb.x0 = ptrA ∧ rb.x1 = pl.atomAddr cst32Atom.id ∧ bsA.length = 32 ∧ ptrA.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo ptrA dqA bsA), post := (fun _ rb' => ⌜rb'.x0 = if bsA == List.replicate 32 0#8 then 1#64 else 0#64⌝ ∗ ptsTo ptrA dqA bsA) }
private theorem cst32_extract (pl : LinkPlacement) : RODataAtomLoaded cst32Atom pl ⊢ ⌜(pl.atomAddr cst32Atom.id).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr cst32Atom.id) .discarded (List.replicate 32 0#8) := by
  refine Entails.trans (AtomSep.assert_pure_left (AtomSep.ObjLink.roDataAtomLoaded_bounds cst32Atom pl)) ?_
  apply pure_sepConj_elim_left; intro ⟨_, hb48⟩
  have hsz : cst32Atom.size = 32 := by decide
  have hbs : cst32Atom.bytes = List.replicate 32 0#8 := by decide
  rw [hsz] at hb48; exact pure_sepConj_intro_left (by omega)
    (by rw [← hbs]; exact AtomSep.ObjLink.roDataAtomLoaded_noRelocs (by decide) (by decide))
private theorem ct_eq_32_zero_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (ptrA : BitVec 64) (dqA : Dfrac) (bsA : List (BitVec 8)) (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded ctEqAtom pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) : AbiCallOk onExit (pl.atomAddr ctEqAtom.id) ctx (ctEq32ZeroSpec pl ptrA dqA bsA) := by
  have hcst : ctx ⊢ ⌜(pl.atomAddr cst32Atom.id).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr cst32Atom.id) .discarded (List.replicate 32 0#8) := Entails.trans hro (Entails.trans (by unfold ProtocolMergedRoCtx; sep_cancel) (cst32_extract pl)); have hdup : ctx ⊢ ctx ∗ (⌜(pl.atomAddr cst32Atom.id).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr cst32Atom.id) .discarded (List.replicate 32 0#8)) := Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ hcst); have hbase := ct_eq_32_atom_ok ptrA (pl.atomAddr cst32Atom.id) dqA .discarded bsA
    (List.replicate 32 0#8) hpl hcode hbb
  intro rb cap hsp hcap; dsimp only [ctEq32ZeroSpec]; refine Reaches.mono_pre (Entails.trans (sepConj_mono_left _ hdup) ?_)
    (Reaches.mono_post ?_ (hbase rb cap hsp hcap))
  · dsimp only [ctEq32Spec]; sep_cancel; refine ⟨?_, ?_, ?_, by decide, ?_, ?_⟩ <;> tauto
  · intro pc'; dsimp only [ctEq32Spec]; apply sepConj_mono_right; apply sepExists_mono; intro rb'; sep_cancel
private theorem clamp_join4 {sk : List (BitVec 8)} (hsk : sk.length = 32) :
    [sk[0] &&& 0xf8#8] ++ (sk.drop 1).take 14 ++ (sk.drop 15).take 16 ++ [(sk[31] &&& 0x7f#8) ||| 0x40#8] = clampScalarBytes sk := by
  have hcl : (clampScalarBytes sk).length = 32 := by simp [clampScalarBytes, hsk]
  apply List.ext_getElem (by simp [hsk, hcl])
  intro i hi1 hi2
  have hi : i < 32 := by simpa [hcl] using hi2
  by_cases h0 : i = 0
  · subst h0; simp [clampScalarBytes, hsk]
  · by_cases h31 : i = 31
    · subst h31; simp [clampScalarBytes, hsk]
    · have hcl_i : (clampScalarBytes sk)[i]'(by omega) = sk[i] := by
        simp only [clampScalarBytes, List.getElem_append, List.length_append, List.length_singleton,
          List.length_take, List.length_drop, hsk, List.getElem_take, List.getElem_drop]
        split_ifs <;> first | (exfalso; omega) | (congr 1; try omega)
      rw [hcl_i]
      simp only [List.getElem_append, List.length_append, List.length_take, List.length_drop, List.length_singleton, hsk]
      split_ifs <;> first | (exfalso; omega) | (simp only [List.getElem_take, List.getElem_drop]; congr 1; try omega)

private theorem join_16_16 {bs : List (BitVec 8)} (h : bs.length = 32) :
    (bs.take 16) ++ ((bs.drop 16).take 16) = bs := by
  rw [show (bs.drop 16).take 16 = bs.drop 16 by rw [List.take_of_length_le (by simp [h])], List.take_append_drop]

private theorem ptsTo_split_32 {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (h : bs.length = 32) (_hbnd : p.toNat + 32 ≤ 2 ^ 64) :
    ptsTo p dq bs = (ptsTo p dq (bs.take 16) ∗ ptsTo (p + 16#64) dq (bs.drop 16)) := by
  conv => lhs; rw [← List.take_append_drop 16 bs]
  rw [ptsTo_append (by simp [h]), List.length_take, h]; rfl

private theorem elim_bupd_ent {P Q R : SepProp} [AtomSep.IPM.ElimBupd (L := AtomSep.IPM.instIpmLogicAtomSep) R]
    (h1 : P ⊢ |==> Q) (h2 : Q ⊢ R) : P ⊢ R :=
  Entails.trans (Entails.trans h1 (AtomSep.bupd_mono h2))
    (@AtomSep.IPM.ElimBupd.elim_bupd SepProp AtomSep.IPM.instIpmLogicAtomSep R _)

private theorem clamp_lo_v5 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 32 b &&& 248#32) = b &&& 0xf8#8 := by
  revert b; decide

private theorem clamp_hi_v5 (b : BitVec 8) :
    BitVec.truncate 8 (bvInsertBits 0 6 64#32 (BitVec.zeroExtend 32 b)) = (b &&& 0x7f#8) ||| 0x40#8 := by
  revert b; decide

theorem private_key_calculate_agreement_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp} {F : ShaCompress} {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)} (m : MallocngIface onExit pl) (sretPtr skPtr pkPtr : BitVec 64) (dqSk dqPk : Dfrac) (sk : PrivateKey) (pk : PublicKey) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl) (crypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) : AbiCallOk onExit (pl.atomAddr rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreementAtom.id) ctx (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr dqSk dqPk sk pk physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreementAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hcode_ct : ctx ⊢ CodeAtomLoaded ctEqAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hsk_len : sk.bytes.toList.length = 32 := sk.bytes.toList_length
  have hpk_len : pk.bytes.toList.length = 32 := pk.bytes.toList_length
  let clSk : List (BitVec 8) := clampScalarBytes sk.bytes.toList
  have hcl_len : clSk.length = 32 := by simp [clSk, clampScalarBytes, hsk_len]
  let dhBytes : List (BitVec 8) := (x25519Ref sk.bytes pk.bytes).toList
  have hdh_len : dhBytes.length = 32 := (x25519Ref sk.bytes pk.bytes).toList_length
  have hdh_eq : x25519 clSk pk.bytes.toList = dhBytes := by
    dsimp only [clSk, dhBytes]; rw [x25519_clampScalarBytes hsk_len]; rfl
  have hdh_ok : AbiCallOk onExit (pl.symAddr x25519DiffieHellmanSym) ctx {
      stackNeed := 4096
      pre := fun rb => ⌜rb.x0.toNat + 32 ≤ 2 ^ 64 ∧ rb.x1.toNat + 32 ≤ 2 ^ 64 ∧ rb.x8.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo rb.x0 .full clSk ∗ ptsTo rb.x1 .full pk.bytes.toList ∗ ptsToUninit rb.x8 32
      post := fun rb _ => ptsTo rb.x0 .full clSk ∗ ptsTo rb.x1 .full pk.bytes.toList ∗ ptsTo rb.x8 .full dhBytes } := by
    intro rb cap hsp hcap
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (crypto.x25519_dh_ok rb.x0 rb.x1 rb.x8 .full .full clSk pk.bytes.toList rb cap hsp hcap))
    · dsimp only [DefsSpecsCrypto.x25519DhCallSpec]; sep_cancel; exact ⟨rfl, rfl, rfl, hcl_len, hpk_len, by tauto⟩
    · intro pc'; dsimp only [DefsSpecsCrypto.x25519DhCallSpec]; rw [hdh_eq]; exact Entails.rfl
  have hsh_drop_ok : AbiCallOk onExit (pl.symAddr x25519SharedSecretDropSym) ctx {
      stackNeed := 512
      pre := fun rb => ⌜rb.x0.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo rb.x0 .full dhBytes
      post := fun rb _ => ptsToUninit rb.x0 32 } := by
    intro rb cap hsp hcap
    refine Reaches.mono_pre ?_ (crypto.x25519_shared_drop_ok rb.x0 dhBytes rb cap hsp hcap)
    dsimp only [DefsSpecsCrypto.x25519Drop32CallSpec]; sep_cancel
  have hct_ok : AbiCallOk onExit (pl.atomAddr ctEqAtom.id) ctx {
      stackNeed := 64
      pre := fun rb => ⌜rb.x1 = pl.atomAddr cst32Atom.id ∧ rb.x0.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo rb.x0 .full dhBytes
      post := fun rb rb' => ⌜rb'.x0 = if dhBytes == List.replicate 32 0#8 then 1#64 else 0#64⌝ ∗ ptsTo rb.x0 .full dhBytes } := by
    intro rb cap hsp hcap
    refine Reaches.mono_pre ?_ (ct_eq_32_zero_atom_ok rb.x0 .full dhBytes hpl hcode_ct hro hbb rb cap hsp hcap)
    dsimp only [ctEq32ZeroSpec]; sep_cancel; exact ⟨rfl, by tauto, hdh_len, by tauto⟩
  have hst_drop_ok : AbiCallOk onExit (pl.symAddr x25519StaticSecretDropSym) ctx {
      stackNeed := 512
      pre := fun rb => ⌜rb.x0.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo rb.x0 .full clSk
      post := fun rb _ => ptsToUninit rb.x0 32 } := by
    intro rb cap hsp hcap
    refine Reaches.mono_pre ?_ (crypto.x25519_static_drop_ok rb.x0 clSk rb cap hsp hcap)
    dsimp only [DefsSpecsCrypto.x25519Drop32CallSpec]; sep_cancel
  have hshim := rt.rust_no_alloc_shim_ok (onExit := onExit) hrt
  have halloc := rt.rust_alloc_ok m physAvail slotsAvail hrt hm
  exact abiCallOk_of_midFn_ext_sret_first_extra
    (ccTable := GeneratedLean.VDec.ProtoV5Core04Decomp.protoCore04_ccTable)
    (cc := GeneratedLean.VDec.ProtoV5Core04Decomp.protoCore04_cc) 8 0 2
    GeneratedLean.VDec.ProtoV5Core04Decomp.protoCore04_l2
    [ Arm64ExtCallee.ofAbiCallOkSret (ccTable := GeneratedLean.VDec.ProtoV5Core04Decomp.protoCore04_ccTable) 0 1 2
        (pl.symAddr x25519DiffieHellmanSym)
        (fun sr xs => match xs with | [skP, pkP] => ⌜skP.toNat + 32 ≤ 2 ^ 64 ∧ pkP.toNat + 32 ≤ 2 ^ 64 ∧ sr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo skP .full clSk ∗ ptsTo pkP .full pk.bytes.toList ∗ ptsToUninit sr 32 | _ => ⌜False⌝)
        (fun sr xs => match xs with | [skP, pkP] => ptsTo skP .full clSk ∗ ptsTo pkP .full pk.bytes.toList ∗ ptsTo sr .full dhBytes | _ => ⌜False⌝)
        (fun rb => by simp only [aapcs64GprVals]; exact Entails.rfl)
        (fun rb _ => by simp only [aapcs64GprVals]; exact Entails.rfl)
        hdh_ok (by decide),
      Arm64ExtCallee.ofAbiCallOk (ccTable := GeneratedLean.VDec.ProtoV5Core04Decomp.protoCore04_ccTable) 1 2 1 0
        (pl.symAddr x25519SharedSecretDropSym)
        (fun xs => match xs with | [p] => ⌜p.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo p .full dhBytes | _ => ⌜False⌝)
        (fun xs _ => match xs with | [p] => ptsToUninit p 32 | _ => ⌜False⌝)
        (fun rb => by simp only [aapcs64GprVals]; exact Entails.rfl)
        (fun rb _ => by simp only [aapcs64GprVals]; exact Entails.rfl)
        hsh_drop_ok (by decide),
      Arm64ExtCallee.ofAbiCallOk (ccTable := GeneratedLean.VDec.ProtoV5Core04Decomp.protoCore04_ccTable) 3 3 2 1
        (pl.atomAddr ctEqAtom.id)
        (fun xs => match xs with | [pA, pB] => ⌜pB = pl.atomAddr cst32Atom.id ∧ pA.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo pA .full dhBytes | _ => ⌜False⌝)
        (fun xs ys => match xs, ys with | [pA, _], [r] => ⌜r = if dhBytes == List.replicate 32 0#8 then 1#64 else 0#64⌝ ∗ ptsTo pA .full dhBytes | _, _ => ⌜False⌝)
        (fun rb => by simp only [aapcs64GprVals]; exact Entails.rfl)
        (fun rb _ => by simp only [aapcs64GprVals]; exact Entails.rfl)
        hct_ok (by decide),
      Arm64ExtCallee.ofAbiCallOk (ccTable := GeneratedLean.VDec.ProtoV5Core04Decomp.protoCore04_ccTable) 4 4 0 0
        (pl.symAddr rustNoAllocShimSym)
        (fun _ => emp) (fun _ _ => emp)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        hshim (by decide),
      Arm64ExtCallee.ofAbiCallOk (ccTable := GeneratedLean.VDec.ProtoV5Core04Decomp.protoCore04_ccTable) 5 3 2 1
        (pl.symAddr rustAllocSym)
        (rdlAllocPre m physAvail slotsAvail) (rdlAllocPost m physAvail slotsAvail)
        (fun _ => by dsimp only [rdlAllocSpec, rdlAllocPre]; simp only [aapcs64GprVals, List.headD, List.getD]; exact Entails.rfl)
        (fun _ _ => by dsimp only [rdlAllocSpec, rdlAllocPost]; simp only [aapcs64GprVals, List.headD]; sep_cancel; tauto)
        halloc (by decide),
      Arm64ExtCallee.ofAbiCallOk (ccTable := GeneratedLean.VDec.ProtoV5Core04Decomp.protoCore04_ccTable) 6 5 1 1
        (pl.symAddr x25519StaticSecretDropSym)
        (fun xs => match xs with | [p] => ⌜p.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo p .full clSk | _ => ⌜False⌝)
        (fun xs _ => match xs with | [p] => ptsToUninit p 32 | _ => ⌜False⌝)
        (fun rb => by simp only [aapcs64GprVals]; exact Entails.rfl)
        (fun rb _ => by simp only [aapcs64GprVals]; exact Entails.rfl)
        hst_drop_ok (by decide) ]
    (fun s => if s == 2 then pl.atomAddr cst32Atom.id else pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc5alloc18handle_alloc_error")
    (4256 + m.mallocStackNeed)
    (fun sr xs => ⌜sr = sretPtr ∧ xs = [skPtr, pkPtr] ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail ∧ skPtr.toNat + 32 ≤ 2 ^ 64 ∧ pkPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 24 ∗ ptsTo skPtr dqSk sk.bytes.toList ∗ ptsTo pkPtr dqPk pk.bytes.toList ∗ m.Heap physAvail slotsAvail)
    (fun _ _ => PrivateKeyAt skPtr dqSk sk ∗ PublicKeyAt pkPtr dqPk pk ∗ CurveAgreementResultOwn m.Heap m.Block physAvail slotsAvail sretPtr sk pk)
    (fun rb => by dsimp only [privateKeyCalculateAgreementSpec, PrivateKeyAt, PublicKeyAt]; simp only [aapcs64GprVals]; sep_cancel; simp_all)
    (fun _ _ => by dsimp only [privateKeyCalculateAgreementSpec]; exact Entails.rfl)
    (fun envCtx hSym _ _ hEnvCalls =>
      have hL := GeneratedLean.VDec.ProtoV5Core04Decomp.protoCore04_lowerSoundWith onExit pl ctx envCtx
        (4096 + m.mallocStackNeed) _ hcode (veneers_of_no_veneers (hpl.no_veneers _))
        (by intro d hd
            simp only [GeneratedLean.VDec.ProtoV5Core04Decomp.protoCore04_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (simp only [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret, rustNoAllocShimSpec, rdlAllocSpec, List.foldr]; norm_num; try omega))
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [GeneratedLean.VDec.ProtoV5Core04Decomp.protoCore04_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨rfl, rfl, by dsimp only [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret]; simp [x25519DiffieHellmanSym]⟩
          · exact ⟨rfl, rfl, by dsimp only [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret]; simp [x25519SharedSecretDropSym]⟩
          · exact ⟨rfl, rfl, by dsimp only [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret]; simp [LinkPlacement.resolveTarget]; rfl⟩
          · exact ⟨rfl, rfl, by dsimp only [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret]; simp [rustNoAllocShimSym]⟩
          · exact ⟨rfl, rfl, by dsimp only [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret]; simp [rustAllocSym]⟩
          · exact ⟨rfl, rfl, by dsimp only [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret]; simp [x25519StaticSecretDropSym]⟩
          · exact ⟨rfl, rfl, by dsimp only [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret]; simp⟩))
        (fun d hd => by
          simp only [GeneratedLean.VDec.ProtoV5Core04Decomp.protoCore04_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd; rw [hSym]; dsimp only [Arm64ExtCallee.symAddrOf, List.foldr, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret]
          simp [LinkPlacement.resolveTarget]; rfl)
      by simpa only [show GeneratedLean.VDec.ProtoV5Core04Decomp.protoCore04_hints.frameSize + (4096 + m.mallocStackNeed) = 4256 + m.mallocStackNeed by
          dsimp only [GeneratedLean.VDec.ProtoV5Core04Decomp.protoCore04_hints]; omega] using hL)
    (fun sr xs hLen => by
      match xs with
      | [skP, pkP] =>
        refine Entails.trans (by sep_perm) (pure_sepConj_elim_left (φ := sr = sretPtr ∧ [skP, pkP] = [skPtr, pkPtr] ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail ∧ skPtr.toNat + 32 ≤ 2 ^ 64 ∧ pkPtr.toNat + 32 ≤ 2 ^ 64) fun ⟨hsr, hEq, hsret24, hphys, hslots, hsk32, hpk32⟩ => ?_)
        injection hEq with hskEq hEq; injection hEq with hpkEq; subst sr skP pkP
        have hsret_split : ptsToUninit sretPtr 24 = (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 1 ∗ ptsToUninit (sretPtr + 9#64) 15) := by
          rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 16) (by decide),
              ptsToUninit_add (addr := sretPtr + 8#64) (m := 1) (n := 15) (by decide)]
          simp only [BitVec.add_assoc]; rfl
        rw [hsret_split]
        prog_materialize (sretPtr + 9#64); intro pad15 hpad15
        prog_inline; intro ab _
        prog_alloca_split (ab 0) into [32, 32, 32, 32]
        dsimp only
        refine Entails.trans (by sep_perm) (pure_sepConj_elim_left (φ := (ab 0).toNat + 128 ≤ 2 ^ 64) fun hab128 => ?_)
        prog_enter
        prog_steps
        -- Split the first 16-byte write at `ab 0 + 1` into bytes 1..15 (kept) + bytes 15..17 (overwritten)
        have hsk_1_16 : ((sk.bytes.toList.drop 1).take 16).length = 16 := by simp [hsk_len]
        have hsk_1_split : ((sk.bytes.toList.drop 1).take 16) = ((sk.bytes.toList.drop 1).take 14) ++ ((sk.bytes.toList.drop 15).take 2) := by
          apply List.ext_getElem (by simp [hsk_len])
          intro i hi1 hi2
          simp only [List.getElem_take, List.getElem_drop, List.getElem_append, List.length_take, List.length_drop, hsk_len]
          split
          · rfl
          · congr 1; omega
        have hsk_14_len : ((sk.bytes.toList.drop 1).take 14).length = 14 := by simp [hsk_len]
        have hsk_2_len : ((sk.bytes.toList.drop 15).take 2).length = 2 := by simp [hsk_len]
        rw [Val.encodeLE_decodeLE .w128 hsk_1_16, hsk_1_split,
            ptsTo_append (by simp), hsk_14_len]
        simp only [BitVec.add_assoc, show (1#64 : BitVec 64) + 14#64 = 15#64 by decide,
            show BitVec.ofNat 64 (1 + 16) = 17#64 by decide, show (32 : Nat) - (1 + 16) = 15 by decide]
        refine elim_bupd_ent (Q := ptsToUninit (ab 0 + 15#64) 17 ∗
            ptsToUninit (ab 0) 1 ∗ ptsTo (ab 0 + 1#64) .full ((sk.bytes.toList.drop 1).take 14) ∗
            ctx ∗ ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 1 ∗ ptsTo (sretPtr + 9#64) .full pad15 ∗
            ptsTo skPtr dqSk sk.bytes.toList ∗ ptsTo pkPtr dqPk pk.bytes.toList ∗
            m.Heap physAvail slotsAvail ∗ ptsToUninit (ab 0 + 32#64) 32 ∗ ptsToUninit (ab 0 + 64#64) 32 ∗ ptsToUninit (ab 0 + 96#64) 32) ?_ ?_
        · have hu2 : ptsTo (ab 0 + 15#64) .full ((sk.bytes.toList.drop 15).take 2) ⊢ |==> ptsToUninit (ab 0 + 15#64) 2 := by
            simpa only [hsk_2_len] using ptsTo_uninit_of_full (ab 0 + 15#64) ((sk.bytes.toList.drop 15).take 2)
          have h17 : (ptsToUninit (ab 0 + 15#64) 2 ∗ ptsToUninit (ab 0 + 17#64) 15) = ptsToUninit (ab 0 + 15#64) 17 := by
            symm; rw [ptsToUninit_add (addr := ab 0 + 15#64) (m := 2) (n := 15) (by decide)]; simp only [BitVec.add_assoc]; rfl
          rw [← h17]
          refine Entails.trans ?_ (AtomSep.bupd_mono (Entails.of_eq (by
            show ptsToUninit (ab 0 + 15#64) 2 ∗ (ptsToUninit (ab 0 + 17#64) 15 ∗
              ptsToUninit (ab 0) 1 ∗ ptsTo (ab 0 + 1#64) .full ((sk.bytes.toList.drop 1).take 14) ∗
              ctx ∗ ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 1 ∗ ptsTo (sretPtr + 9#64) .full pad15 ∗
              ptsTo skPtr dqSk sk.bytes.toList ∗ ptsTo pkPtr dqPk pk.bytes.toList ∗
              m.Heap physAvail slotsAvail ∗ ptsToUninit (ab 0 + 32#64) 32 ∗ ptsToUninit (ab 0 + 64#64) 32 ∗ ptsToUninit (ab 0 + 96#64) 32) = _
            sep_perm)))
          refine Entails.trans ?_ (AtomSep.bupd_frame_r (ptsToUninit (ab 0 + 15#64) 2) _)
          refine Entails.trans ?_ (sepConj_mono_left _ hu2)
          sep_cancel
        prog_steps
        -- Normalize the 4 pieces of `ab 0` -> `clSk` and 2 pieces of `ab 0 + 96` -> `pk`
        have hsk_15_16 : ((sk.bytes.toList.drop 15).take 16).length = 16 := by simp [hsk_len]
        have hpk_0_16 : ((pk.bytes.toList.drop 0).take 16).length = 16 := by simp [hpk_len]
        have hpk_16_16 : ((pk.bytes.toList.drop 16).take 16).length = 16 := by simp [hpk_len]
        rw [Val.encodeLE_decodeLE .w128 hsk_15_16, Val.encodeLE_decodeLE .w128 hpk_0_16, Val.encodeLE_decodeLE .w128 hpk_16_16,
            clamp_lo_v5, clamp_hi_v5]
        simp only [BitVec.add_assoc, show (15#64 : BitVec 64) + 16#64 = 31#64 by decide, show (96#64 : BitVec 64) + 16#64 = 112#64 by decide]
        have hjoin_cl : (ptsTo (ab 0) .full [sk.bytes.toList[0] &&& 0xf8#8] ∗
            ptsTo (ab 0 + 1#64) .full ((sk.bytes.toList.drop 1).take 14) ∗
            ptsTo (ab 0 + 15#64) .full ((sk.bytes.toList.drop 15).take 16) ∗
            ptsTo (ab 0 + 31#64) .full [(sk.bytes.toList[31] &&& 0x7f#8) ||| 0x40#8]) = ptsTo (ab 0) .full clSk := by
          dsimp only [clSk]; rw [← clamp_join4 hsk_len]
          rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
          simp only [List.length_append, List.length_singleton, List.length_take, List.length_drop, hsk_len, AtomSep.sepConj_assoc]; rfl
        have hjoin_pk : (ptsTo (ab 0 + 96#64) .full ((pk.bytes.toList.drop 0).take 16) ∗
            ptsTo (ab 0 + 112#64) .full ((pk.bytes.toList.drop 16).take 16)) = ptsTo (ab 0 + 96#64) .full pk.bytes.toList := by
          conv => rhs; rw [← join_16_16 hpk_len]
          rw [ptsTo_append (by simp)]
          simp only [List.drop_zero, List.length_take, hpk_len, BitVec.add_assoc]; rfl
        sep_rw [Entails.of_eq hjoin_cl]
        sep_rw [Entails.of_eq hjoin_pk]
        -- Call 0: x25519_dh_ok
        prog_ext_call! => _
        · refine ⟨by bv_omega, by bv_omega, by bv_omega⟩
        have hdh_lo : (dhBytes.take 16).length = 16 := by simp [hdh_len]
        have hdh_hi : (dhBytes.drop 16).length = 16 := by simp [hdh_len]
        have hsplit_dh64 : ptsTo (ab 0 + 64#64) .full dhBytes = (ptsTo (ab 0 + 64#64) .full (dhBytes.take 16) ∗ ptsTo (ab 0 + 80#64) .full (dhBytes.drop 16)) := by
          rw [ptsTo_split_32 hdh_len (by bv_omega)]; simp only [BitVec.add_assoc]; rfl
        have hsplit_dh32 : ptsTo (ab 0 + 32#64) .full dhBytes = (ptsTo (ab 0 + 32#64) .full (dhBytes.take 16) ∗ ptsTo (ab 0 + 48#64) .full (dhBytes.drop 16)) := by
          rw [ptsTo_split_32 hdh_len (by bv_omega)]; simp only [BitVec.add_assoc]; rfl
        rw [hsplit_dh64]
        prog_steps
        rw [val_encodeLE_decodeLE_w128 hdh_lo, val_encodeLE_decodeLE_w128 hdh_hi]
        simp only [BitVec.add_assoc, show (32#64 : BitVec 64) + 16#64 = 48#64 by decide]
        sep_rw [Entails.of_eq hsplit_dh64.symm]
        sep_rw [Entails.of_eq hsplit_dh32.symm]
        -- Call 1: x25519_shared_drop_ok
        prog_ext_call! => _
        · bv_omega
        prog_steps
        -- Call 3: ct_eq_32_zero_atom_ok
        prog_ext_call! => ctRet
        · exact ⟨rfl, by bv_omega⟩
        refine Entails.trans (by sep_perm) (pure_sepConj_elim_left (φ := ctRet = if dhBytes == List.replicate 32 0#8 then 1#64 else 0#64) fun hct => ?_)
        by_cases hdh_eq0 : (dhBytes == List.replicate 32 0#8) = false
        · -- Non-zero shared secret -> ok branch
          simp only [hdh_eq0, Bool.false_eq_true, ↓reduceIte] at hct; subst ctRet
          prog_steps
          -- Demote `pad15` and rejoin `ptsToUninit (sretPtr + 8#64) 16`
          refine elim_bupd_ent (Q := ptsToUninit (sretPtr + 8#64) 16 ∗
              ptsTo (ab 0 + 32#64) .full dhBytes ∗ ptsTo (ab 0) .full clSk ∗ ptsTo (ab 0 + 96#64) .full pk.bytes.toList ∗
              ptsToUninit (ab 0 + 64#64) 32 ∗ ctx ∗ ptsToUninit sretPtr 8 ∗
              ptsTo skPtr dqSk sk.bytes.toList ∗ ptsTo pkPtr dqPk pk.bytes.toList ∗ m.Heap physAvail slotsAvail) ?_ ?_
          · have hu15 : ptsTo (sretPtr + 9#64) .full pad15 ⊢ |==> ptsToUninit (sretPtr + 9#64) 15 := by
              simpa only [hpad15] using ptsTo_uninit_of_full (sretPtr + 9#64) pad15
            have h16 : (ptsToUninit (sretPtr + 8#64) 1 ∗ ptsToUninit (sretPtr + 9#64) 15) = ptsToUninit (sretPtr + 8#64) 16 := by
              symm; rw [ptsToUninit_add (addr := sretPtr + 8#64) (m := 1) (n := 15) (by decide)]; simp only [BitVec.add_assoc]; rfl
            rw [← h16]
            refine Entails.trans ?_ (AtomSep.bupd_mono (Entails.of_eq (by
              show ptsToUninit (sretPtr + 9#64) 15 ∗ (ptsToUninit (sretPtr + 8#64) 1 ∗
                ptsTo (ab 0 + 32#64) .full dhBytes ∗ ptsTo (ab 0) .full clSk ∗ ptsTo (ab 0 + 96#64) .full pk.bytes.toList ∗
                ptsToUninit (ab 0 + 64#64) 32 ∗ ctx ∗ ptsToUninit sretPtr 8 ∗
                ptsTo skPtr dqSk sk.bytes.toList ∗ ptsTo pkPtr dqPk pk.bytes.toList ∗ m.Heap physAvail slotsAvail) = _
              sep_perm)))
            refine Entails.trans ?_ (AtomSep.bupd_frame_r (ptsToUninit (sretPtr + 9#64) 15) _)
            refine Entails.trans ?_ (sepConj_mono_left _ hu15)
            sep_cancel
          -- Call 4: rust_no_alloc_shim_ok
          prog_ext_call! => _
          prog_steps
          -- Call 5: rust_alloc_ok
          prog_ext_call! => ptr
          dsimp only [rdlAllocPost, List.headD]
          refine Entails.trans (by sep_perm) (pure_sepConj_elim_left (φ := ptr ≠ 0#64 ∧ ptr.toNat + (32#64 : BitVec 64).toNat ≤ 2 ^ 64) fun ⟨hne, hbnd⟩ => ?_)
          have h32n : (32#64 : BitVec 64).toNat = 32 := rfl
          rw [h32n] at hbnd ⊢
          rw [hsplit_dh32]
          prog_steps; prog_branch
          prog_steps
          -- Call 6: x25519_static_drop_ok
          prog_ext_call! => _r
          prog_steps
          -- Reclaim `ab 0` and pack `RustBoxSliceOwn`
          rw [val_encodeLE_decodeLE_w128 hdh_lo, val_encodeLE_decodeLE_w128 hdh_hi]
          have hjoin_ptr : (ptsTo ptr .full (dhBytes.take 16) ∗ ptsTo (ptr + 16#64) .full (dhBytes.drop 16)) = ptsTo ptr .full dhBytes :=
            (ptsTo_split_32 hdh_len hbnd).symm
          sep_rw [Entails.of_eq hsplit_dh32.symm]
          prog_reclaim
          dsimp only [matchGprList, CurveAgreementResultOwn, PrivateKeyAt, PublicKeyAt, RustBoxSliceOwn, ptsToU64, Val.encodeLE, Val.as64]
          simp only [show ((x25519Ref sk.bytes pk.bytes).toList == List.replicate 32 0#8) = false from hdh_eq0, Bool.false_eq_true, ↓reduceIte]
          change _ ⊢ _
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ ptr))))))
          simp only [show (x25519Ref sk.bytes pk.bytes).toList.length = 32 from hdh_len, show ¬(32 = 0) by decide, ↓reduceIte]
          refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hsk32 Entails.rfl))
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hpk32 Entails.rfl)))
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hsret24 Entails.rfl)))
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨by bv_omega, by decide, hne, hbnd⟩ Entails.rfl)))))
          rw [← hjoin_ptr]
          sep_cancel
        · -- All-zero shared secret -> error branch
          have hdh_t : (dhBytes == List.replicate 32 0#8) = true := Bool.eq_true_of_not_eq_false hdh_eq0
          simp only [hdh_t, ↓reduceIte] at hct; subst ctRet
          prog_steps
          -- Call 6: x25519_static_drop_ok
          prog_ext_call! => _r
          prog_steps
          prog_reclaim
          dsimp only [matchGprList, CurveAgreementResultOwn, PrivateKeyAt, PublicKeyAt, ptsToU64, Val.encodeLE, Val.as64]
          simp only [show ((x25519Ref sk.bytes pk.bytes).toList == List.replicate 32 0#8) = true from hdh_t, ↓reduceIte]
          have hjoin16 : (ptsTo (sretPtr + 8#64) .full [3#8] ∗ ptsTo (sretPtr + 9#64) .full pad15) = ptsTo (sretPtr + 8#64) .full (3#8 :: pad15) := by
            change _ = ptsTo (sretPtr + 8#64) .full ([3#8] ++ pad15)
            rw [ptsTo_append (by simp [hpad15])]
            simp only [List.length_singleton, BitVec.add_assoc]; rfl
          change _ ⊢ _
          refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hsk32 Entails.rfl))
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hpk32 Entails.rfl)))
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ pad15)))
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hsret24, hpad15⟩ Entails.rfl)))
          rw [← hjoin16]
          sep_cancel)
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
#derive_abi_frames curveKeyPairFromPubPrivSpec
private theorem uninit_72_err {p : BitVec 64} : ptsToUninit p 72 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 7 ∗ ptsToUninit (p + 8#64) 16 ∗ ptsToUninit (p + 24#64) 48) := by rw [ptsToUninit_add (addr := p) (m := 1) (n := 71) (by decide), ptsToUninit_add (addr := p + 1#64) (m := 7) (n := 64) (by decide), ptsToUninit_add (addr := p + 1#64 + 7#64) (m := 16) (n := 48) (by decide)]; simp only [BitVec.add_assoc]; rfl
private theorem uninit_72_err_priv {p : BitVec 64} : ptsToUninit p 72 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 7 ∗ ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 7 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 48) := by rw [ptsToUninit_add (addr := p) (m := 1) (n := 71) (by decide), ptsToUninit_add (addr := p + 1#64) (m := 7) (n := 64) (by decide), ptsToUninit_add (addr := p + 1#64 + 7#64) (m := 1) (n := 63) (by decide), ptsToUninit_add (addr := p + 1#64 + 7#64 + 1#64) (m := 7) (n := 56) (by decide), ptsToUninit_add (addr := p + 1#64 + 7#64 + 1#64 + 7#64) (m := 8) (n := 48) (by decide)]; simp only [BitVec.add_assoc]; rfl
private theorem uninit_72_kp_pieces {p : BitVec 64} :
    ptsToUninit p 72 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 7 ∗ ptsToUninit (p + 8#64) 16 ∗
       ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 1 ∗ ptsToUninit (p + 33#64) 1 ∗
       ptsToUninit (p + 34#64) 4 ∗ ptsToUninit (p + 38#64) 2 ∗ ptsToUninit (p + 40#64) 1 ∗
       ptsToUninit (p + 41#64) 7 ∗ ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 1 ∗
       ptsToUninit (p + 65#64) 7) := by
  rw [ptsToUninit_add (addr := p) (m := 1) (n := 71) (by decide),
      ptsToUninit_add (addr := p + 1#64) (m := 7) (n := 64) (by decide),
      ptsToUninit_add (addr := p + 1#64 + 7#64) (m := 16) (n := 48) (by decide),
      ptsToUninit_add (addr := p + 1#64 + 7#64 + 16#64) (m := 8) (n := 40) (by decide),
      ptsToUninit_add (addr := p + 1#64 + 7#64 + 16#64 + 8#64) (m := 1) (n := 39) (by decide),
      ptsToUninit_add (addr := p + 1#64 + 7#64 + 16#64 + 8#64 + 1#64) (m := 1) (n := 38) (by decide),
      ptsToUninit_add (addr := p + 1#64 + 7#64 + 16#64 + 8#64 + 1#64 + 1#64) (m := 4) (n := 34) (by decide),
      ptsToUninit_add (addr := p + 1#64 + 7#64 + 16#64 + 8#64 + 1#64 + 1#64 + 4#64) (m := 2) (n := 32) (by decide),
      ptsToUninit_add (addr := p + 1#64 + 7#64 + 16#64 + 8#64 + 1#64 + 1#64 + 4#64 + 2#64) (m := 1) (n := 31) (by decide),
      ptsToUninit_add (addr := p + 1#64 + 7#64 + 16#64 + 8#64 + 1#64 + 1#64 + 4#64 + 2#64 + 1#64) (m := 7) (n := 24) (by decide),
      ptsToUninit_add (addr := p + 1#64 + 7#64 + 16#64 + 8#64 + 1#64 + 1#64 + 4#64 + 2#64 + 1#64 + 7#64) (m := 16) (n := 8) (by decide),
      ptsToUninit_add (addr := p + 1#64 + 7#64 + 16#64 + 8#64 + 1#64 + 1#64 + 4#64 + 2#64 + 1#64 + 7#64 + 16#64) (m := 1) (n := 7) (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem ptsTo_4_uninit_3_demote {base : BitVec 64} {bs : List (BitVec 8)}
    (h4 : bs.length = 4) (_hbnd : base.toNat + 7 ≤ 2 ^ 64) :
    (ptsTo base .full bs ∗ ptsToUninit (base + 4#64) 3) ⊢
      |==> (ptsTo base .full (bs.take 3) ∗ ptsToUninit (base + 3#64) 4) := by
  have hsplit : ptsTo base .full bs = (ptsTo base .full (bs.take 3) ∗ ptsTo (base + 3#64) .full (bs.drop 3)) := by
    conv => lhs; rw [← List.take_append_drop 3 bs]
    rw [ptsTo_append (by simp [h4]), List.length_take, h4]; rfl
  have h1 : (bs.drop 3).length = 1 := by simp [h4]
  have hu1 : ptsTo (base + 3#64) .full (bs.drop 3) ⊢ |==> ptsToUninit (base + 3#64) 1 := by
    simpa only [h1] using ptsTo_uninit_of_full (base + 3#64) (bs.drop 3)
  have hjoin4 : (ptsToUninit (base + 3#64) 1 ∗ ptsToUninit (base + 4#64) 3) = ptsToUninit (base + 3#64) 4 := by
    symm; rw [ptsToUninit_add (addr := base + 3#64) (m := 1) (n := 3) (by decide)]; simp only [BitVec.add_assoc]; rfl
  rw [hsplit, ← hjoin4]
  have hp1 : ((ptsTo base .full (bs.take 3) ∗ ptsTo (base + 3#64) .full (bs.drop 3)) ∗ ptsToUninit (base + 4#64) 3) =
      (ptsTo (base + 3#64) .full (bs.drop 3) ∗ ptsTo base .full (bs.take 3) ∗ ptsToUninit (base + 4#64) 3) := by sep_perm
  rw [hp1]
  refine Entails.trans (sepConj_mono_left _ hu1) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
  exact AtomSep.bupd_mono (Entails.of_eq (by sep_perm))

private theorem kp_pub_join5 {rest : List (BitVec 8)} (h32 : 32 ≤ rest.length) :
    (((djbType :: rest).drop 1).take 4).take 3 ++ ((djbType :: rest).drop 4).take 4 ++
      ((djbType :: rest).drop 8).take 16 ++ ((djbType :: rest).drop 24).take 8 ++
      [(djbType :: rest)[32]'(by simp; omega)] =
      rest.take 32 := by
  apply List.ext_getElem (by simp; omega)
  intro i hi1 hi2
  have hi : i < 32 := by simpa [h32] using hi2
  simp only [List.getElem_append, List.length_append, List.length_take, List.length_drop,
    List.length_cons, List.getElem_take, List.getElem_drop, List.getElem_cons]
  split_ifs <;> first | omega | (congr 1; omega) | (exfalso; omega)

private theorem kp_priv_join8 {privBs : List (BitVec 8)} (hp32 : privBs.length = 32) :
    [privBs[0] &&& 0xf8#8] ++ (privBs.drop 1).take 4 ++ (privBs.drop 5).take 2 ++ [privBs[7]] ++
      ((privBs.drop 8).take 4).take 3 ++ (privBs.drop 11).take 4 ++ (privBs.drop 15).take 16 ++
      [(privBs[31] &&& 0x7f#8) ||| 0x40#8] = clampScalarBytes privBs := by
  have hcl : (clampScalarBytes privBs).length = 32 := by simp [clampScalarBytes, hp32]
  apply List.ext_getElem (by simp [hp32, hcl])
  intro i hi1 hi2
  have hi : i < 32 := by simpa [hcl] using hi2
  by_cases h0 : i = 0
  · subst h0; simp [clampScalarBytes, hp32]
  · by_cases h31 : i = 31
    · subst h31; simp [clampScalarBytes, hp32]
    · have hcl_i : (clampScalarBytes privBs)[i]'(by omega) = privBs[i] := by
        simp only [clampScalarBytes, List.getElem_append, List.length_append, List.length_singleton,
          List.length_take, List.length_drop, hp32, List.getElem_take, List.getElem_drop]
        split_ifs <;> first | (exfalso; omega) | (congr 1; omega)
      rw [hcl_i]
      simp only [List.getElem_append, List.length_append, List.length_take, List.length_drop, List.length_singleton, hp32]
      split_ifs <;> first | (exfalso; omega) | (simp only [List.getElem_take, List.getElem_drop, List.getElem_singleton]; congr 1; omega)

private theorem bupd_replace_head_store {P_prog : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {A B F : SepProp}
    (h1 : A ⊢ |==> B)
    (h2 : (B ∗ F) ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg onExit) .erased ext cfg ab onExit (.store w addrVar valVar :: rest) env k) :
    (A ∗ F) ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg onExit) .erased ext cfg ab onExit (.store w addrVar valVar :: rest) env k :=
  @elim_bupd_ent (A ∗ F) (B ∗ F) _
    (instElimBupdArm64WpOpsStore P_prog ext cfg ab onExit w addrVar valVar rest env k)
    (Entails.trans (sepConj_mono_left F h1) (AtomSep.bupd_frame_r B F)) h2

private theorem kp_block7_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] {ab : AllocaId → BitVec 64}
    (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac)
    (rest privBs pad7 : List (BitVec 8))
    (h32 : 32 ≤ rest.length) (hp32 : privBs.length = 32) (hsret72 : sretPtr.toNat + 72 ≤ 2 ^ 64) (hpad7 : pad7.length = 7) :
    (ptsTo (sretPtr + 65#64) .full pad7 ∗ ctx ∗
      ptsToUninit sretPtr 1 ∗ ptsToUninit (sretPtr + 1#64) 7 ∗ ptsToUninit (sretPtr + 8#64) 16 ∗
      ptsToUninit (sretPtr + 24#64) 8 ∗ ptsToUninit (sretPtr + 32#64) 1 ∗ ptsToUninit (sretPtr + 33#64) 1 ∗
      ptsToUninit (sretPtr + 34#64) 4 ∗ ptsToUninit (sretPtr + 38#64) 2 ∗ ptsToUninit (sretPtr + 40#64) 1 ∗
      ptsToUninit (sretPtr + 41#64) 7 ∗ ptsToUninit (sretPtr + 48#64) 16 ∗ ptsToUninit (sretPtr + 64#64) 1 ∗
      ptsTo pubPtr dqPub (djbType :: rest) ∗ ptsTo privPtr dqPriv privBs) ⊢
      wpBlockTerm
        (progArch arm64V4Arch .erased
          (Arm64ExtCallee.progOf 1 0 GeneratedLean.VDec.ProtoV5Core06Decomp.protoCore06_l2
            (FrameChunksAbLayout GeneratedLean.VDec.ProtoV5Core06Decomp.protoCore06_hints.frameSize
              GeneratedLean.VDec.ProtoV5Core06Decomp.protoCore06_hints.chunks))
          (Arm64ExtCallee.envCtxOf (ccTable := GeneratedLean.VDec.ProtoV5Core06Decomp.protoCore06_ccTable) (onExit := onExit) (ctx := ctx) (flavor := .sysv) 1
            (pl.atomAddr rNvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB5_7KeyPair23from_public_and_privateAtom.id) []
            (fun _ => pl.symAddr maxLogLevelFilterSym))
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased
        (Arm64ExtCallee.envCtxOf (ccTable := GeneratedLean.VDec.ProtoV5Core06Decomp.protoCore06_ccTable) (onExit := onExit) (ctx := ctx) (flavor := .sysv) 1
          (pl.atomAddr rNvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB5_7KeyPair23from_public_and_privateAtom.id) []
          (fun _ => pl.symAddr maxLogLevelFilterSym))
        { tlsBase := 0#64 } GeneratedLean.VDec.ProtoV5Core06Decomp.protoCore06_l2 ab
        (fun rets => matchGprList 0 rets fun _ =>
          CurveKeyPairResultOwn sretPtr .full (.ok ⟨⟨⟨rest.take 32, by simp [List.length_take, Nat.min_eq_left h32]⟩⟩, ⟨⟨clampScalarBytes privBs, by simp [clampScalarBytes, hp32]⟩⟩⟩) ∗
          ptsTo pubPtr dqPub (djbType :: rest) ∗ ptsTo privPtr dqPriv privBs)
        (fun rets => matchGprList 0 rets fun _ =>
          CurveKeyPairResultOwn sretPtr .full (.ok ⟨⟨⟨rest.take 32, by simp [List.length_take, Nat.min_eq_left h32]⟩⟩, ⟨⟨clampScalarBytes privBs, by simp [clampScalarBytes, hp32]⟩⟩⟩) ∗
          ptsTo pubPtr dqPub (djbType :: rest) ∗ ptsTo privPtr dqPriv privBs)
        (fun o _ => onExit o) 7
        [Val.int .w64 sretPtr, Val.int .w64 pubPtr, Val.int .w64 privPtr, Val.int .w64 (pubPtr + 1#64)] := by
  have hpub33 : 33 ≤ (djbType :: rest).length := by simp; omega
  prog_steps
  -- Overlap #1 at `sretPtr + 4#64`: demote byte 4 from `ptsTo (sretPtr + 1) (4B) ∗ ptsToUninit (sretPtr + 5) 3`
  have hpub_1_4 : (((djbType :: rest).drop 1).take 4).length = 4 := by simp; omega
  rw [Val.encodeLE_decodeLE .w32 hpub_1_4]
  simp only [BitVec.add_assoc, show (1#64 : BitVec 64) + 4#64 = 5#64 by decide, show (7 : Nat) - 4 = 3 by decide]
  have hd1 := ptsTo_4_uninit_3_demote (base := sretPtr + 1#64) (bs := ((djbType :: rest).drop 1).take 4) hpub_1_4 (by bv_omega)
  simp only [BitVec.add_assoc, show (1#64 : BitVec 64) + 4#64 = 5#64 by decide, show (1#64 : BitVec 64) + 3#64 = 4#64 by decide] at hd1
  rw [← AtomSep.sepConj_assoc]
  refine bupd_replace_head_store hd1 ?_
  prog_steps
  -- Overlap #2 at `sretPtr + 44#64`: demote byte 44 from `ptsTo (sretPtr + 41) (4B) ∗ ptsToUninit (sretPtr + 45) 3`
  have hpriv_8_4 : ((privBs.drop 8).take 4).length = 4 := by simp [hp32]
  rw [Val.encodeLE_decodeLE .w32 hpriv_8_4]
  simp only [BitVec.add_assoc, show (41#64 : BitVec 64) + 4#64 = 45#64 by decide, show (7 : Nat) - 4 = 3 by decide]
  have hd2 := ptsTo_4_uninit_3_demote (base := sretPtr + 41#64) (bs := (privBs.drop 8).take 4) hpriv_8_4 (by bv_omega)
  simp only [BitVec.add_assoc, show (41#64 : BitVec 64) + 4#64 = 45#64 by decide, show (41#64 : BitVec 64) + 3#64 = 44#64 by decide] at hd2
  rw [← AtomSep.sepConj_assoc]
  refine bupd_replace_head_store hd2 ?_
  prog_steps
  -- Simplify all decode/encode roundtrips and clamping
  have hpub_4_4 : (((djbType :: rest).drop 4).take 4).length = 4 := by simp; omega
  have hpub_8_16 : (((djbType :: rest).drop 8).take 16).length = 16 := by simp; omega
  have hpub_24_8 : (((djbType :: rest).drop 24).take 8).length = 8 := by simp; omega
  have hpriv_1_4 : ((privBs.drop 1).take 4).length = 4 := by simp [hp32]
  have hpriv_5_2 : ((privBs.drop 5).take 2).length = 2 := by simp [hp32]
  have hpriv_11_4 : ((privBs.drop 11).take 4).length = 4 := by simp [hp32]
  have hpriv_15_16 : ((privBs.drop 15).take 16).length = 16 := by simp [hp32]
  rw [Val.encodeLE_decodeLE .w32 hpub_4_4, Val.encodeLE_decodeLE .w128 hpub_8_16, Val.encodeLE_decodeLE .w64 hpub_24_8,
      Val.encodeLE_decodeLE .w32 hpriv_1_4, Val.encodeLE_decodeLE .w16 hpriv_5_2, Val.encodeLE_decodeLE .w32 hpriv_11_4,
      Val.encodeLE_decodeLE .w128 hpriv_15_16, clamp_lo_v5, clamp_hi_v5]
  -- Join the 5 pub pieces into `ptsTo (sretPtr + 1#64) .full (rest.take 32)`
  have hjoin_pub :
      (ptsTo (sretPtr + 1#64) .full ((((djbType :: rest).drop 1).take 4).take 3) ∗
       ptsTo (sretPtr + 4#64) .full (((djbType :: rest).drop 4).take 4) ∗
       ptsTo (sretPtr + 8#64) .full (((djbType :: rest).drop 8).take 16) ∗
       ptsTo (sretPtr + 24#64) .full (((djbType :: rest).drop 24).take 8) ∗
       ptsTo (sretPtr + 32#64) .full [(djbType :: rest)[32]]) =
      ptsTo (sretPtr + 1#64) .full (rest.take 32) := by
    rw [← kp_pub_join5 h32]
    rw [ptsTo_append (by simp; bv_omega), ptsTo_append (by simp; bv_omega), ptsTo_append (by simp; bv_omega), ptsTo_append (by simp; bv_omega)]
    simp only [List.length_append, List.length_take, List.length_drop, List.length_cons,
      show min 3 (min 4 (rest.length + 1 - 1)) = 3 by omega,
      show min 4 (rest.length + 1 - 4) = 4 by omega,
      show min 16 (rest.length + 1 - 8) = 16 by omega,
      show min 8 (rest.length + 1 - 24) = 8 by omega,
      BitVec.add_assoc, AtomSep.sepConj_assoc]; rfl
  -- Join the 8 priv pieces into `ptsTo (sretPtr + 33#64) .full (clampScalarBytes privBs)`
  have hjoin_priv :
      (ptsTo (sretPtr + 33#64) .full [privBs[0] &&& 0xf8#8] ∗
       ptsTo (sretPtr + 34#64) .full ((privBs.drop 1).take 4) ∗
       ptsTo (sretPtr + 38#64) .full ((privBs.drop 5).take 2) ∗
       ptsTo (sretPtr + 40#64) .full [privBs[7]] ∗
       ptsTo (sretPtr + 41#64) .full (((privBs.drop 8).take 4).take 3) ∗
       ptsTo (sretPtr + 44#64) .full ((privBs.drop 11).take 4) ∗
       ptsTo (sretPtr + 48#64) .full ((privBs.drop 15).take 16) ∗
       ptsTo (sretPtr + 64#64) .full [(privBs[31] &&& 0x7f#8) ||| 0x40#8]) =
      ptsTo (sretPtr + 33#64) .full (clampScalarBytes privBs) := by
    rw [← kp_priv_join8 hp32]
    rw [ptsTo_append (by simp [hp32]), ptsTo_append (by simp [hp32]),
        ptsTo_append (by simp [hp32]), ptsTo_append (by simp [hp32]),
        ptsTo_append (by simp [hp32]), ptsTo_append (by simp [hp32]),
        ptsTo_append (by simp [hp32])]
    simp only [List.length_append, List.length_take, List.length_drop, List.length_singleton, hp32, BitVec.add_assoc, AtomSep.sepConj_assoc]; rfl
  dsimp only [matchGprList, CurveKeyPairResultOwn, KeyPairAt, PublicKeyAt, PrivateKeyAt, ptsToU8, List.Vector.toList_mk, Val.encodeLE]
  change _ ⊢ _
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad7))
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hsret72, hpad7⟩ Entails.rfl))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left (by bv_omega) Entails.rfl))))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_left _ (pure_sepConj_intro_left (by bv_omega) Entails.rfl)))))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (pure_sepConj_intro_left (by bv_omega) Entails.rfl)))))
  simp only [BitVec.add_assoc, show (1#64 : BitVec 64) + 32#64 = 33#64 by decide]
  rw [← hjoin_pub, ← hjoin_priv]
  sep_cancel

theorem curve_key_pair_from_public_and_private_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB5_7KeyPair23from_public_and_privateAtom.id)
      ctx (curveKeyPairFromPubPrivSpec sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs) := by
  have _ := And.intro hlog_align hlog_bnd
  have hcode : ctx ⊢ CodeAtomLoaded rNvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB5_7KeyPair23from_public_and_privateAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  exact abiCallOk_of_midFn_ext_sret_first_extra
    (ccTable := GeneratedLean.VDec.ProtoV5Core06Decomp.protoCore06_ccTable)
    (cc := GeneratedLean.VDec.ProtoV5Core06Decomp.protoCore06_cc) 1 0 4
    GeneratedLean.VDec.ProtoV5Core06Decomp.protoCore06_l2 []
    (fun _ => pl.symAddr maxLogLevelFilterSym) 192
    (fun sr xs => ⌜sr = sretPtr ∧ xs = [pubPtr, BitVec.ofNat 64 pubBs.length, privPtr, BitVec.ofNat 64 privBs.length] ∧ pubBs.length < 2 ^ 63 ∧ privBs.length < 2 ^ 63 ∧ sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ pubPtr.toNat + pubBs.length ≤ 2 ^ 64 ∧ privPtr.toNat + privBs.length ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 72 ∗ ptsTo pubPtr dqPub pubBs ∗ ptsTo privPtr dqPriv privBs)
    (fun _ _ => CurveKeyPairResultOwn sretPtr .full (curveKeyPairDecode pubBs privBs) ∗ ptsTo pubPtr dqPub pubBs ∗ ptsTo privPtr dqPriv privBs)
    (fun rb => by dsimp only [curveKeyPairFromPubPrivSpec]; simp only [aapcs64GprVals]; sep_cancel; simp_all)
    (fun _ _ => Entails.rfl)
    (fun envCtx hSym _ _ _ =>
      GeneratedLean.VDec.ProtoV5Core06Decomp.protoCore06_lowerSoundWith_liveVeneers onExit pl ctx envCtx
        hcode (live_veneers_of_no_live_calls (by decide +kernel))
        (fun desc hd => by
          simp only [GeneratedLean.VDec.ProtoV5Core06Decomp.protoCore06_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd; rw [hSym]; dsimp only [Arm64ExtCallee.symAddrOf, List.foldr]; simp [maxLogLevelFilterSym]))
    (fun sr xs hLen => by
      match xs with
      | [pPtr, pLen, kPtr, kLen] =>
        refine Entails.trans (by sep_perm) (pure_sepConj_elim_left (φ := sr = sretPtr ∧ [pPtr, pLen, kPtr, kLen] = [pubPtr, BitVec.ofNat 64 pubBs.length, privPtr, BitVec.ofNat 64 privBs.length] ∧ pubBs.length < 2 ^ 63 ∧ privBs.length < 2 ^ 63 ∧ sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ pubPtr.toNat + pubBs.length ≤ 2 ^ 64 ∧ privPtr.toNat + privBs.length ≤ 2 ^ 64) fun ⟨hsr, hEq, hpub63, hpriv63, hsret72, hpub_bnd, hpriv_bnd⟩ => ?_)
        injection hEq with hpPtr hEq; injection hEq with hpLen hEq; injection hEq with hkPtr hEq; injection hEq with hkLen
        subst sr pPtr pLen kPtr kLen
        refine ctx_extract_pers hlog ?_
        dsimp only [MaxLogOffCtx]
        cases pubBs with
        | nil =>
          dsimp only [curveKeyPairDecode, PublicKey.deserialize, CurveKeyPairResultOwn, List.length_nil]
          rw [uninit_72_err]
          prog_materialize (sretPtr + 1#64); intro pad7 hpad7
          prog_materialize (sretPtr + 24#64); intro tail48 htail48
          prog_inline; intro ab _; prog_steps
          dsimp only [matchGprList, ptsToU8, ptsToU64, Val.encodeLE]
          change _ ⊢ _
          refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad7))
          refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ tail48))
          refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hsret72, hpad7, htail48⟩ Entails.rfl))
          simp only [BitVec.add_assoc]
          sep_cancel
        | cons b0 rest =>
          have hlen_pos : 0 < (b0 :: rest).length := by simp
          have hx1_ne : BitVec.ofNat 64 (b0 :: rest).length ≠ 0#64 := ofNat64_ne_zero hlen_pos (by omega)
          by_cases hb0 : b0 = djbType
          · subst hb0
            have hdjb0 : (BitVec.zeroExtend 64 (djbType :: rest)[0] != 5#64) = false := rfl
            by_cases h32 : 32 ≤ rest.length
            · have hovf : evalOvfPred OvfPred.addU W.w64 (BitVec.ofNat 64 (djbType :: rest).length - 33#64) 32#64 = false := by
                simp only [evalOvfPred, W.bits, decide_eq_false_iff_not]
                have hle : 33 ≤ (djbType :: rest).length := by simp; omega
                have hmod : (BitVec.ofNat 64 (djbType :: rest).length).toNat = (djbType :: rest).length := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                bv_omega
              by_cases hp32 : privBs.length = 32
              · have hdec : curveKeyPairDecode (djbType :: rest) privBs = .ok ⟨⟨⟨rest.take 32, by simp [List.length_take, Nat.min_eq_left h32]⟩⟩, ⟨⟨clampScalarBytes privBs, by simp [clampScalarBytes, hp32]⟩⟩⟩ := by
                  simp [curveKeyPairDecode, PublicKey.deserialize, h32, hp32]
                rw [hdec, uninit_72_kp_pieces]
                prog_materialize (sretPtr + 65#64); intro pad7 hpad7
                prog_inline; intro ab _
                prog_steps; prog_branch
                prog_steps; simp only [hdjb0, Bool.false_eq_true, ↓reduceIte]
                prog_steps; simp only [hovf, Bool.false_eq_true, ↓reduceIte]
                prog_steps; prog_branch <;> {
                  prog_steps
                  simp only [hp32, show (BitVec.ofNat 64 32 != 32#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
                  refine Entails.trans ?_ (kp_block7_wp sretPtr pubPtr privPtr dqPub dqPriv rest privBs pad7 h32 hp32 hsret72 hpad7)
                  sep_cancel
                }
              · have hdec : curveKeyPairDecode (djbType :: rest) privBs = .error (.badKeyLength privBs.length) := by
                  simp [curveKeyPairDecode, PublicKey.deserialize, h32, hp32]
                have hpriv_ne : (BitVec.ofNat 64 privBs.length != 32#64) = true := by
                  simp only [bne_iff_ne, ne_eq]
                  intro heq; apply hp32; have ht := congrArg BitVec.toNat heq
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht
                rw [hdec, uninit_72_err_priv]
                prog_materialize (sretPtr + 1#64); intro pad7 hpad7
                prog_materialize (sretPtr + 9#64); intro pad7b hpad7b
                prog_materialize (sretPtr + 24#64); intro tail48 htail48
                prog_inline; intro ab _
                prog_steps; prog_branch
                prog_steps; simp only [hdjb0, Bool.false_eq_true, ↓reduceIte]
                prog_steps; simp only [hovf, Bool.false_eq_true, ↓reduceIte]
                prog_steps; prog_branch <;> {
                  prog_steps
                  simp only [hpriv_ne, ↓reduceIte]
                  prog_steps
                  dsimp only [matchGprList, CurveKeyPairResultOwn, ptsToU8, ptsToU64, Val.encodeLE]
                  have hjoin8 : (ptsTo (sretPtr + 8#64) .full [2#8] ∗ ptsTo (sretPtr + 9#64) .full pad7b) = ptsTo (sretPtr + 8#64) .full (2#8 :: pad7b) := by
                    change _ = ptsTo (sretPtr + 8#64) .full ([2#8] ++ pad7b)
                    rw [ptsTo_append (by simp [hpad7b])]
                    simp only [List.length_singleton, BitVec.add_assoc]; rfl
                  change _ ⊢ _
                  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad7))
                  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad7b))
                  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ tail48))
                  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hsret72, hpad7, hpad7b, htail48⟩ Entails.rfl))
                  rw [← hjoin8]
                  sep_cancel
                }
            · have hdec : curveKeyPairDecode (djbType :: rest) privBs = .error (.badKeyLength (rest.length + 1)) := by
                simp [curveKeyPairDecode, PublicKey.deserialize, h32]
              have hovf : evalOvfPred OvfPred.addU W.w64 (BitVec.ofNat 64 (djbType :: rest).length - 33#64) 32#64 = true := by
                simp only [evalOvfPred, W.bits, decide_eq_true_eq]
                have hlt : (djbType :: rest).length < 33 := by simp; omega
                have hmod : (BitVec.ofNat 64 (djbType :: rest).length).toNat = (djbType :: rest).length := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                bv_omega
              rw [hdec, uninit_72_err]
              prog_materialize (sretPtr + 1#64); intro pad7 hpad7
              prog_materialize (sretPtr + 24#64); intro tail48 htail48
              prog_inline; intro ab _
              prog_steps; prog_branch
              prog_steps; simp only [hdjb0, Bool.false_eq_true, ↓reduceIte]
              prog_steps; simp only [hovf, ↓reduceIte]
              prog_steps
              dsimp only [matchGprList, CurveKeyPairResultOwn, ptsToU8, ptsToU64, Val.encodeLE]
              have hle2 : leBytes64 2#64 = 2#8 :: List.replicate 7 0#8 := by decide
              change _ ⊢ _
              refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad7))
              refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ (List.replicate 7 0#8)))
              refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ tail48))
              refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hsret72, hpad7, by decide, htail48⟩ Entails.rfl))
              simp only [List.length_cons, BitVec.add_assoc, hle2]
              sep_cancel
          · have hdec : curveKeyPairDecode (b0 :: rest) privBs = .error (.badKeyType b0) := by
              simp [curveKeyPairDecode, PublicKey.deserialize, hb0]
            have hbne : (BitVec.zeroExtend 64 (b0 :: rest)[0] != 5#64) = true := by
              simp only [List.getElem_cons_zero, bne_iff_ne, ne_eq]
              intro h5; exact hb0 (byte_eq_of_zext64 h5)
            rw [hdec, uninit_72_err]
            prog_materialize (sretPtr + 1#64); intro pad7 hpad7
            prog_materialize (sretPtr + 24#64); intro tail48 htail48
            prog_inline; intro ab _
            prog_steps; prog_branch
            prog_steps; simp only [hbne, ↓reduceIte]
            prog_steps
            dsimp only [matchGprList, CurveKeyPairResultOwn, ptsToU8, ptsToU64, Val.encodeLE]
            change _ ⊢ _
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad7))
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ tail48))
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ (BitVec.ofNat 64 (b0 :: rest).length)))
            refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hsret72, hpad7, htail48⟩ Entails.rfl))
            simp only [BitVec.add_assoc]
            sep_cancel)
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
#derive_abi_frames curveKeyPairSerdeFromPubPrivSpec
private theorem uninit_72_serde_err {p : BitVec 64} : ptsToUninit p 72 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 7 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 32 ∗ ptsToUninit (p + 56#64) 16) := by
  rw [ptsToUninit_add (addr := p) (m := 1) (n := 71) (by decide),
      ptsToUninit_add (addr := p + 1#64) (m := 7) (n := 64) (by decide),
      ptsToUninit_add (addr := p + 1#64 + 7#64) (m := 8) (n := 56) (by decide),
      ptsToUninit_add (addr := p + 1#64 + 7#64 + 8#64) (m := 8) (n := 48) (by decide),
      ptsToUninit_add (addr := p + 1#64 + 7#64 + 8#64 + 8#64) (m := 32) (n := 16) (by decide)]
  simp only [BitVec.add_assoc]; rfl
private theorem uninit_72_serde_ok {p : BitVec 64} :
    ptsToUninit p 72 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 7 ∗ ptsToUninit (p + 8#64) 2 ∗ ptsToUninit (p + 10#64) 4 ∗ ptsToUninit (p + 14#64) 2 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 16 ∗ ptsToUninit (p + 40#64) 9 ∗ ptsToUninit (p + 49#64) 16 ∗ ptsToUninit (p + 65#64) 7) := by
  rw [ptsToUninit_add (addr := p) (m := 1) (n := 71) (by decide),
      ptsToUninit_add (addr := p + 1#64) (m := 7) (n := 64) (by decide),
      ptsToUninit_add (addr := p + 1#64 + 7#64) (m := 2) (n := 62) (by decide),
      ptsToUninit_add (addr := p + 1#64 + 7#64 + 2#64) (m := 4) (n := 58) (by decide),
      ptsToUninit_add (addr := p + 1#64 + 7#64 + 2#64 + 4#64) (m := 2) (n := 56) (by decide),
      ptsToUninit_add (addr := p + 1#64 + 7#64 + 2#64 + 4#64 + 2#64) (m := 8) (n := 48) (by decide),
      ptsToUninit_add (addr := p + 1#64 + 7#64 + 2#64 + 4#64 + 2#64 + 8#64) (m := 16) (n := 32) (by decide),
      ptsToUninit_add (addr := p + 1#64 + 7#64 + 2#64 + 4#64 + 2#64 + 8#64 + 16#64) (m := 9) (n := 23) (by decide),
      ptsToUninit_add (addr := p + 1#64 + 7#64 + 2#64 + 4#64 + 2#64 + 8#64 + 16#64 + 9#64) (m := 16) (n := 7) (by decide)]
  simp only [BitVec.add_assoc]; rfl
private theorem serde_scratch7_join {kp65 : List (BitVec 8)} (h : kp65.length = 65) :
    (((kp65.drop 1).take 4).take 3) ++ ((kp65.drop 4).take 4) = (kp65.drop 1).take 7 := by
  apply List.ext_getElem (by simp [h])
  intro i hi1 hi2
  simp only [List.getElem_append, List.length_take, List.length_drop, h, List.getElem_take, List.getElem_drop]
  split_ifs <;> first | (exfalso; omega) | (congr 1; try omega)
private theorem serde_kp65_join {kp65 : List (BitVec 8)} (h : kp65.length = 65) :
    (((kp65.drop 1).take 4).take 3) ++ ((kp65.drop 4).take 4) ++ ((kp65.drop 8).take 2) ++
    ((kp65.drop 10).take 4) ++ ((kp65.drop 14).take 2) ++ ((kp65.drop 16).take 8) ++
    ((kp65.drop 24).take 16) ++ ((kp65.drop 40).take 16) ++ (((kp65.drop 49).take 16).drop 7) = kp65.drop 1 := by
  apply List.ext_getElem (by simp [h])
  intro i hi1 hi2
  simp only [List.getElem_append, List.length_append, List.length_take, List.length_drop, h]
  split_ifs <;> first | (exfalso; omega) | (simp only [List.getElem_take, List.getElem_drop]; try (congr 1; omega))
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
private theorem ptsTo_3_4_swap {base : BitVec 64} {kp65 : List (BitVec 8)}
    (h : kp65.length = 65) (_hbnd : base.toNat + 7 ≤ 2 ^ 64) :
    (ptsTo base .full (((kp65.drop 1).take 4).take 3) ∗ ptsTo (base + 3#64) .full ((kp65.drop 4).take 4)) =
    (ptsTo base .full ((kp65.drop 1).take 4) ∗ ptsTo (base + 4#64) .full ((kp65.drop 5).take 3)) := by
  have hL : (((kp65.drop 1).take 4).take 3) ++ ((kp65.drop 4).take 4) = (kp65.drop 1).take 7 :=
    serde_scratch7_join h
  have hR : ((kp65.drop 1).take 4) ++ ((kp65.drop 5).take 3) = (kp65.drop 1).take 7 := by
    apply List.ext_getElem (by simp [h])
    intro i hi1 hi2
    simp only [List.getElem_append, List.length_take, List.length_drop, h, List.getElem_take, List.getElem_drop]
    split_ifs <;> first | (exfalso; omega) | (congr 1; try omega)
  have h1 : (ptsTo base .full (((kp65.drop 1).take 4).take 3) ∗ ptsTo (base + 3#64) .full ((kp65.drop 4).take 4)) =
      ptsTo base .full ((kp65.drop 1).take 7) := by
    rw [← hL, ptsTo_append (by simp [h])]; simp only [List.length_take, List.length_drop, h]; rfl
  have h2 : (ptsTo base .full ((kp65.drop 1).take 4) ∗ ptsTo (base + 4#64) .full ((kp65.drop 5).take 3)) =
      ptsTo base .full ((kp65.drop 1).take 7) := by
    rw [← hR, ptsTo_append (by simp [h])]; simp only [List.length_take, List.length_drop, h]; rfl
  rw [h1, h2]
private theorem kp65_split8 {base : BitVec 64} {kp65 : List (BitVec 8)}
    (h : kp65.length = 65) (_hbnd : base.toNat + 65 ≤ 2 ^ 64) :
    ptsTo base .full kp65 =
      (ptsTo base .full (kp65.take 8) ∗
       ptsTo (base + 8#64) .full ((kp65.drop 8).take 2) ∗
       ptsTo (base + 10#64) .full ((kp65.drop 10).take 4) ∗
       ptsTo (base + 14#64) .full ((kp65.drop 14).take 2) ∗
       ptsTo (base + 16#64) .full ((kp65.drop 16).take 8) ∗
       ptsTo (base + 24#64) .full ((kp65.drop 24).take 16) ∗
       ptsTo (base + 40#64) .full ((kp65.drop 40).take 16) ∗
       ptsTo (base + 56#64) .full (kp65.drop 56)) := by
  have heq : kp65 = kp65.take 8 ++ ((kp65.drop 8).take 2 ++ ((kp65.drop 10).take 4 ++
      ((kp65.drop 14).take 2 ++ ((kp65.drop 16).take 8 ++ ((kp65.drop 24).take 16 ++
      ((kp65.drop 40).take 16 ++ kp65.drop 56)))))) := by
    apply List.ext_getElem (by simp [h])
    intro i hi1 hi2
    simp only [List.getElem_append, List.length_take, List.length_drop, h]
    split_ifs <;> first | (exfalso; omega) | (simp only [List.getElem_take, List.getElem_drop]; try (congr 1; omega))
  conv => lhs; rw [heq]
  rw [ptsTo_append (by simp [h]), ptsTo_append (by simp [h]),
      ptsTo_append (by simp [h]), ptsTo_append (by simp [h]),
      ptsTo_append (by simp [h]), ptsTo_append (by simp [h]),
      ptsTo_append (by simp [h])]
  simp only [List.length_take, List.length_drop, h, BitVec.add_assoc]; rfl
private theorem wpOps_load_slice_head {P_prog : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {F : SepProp} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} (off : Nat)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBound : off + w.bytes ≤ bs.length)
    (hCont : (ptsTo base dq bs ∗ F) ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg onExit) .erased ext cfg ab onExit rest (Val.decodeLE w ((bs.drop off).take w.bytes) :: env) k) :
    (ptsTo base dq bs ∗ F) ⊢ wpOps (progArch arm64V4Arch .erased P_prog ext cfg onExit) .erased ext cfg ab onExit (.load w addrVar :: rest) env k :=
  @ProofLib.Core.V5.wpOps_load_slice_pulled_erased SepProp (progArch arm64V4Arch .erased P_prog ext cfg onExit) ext cfg ab onExit w addrVar rest env k (ptsTo base dq bs ∗ F) F base dq bs off rfl hAddr hBound hCont
private class SepPull (A P : SepProp) (R : outParam SepProp) where
  eq : P = (A ∗ R)
private instance (priority := high) (A R : SepProp) : SepPull A (A ∗ R) R := ⟨rfl⟩
private instance (priority := low) (A B P R : SepProp) [h : SepPull A P R] : SepPull A (B ∗ P) (B ∗ R) :=
  ⟨by rw [h.eq, AtomSep.sepConj_left_comm]⟩
private instance (priority := low) (A : SepProp) : SepPull A A emp :=
  ⟨by sep_perm⟩
private theorem sep_merge_two {A B C P R1 R2 Q : SepProp}
    [h1 : SepPull A P R1] [h2 : SepPull B R1 R2] (hEq : (A ∗ B) = C) (hCont : (C ∗ R2) ⊢ Q) : P ⊢ Q := by
  rw [h1.eq, h2.eq, ← AtomSep.sepConj_assoc, hEq]; exact hCont
private theorem protoCore01_fp_add24 {ab : AllocaId → BitVec 64}
    (h : FrameChunksAbLayout GeneratedLean.VDec.ProtoV5Core01Decomp.protoCore01_hints.frameSize
      GeneratedLean.VDec.ProtoV5Core01Decomp.protoCore01_hints.chunks ab) :
    (ab 0 + 80#64) + 24#64 = ab (0 + 1) := by
  rcases h with ⟨sp0, _, rfl⟩
  change sp0 + (-112#64) + 80#64 + 24#64 = sp0 + (-8#64)
  bv_solve
private theorem serde_block4_wp {P_prog : MidProg} {ext : Arm64EnvCtx}
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    (block : BitVec 64 → Nat → SepProp) (sretPtr pubPtr privPtr fp : BitVec 64)
    (dqPub dqPriv : Dfrac) (pubBs privBs pad7 pad7_in : List (BitVec 8))
    (kp : KeyPair) (res : Except SignalProtocolError KeyPair) (hres : res = .ok kp)
    (hfp24 : fp + 24#64 = ab (0 + 1))
    (hsret72 : sretPtr.toNat + 72 ≤ 2 ^ 64) (hab80 : (ab 0).toNat + 80 ≤ 2 ^ 64)
    (hab1 : (ab (0 + 1)).toNat + 8 ≤ 2 ^ 64)
    (hpad7 : pad7.length = 7) (hpad_in : pad7_in.length = 7) :
    (ptsTo (ab 0 + 8#64) .full (0#8 :: (kp.publicKey.bytes.toList ++ kp.privateKey.bytes.toList)) ∗
     ptsTo (ab 0 + 8#64 + 65#64) .full pad7_in ∗
     ptsTo pubPtr dqPub pubBs ∗ ptsTo privPtr dqPriv privBs ∗
     ptsTo (sretPtr + 65#64) .full pad7 ∗
     ptsToUninit sretPtr 1 ∗ ptsToUninit (sretPtr + 1#64) 7 ∗
     ptsToUninit (sretPtr + 8#64) 2 ∗ ptsToUninit (sretPtr + 10#64) 4 ∗
     ptsToUninit (sretPtr + 14#64) 2 ∗ ptsToUninit (sretPtr + 16#64) 8 ∗
     ptsToUninit (sretPtr + 24#64) 16 ∗ ptsToUninit (sretPtr + 40#64) 9 ∗
     ptsToUninit (sretPtr + 49#64) 16 ∗
     ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 4#64) 2 ∗ ptsToUninit (ab 0 + 6#64) 2 ∗
     ptsToUninit (ab (0 + 1)) 8) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P_prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } GeneratedLean.VDec.ProtoV5Core01Decomp.protoCore01_l2 ab
        (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep GeneratedLean.VDec.ProtoV5Core01Decomp.protoCore01_l2.allocas ab ∗
          matchGprList 0 rets fun _ => CurveKeyPairSerdeResultOwn block sretPtr .full res ∗ ptsTo pubPtr dqPub pubBs ∗ ptsTo privPtr dqPriv privBs))
        (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep GeneratedLean.VDec.ProtoV5Core01Decomp.protoCore01_l2.allocas ab ∗
          matchGprList 0 rets fun _ => CurveKeyPairSerdeResultOwn block sretPtr .full res ∗ ptsTo pubPtr dqPub pubBs ∗ ptsTo privPtr dqPriv privBs))
        (fun o _ => onExit o) 4 [Val.int .w64 sretPtr, Val.int .w64 fp] := by
  subst hres
  have hfp27 : fp + 27#64 = ab (0 + 1) + 3#64 := by rw [← hfp24]; bv_solve
  let kp65 : List (BitVec 8) := 0#8 :: (kp.publicKey.bytes.toList ++ kp.privateKey.bytes.toList)
  have hkp65 : kp65.length = 65 := by simp [kp65, kp.publicKey.bytes.toList_length, kp.privateKey.bytes.toList_length]
  have h_1_4 : ((kp65.drop 1).take 4).length = 4 := by simp [hkp65]
  have h_4_4 : ((kp65.drop 4).take 4).length = 4 := by simp [hkp65]
  have h_8_2 : ((kp65.drop 8).take 2).length = 2 := by simp [hkp65]
  have h_10_4 : ((kp65.drop 10).take 4).length = 4 := by simp [hkp65]
  have h_14_2 : ((kp65.drop 14).take 2).length = 2 := by simp [hkp65]
  have h_16_8 : ((kp65.drop 16).take 8).length = 8 := by simp [hkp65]
  have h_24_16 : ((kp65.drop 24).take 16).length = 16 := by simp [hkp65]
  have h_40_16 : ((kp65.drop 40).take 16).length = 16 := by simp [hkp65]
  have h_49_16 : ((kp65.drop 49).take 16).length = 16 := by simp [hkp65]
  change (ptsTo (ab 0 + 8#64) .full kp65 ∗ _) ⊢ _
  rw [ptsToUninit_add (addr := ab (0 + 1)) (m := 7) (n := 1) (by omega)]
  prog_steps
  -- Loads 1, 2, 3 from `ptsTo (ab 0 + 8#64) .full kp65` at offsets 1, 4, 49 (`ab 0 + 9, 12, 57`)
  refine wpOps_load_slice_head 1 (by simp [BitVec.add_assoc]) (by simp [hkp65, MemW.bytes]) ?_
  prog_steps
  refine wpOps_load_slice_head 4 (by simp [BitVec.add_assoc]) (by simp [hkp65, MemW.bytes]) ?_
  prog_steps
  refine wpOps_load_slice_head 49 (by simp [BitVec.add_assoc]) (by simp [hkp65, MemW.bytes]) ?_
  -- Split `kp65` into 8 exact disjoint pieces so all remaining loads auto-match `prog_steps`
  rw [kp65_split8 hkp65 (by bv_omega)]
  simp only [AtomSep.sepConj_assoc, BitVec.add_assoc,
    show (8#64 : BitVec 64) + 8#64 = 16#64 by decide,
    show (8#64 : BitVec 64) + 10#64 = 18#64 by decide,
    show (8#64 : BitVec 64) + 14#64 = 22#64 by decide,
    show (8#64 : BitVec 64) + 16#64 = 24#64 by decide,
    show (8#64 : BitVec 64) + 24#64 = 32#64 by decide,
    show (8#64 : BitVec 64) + 40#64 = 48#64 by decide,
    show (8#64 : BitVec 64) + 56#64 = 64#64 by decide,
    show (8#64 : BitVec 64) + 65#64 = 73#64 by decide]
  prog_steps
  -- Store 1 at `fp + 24#64 = ab 1`, then Overlap #1 at `fp + 27#64 = ab 1 + 3#64`
  rw [hfp24]; prog_steps; rw [hfp27]
  rw [Val.encodeLE_decodeLE .w32 h_1_4]
  simp only [show (7 : Nat) - 4 = 3 by decide]
  have hd1 := ptsTo_4_uninit_3_demote (base := ab (0 + 1)) (bs := (kp65.drop 1).take 4) h_1_4 (by omega)
  rw [← AtomSep.sepConj_assoc]
  refine bupd_replace_head_store hd1 ?_
  prog_steps
  -- Load at `fp + 24#64 = ab 1`: swap `ab 1 (3B) ∗ ab 1 + 3 (4B)` -> `ab 1 (4B) ∗ ab 1 + 4 (3B)`
  rw [hfp24, Val.encodeLE_decodeLE .w32 h_4_4]
  have hsw1 := ptsTo_3_4_swap (base := ab (0 + 1)) hkp65 (by omega)
  have hsw1_fwd : ∀ X F, (X ∗ ptsTo (ab (0 + 1) + 3#64) .full ((kp65.drop 4).take 4) ∗ ptsTo (ab (0 + 1)) .full (((kp65.drop 1).take 4).take 3) ∗ F) =
      (X ∗ ptsTo (ab (0 + 1)) .full ((kp65.drop 1).take 4) ∗ ptsTo (ab (0 + 1) + 4#64) .full ((kp65.drop 5).take 3) ∗ F) := fun X F => by
    rw [← AtomSep.sepConj_assoc (ptsTo (ab (0 + 1) + 3#64) _ _), AtomSep.sepConj_comm (ptsTo (ab (0 + 1) + 3#64) _ _), hsw1, AtomSep.sepConj_assoc]
  rw [hsw1_fwd]
  prog_steps
  -- Load at `fp + 27#64 = ab 1 + 3#64`: swap back to `ab 1 (3B) ∗ ab 1 + 3 (4B)`
  rw [hfp27]
  have hsw1_bwd : ∀ X Y Z F, (X ∗ Y ∗ Z ∗ ptsTo (ab (0 + 1)) .full ((kp65.drop 1).take 4) ∗ ptsTo (ab (0 + 1) + 4#64) .full ((kp65.drop 5).take 3) ∗ F) =
      (X ∗ Y ∗ Z ∗ ptsTo (ab (0 + 1)) .full (((kp65.drop 1).take 4).take 3) ∗ ptsTo (ab (0 + 1) + 3#64) .full ((kp65.drop 4).take 4) ∗ F) := fun X Y Z F => by
    rw [← AtomSep.sepConj_assoc (ptsTo (ab (0 + 1)) _ _), ← hsw1, AtomSep.sepConj_assoc]
  try rw [hsw1_bwd]
  prog_steps
  -- Overlap #2 at `sretPtr + 4#64` (`sretPtr + 1..8`) + demote `sretPtr + 49..56` for Overlap #3
  simp only [List.drop_zero, List.take_of_length_le h_1_4.le, List.take_of_length_le h_14_2.le, List.take_of_length_le h_10_4.le,
    BitVec.add_assoc, show (1#64 : BitVec 64) + 4#64 = 5#64 by decide, show (7 : Nat) - 4 = 3 by decide]
  rw [Val.encodeLE_decodeLE .w128 h_49_16, Val.encodeLE_decodeLE .w32 h_1_4,
      Val.encodeLE_decodeLE .w16 h_14_2, Val.encodeLE_decodeLE .w32 h_10_4]
  have hd3a : ptsTo (sretPtr + 49#64) .full ((kp65.drop 49).take 16) ⊢
      |==> (ptsToUninit (sretPtr + 49#64) 7 ∗ ptsTo (sretPtr + 56#64) .full (((kp65.drop 49).take 16).drop 7)) := by
    have hsp : ptsTo (sretPtr + 49#64) .full ((kp65.drop 49).take 16) =
        (ptsTo (sretPtr + 49#64) .full (((kp65.drop 49).take 16).take 7) ∗ ptsTo (sretPtr + 56#64) .full (((kp65.drop 49).take 16).drop 7)) := by
      conv => lhs; rw [← List.take_append_drop 7 ((kp65.drop 49).take 16)]
      rw [ptsTo_append (by simp [h_49_16])]
      simp only [List.length_take, h_49_16, BitVec.add_assoc]; rfl
    rw [hsp]
    have hd : ptsTo (sretPtr + 49#64) .full (((kp65.drop 49).take 16).take 7) ⊢ |==> ptsToUninit (sretPtr + 49#64) 7 := by
      simpa [List.length_take, h_49_16] using ptsTo_uninit_of_full (sretPtr + 49#64) (((kp65.drop 49).take 16).take 7)
    exact Entails.trans (sepConj_mono_left _ hd) (AtomSep.bupd_frame_r _ _)
  refine bupd_replace_head_store hd3a ?_
  simp only [AtomSep.sepConj_assoc]
  have hd2 := ptsTo_4_uninit_3_demote (base := sretPtr + 1#64) (bs := (kp65.drop 1).take 4) h_1_4 (by bv_omega)
  simp only [BitVec.add_assoc, show (1#64 : BitVec 64) + 4#64 = 5#64 by decide, show (1#64 : BitVec 64) + 3#64 = 4#64 by decide] at hd2
  have hd2_3 : ∀ A B F, (A ∗ B ∗ ptsTo (sretPtr + 1#64) .full ((kp65.drop 1).take 4) ∗ ptsToUninit (sretPtr + 5#64) 3 ∗ F) ⊢
      |==> (ptsTo (sretPtr + 1#64) .full (((kp65.drop 1).take 4).take 3) ∗ ptsToUninit (sretPtr + 4#64) 4 ∗ A ∗ B ∗ F) := fun A B F => by
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left (A ∗ B ∗ F) hd2) ?_)
    exact Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_perm))
  refine @elim_bupd_ent _ _ _ (instElimBupdArm64WpOpsStore _ _ _ _ _ _ _ _ _ _ _) (hd2_3 _ _ _) ?_
  prog_steps
  -- Merge `ptsToUninit (sretPtr + 40#64) 9 ∗ ptsToUninit (sretPtr + 49#64) 7 = ptsToUninit (sretPtr + 40#64) 16`
  have hu40 : (ptsToUninit (sretPtr + 40#64) 9 ∗ ptsToUninit (sretPtr + 49#64) 7) = ptsToUninit (sretPtr + 40#64) 16 := by
    rw [ptsToUninit_add (addr := sretPtr + 40#64) (m := 9) (n := 7) (by bv_omega)]
    simp only [BitVec.add_assoc, show (40#64 : BitVec 64) + 9#64 = 49#64 by decide]
  refine sep_merge_two hu40 ?_
  prog_steps
  -- Reclaim `ab 0` (80B) and `ab 1` (8B)
  have h_0_8 : (kp65.take 8).length = 8 := by simp [hkp65]
  have h_56_9 : (kp65.drop 56).length = 9 := by simp [hkp65]
  have h_1_3 : (((kp65.drop 1).take 4).take 3).length = 3 := by simp [hkp65]
  prog_reclaim
  -- Simplify all decode/encode roundtrips
  simp only [List.drop_zero, MemW.bytes,
    List.take_of_length_le h_4_4.le, List.take_of_length_le h_8_2.le,
    List.take_of_length_le h_10_4.le, List.take_of_length_le h_14_2.le,
    List.take_of_length_le h_16_8.le, List.take_of_length_le h_24_16.le,
    List.take_of_length_le h_40_16.le]
  rw [Val.encodeLE_decodeLE .w32 h_4_4, Val.encodeLE_decodeLE .w16 h_8_2,
      Val.encodeLE_decodeLE .w32 h_10_4, Val.encodeLE_decodeLE .w16 h_14_2,
      Val.encodeLE_decodeLE .w64 h_16_8, Val.encodeLE_decodeLE .w128 h_24_16,
      Val.encodeLE_decodeLE .w128 h_40_16]
  have hjoin64 :
      (ptsTo (sretPtr + 1#64) .full (((kp65.drop 1).take 4).take 3) ∗
       ptsTo (sretPtr + 4#64) .full ((kp65.drop 4).take 4) ∗
       ptsTo (sretPtr + 8#64) .full ((kp65.drop 8).take 2) ∗
       ptsTo (sretPtr + 10#64) .full ((kp65.drop 10).take 4) ∗
       ptsTo (sretPtr + 14#64) .full ((kp65.drop 14).take 2) ∗
       ptsTo (sretPtr + 16#64) .full ((kp65.drop 16).take 8) ∗
       ptsTo (sretPtr + 24#64) .full ((kp65.drop 24).take 16) ∗
       ptsTo (sretPtr + 40#64) .full ((kp65.drop 40).take 16) ∗
       ptsTo (sretPtr + 56#64) .full (((kp65.drop 49).take 16).drop 7)) =
      (ptsTo (sretPtr + 1#64) .full kp.publicKey.bytes.toList ∗
       ptsTo (sretPtr + 1#64 + 32#64) .full kp.privateKey.bytes.toList) := by
    have hL : (ptsTo (sretPtr + 1#64) .full (((kp65.drop 1).take 4).take 3) ∗
        ptsTo (sretPtr + 4#64) .full ((kp65.drop 4).take 4) ∗
        ptsTo (sretPtr + 8#64) .full ((kp65.drop 8).take 2) ∗
        ptsTo (sretPtr + 10#64) .full ((kp65.drop 10).take 4) ∗
        ptsTo (sretPtr + 14#64) .full ((kp65.drop 14).take 2) ∗
        ptsTo (sretPtr + 16#64) .full ((kp65.drop 16).take 8) ∗
        ptsTo (sretPtr + 24#64) .full ((kp65.drop 24).take 16) ∗
        ptsTo (sretPtr + 40#64) .full ((kp65.drop 40).take 16) ∗
        ptsTo (sretPtr + 56#64) .full (((kp65.drop 49).take 16).drop 7)) =
        ptsTo (sretPtr + 1#64) .full (kp65.drop 1) := by
      conv => rhs; rw [← serde_kp65_join hkp65]
      rw [ptsTo_append (by simp [hkp65]), ptsTo_append (by simp [hkp65]),
          ptsTo_append (by simp [hkp65]), ptsTo_append (by simp [hkp65]),
          ptsTo_append (by simp [hkp65]), ptsTo_append (by simp [hkp65]),
          ptsTo_append (by simp [hkp65]), ptsTo_append (by simp [hkp65])]
      simp only [List.length_append, List.length_take, List.length_drop, hkp65, BitVec.add_assoc, AtomSep.sepConj_assoc]; rfl
    rw [hL]
    change ptsTo (sretPtr + 1#64) .full (kp.publicKey.bytes.toList ++ kp.privateKey.bytes.toList) = _
    rw [ptsTo_append (by simp [kp.publicKey.bytes.toList_length, kp.privateKey.bytes.toList_length]),
        kp.publicKey.bytes.toList_length]
  dsimp only [matchGprList, CurveKeyPairSerdeResultOwn, KeyPairAt, PublicKeyAt, PrivateKeyAt, ptsToU8, Val.encodeLE]
  change _ ⊢ _
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad7))
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hsret72, hpad7⟩ Entails.rfl))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left (by bv_omega) Entails.rfl))))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_left _ (pure_sepConj_intro_left (by bv_omega) Entails.rfl)))))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (pure_sepConj_intro_left (by bv_omega) Entails.rfl)))))
  rw [← hjoin64]
  sep_cancel
private theorem serde_err_finish {block : BitVec 64 → Nat → SepProp}
    {sretPtr pubPtr privPtr : BitVec 64} {dqPub dqPriv : Dfrac}
    {pubBs privBs pad7 mid32 tail16 : List (BitVec 8)} (w1 w2 : BitVec 64)
    (tag : Nat) {err : SignalProtocolError}
    (res : Except SignalProtocolError KeyPair) (hres : res = .error err)
    (hsret72 : sretPtr.toNat + 72 ≤ 2 ^ 64) (hpad7 : pad7.length = 7) (hmid32 : mid32.length = 32) (htail16 : tail16.length = 16)
    (hw1 : w1 = speTagBaseWord + BitVec.ofNat 64 tag) (htag : isSpeCopyTag tag = true)
    (hm : ∀ rv, (∀ pl40, rv ≠ .copy 23 pl40) → SpeMatchesModel rv err) (hne : tag ≠ 23) :
    (ptsTo sretPtr .full [1#8] ∗ ptsTo (sretPtr + 1#64) .full pad7 ∗
     ptsTo (sretPtr + 8#64) .full (leBytes64 w1) ∗ ptsTo (sretPtr + 16#64) .full (leBytes64 w2) ∗
     ptsTo (sretPtr + 24#64) .full mid32 ∗ ptsTo (sretPtr + 56#64) .full tail16 ∗
     ptsTo pubPtr dqPub pubBs ∗ ptsTo privPtr dqPriv privBs) ⊢
      (CurveKeyPairSerdeResultOwn block sretPtr .full res ∗ ptsTo pubPtr dqPub pubBs ∗ ptsTo privPtr dqPriv privBs) := by
  subst hres
  dsimp only [CurveKeyPairSerdeResultOwn, ptsToU8]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad7))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ tail16))
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hsret72, hpad7, htail16⟩ Entails.rfl))
  have h16 : (ptsTo (sretPtr + 8#64) .full (leBytes64 w1) ∗ ptsTo (sretPtr + 16#64) .full (leBytes64 w2)) =
      ptsTo (sretPtr + 8#64) .full (leBytes64 w1 ++ leBytes64 w2) := by
    rw [ptsTo_append (by simp), len_leBytes64, BitVec.add_assoc]; rfl
  have hspe : (ptsTo (sretPtr + 8#64) .full (leBytes64 w1) ∗ ptsTo (sretPtr + 16#64) .full (leBytes64 w2) ∗ ptsTo (sretPtr + 24#64) .full mid32) ⊢
      SignalProtocolErrorOwn block (sretPtr + 8#64) .full err :=
    spe_copy_err_intro tag (ptr := sretPtr + 8#64) (ptr16 := sretPtr + 24#64)
      (by rw [← AtomSep.sepConj_assoc, h16]; exact Entails.rfl) (by bv_omega) (by bv_omega) hw1 htag hm hne hmid32
  exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hspe) (by sep_perm))
private theorem sepExists_elim_left {α : Sort _} {Φ : α → SepProp} {P Q : SepProp}
    (h : ∀ x, (Φ x ∗ P) ⊢ Q) : ((∃ₛ x, Φ x) ∗ P) ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_left]; exact AtomSep.sepExists_elim h
theorem curve_key_pair_serde_from_public_and_private_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs5_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve7KeyPairNtB5_12KeyPairSerde23from_public_and_privateAtom.id)
      ctx (curveKeyPairSerdeFromPubPrivSpec block sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvXs5_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve7KeyPairNtB5_12KeyPairSerde23from_public_and_privateAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hkp_ok : AbiCallOk onExit (pl.symAddr curveKeyPairFromPubPrivSym) ctx {
      stackNeed := 192
      pre := fun rb => ⌜rb.x0 = pubPtr ∧ rb.x1 = BitVec.ofNat 64 pubBs.length ∧ rb.x2 = privPtr ∧ rb.x3 = BitVec.ofNat 64 privBs.length ∧ pubBs.length < 2 ^ 63 ∧ privBs.length < 2 ^ 63 ∧ rb.x8.toNat + 72 ≤ 2 ^ 64 ∧ pubPtr.toNat + pubBs.length ≤ 2 ^ 64 ∧ privPtr.toNat + privBs.length ≤ 2 ^ 64⌝ ∗ ptsToUninit rb.x8 72 ∗ ptsTo pubPtr dqPub pubBs ∗ ptsTo privPtr dqPriv privBs
      post := fun rb _ => CurveKeyPairResultOwn rb.x8 .full (curveKeyPairDecode pubBs privBs) ∗ ptsTo pubPtr dqPub pubBs ∗ ptsTo privPtr dqPriv privBs } := by
    intro rb cap hsp hcap
    refine Reaches.mono_pre ?_ (curve_key_pair_from_public_and_private_sym_ok rb.x8 pubPtr privPtr dqPub dqPriv pubBs privBs hpl hcore hlog hlog_align hlog_bnd rb cap hsp hcap)
    dsimp only [curveKeyPairFromPubPrivSpec]; sep_cancel
  exact abiCallOk_of_midFn_ext_sret_first_extra
    (ccTable := GeneratedLean.VDec.ProtoV5Core01Decomp.protoCore01_ccTable)
    (cc := GeneratedLean.VDec.ProtoV5Core01Decomp.protoCore01_cc) 1 0 4
    GeneratedLean.VDec.ProtoV5Core01Decomp.protoCore01_l2
    [ Arm64ExtCallee.ofAbiCallOkSret (ccTable := GeneratedLean.VDec.ProtoV5Core01Decomp.protoCore01_ccTable) 0 1 4
        (pl.symAddr curveKeyPairFromPubPrivSym)
        (fun sr xs => match xs with | [pP, pL, kP, kL] => ⌜pP = pubPtr ∧ pL = BitVec.ofNat 64 pubBs.length ∧ kP = privPtr ∧ kL = BitVec.ofNat 64 privBs.length ∧ pubBs.length < 2 ^ 63 ∧ privBs.length < 2 ^ 63 ∧ sr.toNat + 72 ≤ 2 ^ 64 ∧ pubPtr.toNat + pubBs.length ≤ 2 ^ 64 ∧ privPtr.toNat + privBs.length ≤ 2 ^ 64⌝ ∗ ptsToUninit sr 72 ∗ ptsTo pubPtr dqPub pubBs ∗ ptsTo privPtr dqPriv privBs | _ => ⌜False⌝)
        (fun sr xs => match xs with | [_, _, _, _] => CurveKeyPairResultOwn sr .full (curveKeyPairDecode pubBs privBs) ∗ ptsTo pubPtr dqPub pubBs ∗ ptsTo privPtr dqPriv privBs | _ => ⌜False⌝)
        (fun rb => by simp only [aapcs64GprVals]; exact Entails.rfl)
        (fun rb _ => by simp only [aapcs64GprVals]; exact Entails.rfl)
        hkp_ok ]
    (fun _ => 0#64) 304
    (fun sr xs => ⌜sr = sretPtr ∧ xs = [pubPtr, BitVec.ofNat 64 pubBs.length, privPtr, BitVec.ofNat 64 privBs.length] ∧ pubBs.length < 2 ^ 63 ∧ privBs.length < 2 ^ 63 ∧ sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ pubPtr.toNat + pubBs.length ≤ 2 ^ 64 ∧ privPtr.toNat + privBs.length ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 72 ∗ ptsTo pubPtr dqPub pubBs ∗ ptsTo privPtr dqPriv privBs)
    (fun _ _ => CurveKeyPairSerdeResultOwn block sretPtr .full (curveKeyPairDecode pubBs privBs) ∗ ptsTo pubPtr dqPub pubBs ∗ ptsTo privPtr dqPriv privBs)
    (fun rb => by dsimp only [curveKeyPairSerdeFromPubPrivSpec]; simp only [aapcs64GprVals]; sep_cancel; simp_all)
    (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      GeneratedLean.VDec.ProtoV5Core01Decomp.protoCore01_lowerSoundWith onExit pl ctx envCtx
        192 _ hcode (veneers_of_no_veneers (hpl.no_veneers _))
        (by intro d hd
            simp only [GeneratedLean.VDec.ProtoV5Core01Decomp.protoCore01_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            subst hd; rfl)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [GeneratedLean.VDec.ProtoV5Core01Decomp.protoCore01_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          exact ⟨rfl, rfl, by dsimp only [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOkSret]; simp [curveKeyPairFromPubPrivSym]⟩)))
    (fun sr xs hLen => by
      match xs with
      | [pPtr, pLen, kPtr, kLen] =>
        refine Entails.trans (by sep_perm) (pure_sepConj_elim_left (φ := sr = sretPtr ∧ [pPtr, pLen, kPtr, kLen] = [pubPtr, BitVec.ofNat 64 pubBs.length, privPtr, BitVec.ofNat 64 privBs.length] ∧ pubBs.length < 2 ^ 63 ∧ privBs.length < 2 ^ 63 ∧ sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ pubPtr.toNat + pubBs.length ≤ 2 ^ 64 ∧ privPtr.toNat + privBs.length ≤ 2 ^ 64) fun ⟨hsr, hEq, hpub63, hpriv63, hsret72, hpub_bnd, hpriv_bnd⟩ => ?_)
        injection hEq with hpPtr hEq; injection hEq with hpLen hEq; injection hEq with hkPtr hEq; injection hEq with hkLen
        subst sr pPtr pLen kPtr kLen
        rcases curveKeyPairDecode_cases pubBs privBs with ⟨kp, hdec⟩ | hdec | ⟨t, hdec⟩ | ⟨n, hdec⟩
        · rw [uninit_72_serde_ok]
          prog_materialize (sretPtr + 65#64); intro pad7 hpad7
          prog_inline; intro ab habLayout
          prog_alloca_split (ab 0) into [4, 2, 2, 72]
          dsimp only
          refine Entails.trans (by sep_perm) (pure_sepConj_elim_left (φ := (ab 0).toNat + 80 ≤ 2 ^ 64) fun hab80 => ?_)
          refine Entails.trans (by sep_perm) (pure_sepConj_elim_left (φ := (ab (0 + 1)).toNat + 8 ≤ 2 ^ 64) fun hab1 => ?_)
          prog_enter; prog_steps
          prog_ext_call! => _
          · exact ⟨rfl, rfl, rfl, rfl, hpub63, hpriv63, by bv_omega, hpub_bnd, hpriv_bnd⟩
          have hres : CurveKeyPairResultOwn (ab 0 + 8#64) .full (curveKeyPairDecode pubBs privBs) =
              (∃ₛ pad7_in : List (BitVec 8), ⌜(ab 0 + 8#64).toNat + 72 ≤ 2 ^ 64 ∧ pad7_in.length = 7⌝ ∗
                ptsToU8 (ab 0 + 8#64) .full 0#8 ∗
                (⌜(ab 0 + 8#64 + 1#64).toNat + 64 ≤ 2 ^ 64⌝ ∗
                  (⌜(ab 0 + 8#64 + 1#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0 + 8#64 + 1#64) .full kp.publicKey.bytes.toList) ∗
                  (⌜(ab 0 + 8#64 + 1#64 + 32#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0 + 8#64 + 1#64 + 32#64) .full kp.privateKey.bytes.toList)) ∗
                ptsTo (ab 0 + 8#64 + 65#64) .full pad7_in) := by
            rw [hdec]; rfl
          rw [hres]
          simp only [AtomSep.sepConj_assoc]
          refine sepExists_elim_left fun pad7_in => ?_
          simp only [AtomSep.sepConj_assoc]
          refine pure_sepConj_elim_left fun ⟨_, hpad_in⟩ => ?_
          let kp65 : List (BitVec 8) := 0#8 :: (kp.publicKey.bytes.toList ++ kp.privateKey.bytes.toList)
          have hkp65_len : kp65.length = 65 := by simp [kp65, kp.publicKey.bytes.toList_length, kp.privateKey.bytes.toList_length]
          have hin65 : (ptsToU8 (ab 0 + 8#64) .full 0#8 ∗ ptsTo (ab 0 + 8#64 + 1#64) .full kp.publicKey.bytes.toList ∗ ptsTo (ab 0 + 8#64 + 1#64 + 32#64) .full kp.privateKey.bytes.toList) = ptsTo (ab 0 + 8#64) .full kp65 := by
            dsimp only [ptsToU8, kp65]
            change _ = ptsTo (ab 0 + 8#64) .full ([0#8] ++ (kp.publicKey.bytes.toList ++ kp.privateKey.bytes.toList))
            rw [ptsTo_append (by simp [kp.publicKey.bytes.toList_length, kp.privateKey.bytes.toList_length]),
                List.length_singleton,
                ptsTo_append (by simp [kp.publicKey.bytes.toList_length, kp.privateKey.bytes.toList_length]),
                kp.publicKey.bytes.toList_length]
          have hpull65 : ∀ F, (ptsToU8 (ab 0 + 8#64) .full 0#8 ∗ ⌜(ab 0 + 8#64 + 1#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ ⌜(ab 0 + 8#64 + 1#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0 + 8#64 + 1#64) .full kp.publicKey.bytes.toList ∗ ⌜(ab 0 + 8#64 + 1#64 + 32#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0 + 8#64 + 1#64 + 32#64) .full kp.privateKey.bytes.toList ∗ F) ⊢ (ptsTo (ab 0 + 8#64) .full kp65 ∗ F) := fun F => by
            rw [← hin65]; sep_cancel
          refine Entails.trans (hpull65 _) ?_
          prog_steps
          have hkp0 : (BitVec.zeroExtend 32 kp65[0] != 1#32) = true := rfl
          simp only [hkp0, ↓reduceIte]
          have hfp24 := protoCore01_fp_add24 habLayout
          refine Entails.trans ?_ (serde_block4_wp block sretPtr pubPtr privPtr (ab 0 + 80#64) dqPub dqPriv pubBs privBs pad7 pad7_in kp _ hdec hfp24 hsret72 hab80 hab1 hpad7 hpad_in)
          sep_cancel
        · rw [uninit_72_serde_err]
          prog_materialize (sretPtr + 1#64); intro pad7 hpad7
          prog_materialize (sretPtr + 24#64); intro mid32 hmid32
          prog_materialize (sretPtr + 56#64); intro tail16 htail16
          prog_inline; intro ab _
          prog_alloca_split (ab 0) into [8, 72]
          dsimp only
          refine Entails.trans (by sep_perm) (pure_sepConj_elim_left (φ := (ab 0).toNat + 80 ≤ 2 ^ 64) fun hab80 => ?_)
          prog_enter; prog_steps
          prog_ext_call! => _
          · exact ⟨rfl, rfl, rfl, rfl, hpub63, hpriv63, by bv_omega, hpub_bnd, hpriv_bnd⟩
          have hres : CurveKeyPairResultOwn (ab 0 + 8#64) .full (curveKeyPairDecode pubBs privBs) =
              (∃ₛ pad7_in : List (BitVec 8), ∃ₛ tail48_in : List (BitVec 8),
                ⌜(ab 0 + 8#64).toNat + 72 ≤ 2 ^ 64 ∧ pad7_in.length = 7 ∧ tail48_in.length = 48⌝ ∗
                ptsTo (ab 0 + 8#64) .full [1#8] ∗ ptsTo (ab 0 + 9#64) .full pad7_in ∗
                ptsTo (ab 0 + 16#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
                ptsTo (ab 0 + 24#64) .full (leBytes64 0#64) ∗ ptsTo (ab 0 + 32#64) .full tail48_in) := by
            rw [hdec]; dsimp only [CurveKeyPairResultOwn, ptsToU8, ptsToU64]
            have h0 : leBytes64 0#64 = [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by decide
            simp only [BitVec.add_assoc, show (8#64 : BitVec 64) + 1#64 = 9#64 by decide,
              show (8#64 : BitVec 64) + 8#64 = 16#64 by decide, show (8#64 : BitVec 64) + 16#64 = 24#64 by decide,
              show (8#64 : BitVec 64) + 24#64 = 32#64 by decide]
            refine AtomSep.sepExists_congr fun _ => AtomSep.sepExists_congr fun _ => ?_
            conv => lhs; arg 2; arg 2; arg 2; arg 1; rw [h0]
          rw [hres]
          simp only [AtomSep.sepConj_assoc]
          refine sepExists_elim_left fun pad7_in => ?_
          refine sepExists_elim_left fun tail48_in => ?_
          simp only [AtomSep.sepConj_assoc]
          refine pure_sepConj_elim_left fun ⟨_, hpad_in, htail_in⟩ => ?_
          have hle_len : (leBytes64 0#64).length = 8 := len_leBytes64 0#64
          prog_steps
          simp only [List.getElem_cons_zero, show (BitVec.zeroExtend 32 1#8 != 1#32) = false by decide, Bool.false_eq_true, ↓reduceIte]
          prog_steps
          simp only [List.getElem_cons_zero, show (1#32).slt (BitVec.zeroExtend 32 0#8) = false by decide, Bool.false_eq_true, ↓reduceIte]
          prog_steps
          simp only [show (BitVec.truncate 32 (BitVec.zeroExtend 64 0#8) != 0#32) = false by decide, Bool.false_eq_true, ↓reduceIte]
          prog_steps; prog_reclaim
          rename_i v_u hv_ty
          cases v_u with
          | int w_u x_u =>
            cases w_u <;> try cases hv_ty
            dsimp only [matchGprList, Val.encodeLE, evalCorePureOp, evalBinOp, Val.asInt, argAt]
            refine Entails.trans ?_ (serde_err_finish (speTagBaseWord + 7#64) (BitVec.zeroExtend 64 0#8 ||| (x_u &&& 255#64)) 7 _ hdec hsret72 hpad7 hmid32 htail16 rfl (by decide) (fun _ h => h) (by decide))
            have hw1_7 : (9223372036854775815#64 : BitVec 64) = speTagBaseWord + 7#64 := by decide
            rw [hw1_7]
            sep_cancel
          | _ => cases hv_ty
        · rw [uninit_72_serde_err]
          prog_materialize (sretPtr + 1#64); intro pad7 hpad7
          prog_materialize (sretPtr + 24#64); intro mid32 hmid32
          prog_materialize (sretPtr + 56#64); intro tail16 htail16
          prog_inline; intro ab _
          prog_alloca_split (ab 0) into [8, 72]
          dsimp only
          refine Entails.trans (by sep_perm) (pure_sepConj_elim_left (φ := (ab 0).toNat + 80 ≤ 2 ^ 64) fun hab80 => ?_)
          prog_enter; prog_steps
          prog_ext_call! => _
          · exact ⟨rfl, rfl, rfl, rfl, hpub63, hpriv63, by bv_omega, hpub_bnd, hpriv_bnd⟩
          have hres : CurveKeyPairResultOwn (ab 0 + 8#64) .full (curveKeyPairDecode pubBs privBs) =
              (∃ₛ pad7_in : List (BitVec 8), ∃ₛ tail48_in : List (BitVec 8), ∃ₛ extra_in : BitVec 64,
                ⌜(ab 0 + 8#64).toNat + 72 ≤ 2 ^ 64 ∧ pad7_in.length = 7 ∧ tail48_in.length = 48⌝ ∗
                ptsTo (ab 0 + 8#64) .full [1#8] ∗ ptsTo (ab 0 + 9#64) .full pad7_in ∗
                ptsTo (ab 0 + 16#64) .full [1#8] ∗ ptsTo (ab 0 + 17#64) .full [t] ∗ ptsTo (ab 0 + 18#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
                ptsTo (ab 0 + 24#64) .full (leBytes64 extra_in) ∗ ptsTo (ab 0 + 32#64) .full tail48_in) := by
            rw [hdec]; dsimp only [CurveKeyPairResultOwn, ptsToU8, ptsToU64]
            have hsp : ptsTo (ab 0 + 8#64 + 8#64) .full (leBytes64 (1#64 ||| (t.zeroExtend 64 <<< 8))) =
                (ptsTo (ab 0 + 16#64) .full [1#8] ∗ ptsTo (ab 0 + 17#64) .full [t] ∗ ptsTo (ab 0 + 18#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by
              rw [leBytes64_badKeyType]
              change ptsTo _ .full ([1#8] ++ ([t] ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8])) = _
              rw [ptsTo_append (by simp), ptsTo_append (by simp)]
              simp only [List.length_singleton, BitVec.add_assoc]; rfl
            refine AtomSep.sepExists_congr fun _ => AtomSep.sepExists_congr fun _ => AtomSep.sepExists_congr fun _ => ?_
            rw [hsp]
            simp only [AtomSep.sepConj_assoc, BitVec.add_assoc,
              show (8#64 : BitVec 64) + 1#64 = 9#64 by decide,
              show (8#64 : BitVec 64) + 16#64 = 24#64 by decide,
              show (8#64 : BitVec 64) + 24#64 = 32#64 by decide]
          rw [hres]
          simp only [AtomSep.sepConj_assoc]
          refine sepExists_elim_left fun pad7_in => ?_
          refine sepExists_elim_left fun tail48_in => ?_
          refine sepExists_elim_left fun extra_in => ?_
          simp only [AtomSep.sepConj_assoc]
          refine pure_sepConj_elim_left fun ⟨_, hpad_in, htail_in⟩ => ?_
          have hle_len : (leBytes64 extra_in).length = 8 := len_leBytes64 extra_in
          prog_steps
          simp only [List.getElem_cons_zero, show (BitVec.zeroExtend 32 1#8 != 1#32) = false by decide, Bool.false_eq_true, ↓reduceIte]
          prog_steps
          simp only [List.getElem_cons_zero, show (1#32).slt (BitVec.zeroExtend 32 1#8) = false by decide, Bool.false_eq_true, ↓reduceIte]
          prog_steps
          simp only [show (BitVec.truncate 32 (BitVec.zeroExtend 64 1#8) != 0#32) = true by decide, ↓reduceIte]
          prog_steps; prog_reclaim
          dsimp only [matchGprList, Val.encodeLE, Val.as64, Val.asInt]
          refine Entails.trans ?_ (serde_err_finish (speTagBaseWord + 8#64) (BitVec.zeroExtend 64 t &&& 255#64) 8 _ hdec hsret72 hpad7 hmid32 htail16 rfl (by decide) (fun _ h => h) (by decide))
          have hw1_8 : (9223372036854775816#64 : BitVec 64) = speTagBaseWord + 8#64 := by decide
          rw [hw1_8]
          sep_cancel
        · rw [uninit_72_serde_err]
          prog_materialize (sretPtr + 1#64); intro pad7 hpad7
          prog_materialize (sretPtr + 24#64); intro mid32 hmid32
          prog_materialize (sretPtr + 56#64); intro tail16 htail16
          prog_inline; intro ab _
          prog_alloca_split (ab 0) into [8, 72]
          dsimp only
          refine Entails.trans (by sep_perm) (pure_sepConj_elim_left (φ := (ab 0).toNat + 80 ≤ 2 ^ 64) fun hab80 => ?_)
          prog_enter; prog_steps
          prog_ext_call! => _
          · exact ⟨rfl, rfl, rfl, rfl, hpub63, hpriv63, by bv_omega, hpub_bnd, hpriv_bnd⟩
          have hres : CurveKeyPairResultOwn (ab 0 + 8#64) .full (curveKeyPairDecode pubBs privBs) =
              (∃ₛ pad7_in : List (BitVec 8), ∃ₛ pad7b_in : List (BitVec 8), ∃ₛ tail48_in : List (BitVec 8),
                ⌜(ab 0 + 8#64).toNat + 72 ≤ 2 ^ 64 ∧ pad7_in.length = 7 ∧ pad7b_in.length = 7 ∧ tail48_in.length = 48⌝ ∗
                ptsTo (ab 0 + 8#64) .full [1#8] ∗ ptsTo (ab 0 + 9#64) .full pad7_in ∗
                ptsTo (ab 0 + 16#64) .full (2#8 :: pad7b_in) ∗
                ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 n)) ∗ ptsTo (ab 0 + 32#64) .full tail48_in) := by
            rw [hdec]; dsimp only [CurveKeyPairResultOwn, ptsToU8, ptsToU64]
            simp only [BitVec.add_assoc, show (8#64 : BitVec 64) + 1#64 = 9#64 by decide,
              show (8#64 : BitVec 64) + 8#64 = 16#64 by decide, show (8#64 : BitVec 64) + 16#64 = 24#64 by decide,
              show (8#64 : BitVec 64) + 24#64 = 32#64 by decide]
          rw [hres]
          simp only [AtomSep.sepConj_assoc]
          refine sepExists_elim_left fun pad7_in => ?_
          refine sepExists_elim_left fun pad7b_in => ?_
          refine sepExists_elim_left fun tail48_in => ?_
          simp only [AtomSep.sepConj_assoc]
          refine pure_sepConj_elim_left fun ⟨_, hpad_in, hpad7b_len, htail_in⟩ => ?_
          have hsp2 : ptsTo (ab 0 + 16#64) .full (2#8 :: pad7b_in) =
              (ptsTo (ab 0 + 16#64) .full [2#8] ∗ ptsTo (ab 0 + 17#64) .full pad7b_in) := by
            change ptsTo _ .full ([2#8] ++ pad7b_in) = _
            rw [ptsTo_append (by simp [hpad7b_len])]
            simp only [List.length_singleton, BitVec.add_assoc]; rfl
          rw [hsp2]; simp only [AtomSep.sepConj_assoc]
          have hle_len : (leBytes64 (BitVec.ofNat 64 n)).length = 8 := len_leBytes64 _
          prog_steps
          simp only [List.getElem_cons_zero, show (BitVec.zeroExtend 32 1#8 != 1#32) = false by decide, Bool.false_eq_true, ↓reduceIte]
          prog_steps
          simp only [List.getElem_cons_zero, show (1#32).slt (BitVec.zeroExtend 32 2#8) = true by decide, ↓reduceIte]
          prog_steps
          simp only [show (BitVec.truncate 32 (BitVec.zeroExtend 64 2#8) != 2#32) = false by decide, Bool.false_eq_true, ↓reduceIte]
          prog_steps; prog_reclaim
          dsimp only [matchGprList, Val.encodeLE, Val.as64, Val.decodeLE, evalCorePureOp, evalBinOp, argAt]
          simp only [Val.asInt, List.getD_cons_zero, List.getD_cons_succ, ↓reduceDIte, List.drop_zero, MemW.bytes, List.take_of_length_le hle_len.le, AtomSep.Pure.word64OfBytesLE_leBytes64]
          have hw2_4 : ((BitVec.ofNat 64 n &&& 0xffffffffffffff00#64) ||| (BitVec.ofNat 64 n &&& 255#64)) = BitVec.ofNat 64 n := by bv_solve
          have hw1_9 : (9223372036854775817#64 : BitVec 64) = speTagBaseWord + 9#64 := by decide
          rw [hw1_9, hw2_4]
          refine Entails.trans ?_ (serde_err_finish (speTagBaseWord + 9#64) (BitVec.ofNat 64 n) 9 _ hdec hsret72 hpad7 hmid32 htail16 rfl (by decide) (fun _ h => h) (by decide))
          sep_cancel
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hLen)
theorem curve_key_pair_serde_from_public_and_private_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr curveKeyPairSerdeFromPubPrivSym) ctx
      (curveKeyPairSerdeFromPubPrivSpec block sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs) := by
  rw [show pl.symAddr curveKeyPairSerdeFromPubPrivSym = _ from hpl.sym_57]; exact curve_key_pair_serde_from_public_and_private_atom_ok block sretPtr pubPtr privPtr dqPub dqPriv
    pubBs privBs hpl hcore hlog hlog_align hlog_bnd
end LibsignalBinary.Proofs.Protocol.CoreCurve
