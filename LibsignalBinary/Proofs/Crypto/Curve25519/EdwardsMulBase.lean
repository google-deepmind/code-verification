/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.Curve25519
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulPow2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBaseLoop -- proof-setup: allow-public-import
import GeneratedLean.VDec.EdwardsMulBaseDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath
import LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards
import ProofLib.ABI.V2
import ProofLib.IPM
import ProofLib.VDec.V2
import ProofLib.VDec.Lift.FnSound

/-!
# Verification of `EdwardsBasepointTable::mul_base` (`EdwardsMulBase`)

Proves `0-sorry` `AbiCallOk` contract `edwards_basepoint_table_mul_base_atom_ok` (`LibsignalBinary`)
for `EdwardsBasepointTable::mul_base` via ProofLib V2 verified decompilation
(`GeneratedLean.VDec.EdwardsMulBaseDecomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBase

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiSpec AbiCallOk Entails emp
  ptsTo ptsToUninit ptsTo_uninit_of_full ptsToUninit_add
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right pers_dup
  sepExists sepExists_intro pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (CallSpec FnSpecAt fnSpecAt_of_abiCallOk_conseq)
open VerifiedLibraries.Common (
  EdPoint edBasepoint edAdd edSmul edOnCurve leBytesToNat
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 fe51Bytes fe51Zero fe51One fe51MulSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes Ed51Valid Completed51Point completed51Bytes Completed51Valid
  fe51EdZero fe51EdZero_valid AffineNiels51 affineNiels51Bytes AffineNiels51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec projDoubleSpec edAddAffineNielsSpec affineLookupSelectSpec
  edwardsMulByPow2Spec edwardsBasepointTableMulBaseSpec iterEdDouble
  edSignedSmul affineNielsTableBytes basepointRadix16TableBytes
  AffineNielsTable8 BasepointRadix16Table32
  projDoubleSym edAddAffineNielsSym edwardsMulByPow2Sym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode (
  scalarAsRadix16 scalarAsRadix16_props radix16Eval
  byte31_lt_128_of_leBytesToNat_lt_two_pow_255
  scalarAsRadix16Spec scalar_as_radix_16_atom_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  edZSmul edZSmul_eq_edSmul edZSmul_add edZSmul_mul edSignedSmul_eq_edZSmul
  iterEdDouble_edZSmul oddRadix16Sum evenRadix16Sum radix16Eval_odd_even_split
  completed51_as_ed51_valid ptsTo_ed51_fields ptsTo_completed51_fields
  ed51Bytes_ptsToSimd_eq ptsTo_flatMap_split_at ptsTo_bytes_split_at
  roDataAtomLoaded_ptsTo_bounds lanon_0Atom_bytes_eq
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulPow2 (
  mulByPow2CallOffsets edwards_mul_by_pow_2_atom_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBaseLoop (
  mulBaseCallOffsets
)
open LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs (
  ab_slot_bnd fe51Bytes_eq_ptsToQ bupd_ptsTo_uninit
  sret2_readArgs c2_readArgs c3_readArgs
  wpOps_call_fe51Mul
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  edOnCurve_edBasepoint edOnCurve_edSmul
)
open LibsignalBinary.Generated.Crypto (
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16AtomId
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7AtomId
  rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom
  rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom
  rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom
)
open GeneratedLean.VDec.EdwardsMulBaseDecomp (
  edwardsMulBaseMachCFG edwardsMulBaseHints edwardsMulBaseIR
  edwardsMulBase_decompiled edwardsMulBase_all64
  edwardsMulBase_ir_0 edwardsMulBase_ir_2 edwardsMulBase_ir_3 edwardsMulBase_ir_4
  edwardsMulBase_ir_5 edwardsMulBase_ir_6 edwardsMulBase_ir_8 edwardsMulBase_ir_9
  edwardsMulBase_ir_10 edwardsMulBase_ir_11 edwardsMulBase_ir_12
)

private abbrev mulBaseAtom :=
  rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom

private abbrev bpTableAtom :=
  rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom

private abbrev affSelAtom :=
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom

private abbrev radix16Atom :=
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom

private abbrev mulBaseCfg (pl : LinkPlacement) : VDec.V2.CallCfg :=
  { VDec.V2.CallCfg.ofFn pl edwardsMulBaseMachCFG edwardsMulBaseHints 928 .sysv with
    maxTailStack := 928 }

/-! ## 1. Live-Veneer V2 Soundness Bridge & Callee Call Wrappers -/

private theorem mulBase_liveOffs_sub :
    ∀ off ∈ edwardsMulBaseMachCFG.liveCallOffsets, off ∈ mulBaseCallOffsets := by
  have hall : edwardsMulBaseMachCFG.liveCallOffsets.all (fun o => mulBaseCallOffsets.contains o) = true := by
    decide +kernel
  intro off hoff
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hall off hoff)

private theorem mulBase_allStrong : VDec.V2.allSigsStrong edwardsMulBaseMachCFG.symSigs = true := by
  decide +kernel

private theorem valsMatchCallArgs_eq_read {rb : AtomSep.MachineRegs} :
    ∀ {n : Nat} {vs : List VDec.IR.Val}, n ≤ 8 → VDec.Lift.valsMatchCallArgs rb 0 n vs →
      VDec.V2.abiValsOfVals vs = (AtomSep.ABI.V2.RegLoc.gprs n).map (AtomSep.ABI.V2.RegLoc.read rb) := by
  have aux : ∀ (i m : Nat) (ws : List VDec.IR.Val), i + m ≤ 8 →
      VDec.Lift.valsMatchCallArgs rb i m ws →
      VDec.V2.abiValsOfVals ws =
        (((List.finRange 8).drop i).take m).map (fun j => AtomSep.ABI.V2.RegLoc.read rb (.x j)) := by
    intro i m
    induction m generalizing i with
    | zero =>
      intro ws _ h
      cases ws with
      | nil => simp
      | cons _ _ => exact False.elim h
    | succ m ih =>
      intro ws him h
      cases ws with
      | nil => exact False.elim h
      | cons w ws' =>
        cases w with
        | i32 _ | v128 _ | flags _ => exact False.elim h
        | i64 x =>
          rcases h with ⟨hx, hrest⟩
          have hi8 : i < 8 := by omega
          have hdrop : (List.finRange 8).drop i = ⟨i, hi8⟩ :: (List.finRange 8).drop (i + 1) := by
            have h0 := List.drop_eq_getElem_cons (l := List.finRange 8) (i := i) (by simp [hi8])
            simpa [List.getElem_finRange] using h0
          rw [hdrop, List.take_succ_cons, List.map_cons, VDec.V2.abiValsOfVals_cons, VDec.V2.abiValOfVal]
          have hreg : rb.readReg64 (.gpr (BitVec.ofNat 5 i)) = AtomSep.ABI.V2.readGpr8 rb ⟨i, hi8⟩ := by
            match i, hi8 with
            | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
          rw [← hx, hreg]
          exact congrArg (fun xs => AtomSep.ABI.V2.AbiVal.gpr (AtomSep.ABI.V2.readGpr8 rb ⟨i, hi8⟩) :: xs)
            (ih (i + 1) ws' (by omega) hrest)
  intro n vs hle h
  simpa [AtomSep.ABI.V2.RegLoc.gprs, Function.comp_def] using aux 0 n vs (by simpa using hle) h

private theorem valsMatchCallArgsBy_eq_read {isSret : Bool} {rb : AtomSep.MachineRegs}
    {n : Nat} {vs : List VDec.IR.Val} (hle : n ≤ 8) (h : VDec.Lift.valsMatchCallArgsBy isSret rb n vs) :
    VDec.V2.abiValsOfVals vs =
      (if isSret then .sret :: AtomSep.ABI.V2.RegLoc.gprs n else AtomSep.ABI.V2.RegLoc.gprs n).map
        (AtomSep.ABI.V2.RegLoc.read rb) := by
  cases isSret with
  | false => exact valsMatchCallArgs_eq_read hle h
  | true =>
    rcases h with ⟨rest, rfl, hrest⟩
    simp only [↓reduceIte, VDec.V2.abiValOfVal, List.map_cons]
    exact congrArg (fun xs => AtomSep.ABI.V2.AbiVal.gpr rb.x8 :: xs) (valsMatchCallArgs_eq_read hle hrest)

private theorem readCallRetVals_eq_read {rb' : AtomSep.MachineRegs} {rc : Nat} (hle : rc ≤ 2) :
    VDec.V2.abiValsOfVals (VDec.Lift.readCallRetVals rb' rc) =
      (AtomSep.ABI.V2.RegLoc.gprs rc).map (AtomSep.ABI.V2.RegLoc.read rb') := by
  match rc, hle with
  | 0, _ | 1, _ | 2, _ => rfl

private theorem v2CalleeEnv_calleeAbiEnvOn_mulBase {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hven : ∀ off ∈ mulBaseCallOffsets, pl.veneerAt mulBaseAtom.id off = none) :
    VDec.Lift.CalleeAbiEnvOn onExit mulBaseAtom pl ctx 928
      edwardsMulBaseMachCFG.symSigs
      (VDec.V2.v2CalleeEnv onExit (mulBaseCfg pl))
      (· ∈ edwardsMulBaseMachCFG.liveCallOffsets)
      edwardsMulBaseMachCFG.sretSyms .sysv edwardsMulBaseMachCFG.symSimdSigs := by
  have hweak := VDec.V2.allSigsStrong_ok (pl := pl) mulBase_allStrong
  refine {
    call26_ok := ?_
    symAddr_ok := ?_
    selfCall_ok := ?_
    tail_subset := fun _ _ h => h
  }
  · intro off symId sigTarget target addend argCount retCount irSpec
      hoff hhas hsig heff hva hr _ _
    rcases hr with ⟨r, _hreloc, _hrkind, _hradd, _hrtgt⟩
    rcases hhas with ⟨spec, ac, rc, hcfgSig, hfits, hirEq⟩
    have hcfgSome : (mulBaseCfg pl).symSig? symId = some (argCount, retCount) := by
      simp [VDec.V2.CallCfg.ofFn, VDec.V2.symSigOfSigs, hsig]
    rw [hcfgSome] at hcfgSig
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcfgSig
    have hsimd0 : ((mulBaseCfg pl).symSimdSig symId) = (0, 0) := rfl
    have hsimdL0 : VDec.Lift.symSimdSigOf edwardsMulBaseMachCFG.symSimdSigs symId = (0, 0) := rfl
    rw [hsimd0] at hfits hirEq
    unfold AtomSep.ABI.V2.CallSig.fitsCall at hfits
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfits
    rcases hfits with ⟨⟨⟨⟨⟨⟨⟨hleA, _⟩, hleR⟩, _⟩, hargLocs⟩, hretLocs⟩, hstack⟩, hflav⟩
    have hflav' : spec.sig.flavor = .sysv := by
      cases hf : spec.sig.flavor <;> simp [hf, VDec.V2.CallCfg.ofFn] at hflav ⊢
      cases hflav
    have hnoVen : pl.veneerAt mulBaseAtom.id off = none := hven off (mulBase_liveOffs_sub off hoff)
    have htgtAddr : (mulBaseCfg pl).symAddr symId = pl.callTargetAddend mulBaseAtom.id off target addend := by
      rw [LinkPlacement.callTargetAddend_noVeneer _ _ _ _ _ hnoVen]
      simp only [VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, hsig]
      rw [← heff, ← VDec.Lift.resolveTarget_eq_targetBase_effectiveCallTarget pl hva]
    have hndef_sig : pl.isUndefWeakTarget sigTarget = false :=
      hweak _ (List.mem_of_getElem? hsig)
    refine ⟨?_, ?_⟩
    · cases target with
      | atom _ _ => rfl
      | sym _ _ => simp only [VDec.Lift.effectiveCallTarget] at heff; rw [heff]; exact hndef_sig
    · refine ⟨{
        stackNeed := spec.sig.stackNeed
        pre := fun rb => FnSpecAt onExit ((mulBaseCfg pl).symAddr symId) spec ∗ spec.pre (spec.sig.readArgs rb)
        post := fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') },
        ⟨fun rb w => by simp, fun rb rb' w => by simp⟩,
        hstack, ?_, ?_, ?_⟩
      · rw [← htgtAddr]
        have hok := AtomSep.ABI.V2.abiCallOk_self_fnSpecAt onExit ((mulBaseCfg pl).symAddr symId) ctx spec
        rwa [hflav'] at hok
      · intro rb argVals hvm
        rw [hirEq, VDec.V2.v2IrSpec]; dsimp only
        rw [hsimdL0] at hvm
        have heqArgs := valsMatchCallArgsBy_eq_read hleA hvm
        have hrArgs : spec.sig.readArgs rb =
            (if edwardsMulBaseMachCFG.sretSyms.contains symId
              then .sret :: AtomSep.ABI.V2.RegLoc.gprs argCount
              else AtomSep.ABI.V2.RegLoc.gprs argCount).map (AtomSep.ABI.V2.RegLoc.read rb) := by
          simp [AtomSep.ABI.V2.CallSig.readArgs, hargLocs, VDec.V2.CallCfg.ofFn,
            AtomSep.ABI.V2.RegLoc.simds]
        rw [heqArgs, ← hrArgs]; exact Entails.rfl
      · intro rb rb' argVals hvm _
        rw [hirEq, VDec.V2.v2IrSpec]; dsimp only
        rw [hsimdL0] at hvm ⊢
        have heqArgs := valsMatchCallArgsBy_eq_read hleA hvm
        have hrArgs : spec.sig.readArgs rb =
            (if edwardsMulBaseMachCFG.sretSyms.contains symId
              then .sret :: AtomSep.ABI.V2.RegLoc.gprs argCount
              else AtomSep.ABI.V2.RegLoc.gprs argCount).map (AtomSep.ABI.V2.RegLoc.read rb) := by
          simp [AtomSep.ABI.V2.CallSig.readArgs, hargLocs, VDec.V2.CallCfg.ofFn,
            AtomSep.ABI.V2.RegLoc.simds]
        have heqRets := readCallRetVals_eq_read (rb' := rb') hleR
        have hrRets : spec.sig.readRets rb' =
            (AtomSep.ABI.V2.RegLoc.gprs retCount).map (AtomSep.ABI.V2.RegLoc.read rb') := by
          simp [AtomSep.ABI.V2.CallSig.readRets, hretLocs, AtomSep.ABI.V2.RegLoc.simds]
        dsimp only [VDec.Lift.readCallRetValsAll]
        rw [heqArgs, ← hrArgs, heqRets, ← hrRets]; exact Entails.rfl
  · intro symId target _ _ hsig
    simp [VDec.V2.v2CalleeEnv, VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, hsig]
  · intro _ symId _ _ _ _ hsig _ _ _
    match symId with
    | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 =>
      simp [edwardsMulBaseMachCFG] at hsig
      try exact absurd hsig.1 (by decide)

private theorem mulBase_chk_pow2 (pl : LinkPlacement) :
    (mulBaseCfg pl).checkCall (some 0) 3 0 (AtomSep.ABI.V2.CallSig.sret 2 928 .sysv) false
      ((mulBaseCfg pl).symSimdSig 0).1 0 = true := by
  dsimp only [mulBaseCfg, VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall,
    VDec.V2.symSigOfSigs, edwardsMulBaseMachCFG, edwardsMulBaseHints]; rfl

private theorem mulBase_chk_mul (pl : LinkPlacement) :
    (mulBaseCfg pl).checkCall (some 1) 3 0 (AtomSep.ABI.V2.CallSig.sret 2 224 .sysv) false
      ((mulBaseCfg pl).symSimdSig 1).1 0 = true := by
  dsimp only [mulBaseCfg, VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall,
    VDec.V2.symSigOfSigs, edwardsMulBaseMachCFG, edwardsMulBaseHints]; rfl

private theorem mulBase_chk_addAff (pl : LinkPlacement) :
    (mulBaseCfg pl).checkCall (some 2) 3 0 (AtomSep.ABI.V2.CallSig.sret 2 528 .sysv) false
      ((mulBaseCfg pl).symSimdSig 2).1 0 = true := by
  dsimp only [mulBaseCfg, VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall,
    VDec.V2.symSigOfSigs, edwardsMulBaseMachCFG, edwardsMulBaseHints]; rfl

private theorem mulBase_chk_affSel (pl : LinkPlacement) :
    (mulBaseCfg pl).checkCall (some 3) 3 0 (AtomSep.ABI.V2.CallSig.c 3 0 224 .sysv) false
      ((mulBaseCfg pl).symSimdSig 3).1 0 = true := by
  dsimp only [mulBaseCfg, VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall,
    VDec.V2.symSigOfSigs, edwardsMulBaseMachCFG, edwardsMulBaseHints]; rfl

private theorem mulBase_chk_radix16 (pl : LinkPlacement) :
    (mulBaseCfg pl).checkCall (some 4) 2 0 (AtomSep.ABI.V2.CallSig.c 2 0 0 .sysv) false
      ((mulBaseCfg pl).symSimdSig 4).1 0 = true := by
  dsimp only [mulBaseCfg, VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall,
    VDec.V2.symSigOfSigs, edwardsMulBaseMachCFG, edwardsMulBaseHints]; rfl

private abbrev scalarAsRadix16CallSpec (outPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (bs : List (BitVec 8)) : CallSpec :=
  CallSpec.fn2_void (stackNeed := 0)
    (pre := fun x0 x1 =>
      ⌜x0 = outPtr ∧ x1 = inPtr ∧ bs.length = 32 ∧
        outPtr.toNat + 64 ≤ 2 ^ 64 ∧ inPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 64 ∗ ptsTo inPtr dqIn bs)
    (post := fun _ _ => ptsTo outPtr .full (scalarAsRadix16 bs) ∗ ptsTo inPtr dqIn bs)

private theorem scalarAsRadix16_fnSpecAt {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {outPtr inPtr : BitVec 64} {dqIn : Dfrac} {bs : List (BitVec 8)}
    (hr : AbiCallOk onExit addr ctx (scalarAsRadix16Spec outPtr inPtr dqIn bs)) :
    ctx ⊢ FnSpecAt onExit addr (scalarAsRadix16CallSpec outPtr inPtr dqIn bs) := by
  refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => Entails.rfl) hr
  dsimp only [scalarAsRadix16Spec, scalarAsRadix16CallSpec, CallSpec.fn2_void]
  rw [c2_readArgs]; exact Entails.rfl

private theorem wpOps_call_scalarAsRadix16 {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {sym i0 i1 : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {ctx : SepProp} [SepPersistent ctx] {fnAddr : BitVec 64} (dqIn : Dfrac) {bs : List (BitVec 8)}
    (haddr : cfg.symAddr sym = fnAddr)
    (hchk : cfg.checkCall (some sym) 2 0 (AtomSep.ABI.V2.CallSig.c 2 0 0 .sysv) false
      (cfg.symSimdSig sym).1 0 = true)
    (hr : ∀ dst src dq x, AbiCallOk onExit fnAddr ctx (scalarAsRadix16Spec dst src dq x))
    (hlen : bs.length = 32) :
    (⌜(VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64.toNat + 64 ≤ 2 ^ 64 ∧
      (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64.toNat + 32 ≤ 2 ^ 64⌝ ∗
     ctx ∗
     ptsToUninit (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64 64 ∗
     ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64 dqIn bs ∗
     (ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64 .full (scalarAsRadix16 bs) -∗
      ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64 dqIn bs -∗
       VDec.V2.wpOps onExit cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOps onExit cfg allocaBase (.call sym [i0, i1] 0 0 :: rest) env K := by
  let outPtr := (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64
  let inPtr := (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64
  refine Entails.trans ?_ (VDec.V2.wpOps_call_0 (scalarAsRadix16CallSpec outPtr inPtr dqIn bs) hchk)
  rw [haddr]
  iStart as [%hbnd [#hctx [hoPts [hIn hK]]]]
  iDestruct (scalarAsRadix16_fnSpecAt (hr outPtr inPtr dqIn bs)) with [#hctx] as #hfn
  iSplitL []; · iExact hfn
  dsimp only [VDec.V2.abiValsOfVals, VDec.IR.envGetList, List.map, scalarAsRadix16CallSpec,
    CallSpec.fn2_void, CallSpec.a64, CallSpec.listGetD]
  iSplitL [hoPts hIn]
  · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, hlen, hbnd.1, hbnd.2⟩
    iFrame
  · iIntros [hout hIn]
    iApply hK; iFrame

private abbrev affineLookupSelectCallSpec (outPtr tablePtr : BitVec 64) (dqTab : Dfrac)
    (ns : List AffineNiels51) (P : EdPoint) (d : BitVec 8) : CallSpec :=
  CallSpec.fn3_void (stackNeed := 224)
    (pre := fun x0 x1 x2 =>
      ⌜x0 = outPtr ∧ x1 = tablePtr ∧ x2.truncate 8 = d ∧
        -8 ≤ d.toInt ∧ d.toInt ≤ 8 ∧ edOnCurve P = true ∧ AffineNielsTable8 ns P ∧
        outPtr.toNat + 120 ≤ 2 ^ 64 ∧ tablePtr.toNat + 960 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 120 ∗ ptsTo tablePtr dqTab (affineNielsTableBytes ns))
    (post := fun _ _ _ =>
      (sepExists fun out : AffineNiels51 =>
        ⌜AffineNiels51Valid out (edSignedSmul d.toInt P)⌝ ∗ ptsTo outPtr .full (affineNiels51Bytes out)) ∗
      ptsTo tablePtr dqTab (affineNielsTableBytes ns))

private theorem affineLookupSelect_fnSpecAt {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {outPtr tablePtr : BitVec 64} {dqTab : Dfrac} {ns : List AffineNiels51} {P : EdPoint} {d : BitVec 8}
    (hsel : AbiCallOk onExit addr ctx (affineLookupSelectSpec outPtr tablePtr dqTab ns P d)) :
    ctx ⊢ FnSpecAt onExit addr (affineLookupSelectCallSpec outPtr tablePtr dqTab ns P d) := by
  refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => Entails.rfl) hsel
  dsimp only [affineLookupSelectSpec, affineLookupSelectCallSpec, CallSpec.fn3_void]
  rw [c3_readArgs]; exact Entails.rfl

private theorem wpOps_call_affineLookupSelect {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {sym i0 i1 i2 : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {ctx : SepProp} [SepPersistent ctx] {fnAddr : BitVec 64} (dqTab : Dfrac)
    {ns : List AffineNiels51} {P : EdPoint} {d : BitVec 8}
    (haddr : cfg.symAddr sym = fnAddr)
    (hchk : cfg.checkCall (some sym) 3 0 (AtomSep.ABI.V2.CallSig.c 3 0 224 .sysv) false
      (cfg.symSimdSig sym).1 0 = true)
    (hsel : ∀ dst tPtr dTab ts Q dg, AbiCallOk onExit fnAddr ctx (affineLookupSelectSpec dst tPtr dTab ts Q dg))
    (hd : -8 ≤ d.toInt ∧ d.toInt ≤ 8) (hon : edOnCurve P = true) (htab : AffineNielsTable8 ns P) :
    (⌜(VDec.V2.abiValOfVal (VDec.IR.envGet env i2)).as64.truncate 8 = d ∧
      (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64.toNat + 120 ≤ 2 ^ 64 ∧
      (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64.toNat + 960 ≤ 2 ^ 64⌝ ∗
     ctx ∗
     ptsToUninit (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64 120 ∗
     ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64 dqTab (affineNielsTableBytes ns) ∗
     (∀ₛ sel : AffineNiels51, ⌜AffineNiels51Valid sel (edSignedSmul d.toInt P)⌝ -∗
       ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64 .full (affineNiels51Bytes sel) -∗
       ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64 dqTab (affineNielsTableBytes ns) -∗
       VDec.V2.wpOps onExit cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOps onExit cfg allocaBase (.call sym [i0, i1, i2] 0 0 :: rest) env K := by
  let outPtr := (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64
  let tabPtr := (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64
  refine Entails.trans ?_
    (VDec.V2.wpOps_call_0 (affineLookupSelectCallSpec outPtr tabPtr dqTab ns P d) hchk)
  rw [haddr]
  iStart as [%hp [#hctx [hoPts [hTab hK]]]]
  iDestruct (affineLookupSelect_fnSpecAt (hsel outPtr tabPtr dqTab ns P d)) with [#hctx] as #hfn
  iSplitL []; · iExact hfn
  dsimp only [VDec.V2.abiValsOfVals, VDec.IR.envGetList, List.map, affineLookupSelectCallSpec,
    CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD]
  iSplitL [hoPts hTab]
  · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, hp.1, hd.1, hd.2, hon, htab, hp.2.1, hp.2.2⟩
    iFrame
  · iIntros [⟨sel, [%hs hselPts]⟩ hTab]
    iSpecialize hK with sel
    iApply hK; iSplitL []; · iPureIntro; exact hs
    iFrame

private abbrev edAddAffineNielsCallSpec (outPtr selfPtr otherPtr : BitVec 64)
    (dqSelf dqOther : Dfrac) (pt : Ed51Point) (n : AffineNiels51) (P Q : EdPoint) : CallSpec :=
  CallSpec.sret2 (stackNeed := 528)
    (pre := fun sret x0 x1 =>
      ⌜sret = outPtr ∧ x0 = selfPtr ∧ x1 = otherPtr ∧
        Ed51Valid pt P ∧ AffineNiels51Valid n Q ∧
        outPtr.toNat + 160 ≤ 2 ^ 64 ∧ selfPtr.toNat + 160 ≤ 2 ^ 64 ∧ otherPtr.toNat + 120 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 160 ∗
      ptsTo selfPtr dqSelf (ed51Bytes pt) ∗
      ptsTo otherPtr dqOther (affineNiels51Bytes n))
    (post := fun _ _ _ =>
      (sepExists fun out : Completed51Point =>
        ⌜Completed51Valid out (edAdd P Q)⌝ ∗ ptsTo outPtr .full (completed51Bytes out)) ∗
      ptsTo selfPtr dqSelf (ed51Bytes pt) ∗
      ptsTo otherPtr dqOther (affineNiels51Bytes n))

private theorem edAddAffineNiels_fnSpecAt {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {outPtr selfPtr otherPtr : BitVec 64} {dqSelf dqOther : Dfrac}
    {pt : Ed51Point} {n : AffineNiels51} {P Q : EdPoint}
    (hadd : AbiCallOk onExit addr ctx (edAddAffineNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q)) :
    ctx ⊢ FnSpecAt onExit addr (edAddAffineNielsCallSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q) := by
  refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => Entails.rfl) hadd
  dsimp only [edAddAffineNielsSpec, edAddAffineNielsCallSpec, CallSpec.sret2]
  rw [sret2_readArgs]; exact Entails.rfl

private theorem wpOps_call_edAddAffineNiels {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {sym i0 i1 i2 : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {ctx : SepProp} [SepPersistent ctx] {fnAddr : BitVec 64} (dqSelf dqOther : Dfrac)
    {pt : Ed51Point} {n : AffineNiels51} {P Q : EdPoint}
    (haddr : cfg.symAddr sym = fnAddr)
    (hchk : cfg.checkCall (some sym) 3 0 (AtomSep.ABI.V2.CallSig.sret 2 528 .sysv) false
      (cfg.symSimdSig sym).1 0 = true)
    (hadd : ∀ dst sPtr oPtr dS dO p m R S,
      AbiCallOk onExit fnAddr ctx (edAddAffineNielsSpec dst sPtr oPtr dS dO p m R S))
    (hpt : Ed51Valid pt P) (hn : AffineNiels51Valid n Q) :
    (⌜(VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64.toNat + 160 ≤ 2 ^ 64 ∧
      (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64.toNat + 160 ≤ 2 ^ 64 ∧
      (VDec.V2.abiValOfVal (VDec.IR.envGet env i2)).as64.toNat + 120 ≤ 2 ^ 64⌝ ∗
     ctx ∗
     ptsToUninit (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64 160 ∗
     ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64 dqSelf (ed51Bytes pt) ∗
     ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i2)).as64 dqOther (affineNiels51Bytes n) ∗
     (∀ₛ comp : Completed51Point, ⌜Completed51Valid comp (edAdd P Q)⌝ -∗
       ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64 .full (completed51Bytes comp) -∗
       ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64 dqSelf (ed51Bytes pt) -∗
       ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i2)).as64 dqOther (affineNiels51Bytes n) -∗
       VDec.V2.wpOps onExit cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOps onExit cfg allocaBase (.call sym [i0, i1, i2] 0 0 :: rest) env K := by
  let outPtr := (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64
  let sPtr := (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64
  let oPtr := (VDec.V2.abiValOfVal (VDec.IR.envGet env i2)).as64
  refine Entails.trans ?_
    (VDec.V2.wpOps_call_0 (edAddAffineNielsCallSpec outPtr sPtr oPtr dqSelf dqOther pt n P Q) hchk)
  rw [haddr]
  iStart as [%hbnd [#hctx [hoPts [hS [hO hK]]]]]
  iDestruct (edAddAffineNiels_fnSpecAt (hadd outPtr sPtr oPtr dqSelf dqOther pt n P Q)) with [#hctx] as #hfn
  iSplitL []; · iExact hfn
  dsimp only [VDec.V2.abiValsOfVals, VDec.IR.envGetList, List.map, edAddAffineNielsCallSpec,
    CallSpec.sret2, CallSpec.a64, CallSpec.listGetD]
  iSplitL [hoPts hS hO]
  · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, rfl, hpt, hn, hbnd.1, hbnd.2.1, hbnd.2.2⟩
    iFrame
  · iIntros [⟨comp, [%hc hcompPts]⟩ [hS hO]]
    iSpecialize hK with comp
    iApply hK; iSplitL []; · iPureIntro; exact hc
    iFrame

private abbrev edwardsMulByPow2CallSpec (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : Ed51Point) (P : EdPoint) (k : Nat) : CallSpec :=
  CallSpec.sret2 (stackNeed := 928)
    (pre := fun sret x0 x1 =>
      ⌜sret = outPtr ∧ x0 = selfPtr ∧ x1.truncate 32 = BitVec.ofNat 32 k ∧
        0 < k ∧ k < 2 ^ 32 ∧ Ed51Valid pt P ∧
        outPtr.toNat + 160 ≤ 2 ^ 64 ∧ selfPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 160 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt))
    (post := fun _ _ _ =>
      (sepExists fun out : Ed51Point =>
        ⌜Ed51Valid out (iterEdDouble k P)⌝ ∗ ptsTo outPtr .full (ed51Bytes out)) ∗
      ptsTo selfPtr dqSelf (ed51Bytes pt))

private theorem edwardsMulByPow2_fnSpecAt {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {outPtr selfPtr : BitVec 64} {dqSelf : Dfrac} {pt : Ed51Point} {P : EdPoint} {k : Nat}
    (hp : AbiCallOk onExit addr ctx (edwardsMulByPow2Spec outPtr selfPtr dqSelf pt P k)) :
    ctx ⊢ FnSpecAt onExit addr (edwardsMulByPow2CallSpec outPtr selfPtr dqSelf pt P k) := by
  refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => Entails.rfl) hp
  dsimp only [edwardsMulByPow2Spec, edwardsMulByPow2CallSpec, CallSpec.sret2]
  rw [sret2_readArgs]; exact Entails.rfl

private theorem wpOps_call_edwardsMulByPow2 {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {sym i0 i1 i2 : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {ctx : SepProp} [SepPersistent ctx] {fnAddr : BitVec 64} (dqSelf : Dfrac)
    {pt : Ed51Point} {P : EdPoint} (k : Nat)
    (haddr : cfg.symAddr sym = fnAddr)
    (hchk : cfg.checkCall (some sym) 3 0 (AtomSep.ABI.V2.CallSig.sret 2 928 .sysv) false
      (cfg.symSimdSig sym).1 0 = true)
    (hp : ∀ dst src dq q R n, AbiCallOk onExit fnAddr ctx (edwardsMulByPow2Spec dst src dq q R n))
    (hpt : Ed51Valid pt P) (hk0 : 0 < k := by decide) (hk1 : k < 2 ^ 32 := by decide) :
    (⌜(VDec.V2.abiValOfVal (VDec.IR.envGet env i2)).as64.truncate 32 = BitVec.ofNat 32 k ∧
      (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64.toNat + 160 ≤ 2 ^ 64 ∧
      (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64.toNat + 160 ≤ 2 ^ 64⌝ ∗
     ctx ∗
     ptsToUninit (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64 160 ∗
     ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64 dqSelf (ed51Bytes pt) ∗
     (∀ₛ out : Ed51Point, ⌜Ed51Valid out (iterEdDouble k P)⌝ -∗
       ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64 .full (ed51Bytes out) -∗
       ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64 dqSelf (ed51Bytes pt) -∗
       VDec.V2.wpOps onExit cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOps onExit cfg allocaBase (.call sym [i0, i1, i2] 0 0 :: rest) env K := by
  let outPtr := (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64
  let sPtr := (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64
  refine Entails.trans ?_
    (VDec.V2.wpOps_call_0 (edwardsMulByPow2CallSpec outPtr sPtr dqSelf pt P k) hchk)
  rw [haddr]
  iStart as [%harg [#hctx [hoPts [hS hK]]]]
  iDestruct (edwardsMulByPow2_fnSpecAt (hp outPtr sPtr dqSelf pt P k)) with [#hctx] as #hfn
  iSplitL []; · iExact hfn
  dsimp only [VDec.V2.abiValsOfVals, VDec.IR.envGetList, List.map, edwardsMulByPow2CallSpec,
    CallSpec.sret2, CallSpec.a64, CallSpec.listGetD]
  iSplitL [hoPts hS]
  · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, harg.1, hk0, hk1, hpt, harg.2.1, harg.2.2⟩
    iFrame
  · iIntros [⟨out, [%ho houtPts]⟩ hS]
    iSpecialize hK with out
    iApply hK; iSplitL []; · iPureIntro; exact ho
    iFrame

private theorem wpOps_condBr_true {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {fn : VDec.IR.IRFn} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List VDec.IR.Val → SepProp}
    {c : VDec.IR.Cond} {tT : VDec.IR.BlockId} {tA : List Nat} {fT : VDec.IR.BlockId} {fA : List Nat}
    {env : List VDec.IR.Val} {Δp Δs}
    (hc : VDec.IR.evalCond env c = true)
    (h : AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
      (VDec.V2.wpBlock onExit cfg fn allocaBase post tT (VDec.IR.envGetList env tA) tailPost)) :
    AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
      (VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase [] env (fun env' =>
        VDec.V2.wpTermG VDec.V2.arm64V2Arch onExit cfg
          (fun nb na => VDec.V2.wpBlock onExit cfg fn allocaBase post nb na tailPost)
          post (.condBr c tT tA fT fA) env' fn.allocas allocaBase tailPost)) :=
  AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic)
    (VDec.V2.wpOpsG_nil (A := VDec.V2.arm64V2Arch))
    (VDec.V2.wpTermG_condBr (A := VDec.V2.arm64V2Arch) (fun _ => h) (fun hf => by rw [hc] at hf; cases hf))

private theorem wpOps_condBr_false {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {fn : VDec.IR.IRFn} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List VDec.IR.Val → SepProp}
    {c : VDec.IR.Cond} {tT : VDec.IR.BlockId} {tA : List Nat} {fT : VDec.IR.BlockId} {fA : List Nat}
    {env : List VDec.IR.Val} {Δp Δs}
    (hc : VDec.IR.evalCond env c = false)
    (h : AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
      (VDec.V2.wpBlock onExit cfg fn allocaBase post fT (VDec.IR.envGetList env fA) tailPost)) :
    AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
      (VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase [] env (fun env' =>
        VDec.V2.wpTermG VDec.V2.arm64V2Arch onExit cfg
          (fun nb na => VDec.V2.wpBlock onExit cfg fn allocaBase post nb na tailPost)
          post (.condBr c tT tA fT fA) env' fn.allocas allocaBase tailPost)) :=
  AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic)
    (VDec.V2.wpOpsG_nil (A := VDec.V2.arm64V2Arch))
    (VDec.V2.wpTermG_condBr (A := VDec.V2.arm64V2Arch) (fun ht => by rw [hc] at ht; cases ht) (fun _ => h))

/-! ## 2. Pure Arithmetic & Concrete Memory Layout Helpers -/

private theorem bp_slot_bnd {bp : BitVec 64} (hbp : bp.toNat + 30720 ≤ 2 ^ 48)
    {j : Nat} (hj : j < 32) :
    (bp + BitVec.ofNat 64 (j * 960)).toNat + 960 ≤ 2 ^ 64 := by
  have hj960 : j * 960 < 2 ^ 64 := by omega
  have h1 : (bp + BitVec.ofNat 64 (j * 960)).toNat = bp.toNat + j * 960 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj960, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem pow256_lt_256 (i : Nat) (hi : i < 32) : 256 ^ i < 2 ^ 256 := by
  have hle : 256 ^ i ≤ 256 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt : (256 : Nat) ^ 31 < 2 ^ 256 := by decide
  omega

private theorem digit_step_eq (d : BitVec 8) (i : Nat) (acc : Int)
    (hd : -8 ≤ d.toInt ∧ d.toInt ≤ 8) (hi : i < 32) :
    edAdd (edZSmul acc edBasepoint)
      (edSignedSmul d.toInt (edSmul (256 ^ i) edBasepoint)) =
    edZSmul (acc + d.toInt * (256 ^ i : Int)) edBasepoint := by
  have hp256 := pow256_lt_256 i hi
  have hd_abs : d.toInt.natAbs < 2 ^ 256 := by omega
  have hon_sub := edOnCurve_edSmul hp256 edOnCurve_edBasepoint
  rw [edSignedSmul_eq_edZSmul hd_abs hon_sub,
      ← edZSmul_eq_edSmul hp256 edOnCurve_edBasepoint,
      ← edZSmul_mul d.toInt (256 ^ i : Nat) edOnCurve_edBasepoint,
      ← edZSmul_add acc _ edOnCurve_edBasepoint]
  rfl

private theorem length_affineNielsTableBytes_of_table8 {ns : List AffineNiels51} {Q : EdPoint}
    (h : AffineNielsTable8 ns Q) : (affineNielsTableBytes ns).length = 960 := by
  unfold affineNielsTableBytes
  rw [EdwardsMulMath.length_flatMap_const _ _ 120 (fun _ _ => EdwardsDefs.length_affineNiels51Bytes _), h.1]

private theorem ed51Bytes_eq_q10 (p : BitVec 64) (dq : Dfrac) (pt : Ed51Point) :
    ptsTo p dq (ed51Bytes pt) =
      (ptsTo p dq (Arm64.leBytes128 (pt.X.l1 ++ pt.X.l0)) ∗
       ptsTo (p + 16#64) dq (Arm64.leBytes128 (pt.X.l3 ++ pt.X.l2)) ∗
       ptsTo (p + 32#64) dq (Arm64.leBytes128 (pt.Y.l0 ++ pt.X.l4)) ∗
       ptsTo (p + 48#64) dq (Arm64.leBytes128 (pt.Y.l2 ++ pt.Y.l1)) ∗
       ptsTo (p + 64#64) dq (Arm64.leBytes128 (pt.Y.l4 ++ pt.Y.l3)) ∗
       ptsTo (p + 80#64) dq (Arm64.leBytes128 (pt.Z.l1 ++ pt.Z.l0)) ∗
       ptsTo (p + 96#64) dq (Arm64.leBytes128 (pt.Z.l3 ++ pt.Z.l2)) ∗
       ptsTo (p + 112#64) dq (Arm64.leBytes128 (pt.T.l0 ++ pt.Z.l4)) ∗
       ptsTo (p + 128#64) dq (Arm64.leBytes128 (pt.T.l2 ++ pt.T.l1)) ∗
       ptsTo (p + 144#64) dq (Arm64.leBytes128 (pt.T.l4 ++ pt.T.l3))) :=
  ed51Bytes_ptsToSimd_eq p dq pt

private theorem ed51Bytes_eq_q10_64 (p : BitVec 64) (dq : Dfrac) (pt : Ed51Point) :
    ptsTo (p + 64#64) dq (ed51Bytes pt) =
      (ptsTo (p + 64#64) dq (Arm64.leBytes128 (pt.X.l1 ++ pt.X.l0)) ∗
       ptsTo (p + 80#64) dq (Arm64.leBytes128 (pt.X.l3 ++ pt.X.l2)) ∗
       ptsTo (p + 96#64) dq (Arm64.leBytes128 (pt.Y.l0 ++ pt.X.l4)) ∗
       ptsTo (p + 112#64) dq (Arm64.leBytes128 (pt.Y.l2 ++ pt.Y.l1)) ∗
       ptsTo (p + 128#64) dq (Arm64.leBytes128 (pt.Y.l4 ++ pt.Y.l3)) ∗
       ptsTo (p + 144#64) dq (Arm64.leBytes128 (pt.Z.l1 ++ pt.Z.l0)) ∗
       ptsTo (p + 160#64) dq (Arm64.leBytes128 (pt.Z.l3 ++ pt.Z.l2)) ∗
       ptsTo (p + 176#64) dq (Arm64.leBytes128 (pt.T.l0 ++ pt.Z.l4)) ∗
       ptsTo (p + 192#64) dq (Arm64.leBytes128 (pt.T.l2 ++ pt.T.l1)) ∗
       ptsTo (p + 208#64) dq (Arm64.leBytes128 (pt.T.l4 ++ pt.T.l3))) := by
  have h := ed51Bytes_eq_q10 (p + 64#64) dq pt
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h

private theorem ed51Bytes_eq_q10_232 (p : BitVec 64) (dq : Dfrac) (pt : Ed51Point) :
    ptsTo (p + 232#64) dq (ed51Bytes pt) =
      (ptsTo (p + 232#64) dq (Arm64.leBytes128 (pt.X.l1 ++ pt.X.l0)) ∗
       ptsTo (p + 248#64) dq (Arm64.leBytes128 (pt.X.l3 ++ pt.X.l2)) ∗
       ptsTo (p + 264#64) dq (Arm64.leBytes128 (pt.Y.l0 ++ pt.X.l4)) ∗
       ptsTo (p + 280#64) dq (Arm64.leBytes128 (pt.Y.l2 ++ pt.Y.l1)) ∗
       ptsTo (p + 296#64) dq (Arm64.leBytes128 (pt.Y.l4 ++ pt.Y.l3)) ∗
       ptsTo (p + 312#64) dq (Arm64.leBytes128 (pt.Z.l1 ++ pt.Z.l0)) ∗
       ptsTo (p + 328#64) dq (Arm64.leBytes128 (pt.Z.l3 ++ pt.Z.l2)) ∗
       ptsTo (p + 344#64) dq (Arm64.leBytes128 (pt.T.l0 ++ pt.Z.l4)) ∗
       ptsTo (p + 360#64) dq (Arm64.leBytes128 (pt.T.l2 ++ pt.T.l1)) ∗
       ptsTo (p + 376#64) dq (Arm64.leBytes128 (pt.T.l4 ++ pt.T.l3))) := by
  have h := ed51Bytes_eq_q10 (p + 232#64) dq pt
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h

private theorem ed51Bytes_eq_q10_392 (p : BitVec 64) (dq : Dfrac) (pt : Ed51Point) :
    ptsTo (p + 392#64) dq (ed51Bytes pt) =
      (ptsTo (p + 392#64) dq (Arm64.leBytes128 (pt.X.l1 ++ pt.X.l0)) ∗
       ptsTo (p + 408#64) dq (Arm64.leBytes128 (pt.X.l3 ++ pt.X.l2)) ∗
       ptsTo (p + 424#64) dq (Arm64.leBytes128 (pt.Y.l0 ++ pt.X.l4)) ∗
       ptsTo (p + 440#64) dq (Arm64.leBytes128 (pt.Y.l2 ++ pt.Y.l1)) ∗
       ptsTo (p + 456#64) dq (Arm64.leBytes128 (pt.Y.l4 ++ pt.Y.l3)) ∗
       ptsTo (p + 472#64) dq (Arm64.leBytes128 (pt.Z.l1 ++ pt.Z.l0)) ∗
       ptsTo (p + 488#64) dq (Arm64.leBytes128 (pt.Z.l3 ++ pt.Z.l2)) ∗
       ptsTo (p + 504#64) dq (Arm64.leBytes128 (pt.T.l0 ++ pt.Z.l4)) ∗
       ptsTo (p + 520#64) dq (Arm64.leBytes128 (pt.T.l2 ++ pt.T.l1)) ∗
       ptsTo (p + 536#64) dq (Arm64.leBytes128 (pt.T.l4 ++ pt.T.l3))) := by
  have h := ed51Bytes_eq_q10 (p + 392#64) dq pt
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h

private theorem ptsTo_completed51_fields_392 (p : BitVec 64) (dq : Dfrac) (c : Completed51Point) :
    ptsTo (p + 392#64) dq (completed51Bytes c) =
      (ptsTo (p + 392#64) dq (fe51Bytes c.X) ∗
       ptsTo (p + 432#64) dq (fe51Bytes c.Y) ∗
       ptsTo (p + 472#64) dq (fe51Bytes c.Z) ∗
       ptsTo (p + 512#64) dq (fe51Bytes c.T)) := by
  have h := ptsTo_completed51_fields (p + 392#64) dq c
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h

private theorem ptsTo_ed51_fields_232 (p : BitVec 64) (dq : Dfrac) (pt : Ed51Point) :
    ptsTo (p + 232#64) dq (ed51Bytes pt) =
      (ptsTo (p + 232#64) dq (fe51Bytes pt.X) ∗
       ptsTo (p + 272#64) dq (fe51Bytes pt.Y) ∗
       ptsTo (p + 312#64) dq (fe51Bytes pt.Z) ∗
       ptsTo (p + 352#64) dq (fe51Bytes pt.T)) := by
  have h := ptsTo_ed51_fields (p + 232#64) dq pt
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h

private theorem uninit160_split_32x5 (p : BitVec 64) :
    ptsToUninit p 160 ⊢
      ptsToUninit p 32 ∗ ptsToUninit (p + 32#64) 32 ∗ ptsToUninit (p + 64#64) 32 ∗
      ptsToUninit (p + 96#64) 32 ∗ ptsToUninit (p + 128#64) 32 := by
  refine Entails.of_eq ?_
  rw [show (160 : Nat) = 32 + (32 + (32 + (32 + 32))) from rfl]
  iterate 4 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit672_join_b12 (p : BitVec 64) :
    ptsToUninit p 64 ∗ ptsToUninit (p + 64#64) 160 ∗ ptsToUninit (p + 224#64) 448 ⊢
      ptsToUninit p 672 := by
  refine Entails.of_eq ?_
  rw [show (672 : Nat) = 64 + (160 + 448) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit448_split_step (p : BitVec 64) :
    ptsToUninit (p + 224#64) 448 ⊢
      ptsToUninit (p + 224#64) 8 ∗ ptsToUninit (p + 232#64) 40 ∗ ptsToUninit (p + 272#64) 40 ∗
      ptsToUninit (p + 312#64) 40 ∗ ptsToUninit (p + 352#64) 40 ∗ ptsToUninit (p + 392#64) 160 ∗
      ptsToUninit (p + 552#64) 120 := by
  refine Entails.of_eq ?_
  rw [show (448 : Nat) = 8 + (40 + (40 + (40 + (40 + (160 + 120))))) from rfl]
  iterate 6 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit448_join_step (p : BitVec 64) :
    ptsToUninit (p + 224#64) 8 ∗ ptsToUninit (p + 232#64) 160 ∗
    ptsToUninit (p + 392#64) 160 ∗ ptsToUninit (p + 552#64) 120 ⊢
      ptsToUninit (p + 224#64) 448 := by
  refine Entails.of_eq ?_
  rw [show (448 : Nat) = 8 + (160 + (160 + 120)) from rfl]
  iterate 3 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit448_split_b6 (p : BitVec 64) :
    ptsToUninit (p + 224#64) 448 ⊢
      ptsToUninit (p + 224#64) 168 ∗ ptsToUninit (p + 392#64) 160 ∗ ptsToUninit (p + 552#64) 120 := by
  refine Entails.of_eq ?_
  rw [show (448 : Nat) = 168 + (160 + 120) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit448_join_b6 (p : BitVec 64) :
    ptsToUninit (p + 224#64) 168 ∗ ptsToUninit (p + 392#64) 160 ∗ ptsToUninit (p + 552#64) 120 ⊢
      ptsToUninit (p + 224#64) 448 := by
  refine Entails.of_eq ?_
  rw [show (448 : Nat) = 168 + (160 + 120) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit672_split_b0 (p : BitVec 64) :
    ptsToUninit p 672 ⊢
      ptsToUninit p 64 ∗
      (ptsToUninit (p + 64#64) 32 ∗ ptsToUninit (p + 96#64) 8 ∗
       ptsToUninit (p + 104#64) 16 ∗ ptsToUninit (p + 120#64) 16 ∗
       ptsToUninit (p + 136#64) 8) ∗
      (ptsToUninit (p + 144#64) 32 ∗ ptsToUninit (p + 176#64) 8 ∗
       ptsToUninit (p + 184#64) 16 ∗ ptsToUninit (p + 200#64) 16 ∗
       ptsToUninit (p + 216#64) 8) ∗
      ptsToUninit (p + 224#64) 448 := by
  refine Entails.of_eq ?_
  rw [show (672 : Nat) = 64 + (32 + (8 + (16 + (16 + (8 + (32 + (8 + (16 + (16 + (8 + 448)))))))))) from rfl]
  iterate 11 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem fe51EdZero_eq_b0_stores (p : BitVec 64) :
    ptsTo (p + 64#64) .full (Arm64.leBytes128 0#128) ∗
    ptsTo (p + 80#64) .full (Arm64.leBytes128 0#128) ∗
    ptsTo (p + 96#64) .full (Arm64.leBytes64 0#64) ∗
    ptsTo (p + 104#64) .full (Arm64.leBytes128 (fe51One.l1 ++ fe51One.l0)) ∗
    ptsTo (p + 120#64) .full (Arm64.leBytes128 (fe51One.l3 ++ fe51One.l2)) ∗
    ptsTo (p + 136#64) .full (Arm64.leBytes64 0#64) ∗
    ptsTo (p + 144#64) .full (Arm64.leBytes128 (fe51One.l1 ++ fe51One.l0)) ∗
    ptsTo (p + 160#64) .full (Arm64.leBytes128 (fe51One.l3 ++ fe51One.l2)) ∗
    ptsTo (p + 176#64) .full (Arm64.leBytes64 0#64) ∗
    ptsTo (p + 184#64) .full (Arm64.leBytes128 0#128) ∗
    ptsTo (p + 200#64) .full (Arm64.leBytes128 0#128) ∗
    ptsTo (p + 216#64) .full (Arm64.leBytes64 0#64) ⊢
      ptsTo (p + 64#64) .full (ed51Bytes fe51EdZero) := by
  refine Entails.of_eq ?_
  rw [ptsTo_ed51_fields (p + 64#64) .full fe51EdZero]
  dsimp only [fe51EdZero]
  rw [fe51Bytes_eq_ptsToQ (p + 64#64) .full fe51Zero,
      fe51Bytes_eq_ptsToQ (p + 64#64 + 40#64) .full fe51One,
      fe51Bytes_eq_ptsToQ (p + 64#64 + 80#64) .full fe51One,
      fe51Bytes_eq_ptsToQ (p + 64#64 + 120#64) .full fe51Zero]
  dsimp only [CurveV2Defs.fe51PtsToQ]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, fe51Zero, fe51One, sepConj_assoc]; rfl

private theorem trunc8_zext32_zext8 (b : BitVec 8) :
    (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)).truncate 8 = b := by
  bv_omega

private theorem ofNat64_getLsbD0_even (k : Nat) :
    (BitVec.ofNat 64 (2 * k)).getLsbD 0 = false := by
  rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero]

private theorem ofNat64_getLsbD0_odd (k : Nat) :
    (BitVec.ofNat 64 (2 * k + 1)).getLsbD 0 = true := by
  rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero]

private theorem ofNat64_lsr1_even (k : Nat) (hk : k < 32) :
    BitVec.ofNat 64 (2 * k) >>> (1 : Nat) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ofNat64_lsr1_odd (k : Nat) (hk : k < 32) :
    BitVec.ofNat 64 (2 * k + 1) >>> (1 : Nat) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ofNat64_add1 (n : Nat) (_hlt : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem subFlags64_cs_lt (n : Nat) (hlt : n < 64) :
    Arm64.ConditionHolds .CS (AtomSep.subPState (BitVec.ofNat 64 n) 64#64) = false := by
  have hall : ∀ k : Fin 64, Arm64.ConditionHolds .CS (AtomSep.subPState (BitVec.ofNat 64 k.1) 64#64) = false := by
    decide
  exact hall ⟨n, hlt⟩

private theorem subFlags64_eq64_iff (n : Nat) (hle : n ≤ 64) :
    Arm64.ConditionHolds .EQ (AtomSep.subPState (BitVec.ofNat 64 n) 64#64) = decide (n = 64) := by
  have h1 : (BitVec.ofNat 64 n == 64#64) = decide (n = 64) := by
    by_cases h : n = 64
    · subst h; rfl
    · have hne : BitVec.ofNat 64 n ≠ 64#64 := by
        intro heq; have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega
      simp [h, hne]
  simpa using h1

private theorem subFlags64_ne64_iff (n : Nat) (hle : n ≤ 64) :
    Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 n) 64#64) = decide (n ≠ 64) := by
  have h1 : (BitVec.ofNat 64 n != 64#64) = decide (n ≠ 64) := by
    by_cases h : n = 64
    · subst h; rfl
    · have hne : BitVec.ofNat 64 n ≠ 64#64 := by
        intro heq; have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega
      simp [h, hne]
  simpa using h1

private theorem madd64_bp_eq (bp : BitVec 64) (j : Nat) (hj : j < 32) :
    bp + BitVec.ofNat 64 j * 960#64 = bp + BitVec.ofNat 64 (j * 960) := by
  have hall : ∀ k : Fin 32, BitVec.ofNat 64 k.1 * 960#64 = BitVec.ofNat 64 (k.1 * 960) := by decide
  rw [hall ⟨j, hj⟩]

private theorem bp_table_split {bpPtr : BitVec 64} {tabs : List (List AffineNiels51)}
    (hbp_bnd : bpPtr.toNat + 30720 ≤ 2 ^ 48)
    (htabs : BasepointRadix16Table32 tabs) {j : Nat} (hj : j < 32) :
    ptsTo bpPtr .discarded (basepointRadix16TableBytes tabs) =
      (ptsTo bpPtr .discarded ((tabs.take j).flatMap affineNielsTableBytes) ∗
       ptsTo (bpPtr + BitVec.ofNat 64 (j * 960)) .discarded (affineNielsTableBytes (tabs.getD j [])) ∗
       ptsTo (bpPtr + BitVec.ofNat 64 ((j + 1) * 960)) .discarded
         ((tabs.drop (j + 1)).flatMap affineNielsTableBytes)) := by
  unfold basepointRadix16TableBytes
  exact ptsTo_flatMap_split_at bpPtr .discarded tabs affineNielsTableBytes [] 960 j
    (fun t ht => by
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp ht
      have hk32 : k < 32 := by have := htabs.1; omega
      have htk := htabs.2 k hk32
      have hgetD : tabs.getD k [] = t := by simp [List.getD, List.getElem?_eq_getElem hk, hget]
      rw [← hgetD]; exact length_affineNielsTableBytes_of_table8 htk)
    (by have := htabs.1; omega)
    (by have := htabs.1; omega)

/-! ## 3. V2 Block & Loop Proofs -/

private theorem mulBase_b12_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ab : VDec.IR.AllocaId → BitVec 64) (sret bpPtr scalarPtr : BitVec 64)
    (dqScalar : Dfrac) (sBytes ds : List (BitVec 8))
    (tabs : List (List AffineNiels51)) (acc : Ed51Point) (Q : EdPoint)
    (hds_len : ds.length = 64) (hacc : Ed51Valid acc Q)
    (Qpost Qtail : List VDec.IR.Val → SepProp)
    (hQ : Qpost [] =
      ((sepExists fun out : Ed51Point =>
          ⌜Ed51Valid out Q⌝ ∗ ptsTo sret .full (ed51Bytes out)) ∗
        ptsTo scalarPtr dqScalar sBytes) ∗
      ptsToUninit (ab 0) 672 ∗ emp) :
    (ptsTo (ab 0) .full ds ∗
     ptsTo (ab 0 + 64#64) .full (ed51Bytes acc) ∗
     ptsToUninit (ab 0 + 224#64) 448 ∗
     ptsTo bpPtr .discarded (basepointRadix16TableBytes tabs) ∗
     ptsToUninit sret 160 ∗
     ptsTo scalarPtr dqScalar sBytes) ⊢
    VDec.V2.wpBlock onExit (mulBaseCfg pl) edwardsMulBaseIR ab Qpost 12
      [VDec.IR.Val.i64 sret] Qtail := by
  iStart as [hds [hacc64 [hscr [_hbp [hsret hsc]]]]]
  v2_enter_blk edwardsMulBase_ir_12
  iDestruct (uninit160_split_32x5 sret) with [hsret] as [hs0 [hs1 [hs2 [hs3 hs4]]]]
  iDestruct (Entails.of_eq (ed51Bytes_eq_q10_64 (ab 0) .full acc)) with [hacc64]
    as [ha0 [ha1 [ha2 [ha3 [ha4 [ha5 [ha6 [ha7 [ha8 ha9]]]]]]]]]
  v2_steps_flat
  iDestruct (Entails.of_eq (ed51Bytes_eq_q10_64 (ab 0) .full acc).symm)
    with [ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9] as hacc64
  iDestruct (Entails.of_eq (ed51Bytes_eq_q10 sret .full acc).symm)
    with [hs0_0 hs0_1 hs1_0 hs1_1 hs2_0 hs2_1 hs3_0 hs3_1 hs4_0 hs4_1] as hsret
  iMod (bupd_ptsTo_uninit (ab 0) ds 64 hds_len) with [hds] as hds_u
  iMod (bupd_ptsTo_uninit (ab 0 + 64#64) (ed51Bytes acc) 160 (EdwardsDefs.length_ed51Bytes acc))
    with [hacc64] as hacc_u
  iDestruct (uninit672_join_b12 (ab 0)) with [hds_u hacc_u hscr] as hu672
  wp_ret
  rw [hQ]
  iSplitL [hsret hsc]
  · iSplitL [hsret]
    · iExists acc
      iSplitL []; · iPureIntro; exact hacc
      iExact hsret
    · iExact hsc
  · iSplitL [hu672]; · iExact hu672
    unfold AtomSep.IPM.EnvsEntails; exact AtomSep.affine_elim _

-- Shared V2 digit-step tactic for blocks 5 (odd digits) and 11 (even digits).
set_option hygiene false in
local macro "mulBase_digit_step_v2" pl:ident "," ab:ident "," hab:ident "," bpPtr:ident "," hbp_bnd:ident ","
    tabs:ident "," htabs:ident "," ds:ident "," hds_len:ident "," j:ident "," hj:ident "," idx:term ","
    hd_bnd:term "," acc:ident "," hacc:ident "," accInt:term ","
    haff_sel:ident "," hadd_aff:ident "," hmul:ident : tactic => `(tactic| (
  have hds_bnd : ($ab 0).toNat + ($ds).length ≤ 2 ^ 64 := by
    have hl := $hds_len; rw [hl]; simpa using ab_slot_bnd $hab (off := 0) (sz := 64)
  have hds_split := ptsTo_bytes_split_at ($ab 0) .full $ds $idx (by omega) hds_bnd
  have htab_split := bp_table_split $hbp_bnd $htabs $hj
  iDestruct (uninit448_split_step ($ab 0)) with [hscr]
    as [hu224 [hu232 [hu272 [hu312 [hu352 [hu392 hu552]]]]]]
  iDestruct (Entails.of_eq hds_split) with [hds] as [hds_l [hds_i hds_r]]
  iDestruct (Entails.of_eq htab_split) with [hbp] as [hbp_l [hbp_j hbp_r]]
  v2_steps_flat
  have hd0_eq : d0 = $bpPtr + BitVec.ofNat 64 ($j * 960) := by
    rw [hd0]; exact madd64_bp_eq $bpPtr $j $hj
  rw [hd0_eq]
  iApply (wpOps_call_affineLookupSelect .discarded (ns := ($tabs).getD $j [])
    (P := edSmul (256 ^ $j) edBasepoint) (d := ($ds).getD $idx 0#8)
    (haddr := show (mulBaseCfg $pl).symAddr 3 = ($pl).atomAddr affSelAtom.id from BitVec.add_zero _)
    (mulBase_chk_affSel $pl) $haff_sel $hd_bnd
    (edOnCurve_edSmul (pow256_lt_256 $j $hj) edOnCurve_edBasepoint) (($htabs).2 $j $hj))
  iSplitL []; · iPureIntro; exact ⟨trunc8_zext32_zext8 _, ab_slot_bnd $hab (off := 552) (sz := 120), bp_slot_bnd $hbp_bnd $hj⟩
  iSplitL []; · iExact hctx
  iFrame [hu552 hbp_j]
  iIntros sel %hsel hselPts hbp_j
  v2_steps_flat
  iApply (wpOps_call_edAddAffineNiels .full .full (pt := $acc) (n := sel)
    (P := edZSmul $accInt edBasepoint)
    (Q := edSignedSmul (($ds).getD $idx 0#8).toInt (edSmul (256 ^ $j) edBasepoint))
    (haddr := show (mulBaseCfg $pl).symAddr 2 = ($pl).symAddr edAddAffineNielsSym from rfl)
    (mulBase_chk_addAff $pl) $hadd_aff $hacc hsel)
  iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd $hab (off := 392) (sz := 160), ab_slot_bnd $hab (off := 64) (sz := 160), ab_slot_bnd $hab (off := 552) (sz := 120)⟩
  iSplitL []; · iExact hctx
  iFrame [hu392 hacc64 hselPts]
  iIntros comp %hcomp_raw hcompPts hacc64 hselPts
  have hcomp : Completed51Valid comp (edZSmul ($accInt + (($ds).getD $idx 0#8).toInt * (256 ^ $j : Int)) edBasepoint) := by
    rwa [digit_step_eq (($ds).getD $idx 0#8) $j $accInt $hd_bnd $hj] at hcomp_raw
  iDestruct (Entails.of_eq (ptsTo_completed51_fields_392 ($ab 0) .full comp)) with [hcompPts]
    as [hcX [hcY [hcZ hcT]]]
  v2_steps_flat
  iApply (wpOps_call_fe51Mul .full .full (a := comp.X) (b := comp.T)
    (haddr := show (mulBaseCfg $pl).symAddr 1 = ($pl).symAddr fe51MulSym from rfl)
    (mulBase_chk_mul $pl) $hmul hcomp.1.1 hcomp.1.2.2.2)
  iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd $hab (off := 232) (sz := 40), ab_slot_bnd $hab (off := 392) (sz := 40), ab_slot_bnd $hab (off := 512) (sz := 40)⟩
  iSplitL []; · iExact hctx
  iFrame [hu232 hcX hcT]
  iIntros nx %hnx hnxPts hcX hcT
  v2_steps_flat
  iApply (wpOps_call_fe51Mul .full .full (a := comp.Y) (b := comp.Z)
    (haddr := show (mulBaseCfg $pl).symAddr 1 = ($pl).symAddr fe51MulSym from rfl)
    (mulBase_chk_mul $pl) $hmul hcomp.1.2.1 hcomp.1.2.2.1)
  iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd $hab (off := 272) (sz := 40), ab_slot_bnd $hab (off := 432) (sz := 40), ab_slot_bnd $hab (off := 472) (sz := 40)⟩
  iSplitL []; · iExact hctx
  iFrame [hu272 hcY hcZ]
  iIntros ny %hny hnyPts hcY hcZ
  v2_steps_flat
  iApply (wpOps_call_fe51Mul .full .full (a := comp.Z) (b := comp.T)
    (haddr := show (mulBaseCfg $pl).symAddr 1 = ($pl).symAddr fe51MulSym from rfl)
    (mulBase_chk_mul $pl) $hmul hcomp.1.2.2.1 hcomp.1.2.2.2)
  iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd $hab (off := 312) (sz := 40), ab_slot_bnd $hab (off := 472) (sz := 40), ab_slot_bnd $hab (off := 512) (sz := 40)⟩
  iSplitL []; · iExact hctx
  iFrame [hu312 hcZ hcT]
  iIntros nz %hnz hnzPts hcZ hcT
  v2_steps_flat
  iApply (wpOps_call_fe51Mul .full .full (a := comp.X) (b := comp.Y)
    (haddr := show (mulBaseCfg $pl).symAddr 1 = ($pl).symAddr fe51MulSym from rfl)
    (mulBase_chk_mul $pl) $hmul hcomp.1.1 hcomp.1.2.1)
  iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd $hab (off := 352) (sz := 40), ab_slot_bnd $hab (off := 392) (sz := 40), ab_slot_bnd $hab (off := 432) (sz := 40)⟩
  iSplitL []; · iExact hctx
  iFrame [hu352 hcX hcY]
  iIntros nt %hnt hntPts hcX hcY
  let nextAcc : Ed51Point := ⟨nx, ny, nz, nt⟩
  have hnextAcc : Ed51Valid nextAcc (edZSmul ($accInt + (($ds).getD $idx 0#8).toInt * (256 ^ $j : Int)) edBasepoint) :=
    completed51_as_ed51_valid hcomp hnx.1 hnx.2 hny.1 hny.2 hnz.1 hnz.2 hnt.1 hnt.2
  iDestruct (Entails.of_eq (ptsTo_ed51_fields_232 ($ab 0) .full nextAcc).symm)
    with [hnxPts hnyPts hnzPts hntPts] as h232Ed
  iDestruct (Entails.of_eq (ptsTo_completed51_fields_392 ($ab 0) .full comp).symm)
    with [hcX hcY hcZ hcT] as hcompPts
  iDestruct (Entails.of_eq (ed51Bytes_eq_q10_232 ($ab 0) .full nextAcc)) with [h232Ed]
    as [hn0 [hn1 [hn2 [hn3 [hn4 [hn5 [hn6 [hn7 [hn8 hn9]]]]]]]]]
  iDestruct (Entails.of_eq (ed51Bytes_eq_q10_64 ($ab 0) .full $acc)) with [hacc64]
    as [ha0 [ha1 [ha2 [ha3 [ha4 [ha5 [ha6 [ha7 [ha8 ha9]]]]]]]]]
  v2_steps_flat
  iDestruct (Entails.of_eq (ed51Bytes_eq_q10_64 ($ab 0) .full nextAcc).symm)
    with [ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9] as hacc64
  iDestruct (Entails.of_eq (ed51Bytes_eq_q10_232 ($ab 0) .full nextAcc).symm)
    with [hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9] as h232Ed
  iDestruct (Entails.of_eq hds_split.symm) with [hds_l hds_i hds_r] as hds
  iDestruct (Entails.of_eq htab_split.symm) with [hbp_l hbp_j hbp_r] as hbp
  iMod (bupd_ptsTo_uninit ($ab 0 + 232#64) (ed51Bytes nextAcc) 160 (EdwardsDefs.length_ed51Bytes nextAcc))
    with [h232Ed] as hu232_160
  iMod (bupd_ptsTo_uninit ($ab 0 + 392#64) (completed51Bytes comp) 160 (by simp [completed51Bytes]))
    with [hcompPts] as hu392_160
  iMod (bupd_ptsTo_uninit ($ab 0 + 552#64) (affineNiels51Bytes sel) 120 (EdwardsDefs.length_affineNiels51Bytes sel))
    with [hselPts] as hu552_120
  iDestruct (uninit448_join_step ($ab 0)) with [hu224 hu232_160 hu392_160 hu552_120] as hscr
))

private theorem mulBase_even_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ab : VDec.IR.AllocaId → BitVec 64) (sret bpPtr scalarPtr : BitVec 64)
    (dqScalar : Dfrac) (sBytes ds : List (BitVec 8))
    (tabs : List (List AffineNiels51))
    (hab : (ab 0).toNat + 672 ≤ Arm64.USER_VA_LIMIT)
    (hbp_bnd : bpPtr.toNat + 30720 ≤ 2 ^ 48)
    (htabs : BasepointRadix16Table32 tabs)
    (hds_len : ds.length = 64)
    (hds_bnds : ∀ k < 64, -8 ≤ (ds.getD k 0#8).toInt ∧ (ds.getD k 0#8).toInt ≤ 8)
    (haff_sel : ∀ dst tPtr dTab ns P d,
      AbiCallOk onExit (pl.atomAddr affSelAtom.id) ctx (affineLookupSelectSpec dst tPtr dTab ns P d))
    (hadd_aff : ∀ dst sPtr oPtr dS dO p n P Q,
      AbiCallOk onExit (pl.symAddr edAddAffineNielsSym) ctx (edAddAffineNielsSpec dst sPtr oPtr dS dO p n P Q))
    (hmul : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (Qpost Qtail : List VDec.IR.Val → SepProp) :
    ∀ (rem j : Nat) (acc : Ed51Point),
      j + rem = 32 → 0 < rem →
      Ed51Valid acc (edZSmul (16 * oddRadix16Sum ds 32 + evenRadix16Sum ds j) edBasepoint) →
      (Qpost [] =
        ((sepExists fun out : Ed51Point =>
            ⌜Ed51Valid out (edZSmul (radix16Eval ds) edBasepoint)⌝ ∗ ptsTo sret .full (ed51Bytes out)) ∗
          ptsTo scalarPtr dqScalar sBytes) ∗
        ptsToUninit (ab 0) 672 ∗ emp) →
      (ctx ∗
       ptsTo (ab 0) .full ds ∗
       ptsTo (ab 0 + 64#64) .full (ed51Bytes acc) ∗
       ptsToUninit (ab 0 + 224#64) 448 ∗
       ptsTo bpPtr .discarded (basepointRadix16TableBytes tabs) ∗
       ptsToUninit sret 160 ∗
       ptsTo scalarPtr dqScalar sBytes) ⊢
      VDec.V2.wpBlock onExit (mulBaseCfg pl) edwardsMulBaseIR ab Qpost 9
        [VDec.IR.Val.i64 (BitVec.ofNat 64 (2 * j)), VDec.IR.Val.i64 sret,
         VDec.IR.Val.i64 960#64, VDec.IR.Val.i64 bpPtr] Qtail := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hpos; omega
  | succ rem' ih =>
    intro j acc hjrem hpos hacc hQ
    have hj : j < 32 := by omega
    iStart as [#hctx [hds [hacc64 [hscr [hbp [hsret hsc]]]]]]
    v2_enter_blk edwardsMulBase_ir_9
    refine wpOps_condBr_false (by
      dsimp only [VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.Val.as64,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      exact ofNat64_getLsbD0_even j) ?_
    dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    v2_enter_blk edwardsMulBase_ir_10
    v2_steps_flat
    refine wpOps_condBr_false (by
      dsimp only [VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.Val.asFlags,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      exact subFlags64_cs_lt (2 * j) (by omega)) ?_
    dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    subst d0; rw [ofNat64_lsr1_even j hj]
    v2_enter_blk edwardsMulBase_ir_11
    mulBase_digit_step_v2 pl, ab, hab, bpPtr, hbp_bnd, tabs, htabs, ds, hds_len, j, hj, (2 * j),
      (hds_bnds (2 * j) (by omega)), acc, hacc, (16 * oddRadix16Sum ds 32 + evenRadix16Sum ds j),
      haff_sel, hadd_aff, hmul
    have hnextAcc' : Ed51Valid nextAcc (edZSmul (16 * oddRadix16Sum ds 32 + evenRadix16Sum ds (j + 1)) edBasepoint) := by
      have heq : 16 * oddRadix16Sum ds 32 + evenRadix16Sum ds j + (ds.getD (2 * j) 0#8).toInt * (256 ^ j : Int) =
          16 * oddRadix16Sum ds 32 + evenRadix16Sum ds (j + 1) := by
        simp only [evenRadix16Sum]; omega
      rwa [heq] at hnextAcc
    refine wpOps_condBr_true (by
      dsimp only [VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.Val.asFlags,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      rw [ofNat64_add1 (2 * j) (by omega), subFlags64_ne64_iff (2 * j + 1) (by omega),
          decide_eq_true (by omega : 2 * j + 1 ≠ 64)]) ?_
    dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    rw [ofNat64_add1 (2 * j) (by omega)]
    v2_enter_blk edwardsMulBase_ir_9
    refine wpOps_condBr_true (by
      dsimp only [VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.Val.as64,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      exact ofNat64_getLsbD0_odd j) ?_
    dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    v2_enter_blk edwardsMulBase_ir_8
    v2_steps_flat
    cases rem' with
    | zero =>
      have hj31 : j = 31 := by omega
      subst hj31
      refine wpOps_condBr_true (by
        dsimp only [VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.Val.asFlags,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
        rw [ofNat64_add1 (2 * 31 + 1) (by decide), subFlags64_eq64_iff 64 (by decide)]
        rfl) ?_
      dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      have hfin : Ed51Valid nextAcc (edZSmul (radix16Eval ds) edBasepoint) := by
        rwa [radix16Eval_odd_even_split ds hds_len] at hnextAcc'
      iApply (mulBase_b12_ok ab sret bpPtr scalarPtr dqScalar sBytes ds tabs nextAcc
        (edZSmul (radix16Eval ds) edBasepoint) hds_len hfin Qpost Qtail hQ)
      iFrame
    | succ rem'' =>
      refine wpOps_condBr_false (by
        dsimp only [VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.Val.asFlags,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
        rw [ofNat64_add1 (2 * j + 1) (by omega), subFlags64_eq64_iff (2 * j + 2) (by omega),
            decide_eq_false (by omega : ¬(2 * j + 2 = 64))]) ?_
      dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      rw [ofNat64_add1 (2 * j + 1) (by omega),
          show BitVec.ofNat 64 (2 * j + 2) = BitVec.ofNat 64 (2 * (j + 1)) from rfl]
      iApply (ih (j + 1) nextAcc (by omega) (by omega) hnextAcc' hQ)
      iSplitL []; · iExact hctx
      iFrame

private theorem mulBase_b6_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ab : VDec.IR.AllocaId → BitVec 64) (sret bpPtr scalarPtr : BitVec 64)
    (dqScalar : Dfrac) (sBytes ds : List (BitVec 8))
    (tabs : List (List AffineNiels51)) (acc : Ed51Point)
    (hab : (ab 0).toNat + 672 ≤ Arm64.USER_VA_LIMIT)
    (hbp_bnd : bpPtr.toNat + 30720 ≤ 2 ^ 48)
    (htabs : BasepointRadix16Table32 tabs)
    (hds_len : ds.length = 64)
    (hds_bnds : ∀ k < 64, -8 ≤ (ds.getD k 0#8).toInt ∧ (ds.getD k 0#8).toInt ≤ 8)
    (hacc : Ed51Valid acc (edZSmul (oddRadix16Sum ds 32) edBasepoint))
    (hpow2 : ∀ dst src dIn p Q k,
      AbiCallOk onExit (pl.symAddr edwardsMulByPow2Sym) ctx (edwardsMulByPow2Spec dst src dIn p Q k))
    (haff_sel : ∀ dst tPtr dTab ns P d,
      AbiCallOk onExit (pl.atomAddr affSelAtom.id) ctx (affineLookupSelectSpec dst tPtr dTab ns P d))
    (hadd_aff : ∀ dst sPtr oPtr dS dO p n P Q,
      AbiCallOk onExit (pl.symAddr edAddAffineNielsSym) ctx (edAddAffineNielsSpec dst sPtr oPtr dS dO p n P Q))
    (hmul : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (Qpost Qtail : List VDec.IR.Val → SepProp)
    (hQ : Qpost [] =
      ((sepExists fun out : Ed51Point =>
          ⌜Ed51Valid out (edZSmul (radix16Eval ds) edBasepoint)⌝ ∗ ptsTo sret .full (ed51Bytes out)) ∗
        ptsTo scalarPtr dqScalar sBytes) ∗
      ptsToUninit (ab 0) 672 ∗ emp) :
    (ctx ∗
     ptsTo (ab 0) .full ds ∗
     ptsTo (ab 0 + 64#64) .full (ed51Bytes acc) ∗
     ptsToUninit (ab 0 + 224#64) 448 ∗
     ptsTo bpPtr .discarded (basepointRadix16TableBytes tabs) ∗
     ptsToUninit sret 160 ∗
     ptsTo scalarPtr dqScalar sBytes) ⊢
    VDec.V2.wpBlock onExit (mulBaseCfg pl) edwardsMulBaseIR ab Qpost 6
      [VDec.IR.Val.i64 sret, VDec.IR.Val.i64 bpPtr] Qtail := by
  iStart as [#hctx [hds [hacc64 [hscr [hbp [hsret hsc]]]]]]
  v2_enter_blk edwardsMulBase_ir_6
  iDestruct (uninit448_split_b6 (ab 0)) with [hscr] as [hu224 [hu392 hu552]]
  v2_steps_flat
  iApply (wpOps_call_edwardsMulByPow2 .full (pt := acc) (P := edZSmul (oddRadix16Sum ds 32) edBasepoint) 4
    (haddr := show (mulBaseCfg pl).symAddr 0 = pl.symAddr edwardsMulByPow2Sym from rfl)
    (mulBase_chk_pow2 pl) hpow2 hacc)
  iSplitL []; · iPureIntro; exact ⟨rfl, ab_slot_bnd hab (off := 392) (sz := 160), ab_slot_bnd hab (off := 64) (sz := 160)⟩
  iSplitL []; · iExact hctx
  iFrame [hu392 hacc64]
  iIntros powPt %hpow_raw hpowPts hacc64
  have hpow : Ed51Valid powPt (edZSmul (16 * oddRadix16Sum ds 32 + evenRadix16Sum ds 0) edBasepoint) := by
    have heq : iterEdDouble 4 (edZSmul (oddRadix16Sum ds 32) edBasepoint) =
        edZSmul (16 * oddRadix16Sum ds 32 + evenRadix16Sum ds 0) edBasepoint := by
      rw [iterEdDouble_edZSmul 4 _ edOnCurve_edBasepoint]; simp [evenRadix16Sum]
    rwa [heq] at hpow_raw
  iDestruct (Entails.of_eq (ed51Bytes_eq_q10_392 (ab 0) .full powPt)) with [hpowPts]
    as [hp0 [hp1 [hp2 [hp3 [hp4 [hp5 [hp6 [hp7 [hp8 hp9]]]]]]]]]
  iDestruct (Entails.of_eq (ed51Bytes_eq_q10_64 (ab 0) .full acc)) with [hacc64]
    as [ha0 [ha1 [ha2 [ha3 [ha4 [ha5 [ha6 [ha7 [ha8 ha9]]]]]]]]]
  v2_steps_flat
  refine wpOps_condBr_true (by
    dsimp only [VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.Val.asFlags,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    decide) ?_
  dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  iDestruct (Entails.of_eq (ed51Bytes_eq_q10_64 (ab 0) .full powPt).symm)
    with [ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9] as hacc64
  iDestruct (Entails.of_eq (ed51Bytes_eq_q10_392 (ab 0) .full powPt).symm)
    with [hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hp9] as hpowPts
  iMod (bupd_ptsTo_uninit (ab 0 + 392#64) (ed51Bytes powPt) 160 (EdwardsDefs.length_ed51Bytes powPt))
    with [hpowPts] as hu392
  iDestruct (uninit448_join_b6 (ab 0)) with [hu224 hu392 hu552] as hscr
  iApply (mulBase_even_loop_ok ab sret bpPtr scalarPtr dqScalar sBytes ds tabs
    hab hbp_bnd htabs hds_len hds_bnds haff_sel hadd_aff hmul Qpost Qtail
    32 0 powPt rfl (by decide) hpow hQ)
  iSplitL []; · iExact hctx
  iFrame

private theorem mulBase_odd_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ab : VDec.IR.AllocaId → BitVec 64) (sret bpPtr scalarPtr : BitVec 64)
    (dqScalar : Dfrac) (sBytes ds : List (BitVec 8))
    (tabs : List (List AffineNiels51))
    (hab : (ab 0).toNat + 672 ≤ Arm64.USER_VA_LIMIT)
    (hbp_bnd : bpPtr.toNat + 30720 ≤ 2 ^ 48)
    (htabs : BasepointRadix16Table32 tabs)
    (hds_len : ds.length = 64)
    (hds_bnds : ∀ k < 64, -8 ≤ (ds.getD k 0#8).toInt ∧ (ds.getD k 0#8).toInt ≤ 8)
    (hpow2 : ∀ dst src dIn p Q k,
      AbiCallOk onExit (pl.symAddr edwardsMulByPow2Sym) ctx (edwardsMulByPow2Spec dst src dIn p Q k))
    (haff_sel : ∀ dst tPtr dTab ns P d,
      AbiCallOk onExit (pl.atomAddr affSelAtom.id) ctx (affineLookupSelectSpec dst tPtr dTab ns P d))
    (hadd_aff : ∀ dst sPtr oPtr dS dO p n P Q,
      AbiCallOk onExit (pl.symAddr edAddAffineNielsSym) ctx (edAddAffineNielsSpec dst sPtr oPtr dS dO p n P Q))
    (hmul : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (Qpost Qtail : List VDec.IR.Val → SepProp) :
    ∀ (rem j : Nat) (acc : Ed51Point),
      j + rem = 32 → 0 < rem →
      Ed51Valid acc (edZSmul (oddRadix16Sum ds j) edBasepoint) →
      (Qpost [] =
        ((sepExists fun out : Ed51Point =>
            ⌜Ed51Valid out (edZSmul (radix16Eval ds) edBasepoint)⌝ ∗ ptsTo sret .full (ed51Bytes out)) ∗
          ptsTo scalarPtr dqScalar sBytes) ∗
        ptsToUninit (ab 0) 672 ∗ emp) →
      (ctx ∗
       ptsTo (ab 0) .full ds ∗
       ptsTo (ab 0 + 64#64) .full (ed51Bytes acc) ∗
       ptsToUninit (ab 0 + 224#64) 448 ∗
       ptsTo bpPtr .discarded (basepointRadix16TableBytes tabs) ∗
       ptsToUninit sret 160 ∗
       ptsTo scalarPtr dqScalar sBytes) ⊢
      VDec.V2.wpBlock onExit (mulBaseCfg pl) edwardsMulBaseIR ab Qpost 3
        [VDec.IR.Val.i64 (BitVec.ofNat 64 (2 * j)), VDec.IR.Val.i64 960#64,
         VDec.IR.Val.i64 bpPtr, VDec.IR.Val.i64 sret] Qtail := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hpos; omega
  | succ rem' ih =>
    intro j acc hjrem hpos hacc hQ
    have hj : j < 32 := by omega
    iStart as [#hctx [hds [hacc64 [hscr [hbp [hsret hsc]]]]]]
    v2_enter_blk edwardsMulBase_ir_3
    refine wpOps_condBr_true (by
      dsimp only [VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.Val.as64,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      have h0 : (BitVec.ofNat 64 (2 * j))[0] = false := ofNat64_getLsbD0_even j
      simp [h0]) ?_
    dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    v2_enter_blk edwardsMulBase_ir_2
    v2_steps_flat
    refine wpOps_condBr_false (by
      dsimp only [VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.Val.asFlags,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      rw [ofNat64_add1 (2 * j) (by omega), subFlags64_eq64_iff (2 * j + 1) (by omega),
          decide_eq_false (by omega : ¬(2 * j + 1 = 64))]) ?_
    dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    rw [ofNat64_add1 (2 * j) (by omega)]
    v2_enter_blk edwardsMulBase_ir_3
    refine wpOps_condBr_false (by
      dsimp only [VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.Val.as64,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      have h0 : (BitVec.ofNat 64 (2 * j + 1))[0] = true := ofNat64_getLsbD0_odd j
      simp [h0]) ?_
    dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    v2_enter_blk edwardsMulBase_ir_4
    v2_steps_flat
    refine wpOps_condBr_false (by
      dsimp only [VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.Val.asFlags,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      exact subFlags64_cs_lt (2 * j + 1) (by omega)) ?_
    dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    subst d0; rw [ofNat64_lsr1_odd j hj]
    v2_enter_blk edwardsMulBase_ir_5
    mulBase_digit_step_v2 pl, ab, hab, bpPtr, hbp_bnd, tabs, htabs, ds, hds_len, j, hj, (2 * j + 1),
      (hds_bnds (2 * j + 1) (by omega)), acc, hacc, (oddRadix16Sum ds j),
      haff_sel, hadd_aff, hmul
    have hnextAcc' : Ed51Valid nextAcc (edZSmul (oddRadix16Sum ds (j + 1)) edBasepoint) := by
      simpa [oddRadix16Sum] using hnextAcc
    cases rem' with
    | zero =>
      have hj31 : j = 31 := by omega
      subst hj31
      refine wpOps_condBr_false (by
        dsimp only [VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.Val.asFlags,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
        rw [ofNat64_add1 (2 * 31 + 1) (by decide), subFlags64_ne64_iff 64 (by decide)]
        rfl) ?_
      dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      iApply (mulBase_b6_ok ab sret bpPtr scalarPtr dqScalar sBytes ds tabs nextAcc
        hab hbp_bnd htabs hds_len hds_bnds hnextAcc' hpow2 haff_sel hadd_aff hmul Qpost Qtail hQ)
      iSplitL []; · iExact hctx
      iFrame
    | succ rem'' =>
      refine wpOps_condBr_true (by
        dsimp only [VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.Val.asFlags,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
        rw [ofNat64_add1 (2 * j + 1) (by omega), subFlags64_ne64_iff (2 * j + 2) (by omega),
            decide_eq_true (by omega : 2 * j + 2 ≠ 64)]) ?_
      dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      rw [ofNat64_add1 (2 * j + 1) (by omega),
          show BitVec.ofNat 64 (2 * j + 2) = BitVec.ofNat 64 (2 * (j + 1)) from rfl]
      iApply (ih (j + 1) nextAcc (by omega) (by omega) hnextAcc' hQ)
      iSplitL []; · iExact hctx
      iFrame

/-! ## 4. Main Exported Contract -/

/-- `AbiCallOk` contract for `EdwardsBasepointTable::mul_base`. -/
theorem edwards_basepoint_table_mul_base_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr scalarPtr : BitVec 64) (dqScalar : Dfrac) (sBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom pl)
    (hcode_radix16 : ctx ⊢ CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom pl)
    (hcode_pow2 : ctx ⊢ CodeAtomLoaded rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom pl)
    (hro_bp : ctx ⊢ RODataAtomLoaded rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom pl)
    (hro_one : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl)
    (hBpTab : ∃ tabs,
      basepointRadix16TableBytes tabs =
        rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.bytes ∧
      BasepointRadix16Table32 tabs)
    (hven : ∀ off ∈ mulBaseCallOffsets,
      pl.veneerAt rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id off = none := by
      decide)
    (hven_pow2 : ∀ off ∈ mulByPow2CallOffsets,
      pl.veneerAt rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id off = none := by
      decide)
    (hsym_pow2 :
      pl.symAddr edwardsMulByPow2Sym =
        pl.atomAddr rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id := by
      decide)
    (haff_sel : ∀ dst tPtr dTab ns P d,
      AbiCallOk onExit
        (pl.atomAddr rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom.id)
        ctx (affineLookupSelectSpec dst tPtr dTab ns P d))
    (hadd_aff : ∀ dst sPtr oPtr dS dO p n P Q,
      AbiCallOk onExit (pl.symAddr edAddAffineNielsSym) ctx (edAddAffineNielsSpec dst sPtr oPtr dS dO p n P Q))
    (hdouble : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec dst src dIn p Q))
    (hmul : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id)
      ctx
      (edwardsBasepointTableMulBaseSpec
        (pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id)
        outPtr scalarPtr dqScalar sBytes) := by
  obtain ⟨tabs, htabs_bytes, htabs⟩ := hBpTab
  have hpow2_ok : ∀ dst src dIn p Q k,
      AbiCallOk onExit (pl.symAddr edwardsMulByPow2Sym) ctx (edwardsMulByPow2Spec dst src dIn p Q k) := by
    intro dst src dIn p Q k; rw [hsym_pow2]
    exact edwards_mul_by_pow_2_atom_ok dst src dIn p Q k hcode_pow2 hven_pow2 hdouble hmul
  have hradix_ok : ∀ dst src dq x,
      AbiCallOk onExit (pl.atomAddr radix16Atom.id) ctx (scalarAsRadix16Spec dst src dq x) :=
    fun dst src dq x => AbiCallOk.mono_ctx hcode_radix16 (scalar_as_radix_16_atom_ok onExit pl dst src dq x)
  let cfg := mulBaseCfg pl
  let callees := VDec.V2.v2CalleeEnv onExit cfg
  let hints' : VDec.Lift.FnHints :=
    { edwardsMulBaseHints with layout := { edwardsMulBaseHints.layout with maxCalleeStack := 928 } }
  let spec0 := edwardsBasepointTableMulBaseSpec (pl.atomAddr bpTableAtom.id) outPtr scalarPtr dqScalar sBytes
  let irSpec : BitVec 64 → VDec.IR.IRCallSpec := fun _ =>
    { pre := fun args =>
        match args with
        | [.i64 sret, .i64 a0, .i64 a1] =>
          ctx ∗
          ⌜sret = outPtr ∧ a0 = pl.atomAddr bpTableAtom.id ∧ a1 = scalarPtr ∧
            sBytes.length = 32 ∧ leBytesToNat sBytes < 2 ^ 255 ∧
            outPtr.toNat + 160 ≤ 2 ^ 64 ∧ scalarPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
          ptsToUninit outPtr 160 ∗ ptsTo scalarPtr dqScalar sBytes
        | _ => ⌜False⌝
      post := fun _ rv =>
        if cfg.validRets rv then
          (sepExists fun out : Ed51Point =>
            ⌜Ed51Valid out (edSmul (leBytesToNat sBytes) edBasepoint)⌝ ∗
            ptsTo outPtr .full (ed51Bytes out)) ∗
          ptsTo scalarPtr dqScalar sBytes
        else sepExists fun R : SepProp => R }
  let bridgeAbi : AbiSpec :=
    { stackNeed := 1696
      pre := fun rb => ctx ∗ spec0.pre rb
      post := spec0.post }
  have hdec' : VDec.Lift.checkFnDecompiledGotAt mulBaseAtom edwardsMulBaseMachCFG hints' edwardsMulBaseIR .sysv = true :=
    VDec.V2.checkFnDecompiledGotAt_of_checkFnDecompiled
      (VDec.Lift.checkFnDecompiled_withMaxCalleeStack 928 edwardsMulBase_decompiled) rfl
  have hcalleesOn := v2CalleeEnv_calleeAbiEnvOn_mulBase (onExit := onExit) (pl := pl) (ctx := ctx) hven
  have hcallees : ∀ sp0 : BitVec 64,
      VDec.Lift.CalleeAbiEnvTailSpOn onExit mulBaseAtom pl ctx 928
        (hints'.layout.frameSize + 928)
        (sp0 - BitVec.ofNat 64 hints'.layout.frameSize) sp0
        edwardsMulBaseMachCFG.symSigs callees (· ∈ edwardsMulBaseMachCFG.liveCallOffsets)
        edwardsMulBaseMachCFG.sretSyms .sysv edwardsMulBaseMachCFG.symSimdSigs :=
    fun sp0 => (hcalleesOn.toTail (by decide)).toSp _ sp0
  let entryBin : VDec.Lift.FnBlockInHint :=
    { spOff := 0
      symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20),
        (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22),
        (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24),
        (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26),
        (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28),
        (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)]
      ssaLocs := [(.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64)]
      hasFlags := false }
  have hbridge : VDec.Lift.FnAbiBridgeSp hints' entryBin irSpec bridgeAbi .sysv := by
    refine { stackEq := rfl, pre_ok := ?_, post_ok := ?_ }
    · intro rb0
      let args : List VDec.IR.Val := [.i64 rb0.x8, .i64 rb0.x0, .i64 rb0.x1]
      refine Entails.trans ?_
        (sepExists_intro (fun a => ⌜VDec.Lift.valsMatchEntryLocs rb0 entryBin.ssaLocs a⌝ ∗
          (irSpec rb0.sp).pre a) args)
      refine pure_sepConj_intro_left ?_ ?_
      · exact ⟨rfl, rfl, rfl, trivial⟩
      · exact Entails.rfl
    · intro rb0 rb' args retVals _ _ hret
      cases retVals with
      | nil => exact Entails.rfl
      | cons _ _ => exact False.elim hret
  have hinv : ∀ (sp0 : BitVec 64), hints'.layout.checkValid = true →
      hints'.layout.frameSize + hints'.layout.maxCalleeStack ≤ sp0.toNat →
      sp0.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints'.layout.allocaSizes[i]? = some sz →
        (VDec.Lift.allocaBaseOf hints'.layout sp0 i).toNat + sz ≤ Arm64.USER_VA_LIMIT) →
      VDec.IR.AllocaBaseBoundsOk edwardsMulBaseIR.allocas (VDec.Lift.allocaBaseOf hints'.layout sp0) := by
    intro sp0 hvalid hcap _ hva i sz hi
    have hnn0 : hints'.layout.allAllocasNonNull = true := by decide
    exact ⟨(VDec.Lift.allocaBaseOf_nonNull hvalid hnn0 hcap hi).2, hva i sz hi⟩
  have hbp_len : bpTableAtom.bytes.length = bpTableAtom.size := by
    rw [← htabs_bytes]; unfold basepointRadix16TableBytes
    rw [EdwardsMulMath.length_flatMap_const _ _ 960 (fun t ht => by
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp ht
      have hk32 : k < 32 := by have := htabs.1; omega
      have hgetD : tabs.getD k [] = t := by simp [List.getD, List.getElem?_eq_getElem hk, hget]
      rw [← hgetD]; exact length_affineNielsTableBytes_of_table8 (htabs.2 k hk32)), htabs.1]
    rfl
  have hirOk : ∀ sp0 : BitVec 64,
      VDec.IR.IRFnOkWith (VDec.IR.AllocaBaseBoundsOk edwardsMulBaseIR.allocas)
        edwardsMulBaseIR callees (irSpec sp0) := by
    intro sp0 ab args hab
    have hwp : ((irSpec sp0).pre args ∗ VDec.IR.allocasUninit ab edwardsMulBaseIR.allocas 0) ⊢
        VDec.V2.wpBlock onExit cfg edwardsMulBaseIR ab
          (fun rv => (irSpec sp0).post args rv ∗ VDec.IR.allocasUninit ab edwardsMulBaseIR.allocas 0)
          edwardsMulBaseIR.entry args
          (fun rv => (irSpec sp0).post args rv) := by
      dsimp only [irSpec]
      split
      · rename_i sret a0 a1
        dsimp only [VDec.IR.allocasUninit, edwardsMulBaseIR]
        have hab672 : (ab 0).toNat + 672 ≤ Arm64.USER_VA_LIMIT := (hab 0 672 rfl).2
        iStart as [[#hctx [%hp [hsret hsc]]] [hu672 _hemp]]
        rcases hp with ⟨rfl, rfl, rfl, hs_len, hs_lt, _hout_bnd, hscalar_bnd⟩
        iDestruct (Entails.trans hro_bp (roDataAtomLoaded_ptsTo_bounds (atom := bpTableAtom) (pl := pl) rfl hbp_len))
          with [#hctx] as [%hbp_p hbp]
        rcases hbp_p with ⟨_hbp_al, hbp_bnd⟩
        iDestruct (Entails.trans hro_one (roDataAtomLoaded_ptsTo_bounds
          (atom := lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom) (pl := pl) rfl (by decide)))
          with [#hctx] as [%_hro_p hro]
        have hro_addr : pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id =
            VDec.V2.arm64V2Arch.symAddr cfg 5 + BitVec.ofInt 64 0 := by
          change pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id =
            (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id + 0#64) + BitVec.ofInt 64 0
          rw [BitVec.add_zero, show (BitVec.ofInt 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
        have hbp_eq : ptsTo (pl.atomAddr bpTableAtom.id) .discarded bpTableAtom.bytes =
            ptsTo (pl.atomAddr bpTableAtom.id) .discarded (basepointRadix16TableBytes tabs) := by
          rw [← htabs_bytes]
        have hro_eq : ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id) .discarded
              lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.bytes =
            ptsTo (VDec.V2.arm64V2Arch.symAddr cfg 5 + BitVec.ofInt 64 0) .discarded (fe51Bytes fe51One) := by
          rw [lanon_0Atom_bytes_eq, hro_addr]
        iDestruct (Entails.of_eq hbp_eq) with [hbp] as hbp
        iDestruct (Entails.of_eq hro_eq) with [hro] as hro
        iDestruct (CurveV2Defs.fe51Bytes_split_q _ .discarded fe51One) with [hro]
          as [hro0 [hro1 _hro2]]
        iDestruct (uninit672_split_b0 (ab 0)) with [hu672]
          as [hu0 [[hu64 [hu96 [hu104 [hu120 hu136]]]] [[hu144 [hu176 [hu184 [hu200 hu216]]]] hscr]]]
        v2_enter_blk edwardsMulBase_ir_0
        v2_steps_flat
        iApply (wpOps_call_scalarAsRadix16 dqScalar (bs := sBytes)
          (haddr := show cfg.symAddr 4 = pl.atomAddr radix16Atom.id from BitVec.add_zero _)
          (mulBase_chk_radix16 pl) hradix_ok hs_len)
        iSplitL []; · iPureIntro; exact ⟨by simpa using ab_slot_bnd hab672 (off := 0) (sz := 64), hscalar_bnd⟩
        iSplitL []; · iExact hctx
        iFrame [hu0 hsc]
        iIntros hds hsc
        v2_steps_flat
        refine wpOps_condBr_true (by
          dsimp only [VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.Val.asFlags,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
          decide) ?_
        dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.map, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
        iDestruct (fe51EdZero_eq_b0_stores (ab 0))
          with [hu64_0 hu64_1 hu96 hu104 hu120 hu136 hu144_0 hu144_1 hu176 hu184 hu200 hu216] as hacc64
        have hb31 := byte31_lt_128_of_leBytesToNat_lt_two_pow_255 hs_len hs_lt
        obtain ⟨hds_len, hds_bnds, hds_eval⟩ := scalarAsRadix16_props hs_len hb31
        let ds := scalarAsRadix16 sBytes
        have hsmul_eq : edZSmul (radix16Eval ds) edBasepoint = edSmul (leBytesToNat sBytes) edBasepoint := by
          rw [hds_eval, edZSmul_eq_edSmul (by omega) edOnCurve_edBasepoint]
        have hQ :
            ((if cfg.validRets [] = true then
                (sepExists fun out : Ed51Point =>
                    ⌜Ed51Valid out (edSmul (leBytesToNat sBytes) edBasepoint)⌝ ∗
                    ptsTo sret .full (ed51Bytes out)) ∗
                  ptsTo a1 dqScalar sBytes
              else sepExists fun R : SepProp => R) ∗
              VDec.IR.allocasUninit ab edwardsMulBaseIR.allocas 0) =
            ((sepExists fun out : Ed51Point =>
                ⌜Ed51Valid out (edZSmul (radix16Eval ds) edBasepoint)⌝ ∗ ptsTo sret .full (ed51Bytes out)) ∗
              ptsTo a1 dqScalar sBytes) ∗
            ptsToUninit (ab 0) 672 ∗ emp := by
          dsimp only [VDec.IR.allocasUninit, edwardsMulBaseIR]
          rw [show cfg.validRets [] = true from rfl]; simp only [↓reduceIte, hsmul_eq]
        iApply (mulBase_odd_loop_ok ab sret (pl.atomAddr bpTableAtom.id) a1 dqScalar sBytes ds tabs
          hab672 (by have hsz : bpTableAtom.size = 30720 := rfl; omega) htabs hds_len hds_bnds
          hpow2_ok haff_sel hadd_aff hmul _ _ 32 0 fe51EdZero
          rfl (by decide) (by simpa [oddRadix16Sum, edZSmul] using fe51EdZero_valid) hQ)
        iSplitL []; · iExact hctx
        iFrame
      · exact AtomSep.pure_sepConj_elim_left False.elim
    have hir := VDec.V2.wpBlock_sound hwp
    refine VDec.IR.IRReaches.mono_posts (fun rv => ?_) (fun rv => ?_) hir
    · dsimp only [edwardsMulBaseIR, List.isEmpty, Bool.false_eq_true, ↓reduceIte]
      exact Entails.rfl
    · dsimp only [edwardsMulBaseIR, irSpec]
      cases cfg.validRets rv <;> exact Entails.rfl
  have habi := VDec.Lift.liftFnAtom_sound_tail_gotAt_sp_on
    (fun _ => VDec.IR.AllocaBaseBoundsOk edwardsMulBaseIR.allocas)
    mulBaseAtom edwardsMulBaseMachCFG hints' edwardsMulBaseIR (fun _ => callees)
    irSpec bridgeAbi entryBin
    hcode (fun _ ht => by cases ht) hdec' edwardsMulBase_all64 rfl
    hcallees hbridge hinv hirOk (fun _ => VDec.V2.v2CalleeEnv_calleeAddrOk)
  rw [show (BitVec.ofNat 64 edwardsMulBaseMachCFG.entryOff) = 0#64 from rfl, BitVec.add_zero] at habi
  rw [AbiCallOk.def_iff] at habi ⊢
  intro rb cap hsp hcap
  refine AtomSep.Reaches.mono_pre ?_ (habi rb cap hsp hcap)
  have hdup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
  refine Entails.trans (sepConj_mono_left _ hdup) ?_
  dsimp only [bridgeAbi, spec0]
  simp only [sepConj_assoc]
  rw [AtomSep.sepConj_left_comm ctx (AtomSep.regsOwn rb),
      AtomSep.sepConj_left_comm ctx (AtomSep.StackBelow rb.sp cap)]
  exact Entails.rfl

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBase
