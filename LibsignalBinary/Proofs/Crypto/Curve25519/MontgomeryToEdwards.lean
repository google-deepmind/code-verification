/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
import GeneratedLean.VDec.MontToEdwardsDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryToEdwardsPure
import ProofLib.VDec.V2

/-!
# Verification of `MontgomeryPoint::to_edwards` (`MontgomeryToEdwards`)

Proves the `0-sorry` `AbiCallOk` contract `montgomery_to_edwards_atom_ok` for
`curve25519_dalek::montgomery::MontgomeryPoint::to_edwards` in `LibsignalBinary`
via `ProofLib.VDec.V2` (`GeneratedLean.VDec.MontToEdwardsDecomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryToEdwards

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk AbiSpec Entails emp
  ptsTo ptsToUninit ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt fnSpecAt_of_abiCallOk_conseq abiCallOk_of_fnSpecAt_conseq)
open VerifiedLibraries.Common (
  p25519 fpSub recoverXEven decodeEdDalek natToLeBytes fpPow fpInv
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq fe51ToFp Fe51Tight
  fe51One fe51One_tight fe51WeakReduce fe51Add fe51Add_wide_of_tight
  fe51Sub fe51Sub_props fe51Quot fe51CanonFromWeak
  packLimbs51ToBytes32 fe51ToBytesPure fe51ToBytesPure_eq_natToLeBytes
  fe51FromBytes fe51FromBytes_tight fe51ToFp_fe51FromBytes
  fe51MulSym fe51Pow2kSym fe51ToBytesSym subtleCtEq32Spec fe51ToBytesSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs (
  atomVeneersLoaded_of_offsets sret1_readArgs sret2_readArgs
  wpOps_call_fe51Mul wpOps_call_fe51Pow2k wpOps_call_fe51Pow22501
  wpOps_call_fe51ToBytes wpOps_call_subtleCtEq32
  fe51_reclaim uninit32_split_q4 uninit8_split_bytes_off
  ptsTo_join8_off ptsTo_join_q4
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (
  umaddl_ushr51_19 zext64_trunc32_19 hwByte0_mask51 hwByte_shift_mask51
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (optEd51PtsTo decompressSpec)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (
  decodeU255 montToEdwardsPure fe51MulSpec fe51Pow2kSpec fe51Pow22501Spec
  fe51MinusOne fe51MinusOne_tight fe51ToFp_minusOne roData_fe51MinusOne
  edwardsDecompressSym montgomeryToEdwardsCallOffsets montgomeryToEdwardsSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryToEdwardsPure (
  fe51CanonFromWeak_of_eq_fromBytes montToEdwardsPure_of_eq_neg_one
  length_natToLeBytes_32 length_packSigned yVal_exists_of_chain
  packLimbs51_with_sign ct_eq_minus_one_eq bias16_0_sub_one_add
)
open LibsignalBinary.Generated.Crypto (
  rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
  lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom
)

attribute [local irreducible] recoverXEven fpInv fpPow

/-! ## 1. Callee Contracts, Slice Loaders, & Packing Helpers -/

local elab "subst_dag" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let fvars ← g.withContext do
    let lctx ← Lean.getLCtx
    let mut acc : Array Lean.FVarId := #[]
    for decl in lctx do
      if !decl.isImplementationDetail then
        let s := decl.userName.toString
        if s.startsWith "hd" && s.length > 2 && (s.drop 2).all Char.isDigit then
          acc := acc.push decl.fvarId
    return acc.reverse
  let mut curG := g
  for fv in fvars do
    if let some g' ← try Lean.Meta.subst? curG fv catch _ => pure none then
      curG := g'
  Lean.Elab.Tactic.replaceMainGoal [curG]

private theorem wpTerm_condBr_true {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {onJump : VDec.IR.BlockId → List VDec.IR.Val → SepProp} {onRet : List VDec.IR.Val → SepProp}
    {c : VDec.IR.Cond} {tT : VDec.IR.BlockId} {tA : List Nat} {fT : VDec.IR.BlockId} {fA : List Nat}
    {env : List VDec.IR.Val} {allocas : List Nat} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {onTailRet : List VDec.IR.Val → SepProp} {Δp Δs}
    (hc : VDec.IR.evalCond env c = true)
    (h : AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs (onJump tT (VDec.IR.envGetList env tA))) :
    AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
      (VDec.V2.wpTermG VDec.V2.arm64V2Arch onExit cfg onJump onRet (.condBr c tT tA fT fA) env allocas allocaBase onTailRet) :=
  VDec.V2.wpTermG_condBr (A := VDec.V2.arm64V2Arch) (fun _ => h) (fun hf => by rw [hc] at hf; cases hf)

private theorem wpTerm_condBr_false {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {onJump : VDec.IR.BlockId → List VDec.IR.Val → SepProp} {onRet : List VDec.IR.Val → SepProp}
    {c : VDec.IR.Cond} {tT : VDec.IR.BlockId} {tA : List Nat} {fT : VDec.IR.BlockId} {fA : List Nat}
    {env : List VDec.IR.Val} {allocas : List Nat} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {onTailRet : List VDec.IR.Val → SepProp} {Δp Δs}
    (hc : VDec.IR.evalCond env c = false)
    (h : AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs (onJump fT (VDec.IR.envGetList env fA))) :
    AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
      (VDec.V2.wpTermG VDec.V2.arm64V2Arch onExit cfg onJump onRet (.condBr c tT tA fT fA) env allocas allocaBase onTailRet) :=
  VDec.V2.wpTermG_condBr (A := VDec.V2.arm64V2Arch) (fun ht => by rw [hc] at ht; cases ht) (fun _ => h)

private abbrev toEdAtom :=
  rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom
private abbrev mOneAtom := lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom

private abbrev toEdCallSpec (outPtr uPtr : BitVec 64) (dqU : Dfrac)
    (uBytes : List (BitVec 8)) (sign : BitVec 8) : CallSpec :=
  CallSpec.sret2 (stackNeed := 2640)
    (pre := fun sret x0 x1 =>
      ⌜sret = outPtr ∧ x0 = uPtr ∧ x1.truncate 8 = sign ∧
        uBytes.length = 32 ∧
        outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 168 ≤ 2 ^ 64 ∧ uPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 168 ∗ ptsTo uPtr dqU uBytes)
    (post := fun _ _ _ =>
      optEd51PtsTo outPtr (montToEdwardsPure uBytes (sign.toNat &&& 1)) ∗
      ptsTo uPtr dqU uBytes)

private abbrev decompressCallSpec (outPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (yBytes : List (BitVec 8)) : CallSpec :=
  CallSpec.sret1 (stackNeed := 2240)
    (pre := fun sret x0 =>
      ⌜sret = outPtr ∧ x0 = inPtr ∧ yBytes.length = 32 ∧
        outPtr.toNat + 168 ≤ 2 ^ 64 ∧ inPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 168 ∗ ptsTo inPtr dqIn yBytes)
    (post := fun _ _ =>
      optEd51PtsTo outPtr (decodeEdDalek yBytes) ∗ ptsTo inPtr dqIn yBytes)

private theorem decompress_fnSpecAt {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {outPtr inPtr : BitVec 64} {dqIn : Dfrac} {yBytes : List (BitVec 8)}
    (hd : AbiCallOk onExit addr ctx (decompressSpec outPtr inPtr dqIn yBytes)) :
    ctx ⊢ FnSpecAt onExit addr (decompressCallSpec outPtr inPtr dqIn yBytes) := by
  refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => Entails.rfl) hd
  dsimp only [decompressSpec, decompressCallSpec, CallSpec.sret1]
  rw [sret1_readArgs]
  exact Entails.rfl

private theorem wpOps_call_decompress {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {sym i0 i1 : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {ctx : SepProp} [SepPersistent ctx]
    {fnAddr : BitVec 64} (dqIn : Dfrac) {yBytes : List (BitVec 8)}
    (haddr : cfg.symAddr sym = fnAddr)
    (hchk : cfg.checkCall (some sym) 2 0 (CallSig.sret 1 2240 .sysv) false
      (cfg.symSimdSig sym).1 0 = true)
    (hd : ∀ dst src dq bs, AbiCallOk onExit fnAddr ctx (decompressSpec dst src dq bs))
    (hlen : yBytes.length = 32) :
    (⌜(VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64.toNat + 168 ≤ 2 ^ 64 ∧
      (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64.toNat + 32 ≤ 2 ^ 64⌝ ∗
     ctx ∗
     ptsToUninit (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64 168 ∗
     ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64 dqIn yBytes ∗
     (optEd51PtsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64 (decodeEdDalek yBytes) -∗
      ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64 dqIn yBytes -∗
      VDec.V2.wpOps onExit cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOps onExit cfg allocaBase (.call sym [i0, i1] 0 0 :: rest) env K := by
  let outPtr := (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64
  let inPtr := (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64
  refine Entails.trans ?_ (VDec.V2.wpOps_call_0 (decompressCallSpec outPtr inPtr dqIn yBytes) hchk)
  rw [haddr]
  iStart as [%hbnd [#hctx [hOut [hIn hK]]]]
  iDestruct (decompress_fnSpecAt (hd outPtr inPtr dqIn yBytes)) with [#hctx] as #hfn
  iSplitL []; · iExact hfn
  dsimp only [VDec.V2.abiValsOfVals, VDec.IR.envGetList, List.map, decompressCallSpec, CallSpec.sret1,
    CallSpec.a64, CallSpec.listGetD]
  iSplitL [hOut hIn]
  · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, hlen, hbnd.1, hbnd.2⟩
    iFrame
  · iIntros [hOut hIn]
    iApply hK; iFrame

private theorem toEd_relocs_mem :
    ∀ r ∈ toEdAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset ∈ montgomeryToEdwardsCallOffsets := by decide

private theorem toEd_chkShape :
    VDec.V2.checkFnCallSpecShape
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsMachCFG
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsHints
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsIR
      (CallSig.sret 2 2640 .sysv).argLocs
      (CallSig.sret 2 2640 .sysv).retLocs = true := by decide

private theorem toEd_chkCall_decomp (pl : LinkPlacement) :
    (VDec.V2.CallCfg.ofFn pl
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsMachCFG
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsHints 2240 .sysv).checkCall
        (some 0) 2 0 (CallSig.sret 1 2240 .sysv) false
        ((VDec.V2.CallCfg.ofFn pl
          GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsMachCFG
          GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsHints 2240 .sysv).symSimdSig 0).1 0 = true := by
  dsimp only [VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall, VDec.V2.symSigOfSigs]; rfl

private theorem toEd_chkCall_pow2k (pl : LinkPlacement) :
    (VDec.V2.CallCfg.ofFn pl
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsMachCFG
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsHints 2240 .sysv).checkCall
        (some 1) 3 0 (CallSig.sret 2 96 .sysv) false
        ((VDec.V2.CallCfg.ofFn pl
          GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsMachCFG
          GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsHints 2240 .sysv).symSimdSig 1).1 0 = true := by
  dsimp only [VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall, VDec.V2.symSigOfSigs]; rfl

private theorem toEd_chkCall_toBytes (pl : LinkPlacement) :
    (VDec.V2.CallCfg.ofFn pl
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsMachCFG
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsHints 2240 .sysv).checkCall
        (some 2) 2 0 (CallSig.sret 1 0 .sysv) false
        ((VDec.V2.CallCfg.ofFn pl
          GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsMachCFG
          GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsHints 2240 .sysv).symSimdSig 2).1 0 = true := by
  dsimp only [VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall, VDec.V2.symSigOfSigs]; rfl

private theorem toEd_chkCall_mul (pl : LinkPlacement) :
    (VDec.V2.CallCfg.ofFn pl
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsMachCFG
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsHints 2240 .sysv).checkCall
        (some 3) 3 0 (CallSig.sret 2 224 .sysv) false
        ((VDec.V2.CallCfg.ofFn pl
          GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsMachCFG
          GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsHints 2240 .sysv).symSimdSig 3).1 0 = true := by
  dsimp only [VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall, VDec.V2.symSigOfSigs]; rfl

private theorem toEd_chkCall_pow22501 (pl : LinkPlacement) :
    (VDec.V2.CallCfg.ofFn pl
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsMachCFG
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsHints 2240 .sysv).checkCall
        (some 4) 2 0 (CallSig.c 2 0 1040 .sysv) false
        ((VDec.V2.CallCfg.ofFn pl
          GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsMachCFG
          GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsHints 2240 .sysv).symSimdSig 4).1 0 = true := by
  dsimp only [VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall, VDec.V2.symSigOfSigs]; rfl

private theorem toEd_chkCall_ctEq32 (pl : LinkPlacement) :
    (VDec.V2.CallCfg.ofFn pl
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsMachCFG
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsHints 2240 .sysv).checkCall
        (some 5) 2 1 (CallSig.c 2 1 64 .sysv) false
        ((VDec.V2.CallCfg.ofFn pl
          GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsMachCFG
          GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsHints 2240 .sysv).symSimdSig 5).1 0 = true := by
  dsimp only [VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall, VDec.V2.symSigOfSigs]; rfl

private theorem iterFpSq_mont_eq (k x : Nat) :
    EdwardsModelsDefs.iterFpSq k x = MontgomeryDefs.iterFpSq k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (VerifiedLibraries.Common.fpSq x)

private theorem mont_pow2kSpec_eq (dst src : BitVec 64) (dq : Dfrac) (fe : Fe51) (k : Nat) :
    fe51Pow2kSpec dst src dq fe k = EdwardsModelsDefs.fe51Pow2kSpec dst src dq fe k := by
  dsimp only [fe51Pow2kSpec, EdwardsModelsDefs.fe51Pow2kSpec]
  congr 1; funext _ _; congr 2; funext out; rw [iterFpSq_mont_eq]

private theorem ab_slot_bnd {base : BitVec 64} (hab : base.toNat + 296 ≤ Arm64.USER_VA_LIMIT)
    {off sz : Nat} (hle : off + sz ≤ 296 := by decide) :
    (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have hU : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
  have h1 : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem leBytes64_word64OfBytesLE (bs : List (BitVec 8)) (off : Nat) (h : off + 8 ≤ bs.length) :
    Arm64.leBytes64 (Arm64.word64OfBytesLE bs off) = (bs.drop off).take 8 := by
  have hlen : ((bs.drop off).take 8).length = 8 := by simp; omega
  have hb (k : Nat) (hk : k < 8) : bs.getD (off + k) 0#8 = ((bs.drop off).take 8)[k]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getElem_take, List.getElem_drop]
  rcases h8 : (bs.drop off).take 8 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (rw [h8] at hlen; simp at hlen)
  have hget : ∀ k (hk : k < 8), bs.getD (off + k) 0#8 = [b0, b1, b2, b3, b4, b5, b6, b7][k]'(by simpa using hk) := by
    intro k hk; rw [hb k hk]; simp [h8]
  dsimp only [Arm64.word64OfBytesLE, Arm64.word32OfBytesLE]
  rw [show off + 4 + 1 = off + 5 from by omega, show off + 4 + 2 = off + 6 from by omega,
      show off + 4 + 3 = off + 7 from by omega, show bs.getD off 0#8 = b0 by simpa using hget 0 (by decide),
      hget 1 (by decide), hget 2 (by decide), hget 3 (by decide), hget 4 (by decide),
      hget 5 (by decide), hget 6 (by decide), hget 7 (by decide)]
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ, Arm64.leBytes64]
  simp only [List.cons.injEq, and_true]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem ptsTo_split_u64_slice (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (off : Nat) (hlen : bs.length = 32) (hoff : off + 8 ≤ 32) :
    ptsTo base dq bs =
      (ptsTo (base + BitVec.ofNat 64 off) dq (Arm64.leBytes64 (Arm64.word64OfBytesLE bs off)) ∗
       ptsTo base dq (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + 8)) dq (bs.drop (off + 8))) := by
  have h1 : bs = bs.take off ++ (bs.drop off).take 8 ++ bs.drop (off + 8) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hlt1 : (bs.take off).length = off := by simp [hlen]; omega
  have hlt2 : ((bs.drop off).take 8).length = 8 := by simp [hlen]; omega
  have hlt3 : (bs.drop (off + 8)).length = 32 - (off + 8) := by simp [hlen]
  conv => lhs; rw [h1, List.append_assoc]
  rw [AtomSep.ptsTo_append (by simp [hlt1, hlt2, hlt3]; omega), hlt1,
      AtomSep.ptsTo_append (by simp [hlt2, hlt3]; omega), hlt2,
      ← leBytes64_word64OfBytesLE bs off (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm (ptsTo base dq _), AtomSep.sepConj_assoc]

private theorem ptsTo_split_u64_zero (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (hlen : bs.length = 32) :
    ptsTo base dq bs = (ptsTo base dq (Arm64.leBytes64 (Arm64.word64OfBytesLE bs 0)) ∗ ptsTo (base + 8#64) dq (bs.drop 8)) := by
  simpa [AtomSep.ptsTo_nil, AtomSep.sepConj_emp] using ptsTo_split_u64_slice base dq bs 0 hlen (by decide)

private theorem fe51_u64_join (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (Arm64.leBytes64 fe.l0) ∗ ptsTo (p + 8#64) dq (Arm64.leBytes64 fe.l1) ∗
      ptsTo (p + 16#64) dq (Arm64.leBytes64 fe.l2) ∗ ptsTo (p + 24#64) dq (Arm64.leBytes64 fe.l3) ∗
      ptsTo (p + 32#64) dq (Arm64.leBytes64 fe.l4) ⊢
    ptsTo p dq (fe51Bytes fe) := by
  refine Entails.of_eq ?_; rw [ptsTo_fe51Bytes_eq]; rfl

private theorem fe51_u64_split_off (p : BitVec 64) (off : Nat) (dq : Dfrac) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) dq (fe51Bytes fe) ⊢
      ptsTo (p + BitVec.ofNat 64 off) dq (Arm64.leBytes64 fe.l0) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 8)) dq (Arm64.leBytes64 fe.l1) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 16)) dq (Arm64.leBytes64 fe.l2) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 24)) dq (Arm64.leBytes64 fe.l3) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 32)) dq (Arm64.leBytes64 fe.l4) := by
  refine Entails.of_eq ?_
  rw [ptsTo_fe51Bytes_eq]; dsimp only [fe51PtsTo, AtomSep.ptsToU64]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem fe51_u64_join_off (p : BitVec 64) (off : Nat) (dq : Dfrac) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) dq (Arm64.leBytes64 fe.l0) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 8)) dq (Arm64.leBytes64 fe.l1) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 16)) dq (Arm64.leBytes64 fe.l2) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 24)) dq (Arm64.leBytes64 fe.l3) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 32)) dq (Arm64.leBytes64 fe.l4) ⊢
    ptsTo (p + BitVec.ofNat 64 off) dq (fe51Bytes fe) := by
  have h := fe51_u64_join (p + BitVec.ofNat 64 off) dq fe
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using h

private theorem fe51_u128_eq (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsTo p dq (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
       ptsTo (p + 16#64) dq (Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
       ptsTo (p + 32#64) dq (Arm64.leBytes64 fe.l4)) := by
  have hex0 : ∀ hi lo : BitVec 64, (hi ++ lo : BitVec 128).extractLsb' 0 64 = lo := by
    intro hi lo; apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi64]
  have hex64 : ∀ hi lo : BitVec 64, (hi ++ lo : BitVec 128).extractLsb' 64 64 = hi := by
    intro hi lo; apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi64, show ¬(64 + i < 64) by omega]
  rw [ptsTo_fe51Bytes_eq]
  change fe51PtsTo p dq fe =
    (AtomSep.ptsToU128 p dq (fe.l1 ++ fe.l0) ∗ AtomSep.ptsToU128 (p + 16#64) dq (fe.l3 ++ fe.l2) ∗
     AtomSep.ptsToU64 (p + 32#64) dq fe.l4)
  rw [AtomSep.ptsToU128_split64 p, AtomSep.ptsToU128_split64 (p + 16#64),
      hex0, hex64, hex0, hex64]
  dsimp only [fe51PtsTo]; simp only [BitVec.add_assoc]; sep_perm

private theorem fe51_u128_split_off (p : BitVec 64) (off : Nat) (dq : Dfrac) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) dq (fe51Bytes fe) ⊢
      ptsTo (p + BitVec.ofNat 64 off) dq (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 16)) dq (Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 32)) dq (Arm64.leBytes64 fe.l4) := by
  have h := Entails.of_eq (fe51_u128_eq (p + BitVec.ofNat 64 off) dq fe)
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using h

private theorem fe51_u128_join_off (p : BitVec 64) (off : Nat) (dq : Dfrac) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) dq (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 16)) dq (Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 32)) dq (Arm64.leBytes64 fe.l4) ⊢
    ptsTo (p + BitVec.ofNat 64 off) dq (fe51Bytes fe) := by
  have h := Entails.of_eq (fe51_u128_eq (p + BitVec.ofNat 64 off) dq fe).symm
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using h

private theorem bupd_bytes32_uninit (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 32) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p 32 := h ▸ ptsTo_uninit_of_full p bs

private theorem uninit32_split_q4_off (b : BitVec 64) (off : Nat) :
    ptsToUninit (b + BitVec.ofNat 64 off) 32 ⊢
      ptsToUninit (b + BitVec.ofNat 64 off) 8 ∗ ptsToUninit (b + BitVec.ofNat 64 (off + 8)) 8 ∗
      ptsToUninit (b + BitVec.ofNat 64 (off + 16)) 8 ∗ ptsToUninit (b + BitVec.ofNat 64 (off + 24)) 8 := by
  have h := uninit32_split_q4 (b + BitVec.ofNat 64 off)
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using h

private theorem ptsTo_join_q4_168 (b : BitVec 64) (q0 q1 q2 q3 : List (BitVec 8))
    (h0 : q0.length = 8) (h1 : q1.length = 8) (h2 : q2.length = 8) (h3 : q3.length = 8) :
    ptsTo (b + 168#64) .full q0 ∗ ptsTo (b + 176#64) .full q1 ∗
      ptsTo (b + 184#64) .full q2 ∗ ptsTo (b + 192#64) .full q3 ⊢
    ptsTo (b + 168#64) .full (q0 ++ q1 ++ q2 ++ q3) := by
  have h := ptsTo_join_q4 (b + 168#64) q0 q1 q2 q3 h0 h1 h2 h3
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h

private theorem toEd_alloca_split_entry (b : BitVec 64) :
    ptsToUninit b 296 ⊢
      ptsToUninit b 168 ∗ ptsToUninit (b + 168#64) 32 ∗ ptsToUninit (b + 200#64) 16 ∗
      ptsToUninit (b + 216#64) 32 ∗ ptsToUninit (b + 248#64) 48 := by
  refine Entails.of_eq ?_
  rw [show (296 : Nat) = 168 + (32 + (16 + (32 + 48))) from rfl]
  iterate 4 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private theorem toEd_alloca_rejoin_entry (b : BitVec 64) :
    ptsToUninit b 168 ∗ ptsToUninit (b + 168#64) 32 ∗ ptsToUninit (b + 200#64) 16 ∗
      ptsToUninit (b + 216#64) 32 ∗ ptsToUninit (b + 248#64) 48 ⊢
    ptsToUninit b 296 := by
  refine Entails.of_eq ?_
  rw [show (296 : Nat) = 168 + (32 + (16 + (32 + 48))) from rfl]
  iterate 4 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private theorem toEd_alloca_split_b5 (b : BitVec 64) :
    ptsToUninit b 296 ⊢
      (ptsToUninit b 16 ∗ ptsToUninit (b + 16#64) 16 ∗ ptsToUninit (b + 32#64) 8 ∗
       ptsToUninit (b + 40#64) 40) ∗
      (ptsToUninit (b + 80#64) 16 ∗ ptsToUninit (b + 96#64) 16 ∗ ptsToUninit (b + 112#64) 8) ∗
      (ptsToUninit (b + 120#64) 16 ∗ ptsToUninit (b + 136#64) 16 ∗ ptsToUninit (b + 152#64) 8 ∗
       ptsToUninit (b + 160#64) 8) ∗
      (ptsToUninit (b + 168#64) 32 ∗ ptsToUninit (b + 200#64) 8 ∗ ptsToUninit (b + 208#64) 8 ∗
       ptsToUninit (b + 216#64) 80) := by
  refine Entails.of_eq ?_
  rw [show (296 : Nat) = 16 + (16 + (8 + (40 + (16 + (16 + (8 + (16 + (16 + (8 + (8 + (32 + (8 + (8 + 80))))))))))))) from rfl]
  iterate 14 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc, AtomSep.sepConj_assoc]; rfl

private theorem toEd_alloca_rejoin_b5 (b : BitVec 64) :
    ptsToUninit b 40 ∗ ptsToUninit (b + 40#64) 40 ∗ ptsToUninit (b + 80#64) 40 ∗
      ptsToUninit (b + 120#64) 40 ∗ ptsToUninit (b + 160#64) 8 ∗ ptsToUninit (b + 168#64) 32 ∗
      ptsToUninit (b + 200#64) 8 ∗ ptsToUninit (b + 208#64) 8 ∗ ptsToUninit (b + 216#64) 40 ∗
      ptsToUninit (b + 256#64) 40 ⊢
    ptsToUninit b 296 := by
  refine Entails.of_eq ?_
  rw [show (296 : Nat) = 40 + (40 + (40 + (40 + (8 + (32 + (8 + (8 + (40 + 40)))))))) from rfl]
  iterate 9 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private theorem uninit40_split_32_8 (b : BitVec 64) (off : Nat) :
    ptsToUninit (b + BitVec.ofNat 64 off) 40 ⊢
      ptsToUninit (b + BitVec.ofNat 64 off) 32 ∗ ptsToUninit (b + BitVec.ofNat 64 (off + 32)) 8 := by
  refine Entails.of_eq ?_
  rw [show (40 : Nat) = 32 + 8 from rfl, ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem uninit168_split_8_160 (p : BitVec 64) :
    ptsToUninit p 168 ⊢ ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 160 := by
  refine Entails.of_eq ?_
  rw [show (168 : Nat) = 8 + 160 from rfl, ptsToUninit_add (by decide)]

private theorem ubfm64_3_53 (x : BitVec 64) : Arm64.evalBitfield .W64 .UBFM 0#64 x 3 53 = (x >>> 3) &&& mask51 := by simp [Arm64.evalBitfield, mask51]
private theorem ubfm64_6_56 (x : BitVec 64) : Arm64.evalBitfield .W64 .UBFM 0#64 x 6 56 = (x >>> 6) &&& mask51 := by simp [Arm64.evalBitfield, mask51]
private theorem ubfm64_1_51 (x : BitVec 64) : Arm64.evalBitfield .W64 .UBFM 0#64 x 1 51 = (x >>> 1) &&& mask51 := by simp [Arm64.evalBitfield, mask51]
private theorem ubfm64_12_62 (x : BitVec 64) : Arm64.evalBitfield .W64 .UBFM 0#64 x 12 62 = (x >>> 12) &&& mask51 := by simp [Arm64.evalBitfield, mask51]

private theorem bv8_cases {x y : BitVec 8}
    (h : ∀ b, b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 → x.getLsbD b = y.getLsbD b) : x = y :=
  BitVec.eq_of_getLsbD_eq fun b hb => h b (by omega)

private theorem bfm32_seam (u v : BitVec 64) (sh l r s : Nat)
    (hc : (sh, l, r, s) = (48, 3, 29, 28) ∨ (sh, l, r, s) = (45, 6, 26, 25) ∨
          (sh, l, r, s) = (50, 1, 31, 30) ∨ (sh, l, r, s) = (47, 4, 28, 27)) :
    (Arm64.evalBitfield .W32 .BFM (((u >>> sh).truncate 32).zeroExtend 64) ((v.truncate 32).zeroExtend 64) r s).truncate 8 =
      (((u &&& mask51) >>> sh) ||| ((v &&& mask51) <<< l)).truncate 8 := by
  have hne : (Arm64.BitfieldOp.BFM == Arm64.BitfieldOp.UBFM) = false := rfl
  rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · apply bv8_cases; rintro b (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp [Arm64.evalBitfield, mask51, hne]

private theorem ubfm_seam (u v : BitVec 64) (sh l : Nat)
    (hc : (sh, l) = (45, 6) ∨ (sh, l) = (50, 1) ∨ (sh, l) = (47, 4)) :
    ((Arm64.evalBitfield .W64 .UBFM 0#64 u sh 50).truncate 32 ||| (v.truncate 32 <<< l)).truncate 8 =
      (((u &&& mask51) >>> sh) ||| ((v &&& mask51) <<< l)).truncate 8 := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · apply bv8_cases; rintro b (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp [Arm64.evalBitfield, mask51]

private theorem ubfm_byte31 (u4 : BitVec 64) :
    (Arm64.evalBitfield .W64 .UBFM 0#64 u4 44 50).truncate 8 = ((u4 &&& mask51) >>> 44).truncate 8 := by
  apply bv8_cases; rintro b (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp [Arm64.evalBitfield, mask51]

private theorem ubfm_byte31_sign (u4 s64 : BitVec 64) :
    ((Arm64.evalBitfield .W64 .UBFM 0#64 u4 44 50).truncate 32 ||| (s64.truncate 32 <<< 7)).truncate 8 =
      (((u4 &&& mask51) >>> 44).truncate 8 ||| (s64.truncate 8 <<< 7)) := by
  apply bv8_cases; rintro b (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp [Arm64.evalBitfield, mask51]

private theorem trunc8_trunc32 (x : BitVec 64) : (x.truncate 32).truncate 8 = x.truncate 8 := by
  rw [BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.setWidth_setWidth_of_le _ (by decide)]
private theorem trunc8_zext64 (x : BitVec 32) : (x.zeroExtend 64).truncate 8 = x.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [hb, show b < 32 by omega]
private theorem trunc32_zext64 (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
private theorem bv32_zero_or_l (x : BitVec 32) : 0#32 ||| x = x := BitVec.zero_or
private theorem zext64_19 : (19#32 : BitVec 32).zeroExtend 64 = 19#64 := rfl
private theorem lit_mask51 : (0x7ffffffffffff#64 : BitVec 64) = mask51 := rfl
private theorem lit_bias16_0_sub1 :
    ((0xfffffffffffffecf#64 &&& 0xffffffffffff#64) ||| 0x7f000000000000#64) = 0x007f_ffff_ffff_fecf#64 := rfl
private theorem bv64_zero_or_l (x : BitVec 64) : 0#64 ||| x = x := BitVec.zero_or

private theorem pack32_bfm_eq (u0 u1 u2 u3 u4 : BitVec 64) :
    ([u0.truncate 8, (u0 >>> 8).truncate 8, (u0 >>> 16).truncate 8, (u0 >>> 24).truncate 8,
      (u0 >>> 32).truncate 8, (u0 >>> 40).truncate 8,
      (Arm64.evalBitfield .W32 .BFM (((u0 >>> 48).truncate 32).zeroExtend 64) ((u1.truncate 32).zeroExtend 64) 29 28).truncate 8,
      (u1 >>> 5).truncate 8] ++
     [(u1 >>> 13).truncate 8, (u1 >>> 21).truncate 8, (u1 >>> 29).truncate 8, (u1 >>> 37).truncate 8,
      (Arm64.evalBitfield .W32 .BFM (((u1 >>> 45).truncate 32).zeroExtend 64) ((u2.truncate 32).zeroExtend 64) 26 25).truncate 8,
      (u2 >>> 2).truncate 8, (u2 >>> 10).truncate 8, (u2 >>> 18).truncate 8] ++
     [(u2 >>> 26).truncate 8, (u2 >>> 34).truncate 8, (u2 >>> 42).truncate 8,
      (Arm64.evalBitfield .W32 .BFM (((u2 >>> 50).truncate 32).zeroExtend 64) ((u3.truncate 32).zeroExtend 64) 31 30).truncate 8,
      (u3 >>> 7).truncate 8, (u3 >>> 15).truncate 8, (u3 >>> 23).truncate 8, (u3 >>> 31).truncate 8] ++
     [(u3 >>> 39).truncate 8,
      (Arm64.evalBitfield .W32 .BFM (((u3 >>> 47).truncate 32).zeroExtend 64) ((u4.truncate 32).zeroExtend 64) 28 27).truncate 8,
      (u4 >>> 4).truncate 8, (u4 >>> 12).truncate 8, (u4 >>> 20).truncate 8, (u4 >>> 28).truncate 8,
      (u4 >>> 36).truncate 8, (Arm64.evalBitfield .W64 .UBFM 0#64 u4 44 50).truncate 8]) =
    packLimbs51ToBytes32 ⟨u0 &&& mask51, u1 &&& mask51, u2 &&& mask51, u3 &&& mask51, u4 &&& mask51⟩ := by
  dsimp only [List.cons_append, List.nil_append, packLimbs51ToBytes32]
  rw [hwByte0_mask51, hwByte_shift_mask51 u0 8 (by decide), hwByte_shift_mask51 u0 16 (by decide),
    hwByte_shift_mask51 u0 24 (by decide), hwByte_shift_mask51 u0 32 (by decide), hwByte_shift_mask51 u0 40 (by decide),
    bfm32_seam u0 u1 48 3 29 28 (Or.inl rfl), hwByte_shift_mask51 u1 5 (by decide),
    hwByte_shift_mask51 u1 13 (by decide), hwByte_shift_mask51 u1 21 (by decide), hwByte_shift_mask51 u1 29 (by decide),
    hwByte_shift_mask51 u1 37 (by decide), bfm32_seam u1 u2 45 6 26 25 (Or.inr (Or.inl rfl)),
    hwByte_shift_mask51 u2 2 (by decide), hwByte_shift_mask51 u2 10 (by decide), hwByte_shift_mask51 u2 18 (by decide),
    hwByte_shift_mask51 u2 26 (by decide), hwByte_shift_mask51 u2 34 (by decide), hwByte_shift_mask51 u2 42 (by decide),
    bfm32_seam u2 u3 50 1 31 30 (Or.inr (Or.inr (Or.inl rfl))), hwByte_shift_mask51 u3 7 (by decide),
    hwByte_shift_mask51 u3 15 (by decide), hwByte_shift_mask51 u3 23 (by decide), hwByte_shift_mask51 u3 31 (by decide),
    hwByte_shift_mask51 u3 39 (by decide), bfm32_seam u3 u4 47 4 28 27 (Or.inr (Or.inr (Or.inr rfl))),
    hwByte_shift_mask51 u4 4 (by decide), hwByte_shift_mask51 u4 12 (by decide), hwByte_shift_mask51 u4 20 (by decide),
    hwByte_shift_mask51 u4 28 (by decide), hwByte_shift_mask51 u4 36 (by decide), ubfm_byte31]

private theorem pack32_signed_eq (u0 u1 u2 u3 u4 s64 : BitVec 64) :
    ([u0.truncate 8, (u0 >>> 8).truncate 8, (u0 >>> 16).truncate 8, (u0 >>> 24).truncate 8,
      (u0 >>> 32).truncate 8, (u0 >>> 40).truncate 8,
      (Arm64.evalBitfield .W32 .BFM (((u0 >>> 48).truncate 32).zeroExtend 64) ((u1.truncate 32).zeroExtend 64) 29 28).truncate 8,
      (u1 >>> 5).truncate 8] ++
     [(u1 >>> 13).truncate 8, (u1 >>> 21).truncate 8, (u1 >>> 29).truncate 8, (u1 >>> 37).truncate 8,
      ((Arm64.evalBitfield .W64 .UBFM 0#64 u1 45 50).truncate 32 ||| (u2.truncate 32 <<< 6)).truncate 8,
      (u2 >>> 2).truncate 8, (u2 >>> 10).truncate 8, (u2 >>> 18).truncate 8] ++
     [(u2 >>> 26).truncate 8, (u2 >>> 34).truncate 8, (u2 >>> 42).truncate 8,
      ((Arm64.evalBitfield .W64 .UBFM 0#64 u2 50 50).truncate 32 ||| (u3.truncate 32 <<< 1)).truncate 8,
      (u3 >>> 7).truncate 8, (u3 >>> 15).truncate 8, (u3 >>> 23).truncate 8, (u3 >>> 31).truncate 8] ++
     [(u3 >>> 39).truncate 8,
      ((Arm64.evalBitfield .W64 .UBFM 0#64 u3 47 50).truncate 32 ||| (u4.truncate 32 <<< 4)).truncate 8,
      (u4 >>> 4).truncate 8, (u4 >>> 12).truncate 8, (u4 >>> 20).truncate 8, (u4 >>> 28).truncate 8,
      (u4 >>> 36).truncate 8,
      ((Arm64.evalBitfield .W64 .UBFM 0#64 u4 44 50).truncate 32 ||| (s64.truncate 32 <<< 7)).truncate 8]) =
    (let c : Fe51 := ⟨u0 &&& mask51, u1 &&& mask51, u2 &&& mask51, u3 &&& mask51, u4 &&& mask51⟩
     (packLimbs51ToBytes32 c).take 31 ++ [((packLimbs51ToBytes32 c).getD 31 0#8) ||| (s64.truncate 8 <<< 7)]) := by
  rw [packLimbs51_with_sign]; dsimp only [List.cons_append, List.nil_append]
  rw [hwByte0_mask51, hwByte_shift_mask51 u0 8 (by decide), hwByte_shift_mask51 u0 16 (by decide),
    hwByte_shift_mask51 u0 24 (by decide), hwByte_shift_mask51 u0 32 (by decide), hwByte_shift_mask51 u0 40 (by decide),
    bfm32_seam u0 u1 48 3 29 28 (Or.inl rfl), hwByte_shift_mask51 u1 5 (by decide),
    hwByte_shift_mask51 u1 13 (by decide), hwByte_shift_mask51 u1 21 (by decide), hwByte_shift_mask51 u1 29 (by decide),
    hwByte_shift_mask51 u1 37 (by decide), ubfm_seam u1 u2 45 6 (Or.inl rfl),
    hwByte_shift_mask51 u2 2 (by decide), hwByte_shift_mask51 u2 10 (by decide), hwByte_shift_mask51 u2 18 (by decide),
    hwByte_shift_mask51 u2 26 (by decide), hwByte_shift_mask51 u2 34 (by decide), hwByte_shift_mask51 u2 42 (by decide),
    ubfm_seam u2 u3 50 1 (Or.inr (Or.inl rfl)), hwByte_shift_mask51 u3 7 (by decide),
    hwByte_shift_mask51 u3 15 (by decide), hwByte_shift_mask51 u3 23 (by decide), hwByte_shift_mask51 u3 31 (by decide),
    hwByte_shift_mask51 u3 39 (by decide), ubfm_seam u3 u4 47 4 (Or.inr (Or.inr rfl)),
    hwByte_shift_mask51 u4 4 (by decide), hwByte_shift_mask51 u4 12 (by decide), hwByte_shift_mask51 u4 20 (by decide),
    hwByte_shift_mask51 u4 28 (by decide), hwByte_shift_mask51 u4 36 (by decide), ubfm_byte31_sign]

/-! ## 2. Block 5–11 Birational Inversion & Public `AbiCallOk` Theorem -/

private theorem toEd_b5_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {allocaBase : VDec.IR.AllocaId → BitVec 64}
    (sret a0 a1 : BitVec 64) (dqU : Dfrac) (uBytes : List (BitVec 8)) (sign : BitVec 8) (uFe : Fe51)
    (harg_1 : a1.truncate 8 = sign) (hout_bnd : sret.toNat + 168 ≤ 2 ^ 64)
    (hab : (allocaBase 0).toNat + 296 ≤ Arm64.USER_VA_LIMIT)
    (huFe_tight : Fe51Tight uFe) (hu_dec : fe51ToFp uFe = decodeU255 uBytes % p25519)
    (hne : (decodeU255 uBytes % p25519 == p25519 - 1) = false)
    (hpow22501_ok : ∀ dst src dqIn fe,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        ctx (fe51Pow22501Spec dst src dqIn fe))
    (hpow2k_ok : ∀ dst src dqIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dqIn fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hdecomp_ok : ∀ dst src dqIn yBs,
      AbiCallOk onExit (pl.symAddr edwardsDecompressSym) ctx (decompressSpec dst src dqIn yBs))
    (tailPost : List VDec.IR.Val → SepProp) :
    (ctx ∗ ptsToUninit (allocaBase 0) 296 ∗ ptsToUninit sret 168 ∗ ptsTo a0 dqU uBytes) ⊢
    VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl
        GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsMachCFG
        GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsHints 2240 .sysv)
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsIR allocaBase
      (fun _ =>
        (optEd51PtsTo sret (montToEdwardsPure uBytes (sign.toNat &&& 1)) ∗ ptsTo a0 dqU uBytes) ∗
        ptsToUninit (allocaBase 0) 296 ∗ emp)
      5
      [.i64 uFe.l1, .i64 uFe.l2, .i64 uFe.l3, .i64 uFe.l4, .i64 uFe.l0,
       .i64 ((a1.truncate 32).zeroExtend 64), .i64 sret]
      tailPost := by
  have hchkDec := toEd_chkCall_decomp pl
  have hchkPow := toEd_chkCall_pow2k pl
  have hchkMul := toEd_chkCall_mul pl
  have hchk22501 := toEd_chkCall_pow22501 pl
  have haddrDec : (VDec.V2.CallCfg.ofFn pl
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsMachCFG
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsHints 2240 .sysv).symAddr 0 =
      pl.symAddr edwardsDecompressSym := rfl
  have haddrPow : (VDec.V2.CallCfg.ofFn pl
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsMachCFG
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsHints 2240 .sysv).symAddr 1 =
      pl.symAddr fe51Pow2kSym := rfl
  have haddrMul : (VDec.V2.CallCfg.ofFn pl
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsMachCFG
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsHints 2240 .sysv).symAddr 3 =
      pl.symAddr fe51MulSym := rfl
  have haddr22501 : (VDec.V2.CallCfg.ofFn pl
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsMachCFG
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsHints 2240 .sysv).symAddr 4 =
      pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id :=
    BitVec.add_zero _
  let hpow2k' := fun dst src dIn fe k => (mont_pow2kSpec_eq dst src dIn fe k) ▸ hpow2k_ok dst src dIn fe k
  iStart as [#hctx [halloca [hOut hU]]]
  iDestruct (toEd_alloca_split_b5 (allocaBase 0)) with [halloca] as [hG1 [hG2 [hG3 hG4]]]
  iDestruct hG1 as [ha0 [ha16 [ha32 ha40]]]
  iDestruct hG2 as [ha80 [ha96 ha112]]
  iDestruct hG3 as [ha120 [ha136 [ha152 ha160]]]
  iDestruct hG4 as [ha168 [ha200 [ha208 ha216]]]
  -- B5: uMinus1 -> ab+0, uPlus1 -> ab+80, pow22501(ab+216, ab+80)
  v2_enter_blk GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwards_ir_5; v2_steps_flat
  obtain ⟨uMinus1, huMinus1_def⟩ : ∃ v, v = fe51Sub uFe fe51One := ⟨_, rfl⟩
  obtain ⟨uPlus1, huPlus1_def⟩ : ∃ v, v = fe51Add uFe fe51One := ⟨_, rfl⟩
  have hsub_props := huMinus1_def ▸ fe51Sub_props huFe_tight.toWide fe51One_tight.toWide
  have hadd_wide : Field51Base.Fe51Wide uPlus1 := huPlus1_def ▸ (fe51Add_wide_of_tight huFe_tight fe51One_tight).1
  have hm1 := fe51_u64_join (allocaBase 0) .full uMinus1
  have hp1 := fe51_u64_join_off (allocaBase 0) 80 .full uPlus1
  conv at hm1 => arg 1; rw [huMinus1_def]; dsimp only [fe51Sub, fe51One, fe51WeakReduce, Field51Base.bias16_k, mask51]; simp only [BitVec.sub_zero]
  conv at hp1 => arg 1; rw [huPlus1_def]; dsimp only [fe51Add, fe51One]; simp only [BitVec.add_zero]
  simp only [Nat.reduceAdd] at hp1
  subst_dag
  simp only [lit_mask51, bias16_0_sub_one_add, zext64_19, umaddl_ushr51_19]
  iDestruct (hm1) with [ha0_0 ha0_1 ha16_0 ha16_1 ha32] as hM1
  iDestruct (hp1) with [ha80_0 ha80_1 ha96_0 ha96_1 ha112] as hP1
  iApply (wpOps_call_fe51Pow22501 .full haddr22501 hchk22501 hpow22501_ok hadd_wide)
  dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd hab (off := 216) (sz := 80), ab_slot_bnd hab (off := 80) (sz := 40)⟩
  iSplitL []; · iExact hctx
  iFrame [ha216 hP1]
  iIntros t19 t3 %hp22501 ht19 ht3 hP1
  rcases hp22501 with ⟨ht19_t, ht3_t, ht19_fp, ht3_fp⟩
  have hab256 : allocaBase 0 + 216#64 + 40#64 = allocaBase 0 + 256#64 := by rw [BitVec.add_assoc]; rfl
  iDestruct (Entails.of_eq (congrArg (fun a => ptsTo a .full (fe51Bytes t3)) hab256)) with [ht3] as ht3
  iDestruct (fe51_u128_split_off (allocaBase 0) 216 .full t19) with [ht19] as [ht19q0 [ht19q1 ht19l4]]
  iDestruct (fe51_u128_split_off (allocaBase 0) 256 .full t3) with [ht3] as [ht3q0 [ht3q1 ht3l4]]
  simp only [Nat.reduceAdd]
  v2_steps_flat; v2_jump_fast
  -- B6: copy t19 -> +120, t3 -> +168; pow2k, mul, mul; load yFe
  v2_enter_blk GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwards_ir_6; v2_steps_flat
  have ht19_120 := fe51_u128_join_off (allocaBase 0) 120 .full t19
  have ht3_168 := fe51_u128_join_off (allocaBase 0) 168 .full t3
  have ht19_216 := fe51_u128_join_off (allocaBase 0) 216 .full t19
  have ht3_256 := fe51_u128_join_off (allocaBase 0) 256 .full t3
  simp only [Nat.reduceAdd] at ht19_120 ht3_168 ht19_216 ht3_256
  iDestruct (ht19_120) with [ha120 ha136 ha152] as ht19_120
  iDestruct (ht3_168) with [ha168_0 ha168_1 ha200] as ht3_168
  iDestruct (ht19_216) with [ht19q0 ht19q1 ht19l4] as ht19_216
  iDestruct (ht3_256) with [ht3q0 ht3q1 ht3l4] as ht3_256
  iMod (fe51_reclaim (allocaBase 0 + 216#64) t19) with [ht19_216] as hu216
  iMod (fe51_reclaim (allocaBase 0 + 256#64) t3) with [ht3_256] as hu256
  -- pow2k(ab+216, ab+120, 5)
  iApply (wpOps_call_fe51Pow2k .full 5 haddrPow hchkPow hpow2k' ht19_t.toWide)
  dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL []; · iPureIntro; exact ⟨rfl, ab_slot_bnd hab (off := 216) (sz := 40),
    ab_slot_bnd hab (off := 120) (sz := 40)⟩
  iSplitL []; · iExact hctx
  iFrame [hu216 ht19_120]
  iIntros sFe %hps hS ht19_120
  rcases hps with ⟨hs_t, hs_fp⟩
  v2_steps_flat
  -- invFe = mul(ab+40, ab+216, ab+168)
  iApply (wpOps_call_fe51Mul .full .full haddrMul hchkMul hmul_ok hs_t.toWide ht3_t.toWide)
  dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd hab (off := 40) (sz := 40),
    ab_slot_bnd hab (off := 216) (sz := 40), ab_slot_bnd hab (off := 168) (sz := 40)⟩
  iSplitL []; · iExact hctx
  iFrame [ha40 hS ht3_168]
  iIntros invFe %hpinv hInv hS ht3_168
  rcases hpinv with ⟨hinv_t, hinv_fp⟩
  iMod (fe51_reclaim (allocaBase 0 + 216#64) sFe) with [hS] as hu216
  v2_steps_flat
  -- yFe = mul(ab+216, ab+0, ab+40)
  iApply (wpOps_call_fe51Mul .full .full haddrMul hchkMul hmul_ok hsub_props.1.toWide hinv_t.toWide)
  dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd hab (off := 216) (sz := 40),
    by simpa using ab_slot_bnd hab (off := 0) (sz := 40), ab_slot_bnd hab (off := 40) (sz := 40)⟩
  iSplitL []; · iExact hctx
  iFrame [hu216 hM1 hInv]
  iIntros yFe %hpy hY hM1 hInv
  rcases hpy with ⟨hy_t, hy_fp⟩
  -- Reclaim dead slots early & split yFe + byte buffer at ab+168
  iMod (fe51_reclaim (allocaBase 0) uMinus1) with [hM1] as hu0
  iMod (fe51_reclaim (allocaBase 0 + 40#64) invFe) with [hInv] as hu40
  iMod (fe51_reclaim (allocaBase 0 + 80#64) uPlus1) with [hP1] as hu80
  iMod (fe51_reclaim (allocaBase 0 + 120#64) t19) with [ht19_120] as hu120
  iMod (fe51_reclaim (allocaBase 0 + 168#64) t3) with [ht3_168] as hu168_40
  iDestruct (uninit40_split_32_8 (allocaBase 0) 168) with [hu168_40] as [hu168 hu200]
  iDestruct (fe51_u64_split_off (allocaBase 0) 216 .full yFe) with [hY] as [hy0 [hy1 [hy2 [hy3 hy4]]]]
  iDestruct (uninit32_split_q4_off (allocaBase 0) 168) with [hu168] as [hq168 [hq176 [hq184 hq192]]]
  iDestruct (uninit8_split_bytes_off (allocaBase 0) 168) with [hq168] as [hb0 [hb1 [hb2 [hb3 [hb4 [hb5 [hb6 hb7]]]]]]]
  iDestruct (uninit8_split_bytes_off (allocaBase 0) 176) with [hq176] as [hb8 [hb9 [hb10 [hb11 [hb12 [hb13 [hb14 hb15]]]]]]]
  iDestruct (uninit8_split_bytes_off (allocaBase 0) 184) with [hq184] as [hb16 [hb17 [hb18 [hb19 [hb20 [hb21 [hb22 hb23]]]]]]]
  iDestruct (uninit8_split_bytes_off (allocaBase 0) 192) with [hq192] as [hb24 [hb25 [hb26 [hb27 [hb28 [hb29 [hb30 hb31]]]]]]]
  simp only [Nat.reduceAdd]
  v2_steps_flat; v2_jump_fast
  -- B7..B10: inlined to_bytes + sign bit -> ab+168, then decompress(sret, ab+168)
  v2_enter_blk GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwards_ir_7; v2_steps_flat; v2_jump_fast
  v2_enter_blk GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwards_ir_8; v2_steps_flat; v2_jump_fast
  v2_enter_blk GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwards_ir_9; v2_steps_flat; v2_jump_fast
  v2_enter_blk GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwards_ir_10; v2_steps_flat
  -- Join 32 bytes at ab+168 and fold to ySigned
  iDestruct (ptsTo_join8_off (allocaBase 0) 168 _ _ _ _ _ _ _ _) with [hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7] as hq0
  iDestruct (ptsTo_join8_off (allocaBase 0) 176 _ _ _ _ _ _ _ _) with [hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15] as hq1
  iDestruct (ptsTo_join8_off (allocaBase 0) 184 _ _ _ _ _ _ _ _) with [hb16 hb17 hb18 hb19 hb20 hb21 hb22 hb23] as hq2
  iDestruct (ptsTo_join8_off (allocaBase 0) 192 _ _ _ _ _ _ _ _) with [hb24 hb25 hb26 hb27 hb28 hb29 hb30 hb31] as hq3
  iDestruct (ptsTo_join_q4_168 (allocaBase 0) _ _ _ _ rfl rfl rfl rfl) with [hq0 hq1 hq2 hq3] as hyBs
  have hy_j := fe51_u64_join_off (allocaBase 0) 216 .full yFe
  simp only [Nat.reduceAdd] at hy_j
  iDestruct (hy_j) with [hy0 hy1 hy2 hy3 hy4] as hY
  iMod (fe51_reclaim (allocaBase 0 + 216#64) yFe) with [hY] as hu216
  obtain ⟨yVal, hy_val_eq, hy_bridge⟩ :=
    yVal_exists_of_chain uBytes uFe uMinus1 uPlus1 t19 t3 sFe invFe yFe
      huFe_tight hu_dec hsub_props.2 huPlus1_def ht19_fp ht3_fp
      (by rwa [iterFpSq_mont_eq] at hs_fp) hinv_fp hy_fp
  obtain ⟨ySigned, hySigned_def, hySigned_len⟩ :
      ∃ ySigned : List (BitVec 8),
        ySigned = (natToLeBytes 32 yVal).take 31 ++ [((natToLeBytes 32 yVal).getD 31 0#8) ||| (sign <<< 7)] ∧
        ySigned.length = 32 := ⟨_, rfl, length_packSigned _ _⟩
  let ry := fe51WeakReduce yFe.l0 yFe.l1 yFe.l2 yFe.l3 yFe.l4
  let qy := fe51Quot ry
  let v0 := ry.l0 + qy * 19#64
  let v1 := ry.l1 + (v0 >>> 51)
  let v2 := ry.l2 + (v1 >>> 51)
  let v3 := ry.l3 + (v2 >>> 51)
  let v4 := ry.l4 + (v3 >>> 51)
  have hySigned_pack :
      (let c : Fe51 := ⟨v0 &&& mask51, v1 &&& mask51, v2 &&& mask51, v3 &&& mask51, v4 &&& mask51⟩
       (packLimbs51ToBytes32 c).take 31 ++
         [((packLimbs51ToBytes32 c).getD 31 0#8) ||| (((a1.truncate 32).zeroExtend 64).truncate 8 <<< 7)]) = ySigned := by
    rw [trunc8_zext64, trunc8_trunc32, harg_1]
    change (fe51ToBytesPure yFe).take 31 ++ [((fe51ToBytesPure yFe).getD 31 0#8) ||| (sign <<< 7)] = ySigned
    rw [fe51ToBytesPure_eq_natToLeBytes hy_t.toWide, hy_val_eq, hySigned_def]
  have hyPack_ent :
      ptsTo (allocaBase 0 + 168#64) .full
        ([v0.truncate 8, (v0 >>> 8).truncate 8, (v0 >>> 16).truncate 8, (v0 >>> 24).truncate 8,
          (v0 >>> 32).truncate 8, (v0 >>> 40).truncate 8,
          (Arm64.evalBitfield .W32 .BFM (((v0 >>> 48).truncate 32).zeroExtend 64) ((v1.truncate 32).zeroExtend 64) 29 28).truncate 8,
          (v1 >>> 5).truncate 8] ++
         [(v1 >>> 13).truncate 8, (v1 >>> 21).truncate 8, (v1 >>> 29).truncate 8, (v1 >>> 37).truncate 8,
          ((Arm64.evalBitfield .W64 .UBFM 0#64 v1 45 50).truncate 32 ||| (v2.truncate 32 <<< 6)).truncate 8,
          (v2 >>> 2).truncate 8, (v2 >>> 10).truncate 8, (v2 >>> 18).truncate 8] ++
         [(v2 >>> 26).truncate 8, (v2 >>> 34).truncate 8, (v2 >>> 42).truncate 8,
          ((Arm64.evalBitfield .W64 .UBFM 0#64 v2 50 50).truncate 32 ||| (v3.truncate 32 <<< 1)).truncate 8,
          (v3 >>> 7).truncate 8, (v3 >>> 15).truncate 8, (v3 >>> 23).truncate 8, (v3 >>> 31).truncate 8] ++
         [(v3 >>> 39).truncate 8,
          ((Arm64.evalBitfield .W64 .UBFM 0#64 v3 47 50).truncate 32 ||| (v4.truncate 32 <<< 4)).truncate 8,
          (v4 >>> 4).truncate 8, (v4 >>> 12).truncate 8, (v4 >>> 20).truncate 8, (v4 >>> 28).truncate 8,
          (v4 >>> 36).truncate 8,
          ((Arm64.evalBitfield .W64 .UBFM 0#64 v4 44 50).truncate 32 |||
            (((a1.truncate 32).zeroExtend 64).truncate 32 <<< 7)).truncate 8]) ⊢
        ptsTo (allocaBase 0 + 168#64) .full ySigned := by
    refine Entails.of_eq ?_
    rw [pack32_signed_eq, hySigned_pack]
  conv at hyPack_ent => arg 1; dsimp only [v0, v1, v2, v3, v4, qy, ry, fe51WeakReduce, fe51Quot]
  simp only [trunc32_zext64] at hyPack_ent
  subst_dag
  simp only [lit_mask51, zext64_trunc32_19, umaddl_ushr51_19, trunc8_trunc32, trunc32_zext64]
  iDestruct (hyPack_ent) with [hyBs] as hyBs
  -- decompress(sret, ab+168)
  iApply (wpOps_call_decompress .full haddrDec hchkDec hdecomp_ok hySigned_len)
  dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL []; · iPureIntro; exact ⟨hout_bnd, ab_slot_bnd hab (off := 168) (sz := 32)⟩
  iSplitL []; · iExact hctx
  iFrame [hOut hyBs]
  iIntros hOut hyBs
  iMod (bupd_bytes32_uninit (allocaBase 0 + 168#64) ySigned hySigned_len) with [hyBs] as hu168
  iDestruct (toEd_alloca_rejoin_b5 (allocaBase 0)) with
    [hu0 hu40 hu80 hu120 ha160 hu168 hu200 ha208 hu216 hu256] as hAlloca
  v2_steps_flat; v2_jump_fast
  v2_enter_blk GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwards_ir_11; v2_steps_flat
  rw [← hy_bridge ySigned sign hySigned_def hne]
  wp_ret

/-- `0-sorry` `AbiCallOk` contract for `MontgomeryPoint::to_edwards`. -/
theorem montgomery_to_edwards_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr uPtr : BitVec 64) (dqU : Dfrac)
    (uBytes : List (BitVec 8)) (sign : BitVec 8)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom pl)
    (hven : ∀ off ∈ montgomeryToEdwardsCallOffsets,
      pl.veneerAt rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom.id off = none)
    (hto_bytes_ok : ∀ dst src dqIn fe,
      AbiCallOk onExit (pl.symAddr fe51ToBytesSym) ctx (fe51ToBytesSpec dst src dqIn fe))
    (hct_eq_ok : ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit
        (pl.atomAddr rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id)
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hpow22501_ok : ∀ dst src dqIn fe,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        ctx (fe51Pow22501Spec dst src dqIn fe))
    (hpow2k_ok : ∀ dst src dqIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dqIn fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hdecomp_ok : ∀ dst src dqIn yBs,
      AbiCallOk onExit (pl.symAddr edwardsDecompressSym) ctx (decompressSpec dst src dqIn yBs)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom.id)
      ctx (montgomeryToEdwardsSpec outPtr uPtr dqU uBytes sign) := by
  have hvenL : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded toEdAtom pl :=
    atomVeneersLoaded_of_offsets montgomeryToEdwardsCallOffsets toEd_relocs_mem hven
  have hv2 : ctx ⊢ FnSpecAt onExit (pl.atomAddr toEdAtom.id)
      (toEdCallSpec outPtr uPtr dqU uBytes sign) := by
    refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack
      toEdAtom
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsMachCFG
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsHints
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsIR
      (toEdCallSpec outPtr uPtr dqU uBytes sign)
      2240 hcode hvenL
      GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwards_decompiled
      ?_
      (hstack := by dsimp only [toEdCallSpec, CallSpec.sret2, CallSig.sret,
        GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsHints])
      (hnonnull := by decide)
      (hchkShape := toEd_chkShape)
    dsimp only [toEdCallSpec]
    v2_start as [#hctx [[%hp [hOut hU]] halloca]]
    rcases hp with ⟨rfl, rfl, harg_1, hlen, hout_al, hout_bnd, hu_bnd⟩
    have hab296 : (allocaBase 0).toNat + 296 ≤ Arm64.USER_VA_LIMIT := (hab 0 296 rfl).2
    have hchkTB := toEd_chkCall_toBytes pl
    have hchkCE := toEd_chkCall_ctEq32 pl
    have haddrTB : (VDec.V2.CallCfg.ofFn pl
        GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsMachCFG
        GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsHints 2240 .sysv).symAddr 2 =
        pl.symAddr fe51ToBytesSym := rfl
    have haddrCE : (VDec.V2.CallCfg.ofFn pl
        GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsMachCFG
        GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsHints 2240 .sysv).symAddr 5 =
        pl.atomAddr rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id :=
      BitVec.add_zero _
    have haddrM1 : VDec.V2.symAddrOfSigs pl
        GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsMachCFG.symSigs 6 + BitVec.ofInt 64 0 =
        pl.atomAddr mOneAtom.id := by
      dsimp only [VDec.V2.symAddrOfSigs, GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwardsMachCFG,
        List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD,
        AtomSep.ObjLink.LinkPlacement.targetBase]
      rw [BitVec.add_zero, show (BitVec.ofInt 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]; rfl
    iDestruct (Entails.trans hro (roData_fe51MinusOne pl)) with [#hctx] as [%hro_p #hRoM1]
    have hro_bnd64 : (pl.atomAddr mOneAtom.id).toNat + 40 ≤ 2 ^ 64 := by
      have hU : (2 : Nat) ^ 48 ≤ 2 ^ 64 := by decide
      have := hro_p.2; dsimp only [mOneAtom]; omega
    obtain ⟨uFe, huFe_def, huFe_tight, hu_dec⟩ :
        ∃ uFe : Fe51, uFe = fe51FromBytes uBytes ∧ Fe51Tight uFe ∧ fe51ToFp uFe = decodeU255 uBytes % p25519 :=
      ⟨fe51FromBytes uBytes, rfl, fe51FromBytes_tight uBytes, by
        rw [fe51ToFp_fe51FromBytes hlen]; unfold decodeU255; rw [List.take_of_length_le (by omega)]⟩
    obtain ⟨uBs, huBs_def, huBs_len⟩ : ∃ uBs, uBs = natToLeBytes 32 (fe51ToFp uFe) ∧ uBs.length = 32 :=
      ⟨_, rfl, length_natToLeBytes_32 _⟩
    obtain ⟨mBs, hmBs_def, hmBs_len⟩ : ∃ mBs, mBs = natToLeBytes 32 (fe51ToFp fe51MinusOne) ∧ mBs.length = 32 :=
      ⟨_, rfl, length_natToLeBytes_32 _⟩
    obtain ⟨eqM1, heqM1⟩ : ∃ eqM1 : Bool, eqM1 = (decodeU255 uBytes % p25519 == p25519 - 1) := ⟨_, rfl⟩
    iDestruct (toEd_alloca_split_entry (allocaBase 0)) with [halloca] as [ha0 [ha168 [ha200 [ha216 ha248]]]]
    iDestruct (uninit32_split_q4_off (allocaBase 0) 168) with [ha168] as [hq0 [hq1 [hq2 hq3]]]
    iDestruct (uninit8_split_bytes_off (allocaBase 0) 168) with [hq0] as [hb0 [hb1 [hb2 [hb3 [hb4 [hb5 [hb6 hb7]]]]]]]
    iDestruct (uninit8_split_bytes_off (allocaBase 0) 176) with [hq1] as [hb8 [hb9 [hb10 [hb11 [hb12 [hb13 [hb14 hb15]]]]]]]
    iDestruct (uninit8_split_bytes_off (allocaBase 0) 184) with [hq2] as [hb16 [hb17 [hb18 [hb19 [hb20 [hb21 [hb22 hb23]]]]]]]
    iDestruct (uninit8_split_bytes_off (allocaBase 0) 192) with [hq3] as [hb24 [hb25 [hb26 [hb27 [hb28 [hb29 [hb30 hb31]]]]]]]
    simp only [Nat.reduceAdd]
    -- B0: 5 overlapping unaligned 64-bit loads from uBytes (offsets 0, 6, 12, 19, 24)
    v2_enter_blk GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwards_ir_0
    have hs0 := ptsTo_split_u64_zero a1 dqU uBytes hlen
    have hs6 := ptsTo_split_u64_slice a1 dqU uBytes 6 hlen (by decide)
    have hs12 := ptsTo_split_u64_slice a1 dqU uBytes 12 hlen (by decide)
    have hs19 := ptsTo_split_u64_slice a1 dqU uBytes 19 hlen (by decide)
    have hs24 := ptsTo_split_u64_slice a1 dqU uBytes 24 hlen (by decide)
    iDestruct (Entails.of_eq hs0) with [hU] as [hU0 hU0r]; iterate 3 v2_step_flat
    iDestruct (Entails.of_eq hs0.symm) with [hU0 hU0r] as hU
    iDestruct (Entails.of_eq hs6) with [hU] as [hU6 [hU6a hU6b]]; iterate 3 v2_step_flat
    iDestruct (Entails.of_eq hs6.symm) with [hU6 hU6a hU6b] as hU
    iDestruct (Entails.of_eq hs12) with [hU] as [hU12 [hU12a hU12b]]; iterate 3 v2_step_flat
    iDestruct (Entails.of_eq hs12.symm) with [hU12 hU12a hU12b] as hU
    iDestruct (Entails.of_eq hs19) with [hU] as [hU19 [hU19a hU19b]]; iterate 9 v2_step_flat
    iDestruct (Entails.of_eq hs19.symm) with [hU19 hU19a hU19b] as hU
    iDestruct (Entails.of_eq hs24) with [hU] as [hU24 [hU24a hU24b]]; iterate 6 v2_step_flat
    iDestruct (Entails.of_eq hs24.symm) with [hU24 hU24a hU24b] as hU
    v2_steps_flat; v2_jump_fast
    v2_enter_blk GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwards_ir_1; v2_steps_flat; v2_jump_fast
    v2_enter_blk GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwards_ir_2; v2_steps_flat; v2_jump_fast
    v2_enter_blk GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwards_ir_3; v2_steps_flat
    -- Rejoin uBs at ab+168 and fold via pack32_bfm_eq
    iDestruct (ptsTo_join8_off (allocaBase 0) 168 _ _ _ _ _ _ _ _) with [hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7] as hq0
    iDestruct (ptsTo_join8_off (allocaBase 0) 176 _ _ _ _ _ _ _ _) with [hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15] as hq1
    iDestruct (ptsTo_join8_off (allocaBase 0) 184 _ _ _ _ _ _ _ _) with [hb16 hb17 hb18 hb19 hb20 hb21 hb22 hb23] as hq2
    iDestruct (ptsTo_join8_off (allocaBase 0) 192 _ _ _ _ _ _ _ _) with [hb24 hb25 hb26 hb27 hb28 hb29 hb30 hb31] as hq3
    iDestruct (ptsTo_join_q4_168 (allocaBase 0) _ _ _ _ rfl rfl rfl rfl) with [hq0 hq1 hq2 hq3] as huBs
    have hul0 : (Arm64.word64OfBytesLE uBytes 0 &&& mask51) = uFe.l0 := by rw [huFe_def]; rfl
    have hul1 : ((Arm64.word64OfBytesLE uBytes 6 >>> 3) &&& mask51) = uFe.l1 := by rw [huFe_def]; rfl
    have hul2 : ((Arm64.word64OfBytesLE uBytes 12 >>> 6) &&& mask51) = uFe.l2 := by rw [huFe_def]; rfl
    have hul3 : ((Arm64.word64OfBytesLE uBytes 19 >>> 1) &&& mask51) = uFe.l3 := by rw [huFe_def]; rfl
    have hul4 : ((Arm64.word64OfBytesLE uBytes 24 >>> 12) &&& mask51) = uFe.l4 := by rw [huFe_def]; rfl
    let qu := fe51Quot uFe
    let u0 := uFe.l0 + qu * 19#64
    let u1 := uFe.l1 + (u0 >>> 51)
    let u2 := uFe.l2 + (u1 >>> 51)
    let u3 := uFe.l3 + (u2 >>> 51)
    let u4 := uFe.l4 + (u3 >>> 51)
    have huBs_pack : packLimbs51ToBytes32 ⟨u0 &&& mask51, u1 &&& mask51, u2 &&& mask51, u3 &&& mask51, u4 &&& mask51⟩ = uBs := by
      change packLimbs51ToBytes32 (fe51CanonFromWeak uFe) = uBs
      rw [fe51CanonFromWeak_of_eq_fromBytes huFe_def, ← fe51ToBytesPure,
          fe51ToBytesPure_eq_natToLeBytes huFe_tight.toWide, huBs_def]
    have huPack_ent :
        ptsTo (allocaBase 0 + 168#64) .full
          ([u0.truncate 8, (u0 >>> 8).truncate 8, (u0 >>> 16).truncate 8, (u0 >>> 24).truncate 8,
            (u0 >>> 32).truncate 8, (u0 >>> 40).truncate 8,
            (Arm64.evalBitfield .W32 .BFM (((u0 >>> 48).truncate 32).zeroExtend 64) ((u1.truncate 32).zeroExtend 64) 29 28).truncate 8,
            (u1 >>> 5).truncate 8] ++
           [(u1 >>> 13).truncate 8, (u1 >>> 21).truncate 8, (u1 >>> 29).truncate 8, (u1 >>> 37).truncate 8,
            (Arm64.evalBitfield .W32 .BFM (((u1 >>> 45).truncate 32).zeroExtend 64) ((u2.truncate 32).zeroExtend 64) 26 25).truncate 8,
            (u2 >>> 2).truncate 8, (u2 >>> 10).truncate 8, (u2 >>> 18).truncate 8] ++
           [(u2 >>> 26).truncate 8, (u2 >>> 34).truncate 8, (u2 >>> 42).truncate 8,
            (Arm64.evalBitfield .W32 .BFM (((u2 >>> 50).truncate 32).zeroExtend 64) ((u3.truncate 32).zeroExtend 64) 31 30).truncate 8,
            (u3 >>> 7).truncate 8, (u3 >>> 15).truncate 8, (u3 >>> 23).truncate 8, (u3 >>> 31).truncate 8] ++
           [(u3 >>> 39).truncate 8,
            (Arm64.evalBitfield .W32 .BFM (((u3 >>> 47).truncate 32).zeroExtend 64) ((u4.truncate 32).zeroExtend 64) 28 27).truncate 8,
            (u4 >>> 4).truncate 8, (u4 >>> 12).truncate 8, (u4 >>> 20).truncate 8, (u4 >>> 28).truncate 8,
            (u4 >>> 36).truncate 8, (Arm64.evalBitfield .W64 .UBFM 0#64 u4 44 50).truncate 8]) ⊢
          ptsTo (allocaBase 0 + 168#64) .full uBs := by
      refine Entails.of_eq ?_; rw [pack32_bfm_eq, huBs_pack]
    conv at huPack_ent => arg 1; dsimp only [u0, u1, u2, u3, u4, qu, fe51Quot]
    subst_dag
    simp only [ubfm64_3_53, ubfm64_6_56, ubfm64_1_51, ubfm64_12_62, lit_mask51,
      zext64_19, umaddl_ushr51_19, trunc8_trunc32, trunc32_zext64,
      bv32_zero_or_l, hul0, hul1, hul2, hul3, hul4]
    iDestruct (huPack_ent) with [huBs] as huBs
    -- fe51ToBytes(ab+216, mOne)
    rw [haddrM1]
    iApply (wpOps_call_fe51ToBytes .discarded haddrTB hchkTB hto_bytes_ok fe51MinusOne_tight.toWide)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd hab296 (off := 216) (sz := 32), hro_bnd64⟩
    iSplitL []; · iExact hctx
    iFrame [ha216]
    iSplitL []; · iExact hRoM1
    iIntros hmBs _hRoDrop
    iDestruct (Entails.of_eq (congrArg (ptsTo (allocaBase 0 + 216#64) .full) hmBs_def.symm)) with [hmBs] as hmBs
    v2_steps_flat
    -- subtleCtEq32(ab+168, ab+216)
    iApply (wpOps_call_subtleCtEq32 .full .full haddrCE hchkCE hct_eq_ok huBs_len hmBs_len)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨ab_slot_bnd hab296 (off := 168) (sz := 32),
      ab_slot_bnd hab296 (off := 216) (sz := 32)⟩
    iSplitL []; · iExact hctx
    iFrame [huBs hmBs]
    iIntros huBs hmBs
    have hct_eq := ct_eq_minus_one_eq uBytes uBs mBs uFe fe51MinusOne eqM1 huBs_def hmBs_def
      fe51ToFp_minusOne hu_dec heqM1
    have hbool_eq : (uBs == mBs) = eqM1 := by
      cases h1 : (uBs == mBs) <;> cases h2 : eqM1 <;> simp_all
    rw [hbool_eq]
    iMod (bupd_bytes32_uninit (allocaBase 0 + 168#64) uBs huBs_len) with [huBs] as hu168
    iMod (bupd_bytes32_uninit (allocaBase 0 + 216#64) mBs hmBs_len) with [hmBs] as hu216
    iDestruct (toEd_alloca_rejoin_entry (allocaBase 0)) with [ha0 hu168 ha200 hu216 ha248] as hAlloca
    cases h_eq : eqM1
    · have hne : (decodeU255 uBytes % p25519 == p25519 - 1) = false := heqM1 ▸ h_eq
      v2_steps_flat
      iApply (VDec.V2.wpOpsG_nil (A := VDec.V2.arm64V2Arch))
      refine wpTerm_condBr_true rfl ?_
      dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.map]
      iApply (toEd_b5_ok a0 a1 a2 dqU uBytes sign uFe harg_1 hout_bnd hab296 huFe_tight hu_dec hne
        hpow22501_ok hpow2k_ok hmul_ok hdecomp_ok _)
      iSplitL []; · iExact hctx
      iFrame
    · have heq : (decodeU255 uBytes % p25519 == p25519 - 1) = true := heqM1 ▸ h_eq
      v2_steps_flat
      iApply (VDec.V2.wpOpsG_nil (A := VDec.V2.arm64V2Arch))
      refine wpTerm_condBr_false rfl ?_
      dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.map]
      iDestruct (uninit168_split_8_160 a0) with [hOut] as [hOut0 hOut8]
      v2_enter_blk GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwards_ir_4; v2_steps_flat; v2_jump_fast
      v2_enter_blk GeneratedLean.VDec.MontToEdwardsDecomp.montToEdwards_ir_11; v2_steps_flat
      rw [montToEdwardsPure_of_eq_neg_one uBytes (sign.toNat &&& 1) heq]
      dsimp only [optEd51PtsTo, AtomSep.ptsToU64]
      wp_ret
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => Entails.rfl) hv2
  dsimp only [montgomeryToEdwardsSpec, toEdCallSpec, CallSpec.sret2]
  rw [sret2_readArgs]
  exact Entails.rfl

end LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryToEdwards
