/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.AutoSampleRateMeta -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleSponge -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
public meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoSampleRateMeta -- proof-setup: allow-public-import
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase

/-!
# `SampleNTT` Initial 9-Block `SHAKE-128` Rate Unpacking (`Encaps1SampleUnpack`)

Proves `step_unpack_init` (`+0x1be8 .. +0x21cc`), split across `step_unpack_u02` (`+0x1be8 -> +0x1ec8`)
and `step_unpack_u35` (`+0x1ec8 -> +0x21cc`) for fast elaboration and low kernel memory
(`LibsignalBinary`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleUnpack

private theorem unp_fast_word32_eq {xs : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off xs) = w) :
    AsmCore.word32OfBytesLE xs off = w := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]; exact h

private theorem unp_fast_len_eq {xs : List (BitVec 8)} {n : Nat}
    (h : AtomSep.Process.fastLenBytes xs = n) :
    xs.length = n := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; exact h

private meta def evalNatFast? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  match ec with
  | .lit (.natVal n) => some n
  | _ =>
    if ec.isAppOfArity ``OfNat.ofNat 3 then
      match (ec.getArg! 1).cleanupAnnotations with
      | .lit (.natVal n) => some n
      | _ => none
    else none

private meta def evalBv32Fast? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``BitVec.ofNat 2 then
    if evalNatFast? (ec.getArg! 0) == some 32 then evalNatFast? (ec.getArg! 1) else none
  else if ec.isAppOfArity ``OfNat.ofNat 3 then evalNatFast? (ec.getArg! 1)
  else none

private meta partial def rewriteFastStepProof (e : Lean.Expr) :
    Lean.MonadCacheT Lean.ExprStructEq Lean.Expr Lean.MetaM Lean.Expr :=
  Lean.checkCache (⟨e⟩ : Lean.ExprStructEq) fun _ => do
    if e.isAppOfArity ``id 2 then
      let ty := (e.getArg! 0).cleanupAnnotations
      if let some (eqTy, lhs, rhs) := ty.eq? then
        let lhsC := lhs.cleanupAnnotations
        if lhsC.isAppOfArity ``Arm64.decode 1 then
          let wArg := lhsC.getArg! 0
          if let some wNat := evalBv32Fast? wArg then
            let rhsC := rhs.cleanupAnnotations
            if rhsC.isAppOfArity ``Option.some 2 then
              if let some prf ← LibsignalBinary.Proofs.Crypto.MlKem.SimdStep.mkFastDecodeProofCore?
                  wNat.toUInt32 wArg (rhsC.getArg! 1) then
                return prf
        else if lhsC.isAppOfArity ``AsmCore.word32OfBytesLE 2 then
          let bsExpr := lhsC.getArg! 0; let offExpr := lhsC.getArg! 1
          if !bsExpr.hasLooseBVars && !bsExpr.hasFVar && !offExpr.hasLooseBVars && !rhs.hasLooseBVars &&
             (evalNatFast? offExpr).isSome then
            let bv32Ty := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 32)
            let hFast ← Lean.Meta.mkExpectedTypeHint
              (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) bv32Ty rhs)
              (← Lean.Meta.mkEq (Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.headWord4)
                (Lean.mkApp2 (Lean.mkConst ``AtomSep.Process.fastDropBytes) offExpr bsExpr)) rhs)
            return Lean.mkAppN (Lean.mkConst ``unp_fast_word32_eq) #[bsExpr, offExpr, rhs, hFast]
        else if eqTy.cleanupAnnotations.isConstOf ``Nat && lhsC.isAppOfArity ``List.length 2 then
          let elemTy := (lhsC.getArg! 0).cleanupAnnotations
          let bsExpr := lhsC.getArg! 1
          if elemTy.isAppOfArity ``BitVec 1 && evalNatFast? (elemTy.getArg! 0) == some 8 &&
             !bsExpr.hasLooseBVars && !bsExpr.hasFVar && !rhs.hasLooseBVars then
            if let some nVal := evalNatFast? rhs then
              if nVal > 16 then
                let hFast ← Lean.Meta.mkExpectedTypeHint
                  (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) rhs)
                  (← Lean.Meta.mkEq (Lean.mkApp (Lean.mkConst ``AtomSep.Process.fastLenBytes) bsExpr) rhs)
                return Lean.mkAppN (Lean.mkConst ``unp_fast_len_eq) #[bsExpr, rhs, hFast]
    match e with
    | .app f a => return e.updateApp! (← rewriteFastStepProof f) (← rewriteFastStepProof a)
    | .lam _ t b _ => return e.updateLambdaE! t (← rewriteFastStepProof b)
    | .letE _ t v b _ => return e.updateLetE! t (← rewriteFastStepProof v) (← rewriteFastStepProof b)
    | .mdata _ b => return e.updateMData! (← rewriteFastStepProof b)
    | _ => return e

local syntax (name := unpFastNttNoLatchTac) "fast_ntt768_nolatch " "to " num : tactic

@[local tactic unpFastNttNoLatchTac]
private meta def elabUnpFastNttNoLatch : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_ntt768_nolatch to $stopStx:num) => Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let mSeg ← g.withContext do Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
    let gRem ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.ntt768ChunkStepsCore
      mSeg.mvarId! (chunkSize := 64) (stopOff? := some stopStx.getNat) (latchMode := .never)
    g.withContext do
      g.assign (← (rewriteFastStepProof (← Lean.instantiateMVars mSeg)).run)
    Lean.Elab.Tactic.replaceMainGoal [gRem]
  | _ => Lean.Elab.throwUnsupportedSyntax

public section

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (MachineRegs SimdRegs SepProp Entails Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom Encaps1LoadedCtx ctx_ser
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue (sampleNttConstSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase (sAbs sampleNttConstKeep)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleSponge (sponge6ExitRegs sponge6ExitStack)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (scratchSlot)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (KeccakState keccakF1600 keccakExtractRate)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (shake128FirstBlocks)

/-! ## 1. Post-Unpack (`+0x21cc`) Register & Stack State and Sub-Atoms (`+0x1be8 .. +0x21cc`) -/

@[expose] def unpackInitRegs (rb : MachineRegs) (pl : LinkPlacement) (sp : BitVec 64) (r : Nat)
    (sA sB sC : KeccakState) : MachineRegs :=
  { rb with
    sp := sp, x8 := BitVec.ofNat 64 (r + 1), x9 := 0#64, x10 := (sp + 0x8b0#64) + 11#64,
    x19 := pl.atomAddr keccakRcAtom.id, x20 := sp + 0x10d0#64, x21 := sp + 0x30c0#64,
    x22 := BitVec.ofNat 64 r, x23 := sp + 0x9b8#64, x24 := 544#64, x25 := sp + 0x37c8#64,
    x26 := (sp + 0x36c0#64) + 11#64, x27 := 256#64, x28 := sp + 0x36c0#64, x29 := sp + 0x4240#64,
    simd := SimdRegs.mk
      (dualLane sC sC 3) rb.simd.v1 rb.simd.v2 rb.simd.v3
      rb.simd.v4 (dualLane sA sB 14) (dualLane sC sC 18) rb.simd.v7
      (dualLane sC sC 19) (dualLane sA sB 12) (dualLane sA sB 3) (dualLane sA sB 9)
      (dualLane sA sB 5) (dualLane sC sC 4) (dualLane sA sB 10) (dualLane sA sB 1)
      (dualLane sC sC 13) rb.simd.v17 (dualLane sA sB 0) rb.simd.v19
      rb.simd.v20 (dualLane sA sB 7) rb.simd.v22 (dualLane sA sB 16)
      (dualLane sA sB 13) (dualLane sA sB 11) (dualLane sA sB 4) (dualLane sA sB 19)
      (dualLane sA sB 8) rb.simd.v29 rb.simd.v30 (dualLane sA sB 18) }

@[expose] def unpackInitStack (sp : BitVec 64) (sA sB sC : KeccakState) : SepProp :=
  ptsTo (sp + 0x3f0#64) .full (leBytes128 (dualLane sA sB 20)) ∗ ptsTo (sp + 0x400#64) .full (leBytes128 (dualLane sA sB 0)) ∗
  ptsTo (sp + 0x410#64) .full (leBytes128 (dualLane sA sB 10)) ∗ ptsTo (sp + 0x420#64) .full (leBytes128 (dualLane sA sB 5)) ∗
  ptsTo (sp + 0x430#64) .full (leBytes128 (dualLane sA sB 16)) ∗ ptsTo (sp + 0x440#64) .full (leBytes128 (dualLane sA sB 11)) ∗
  ptsTo (sp + 0x450#64) .full (leBytes128 (dualLane sA sB 12)) ∗ ptsTo (sp + 0x460#64) .full (leBytes128 (dualLane sA sB 17)) ∗
  ptsTo (sp + 0x470#64) .full (leBytes128 (dualLane sA sB 6)) ∗ ptsTo (sp + 0x480#64) .full (leBytes128 (dualLane sC sC 21)) ∗
  ptsTo (sp + 0x490#64) .full (leBytes128 (dualLane sA sB 21)) ∗ ptsTo (sp + 0x4a0#64) .full (leBytes128 (dualLane sC sC 22)) ∗
  scratchSlot (sp + 0x4e0#64) ∗ scratchSlot (sp + 0x4f0#64) ∗ scratchSlot (sp + 0x500#64) ∗ scratchSlot (sp + 0x510#64) ∗
  ptsTo (sp + 0x520#64) .full (leBytes128 (dualLane sC sC 20)) ∗ scratchSlot (sp + 0x530#64) ∗ scratchSlot (sp + 0x540#64) ∗
  scratchSlot (sp + 0x550#64) ∗ scratchSlot (sp + 0x560#64) ∗ scratchSlot (sp + 0x570#64) ∗ scratchSlot (sp + 0x580#64) ∗
  scratchSlot (sp + 0x590#64) ∗ scratchSlot (sp + 0x5a0#64) ∗ ptsTo (sp + 0x5b0#64) .full (leBytes128 (dualLane sC sC 0)) ∗
  scratchSlot (sp + 0x5c0#64) ∗ ptsTo (sp + 0x5d0#64) .full (leBytes128 (dualLane sC sC 15)) ∗ scratchSlot (sp + 0x5e0#64) ∗
  scratchSlot (sp + 0x5f0#64) ∗ scratchSlot (sp + 0x600#64) ∗ scratchSlot (sp + 0x610#64) ∗
  ptsTo (sp + 0x620#64) .full (leBytes128 (dualLane sC sC 10)) ∗ ptsTo (sp + 0x630#64) .full (leBytes128 (dualLane sC sC 5)) ∗
  ptsTo (sp + 0x640#64) .full (leBytes128 (dualLane sC sC 6)) ∗ ptsTo (sp + 0x650#64) .full (leBytes128 (dualLane sC sC 7)) ∗
  ptsTo (sp + 0x660#64) .full (leBytes128 (dualLane sC sC 2)) ∗ ptsTo (sp + 0x670#64) .full (leBytes128 (dualLane sC sC 13)) ∗
  ptsTo (sp + 0x680#64) .full (leBytes128 (dualLane sC sC 3)) ∗ ptsTo (sp + 0x690#64) .full (leBytes128 (dualLane sA sB 1)) ∗
  ptsTo (sp + 0x6a0#64) .full (leBytes128 (dualLane sA sB 13)) ∗ ptsTo (sp + 0x6b0#64) .full (leBytes128 (dualLane sC sC 16)) ∗
  ptsTo (sp + 0x6c0#64) .full (leBytes128 (dualLane sC sC 11)) ∗ ptsTo (sp + 0x6d0#64) .full (leBytes128 (dualLane sC sC 12)) ∗
  scratchSlot (sp + 0x6f0#64) ∗ scratchSlot (sp + 0x710#64) ∗ ptsTo (sp + 0x720#64) .full (leBytes128 (dualLane sA sB 15)) ∗
  scratchSlot (sp + 0x730#64) ∗ scratchSlot (sp + 0x740#64) ∗ ptsTo (sp + 0x750#64) .full (leBytes128 (dualLane sC sC 17)) ∗
  ptsTo (sp + 0x760#64) .full (leBytes128 (dualLane sA sB 7)) ∗ ptsTo (sp + 0x770#64) .full (leBytes128 (dualLane sA sB 23)) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane sC sC 8)) ∗ ptsTo (sp + 0x790#64) .full (leBytes128 (dualLane sA sB 18)) ∗
  ptsTo (sp + 0x7a0#64) .full (leBytes128 (dualLane sA sB 8)) ∗ ptsTo (sp + 0x7b0#64) .full (leBytes128 (dualLane sA sB 9)) ∗
  ptsTo (sp + 0x7c0#64) .full (leBytes128 (dualLane sC sC 24)) ∗ ptsTo (sp + 0x7d0#64) .full (leBytes128 (dualLane sC sC 1)) ∗
  ptsTo (sp + 0x7e0#64) .full (leBytes128 (dualLane sA sB 2)) ∗ scratchSlot (sp + 0x7f0#64) ∗ scratchSlot (sp + 0x800#64) ∗
  ptsTo (sp + 0x810#64) .full (leBytes128 (dualLane sC sC 14)) ∗ ptsTo (sp + 0x820#64) .full (leBytes128 (dualLane sC sC 9)) ∗
  ptsTo (sp + 0x830#64) .full (leBytes128 (dualLane sA sB 19)) ∗ ptsTo (sp + 0x840#64) .full (leBytes128 (dualLane sA sB 22)) ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 (dualLane sA sB 3)) ∗ ptsTo (sp + 0x860#64) .full (leBytes128 (dualLane sA sB 14)) ∗
  ptsTo (sp + 0x870#64) .full (leBytes128 (dualLane sA sB 24)) ∗ scratchSlot (sp + 0x880#64) ∗
  ptsTo (sp + 0x890#64) .full (leBytes128 (dualLane sA sB 4)) ∗ ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane sC sC 23))

private theorem parent_len_ser : encapsulate1SerializedAtom.bytes.length = 31732 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

private def u0Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x1be8 0x100
private def u1Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x1ce8 0x100
private def u2Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x1de8 0xe0
private def u3Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x1ec8 0x100
private def u4Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x1fc8 0x110
private def u5Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x20d8 0xf4

private noncomputable def fastMatchAll : List (List (BitVec 8)) → List (BitVec 8) → Bool
  | [], _ => true
  | s :: ss, rest =>
    match AtomSep.Process.fastMatchBytes s rest with
    | none => false
    | some rem => fastMatchAll ss rem

private theorem fastMatchAll_sound :
    ∀ (ss : List (List (BitVec 8))) (rest : List (BitVec 8)),
      fastMatchAll ss rest = true → ∃ tail, rest = ss.flatten ++ tail
  | [], rest, _ => ⟨rest, rfl⟩
  | s :: ss, rest, h => by
    unfold fastMatchAll at h
    cases hm : AtomSep.Process.fastMatchBytes s rest with
    | none => rw [hm] at h; cases h
    | some rem =>
      rw [hm] at h
      have hs := AtomSep.Process.fastMatchBytes_sound s hm
      rcases fastMatchAll_sound ss rem h with ⟨tail, ht⟩
      exact ⟨tail, by rw [hs, ht, List.flatten_cons, List.append_assoc]⟩

private theorem unpack_norel_win :
    encapsulate1SerializedAtom.relocs.all (fun r => decide (r.offset < 0x1be8 ∨ 0x21cc ≤ r.offset)) = true := by
  decide

private theorem unpack_norel {start len : Nat}
    (hge : 0x1be8 ≤ start := by decide) (hle : start + len ≤ 0x21cc := by decide) :
    encapsulate1SerializedAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by
  have hwin := List.all_eq_true.mp unpack_norel_win
  rw [List.all_eq_true]
  intro r hr
  have h := of_decide_eq_true (hwin r hr)
  exact decide_eq_true (by omega)

private theorem unpack_all_slices :
    u0Bytes = (encapsulate1SerializedAtom.bytes.drop 0x1be8).take 0x100 ∧
    u1Bytes = (encapsulate1SerializedAtom.bytes.drop 0x1ce8).take 0x100 ∧
    u2Bytes = (encapsulate1SerializedAtom.bytes.drop 0x1de8).take 0xe0 ∧
    u3Bytes = (encapsulate1SerializedAtom.bytes.drop 0x1ec8).take 0x100 ∧
    u4Bytes = (encapsulate1SerializedAtom.bytes.drop 0x1fc8).take 0x110 ∧
    u5Bytes = (encapsulate1SerializedAtom.bytes.drop 0x20d8).take 0xf4 := by
  have hm : fastMatchAll [u0Bytes, u1Bytes, u2Bytes, u3Bytes, u4Bytes, u5Bytes]
      (AtomSep.Process.fastDropBytes 0x1be8 encapsulate1SerializedAtom.bytes) = true := rfl
  rcases fastMatchAll_sound _ _ hm with ⟨tail, htail⟩
  rw [AtomSep.Process.fastDropBytes_eq_drop] at htail
  have step : ∀ {s rest : List (BitVec 8)} {off len : Nat},
      encapsulate1SerializedAtom.bytes.drop off = s ++ rest →
      AtomSep.Process.fastLenBytes s = len →
      s = (encapsulate1SerializedAtom.bytes.drop off).take len ∧
      encapsulate1SerializedAtom.bytes.drop (off + len) = rest := by
    intro s rest off len h hlen
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    refine ⟨by rw [h, ← hlen, List.take_left], ?_⟩
    rw [← List.drop_drop, h, ← hlen, List.drop_left]
  simp only [List.flatten_cons, List.flatten_nil, List.nil_append, List.append_assoc] at htail
  obtain ⟨h0, r0⟩ := step htail (len := 0x100) rfl
  obtain ⟨h1, r1⟩ := step r0 (len := 0x100) rfl
  obtain ⟨h2, r2⟩ := step r1 (len := 0xe0) rfl
  obtain ⟨h3, r3⟩ := step r2 (len := 0x100) rfl
  obtain ⟨h4, r4⟩ := step r3 (len := 0x110) rfl
  obtain ⟨h5, _⟩ := step r4 (len := 0xf4) rfl
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private theorem cal_u0 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 250 u0Bytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1be8#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 250) (start := 0x1be8) (len := 0x100) unpack_all_slices.1 (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) unpack_norel)
private theorem cal_u1 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 251 u1Bytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1ce8#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 251) (start := 0x1ce8) (len := 0x100) unpack_all_slices.2.1 (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) unpack_norel)
private theorem cal_u2 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 252 u2Bytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1de8#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 252) (start := 0x1de8) (len := 0xe0) unpack_all_slices.2.2.1 (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) unpack_norel)
private theorem cal_u3 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 253 u3Bytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1ec8#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 253) (start := 0x1ec8) (len := 0x100) unpack_all_slices.2.2.2.1 (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) unpack_norel)
private theorem cal_u4 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 254 u4Bytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1fc8#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 254) (start := 0x1fc8) (len := 0x110) unpack_all_slices.2.2.2.2.1 (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) unpack_norel)
private theorem cal_u5 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 255 u5Bytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x20d8#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 255) (start := 0x20d8) (len := 0xf4) unpack_all_slices.2.2.2.2.2 (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) unpack_norel)


/-! ## 2. Split Unpack Halves (`+0x1be8 -> +0x1ec8` and `+0x1ec8 -> +0x21cc`) -/

set_option maxRecDepth 262144 in
private def unpackMidPre (rbEnd : MachineRegs) (pl : LinkPlacement) (sp : BitVec 64) (r : Nat)
    (seed : List (BitVec 8)) (sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 : KeccakState)
    (st_3 st_4 : BitVec 128) (R_rem : SepProp) : SepProp :=
  regsOwn {
    x0 := rbEnd.x0, x1 := rbEnd.x1, x2 := rbEnd.x2, x3 := rbEnd.x3, x4 := rbEnd.x4, x5 := rbEnd.x5,
    x6 := rbEnd.x6, x7 := rbEnd.x7, x8 := Add.add (BitVec.ofNat 64 r) 1#64, x9 := 0#64, x10 := sp + 2235#64,
    x11 := rbEnd.x11, x12 := rbEnd.x12, x13 := rbEnd.x13, x14 := rbEnd.x14, x15 := rbEnd.x15,
    x16 := rbEnd.x16, x17 := rbEnd.x17, x18 := rbEnd.x18, x19 := pl.atomAddr keccakRcAtom.id,
    x20 := sp + 4304#64, x21 := sp + 12480#64, x22 := BitVec.ofNat 64 r, x23 := sp + 2488#64,
    x24 := 544#64, x25 := sp + 14280#64, x26 := sp + 14016#64 + 11#64, x27 := 256#64,
    x28 := sp + 14016#64, x29 := sp + 16960#64, x30 := rbEnd.x30,
    sp := sp, pstate := rbEnd.pstate, fpsr := rbEnd.fpsr,
    simd := {
      v0 := Ntt768SimdBase.simdZip1_2d (dualLane sA2 sB2 12) (dualLane sA2 sB2 13),
      v1 := Ntt768SimdBase.simdZip1_2d (dualLane sA2 sB2 14) (dualLane sA2 sB2 15),
      v2 := Ntt768SimdBase.simdZip1_2d (dualLane sA2 sB2 16) (dualLane sA2 sB2 17),
      v3 := dualLane sA2 sB2 18,
      v4 := Ntt768SimdBase.simdZip2_2d (dualLane sA1 sB1 0) (dualLane sA1 sB1 1),
      v5 := dualLane sA2 sB2 17, v6 := dualLane sA1 sB1 16, v7 := dualLane sA1 sB1 8,
      v8 := dualLane sC3 sC3 4, v9 := dualLane sA3 sB3 12, v10 := dualLane sA3 sB3 3,
      v11 := dualLane sA3 sB3 9, v12 := dualLane sA1 sB1 15, v13 := dualLane sC3 sC3 17,
      v14 := dualLane sA3 sB3 10, v15 := dualLane sA3 sB3 1, v16 := dualLane sA3 sB3 5,
      v17 := dualLane sA3 sB3 8, v18 := dualLane sA3 sB3 0, v19 := dualLane sA3 sB3 14,
      v20 := dualLane sA1 sB1 17, v21 := dualLane sA1 sB1 2, v22 := dualLane sA1 sB1 12,
      v23 := dualLane sA3 sB3 16, v24 := dualLane sA3 sB3 13, v25 := dualLane sA3 sB3 11,
      v26 := dualLane sA3 sB3 4, v27 := dualLane sA3 sB3 19, v28 := dualLane sA1 sB1 9,
      v29 := dualLane sA1 sB1 10, v30 := dualLane sC3 sC3 19, v31 := dualLane sA3 sB3 18 } } ∗
  ptsTo (sp + 560#64) .full (leBytes128 (dualLane sA2 sB2 18)) ∗ ptsTo (sp + 2224#64 + 248#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA2 sB2 10) (dualLane sA2 sB2 11))) ∗
  ptsTo (sp + 1344#64) .full (leBytes128 (dualLane sA2 sB2 17)) ∗ ptsTo (sp + 496#64) .full (leBytes128 (dualLane sA2 sB2 16)) ∗
  ptsTo (sp + 2224#64 + 232#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA2 sB2 8) (dualLane sA2 sB2 9))) ∗ ptsTo (sp + 1408#64) .full (leBytes128 (dualLane sA2 sB2 14)) ∗
  ptsTo (sp + 464#64) .full (leBytes128 (dualLane sA2 sB2 15)) ∗ ptsTo (sp + 2224#64 + 216#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA2 sB2 6) (dualLane sA2 sB2 7))) ∗
  ptsTo (sp + 1376#64) .full (leBytes128 (dualLane sA2 sB2 13)) ∗ ptsTo (sp + 512#64) .full (leBytes128 (dualLane sA2 sB2 11)) ∗
  ptsTo (sp + 528#64) .full (leBytes128 (dualLane sA2 sB2 12)) ∗ ptsTo (sp + 2224#64 + 200#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA2 sB2 4) (dualLane sA2 sB2 5))) ∗
  ptsTo (sp + 432#64) .full (leBytes128 (dualLane sA2 sB2 10)) ∗ ptsTo (sp + 2224#64 + 184#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA2 sB2 2) (dualLane sA2 sB2 3))) ∗
  ptsTo (sp + 1392#64) .full (leBytes128 (dualLane sA2 sB2 9)) ∗ ptsTo (sp + 544#64) .full (leBytes128 (dualLane sA2 sB2 7)) ∗
  ptsTo (sp + 1840#64) .full (leBytes128 (dualLane sA2 sB2 8)) ∗ ptsTo (sp + 2224#64 + 168#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA2 sB2 0) (dualLane sA2 sB2 1))) ∗
  ptsTo (sp + 1856#64) .full (leBytes128 (dualLane sA2 sB2 4)) ∗ ptsTo (sp + 480#64) .full (leBytes128 (dualLane sA2 sB2 6)) ∗
  ptsTo (sp + 2368#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA1 sB1 18) (dualLane sA1 sB1 19))) ∗ ptsTo (sp + 448#64) .full (leBytes128 (dualLane sA2 sB2 5)) ∗
  ptsTo (sp + 2352#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA1 sB1 16) (dualLane sA1 sB1 17))) ∗ ptsTo (sp + 1520#64) .full (leBytes128 (dualLane sA2 sB2 3)) ∗
  ptsTo (sp + 1280#64) .full (leBytes128 (dualLane sA2 sB2 2)) ∗ ptsTo (sp + 2336#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA1 sB1 14) (dualLane sA1 sB1 15))) ∗
  ptsTo (sp + 416#64) .full (leBytes128 (dualLane sA2 sB2 0)) ∗ ptsTo (sp + 1264#64) .full (leBytes128 (dualLane sA2 sB2 1)) ∗
  ptsTo (sp + 2320#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA1 sB1 12) (dualLane sA1 sB1 13))) ∗ ptsTo (sp + 2288#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA1 sB1 8) (dualLane sA1 sB1 9))) ∗
  ptsTo (sp + 1552#64) .full (leBytes128 (dualLane sA1 sB1 19)) ∗ ptsTo (sp + 2304#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA1 sB1 10) (dualLane sA1 sB1 11))) ∗
  ptsTo (sp + 992#64) .full (leBytes128 (dualLane sA1 sB1 14)) ∗ ptsTo (sp + 2272#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA1 sB1 6) (dualLane sA1 sB1 7))) ∗
  ptsTo (sp + 2224#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA1 sB1 0) (dualLane sA1 sB1 1))) ∗ ptsTo (sp + 976#64) .full (leBytes128 (dualLane sA1 sB1 13)) ∗
  ptsTo (sp + 2256#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA1 sB1 4) (dualLane sA1 sB1 5))) ∗ ptsTo (sp + 928#64) .full (leBytes128 (dualLane sA1 sB1 2)) ∗
  ptsTo (sp + 944#64) .full (leBytes128 (dualLane sA1 sB1 18)) ∗ Encaps1LoadedCtx pl ∗
  ptsTo (sp + 1536#64) .full (leBytes128 (dualLane sA1 sB1 7)) ∗ ptsTo (sp + 896#64) .full (leBytes128 (dualLane sA1 sB1 11)) ∗
  ptsTo (sp + 2240#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sA1 sB1 2) (dualLane sA1 sB1 3))) ∗ ptsTo (sp + 864#64) .full (leBytes128 (dualLane sA1 sB1 1)) ∗
  ptsTo (sp + 880#64) .full (leBytes128 (dualLane sA1 sB1 5)) ∗ ptsTo (sp + 1248#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC2 sC2 18) (dualLane sC2 sC2 19))) ∗
  ptsTo (sp + 1872#64) .full (leBytes128 (dualLane sA1 sB1 4)) ∗ ptsTo (sp + 960#64) .full (leBytes128 (dualLane sA1 sB1 3)) ∗
  ptsTo (sp + 1216#64) .full (leBytes128 (dualLane sC2 sC2 19)) ∗ ptsTo (sp + 1296#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC2 sC2 16) (dualLane sC2 sC2 17))) ∗
  ptsTo (sp + 272#64) .full (leBytes128 (dualLane sC2 sC2 18)) ∗ ptsTo (sp + 912#64) .full (leBytes128 (dualLane sA1 sB1 6)) ∗
  ptsTo (sp + 192#64) .full (leBytes128 (dualLane sC2 sC2 17)) ∗ ptsTo (sp + 720#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC2 sC2 14) (dualLane sC2 sC2 15))) ∗
  ptsTo (sp + 736#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC2 sC2 6) (dualLane sC2 sC2 7))) ∗ ptsTo (sp + 160#64) .full (leBytes128 (dualLane sC2 sC2 16)) ∗
  ptsTo (sp + 304#64) .full (leBytes128 (dualLane sC2 sC2 14)) ∗ ptsTo (sp + 1200#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC2 sC2 12) (dualLane sC2 sC2 13))) ∗
  ptsTo (sp + 128#64) .full (leBytes128 (dualLane sC2 sC2 15)) ∗ ptsTo (sp + 704#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC2 sC2 10) (dualLane sC2 sC2 11))) ∗
  ptsTo (sp + 256#64) .full (leBytes128 (dualLane sC2 sC2 12)) ∗ ptsTo (sp + 208#64) .full (leBytes128 (dualLane sC2 sC2 11)) ∗
  ptsTo (sp + 1232#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC2 sC2 8) (dualLane sC2 sC2 9))) ∗ ptsTo (sp + 144#64) .full (leBytes128 (dualLane sC2 sC2 10)) ∗
  ptsTo (sp + 1072#64) .full (leBytes128 (dualLane sA3 sB3 16)) ∗ ptsTo (sp + 1728#64) .full (leBytes128 (dualLane sC3 sC3 11)) ∗
  ptsTo (sp + 1952#64) .full (leBytes128 (dualLane sA3 sB3 8)) ∗ ptsTo (sp + 1712#64) .full (leBytes128 (dualLane sC3 sC3 16)) ∗
  ptsTo (sp + 1328#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC2 sC2 4) (dualLane sC2 sC2 5))) ∗ ptsTo (sp + 224#64) .full (leBytes128 (dualLane sC2 sC2 6)) ∗
  ptsTo (sp + 1424#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC2 sC2 2) (dualLane sC2 sC2 3))) ∗ ptsTo (sp + 176#64) .full (leBytes128 (dualLane sC2 sC2 5)) ∗
  ptsTo (sp + 2176#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC2 sC2 0) (dualLane sC2 sC2 1))) ∗ ptsTo (sp + 1776#64) .full (leBytes128 (dualLane sA1 sB1 8)) ∗
  ptsTo (sp + 240#64) .full (leBytes128 (dualLane sC2 sC2 1)) ∗ ptsTo (sp + 752#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC1 sC1 18) (dualLane sC1 sC1 19))) ∗
  ptsTo (sp + 112#64) .full (leBytes128 (dualLane sC2 sC2 0)) ∗ ptsTo (sp + 1440#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC1 sC1 16) (dualLane sC1 sC1 17))) ∗
  ptsTo (sp + 1056#64) .full (leBytes128 (dualLane sA3 sB3 5)) ∗ ptsTo (sp + 656#64) .full (leBytes128 (dualLane sC1 sC1 16)) ∗
  ptsTo (sp + 672#64) .full (leBytes128 (dualLane sC1 sC1 17)) ∗ ptsTo (sp + 1472#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC1 sC1 14) (dualLane sC1 sC1 15))) ∗
  ptsTo (sp + 2032#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC1 sC1 12) (dualLane sC1 sC1 13))) ∗ ptsTo (sp + 1936#64) .full (leBytes128 (dualLane sA3 sB3 18)) ∗
  ptsTo (sp + 1184#64) .full (leBytes128 (dualLane sC3 sC3 22)) ∗ ptsTo (sp + 88#64) .full (leBytes64 (sp + 2224#64 + 11#64)) ∗
  ptsTo (sp + 2096#64) .full (leBytes128 (dualLane sA3 sB3 19)) ∗ ptsTo (sp + 3312#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC1 sC1 10) (dualLane sC1 sC1 11))) ∗
  ptsTo (sp + 1632#64) .full (leBytes128 (dualLane sC3 sC3 2)) ∗ ptsTo (sp + 768#64) .full (leBytes128 (dualLane sA1 sB1 0)) ∗
  ptsTo (sp + 3296#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC1 sC1 8) (dualLane sC1 sC1 9))) ∗ ptsTo (sp + 608#64) .full (leBytes128 (dualLane sC1 sC1 15)) ∗
  ptsTo (sp + 1040#64) .full (leBytes128 (dualLane sA3 sB3 10)) ∗ ptsTo (sp + 1088#64) .full (leBytes128 (dualLane sA3 sB3 11)) ∗
  ptsTo (sp + 2080#64) .full (leBytes128 (dualLane sC3 sC3 9)) ∗ ptsTo (sp + 3280#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC1 sC1 6) (dualLane sC1 sC1 7))) ∗
  ptsTo (sp + 2144#64) .full (leBytes128 (dualLane sA3 sB3 14)) ∗ ptsTo (sp + 2064#64) .full (leBytes128 (dualLane sC3 sC3 14)) ∗
  ptsTo (sp + 2128#64) .full (leBytes128 (dualLane sA3 sB3 3)) ∗ ptsTo (sp + 1984#64) .full (leBytes128 (dualLane sC3 sC3 24)) ∗
  ptsTo (sp + 688#64) .full (leBytes128 (dualLane sC1 sC1 11)) ∗ ptsTo (sp + 1104#64) .full (leBytes128 (dualLane sA3 sB3 12)) ∗
  ptsTo (sp + 1680#64) .full (leBytes128 (dualLane sA3 sB3 1)) ∗ ptsTo (sp + 1488#64) .full (leBytes128 (dualLane sC3 sC3 15)) ∗
  ptsTo (sp + 3264#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC1 sC1 4) (dualLane sC1 sC1 5))) ∗ ptsTo (sp + 1696#64) .full (leBytes128 (dualLane sA3 sB3 13)) ∗
  ptsTo (sp + 288#64) .full (leBytes128 (dualLane sC2 sC2 2)) ∗ ptsTo (sp + 3248#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC1 sC1 2) (dualLane sC1 sC1 3))) ∗
  ptsTo (sp + 1968#64) .full (leBytes128 (dualLane sA3 sB3 9)) ∗ ptsTo (sp + 3560#64) .full (leBytes64 (BitVec.truncate 64 (dualLane sC2 sC2 20))) ∗
  ptsTo (sp + 1152#64) .full (leBytes128 (dualLane sC3 sC3 21)) ∗ ptsTo (sp + 2192#64) .full (leBytes128 (dualLane sA3 sB3 4)) ∗
  ptsTo (sp + 3232#64) .full (leBytes128 (Ntt768SimdBase.simdZip1_2d (dualLane sC1 sC1 0) (dualLane sC1 sC1 1))) ∗ ptsTo (sp + 96#64) .full (leBytes128 (dualLane sC2 sC2 20)) ∗
  ptsTo (sp + 2048#64) .full (leBytes128 (dualLane sC3 sC3 18)) ∗ ptsTo (sp + 1024#64) .full (leBytes128 (dualLane sA3 sB3 0)) ∗
  ptsTo (sp + 816#64) .full (leBytes128 (dualLane sA1 sB1 10)) ∗ ptsTo (sp + 832#64) .full (leBytes128 (dualLane sA1 sB1 16)) ∗
  ptsTo (sp + 1744#64) .full (leBytes128 (dualLane sC3 sC3 12)) ∗ ptsTo (sp + 1504#64) .full (leBytes128 (dualLane sA1 sB1 17)) ∗
  ptsTo (sp + 784#64) .full (leBytes128 (dualLane sA1 sB1 15)) ∗ ptsTo (sp + 848#64) .full (leBytes128 (dualLane sA1 sB1 12)) ∗
  ptsTo (sp + 1808#64) .full (leBytes128 (dualLane sA1 sB1 9)) ∗ ptsTo (sp + 1456#64) .full (leBytes128 (dualLane sC3 sC3 0)) ∗
  ptsTo (sp + 624#64) .full (leBytes128 (dualLane sC1 sC1 5)) ∗ ptsTo (sp + 640#64) .full (leBytes128 (dualLane sC1 sC1 10)) ∗
  ptsTo (sp + 3392#64) .full (leBytes64 (BitVec.truncate 64 (dualLane sC1 sC1 20))) ∗ ptsTo (sp + 1312#64) .full (leBytes128 (dualLane sC3 sC3 20)) ∗
  ptsTo (sp + 576#64) .full (leBytes128 (dualLane sC1 sC1 20)) ∗ ptsTo (sp + 592#64) .full (leBytes128 (dualLane sC1 sC1 0)) ∗
  ptsToUninit (sp + 2384#64) 8 ∗ ptsToUninit (sp + 2488#64) 32 ∗
  ptsToUninit (sp + 2488#64 + 32#64) 32 ∗ ptsToUninit (sp + 2552#64) 8 ∗
  ptsToUninit (sp + 2560#64) 16 ∗ ptsToUninit (sp + 2576#64) 16 ∗
  ptsToUninit (sp + 2592#64) 16 ∗ ptsToUninit (sp + 2608#64) 16 ∗
  ptsToUninit (sp + 2624#64) 16 ∗ ptsToUninit (sp + 2640#64) 16 ∗
  ptsToUninit (sp + 2656#64) 16 ∗ ptsToUninit (sp + 2672#64) 16 ∗
  ptsToUninit (sp + 2688#64) 16 ∗ ptsToUninit (sp + 2704#64) 16 ∗
  ptsToUninit (sp + 2720#64) 8 ∗ ptsToUninit (sp + 2488#64 + 240#64) 32 ∗
  ptsToUninit (sp + 2488#64 + 272#64) 32 ∗ ptsToUninit (sp + 2488#64 + 304#64) 32 ∗
  ptsToUninit (sp + 2488#64 + 336#64) 32 ∗ ptsToUninit (sp + 2488#64 + 368#64) 32 ∗
  ptsToUninit (sp + 2888#64) 8 ∗ ptsToUninit (sp + 2896#64) 16 ∗
  ptsToUninit (sp + 2912#64) 16 ∗ ptsToUninit (sp + 2928#64) 16 ∗
  ptsToUninit (sp + 2944#64) 16 ∗ ptsToUninit (sp + 2960#64) 16 ∗
  ptsToUninit (sp + 2976#64) 16 ∗ ptsToUninit (sp + 2992#64) 16 ∗
  ptsToUninit (sp + 3008#64) 16 ∗ ptsToUninit (sp + 3024#64) 16 ∗
  ptsToUninit (sp + 3040#64) 16 ∗ ptsToUninit (sp + 3056#64) 8 ∗
  ptsToUninit (sp + 2488#64 + 576#64) 32 ∗ ptsToUninit (sp + 2488#64 + 608#64) 32 ∗
  ptsToUninit (sp + 2488#64 + 640#64) 32 ∗ ptsToUninit (sp + 2488#64 + 672#64) 32 ∗
  ptsToUninit (sp + 2488#64 + 704#64) 32 ∗ ptsToUninit (sp + 3224#64) 8 ∗
  ptsToUninit (sp + 3328#64) 16 ∗ ptsToUninit (sp + 3344#64) 16 ∗
  ptsToUninit (sp + 3360#64) 16 ∗ ptsToUninit (sp + 3376#64) 16 ∗
  ptsToUninit (sp + 2488#64 + 912#64) 32 ∗ ptsToUninit (sp + 2488#64 + 944#64) 32 ∗
  ptsToUninit (sp + 2488#64 + 976#64) 32 ∗ ptsToUninit (sp + 2488#64 + 1008#64) 32 ∗
  ptsToUninit (sp + 2488#64 + 1040#64) 16 ∗ ptsToUninit (sp + 2488#64 + 1056#64) 16 ∗
  ptsToUninit (sp + 3568#64) 16 ∗ ptsToUninit (sp + 3584#64) 16 ∗
  ptsToUninit (sp + 3600#64) 16 ∗ ptsToUninit (sp + 3616#64) 16 ∗
  ptsToUninit (sp + 3632#64) 16 ∗ ptsToUninit (sp + 3648#64) 16 ∗
  ptsToUninit (sp + 3664#64) 16 ∗ ptsToUninit (sp + 3680#64) 16 ∗
  ptsToUninit (sp + 3696#64) 16 ∗ ptsToUninit (sp + 3712#64) 16 ∗
  ptsToUninit (sp + 3728#64) 8 ∗ ptsTo (sp + 40#64) .full (leBytes64 (sp + 3528#64)) ∗
  ptsTo (sp + 48#64) .full Generated.Crypto.libcrux_ml_kem_cst16_off20Atom.bytes ∗ ptsTo (sp + 64#64) .full Generated.Crypto.libcrux_ml_kem_cst16_off10Atom.bytes ∗
  ptsToUninit (sp + 80#64) 8 ∗ ptsTo (sp + 336#64) .full Generated.Crypto.libcrux_ml_kem_cst16_off0Atom.bytes ∗
  Encaps1Prologue.seedDupSlots sp seed ∗ ptsTo (sp + 320#64) .full (leBytes128 (dualLane sA2 sB2 20)) ∗
  ptsTo (sp + 800#64) .full (leBytes128 (dualLane sA1 sB1 20)) ∗ ptsTo (sp + 1008#64) .full (leBytes128 (dualLane sA3 sB3 20)) ∗
  ptsTo (sp + 1120#64) .full (leBytes128 (dualLane sA3 sB3 17)) ∗ ptsTo (sp + 1136#64) .full (leBytes128 (dualLane sA3 sB3 6)) ∗
  ptsTo (sp + 1168#64) .full (leBytes128 (dualLane sA3 sB3 21)) ∗ ptsTo (sp + 1360#64) .full (leBytes128 (dualLane sA2 sB2 19)) ∗
  ptsTo (sp + 1568#64) .full (leBytes128 (dualLane sC3 sC3 10)) ∗ ptsTo (sp + 1584#64) .full (leBytes128 (dualLane sC3 sC3 5)) ∗
  ptsTo (sp + 1600#64) .full (leBytes128 (dualLane sC3 sC3 6)) ∗ ptsTo (sp + 1616#64) .full (leBytes128 (dualLane sC3 sC3 7)) ∗
  ptsTo (sp + 1648#64) .full (leBytes128 (dualLane sC3 sC3 13)) ∗ ptsTo (sp + 1664#64) .full (leBytes128 (dualLane sC3 sC3 3)) ∗
  ptsTo (sp + 1760#64) .full (leBytes128 st_3) ∗ ptsTo (sp + 1792#64) .full (leBytes128 st_4) ∗
  ptsTo (sp + 1824#64) .full (leBytes128 (dualLane sA3 sB3 15)) ∗ ptsTo (sp + 1888#64) .full (leBytes128 (dualLane sA3 sB3 7)) ∗
  ptsTo (sp + 1904#64) .full (leBytes128 (dualLane sA3 sB3 23)) ∗ ptsTo (sp + 1920#64) .full (leBytes128 (dualLane sC3 sC3 8)) ∗
  ptsTo (sp + 2000#64) .full (leBytes128 (dualLane sC3 sC3 1)) ∗ ptsTo (sp + 2016#64) .full (leBytes128 (dualLane sA3 sB3 2)) ∗
  ptsTo (sp + 2112#64) .full (leBytes128 (dualLane sA3 sB3 22)) ∗ ptsTo (sp + 2160#64) .full (leBytes128 (dualLane sA3 sB3 24)) ∗
  ptsTo (sp + 2208#64) .full (leBytes128 (dualLane sC3 sC3 23)) ∗ R_rem

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
attribute [local irreducible] dualLane keccakExtractRate in
private theorem step_unpack_u02 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rbEnd : MachineRegs) {sp : BitVec 64} {r : Nat} {seed : List (BitVec 8)}
    {sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 : KeccakState}
    {R_rem : SepProp} {post : BitVec 64 → SepProp}
    (_hsp : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64)
    (hcont : ∀ st_3 st_4 : BitVec 128,
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x1ec8#64)
        (unpackMidPre rbEnd pl sp r seed sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 st_3 st_4 R_rem) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x1be8#64)
      (Encaps1LoadedCtx pl ∗ regsOwn (sponge6ExitRegs rbEnd pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3) ∗
        sampleNttConstKeep sp seed ∗
        sponge6ExitStack sp sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 ∗
        ptsToUninit (sp + 0x8b0#64) 0x5e8 ∗ R_rem) post := by
  dsimp only [sponge6ExitRegs, sponge6ExitStack]
  unfold sampleNttConstKeep
  keccak_open_scratches
  init_split_uninit_8b0 sp
  sponge_with_sub (cal_u0 pl)
  rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x1be8#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1be8#64)).atomAddr (subAtom 250 u0Bytes).id from rfl]
  sponge_focus_offs_ext sp [0x58, 0x60, 0x120, 0x240, 0x250, 0x260, 0x270, 0x280, 0x2b0, 0x2c0, 0x2e0, 0x2f0, 0x300, 0x310, 0x330, 0x340, 0x350, 0x360, 0x400, 0x410, 0x440, 0x450, 0x480, 0x4a0, 0x510, 0x520, 0x590, 0x5a0, 0x5b0, 0x5d0, 0x5e0, 0x660, 0x690, 0x6a0, 0x6d0, 0x710, 0x7b0, 0x7c0, 0x800, 0x810, 0x820, 0x830, 0x850, 0x860, 0x880, 0x890, 0xca0, 0xcb0, 0xcc0, 0xcd0, 0xce0, 0xcf0, 0xd40, 0xde8]
  intro R_bg0 hR_bg0
  fast_ntt768_nolatch to 0x100
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  sponge_unfocus hR_bg0
  rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1be8#64)).atomAddr (subAtom 250 u0Bytes).id + 0x100#64 =
    pl.atomAddr encapsulate1SerializedAtom.id + 0x1ce8#64 by
      change (pl.atomAddr encapsulate1SerializedAtom.id + 0x1be8#64) + 0x100#64 = _; rw [BitVec.add_assoc]; rfl]
  sponge_with_sub (cal_u1 pl)
  rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x1ce8#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1ce8#64)).atomAddr (subAtom 251 u1Bytes).id from rfl]
  sponge_focus_offs_ext sp [0x70, 0x80, 0x90, 0xa0, 0xb0, 0xc0, 0xd0, 0xe0, 0xf0, 0x100, 0x110, 0x130, 0x290, 0x2a0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3c0, 0x420, 0x430, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x510, 0x530, 0x590, 0x5a0, 0x5c0, 0x600, 0x6b0, 0x6c0, 0x6f0, 0x750, 0x790, 0x7a0, 0x7f0, 0x880, 0x8c0]
  intro R_bg1 hR_bg1
  fast_ntt768_nolatch to 0x100
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  sponge_split_stps sp
  sponge_unfocus hR_bg1
  rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1ce8#64)).atomAddr (subAtom 251 u1Bytes).id + 0x100#64 =
    pl.atomAddr encapsulate1SerializedAtom.id + 0x1de8#64 by
      change (pl.atomAddr encapsulate1SerializedAtom.id + 0x1ce8#64) + 0x100#64 = _; rw [BitVec.add_assoc]; rfl]
  sponge_with_sub (cal_u2 pl)
  rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x1de8#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1de8#64)).atomAddr (subAtom 252 u2Bytes).id from rfl]
  sponge_focus_offs_ext sp [0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x3a0, 0x3b0, 0x3d0, 0x3e0, 0x4f0, 0x500, 0x540, 0x560, 0x570, 0x580, 0x5f0, 0x610, 0x730, 0x740, 0x8b0, 0x8d0, 0x8e0, 0x8f0, 0x900, 0x910, 0x920, 0x930, 0x940, 0x958, 0x968, 0x978, 0x988, 0x998, 0x9a8]
  intro R_bg2 hR_bg2
  fast_ntt768_nolatch to 0xe0
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  sponge_unfocus hR_bg2
  rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1de8#64)).atomAddr (subAtom 252 u2Bytes).id + 0xe0#64 =
    pl.atomAddr encapsulate1SerializedAtom.id + 0x1ec8#64 by
      change (pl.atomAddr encapsulate1SerializedAtom.id + 0x1de8#64) + 0xe0#64 = _; rw [BitVec.add_assoc]; rfl]
  exact hcont _ _

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
attribute [local irreducible] dualLane keccakExtractRate in
private theorem step_unpack_u35 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rbEnd : MachineRegs) {sp : BitVec 64} {r : Nat} {seed : List (BitVec 8)}
    {sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 : KeccakState}
    (st_3 st_4 : BitVec 128) {R_rem : SepProp} {post : BitVec 64 → SepProp}
    (_hsp : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64) (_hr : r < 3)
    (hcont : ∀ rbU : MachineRegs,
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x21cc#64)
        (Encaps1LoadedCtx pl ∗ regsOwn (unpackInitRegs rbU pl sp r sA3 sB3 sC3) ∗
          sampleNttConstSlots sp seed ∗ unpackInitStack sp sA3 sB3 sC3 ∗
          ptsToUninit (sp + 0x1a0#64) 0x250 ∗ ptsToUninit (sp + 0x4b0#64) 0x30 ∗
          ptsToUninit (sp + 0x6e0#64) 0x10 ∗ ptsToUninit (sp + 0x700#64) 0x10 ∗
          ptsTo (sp + 0x8b0#64) .full (keccakExtractRate 21 sA1) ∗
          ptsTo (sp + 0x958#64) .full (keccakExtractRate 21 sA2) ∗
          ptsTo (sp + 0xa00#64) .full (keccakExtractRate 21 sA3) ∗
          ptsTo (sp + 0xaa8#64) .full (keccakExtractRate 21 sB1) ∗
          ptsTo (sp + 0xb50#64) .full (keccakExtractRate 21 sB2) ∗
          ptsTo (sp + 0xbf8#64) .full (keccakExtractRate 21 sB3) ∗
          ptsTo (sp + 0xca0#64) .full (keccakExtractRate 21 sC1) ∗
          ptsTo (sp + 0xd48#64) .full (keccakExtractRate 21 sC2) ∗
          ptsTo (sp + 0xdf0#64) .full (keccakExtractRate 21 sC3) ∗
          R_rem) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x1ec8#64)
      (unpackMidPre rbEnd pl sp r seed sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 st_3 st_4 R_rem) post := by
  dsimp only [unpackMidPre]
  sponge_with_sub (cal_u3 pl)
  rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x1ec8#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1ec8#64)).atomAddr (subAtom 253 u3Bytes).id from rfl]
  sponge_focus_offs_ext sp [0x140, 0x1a0, 0x220, 0x370, 0x380, 0x390, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x460, 0x470, 0x4f0, 0x550, 0x600, 0x610, 0x720, 0x740, 0x750, 0x760, 0x7e0, 0x800, 0x9b8, 0x9c8, 0x9d8, 0x9e8, 0x9f8, 0xa00, 0xa10, 0xa20, 0xa30, 0xa40, 0xa50, 0xa60, 0xa70, 0xa80, 0xa90, 0xaa0, 0xaa8, 0xab8, 0xac8, 0xad8, 0xae8, 0xaf8, 0xb08, 0xb18]
  intro R_bg3 hR_bg3
  fast_ntt768_nolatch to 0x100
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  sponge_unfocus hR_bg3
  rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1ec8#64)).atomAddr (subAtom 253 u3Bytes).id + 0x100#64 =
    pl.atomAddr encapsulate1SerializedAtom.id + 0x1fc8#64 by
      change (pl.atomAddr encapsulate1SerializedAtom.id + 0x1ec8#64) + 0x100#64 = _; rw [BitVec.add_assoc]; rfl]
  sponge_with_sub (cal_u4 pl)
  rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x1fc8#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1fc8#64)).atomAddr (subAtom 254 u4Bytes).id from rfl]
  sponge_focus_offs_ext sp [0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x230, 0x320, 0x460, 0x470, 0x500, 0x510, 0x540, 0x550, 0x560, 0x570, 0x580, 0x5f0, 0x640, 0x670, 0x680, 0x720, 0x730, 0x7e0, 0x820, 0x950, 0xb28, 0xb38, 0xb48, 0xb50, 0xb60, 0xb70, 0xb80, 0xb90, 0xba0, 0xbb0, 0xbc0, 0xbd0, 0xbe0, 0xbf0, 0xbf8, 0xc08, 0xc18, 0xc28, 0xc38, 0xc48, 0xc58, 0xc68, 0xc98]
  intro R_bg4 hR_bg4
  fast_ntt768_nolatch to 0x110
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  sponge_unfocus hR_bg4
  rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1fc8#64)).atomAddr (subAtom 254 u4Bytes).id + 0x110#64 =
    pl.atomAddr encapsulate1SerializedAtom.id + 0x20d8#64 by
      change (pl.atomAddr encapsulate1SerializedAtom.id + 0x1fc8#64) + 0x110#64 = _; rw [BitVec.add_assoc]; rfl]
  sponge_with_sub (cal_u5 pl)
  rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x20d8#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x20d8#64)).atomAddr (subAtom 255 u5Bytes).id from rfl]
  sponge_focus_offs_ext sp [0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x4b0, 0x4d0, 0x4e0, 0x520, 0x530, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x620, 0x630, 0x650, 0x660, 0x6b0, 0x6c0, 0x6d0, 0x780, 0x7d0, 0x7f0, 0x810, 0x880, 0xc78, 0xc88, 0xd00, 0xd10, 0xd20, 0xd30, 0xd48, 0xd58, 0xd68, 0xd78, 0xd88, 0xd98, 0xda8, 0xdb8, 0xdc8, 0xdd8, 0xdf0, 0xe00, 0xe10, 0xe20, 0xe30, 0xe40, 0xe50, 0xe60, 0xe70, 0xe80, 0xe90]
  intro R_bg5 hR_bg5
  fast_ntt768_nolatch to 0xf4
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  sponge_unfocus hR_bg5
  rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x20d8#64)).atomAddr (subAtom 255 u5Bytes).id + 0xf4#64 =
    pl.atomAddr encapsulate1SerializedAtom.id + 0x21cc#64 by
      change (pl.atomAddr encapsulate1SerializedAtom.id + 0x20d8#64) + 0xf4#64 = _; rw [BitVec.add_assoc]; rfl]
  sponge_free_range sp 0x60 0x150
  sponge_free_range sp 0x1a0 0x3f0
  sponge_free_range sp 0x4b0 0x4e0
  sponge_free_range sp 0x6e0 0x6f0
  sponge_free_range sp 0x700 0x710
  sponge_fold_const_slots sp seed
  sponge_norm_rate_stores_arr sp 0x8b0 0xe98
  sponge_fold_rate168_arr sp 0x8b0 sA1
  sponge_fold_rate168_arr sp 0x958 sA2
  sponge_fold_rate168_arr sp 0xa00 sA3
  sponge_fold_rate168_arr sp 0xaa8 sB1
  sponge_fold_rate168_arr sp 0xb50 sB2
  sponge_fold_rate168_arr sp 0xbf8 sB3
  sponge_fold_rate168_arr sp 0xca0 sC1
  sponge_fold_rate168_arr sp 0xd48 sC2
  sponge_fold_rate168_arr sp 0xdf0 sC3
  have hx8_eq : BitVec.ofNat 64 r + 1#64 = BitVec.ofNat 64 (r + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl]
    omega
  rw [show Add.add (BitVec.ofNat 64 r) 1#64 = BitVec.ofNat 64 (r + 1) from hx8_eq,
      show sp + 2235#64 = (sp + 0x8b0#64) + 11#64 by rw [BitVec.add_assoc]; rfl]
  sponge_match_exit sp unpackInitStack (fun rbE =>
    Encaps1LoadedCtx pl ∗
      regsOwn (unpackInitRegs rbE pl sp r sA3 sB3 sC3) ∗
      sampleNttConstSlots sp seed ∗
      unpackInitStack sp sA3 sB3 sC3 ∗
      ptsToUninit (sp + 0x1a0#64) 0x250 ∗ ptsToUninit (sp + 0x4b0#64) 0x30 ∗
      ptsToUninit (sp + 0x6e0#64) 0x10 ∗ ptsToUninit (sp + 0x700#64) 0x10 ∗
      ptsTo (sp + 0x8b0#64) .full (keccakExtractRate 21 sA1) ∗
      ptsTo (sp + 0x958#64) .full (keccakExtractRate 21 sA2) ∗
      ptsTo (sp + 0xa00#64) .full (keccakExtractRate 21 sA3) ∗
      ptsTo (sp + 0xaa8#64) .full (keccakExtractRate 21 sB1) ∗
      ptsTo (sp + 0xb50#64) .full (keccakExtractRate 21 sB2) ∗
      ptsTo (sp + 0xbf8#64) .full (keccakExtractRate 21 sB3) ∗
      ptsTo (sp + 0xca0#64) .full (keccakExtractRate 21 sC1) ∗
      ptsTo (sp + 0xd48#64) .full (keccakExtractRate 21 sC2) ∗
      ptsTo (sp + 0xdf0#64) .full (keccakExtractRate 21 sC3) ∗
      R_rem)
  exact hcont _

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
attribute [local irreducible] dualLane keccakF1600 sAbs keccakExtractRate shake128FirstBlocks in
theorem step_unpack_init {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rbEnd : MachineRegs) {sp : BitVec 64} {r : Nat} {seed : List (BitVec 8)}
    {R_rem : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64) (hr : r < 3)
    (hcont : ∀ rbU : MachineRegs,
      let sA1 := sAbs seed r 0; let sB1 := sAbs seed r 1; let sC1 := sAbs seed r 2
      let sA3 := keccakF1600 (keccakF1600 sA1)
      let sB3 := keccakF1600 (keccakF1600 sB1)
      let sC3 := keccakF1600 (keccakF1600 sC1)
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x21cc#64)
        (Encaps1LoadedCtx pl ∗ regsOwn (unpackInitRegs rbU pl sp r sA3 sB3 sC3) ∗
          sampleNttConstSlots sp seed ∗ unpackInitStack sp sA3 sB3 sC3 ∗
          ptsToUninit (sp + 0x1a0#64) 0x250 ∗ ptsToUninit (sp + 0x4b0#64) 0x30 ∗
          ptsToUninit (sp + 0x6e0#64) 0x10 ∗ ptsToUninit (sp + 0x700#64) 0x10 ∗
          ptsTo (sp + 0x8b0#64) .full (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) 3) ∗
          ptsTo (sp + 0xaa8#64) .full (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) 3) ∗
          ptsTo (sp + 0xca0#64) .full (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) 3) ∗
          R_rem) post) :
    let sA1 := sAbs seed r 0; let sB1 := sAbs seed r 1; let sC1 := sAbs seed r 2
    let sA2 := keccakF1600 sA1; let sB2 := keccakF1600 sB1; let sC2 := keccakF1600 sC1
    let sA3 := keccakF1600 sA2; let sB3 := keccakF1600 sB2; let sC3 := keccakF1600 sC2
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x1be8#64)
      (Encaps1LoadedCtx pl ∗ regsOwn (sponge6ExitRegs rbEnd pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3) ∗
        sampleNttConstKeep sp seed ∗
        sponge6ExitStack sp sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 ∗
        ptsToUninit (sp + 0x8b0#64) 0x5e8 ∗ R_rem) post := by
  refine step_unpack_u02 rbEnd hsp hsp_bnd fun st_3 st_4 =>
    step_unpack_u35 rbEnd st_3 st_4 hsp hsp_bnd hr fun rbU => ?_
  sponge_fold_3blocks sp 0x8b0 seed r 0
  sponge_fold_3blocks sp 0xaa8 seed r 1
  sponge_fold_3blocks sp 0xca0 seed r 2
  exact Reaches.mono_pre (by sep_perm) (hcont rbU)

end

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleUnpack
