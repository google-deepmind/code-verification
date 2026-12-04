/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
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
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase

/-!
# `SampleNTT` Initial 9-Block `SHAKE-128` Rate Unpacking (`Encaps1SampleUnpack`)

Proves `step_unpack_init` (`+0x1be8 .. +0x21cc`), split across `step_unpack_u02` (`+0x1be8 -> +0x1ec8`)
and `step_unpack_u35` (`+0x1ec8 -> +0x21cc`) for fast elaboration and low kernel memory
(`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleUnpack

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (MachineRegs SimdRegs SepProp Entails Reaches regsOwn ptsTo ptsToUninit)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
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

private theorem parent_len_ser : encapsulate1SerializedAtom.bytes.length = 31732 := rfl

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

private theorem cal_u0 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 250 u0Bytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1be8#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 250) (start := 0x1be8) (len := 0x100) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))
private theorem cal_u1 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 251 u1Bytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1ce8#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 251) (start := 0x1ce8) (len := 0x100) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))
private theorem cal_u2 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 252 u2Bytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1de8#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 252) (start := 0x1de8) (len := 0xe0) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))
private theorem cal_u3 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 253 u3Bytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1ec8#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 253) (start := 0x1ec8) (len := 0x100) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))
private theorem cal_u4 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 254 u4Bytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1fc8#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 254) (start := 0x1fc8) (len := 0x110) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))
private theorem cal_u5 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 255 u5Bytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x20d8#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 255) (start := 0x20d8) (len := 0xf4) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))


section ArrRateMeta
open Lean Meta Elab Tactic
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs (
  split_stp128_gen unpackLane64_len len_append_unpack8 norm_zip1_store norm_zip2_store
  norm_lo_trunc_store norm_lane0_store norm_lane1_store norm_zext_lane1_store
  merge_ptsTo8_cons keccakExtractRate_21_right finish_rate168
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta (
  collectAtomsI mkSepChainI proveDirectPermI parseSpAddOffExt? mkCanonSpOff mkDecideBnd64 mkSpOffEqAddr
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (unpackLane64)

meta partial def normRateInTreeArr (sp : Expr) (lo hi : Nat) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``Carbon.sepConj 2 then
    let l := ec.getArg! 0; let r := ec.getArg! 1
    let rl ← normRateInTreeArr sp lo hi l; let rr ← normRateInTreeArr sp lo hi r
    match rl, rr with
    | none, none => return none
    | some (l', hl), none => return some (mkApp2 (mkConst ``Carbon.sepConj) l' r, mkAppN (mkConst ``Carbon.sepConj_mono_left) #[l, l', r, hl])
    | none, some (r', hr) => return some (mkApp2 (mkConst ``Carbon.sepConj) l r', mkAppN (mkConst ``Carbon.sepConj_mono_right) #[l, r, r', hr])
    | some (l', hl), some (r', hr) => return some (mkApp2 (mkConst ``Carbon.sepConj) l' r', mkAppN (mkConst ``Carbon.sepConj_mono) #[l, l', r, r', hl, hr])
  if ec.isAppOfArity ``Carbon.ptsTo 3 then
    let addr := ec.getArg! 0; let bs := (ec.getArg! 2).cleanupAnnotations
    let some off ← parseSpAddOffExt? sp addr | return none
    if off < lo || hi <= off then return none
    if bs.isAppOfArity ``HAppend.hAppend 6 then
      let b0 := (bs.getArg! 4).cleanupAnnotations; let b1 := (bs.getArg! 5).cleanupAnnotations
      if b0.isAppOfArity ``Arm64.leBytes128 1 && b1.isAppOfArity ``Arm64.leBytes128 1 then
        let off16 := off + 16; let c0 ← mkCanonSpOff sp off; let c16 ← mkCanonSpOff sp off16
        let hSplit := mkAppN (mkConst ``split_stp128_gen) #[sp, addr, mkNatLit off, mkNatLit off16,
          b0.appArg!, b1.appArg!, ← mkSpOffEqAddr sp addr off, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit off16)]
        let mid := mkApp2 (mkConst ``Carbon.sepConj)
          (mkApp3 (mkConst ``Carbon.ptsTo) c0 (mkConst ``Carbon.Dfrac.full) b0)
          (mkApp3 (mkConst ``Carbon.ptsTo) c16 (mkConst ``Carbon.Dfrac.full) b1)
        if let some (fin, hFin) ← normRateInTreeArr sp lo hi mid then
          return some (fin, mkAppN (mkConst ``Carbon.Entails.trans) #[e, mid, fin, hSplit, hFin])
        return some (mid, hSplit)
    let z64 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
    if bs.isAppOfArity ``Arm64.leBytes128 1 then
      let v := bs.appArg!.cleanupAnnotations
      let isZ1 := v.isAppOfArity ``Ntt768SimdBase.simdZip1_2d 2
      let isZ2 := v.isAppOfArity ``Ntt768SimdBase.simdZip2_2d 2
      if isZ1 || isZ2 then
        let d0 := (v.getArg! 0).cleanupAnnotations; let d1 := (v.getArg! 1).cleanupAnnotations
        if d0.isAppOfArity ``KeccakNeonDefs.dualLane 3 && d1.isAppOfArity ``KeccakNeonDefs.dualLane 3 then
          let s0 := d0.getArg! 0; let s1 := d0.getArg! 1; let k0 := d0.getArg! 2; let k1 := d1.getArg! 2
          let st := if isZ1 then s0 else s1; let off8 := off + 8
          let u0 ← mkAppM ``unpackLane64 #[← mkAppM ``Array.getD #[st, k0, z64]]
          let u1 ← mkAppM ``unpackLane64 #[← mkAppM ``Array.getD #[st, k1, z64]]
          let out := mkApp2 (mkConst ``Carbon.sepConj)
            (mkApp3 (mkConst ``Carbon.ptsTo) (← mkCanonSpOff sp off) (mkConst ``Carbon.Dfrac.full) u0)
            (mkApp3 (mkConst ``Carbon.ptsTo) (← mkCanonSpOff sp off8) (mkConst ``Carbon.Dfrac.full) u1)
          let thm := if isZ1 then ``norm_zip1_store else ``norm_zip2_store
          return some (out, mkAppN (mkConst thm) #[sp, addr, mkNatLit off, mkNatLit off8, s0, s1, k0, k1,
            ← mkSpOffEqAddr sp addr off, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit off8)])
    if bs.isAppOfArity ``Arm64.leBytes64 1 then
      let w := bs.appArg!.cleanupAnnotations; let c0 ← mkCanonSpOff sp off; let ha ← mkSpOffEqAddr sp addr off
      if w.isAppOfArity ``BitVec.truncate 3 then
        let arg := (w.getArg! 2).cleanupAnnotations
        if arg.isAppOfArity ``KeccakNeonDefs.dualLane 3 then
          let s0 := arg.getArg! 0; let s1 := arg.getArg! 1; let k := arg.getArg! 2
          let u ← mkAppM ``unpackLane64 #[← mkAppM ``Array.getD #[s0, k, z64]]
          return some (mkApp3 (mkConst ``Carbon.ptsTo) c0 (mkConst ``Carbon.Dfrac.full) u,
            mkAppN (mkConst ``norm_lo_trunc_store) #[sp, addr, mkNatLit off, s0, s1, k, ha])
        if arg.isAppOfArity ``BitVec.zeroExtend 3 then
          let inner := (arg.getArg! 2).cleanupAnnotations
          if inner.isAppOfArity ``LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 2 then
            let dl := (inner.getArg! 0).cleanupAnnotations
            if dl.isAppOfArity ``KeccakNeonDefs.dualLane 3 then
              let s0 := dl.getArg! 0; let s1 := dl.getArg! 1; let k := dl.getArg! 2
              let u ← mkAppM ``unpackLane64 #[← mkAppM ``Array.getD #[s1, k, z64]]
              return some (mkApp3 (mkConst ``Carbon.ptsTo) c0 (mkConst ``Carbon.Dfrac.full) u,
                mkAppN (mkConst ``norm_zext_lane1_store) #[sp, addr, mkNatLit off, s0, s1, k, ha])
      if w.isAppOfArity ``LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 2 then
        let dl := (w.getArg! 0).cleanupAnnotations
        if dl.isAppOfArity ``KeccakNeonDefs.dualLane 3 then
          let s0 := dl.getArg! 0; let s1 := dl.getArg! 1; let k := dl.getArg! 2
          let fin0 ← mkAppOptM ``OfNat.ofNat #[some (mkApp (mkConst ``Fin) (mkNatLit 2)), some (mkNatLit 0), none]
          let isZero ← isDefEq (w.getArg! 1) fin0
          let st := if isZero then s0 else s1
          let thm := if isZero then ``norm_lane0_store else ``norm_lane1_store
          let u ← mkAppM ``unpackLane64 #[← mkAppM ``Array.getD #[st, k, z64]]
          return some (mkApp3 (mkConst ``Carbon.ptsTo) c0 (mkConst ``Carbon.Dfrac.full) u,
            mkAppN (mkConst thm) #[sp, addr, mkNatLit off, s0, s1, k, ha])
    return none
  return none

elab "sponge_norm_rate_stores_arr" ppSpace spStx:term:max ppSpace loStx:num ppSpace hiStx:num : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let pre := tgt.getArg! 2; let post := tgt.getArg! 3
      let some (pre', hEnt) ← normRateInTreeArr sp loStx.getNat hiStx.getNat pre
        | throwError "sponge_norm_rate_stores_arr: no stores matched"
      let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pc pre' post)
      g.assign (mkAppN (mkConst ``Carbon.Reaches.mono_pre) #[onExit, pc, pre, pre', post, hEnt, mNext])
      replaceMainGoal [mNext.mvarId!]

meta partial def fold21AuxArr (sp st : Expr) (blkOff k : Nat) : MetaM (Expr × Expr × Nat × Expr × Expr) := do
  let curOff := blkOff + 8 * k
  let z64 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
  let wE ← mkAppM ``Array.getD #[st, mkNatLit k, z64]
  let bsE ← mkAppM ``unpackLane64 #[wE]; let cOff ← mkCanonSpOff sp curOff
  let atomE := mkApp3 (mkConst ``Carbon.ptsTo) cOff (mkConst ``Carbon.Dfrac.full) bsE
  if k == 20 then
    return (atomE, bsE, 8, mkApp (mkConst ``unpackLane64_len) wE, mkApp (mkConst ``Carbon.Entails.refl) atomE)
  else
    let nextOff := curOff + 8
    let (restChain, restBs, restLen, hRestLen, hRest) ← fold21AuxArr sp st blkOff (k + 1)
    let inChain := mkApp2 (mkConst ``Carbon.sepConj) atomE restChain
    let midChain := mkApp2 (mkConst ``Carbon.sepConj) atomE
      (mkApp3 (mkConst ``Carbon.ptsTo) (← mkCanonSpOff sp nextOff) (mkConst ``Carbon.Dfrac.full) restBs)
    let hMono := mkAppN (mkConst ``Carbon.sepConj_mono_right) #[atomE, restChain, midChain.appArg!, hRest]
    let fullBs ← mkAppM ``HAppend.hAppend #[bsE, restBs]; let newLen := 8 + restLen
    let outPts := mkApp3 (mkConst ``Carbon.ptsTo) cOff (mkConst ``Carbon.Dfrac.full) fullBs
    let h8 := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit nextOff)
    let hMerge := mkAppN (mkConst ``merge_ptsTo8_cons)
      #[sp, mkNatLit curOff, mkNatLit nextOff, mkNatLit restLen, wE, restBs, hRestLen, ← mkDecideBnd64 newLen, h8]
    let hNewLen := mkAppN (mkConst ``len_append_unpack8)
      #[wE, restBs, mkNatLit restLen, mkNatLit newLen, hRestLen,
        mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit newLen)]
    return (inChain, fullBs, newLen, hNewLen, mkAppN (mkConst ``Carbon.Entails.trans) #[inChain, midChain, outPts, hMono, hMerge])

elab "sponge_fold_rate168_arr" ppSpace spStx:term:max ppSpace offStx:num ppSpace stStx:term:max : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let st ← elabTerm stStx (some (mkConst ``KeccakState)); let blkOff := offStx.getNat
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
      let mut laneMap : Std.HashMap Nat Expr := {}; let mut others : Array Expr := #[]
      for a in collectAtomsI preActual do
        let ac := a.cleanupAnnotations
        if ac.isAppOfArity ``Carbon.ptsTo 3 then
          if let some offN ← parseSpAddOffExt? sp (ac.getArg! 0) then
            if blkOff ≤ offN && offN < blkOff + 168 && (offN - blkOff) % 8 == 0 then
              laneMap := laneMap.insert ((offN - blkOff) / 8) a; continue
        others := others.push a
      if laneMap.size != 21 then throwError m!"sponge_fold_rate168_arr: expected 21 lanes at {blkOff}, found {laneMap.size}"
      let mut laneAtoms : Array Expr := #[]
      for k in [0:21] do laneAtoms := laneAtoms.push (laneMap.getD k default)
      let (_, fullBs, _, _, hFold21) ← fold21AuxArr sp st blkOff 0
      let restChain := mkSepChainI others
      let pulledPre := mkApp2 (mkConst ``Carbon.sepConj) (mkSepChainI laneAtoms) restChain
      let hPerm ← proveDirectPermI preActual pulledPre
      let cOff ← mkCanonSpOff sp blkOff
      let midPts := mkApp3 (mkConst ``Carbon.ptsTo) cOff (mkConst ``Carbon.Dfrac.full) fullBs
      let ratePts := mkApp3 (mkConst ``Carbon.ptsTo) cOff (mkConst ``Carbon.Dfrac.full) (mkApp2 (mkConst ``keccakExtractRate) (mkNatLit 21) st)
      let hFin := mkAppN (mkConst ``finish_rate168) #[sp, mkNatLit blkOff, st, fullBs, mkApp (mkConst ``keccakExtractRate_21_right) st]
      let hBlk := mkAppN (mkConst ``Carbon.Entails.trans) #[mkSepChainI laneAtoms, midPts, ratePts, hFold21, hFin]
      let finalPre := mkApp2 (mkConst ``Carbon.sepConj) ratePts restChain
      let hMono := mkAppN (mkConst ``Carbon.sepConj_mono_left) #[mkSepChainI laneAtoms, ratePts, restChain, hBlk]
      let hFull := mkAppN (mkConst ``Carbon.Entails.trans) #[preActual, pulledPre, finalPre, hPerm, hMono]
      let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pc finalPre post)
      g.assign (mkAppN (mkConst ``Carbon.Reaches.mono_pre) #[onExit, pc, preActual, finalPre, post, hFull, mCont])
      replaceMainGoal [mCont.mvarId!]
end ArrRateMeta

private theorem entails_of_eq {P Q : SepProp} (h : P = Q) : P ⊢ Q := h ▸ Carbon.Entails.refl P

private meta partial def unfocusInTree (rFVarId : Lean.FVarId) (rChain hLeaf : Lean.Expr) (e : Lean.Expr) :
    Lean.Meta.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let ec := e.cleanupAnnotations
  if ec.isFVar && ec.fvarId! == rFVarId then return some (rChain, hLeaf)
  else if ec.isAppOfArity ``Carbon.sepConj 2 then
    let l := ec.getArg! 0; let r := ec.getArg! 1
    if let some (r', hr) ← unfocusInTree rFVarId rChain hLeaf r then
      return some (Lean.mkApp2 (Lean.mkConst ``Carbon.sepConj) l r', Lean.mkAppN (Lean.mkConst ``Carbon.sepConj_mono_right) #[l, r, r', hr])
    else if let some (l', hl) ← unfocusInTree rFVarId rChain hLeaf l then
      return some (Lean.mkApp2 (Lean.mkConst ``Carbon.sepConj) l' r, Lean.mkAppN (Lean.mkConst ``Carbon.sepConj_mono_left) #[l, l', r, hl])
    else return none
  else return none

local elab "sponge_unfocus" ppSpace hId:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let lctx ← Lean.getLCtx
    let some hDecl := lctx.findFromUserName? hId.getId | Lean.throwError "sponge_unfocus: unknown hypothesis {hId}"
    let hTy := (← Lean.instantiateMVars hDecl.type).cleanupAnnotations
    let some (_, lhs, rhs) := hTy.eq? | Lean.throwError "sponge_unfocus: expected equality"
    let lhsC := lhs.cleanupAnnotations
    let rFVarId := lhsC.fvarId!
    let tgt := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations
    let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
    let hLeaf := Lean.mkApp3 (Lean.mkConst ``entails_of_eq) lhsC rhs hDecl.toExpr
    let some (pre', hEnt) ← unfocusInTree rFVarId rhs hLeaf preActual | Lean.throwError "sponge_unfocus: not found"
    let mSub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (Lean.mkApp4 (Lean.mkConst ``Carbon.Reaches) onExit pc pre' post)
    g.assign (Lean.mkAppN (Lean.mkConst ``Carbon.Reaches.mono_pre) #[onExit, pc, preActual, pre', post, hEnt, mSub])
    Lean.Elab.Tactic.replaceMainGoal [← mSub.mvarId!.tryClearMany #[hDecl.fvarId, rFVarId]]

/-! ## 2. Split Unpack Halves (`+0x1be8 -> +0x1ec8` and `+0x1ec8 -> +0x21cc`) -/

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
  ntt768_chunk_steps (latch := false) to 0x100
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
  sponge_unfocus hR_bg0
  rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1be8#64)).atomAddr (subAtom 250 u0Bytes).id + 0x100#64 =
    pl.atomAddr encapsulate1SerializedAtom.id + 0x1ce8#64 by
      change (pl.atomAddr encapsulate1SerializedAtom.id + 0x1be8#64) + 0x100#64 = _; rw [BitVec.add_assoc]; rfl]
  sponge_with_sub (cal_u1 pl)
  rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x1ce8#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1ce8#64)).atomAddr (subAtom 251 u1Bytes).id from rfl]
  sponge_focus_offs_ext sp [0x70, 0x80, 0x90, 0xa0, 0xb0, 0xc0, 0xd0, 0xe0, 0xf0, 0x100, 0x110, 0x130, 0x290, 0x2a0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3c0, 0x420, 0x430, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x510, 0x530, 0x590, 0x5a0, 0x5c0, 0x600, 0x6b0, 0x6c0, 0x6f0, 0x750, 0x790, 0x7a0, 0x7f0, 0x880, 0x8c0]
  intro R_bg1 hR_bg1
  ntt768_chunk_steps (latch := false) to 0x100
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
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
  ntt768_chunk_steps (latch := false) to 0xe0
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
  sponge_unfocus hR_bg2
  rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1de8#64)).atomAddr (subAtom 252 u2Bytes).id + 0xe0#64 =
    pl.atomAddr encapsulate1SerializedAtom.id + 0x1ec8#64 by
      change (pl.atomAddr encapsulate1SerializedAtom.id + 0x1de8#64) + 0xe0#64 = _; rw [BitVec.add_assoc]; rfl]
  exact hcont _ _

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
  ntt768_chunk_steps (latch := false) to 0x100
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
  sponge_unfocus hR_bg3
  rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1ec8#64)).atomAddr (subAtom 253 u3Bytes).id + 0x100#64 =
    pl.atomAddr encapsulate1SerializedAtom.id + 0x1fc8#64 by
      change (pl.atomAddr encapsulate1SerializedAtom.id + 0x1ec8#64) + 0x100#64 = _; rw [BitVec.add_assoc]; rfl]
  sponge_with_sub (cal_u4 pl)
  rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x1fc8#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1fc8#64)).atomAddr (subAtom 254 u4Bytes).id from rfl]
  sponge_focus_offs_ext sp [0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x230, 0x320, 0x460, 0x470, 0x500, 0x510, 0x540, 0x550, 0x560, 0x570, 0x580, 0x5f0, 0x640, 0x670, 0x680, 0x720, 0x730, 0x7e0, 0x820, 0x950, 0xb28, 0xb38, 0xb48, 0xb50, 0xb60, 0xb70, 0xb80, 0xb90, 0xba0, 0xbb0, 0xbc0, 0xbd0, 0xbe0, 0xbf0, 0xbf8, 0xc08, 0xc18, 0xc28, 0xc38, 0xc48, 0xc58, 0xc68, 0xc98]
  intro R_bg4 hR_bg4
  ntt768_chunk_steps (latch := false) to 0x110
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
  sponge_unfocus hR_bg4
  rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1fc8#64)).atomAddr (subAtom 254 u4Bytes).id + 0x110#64 =
    pl.atomAddr encapsulate1SerializedAtom.id + 0x20d8#64 by
      change (pl.atomAddr encapsulate1SerializedAtom.id + 0x1fc8#64) + 0x110#64 = _; rw [BitVec.add_assoc]; rfl]
  sponge_with_sub (cal_u5 pl)
  rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x20d8#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x20d8#64)).atomAddr (subAtom 255 u5Bytes).id from rfl]
  sponge_focus_offs_ext sp [0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x4b0, 0x4d0, 0x4e0, 0x520, 0x530, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x620, 0x630, 0x650, 0x660, 0x6b0, 0x6c0, 0x6d0, 0x780, 0x7d0, 0x7f0, 0x810, 0x880, 0xc78, 0xc88, 0xd00, 0xd10, 0xd20, 0xd30, 0xd48, 0xd58, 0xd68, 0xd78, 0xd88, 0xd98, 0xda8, 0xdb8, 0xdc8, 0xdd8, 0xdf0, 0xe00, 0xe10, 0xe20, 0xe30, 0xe40, 0xe50, 0xe60, 0xe70, 0xe80, 0xe90]
  intro R_bg5 hR_bg5
  ntt768_chunk_steps (latch := false) to 0xf4
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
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

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleUnpack
