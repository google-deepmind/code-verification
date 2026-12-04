/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeDeser10
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeNtt15
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeNtt67
import Lean
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeNtt15

/-!
# 3-Iteration `ct1` `deser10 + decomp10 + neonPolyNtt16` Segment (`Decaps768DecodeNtt`)

Proves `[0x040c .. 0x1828]` on `decapsulateNeonAtom` (`LibsignalBinary`):

1. `step_ntt_barrett` (`[0x1568 .. 0x180c]`, `subAtom 511`): 32-vector Barrett reduction + loop tail.
2. `step_zero_buf512` (`[0x0520 .. 0x05b0]`, `subAtom 516`): 512-byte scratch zeroing.
3. `step_ct1_memcpy_mid` (`[0x06bc .. 0x06dc]`): `memcpy(sp + 0x2ed0 + 512*i, sp + 0x16b0, 512)`.
4. `step_ct1_iter` (`[0x0520 .. 0x180c]`): 1 outer `ct1` iteration (`deser10 + decomp10 + NTT`).
5. `step_decode_ct1` (`[0x040c .. 0x1828]`): `.rodata` setup + 3 iterations + `memcpy` to `sp + 0x16b0`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeNtt

open Lean Meta Elab Tactic
open Arm64 (ConditionHolds leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepProp SimdRegs StackBelow
  emp evalPureInstr? ptsTo ptsToU128 ptsToUninit regsOwn subPState)
open Carbon.ObjLink (AtomId CodeAtom CodeAtomLoaded LinkPlacement RelocSite
  relocSiteAt step_atom_call26_frameX30 step_atom_pure_noReloc)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX30)
open LibsignalBinary.Generated.Crypto
  (cst8_off18Atom cst8_off20Atom cst8_off28Atom cst8_off30Atom
   libcrux_ml_kem_cst16_off3c0Atom libcrux_ml_kem_cst16_off3d0Atom libcrux_ml_kem_cst16_off3e0Atom
   rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec
  (Poly16 decodeAndDecompress polyNtt neonBarrettReduce16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
  (simdAdd8h simdMla8h simdSqdmulh8h simdSshr8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (neonNttStage16 neonPolyNtt16 neonPolyNtt16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
  (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
  (subRelId subAtomRel shiftPlSub codeAtomLoaded_subslice)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
  (decapsulateNeonAtom zetasAtom decapsulateNeonAtom_len decapsRodata8Ids decapsRodata16Ids
   Decaps768Placement Decaps768LoadedCtx decapsCtx_memcpy_uninit_ok
   reaches_with_subCtx reaches_forget_ptsTo vec32ToBytes poly16ToBytes poly16ToBytes_length
   vec32SlotsFrom vec16PairsFrom vec16PairsFrom_eq_slots16 ptsTo_vec32ToBytes_eq_pairs32
   uninitSlots ptsToUninit_eq_uninitSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure
  (DecodeSubCtx decapsCtx_neonCode decapsCtx_decodeSubCtx
   decodeAndDecompress_size decodeAndDecompress10_poly16_spec hwBarrettVec_eq neonPolyNtt16_of_stages)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeDeser10 (Deser10SimdInv step_deser10_loop)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeNtt15
  (Ntt15HighSpills Ntt15ConstStack cst16_off3d0_eq_leBytes128 step_ntt15 buildFastAtomFacts? nttRunCachedTo)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeNtt67 (step_ntt67)

/-! ## 1. Unrolled Barrett Reduction (`[0x1568 .. 0x180c]`, `subAtom 511`) -/

private def nttBarrettBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1568 0x02a4

private def nttBarrettSubAtom : CodeAtom := subAtom 511 nttBarrettBytes

private theorem reaches_of_cur_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (k : let rbCur := rb; Reaches onExit pc (ctx ∗ regsOwn rbCur ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post := k

private theorem reaches_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P P' : SepProp}
    {post : BitVec 64 → SepProp} (hr : Reaches onExit pc P' post) (h : P ⊢ P') :
    Reaches onExit pc P post := Reaches.mono_pre h hr

private theorem ptsTo_pair128_eq (addr : BitVec 64) (a1 b1 a2 b2 : BitVec 128) (ha : a1 = a2) (hb : b1 = b2) :
    ptsTo addr .full (leBytes128 a1 ++ leBytes128 b1) ⊢ ptsTo addr .full (leBytes128 a2 ++ leBytes128 b2) := by
  cases ha; cases hb; exact Entails.rfl

private theorem dup_readReg20_eq (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
    x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64)
    (pst : Arm64.PState) (fpsr : BitVec 32) (sr : SimdRegs) (c : BitVec 16) (h : x20.truncate 16 = c) :
    dup8x16 ((MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
      x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pst fpsr sr).readReg64
      (Arm64.Reg.fromZRBits 20#5) |>.truncate 16) = dup8x16 c := by cases h; rfl

private theorem barrett_step {s7 out : Poly16} (hs7 : s7.size = 256)
    (hout : out = s7.map neonBarrettReduce16) (idx : Fin 32)
    (v1 v2 v20159 v1024 vNegQ : BitVec 128)
    (hv1 : v1 = PolyVec128 s7 idx) (hv2 : v2 = PolyVec128 s7 idx)
    (h1 : v20159 = dup8x16 0x4ebf#16) (h2 : v1024 = dup8x16 0x0400#16) (h3 : vNegQ = dup8x16 0xf2ff#16) :
    simdMla8h v1 (simdSshr8h (simdAdd8h (simdSqdmulh8h v2 v20159) v1024) 11) vNegQ = PolyVec128 out idx := by
  cases hv1; cases hv2; cases hout; exact hwBarrettVec_eq hs7 idx v20159 v1024 vNegQ h1 h2 h3

section BarrettMeta

private meta def mkClosedDecide (dCache : IO.Ref (ExprMap Expr)) (prop : Expr) : MetaM Expr := do
  if let some prf := (← dCache.get)[prop]? then return prf
  let dec ← mkAppOptM ``decide #[some prop, none]
  let hTrue ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)) (← mkEq dec (mkConst ``Bool.true))
  let prf ← mkAppOptM ``of_decide_eq_true #[some prop, none, some hTrue]
  dCache.modify fun m => m.insert prop prf; return prf

private meta def proveDup20Eq (dCache : IO.Ref (ExprMap Expr)) (vec target16 : Expr) : MetaM Expr := do
  let bv16Ty := mkApp (mkConst ``BitVec) (mkNatLit 16); let bv128Ty := mkApp (mkConst ``BitVec) (mkNatLit 128)
  let vc := vec.cleanupAnnotations
  if vc.isAppOfArity ``dup8x16 1 && (vc.getArg! 0).cleanupAnnotations.isAppOfArity ``BitVec.truncate 3 then
    let rr := ((vc.getArg! 0).cleanupAnnotations.getArg! 2).cleanupAnnotations
    if rr.isAppOfArity ``Carbon.MachineRegs.readReg64 2 then
      let rbC := (rr.getArg! 0).cleanupAnnotations; let rC := (rr.getArg! 1).cleanupAnnotations
      if rbC.isAppOfArity ``Carbon.MachineRegs.mk 35 && rC.isAppOfArity ``Arm64.Reg.fromZRBits 1 &&
         (← Carbon.SymExecImpl.evalClosedBitVecNat? 5 (rC.getArg! 0)) == some 20#5 then
        let hTr ← mkClosedDecide dCache (mkApp3 (mkConst ``Eq [Level.one]) bv16Ty (mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 64) (mkNatLit 16) (rbC.getArg! 20)) target16)
        return mkAppN (mkConst ``dup_readReg20_eq) (rbC.getAppArgs ++ #[target16, hTr])
  mkClosedDecide dCache (mkApp3 (mkConst ``Eq [Level.one]) bv128Ty vec (mkApp (mkConst ``dup8x16) target16))

private meta def normBarrettVec (dCache : IO.Ref (ExprMap Expr)) (s7E hs7E outE houtE e : Expr) : MetaM (Expr × Expr) := do
  let bv128Ty := mkApp (mkConst ``BitVec) (mkNatLit 128); let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``simdMla8h 3 && (ec.getArg! 1).cleanupAnnotations.isAppOfArity ``simdSshr8h 2 then
    let addE := ((ec.getArg! 1).cleanupAnnotations.getArg! 0).cleanupAnnotations
    if addE.isAppOfArity ``simdAdd8h 2 && (addE.getArg! 0).cleanupAnnotations.isAppOfArity ``simdSqdmulh8h 2 then
      let sqE := (addE.getArg! 0).cleanupAnnotations; let v1 := ec.getArg! 0; let v1c := v1.cleanupAnnotations
      if v1c.isAppOfArity ``PolyVec128 2 then
        let idxFin := v1c.getArg! 1; let reflPV := mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Ty v1c
        let h1 ← proveDup20Eq dCache (sqE.getArg! 1) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 16) (mkNatLit 0x4ebf))
        let h2 ← proveDup20Eq dCache (addE.getArg! 1) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 16) (mkNatLit 0x0400))
        let h3 ← proveDup20Eq dCache (ec.getArg! 2) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 16) (mkNatLit 0xf2ff))
        return (mkApp2 (mkConst ``PolyVec128) outE idxFin, mkAppN (mkConst ``barrett_step)
          #[s7E, outE, hs7E, houtE, idxFin, v1, sqE.getArg! 0, sqE.getArg! 1, addE.getArg! 1, ec.getArg! 2, reflPV, reflPV, h1, h2, h3])
  throwError "normBarrettVec: unexpected vector `{e}`"

private meta partial def rewriteBarrettTree (dCache : IO.Ref (ExprMap Expr))
    (s7E hs7E outE houtE e : Expr) : MetaM (Expr × Expr) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``Carbon.sepConj 2 then
    let p := ec.getArg! 0; let q := ec.getArg! 1
    let (p', hp) ← rewriteBarrettTree dCache s7E hs7E outE houtE p
    let (q', hq) ← rewriteBarrettTree dCache s7E hs7E outE houtE q
    return (mkApp2 (mkConst ``Carbon.sepConj) p' q', mkAppN (mkConst ``Carbon.sepConj_mono) #[p, p', q, q', hp, hq])
  if ec.isAppOfArity ``Carbon.ptsTo 3 then
    let dq := (ec.getArg! 1).cleanupAnnotations; let bs := (ec.getArg! 2).cleanupAnnotations
    if (dq.isConstOf ``Dfrac.full || dq.isAppOfArity ``Dfrac.own 1) && bs.isAppOfArity ``HAppend.hAppend 6 then
      let lhs := (bs.getArg! 4).cleanupAnnotations; let rhs := (bs.getArg! 5).cleanupAnnotations
      if lhs.isAppOfArity ``Arm64.leBytes128 1 && rhs.isAppOfArity ``Arm64.leBytes128 1 then
        let v1 := lhs.getArg! 0; let v2 := rhs.getArg! 0
        let (v1', h1) ← normBarrettVec dCache s7E hs7E outE houtE v1
        let (v2', h2) ← normBarrettVec dCache s7E hs7E outE houtE v2
        let listBv8 := mkApp (mkConst ``List [Level.zero]) (mkApp (mkConst ``BitVec) (mkNatLit 8))
        let bs' := mkApp6 (mkConst ``HAppend.hAppend [Level.zero, Level.zero, Level.zero])
          listBv8 listBv8 listBv8
          (mkApp2 (mkConst ``instHAppendOfAppend [Level.zero]) listBv8
            (mkApp (mkConst ``List.instAppend [Level.zero]) (mkApp (mkConst ``BitVec) (mkNatLit 8))))
          (mkApp (mkConst ``Arm64.leBytes128) v1') (mkApp (mkConst ``Arm64.leBytes128) v2')
        return (mkApp3 (mkConst ``Carbon.ptsTo) (ec.getArg! 0) (mkConst ``Carbon.Dfrac.full) bs',
          mkAppN (mkConst ``ptsTo_pair128_eq) #[ec.getArg! 0, v1, v2, v1', v2', h1, h2])
  return (e, mkApp (mkConst ``Carbon.Entails.refl) e)

private meta def nttNormPairsBarrettTac (s7 hs7 out hout : Name) : TacticM Unit :=
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1
      let pre := tgt.getArg! 2; let post := tgt.getArg! 3
      let s7E ← getFVarFromUserName s7; let hs7E ← getFVarFromUserName hs7
      let outE ← getFVarFromUserName out; let houtE ← getFVarFromUserName hout
      let dCache ← IO.mkRef ({} : ExprMap Expr)
      let (preNorm, hNorm) ← rewriteBarrettTree dCache s7E hs7E outE houtE pre
      let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pc preNorm post)
      g.assign (mkAppN (mkConst ``Carbon.Reaches.mono_pre) #[onExit, pc, pre, preNorm, post, hNorm, mCont])
      replaceMainGoal [mCont.mvarId!]

end BarrettMeta

attribute [local irreducible] PolyVec128 simdAdd8h simdMla8h simdSshr8h simdSqdmulh8h

private theorem step_ntt_barrett_sub {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {sp x21 x23 x24 x26 : BitVec 64} {s7 out : Poly16}
    {R : SepProp} {post : BitVec 64 → SepProp} (hs7 : s7.size = 256) (hout : out = s7.map neonBarrettReduce16)
    (hsp_align : sp.toNat % 16 = 0) (hx21_align : x21.toNat % 16 = 0)
    (hsp_bnd : sp.toNat + 0x900 ≤ 2 ^ 64) (hx21_bnd : x21.toNat + 0x200 ≤ 2 ^ 64)
    (hsp : rb.sp = sp) (hx20 : rb.x20 = 0x4ebf#64) (hx21 : rb.x21 = x21)
    (hx23 : rb.x23 = x23) (hx24 : rb.x24 = x24) (hx26 : rb.x26 = x26)
    (hNext : ∀ (rb1 : MachineRegs),
      rb1.sp = sp → rb1.x8 = x24 → rb1.x19 = rb.x19 → rb1.x20 = 0x4ebf#64 → rb1.x21 = x21 → rb1.x22 = rb.x22 →
      rb1.x23 = x23 + 0x200#64 → rb1.x24 = x24 → rb1.x25 = rb.x25 → rb1.x26 = x26 + 0x140#64 → rb1.x27 = rb.x27 →
      rb1.x28 = rb.x28 → rb1.x29 = rb.x29 → rb1.pstate = subPState x24 3#64 →
      rb1.simd.v8 = rb.simd.v8 → rb1.simd.v9 = rb.simd.v9 → rb1.simd.v10 = rb.simd.v10 →
      rb1.simd.v11 = rb.simd.v11 → rb1.simd.v12 = rb.simd.v12 →
      rb1.simd.v20 = 0x000003ff000003ff000003ff000003ff#128 → rb1.simd.v21 = 0x00000000000000000000000400060008#128 →
      Reaches onExit (pl.atomAddr nttBarrettSubAtom.id + 0x02a4#64)
        (CodeAtomLoaded nttBarrettSubAtom pl ∗ regsOwn rb1 ∗ ptsTo (sp + 0x8f0#64) .full cst8_off18Atom.bytes ∗
          vec16PairsFrom x21 .full (PolyVec128 out) 0 16 ∗ R) post) :
    Reaches onExit (pl.atomAddr nttBarrettSubAtom.id)
      (CodeAtomLoaded nttBarrettSubAtom pl ∗ regsOwn rb ∗ ptsTo (sp + 0x8f0#64) .full cst8_off18Atom.bytes ∗
        vec16PairsFrom x21 .full (PolyVec128 s7) 0 16 ∗ R) post := by
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, rx20, rx21, x22, rx23, rx24, x25, rx26, x27, x28, x29, x30, rsp, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp hx20 hx21 hx23 hx24 hx26 hNext; subst hsp hx20 hx21 hx23 hx24 hx26; dsimp only [vec16PairsFrom]
  run_tac (do let cached? ← buildFastAtomFacts? (← getMainGoal); nttRunCachedTo cached? 0x029c true)
  ntt768_chunk_steps (chunk := 4, maxChunks := 2, latch := false) to 0x02a4
  run_tac (nttNormPairsBarrettTac `s7 `hs7 `out `hout)
  refine reaches_of_cur_regs ?_; intro rbCur
  refine Reaches.mono_pre ?_
    (hNext rbCur rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (show (word64OfBytesLE cst8_off18Atom.bytes 0).zeroExtend 128 = 0x00000000000000000000000400060008#128 by decide))
  dsimp only [vec16PairsFrom]; sep_perm

theorem step_ntt_barrett {onExit : ProcessOutcome → Prop}
    {pl0 : LinkPlacement} {rb : MachineRegs} {sp x21 x23 x24 x26 : BitVec 64} {s7 : Poly16}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs7 : s7.size = 256) (hsp_align : sp.toNat % 16 = 0) (hx21_align : x21.toNat % 16 = 0)
    (hsp_bnd : sp.toNat + 0x900 ≤ 2 ^ 64) (hx21_bnd : x21.toNat + 0x200 ≤ 2 ^ 64)
    (hsp : rb.sp = sp) (hx20 : rb.x20 = 0x4ebf#64) (hx21 : rb.x21 = x21)
    (hx23 : rb.x23 = x23) (hx24 : rb.x24 = x24) (hx26 : rb.x26 = x26)
    (hNext : ∀ (out : Poly16) (rb1 : MachineRegs),
      out = s7.map neonBarrettReduce16 → rb1.sp = sp → rb1.x8 = x24 → rb1.x19 = rb.x19 → rb1.x20 = 0x4ebf#64 →
      rb1.x21 = x21 → rb1.x22 = rb.x22 → rb1.x23 = x23 + 0x200#64 → rb1.x24 = x24 → rb1.x25 = rb.x25 →
      rb1.x26 = x26 + 0x140#64 → rb1.x27 = rb.x27 → rb1.x28 = rb.x28 → rb1.x29 = rb.x29 → rb1.pstate = subPState x24 3#64 →
      rb1.simd.v8 = rb.simd.v8 → rb1.simd.v9 = rb.simd.v9 → rb1.simd.v10 = rb.simd.v10 →
      rb1.simd.v11 = rb.simd.v11 → rb1.simd.v12 = rb.simd.v12 →
      rb1.simd.v20 = 0x000003ff000003ff000003ff000003ff#128 → rb1.simd.v21 = 0x00000000000000000000000400060008#128 →
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x180c#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb1 ∗ ptsTo (sp + 0x8f0#64) .full cst8_off18Atom.bytes ∗
          vec16PairsFrom x21 .full (PolyVec128 out) 0 16 ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1568#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb ∗ ptsTo (sp + 0x8f0#64) .full cst8_off18Atom.bytes ∗
        vec16PairsFrom x21 .full (PolyVec128 s7) 0 16 ∗ R) post := by
  set out := s7.map neonBarrettReduce16 with hout
  have hSub : CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded nttBarrettSubAtom (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x1568#64)) :=
    codeAtomLoaded_subslice_noRelocs (len := 0x02a4) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)
  have hDup : (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb ∗ ptsTo (sp + 0x8f0#64) .full cst8_off18Atom.bytes ∗ vec16PairsFrom x21 .full (PolyVec128 s7) 0 16 ∗ R) ⊢
      (CodeAtomLoaded nttBarrettSubAtom (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x1568#64)) ∗ regsOwn rb ∗
        ptsTo (sp + 0x8f0#64) .full cst8_off18Atom.bytes ∗ vec16PairsFrom x21 .full (PolyVec128 s7) 0 16 ∗ (R ∗ CodeAtomLoaded decapsulateNeonAtom pl0)) := by
    (conv => lhs; lhs; rw [Carbon.pers_dup (CodeAtomLoaded decapsulateNeonAtom pl0)])
    exact Entails.trans (Carbon.sepConj_mono (Carbon.sepConj_mono hSub (Entails.refl _)) (Entails.refl _)) (by sep_perm)
  refine Reaches.mono_pre hDup (step_ntt_barrett_sub (pl := shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x1568#64))
    hs7 hout hsp_align hx21_align hsp_bnd hx21_bnd hsp hx20 hx21 hx23 hx24 hx26
    fun rb1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 => ?_)
  dsimp only [shiftPl]; rw [show (pl0.atomAddr decapsulateNeonAtom.id + 0x1568#64) + 0x02a4#64 = pl0.atomAddr decapsulateNeonAtom.id + 0x180c#64 by rw [BitVec.add_assoc]; rfl]
  exact Reaches.mono_pre (by sep_perm) (hNext out rb1 rfl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21)

/-! ## 2. 512-Byte Zeroing (`[0x0520 .. 0x05b0]`) & Mid-Loop `memcpy` (`[0x06bc .. 0x06dc]`) -/

private def zero512Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x0520 0x0090

private def zero512SubAtom : CodeAtom := subAtom 516 zero512Bytes

private def ct1MemcpyPrepBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x06bc 0x0020

private def ct1MemcpyPrepRelocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x06bc 0x0020

private def ct1MemcpyPrepSubAtom : CodeAtom := subAtomRel 517 ct1MemcpyPrepBytes ct1MemcpyPrepRelocs

private def ct1FinishPrepBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1810 0x0018

private def ct1FinishPrepRelocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1810 0x0018

private def ct1FinishPrepSubAtom : CodeAtom := subAtomRel 518 ct1FinishPrepBytes ct1FinishPrepRelocs

private theorem ptsTo_poly16ToBytes_eq_pairs32 (base : BitVec 64) (dq : Dfrac) (p : Poly16) :
    ptsTo base dq (poly16ToBytes p) = vec16PairsFrom base dq (PolyVec128 p) 0 16 := by
  unfold poly16ToBytes; exact ptsTo_vec32ToBytes_eq_pairs32 base dq (PolyVec128 p)

private theorem step_zero_buf512 {onExit : ProcessOutcome → Prop}
    {pl0 : LinkPlacement} {rb : MachineRegs} {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x18b0 ≤ 2 ^ 64)
    (hsp : rb.sp = sp) (hSimd : Deser10SimdInv rb)
    (hNext : ∀ (rb1 : MachineRegs),
      rb1.sp = sp → rb1.x8 = rb.x8 → rb1.x9 = rb.x26 → rb1.x10 = 0x10#64 →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x22 = rb.x22 → rb1.x23 = rb.x23 →
      rb1.x24 = rb.x8 + 1#64 → rb1.x25 = rb.x25 → rb1.x26 = rb.x26 → rb1.x27 = rb.x27 →
      rb1.x28 = rb.x28 → rb1.x29 = rb.x29 → Deser10SimdInv rb1 →
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x05b0#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb1 ∗
          vec16PairsFrom (sp + 0x16b0#64) .full (fun _ => 0#128) 0 16 ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x0520#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb ∗
        ptsToUninit (sp + 0x16b0#64) 512 ∗ R) post := by
  have hSub : CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded zero512SubAtom (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x0520#64)) :=
    codeAtomLoaded_subslice_noRelocs (len := 0x0090) rfl (by decide) (by decide) (by decide)
      (by rw [decapsulateNeonAtom_len]; omega) (by decide)
  rw [show (512 : Nat) = 16 * 32 by rfl, ptsToUninit_eq_uninitSlots sp 0x16b0 16 32 (by omega)]
  have hDup : (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb ∗ uninitSlots sp 0x16b0 16 32 ∗ R) ⊢
      (CodeAtomLoaded zero512SubAtom (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x0520#64)) ∗
        regsOwn rb ∗ uninitSlots sp 0x16b0 16 32 ∗ (R ∗ CodeAtomLoaded decapsulateNeonAtom pl0)) := by
    conv => lhs; lhs; rw [Carbon.pers_dup (CodeAtomLoaded decapsulateNeonAtom pl0)]
    refine Entails.trans (Carbon.sepConj_mono (Carbon.sepConj_mono hSub (Entails.refl _)) (Entails.refl _)) ?_; sep_perm
  refine Reaches.mono_pre hDup ?_
  change Reaches onExit
    ((shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + 0x0520#64)).atomAddr zero512SubAtom.id) _ _
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only [MachineRegs.sp] at hsp; subst hsp
  dsimp only [uninitSlots]
  sym_steps
  dsimp only [shiftPl]
  rw [show (pl0.atomAddr decapsulateNeonAtom.id + 0x0520#64) + 0x0090#64 =
      pl0.atomAddr decapsulateNeonAtom.id + 0x05b0#64 by rw [BitVec.add_assoc]; rfl]
  refine reaches_of_cur_regs ?_; intro rbCur
  refine Reaches.mono_pre ?_
    (hNext rbCur rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      ⟨hSimd.1, hSimd.2.1, hSimd.2.2.1, hSimd.2.2.2.1, hSimd.2.2.2.2.1, hSimd.2.2.2.2.2⟩)
  rw [vec16PairsFrom_eq_slots16 (rsp + 0x16b0#64) .full (fun _ => 0#128) 0 16 (by decide)]
  dsimp only [vec32SlotsFrom, ptsToU128]; simp only [BitVec.add_assoc]; sep_perm

attribute [local irreducible] poly16ToBytes

private theorem step_ct1_memcpy_mid {onExit : ProcessOutcome → Prop}
    {pl0 : LinkPlacement} (hpl : Decaps768Placement pl0) {rb : MachineRegs}
    {sp : BitVec 64} (i : Nat) (hi : i < 3) {p0 : Poly16} (_hp0 : p0.size = 256)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x34d0 ≤ 2 ^ 64)
    (hsp : rb.sp = sp) (hx8 : rb.x8 = BitVec.ofNat 64 i)
    (hNext : ∀ (rb1 : MachineRegs),
      rb1.sp = sp → rb1.x19 = rb.x19 → rb1.x20 = rb.x20 →
      rb1.x21 = sp + BitVec.ofNat 64 (0x2ed0 + 512 * i) →
      rb1.x22 = rb.x22 → rb1.x23 = rb.x23 → rb1.x24 = rb.x24 → rb1.x25 = rb.x25 →
      rb1.x26 = rb.x26 → rb1.x27 = rb.x27 → rb1.x28 = rb.x28 → rb1.x29 = rb.x29 →
      rb1.simd.v9.truncate 64 = rb.simd.v9.truncate 64 →
      rb1.simd.v10.truncate 64 = rb.simd.v10.truncate 64 →
      rb1.simd.v11.truncate 64 = rb.simd.v11.truncate 64 →
      rb1.simd.v12.truncate 64 = rb.simd.v12.truncate 64 →
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x06dc#64)
        (Decaps768LoadedCtx pl0 ∗ regsOwn rb1 ∗
          ptsToUninit (sp + 0x16b0#64) 512 ∗
          vec16PairsFrom (sp + BitVec.ofNat 64 (0x2ed0 + 512 * i)) .full (PolyVec128 p0) 0 16 ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x06bc#64)
      (Decaps768LoadedCtx pl0 ∗ regsOwn rb ∗
        vec16PairsFrom (sp + 0x16b0#64) .full (PolyVec128 p0) 0 16 ∗
        ptsToUninit (sp + BitVec.ofNat 64 (0x2ed0 + 512 * i)) 512 ∗ R) post := by
  let plSub := shiftPlSub pl0 (subRelId 517) decapsulateNeonAtom.id 0x06bc
  have hSub : Decaps768LoadedCtx pl0 ⊢ CodeAtomLoaded ct1MemcpyPrepSubAtom plSub :=
    Entails.trans (decapsCtx_neonCode pl0)
      (codeAtomLoaded_subslice (idx := 517) (start := 0x06bc) (len := 0x0020)
        rfl rfl (by decide) (by decide) (by decide)
        (by rw [decapsulateNeonAtom_len]; omega) (by decide) (by decide) (by decide) (by decide))
  rw [← ptsTo_poly16ToBytes_eq_pairs32 (sp + 0x16b0#64) .full p0]
  refine reaches_with_subCtx hSub ?_
  have hStartPc : pl0.atomAddr decapsulateNeonAtom.id + 0x06bc#64 = plSub.atomAddr ct1MemcpyPrepSubAtom.id := by
    simp [plSub, ct1MemcpyPrepSubAtom, subAtomRel, shiftPlSub]
  rw [hStartPc]
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, rx8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pst, fpsr, sr⟩
  dsimp only at hsp hx8 hNext; subst hsp hx8
  sym_chunk_steps (chunk := 8, maxChunks := 2, latch := false) to 0x001c
  have hx21_eq : (rsp + 0x2ed0#64) + ((BitVec.ofNat 64 i) <<< 9) = rsp + BitVec.ofNat 64 (0x2ed0 + 512 * i) := by
    rcases i with _ | _ | _ | _ <;> first | omega | (rw [BitVec.add_assoc]; rfl)
  have hp0_len : (poly16ToBytes p0).length = 512 := poly16ToBytes_length p0
  have hDstBnd : (rsp + BitVec.ofNat 64 (0x2ed0 + 512 * i)).toNat + 512 ≤ 2 ^ 64 := by
    rcases i with _ | _ | _ | _ <;> first | omega | (rw [BitVec.toNat_add_of_lt (by simp; omega)]; simp; omega)
  have hSrcBnd : (rsp + 0x16b0#64).toNat + 512 ≤ 2 ^ 64 := by rw [BitVec.toNat_add_of_lt (by simp; omega)]; simp; omega
  have hPreCall : ∀ rbC : MachineRegs,
      rbC.sp = rsp → rbC.x0 = rsp + BitVec.ofNat 64 (0x2ed0 + 512 * i) → rbC.x1 = rsp + 0x16b0#64 → rbC.x2 = 512#64 →
      (CodeAtomLoaded ct1MemcpyPrepSubAtom plSub ∗
        regsOwn rbC ∗ Decaps768LoadedCtx pl0 ∗ ptsTo (rsp + 0x16b0#64) .full (poly16ToBytes p0) ∗
        ptsToUninit (rsp + BitVec.ofNat 64 (0x2ed0 + 512 * i)) 512 ∗ R) ⊢
      ((CodeAtomLoaded ct1MemcpyPrepSubAtom plSub ∗ Decaps768LoadedCtx pl0) ∗
        regsOwn rbC ∗ StackBelow rbC.sp 0 ∗ (memcpyUninitSpec .full (poly16ToBytes p0)).pre rbC ∗ R) := by
    intro rbC hcSp hc0 hc1 hc2; dsimp only [memcpyUninitSpec]; rw [hcSp, hc0, hc1, hc2, Carbon.stackBelow_zero]
    sep_frame
  refine reaches_of_cur_regs ?_; intro rbCur
  refine Reaches.mono_pre (hPreCall rbCur rfl hx21_eq rfl rfl) ?_
  refine step_atom_call26_frameX30 (atom := ct1MemcpyPrepSubAtom) (pl := plSub) (off := 0x001c)
    (r := { offset := 0x001c, kind := .call26, target := .sym "memcpy" false, addend := 0 })
    (cap := 0) (memcpyUninitSpec_frameX30 .full (poly16ToBytes p0))
    (Carbon.sepConj_elim_left _ _)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide) hsp_align (Nat.le_refl 0)
    (by
      have hven : plSub.veneerAt ct1MemcpyPrepSubAtom.id 0x001c = none := hpl.veneer_neon 0x06d8
      rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven]
      exact Carbon.AbiCallOk.mono_ctx (Carbon.sepConj_elim_right _ _) (decapsCtx_memcpy_uninit_ok hpl .full _))
    fun rb' hcs => ?_
  dsimp only [memcpyUninitSpec, rbCur]
  have hEndPc : (plSub.atomAddr ct1MemcpyPrepSubAtom.id + 0x001c#64) + 4#64 =
      pl0.atomAddr decapsulateNeonAtom.id + 0x06dc#64 := by
    simp only [plSub, ct1MemcpyPrepSubAtom, subAtomRel, shiftPlSub, beq_self_eq_true, ↓reduceIte]
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [Carbon.stackBelow_zero, hx21_eq, hEndPc]
  refine reaches_forget_ptsTo (addr := rsp + 0x16b0#64) (bs := poly16ToBytes p0) (by sep_frame; exact Entails.rfl) ?_
  rw [hp0_len, ptsTo_poly16ToBytes_eq_pairs32]
  exact Reaches.mono_pre (by sep_cancel)
    (hNext rb' hcs.sp_eq hcs.x19_eq hcs.x20_eq (hcs.x21_eq.trans hx21_eq)
      hcs.x22_eq hcs.x23_eq hcs.x24_eq hcs.x25_eq hcs.x26_eq hcs.x27_eq hcs.x28_eq hcs.x29_eq hcs.d9_eq hcs.d10_eq hcs.d11_eq hcs.d12_eq)

/-! ## 3. Single Outer `ct1` Iteration (`[0x0520 .. 0x180c]`) & Branch -/

private theorem step_ct1_iter {onExit : ProcessOutcome → Prop}
    {pl0 : LinkPlacement} (hpl : Decaps768Placement pl0) {rb : MachineRegs}
    {sp : BitVec 64} (i : Nat) (hi : i < 3) {chunk : List (BitVec 8)} (hchunk : chunk.length = 320)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x34d0 ≤ 2 ^ 64)
    (hsp : rb.sp = sp) (hx8 : rb.x8 = BitVec.ofNat 64 i)
    (hx19 : rb.x19 = 0xf301#64) (hx20 : rb.x20 = 0x4ebf#64)
    (hx22 : rb.x22 = pl0.atomAddr zetasAtom.id)
    (hx23 : rb.x23 = sp + BitVec.ofNat 64 (0x2ee0 + 512 * i))
    (hx26 : rb.x26 = sp + BitVec.ofNat 64 (0xd9a + 320 * i))
    (hx27 : rb.x27 = sp + 0x16b0#64) (hSimd : Deser10SimdInv rb)
    (hNext : ∀ (uHat : Poly16) (rb1 : MachineRegs),
      PolyBounded16 1664 uHat →
      PolyRepresents uHat (polyNtt (decodeAndDecompress 10 chunk)) →
      rb1.sp = sp → rb1.x8 = BitVec.ofNat 64 (i + 1) →
      rb1.x19 = 0xf301#64 → rb1.x20 = 0x4ebf#64 → rb1.x22 = pl0.atomAddr zetasAtom.id →
      rb1.x23 = sp + BitVec.ofNat 64 (0x2ee0 + 512 * (i + 1)) →
      rb1.x25 = rb.x25 →
      rb1.x26 = sp + BitVec.ofNat 64 (0xd9a + 320 * (i + 1)) →
      rb1.x27 = sp + 0x16b0#64 → rb1.x28 = rb.x28 → rb1.x29 = rb.x29 →
      rb1.pstate = subPState (BitVec.ofNat 64 (i + 1)) 3#64 →
      Deser10SimdInv rb1 →
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x180c#64)
        (Decaps768LoadedCtx pl0 ∗ regsOwn rb1 ∗
          ptsTo (pl0.atomAddr zetasAtom.id) .discarded zetasAtom.bytes ∗
          Ntt15ConstStack sp ∗
          ptsTo (sp + 0x240#64) .full libcrux_ml_kem_cst16_off3e0Atom.bytes ∗
          ptsTo (sp + 0x8f0#64) .full cst8_off18Atom.bytes ∗
          ptsTo (sp + BitVec.ofNat 64 (0xd90 + 320 * i)) .full chunk ∗
          ptsToUninit (sp + 0x16b0#64) 512 ∗
          ptsTo (sp + BitVec.ofNat 64 (0x2ed0 + 512 * i)) .full (poly16ToBytes uHat) ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x0520#64)
      (Decaps768LoadedCtx pl0 ∗ regsOwn rb ∗
        ptsTo (pl0.atomAddr zetasAtom.id) .discarded zetasAtom.bytes ∗
        Ntt15ConstStack sp ∗
        ptsTo (sp + 0x240#64) .full libcrux_ml_kem_cst16_off3e0Atom.bytes ∗
        ptsTo (sp + 0x8f0#64) .full cst8_off18Atom.bytes ∗
        ptsTo (sp + BitVec.ofNat 64 (0xd90 + 320 * i)) .full chunk ∗
        ptsToUninit (sp + 0x16b0#64) 512 ∗
        ptsToUninit (sp + BitVec.ofNat 64 (0x2ed0 + 512 * i)) 512 ∗ R) post := by
  have hsp16b0_align : (sp + 0x16b0#64).toNat % 16 = 0 := by rw [BitVec.toNat_add_of_lt (by simp; omega)]; simp; omega
  have hsp16b0_bnd : (sp + 0x16b0#64).toNat + 528 ≤ 2 ^ 64 := by rw [BitVec.toNat_add_of_lt (by simp; omega)]; simp; omega
  have hin_bnd : (sp + BitVec.ofNat 64 (0xd90 + 320 * i)).toNat + 320 ≤ 2 ^ 64 := by
    rcases i with _ | _ | _ | _ <;> first | omega | (rw [BitVec.toNat_add_of_lt (by simp; omega)]; simp; omega)
  have hx21_align : (sp + BitVec.ofNat 64 (0x2ed0 + 512 * i)).toNat % 16 = 0 := by
    rcases i with _ | _ | _ | _ <;> first | omega | (rw [BitVec.toNat_add_of_lt (by simp; omega)]; simp; omega)
  have hx21_bnd : (sp + BitVec.ofNat 64 (0x2ed0 + 512 * i)).toNat + 512 ≤ 2 ^ 64 := by
    rcases i with _ | _ | _ | _ <;> first | omega | (rw [BitVec.toNat_add_of_lt (by simp; omega)]; simp; omega)
  refine reaches_with_subCtx (decapsCtx_neonCode pl0) ?_
  refine reaches_frame
    (step_zero_buf512 hsp_align (by omega) hsp hSimd
      fun rbZ zSp z8 z9 z10 z19 z20 z22 z23 z24 z25 z26 z27 z28 z29 zSimd => ?_)
    (by sep_frame; try exact Entails.rfl)
  have hz9 : rbZ.x9 = (sp + BitVec.ofNat 64 (0xd90 + 320 * i)) + 10#64 := by
    rw [z9, hx26, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  refine reaches_frame
    (step_deser10_loop hchunk hsp_align hsp16b0_align hin_bnd hsp16b0_bnd zSp hz9 z10 (z27.trans hx27) zSimd
      fun p0 rbD hp0_def hp0_sz dSp d8 d19 d20 _ d22 d23 d24 d25 d26 d27 d28 d29 _ dSimd => ?_)
    (by sep_frame; try exact Entails.rfl)
  refine reaches_frame
    (step_ct1_memcpy_mid hpl i hi hp0_sz hsp_align hsp_bnd dSp (d8.trans (z8.trans hx8))
      fun rbM mSp m19 m20 m21 m22 m23 m24 m25 m26 m27 m28 m29 md9 md10 md11 md12 => ?_)
    (Entails.trans (Carbon.sepConj_elim_right _ _) (by sep_frame; try exact Entails.rfl))
  refine reaches_with_subCtx (decapsCtx_neonCode pl0) ?_
  refine reaches_frame
    (step_ntt15 hp0_sz hsp_align hx21_align (by omega) hx21_bnd mSp m21 (m23.trans (d23.trans (z23.trans hx23)))
      fun s5 rb5 hs5_sz hs5_eq nSp n8 n9 n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 nv6 nv8 nv9 nv10 nv11 nv12 => ?_)
    (by sep_frame; try exact Entails.rfl)
  have hx23_16 : sp + BitVec.ofNat 64 (0x2ee0 + 512 * i) = (sp + BitVec.ofNat 64 (0x2ed0 + 512 * i)) + 16#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  refine reaches_frame
    (step_ntt67 hs5_sz hsp_align hx21_align (by omega) hpl.zetas_bound hx21_bnd nSp n8
      (n9.trans hx23_16) (n19.trans (m19.trans (d19.trans (z19.trans hx19)))) n21
      (n22.trans (m22.trans (d22.trans (z22.trans hx22)))) (n23.trans hx23_16) nv6 nv8
      fun s7 rb7 hs7_sz hs7_eq qSp q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 q29 _ qv9 qv10 qv11 qv12 => ?_)
    (by sep_frame; try exact Entails.rfl)
  have hx24_val : rb7.x24 = BitVec.ofNat 64 (i + 1) := by rw [q24, n24, m24, d24, z24, hx8, ← BitVec.ofNat_add]
  refine reaches_frame
    (step_ntt_barrett hs7_sz hsp_align hx21_align (by omega) hx21_bnd qSp
      (q20.trans (n20.trans (m20.trans (d20.trans (z20.trans hx20))))) q21
      (q23.trans hx23_16.symm) hx24_val (q26.trans (n26.trans (m26.trans (d26.trans (z26.trans hx26)))))
      fun uHat rbB huHat_eq bSp b8 b19 b20 b21 b22 b23 _ b25 b26 b27 b28 b29 bPs _ bv9 bv10 bv11 bv12 bv20 bv21 => ?_)
    (by sep_frame; try exact Entails.rfl)
  have huHat_ntt : uHat = neonPolyNtt16 p0 :=
    neonPolyNtt16_of_stages rfl rfl rfl rfl hs5_eq rfl hs7_eq huHat_eq
  obtain ⟨hp0_bnd, hp0_rep⟩ := decodeAndDecompress10_poly16_spec chunk
  have ⟨_, hu_bnd, hu_rep⟩ := neonPolyNtt16_spec (hp0_def ▸ hp0_bnd) (hp0_def ▸ hp0_rep) (decodeAndDecompress_size 10 chunk)
  rw [← huHat_ntt] at hu_bnd hu_rep
  have hb23 : rbB.x23 = sp + BitVec.ofNat 64 (0x2ee0 + 512 * (i + 1)) := by
    rw [b23, BitVec.add_assoc, show (0x200#64 : BitVec 64) = BitVec.ofNat 64 512 by rfl, ← BitVec.ofNat_add]
    congr 2
  have hb26 : rbB.x26 = sp + BitVec.ofNat 64 (0xd9a + 320 * (i + 1)) := by
    rw [b26, BitVec.add_assoc, show (0x140#64 : BitVec 64) = BitVec.ofNat 64 320 by rfl, ← BitVec.ofNat_add]
    congr 2
  have hbSimd : Deser10SimdInv rbB :=
    ⟨by rw [bv9, qv9, nv9, md9]; exact dSimd.1,
     by rw [bv10, qv10, nv10, md10]; exact dSimd.2.1,
     by rw [bv11, qv11, nv11, md11]; exact dSimd.2.2.1,
     by rw [bv12, qv12, nv12, md12]; exact dSimd.2.2.2.1,
     bv20,
     by rw [bv21]; rfl⟩
  rw [← ptsTo_poly16ToBytes_eq_pairs32 (sp + BitVec.ofNat 64 (0x2ed0 + 512 * i)) .full uHat]
  refine Reaches.mono_pre ?_
    (hNext uHat rbB hu_bnd hu_rep bSp b8 (b19.trans q19) b20 (b22.trans q22) hb23
      (b25.trans (q25.trans (n25.trans (m25.trans (d25.trans z25))))) hb26
      (b27.trans (q27.trans (n27.trans (m27.trans d27))))
      (b28.trans (q28.trans (n28.trans (m28.trans (d28.trans z28)))))
      (b29.trans (q29.trans (n29.trans (m29.trans (d29.trans z29))))) bPs hbSimd)
  refine Entails.trans (Carbon.sepConj_elim_right _ _) ?_; sep_perm

private theorem step_ct1_bne_back {onExit : ProcessOutcome → Prop}
    {pl0 : LinkPlacement} {rb : MachineRegs} (i : Nat) (hi : i = 1 ∨ i = 2)
    (hps : rb.pstate = subPState (BitVec.ofNat 64 i) 3#64)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x0520#64)
      (Decaps768LoadedCtx pl0 ∗ regsOwn rb ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x180c#64)
      (Decaps768LoadedCtx pl0 ∗ regsOwn rb ∗ R) post := by
  have hcond : ConditionHolds .NE rb.pstate = true := by
    rw [hps]; rcases hi with rfl | rfl <;> decide
  refine step_atom_pure_noReloc (decapsCtx_neonCode pl0) (off := 0x180c)
    (inst := .bCond .NE (-0x12ec#64)) (nextPc := (pl0.atomAddr decapsulateNeonAtom.id + 0x180c#64) + (-0x12ec#64)) (rb' := rb)
    (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide) (by decide) (by decide) ?_ ?_
  · change some (if ConditionHolds .NE rb.pstate then _ else _, rb) = _; rw [hcond]; rfl
  · rwa [show (pl0.atomAddr decapsulateNeonAtom.id + 0x180c#64) + (-0x12ec#64) =
        pl0.atomAddr decapsulateNeonAtom.id + 0x0520#64 by rw [BitVec.add_assoc]; rfl]

private theorem step_ct1_bne_exit {onExit : ProcessOutcome → Prop}
    {pl0 : LinkPlacement} {rb : MachineRegs}
    (hps : rb.pstate = subPState 3#64 3#64)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1810#64)
      (Decaps768LoadedCtx pl0 ∗ regsOwn rb ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x180c#64)
      (Decaps768LoadedCtx pl0 ∗ regsOwn rb ∗ R) post := by
  have hcond : ConditionHolds .NE rb.pstate = false := by rw [hps]; decide
  refine step_atom_pure_noReloc (decapsCtx_neonCode pl0) (off := 0x180c)
    (inst := .bCond .NE (-0x12ec#64)) (nextPc := (pl0.atomAddr decapsulateNeonAtom.id + 0x180c#64) + 4#64) (rb' := rb)
    (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide) (by decide) (by decide) ?_ ?_
  · change some (if ConditionHolds .NE rb.pstate then _ else _, rb) = _; rw [hcond]; rfl
  · rwa [show (pl0.atomAddr decapsulateNeonAtom.id + 0x180c#64) + 4#64 =
        pl0.atomAddr decapsulateNeonAtom.id + 0x1810#64 by rw [BitVec.add_assoc]; rfl]

/-! ## 4. `.rodata` Setup (`[0x040c .. 0x0520]`), 3-Iter Composition, & Final `memcpy` (`[0x040c .. 0x1828]`) -/

private def ct1SetupBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x040c 0x0114

private def ct1SetupRelocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x040c 0x0114

private def ct1SetupSubAtom : CodeAtom := subAtomRel 519 ct1SetupBytes ct1SetupRelocs

private theorem rodata8_facts {pl : LinkPlacement} (hpl : Decaps768Placement pl) (id : AtomId)
    (hmem : id ∈ decapsRodata8Ids := by decide) :
    (pl.atomAddr id).toNat % 8 = 0 ∧ (pl.atomAddr id).toNat + 8 ≤ 2 ^ 64 :=
  of_decide_eq_true (List.all_eq_true.mp hpl.rodata8_ok id hmem)

private theorem rodata16_facts {pl : LinkPlacement} (hpl : Decaps768Placement pl) (id : AtomId)
    (hmem : id ∈ decapsRodata16Ids := by decide) :
    (pl.atomAddr id).toNat % 16 = 0 ∧ (pl.atomAddr id).toNat + 16 ≤ 2 ^ 64 :=
  of_decide_eq_true (List.all_eq_true.mp hpl.rodata16_ok id hmem)

private theorem step_ct1_setup {onExit : ProcessOutcome → Prop}
    {pl0 : LinkPlacement} (hpl : Decaps768Placement pl0) {rb : MachineRegs} {sp : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hsp : rb.sp = sp) (hx19 : rb.x19 = sp + 0x2ed0#64)
    (hNext : ∀ (rb1 : MachineRegs),
      rb1.sp = sp → rb1.x8 = 0#64 → rb1.x19 = 0xf301#64 → rb1.x20 = 0x4ebf#64 →
      rb1.x22 = pl0.atomAddr zetasAtom.id → rb1.x23 = sp + 0x2ee0#64 → rb1.x25 = rb.x25 →
      rb1.x26 = sp + 0xd9a#64 → rb1.x27 = sp + 0x16b0#64 → rb1.x28 = rb.x28 → rb1.x29 = rb.x29 → Deser10SimdInv rb1 →
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x0520#64)
        (DecodeSubCtx pl0 ∗ regsOwn rb1 ∗ Ntt15ConstStack sp ∗
          ptsTo (sp + 0x240#64) .full libcrux_ml_kem_cst16_off3e0Atom.bytes ∗
          ptsTo (sp + 0x8f0#64) .full cst8_off18Atom.bytes ∗ ptsToUninit (sp + 0x8f8#64) 8 ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x040c#64)
      (DecodeSubCtx pl0 ∗ regsOwn rb ∗ ptsToUninit (sp + 0x240#64) 0x20 ∗ ptsToUninit (sp + 0x840#64) 0x110 ∗ R) post := by
  let plSub := shiftPlSub pl0 (subRelId 519) decapsulateNeonAtom.id 0x040c
  obtain ⟨h18_al, h18_bd⟩ : (plSub.atomAddr cst8_off18Atom.id).toNat % 8 = 0 ∧ (plSub.atomAddr cst8_off18Atom.id).toNat + 8 ≤ 2 ^ 64 := rodata8_facts hpl cst8_off18Atom.id
  obtain ⟨h20_al, h20_bd⟩ : (plSub.atomAddr cst8_off20Atom.id).toNat % 8 = 0 ∧ (plSub.atomAddr cst8_off20Atom.id).toNat + 8 ≤ 2 ^ 64 := rodata8_facts hpl cst8_off20Atom.id
  obtain ⟨h28_al, h28_bd⟩ : (plSub.atomAddr cst8_off28Atom.id).toNat % 8 = 0 ∧ (plSub.atomAddr cst8_off28Atom.id).toNat + 8 ≤ 2 ^ 64 := rodata8_facts hpl cst8_off28Atom.id
  obtain ⟨h30_al, h30_bd⟩ : (plSub.atomAddr cst8_off30Atom.id).toNat % 8 = 0 ∧ (plSub.atomAddr cst8_off30Atom.id).toNat + 8 ≤ 2 ^ 64 := rodata8_facts hpl cst8_off30Atom.id
  obtain ⟨h3d0_al, h3d0_bd⟩ : (plSub.atomAddr libcrux_ml_kem_cst16_off3d0Atom.id).toNat % 16 = 0 ∧ (plSub.atomAddr libcrux_ml_kem_cst16_off3d0Atom.id).toNat + 16 ≤ 2 ^ 64 := rodata16_facts hpl libcrux_ml_kem_cst16_off3d0Atom.id
  obtain ⟨h3e0_al, h3e0_bd⟩ : (plSub.atomAddr libcrux_ml_kem_cst16_off3e0Atom.id).toNat % 16 = 0 ∧ (plSub.atomAddr libcrux_ml_kem_cst16_off3e0Atom.id).toNat + 16 ≤ 2 ^ 64 := rodata16_facts hpl libcrux_ml_kem_cst16_off3e0Atom.id
  have hz_al : (plSub.atomAddr zetasAtom.id).toNat % 2 = 0 := hpl.zetas_align
  have hz_bd : (plSub.atomAddr zetasAtom.id).toNat + 256 ≤ 2 ^ 64 := hpl.zetas_bound
  have hSub : DecodeSubCtx pl0 ⊢ CodeAtomLoaded ct1SetupSubAtom plSub := by
    dsimp only [DecodeSubCtx]
    exact Entails.trans (Carbon.sepConj_elim_left _ _)
      (codeAtomLoaded_subslice (idx := 519) (start := 0x040c) (len := 0x0114)
        rfl rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega)
        (by decide) (by decide) (by decide) (by decide))
  have : Carbon.SepPersistent (DecodeSubCtx pl0) := by unfold DecodeSubCtx; infer_instance
  refine reaches_with_subCtx hSub ?_
  have hStartPc : pl0.atomAddr decapsulateNeonAtom.id + 0x040c#64 = plSub.atomAddr ct1SetupSubAtom.id := by
    simp [plSub, ct1SetupSubAtom, subAtomRel, shiftPlSub]
  have hCtxSub : DecodeSubCtx pl0 =
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        ptsTo (plSub.atomAddr libcrux_ml_kem_cst16_off3c0Atom.id) .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes ∗
        ptsTo (plSub.atomAddr libcrux_ml_kem_cst16_off3d0Atom.id) .discarded libcrux_ml_kem_cst16_off3d0Atom.bytes ∗
        ptsTo (plSub.atomAddr libcrux_ml_kem_cst16_off3e0Atom.id) .discarded libcrux_ml_kem_cst16_off3e0Atom.bytes ∗
        ptsTo (plSub.atomAddr cst8_off18Atom.id) .discarded cst8_off18Atom.bytes ∗
        ptsTo (plSub.atomAddr cst8_off20Atom.id) .discarded cst8_off20Atom.bytes ∗
        ptsTo (plSub.atomAddr cst8_off28Atom.id) .discarded cst8_off28Atom.bytes ∗
        ptsTo (plSub.atomAddr cst8_off30Atom.id) .discarded cst8_off30Atom.bytes ∗
        ptsTo (plSub.atomAddr zetasAtom.id) .discarded zetasAtom.bytes) := rfl
  rw [hStartPc, hCtxSub, show (0x20 : Nat) = 16 + 16 by rfl, Carbon.ptsToUninit_add (by omega),
      show (sp + 0x240#64) + 16#64 = sp + 0x250#64 by rw [BitVec.add_assoc]; rfl,
      show (0x110 : Nat) = 16 * 17 by rfl, ptsToUninit_eq_uninitSlots sp 0x840 16 17 (by omega)]
  dsimp only [uninitSlots]
  rw [show ptsToUninit (sp + 0x8f0#64) 16 = (ptsToUninit (sp + 0x8f0#64) 8 ∗ ptsToUninit (sp + 0x8f8#64) 8) by
    rw [show (16 : Nat) = 8 + 8 by rfl, Carbon.ptsToUninit_add (by omega), BitVec.add_assoc]; rfl]
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, rx19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pst, fpsr, sr⟩
  dsimp only at hsp hx19 hNext; subst hsp hx19
  ntt768_chunk_steps (chunk := 36, maxChunks := 3, latch := false) to 0x0114
  have hEndPc : plSub.atomAddr ct1SetupSubAtom.id + 0x0114#64 = pl0.atomAddr decapsulateNeonAtom.id + 0x0520#64 := by
    simp only [plSub, ct1SetupSubAtom, subAtomRel, shiftPlSub, beq_self_eq_true, ↓reduceIte]
    rw [BitVec.add_assoc]; rfl
  rw [hEndPc]
  have hx22_eq : plSub.atomAddr zetasAtom.id = pl0.atomAddr zetasAtom.id := rfl
  have hx23_eq : (rsp + 0x2ed0#64) + 0x10#64 = rsp + 0x2ee0#64 := by rw [BitVec.add_assoc]; rfl
  have hx26_eq : (rsp + 0xd90#64) + 0xa#64 = rsp + 0xd9a#64 := by rw [BitVec.add_assoc]; rfl
  have hx27_eq : (rsp + 0x1000#64) + 0x6b0#64 = rsp + 0x16b0#64 := by rw [BitVec.add_assoc]; rfl
  refine reaches_of_cur_regs ?_; intro rbCur
  refine Reaches.mono_pre ?_ (hNext rbCur rfl rfl rfl rfl hx22_eq hx23_eq rfl hx26_eq hx27_eq rfl rfl
    ⟨show ((word64OfBytesLE cst8_off20Atom.bytes 0).zeroExtend 128).truncate 64 = _ by decide,
     show ((word64OfBytesLE cst8_off28Atom.bytes 0).zeroExtend 128).truncate 64 = _ by decide,
     show ((word64OfBytesLE cst8_off30Atom.bytes 0).zeroExtend 128).truncate 64 = _ by decide,
     show (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup4hLow
       (BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 3329#64)))).truncate 64 = _ by decide,
     rfl,
     show ((word64OfBytesLE cst8_off18Atom.bytes 0).zeroExtend 128).truncate 64 = _ by decide⟩)
  refine Entails.trans (Carbon.sepConj_elim_right _ _) ?_
  dsimp only [DecodeSubCtx, plSub, shiftPlSub, Ntt15ConstStack, Ntt15HighSpills, ptsToU128, Carbon.ptsToU64]
  rw [show leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0) = libcrux_ml_kem_cst16_off3e0Atom.bytes by decide,
      show leBytes64 (word64OfBytesLE cst8_off18Atom.bytes 0) = cst8_off18Atom.bytes by decide]
  sep_perm

/-- Complete `[0x040c .. 0x1828]` contract for the 3-iteration `ct1` `deser10 + decomp10 + NTT` block. -/
theorem step_decode_ct1 {onExit : ProcessOutcome → Prop}
    {pl0 : LinkPlacement} (hpl : Decaps768Placement pl0) {rb : MachineRegs}
    {sp : BitVec 64} {ct1Bs : List (BitVec 8)} (hct1 : ct1Bs.length = 960)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hsp : rb.sp = sp) (hx19 : rb.x19 = sp + 0x2ed0#64)
    (hNext : ∀ (uHat0 uHat1 uHat2 : Poly16) (rb1 : MachineRegs),
      PolyBounded16 1664 uHat0 → PolyRepresents uHat0 (polyNtt (decodeAndDecompress 10 ((ct1Bs.drop 0).take 320))) →
      PolyBounded16 1664 uHat1 → PolyRepresents uHat1 (polyNtt (decodeAndDecompress 10 ((ct1Bs.drop 320).take 320))) →
      PolyBounded16 1664 uHat2 → PolyRepresents uHat2 (polyNtt (decodeAndDecompress 10 ((ct1Bs.drop 640).take 320))) →
      rb1.sp = sp → rb1.x22 = pl0.atomAddr zetasAtom.id → rb1.x25 = rb.x25 → rb1.x28 = rb.x28 → rb1.x29 = rb.x29 →
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1828#64)
        (Decaps768LoadedCtx pl0 ∗ regsOwn rb1 ∗ ptsTo (sp + 0x240#64) .full libcrux_ml_kem_cst16_off3e0Atom.bytes ∗
          ptsTo (sp + 0x250#64) .full libcrux_ml_kem_cst16_off3d0Atom.bytes ∗ ptsToUninit (sp + 0x840#64) 0x110 ∗
          ptsTo (sp + 0xd90#64) .full ct1Bs ∗
          ptsTo (sp + 0x16b0#64) .full (poly16ToBytes uHat0 ++ poly16ToBytes uHat1 ++ poly16ToBytes uHat2) ∗
          ptsToUninit (sp + 0x2ed0#64) 0x600 ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x040c#64)
      (Decaps768LoadedCtx pl0 ∗ regsOwn rb ∗ ptsToUninit (sp + 0x240#64) 0x20 ∗ ptsToUninit (sp + 0x840#64) 0x110 ∗
        ptsTo (sp + 0xd90#64) .full ct1Bs ∗ ptsToUninit (sp + 0x16b0#64) 0x600 ∗ ptsToUninit (sp + 0x2ed0#64) 0x600 ∗ R) post := by
  have hc0_len : ((ct1Bs.drop 0).take 320).length = 320 := by simp [hct1]
  have hc1_len : ((ct1Bs.drop 320).take 320).length = 320 := by simp [List.length_take, List.length_drop, hct1]
  have hc2_len : ((ct1Bs.drop 640).take 320).length = 320 := by simp [List.length_take, List.length_drop, hct1]
  have hct1_split : ct1Bs = (ct1Bs.drop 0).take 320 ++ ((ct1Bs.drop 320).take 320 ++ (ct1Bs.drop 640).take 320) := by
    have h1 := (List.take_append_drop 320 ct1Bs).symm; have h2 := (List.take_append_drop 320 (ct1Bs.drop 320)).symm
    rw [List.drop_drop] at h2
    have h3 : ct1Bs.drop 640 = (ct1Bs.drop 640).take 320 := by rw [List.take_of_length_le (by simp [List.length_drop, hct1])]
    simp only [List.drop_zero]; rw [← h3, ← h2, ← h1]
  have hpts_ct1 : ptsTo (sp + 0xd90#64) .full ct1Bs =
      (ptsTo (sp + 0xd90#64) .full ((ct1Bs.drop 0).take 320) ∗ ptsTo (sp + 0xed0#64) .full ((ct1Bs.drop 320).take 320) ∗
       ptsTo (sp + 0x1010#64) .full ((ct1Bs.drop 640).take 320)) := by
    (conv => lhs; rw [hct1_split])
    rw [Carbon.ptsTo_append (by rw [hc0_len, List.length_append, hc1_len, hc2_len]; omega),
        Carbon.ptsTo_append (by rw [hc1_len, hc2_len]; omega), hc0_len, hc1_len]
    simp only [BitVec.add_assoc]; rfl
  rw [hpts_ct1,
      show ptsToUninit (sp + 0x16b0#64) 0x600 = (ptsToUninit (sp + 0x16b0#64) 512 ∗ ptsToUninit (sp + 0x18b0#64) 1024) by
        rw [show (0x600 : Nat) = 512 + 1024 by rfl, Carbon.ptsToUninit_add (by omega), BitVec.add_assoc]; rfl,
      show ptsToUninit (sp + 0x2ed0#64) 0x600 =
        (ptsToUninit (sp + 0x2ed0#64) 512 ∗ ptsToUninit (sp + 0x30d0#64) 512 ∗ ptsToUninit (sp + 0x32d0#64) 512) by
        rw [show (0x600 : Nat) = 512 + (512 + 512) by rfl, Carbon.ptsToUninit_add (by omega),
            Carbon.ptsToUninit_add (by omega)]; simp only [BitVec.add_assoc]; rfl]
  refine reaches_with_subCtx (decapsCtx_decodeSubCtx pl0) ?_
  refine reaches_frame
    (step_ct1_setup hpl hsp_align hsp_bnd hsp hx19
      fun rb0 s0Sp s0x8 s0x19 s0x20 s0x22 s0x23 s0x25 s0x26 s0x27 s0x28 s0x29 s0Simd => ?_)
    (by sep_frame; try exact Entails.rfl)
  have hDropZetas : DecodeSubCtx pl0 ⊢ ptsTo (pl0.atomAddr zetasAtom.id) .discarded zetasAtom.bytes := by
    dsimp only [DecodeSubCtx]; repeat refine Entails.trans (Carbon.sepConj_elim_right _ _) ?_
    exact Entails.rfl
  refine reaches_frame
    (step_ct1_iter hpl 0 (by decide) hc0_len hsp_align (by omega) s0Sp s0x8 s0x19 s0x20 s0x22 s0x23 s0x26 s0x27 s0Simd
      fun uHat0 rb1 hu0B hu0R i1Sp i1x8 i1x19 i1x20 i1x22 i1x23 i1x25 i1x26 i1x27 i1x28 i1x29 i1Ps i1Simd => ?_)
    (Entails.trans (Carbon.sepConj_mono hDropZetas (Entails.refl _)) (by sep_frame; try exact Entails.rfl))
  refine reaches_frame (step_ct1_bne_back 1 (Or.inl rfl) i1Ps ?_) (by sep_frame; try exact Entails.rfl)
  refine reaches_frame
    (step_ct1_iter hpl 1 (by decide) hc1_len hsp_align (by omega) i1Sp i1x8 i1x19 i1x20 i1x22 i1x23 i1x26 i1x27 i1Simd
      fun uHat1 rb2 hu1B hu1R i2Sp i2x8 i2x19 i2x20 i2x22 i2x23 i2x25 i2x26 i2x27 i2x28 i2x29 i2Ps i2Simd => ?_)
    (by sep_frame; try exact Entails.rfl)
  refine reaches_frame (step_ct1_bne_back 2 (Or.inr rfl) i2Ps ?_) (by sep_frame; try exact Entails.rfl)
  refine reaches_frame
    (step_ct1_iter hpl 2 (by decide) hc2_len hsp_align (by omega) i2Sp i2x8 i2x19 i2x20 i2x22 i2x23 i2x26 i2x27 i2Simd
      fun uHat2 rb3 hu2B hu2R i3Sp _ _ _ i3x22 _ i3x25 _ _ i3x28 i3x29 i3Ps _ => ?_)
    (by sep_frame; try exact Entails.rfl)
  refine reaches_frame (step_ct1_bne_exit i3Ps ?_) (by sep_frame; try exact Entails.rfl)
  have hu0_len := poly16ToBytes_length uHat0; have hu1_len := poly16ToBytes_length uHat1; have hu2_len := poly16ToBytes_length uHat2
  have h16b0_merge : (ptsToUninit (sp + 0x16b0#64) 512 ∗ ptsToUninit (sp + 0x18b0#64) 1024) = ptsToUninit (sp + 0x16b0#64) 1536 := by
    rw [show (1536 : Nat) = 512 + 1024 by rfl, Carbon.ptsToUninit_add (by omega), BitVec.add_assoc]; rfl
  have h2ed0_merge : (ptsTo (sp + 0x2ed0#64) .full (poly16ToBytes uHat0) ∗
        ptsTo (sp + 0x30d0#64) .full (poly16ToBytes uHat1) ∗ ptsTo (sp + 0x32d0#64) .full (poly16ToBytes uHat2)) =
      ptsTo (sp + 0x2ed0#64) .full (poly16ToBytes uHat0 ++ poly16ToBytes uHat1 ++ poly16ToBytes uHat2) := by
    rw [List.append_assoc, Carbon.ptsTo_append (by rw [hu0_len, List.length_append, hu1_len, hu2_len]; omega),
        Carbon.ptsTo_append (by rw [hu1_len, hu2_len]; omega), hu0_len, hu1_len]
    simp only [BitVec.add_assoc]; rfl
  let plSubF := shiftPlSub pl0 (subRelId 518) decapsulateNeonAtom.id 0x1810
  have hSubF : Decaps768LoadedCtx pl0 ⊢ CodeAtomLoaded ct1FinishPrepSubAtom plSubF :=
    Entails.trans (decapsCtx_neonCode pl0)
      (codeAtomLoaded_subslice (idx := 518) (start := 0x1810) (len := 0x0018)
        rfl rfl (by decide) (by decide) (by decide)
        (by rw [decapsulateNeonAtom_len]; omega) (by decide) (by decide) (by decide) (by decide))
  refine reaches_with_subCtx hSubF ?_
  have hStartF : pl0.atomAddr decapsulateNeonAtom.id + 0x1810#64 = plSubF.atomAddr ct1FinishPrepSubAtom.id := by
    simp [plSubF, ct1FinishPrepSubAtom, subAtomRel, shiftPlSub]
  rw [hStartF]
  rcases rb3 with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, rx22, x23, x24, rx25, x26, x27, rx28, rx29, x30, rsp, pst, fpsr, sr⟩
  dsimp only [MachineRegs.sp, MachineRegs.x22, MachineRegs.x25, MachineRegs.x28, MachineRegs.x29]
    at i3Sp i3x22 i3x25 i3x28 i3x29
  subst i3Sp
  sym_chunk_steps (chunk := 8, maxChunks := 2, latch := false) to 0x0014
  set uAll := poly16ToBytes uHat0 ++ poly16ToBytes uHat1 ++ poly16ToBytes uHat2
  have huAll_len : uAll.length = 1536 := by simp [uAll, hu0_len, hu1_len, hu2_len]
  have h16b0_bnd : (rsp + 0x16b0#64).toNat + 1536 ≤ 2 ^ 64 := by rw [BitVec.toNat_add_of_lt (by simp; omega)]; simp; omega
  have h2ed0_bnd : (rsp + 0x2ed0#64).toNat + 1536 ≤ 2 ^ 64 := by rw [BitVec.toNat_add_of_lt (by simp; omega)]; simp; omega
  refine reaches_of_cur_regs ?_; intro rbCur
  refine Reaches.mono_pre
    (P' := (CodeAtomLoaded ct1FinishPrepSubAtom plSubF ∗ Decaps768LoadedCtx pl0) ∗
      regsOwn rbCur ∗ StackBelow rbCur.sp 0 ∗ (memcpyUninitSpec .full uAll).pre rbCur ∗
      (Ntt15ConstStack rsp ∗ ptsTo (rsp + 0x240#64) .full libcrux_ml_kem_cst16_off3e0Atom.bytes ∗
        ptsTo (rsp + 0x8f0#64) .full cst8_off18Atom.bytes ∗ ptsToUninit (rsp + 0x8f8#64) 8 ∗
        ptsTo (rsp + 0xd90#64) .full ct1Bs ∗ R))
    ?_ ?_
  · dsimp only [memcpyUninitSpec, rbCur, Nat.reduceMul, Nat.reduceAdd]
    rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 1536#64)).toNat = 1536 by decide,
        Carbon.stackBelow_zero, hpts_ct1, ← h16b0_merge, ← h2ed0_merge]
    simp only [huAll_len, h16b0_bnd, h2ed0_bnd, and_self, Carbon.pure_true, Carbon.emp_sepConj]
    sep_cancel
  refine step_atom_call26_frameX30 (atom := ct1FinishPrepSubAtom) (pl := plSubF) (off := 0x0014)
    (r := { offset := 0x0014, kind := .call26, target := .sym "memcpy" false, addend := 0 })
    (cap := 0) (memcpyUninitSpec_frameX30 .full uAll)
    (Carbon.sepConj_elim_left _ _) (by decide) (by decide) (by decide) rfl (by decide) (by decide) hsp_align (Nat.le_refl 0)
    (by
      have hven : plSubF.veneerAt ct1FinishPrepSubAtom.id 0x0014 = none := hpl.veneer_neon 0x1824
      rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven]
      exact Carbon.AbiCallOk.mono_ctx (Carbon.sepConj_elim_right _ _) (decapsCtx_memcpy_uninit_ok hpl .full _)) fun rbF hcsF => ?_
  dsimp only [memcpyUninitSpec, rbCur]
  have hEndF : (plSubF.atomAddr ct1FinishPrepSubAtom.id + 0x0014#64) + 4#64 = pl0.atomAddr decapsulateNeonAtom.id + 0x1828#64 := by
    simp only [plSubF, ct1FinishPrepSubAtom, subAtomRel, shiftPlSub, beq_self_eq_true, ↓reduceIte]
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [Carbon.stackBelow_zero, hEndF]
  refine reaches_forget_ptsTo (addr := rsp + 0x2ed0#64) (bs := uAll) (by sep_frame; exact Entails.rfl) ?_
  rw [huAll_len]; dsimp only [Ntt15ConstStack, Ntt15HighSpills]; rw [← cst16_off3d0_eq_leBytes128]
  refine reaches_forget_ptsTo (addr := rsp + 0x8f0#64) (bs := cst8_off18Atom.bytes) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (addr := rsp + 0x840#64) (bs := leBytes128 _) (by sep_frame; exact Entails.rfl) ?_; rw [Carbon.length_leBytes128]
  refine reaches_forget_ptsTo (addr := rsp + 0x850#64) (bs := leBytes128 _) (by sep_frame; exact Entails.rfl) ?_; rw [Carbon.length_leBytes128]
  refine reaches_forget_ptsTo (addr := rsp + 0x860#64) (bs := leBytes128 _) (by sep_frame; exact Entails.rfl) ?_; rw [Carbon.length_leBytes128]
  refine reaches_forget_ptsTo (addr := rsp + 0x870#64) (bs := leBytes128 _) (by sep_frame; exact Entails.rfl) ?_; rw [Carbon.length_leBytes128]
  refine reaches_forget_ptsTo (addr := rsp + 0x880#64) (bs := leBytes128 _) (by sep_frame; exact Entails.rfl) ?_; rw [Carbon.length_leBytes128]
  refine reaches_forget_ptsTo (addr := rsp + 0x890#64) (bs := leBytes128 _) (by sep_frame; exact Entails.rfl) ?_; rw [Carbon.length_leBytes128]
  refine reaches_forget_ptsTo (addr := rsp + 0x8a0#64) (bs := leBytes128 _) (by sep_frame; exact Entails.rfl) ?_; rw [Carbon.length_leBytes128]
  refine reaches_forget_ptsTo (addr := rsp + 0x8b0#64) (bs := leBytes128 _) (by sep_frame; exact Entails.rfl) ?_; rw [Carbon.length_leBytes128]
  refine reaches_forget_ptsTo (addr := rsp + 0x8c0#64) (bs := leBytes128 _) (by sep_frame; exact Entails.rfl) ?_; rw [Carbon.length_leBytes128]
  refine reaches_forget_ptsTo (addr := rsp + 0x8d0#64) (bs := leBytes128 _) (by sep_frame; exact Entails.rfl) ?_; rw [Carbon.length_leBytes128]
  refine reaches_forget_ptsTo (addr := rsp + 0x8e0#64) (bs := leBytes128 _) (by sep_frame; exact Entails.rfl) ?_; rw [Carbon.length_leBytes128]
  refine reaches_forget_ptsTo (addr := rsp + 0x900#64) (bs := leBytes128 _) (by sep_frame; exact Entails.rfl) ?_; rw [Carbon.length_leBytes128]
  refine reaches_forget_ptsTo (addr := rsp + 0x910#64) (bs := leBytes128 _) (by sep_frame; exact Entails.rfl) ?_; rw [Carbon.length_leBytes128]
  refine reaches_forget_ptsTo (addr := rsp + 0x920#64) (bs := leBytes128 _) (by sep_frame; exact Entails.rfl) ?_; rw [Carbon.length_leBytes128]
  rw [show cst8_off18Atom.bytes.length = 8 by decide]
  have h840_rejoin : ptsToUninit (rsp + 0x840#64) 0x110 =
      (ptsToUninit (rsp + 0x840#64) 16 ∗ ptsToUninit (rsp + 0x850#64) 16 ∗ ptsToUninit (rsp + 0x860#64) 16 ∗
       ptsToUninit (rsp + 0x870#64) 16 ∗ ptsToUninit (rsp + 0x880#64) 16 ∗ ptsToUninit (rsp + 0x890#64) 16 ∗
       ptsToUninit (rsp + 0x8a0#64) 16 ∗ ptsToUninit (rsp + 0x8b0#64) 16 ∗ ptsToUninit (rsp + 0x8c0#64) 16 ∗
       ptsToUninit (rsp + 0x8d0#64) 16 ∗ ptsToUninit (rsp + 0x8e0#64) 16 ∗ ptsToUninit (rsp + 0x8f0#64) 8 ∗
       ptsToUninit (rsp + 0x8f8#64) 8 ∗ ptsToUninit (rsp + 0x900#64) 16 ∗ ptsToUninit (rsp + 0x910#64) 16 ∗
       ptsToUninit (rsp + 0x920#64) 16 ∗ ptsToUninit (rsp + 0x930#64) 16 ∗ ptsToUninit (rsp + 0x940#64) 16) := by
    rw [show (0x110 : Nat) = 16 * 17 by rfl, ptsToUninit_eq_uninitSlots rsp 0x840 16 17 (by omega)]; dsimp only [uninitSlots]
    rw [show ptsToUninit (rsp + 0x8f0#64) 16 = (ptsToUninit (rsp + 0x8f0#64) 8 ∗ ptsToUninit (rsp + 0x8f8#64) 8) by
      rw [show (16 : Nat) = 8 + 8 by rfl, Carbon.ptsToUninit_add (by omega), BitVec.add_assoc]; rfl]
    simp only [Carbon.sepConj_assoc, Carbon.sepConj_emp]
  refine Reaches.mono_pre ?_ (hNext uHat0 uHat1 uHat2 rbF hu0B hu0R hu1B hu1R hu2B hu2R hcsF.sp_eq (hcsF.x22_eq.trans i3x22)
    (hcsF.x25_eq.trans (i3x25.trans (i2x25.trans (i1x25.trans s0x25))))
    (hcsF.x28_eq.trans (i3x28.trans (i2x28.trans (i1x28.trans s0x28))))
    (hcsF.x29_eq.trans (i3x29.trans (i2x29.trans (i1x29.trans s0x29)))))
  rw [h840_rejoin]
  sep_cancel

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeNtt
