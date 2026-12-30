/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.Curve25519
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import ProofLib.Arm64.V5
import GeneratedLean.VDec.C25519V5EdVartimeDoubleMulDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromBase
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulNafBase
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards
import LibsignalBinary.Proofs.Common.FastSep

/-!
# Verification of `EdwardsPoint::vartime_double_scalar_mul_basepoint` (`EdwardsMulVartime`)

Proves `edwards_vartime_double_scalar_mul_atom_ok` (`0-sorry`) via ProofLib V5
(`MidProg` `wpProgCall` on `GeneratedLean.VDec.C25519V5EdVartimeDoubleMulDecomp`)
in `LibsignalBinary`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulVartime

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiCallOk AbiSpec Entails ptsTo ptsToUninit ptsToU64 ptsToU128
  sepConj_assoc sepConj_mono_left sepExists)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open ProofLib.V4 (Val CallConv SymId AllocaId V4CallSpec V4Fn)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx Arm64AtomHints arm64V4Arch FrameChunksAbLayout AtomLiveVeneersLoaded
  isLiveAtomOffset atomLiveVeneersLoaded_of_relocs arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
  callConvToCallSig? checkArm64AtomNoTpidrFast checkArm64Atom_of_noTpidrFast)
open ProofLib.Core.V5 (MidProg MidBlockCtx midAllocaRes wpProgCall_enter wpBlockTerm_loop_gen)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_seam_fnSpecAt mkV4SretSpec wpProgOps_call_ext_sret_bupd)
open VerifiedLibraries.Common (EdPoint edZero edBasepoint edOnCurve edAdd edSub edSmul leBytesToNat fpMul)
open LibsignalBinary.Generated.Crypto (
  rNvMsw_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint35vartime_double_scalar_mul_basepointAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom
  lanon_77ec82538d828664b8f09b792e1c0ea0_38Atom)
open GeneratedLean.VDec.C25519V5EdVartimeDoubleMulDecomp (
  edwardsVartimeDoubleMul_cc edwardsVartimeDoubleMul_ccTable edwardsVartimeDoubleMul_hints edwardsVartimeDoubleMul_l1)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 Fe51Tight Fe51Wide fe51Bytes length_fe51Bytes fe51ToFp fe51Zero fe51One fe51MulSym fe51Pow2kSym)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes Ed51Valid length_ed51Bytes Proj51Point proj51Bytes Proj51Valid length_proj51Bytes
  Completed51Point completed51Bytes Completed51Valid ProjNiels51 projNiels51Bytes ProjNiels51Valid length_projNiels51Bytes
  AffineNiels51 affineNiels51Bytes AffineNiels51Valid length_affineNiels51Bytes)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  iterFpSq fe51MulSpec fe51Pow2kSpec projDoubleSpec edAddProjNielsSpec edSubProjNielsSpec
  edAddAffineNielsSpec edSubAffineNielsSpec nafLookup5FromSpec edwardsVartimeDoubleScalarMulSpec
  ProjNielsNafTable8 AffineNielsNafTable64 projNielsTableBytes affineNielsTableBytes
  fe51ProjNielsZero fe51AffineNielsZero projDoubleSym edAddProjNielsSym edSubProjNielsSym
  edAddAffineNielsSym edSubAffineNielsSym nafLookup5FromSym)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromBase (
  ed51Valid_onCurve completed51Valid_wide ptsTo_2u64_le128)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulNafBase (
  ValidNafDigit getD_replicate_zero nafEval_set_of_getD_zero nafEval_drop_step naf_set_props
  naf_odd_exit_eval naf_byte_eq_zero_of_zext32 ptsTo_scalar32_u128_pair addr_off_word_pos
  extract_single_word_bits extract_seam_word_bits mask5_eq_window uxtb8_eq_window
  even_naf_div_step odd_naf_div_step naf5Digit naf5Carry naf8Digit naf8Carry naf5_odd_props naf8_odd_props
  length_projNielsNaf8 length_affineNielsNaf64 straus_double_eq straus_a_step straus_b_step
  ptsTo_zero256_16le128 roData_fe51One_ent roData_oddTab_ent)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  edZSmul nafEval nafEval_replicate_zero nafEval_drop_all_zero edZSmul_eq_edSmul fe51ProjZero fe51ProjZero_valid
  ptsTo_ed51_fields ptsTo_completed51_fields ptsTo_proj51_fields fe51Bytes_ptsTo16_eq proj51Bytes_ptsTo16_eq
  ptsTo_flatMap_split_at bupd_uninit slot_bnd_of_le completed51_as_proj51_valid completed51_as_ed51_valid proj51_as_ed51_valid)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (edOnCurve_edZero edOnCurve_edBasepoint edAdd_edZero)
open scoped LibsignalBinary.Proofs.Common.FastSep

/-- Call-site byte offsets in `EdwardsPoint::vartime_double_scalar_mul_basepoint` (29 calls). -/
@[expose] public def vartimeCallOffsets : List Nat :=
  [0x1b8, 0x218, 0x248, 0x258, 0x268, 0x278, 0x294, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x318,
   0x348, 0x358, 0x368, 0x378, 0x390, 0x3a4, 0x3b4, 0x3c4, 0x3d4, 0x3f4,
   0x404, 0x414, 0x424, 0x47c, 0x48c, 0x49c, 0x4ac]

attribute [local irreducible]
  Ed51Valid Proj51Valid Completed51Valid ProjNiels51Valid AffineNiels51Valid
  ProjNielsNafTable8 AffineNielsNafTable64 edSmul edZSmul edOnCurve

private abbrev vtAtom := rNvMsw_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint35vartime_double_scalar_mul_basepointAtom
private abbrev vtSym : SymId := 12

private def vtSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr nafLookup5FromSym | 1 => pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id
  | 2 => pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.id | 3 => pl.symAddr projDoubleSym
  | 4 => pl.symAddr fe51MulSym | 5 => pl.symAddr edAddProjNielsSym | 6 => pl.symAddr edSubProjNielsSym
  | 7 => pl.symAddr edAddAffineNielsSym | 8 => pl.symAddr edSubAffineNielsSym | 9 => pl.symAddr fe51Pow2kSym
  | 10 => pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_38Atom.id
  | 11 => pl.symAddr "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check"
  | 12 => pl.atomAddr vtAtom.id | _ => 0#64

private def vtSret1V4Spec (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4SretSpec 1 1 (fun d xs => match xs with | [a0] => abi.pre { x8 := d, x0 := a0 } | _ => ⌜False⌝)
    (fun d xs => match xs with | [a0] => abi.post { x8 := d, x0 := a0 } {} | _ => ⌜False⌝)

private def vtSret2V4Spec (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4SretSpec 2 2 (fun d xs => match xs with | [a0, a1] => abi.pre { x8 := d, x0 := a0, x1 := a1 } | _ => ⌜False⌝)
    (fun d xs => match xs with | [a0, a1] => abi.post { x8 := d, x0 := a0, x1 := a1 } {} | _ => ⌜False⌝)

private def vtExt (pl : LinkPlacement) : Arm64EnvCtx :=
  { symAddr := vtSymAddr pl, callsInd := fun _ _ _ => False, callConvs := edwardsVartimeDoubleMul_ccTable
    calls := fun sym cc sp => match sym, cc with
      | 0, 1 => ∃ dst src dIn p Q, sp = vtSret1V4Spec (nafLookup5FromSpec dst src dIn p Q)
      | 3, 1 => ∃ dst src dIn p Q, sp = vtSret1V4Spec (projDoubleSpec dst src dIn p Q)
      | 4, 2 => ∃ dst pA pB dA dB a b, sp = vtSret2V4Spec (fe51MulSpec dst pA pB dA dB a b)
      | 5, 2 => ∃ dst sPtr oPtr dS dO p n Q R, sp = vtSret2V4Spec (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R)
      | 6, 2 => ∃ dst sPtr oPtr dS dO p n Q R, sp = vtSret2V4Spec (edSubProjNielsSpec dst sPtr oPtr dS dO p n Q R)
      | 7, 2 => ∃ dst sPtr oPtr dS dO p n Q R, sp = vtSret2V4Spec (edAddAffineNielsSpec dst sPtr oPtr dS dO p n Q R)
      | 8, 2 => ∃ dst sPtr oPtr dS dO p n Q R, sp = vtSret2V4Spec (edSubAffineNielsSpec dst sPtr oPtr dS dO p n Q R)
      | 9, 2 => ∃ dst src dIn fe k, sp = vtSret2V4Spec (fe51Pow2kSpec dst src dIn fe k)
      | _, _ => False }

private def vtPatchHintBlocks : Nat → List ProofLib.Arm64.V4.Arm64AtomBlockHint → List ProofLib.Arm64.V4.Arm64AtomBlockHint
  | _, [] => []
  | i, b :: rest => (if i == 37 then { b with insnsLen := 0, dead := true } else b) :: vtPatchHintBlocks (i + 1) rest

private def vtPatchFnBlocks : Nat → List ProofLib.V4.V4Block → List ProofLib.V4.V4Block
  | _, [] => []
  | i, b :: rest => (if i == 37 then { b with ops := [], term := .unreachable } else b) :: vtPatchFnBlocks (i + 1) rest

private def vtHints : Arm64AtomHints :=
  { edwardsVartimeDoubleMul_hints with
    blocks := vtPatchHintBlocks 0 edwardsVartimeDoubleMul_hints.blocks }

private def vtL1 : V4Fn :=
  { edwardsVartimeDoubleMul_l1 with
    blocks := vtPatchFnBlocks 0 edwardsVartimeDoubleMul_l1.blocks }

private def vtProg : MidProg := MidProg.add MidProg.empty vtSym { fn := vtL1, cc := 0, abPred := FrameChunksAbLayout vtHints.frameSize vtHints.chunks }
private def vtStackOf : SymId → Nat := fun s => if s = vtSym then vtHints.frameSize + 2640 else 2640

private theorem vt_atom_noTpidr_fast_ok :
    checkArm64AtomNoTpidrFast vtAtom edwardsVartimeDoubleMul_ccTable vtHints vtL1 = true := by decide +kernel
private theorem vt_atom_ok : ProofLib.Arm64.V4.checkArm64Atom vtAtom edwardsVartimeDoubleMul_ccTable vtHints vtL1 = true :=
  checkArm64Atom_of_noTpidrFast vtAtom edwardsVartimeDoubleMul_ccTable vtHints vtL1 vt_atom_noTpidr_fast_ok
private theorem vt_live_relocs_check :
    ∀ r ∈ vtAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → isLiveAtomOffset vtHints r.offset → r.offset ∈ vartimeCallOffsets := by
  unfold isLiveAtomOffset; decide +kernel

private theorem vt_fnSpecAt_sret1 {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {sig : AtomSep.ABI.V2.CallSig} {abi : AbiSpec}
    (hCc : edwardsVartimeDoubleMul_ccTable.lookup 1 = some cc) (hSig : callConvToCallSig? cc 2640 .sysv = some sig)
    (hStack : abi.stackNeed ≤ 2640) (hOk : AbiCallOk onExit entry ctx abi .sysv)
    (hPre : ∀ rb : AtomSep.MachineRegs, abi.pre { x8 := rb.x8, x0 := rb.x0 } ⊢ abi.pre rb := by exact fun _ => Entails.rfl)
    (hPost : ∀ rb rb' : AtomSep.MachineRegs, abi.post rb rb' ⊢ abi.post { x8 := rb.x8, x0 := rb.x0 } {} := by exact fun _ _ => Entails.rfl) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit entry (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig (vtSret1V4Spec abi)) := by
  have hccEq : cc = ProofLib.Arm64.V4.aapcs64Sret 1 := Option.some.inj hCc.symm; subst hccEq
  exact abiCallOk_seam_fnSpecAt hSig hStack hPre hPost hOk

private theorem vt_fnSpecAt_sret2 {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {sig : AtomSep.ABI.V2.CallSig} {abi : AbiSpec}
    (hCc : edwardsVartimeDoubleMul_ccTable.lookup 2 = some cc) (hSig : callConvToCallSig? cc 2640 .sysv = some sig)
    (hStack : abi.stackNeed ≤ 2640) (hOk : AbiCallOk onExit entry ctx abi .sysv)
    (hPre : ∀ rb : AtomSep.MachineRegs, abi.pre { x8 := rb.x8, x0 := rb.x0, x1 := rb.x1 } ⊢ abi.pre rb := by exact fun _ => Entails.rfl)
    (hPost : ∀ rb rb' : AtomSep.MachineRegs, abi.post rb rb' ⊢ abi.post { x8 := rb.x8, x0 := rb.x0, x1 := rb.x1 } {} := by exact fun _ _ => Entails.rfl) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit entry (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig (vtSret2V4Spec abi)) := by
  have hccEq : cc = ProofLib.Arm64.V4.aapcs64Sret 2 := Option.some.inj hCc.symm; subst hccEq
  exact abiCallOk_seam_fnSpecAt hSig hStack hPre hPost hOk

private theorem vt_ext_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hnaf5_from : ∀ dst src dIn p Q, AbiCallOk onExit (pl.symAddr nafLookup5FromSym) ctx (nafLookup5FromSpec dst src dIn p Q))
    (hdouble : ∀ dst src dIn p Q, AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec dst src dIn p Q))
    (hmul : ∀ dst pA pB dA dB a b, AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hpow2k : ∀ dst src dIn fe k, AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dIn fe k))
    (hadd_proj : ∀ dst sPtr oPtr dS dO p n Q R, AbiCallOk onExit (pl.symAddr edAddProjNielsSym) ctx (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hsub_proj : ∀ dst sPtr oPtr dS dO p n Q R, AbiCallOk onExit (pl.symAddr edSubProjNielsSym) ctx (edSubProjNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hadd_aff : ∀ dst sPtr oPtr dS dO p n Q R, AbiCallOk onExit (pl.symAddr edAddAffineNielsSym) ctx (edAddAffineNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hsub_aff : ∀ dst sPtr oPtr dS dO p n Q R, AbiCallOk onExit (pl.symAddr edSubAffineNielsSym) ctx (edSubAffineNielsSpec dst sPtr oPtr dS dO p n Q R)) :
    Arm64ExtSound onExit ctx (vtExt pl) vtStackOf .sysv := by
  intro sym ccId cc sig sp hCall hCc hSig
  match sym, ccId with
  | 0, 1 => rcases hCall with ⟨_, _, _, _, _, rfl⟩; exact vt_fnSpecAt_sret1 hCc hSig (by dsimp [nafLookup5FromSpec]; decide) (hnaf5_from _ _ _ _ _)
  | 3, 1 => rcases hCall with ⟨_, _, _, _, _, rfl⟩; exact vt_fnSpecAt_sret1 hCc hSig (by dsimp [projDoubleSpec]; decide) (hdouble _ _ _ _ _)
  | 4, 2 => rcases hCall with ⟨_, _, _, _, _, _, _, rfl⟩; exact vt_fnSpecAt_sret2 hCc hSig (by dsimp [fe51MulSpec]; decide) (hmul _ _ _ _ _ _ _)
  | 5, 2 => rcases hCall with ⟨_, _, _, _, _, _, _, _, _, rfl⟩; exact vt_fnSpecAt_sret2 hCc hSig (by dsimp [edAddProjNielsSpec]; decide) (hadd_proj _ _ _ _ _ _ _ _ _)
  | 6, 2 => rcases hCall with ⟨_, _, _, _, _, _, _, _, _, rfl⟩; exact vt_fnSpecAt_sret2 hCc hSig (by dsimp [edSubProjNielsSpec]; decide) (hsub_proj _ _ _ _ _ _ _ _ _)
  | 7, 2 => rcases hCall with ⟨_, _, _, _, _, _, _, _, _, rfl⟩; exact vt_fnSpecAt_sret2 hCc hSig (by dsimp [edAddAffineNielsSpec]; decide) (hadd_aff _ _ _ _ _ _ _ _ _)
  | 8, 2 => rcases hCall with ⟨_, _, _, _, _, _, _, _, _, rfl⟩; exact vt_fnSpecAt_sret2 hCc hSig (by dsimp [edSubAffineNielsSpec]; decide) (hsub_aff _ _ _ _ _ _ _ _ _)
  | 9, 2 => rcases hCall with ⟨_, _, _, _, _, rfl⟩; exact vt_fnSpecAt_sret2 hCc hSig (by dsimp [fe51Pow2kSpec]; decide) (hpow2k _ _ _ _ _)
  | 0, 0 | 0, _ + 2 | 1, _ | 2, _ | 3, 0 | 3, _ + 2 | 4, 0 | 4, 1 | 4, _ + 3 | 5, 0 | 5, 1 | 5, _ + 3
  | 6, 0 | 6, 1 | 6, _ + 3 | 7, 0 | 7, 1 | 7, _ + 3 | 8, 0 | 8, 1 | 8, _ + 3 | 9, 0 | 9, 1 | 9, _ + 3 | _ + 10, _ => exact False.elim hCall

private theorem vt_prog_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded vtAtom pl) (hven : ∀ off ∈ vartimeCallOffsets, pl.veneerAt vtAtom.id off = none)
    (hExt : Arm64ExtSound onExit ctx (vtExt pl) vtStackOf .sysv) :
    Arm64ProgLinked onExit ctx vtProg (vtExt pl) vtStackOf .sysv := by
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (cc := edwardsVartimeDoubleMul_cc) rfl fun envCtx hSymAddr _ _ hCallsEnv => ?_
  have hVenLive : ctx ⊢ AtomLiveVeneersLoaded vtAtom vtHints pl :=
    Entails.trans (by sep_cancel) (atomLiveVeneersLoaded_of_relocs fun r hr hk hlive => hven r.offset (vt_live_relocs_check r hr hk hlive))
  exact arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
    onExit vtAtom pl ctx edwardsVartimeDoubleMul_ccTable edwardsVartimeDoubleMul_cc vtHints vtL1 envCtx 2640 (fun _ => 2640)
    rfl (fun _ h => h) (by decide +kernel) hcode hVenLive vt_atom_ok (fun _ _ => Nat.le_refl 2640)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      change desc ∈ edwardsVartimeDoubleMul_hints.callees at hmem
      dsimp only [edwardsVartimeDoubleMul_hints] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hsym_ne : desc.sym ≠ vtSym := by rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hres : pl.resolveTarget desc.target desc.addend = (vtExt pl).symAddr desc.sym := by
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, vtExt, vtSymAddr, nafLookup5FromSym,
            projDoubleSym, fe51MulSym, fe51Pow2kSym, edAddProjNielsSym, edSubProjNielsSym, edAddAffineNielsSym, edSubAffineNielsSym]
      refine ⟨by rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl, ?_⟩
      rw [hres]; exact hCallsEnv desc.sym desc.ccId calleeCc sig spec hcc
        (by rw [show vtStackOf desc.sym = 2640 by simp [vtStackOf, hsym_ne],
              ← (show desc.flavor = .sysv by rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)]; exact hsig) hcall)
    (hSyms := fun desc hmem => by
      rw [hSymAddr]; change desc ∈ edwardsVartimeDoubleMul_hints.syms at hmem
      dsimp only [edwardsVartimeDoubleMul_hints] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl <;> (simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, vtExt, vtSymAddr, BitVec.reduceOfInt, BitVec.add_zero]; rfl))

private structure VtIn where
  outPtr : BitVec 64
  aPtr : BitVec 64
  ptPtr : BitVec 64
  bPtr : BitVec 64
  dqA : Dfrac
  dqPt : Dfrac
  dqB : Dfrac
  aBytes : List (BitVec 8)
  pt : Ed51Point
  P : EdPoint
  bBytes : List (BitVec 8)

private def vtEntryV4Spec (v : VtIn) : V4CallSpec SepProp :=
  let abi := edwardsVartimeDoubleScalarMulSpec v.outPtr v.aPtr v.ptPtr v.bPtr v.dqA v.dqPt v.dqB v.aBytes v.pt v.P v.bBytes
  { cc := 0
    pre := fun | [.int .w64 x8, .int .w64 x0, .int .w64 x1, .int .w64 x2] => abi.pre { x8 := x8, x0 := x0, x1 := x1, x2 := x2 } | _ => ⌜False⌝
    post := fun | [.int .w64 x8, .int .w64 x0, .int .w64 x1, .int .w64 x2], [] => abi.post { x8 := x8, x0 := x0, x1 := x1, x2 := x2 } {} | _, _ => ⌜False⌝ }

/-! ## 1. V5 Block Context, Stack Layout, & External Callee Helpers -/

private abbrev vtPost (ab : AllocaId → BitVec 64) (v : VtIn) : List Val → SepProp :=
  fun rets => |==> (midAllocaRes arm64V4Arch.logic vtL1.allocas ab ∗
    (vtEntryV4Spec v).post [.int .w64 v.outPtr, .int .w64 v.aPtr, .int .w64 v.ptPtr, .int .w64 v.bPtr] rets)

private abbrev vtCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (v : VtIn) : MidBlockCtx arm64V4Arch .erased :=
  { prog := vtProg, ext := vtExt pl, cfg := { tlsBase := 0#64 }, fn := vtL1, ab := ab, onExit := fun o _ => onExit o, post := vtPost ab v, tailPost := vtPost ab v }

private abbrev vtWords5 (ab : AllocaId → BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsToU64 (ab 0 + 528#64) .full (Arm64.word64OfBytesLE bs 0) ∗ ptsToU64 (ab 0 + 536#64) .full (Arm64.word64OfBytesLE bs 8) ∗
  ptsToU64 (ab 0 + 544#64) .full (Arm64.word64OfBytesLE bs 16) ∗ ptsToU64 (ab 0 + 552#64) .full (Arm64.word64OfBytesLE bs 24) ∗
  ptsToU64 (ab 0 + 560#64) .full 0#64

private abbrev vtTail (ab : AllocaId → BitVec 64) (v : VtIn) : SepProp :=
  ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full v.outPtr ∗ ptsToUninit (ab 0 + 1928#64) 8 ∗ ptsToUninit (ab 0 + 2256#64) 16 ∗
  ptsToUninit v.outPtr 160 ∗ ptsTo v.aPtr v.dqA v.aBytes ∗ ptsTo v.ptPtr v.dqPt (ed51Bytes v.pt) ∗ ptsTo v.bPtr v.dqB v.bBytes

private abbrev vtSArgs (ab : AllocaId → BitVec 64) (oddAddr : BitVec 64) (idx : Nat) : List Val :=
  [.int .w64 160#64, .int .w64 (ab 0 + 2272#64), .int .w64 (BitVec.ofNat 64 idx), .int .w64 (ab 0 + 528#64),
   .int .w64 (ab 0 + 1936#64), .int .w64 (ab 0 + 2096#64), .int .w64 (ab 0 + 16#64), .int .w64 (ab 0 + 272#64), .int .w64 oddAddr, .int .w64 120#64]

private theorem vtWords5_bupd_uninit (ab : AllocaId → BitVec 64) (bs : List (BitVec 8)) :
    vtWords5 ab bs ⊢ |==> (ptsToUninit (ab 0 + 528#64) 32 ∗ ptsToUninit (ab 0 + 560#64) 8) := by
  rw [show ptsToUninit (ab 0 + 528#64) 32 = ptsToUninit (ab 0 + 528#64) (8 + (8 + (8 + 8))) from rfl]
  iterate 3 (rw [AtomSep.ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; dsimp only [vtWords5]; sep_frame

private abbrev vtCfg : ProofLib.Arm64.V4.Arm64CallCfg := { tlsBase := 0#64 }
private abbrev vtArch (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :=
  ProofLib.Core.V5.progArch arm64V4Arch .erased vtProg (vtExt pl) vtCfg (fun o _ => onExit o)
private theorem vt_length_completed51Bytes (c : Completed51Point) : (completed51Bytes c).length = 160 := by
  simp [completed51Bytes, length_fe51Bytes]

section
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {v : VtIn}
local notation "vtWp" => MidBlockCtx.wpBlk (vtCtx onExit pl ab v)
local notation "wpOp" => ProofLib.V4.wpOps (vtArch onExit pl) ProofLib.V4.LeakModel.erased (vtExt pl) vtCfg ab (fun o _ => onExit o)

private theorem vt_wpOps_sret1_bupd {sym : SymId} {argVars rest env P R kCont} {dst src : BitVec 64} {abi : AbiSpec}
    (hsym : vtProg.fns sym = none) (hcall : (vtExt pl).calls sym 1 (vtSret1V4Spec abi))
    (hargs : ProofLib.V4.envGetList env argVars = [.int .w64 src, .int .w64 dst])
    (hpre : P ⊢ |==> (abi.pre { x8 := dst, x0 := src } ∗ R)) (hpost : (abi.post { x8 := dst, x0 := src } {} ∗ R) ⊢ wpOp rest env kCont) :
    P ⊢ wpOp (.call sym 1 argVars :: rest) env kCont := by
  dsimp only [vtSret1V4Spec] at hcall
  exact wpProgOps_call_ext_sret_bupd (P := vtProg) (ext := vtExt pl) (cfg := { tlsBase := 0#64 }) (onExit := onExit) (sretPtr := dst) (xs := [src])
    (preFn := fun d => fun | [a0] => abi.pre { x8 := d, x0 := a0 } | _ => ⌜False⌝)
    (postFn := fun d => fun | [a0] => abi.post { x8 := d, x0 := a0 } {} | _ => ⌜False⌝)
    (F := R) hsym hcall (by simpa using hargs) rfl (by dsimp only; exact hpre) (by dsimp only; exact hpost)

private theorem vt_wpOps_sret2_bupd {sym : SymId} {argVars rest env P R kCont} {dst a0 a1 : BitVec 64} {abi : AbiSpec}
    (hsym : vtProg.fns sym = none) (hcall : (vtExt pl).calls sym 2 (vtSret2V4Spec abi))
    (hargs : ProofLib.V4.envGetList env argVars = [.int .w64 a0, .int .w64 a1, .int .w64 dst])
    (hpre : P ⊢ |==> (abi.pre { x8 := dst, x0 := a0, x1 := a1 } ∗ R)) (hpost : (abi.post { x8 := dst, x0 := a0, x1 := a1 } {} ∗ R) ⊢ wpOp rest env kCont) :
    P ⊢ wpOp (.call sym 2 argVars :: rest) env kCont := by
  dsimp only [vtSret2V4Spec] at hcall
  exact wpProgOps_call_ext_sret_bupd (P := vtProg) (ext := vtExt pl) (cfg := { tlsBase := 0#64 }) (onExit := onExit) (sretPtr := dst) (xs := [a0, a1])
    (preFn := fun d => fun | [x0, x1] => abi.pre { x8 := d, x0 := x0, x1 := x1 } | _ => ⌜False⌝)
    (postFn := fun d => fun | [x0, x1] => abi.post { x8 := d, x0 := x0, x1 := x1 } {} | _ => ⌜False⌝)
    (F := R) hsym hcall (by simpa using hargs) rfl (by dsimp only; exact hpre) (by dsimp only; exact hpost)

private theorem vt_wpOps_call_fe51Mul_bupd {argVars rest env P R kCont} {dst pA pB : BitVec 64} {dqA dqB : Dfrac} {a b : Fe51}
    (ha : Fe51Wide a) (hb : Fe51Wide b) (hdst : dst.toNat + 40 ≤ 2 ^ 64) (hpA : pA.toNat + 40 ≤ 2 ^ 64) (hpB : pB.toNat + 40 ≤ 2 ^ 64)
    (hargs : ProofLib.V4.envGetList env argVars = [.int .w64 pA, .int .w64 pB, .int .w64 dst])
    (hent : P ⊢ |==> (ptsToUninit dst 40 ∗ ptsTo pA dqA (fe51Bytes a) ∗ ptsTo pB dqB (fe51Bytes b) ∗ R))
    (hnext : ∀ t : Fe51, Fe51Tight t → fe51ToFp t = fpMul (fe51ToFp a) (fe51ToFp b) →
      (ptsTo dst .full (fe51Bytes t) ∗ ptsTo pA dqA (fe51Bytes a) ∗ ptsTo pB dqB (fe51Bytes b) ∗ R) ⊢ wpOp rest env kCont) :
    P ⊢ wpOp (.call 4 2 argVars :: rest) env kCont := by
  refine vt_wpOps_sret2_bupd (R := R) (abi := fe51MulSpec dst pA pB dqA dqB a b) rfl ⟨_, _, _, _, _, _, _, rfl⟩ hargs
    (Entails.trans hent (AtomSep.bupd_mono (Entails.trans (by sep_perm)
      (sepConj_mono_left R (AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, rfl, ha, hb, hdst, hpA, hpB⟩ Entails.rfl))))) ?_
  dsimp only [fe51MulSpec]; rw [sepConj_assoc, AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun t => by rw [sepConj_assoc]; exact AtomSep.pure_sepConj_elim_left fun ⟨ht, hfp⟩ => Entails.trans (by sep_perm) (hnext t ht hfp)

private theorem vt_wpOps_call_fe51Mul {argVars rest env P R kCont} {dst pA pB : BitVec 64} {dqA dqB : Dfrac} {a b : Fe51}
    (ha : Fe51Wide a) (hb : Fe51Wide b) (hdst : dst.toNat + 40 ≤ 2 ^ 64) (hpA : pA.toNat + 40 ≤ 2 ^ 64) (hpB : pB.toNat + 40 ≤ 2 ^ 64)
    (hargs : ProofLib.V4.envGetList env argVars = [.int .w64 pA, .int .w64 pB, .int .w64 dst])
    (hent : P ⊢ ptsToUninit dst 40 ∗ ptsTo pA dqA (fe51Bytes a) ∗ ptsTo pB dqB (fe51Bytes b) ∗ R)
    (hnext : ∀ t : Fe51, Fe51Tight t → fe51ToFp t = fpMul (fe51ToFp a) (fe51ToFp b) →
      (ptsTo dst .full (fe51Bytes t) ∗ ptsTo pA dqA (fe51Bytes a) ∗ ptsTo pB dqB (fe51Bytes b) ∗ R) ⊢ wpOp rest env kCont) :
    P ⊢ wpOp (.call 4 2 argVars :: rest) env kCont :=
  vt_wpOps_call_fe51Mul_bupd ha hb hdst hpA hpB hargs (Entails.trans hent (AtomSep.bupd_intro _)) hnext

private theorem vt_wpOps_call_pow2k {argVars rest env P R kCont} {dst src : BitVec 64} {dqIn : Dfrac} {fe : Fe51} {k : Nat}
    (hk0 : 0 < k) (hk32 : k < 2 ^ 32) (hfe : Fe51Wide fe) (hdst : dst.toNat + 40 ≤ 2 ^ 64) (hsrc : src.toNat + 40 ≤ 2 ^ 64)
    (hargs : ProofLib.V4.envGetList env argVars = [.int .w64 src, .int .w64 (BitVec.ofNat 64 k), .int .w64 dst])
    (hent : P ⊢ ptsToUninit dst 40 ∗ ptsTo src dqIn (fe51Bytes fe) ∗ R)
    (hnext : ∀ t : Fe51, Fe51Tight t → fe51ToFp t = iterFpSq k (fe51ToFp fe) →
      (ptsTo dst .full (fe51Bytes t) ∗ ptsTo src dqIn (fe51Bytes fe) ∗ R) ⊢ wpOp rest env kCont) :
    P ⊢ wpOp (.call 9 2 argVars :: rest) env kCont := by
  refine vt_wpOps_sret2_bupd (R := R) (abi := fe51Pow2kSpec dst src dqIn fe k) rfl ⟨_, _, _, _, _, rfl⟩ hargs ?_ ?_
  · refine Entails.trans hent (Entails.trans ?_ (AtomSep.bupd_intro _)); dsimp only [fe51Pow2kSpec]
    exact Entails.trans (by sep_perm) (sepConj_mono_left R (AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, BitVec.eq_of_toNat_eq (by simp), hk0, hk32, hfe, hdst, hsrc⟩ Entails.rfl))
  · dsimp only [fe51Pow2kSpec]; rw [sepConj_assoc, AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun t => by rw [sepConj_assoc]; exact AtomSep.pure_sepConj_elim_left fun ⟨ht, hfp⟩ => Entails.trans (by sep_perm) (hnext t ht hfp)

private theorem vt_wpOps_call_projDouble_bupd {argVars rest env P R kCont} {dst src : BitVec 64} {dqIn : Dfrac} {p : Proj51Point} {Q : EdPoint}
    (hp : Proj51Valid p Q) (hdst : dst.toNat + 160 ≤ 2 ^ 64) (hsrc : src.toNat + 120 ≤ 2 ^ 64)
    (hargs : ProofLib.V4.envGetList env argVars = [.int .w64 src, .int .w64 dst])
    (hent : P ⊢ |==> (ptsToUninit dst 160 ∗ ptsTo src dqIn (proj51Bytes p) ∗ R))
    (hnext : ∀ c : Completed51Point, Completed51Valid c (edAdd Q Q) →
      (ptsTo dst .full (completed51Bytes c) ∗ ptsTo src dqIn (proj51Bytes p) ∗ R) ⊢ wpOp rest env kCont) :
    P ⊢ wpOp (.call 3 1 argVars :: rest) env kCont := by
  refine vt_wpOps_sret1_bupd (R := R) (abi := projDoubleSpec dst src dqIn p Q) rfl ⟨_, _, _, _, _, rfl⟩ hargs
    (Entails.trans hent (AtomSep.bupd_mono (Entails.trans (by sep_perm)
      (sepConj_mono_left R (AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, hp, hdst, hsrc⟩ Entails.rfl))))) ?_
  dsimp only [projDoubleSpec]; rw [sepConj_assoc, AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun c => by rw [sepConj_assoc]; exact AtomSep.pure_sepConj_elim_left fun hc => Entails.trans (by sep_perm) (hnext c hc)

private theorem vt_wpOps_call_nafLookup5From {argVars rest env P R kCont} {dst src : BitVec 64} {dqIn : Dfrac} {p : Ed51Point} {Q : EdPoint}
    (hp : Ed51Valid p Q) (hdst : dst.toNat + 1280 ≤ 2 ^ 64) (hsrc : src.toNat + 160 ≤ 2 ^ 64)
    (hargs : ProofLib.V4.envGetList env argVars = [.int .w64 src, .int .w64 dst])
    (hent : P ⊢ |==> (ptsToUninit dst 1280 ∗ ptsTo src dqIn (ed51Bytes p) ∗ R))
    (hnext : ∀ ns : List ProjNiels51, ProjNielsNafTable8 ns Q →
      (ptsTo dst .full (projNielsTableBytes ns) ∗ ptsTo src dqIn (ed51Bytes p) ∗ R) ⊢ wpOp rest env kCont) :
    P ⊢ wpOp (.call 0 1 argVars :: rest) env kCont := by
  refine vt_wpOps_sret1_bupd (R := R) (abi := nafLookup5FromSpec dst src dqIn p Q) rfl ⟨_, _, _, _, _, rfl⟩ hargs
    (Entails.trans hent (AtomSep.bupd_mono (Entails.trans (by sep_perm)
      (sepConj_mono_left R (AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, hp, hdst, hsrc⟩ Entails.rfl))))) ?_
  dsimp only [nafLookup5FromSpec]; rw [sepConj_assoc, AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun ns => by rw [sepConj_assoc]; exact AtomSep.pure_sepConj_elim_left fun hns => Entails.trans (by sep_perm) (hnext ns hns)

private theorem vt_wpOps_call_niels_op {α : Type} {argVars rest env P R kCont} {sym : SymId} {tblAddr : BitVec 64} {dqT : Dfrac} {entrySz cnt j : Nat}
    {c : Completed51Point} {ed : Ed51Point} {Q' : EdPoint} {entries : List α} {toBytes : α → List (BitVec 8)} {zero : α} {abi : AbiSpec}
    (hLen : ∀ x, (toBytes x).length = entrySz) (hCnt : entries.length = cnt) (hj : j < cnt) (hTblBnd : tblAddr.toNat + cnt * entrySz ≤ 2 ^ 64)
    (hsym : vtProg.fns sym = none) (hcall : (vtExt pl).calls sym 2 (vtSret2V4Spec abi))
    (hargs : ProofLib.V4.envGetList env argVars = [.int .w64 (ab 0 + 2096#64), .int .w64 (tblAddr + BitVec.ofNat 64 (j * entrySz)), .int .w64 (ab 0 + 1936#64)])
    (hpre : (ptsToUninit (ab 0 + 1936#64) 160 ∗ ptsTo (ab 0 + 2096#64) .full (ed51Bytes ed) ∗
      ptsTo (tblAddr + BitVec.ofNat 64 (j * entrySz)) dqT (toBytes (entries.getD j zero))) ⊢
      abi.pre { x8 := ab 0 + 1936#64, x0 := ab 0 + 2096#64, x1 := tblAddr + BitVec.ofNat 64 (j * entrySz) })
    (hpost : abi.post { x8 := ab 0 + 1936#64, x0 := ab 0 + 2096#64, x1 := tblAddr + BitVec.ofNat 64 (j * entrySz) } {} ⊢
      (sepExists fun c' : Completed51Point => ⌜Completed51Valid c' Q'⌝ ∗ ptsTo (ab 0 + 1936#64) .full (completed51Bytes c')) ∗
      ptsTo (ab 0 + 2096#64) .full (ed51Bytes ed) ∗ ptsTo (tblAddr + BitVec.ofNat 64 (j * entrySz)) dqT (toBytes (entries.getD j zero)))
    (hent : P ⊢ ptsTo (ab 0 + 1936#64) .full (completed51Bytes c) ∗ ptsTo (ab 0 + 2096#64) .full (ed51Bytes ed) ∗ ptsTo tblAddr dqT (entries.flatMap toBytes) ∗ R)
    (hnext : ∀ c' : Completed51Point, Completed51Valid c' Q' →
      (ptsTo (ab 0 + 1936#64) .full (completed51Bytes c') ∗ (|==> ptsToUninit (ab 0 + 2096#64) 160) ∗ ptsTo tblAddr dqT (entries.flatMap toBytes) ∗ R) ⊢ wpOp rest env kCont) :
    P ⊢ wpOp (.call sym 2 argVars :: rest) env kCont := by
  have hsplit := ptsTo_flatMap_split_at tblAddr dqT entries toBytes zero entrySz j (fun x _ => hLen x) (by omega) (by rw [hCnt]; exact hTblBnd)
  refine vt_wpOps_sret2_bupd (abi := abi) (R := ptsTo tblAddr dqT ((entries.take j).flatMap toBytes) ∗
      ptsTo (tblAddr + BitVec.ofNat 64 ((j + 1) * entrySz)) dqT ((entries.drop (j + 1)).flatMap toBytes) ∗ R) hsym hcall hargs ?_ ?_
  · refine Entails.trans hent ?_; rw [hsplit]
    exact Entails.trans (AtomSep.sepConj_mono_left _ (bupd_uninit _ _ _ (vt_length_completed51Bytes c)))
      (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (Entails.trans (by sep_perm) (sepConj_mono_left _ hpre))))
  · refine Entails.trans (sepConj_mono_left _ hpost) ?_; rw [sepConj_assoc, AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun c' => by
      rw [sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun hc' => Entails.trans ?_ (hnext c' hc'); rw [hsplit]
      exact Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 2096#64) .full (ed51Bytes ed) ∗ _)
        (Entails.trans (sepConj_mono_left _ (bupd_uninit _ _ _ (length_ed51Bytes ed))) (by sep_perm))

private theorem vt_wpOps_call_a_op {argVars rest env P R kCont} (isNeg : Bool)
    {c : Completed51Point} {ed : Ed51Point} {Q Pt : EdPoint} {ns : List ProjNiels51} {j : Nat}
    (hab : (ab 0).toNat + 2272 ≤ 2 ^ 64) (hed : Ed51Valid ed Q) (hns : ProjNielsNafTable8 ns Pt) (hj : j < 8)
    (hargs : ProofLib.V4.envGetList env argVars = [.int .w64 (ab 0 + 2096#64), .int .w64 ((ab 0 + 528#64) + BitVec.ofNat 64 (j * 160)), .int .w64 (ab 0 + 1936#64)])
    (hent : P ⊢ ptsTo (ab 0 + 1936#64) .full (completed51Bytes c) ∗ ptsTo (ab 0 + 2096#64) .full (ed51Bytes ed) ∗ ptsTo (ab 0 + 528#64) .full (projNielsTableBytes ns) ∗ R)
    (hnext : ∀ c' : Completed51Point, Completed51Valid c' ((if isNeg then edSub else edAdd) Q (edSmul (2 * j + 1) Pt)) →
      (ptsTo (ab 0 + 1936#64) .full (completed51Bytes c') ∗ (|==> ptsToUninit (ab 0 + 2096#64) 160) ∗ ptsTo (ab 0 + 528#64) .full (projNielsTableBytes ns) ∗ R) ⊢ wpOp rest env kCont) :
    P ⊢ wpOp (.call (if isNeg then 6 else 5) 2 argVars :: rest) env kCont := by
  unfold ProjNielsNafTable8 at hns
  refine vt_wpOps_call_niels_op (c := c) (ed := ed) (entries := ns) (toBytes := projNiels51Bytes) (zero := fe51ProjNielsZero) (entrySz := 160) (cnt := 8) (j := j)
    (abi := (if isNeg then edSubProjNielsSpec else edAddProjNielsSpec) (ab 0 + 1936#64) (ab 0 + 2096#64)
      ((ab 0 + 528#64) + BitVec.ofNat 64 (j * 160)) .full .full ed (ns.getD j fe51ProjNielsZero) Q (edSmul (2 * j + 1) Pt))
    length_projNiels51Bytes hns.1 hj (slot_bnd_of_le hab (off := 528) (sz := 1280) (by omega)) (by cases isNeg <;> rfl) (by cases isNeg <;> exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩) hargs
    (by cases isNeg <;> (simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [edAddProjNielsSpec, edSubProjNielsSpec]) <;>
        exact AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, rfl, hed, hns.2 j hj, slot_bnd_of_le hab (off := 1936) (by omega),
          slot_bnd_of_le hab (off := 2096) (by omega), slot_bnd_of_le (slot_bnd_of_le hab (off := 528) (sz := 1280) (by omega)) (off := j * 160) (by omega)⟩ (by sep_perm))
    (by cases isNeg <;> (simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [edAddProjNielsSpec, edSubProjNielsSpec]) <;> sep_perm) hent hnext

private theorem vt_wpOps_call_b_op {argVars rest env P R kCont} (isNeg : Bool)
    {c : Completed51Point} {ed : Ed51Point} {Q : EdPoint} {oddNs : List AffineNiels51} {oddAddr : BitVec 64} {j : Nat}
    (hab : (ab 0).toNat + 2272 ≤ 2 ^ 64) (hodd_bnd : oddAddr.toNat + 7680 ≤ 2 ^ 64) (hed : Ed51Valid ed Q) (hodd : AffineNielsNafTable64 oddNs edBasepoint) (hj : j < 64)
    (hargs : ProofLib.V4.envGetList env argVars = [.int .w64 (ab 0 + 2096#64), .int .w64 (oddAddr + BitVec.ofNat 64 (j * 120)), .int .w64 (ab 0 + 1936#64)])
    (hent : P ⊢ ptsTo (ab 0 + 1936#64) .full (completed51Bytes c) ∗ ptsTo (ab 0 + 2096#64) .full (ed51Bytes ed) ∗ ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗ R)
    (hnext : ∀ c' : Completed51Point, Completed51Valid c' ((if isNeg then edSub else edAdd) Q (edSmul (2 * j + 1) edBasepoint)) →
      (ptsTo (ab 0 + 1936#64) .full (completed51Bytes c') ∗ (|==> ptsToUninit (ab 0 + 2096#64) 160) ∗ ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗ R) ⊢ wpOp rest env kCont) :
    P ⊢ wpOp (.call (if isNeg then 8 else 7) 2 argVars :: rest) env kCont := by
  unfold AffineNielsNafTable64 at hodd
  refine vt_wpOps_call_niels_op (c := c) (ed := ed) (entries := oddNs) (toBytes := affineNiels51Bytes) (zero := fe51AffineNielsZero) (entrySz := 120) (cnt := 64) (j := j)
    (abi := (if isNeg then edSubAffineNielsSpec else edAddAffineNielsSpec) (ab 0 + 1936#64) (ab 0 + 2096#64)
      (oddAddr + BitVec.ofNat 64 (j * 120)) .full .discarded ed (oddNs.getD j fe51AffineNielsZero) Q (edSmul (2 * j + 1) edBasepoint))
    length_affineNiels51Bytes hodd.1 hj hodd_bnd (by cases isNeg <;> rfl) (by cases isNeg <;> exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩) hargs
    (by cases isNeg <;> (simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [edAddAffineNielsSpec, edSubAffineNielsSpec]) <;>
        exact AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, rfl, hed, hodd.2 j hj, slot_bnd_of_le hab (off := 1936) (by omega),
          slot_bnd_of_le hab (off := 2096) (by omega), slot_bnd_of_le hodd_bnd (off := j * 120) (by omega)⟩ (by sep_perm))
    (by cases isNeg <;> (simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [edAddAffineNielsSpec, edSubAffineNielsSpec]) <;> sep_perm) hent hnext

private theorem vt_bupd_pull {A B C : SepProp} (h : (A ∗ B) ⊢ |==> C) : ((|==> A) ∗ B) ⊢ |==> C :=
  Entails.trans (AtomSep.bupd_frame_r A B) (Entails.trans (AtomSep.bupd_mono h) (Entails.of_eq (AtomSep.bupd_trans C)))

private theorem vt_straus_blk36_exit {aNaf bNaf : List (BitVec 8)} {ns : List ProjNiels51} {oddNs : List AffineNiels51}
    {nextR : Proj51Point} (haNaf_len : aNaf.length = 256) (hbNaf_len : bNaf.length = 256) (hns : ProjNielsNafTable8 ns v.P)
    (hfinal : Proj51Valid nextR (edAdd (edSmul (leBytesToNat v.aBytes) v.P) (edSmul (leBytesToNat v.bBytes) edBasepoint)))
    (hout_bnd : v.outPtr.toNat + 160 ≤ 2 ^ 64) (hab : (ab 0).toNat + 2272 ≤ 2 ^ 64) :
    let oddAddr := pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.id
    (ptsTo (ab 0 + 1808#64) .full (proj51Bytes nextR) ∗ (|==> ptsToUninit (ab 0 + 1936#64) 160) ∗ (|==> ptsToUninit (ab 0 + 2096#64) 160) ∗
     ptsTo (ab 0 + 16#64) .full aNaf ∗ ptsTo (ab 0 + 272#64) .full bNaf ∗ ptsTo (ab 0 + 528#64) .full (projNielsTableBytes ns) ∗
     ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗ vtTail ab v) ⊢ vtWp 36 [] := by
  intro oddAddr
  have ⟨hXt, hYt, hZt⟩ : Fe51Tight nextR.X ∧ Fe51Tight nextR.Y ∧ Fe51Tight nextR.Z := by unfold Proj51Valid at hfinal; exact hfinal.1
  dsimp only [vtTail]; rw [ptsTo_proj51_fields (ab 0 + 1808#64) .full nextR]
  prog_alloca_split v.outPtr into [40, 40, 40, 40]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_enter; prog_steps_block
  refine vt_wpOps_call_fe51Mul hXt.toWide hZt.toWide (by omega) (slot_bnd_of_le hab (off := 1808) (by decide))
    (slot_bnd_of_le hab (off := 1888) (by decide)) rfl (by sep_frame; exact Entails.rfl) fun Xo hXot hXofp => ?_
  prog_steps_block
  refine vt_wpOps_call_fe51Mul hYt.toWide hZt.toWide (slot_bnd_of_le hout_bnd (off := 40) (by decide))
    (slot_bnd_of_le hab (off := 1848) (by decide)) (slot_bnd_of_le hab (off := 1888) (by decide)) rfl (by sep_frame; exact Entails.rfl) fun Yo hYot hYofp => ?_
  prog_steps_block
  refine vt_wpOps_call_pow2k (k := 1) (by decide) (by decide) hZt.toWide (slot_bnd_of_le hout_bnd (off := 80) (by decide))
    (slot_bnd_of_le hab (off := 1888) (by decide)) rfl (by sep_frame; exact Entails.rfl) fun Zo hZot hZofp => ?_
  prog_steps_block
  refine vt_wpOps_call_fe51Mul hXt.toWide hYt.toWide (slot_bnd_of_le hout_bnd (off := 120) (by decide))
    (slot_bnd_of_le hab (off := 1808) (by decide)) (slot_bnd_of_le hab (off := 1848) (by decide)) rfl (by sep_frame; exact Entails.rfl) fun To hTot hTofp => ?_
  prog_steps_block
  let outPt : Ed51Point := ⟨Xo, Yo, Zo, To⟩
  have hex : ptsTo v.outPtr .full (ed51Bytes outPt) ⊢ sepExists fun out : Ed51Point =>
      ⌜Ed51Valid out (edAdd (edSmul (leBytesToNat v.aBytes) v.P) (edSmul (leBytesToNat v.bBytes) edBasepoint))⌝ ∗ ptsTo v.outPtr .full (ed51Bytes out) := by
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ outPt)
    exact AtomSep.pure_sepConj_intro_left (proj51_as_ed51_valid hfinal hXot hXofp hYot hYofp hZot hZofp hTot hTofp) Entails.rfl
  rw [ptsTo_ed51_fields v.outPtr .full outPt] at hex
  have halloc : vtL1.allocas = [{ size := 2272, align := 16 }] := rfl
  dsimp only [vtPost, vtEntryV4Spec, edwardsVartimeDoubleScalarMulSpec]
  rw [halloc, ProofLib.Arm64.V5.midAllocaRes_arm64_eq]
  dsimp only [ProofLib.Arm64.V4.allocaRes, ProofLib.Arm64.V4.allocaResAux, outPt] at hex ⊢
  refine Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 1936#64) 160) ∗ _) (vt_bupd_pull ?_)
  refine Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 2096#64) 160) ∗ _) (vt_bupd_pull ?_)
  refine Entails.trans (by sep_perm : _ ⊢ (ptsTo v.outPtr .full (fe51Bytes Xo) ∗ ptsTo (v.outPtr + 40#64) .full (fe51Bytes Yo) ∗
      ptsTo (v.outPtr + 80#64) .full (fe51Bytes Zo) ∗ ptsTo (v.outPtr + 120#64) .full (fe51Bytes To)) ∗ _)
    (Entails.trans (AtomSep.sepConj_mono_left _ hex)
      (Entails.trans ?_ (AtomSep.bupd_mono (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left hab Entails.rfl)))))
  rw [show ptsToUninit (ab 0) 2272 = ptsToUninit (ab 0) (8 + (8 + (256 + (256 + (1280 + (40 + (40 + (40 + (8 + (160 + (160 + 16))))))))))) from rfl]
  iterate 11 (rw [AtomSep.ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_frame <;> first | exact haNaf_len | exact hbNaf_len | exact length_projNielsNaf8 hns | exact length_fe51Bytes _

/-! ## 2. Width-5 NAF (`BLK 2..7`), Width-8 NAF (`BLK 10..15`), & Scan (`BLK 17..19`) -/

private theorem vt_wpOps_load_u64 {rest env F kCont} {a v64 : BitVec 64} {dq : Dfrac} {addrVar : ProofLib.V4.VarId}
    (haddr : (ProofLib.V4.envGet env addrVar).as64 = a)
    (hnext : (ptsToU64 a dq v64 ∗ F) ⊢ wpOp rest (.int .w64 v64 :: env) kCont) :
    (ptsToU64 a dq v64 ∗ F) ⊢ wpOp (.load .w64 addrVar :: rest) env kCont := by
  dsimp only [ptsToU64] at hnext ⊢
  refine ProofLib.Core.V5.wpOps_load_ptsTo_pulled_erased (A := vtArch onExit pl) (w := .w64) (a := a) (dq := dq) (bs := Arm64.leBytes64 v64) (F := F) rfl haddr (by simp [Arm64.leBytes64]) ?_
  rw [ProofLib.V4.Tactics.val_decodeLE_w64]; exact hnext

private theorem vt_wpOps_load_le128 (dq : Dfrac) (v128 : BitVec 128) {rest env P F kCont} {a : BitVec 64} {addrVar : ProofLib.V4.VarId}
    (haddr : ProofLib.V4.envGet env addrVar = .int .w64 a) (hent : P ⊢ ptsTo a dq (Arm64.leBytes128 v128) ∗ F)
    (hnext : (ptsTo a dq (Arm64.leBytes128 v128) ∗ F) ⊢ wpOp rest (.v128 v128 :: env) kCont) :
    P ⊢ wpOp (.load .w128 addrVar :: rest) env kCont := by
  refine Entails.trans hent (ProofLib.Core.V5.wpOps_load_ptsTo_pulled_erased (A := vtArch onExit pl) (w := .w128) (a := a) (dq := dq) (bs := Arm64.leBytes128 v128) (F := F) rfl (by rw [haddr]) (by simp [Arm64.leBytes128]) ?_)
  rw [ProofLib.V4.Tactics.val_decodeLE_w128]; exact hnext

private theorem vt_wpOps_store_le128 (oldV : BitVec 128) {rest env P F kCont} {a : BitVec 64} {newV : BitVec 128} {addrVar valVar : ProofLib.V4.VarId}
    (haddr : ProofLib.V4.envGet env addrVar = .int .w64 a) (hval : ProofLib.V4.envGet env valVar = .v128 newV)
    (hent : P ⊢ ptsTo a .full (Arm64.leBytes128 oldV) ∗ F) (hnext : (ptsTo a .full (Arm64.leBytes128 newV) ∗ F) ⊢ wpOp rest env kCont) :
    P ⊢ wpOp (.store .w128 addrVar valVar :: rest) env kCont := by
  refine Entails.trans hent (ProofLib.Core.V5.wpOps_store_full_pulled_erased (A := vtArch onExit pl) (w := .w128) (a := a) (oldBs := Arm64.leBytes128 oldV) (v := .v128 newV) (F := F) rfl (by rw [haddr]) hval (by simp [Arm64.leBytes128]) ?_)
  rw [ProofLib.V4.Tactics.val_encodeLE_w128]; exact hnext

private theorem vt_uninit_160_split4 (p : BitVec 64) :
    ptsToUninit p 160 = (ptsToUninit p 40 ∗ ptsToUninit (p + 40#64) 40 ∗ ptsToUninit (p + 80#64) 40 ∗ ptsToUninit (p + 120#64) 40) := by
  rw [show ptsToUninit p 160 = ptsToUninit p (40 + (40 + (40 + 40))) from rfl]
  iterate 3 (rw [AtomSep.ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem vt_words5_load_at {rest env P R kCont} {bs : List (BitVec 8)} {q : Nat} {addrVar : ProofLib.V4.VarId}
    (hq : q ≤ 4) (haddr : (ProofLib.V4.envGet env addrVar).as64 = (ab 0 + 528#64) + BitVec.ofNat 64 (q * 8))
    (hent : P ⊢ vtWords5 ab bs ∗ R)
    (hnext : (vtWords5 ab bs ∗ R) ⊢ wpOp rest (.int .w64 ([Arm64.word64OfBytesLE bs 0, Arm64.word64OfBytesLE bs 8,
        Arm64.word64OfBytesLE bs 16, Arm64.word64OfBytesLE bs 24, 0#64].getD q 0#64) :: env) kCont) :
    P ⊢ wpOp (.load .w64 addrVar :: rest) env kCont := by
  refine Entails.trans hent ?_; dsimp only [vtWords5] at hnext ⊢
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4) with rfl | rfl | rfl | rfl | rfl
  · exact Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 528#64) .full _ ∗ _) (vt_wpOps_load_u64 (by simpa [BitVec.add_zero] using haddr) (Entails.trans (by sep_perm) hnext))
  · exact Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 536#64) .full _ ∗ _) (vt_wpOps_load_u64 (by simpa [BitVec.add_assoc] using haddr) (Entails.trans (by sep_perm) hnext))
  · exact Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 544#64) .full _ ∗ _) (vt_wpOps_load_u64 (by simpa [BitVec.add_assoc] using haddr) (Entails.trans (by sep_perm) hnext))
  · exact Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 552#64) .full _ ∗ _) (vt_wpOps_load_u64 (by simpa [BitVec.add_assoc] using haddr) (Entails.trans (by sep_perm) hnext))
  · exact Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 560#64) .full _ ∗ _) (vt_wpOps_load_u64 (by simpa [BitVec.add_assoc] using haddr) (Entails.trans (by sep_perm) hnext))

private theorem vt_and63_toNat {pos : Nat} : (BitVec.ofNat 64 pos &&& 63#64).toNat = pos % 64 := by
  have h : (BitVec.ofNat 64 pos &&& 63#64).toNat = (pos % 2 ^ 64) &&& (2 ^ 6 - 1) := by simp [BitVec.toNat_and]
  rw [h, Nat.and_two_pow_sub_one_eq_mod]; omega

private theorem vt_and1_ne_zero {buf : Nat} : ((BitVec.ofNat 64 buf &&& 1#64 != 0#64) = true) ↔ buf % 2 = 1 := by
  have h : (BitVec.ofNat 64 buf &&& 1#64).toNat = buf % 2 := by
    have h1 : (BitVec.ofNat 64 buf &&& 1#64).toNat = (buf % 2 ^ 64) &&& (2 ^ 1 - 1) := by simp [BitVec.toNat_and]
    rw [h1, Nat.and_two_pow_sub_one_eq_mod]; omega
  exact ⟨fun hne => by have : (BitVec.ofNat 64 buf &&& 1#64).toNat ≠ 0 := fun hz => (by simpa using hne : BitVec.ofNat 64 buf &&& 1#64 ≠ 0#64) (BitVec.eq_of_toNat_eq (by simpa using hz)); omega,
         fun hodd => by simpa using (fun hz : BitVec.ofNat 64 buf &&& 1#64 = 0#64 => by have := congrArg BitVec.toNat hz; simp at this; omega)⟩

private theorem vt_bv64_add1_ne_256 {pos : Nat} (hpos : pos < 256) (hne : (BitVec.ofNat 64 pos + 1#64 != 256#64) = true) : pos + 1 < 256 := by
  have h1 : (BitVec.ofNat 64 pos + 1#64).toNat ≠ 256 := fun h => (by simpa using hne : BitVec.ofNat 64 pos + 1#64 ≠ 256#64) (BitVec.eq_of_toNat_eq (by simpa using h))
  simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64), Nat.mod_eq_of_lt (by omega : pos + 1 < 2 ^ 64)] at h1; omega

private theorem vt_bv64_add1_eq_256 {pos : Nat} (hpos : pos < 256) (heq : ¬ ((BitVec.ofNat 64 pos + 1#64 != 256#64) = true)) : pos = 255 := by
  have h2 := congrArg BitVec.toNat (by simpa using heq : BitVec.ofNat 64 pos + 1#64 = 256#64)
  simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64), Nat.mod_eq_of_lt (by omega : pos + 1 < 2 ^ 64)] at h2; omega

private theorem vt_bv64_eq0 {idx : Nat} (hhi : idx < 256) (hz : (BitVec.ofNat 64 idx == 0#64) = true) : idx = 0 := by
  have h2 := congrArg BitVec.toNat (by simpa using hz : BitVec.ofNat 64 idx = 0#64)
  simpa [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)] using h2

private theorem vt_bv64_sub1 {idx : Nat} (h0 : 0 < idx) (hhi : idx < 256) : BitVec.ofNat 64 idx - 1#64 = BitVec.ofNat 64 (idx - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]; omega)]
  simp [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.mod_eq_of_lt (by omega : idx - 1 < 2 ^ 64)]

private theorem vt_ule_sub_ne_eq_ult {n : Nat} (a b : BitVec n) :
    (a.ule b && !(b - a == 0#n)) = a.ult b := by
  have hsub : (b - a == 0#n) = (b == a) := by
    by_cases h : b = a
    · subst h; simp
    · rw [beq_false_of_ne h, beq_eq_false_iff_ne]
      intro hs
      have h' := congrArg (· + a) hs
      rw [BitVec.sub_add_cancel, BitVec.zero_add] at h'
      exact h h'
  rw [hsub]
  simp only [BitVec.ule, BitVec.ult]
  by_cases h1 : a.toNat ≤ b.toNat <;> by_cases h2 : b = a
  · subst h2; simp
  · have hne : a.toNat ≠ b.toNat := fun h => h2 (BitVec.eq_of_toNat_eq h.symm)
    simp [h1, h2, show a.toNat < b.toNat by omega]
  · subst h2; simp at h1
  · simp [h1, show ¬ a.toNat < b.toNat by omega]

private theorem vt_not_ule_eq_ult {n : Nat} (a b : BitVec n) :
    (!a.ule b) = b.ult a := by
  simp only [BitVec.ule, BitVec.ult]
  by_cases h : a.toNat ≤ b.toNat
  · simp [h, show ¬ b.toNat < a.toNat by omega]
  · simp [h, show b.toNat < a.toNat by omega]

private theorem vt_not_ult_eq_ule {n : Nat} (a b : BitVec n) :
    (!a.ult b) = b.ule a := by
  simp only [BitVec.ule, BitVec.ult]
  by_cases h : a.toNat < b.toNat
  · simp [h, show ¬ b.toNat ≤ a.toNat by omega]
  · simp [h, show b.toNat ≤ a.toNat by omega]

private theorem vt_sub_ne_zero_iff {n : Nat} (a b : BitVec n) :
    (!(a - b == 0#n)) = (a != b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : a - b ≠ 0#n := fun hs => by
      have h' := congrArg (· + b) hs
      rw [BitVec.sub_add_cancel, BitVec.zero_add] at h'
      exact h h'
    simp [bne, beq_false_of_ne h, beq_false_of_ne hne]

private theorem vt_tr8_ze64_u32 (x : BitVec 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 x) = BitVec.truncate 8 x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]

private theorem vt_naf5_v5_step {buf : Nat} (hbuf : buf < 33) :
    (BitVec.truncate 8 ((if (15#64).ult (BitVec.ofNat 64 buf) = true then 4294967264#32 else 0#32) + BitVec.truncate 32 (BitVec.ofNat 64 buf)) = naf5Digit buf) ∧
    (BitVec.zeroExtend 64 (if (BitVec.ofNat 64 buf).ule 15#64 = true then 0#32 else 1#32) = BitVec.ofNat 64 (naf5Carry buf)) :=
  (by decide : ∀ k : Fin 33,
    (BitVec.truncate 8 ((if (15#64).ult (BitVec.ofNat 64 k.val) = true then 4294967264#32 else 0#32) + BitVec.truncate 32 (BitVec.ofNat 64 k.val)) = naf5Digit k.val) ∧
    (BitVec.zeroExtend 64 (if (BitVec.ofNat 64 k.val).ule 15#64 = true then 0#32 else 1#32) = BitVec.ofNat 64 (naf5Carry k.val))) ⟨buf, hbuf⟩

private theorem vt_naf8_v5_step {buf : Nat} (hbuf : buf < 257) :
    (BitVec.truncate 8 (BitVec.ofNat 64 buf) = naf8Digit buf) ∧
    (BitVec.zeroExtend 64 (if (BitVec.ofNat 64 buf).ule 127#64 = true then 0#32 else 1#32) = BitVec.ofNat 64 (naf8Carry buf)) := by
  dsimp only [naf8Digit, naf8Carry]
  have hule : ((BitVec.ofNat 64 buf).ule 127#64 = true) ↔ buf ≤ 127 := by simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : buf < 2 ^ 64)]
  refine ⟨by apply BitVec.eq_of_toNat_eq; by_cases h : 127 < buf <;> simp <;> omega, ?_⟩
  by_cases h : buf ≤ 127
  · simp [hule.mpr h, show ¬ (127 < buf) by omega]
  · simp [show ¬ ((BitVec.ofNat 64 buf).ule 127#64 = true) from fun hx => h (hule.mp hx), show 127 < buf by omega]

private theorem vt_list_take_cons_drop_eq_set {α : Type} (xs : List α) (i : Nat) (v : α) (hi : i < xs.length) :
    xs.take i ++ [v] ++ xs.drop (i + 1) = xs.set i v := by
  induction xs generalizing i with | nil => simp at hi | cons x xs ih => cases i with | zero => simp | succ i => simp [ih i (by simpa using hi)]

private theorem vt_naf_odd_inv {N pos w carry c' : Nat} {ds : List (BitVec 8)} {d : BitVec 8}
    (hpos : pos < 256) (hds_len : ds.length = 256) (hds_zero : ∀ j, pos ≤ j → j < 256 → ds.getD j 0#8 = 0#8)
    (hinv : nafEval ds + ((N / 2 ^ pos + carry : Nat) : Int) * (2 ^ pos : Int) = (N : Int))
    (hd_eq : d.toInt + 2 ^ w * (c' : Int) = (((N / 2 ^ pos) % 2 ^ w + carry : Nat) : Int)) :
    nafEval (ds.set pos d) + ((N / 2 ^ (pos + w) + c' : Nat) : Int) * (2 ^ (pos + w) : Int) = (N : Int) := by
  rw [nafEval_set_of_getD_zero ds pos _ (by omega) (hds_zero pos (by omega) hpos)]; have := odd_naf_div_step N pos w carry c' d hd_eq; omega

private theorem vt_naf_even_exit_eval {N carry : Nat} {ds : List (BitVec 8)} (hN_lt : N < 2 ^ 255) (hcarry : carry ≤ 1)
    (heven : (N / 2 ^ 255 + carry) % 2 = 0) (hinv : nafEval ds + ((N / 2 ^ 255 + carry : Nat) : Int) * (2 ^ 255 : Int) = (N : Int)) :
    nafEval ds = (N : Int) := by
  have hdiv0 : N / 2 ^ 255 = 0 := Nat.div_eq_of_lt hN_lt; have hc0 : carry = 0 := by rw [hdiv0] at heven; omega
  rw [hdiv0, hc0] at hinv; simpa using hinv

private def vtNafInv (cap : Nat) (ab : AllocaId → BitVec 64) (bs : List (BitVec 8)) (bufAddr : BitVec 64)
    (mkArgs : Nat → Nat → List Val) (R : SepProp) : Nat → List Val → SepProp :=
  fun m args => sepExists fun pos : Nat => sepExists fun carry : Nat => sepExists fun ds : List (BitVec 8) =>
    ⌜m = 256 - pos ∧ pos < 256 ∧ carry ≤ 1 ∧ ds.length = 256 ∧ (∀ j < 256, ValidNafDigit cap (ds.getD j 0#8)) ∧
      (∀ j, pos ≤ j → j < 256 → ds.getD j 0#8 = 0#8) ∧
      nafEval ds + (((leBytesToNat bs) / 2 ^ pos + carry : Nat) : Int) * (2 ^ pos : Int) = (leBytesToNat bs : Int) ∧
      args = mkArgs pos carry⌝ ∗ ptsTo bufAddr .full ds ∗ vtWords5 ab bs ∗ R

private theorem vt_naf_inv_intro {cap pos carry : Nat} {bs ds : List (BitVec 8)} {bufAddr : BitVec 64} {mkArgs : Nat → Nat → List Val} {R : SepProp} {args : List Val}
    (hp : pos < 256) (hc : carry ≤ 1) (hlen : ds.length = 256) (hval : ∀ j < 256, ValidNafDigit cap (ds.getD j 0#8))
    (hz : ∀ j, pos ≤ j → j < 256 → ds.getD j 0#8 = 0#8)
    (hinv : nafEval ds + (((leBytesToNat bs) / 2 ^ pos + carry : Nat) : Int) * (2 ^ pos : Int) = (leBytesToNat bs : Int)) (hargs : args = mkArgs pos carry) :
    (ptsTo bufAddr .full ds ∗ vtWords5 ab bs ∗ R) ⊢ vtNafInv cap ab bs bufAddr mkArgs R (256 - pos) args := by
  dsimp only [vtNafInv]
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ pos); refine Entails.trans ?_ (AtomSep.sepExists_intro _ carry)
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ ds); exact AtomSep.pure_sepConj_intro_left ⟨rfl, hp, hc, hlen, hval, hz, hinv, hargs⟩ Entails.rfl

private theorem vt_naf_inv_init {cap : Nat} {bs : List (BitVec 8)} {bufAddr : BitVec 64}
    {mkArgs : Nat → Nat → List Val} {R : SepProp} :
    (ptsTo bufAddr .full (List.replicate 256 0#8) ∗ vtWords5 ab bs ∗ R) ⊢ vtNafInv cap ab bs bufAddr mkArgs R 256 (mkArgs 0 0) :=
  vt_naf_inv_intro (pos := 0) (carry := 0) (by decide) (by decide) List.length_replicate
    (fun j _ => Or.inl (getD_replicate_zero 256 j)) (fun j _ _ => getD_replicate_zero 256 j)
    (by rw [nafEval_replicate_zero]; simp) rfl

private theorem vt_naf_even_inv {N pos carry : Nat} {ds : List (BitVec 8)}
    (hcarry : carry ≤ 1) (heven : (N / 2 ^ pos + carry) % 2 = 0)
    (hinv : nafEval ds + ((N / 2 ^ pos + carry : Nat) : Int) * (2 ^ pos : Int) = (N : Int)) :
    nafEval ds + ((N / 2 ^ (pos + 1) + carry : Nat) : Int) * (2 ^ (pos + 1) : Int) = (N : Int) := by
  have := even_naf_div_step N pos carry hcarry heven; omega

private theorem vt_words5_seam_addr (pos : Nat) :
    ((ab 0 + 528#64) + BitVec.ofNat 64 ((pos / 64) * 8)) + 8#64 = (ab 0 + 528#64) + BitVec.ofNat 64 ((pos / 64 + 1) * 8) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.add_mul, Nat.add_mod]

private abbrev vtNaf5Args (ab : AllocaId → BitVec 64) (v : VtIn) (pos carry : Nat) : List Val :=
  [.int .w64 (BitVec.ofNat 64 pos), .int .w64 v.ptPtr, .int .w64 v.bPtr, .int .w64 (BitVec.ofNat 64 carry),
   .int .w64 (ab 0 + 528#64), .int .w64 4294967264#64, .int .w64 (ab 0 + 16#64),
   .int .w64 (ab 0 + 1808#64), .int .w64 (ab 0 + 2272#64), .int .w64 (0#64 - BitVec.ofNat 64 pos)]

private theorem vt_naf5_reaches (R : SepProp) (ha_len : v.aBytes.length = 32) (ha_lt : leBytesToNat v.aBytes < 2 ^ 255)
    (hcont : ∀ aNaf : List (BitVec 8), aNaf.length = 256 → (∀ j < 256, ValidNafDigit 16 (aNaf.getD j 0#8)) → nafEval aNaf = (leBytesToNat v.aBytes : Int) →
      (ptsTo (ab 0 + 16#64) .full aNaf ∗ vtWords5 ab v.aBytes ∗ R) ⊢ vtWp 8 [.int .w64 v.ptPtr, .int .w64 v.bPtr, .int .w64 (ab 0 + 1808#64), .int .w64 (ab 0 + 2272#64)]) :
    (ptsTo (ab 0 + 16#64) .full (List.replicate 256 0#8) ∗ vtWords5 ab v.aBytes ∗ R) ⊢ vtWp 2 (vtNaf5Args ab v 0 0) := by
  refine Entails.trans vt_naf_inv_init (?_ : vtNafInv 16 ab v.aBytes (ab 0 + 16#64) (vtNaf5Args ab v) R 256 _ ⊢ _)
  dsimp only [vtCtx, MidBlockCtx.wpBlk]
  refine wpBlockTerm_loop_gen (A := vtArch onExit pl) 2 (vtNafInv 16 ab v.aBytes (ab 0 + 16#64) (vtNaf5Args ab v) R) (fun m args ih => ?_) 256 _
  change vtNafInv 16 ab v.aBytes (ab 0 + 16#64) (vtNaf5Args ab v) R m args ⊢ _; dsimp only [vtNafInv]
  refine AtomSep.sepExists_elim fun pos => AtomSep.sepExists_elim fun carry => AtomSep.sepExists_elim fun ds => AtomSep.pure_sepConj_elim_left ?_
  rintro ⟨rfl, hpos, hcarry, hds_len, hds_val, hds_zero, hinv, rfl⟩
  have hblk4 : ∀ (win : BitVec 64), (∀ b < 5, win.getLsbD b = (leBytesToNat v.aBytes).testBit (pos + b)) →
      (ptsTo (ab 0 + 16#64) .full ds ∗ vtWords5 ab v.aBytes ∗ R) ⊢
        if ((((win &&& 31#64) + BitVec.ofNat 64 carry) &&& 1#64 != 0#64) = true) then
          vtWp 7 [.int .w64 (BitVec.ofNat 64 pos), .int .w64 v.ptPtr, .int .w64 v.bPtr, .int .w64 (ab 0 + 528#64), .int .w64 4294967264#64,
            .int .w64 (ab 0 + 16#64), .int .w64 (ab 0 + 1808#64), .int .w64 (ab 0 + 2272#64), .int .w64 ((win &&& 31#64) + BitVec.ofNat 64 carry)]
        else vtWp 5 (vtNaf5Args ab v pos carry) := fun win hwin => by
    dsimp only [vtCtx, MidBlockCtx.wpBlk, vtNaf5Args]
    let buf := (leBytesToNat v.aBytes / 2 ^ pos) % 32 + carry; have hbuf_lt : buf < 33 := by omega
    rw [show (win &&& 31#64) + BitVec.ofNat 64 carry = BitVec.ofNat 64 buf by rw [mask5_eq_window hwin]; apply BitVec.eq_of_toNat_eq; simp [buf, Nat.add_mod]]
    split
    · rename_i hodd
      obtain ⟨hc'_le, hd_val, hd_eq, hc'_hi⟩ := naf5_odd_props hbuf_lt (vt_and1_ne_zero.mp hodd)
      obtain ⟨hdig, hcar⟩ := vt_naf5_v5_step hbuf_lt
      obtain ⟨hds'_len, hds'_val, hds'_zero⟩ := naf_set_props hds_len hpos hd_val hds_val hds_zero
      have hinv' := vt_naf_odd_inv (w := 5) hpos hds_len hds_zero hinv (by simpa [buf] using hd_eq)
      prog_enter; prog_steps_block
      simp only [vt_tr8_ze64_u32, vt_ule_sub_ne_eq_ult, vt_not_ule_eq_ult, vt_not_ult_eq_ule]
      rw [hdig, hcar, vt_list_take_cons_drop_eq_set ds pos _ (by omega)]; split
      · rename_i hlt251
        have hpos251 : pos < 251 := by simpa [BitVec.ult, Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64)] using hlt251
        prog_enter; prog_steps 2
        exact Entails.trans (vt_naf_inv_intro (by omega) hc'_le hds'_len hds'_val (fun j hj1 hj2 => hds'_zero j (by omega) hj2)
          hinv' (by simp [vtNaf5Args, BitVec.ofNat_add])) (ih (256 - (pos + 5)) _ (by omega))
      · rename_i hge251
        have hpos251 : 251 ≤ pos := Nat.le_of_not_lt (by simpa [BitVec.ult, Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64)] using hge251)
        exact hcont _ hds'_len hds'_val (naf_odd_exit_eval ha_lt (by omega) (by decide) (by decide) hcarry hinv' hc'_hi)
    · rename_i heven
      have heven_div : (leBytesToNat v.aBytes / 2 ^ pos + carry) % 2 = 0 := by have : ¬ buf % 2 = 1 := fun h => heven (vt_and1_ne_zero.mpr h); omega
      prog_enter; prog_steps_block; rw [vt_sub_ne_zero_iff]; split
      · rename_i hne256
        exact Entails.trans (vt_naf_inv_intro (vt_bv64_add1_ne_256 hpos hne256) hcarry hds_len hds_val (fun j hj1 hj2 => hds_zero j (by omega) hj2)
          (vt_naf_even_inv hcarry heven_div hinv) (by simp only [vtNaf5Args, BitVec.ofNat_add, List.cons.injEq, Val.int.injEq, and_true, true_and]; exact heq_of_eq (by bv_omega)))
          (ih (256 - (pos + 1)) _ (by omega))
      · rename_i heq256; have hpos255 := vt_bv64_add1_eq_256 hpos heq256; subst hpos255
        prog_enter; prog_steps 1; exact hcont ds hds_len hds_val (vt_naf_even_exit_eval ha_lt hcarry heven_div hinv)
  dsimp only [vtNaf5Args]; prog_enter; prog_steps_block
  refine vt_words5_load_at (bs := v.aBytes) (q := pos / 64) (by omega) (by simp [ProofLib.V4.envGet, addr_off_word_pos hpos]) (by sep_perm) ?_
  prog_steps_block; rw [vt_not_ule_eq_ult]; split
  · rename_i hult; have hlt59 : pos % 64 < 59 := by rw [← vt_and63_toNat]; simpa [BitVec.ult] using hult
    prog_enter; prog_steps_block; exact Entails.trans (by sep_perm) (hblk4 _ fun b hb => extract_single_word_bits ha_len ha_lt pos 5 hpos (by omega) b hb)
  · rename_i hult; have hge59 : 59 ≤ pos % 64 := Nat.le_of_not_lt (by rw [← vt_and63_toNat]; simpa [BitVec.ult] using hult)
    prog_enter; prog_steps_block
    refine vt_words5_load_at (bs := v.aBytes) (q := pos / 64 + 1) (by omega)
      (by simp only [ProofLib.V4.envGet, ProofLib.V4.Val.as64, addr_off_word_pos hpos]; exact vt_words5_seam_addr pos) (by sep_perm) ?_
    prog_steps_block; prog_enter; prog_steps_block; exact Entails.trans (by sep_perm) (hblk4 _ fun b hb => extract_seam_word_bits ha_len ha_lt pos hpos (by omega) b (by omega))

private abbrev vtNaf8Args (ab : AllocaId → BitVec 64) (v : VtIn) (pos carry : Nat) : List Val :=
  [.int .w64 (BitVec.ofNat 64 pos), .int .w64 v.ptPtr, .int .w64 (BitVec.ofNat 64 carry), .int .w64 (ab 0 + 528#64),
   .int .w64 (ab 0 + 272#64), .int .w64 (0#64 - BitVec.ofNat 64 pos), .int .w64 (ab 0 + 1808#64), .int .w64 (ab 0 + 2272#64)]

private theorem vt_naf8_reaches (R : SepProp) (hb_len : v.bBytes.length = 32) (hb_lt : leBytesToNat v.bBytes < 2 ^ 255)
    (hcont : ∀ bNaf : List (BitVec 8), bNaf.length = 256 → (∀ j < 256, ValidNafDigit 128 (bNaf.getD j 0#8)) → nafEval bNaf = (leBytesToNat v.bBytes : Int) →
      (ptsTo (ab 0 + 272#64) .full bNaf ∗ vtWords5 ab v.bBytes ∗ R) ⊢ vtWp 16 [.int .w64 v.ptPtr, .int .w64 (ab 0 + 1808#64), .int .w64 (ab 0 + 2272#64)]) :
    (ptsTo (ab 0 + 272#64) .full (List.replicate 256 0#8) ∗ vtWords5 ab v.bBytes ∗ R) ⊢ vtWp 10 (vtNaf8Args ab v 0 0) := by
  refine Entails.trans vt_naf_inv_init (?_ : vtNafInv 128 ab v.bBytes (ab 0 + 272#64) (vtNaf8Args ab v) R 256 _ ⊢ _)
  dsimp only [vtCtx, MidBlockCtx.wpBlk]
  refine wpBlockTerm_loop_gen (A := vtArch onExit pl) 10 (vtNafInv 128 ab v.bBytes (ab 0 + 272#64) (vtNaf8Args ab v) R) (fun m args ih => ?_) 256 _
  change vtNafInv 128 ab v.bBytes (ab 0 + 272#64) (vtNaf8Args ab v) R m args ⊢ _; dsimp only [vtNafInv]
  refine AtomSep.sepExists_elim fun pos => AtomSep.sepExists_elim fun carry => AtomSep.sepExists_elim fun ds => AtomSep.pure_sepConj_elim_left ?_
  rintro ⟨rfl, hpos, hcarry, hds_len, hds_val, hds_zero, hinv, rfl⟩
  have hblk12 : ∀ (win : BitVec 64), (∀ b < 8, win.getLsbD b = (leBytesToNat v.bBytes).testBit (pos + b)) →
      (ptsTo (ab 0 + 272#64) .full ds ∗ vtWords5 ab v.bBytes ∗ R) ⊢
        if (((BitVec.ofNat 64 carry + BitVec.zeroExtend 64 (BitVec.truncate 8 win)) &&& 1#64 != 0#64) = true) then
          vtWp 15 [.int .w64 (BitVec.ofNat 64 pos), .int .w64 v.ptPtr, .int .w64 (ab 0 + 528#64), .int .w64 (ab 0 + 272#64),
            .int .w64 (ab 0 + 1808#64), .int .w64 (ab 0 + 2272#64), .int .w64 (BitVec.ofNat 64 carry + BitVec.zeroExtend 64 (BitVec.truncate 8 win))]
        else vtWp 13 (vtNaf8Args ab v pos carry) := fun win hwin => by
    dsimp only [vtCtx, MidBlockCtx.wpBlk, vtNaf8Args]
    let buf := (leBytesToNat v.bBytes / 2 ^ pos) % 256 + carry; have hbuf_lt : buf < 257 := by omega
    rw [show BitVec.ofNat 64 carry + BitVec.zeroExtend 64 (BitVec.truncate 8 win) = BitVec.ofNat 64 buf by rw [uxtb8_eq_window hwin]; apply BitVec.eq_of_toNat_eq; simp [buf, Nat.add_comm, Nat.add_mod]]
    split
    · rename_i hodd
      obtain ⟨hc'_le, hd_val, hd_eq, hc'_hi⟩ := naf8_odd_props hbuf_lt (vt_and1_ne_zero.mp hodd)
      obtain ⟨hdig, hcar⟩ := vt_naf8_v5_step hbuf_lt
      obtain ⟨hds'_len, hds'_val, hds'_zero⟩ := naf_set_props hds_len hpos hd_val hds_val hds_zero
      have hinv' := vt_naf_odd_inv (w := 8) hpos hds_len hds_zero hinv (by simpa [buf] using hd_eq)
      prog_enter; prog_steps_block
      simp only [vt_ule_sub_ne_eq_ult, vt_not_ule_eq_ult, vt_not_ult_eq_ule]
      rw [hdig, hcar, vt_list_take_cons_drop_eq_set ds pos _ (by omega)]; split
      · rename_i hlt248
        have hpos248 : pos < 248 := by simpa [BitVec.ult, Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64)] using hlt248
        prog_enter; prog_steps 2
        exact Entails.trans (vt_naf_inv_intro (by omega) hc'_le hds'_len hds'_val (fun j hj1 hj2 => hds'_zero j (by omega) hj2)
          hinv' (by simp [vtNaf8Args, BitVec.ofNat_add])) (ih (256 - (pos + 8)) _ (by omega))
      · rename_i hge248
        have hpos248 : 248 ≤ pos := Nat.le_of_not_lt (by simpa [BitVec.ult, Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64)] using hge248)
        exact hcont _ hds'_len hds'_val (naf_odd_exit_eval hb_lt (by omega) (by decide) (by decide) hcarry hinv' hc'_hi)
    · rename_i heven
      have heven_div : (leBytesToNat v.bBytes / 2 ^ pos + carry) % 2 = 0 := by have : ¬ buf % 2 = 1 := fun h => heven (vt_and1_ne_zero.mpr h); omega
      prog_enter; prog_steps_block; rw [vt_sub_ne_zero_iff]; split
      · rename_i hne256
        exact Entails.trans (vt_naf_inv_intro (vt_bv64_add1_ne_256 hpos hne256) hcarry hds_len hds_val (fun j hj1 hj2 => hds_zero j (by omega) hj2)
          (vt_naf_even_inv hcarry heven_div hinv) (by simp only [vtNaf8Args, BitVec.ofNat_add, List.cons.injEq, Val.int.injEq, and_true, true_and]; exact heq_of_eq (by bv_omega)))
          (ih (256 - (pos + 1)) _ (by omega))
      · rename_i heq256; have hpos255 := vt_bv64_add1_eq_256 hpos heq256; subst hpos255
        prog_enter; prog_steps 1; exact hcont ds hds_len hds_val (vt_naf_even_exit_eval hb_lt hcarry heven_div hinv)
  dsimp only [vtNaf8Args]; prog_enter; prog_steps_block
  refine vt_words5_load_at (bs := v.bBytes) (q := pos / 64) (by omega) (by simp [ProofLib.V4.envGet, addr_off_word_pos hpos]) (by sep_perm) ?_
  prog_steps_block; rw [vt_not_ule_eq_ult]; split
  · rename_i hult; have hlt56 : pos % 64 < 56 := by rw [← vt_and63_toNat]; simpa [BitVec.ult] using hult
    prog_enter; prog_steps_block; exact Entails.trans (by sep_perm) (hblk12 _ fun b hb => extract_single_word_bits hb_len hb_lt pos 8 hpos (by omega) b hb)
  · rename_i hult; have hge56 : 56 ≤ pos % 64 := Nat.le_of_not_lt (by rw [← vt_and63_toNat]; simpa [BitVec.ult] using hult)
    prog_enter; prog_steps_block
    refine vt_words5_load_at (bs := v.bBytes) (q := pos / 64 + 1) (by omega)
      (by simp only [ProofLib.V4.envGet, ProofLib.V4.Val.as64, addr_off_word_pos hpos]; exact vt_words5_seam_addr pos) (by sep_perm) ?_
    prog_steps_block; prog_enter; prog_steps_block; exact Entails.trans (by sep_perm) (hblk12 _ fun b hb => extract_seam_word_bits hb_len hb_lt pos hpos (by omega) b hb)

private def vtScanTopInv (ab : AllocaId → BitVec 64) (ptPtr : BitVec 64) (aNaf bNaf : List (BitVec 8)) (R : SepProp) : Nat → List Val → SepProp :=
  fun idx args => ⌜idx < 256 ∧ (∀ j, idx < j → j < 256 → aNaf.getD j 0#8 = 0#8) ∧ (∀ j, idx < j → j < 256 → bNaf.getD j 0#8 = 0#8) ∧
      args = [.int .w64 (ab 0 + 16#64), .int .w64 ptPtr, .int .w64 (ab 0 + 272#64), .int .w64 (BitVec.ofNat 64 idx),
        .int .w64 (ab 0 + 1808#64), .int .w64 (ab 0 + 2272#64)]⌝ ∗ ptsTo (ab 0 + 16#64) .full aNaf ∗ ptsTo (ab 0 + 272#64) .full bNaf ∗ R

private theorem vt_scan_top_reaches {aNaf bNaf : List (BitVec 8)} (R : SepProp) (haNaf_len : aNaf.length = 256) (hbNaf_len : bNaf.length = 256)
    (hcont : ∀ topIdx : Nat, topIdx < 256 → (∀ j, topIdx < j → j < 256 → aNaf.getD j 0#8 = 0#8) → (∀ j, topIdx < j → j < 256 → bNaf.getD j 0#8 = 0#8) →
      (ptsTo (ab 0 + 16#64) .full aNaf ∗ ptsTo (ab 0 + 272#64) .full bNaf ∗ R) ⊢
        vtWp 20 [.int .w64 v.ptPtr, .int .w64 (ab 0 + 1808#64), .int .w64 (ab 0 + 2272#64), .int .w64 (BitVec.ofNat 64 topIdx)]) :
    (ptsTo (ab 0 + 16#64) .full aNaf ∗ ptsTo (ab 0 + 272#64) .full bNaf ∗ R) ⊢
      vtWp 17 [.int .w64 (ab 0 + 16#64), .int .w64 v.ptPtr, .int .w64 (ab 0 + 272#64), .int .w64 255#64, .int .w64 (ab 0 + 1808#64), .int .w64 (ab 0 + 2272#64)] := by
  refine Entails.trans (AtomSep.pure_sepConj_intro_left ⟨by decide, fun _ _ _ => by omega, fun _ _ _ => by omega, rfl⟩ Entails.rfl)
    (?_ : vtScanTopInv ab v.ptPtr aNaf bNaf R 255 _ ⊢ _)
  dsimp only [vtCtx, MidBlockCtx.wpBlk]
  refine wpBlockTerm_loop_gen (A := vtArch onExit pl) 17 (vtScanTopInv ab v.ptPtr aNaf bNaf R) (fun idx args ih => ?_) 255 _
  change vtScanTopInv ab v.ptPtr aNaf bNaf R idx args ⊢ _; dsimp only [vtScanTopInv]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hidx, ha_hi, hb_hi, hargs⟩ => ?_; subst hargs
  prog_enter; prog_steps_block; split
  · exact hcont idx hidx ha_hi hb_hi
  · rename_i hzA; have ha_idx : aNaf.getD idx 0#8 = 0#8 := naf_byte_eq_zero_of_zext32 (by omega) (by simpa using hzA)
    prog_enter; prog_steps_block; split
    · rename_i hzero; have hidx0 := vt_bv64_eq0 hidx hzero; subst hidx0; exact hcont 0 (by decide) ha_hi hb_hi
    · rename_i hnz; have hidx_pos : 0 < idx := Nat.pos_of_ne_zero fun h0 => hnz (by subst h0; decide)
      prog_enter; prog_steps_block; split
      · rename_i hzB; have hb_idx : bNaf.getD idx 0#8 = 0#8 := naf_byte_eq_zero_of_zext32 (by omega) (by simpa using hzB)
        refine Entails.trans ?_ (ih (idx - 1) _ (by omega)); dsimp only [vtScanTopInv]
        exact AtomSep.pure_sepConj_intro_left ⟨by omega, fun j hj1 hj2 => if h : j = idx then h ▸ ha_idx else ha_hi j (by omega) hj2,
          fun j hj1 hj2 => if h : j = idx then h ▸ hb_idx else hb_hi j (by omega) hj2, by simp [vt_bv64_sub1 hidx_pos hidx]⟩ Entails.rfl
      · exact hcont idx hidx ha_hi hb_hi

/-! ## 3. Straus Main Loop (`BLK 21..35`) -/

private abbrev vtSCont (oddAddr : BitVec 64) (idx : Nat) (Q : EdPoint) (R : SepProp) : Prop :=
  (idx = 0 → ∀ rNew : Proj51Point, Proj51Valid rNew Q → ((|==> ptsToUninit (ab 0 + 1936#64) 160) ∗ (|==> ptsToUninit (ab 0 + 2096#64) 160) ∗ ptsTo (ab 0 + 1808#64) .full (proj51Bytes rNew) ∗ R) ⊢ vtWp 36 []) ∧
  (0 < idx → ∀ rNew : Proj51Point, Proj51Valid rNew Q → ((|==> ptsToUninit (ab 0 + 1936#64) 160) ∗ (|==> ptsToUninit (ab 0 + 2096#64) 160) ∗ ptsTo (ab 0 + 1808#64) .full (proj51Bytes rNew) ∗ R) ⊢ vtWp 21 (vtSArgs ab oddAddr (idx - 1)))

private theorem vtSCont_mono {oddAddr : BitVec 64} {idx : Nat} {Q : EdPoint} {R R' : SepProp}
    (hR : R' ⊢ R) (hc : vtSCont (onExit := onExit) (pl := pl) (ab := ab) (v := v) oddAddr idx Q R) :
    vtSCont (onExit := onExit) (pl := pl) (ab := ab) (v := v) oddAddr idx Q R' :=
  ⟨fun h0 rN hrN => Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl hR))) (hc.1 h0 rN hrN),
   fun hp rN hrN => Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl hR))) (hc.2 hp rN hrN)⟩

private theorem vt_straus_blk34_proj {c : Completed51Point} {rPt : Proj51Point} {Q : EdPoint} {oddAddr : BitVec 64} {idx : Nat}
    (R : SepProp) (hab : (ab 0).toNat + 2272 ≤ 2 ^ 64) (hc : Completed51Valid c Q) (hidx : idx < 256)
    (hCont : vtSCont (onExit := onExit) (pl := pl) (ab := ab) (v := v) oddAddr idx Q R) :
    (ptsTo (ab 0 + 1936#64) .full (completed51Bytes c) ∗ (|==> ptsToUninit (ab 0 + 2096#64) 160) ∗
      ptsTo (ab 0 + 1808#64) .full (proj51Bytes rPt) ∗ R) ⊢ vtWp 34 (vtSArgs ab oddAddr idx) := by
  dsimp only [vtCtx, MidBlockCtx.wpBlk, vtSArgs] at hCont ⊢
  obtain ⟨hcX, hcY, hcZ, hcT⟩ := completed51Valid_wide hc
  rw [ptsTo_completed51_fields, vt_uninit_160_split4 (ab 0 + 2096#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter; prog_steps_block
  refine vt_wpOps_call_fe51Mul_bupd (dqA := .full) (dqB := .full) hcX hcT (slot_bnd_of_le hab (off := 2096) (by omega))
    (slot_bnd_of_le hab (off := 1936) (by omega)) (slot_bnd_of_le hab (off := 2056) (by omega)) (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet])
    (Entails.trans (by sep_perm : _ ⊢ (|==> (ptsToUninit (ab 0 + 2096#64) 40 ∗ ptsToUninit (ab 0 + 2136#64) 40 ∗ ptsToUninit (ab 0 + 2176#64) 40 ∗ ptsToUninit (ab 0 + 2216#64) 40)) ∗ _)
      (vt_bupd_pull (Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 1808#64) .full (proj51Bytes rPt) ∗ _)
        (Entails.trans (AtomSep.sepConj_mono_left _ (bupd_uninit _ _ _ (length_proj51Bytes rPt)))
          (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_perm))))))) fun rX hrXt hrX_fp => ?_
  prog_steps_block
  refine vt_wpOps_call_fe51Mul (dqA := .full) (dqB := .full) hcY hcZ (slot_bnd_of_le hab (off := 2136) (by omega)) (slot_bnd_of_le hab (off := 1976) (by omega))
    (slot_bnd_of_le hab (off := 2016) (by omega)) (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) (by sep_perm) fun rY hrYt hrY_fp => ?_
  prog_steps_block
  refine vt_wpOps_call_fe51Mul (dqA := .full) (dqB := .full) hcZ hcT (slot_bnd_of_le hab (off := 2176) (by omega)) (slot_bnd_of_le hab (off := 2016) (by omega))
    (slot_bnd_of_le hab (off := 2056) (by omega)) (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) (by sep_perm) fun rZ hrZt hrZ_fp => ?_
  let rNew : Proj51Point := ⟨rX, rY, rZ⟩
  have hrNew_val : Proj51Valid rNew Q := completed51_as_proj51_valid hc hrXt hrX_fp hrYt hrY_fp hrZt hrZ_fp
  refine Entails.trans (by rw [ptsTo_proj51_fields, ptsTo_completed51_fields]; simp only [BitVec.add_assoc, BitVec.reduceAdd, rNew]; sep_perm :
    _ ⊢ ptsTo (ab 0 + 2096#64) .full (proj51Bytes rNew) ∗ ptsToUninit (ab 0 + 1808#64) 120 ∗ ptsTo (ab 0 + 1936#64) .full (completed51Bytes c) ∗ ptsToUninit (ab 0 + 2216#64) 40 ∗ R) ?_
  rw [proj51Bytes_ptsTo16_eq (ab 0 + 2096#64) .full rNew, show ptsToUninit (ab 0 + 1808#64) 120 = ptsToUninit (ab 0 + 1808#64) (16 + (16 + (16 + (16 + (16 + (16 + (16 + 8))))))) from rfl]
  iterate 7 (rw [AtomSep.ptsToUninit_add (by omega)]); simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block 1; refine vt_wpOps_load_le128 .full (rNew.Y.l4 ++ rNew.Y.l3) (by simp [ProofLib.V4.envGet]; rfl) (by sep_perm) ?_
  prog_steps_block 1; refine vt_wpOps_load_le128 .full (rNew.Z.l1 ++ rNew.Z.l0) (by simp [ProofLib.V4.envGet]; rfl) (by sep_perm) ?_
  prog_steps_block 1; refine vt_wpOps_load_le128 .full (rNew.Z.l3 ++ rNew.Z.l2) (by simp [ProofLib.V4.envGet]; rfl) (by sep_perm) ?_
  prog_steps_block 9; refine vt_wpOps_load_le128 .full (rNew.X.l1 ++ rNew.X.l0) (by simp [ProofLib.V4.envGet]; rfl) (by sep_perm) ?_
  prog_steps_block 1; refine vt_wpOps_load_le128 .full (rNew.X.l3 ++ rNew.X.l2) (by simp [ProofLib.V4.envGet]; rfl) (by sep_perm) ?_
  prog_steps_block 5; refine vt_wpOps_load_le128 .full (rNew.Y.l0 ++ rNew.X.l4) (by simp [ProofLib.V4.envGet]; rfl) (by sep_perm) ?_
  prog_steps_block 1; refine vt_wpOps_load_le128 .full (rNew.Y.l2 ++ rNew.Y.l1) (by simp [ProofLib.V4.envGet]; rfl) (by sep_perm) ?_
  prog_steps_block
  refine Entails.trans ?_ (by
    split
    · rename_i hzero; exact hCont.1 (vt_bv64_eq0 hidx hzero) rNew hrNew_val
    · rename_i hnz; have hidx_pos : 0 < idx := Nat.pos_of_ne_zero fun h0 => hnz (by subst h0; decide)
      prog_enter; prog_steps 2; rw [vt_bv64_sub1 hidx_pos hidx]; exact hCont.2 hidx_pos rNew hrNew_val :
    ((|==> ptsToUninit (ab 0 + 1936#64) 160) ∗ (|==> ptsToUninit (ab 0 + 2096#64) 160) ∗ ptsTo (ab 0 + 1808#64) .full (proj51Bytes rNew) ∗ R) ⊢ _)
  have h2096_u : (ptsTo (ab 0 + 2096#64) .full (proj51Bytes rNew) ∗ ptsToUninit (ab 0 + 2216#64) 40) ⊢ |==> ptsToUninit (ab 0 + 2096#64) 160 := by
    rw [show (160 : Nat) = 120 + 40 from rfl, AtomSep.ptsToUninit_add (by omega)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
  refine Entails.trans ?_ (AtomSep.sepConj_mono (bupd_uninit _ _ _ (vt_length_completed51Bytes c)) (AtomSep.sepConj_mono h2096_u Entails.rfl))
  rw [proj51Bytes_ptsTo16_eq (ab 0 + 1808#64) .full rNew, proj51Bytes_ptsTo16_eq (ab 0 + 2096#64) .full rNew]
  simp only [ProofLib.V4.Tactics.val_encodeLE_w128, ProofLib.V4.Tactics.val_encodeLE_w64, BitVec.add_assoc, BitVec.reduceAdd, ptsToU64]; sep_perm

private theorem vt_wpOps_completed_to_ed51 {rest : List ProofLib.V4.Op} {env : List Val} {P R : SepProp} {kCont : List Val → SepProp}
    {c : Completed51Point} {Q : EdPoint} {v0 v2 v3 v6 v7 v8 v9 v10 : BitVec 64} (hab : (ab 0).toNat + 2272 ≤ 2 ^ 64) (hc : Completed51Valid c Q)
    (henv : env = [.int .w64 (ab 0 + 2056#64), .int .w64 120#64, .int .w64 (ab 0 + 1936#64), .int .w64 (ab 0 + 2096#64), .int .w64 176#64,
      .int .w64 v10, .int .w64 v9, .int .w64 v8, .int .w64 v7, .int .w64 v6, .int .w64 (ab 0 + 2096#64), .int .w64 (ab 0 + 1936#64), .int .w64 v3, .int .w64 v2, .int .w64 (ab 0 + 2272#64), .int .w64 v0])
    (hent : P ⊢ ptsTo (ab 0 + 1936#64) .full (completed51Bytes c) ∗ (|==> ptsToUninit (ab 0 + 2096#64) 160) ∗ R)
    (hnext : ∀ ed : Ed51Point, Ed51Valid ed Q → (ptsTo (ab 0 + 1936#64) .full (completed51Bytes c) ∗ ptsTo (ab 0 + 2096#64) .full (ed51Bytes ed) ∗ R) ⊢ wpOp rest
        (.int .w64 (ab 0 + 1976#64) :: .int .w64 40#64 :: .int .w64 (ab 0 + 1936#64) :: .int .w64 (ab 0 + 2216#64) :: .int .w64 120#64 :: .int .w64 (ab 0 + 2056#64) ::
         .int .w64 120#64 :: .int .w64 (ab 0 + 2016#64) :: .int .w64 80#64 :: .int .w64 (ab 0 + 2176#64) :: .int .w64 80#64 :: .int .w64 (ab 0 + 2016#64) ::
         .int .w64 80#64 :: .int .w64 (ab 0 + 1976#64) :: .int .w64 40#64 :: .int .w64 (ab 0 + 2136#64) :: .int .w64 40#64 :: env) kCont) :
    P ⊢ wpOp ([.call 4 2 [2, 0, 3], .pure (.const .w64 40#64) [], .pure (.bin .add .w64) [11, 0], .pure (.const .w64 40#64) [], .pure (.bin .add .w64) [14, 0],
      .pure (.const .w64 80#64) [], .pure (.bin .add .w64) [16, 0], .call 4 2 [2, 0, 4], .pure (.const .w64 80#64) [], .pure (.bin .add .w64) [17, 0],
      .pure (.const .w64 80#64) [], .pure (.bin .add .w64) [20, 0], .pure (.const .w64 120#64) [], .pure (.bin .add .w64) [22, 0], .call 4 2 [2, 0, 4],
      .pure (.const .w64 120#64) [], .pure (.bin .add .w64) [23, 0], .pure (.allocaAddr 0 1936) [], .pure (.const .w64 40#64) [], .pure (.bin .add .w64) [27, 0], .call 4 2 [2, 0, 3]] ++ rest) env kCont := by
  subst henv; refine Entails.trans hent ?_; obtain ⟨hcX, hcY, hcZ, hcT⟩ := completed51Valid_wide hc
  rw [ptsTo_completed51_fields, vt_uninit_160_split4 (ab 0 + 2096#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd, List.cons_append, List.nil_append]
  refine vt_wpOps_call_fe51Mul_bupd (dqA := .full) (dqB := .full) hcX hcT (slot_bnd_of_le hab (off := 2096) (by omega)) (slot_bnd_of_le hab (off := 1936) (by omega))
    (slot_bnd_of_le hab (off := 2056) (by omega)) (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet])
    (Entails.trans (by sep_perm : _ ⊢ (|==> (ptsToUninit (ab 0 + 2096#64) 40 ∗ ptsToUninit (ab 0 + 2136#64) 40 ∗ ptsToUninit (ab 0 + 2176#64) 40 ∗ ptsToUninit (ab 0 + 2216#64) 40)) ∗ _)
      (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_perm)))) fun eX heXt heX_fp => ?_
  prog_steps_block
  refine vt_wpOps_call_fe51Mul (dqA := .full) (dqB := .full) hcY hcZ (slot_bnd_of_le hab (off := 2136) (by omega)) (slot_bnd_of_le hab (off := 1976) (by omega))
    (slot_bnd_of_le hab (off := 2016) (by omega)) (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) (by sep_perm) fun eY heYt heY_fp => ?_
  prog_steps_block
  refine vt_wpOps_call_fe51Mul (dqA := .full) (dqB := .full) hcZ hcT (slot_bnd_of_le hab (off := 2176) (by omega)) (slot_bnd_of_le hab (off := 2016) (by omega))
    (slot_bnd_of_le hab (off := 2056) (by omega)) (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) (by sep_perm) fun eZ heZt heZ_fp => ?_
  prog_steps_block
  refine vt_wpOps_call_fe51Mul (dqA := .full) (dqB := .full) hcX hcY (slot_bnd_of_le hab (off := 2216) (by omega)) (slot_bnd_of_le hab (off := 1936) (by omega))
    (slot_bnd_of_le hab (off := 1976) (by omega)) (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) (by sep_perm) fun eT heTt heT_fp => ?_
  let ed : Ed51Point := ⟨eX, eY, eZ, eT⟩
  refine Entails.trans ?_ (hnext ed (completed51_as_ed51_valid hc heXt heX_fp heYt heY_fp heZt heZ_fp heTt heT_fp))
  rw [ptsTo_ed51_fields, ptsTo_completed51_fields]; simp only [BitVec.add_assoc, BitVec.reduceAdd, ed]; sep_perm

private theorem vt_getElem_eq_getD {xs : List (BitVec 8)} {i : Nat} (hi : i < xs.length) : xs[i]'hi = xs.getD i 0#8 := by simp [List.getD_eq_getElem?_getD, hi]
private theorem vt_ite_true {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by simp [h]
private theorem vt_ite_false {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := by simp [h]

private theorem vt_evalOvfPred_subS_zero (s : BitVec 32) :
    ProofLib.V4.evalOvfPred ProofLib.V4.OvfPred.subS ProofLib.V4.W.w32 s 0#32 = false := by
  dsimp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits]
  have hlo := s.le_toInt
  have hhi := s.toInt_lt
  simp only [BitVec.toInt_zero, Int.sub_zero, decide_eq_false_iff_not, not_or, Int.not_lt]
  constructor <;> omega

private def vtSignTag (d : BitVec 8) : BitVec 32 :=
  let s := BitVec.truncate 32 (BitVec.signExtend 64 d)
  (if (!s.slt 0#32) = true then
    if (!(!s == 0#32 && !s.slt 0#32)) = true then 0#32 else 1#32
   else 4294967295#32) &&& 255#32

private theorem vt_signTag_cases (d : BitVec 8) :
    (d = 0#8 ∧ vtSignTag d = 0#32) ∨ (0 < d.toInt ∧ vtSignTag d = 1#32) ∨ (d.toInt < 0 ∧ vtSignTag d = 255#32) := by
  revert d; exact EdwardsMulMath.bv8_forall_256 _ (by decide)

private theorem vt_signTag_zero_or_nz (d : BitVec 8) :
    (d = 0#8 ∧ vtSignTag d = 0#32) ∨ (d ≠ 0#8 ∧ (vtSignTag d != 0#32) = true ∧ (vtSignTag d == 0#32) = false) := by
  revert d; exact EdwardsMulMath.bv8_forall_256 _ (by decide)

private theorem vt_naf5_pos (d : BitVec 8) (hv : ValidNafDigit 16 d) (hp : 0 < d.toInt) :
    let j := (d.toNat - 1) / 2
    j < 8 ∧ ((2 * j + 1 : Nat) : Int) = d.toInt ∧ (16#32).ule (BitVec.truncate 32 (BitVec.signExtend 64 d)) = false ∧ (BitVec.signExtend 64 d >>> 1) = BitVec.ofNat 64 j := by
  revert hv hp; revert d; exact EdwardsMulMath.bv8_forall_256 _ (by decide)

private theorem vt_naf5_neg (d : BitVec 8) (hv : ValidNafDigit 16 d) (hn : d.toInt < 0) :
    let j := ((-d.toInt).toNat - 1) / 2
    j < 8 ∧ -((2 * j + 1 : Nat) : Int) = d.toInt ∧ (16#32).ule (0#32 - BitVec.truncate 32 (BitVec.signExtend 64 d) &&& 255#32) = false ∧
    ((BitVec.zeroExtend 64 (0#32 - BitVec.truncate 32 (BitVec.signExtend 64 d)) <<< 56).sshiftRight 56 >>> 1) = BitVec.ofNat 64 j := by
  revert hv hn; revert d; exact EdwardsMulMath.bv8_forall_256 _ (by decide)

private theorem vt_naf8_pos (d : BitVec 8) (hv : ValidNafDigit 128 d) (hp : 0 < d.toInt) :
    let j := (d.toNat - 1) / 2
    j < 64 ∧ ((2 * j + 1 : Nat) : Int) = d.toInt ∧ (BitVec.signExtend 64 d &&& 2147483648#64 != 0#64) = false ∧ (BitVec.signExtend 64 d >>> 1) = BitVec.ofNat 64 j := by
  revert hv hp; revert d; exact EdwardsMulMath.bv8_forall_256 _ (by decide)

private theorem vt_naf8_neg (d : BitVec 8) (hv : ValidNafDigit 128 d) (hn : d.toInt < 0) :
    let j := ((-d.toInt).toNat - 1) / 2
    j < 64 ∧ -((2 * j + 1 : Nat) : Int) = d.toInt ∧ (BitVec.zeroExtend 64 (0#32 - BitVec.truncate 32 (BitVec.signExtend 64 d)) &&& 128#64 != 0#64) = false ∧
    ((BitVec.zeroExtend 64 (0#32 - BitVec.truncate 32 (BitVec.signExtend 64 d)) <<< 56).sshiftRight 56 >>> 1) = BitVec.ofNat 64 j := by
  revert hv hn; revert d; exact EdwardsMulMath.bv8_forall_256 _ (by decide)

private theorem vt_straus_blk29_b_step {c : Completed51Point} {rPt : Proj51Point} {zA zB : Int} {oddNs : List AffineNiels51} {oddAddr : BitVec 64} {idx : Nat} {dB : BitVec 8} (R : SepProp)
    (hab : (ab 0).toNat + 2272 ≤ 2 ^ 64) (hodd_bnd : oddAddr.toNat + 7680 ≤ 2 ^ 64) (honP : edOnCurve v.P = true) (hodd : AffineNielsNafTable64 oddNs edBasepoint)
    (hidx : idx < 256) (hdB_val : ValidNafDigit 128 dB) (hdB_nz : dB ≠ 0#8) (hc : Completed51Valid c (edAdd (edZSmul zA v.P) (edZSmul zB edBasepoint)))
    (hCont : vtSCont (onExit := onExit) (pl := pl) (ab := ab) (v := v) oddAddr idx (edAdd (edZSmul zA v.P) (edZSmul (dB.toInt + zB) edBasepoint))
      (ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗ R)) :
    (ptsTo (ab 0 + 1936#64) .full (completed51Bytes c) ∗ (|==> ptsToUninit (ab 0 + 2096#64) 160) ∗
      ptsTo (ab 0 + 1808#64) .full (proj51Bytes rPt) ∗ ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗ R) ⊢
      vtWp 29 (.int .w64 (BitVec.zeroExtend 64 (vtSignTag dB)) :: vtSArgs ab oddAddr idx ++ [.int .w64 (dB.signExtend 64)]) := by
  dsimp only [vtCtx, MidBlockCtx.wpBlk, vtSArgs, List.cons_append, List.nil_append]
  rcases vt_signTag_cases dB with ⟨h0, _⟩ | ⟨hpos, htag⟩ | ⟨hneg, htag⟩
  · exact absurd h0 hdB_nz
  · rw [htag]; obtain ⟨hj, hdj, hnob, hsh⟩ := vt_naf8_pos dB hdB_val hpos
    prog_enter; prog_steps_block; prog_enter; prog_steps_block; refine vt_wpOps_completed_to_ed51 hab hc rfl Entails.rfl fun ed hed => ?_
    prog_steps_block; rw [hnob, hsh, vt_ite_false (by decide)]; prog_enter; prog_steps_block
    refine vt_wpOps_call_b_op false (c := c) (R := ptsTo (ab 0 + 1808#64) .full (proj51Bytes rPt) ∗ R) hab hodd_bnd hed hodd hj
      (by simp only [ProofLib.V4.envGetList, BitVec.ofNat_mul]; rfl) (by sep_perm) fun c' hc' => ?_
    rw [straus_b_step false zA zB _ dB honP (by omega) hdj] at hc'; prog_steps 1
    exact Entails.trans (by sep_perm) (vt_straus_blk34_proj (rPt := rPt) _ hab hc' hidx hCont)
  · rw [htag]; obtain ⟨hj, hdj, hnob, hsh⟩ := vt_naf8_neg dB hdB_val hneg
    prog_enter; prog_steps_block; prog_enter; prog_steps_block; refine vt_wpOps_completed_to_ed51 hab hc rfl Entails.rfl fun ed hed => ?_
    prog_steps_block; rw [hnob, hsh, vt_ite_false (by decide)]; prog_enter; prog_steps_block
    refine vt_wpOps_call_b_op true (c := c) (R := ptsTo (ab 0 + 1808#64) .full (proj51Bytes rPt) ∗ R) hab hodd_bnd hed hodd hj
      (by simp only [ProofLib.V4.envGetList, BitVec.ofNat_mul]; rfl) (by sep_perm) fun c' hc' => ?_
    rw [straus_b_step true zA zB _ dB honP (by omega) hdj] at hc'; prog_steps 1
    exact Entails.trans (by sep_perm) (vt_straus_blk34_proj (rPt := rPt) _ hab hc' hidx hCont)

private theorem vt_straus_blk25_b_dispatch {c : Completed51Point} {rPt : Proj51Point} {zA zB : Int} {oddNs : List AffineNiels51} {bNaf : List (BitVec 8)} {oddAddr : BitVec 64} {idx : Nat} (R : SepProp)
    (hab : (ab 0).toNat + 2272 ≤ 2 ^ 64) (hodd_bnd : oddAddr.toNat + 7680 ≤ 2 ^ 64) (honP : edOnCurve v.P = true) (hodd : AffineNielsNafTable64 oddNs edBasepoint)
    (hidx : idx < 256) (hbNaf_len : bNaf.length = 256) (hbNaf_val : ∀ j < 256, ValidNafDigit 128 (bNaf.getD j 0#8)) (hc : Completed51Valid c (edAdd (edZSmul zA v.P) (edZSmul zB edBasepoint)))
    (hCont : vtSCont (onExit := onExit) (pl := pl) (ab := ab) (v := v) oddAddr idx (edAdd (edZSmul zA v.P) (edZSmul ((bNaf.getD idx 0#8).toInt + zB) edBasepoint))
      (ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗ ptsTo (ab 0 + 272#64) .full bNaf ∗ R)) :
    (ptsTo (ab 0 + 1936#64) .full (completed51Bytes c) ∗ (|==> ptsToUninit (ab 0 + 2096#64) 160) ∗ ptsTo (ab 0 + 1808#64) .full (proj51Bytes rPt) ∗
      ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗ ptsTo (ab 0 + 272#64) .full bNaf ∗ R) ⊢ vtWp 25 (vtSArgs ab oddAddr idx) := by
  dsimp only [vtCtx, MidBlockCtx.wpBlk, vtSArgs]; prog_enter; prog_steps_block; rw [vt_getElem_eq_getD (by omega), vt_evalOvfPred_subS_zero, Bool.bne_false]
  change _ ⊢ if ((vtSignTag (bNaf.getD idx 0#8) != 0#32) = true) then _ else _
  rcases vt_signTag_zero_or_nz (bNaf.getD idx 0#8) with ⟨h0, htag⟩ | ⟨hnz, hne, _⟩
  · rw [htag, vt_ite_false (by decide)]; prog_enter; prog_steps 1
    exact Entails.trans (by sep_perm) (vt_straus_blk34_proj (c := c) (rPt := rPt) _ hab (by rw [show (bNaf.getD idx 0#8).toInt + zB = zB by rw [h0]; simp]; exact hc) hidx hCont)
  · rw [hne, vt_ite_true rfl]
    exact Entails.trans (by sep_perm) (vt_straus_blk29_b_step (rPt := rPt) (ptsTo (ab 0 + 272#64) .full bNaf ∗ R) hab hodd_bnd honP hodd hidx (hbNaf_val idx hidx) hnz hc (vtSCont_mono (by sep_perm) hCont))

private def vtStrausInv (ab : AllocaId → BitVec 64) (v : VtIn) (oddAddr : BitVec 64) (ns : List ProjNiels51) (oddNs : List AffineNiels51) (aNaf bNaf : List (BitVec 8)) : Nat → List Val → SepProp :=
  fun idx args => sepExists fun rPt : Proj51Point =>
    ⌜idx < 256 ∧ Proj51Valid rPt (edAdd (edZSmul (nafEval (aNaf.drop (idx + 1))) v.P) (edZSmul (nafEval (bNaf.drop (idx + 1))) edBasepoint)) ∧ args = vtSArgs ab oddAddr idx⌝ ∗
    (|==> ptsToUninit (ab 0 + 1936#64) 160) ∗ (|==> ptsToUninit (ab 0 + 2096#64) 160) ∗ ptsTo (ab 0 + 1808#64) .full (proj51Bytes rPt) ∗
    ptsTo (ab 0 + 528#64) .full (projNielsTableBytes ns) ∗ ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗ ptsTo (ab 0 + 16#64) .full aNaf ∗ ptsTo (ab 0 + 272#64) .full bNaf ∗ vtTail ab v

private theorem vt_straus_reaches {ns : List ProjNiels51} {oddNs : List AffineNiels51} {aNaf bNaf : List (BitVec 8)} {rPt0 : Proj51Point} {topIdx : Nat}
    (hab : (ab 0).toNat + 2272 ≤ 2 ^ 64) (hout_bnd : v.outPtr.toNat + 160 ≤ 2 ^ 64)
    (hodd_bnd : (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.id).toNat + 7680 ≤ 2 ^ 64)
    (ha_lt : leBytesToNat v.aBytes < 2 ^ 255) (hb_lt : leBytesToNat v.bBytes < 2 ^ 255) (honP : edOnCurve v.P = true)
    (hns : ProjNielsNafTable8 ns v.P) (hodd : AffineNielsNafTable64 oddNs edBasepoint) (haNaf_len : aNaf.length = 256) (hbNaf_len : bNaf.length = 256)
    (haNaf_val : ∀ j < 256, ValidNafDigit 16 (aNaf.getD j 0#8)) (hbNaf_val : ∀ j < 256, ValidNafDigit 128 (bNaf.getD j 0#8))
    (haNaf_eval : nafEval aNaf = (leBytesToNat v.aBytes : Int)) (hbNaf_eval : nafEval bNaf = (leBytesToNat v.bBytes : Int)) (htop : topIdx < 256)
    (hr0 : Proj51Valid rPt0 (edAdd (edZSmul (nafEval (aNaf.drop (topIdx + 1))) v.P) (edZSmul (nafEval (bNaf.drop (topIdx + 1))) edBasepoint))) :
    let oddAddr := pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.id
    ((|==> ptsToUninit (ab 0 + 1936#64) 160) ∗ (|==> ptsToUninit (ab 0 + 2096#64) 160) ∗ ptsTo (ab 0 + 1808#64) .full (proj51Bytes rPt0) ∗
      ptsTo (ab 0 + 528#64) .full (projNielsTableBytes ns) ∗ ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗
      ptsTo (ab 0 + 16#64) .full aNaf ∗ ptsTo (ab 0 + 272#64) .full bNaf ∗ vtTail ab v) ⊢ vtWp 21 (vtSArgs ab oddAddr topIdx) := by
  intro oddAddr
  have hloop : ∀ idx args, vtStrausInv ab v oddAddr ns oddNs aNaf bNaf idx args ⊢ vtWp 21 args := by
    dsimp only [vtCtx, MidBlockCtx.wpBlk]
    refine wpBlockTerm_loop_gen (A := vtArch onExit pl) 21 (vtStrausInv ab v oddAddr ns oddNs aNaf bNaf) fun idx args ih => ?_
    change vtStrausInv ab v oddAddr ns oddNs aNaf bNaf idx args ⊢ _; dsimp only [vtStrausInv]
    refine AtomSep.sepExists_elim fun rPt => AtomSep.pure_sepConj_elim_left ?_
    rintro ⟨hidx, hr, rfl⟩
    let zA := nafEval (aNaf.drop (idx + 1)); let zB := nafEval (bNaf.drop (idx + 1))
    have hstepA : nafEval (aNaf.drop idx) = (aNaf.getD idx 0#8).toInt + 2 * zA := nafEval_drop_step aNaf idx (by omega)
    have hstepB : nafEval (bNaf.drop idx) = (bNaf.getD idx 0#8).toInt + 2 * zB := nafEval_drop_step bNaf idx (by omega)
    let R_a := ptsTo (ab 0 + 528#64) .full (projNielsTableBytes ns) ∗ ptsTo (ab 0 + 16#64) .full aNaf ∗ vtTail ab v
    have hCont : vtSCont (onExit := onExit) (pl := pl) (ab := ab) (v := v) oddAddr idx
        (edAdd (edZSmul ((aNaf.getD idx 0#8).toInt + 2 * zA) v.P) (edZSmul ((bNaf.getD idx 0#8).toInt + 2 * zB) edBasepoint))
        (ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗ ptsTo (ab 0 + 272#64) .full bNaf ∗ R_a) :=
      ⟨fun h0 rNew hrNew => by
        rw [← hstepA, ← hstepB, h0, List.drop_zero, List.drop_zero, haNaf_eval, hbNaf_eval,
          edZSmul_eq_edSmul (by omega) honP, edZSmul_eq_edSmul (by omega) edOnCurve_edBasepoint] at hrNew
        exact Entails.trans (by dsimp only [R_a, oddAddr]; sep_perm) (vt_straus_blk36_exit (oddNs := oddNs) haNaf_len hbNaf_len hns hrNew hout_bnd hab),
       fun hp rNew hrNew => by
        refine Entails.trans ?_ (ih (idx - 1) _ (by omega)); dsimp only [vtStrausInv]; refine Entails.trans ?_ (AtomSep.sepExists_intro _ rNew)
        have hidx_eq : idx - 1 + 1 = idx := by omega
        rw [hidx_eq, hstepA, hstepB]; exact AtomSep.pure_sepConj_intro_left ⟨by omega, hrNew, rfl⟩ (by dsimp only [R_a]; sep_perm)⟩
    dsimp only [vtSArgs]; prog_enter; prog_steps_block
    refine vt_wpOps_call_projDouble_bupd (dqIn := .full) hr (slot_bnd_of_le hab (off := 1936) (by omega)) (slot_bnd_of_le hab (off := 1808) (by omega))
      (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet])
      (Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 1936#64) 160) ∗ ptsTo (ab 0 + 1808#64) .full (proj51Bytes rPt) ∗ _) (AtomSep.bupd_frame_r _ _)) fun c hc => ?_
    rw [straus_double_eq zA zB honP] at hc; prog_steps_block; rw [vt_getElem_eq_getD (by omega), vt_evalOvfPred_subS_zero, Bool.bne_false]
    change _ ⊢ if ((vtSignTag (aNaf.getD idx 0#8) == 0#32) = true) then _ else _
    rcases vt_signTag_cases (aNaf.getD idx 0#8) with ⟨h0A, htagA⟩ | ⟨hposA, htagA⟩ | ⟨hnegA, htagA⟩
    · rw [htagA, vt_ite_true (by decide)]
      exact Entails.trans (by dsimp only [R_a]; sep_perm) (vt_straus_blk25_b_dispatch (c := c) (rPt := rPt) R_a hab hodd_bnd honP hodd hidx hbNaf_len hbNaf_val
        (by rw [show (aNaf.getD idx 0#8).toInt + 2 * zA = 2 * zA by rw [h0A]; simp]; exact hc) hCont)
    · rw [htagA, vt_ite_false (by decide)]; dsimp only [vtSignTag] at htagA; rw [htagA]
      obtain ⟨hj, hdj, hnob, hsh⟩ := vt_naf5_pos (aNaf.getD idx 0#8) (haNaf_val idx hidx) hposA
      prog_enter; prog_steps_block; prog_enter; prog_steps_block; refine vt_wpOps_completed_to_ed51 hab hc rfl (by sep_perm) fun ed hed => ?_
      prog_steps_block; rw [hnob, hsh, vt_ite_false (by decide)]; prog_enter; prog_steps_block
      refine vt_wpOps_call_a_op false (c := c) hab hed hns hj (by simp only [ProofLib.V4.envGetList, BitVec.ofNat_mul]; rfl) (by sep_perm) fun c' hc' => ?_
      rw [straus_a_step false (2 * zA) (2 * zB) _ (aNaf.getD idx 0#8) honP (by omega) hdj] at hc'; prog_steps 1
      exact Entails.trans (by dsimp only [R_a]; sep_perm) (vt_straus_blk25_b_dispatch (rPt := rPt) R_a hab hodd_bnd honP hodd hidx hbNaf_len hbNaf_val hc' hCont)
    · rw [htagA, vt_ite_false (by decide)]; dsimp only [vtSignTag] at htagA; rw [htagA]
      obtain ⟨hj, hdj, hnob, hsh⟩ := vt_naf5_neg (aNaf.getD idx 0#8) (haNaf_val idx hidx) hnegA
      prog_enter; prog_steps_block; prog_enter; prog_steps_block; refine vt_wpOps_completed_to_ed51 hab hc rfl (by sep_perm) fun ed hed => ?_
      prog_steps_block; rw [hnob, hsh, vt_ite_false (by decide)]; prog_enter; prog_steps_block
      refine vt_wpOps_call_a_op true (c := c) hab hed hns hj (by simp only [ProofLib.V4.envGetList, BitVec.ofNat_mul]; rfl) (by sep_perm) fun c' hc' => ?_
      rw [straus_a_step true (2 * zA) (2 * zB) _ (aNaf.getD idx 0#8) honP (by omega) hdj] at hc'
      prog_steps_block; rw [vt_getElem_eq_getD (by omega), vt_evalOvfPred_subS_zero, Bool.bne_false]
      change _ ⊢ if ((vtSignTag (bNaf.getD idx 0#8) == 0#32) = true) then _ else _
      rcases vt_signTag_zero_or_nz (bNaf.getD idx 0#8) with ⟨h0B, htagB⟩ | ⟨hnzB, _, heqB⟩
      · rw [htagB, vt_ite_true (by decide)]
        exact Entails.trans (by dsimp only [R_a]; sep_perm) (vt_straus_blk34_proj (c := c') (rPt := rPt) _ hab (by rw [show (bNaf.getD idx 0#8).toInt + 2 * zB = 2 * zB by rw [h0B]; simp]; exact hc') hidx hCont)
      · rw [heqB, vt_ite_false (by decide)]
        exact Entails.trans (by dsimp only [R_a]; sep_perm) (vt_straus_blk29_b_step (rPt := rPt) (ptsTo (ab 0 + 272#64) .full bNaf ∗ R_a) hab hodd_bnd honP hodd hidx (hbNaf_val idx hidx) hnzB hc' (vtSCont_mono (by sep_perm) hCont))
  refine Entails.trans ?_ (hloop topIdx _); dsimp only [vtStrausInv]
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ rPt0); exact AtomSep.pure_sepConj_intro_left ⟨htop, hr0, rfl⟩ Entails.rfl

private theorem vt_words5_of_le128 (ab : AllocaId → BitVec 64) (bs : List (BitVec 8)) :
    (ptsTo (ab 0 + 528#64) .full (Arm64.leBytes128 (Arm64.word64OfBytesLE bs 8 ++ Arm64.word64OfBytesLE bs 0)) ∗
     ptsTo (ab 0 + 544#64) .full (Arm64.leBytes128 (Arm64.word64OfBytesLE bs 24 ++ Arm64.word64OfBytesLE bs 16)) ∗
     ptsTo (ab 0 + 560#64) .full (Arm64.leBytes64 0#64)) = vtWords5 ab bs := by
  dsimp only [vtWords5]; rw [← ptsTo_2u64_le128 (ab 0 + 528#64) .full, ← ptsTo_2u64_le128 (ab 0 + 544#64) .full]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64]; sep_perm

private theorem vt_entry_reaches {oddNs : List AffineNiels51}
    (hpt : Ed51Valid v.pt v.P) (ha_len : v.aBytes.length = 32) (hb_len : v.bBytes.length = 32)
    (ha_lt : leBytesToNat v.aBytes < 2 ^ 255) (hb_lt : leBytesToNat v.bBytes < 2 ^ 255)
    (hout_bnd : v.outPtr.toNat + 160 ≤ 2 ^ 64) (hpt_bnd : v.ptPtr.toNat + 160 ≤ 2 ^ 64)
    (hodd_bnd : (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.id).toNat + 7680 ≤ 2 ^ 64)
    (hodd_val : AffineNielsNafTable64 oddNs edBasepoint) (hab : (ab 0).toNat + 2272 ≤ 2 ^ 64) :
    (ptsToUninit v.outPtr 160 ∗ ptsTo v.aPtr v.dqA v.aBytes ∗ ptsTo v.ptPtr v.dqPt (ed51Bytes v.pt) ∗ ptsTo v.bPtr v.dqB v.bBytes ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.id) .discarded (affineNielsTableBytes oddNs) ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id) .discarded (fe51Bytes fe51One) ∗
      ptsToUninit (ab 0) 2272) ⊢ vtWp 0 [.int .w64 v.outPtr, .int .w64 v.aPtr, .int .w64 v.ptPtr, .int .w64 v.bPtr] := by
  let oddAddr := pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.id
  let oneAddr := pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id
  let F_rest := ptsToUninit (ab 0 + 568#64) 1240 ∗ ptsToUninit (ab 0 + 1808#64) 120 ∗ ptsToUninit (ab 0 + 1936#64) 160 ∗
    ptsToUninit (ab 0 + 2096#64) 160 ∗ ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗
    ptsTo oneAddr .discarded (fe51Bytes fe51One) ∗ vtTail ab v
  dsimp only [vtCtx, MidBlockCtx.wpBlk]; prog_enter
  prog_alloca_split (ab 0) into [8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 256, 16, 16, 8, 1240, 120, 8, 160, 160, 16]
  rw [ptsTo_scalar32_u128_pair v.aPtr v.dqA v.aBytes ha_len]; prog_steps_block; prog_enter; prog_steps_block
  simp only [ProofLib.V4.Tactics.val_encodeLE_w128]
  refine Entails.trans ?_ (vt_naf5_reaches (ptsToUninit (ab 0 + 272#64) 256 ∗ F_rest)
    ha_len ha_lt fun aNaf haNaf_len haNaf_val haNaf_eval => ?_)
  · dsimp only [F_rest, vtTail, ptsToU64]
    rw [← ptsTo_zero256_16le128 (ab 0 + 16#64), ← vt_words5_of_le128, ptsTo_scalar32_u128_pair v.aPtr v.dqA v.aBytes ha_len]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  dsimp only [vtCtx, MidBlockCtx.wpBlk, F_rest, vtTail]
  rw [← vt_words5_of_le128 ab v.aBytes, ptsTo_scalar32_u128_pair v.bPtr v.dqB v.bBytes hb_len,
      show ptsToUninit (ab 0 + 272#64) 256 = ptsToUninit (ab 0 + 272#64) (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 +
        (16 + (16 + (16 + (16 + (16 + (16 + (16 + 16))))))))))))))) from rfl]
  iterate 15 (rw [AtomSep.ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU128]; prog_enter; prog_steps_block 34
  refine vt_wpOps_load_le128 v.dqB (Arm64.word64OfBytesLE v.bBytes 8 ++ Arm64.word64OfBytesLE v.bBytes 0) (by simp [ProofLib.V4.envGet]; rfl) (by sep_perm) ?_; prog_steps_block 1
  refine vt_wpOps_load_le128 v.dqB (Arm64.word64OfBytesLE v.bBytes 24 ++ Arm64.word64OfBytesLE v.bBytes 16) (by simp [ProofLib.V4.envGet]; rfl) (by sep_perm) ?_; prog_steps_block 1
  refine vt_wpOps_store_le128 (Arm64.word64OfBytesLE v.aBytes 8 ++ Arm64.word64OfBytesLE v.aBytes 0) (by simp [ProofLib.V4.envGet]; rfl) (by simp [ProofLib.V4.envGet]; rfl) (by sep_perm) ?_; prog_steps_block 1
  refine vt_wpOps_store_le128 (Arm64.word64OfBytesLE v.aBytes 24 ++ Arm64.word64OfBytesLE v.aBytes 16) (by simp [ProofLib.V4.envGet]; rfl) (by simp [ProofLib.V4.envGet]; rfl) (by sep_perm) ?_
  prog_steps 1; prog_enter; prog_steps 2
  simp only [ProofLib.V4.Tactics.val_encodeLE_w128, ProofLib.V4.Tactics.val_encodeLE_w64]
  refine Entails.trans ?_ (vt_naf8_reaches (ptsTo (ab 0 + 16#64) .full aNaf ∗ F_rest)
    hb_len hb_lt fun bNaf hbNaf_len hbNaf_val hbNaf_eval => ?_)
  · dsimp only [F_rest, vtTail, ptsToU64]
    rw [← ptsTo_zero256_16le128 (ab 0 + 272#64), ← vt_words5_of_le128, ptsTo_scalar32_u128_pair v.bPtr v.dqB v.bBytes hb_len]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU128]; sep_perm
  dsimp only [vtCtx, MidBlockCtx.wpBlk]; prog_enter; prog_steps 2
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 16#64) .full aNaf ∗ ptsTo (ab 0 + 272#64) .full bNaf ∗ _)
    (vt_scan_top_reaches _ haNaf_len hbNaf_len fun topIdx htop ha_hi hb_hi => ?_)
  dsimp only [vtCtx, MidBlockCtx.wpBlk, F_rest, vtTail]; prog_enter; prog_steps_block
  have h528_u : (vtWords5 ab v.bBytes ∗ ptsToUninit (ab 0 + 568#64) 1240) ⊢ |==> ptsToUninit (ab 0 + 528#64) 1280 := by
    rw [show (1280 : Nat) = 32 + (8 + 1240) from rfl]; iterate 2 (rw [AtomSep.ptsToUninit_add (by omega)])
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.trans (AtomSep.sepConj_mono_left _ (vtWords5_bupd_uninit ab v.bBytes))
      (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_perm)))
  refine vt_wpOps_call_nafLookup5From (dqIn := v.dqPt) hpt (slot_bnd_of_le hab (off := 528) (sz := 1280) (by omega)) hpt_bnd
    (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet])
    (Entails.trans (by sep_perm : _ ⊢ (vtWords5 ab v.bBytes ∗ ptsToUninit (ab 0 + 568#64) 1240) ∗ ptsTo v.ptPtr v.dqPt (ed51Bytes v.pt) ∗ _)
      (Entails.trans (AtomSep.sepConj_mono_left _ h528_u) (AtomSep.bupd_frame_r _ _))) fun ns hns => ?_
  rw [show ptsToUninit (ab 0 + 1808#64) 120 =
        ptsToUninit (ab 0 + 1808#64) (16 + (16 + (8 + (16 + (16 + (8 + (16 + (16 + 8)))))))) from rfl]
  iterate 8 (rw [AtomSep.ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd, fe51Bytes_ptsTo16_eq oneAddr .discarded fe51One]
  prog_steps_block 21; prog_steps 1; simp only [ProofLib.V4.Tactics.val_encodeLE_w128, ProofLib.V4.Tactics.val_encodeLE_w64]
  have hr0 : Proj51Valid fe51ProjZero
      (edAdd (edZSmul (nafEval (aNaf.drop (topIdx + 1))) v.P) (edZSmul (nafEval (bNaf.drop (topIdx + 1))) edBasepoint)) := by
    rw [nafEval_drop_all_zero aNaf (topIdx + 1) (fun j hj1 hj2 => ha_hi j (by omega) (by omega)),
      nafEval_drop_all_zero bNaf (topIdx + 1) (fun j hj1 hj2 => hb_hi j (by omega) (by omega))]
    have hzP : edZSmul 0 v.P = edZero := by unfold edZSmul; rfl
    have hzB : edZSmul 0 edBasepoint = edZero := by unfold edZSmul; rfl
    rw [hzP, hzB, edAdd_edZero edOnCurve_edZero]; exact fe51ProjZero_valid
  refine Entails.trans ?_ (vt_straus_reaches hab hout_bnd hodd_bnd ha_lt hb_lt (ed51Valid_onCurve hpt) hns hodd_val
    haNaf_len hbNaf_len haNaf_val hbNaf_val haNaf_eval hbNaf_eval htop hr0)
  refine Entails.trans ?_ (AtomSep.sepConj_mono (AtomSep.bupd_intro _) (AtomSep.sepConj_mono (AtomSep.bupd_intro _) Entails.rfl))
  rw [ptsTo_proj51_fields, fe51Bytes_ptsTo16_eq (ab 0 + 1808#64) .full fe51ProjZero.X,
      fe51Bytes_ptsTo16_eq (ab 0 + 1808#64 + 40#64) .full fe51ProjZero.Y, fe51Bytes_ptsTo16_eq (ab 0 + 1808#64 + 80#64) .full fe51ProjZero.Z]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, fe51ProjZero, fe51Zero, fe51One, vtTail, ptsToU64,
    show (0#64 : BitVec 64) ++ 0#64 = 0#128 from rfl]; sep_perm

end

/-- `0-sorry` `AbiCallOk` contract for `EdwardsPoint::vartime_double_scalar_mul_basepoint`. -/
public theorem edwards_vartime_double_scalar_mul_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr aPtr ptPtr bPtr : BitVec 64) (dqA dqPt dqB : Dfrac)
    (aBytes : List (BitVec 8)) (pt : Ed51Point) (P : EdPoint) (bBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsw_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint35vartime_double_scalar_mul_basepointAtom pl)
    (hro_odd : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom pl)
    (hro_one : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl)
    (hOddTab : ∃ oddNs,
      affineNielsTableBytes oddNs = lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.bytes ∧
      AffineNielsNafTable64 oddNs edBasepoint)
    (hven : ∀ off ∈ vartimeCallOffsets,
      pl.veneerAt rNvMsw_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint35vartime_double_scalar_mul_basepointAtom.id off = none := by
      decide)
    (hnaf5_from : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr nafLookup5FromSym) ctx (nafLookup5FromSpec dst src dIn p Q))
    (hdouble : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec dst src dIn p Q))
    (hmul : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hpow2k : ∀ dst src dIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dIn fe k))
    (hadd_proj : ∀ dst sPtr oPtr dS dO p n Q R,
      AbiCallOk onExit (pl.symAddr edAddProjNielsSym) ctx (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hsub_proj : ∀ dst sPtr oPtr dS dO p n Q R,
      AbiCallOk onExit (pl.symAddr edSubProjNielsSym) ctx (edSubProjNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hadd_aff : ∀ dst sPtr oPtr dS dO p n Q R,
      AbiCallOk onExit (pl.symAddr edAddAffineNielsSym) ctx (edAddAffineNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hsub_aff : ∀ dst sPtr oPtr dS dO p n Q R,
      AbiCallOk onExit (pl.symAddr edSubAffineNielsSym) ctx (edSubAffineNielsSpec dst sPtr oPtr dS dO p n Q R)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsw_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint35vartime_double_scalar_mul_basepointAtom.id)
      ctx
      (edwardsVartimeDoubleScalarMulSpec outPtr aPtr ptPtr bPtr dqA dqPt dqB aBytes pt P bBytes) := by
  let v : VtIn := ⟨outPtr, aPtr, ptPtr, bPtr, dqA, dqPt, dqB, aBytes, pt, P, bBytes⟩
  have hFn : ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.atomAddr vtAtom.id)
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.sret 3 (vtStackOf vtSym) .sysv) (vtEntryV4Spec v)) :=
    ProofLib.Arm64.V5.fnSpecAt_of_wpProgCall_ctx (tp := 0#64)
      (vt_prog_linked hcode hven (vt_ext_sound hnaf5_from hdouble hmul hpow2k hadd_proj hsub_proj hadd_aff hsub_aff))
      (sym := vtSym) (ccId := 0) (cc := edwardsVartimeDoubleMul_cc)
      (sig := AtomSep.ABI.V2.CallSig.sret 3 (vtStackOf vtSym) .sysv) (spec := vtEntryV4Spec v) rfl rfl fun args => by
        rcases hOddTab with ⟨oddNs, hodd_bytes, hodd_val⟩; dsimp only [vtEntryV4Spec]; split
        · rename_i x8 x0 x1 x2; dsimp only [edwardsVartimeDoubleScalarMulSpec]
          rw [AtomSep.sepConj_comm ctx, sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left ?_
          rintro ⟨rfl, rfl, rfl, rfl, hpt, ha_len, hb_len, ha_lt, hb_lt, hout_bnd, _, hpt_bnd, _⟩
          have hro := Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (AtomSep.sepConj_mono
            (Entails.trans hro_odd (roData_oddTab_ent pl hodd_bytes hodd_val)) (Entails.trans hro_one (roData_fe51One_ent pl)))
          refine Entails.trans (AtomSep.sepConj_mono_right _ hro) ?_
          rw [AtomSep.sepConj_comm _ ((⌜_⌝ ∗ _) ∗ (⌜_⌝ ∗ _)), sepConj_assoc, sepConj_assoc]
          refine AtomSep.pure_sepConj_elim_left fun hodd_bnd => ?_
          rw [AtomSep.sepConj_comm (ptsTo _ .discarded _), sepConj_assoc, sepConj_assoc]
          refine AtomSep.pure_sepConj_elim_left fun _ => wpProgCall_enter (A := arm64V4Arch) (sym := vtSym) (cc := 0) rfl rfl fun ab _ => ?_
          have halloc : vtL1.allocas = [{ size := 2272, align := 16 }] := rfl
          change (_ ∗ midAllocaRes arm64V4Arch.logic vtL1.allocas ab) ⊢ _
          rw [halloc, ProofLib.Arm64.V5.midAllocaRes_arm64_eq]; dsimp only [ProofLib.Arm64.V4.allocaRes, ProofLib.Arm64.V4.allocaResAux]
          rw [AtomSep.sepConj_comm _ (⌜_⌝ ∗ _), sepConj_assoc]
          exact AtomSep.pure_sepConj_elim_left fun hab =>
            Entails.trans (by sep_perm) (vt_entry_reaches (v := v) hpt ha_len hb_len ha_lt hb_lt hout_bnd hpt_bnd hodd_bnd hodd_val hab)
        · rw [AtomSep.sepConj_comm ctx]; exact AtomSep.pure_sepConj_elim_left False.elim
  refine AtomSep.ABI.V2.abiCallOk_of_fnSpecAt_conseq
    (by dsimp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, AtomSep.ABI.V2.CallSig.sret, vtStackOf, vtHints, edwardsVartimeDoubleMul_hints, edwardsVartimeDoubleScalarMulSpec]; simp)
    (fun rb => by simp [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, vtEntryV4Spec, AtomSep.ABI.V2.CallSig.sret, AtomSep.ABI.V2.CallSig.readArgs, AtomSep.ABI.V2.RegLoc.read, v]; exact Entails.rfl)
    (fun rb rb' _ => by simp [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, vtEntryV4Spec, AtomSep.ABI.V2.CallSig.sret, AtomSep.ABI.V2.CallSig.readArgs, AtomSep.ABI.V2.CallSig.readRets, AtomSep.ABI.V2.RegLoc.read, v]; exact Entails.rfl)
    hFn

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulVartime
