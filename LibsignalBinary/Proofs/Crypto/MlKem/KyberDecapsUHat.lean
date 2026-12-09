/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdGen0
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdGen
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUHat0
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base

/-!
# Kyber-1024 Decaps `uHat` Unpack & General Forward NTT Pipeline (`+0x04bc .. +0x183c`) (`KyberDecapsUHat`)

Composes `kyber_decaps_fwd_gen_setup_ok` (`+0x04bc .. +0x05f0`), four iterations of
`step_uhat_deser_decomp` (`+0x05f0 .. +0x0720`) + `kyber_decaps_fwd_gen_ok` (`+0x0720 .. +0x1824`) +
`b.ne 0x05f0` (`+0x1824`), and the exit setup (`+0x1828 .. +0x183c`) into `step_decaps_uhat`
(Boundary `D0a` → Boundary `D0b`) for `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUHat

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac MachineRegs Reaches SepProp StackBelow
  ptsTo ptsTo_split_three_eq ptsToUninit regsOwn subPState
)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open CryptoGames.MLKEM (polyNtt decodeAndDecompress bytesToPoly16)
open LibsignalBinary.Generated.Crypto (cst16_off2120Atom cst16_off2130Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom zetaAtom kyberDecapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (KyberDecapsRodataCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem (ptsTo_tree8_128)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdGen (
  DecGenZetaSlots DecGenStackConsts
  kyber_decaps_fwd_gen_setup_ok kyber_decaps_fwd_gen_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024Placement Kyber1024LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (bind_regs with_subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (
  uninit_split_at reaches_demote_ptsTo
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUHat0 (step_uhat_deser_decomp)

@[expose] def segDecUHatBr   : CodeAtom := subAtom 5245 (kyber_slice_bytes% kyberDecapsNeonAtom 0x1824 0x0004)
@[expose] def segDecUHatExit : CodeAtom := subAtom 5246 (kyber_slice_bytes% kyberDecapsNeonAtom 0x1828 0x0014)

private theorem segDecUHatExit_len : segDecUHatExit.bytes.length = 0x0014 := rfl
private theorem segDecUHatExit_norel : segDecUHatExit.relocs = [] := rfl
private theorem segDecUHatExit_al : Nat.max segDecUHatExit.align 4 % 4 = 0 := rfl

private theorem bne_subPState_lt3 {k : Nat} (hk : k < 3) :
    Arm64.ConditionHolds .NE (subPState (BitVec.ofNat 64 (k + 1)) 4#64) = true := by
  rcases k with _ | _ | _ | k3 <;> first | omega | decide

private theorem bne_subPState_eq3 :
    Arm64.ConditionHolds .NE (subPState 4#64 4#64) = false := by decide

private theorem step_uhat_br_taken {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {k : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hk : k < 3) (hpst : rb.pstate = subPState (BitVec.ofNat 64 (k + 1)) 4#64)
    (hcont : Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x05f0#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1824#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecUHatBr (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x1824#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x1824) (len := 0x0004)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecUHatBr
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x1824#64)) ∗
      regsOwn rb ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_branch hbr
  · rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x1824#64)).atomAddr
        segDecUHatBr.id - 4660#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x05f0#64 by
      dsimp [shiftPl]; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    exact Reaches.mono_pre (by sep_frame) hcont
  · exfalso
    have htrue := bne_subPState_lt3 hk
    rw [← hpst] at htrue
    exact Bool.false_ne_true (hbr.symm.trans htrue)

private theorem step_uhat_br_done {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpst : rb.pstate = subPState 4#64 4#64)
    (hcont : Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1828#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1824#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecUHatBr (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x1824#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x1824) (len := 0x0004)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecUHatBr
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x1824#64)) ∗
      regsOwn rb ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_branch hbr
  · exfalso
    have hfalse := bne_subPState_eq3
    rw [← hpst] at hfalse
    exact Bool.false_ne_true (hfalse.symm.trans hbr)
  · rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x1824#64)).atomAddr
        segDecUHatBr.id + 4#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x1828#64 by
      dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
    exact Reaches.mono_pre (by sep_frame) hcont

private theorem step_uhat_exit {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF)
    (hcont : ∀ rbOut : MachineRegs,
      rbOut.sp = spF → rbOut.x29 = rb.x29 →
      rbOut.x20 = rb.x20 → rbOut.x26 = rb.x26 →
      rbOut.x0 = spF + 0x10c0#64 → rbOut.x1 = spF + 0x38e0#64 → rbOut.x2 = 0x800#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x183c#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1828#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecUHatExit (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x1828#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x1828) (len := 0x0014)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  subst hsp
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecUHatExit
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x1828#64)) ∗
      regsOwn rb ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_kyber_seg segDecUHatExit segDecUHatExit_len segDecUHatExit_norel segDecUHatExit_al to 0x0014
  apply bind_regs; intro rbOut hrbOut
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x1828#64)).atomAddr
      segDecUHatExit.id + 0x0014#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x183c#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_frame)
    (hcont rbOut (by subst hrbOut; rfl) (by subst hrbOut; rfl)
      (by subst hrbOut; rfl) (by subst hrbOut; rfl)
      (by subst hrbOut; rfl)
      (by subst hrbOut; rfl)
      (by subst hrbOut; rfl))

private theorem tree8_128_len (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 128) :
    ((((leBytes128 v0 ++ leBytes128 v1) ++ (leBytes128 v2 ++ leBytes128 v3)) ++
      ((leBytes128 v4 ++ leBytes128 v5) ++ (leBytes128 v6 ++ leBytes128 v7)))).length = 128 := by
  simp only [List.length_append, AtomSep.Pure.leBytes128_length]

private theorem reaches_demote_decGenZetaSlots {onExit : ProcessOutcome → Prop}
    {pc spF : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ptsToUninit (spF + 0x8b0#64) 336 ∗ R) post) :
    Reaches onExit pc (DecGenZetaSlots spF .full ∗ R) post := by
  dsimp only [DecGenZetaSlots]
  rw [← ptsTo_tree8_128 (spF + 0x8b0#64) .full, ← ptsTo_tree8_128 (spF + 0x930#64) .full]
  refine reaches_demote_ptsTo (addr := spF + 0x8b0#64) (n := 128) (tree8_128_len _ _ _ _ _ _ _ _)
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine reaches_demote_ptsTo (addr := spF + 0x930#64) (n := 128) (tree8_128_len _ _ _ _ _ _ _ _)
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine reaches_demote_ptsTo (addr := spF + 0x9b0#64) (n := 16) (AtomSep.Pure.leBytes128_length _)
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine reaches_demote_ptsTo (addr := spF + 0x9c0#64) (n := 16) (AtomSep.Pure.leBytes128_length _)
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine reaches_demote_ptsTo (addr := spF + 0x9d0#64) (n := 16) (AtomSep.Pure.leBytes128_length _)
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine reaches_demote_ptsTo (addr := spF + 0x9e0#64) (n := 16) (AtomSep.Pure.leBytes128_length _)
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine reaches_demote_ptsTo (addr := spF + 0x9f0#64) (n := 16) (AtomSep.Pure.leBytes128_length _)
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  have hm :
      (ptsToUninit (spF + 0x8b0#64) 128 ∗ ptsToUninit (spF + 0x930#64) 128 ∗
       ptsToUninit (spF + 0x9b0#64) 16 ∗ ptsToUninit (spF + 0x9c0#64) 16 ∗
       ptsToUninit (spF + 0x9d0#64) 16 ∗ ptsToUninit (spF + 0x9e0#64) 16 ∗
       ptsToUninit (spF + 0x9f0#64) 16) =
      ptsToUninit (spF + 0x8b0#64) 336 := by
    rw [← uninit_split_at spF 0x9e0 16 16, ← uninit_split_at spF 0x9d0 16 32,
        ← uninit_split_at spF 0x9c0 16 48, ← uninit_split_at spF 0x9b0 16 64,
        ← uninit_split_at spF 0x930 128 80, ← uninit_split_at spF 0x8b0 128 208]
  exact Reaches.mono_pre (by sep_rw [hm]; sep_frame) h

private theorem step_uhat_iter {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : Kyber1024Placement pl)
    (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    (hctx_ntt : Kyber1024LoadedCtx pl ⊢
      CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ Kyber1024LoadedCtx pl)
    {dqCt : Dfrac} {uIn : List (BitVec 8)}
    {rb : MachineRegs} {spF srcPtr : BitVec 64} {k : Nat}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hk : k < 4) (huIn : uIn.length = 352)
    (hspF_va : spF.toNat + 34800 ≤ 2 ^ 64) (hspF_al : spF.toNat % 16 = 0)
    (hsp : rb.sp = spF)
    (hx19 : rb.x19 = srcPtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 k)
    (hx24 : rb.x24 = (spF + BitVec.ofNat 64 (0x38e0 + 512 * k)) + 0x10#64)
    (hx25 : rb.x25 = 0xf301#64)
    (hx27 : rb.x27 = spF + 0x10c0#64)
    (hv8 : rb.simd.v8.truncate 64 = 0x0d010d010d010d01#64)
    (hcont : ∀ (rbOut : MachineRegs) (uHatBs : List (BitVec 8)),
      rbOut.sp = spF → rbOut.x29 = rb.x29 →
      rbOut.x19 = srcPtr + 352#64 →
      rbOut.x20 = rb.x20 →
      rbOut.x22 = BitVec.ofNat 64 (k + 1) →
      rbOut.x24 = (spF + BitVec.ofNat 64 (0x38e0 + 512 * (k + 1))) + 0x10#64 →
      rbOut.x25 = 0xf301#64 →
      rbOut.x26 = rb.x26 →
      rbOut.x27 = spF + 0x10c0#64 →
      rbOut.simd.v8.truncate 64 = 0x0d010d010d010d01#64 →
      rbOut.pstate = subPState (BitVec.ofNat 64 (k + 1)) 4#64 →
      uHatBs.length = 512 →
      PolyBounded16 1664 (bytesToPoly16 uHatBs) →
      PolyRepresents (bytesToPoly16 uHatBs) (polyNtt (decodeAndDecompress 11 uIn)) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1824#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
          DecGenStackConsts spF .full ∗
          ptsTo srcPtr dqCt uIn ∗
          ptsToUninit (spF + 0x10c0#64) 512 ∗
          ptsTo (spF + BitVec.ofNat 64 (0x38e0 + 512 * k)) .full uHatBs ∗
          ptsToUninit (spF + 0x6f50#64) 32 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x05f0#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        DecGenStackConsts spF .full ∗
        ptsTo srcPtr dqCt uIn ∗
        ptsToUninit (spF + 0x10c0#64) 512 ∗
        ptsToUninit (spF + BitVec.ofNat 64 (0x38e0 + 512 * k)) 512 ∗
        ptsToUninit (spF + 0x6f50#64) 32 ∗ R) post := by
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
      ptsTo srcPtr dqCt uIn ∗ ptsToUninit (spF + 0x10c0#64) 512 ∗
      ptsToUninit (spF + BitVec.ofNat 64 (0x38e0 + 512 * k)) 512 ∗
      ptsToUninit (spF + 0x6f50#64) 32 ∗ (DecGenStackConsts spF .full ∗ R))
    (by sep_frame) ?_
  refine step_uhat_deser_decomp hpl hcode hk huIn hspF_va hspF_al
    hsp hx19 hx22 hx24 hx25 hx27 hv8
    fun rb1 uBs hsp1 hx29_1 hx19_1 hx20_1 hx22_1 hx24_1 hx25_1 hx26_1 hx27_1 hx28_1
      hv8_1 hu_len hu_sz hu_bnd hu_rep => ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
      regsOwn rb1 ∗ DecGenStackConsts rb1.sp .full ∗
      ptsTo (spF + BitVec.ofNat 64 (0x38e0 + 512 * k)) .full uBs ∗
      (Kyber1024LoadedCtx pl ∗ StackBelow spF 1136 ∗ ptsTo srcPtr dqCt uIn ∗
        ptsToUninit (spF + 0x10c0#64) 512 ∗ ptsToUninit (spF + 0x6f50#64) 32 ∗ R))
    (by rw [hsp1]; sep_rw [hctx_ntt]; sep_perm) ?_
  refine kyber_decaps_fwd_gen_ok (by rw [hsp1]; exact hspF_al)
    hx22_1 hx24_1 hx25_1 hx28_1 hu_len hu_sz hu_bnd hu_rep
    fun rbOut uHatBs hpost hpst huHat_len _ _ huHat_bnd huHat_rep => ?_
  have hsp_out : rbOut.sp = spF := hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hsp1
  have hx24_next : (spF + BitVec.ofNat 64 (0x38e0 + 512 * k)) + 0x210#64 =
      (spF + BitVec.ofNat 64 (0x38e0 + 512 * (k + 1))) + 0x10#64 := by
    rw [show (0x210#64 : BitVec 64) = 512#64 + 0x10#64 from rfl,
        ← BitVec.add_assoc (spF + BitVec.ofNat 64 (0x38e0 + 512 * k)) 512#64 0x10#64,
        BitVec.add_assoc spF _ 512#64, ← BitVec.ofNat_add,
        show 0x38e0 + 512 * k + 512 = 0x38e0 + 512 * (k + 1) by omega]
  rw [hsp_out]
  exact Reaches.mono_pre (by sep_frame)
    (hcont rbOut uHatBs hsp_out
      (hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx29_1)
      (hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx19_1)
      (hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx20_1)
      hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx24_next)
      (hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx25_1)
      (hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx26_1)
      (hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx27_1)
      ((congrArg (BitVec.truncate 64) hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).trans hv8_1)
      hpst huHat_len huHat_bnd huHat_rep)

/-- Executes `kyberDecapsNeonAtom` `+0x04bc .. +0x183c` (Boundary `D0a` → Boundary `D0b`):
    spills `ctPtr` at `spF + 0x88` and hoisted SIMD constants at `spF + 0x180` / `0x190`,
    unpacks and NTT-transforms `uHat0..3` from `ct[0..1408)` into `spF + 0x38e0..0x40e0`,
    demotes `[spF + 0x8b0 .. 0xa00)` back to `ptsToUninit`, and sets `x0, x1, x2` for the
    `+0x183c` `memcpy`. -/
theorem step_decaps_uhat {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : Kyber1024Placement pl)
    {dqCt : Dfrac} {ct : List.Vector (BitVec 8) 1568}
    {rb : MachineRegs} {spF ctPtr : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hspF_va : spF.toNat + 34800 ≤ 2 ^ 64)
    (hspF_al : spF.toNat % 16 = 0)
    (hsp : rb.sp = spF) (hx29 : rb.x29 = spF + 0x8830#64)
    (hx19 : rb.x19 = spF + 0x38e0#64) (hx20 : rb.x20 = spF + 0x7058#64)
    (hx23 : rb.x23 = ctPtr) (hx26 : rb.x26 = spF + 0x6f50#64)
    (hcont : ∀ (rbOut : MachineRegs) (uHat0Bs uHat1Bs uHat2Bs uHat3Bs : List (BitVec 8)),
      rbOut.sp = spF → rbOut.x29 = spF + 0x8830#64 →
      rbOut.x20 = spF + 0x7058#64 → rbOut.x26 = spF + 0x6f50#64 →
      rbOut.x0 = spF + 0x10c0#64 → rbOut.x1 = spF + 0x38e0#64 → rbOut.x2 = 0x800#64 →
      uHat0Bs.length = 512 → uHat1Bs.length = 512 →
      uHat2Bs.length = 512 → uHat3Bs.length = 512 →
      PolyBounded16 1664 (bytesToPoly16 uHat0Bs) →
      PolyBounded16 1664 (bytesToPoly16 uHat1Bs) →
      PolyBounded16 1664 (bytesToPoly16 uHat2Bs) →
      PolyBounded16 1664 (bytesToPoly16 uHat3Bs) →
      PolyRepresents (bytesToPoly16 uHat0Bs)
        (polyNtt (decodeAndDecompress 11 ((ct.toList.drop 0).take 352))) →
      PolyRepresents (bytesToPoly16 uHat1Bs)
        (polyNtt (decodeAndDecompress 11 ((ct.toList.drop 352).take 352))) →
      PolyRepresents (bytesToPoly16 uHat2Bs)
        (polyNtt (decodeAndDecompress 11 ((ct.toList.drop 704).take 352))) →
      PolyRepresents (bytesToPoly16 uHat3Bs)
        (polyNtt (decodeAndDecompress 11 ((ct.toList.drop 1056).take 352))) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x183c#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
          ptsTo ctPtr dqCt ct.toList ∗
          ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗
          ptsToUninit (spF + 0x90#64) 32 ∗
          ptsToUninit (spF + 0xb0#64) 0x58 ∗
          ptsToUninit (spF + 0x110#64) 0x70 ∗
          ptsTo (spF + 0x180#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗
          ptsTo (spF + 0x190#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
          ptsToUninit (spF + 0x1a0#64) 0x6b0 ∗
          ptsToUninit (spF + 0x8b0#64) 0x3030 ∗
          ptsTo (spF + 0x38e0#64) .full uHat0Bs ∗
          ptsTo (spF + 0x3ae0#64) .full uHat1Bs ∗
          ptsTo (spF + 0x3ce0#64) .full uHat2Bs ∗
          ptsTo (spF + 0x3ee0#64) .full uHat3Bs ∗
          ptsToUninit (spF + 0x40e0#64) 0x3690 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x04bc#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsTo ctPtr dqCt ct.toList ∗
        ptsToUninit (spF + 0x88#64) 0x80 ∗
        ptsToUninit (spF + 0x110#64) 0x740 ∗
        ptsToUninit (spF + 0x8b0#64) 0x3030 ∗
        ptsToUninit (spF + 0x38e0#64) 0x800 ∗
        ptsToUninit (spF + 0x40e0#64) 0x3690 ∗ R) post := by
  have hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl := by
    dsimp only [Kyber1024LoadedCtx]; sep_cancel
  have hzeta : Kyber1024LoadedCtx pl ⊢ RODataAtomLoaded zetaAtom pl := by
    dsimp only [Kyber1024LoadedCtx, KyberDecapsRodataCtx]; sep_cancel
  have h2120 : Kyber1024LoadedCtx pl ⊢ RODataAtomLoaded cst16_off2120Atom pl := by
    dsimp only [Kyber1024LoadedCtx, KyberDecapsRodataCtx]; sep_cancel
  have h2130 : Kyber1024LoadedCtx pl ⊢ RODataAtomLoaded cst16_off2130Atom pl := by
    dsimp only [Kyber1024LoadedCtx, KyberDecapsRodataCtx]; sep_cancel
  have hctx_setup : Kyber1024LoadedCtx pl ⊢
      CodeAtomLoaded kyberDecapsNeonAtom pl ∗
      RODataAtomLoaded cst16_off2120Atom pl ∗
      RODataAtomLoaded cst16_off2130Atom pl ∗
      Kyber1024LoadedCtx pl := by
    refine AtomSep.Entails.trans (AtomSep.Entails.of_eq (AtomSep.pers_dup _)) ?_
    refine AtomSep.sepConj_mono hcode ?_
    refine AtomSep.Entails.trans (AtomSep.Entails.of_eq (AtomSep.pers_dup _)) ?_
    refine AtomSep.sepConj_mono h2120 ?_
    refine AtomSep.Entails.trans (AtomSep.Entails.of_eq (AtomSep.pers_dup _)) ?_
    exact AtomSep.sepConj_mono_left _ h2130
  have hctx_ntt : Kyber1024LoadedCtx pl ⊢
      CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ Kyber1024LoadedCtx pl := by
    refine AtomSep.Entails.trans (AtomSep.Entails.of_eq (AtomSep.pers_dup _)) ?_
    refine AtomSep.sepConj_mono hcode ?_
    refine AtomSep.Entails.trans (AtomSep.Entails.of_eq (AtomSep.pers_dup _)) ?_
    exact AtomSep.sepConj_mono_left _ hzeta
  have h88_part : ptsToUninit (spF + 0x88#64) 0x80 =
      (ptsToUninit (spF + 0x88#64) 8 ∗ ptsToUninit (spF + 0x90#64) 32 ∗
       ptsToUninit (spF + 0xb0#64) 0x58) := by
    rw [uninit_split_at spF 0x88 8 0x78, uninit_split_at spF 0x90 32 0x58]
  have h110_part : ptsToUninit (spF + 0x110#64) 0x740 =
      (ptsToUninit (spF + 0x110#64) 0x70 ∗ ptsToUninit (spF + 0x180#64) 32 ∗
       ptsToUninit (spF + 0x1a0#64) 0x6b0) := by
    rw [uninit_split_at spF 0x110 0x70 0x6d0, uninit_split_at spF 0x180 32 0x6b0]
  have h8b0_part : ptsToUninit (spF + 0x8b0#64) 0x3030 =
      (ptsToUninit (spF + 0x8b0#64) 336 ∗ ptsToUninit (spF + 0xa00#64) 0x6c0 ∗
       ptsToUninit (spF + 0x10c0#64) 512 ∗ ptsToUninit (spF + 0x12c0#64) 0x2620) := by
    rw [uninit_split_at spF 0x8b0 336 0x2ee0, uninit_split_at spF 0xa00 0x6c0 0x2820,
        uninit_split_at spF 0x10c0 512 0x2620]
  have h38e0_part : ptsToUninit (spF + 0x38e0#64) 0x800 =
      (ptsToUninit (spF + 0x38e0#64) 512 ∗ ptsToUninit (spF + 0x3ae0#64) 512 ∗
       ptsToUninit (spF + 0x3ce0#64) 512 ∗ ptsToUninit (spF + 0x3ee0#64) 512) := by
    rw [uninit_split_at spF 0x38e0 512 1536, uninit_split_at spF 0x3ae0 512 1024,
        uninit_split_at spF 0x3ce0 512 512]
  have h40e0_part : ptsToUninit (spF + 0x40e0#64) 0x3690 =
      (ptsToUninit (spF + 0x40e0#64) 0x2e70 ∗ ptsToUninit (spF + 0x6f50#64) 32 ∗
       ptsToUninit (spF + 0x6f70#64) 0x800) := by
    rw [uninit_split_at spF 0x40e0 0x2e70 0x820, uninit_split_at spF 0x6f50 32 0x800]
  have hct_len : ct.toList.length = 1568 := ct.2
  let uIn0 := (ct.toList.drop 0).take 352
  let uIn1 := (ct.toList.drop 352).take 352
  let uIn2 := (ct.toList.drop 704).take 352
  let uIn3 := (ct.toList.drop 1056).take 352
  have huIn0_len : uIn0.length = 352 := by dsimp [uIn0]; simp
  have huIn1_len : uIn1.length = 352 := by dsimp [uIn1]; simp
  have huIn2_len : uIn2.length = 352 := by dsimp [uIn2]; simp
  have huIn3_len : uIn3.length = 352 := by dsimp [uIn3]; simp
  have hct_split :
      ptsTo ctPtr dqCt ct.toList =
        (ptsTo ctPtr dqCt uIn0 ∗
         ptsTo (ctPtr + 352#64) dqCt uIn1 ∗
         ptsTo (ctPtr + 704#64) dqCt uIn2 ∗
         ptsTo (ctPtr + 1056#64) dqCt uIn3 ∗
         ptsTo (ctPtr + 1408#64) dqCt (ct.toList.drop 1408)) := by
    have c0 := ptsTo_split_three_eq (base := ctPtr) (dq := dqCt) (bs := ct.toList)
      (off := 0) (len := 352) (by omega) (by omega)
    have c1 := ptsTo_split_three_eq (base := ctPtr + 352#64) (dq := dqCt)
      (bs := ct.toList.drop 352) (off := 0) (len := 352)
      (by rw [List.length_drop, hct_len]; decide) (by rw [List.length_drop, hct_len]; decide)
    have c2 := ptsTo_split_three_eq (base := ctPtr + 704#64) (dq := dqCt)
      (bs := ct.toList.drop 704) (off := 0) (len := 352)
      (by rw [List.length_drop, hct_len]; decide) (by rw [List.length_drop, hct_len]; decide)
    have c3 := ptsTo_split_three_eq (base := ctPtr + 1056#64) (dq := dqCt)
      (bs := ct.toList.drop 1056) (off := 0) (len := 352)
      (by rw [List.length_drop, hct_len]; decide) (by rw [List.length_drop, hct_len]; decide)
    have hb1 : (352#64 : BitVec 64) + 352#64 = 704#64 := rfl
    have hb2 : (704#64 : BitVec 64) + 352#64 = 1056#64 := rfl
    have hb3 : (1056#64 : BitVec 64) + 352#64 = 1408#64 := rfl
    simp only [List.take_zero, AtomSep.ptsTo_nil, AtomSep.emp_sepConj,
      List.drop_drop, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, BitVec.add_zero, BitVec.add_assoc,
      hb1, hb2, hb3] at c0 c1 c2 c3
    dsimp only [uIn0, uIn1, uIn2, uIn3]
    rw [c0, c1, c2, c3]
  -- 1. +0x04bc .. +0x05f0: kyber_decaps_fwd_gen_setup_ok
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded kyberDecapsNeonAtom pl ∗
      RODataAtomLoaded cst16_off2120Atom pl ∗ RODataAtomLoaded cst16_off2130Atom pl ∗
      regsOwn rb ∗ ptsToUninit (rb.sp + 0x88#64) 8 ∗
      ptsToUninit (rb.sp + 0x180#64) 32 ∗ ptsToUninit (rb.sp + 0x8b0#64) 336 ∗ _)
    (by
      rw [hsp]
      sep_rw [hctx_setup]; sep_rw [h88_part]; sep_rw [h110_part]; sep_rw [h8b0_part]
      sep_rw [h38e0_part]; sep_rw [h40e0_part]; sep_rw [hct_split]
      sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine kyber_decaps_fwd_gen_setup_ok (by rw [hsp]; exact hspF_al) fun rb0 hset hv8_0 => ?_
  have hsp0 : rb0.sp = spF := hset.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hsp
  have hx29_0 : rb0.x29 = spF + 0x8830#64 := hset.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx29
  have hx19_0 : rb0.x19 = ctPtr := hset.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx23
  have hx20_0 : rb0.x20 = spF + 0x7058#64 := hset.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx20
  have hx22_0 : rb0.x22 = 0#64 := hset.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hx24_0 : rb0.x24 = (spF + 0x38e0#64) + 0x10#64 := by
    rw [hset.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hx19]
  have hx25_0 : rb0.x25 = 0xf301#64 := hset.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hx26_0 : rb0.x26 = spF + 0x6f50#64 := hset.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx26
  have hx27_0 : rb0.x27 = spF + 0x10c0#64 := by
    rw [hset.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp]
  have hv8_tr0 : rb0.simd.v8.truncate 64 = 0x0d010d010d010d01#64 := by rw [hv8_0]; rfl
  rw [hsp0, hx23]
  -- 2. Iteration k = 0
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow spF 1136 ∗
      DecGenStackConsts spF .full ∗ ptsTo ctPtr dqCt uIn0 ∗
      ptsToUninit (spF + 0x10c0#64) 512 ∗
      ptsToUninit (spF + BitVec.ofNat 64 (0x38e0 + 512 * 0)) 512 ∗
      ptsToUninit (spF + 0x6f50#64) 32 ∗ _)
    (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_uhat_iter hpl hcode hctx_ntt (k := 0) (by decide) huIn0_len hspF_va hspF_al
    hsp0 hx19_0 hx22_0 hx24_0 hx25_0 hx27_0 hv8_tr0
    fun rb1 uHat0Bs hsp1 hx29_1 hx19_1 hx20_1 hx22_1 hx24_1 hx25_1 hx26_1 hx27_1
      hv8_tr1 hpst1 hu0_len hu0_bnd hu0_rep => ?_
  refine Reaches.mono_pre (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb1 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_uhat_br_taken hcode (k := 0) (by decide) hpst1 ?_
  -- 3. Iteration k = 1
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗ StackBelow spF 1136 ∗
      DecGenStackConsts spF .full ∗ ptsTo (ctPtr + 352#64) dqCt uIn1 ∗
      ptsToUninit (spF + 0x10c0#64) 512 ∗
      ptsToUninit (spF + BitVec.ofNat 64 (0x38e0 + 512 * 1)) 512 ∗
      ptsToUninit (spF + 0x6f50#64) 32 ∗ _)
    (by dsimp only [Nat.reduceMul, Nat.reduceAdd]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_uhat_iter hpl hcode hctx_ntt (k := 1) (by decide) huIn1_len hspF_va hspF_al
    hsp1 hx19_1 hx22_1 hx24_1 hx25_1 hx27_1 hv8_tr1
    fun rb2 uHat1Bs hsp2 hx29_2 hx19_2 hx20_2 hx22_2 hx24_2 hx25_2 hx26_2 hx27_2
      hv8_tr2 hpst2 hu1_len hu1_bnd hu1_rep => ?_
  refine Reaches.mono_pre (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb2 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_uhat_br_taken hcode (k := 1) (by decide) hpst2 ?_
  -- 4. Iteration k = 2
  have hx19_2' : rb2.x19 = ctPtr + 704#64 := by rw [hx19_2, BitVec.add_assoc]; rfl
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb2 ∗ StackBelow spF 1136 ∗
      DecGenStackConsts spF .full ∗ ptsTo (ctPtr + 704#64) dqCt uIn2 ∗
      ptsToUninit (spF + 0x10c0#64) 512 ∗
      ptsToUninit (spF + BitVec.ofNat 64 (0x38e0 + 512 * 2)) 512 ∗
      ptsToUninit (spF + 0x6f50#64) 32 ∗ _)
    (by dsimp only [Nat.reduceMul, Nat.reduceAdd]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_uhat_iter hpl hcode hctx_ntt (k := 2) (by decide) huIn2_len hspF_va hspF_al
    hsp2 hx19_2' hx22_2 hx24_2 hx25_2 hx27_2 hv8_tr2
    fun rb3 uHat2Bs hsp3 hx29_3 hx19_3 hx20_3 hx22_3 hx24_3 hx25_3 hx26_3 hx27_3
      hv8_tr3 hpst3 hu2_len hu2_bnd hu2_rep => ?_
  refine Reaches.mono_pre (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb3 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_uhat_br_taken hcode (k := 2) (by decide) hpst3 ?_
  -- 5. Iteration k = 3
  have hx19_3' : rb3.x19 = ctPtr + 1056#64 := by rw [hx19_3, BitVec.add_assoc]; rfl
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb3 ∗ StackBelow spF 1136 ∗
      DecGenStackConsts spF .full ∗ ptsTo (ctPtr + 1056#64) dqCt uIn3 ∗
      ptsToUninit (spF + 0x10c0#64) 512 ∗
      ptsToUninit (spF + BitVec.ofNat 64 (0x38e0 + 512 * 3)) 512 ∗
      ptsToUninit (spF + 0x6f50#64) 32 ∗ _)
    (by dsimp only [Nat.reduceMul, Nat.reduceAdd]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_uhat_iter hpl hcode hctx_ntt (k := 3) (by decide) huIn3_len hspF_va hspF_al
    hsp3 hx19_3' hx22_3 hx24_3 hx25_3 hx27_3 hv8_tr3
    fun rb4 uHat3Bs hsp4 hx29_4 _ hx20_4 _ _ _ hx26_4 _ _ hpst4 hu3_len hu3_bnd hu3_rep => ?_
  refine Reaches.mono_pre (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb4 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_uhat_br_done hcode hpst4 ?_
  -- 6. +0x1828 .. +0x183c: exit setup & scratch consolidation
  refine Reaches.mono_pre (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb4 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_uhat_exit (spF := spF) hcode hsp4
    fun rbOut hsp_out hx29_out hx20_out hx26_out hx0_out hx1_out hx2_out => ?_
  dsimp only [DecGenStackConsts]
  refine Reaches.mono_pre (P' := DecGenZetaSlots spF .full ∗ _)
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine reaches_demote_decGenZetaSlots ?_
  refine Reaches.mono_pre
    (P' := (ptsTo ctPtr dqCt uIn0 ∗ ptsTo (ctPtr + 352#64) dqCt uIn1 ∗
      ptsTo (ctPtr + 704#64) dqCt uIn2 ∗ ptsTo (ctPtr + 1056#64) dqCt uIn3 ∗
      ptsTo (ctPtr + 1408#64) dqCt (ct.toList.drop 1408)) ∗ _)
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  rw [← hct_split]
  dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd]
  exact Reaches.mono_pre
    (by
      sep_rw [← h8b0_part]; sep_rw [← h40e0_part]
      sep_frame)
    (hcont rbOut uHat0Bs uHat1Bs uHat2Bs uHat3Bs
      hsp_out
      (hx29_out.trans (hx29_4.trans (hx29_3.trans (hx29_2.trans (hx29_1.trans hx29_0)))))
      (hx20_out.trans (hx20_4.trans (hx20_3.trans (hx20_2.trans (hx20_1.trans hx20_0)))))
      (hx26_out.trans (hx26_4.trans (hx26_3.trans (hx26_2.trans (hx26_1.trans hx26_0)))))
      hx0_out hx1_out hx2_out
      hu0_len hu1_len hu2_len hu3_len
      hu0_bnd hu1_bnd hu2_bnd hu3_bnd
      hu0_rep hu1_rep hu2_rep hu3_rep)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUHat
