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
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Enc
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDeserS0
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
# Kyber-1024 Decaps Embedded `pk` `deserialize_12` (`+0x3c04 .. +0x408c`) (`KyberDecapsDecrypt2`)

Proves `step_decaps_pk_deser` (`+0x3c04 .. +0x408c`) unpacking `tHat0..3` for `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt2

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac MachineRegs Reaches SepPersistent SepProp StackBelow ptsTo ptsTo_split_three_eq ptsToUninit regsOwn)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open CryptoGames.MLKEM (byteDecodeMod bytesToPoly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len subAtom shiftPl codeAtomLoaded_subslice_noRelocs
  uninitSlots ptsToUninit_eq_uninitSlots dup4x32
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem (slots16 reaches_restore_slots16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Enc (
  dec_pk_mod_loop0_3ca8 dec_pk_mod_loop1_3dc0 dec_pk_mod_loop2_3ee4 dec_pk_mod_loop3_4004
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024Placement Kyber1024LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (bind_regs with_subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (uninit_split_at reaches_demote_ptsTo)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDeserS0 (sp_off_va call_memcpy_demote)

/-! ## 1. Relocation-Free Sub-Atoms & Segment Lemmas (`+0x3c04 .. +0x4088`) -/

private theorem fast_slice_eq {xs sub : List (BitVec 8)} {start len : Nat}
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs)).isSome = true := by rfl) :
    sub = (xs.drop start).take len := by
  cases h : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound sub h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    rw [hdrop, ← hlen, List.take_left]

private def winPkDeser : List (BitVec 8) :=
  kyber_slice_bytes% kyberDecapsNeonAtom 0x3c04 0x0484

private theorem winPkDeser_eq :
    winPkDeser = (kyberDecapsNeonAtom.bytes.drop 0x3c04).take 0x0484 :=
  fast_slice_eq rfl rfl

private theorem pkDeser_slice_eq {sub : List (BitVec 8)} {start len : Nat}
    (hge : 0x3c04 ≤ start := by decide)
    (hbnd : start - 0x3c04 + len ≤ 0x0484 := by decide)
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub
      (AtomSep.Process.fastDropBytes (start - 0x3c04) winPkDeser)).isSome = true := by rfl) :
    sub = (kyberDecapsNeonAtom.bytes.drop start).take len := by
  have hsub := fast_slice_eq (xs := winPkDeser) (start := start - 0x3c04) (len := len) hlen hm
  rw [winPkDeser_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega), show 0x3c04 + (start - 0x3c04) = start by omega] at hsub
  exact hsub

private theorem fast_call26_word {off : Nat}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off kyberDecapsNeonAtom.bytes) &&& 0xfc000000#32 = 0x94000000#32 := by rfl) :
    Arm64.word32OfBytesLE kyberDecapsNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
  exact h

@[expose] def segDecPkPre0    : CodeAtom := subAtom 5230 (kyber_slice_bytes% kyberDecapsNeonAtom 0x3c04 0x0020)
@[expose] def segDecPkZero0   : CodeAtom := subAtom 5231 (kyber_slice_bytes% kyberDecapsNeonAtom 0x3c24 0x0084)
@[expose] def segDecZero10c0  : CodeAtom := subAtom 5232 (kyber_slice_bytes% kyberDecapsNeonAtom 0x3d40 0x0080)
@[expose] def segDecPkPost0   : CodeAtom := subAtom 5233 (kyber_slice_bytes% kyberDecapsNeonAtom 0x3d08 0x0018)
@[expose] def segDecPkPre1    : CodeAtom := subAtom 5234 (kyber_slice_bytes% kyberDecapsNeonAtom 0x3d24 0x001c)
@[expose] def segDecPkPost1   : CodeAtom := subAtom 5235 (kyber_slice_bytes% kyberDecapsNeonAtom 0x3e20 0x0024)
@[expose] def segDecPkPre2    : CodeAtom := subAtom 5236 (kyber_slice_bytes% kyberDecapsNeonAtom 0x3e48 0x001c)
@[expose] def segDecPkPost2   : CodeAtom := subAtom 5237 (kyber_slice_bytes% kyberDecapsNeonAtom 0x3f44 0x0024)
@[expose] def segDecPkPre3    : CodeAtom := subAtom 5238 (kyber_slice_bytes% kyberDecapsNeonAtom 0x3f6c 0x0018)
@[expose] def segDecPkPost3   : CodeAtom := subAtom 5239 (kyber_slice_bytes% kyberDecapsNeonAtom 0x4064 0x0024)

private theorem segDecPkPre0_len : segDecPkPre0.bytes.length = 0x0020 := rfl
private theorem segDecPkPre0_norel : segDecPkPre0.relocs = [] := rfl
private theorem segDecPkPre0_al : Nat.max segDecPkPre0.align 4 % 4 = 0 := rfl
private theorem segDecPkZero0_len : segDecPkZero0.bytes.length = 0x0084 := rfl
private theorem segDecPkZero0_norel : segDecPkZero0.relocs = [] := rfl
private theorem segDecPkZero0_al : Nat.max segDecPkZero0.align 4 % 4 = 0 := rfl
private theorem segDecZero10c0_len : segDecZero10c0.bytes.length = 0x0080 := rfl
private theorem segDecZero10c0_norel : segDecZero10c0.relocs = [] := rfl
private theorem segDecZero10c0_al : Nat.max segDecZero10c0.align 4 % 4 = 0 := rfl
private theorem segDecPkPost0_len : segDecPkPost0.bytes.length = 0x0018 := rfl
private theorem segDecPkPost0_norel : segDecPkPost0.relocs = [] := rfl
private theorem segDecPkPost0_al : Nat.max segDecPkPost0.align 4 % 4 = 0 := rfl
private theorem segDecPkPre1_len : segDecPkPre1.bytes.length = 0x001c := rfl
private theorem segDecPkPre1_norel : segDecPkPre1.relocs = [] := rfl
private theorem segDecPkPre1_al : Nat.max segDecPkPre1.align 4 % 4 = 0 := rfl
private theorem segDecPkPost1_len : segDecPkPost1.bytes.length = 0x0024 := rfl
private theorem segDecPkPost1_norel : segDecPkPost1.relocs = [] := rfl
private theorem segDecPkPost1_al : Nat.max segDecPkPost1.align 4 % 4 = 0 := rfl
private theorem segDecPkPre2_len : segDecPkPre2.bytes.length = 0x001c := rfl
private theorem segDecPkPre2_norel : segDecPkPre2.relocs = [] := rfl
private theorem segDecPkPre2_al : Nat.max segDecPkPre2.align 4 % 4 = 0 := rfl
private theorem segDecPkPost2_len : segDecPkPost2.bytes.length = 0x0024 := rfl
private theorem segDecPkPost2_norel : segDecPkPost2.relocs = [] := rfl
private theorem segDecPkPost2_al : Nat.max segDecPkPost2.align 4 % 4 = 0 := rfl
private theorem segDecPkPre3_len : segDecPkPre3.bytes.length = 0x0018 := rfl
private theorem segDecPkPre3_norel : segDecPkPre3.relocs = [] := rfl
private theorem segDecPkPre3_al : Nat.max segDecPkPre3.align 4 % 4 = 0 := rfl
private theorem segDecPkPost3_len : segDecPkPost3.bytes.length = 0x0024 := rfl
private theorem segDecPkPost3_norel : segDecPkPost3.relocs = [] := rfl
private theorem segDecPkPost3_al : Nat.max segDecPkPost3.align 4 % 4 = 0 := rfl

private theorem mapSimdLanes_3329_eq :
    (Arm64.mapSimdLanes true 16 0#128 fun _ =>
      BitVec.zeroExtend 128 (BitVec.zeroExtend 64 (BitVec.truncate 32 3329#64)) &&& 65535#128) =
    dup8x16 3329#16 := by
  dsimp only [Arm64.mapSimdLanes]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  decide

private theorem step_zero0 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF : BitVec 64} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hv0 : rb.simd.v0 = 0#128) (hv2 : rb.simd.v2 = 0#128)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = spF → rb'.x29 = rb.x29 →
      rb'.x8 = rb.x8 → rb'.x9 = rb.x9 → rb'.x19 = rb.x19 →
      rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧
      rb'.x24 = rb.x24 ∧ rb'.x26 = rb.x26 →
      rb'.simd.v0 = dup4x32 0xfffc0000#32 →
      rb'.simd.v1 = rb.simd.v1 → rb'.simd.v6 = rb.simd.v6 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3ca8#64)
        (ctx ∗ regsOwn rb' ∗ ptsToUninit (spF + 0x10c0#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3c24#64)
      (ctx ∗ (regsOwn rb ∗ ptsToUninit (spF + 0x10c0#64) 512 ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecPkZero0 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3c24#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x3c24) (len := 0x0084)
      kyberDecapsNeonAtom_bytes_len pkDeser_slice_eq (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  subst hsp
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecPkZero0
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3c24#64)) ∗
      regsOwn rb ∗ ptsToUninit (rb.sp + 0x10c0#64) 512 ∗ (ctx ∗ R))
    (by sep_frame) ?_
  sep_rw [ptsToUninit_eq_uninitSlots rb.sp 0x10c0 16 32 (by decide)]
  dsimp only [uninitSlots]; simp only [Nat.reduceAdd, AtomSep.sepConj_emp]
  conv in regsOwn _ => rw [show rb = { rb with simd := { rb.simd with v0 := 0#128, v2 := 0#128 } } by
    cases rb; rename_i simd; cases simd; dsimp only at hv0 hv2 ⊢; subst hv0 hv2; rfl]
  sym_kyber_seg segDecPkZero0 segDecPkZero0_len segDecPkZero0_norel segDecPkZero0_al to 0x0084
  apply bind_regs; intro rb1 hrb1
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3c24#64)).atomAddr
      segDecPkZero0.id + 0x0084#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x3ca8#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre
    (P' := slots16 rb1.sp 0x10c0 (List.replicate 32 0#128) ∗
      (ctx ∗ regsOwn rb1 ∗ R))
    (by
      have hsp1 : rb1.sp = rb.sp := by subst hrb1; rfl
      rw [hsp1]; dsimp only [List.replicate, slots16]; simp only [Nat.reduceAdd, AtomSep.sepConj_emp]
      sep_frame) ?_
  refine reaches_restore_slots16 0x10c0 (List.replicate 32 0#128) (by decide) ?_
  have hsp1 : rb1.sp = rb.sp := by subst hrb1; rfl
  rw [hsp1]
  exact Reaches.mono_pre (by sep_frame)
    (hcont rb1 hsp1 (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl))

private theorem step_zero10c0_at {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    (start endOff : Nat)
    (hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecZero10c0
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 start)))
    (hend : BitVec.ofNat 64 start + 0x0080#64 = BitVec.ofNat 64 endOff)
    {rb : MachineRegs} {spF : BitVec 64} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0) (hv2 : rb.simd.v2 = 0#128)
    (hcont : Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 endOff)
      (ctx ∗ regsOwn rb ∗ ptsToUninit (spF + 0x10c0#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 start)
      (ctx ∗ (regsOwn rb ∗ ptsToUninit (spF + 0x10c0#64) 512 ∗ R)) post := by
  refine with_subAtom hcode hsub ?_
  subst hsp
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecZero10c0
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 start)) ∗
      regsOwn rb ∗ ptsToUninit (rb.sp + 0x10c0#64) 512 ∗ (ctx ∗ R))
    (by sep_frame) ?_
  sep_rw [ptsToUninit_eq_uninitSlots rb.sp 0x10c0 16 32 (by decide)]
  dsimp only [uninitSlots]; simp only [Nat.reduceAdd, AtomSep.sepConj_emp]
  conv in regsOwn _ => rw [show rb = { rb with simd := { rb.simd with v2 := 0#128 } } by
    cases rb; rename_i simd; cases simd; dsimp only at hv2 ⊢; subst hv2; rfl]
  sym_kyber_seg segDecZero10c0 segDecZero10c0_len segDecZero10c0_norel segDecZero10c0_al to 0x0080
  have hrb_restore : { rb with simd := { rb.simd with v2 := 0#128 } } = rb := by
    cases rb; rename_i simd; cases simd; dsimp only at hv2 ⊢; subst hv2; rfl
  rw [hrb_restore]
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 start)).atomAddr
      segDecZero10c0.id + 0x0080#64 = pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 endOff by
    dsimp [shiftPl]; rw [BitVec.add_assoc, hend]]
  refine Reaches.mono_pre
    (P' := slots16 rb.sp 0x10c0 (List.replicate 32 0#128) ∗ (ctx ∗ regsOwn rb ∗ R))
    (by dsimp only [List.replicate, slots16]; simp only [Nat.reduceAdd, AtomSep.sepConj_emp]; sep_frame) ?_
  refine reaches_restore_slots16 0x10c0 (List.replicate 32 0#128) (by decide) ?_
  exact Reaches.mono_pre (by sep_frame) hcont

private theorem step_pk_pre0 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF skPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0) (hx24 : rb.x24 = skPtr + 0x180#64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 →
      rb1.x8 = 0#64 → rb1.x9 = (skPtr + 0x600#64) + 12#64 →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = skPtr + 0x780#64 ∧
      rb1.x22 = rb.x22 ∧ rb1.x24 = skPtr + 0x180#64 ∧ rb1.x26 = rb.x26 →
      rb1.simd.v0 = 0#128 → rb1.simd.v2 = 0#128 →
      rb1.simd.v1 = dup8x16 3329#16 →
      rb1.simd.v6 = 0x0b0a0a09080707060504040302010100#128 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3c24#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x8a0#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3c04#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗
        ptsTo (spF + 0x8a0#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecPkPre0 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3c04#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x3c04) (len := 0x0020)
      kyberDecapsNeonAtom_bytes_len pkDeser_slice_eq (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  subst hsp
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecPkPre0 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3c04#64)) ∗
      regsOwn rb ∗ ptsTo (rb.sp + 0x8a0#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗
      (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_kyber_seg segDecPkPre0 segDecPkPre0_len segDecPkPre0_norel segDecPkPre0_al to 0x0020
  apply bind_regs; intro rb1 hrb1
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3c04#64)).atomAddr
      segDecPkPre0.id + 0x0020#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x3c24#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_frame)
    (hcont rb1 (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; dsimp only; rw [hx24, BitVec.add_assoc, BitVec.add_assoc]; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, by dsimp only; rw [hx24, BitVec.add_assoc]; rfl, rfl, hx24, rfl⟩)
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact mapSimdLanes_3329_eq)
      (by subst hrb1; rfl))

private theorem step_pk_post0 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hx22 : rb.x22 = spF + 0x38e0#64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 →
      rb1.x0 = spF + 0x58e0#64 → rb1.x1 = spF + 0x10c0#64 → rb1.x2 = 0x200#64 →
      rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x22 = spF + 0x10c0#64 ∧
      rb1.x24 = rb.x24 ∧ rb1.x26 = rb.x26 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3d20#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3d08#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecPkPost0 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3d08#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x3d08) (len := 0x0018)
      kyberDecapsNeonAtom_bytes_len pkDeser_slice_eq (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  subst hsp
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecPkPost0 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3d08#64)) ∗
      regsOwn rb ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_kyber_seg segDecPkPost0 segDecPkPost0_len segDecPkPost0_norel segDecPkPost0_al to 0x0018
  apply bind_regs; intro rb1 hrb1
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3d08#64)).atomAddr
      segDecPkPost0.id + 0x0018#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x3d20#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_frame)
    (hcont rb1 (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; dsimp only; rw [hx22, BitVec.add_assoc]; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩))

private theorem step_pk_pre1 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF skPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0) (hx24 : rb.x24 = skPtr + 0x180#64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 → rb1.x8 = 0#64 →
      rb1.x19 = skPtr + 0x900#64 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧
      rb1.x22 = rb.x22 ∧ rb1.x24 = skPtr + 0x180#64 ∧ rb1.x26 = rb.x26 →
      rb1.simd.v0 = dup4x32 0xfffc0000#32 → rb1.simd.v1 = dup8x16 3329#16 →
      rb1.simd.v2 = 0#128 → rb1.simd.v6 = 0x0b0a0a09080707060504040302010100#128 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3d40#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x8a0#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3d24#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗
        ptsTo (spF + 0x8a0#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecPkPre1 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3d24#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x3d24) (len := 0x001c)
      kyberDecapsNeonAtom_bytes_len pkDeser_slice_eq (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  subst hsp
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecPkPre1 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3d24#64)) ∗
      regsOwn rb ∗ ptsTo (rb.sp + 0x8a0#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗
      (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_kyber_seg segDecPkPre1 segDecPkPre1_len segDecPkPre1_norel segDecPkPre1_al to 0x001c
  apply bind_regs; intro rb1 hrb1
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3d24#64)).atomAddr
      segDecPkPre1.id + 0x001c#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x3d40#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_frame)
    (hcont rb1 (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨by dsimp only; rw [hx24, BitVec.add_assoc]; rfl, rfl, rfl, rfl, hx24, rfl⟩)
      (by subst hrb1; rfl)
      (by subst hrb1; exact mapSimdLanes_3329_eq)
      (by subst hrb1; rfl)
      (by subst hrb1; rfl))

private theorem step_pk_post1 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 →
      rb1.x0 = spF + 0x5ae0#64 → rb1.x1 = spF + 0x10c0#64 → rb1.x2 = 0x200#64 →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x22 = spF + 0x10c0#64 ∧
      rb1.x24 = rb.x24 ∧ rb1.x26 = rb.x26 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3e44#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3e20#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecPkPost1 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3e20#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x3e20) (len := 0x0024)
      kyberDecapsNeonAtom_bytes_len pkDeser_slice_eq (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  subst hsp
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecPkPost1 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3e20#64)) ∗
      regsOwn rb ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_kyber_seg segDecPkPost1 segDecPkPost1_len segDecPkPost1_norel segDecPkPost1_al to 0x0024
  apply bind_regs; intro rb1 hrb1
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3e20#64)).atomAddr
      segDecPkPost1.id + 0x0024#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x3e44#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_frame)
    (hcont rb1 (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; dsimp only; rw [BitVec.add_assoc]; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩))

private theorem step_pk_pre2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF skPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0) (hx24 : rb.x24 = skPtr + 0x180#64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 → rb1.x8 = 0#64 →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = skPtr + 0xa80#64 ∧
      rb1.x22 = rb.x22 ∧ rb1.x24 = skPtr + 0x180#64 ∧ rb1.x26 = rb.x26 →
      rb1.simd.v0 = dup8x16 3329#16 → rb1.simd.v1 = dup4x32 0xfffc0000#32 →
      rb1.simd.v2 = 0#128 → rb1.simd.v6 = 0x0b0a0a09080707060504040302010100#128 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3e64#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x8a0#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3e48#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗
        ptsTo (spF + 0x8a0#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecPkPre2 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3e48#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x3e48) (len := 0x001c)
      kyberDecapsNeonAtom_bytes_len pkDeser_slice_eq (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  subst hsp
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecPkPre2 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3e48#64)) ∗
      regsOwn rb ∗ ptsTo (rb.sp + 0x8a0#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗
      (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_kyber_seg segDecPkPre2 segDecPkPre2_len segDecPkPre2_norel segDecPkPre2_al to 0x001c
  apply bind_regs; intro rb1 hrb1
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3e48#64)).atomAddr
      segDecPkPre2.id + 0x001c#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x3e64#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_frame)
    (hcont rb1 (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, by dsimp only; rw [hx24, BitVec.add_assoc]; rfl, rfl, hx24, rfl⟩)
      (by subst hrb1; exact mapSimdLanes_3329_eq)
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl))

private theorem step_pk_post2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 →
      rb1.x0 = spF + 0x5ce0#64 → rb1.x1 = spF + 0x10c0#64 → rb1.x2 = 0x200#64 →
      rb1.x19 = spF + 0x10c0#64 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧
      rb1.x24 = rb.x24 ∧ rb1.x26 = rb.x26 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3f68#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3f44#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecPkPost2 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3f44#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x3f44) (len := 0x0024)
      kyberDecapsNeonAtom_bytes_len pkDeser_slice_eq (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  subst hsp
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecPkPost2 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3f44#64)) ∗
      regsOwn rb ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_kyber_seg segDecPkPost2 segDecPkPost2_len segDecPkPost2_norel segDecPkPost2_al to 0x0024
  apply bind_regs; intro rb1 hrb1
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3f44#64)).atomAddr
      segDecPkPost2.id + 0x0024#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x3f68#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_frame)
    (hcont rb1 (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; dsimp only; rw [BitVec.add_assoc]; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩))

private theorem step_pk_pre3 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 → rb1.x8 = 0#64 →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x26 = rb.x26 →
      rb1.simd.v0 = dup8x16 3329#16 → rb1.simd.v1 = dup4x32 0xfffc0000#32 →
      rb1.simd.v2 = 0#128 → rb1.simd.v6 = 0x0b0a0a09080707060504040302010100#128 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3f84#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗ ptsToUninit (spF + 0x8a0#64) 16 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3f6c#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗
        ptsTo (spF + 0x8a0#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecPkPre3 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3f6c#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x3f6c) (len := 0x0018)
      kyberDecapsNeonAtom_bytes_len pkDeser_slice_eq (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  subst hsp
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecPkPre3 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3f6c#64)) ∗
      regsOwn rb ∗ ptsTo (rb.sp + 0x8a0#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗
      (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_kyber_seg segDecPkPre3 segDecPkPre3_len segDecPkPre3_norel segDecPkPre3_al to 0x0018
  apply bind_regs; intro rb1 hrb1
  refine reaches_demote_ptsTo (addr := rb.sp + 0x8a0#64)
    (bs := leBytes128 0x0b0a0a09080707060504040302010100#128) (n := 16)
    (AtomSep.Pure.leBytes128_length _) (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3f6c#64)).atomAddr
      segDecPkPre3.id + 0x0018#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x3f84#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_frame)
    (hcont rb1 (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩)
      (by subst hrb1; exact mapSimdLanes_3329_eq)
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl))

private theorem step_pk_post3 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 →
      rb1.x0 = spF + 0x5ee0#64 → rb1.x1 = spF + 0x10c0#64 → rb1.x2 = 0x200#64 →
      rb1.x20 = rb.x20 ∧ rb1.x22 = spF + 0x10c0#64 ∧ rb1.x26 = rb.x26 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x4088#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x4064#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecPkPost3 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x4064#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x4064) (len := 0x0024)
      kyberDecapsNeonAtom_bytes_len pkDeser_slice_eq (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  subst hsp
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecPkPost3 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x4064#64)) ∗
      regsOwn rb ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_kyber_seg segDecPkPost3 segDecPkPost3_len segDecPkPost3_norel segDecPkPost3_al to 0x0024
  apply bind_regs; intro rb1 hrb1
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x4064#64)).atomAddr
      segDecPkPost3.id + 0x0024#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x4088#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_frame)
    (hcont rb1 (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; dsimp only; rw [BitVec.add_assoc]; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl⟩))

/-! ## 2. Composed `step_decaps_pk_deser` (`+0x3c04 .. +0x408c`) -/

theorem step_decaps_pk_deser {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : Kyber1024Placement pl)
    {dqSk : Dfrac} {sk : List.Vector (BitVec 8) 3168}
    {rb : MachineRegs} {spF skPtr : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hspF_va : spF.toNat + 34800 ≤ 2 ^ 64)
    (hspF_al : spF.toNat % 16 = 0)
    (hsp : rb.sp = spF) (hx29 : rb.x29 = spF + 0x8830#64)
    (hx19 : rb.x19 = spF + 0x10c0#64) (hx20 : rb.x20 = spF + 0x7058#64)
    (hx22 : rb.x22 = spF + 0x38e0#64) (hx24 : rb.x24 = skPtr + 0x180#64)
    (hx26 : rb.x26 = spF + 0x6f50#64)
    (hcont : ∀ (rbOut : MachineRegs) (tHat0Bs tHat1Bs tHat2Bs tHat3Bs : List (BitVec 8)),
      rbOut.sp = spF → rbOut.x29 = spF + 0x8830#64 →
      rbOut.x20 = spF + 0x7058#64 → rbOut.x22 = spF + 0x10c0#64 →
      rbOut.x26 = spF + 0x6f50#64 →
      tHat0Bs.length = 512 → tHat1Bs.length = 512 →
      tHat2Bs.length = 512 → tHat3Bs.length = 512 →
      PolyBounded16 3328 (bytesToPoly16 tHat0Bs) →
      PolyBounded16 3328 (bytesToPoly16 tHat1Bs) →
      PolyBounded16 3328 (bytesToPoly16 tHat2Bs) →
      PolyBounded16 3328 (bytesToPoly16 tHat3Bs) →
      PolyRepresents (bytesToPoly16 tHat0Bs) (byteDecodeMod 12 ((sk.toList.drop 1536).take 384)) →
      PolyRepresents (bytesToPoly16 tHat1Bs) (byteDecodeMod 12 ((sk.toList.drop 1920).take 384)) →
      PolyRepresents (bytesToPoly16 tHat2Bs) (byteDecodeMod 12 ((sk.toList.drop 2304).take 384)) →
      PolyRepresents (bytesToPoly16 tHat3Bs) (byteDecodeMod 12 ((sk.toList.drop 2688).take 384)) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x408c#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
          ptsTo skPtr dqSk sk.toList ∗
          ptsToUninit (spF + 0x8a0#64) 16 ∗
          ptsToUninit (spF + 0x10c0#64) 512 ∗
          ptsTo (spF + 0x58e0#64) .full tHat0Bs ∗
          ptsTo (spF + 0x5ae0#64) .full tHat1Bs ∗
          ptsTo (spF + 0x5ce0#64) .full tHat2Bs ∗
          ptsTo (spF + 0x5ee0#64) .full tHat3Bs ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3c04#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsTo skPtr dqSk sk.toList ∗
        ptsTo (spF + 0x8a0#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗
        ptsToUninit (spF + 0x10c0#64) 512 ∗
        ptsToUninit (spF + 0x58e0#64) 0x800 ∗ R) post := by
  have hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl := by
    dsimp only [Kyber1024LoadedCtx]; sep_cancel
  have hsk_len : sk.toList.length = 3168 := sk.2
  have h58e0_split :
      ptsToUninit (spF + 0x58e0#64) 0x800 =
        (ptsToUninit (spF + 0x58e0#64) 512 ∗ ptsToUninit (spF + 0x5ae0#64) 512 ∗
         ptsToUninit (spF + 0x5ce0#64) 512 ∗ ptsToUninit (spF + 0x5ee0#64) 512) := by
    rw [uninit_split_at spF 0x58e0 512 1536, uninit_split_at spF 0x5ae0 512 1024,
        uninit_split_at spF 0x5ce0 512 512]
  let pk0Bs := (sk.toList.drop 1536).take 384
  let pk1Bs := (sk.toList.drop 1920).take 384
  let pk2Bs := (sk.toList.drop 2304).take 384
  let pk3Bs := (sk.toList.drop 2688).take 384
  have hpk0_len : pk0Bs.length = 384 := by dsimp [pk0Bs]; simp
  have hpk1_len : pk1Bs.length = 384 := by dsimp [pk1Bs]; simp
  have hpk2_len : pk2Bs.length = 384 := by dsimp [pk2Bs]; simp
  have hpk3_len : pk3Bs.length = 384 := by dsimp [pk3Bs]; simp
  have hsk_split :
      ptsTo skPtr dqSk sk.toList =
        (ptsTo skPtr dqSk (sk.toList.take 1536) ∗
         ptsTo (skPtr + 0x600#64) dqSk pk0Bs ∗
         ptsTo (skPtr + 0x780#64) dqSk pk1Bs ∗
         ptsTo (skPtr + 0x900#64) dqSk pk2Bs ∗
         ptsTo (skPtr + 0xa80#64) dqSk pk3Bs ∗
         ptsTo (skPtr + 0xc00#64) dqSk (sk.toList.drop 3072)) := by
    have s0 := ptsTo_split_three_eq (base := skPtr) (dq := dqSk) (bs := sk.toList)
      (off := 1536) (len := 384) (by omega) (by omega)
    have s1 := ptsTo_split_three_eq (base := skPtr + 0x780#64) (dq := dqSk)
      (bs := sk.toList.drop 1920) (off := 0) (len := 384)
      (by rw [List.length_drop, hsk_len]; decide) (by rw [List.length_drop, hsk_len]; decide)
    have s2 := ptsTo_split_three_eq (base := skPtr + 0x900#64) (dq := dqSk)
      (bs := sk.toList.drop 2304) (off := 0) (len := 384)
      (by rw [List.length_drop, hsk_len]; decide) (by rw [List.length_drop, hsk_len]; decide)
    have s3 := ptsTo_split_three_eq (base := skPtr + 0xa80#64) (dq := dqSk)
      (bs := sk.toList.drop 2688) (off := 0) (len := 384)
      (by rw [List.length_drop, hsk_len]; decide) (by rw [List.length_drop, hsk_len]; decide)
    have hb1 : (1920#64 : BitVec 64) + 384#64 = 2304#64 := rfl
    have hb2 : (2304#64 : BitVec 64) + 384#64 = 2688#64 := rfl
    have hb3 : (2688#64 : BitVec 64) + 384#64 = 3072#64 := rfl
    simp only [List.take_zero, AtomSep.ptsTo_nil, AtomSep.emp_sepConj,
      List.drop_drop, Nat.add_zero, Nat.reduceAdd, BitVec.add_zero, BitVec.add_assoc,
      hb1, hb2, hb3] at s0 s1 s2 s3
    dsimp only [pk0Bs, pk1Bs, pk2Bs, pk3Bs]
    rw [s0, s1, s2, s3]
  let skRest : SepProp :=
    ptsTo skPtr dqSk (sk.toList.take 1536) ∗
    ptsTo (skPtr + 0xc00#64) dqSk (sk.toList.drop 3072)
  -- tHat[0]: +0x3c04 .. +0x3d24
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗
      ptsTo (spF + 0x8a0#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗
      (StackBelow spF 1136 ∗ ptsTo (skPtr + 0x600#64) dqSk pk0Bs ∗
        ptsTo (skPtr + 0x780#64) dqSk pk1Bs ∗ ptsTo (skPtr + 0x900#64) dqSk pk2Bs ∗
        ptsTo (skPtr + 0xa80#64) dqSk pk3Bs ∗ skRest ∗
        ptsToUninit (spF + 0x10c0#64) 512 ∗ ptsToUninit (spF + 0x58e0#64) 512 ∗
        ptsToUninit (spF + 0x5ae0#64) 512 ∗ ptsToUninit (spF + 0x5ce0#64) 512 ∗
        ptsToUninit (spF + 0x5ee0#64) 512 ∗ R)))
    (by dsimp only [skRest]; sep_rw [hsk_split]; sep_rw [h58e0_split]; sep_frame) ?_
  refine step_pk_pre0 hcode hsp hspF_al hx24
    fun rb1 hsp1 hx29_1 hx8_1 hx9_1 ⟨hx19_1, hx20_1, hx21_1, hx22_1, hx24_1, hx26_1⟩
        hv0_1 hv2_1 hv1_1 hv6_1 => ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb1 ∗ ptsToUninit (spF + 0x10c0#64) 512 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_zero0 hcode hsp1 hspF_al hv0_1 hv2_1
    fun rb2 hsp2 hx29_2 hx8_2 hx9_2 hx19_2 ⟨hx20_2, hx21_2, hx22_2, hx24_2, hx26_2⟩
        hv0_2 hv1_2 hv6_2 => ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb2 ∗ ptsTo (skPtr + 0x600#64) dqSk pk0Bs ∗
      ptsToUninit (spF + 0x10c0#64) 512 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine dec_pk_mod_loop0_3ca8 hcode hpk0_len (hx8_2.trans hx8_1)
    (hx19_2.trans (hx19_1.trans hx19)) (hx9_2.trans hx9_1)
    hv0_2 (hv1_2.trans hv1_1) (hv6_2.trans hv6_1)
    fun rb3 tHat0Bs ⟨_, _, _, _, _, _, hrb3⟩ ht0_len _ ht0_bnd ht0_rep => ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb3 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_pk_post0 (spF := spF) hcode (by subst hrb3; exact hsp2)
    (by subst hrb3; exact hx22_2.trans (hx22_1.trans hx22))
    fun rb4 hsp4 hx29_4 hx0_4 hx1_4 hx2_4 ⟨hx20_4, hx21_4, hx22_4, hx24_4, hx26_4⟩ => ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb4 ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x58e0#64) 512 ∗
        ptsTo (spF + 0x10c0#64) .full tHat0Bs ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine call_memcpy_demote hpl hcode 0x3d20 512 (by decide +kernel) (hpl.veneer_decaps 0x3d20)
    fast_call26_word hsp4 hspF_al hx0_4 hx1_4 (by rw [hx2_4]; rfl) ht0_len
    (sp_off_va hspF_va 0x58e0 512 (by decide)) (sp_off_va hspF_va 0x10c0 512 (by decide))
    fun rb5 hcs5 => ?_
  -- tHat[1]: +0x3d24 .. +0x3e48
  have hx24_5 : rb5.x24 = skPtr + 0x180#64 :=
    hcs5.x24_eq.trans (hx24_4.trans (by subst hrb3; exact hx24_2.trans hx24_1))
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb5 ∗
      ptsTo (spF + 0x8a0#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_pk_pre1 hcode (hcs5.sp_eq.trans hsp4) hspF_al hx24_5
    fun rb6 hsp6 hx29_6 hx8_6 ⟨hx19_6, hx20_6, hx21_6, hx22_6, hx24_6, hx26_6⟩
        hv0_6 hv1_6 hv2_6 hv6_6 => ?_
  have hsub_z1 : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecZero10c0 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3d40#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x3d40) (len := 0x0080)
      kyberDecapsNeonAtom_bytes_len pkDeser_slice_eq (hrel := by decide +kernel)
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb6 ∗ ptsToUninit (spF + 0x10c0#64) 512 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_zero10c0_at hcode 0x3d40 0x3dc0 hsub_z1 rfl hsp6 hspF_al hv2_6 ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb6 ∗ ptsTo (skPtr + 0x780#64) dqSk pk1Bs ∗
      ptsToUninit (spF + 0x10c0#64) 512 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine dec_pk_mod_loop1_3dc0 hcode hpk1_len hx8_6
    (hx22_6.trans (hcs5.x22_eq.trans hx22_4))
    (hx21_6.trans (hcs5.x21_eq.trans (hx21_4.trans (by subst hrb3; exact hx21_2.trans hx21_1))))
    hv0_6 hv1_6 hv6_6
    fun rb7 tHat1Bs ⟨_, _, _, _, _, _, _, hrb7⟩ ht1_len _ ht1_bnd ht1_rep => ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb7 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_pk_post1 (spF := spF) hcode (by subst hrb7; exact hsp6)
    fun rb8 hsp8 hx29_8 hx0_8 hx1_8 hx2_8 ⟨hx19_8, hx20_8, hx22_8, hx24_8, hx26_8⟩ => ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb8 ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x5ae0#64) 512 ∗
        ptsTo (spF + 0x10c0#64) .full tHat1Bs ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine call_memcpy_demote hpl hcode 0x3e44 512 (by decide +kernel) (hpl.veneer_decaps 0x3e44)
    fast_call26_word hsp8 hspF_al hx0_8 hx1_8 (by rw [hx2_8]; rfl) ht1_len
    (sp_off_va hspF_va 0x5ae0 512 (by decide)) (sp_off_va hspF_va 0x10c0 512 (by decide))
    fun rb9 hcs9 => ?_
  -- tHat[2]: +0x3e48 .. +0x3f6c
  have hx24_9 : rb9.x24 = skPtr + 0x180#64 :=
    hcs9.x24_eq.trans (hx24_8.trans (by subst hrb7; exact hx24_6))
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb9 ∗
      ptsTo (spF + 0x8a0#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_pk_pre2 hcode (hcs9.sp_eq.trans hsp8) hspF_al hx24_9
    fun rb10 hsp10 hx29_10 hx8_10 ⟨hx19_10, hx20_10, hx21_10, hx22_10, _, hx26_10⟩
        hv0_10 hv1_10 hv2_10 hv6_10 => ?_
  have hsub_z2 : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecZero10c0 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3e64#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x3e64) (len := 0x0080)
      kyberDecapsNeonAtom_bytes_len pkDeser_slice_eq (hrel := by decide +kernel)
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb10 ∗ ptsToUninit (spF + 0x10c0#64) 512 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_zero10c0_at hcode 0x3e64 0x3ee4 hsub_z2 rfl hsp10 hspF_al hv2_10 ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb10 ∗ ptsTo (skPtr + 0x900#64) dqSk pk2Bs ∗
      ptsToUninit (spF + 0x10c0#64) 512 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine dec_pk_mod_loop2_3ee4 hcode hpk2_len hx8_10
    (hx22_10.trans (hcs9.x22_eq.trans hx22_8))
    (hx19_10.trans (hcs9.x19_eq.trans (hx19_8.trans (by subst hrb7; exact hx19_6))))
    hv0_10 hv1_10 hv6_10
    fun rb11 tHat2Bs ⟨_, _, _, _, _, _, _, hrb11⟩ ht2_len _ ht2_bnd ht2_rep => ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb11 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_pk_post2 (spF := spF) hcode (by subst hrb11; exact hsp10)
    fun rb12 hsp12 hx29_12 hx0_12 hx1_12 hx2_12 ⟨hx19_12, hx20_12, hx21_12, _, hx26_12⟩ => ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb12 ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x5ce0#64) 512 ∗
        ptsTo (spF + 0x10c0#64) .full tHat2Bs ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine call_memcpy_demote hpl hcode 0x3f68 512 (by decide +kernel) (hpl.veneer_decaps 0x3f68)
    fast_call26_word hsp12 hspF_al hx0_12 hx1_12 (by rw [hx2_12]; rfl) ht2_len
    (sp_off_va hspF_va 0x5ce0 512 (by decide)) (sp_off_va hspF_va 0x10c0 512 (by decide))
    fun rb13 hcs13 => ?_
  -- tHat[3]: +0x3f6c .. +0x408c
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb13 ∗
      ptsTo (spF + 0x8a0#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128) ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_pk_pre3 hcode (hcs13.sp_eq.trans hsp12) hspF_al
    fun rb14 hsp14 hx29_14 hx8_14 ⟨hx19_14, hx20_14, hx21_14, hx26_14⟩
        hv0_14 hv1_14 hv2_14 hv6_14 => ?_
  have hsub_z3 : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecZero10c0 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3f84#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x3f84) (len := 0x0080)
      kyberDecapsNeonAtom_bytes_len pkDeser_slice_eq (hrel := by decide +kernel)
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb14 ∗ ptsToUninit (spF + 0x10c0#64) 512 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_zero10c0_at hcode 0x3f84 0x4004 hsub_z3 rfl hsp14 hspF_al hv2_14 ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb14 ∗ ptsTo (skPtr + 0xa80#64) dqSk pk3Bs ∗
      ptsToUninit (spF + 0x10c0#64) 512 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine dec_pk_mod_loop3_4004 hcode hpk3_len hx8_14
    (hx19_14.trans (hcs13.x19_eq.trans hx19_12))
    (hx21_14.trans (hcs13.x21_eq.trans (hx21_12.trans (by subst hrb11; exact hx21_10))))
    hv0_14 hv1_14 hv6_14
    fun rb15 tHat3Bs ⟨_, _, _, _, _, _, _, hrb15⟩ ht3_len _ ht3_bnd ht3_rep => ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb15 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_pk_post3 (spF := spF) hcode (by subst hrb15; exact hsp14)
    fun rb16 hsp16 hx29_16 hx0_16 hx1_16 hx2_16 ⟨hx20_16, hx22_16, hx26_16⟩ => ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb16 ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x5ee0#64) 512 ∗
        ptsTo (spF + 0x10c0#64) .full tHat3Bs ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine call_memcpy_demote hpl hcode 0x4088 512 (by decide +kernel) (hpl.veneer_decaps 0x4088)
    fast_call26_word hsp16 hspF_al hx0_16 hx1_16 (by rw [hx2_16]; rfl) ht3_len
    (sp_off_va hspF_va 0x5ee0 512 (by decide)) (sp_off_va hspF_va 0x10c0 512 (by decide))
    fun rbOut hcsOut => ?_
  have hsp_out : rbOut.sp = spF := hcsOut.sp_eq.trans hsp16
  have hx29_out : rbOut.x29 = spF + 0x8830#64 :=
    hcsOut.x29_eq.trans (hx29_16.trans (by
      subst hrb15; exact hx29_14.trans (hcs13.x29_eq.trans (hx29_12.trans (by
        subst hrb11; exact hx29_10.trans (hcs9.x29_eq.trans (hx29_8.trans (by
          subst hrb7; exact hx29_6.trans (hcs5.x29_eq.trans (hx29_4.trans (by
            subst hrb3; exact hx29_2.trans (hx29_1.trans hx29))))))))))))
  have hx20_out : rbOut.x20 = spF + 0x7058#64 :=
    hcsOut.x20_eq.trans (hx20_16.trans (by
      subst hrb15; exact hx20_14.trans (hcs13.x20_eq.trans (hx20_12.trans (by
        subst hrb11; exact hx20_10.trans (hcs9.x20_eq.trans (hx20_8.trans (by
          subst hrb7; exact hx20_6.trans (hcs5.x20_eq.trans (hx20_4.trans (by
            subst hrb3; exact hx20_2.trans (hx20_1.trans hx20))))))))))))
  have hx22_out : rbOut.x22 = spF + 0x10c0#64 := hcsOut.x22_eq.trans hx22_16
  have hx26_out : rbOut.x26 = spF + 0x6f50#64 :=
    hcsOut.x26_eq.trans (hx26_16.trans (by
      subst hrb15; exact hx26_14.trans (hcs13.x26_eq.trans (hx26_12.trans (by
        subst hrb11; exact hx26_10.trans (hcs9.x26_eq.trans (hx26_8.trans (by
          subst hrb7; exact hx26_6.trans (hcs5.x26_eq.trans (hx26_4.trans (by
            subst hrb3; exact hx26_2.trans (hx26_1.trans hx26))))))))))))
  refine Reaches.mono_pre
    (P' := (ptsTo skPtr dqSk (sk.toList.take 1536) ∗
      ptsTo (skPtr + 0x600#64) dqSk pk0Bs ∗ ptsTo (skPtr + 0x780#64) dqSk pk1Bs ∗
      ptsTo (skPtr + 0x900#64) dqSk pk2Bs ∗ ptsTo (skPtr + 0xa80#64) dqSk pk3Bs ∗
      ptsTo (skPtr + 0xc00#64) dqSk (sk.toList.drop 3072)) ∗ _)
    (by dsimp only [skRest]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  rw [← hsk_split]
  exact Reaches.mono_pre (by sep_frame)
    (hcont rbOut tHat0Bs tHat1Bs tHat2Bs tHat3Bs
      hsp_out hx29_out hx20_out hx22_out hx26_out
      ht0_len ht1_len ht2_len ht3_len
      ht0_bnd ht1_bnd ht2_bnd ht3_bnd
      ht0_rep ht1_rep ht2_rep ht3_rep)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt2
