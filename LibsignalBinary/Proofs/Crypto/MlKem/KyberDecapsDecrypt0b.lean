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
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0a -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress
import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Raw
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SerBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SimdExt
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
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
# Kyber-1024 Decaps `uHat` Copy & `v` `deserialize_5 + decompress_5` Loop (`KyberDecapsDecrypt0b`)

Proves `step_decaps_v_deser5` (`kyberDecapsNeonAtom` `+0x183c .. +0x1958`):
- `+0x183c`: `BL memcpy` copying `uHat0..3` (`2048` B) from `spF + 0x38e0..0x40e0` to
  `spF + 0x10c0..0x18c0`.
- `+0x1840 .. +0x18dc`: reload `x23 = ctPtr` from `[spF + 0x88]` and zero `[spF + 0x6750..0x6950)`.
- `+0x18dc .. +0x1958`: 16-iteration `BL deserialize_5` + NEON `decompress_5` loop producing `vBs`
  (`decodeAndDecompress 5 (ct.toList.drop 1408)`) at `spF + 0x6750..0x6950` for
  `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0b

open Arm64 (leBytes64 leBytes128 word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac MachineRegs Reaches SepPersistent SepProp StackBelow
  ptsTo ptsTo_append ptsToUninit regsOwn
)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open CryptoGames.MLKEM (decodeAndDecompress bytesToPoly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane16 lane32 pack8x16 ext_lane16
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (
  simdXtn4h simdShrn4h16 lane16_simdXtn4h lane16_simdShrn4h16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (neonDecompressLane16)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase (
  deserialize5Sym deserialize5Spec deserialize5Spec_frameX30 deserialize5Out_eq_chunk
  decodeCoeff16 deserializeChunk16Bytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
  uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem (slots16 reaches_restore_slots16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base (polyPairPrefixBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Raw (
  uninitSlots_step32 ptsTo_polyPairPrefixBytes_snoc32 ptsToUninit512_init_pairs
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (
  Kyber1024Placement Kyber1024LoadedCtx kyberCtx_deserialize5_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (
  bind_regs with_subAtom step_call26_kyber
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (
  uninit_split_at ptsTo_merge_at reaches_demote_ptsTo
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDeserS0 (
  sp_off_va call_memcpy_demote
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0a (
  hwDecompVec hwDecompVec_eq deserializeChunk16Bytes_eq_leBytes128_pair
  decompPairAt decompPoly_spec ptsTo_focus_slice
)

@[expose] def segDecVSetup   : CodeAtom := subAtom 5200 (kyber_slice_bytes% kyberDecapsNeonAtom 0x1840 0x001c)
@[expose] def segDecZero6750 : CodeAtom := subAtom 5201 (kyber_slice_bytes% kyberDecapsNeonAtom 0x185c 0x0080)
@[expose] def segDecVPre     : CodeAtom := subAtom 5202 (kyber_slice_bytes% kyberDecapsNeonAtom 0x18dc 0x0010)
@[expose] def segDecVPost    : CodeAtom := subAtom 5203 (kyber_slice_bytes% kyberDecapsNeonAtom 0x18f0 0x0068)

private theorem segDecVSetup_len : segDecVSetup.bytes.length = 0x001c := rfl
private theorem segDecVSetup_norel : segDecVSetup.relocs = [] := rfl
private theorem segDecVSetup_al : Nat.max segDecVSetup.align 4 % 4 = 0 := rfl
private theorem segDecZero6750_len : segDecZero6750.bytes.length = 0x0080 := rfl
private theorem segDecZero6750_norel : segDecZero6750.relocs = [] := rfl
private theorem segDecZero6750_al : Nat.max segDecZero6750.align 4 % 4 = 0 := rfl
private theorem segDecVPre_len : segDecVPre.bytes.length = 0x0010 := rfl
private theorem segDecVPre_norel : segDecVPre.relocs = [] := rfl
private theorem segDecVPre_al : Nat.max segDecVPre.align 4 % 4 = 0 := rfl
private theorem segDecVPost_len : segDecVPost.bytes.length = 0x0068 := rfl
private theorem segDecVPost_norel : segDecVPost.relocs = [] := rfl
private theorem segDecVPost_al : Nat.max segDecVPost.align 4 % 4 = 0 := rfl

private theorem atomsep_simdXtn16_eq (v : BitVec 128) :
    AtomSep.Pure.simdXtn16 v = simdXtn4h v := by
  apply ext_lane16; intro i
  have hl16 : lane16 (AtomSep.Pure.simdXtn16 v) i = AtomSep.Pure.lane16 (AtomSep.Pure.simdXtn16 v) i.val := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [lane16, AtomSep.Pure.lane16, Nat.mul_comm 16, hk]
  rw [hl16, AtomSep.Pure.lane16_simdXtn16 v i.isLt, lane16_simdXtn4h]
  split_ifs with h4
  · congr 1; apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [AtomSep.Pure.lane32, lane32, Nat.mul_comm 32, hk]
  · rfl

private theorem atomsep_simdShrn16_eq (v : BitVec 128) :
    AtomSep.Pure.simdShrn16 v 16 = simdShrn4h16 v := by
  apply ext_lane16; intro i
  have hl16 : lane16 (AtomSep.Pure.simdShrn16 v 16) i = AtomSep.Pure.lane16 (AtomSep.Pure.simdShrn16 v 16) i.val := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [lane16, AtomSep.Pure.lane16, Nat.mul_comm 16, hk]
  rw [hl16, AtomSep.Pure.lane16_simdShrn16 v 16 i.isLt, lane16_simdShrn4h16]
  split_ifs with h4
  · congr 2; apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [AtomSep.Pure.lane32, lane32, Nat.mul_comm 32, hk]
  · rfl

private theorem exists_10_bytes {bs : List (BitVec 8)} (h : bs.length = 10) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9, bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ |
    ⟨b7, _ | ⟨b8, _ | ⟨b9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at h; done)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, rfl⟩

private theorem step_v_setup {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF ctPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = spF → rb'.x29 = rb.x29 →
      rb'.x19 = (spF + 0x6750#64) + 16#64 →
      rb'.x21 = 0x580#64 → rb'.x22 = 0xd01#64 → rb'.x23 = ctPtr →
      rb'.x20 = rb.x20 ∧ rb'.x26 = rb.x26 →
      rb'.simd.v0 = 0#128 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x185c#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗
          ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1840#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗
        ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecVSetup (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x1840#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x1840) (len := 0x001c)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
    sp, pstate, fpsr, simd⟩
  dsimp only at hsp; subst hsp; cases simd
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecVSetup
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x1840#64)) ∗
      regsOwn _ ∗ ptsTo (sp + 0x88#64) .full (leBytes64 ctPtr) ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_kyber_seg segDecVSetup segDecVSetup_len segDecVSetup_norel segDecVSetup_al to 0x001c
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x1840#64)).atomAddr
      segDecVSetup.id + 0x001c#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x185c#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn _ ∗
      (ptsTo (sp + 0x88#64) .full (leBytes64 ctPtr) ∗ R))
    (by sep_frame) ?_
  apply bind_regs; intro rb' hrb'
  exact Reaches.mono_pre (by sep_frame)
    (hcont rb' (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; rw [BitVec.add_assoc]; rfl)
      (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; rfl)
      (by subst hrb'; exact ⟨rfl, rfl⟩) (by subst hrb'; rfl))

private theorem step_zero6750 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF : BitVec 64} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0) (hv0 : rb.simd.v0 = 0#128)
    (hcont : Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x18dc#64)
      (ctx ∗ regsOwn rb ∗ ptsToUninit (spF + 0x6750#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x185c#64)
      (ctx ∗ (regsOwn rb ∗ ptsToUninit (spF + 0x6750#64) 512 ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecZero6750 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x185c#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x185c) (len := 0x0080)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  subst hsp
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecZero6750
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x185c#64)) ∗
      regsOwn rb ∗ ptsToUninit (rb.sp + 0x6750#64) 512 ∗ (ctx ∗ R))
    (by sep_frame) ?_
  have hsplit : ptsToUninit (rb.sp + 0x6750#64) 512 = uninitSlots rb.sp 0x6750 16 32 :=
    ptsToUninit_eq_uninitSlots rb.sp 0x6750 16 32 (by decide)
  sep_rw [hsplit]; dsimp only [uninitSlots]; simp only [Nat.reduceAdd, AtomSep.sepConj_emp]
  conv in regsOwn _ => rw [show rb = { rb with simd := { rb.simd with v0 := 0#128 } } by
    cases rb; rename_i simd; cases simd; dsimp only at hv0 ⊢; subst hv0; rfl]
  sym_kyber_seg segDecZero6750 segDecZero6750_len segDecZero6750_norel segDecZero6750_al to 0x0080
  have hrb_restore : { rb with simd := { rb.simd with v0 := 0#128 } } = rb := by
    cases rb; rename_i simd; cases simd; dsimp only at hv0 ⊢; subst hv0; rfl
  rw [hrb_restore]
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x185c#64)).atomAddr
      segDecZero6750.id + 0x0080#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x18dc#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre
    (P' := slots16 rb.sp 0x6750 (List.replicate 32 0#128) ∗
      (ctx ∗ regsOwn rb ∗ R))
    (by dsimp only [List.replicate, slots16]; simp only [Nat.reduceAdd, AtomSep.sepConj_emp]; sep_frame) ?_
  refine reaches_restore_slots16 0x6750 (List.replicate 32 0#128) (by decide) ?_
  exact Reaches.mono_pre (by sep_frame) hcont

private theorem step_v_loop_pre {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF ctPtr : BitVec 64} {c : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : c < 16) (hsp : rb.sp = spF)
    (hx21 : rb.x21 = BitVec.ofNat 64 (0x580 + 10 * c)) (hx23 : rb.x23 = ctPtr)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = spF → rb'.x29 = rb.x29 →
      rb'.x0 = (ctPtr + 0x580#64) + BitVec.ofNat 64 (10 * c) →
      rb'.x1 = 10#64 → rb'.x8 = spF + 0x38e0#64 →
      rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧
      rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧ rb'.x26 = rb.x26 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x18ec#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x18dc#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ R)) post := by
  have _ := hc
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecVPre (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x18dc#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x18dc) (len := 0x0010)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
    sp, pstate, fpsr, simd⟩
  dsimp only at hsp hx21 hx23; subst hsp hx21 hx23; cases simd
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecVPre
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x18dc#64)) ∗
      regsOwn _ ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_kyber_seg segDecVPre segDecVPre_len segDecVPre_norel segDecVPre_al to 0x0010
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x18dc#64)).atomAddr
      segDecVPre.id + 0x0010#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x18ec#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (P' := Kyber1024LoadedCtx pl ∗ regsOwn _ ∗ R) (by sep_frame) ?_
  apply bind_regs; intro rb' hrb'
  refine hcont rb' (by subst hrb'; rfl) (by subst hrb'; rfl) ?_
    (by subst hrb'; rfl) (by subst hrb'; rfl)
    (by subst hrb'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  subst hrb'; dsimp only
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem cmp_0x620_lt15 {c : Nat} (hc : c < 15) :
    (BitVec.ofNat 64 (0x580 + 10 * c) + 10#64 != 0x620#64) = true := by
  have hall : ∀ j : Fin 15, (BitVec.ofNat 64 (0x580 + 10 * j.val) + 10#64 != 0x620#64) = true := by
    decide
  exact hall ⟨c, hc⟩

private theorem cmp_0x620_eq15 :
    (BitVec.ofNat 64 (0x580 + 10 * 15) + 10#64 != 0x620#64) = false := by
  decide

theorem atomsep_umlal4s_eq (vd vn vm : BitVec 128) :
    Arm64.evalSimdThreeDiff false true 1#2 8#4 vd vn vm =
      Ntt1024Base.simdUmlal4s false vd vn vm := by
  let s0 : AtomSep.SimdRegs := ⟨vn, vm, vd, 0#128, 0#128, 0#128, 0#128, 0#128,
    0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128,
    0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128,
    0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128, 0#128⟩
  let rb : MachineRegs := ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
    0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
    0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
    0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
    ⟨false, false, false, false⟩, 0#32, s0⟩
  have h := Ntt1024SimdExt.evalPure_simdUmlal4s 0#64 false 1#5 0#5 2#5 rb
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdThreeDiffPure?] at h
  simp (config := { decide := true }) only [↓reduceIte] at h
  exact congrArg (fun x => x.2.simd.v2) (Option.some.inj h)

private theorem dup4x32_16_eq :
    (1267650600523377306744775507984#128 : BitVec 128) = Ntt1024Base.dup4x32 16#32 := by decide

section VPostStep
attribute [local irreducible] decodeCoeff16 neonDecompressLane16 pack8x16

private theorem step_v_loop_post {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF : BitVec 64} {chunk : List (BitVec 8)} {c : Nat}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : c < 16) (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hsp_va : spF.toNat + 34800 ≤ 2 ^ 64)
    (hx19 : rb.x19 = ((spF + 0x6750#64) + BitVec.ofNat 64 (32 * c)) + 16#64)
    (hx21 : rb.x21 = BitVec.ofNat 64 (0x580 + 10 * c))
    (hx22 : rb.x22 = 0xd01#64)
    (htaken : c < 15 → ∀ rb' : MachineRegs,
      rb'.sp = spF → rb'.x29 = rb.x29 →
      rb'.x19 = ((spF + 0x6750#64) + BitVec.ofNat 64 (32 * (c + 1))) + 16#64 →
      rb'.x21 = BitVec.ofNat 64 (0x580 + 10 * (c + 1)) →
      rb'.x22 = 0xd01#64 →
      rb'.x20 = rb.x20 ∧ rb'.x23 = rb.x23 ∧ rb'.x26 = rb.x26 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x18dc#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗
          ptsToUninit (spF + 0x38e0#64) 32 ∗
          ptsTo ((spF + 0x6750#64) + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (pack8x16 fun i => neonDecompressLane16 5 (decodeCoeff16 5 chunk i.val)) ++
             leBytes128 (pack8x16 fun i => neonDecompressLane16 5 (decodeCoeff16 5 chunk (8 + i.val)))) ∗
          R) post)
    (hdone : c = 15 → ∀ rb' : MachineRegs,
      rb'.sp = spF → rb'.x29 = rb.x29 →
      rb'.x20 = rb.x20 ∧ rb'.x23 = rb.x23 ∧ rb'.x26 = rb.x26 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1958#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗
          ptsToUninit (spF + 0x38e0#64) 32 ∗
          ptsTo ((spF + 0x6750#64) + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (pack8x16 fun i => neonDecompressLane16 5 (decodeCoeff16 5 chunk i.val)) ++
             leBytes128 (pack8x16 fun i => neonDecompressLane16 5 (decodeCoeff16 5 chunk (8 + i.val)))) ∗
          R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x18f0#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗
        ptsTo (spF + 0x38e0#64) .full (deserializeChunk16Bytes 5 chunk) ∗
        ptsToUninit ((spF + 0x6750#64) + BitVec.ofNat 64 (32 * c)) 32 ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecVPost (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x18f0)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x18f0) (len := 0x0068)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  set raw0 := pack8x16 fun i => decodeCoeff16 5 chunk i.val
  set raw1 := pack8x16 fun i => decodeCoeff16 5 chunk (8 + i.val)
  have hraw_split : ptsTo (spF + 0x38e0#64) .full (deserializeChunk16Bytes 5 chunk) =
      (ptsTo (spF + 0x38e0#64) .full (leBytes128 raw0) ∗
       ptsTo (spF + 0x38f0#64) .full (leBytes128 raw1)) := by
    rw [deserializeChunk16Bytes_eq_leBytes128_pair,
        ptsTo_append (by rw [AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes128_length]; decide),
        AtomSep.Pure.leBytes128_length, BitVec.add_assoc]
    rfl
  have hout_al : ((spF + 0x6750#64) + BitVec.ofNat 64 (32 * c)).toNat % 16 = 0 := by
    have h264 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    have h1 : (spF + 0x6750#64).toNat = spF.toNat + 0x6750 := by
      rw [BitVec.toNat_add_of_lt]; · rfl
      · change spF.toNat + 0x6750 < 2 ^ 64; rw [h264] at hsp_va ⊢; omega
    have h32c : (BitVec.ofNat 64 (32 * c)).toNat = 32 * c := by
      rw [BitVec.toNat_ofNat, h264, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add_of_lt (by rw [h1, h32c]; rw [h264] at hsp_va ⊢; omega), h1, h32c]
    omega
  have hout_va : ((spF + 0x6750#64) + BitVec.ofNat 64 (32 * c)).toNat + 32 ≤ 2 ^ 64 := by
    have h6750 := sp_off_va hsp_va 0x6750 512 (by decide)
    have h32c : (BitVec.ofNat 64 (32 * c)).toNat = 32 * c := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add_of_lt (by rw [h32c]; omega), h32c]; omega
  have hx19_next : (((spF + 0x6750#64) + BitVec.ofNat 64 (32 * c)) + 16#64) + 32#64 =
      ((spF + 0x6750#64) + BitVec.ofNat 64 (32 * (c + 1))) + 16#64 := by
    rw [BitVec.add_assoc _ 16#64 32#64, show (16#64 : BitVec 64) + 32#64 = 32#64 + 16#64 from rfl,
        ← BitVec.add_assoc ((spF + 0x6750#64) + BitVec.ofNat 64 (32 * c)) 32#64 16#64,
        BitVec.add_assoc (spF + 0x6750#64) _ 32#64, ← BitVec.ofNat_add,
        show 32 * c + 32 = 32 * (c + 1) by omega]
  have hx21_next : BitVec.ofNat 64 (0x580 + 10 * c) + 10#64 =
      BitVec.ofNat 64 (0x580 + 10 * (c + 1)) := by
    rw [← BitVec.ofNat_add, show 0x580 + 10 * c + 10 = 0x580 + 10 * (c + 1) by omega]
  refine with_subAtom hcode hsub ?_
  generalize hplSub : shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x18f0) = plSub
  generalize houtPtr : (spF + 0x6750#64) + BitVec.ofNat 64 (32 * c) = outPtr
    at hx19 hout_al hout_va hx19_next htaken hdone ⊢
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
    sp, pstate, fpsr, simd⟩
  dsimp only at hsp hx19 hx21 hx22; subst hsp hx19 hx21 hx22; cases simd
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecVPost plSub ∗
      regsOwn _ ∗ ptsTo (sp + 0x38e0#64) .full (leBytes128 raw0) ∗
      ptsTo (sp + 0x38f0#64) .full (leBytes128 raw1) ∗
      ptsToUninit outPtr 32 ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by sep_rw [hraw_split]; sep_frame) ?_
  sym_kyber_seg segDecVPost segDecVPost_len segDecVPost_norel segDecVPost_al to 0x0064
  set qMul5 := Arm64.mapSimdLanes false 16 0#128 fun _ => 3329#128
  have hqMul5 : qMul5.truncate 64 = 0x0d010d010d010d01#64 := by
    dsimp only [qMul5, Arm64.mapSimdLanes]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    decide
  have hdec0 : hwDecompVec 5 0x10#32 raw0 qMul5 =
      pack8x16 (fun i => neonDecompressLane16 5 (decodeCoeff16 5 chunk i.val)) := by
    rw [hwDecompVec_eq 5 0x10#32 raw0 qMul5 rfl hqMul5]
    apply ext_lane16; intro i; simp [raw0]
  have hdec1 : hwDecompVec 5 0x10#32 raw1 qMul5 =
      pack8x16 (fun i => neonDecompressLane16 5 (decodeCoeff16 5 chunk (8 + i.val))) := by
    rw [hwDecompVec_eq 5 0x10#32 raw1 qMul5 rfl hqMul5]
    apply ext_lane16; intro i; simp [raw1]
  unfold hwDecompVec at hdec0 hdec1
  have hm38e0 : (ptsTo (sp + 0x38e0#64) .full (leBytes128 raw0) ∗
      ptsTo (sp + 0x38f0#64) .full (leBytes128 raw1)) =
      ptsTo (sp + 0x38e0#64) .full (leBytes128 raw0 ++ leBytes128 raw1) := by
    symm
    rw [ptsTo_append (by rw [AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes128_length]; decide),
        AtomSep.Pure.leBytes128_length, BitVec.add_assoc]
    rfl
  sym_branch hbr
  · have hc15 : c < 15 := by
      by_contra hge; have h15 : c = 15 := by omega
      subst h15; exact Bool.false_ne_true (cmp_0x620_eq15.symm.trans hbr)
    subst hplSub
    rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x18f0)).atomAddr
        segDecVPost.id - 20#64 =
        pl.atomAddr kyberDecapsNeonAtom.id + 0x18dc#64 by
      dsimp [shiftPl]; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    conv in ptsTo outPtr .full _ =>
      simp only [Ntt1024SerBase.atomsep_trn1_8h_eq,
        Ntt1024SerBase.atomsep_ushr4s_eq _ 5 (by decide),
        atomsep_umlal4s_eq, dup4x32_16_eq, atomsep_simdXtn16_eq, atomsep_simdShrn16_eq]
      rw [hdec0, hdec1]
    refine reaches_demote_ptsTo (addr := sp + 0x38e0#64) (bs := leBytes128 raw0 ++ leBytes128 raw1)
      (n := 32)
      (by rw [List.length_append, AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes128_length])
      (by sep_rw [hm38e0]; sep_cancel; exact AtomSep.Entails.rfl) ?_
    refine Reaches.mono_pre
      (P' := Kyber1024LoadedCtx pl ∗ regsOwn _ ∗
        (ptsToUninit (sp + 0x38e0#64) 32 ∗
          ptsTo outPtr .full
            (leBytes128 (pack8x16 fun i => neonDecompressLane16 5 (decodeCoeff16 5 chunk i.val)) ++
             leBytes128 (pack8x16 fun i => neonDecompressLane16 5 (decodeCoeff16 5 chunk (8 + i.val)))) ∗ R))
      (by sep_frame) ?_
    apply bind_regs; intro rb' hrb'
    refine Reaches.mono_pre (by sep_frame)
      (htaken hc15 rb' (by subst hrb'; rfl) (by subst hrb'; rfl)
        (by subst hrb'; rw [← hx19_next, BitVec.add_assoc]; rfl) (by subst hrb'; exact hx21_next)
        (by subst hrb'; rfl) (by subst hrb'; exact ⟨rfl, rfl, rfl⟩))
  · have hc15 : c = 15 := by
      by_contra hne; exact Bool.false_ne_true (hbr.symm.trans (cmp_0x620_lt15 (by omega)))
    subst hplSub
    rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x18f0)).atomAddr
        segDecVPost.id + 104#64 =
        pl.atomAddr kyberDecapsNeonAtom.id + 0x1958#64 by
      dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
    conv in ptsTo outPtr .full _ =>
      simp only [Ntt1024SerBase.atomsep_trn1_8h_eq,
        Ntt1024SerBase.atomsep_ushr4s_eq _ 5 (by decide),
        atomsep_umlal4s_eq, dup4x32_16_eq, atomsep_simdXtn16_eq, atomsep_simdShrn16_eq]
      rw [hdec0, hdec1]
    refine reaches_demote_ptsTo (addr := sp + 0x38e0#64) (bs := leBytes128 raw0 ++ leBytes128 raw1)
      (n := 32)
      (by rw [List.length_append, AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes128_length])
      (by sep_rw [hm38e0]; sep_cancel; exact AtomSep.Entails.rfl) ?_
    refine Reaches.mono_pre
      (P' := Kyber1024LoadedCtx pl ∗ regsOwn _ ∗
        (ptsToUninit (sp + 0x38e0#64) 32 ∗
          ptsTo outPtr .full
            (leBytes128 (pack8x16 fun i => neonDecompressLane16 5 (decodeCoeff16 5 chunk i.val)) ++
             leBytes128 (pack8x16 fun i => neonDecompressLane16 5 (decodeCoeff16 5 chunk (8 + i.val)))) ∗ R))
      (by sep_frame) ?_
    apply bind_regs; intro rb' hrb'
    exact Reaches.mono_pre (by sep_frame)
      (hdone hc15 rb' (by subst hrb'; rfl) (by subst hrb'; rfl)
        (by subst hrb'; exact ⟨rfl, rfl, rfl⟩))

end VPostStep

private theorem step_v_loop_from (m : Nat) :
    ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement},
      Kyber1024Placement pl →
      (Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl) →
      ∀ {rb : MachineRegs} {spF ctPtr : BitVec 64} {dqCt : Dfrac} {vIn : List (BitVec 8)}
      {R : SepProp} {post : BitVec 64 → SepProp},
      m < 16 → vIn.length = 160 →
      spF.toNat % 16 = 0 → spF.toNat + 34800 ≤ 2 ^ 64 →
      rb.sp = spF →
      rb.x19 = ((spF + 0x6750#64) + BitVec.ofNat 64 (32 * (15 - m))) + 16#64 →
      rb.x21 = BitVec.ofNat 64 (0x580 + 10 * (15 - m)) →
      rb.x22 = 0xd01#64 → rb.x23 = ctPtr →
      (∀ rb' : MachineRegs,
        rb'.sp = spF → rb'.x29 = rb.x29 →
        rb'.x20 = rb.x20 ∧ rb'.x23 = ctPtr ∧ rb'.x26 = rb.x26 →
        Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1958#64)
          (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow spF 1136 ∗
            ptsTo (ctPtr + 0x580#64) dqCt vIn ∗
            ptsToUninit (spF + 0x38e0#64) 32 ∗
            ptsTo (spF + 0x6750#64) .full (polyPairPrefixBytes (decompPairAt 5 vIn) 16) ∗
            R) post) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x18dc#64)
        (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ StackBelow spF 1136 ∗
          ptsTo (ctPtr + 0x580#64) dqCt vIn ∗
          ptsToUninit (spF + 0x38e0#64) 32 ∗
          ptsTo (spF + 0x6750#64) .full (polyPairPrefixBytes (decompPairAt 5 vIn) (15 - m)) ∗
          uninitSlots (spF + 0x6750#64) (32 * (15 - m)) 32 (16 - (15 - m)) ∗ R)) post := by
  induction m with
  | zero =>
    intro onExit pl hpl hcode rb spF ctPtr dqCt vIn R post
      _ hvIn hsp_al hsp_va hsp hx19 hx21 hx22 hx23 hfin
    have hfocus := ptsTo_focus_slice (srcPtr := ctPtr + 0x580#64) (dq := dqCt) (bs := vIn)
      10 160 hvIn 15 (by decide)
    have huninit := uninitSlots_step32 (spF + 0x6750#64) 15 (by decide)
    have hchunk_len : (AtomSep.Pure.readSlice vIn (10 * 15) 10).length = 10 :=
      AtomSep.Pure.readSlice_length (by omega)
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, hchunk_eq⟩ := exists_10_bytes hchunk_len
    refine step_v_loop_pre hcode (c := 15) (by decide) hsp hx21 hx23
      fun rb1 hsp1 hx29_1 hx0_1 hx1_1 hx8_1 ⟨hx19_1, hx20_1, hx21_1, hx22_1, hx23_1, hx26_1⟩ => ?_
    refine Reaches.mono_pre
      (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
        (StackBelow spF 1136 ∗
          ptsTo ((ctPtr + 0x580#64) + BitVec.ofNat 64 (10 * 15)) dqCt [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] ∗
          ptsToUninit (spF + 0x38e0#64) 32 ∗ _))
      (by sep_rw [hfocus]; rw [hchunk_eq]; sep_cancel; exact AtomSep.Entails.rfl) ?_
    refine step_call26_kyber (cap := 1136)
      (r := { offset := 0x18ec, kind := .call26, target := .sym deserialize5Sym false, addend := 0 })
      (deserialize5Spec_frameX30 dqCt b0 b1 b2 b3 b4 b5 b6 b7 b8 b9)
      hcode (by decide +kernel) (hpl.veneer_decaps 0x18ec) rfl
      (kyberCtx_deserialize5_ok hpl dqCt b0 b1 b2 b3 b4 b5 b6 b7 b8 b9)
      (hkind := rfl) (hadd := rfl) (hndef := rfl) (hw0 := by decide +kernel)
      (hsp := by rw [hsp1]; exact hsp_al) (hcap := by dsimp [deserialize5Spec]; decide)
      (hpre := by
        dsimp -zeta only [deserialize5Spec]
        rw [hsp1, hx0_1, hx8_1, eq_true (show 10 ≤ rb1.x1.toNat by rw [hx1_1]; decide),
            AtomSep.pure_true, AtomSep.emp_sepConj]
        sep_cancel; exact AtomSep.Entails.rfl)
      (hcont := fun rb2 hcs2 => ?_)
    dsimp only [deserialize5Spec]; rw [hsp1, hx0_1, hx8_1, deserialize5Out_eq_chunk, ← hchunk_eq]
    refine Reaches.mono_pre
      (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb2 ∗
        ptsTo (spF + 0x38e0#64) .full (deserializeChunk16Bytes 5 (AtomSep.Pure.readSlice vIn (10 * 15) 10)) ∗
        ptsToUninit ((spF + 0x6750#64) + BitVec.ofNat 64 (32 * 15)) 32 ∗
        (StackBelow spF 1136 ∗ ptsTo (ctPtr + 0x580#64) dqCt vIn ∗
          ptsTo (spF + 0x6750#64) .full (polyPairPrefixBytes (decompPairAt 5 vIn) 15) ∗ R)))
      (by
        sep_rw [huninit]
        rw [show uninitSlots (spF + 0x6750#64) (32 * (15 + 1)) 32 (16 - (15 + 1)) = AtomSep.emp from rfl]
        sep_rw [← hfocus]
        sep_frame) ?_
    refine step_v_loop_post hcode (c := 15) (by decide) (hcs2.sp_eq.trans hsp1) hsp_al hsp_va
      (hcs2.x19_eq.trans (hx19_1.trans hx19)) (hcs2.x21_eq.trans (hx21_1.trans hx21))
      (hcs2.x22_eq.trans (hx22_1.trans hx22))
      (fun hlt => absurd hlt (by decide))
      (fun _ rb3 hsp3 hx29_3 ⟨hx20_3, hx23_3, hx26_3⟩ => ?_)
    have hmerge := ptsTo_polyPairPrefixBytes_snoc32 (spF + 0x6750#64) (decompPairAt 5 vIn) 15 (by decide)
    dsimp only [decompPairAt, show 2 * 5 * 15 = 10 * 15 from rfl, show 2 * 5 = 10 from rfl] at hmerge
    refine Reaches.mono_pre (by sep_rw [hmerge]; sep_frame)
      (hfin rb3 hsp3 (hx29_3.trans (hcs2.x29_eq.trans hx29_1))
        ⟨hx20_3.trans (hcs2.x20_eq.trans hx20_1),
         hx23_3.trans (hcs2.x23_eq.trans (hx23_1.trans hx23)),
         hx26_3.trans (hcs2.x26_eq.trans hx26_1)⟩)
  | succ k ih =>
    intro onExit pl hpl hcode rb spF ctPtr dqCt vIn R post
      hm hvIn hsp_al hsp_va hsp hx19 hx21 hx22 hx23 hfin
    set c := 15 - (k + 1)
    have hc16 : c < 16 := by omega
    have hc_succ : c + 1 = 15 - k := by omega
    have hfocus := ptsTo_focus_slice (srcPtr := ctPtr + 0x580#64) (dq := dqCt) (bs := vIn)
      10 160 hvIn c (by omega)
    have huninit := uninitSlots_step32 (spF + 0x6750#64) c hc16
    have hchunk_len : (AtomSep.Pure.readSlice vIn (10 * c) 10).length = 10 :=
      AtomSep.Pure.readSlice_length (by omega)
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, hchunk_eq⟩ := exists_10_bytes hchunk_len
    refine step_v_loop_pre hcode hc16 hsp hx21 hx23
      fun rb1 hsp1 hx29_1 hx0_1 hx1_1 hx8_1 ⟨hx19_1, hx20_1, hx21_1, hx22_1, hx23_1, hx26_1⟩ => ?_
    refine Reaches.mono_pre
      (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
        (StackBelow spF 1136 ∗
          ptsTo ((ctPtr + 0x580#64) + BitVec.ofNat 64 (10 * c)) dqCt [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] ∗
          ptsToUninit (spF + 0x38e0#64) 32 ∗ _))
      (by sep_rw [hfocus]; rw [hchunk_eq]; sep_cancel; exact AtomSep.Entails.rfl) ?_
    refine step_call26_kyber (cap := 1136)
      (r := { offset := 0x18ec, kind := .call26, target := .sym deserialize5Sym false, addend := 0 })
      (deserialize5Spec_frameX30 dqCt b0 b1 b2 b3 b4 b5 b6 b7 b8 b9)
      hcode (by decide +kernel) (hpl.veneer_decaps 0x18ec) rfl
      (kyberCtx_deserialize5_ok hpl dqCt b0 b1 b2 b3 b4 b5 b6 b7 b8 b9)
      (hkind := rfl) (hadd := rfl) (hndef := rfl) (hw0 := by decide +kernel)
      (hsp := by rw [hsp1]; exact hsp_al) (hcap := by dsimp [deserialize5Spec]; decide)
      (hpre := by
        dsimp -zeta only [deserialize5Spec]
        rw [hsp1, hx0_1, hx8_1, eq_true (show 10 ≤ rb1.x1.toNat by rw [hx1_1]; decide),
            AtomSep.pure_true, AtomSep.emp_sepConj]
        sep_cancel; exact AtomSep.Entails.rfl)
      (hcont := fun rb2 hcs2 => ?_)
    dsimp only [deserialize5Spec]; rw [hsp1, hx0_1, hx8_1, deserialize5Out_eq_chunk, ← hchunk_eq]
    refine Reaches.mono_pre
      (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb2 ∗
        ptsTo (spF + 0x38e0#64) .full (deserializeChunk16Bytes 5 (AtomSep.Pure.readSlice vIn (10 * c) 10)) ∗
        ptsToUninit ((spF + 0x6750#64) + BitVec.ofNat 64 (32 * c)) 32 ∗
        (StackBelow spF 1136 ∗ ptsTo (ctPtr + 0x580#64) dqCt vIn ∗
          ptsTo (spF + 0x6750#64) .full (polyPairPrefixBytes (decompPairAt 5 vIn) c) ∗
          uninitSlots (spF + 0x6750#64) (32 * (c + 1)) 32 (16 - (c + 1)) ∗ R)))
      (by sep_rw [huninit]; sep_rw [← hfocus]; sep_frame) ?_
    refine step_v_loop_post hcode hc16 (hcs2.sp_eq.trans hsp1) hsp_al hsp_va
      (hcs2.x19_eq.trans (hx19_1.trans hx19)) (hcs2.x21_eq.trans (hx21_1.trans hx21))
      (hcs2.x22_eq.trans (hx22_1.trans hx22))
      (fun _ rb3 hsp3 hx29_3 hx19_3 hx21_3 hx22_3 ⟨hx20_3, hx23_3, hx26_3⟩ => ?_)
      (fun h15 => by omega)
    have hmerge := ptsTo_polyPairPrefixBytes_snoc32 (spF + 0x6750#64) (decompPairAt 5 vIn) c hc16
    dsimp only [decompPairAt, show 2 * 5 * c = 10 * c by omega, show 2 * 5 = 10 from rfl] at hmerge
    refine Reaches.mono_pre
      (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb3 ∗ StackBelow spF 1136 ∗
        ptsTo (ctPtr + 0x580#64) dqCt vIn ∗ ptsToUninit (spF + 0x38e0#64) 32 ∗
        ptsTo (spF + 0x6750#64) .full (polyPairPrefixBytes (decompPairAt 5 vIn) (15 - k)) ∗
        uninitSlots (spF + 0x6750#64) (32 * (15 - k)) 32 (16 - (15 - k)) ∗ R))
      (by sep_rw [hmerge]; rw [hc_succ]; sep_frame) ?_
    refine ih hpl hcode (by omega) hvIn hsp_al hsp_va hsp3
      (by rw [← hc_succ]; exact hx19_3) (by rw [← hc_succ]; exact hx21_3) hx22_3
      (hx23_3.trans (hcs2.x23_eq.trans (hx23_1.trans hx23)))
      (fun rb4 hsp4 hx29_4 ⟨hx20_4, hx23_4, hx26_4⟩ => ?_)
    exact hfin rb4 hsp4 (hx29_4.trans (hx29_3.trans (hcs2.x29_eq.trans hx29_1)))
      ⟨hx20_4.trans (hx20_3.trans (hcs2.x20_eq.trans hx20_1)), hx23_4,
       hx26_4.trans (hx26_3.trans (hcs2.x26_eq.trans hx26_1))⟩

/-- `kyberDecapsNeonAtom` `+0x183c .. +0x1958`: copies `uHat0..3` to `spF + 0x10c0..0x18c0` and
    runs `deserialize_5 + decompress_5` on `ct[1408..1568]` into `spF + 0x6750..0x6950`. -/
theorem step_decaps_v_deser5 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : Kyber1024Placement pl)
    (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {dqCt : Dfrac} {ct : List.Vector (BitVec 8) 1568}
    {rb : MachineRegs} {spF ctPtr : BitVec 64}
    {uHat0Bs uHat1Bs uHat2Bs uHat3Bs : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hx29 : rb.x29 = spF + 0x8830#64)
    (hx20 : rb.x20 = spF + 0x7058#64) (hx26 : rb.x26 = spF + 0x6f50#64)
    (hx0 : rb.x0 = spF + 0x10c0#64) (hx1 : rb.x1 = spF + 0x38e0#64) (hx2 : rb.x2 = 0x800#64)
    (hspF_al : spF.toNat % 16 = 0) (hspF_va : spF.toNat + 34800 ≤ 2 ^ 64)
    (hu0 : uHat0Bs.length = 512) (hu1 : uHat1Bs.length = 512)
    (hu2 : uHat2Bs.length = 512) (hu3 : uHat3Bs.length = 512)
    (hcont : ∀ (rbOut : MachineRegs) (vBs : List (BitVec 8)),
      rbOut.sp = spF → rbOut.x29 = spF + 0x8830#64 →
      rbOut.x20 = spF + 0x7058#64 → rbOut.x23 = ctPtr → rbOut.x26 = spF + 0x6f50#64 →
      vBs.length = 512 →
      PolyBounded16 3328 (bytesToPoly16 vBs) →
      PolyRepresents (bytesToPoly16 vBs) (decodeAndDecompress 5 (ct.toList.drop 1408)) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1958#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
          ptsTo ctPtr dqCt ct.toList ∗
          ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗
          ptsTo (spF + 0x10c0#64) .full uHat0Bs ∗
          ptsTo (spF + 0x12c0#64) .full uHat1Bs ∗
          ptsTo (spF + 0x14c0#64) .full uHat2Bs ∗
          ptsTo (spF + 0x16c0#64) .full uHat3Bs ∗
          ptsToUninit (spF + 0x38e0#64) 0x800 ∗
          ptsTo (spF + 0x6750#64) .full vBs ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x183c#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsTo ctPtr dqCt ct.toList ∗
        ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗
        ptsToUninit (spF + 0x10c0#64) 0x800 ∗
        ptsTo (spF + 0x38e0#64) .full uHat0Bs ∗
        ptsTo (spF + 0x3ae0#64) .full uHat1Bs ∗
        ptsTo (spF + 0x3ce0#64) .full uHat2Bs ∗
        ptsTo (spF + 0x3ee0#64) .full uHat3Bs ∗
        ptsToUninit (spF + 0x6750#64) 512 ∗ R) post := by
  have hu_merge38 :
      (ptsTo (spF + 0x38e0#64) .full uHat0Bs ∗ ptsTo (spF + 0x3ae0#64) .full uHat1Bs ∗
       ptsTo (spF + 0x3ce0#64) .full uHat2Bs ∗ ptsTo (spF + 0x3ee0#64) .full uHat3Bs) =
      ptsTo (spF + 0x38e0#64) .full ((uHat0Bs ++ uHat1Bs) ++ (uHat2Bs ++ uHat3Bs)) := by
    have hm01 := ptsTo_merge_at (base := spF) (off := 0x38e0) (dq := .full)
      (bs1 := uHat0Bs) (bs2 := uHat1Bs) (by rw [hu0, hu1]; decide)
    have hm23 := ptsTo_merge_at (base := spF) (off := 0x3ce0) (dq := .full)
      (bs1 := uHat2Bs) (bs2 := uHat3Bs) (by rw [hu2, hu3]; decide)
    have hm03 := ptsTo_merge_at (base := spF) (off := 0x38e0) (dq := .full)
      (bs1 := uHat0Bs ++ uHat1Bs) (bs2 := uHat2Bs ++ uHat3Bs)
      (by simp [hu0, hu1, hu2, hu3])
    rw [hu0] at hm01; rw [hu2] at hm23
    rw [show 0x38e0 + (uHat0Bs ++ uHat1Bs).length = 0x3ce0 by simp [hu0, hu1]] at hm03
    rw [← hm03, ← hm01, ← hm23]; sep_perm
  have hu_split10 :
      ptsTo (spF + 0x10c0#64) .full ((uHat0Bs ++ uHat1Bs) ++ (uHat2Bs ++ uHat3Bs)) =
      (ptsTo (spF + 0x10c0#64) .full uHat0Bs ∗ ptsTo (spF + 0x12c0#64) .full uHat1Bs ∗
       ptsTo (spF + 0x14c0#64) .full uHat2Bs ∗ ptsTo (spF + 0x16c0#64) .full uHat3Bs) := by
    have hm01 := ptsTo_merge_at (base := spF) (off := 0x10c0) (dq := .full)
      (bs1 := uHat0Bs) (bs2 := uHat1Bs) (by rw [hu0, hu1]; decide)
    have hm23 := ptsTo_merge_at (base := spF) (off := 0x14c0) (dq := .full)
      (bs1 := uHat2Bs) (bs2 := uHat3Bs) (by rw [hu2, hu3]; decide)
    have hm03 := ptsTo_merge_at (base := spF) (off := 0x10c0) (dq := .full)
      (bs1 := uHat0Bs ++ uHat1Bs) (bs2 := uHat2Bs ++ uHat3Bs)
      (by simp [hu0, hu1, hu2, hu3])
    rw [hu0] at hm01; rw [hu2] at hm23
    rw [show 0x10c0 + (uHat0Bs ++ uHat1Bs).length = 0x14c0 by simp [hu0, hu1]] at hm03
    rw [← hm03, ← hm01, ← hm23]; sep_perm
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x10c0#64) 0x800 ∗
        ptsTo (spF + 0x38e0#64) .full ((uHat0Bs ++ uHat1Bs) ++ (uHat2Bs ++ uHat3Bs)) ∗ _))
    (by sep_rw [hu_merge38]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine call_memcpy_demote hpl hcode 0x183c 0x800 (by decide +kernel) (hpl.veneer_decaps 0x183c)
    (by decide +kernel) hsp hspF_al hx0 hx1 (by rw [hx2]; rfl)
    (by simp [hu0, hu1, hu2, hu3])
    (sp_off_va hspF_va 0x10c0 0x800 (by decide)) (sp_off_va hspF_va 0x38e0 0x800 (by decide))
    fun rb1 hcs1 => ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb1 ∗
      ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_v_setup hcode (hcs1.sp_eq.trans hsp) hspF_al
    fun rb2 hsp2 hx29_2 hx19_2 hx21_2 hx22_2 hx23_2 ⟨hx20_2, hx26_2⟩ hv0_2 => ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb2 ∗ ptsToUninit (spF + 0x6750#64) 512 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_zero6750 hcode hsp2 hspF_al hv0_2 ?_
  have hct_len : ct.toList.length = 1568 := ct.2
  have hct_split : ptsTo ctPtr dqCt ct.toList =
      (ptsTo ctPtr dqCt (ct.toList.take 1408) ∗
       ptsTo (ctPtr + 0x580#64) dqCt (ct.toList.drop 1408)) := by
    conv_lhs => rw [← List.take_append_drop 1408 ct.toList]
    have ht : (ct.toList.take 1408).length = 1408 := by rw [List.length_take, hct_len]; rfl
    have hd : (ct.toList.drop 1408).length = 160 := by rw [List.length_drop, hct_len]
    rw [ptsTo_append (by rw [ht, hd]; decide), ht]
  have hv_len : (ct.toList.drop 1408).length = 160 := by rw [List.length_drop, hct_len]
  have hs38 := uninit_split_at spF 0x38e0 32 0x7e0
  have hinit6750 := ptsToUninit512_init_pairs (spF + 0x6750#64) (decompPairAt 5 (ct.toList.drop 1408))
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb2 ∗ StackBelow spF 1136 ∗
      ptsTo (ctPtr + 0x580#64) dqCt (ct.toList.drop 1408) ∗
      ptsToUninit (spF + 0x38e0#64) 32 ∗
      ptsTo (spF + 0x6750#64) .full (polyPairPrefixBytes (decompPairAt 5 (ct.toList.drop 1408)) (15 - 15)) ∗
      uninitSlots (spF + 0x6750#64) (32 * (15 - 15)) 32 (16 - (15 - 15)) ∗
      (ptsTo ctPtr dqCt (ct.toList.take 1408) ∗
       ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗
       ptsTo (spF + 0x10c0#64) .full ((uHat0Bs ++ uHat1Bs) ++ (uHat2Bs ++ uHat3Bs)) ∗
       ptsToUninit (spF + 0x3900#64) 0x7e0 ∗ R)))
    (by
      sep_rw [hct_split]; sep_rw [hs38]; sep_rw [hinit6750]
      simp only [Nat.sub_self, Nat.mul_zero]
      sep_frame) ?_
  refine step_v_loop_from 15 hpl hcode (by decide) hv_len hspF_al hspF_va hsp2
    (by simp only [Nat.sub_self, Nat.mul_zero, BitVec.add_zero]; exact hx19_2)
    (by simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]; exact hx21_2)
    hx22_2 hx23_2 fun rbOut hspOut hx29Out ⟨hx20Out, hx23Out, hx26Out⟩ => ?_
  have ⟨hv_out_len, _, hv_bnd, hv_rep⟩ := decompPoly_spec (ct.toList.drop 1408) (Or.inl rfl) hv_len
  refine Reaches.mono_pre
    (by sep_rw [← hct_split]; sep_rw [← hs38]; sep_rw [hu_split10]; sep_frame)
    (hcont rbOut _ hspOut
      (hx29Out.trans (hx29_2.trans (hcs1.x29_eq.trans hx29)))
      (hx20Out.trans (hx20_2.trans (hcs1.x20_eq.trans hx20)))
      hx23Out
      (hx26Out.trans (hx26_2.trans (hcs1.x26_eq.trans hx26)))
      hv_out_len hv_bnd hv_rep)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0b
