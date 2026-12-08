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
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress
import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase
import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserialize
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Raw
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SerBase
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDeserS0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0a
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0b
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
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
# Kyber-1024 Decaps Per-Polynomial `u` `deserialize_11 + decompress_11` (`KyberDecapsUHat0`)

Proves `step_uhat_deser_decomp` (`kyberDecapsNeonAtom` `+0x05f0 .. +0x0720` for outer iteration
`k < 4`), zeroing `[spF + 0x10c0 .. 0x12c0)`, running the 16-iteration `BL deserialize_11` + NEON
`decompress_11` loop on a 352-byte ciphertext slice into `[spF + 0x10c0 .. 0x12c0)`, and copying the
resulting 512-byte polynomial into `spF + BitVec.ofNat 64 (0x38e0 + 512 * k)` while preserving
`v8.truncate 64 = 0x0d010d010d010d01#64` across ABI calls for `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUHat0

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac MachineRegs Reaches SepPersistent SepProp StackBelow
  ptsTo ptsTo_append ptsToUninit regsOwn
)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open CryptoGames.MLKEM (decodeAndDecompress bytesToPoly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane16 lane32 pack8x16 ext_lane16)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (simdXtn4h simdShrn4h16 lane16_simdXtn4h lane16_simdShrn4h16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (neonDecompressLane16)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase (
  deserialize11Sym decodeCoeff16 deserializeChunk16Bytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserialize (
  deserialize11Spec deserialize11Spec_frameX30 deserialize11Out_eq_chunk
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
  Kyber1024Placement Kyber1024LoadedCtx kyberCtx_deserialize11_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (
  bind_regs with_subAtom step_call26_kyber
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (
  uninit_split_at reaches_demote_ptsTo
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDeserS0 (
  sp_off_va call_memcpy_demote
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0a (
  hwDecompVec hwDecompVec_eq deserializeChunk16Bytes_eq_leBytes128_pair
  decompPairAt decompPoly_spec ptsTo_focus_slice
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0b (atomsep_umlal4s_eq)

@[expose] def segDecUHatHdr     : CodeAtom := subAtom 5240 (kyber_slice_bytes% kyberDecapsNeonAtom 0x05f0 0x0014)
@[expose] def segDecUHatZero    : CodeAtom := subAtom 5241 (kyber_slice_bytes% kyberDecapsNeonAtom 0x0604 0x0080)
@[expose] def segDecUHatPre     : CodeAtom := subAtom 5242 (kyber_slice_bytes% kyberDecapsNeonAtom 0x0684 0x0010)
@[expose] def segDecUHatPost    : CodeAtom := subAtom 5243 (kyber_slice_bytes% kyberDecapsNeonAtom 0x0698 0x0068)
@[expose] def segDecUHatCopyPre : CodeAtom := subAtom 5244 (kyber_slice_bytes% kyberDecapsNeonAtom 0x0700 0x001c)

private theorem segDecUHatHdr_len : segDecUHatHdr.bytes.length = 0x0014 := rfl
private theorem segDecUHatHdr_norel : segDecUHatHdr.relocs = [] := rfl
private theorem segDecUHatHdr_al : Nat.max segDecUHatHdr.align 4 % 4 = 0 := rfl
private theorem segDecUHatZero_len : segDecUHatZero.bytes.length = 0x0080 := rfl
private theorem segDecUHatZero_norel : segDecUHatZero.relocs = [] := rfl
private theorem segDecUHatZero_al : Nat.max segDecUHatZero.align 4 % 4 = 0 := rfl
private theorem segDecUHatPre_len : segDecUHatPre.bytes.length = 0x0010 := rfl
private theorem segDecUHatPre_norel : segDecUHatPre.relocs = [] := rfl
private theorem segDecUHatPre_al : Nat.max segDecUHatPre.align 4 % 4 = 0 := rfl
private theorem segDecUHatPost_len : segDecUHatPost.bytes.length = 0x0068 := rfl
private theorem segDecUHatPost_norel : segDecUHatPost.relocs = [] := rfl
private theorem segDecUHatPost_al : Nat.max segDecUHatPost.align 4 % 4 = 0 := rfl
private theorem segDecUHatCopyPre_len : segDecUHatCopyPre.bytes.length = 0x001c := rfl
private theorem segDecUHatCopyPre_norel : segDecUHatCopyPre.relocs = [] := rfl
private theorem segDecUHatCopyPre_al : Nat.max segDecUHatCopyPre.align 4 % 4 = 0 := rfl

private theorem exists_22_bytes {bs : List (BitVec 8)} (h : bs.length = 22) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21,
      bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
            b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ |
    ⟨b7, _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ |
    ⟨b15, _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at h; done)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
    b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, rfl⟩

private theorem step_uhat_hdr {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF srcPtr : BitVec 64} {k : Nat}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hx19 : rb.x19 = srcPtr) (hx22 : rb.x22 = BitVec.ofNat 64 k)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = spF → rb'.x29 = rb.x29 →
      rb'.x0 = srcPtr → rb'.x19 = srcPtr + 352#64 →
      rb'.x21 = 0#64 → rb'.x22 = BitVec.ofNat 64 k → rb'.x28 = BitVec.ofNat 64 (k + 1) →
      rb'.x20 = rb.x20 ∧ rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧
      rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 →
      rb'.simd.v0 = 0#128 → rb'.simd.v8 = rb.simd.v8 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0604#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x05f0#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecUHatHdr (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x05f0#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x05f0) (len := 0x0014)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  subst hsp
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecUHatHdr
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x05f0#64)) ∗
      regsOwn rb ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_kyber_seg segDecUHatHdr segDecUHatHdr_len segDecUHatHdr_norel segDecUHatHdr_al to 0x0014
  apply bind_regs; intro rb' hrb'
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x05f0#64)).atomAddr
      segDecUHatHdr.id + 0x0014#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x0604#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_frame)
    (hcont rb' (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; exact hx19)
      (by subst hrb'; dsimp only; rw [hx19])
      (by subst hrb'; rfl) (by subst hrb'; exact hx22)
      (by subst hrb'; dsimp only; rw [hx22, ← BitVec.ofNat_add])
      (by subst hrb'; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (by subst hrb'; rfl) (by subst hrb'; rfl))

private theorem step_uhat_zero {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF : BitVec 64} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0) (hv0 : rb.simd.v0 = 0#128)
    (hcont : Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0684#64)
      (ctx ∗ regsOwn rb ∗ ptsToUninit (spF + 0x10c0#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0604#64)
      (ctx ∗ (regsOwn rb ∗ ptsToUninit (spF + 0x10c0#64) 512 ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecUHatZero (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0604#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x0604) (len := 0x0080)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  subst hsp
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecUHatZero
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0604#64)) ∗
      regsOwn rb ∗ ptsToUninit (rb.sp + 0x10c0#64) 512 ∗ (ctx ∗ R))
    (by sep_frame) ?_
  sep_rw [ptsToUninit_eq_uninitSlots rb.sp 0x10c0 16 32 (by decide)]
  dsimp only [uninitSlots]; simp only [Nat.reduceAdd, AtomSep.sepConj_emp]
  conv in regsOwn _ => rw [show rb = { rb with simd := { rb.simd with v0 := 0#128 } } by
    cases rb; rename_i simd; cases simd; dsimp only at hv0 ⊢; subst hv0; rfl]
  sym_kyber_seg segDecUHatZero segDecUHatZero_len segDecUHatZero_norel segDecUHatZero_al to 0x0080
  have hrb_restore : { rb with simd := { rb.simd with v0 := 0#128 } } = rb := by
    cases rb; rename_i simd; cases simd; dsimp only at hv0 ⊢; subst hv0; rfl
  rw [hrb_restore]
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0604#64)).atomAddr
      segDecUHatZero.id + 0x0080#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x0684#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre
    (P' := slots16 rb.sp 0x10c0 (List.replicate 32 0#128) ∗ (ctx ∗ regsOwn rb ∗ R))
    (by dsimp only [List.replicate, slots16]; simp only [Nat.reduceAdd, AtomSep.sepConj_emp]; sep_frame) ?_
  refine reaches_restore_slots16 0x10c0 (List.replicate 32 0#128) (by decide) ?_
  exact Reaches.mono_pre (by sep_frame) hcont

private theorem step_uhat_loop_pre {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF srcPtr : BitVec 64} {c : Nat}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : c < 16) (hsp : rb.sp = spF) (hx0 : rb.x0 = srcPtr + BitVec.ofNat 64 (22 * c))
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = spF → rb'.x29 = rb.x29 →
      rb'.x0 = srcPtr + BitVec.ofNat 64 (22 * c) →
      rb'.x1 = 22#64 → rb'.x8 = spF + 0x6f50#64 →
      rb'.x23 = srcPtr + BitVec.ofNat 64 (22 * (c + 1)) →
      rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧
      rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧
      rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 →
      rb'.simd.v8 = rb.simd.v8 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0694#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0684#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ R)) post := by
  have _ := hc
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecUHatPre (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0684#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x0684) (len := 0x0010)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  subst hsp
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecUHatPre
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0684#64)) ∗
      regsOwn rb ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_kyber_seg segDecUHatPre segDecUHatPre_len segDecUHatPre_norel segDecUHatPre_al to 0x0010
  apply bind_regs; intro rb' hrb'
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0684#64)).atomAddr
      segDecUHatPre.id + 0x0010#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x0694#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_frame)
    (hcont rb' (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; exact hx0) (by subst hrb'; rfl)
      (by subst hrb'; rfl)
      (by subst hrb'; dsimp only; rw [hx0, BitVec.add_assoc, ← BitVec.ofNat_add,
            show 22 * c + 22 = 22 * (c + 1) by omega])
      (by subst hrb'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by subst hrb'; rfl))

private theorem cmp_0x200_lt15 {c : Nat} (hc : c < 15) :
    (BitVec.ofNat 64 (32 * c) + 32#64 != 0x200#64) = true := by
  have hall : ∀ j : Fin 15, (BitVec.ofNat 64 (32 * j.val) + 32#64 != 0x200#64) = true := by decide
  exact hall ⟨c, hc⟩

private theorem cmp_0x200_eq15 :
    (BitVec.ofNat 64 (32 * 15) + 32#64 != 0x200#64) = false := by decide

private theorem dup4x32_1024_eq :
    (0x00000400000004000000040000000400#128 : BitVec 128) = Ntt1024Base.dup4x32 0x400#32 := by decide

section UHatPostStep
attribute [local irreducible] decodeCoeff16 neonDecompressLane16 pack8x16

private theorem step_uhat_loop_post {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF : BitVec 64} {chunk : List (BitVec 8)} {c : Nat}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : c < 16) (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hsp_va : spF.toNat + 34800 ≤ 2 ^ 64)
    (hx21 : rb.x21 = BitVec.ofNat 64 (32 * c))
    (hx27 : rb.x27 = spF + 0x10c0#64)
    (hv8 : rb.simd.v8.truncate 64 = 0x0d010d010d010d01#64)
    (htaken : c < 15 → ∀ rb' : MachineRegs,
      rb'.sp = spF → rb'.x29 = rb.x29 →
      rb'.x0 = rb.x23 →
      rb'.x21 = BitVec.ofNat 64 (32 * (c + 1)) →
      rb'.x27 = spF + 0x10c0#64 →
      rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x22 = rb.x22 ∧
      rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧ rb'.x28 = rb.x28 →
      rb'.simd.v8.truncate 64 = 0x0d010d010d010d01#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0684#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗
          ptsToUninit (spF + 0x6f50#64) 32 ∗
          ptsTo ((spF + 0x10c0#64) + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (pack8x16 fun i => neonDecompressLane16 11 (decodeCoeff16 11 chunk i.val)) ++
             leBytes128 (pack8x16 fun i => neonDecompressLane16 11 (decodeCoeff16 11 chunk (8 + i.val)))) ∗
          R) post)
    (hdone : c = 15 → ∀ rb' : MachineRegs,
      rb'.sp = spF → rb'.x29 = rb.x29 →
      rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x22 = rb.x22 ∧
      rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧
      rb'.x27 = spF + 0x10c0#64 ∧ rb'.x28 = rb.x28 →
      rb'.simd.v8.truncate 64 = 0x0d010d010d010d01#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0700#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗
          ptsToUninit (spF + 0x6f50#64) 32 ∗
          ptsTo ((spF + 0x10c0#64) + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (pack8x16 fun i => neonDecompressLane16 11 (decodeCoeff16 11 chunk i.val)) ++
             leBytes128 (pack8x16 fun i => neonDecompressLane16 11 (decodeCoeff16 11 chunk (8 + i.val)))) ∗
          R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0698#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗
        ptsTo (spF + 0x6f50#64) .full (deserializeChunk16Bytes 11 chunk) ∗
        ptsToUninit ((spF + 0x10c0#64) + BitVec.ofNat 64 (32 * c)) 32 ∗ R)) post := by
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecUHatPost
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x0698)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x0698) (len := 0x0068)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  set raw0 := pack8x16 fun i => decodeCoeff16 11 chunk i.val
  set raw1 := pack8x16 fun i => decodeCoeff16 11 chunk (8 + i.val)
  have hraw_split : ptsTo (spF + 0x6f50#64) .full (deserializeChunk16Bytes 11 chunk) =
      (ptsTo (spF + 0x6f50#64) .full (leBytes128 raw0) ∗
       ptsTo (spF + 0x6f60#64) .full (leBytes128 raw1)) := by
    rw [deserializeChunk16Bytes_eq_leBytes128_pair,
        ptsTo_append (by rw [AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes128_length]; decide),
        AtomSep.Pure.leBytes128_length, BitVec.add_assoc]
    rfl
  have hout_al : ((spF + 0x10c0#64) + BitVec.ofNat 64 (32 * c)).toNat % 16 = 0 := by
    have h264 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    have h1 : (spF + 0x10c0#64).toNat = spF.toNat + 0x10c0 := by
      rw [BitVec.toNat_add_of_lt]; · rfl
      · change spF.toNat + 0x10c0 < 2 ^ 64; rw [h264] at hsp_va ⊢; omega
    have h32c : (BitVec.ofNat 64 (32 * c)).toNat = 32 * c := by
      rw [BitVec.toNat_ofNat, h264, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add_of_lt (by rw [h1, h32c]; rw [h264] at hsp_va ⊢; omega), h1, h32c]
    omega
  have hout_va : ((spF + 0x10c0#64) + BitVec.ofNat 64 (32 * c)).toNat + 32 ≤ 2 ^ 64 := by
    have h10c0 := sp_off_va hsp_va 0x10c0 512 (by decide)
    have h32c : (BitVec.ofNat 64 (32 * c)).toNat = 32 * c := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add_of_lt (by rw [h32c]; omega), h32c]; omega
  have hx21_next : BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
    rw [← BitVec.ofNat_add, show 32 * c + 32 = 32 * (c + 1) by omega]
  refine with_subAtom hcode hsub ?_
  generalize hplSub : shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x0698) = plSub
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
    sp, pstate, fpsr, simd⟩
  dsimp only at hsp hx21 hx27 hv8; subst hsp hx21 hx27
  rcases simd with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only at hv8
  have hout_eq : (sp + 0x10c0#64) + BitVec.ofNat 64 (32 * c) =
      sp + BitVec.ofNat 64 (4288 + 32 * c) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hout_eq] at hout_al hout_va
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecUHatPost plSub ∗
      regsOwn _ ∗ ptsTo (sp + 0x6f50#64) .full (leBytes128 raw0) ∗
      ptsTo (sp + 0x6f60#64) .full (leBytes128 raw1) ∗
      ptsToUninit (sp + BitVec.ofNat 64 (4288 + 32 * c)) 32 ∗
      (Kyber1024LoadedCtx pl ∗ R))
    (by sep_rw [hraw_split]; rw [hout_eq]; sep_frame) ?_
  sym_kyber_seg segDecUHatPost segDecUHatPost_len segDecUHatPost_norel segDecUHatPost_al to 0x0064
  have hdec0 : hwDecompVec 11 0x400#32 raw0 v8 =
      pack8x16 (fun i => neonDecompressLane16 11 (decodeCoeff16 11 chunk i.val)) := by
    rw [hwDecompVec_eq 11 0x400#32 raw0 v8 rfl hv8]
    apply ext_lane16; intro i; simp [raw0]
  have hdec1 : hwDecompVec 11 0x400#32 raw1 v8 =
      pack8x16 (fun i => neonDecompressLane16 11 (decodeCoeff16 11 chunk (8 + i.val))) := by
    rw [hwDecompVec_eq 11 0x400#32 raw1 v8 rfl hv8]
    apply ext_lane16; intro i; simp [raw1]
  unfold hwDecompVec at hdec0 hdec1
  have atomsep_simdXtn16_eq (v : BitVec 128) : AtomSep.Pure.simdXtn16 v = simdXtn4h v := by
    apply ext_lane16; intro i
    have hl16 : lane16 (AtomSep.Pure.simdXtn16 v) i = AtomSep.Pure.lane16 (AtomSep.Pure.simdXtn16 v) i.val := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [lane16, AtomSep.Pure.lane16, Nat.mul_comm 16, hk]
    rw [hl16, AtomSep.Pure.lane16_simdXtn16 v i.isLt, lane16_simdXtn4h]
    split_ifs with h4
    · congr 1; apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [AtomSep.Pure.lane32, lane32, Nat.mul_comm 32, hk]
    · rfl
  have atomsep_simdShrn16_eq (v : BitVec 128) : AtomSep.Pure.simdShrn16 v 16 = simdShrn4h16 v := by
    apply ext_lane16; intro i
    have hl16 : lane16 (AtomSep.Pure.simdShrn16 v 16) i = AtomSep.Pure.lane16 (AtomSep.Pure.simdShrn16 v 16) i.val := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [lane16, AtomSep.Pure.lane16, Nat.mul_comm 16, hk]
    rw [hl16, AtomSep.Pure.lane16_simdShrn16 v 16 i.isLt, lane16_simdShrn4h16]
    split_ifs with h4
    · congr 2; apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [AtomSep.Pure.lane32, lane32, Nat.mul_comm 32, hk]
    · rfl
  have hm6f50 : (ptsTo (sp + 0x6f50#64) .full (leBytes128 raw0) ∗
      ptsTo (sp + 0x6f60#64) .full (leBytes128 raw1)) =
      ptsTo (sp + 0x6f50#64) .full (leBytes128 raw0 ++ leBytes128 raw1) := by
    symm
    rw [ptsTo_append (by rw [AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes128_length]; decide),
        AtomSep.Pure.leBytes128_length, BitVec.add_assoc]
    rfl
  sym_branch hbr
  · have hc15 : c < 15 := by
      by_contra hge; have h15 : c = 15 := by omega
      subst h15; exact Bool.false_ne_true (cmp_0x200_eq15.symm.trans hbr)
    subst hplSub
    rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x0698)).atomAddr
        segDecUHatPost.id - 20#64 =
        pl.atomAddr kyberDecapsNeonAtom.id + 0x0684#64 by
      dsimp [shiftPl]; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    conv in ptsTo (sp + BitVec.ofNat 64 (4288 + 32 * c)) .full _ =>
      simp only [Ntt1024SerBase.atomsep_trn1_8h_eq,
        Ntt1024SerBase.atomsep_ushr4s_eq _ 11 (by decide),
        atomsep_umlal4s_eq, dup4x32_1024_eq, atomsep_simdXtn16_eq, atomsep_simdShrn16_eq]
      rw [hdec0, hdec1]
    refine reaches_demote_ptsTo (addr := sp + 0x6f50#64) (bs := leBytes128 raw0 ++ leBytes128 raw1)
      (n := 32)
      (by rw [List.length_append, AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes128_length])
      (by sep_rw [hm6f50]; sep_cancel; exact AtomSep.Entails.rfl) ?_
    refine Reaches.mono_pre
      (P' := Kyber1024LoadedCtx pl ∗ regsOwn _ ∗
        (ptsToUninit (sp + 0x6f50#64) 32 ∗
          ptsTo ((sp + 0x10c0#64) + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (pack8x16 fun i => neonDecompressLane16 11 (decodeCoeff16 11 chunk i.val)) ++
             leBytes128 (pack8x16 fun i => neonDecompressLane16 11 (decodeCoeff16 11 chunk (8 + i.val)))) ∗ R))
      (by rw [← hout_eq]; sep_frame) ?_
    apply bind_regs; intro rb' hrb'
    exact Reaches.mono_pre (by sep_frame)
      (htaken hc15 rb' (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
        (by subst hrb'; exact hx21_next) (by subst hrb'; rfl)
        (by subst hrb'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (by subst hrb'; exact hv8))
  · have hc15 : c = 15 := by
      by_contra hne; exact Bool.false_ne_true (hbr.symm.trans (cmp_0x200_lt15 (by omega)))
    subst hplSub
    rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x0698)).atomAddr
        segDecUHatPost.id + 104#64 =
        pl.atomAddr kyberDecapsNeonAtom.id + 0x0700#64 by
      dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
    conv in ptsTo (sp + BitVec.ofNat 64 (4288 + 32 * c)) .full _ =>
      simp only [Ntt1024SerBase.atomsep_trn1_8h_eq,
        Ntt1024SerBase.atomsep_ushr4s_eq _ 11 (by decide),
        atomsep_umlal4s_eq, dup4x32_1024_eq, atomsep_simdXtn16_eq, atomsep_simdShrn16_eq]
      rw [hdec0, hdec1]
    refine reaches_demote_ptsTo (addr := sp + 0x6f50#64) (bs := leBytes128 raw0 ++ leBytes128 raw1)
      (n := 32)
      (by rw [List.length_append, AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes128_length])
      (by sep_rw [hm6f50]; sep_cancel; exact AtomSep.Entails.rfl) ?_
    refine Reaches.mono_pre
      (P' := Kyber1024LoadedCtx pl ∗ regsOwn _ ∗
        (ptsToUninit (sp + 0x6f50#64) 32 ∗
          ptsTo ((sp + 0x10c0#64) + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (pack8x16 fun i => neonDecompressLane16 11 (decodeCoeff16 11 chunk i.val)) ++
             leBytes128 (pack8x16 fun i => neonDecompressLane16 11 (decodeCoeff16 11 chunk (8 + i.val)))) ∗ R))
      (by rw [← hout_eq]; sep_frame) ?_
    apply bind_regs; intro rb' hrb'
    exact Reaches.mono_pre (by sep_frame)
      (hdone hc15 rb' (by subst hrb'; rfl) (by subst hrb'; rfl)
        (by subst hrb'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (by subst hrb'; exact hv8))

end UHatPostStep

private theorem step_uhat_loop_from (m : Nat) :
    ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement},
      Kyber1024Placement pl →
      (Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl) →
      ∀ {rb : MachineRegs} {spF srcPtr : BitVec 64} {dqCt : Dfrac} {uIn : List (BitVec 8)}
      {R : SepProp} {post : BitVec 64 → SepProp},
      m < 16 → uIn.length = 352 →
      spF.toNat % 16 = 0 → spF.toNat + 34800 ≤ 2 ^ 64 →
      rb.sp = spF →
      rb.x0 = srcPtr + BitVec.ofNat 64 (22 * (15 - m)) →
      rb.x21 = BitVec.ofNat 64 (32 * (15 - m)) →
      rb.x27 = spF + 0x10c0#64 →
      rb.simd.v8.truncate 64 = 0x0d010d010d010d01#64 →
      (∀ rb' : MachineRegs,
        rb'.sp = spF → rb'.x29 = rb.x29 →
        rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x22 = rb.x22 ∧
        rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧
        rb'.x27 = spF + 0x10c0#64 ∧ rb'.x28 = rb.x28 →
        rb'.simd.v8.truncate 64 = 0x0d010d010d010d01#64 →
        Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0700#64)
          (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow spF 1136 ∗
            ptsTo srcPtr dqCt uIn ∗
            ptsToUninit (spF + 0x6f50#64) 32 ∗
            ptsTo (spF + 0x10c0#64) .full (polyPairPrefixBytes (decompPairAt 11 uIn) 16) ∗
            R) post) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0684#64)
        (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ StackBelow spF 1136 ∗
          ptsTo srcPtr dqCt uIn ∗
          ptsToUninit (spF + 0x6f50#64) 32 ∗
          ptsTo (spF + 0x10c0#64) .full (polyPairPrefixBytes (decompPairAt 11 uIn) (15 - m)) ∗
          uninitSlots (spF + 0x10c0#64) (32 * (15 - m)) 32 (16 - (15 - m)) ∗ R)) post := by
  induction m with
  | zero =>
    intro onExit pl hpl hcode rb spF srcPtr dqCt uIn R post
      _ huIn hsp_al hsp_va hsp hx0 hx21 hx27 hv8 hfin
    have hfocus := ptsTo_focus_slice (srcPtr := srcPtr) (dq := dqCt) (bs := uIn)
      22 352 huIn 15 (by decide)
    have huninit := uninitSlots_step32 (spF + 0x10c0#64) 15 (by decide)
    have hchunk_len : (AtomSep.Pure.readSlice uIn (22 * 15) 22).length = 22 :=
      AtomSep.Pure.readSlice_length (by omega)
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
      b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, hchunk_eq⟩ := exists_22_bytes hchunk_len
    refine step_uhat_loop_pre hcode (c := 15) (by decide) hsp hx0
      fun rb1 hsp1 hx29_1 hx0_1 hx1_1 hx8_1 hx23_1
        ⟨hx19_1, hx20_1, hx21_1, hx22_1, hx24_1, hx25_1, hx26_1, hx27_1, hx28_1⟩ hv8_1 => ?_
    refine Reaches.mono_pre
      (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
        (StackBelow spF 1136 ∗
          ptsTo (srcPtr + BitVec.ofNat 64 (22 * 15)) dqCt
            [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
             b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21] ∗
          ptsToUninit (spF + 0x6f50#64) 32 ∗ _))
      (by sep_rw [hfocus]; rw [hchunk_eq]; sep_cancel; exact AtomSep.Entails.rfl) ?_
    refine step_call26_kyber (cap := 1136)
      (r := { offset := 0x0694, kind := .call26, target := .sym deserialize11Sym false, addend := 0 })
      (deserialize11Spec_frameX30 dqCt b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
        b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21)
      hcode (by decide +kernel) (hpl.veneer_decaps 0x0694) rfl
      (kyberCtx_deserialize11_ok hpl dqCt b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
        b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21)
      (hkind := rfl) (hadd := rfl) (hndef := rfl) (hw0 := by decide +kernel)
      (hsp := by rw [hsp1]; exact hsp_al) (hcap := by dsimp [deserialize11Spec]; decide)
      (hpre := by
        dsimp -zeta only [deserialize11Spec]
        rw [hsp1, hx0_1, hx8_1, eq_true (show 22 ≤ rb1.x1.toNat by rw [hx1_1]; decide),
            AtomSep.pure_true, AtomSep.emp_sepConj]
        sep_cancel; exact AtomSep.Entails.rfl)
      (hcont := fun rb2 hcs2 => ?_)
    dsimp only [deserialize11Spec]; rw [hsp1, hx0_1, hx8_1, deserialize11Out_eq_chunk, ← hchunk_eq]
    refine Reaches.mono_pre
      (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb2 ∗
        ptsTo (spF + 0x6f50#64) .full (deserializeChunk16Bytes 11 (AtomSep.Pure.readSlice uIn (22 * 15) 22)) ∗
        ptsToUninit ((spF + 0x10c0#64) + BitVec.ofNat 64 (32 * 15)) 32 ∗
        (StackBelow spF 1136 ∗ ptsTo srcPtr dqCt uIn ∗
          ptsTo (spF + 0x10c0#64) .full (polyPairPrefixBytes (decompPairAt 11 uIn) 15) ∗ R)))
      (by
        sep_rw [huninit]
        rw [show uninitSlots (spF + 0x10c0#64) (32 * (15 + 1)) 32 (16 - (15 + 1)) = AtomSep.emp from rfl]
        sep_rw [← hfocus]
        sep_frame) ?_
    refine step_uhat_loop_post hcode (c := 15) (by decide) (hcs2.sp_eq.trans hsp1) hsp_al hsp_va
      (hcs2.x21_eq.trans (hx21_1.trans hx21))
      (hcs2.x27_eq.trans (hx27_1.trans hx27))
      (hcs2.d8_eq.trans ((congrArg (BitVec.truncate 64) hv8_1).trans hv8))
      (fun hlt => absurd hlt (by decide))
      (fun _ rb3 hsp3 hx29_3 ⟨hx19_3, hx20_3, hx22_3, hx24_3, hx25_3, hx26_3, hx27_3, hx28_3⟩ hv8_3 => ?_)
    have hmerge := ptsTo_polyPairPrefixBytes_snoc32 (spF + 0x10c0#64) (decompPairAt 11 uIn) 15 (by decide)
    dsimp only [decompPairAt, show 2 * 11 * 15 = 22 * 15 from rfl, show 2 * 11 = 22 from rfl] at hmerge
    refine Reaches.mono_pre (by sep_rw [hmerge]; sep_frame)
      (hfin rb3 hsp3 (hx29_3.trans (hcs2.x29_eq.trans hx29_1))
        ⟨hx19_3.trans (hcs2.x19_eq.trans hx19_1),
         hx20_3.trans (hcs2.x20_eq.trans hx20_1),
         hx22_3.trans (hcs2.x22_eq.trans hx22_1),
         hx24_3.trans (hcs2.x24_eq.trans hx24_1),
         hx25_3.trans (hcs2.x25_eq.trans hx25_1),
         hx26_3.trans (hcs2.x26_eq.trans hx26_1),
         hx27_3,
         hx28_3.trans (hcs2.x28_eq.trans hx28_1)⟩ hv8_3)
  | succ k ih =>
    intro onExit pl hpl hcode rb spF srcPtr dqCt uIn R post
      hm huIn hsp_al hsp_va hsp hx0 hx21 hx27 hv8 hfin
    set c := 15 - (k + 1)
    have hc16 : c < 16 := by omega
    have hc_succ : c + 1 = 15 - k := by omega
    have hfocus := ptsTo_focus_slice (srcPtr := srcPtr) (dq := dqCt) (bs := uIn)
      22 352 huIn c (by omega)
    have huninit := uninitSlots_step32 (spF + 0x10c0#64) c hc16
    have hchunk_len : (AtomSep.Pure.readSlice uIn (22 * c) 22).length = 22 :=
      AtomSep.Pure.readSlice_length (by omega)
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
      b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, hchunk_eq⟩ := exists_22_bytes hchunk_len
    refine step_uhat_loop_pre hcode hc16 hsp hx0
      fun rb1 hsp1 hx29_1 hx0_1 hx1_1 hx8_1 hx23_1
        ⟨hx19_1, hx20_1, hx21_1, hx22_1, hx24_1, hx25_1, hx26_1, hx27_1, hx28_1⟩ hv8_1 => ?_
    refine Reaches.mono_pre
      (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
        (StackBelow spF 1136 ∗
          ptsTo (srcPtr + BitVec.ofNat 64 (22 * c)) dqCt
            [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
             b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21] ∗
          ptsToUninit (spF + 0x6f50#64) 32 ∗ _))
      (by sep_rw [hfocus]; rw [hchunk_eq]; sep_cancel; exact AtomSep.Entails.rfl) ?_
    refine step_call26_kyber (cap := 1136)
      (r := { offset := 0x0694, kind := .call26, target := .sym deserialize11Sym false, addend := 0 })
      (deserialize11Spec_frameX30 dqCt b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
        b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21)
      hcode (by decide +kernel) (hpl.veneer_decaps 0x0694) rfl
      (kyberCtx_deserialize11_ok hpl dqCt b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
        b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21)
      (hkind := rfl) (hadd := rfl) (hndef := rfl) (hw0 := by decide +kernel)
      (hsp := by rw [hsp1]; exact hsp_al) (hcap := by dsimp [deserialize11Spec]; decide)
      (hpre := by
        dsimp -zeta only [deserialize11Spec]
        rw [hsp1, hx0_1, hx8_1, eq_true (show 22 ≤ rb1.x1.toNat by rw [hx1_1]; decide),
            AtomSep.pure_true, AtomSep.emp_sepConj]
        sep_cancel; exact AtomSep.Entails.rfl)
      (hcont := fun rb2 hcs2 => ?_)
    dsimp only [deserialize11Spec]; rw [hsp1, hx0_1, hx8_1, deserialize11Out_eq_chunk, ← hchunk_eq]
    refine Reaches.mono_pre
      (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb2 ∗
        ptsTo (spF + 0x6f50#64) .full (deserializeChunk16Bytes 11 (AtomSep.Pure.readSlice uIn (22 * c) 22)) ∗
        ptsToUninit ((spF + 0x10c0#64) + BitVec.ofNat 64 (32 * c)) 32 ∗
        (StackBelow spF 1136 ∗ ptsTo srcPtr dqCt uIn ∗
          ptsTo (spF + 0x10c0#64) .full (polyPairPrefixBytes (decompPairAt 11 uIn) c) ∗
          uninitSlots (spF + 0x10c0#64) (32 * (c + 1)) 32 (16 - (c + 1)) ∗ R)))
      (by sep_rw [huninit]; sep_rw [← hfocus]; sep_frame) ?_
    refine step_uhat_loop_post hcode hc16 (hcs2.sp_eq.trans hsp1) hsp_al hsp_va
      (hcs2.x21_eq.trans (hx21_1.trans hx21))
      (hcs2.x27_eq.trans (hx27_1.trans hx27))
      (hcs2.d8_eq.trans ((congrArg (BitVec.truncate 64) hv8_1).trans hv8))
      (fun _ rb3 hsp3 hx29_3 hx0_3 hx21_3 hx27_3
          ⟨hx19_3, hx20_3, hx22_3, hx24_3, hx25_3, hx26_3, hx28_3⟩ hv8_3 => ?_)
      (fun h15 => by omega)
    have hmerge := ptsTo_polyPairPrefixBytes_snoc32 (spF + 0x10c0#64) (decompPairAt 11 uIn) c hc16
    dsimp only [decompPairAt, show 2 * 11 * c = 22 * c by omega, show 2 * 11 = 22 from rfl] at hmerge
    refine Reaches.mono_pre
      (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb3 ∗ StackBelow spF 1136 ∗
        ptsTo srcPtr dqCt uIn ∗ ptsToUninit (spF + 0x6f50#64) 32 ∗
        ptsTo (spF + 0x10c0#64) .full (polyPairPrefixBytes (decompPairAt 11 uIn) (15 - k)) ∗
        uninitSlots (spF + 0x10c0#64) (32 * (15 - k)) 32 (16 - (15 - k)) ∗ R))
      (by sep_rw [hmerge]; rw [hc_succ]; sep_frame) ?_
    refine ih hpl hcode (by omega) huIn hsp_al hsp_va hsp3
      (by rw [← hc_succ]; exact hx0_3.trans (hcs2.x23_eq.trans hx23_1))
      (by rw [← hc_succ]; exact hx21_3) hx27_3 hv8_3
      (fun rb4 hsp4 hx29_4 ⟨hx19_4, hx20_4, hx22_4, hx24_4, hx25_4, hx26_4, hx27_4, hx28_4⟩ hv8_4 => ?_)
    exact hfin rb4 hsp4 (hx29_4.trans (hx29_3.trans (hcs2.x29_eq.trans hx29_1)))
      ⟨hx19_4.trans (hx19_3.trans (hcs2.x19_eq.trans hx19_1)),
       hx20_4.trans (hx20_3.trans (hcs2.x20_eq.trans hx20_1)),
       hx22_4.trans (hx22_3.trans (hcs2.x22_eq.trans hx22_1)),
       hx24_4.trans (hx24_3.trans (hcs2.x24_eq.trans hx24_1)),
       hx25_4.trans (hx25_3.trans (hcs2.x25_eq.trans hx25_1)),
       hx26_4.trans (hx26_3.trans (hcs2.x26_eq.trans hx26_1)),
       hx27_4,
       hx28_4.trans (hx28_3.trans (hcs2.x28_eq.trans hx28_1))⟩ hv8_4

private theorem step_uhat_copy_pre {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    {rb : MachineRegs} {spF : BitVec 64} {k : Nat}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hk : k < 4) (hsp : rb.sp = spF) (hx22 : rb.x22 = BitVec.ofNat 64 k)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = spF → rb'.x29 = rb.x29 →
      rb'.x0 = spF + BitVec.ofNat 64 (0x38e0 + 512 * k) →
      rb'.x1 = spF + 0x10c0#64 → rb'.x2 = 0x200#64 →
      rb'.x22 = spF + BitVec.ofNat 64 (0x38e0 + 512 * k) →
      rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x24 = rb.x24 ∧
      rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 →
      rb'.simd.v8 = rb.simd.v8 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x071c#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0700#64)
      (Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ R)) post := by
  have hk_shl : (spF + 0x38e0#64) + ((BitVec.ofNat 64 k) <<< 9) =
      spF + BitVec.ofNat 64 (0x38e0 + 512 * k) := by
    have h9 : (BitVec.ofNat 64 k) <<< 9 = BitVec.ofNat 64 (512 * k) := by
      rcases k with _ | _ | _ | _ | k4 <;> first | omega | decide
    rw [h9, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hsub : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecUHatCopyPre (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0700#64)) :=
    codeAtomLoaded_subslice_noRelocs (start := 0x0700) (len := 0x001c)
      kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)
  refine with_subAtom hcode hsub ?_
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
    sp, pstate, fpsr, simd⟩
  dsimp only at hsp hx22; subst hsp hx22; cases simd
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecUHatCopyPre
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0700#64)) ∗
      regsOwn _ ∗ (Kyber1024LoadedCtx pl ∗ R))
    (by sep_frame) ?_
  sym_kyber_seg segDecUHatCopyPre segDecUHatCopyPre_len segDecUHatCopyPre_norel segDecUHatCopyPre_al to 0x001c
  apply bind_regs; intro rb' hrb'
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0700#64)).atomAddr
      segDecUHatCopyPre.id + 0x001c#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x071c#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_frame)
    (hcont rb' (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; exact hk_shl)
      (by subst hrb'; rfl)
      (by subst hrb'; rfl)
      (by subst hrb'; exact hk_shl)
      (by subst hrb'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by subst hrb'; rfl))

/-- Steps `+0x05f0 .. +0x0720` for outer iteration `k < 4`, unpacking `uIn` (`352` B at `srcPtr`)
    via `deserialize_11 + decompress_11` and copying the `512`-byte result into
    `uPtr := spF + BitVec.ofNat 64 (0x38e0 + 512 * k)`. -/
theorem step_uhat_deser_decomp {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : Kyber1024Placement pl)
    (hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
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
    (hcont : ∀ (rbOut : MachineRegs) (uBs : List (BitVec 8)),
      rbOut.sp = spF → rbOut.x29 = rb.x29 →
      rbOut.x19 = srcPtr + 352#64 →
      rbOut.x20 = rb.x20 →
      rbOut.x22 = spF + BitVec.ofNat 64 (0x38e0 + 512 * k) →
      rbOut.x24 = (spF + BitVec.ofNat 64 (0x38e0 + 512 * k)) + 0x10#64 →
      rbOut.x25 = 0xf301#64 →
      rbOut.x26 = rb.x26 →
      rbOut.x27 = spF + 0x10c0#64 →
      rbOut.x28 = BitVec.ofNat 64 (k + 1) →
      rbOut.simd.v8.truncate 64 = 0x0d010d010d010d01#64 →
      uBs.length = 512 →
      (decodeAndDecompress 11 uIn).size = 256 →
      PolyBounded16 3328 (bytesToPoly16 uBs) →
      PolyRepresents (bytesToPoly16 uBs) (decodeAndDecompress 11 uIn) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0720#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
          ptsTo srcPtr dqCt uIn ∗
          ptsToUninit (spF + 0x10c0#64) 512 ∗
          ptsTo (spF + BitVec.ofNat 64 (0x38e0 + 512 * k)) .full uBs ∗
          ptsToUninit (spF + 0x6f50#64) 32 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x05f0#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsTo srcPtr dqCt uIn ∗
        ptsToUninit (spF + 0x10c0#64) 512 ∗
        ptsToUninit (spF + BitVec.ofNat 64 (0x38e0 + 512 * k)) 512 ∗
        ptsToUninit (spF + 0x6f50#64) 32 ∗ R) post := by
  refine Reaches.mono_pre (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_uhat_hdr hcode hsp hx19 hx22
    fun rb1 hsp1 hx29_1 hx0_1 hx19_1 hx21_1 hx22_1 hx28_1
      ⟨hx20_1, hx24_1, hx25_1, hx26_1, hx27_1⟩ hv0_1 hv8_1 => ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb1 ∗ ptsToUninit (spF + 0x10c0#64) 512 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_uhat_zero hcode hsp1 hspF_al hv0_1 ?_
  have hinit10c0 := ptsToUninit512_init_pairs (spF + 0x10c0#64) (decompPairAt 11 uIn)
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb1 ∗ StackBelow spF 1136 ∗
      ptsTo srcPtr dqCt uIn ∗ ptsToUninit (spF + 0x6f50#64) 32 ∗
      ptsTo (spF + 0x10c0#64) .full (polyPairPrefixBytes (decompPairAt 11 uIn) (15 - 15)) ∗
      uninitSlots (spF + 0x10c0#64) (32 * (15 - 15)) 32 (16 - (15 - 15)) ∗
      (ptsToUninit (spF + BitVec.ofNat 64 (0x38e0 + 512 * k)) 512 ∗ R)))
    (by sep_rw [hinit10c0]; simp only [Nat.sub_self, Nat.mul_zero]; sep_frame) ?_
  refine step_uhat_loop_from 15 hpl hcode (by decide) huIn hspF_al hspF_va hsp1
    (by simp only [Nat.sub_self, Nat.mul_zero, BitVec.add_zero]; exact hx0_1)
    (by simp only [Nat.sub_self, Nat.mul_zero]; exact hx21_1)
    (hx27_1.trans hx27)
    ((congrArg (BitVec.truncate 64) hv8_1).trans hv8)
    fun rb2 hsp2 hx29_2 ⟨hx19_2, hx20_2, hx22_2, hx24_2, hx25_2, hx26_2, hx27_2, hx28_2⟩ hv8_2 => ?_
  refine Reaches.mono_pre (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb2 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_uhat_copy_pre hcode hk hsp2 (hx22_2.trans hx22_1)
    fun rb3 hsp3 hx29_3 hx0_3 hx1_3 hx2_3 hx22_3
      ⟨hx19_3, hx20_3, hx24_3, hx25_3, hx26_3, hx27_3, hx28_3⟩ hv8_3 => ?_
  have ⟨hu_len, _, hu_bnd, hu_rep⟩ := decompPoly_spec uIn (Or.inr rfl) huIn
  have hu_sz : (decodeAndDecompress 11 uIn).size = 256 := by
    simp [CryptoGames.MLKEM.decodeAndDecompress, CryptoGames.MLKEM.byteDecodeRaw]
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb3 ∗
      (StackBelow spF 1136 ∗
        ptsToUninit (spF + BitVec.ofNat 64 (0x38e0 + 512 * k)) 512 ∗
        ptsTo (spF + 0x10c0#64) .full (polyPairPrefixBytes (decompPairAt 11 uIn) 16) ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine call_memcpy_demote hpl hcode 0x071c 512 (by decide +kernel) (hpl.veneer_decaps 0x071c)
    (by decide +kernel) hsp3 hspF_al hx0_3 hx1_3 (by rw [hx2_3]; rfl) hu_len
    (sp_off_va hspF_va (0x38e0 + 512 * k) 512 (by omega))
    (sp_off_va hspF_va 0x10c0 512 (by decide))
    fun rbOut hcsOut => ?_
  exact Reaches.mono_pre (by sep_frame)
    (hcont rbOut (polyPairPrefixBytes (decompPairAt 11 uIn) 16)
      (hcsOut.sp_eq.trans hsp3)
      (hcsOut.x29_eq.trans (hx29_3.trans (hx29_2.trans hx29_1)))
      (hcsOut.x19_eq.trans (hx19_3.trans (hx19_2.trans hx19_1)))
      (hcsOut.x20_eq.trans (hx20_3.trans (hx20_2.trans hx20_1)))
      (hcsOut.x22_eq.trans hx22_3)
      (hcsOut.x24_eq.trans (hx24_3.trans (hx24_2.trans (hx24_1.trans hx24))))
      (hcsOut.x25_eq.trans (hx25_3.trans (hx25_2.trans (hx25_1.trans hx25))))
      (hcsOut.x26_eq.trans (hx26_3.trans (hx26_2.trans hx26_1)))
      (hcsOut.x27_eq.trans (hx27_3.trans hx27_2))
      (hcsOut.x28_eq.trans (hx28_3.trans (hx28_2.trans hx28_1)))
      (hcsOut.d8_eq.trans ((congrArg (BitVec.truncate 64) hv8_3).trans hv8_2))
      hu_len hu_sz hu_bnd hu_rep)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUHat0
