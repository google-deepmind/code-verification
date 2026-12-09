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
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeInit -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeSk
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeNtt
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeCt2

/-!
# Top-Level Prologue & Input Decode (`+0x0000 .. +0x1940`) (`Decaps768Decode`)

Composes `Decaps768DecodeInit` (`+0x0000 .. +0x00e8`), `Decaps768DecodeSk` (`+0x00e8 .. +0x040c`),
`Decaps768DecodeNtt` (`+0x040c .. +0x1828`), and `Decaps768DecodeCt2` (`+0x1828 .. +0x1940`) into
`step_decode_body` and `step_decaps_decode` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Decode

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac Entails MachineRegs Reaches SepProp StackBelow
  ptsTo ptsToUninit ptsToUninit_add ptsTo_append regsOwn)
open AtomSep.ObjLink (LinkPlacement)
open LibsignalBinary.Generated.Crypto
  (libcrux_ml_kem_cst16_off3d0Atom libcrux_ml_kem_cst16_off3e0Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec
  (Poly16 byteDecodeMod decodeAndDecompress polyNtt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
  (decapsulateNeonAtom zetasAtom Decaps768Placement Decaps768LoadedCtx
   poly16ToBytes poly16ToBytes_length)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeInit
  (DecapsSaveArea reaches_frame uninit_split_at step_decode_prologue step_decode_init_ct)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeSk (step_decode_skPke)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeNtt (step_decode_ct1)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeCt2 (step_decode_ct2)

/-! ## 5. Top-Level Decode Contracts (`step_decode_body`, `step_decaps_decode`) -/

attribute [local irreducible] Decaps768LoadedCtx poly16ToBytes

/-- Live pointer and `.rodata` constant spills initialized during `Decode` (`[0x0000 .. 0x1940]`). -/
@[expose] def DecapsDecodeSpills (sp sretPtr dkPtr : BitVec 64) : SepProp :=
  ptsTo (sp + 0x088#64) .full (leBytes64 sretPtr) ∗
  ptsTo (sp + 0x0f8#64) .full (leBytes64 (sp + 0x5908#64)) ∗
  ptsTo (sp + 0x240#64) .full libcrux_ml_kem_cst16_off3e0Atom.bytes ∗
  ptsTo (sp + 0x250#64) .full libcrux_ml_kem_cst16_off3d0Atom.bytes ∗
  ptsTo (sp + 0x7f0#64) .full (leBytes64 (dkPtr + 0x920#64)) ∗
  ptsTo (sp + 0x800#64) .full (leBytes64 (dkPtr + 0x940#64)) ∗
  ptsTo (sp + 0x810#64) .full (leBytes64 (dkPtr + 0x180#64)) ∗
  ptsTo (sp + 0x820#64) .full (leBytes64 dkPtr) ∗
  ptsTo (sp + 0x830#64) .full (leBytes128 0x0b0a0a09080707060504040302010100#128)

/-- Exact uninitialized remainder of `[sp .. sp + 0x64c0)` at `+0x1940`. -/
@[expose] def DecapsDecodeUninit (sp : BitVec 64) : SepProp :=
  ptsToUninit sp 0x088 ∗ ptsToUninit (sp + 0x090#64) 0x068 ∗
  ptsToUninit (sp + 0x100#64) 0x140 ∗ ptsToUninit (sp + 0x260#64) 0x590 ∗
  ptsToUninit (sp + 0x7f8#64) 8 ∗ ptsToUninit (sp + 0x808#64) 8 ∗
  ptsToUninit (sp + 0x818#64) 8 ∗ ptsToUninit (sp + 0x828#64) 8 ∗
  ptsToUninit (sp + 0x840#64) 0x550 ∗ ptsToUninit (sp + 0x11d0#64) 0x4e0 ∗
  ptsToUninit (sp + 0x1cb0#64) 0x2eb0 ∗ ptsToUninit (sp + 0x4d60#64) 0xaa0 ∗
  ptsToUninit (sp + 0x5e00#64) 0x6c0

/-- Body contract (`+0x0044 .. +0x1940`): decodes `s0..s2`, `u0..u2`, `vPoly`, and `ct1Bs ++ ct2Bs`. -/
theorem step_decode_body {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) {rb : MachineRegs}
    {sp sretPtr dkPtr ct1Ptr ct2Ptr : BitVec 64} {subCap : Nat}
    {dqDk dqCt1 dqCt2 : Dfrac} {dkBs ct1Bs ct2Bs : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsubCap : 16 ≤ subCap) (hdk : dkBs.length = 2400) (hct1 : ct1Bs.length = 960) (hct2 : ct2Bs.length = 128)
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hsp : rb.sp = sp) (hx0 : rb.x0 = sretPtr) (hx1 : rb.x1 = dkPtr)
    (hx2 : rb.x2 = ct1Ptr) (hx3 : rb.x3 = ct2Ptr) (hx29 : rb.x29 = sp + 0x6500#64)
    (hcont : ∀ (s0 s1 s2 u0 u1 u2 vPoly : Poly16) (rbOut : MachineRegs),
      PolyBounded16 4095 s0 → PolyRepresents s0 (byteDecodeMod 12 ((dkBs.drop 0).take 384)) →
      PolyBounded16 4095 s1 → PolyRepresents s1 (byteDecodeMod 12 ((dkBs.drop 384).take 384)) →
      PolyBounded16 4095 s2 → PolyRepresents s2 (byteDecodeMod 12 ((dkBs.drop 768).take 384)) →
      PolyBounded16 1664 u0 → PolyRepresents u0 (polyNtt (decodeAndDecompress 10 ((ct1Bs.drop 0).take 320))) →
      PolyBounded16 1664 u1 → PolyRepresents u1 (polyNtt (decodeAndDecompress 10 ((ct1Bs.drop 320).take 320))) →
      PolyBounded16 1664 u2 → PolyRepresents u2 (polyNtt (decodeAndDecompress 10 ((ct1Bs.drop 640).take 320))) →
      PolyBounded16 3328 vPoly → PolyRepresents vPoly (decodeAndDecompress 4 ct2Bs) →
      rbOut.sp = sp → rbOut.x22 = pl.atomAddr zetasAtom.id →
      rbOut.x25 = sp + 0x5268#64 → rbOut.x28 = sp + 0x5160#64 → rbOut.x29 = sp + 0x6500#64 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x1940#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow sp subCap ∗
          ptsTo dkPtr dqDk dkBs ∗ ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗
          DecapsDecodeSpills sp sretPtr dkPtr ∗ DecapsDecodeUninit sp ∗
          ptsTo (sp + 0xd90#64) .full (ct1Bs ++ ct2Bs) ∗
          ptsTo (sp + 0x16b0#64) .full (poly16ToBytes u0) ∗
          ptsTo (sp + 0x18b0#64) .full (poly16ToBytes u1) ∗
          ptsTo (sp + 0x1ab0#64) .full (poly16ToBytes u2) ∗
          ptsTo (sp + 0x4b60#64) .full (poly16ToBytes vPoly) ∗
          ptsTo (sp + 0x5800#64) .full (poly16ToBytes s0) ∗
          ptsTo (sp + 0x5a00#64) .full (poly16ToBytes s1) ∗
          ptsTo (sp + 0x5c00#64) .full (poly16ToBytes s2) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x0044#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp subCap ∗
        ptsTo dkPtr dqDk dkBs ∗ ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗
        ptsToUninit sp 0x64c0 ∗ R) post := by
  have hct1_ne : ct1Bs ≠ [] := by intro h; simp [h] at hct1
  refine Reaches.mono_pre (P' := ptsTo ct1Ptr dqCt1 ct1Bs ∗
    (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp subCap ∗
      ptsTo dkPtr dqDk dkBs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗ ptsToUninit sp 0x64c0 ∗ R)) (by sep_perm) ?_
  refine AtomSep.Reaches_ptsTo_va_bound hct1_ne fun hct1_va => ?_
  have hct1_bnd : ct1Ptr.toNat + 960 ≤ 2 ^ 64 := by
    have : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  have hpart : ptsToUninit sp 0x64c0 =
      (ptsToUninit sp 8 ∗ ptsToUninit (sp + 0x008#64) 0x080 ∗
       ptsToUninit (sp + 0x088#64) 8 ∗ ptsToUninit (sp + 0x090#64) 0x068 ∗
       ptsToUninit (sp + 0x0f8#64) 8 ∗ ptsToUninit (sp + 0x100#64) 0x140 ∗
       ptsToUninit (sp + 0x240#64) 0x020 ∗ ptsToUninit (sp + 0x260#64) 0x590 ∗
       ptsToUninit (sp + 0x7f0#64) 8 ∗ ptsToUninit (sp + 0x7f8#64) 8 ∗
       ptsToUninit (sp + 0x800#64) 8 ∗ ptsToUninit (sp + 0x808#64) 8 ∗
       ptsToUninit (sp + 0x810#64) 8 ∗ ptsToUninit (sp + 0x818#64) 8 ∗
       ptsToUninit (sp + 0x820#64) 8 ∗ ptsToUninit (sp + 0x828#64) 8 ∗
       ptsToUninit (sp + 0x830#64) 0x010 ∗ ptsToUninit (sp + 0x840#64) 0x110 ∗
       ptsToUninit (sp + 0x950#64) 0x440 ∗ ptsToUninit (sp + 0xd90#64) 0x440 ∗
       ptsToUninit (sp + 0x11d0#64) 0x4e0 ∗ ptsToUninit (sp + 0x16b0#64) 0x600 ∗
       ptsToUninit (sp + 0x1cb0#64) 0x1220 ∗ ptsToUninit (sp + 0x2ed0#64) 0x600 ∗
       ptsToUninit (sp + 0x34d0#64) 0x1690 ∗ ptsToUninit (sp + 0x4b60#64) 0x200 ∗
       ptsToUninit (sp + 0x4d60#64) 0xaa0 ∗ ptsToUninit (sp + 0x5800#64) 0x200 ∗
       ptsToUninit (sp + 0x5a00#64) 0x400 ∗ ptsToUninit (sp + 0x5e00#64) 0x6c0) := by
    conv_lhs =>
      rw [← BitVec.add_zero sp, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
          uninit_split_at sp 0 8 0x64b8, uninit_split_at sp 0x008 0x080 0x6438,
          uninit_split_at sp 0x088 8 0x6430, uninit_split_at sp 0x090 0x068 0x63c8,
          uninit_split_at sp 0x0f8 8 0x63c0, uninit_split_at sp 0x100 0x140 0x6280,
          uninit_split_at sp 0x240 0x020 0x6260, uninit_split_at sp 0x260 0x590 0x5cd0,
          uninit_split_at sp 0x7f0 8 0x5cc8, uninit_split_at sp 0x7f8 8 0x5cc0,
          uninit_split_at sp 0x800 8 0x5cb8, uninit_split_at sp 0x808 8 0x5cb0,
          uninit_split_at sp 0x810 8 0x5ca8, uninit_split_at sp 0x818 8 0x5ca0,
          uninit_split_at sp 0x820 8 0x5c98, uninit_split_at sp 0x828 8 0x5c90,
          uninit_split_at sp 0x830 0x010 0x5c80, uninit_split_at sp 0x840 0x110 0x5b70,
          uninit_split_at sp 0x950 0x440 0x5730, uninit_split_at sp 0xd90 0x440 0x52f0,
          uninit_split_at sp 0x11d0 0x4e0 0x4e10, uninit_split_at sp 0x16b0 0x600 0x4810,
          uninit_split_at sp 0x1cb0 0x1220 0x35f0, uninit_split_at sp 0x2ed0 0x600 0x2ff0,
          uninit_split_at sp 0x34d0 0x1690 0x1960, uninit_split_at sp 0x4b60 0x200 0x1760,
          uninit_split_at sp 0x4d60 0xaa0 0x0cc0, uninit_split_at sp 0x5800 0x200 0x0ac0,
          uninit_split_at sp 0x5a00 0x400 0x06c0]
    simp only [BitVec.add_zero]
  rw [hpart]
  refine reaches_frame
    (step_decode_init_ct hpl hct1 hct2 hct1_bnd hsp_align hsp_bnd hsp hx0 hx1 hx2 hx3 hx29
      fun rb1 r1Sp r1_19 _ r1_22 r1_23 r1_25 r1_28 r1_29 => ?_)
    (by sep_frame; try exact Entails.rfl)
  refine reaches_frame
    (step_decode_skPke hpl hdk hsp_align hsp_bnd r1Sp r1_19 r1_22 r1_23
      fun s0 s1 s2 rb2 hs0B hs0R hs1B hs1R hs2B hs2R r2Sp r2_19 r2_25 r2_28 r2_29 => ?_)
    (by sep_frame; try exact Entails.rfl)
  have hct_split : ptsTo (sp + 0xd90#64) .full (ct1Bs ++ ct2Bs) =
      (ptsTo (sp + 0xd90#64) .full ct1Bs ∗ ptsTo (sp + 0x1150#64) .full ct2Bs) := by
    rw [ptsTo_append (by rw [hct1, hct2]; decide), hct1, BitVec.add_assoc]; rfl
  rw [hct_split]
  refine reaches_frame
    (step_decode_ct1 hpl hct1 hsp_align hsp_bnd r2Sp r2_19
      fun u0 u1 u2 rb3 hu0B hu0R hu1B hu1R hu2B hu2R r3Sp r3_22 r3_25 r3_28 r3_29 => ?_)
    (by sep_frame; try exact Entails.rfl)
  rw [show ptsToUninit (sp + 0x2ed0#64) 0x600 = (ptsToUninit (sp + 0x2ed0#64) 32 ∗ ptsToUninit (sp + 0x2ef0#64) 0x5e0) by
    rw [show (0x600 : Nat) = 32 + 0x5e0 from rfl, ptsToUninit_add (by decide), BitVec.add_assoc]; rfl]
  refine reaches_frame
    (step_decode_ct2 hpl hsubCap hct2 hsp_align hsp_bnd r3Sp
      fun vPoly rbOut hvB hvR rOSp rO22 rO25 rO28 rO29 => ?_)
    (by sep_frame; try exact Entails.rfl)
  have hu_split : ptsTo (sp + 0x16b0#64) .full (poly16ToBytes u0 ++ poly16ToBytes u1 ++ poly16ToBytes u2) =
      (ptsTo (sp + 0x16b0#64) .full (poly16ToBytes u0) ∗
       ptsTo (sp + 0x18b0#64) .full (poly16ToBytes u1) ∗
       ptsTo (sp + 0x1ab0#64) .full (poly16ToBytes u2)) := by
    rw [List.append_assoc,
        ptsTo_append (by rw [poly16ToBytes_length, List.length_append, poly16ToBytes_length, poly16ToBytes_length]; decide),
        ptsTo_append (by rw [poly16ToBytes_length, poly16ToBytes_length]; decide),
        poly16ToBytes_length, poly16ToBytes_length]
    simp only [BitVec.add_assoc]; rfl
  have hm0 : (ptsToUninit sp 8 ∗ ptsToUninit (sp + 0x008#64) 0x080) = ptsToUninit sp 0x088 :=
    (ptsToUninit_add (by decide)).symm
  have hm840 : (ptsToUninit (sp + 0x840#64) 0x110 ∗ ptsToUninit (sp + 0x950#64) 0x440) =
      ptsToUninit (sp + 0x840#64) 0x550 := (uninit_split_at sp 0x840 0x110 0x440).symm
  have hm1cb0 : (ptsToUninit (sp + 0x1cb0#64) 0x1220 ∗
        (ptsToUninit (sp + 0x2ed0#64) 32 ∗
          (ptsToUninit (sp + 0x2ef0#64) 0x5e0 ∗ ptsToUninit (sp + 0x34d0#64) 0x1690))) =
      ptsToUninit (sp + 0x1cb0#64) 0x2eb0 := by
    rw [(uninit_split_at sp 0x2ef0 0x5e0 0x1690).symm, (uninit_split_at sp 0x2ed0 32 0x1c70).symm,
        (uninit_split_at sp 0x1cb0 0x1220 0x1c90).symm]
  refine Reaches.mono_pre ?_
    (hcont s0 s1 s2 u0 u1 u2 vPoly rbOut hs0B hs0R hs1B hs1R hs2B hs2R hu0B hu0R hu1B hu1R hu2B hu2R hvB hvR
      rOSp (rO22.trans r3_22) (rO25.trans (r3_25.trans (r2_25.trans r1_25)))
      (rO28.trans (r3_28.trans (r2_28.trans r1_28))) (rO29.trans (r3_29.trans (r2_29.trans r1_29))))
  dsimp only [DecapsDecodeSpills, DecapsDecodeUninit]
  rw [hct_split, hu_split, ← hm0, ← hm840, ← hm1cb0]
  sep_cancel

/-- Combined Prologue + Decode contract (`+0x0000 .. +0x1940` on `decapsulateNeonAtom`). -/
theorem step_decaps_decode {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (rb0 : MachineRegs)
    {sretPtr dkPtr ct1Ptr ct2Ptr : BitVec 64} {cap : Nat}
    {dqDk dqCt1 dqCt2 : Dfrac} {dkBs ct1Bs ct2Bs : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap : 25968 ≤ cap)
    (hdk : dkBs.length = 2400) (hct1 : ct1Bs.length = 960) (hct2 : ct2Bs.length = 128)
    (hx0 : rb0.x0 = sretPtr) (hx1 : rb0.x1 = dkPtr) (hx2 : rb0.x2 = ct1Ptr) (hx3 : rb0.x3 = ct2Ptr)
    (hcont : ∀ (sp : BitVec 64) (s0 s1 s2 u0 u1 u2 vPoly : Poly16) (rbOut : MachineRegs),
      rb0.sp - 25952#64 = sp → 25952 ≤ rb0.sp.toNat →
      sp.toNat % 16 = 0 → sp.toNat + 25952 ≤ 2 ^ 64 →
      PolyBounded16 4095 s0 → PolyRepresents s0 (byteDecodeMod 12 ((dkBs.drop 0).take 384)) →
      PolyBounded16 4095 s1 → PolyRepresents s1 (byteDecodeMod 12 ((dkBs.drop 384).take 384)) →
      PolyBounded16 4095 s2 → PolyRepresents s2 (byteDecodeMod 12 ((dkBs.drop 768).take 384)) →
      PolyBounded16 1664 u0 → PolyRepresents u0 (polyNtt (decodeAndDecompress 10 ((ct1Bs.drop 0).take 320))) →
      PolyBounded16 1664 u1 → PolyRepresents u1 (polyNtt (decodeAndDecompress 10 ((ct1Bs.drop 320).take 320))) →
      PolyBounded16 1664 u2 → PolyRepresents u2 (polyNtt (decodeAndDecompress 10 ((ct1Bs.drop 640).take 320))) →
      PolyBounded16 3328 vPoly → PolyRepresents vPoly (decodeAndDecompress 4 ct2Bs) →
      rbOut.sp = sp → rbOut.x22 = pl.atomAddr zetasAtom.id →
      rbOut.x25 = sp + 0x5268#64 → rbOut.x28 = sp + 0x5160#64 → rbOut.x29 = sp + 0x6500#64 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x1940#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow sp (cap - 25952) ∗
          ptsTo dkPtr dqDk dkBs ∗ ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗
          DecapsSaveArea sp rb0 ∗ DecapsDecodeSpills sp sretPtr dkPtr ∗ DecapsDecodeUninit sp ∗
          ptsTo (sp + 0xd90#64) .full (ct1Bs ++ ct2Bs) ∗
          ptsTo (sp + 0x16b0#64) .full (poly16ToBytes u0) ∗
          ptsTo (sp + 0x18b0#64) .full (poly16ToBytes u1) ∗
          ptsTo (sp + 0x1ab0#64) .full (poly16ToBytes u2) ∗
          ptsTo (sp + 0x4b60#64) .full (poly16ToBytes vPoly) ∗
          ptsTo (sp + 0x5800#64) .full (poly16ToBytes s0) ∗
          ptsTo (sp + 0x5a00#64) .full (poly16ToBytes s1) ∗
          ptsTo (sp + 0x5c00#64) .full (poly16ToBytes s2) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id)
      (Decaps768LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
        ptsTo dkPtr dqDk dkBs ∗ ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗ R) post := by
  refine step_decode_prologue rb0 hsp0 (by omega)
    fun sp rbP hsp_sub hsp_ge hsp_al hsp_bnd hpSp hp0 hp1 hp2 hp3 hp29 => ?_
  refine reaches_frame
    (step_decode_body hpl (subCap := cap - 25952) (by omega) hdk hct1 hct2 hsp_al hsp_bnd
      hpSp (hp0.trans hx0) (hp1.trans hx1) (hp2.trans hx2) (hp3.trans hx3) hp29
      fun s0 s1 s2 u0 u1 u2 vPoly rbOut hs0B hs0R hs1B hs1R hs2B hs2R hu0B hu0R hu1B hu1R hu2B hu2R hvB hvR
        rOSp rO22 rO25 rO28 rO29 => ?_)
    (by sep_frame; exact Entails.rfl)
  exact Reaches.mono_pre (by sep_cancel)
    (hcont sp s0 s1 s2 u0 u1 u2 vPoly rbOut hsp_sub hsp_ge hsp_al hsp_bnd
      hs0B hs0R hs1B hs1R hs2B hs2R hu0B hu0R hu1B hu1R hu2B hu2R hvB hvR rOSp rO22 rO25 rO28 rO29)

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Decode
