/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdStep

/-!
# Kyber-1024 Binomial Forward NTT Segments `0..3` (`Ntt1024FwdBinom0a`)

Relocation-free `<= 117`-instruction sub-atom segment lemmas `0..3` for `neon::kyber_encapsulate`
binomial forward NTT (`+0x4748..+0x4e6c`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom0a

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac SepProp Reaches regsOwn MachineRegs SimdRegs ptsTo)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdSshr8h
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (kyberEncapsNeonAtom subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem (polySlot8)

@[expose] def encFwdBinomLayersAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 3100 (slice_atom_bytes% kyberEncapsNeonAtom 0x4748 0xc6c)
theorem encFwdBinomLayersAtom_len : encFwdBinomLayersAtom.bytes.length = 0xc6c := by decide +kernel
theorem encFwdBinomLayersAtom_norel : encFwdBinomLayersAtom.relocs = [] := rfl
theorem encFwdBinomLayersAtom_align : Nat.max encFwdBinomLayersAtom.align 4 % 4 = 0 := rfl

set_option maxHeartbeats 300000 in
theorem enc_binom_seg0_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {dC1 dIn : Dfrac} {f : Fin 32 → BitVec 128}
    { x0 x1 x2 x9 x17 x18 x19 x20 x29 sp outPtr : BitVec 64}
    {pstate : Arm64.PState} {fpsr : BitVec 32}
    { v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24
     v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    { o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24
     o25 o26 o27 o28 o29 o30 o31 : BitVec 128}
    { s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 : BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : ((sp &&& 0b1111#64) == 0#64) = true)
    (hcont : ∀
      (fpsr' : BitVec 32)
      (sv_0 : BitVec 128)
      (_hsv_0 : sv_0 = (simdMul8h (simdAdd8h (f 13) (simdMul8h (f 29) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))) (dup8x16 (BitVec.truncate 16 0x3999#64))))
      (sv_1 : BitVec 128)
      (_hsv_1 : sv_1 = (simdMul8h (f 31) (dup8x16 (BitVec.truncate 16 0xf9c0#64))))
      (vd2 : BitVec 128)
      (sv_2 : BitVec 128)
      (_hsv_2 : sv_2 = (simdSqdmulh8h (simdAdd8h (f 13) (simdMul8h (f 29) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))) (dup8x16 (BitVec.truncate 16 0xfe99#64))))
      (sv_3 : BitVec 128)
      (_hsv_3 : sv_3 = (simdSqdmulh8h (simdMul8h (simdAdd8h (f 11) (simdMul8h (f 27) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))) (dup8x16 (BitVec.truncate 16 0x3999#64))) (dup8x16 (BitVec.truncate 16 0xd01#64))))
      (sv_4 : BitVec 128)
      (_hsv_4 : sv_4 = (simdSqdmulh8h (simdMul8h (simdAdd8h (f 10) (simdMul8h (f 26) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))) (dup8x16 (BitVec.truncate 16 0x3999#64))) (dup8x16 (BitVec.truncate 16 0xd01#64))))
      (sv_5 : BitVec 128)
      (_hsv_5 : sv_5 = (simdSshr8h (simdSqdmulh8h (simdAdd8h (f 9) (simdMul8h (f 25) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))) (dup8x16 (BitVec.truncate 16 0xfe99#64))) 1))
      (sv_6 : BitVec 128)
      (_hsv_6 : sv_6 = (simdAdd8h (f 12) (simdMul8h (f 28) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))))
      (sv_7 : BitVec 128)
      (_hsv_7 : sv_7 = (simdSqdmulh8h (simdMul8h (simdAdd8h (f 9) (simdMul8h (f 25) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))) (dup8x16 (BitVec.truncate 16 0x3999#64))) (dup8x16 (BitVec.truncate 16 0xd01#64))))
      (sv_8 : BitVec 128)
      (_hsv_8 : sv_8 = (simdSub8h (f 12) (simdMul8h (f 28) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))))
      (sv_9 : BitVec 128)
      (_hsv_9 : sv_9 = (simdAdd8h (f 4) (simdMul8h (f 20) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))))
      (sv_10 : BitVec 128)
      (_hsv_10 : sv_10 = (simdSub8h (f 13) (simdMul8h (f 29) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))))
      (sv_11 : BitVec 128)
      (_hsv_11 : sv_11 = (simdAdd8h (f 5) (simdMul8h (f 21) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))))
      (sv_12 : BitVec 128)
      (_hsv_12 : sv_12 = (simdSub8h (f 14) (simdMul8h (f 30) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))))
      (sv_13 : BitVec 128)
      (_hsv_13 : sv_13 = (simdSqdmulh8h (simdAdd8h (f 11) (simdMul8h (f 27) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))) (dup8x16 (BitVec.truncate 16 0xfe99#64))))
      (sv_14 : BitVec 128)
      (_hsv_14 : sv_14 = (simdAdd8h (f 14) (simdMul8h (f 30) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))))
      (sv_15 : BitVec 128)
      (_hsv_15 : sv_15 = (simdSub8h (f 8) (simdMul8h (f 24) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))))
      (sv_16 : BitVec 128)
      (_hsv_16 : sv_16 = (simdSub8h (f 9) (simdMul8h (f 25) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))))
      (sv_17 : BitVec 128)
      (_hsv_17 : sv_17 = (simdSshr8h (simdSqdmulh8h (simdAdd8h (f 8) (simdMul8h (f 24) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))) (dup8x16 (BitVec.truncate 16 0xfe99#64))) 1))
      (sv_18 : BitVec 128)
      (_hsv_18 : sv_18 = (simdSshr8h (simdSqdmulh8h (simdMul8h (simdAdd8h (f 8) (simdMul8h (f 24) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))) (dup8x16 (BitVec.truncate 16 0x3999#64))) (dup8x16 (BitVec.truncate 16 0xd01#64))) 1))
      (sv_19 : BitVec 128)
      (_hsv_19 : sv_19 = (simdAdd8h (f 1) (simdMul8h (f 17) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))))
      (sv_20 : BitVec 128)
      (_hsv_20 : sv_20 = (simdSub8h (f 10) (simdMul8h (f 26) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))))
      (sv_21 : BitVec 128)
      (_hsv_21 : sv_21 = (simdSub8h (f 11) (simdMul8h (f 27) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))))
      (sv_22 : BitVec 128)
      (_hsv_22 : sv_22 = (simdAdd8h (f 2) (simdMul8h (f 18) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))))
      (sv_23 : BitVec 128)
      (_hsv_23 : sv_23 = (simdAdd8h (f 0) (simdMul8h (f 16) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))))
      (sv_24 : BitVec 128)
      (_hsv_24 : sv_24 = (simdAdd8h (f 3) (simdMul8h (f 19) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))))
      (sv_25 : BitVec 128)
      (_hsv_25 : sv_25 = (simdSqdmulh8h (simdAdd8h (f 10) (simdMul8h (f 26) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))) (dup8x16 (BitVec.truncate 16 0xfe99#64))))
      (sv_26 : BitVec 128)
      (_hsv_26 : sv_26 = (simdAdd8h (f 7) (simdMul8h (f 23) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))))
      (sv_27 : BitVec 128)
      (_hsv_27 : sv_27 = (simdSub8h (f 3) (simdMul8h (f 19) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))))
      (sv_28 : BitVec 128)
      (_hsv_28 : sv_28 = (simdSub8h (f 4) (simdMul8h (f 20) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))))
      (sv_29 : BitVec 128)
      (_hsv_29 : sv_29 = (simdSub8h (f 6) (simdMul8h (f 22) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))))
      (sv_30 : BitVec 128)
      (_hsv_30 : sv_30 = (simdSub8h (f 5) (simdMul8h (f 21) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))))
      (sv_31 : BitVec 128)
      (_hsv_31 : sv_31 = (simdSub8h (f 7) (simdMul8h (f 23) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))))
      (sv_32 : BitVec 128)
      (_hsv_32 : sv_32 = (simdSub8h (f 2) (simdMul8h (f 18) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))))
      (sv_33 : BitVec 128)
      (_hsv_33 : sv_33 = (simdSub8h (f 1) (simdMul8h (f 17) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))))
      (sv_34 : BitVec 128)
      (_hsv_34 : sv_34 = (simdAdd8h (f 6) (simdMul8h (f 22) (dup8x16 (BitVec.truncate 16 0xf9c0#64)))))
      (sv_35 : BitVec 128)
      (_hsv_35 : sv_35 = (simdSub8h (f 0) (simdMul8h (f 16) (dup8x16 (BitVec.truncate 16 0xf9c0#64))))),
      Reaches onExit (pl'.atomAddr encFwdBinomLayersAtom.id + 0x1c8#64)
        (CodeAtomLoaded encFwdBinomLayersAtom pl' ∗
         regsOwn (MachineRegs.mk 0#64 x1 x2 0xfbb2#64 0xf9be#64 0x53be#64 0x997e#64 0xfd57#64 (outPtr + 0x10#64)
          0x313#64 0x19b#64 0x229b#64 0x6833#64 0xf9dd#64 0xc0dd#64 0xf301#64 0x4ebf#64 x17
          x18 x19 x20 0x47fa#64 0x9257#64 0x3f9#64 0x5ef9#64 0x2dc#64 0xd6dc#64 0x260#64
          0x2260#64 x29 0xf9fa#64 sp pstate fpsr'
          (SimdRegs.mk sv_0 sv_1 vd2 sv_2 sv_3 sv_4 sv_5 (dup8x16 (BitVec.truncate 16 0x3999#64)) sv_6
          sv_7 sv_8 sv_9 sv_10 sv_11 sv_12 (f 15) sv_13 sv_14
          (dup8x16 (BitVec.truncate 16 0xfe99#64)) (dup8x16 (BitVec.truncate 16 0xd01#64))
          sv_15 sv_16 sv_17 sv_18 sv_19 sv_20 sv_21 sv_22 sv_23 sv_24 sv_25 sv_26)) ∗
         polySlot8 outPtr .full o0 o1 o2 o3 o4 o5 o6 o7 ∗
         polySlot8 (outPtr + 0x80#64) .full o8 o9 o10 o11 o12 o13 o14 o15 ∗
         polySlot8 (outPtr + 0x100#64) .full o16 o17 o18 o19 o20 o21 o22 o23 ∗
         polySlot8 (outPtr + 0x180#64) .full o24 o25 o26 o27 o28 o29 o30 o31 ∗
         polySlot8 (sp + 0x3250#64) dIn (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) ∗
         polySlot8 ((sp + 0x3250#64) + 0x80#64) dIn (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) (f 14) (f 15) ∗
         polySlot8 ((sp + 0x3250#64) + 0x100#64) dIn (f 16) (f 17) (f 18) (f 19) (f 20) (f 21) (f 22) (f 23) ∗
         polySlot8 ((sp + 0x3250#64) + 0x180#64) dIn (f 24) (f 25) (f 26) (f 27) (f 28) (f 29) (f 30) (f 31) ∗
         polySlot8 (sp + BitVec.ofNat 64 0x750) .full s0 s1 sv_27 s3 sv_28 s5 sv_29 sv_30 ∗
         polySlot8 (sp + BitVec.ofNat 64 2000) .full sv_31 s9 s10 s11 sv_32 sv_33 sv_34 sv_35 ∗
         ptsTo (sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
         R) post) :
    Reaches onExit (pl'.atomAddr encFwdBinomLayersAtom.id + 0x0#64)
      (CodeAtomLoaded encFwdBinomLayersAtom pl' ∗
       regsOwn (MachineRegs.mk x0 x1 x2 0xfbb2#64 0xf9be#64 0x53be#64 0x997e#64 0xfd57#64 (outPtr + 0x10#64)
          x9 0x19b#64 0x229b#64 0x6833#64 0xf9dd#64 0xc0dd#64 0xf301#64 0x4ebf#64 x17 x18 x19
          x20 0x47fa#64 0x9257#64 0x3f9#64 0x5ef9#64 0x2dc#64 0xd6dc#64 0x260#64 0x2260#64 x29
          0xf9fa#64 sp pstate fpsr
          (SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22
          v23 v24 v25 v26 v27 v28 v29 v30 v31)) ∗
       polySlot8 outPtr .full o0 o1 o2 o3 o4 o5 o6 o7 ∗
         polySlot8 (outPtr + 0x80#64) .full o8 o9 o10 o11 o12 o13 o14 o15 ∗
         polySlot8 (outPtr + 0x100#64) .full o16 o17 o18 o19 o20 o21 o22 o23 ∗
         polySlot8 (outPtr + 0x180#64) .full o24 o25 o26 o27 o28 o29 o30 o31 ∗
         polySlot8 (sp + 0x3250#64) dIn (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) ∗
         polySlot8 ((sp + 0x3250#64) + 0x80#64) dIn (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) (f 14) (f 15) ∗
         polySlot8 ((sp + 0x3250#64) + 0x100#64) dIn (f 16) (f 17) (f 18) (f 19) (f 20) (f 21) (f 22) (f 23) ∗
         polySlot8 ((sp + 0x3250#64) + 0x180#64) dIn (f 24) (f 25) (f 26) (f 27) (f 28) (f 29) (f 30) (f 31) ∗
         polySlot8 (sp + BitVec.ofNat 64 0x750) .full s0 s1 s2 s3 s4 s5 s6 s7 ∗
         polySlot8 (sp + BitVec.ofNat 64 2000) .full s8 s9 s10 s11 s12 s13 s14 s15 ∗
         ptsTo (sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
         R) post := by
  sym_ntt_seg encFwdBinomLayersAtom encFwdBinomLayersAtom_len encFwdBinomLayersAtom_norel encFwdBinomLayersAtom_align to 0x1c8
  exact hcont _ _ rfl _ rfl _ _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _
    rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl

set_option maxHeartbeats 300000 in
theorem enc_binom_seg1_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {dC1 dIn : Dfrac} {f : Fin 32 → BitVec 128}
    { x1 x2 x9 x17 x18 x19 x20 x29 sp outPtr : BitVec 64}
    {pstate : Arm64.PState} {fpsr : BitVec 32}
    { v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24
     v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    { o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24
     o25 o26 o27 o28 o29 o30 o31 : BitVec 128}
    { s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 : BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : ((sp &&& 0b1111#64) == 0#64) = true)
    (hcont : ∀
      (fpsr' : BitVec 32)
      (sv_36 : BitVec 128)
      (_hsv_36 : sv_36 = (simdSshr8h (simdSqdmulh8h (simdMul8h v10 (dup8x16 (BitVec.truncate 16 x9))) v19) 1))
      (sv_37 : BitVec 128)
      (_hsv_37 : sv_37 = (simdSub8h (simdSshr8h (simdSqdmulh8h v26 (dup8x16 (BitVec.truncate 16 0xfa13#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v26 (dup8x16 (BitVec.truncate 16 x9))) v19) 1)))
      (sv_38 : BitVec 128)
      (_hsv_38 : sv_38 = (simdAdd8h (simdSub8h (simdSshr8h v3 1) (simdSshr8h (simdSqdmulh8h v0 v19) 1)) v13))
      (sv_39 : BitVec 128)
      (_hsv_39 : sv_39 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v8 v18) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v8 v7) v19) 1)) v11))
      (sv_40 : BitVec 128)
      (_hsv_40 : sv_40 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v25 (dup8x16 (BitVec.truncate 16 0xfa13#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v25 (dup8x16 (BitVec.truncate 16 x9))) v19) 1)) s12))
      (sv_41 : BitVec 128)
      (_hsv_41 : sv_41 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v17 v18) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v17 v7) v19) 1)) s14))
      (sv_42 : BitVec 128)
      (_hsv_42 : sv_42 = (simdAdd8h (simdSub8h v6 (simdSshr8h v9 1)) v24))
      (sv_43 : BitVec 128)
      (_hsv_43 : sv_43 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v20 (dup8x16 (BitVec.truncate 16 0xfa13#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v20 (dup8x16 (BitVec.truncate 16 x9))) v19) 1)) s15))
      (sv_44 : BitVec 128)
      (_hsv_44 : sv_44 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h (simdAdd8h v15 v1) v18) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h (simdAdd8h v15 v1) v7) v19) 1)) v31))
      (sv_45 : BitVec 128)
      (_hsv_45 : sv_45 = (simdMul8h (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v8 v18) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v8 v7) v19) 1)) v11) (dup8x16 (BitVec.truncate 16 0x34d5#64))))
      (sv_46 : BitVec 128)
      (_hsv_46 : sv_46 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v21 (dup8x16 (BitVec.truncate 16 0xfa13#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v21 (dup8x16 (BitVec.truncate 16 x9))) v19) 1)) s13))
      (sv_47 : BitVec 128)
      (_hsv_47 : sv_47 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v26 (dup8x16 (BitVec.truncate 16 0xfa13#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v26 (dup8x16 (BitVec.truncate 16 x9))) v19) 1)) s2))
      (sv_48 : BitVec 128)
      (_hsv_48 : sv_48 = (simdSqdmulh8h (simdMul8h v14 (dup8x16 (BitVec.truncate 16 x9))) v19))
      (sv_49 : BitVec 128)
      (_hsv_49 : sv_49 = (simdSshr8h (simdSqdmulh8h v10 (dup8x16 (BitVec.truncate 16 0xfa13#64))) 1))
      (sv_50 : BitVec 128)
      (_hsv_50 : sv_50 = (simdSub8h v11 (simdSub8h (simdSshr8h (simdSqdmulh8h v8 v18) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v8 v7) v19) 1))))
      (sv_51 : BitVec 128)
      (_hsv_51 : sv_51 = (simdSqdmulh8h v12 (dup8x16 (BitVec.truncate 16 0xfa13#64))))
      (sv_52 : BitVec 128)
      (_hsv_52 : sv_52 = (simdSub8h v31 (simdSub8h (simdSshr8h (simdSqdmulh8h (simdAdd8h v15 v1) v18) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h (simdAdd8h v15 v1) v7) v19) 1))))
      (sv_53 : BitVec 128)
      (_hsv_53 : sv_53 = (simdAdd8h (simdSub8h (simdSshr8h v16 1) (simdSshr8h v4 1)) v29))
      (sv_54 : BitVec 128)
      (_hsv_54 : sv_54 = (simdSub8h v13 (simdSub8h (simdSshr8h v3 1) (simdSshr8h (simdSqdmulh8h v0 v19) 1))))
      (sv_55 : BitVec 128)
      (_hsv_55 : sv_55 = (simdSub8h s14 (simdSub8h (simdSshr8h (simdSqdmulh8h v17 v18) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v17 v7) v19) 1))))
      (sv_56 : BitVec 128)
      (_hsv_56 : sv_56 = (simdSqdmulh8h (simdMul8h v12 (dup8x16 (BitVec.truncate 16 x9))) v19))
      (vd28 : BitVec 128)
      (sv_57 : BitVec 128)
      (_hsv_57 : sv_57 = (simdSqdmulh8h v14 (dup8x16 (BitVec.truncate 16 0xfa13#64))))
      (sv_58 : BitVec 128)
      (_hsv_58 : sv_58 = (simdAdd8h (simdSub8h (simdSshr8h v30 1) (simdSshr8h v5 1)) v27))
      (sv_59 : BitVec 128)
      (_hsv_59 : sv_59 = (simdSqdmulh8h (simdMul8h (simdSub8h v15 v1) (dup8x16 (BitVec.truncate 16 x9))) v19))
      (sv_60 : BitVec 128)
      (_hsv_60 : sv_60 = (simdSub8h v24 (simdSub8h v6 (simdSshr8h v9 1))))
      (sv_61 : BitVec 128)
      (_hsv_61 : sv_61 = (simdSub8h v29 (simdSub8h (simdSshr8h v16 1) (simdSshr8h v4 1))))
      (sv_62 : BitVec 128)
      (_hsv_62 : sv_62 = (simdSub8h v27 (simdSub8h (simdSshr8h v30 1) (simdSshr8h v5 1))))
      (sv_63 : BitVec 128)
      (_hsv_63 : sv_63 = (simdSub8h s12 (simdSub8h (simdSshr8h (simdSqdmulh8h v25 (dup8x16 (BitVec.truncate 16 0xfa13#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v25 (dup8x16 (BitVec.truncate 16 x9))) v19) 1))))
      (sv_64 : BitVec 128)
      (_hsv_64 : sv_64 = (simdSub8h s15 (simdSub8h (simdSshr8h (simdSqdmulh8h v20 (dup8x16 (BitVec.truncate 16 0xfa13#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v20 (dup8x16 (BitVec.truncate 16 x9))) v19) 1))))
      (sv_65 : BitVec 128)
      (_hsv_65 : sv_65 = (simdSub8h s13 (simdSub8h (simdSshr8h (simdSqdmulh8h v21 (dup8x16 (BitVec.truncate 16 0xfa13#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v21 (dup8x16 (BitVec.truncate 16 x9))) v19) 1)))),
      Reaches onExit (pl'.atomAddr encFwdBinomLayersAtom.id + 0x390#64)
        (CodeAtomLoaded encFwdBinomLayersAtom pl' ∗
         regsOwn (MachineRegs.mk 0#64 x1 x2 0xfbb2#64 0xf9be#64 0x53be#64 0x997e#64 0xfd57#64 (outPtr + 0x10#64)
          0xcf8e#64 0x19b#64 0x229b#64 0x6833#64 0xf9dd#64 0xc0dd#64 0xf301#64 0x4ebf#64 x17
          x18 x19 x20 0x47fa#64 0x9257#64 0x3f9#64 0x5ef9#64 0x2dc#64 0xd6dc#64 0x260#64
          0x2260#64 x29 0xf9fa#64 sp pstate fpsr'
          (SimdRegs.mk sv_36 sv_37 sv_38 sv_39 sv_40 sv_41 s2 (dup8x16 (BitVec.truncate 16 0x5d5#64))
          sv_42 (simdSub8h v15 v1) sv_43 sv_44 sv_45 sv_46 sv_47
          (simdAdd8h (simdSub8h v22 v23) v28) sv_48 sv_49
          (dup8x16 (BitVec.truncate 16 0xfa13#64)) v19 sv_50 sv_51 sv_52 sv_53
          (dup8x16 (BitVec.truncate 16 0x34d5#64)) sv_54 sv_55 sv_56 vd28 sv_57 sv_58 sv_59)) ∗
         polySlot8 outPtr .full o0 o1 o2 o3 o4 o5 o6 o7 ∗
         polySlot8 (outPtr + 0x80#64) .full o8 o9 o10 o11 o12 o13 o14 o15 ∗
         polySlot8 (outPtr + 0x100#64) .full o16 o17 o18 o19 o20 o21 o22 o23 ∗
         polySlot8 (outPtr + 0x180#64) .full o24 o25 o26 o27 o28 o29 o30 o31 ∗
         polySlot8 (sp + 0x3250#64) dIn (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) ∗
         polySlot8 ((sp + 0x3250#64) + 0x80#64) dIn (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) (f 14) (f 15) ∗
         polySlot8 ((sp + 0x3250#64) + 0x100#64) dIn (f 16) (f 17) (f 18) (f 19) (f 20) (f 21) (f 22) (f 23) ∗
         polySlot8 ((sp + 0x3250#64) + 0x180#64) dIn (f 24) (f 25) (f 26) (f 27) (f 28) (f 29) (f 30) (f 31) ∗
         polySlot8 (sp + BitVec.ofNat 64 0x750) .full s0 (simdSub8h v28 (simdSub8h v22 v23)) s2 sv_60 s4 sv_61 s6 s7 ∗
         polySlot8 (sp + BitVec.ofNat 64 2000) .full s8 s9 sv_62 s11 s12 sv_63 sv_64 sv_65 ∗
         ptsTo (sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
         R) post) :
    Reaches onExit (pl'.atomAddr encFwdBinomLayersAtom.id + 0x1c8#64)
      (CodeAtomLoaded encFwdBinomLayersAtom pl' ∗
       regsOwn (MachineRegs.mk 0#64 x1 x2 0xfbb2#64 0xf9be#64 0x53be#64 0x997e#64 0xfd57#64 (outPtr + 0x10#64)
          x9 0x19b#64 0x229b#64 0x6833#64 0xf9dd#64 0xc0dd#64 0xf301#64 0x4ebf#64 x17 x18 x19
          x20 0x47fa#64 0x9257#64 0x3f9#64 0x5ef9#64 0x2dc#64 0xd6dc#64 0x260#64 0x2260#64 x29
          0xf9fa#64 sp pstate fpsr
          (SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22
          v23 v24 v25 v26 v27 v28 v29 v30 v31)) ∗
       polySlot8 outPtr .full o0 o1 o2 o3 o4 o5 o6 o7 ∗
         polySlot8 (outPtr + 0x80#64) .full o8 o9 o10 o11 o12 o13 o14 o15 ∗
         polySlot8 (outPtr + 0x100#64) .full o16 o17 o18 o19 o20 o21 o22 o23 ∗
         polySlot8 (outPtr + 0x180#64) .full o24 o25 o26 o27 o28 o29 o30 o31 ∗
         polySlot8 (sp + 0x3250#64) dIn (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) ∗
         polySlot8 ((sp + 0x3250#64) + 0x80#64) dIn (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) (f 14) (f 15) ∗
         polySlot8 ((sp + 0x3250#64) + 0x100#64) dIn (f 16) (f 17) (f 18) (f 19) (f 20) (f 21) (f 22) (f 23) ∗
         polySlot8 ((sp + 0x3250#64) + 0x180#64) dIn (f 24) (f 25) (f 26) (f 27) (f 28) (f 29) (f 30) (f 31) ∗
         polySlot8 (sp + BitVec.ofNat 64 0x750) .full s0 s1 s2 s3 s4 s5 s6 s7 ∗
         polySlot8 (sp + BitVec.ofNat 64 2000) .full s8 s9 s10 s11 s12 s13 s14 s15 ∗
         ptsTo (sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
         R) post := by
  sym_ntt_seg encFwdBinomLayersAtom encFwdBinomLayersAtom_len encFwdBinomLayersAtom_norel encFwdBinomLayersAtom_align to 0x390
  exact hcont _ _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _
    rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _
    rfl _ rfl

set_option maxHeartbeats 300000 in
theorem enc_binom_seg2_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {dC1 dIn : Dfrac} {f : Fin 32 → BitVec 128}
    { x1 x2 x9 x17 x18 x19 x20 x29 sp outPtr : BitVec 64}
    {pstate : Arm64.PState} {fpsr : BitVec 32}
    { v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24
     v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    { o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24
     o25 o26 o27 o28 o29 o30 o31 : BitVec 128}
    { s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 : BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : ((sp &&& 0b1111#64) == 0#64) = true)
    (hcont : ∀
      (fpsr' : BitVec 32)
      (sv_66 : BitVec 128)
      (_hsv_66 : sv_66 = (simdSqdmulh8h (simdMul8h (simdAdd8h (simdSub8h (simdSshr8h v29 1) (simdSshr8h v16 1)) s6) (dup8x16 (BitVec.truncate 16 0x6e1f#64))) v19))
      (sv_67 : BitVec 128)
      (_hsv_67 : sv_67 = (simdSqdmulh8h (simdMul8h (simdAdd8h (simdSub8h (simdSshr8h v21 1) (simdSshr8h v27 1)) s7) (dup8x16 (BitVec.truncate 16 0x6e1f#64))) v19))
      (sv_68 : BitVec 128)
      (_hsv_68 : sv_68 = (simdSub8h (simdSshr8h (simdSqdmulh8h (simdAdd8h (simdSub8h v17 v0) s4) (dup8x16 (BitVec.truncate 16 0x11f#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h (simdAdd8h (simdSub8h v17 v0) s4) (dup8x16 (BitVec.truncate 16 0x6e1f#64))) v19) 1)))
      (sv_69 : BitVec 128)
      (_hsv_69 : sv_69 = (simdSub8h (simdSshr8h (simdSqdmulh8h v26 (dup8x16 (BitVec.truncate 16 0x58e#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v26 (dup8x16 (BitVec.truncate 16 x9))) v19) 1)))
      (vd5 : BitVec 128)
      (sv_70 : BitVec 128)
      (_hsv_70 : sv_70 = (simdSub8h v30 (simdSub8h (simdSshr8h (simdSqdmulh8h v5 v7) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v5 v24) v19) 1))))
      (sv_71 : BitVec 128)
      (_hsv_71 : sv_71 = (simdSub8h (simdSshr8h (simdSqdmulh8h v22 (dup8x16 (BitVec.truncate 16 0x58e#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v22 (dup8x16 (BitVec.truncate 16 x9))) v19) 1)))
      (sv_72 : BitVec 128)
      (_hsv_72 : sv_72 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v25 (dup8x16 (BitVec.truncate 16 0x58e#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v25 (dup8x16 (BitVec.truncate 16 x9))) v19) 1)) s3))
      (sv_73 : BitVec 128)
      (_hsv_73 : sv_73 = (simdSub8h v15 (simdSub8h (simdSshr8h (simdSqdmulh8h v3 v7) 1) (simdSshr8h (simdSqdmulh8h v12 v19) 1))))
      (sv_74 : BitVec 128)
      (_hsv_74 : sv_74 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v9 v18) 1) (simdSshr8h v31 1)) s8))
      (sv_75 : BitVec 128)
      (_hsv_75 : sv_75 = (simdSqdmulh8h (simdAdd8h (simdSub8h (simdSshr8h v21 1) (simdSshr8h v27 1)) s7) (dup8x16 (BitVec.truncate 16 0x11f#64))))
      (sv_76 : BitVec 128)
      (_hsv_76 : sv_76 = (simdSub8h v8 (simdSub8h (simdSshr8h (simdSqdmulh8h v2 v7) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v2 v24) v19) 1))))
      (sv_77 : BitVec 128)
      (_hsv_77 : sv_77 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v11 v7) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v11 v24) v19) 1)) v23))
      (sv_78 : BitVec 128)
      (_hsv_78 : sv_78 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v20 (dup8x16 (BitVec.truncate 16 0x58e#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v20 (dup8x16 (BitVec.truncate 16 x9))) v19) 1)) s1))
      (vd18 : BitVec 128)
      (sv_79 : BitVec 128)
      (_hsv_79 : sv_79 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v3 v7) 1) (simdSshr8h (simdSqdmulh8h v12 v19) 1)) v15))
      (sv_80 : BitVec 128)
      (_hsv_80 : sv_80 = (simdSub8h s10 (simdSub8h (simdSshr8h (simdSqdmulh8h v26 (dup8x16 (BitVec.truncate 16 0x58e#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v26 (dup8x16 (BitVec.truncate 16 x9))) v19) 1))))
      (sv_81 : BitVec 128)
      (_hsv_81 : sv_81 = (simdAdd8h (simdSub8h (simdSshr8h v29 1) (simdSshr8h v16 1)) s6))
      (sv_82 : BitVec 128)
      (_hsv_82 : sv_82 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v5 v7) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v5 v24) v19) 1)) v30))
      (sv_83 : BitVec 128)
      (_hsv_83 : sv_83 = (simdSub8h v23 (simdSub8h (simdSshr8h (simdSqdmulh8h v11 v7) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v11 v24) v19) 1))))
      (sv_84 : BitVec 128)
      (_hsv_84 : sv_84 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v2 v7) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v2 v24) v19) 1)) v8))
      (sv_85 : BitVec 128)
      (_hsv_85 : sv_85 = (simdSub8h s8 (simdSub8h (simdSshr8h (simdSqdmulh8h v9 v18) 1) (simdSshr8h v31 1))))
      (sv_86 : BitVec 128)
      (_hsv_86 : sv_86 = (simdSub8h s7 (simdSub8h (simdSshr8h v21 1) (simdSshr8h v27 1))))
      (sv_87 : BitVec 128)
      (_hsv_87 : sv_87 = (simdMul8h (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v9 v18) 1) (simdSshr8h v31 1)) s8) (dup8x16 (BitVec.truncate 16 0x6e1f#64))))
      (sv_88 : BitVec 128)
      (_hsv_88 : sv_88 = (simdSub8h s6 (simdSub8h (simdSshr8h v29 1) (simdSshr8h v16 1))))
      (sv_89 : BitVec 128)
      (_hsv_89 : sv_89 = (simdSub8h s3 (simdSub8h (simdSshr8h (simdSqdmulh8h v25 (dup8x16 (BitVec.truncate 16 0x58e#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v25 (dup8x16 (BitVec.truncate 16 x9))) v19) 1))))
      (sv_90 : BitVec 128)
      (_hsv_90 : sv_90 = (simdSub8h s1 (simdSub8h (simdSshr8h (simdSqdmulh8h v20 (dup8x16 (BitVec.truncate 16 0x58e#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v20 (dup8x16 (BitVec.truncate 16 x9))) v19) 1)))),
      Reaches onExit (pl'.atomAddr encFwdBinomLayersAtom.id + 0x55c#64)
        (CodeAtomLoaded encFwdBinomLayersAtom pl' ∗
         regsOwn (MachineRegs.mk 0#64 x1 x2 0xfbb2#64 0xf9be#64 0x53be#64 0x997e#64 0xfd57#64 (outPtr + 0x10#64)
          (sp + 0x60c0#64) 0x19b#64 0x229b#64 0x6833#64 0xf9dd#64 0xc0dd#64 0xf301#64
          0x4ebf#64 x17 x18 x19 x20 0x47fa#64 0x9257#64 0x3f9#64 0x5ef9#64 0x2dc#64 0xd6dc#64
          0x260#64 0x2260#64 x29 0xf9fa#64 sp pstate fpsr'
          (SimdRegs.mk sv_66 sv_67 s10 sv_68 sv_69 vd5 sv_70 sv_71 sv_72 sv_73 v10 sv_74 sv_75 v13 v14
          sv_76 sv_77 sv_78 vd18 v19 sv_79 (simdSub8h s4 (simdSub8h v17 v0))
          (dup8x16 (BitVec.truncate 16 0x11f#64)) sv_80 sv_81 sv_82 sv_83 sv_84 sv_85 sv_86
          (dup8x16 (BitVec.truncate 16 0xae55#64)) sv_87)) ∗
         polySlot8 outPtr .full o0 o1 o2 o3 o4 o5 o6 o7 ∗
         polySlot8 (outPtr + 0x80#64) .full o8 o9 o10 o11 o12 o13 o14 o15 ∗
         polySlot8 (outPtr + 0x100#64) .full o16 o17 o18 o19 o20 o21 o22 o23 ∗
         polySlot8 (outPtr + 0x180#64) .full o24 o25 o26 o27 o28 o29 o30 o31 ∗
         polySlot8 (sp + 0x3250#64) dIn (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) ∗
         polySlot8 ((sp + 0x3250#64) + 0x80#64) dIn (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) (f 14) (f 15) ∗
         polySlot8 ((sp + 0x3250#64) + 0x100#64) dIn (f 16) (f 17) (f 18) (f 19) (f 20) (f 21) (f 22) (f 23) ∗
         polySlot8 ((sp + 0x3250#64) + 0x180#64) dIn (f 24) (f 25) (f 26) (f 27) (f 28) (f 29) (f 30) (f 31) ∗
         polySlot8 (sp + BitVec.ofNat 64 0x750) .full v4 s1 s2 s3 sv_88 s5 s6 sv_89 ∗
         polySlot8 (sp + BitVec.ofNat 64 2000) .full sv_90 s9 s10 s11 (simdSub8h v6 v1) s13 s14 s15 ∗
         ptsTo (sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
         R) post) :
    Reaches onExit (pl'.atomAddr encFwdBinomLayersAtom.id + 0x390#64)
      (CodeAtomLoaded encFwdBinomLayersAtom pl' ∗
       regsOwn (MachineRegs.mk 0#64 x1 x2 0xfbb2#64 0xf9be#64 0x53be#64 0x997e#64 0xfd57#64 (outPtr + 0x10#64)
          x9 0x19b#64 0x229b#64 0x6833#64 0xf9dd#64 0xc0dd#64 0xf301#64 0x4ebf#64 x17 x18 x19
          x20 0x47fa#64 0x9257#64 0x3f9#64 0x5ef9#64 0x2dc#64 0xd6dc#64 0x260#64 0x2260#64 x29
          0xf9fa#64 sp pstate fpsr
          (SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22
          v23 v24 v25 v26 v27 v28 v29 v30 v31)) ∗
       polySlot8 outPtr .full o0 o1 o2 o3 o4 o5 o6 o7 ∗
         polySlot8 (outPtr + 0x80#64) .full o8 o9 o10 o11 o12 o13 o14 o15 ∗
         polySlot8 (outPtr + 0x100#64) .full o16 o17 o18 o19 o20 o21 o22 o23 ∗
         polySlot8 (outPtr + 0x180#64) .full o24 o25 o26 o27 o28 o29 o30 o31 ∗
         polySlot8 (sp + 0x3250#64) dIn (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) ∗
         polySlot8 ((sp + 0x3250#64) + 0x80#64) dIn (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) (f 14) (f 15) ∗
         polySlot8 ((sp + 0x3250#64) + 0x100#64) dIn (f 16) (f 17) (f 18) (f 19) (f 20) (f 21) (f 22) (f 23) ∗
         polySlot8 ((sp + 0x3250#64) + 0x180#64) dIn (f 24) (f 25) (f 26) (f 27) (f 28) (f 29) (f 30) (f 31) ∗
         polySlot8 (sp + BitVec.ofNat 64 0x750) .full s0 s1 s2 s3 s4 s5 s6 s7 ∗
         polySlot8 (sp + BitVec.ofNat 64 2000) .full s8 s9 s10 s11 s12 s13 s14 s15 ∗
         ptsTo (sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
         R) post := by
  sym_ntt_seg encFwdBinomLayersAtom encFwdBinomLayersAtom_len encFwdBinomLayersAtom_norel encFwdBinomLayersAtom_align to 0x55c
  exact hcont _ _ rfl _ rfl _ rfl _ rfl _ _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    _ _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl

set_option maxHeartbeats 300000 in
theorem enc_binom_seg3_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {dC1 dIn : Dfrac} {f : Fin 32 → BitVec 128}
    { x1 x2 x9 x18 x19 x20 x29 sp outPtr : BitVec 64}
    {pstate : Arm64.PState} {fpsr : BitVec 32}
    { v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24
     v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    { o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24
     o25 o26 o27 o28 o29 o30 o31 : BitVec 128}
    { s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 : BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : ((sp &&& 0b1111#64) == 0#64) = true)
    (hcont : ∀
      (fpsr' : BitVec 32)
      (sv_91 : BitVec 128)
      (_hsv_91 : sv_91 = (simdSub8h (simdSshr8h (simdSqdmulh8h (simdAdd8h v4 v2) (dup8x16 (BitVec.truncate 16 0x629#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h (simdAdd8h v4 v2) (dup8x16 (BitVec.truncate 16 0xf129#64))) v19) 1)))
      (sv_92 : BitVec 128)
      (_hsv_92 : sv_92 = (simdSub8h (simdSshr8h (simdSqdmulh8h v21 (dup8x16 0x00ca#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v21 (dup8x16 (BitVec.truncate 16 0xbeca#64))) v19) 1)))
      (sv_93 : BitVec 128)
      (_hsv_93 : sv_93 = (simdMul8h v28 (dup8x16 (BitVec.truncate 16 0xbeca#64))))
      (vd3 : BitVec 128)
      (sv_94 : BitVec 128)
      (_hsv_94 : sv_94 = (simdSqdmulh8h (simdMul8h s4 (dup8x16 (BitVec.truncate 16 0xbeca#64))) v19))
      (vd6 : BitVec 128)
      (sv_95 : BitVec 128)
      (_hsv_95 : sv_95 = (simdSub8h (simdSshr8h (simdSqdmulh8h (simdAdd8h v7 s5) (dup8x16 (BitVec.truncate 16 0x629#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h (simdAdd8h v7 s5) (dup8x16 (BitVec.truncate 16 0xf129#64))) v19) 1)))
      (sv_96 : BitVec 128)
      (_hsv_96 : sv_96 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v24 v22) 1) (simdSshr8h v0 1)) s0))
      (sv_97 : BitVec 128)
      (_hsv_97 : sv_97 = (simdAdd8h (simdSub8h (simdSshr8h v12 1) (simdSshr8h v1 1)) v13))
      (vd14 : BitVec 128)
      (vd16 : BitVec 128)
      (sv_98 : BitVec 128)
      (_hsv_98 : sv_98 = (simdSub8h v14 (simdSub8h (simdSshr8h (simdSqdmulh8h v11 v22) 1) (simdSshr8h (simdSqdmulh8h v31 v19) 1))))
      (sv_99 : BitVec 128)
      (_hsv_99 : sv_99 = (simdMul8h v23 (dup8x16 (BitVec.truncate 16 0xc2b6#64))))
      (sv_100 : BitVec 128)
      (_hsv_100 : sv_100 = (simdSub8h s0 (simdSub8h (simdSshr8h (simdSqdmulh8h v24 v22) 1) (simdSshr8h v0 1))))
      (sv_101 : BitVec 128)
      (_hsv_101 : sv_101 = (simdMul8h (simdSub8h s5 v7) (dup8x16 (BitVec.truncate 16 0xc2b6#64))))
      (sv_102 : BitVec 128)
      (_hsv_102 : sv_102 = (simdSub8h v13 (simdSub8h (simdSshr8h v12 1) (simdSshr8h v1 1))))
      (vd26 : BitVec 128)
      (sv_103 : BitVec 128)
      (_hsv_103 : sv_103 = (simdSub8h (simdSshr8h (simdSqdmulh8h v29 (dup8x16 0x00ca#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v29 (dup8x16 (BitVec.truncate 16 0xbeca#64))) v19) 1)))
      (vd29 : BitVec 128)
      (sv_104 : BitVec 128)
      (_hsv_104 : sv_104 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v11 v22) 1) (simdSshr8h (simdSqdmulh8h v31 v19) 1)) v14))
      (vd31 : BitVec 128)
      (sv_105 : BitVec 128)
      (_hsv_105 : sv_105 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v25 (dup8x16 0xff55#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v25 v30) v19) 1)) v20))
      (sv_106 : BitVec 128)
      (_hsv_106 : sv_106 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v16 (dup8x16 0xff55#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v16 v30) v19) 1)) v27))
      (sv_107 : BitVec 128)
      (_hsv_107 : sv_107 = (simdSub8h v20 (simdSub8h (simdSshr8h (simdSqdmulh8h v25 (dup8x16 0xff55#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v25 v30) v19) 1))))
      (sv_108 : BitVec 128)
      (_hsv_108 : sv_108 = (simdSub8h v27 (simdSub8h (simdSshr8h (simdSqdmulh8h v16 (dup8x16 0xff55#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v16 v30) v19) 1))))
      (sv_109 : BitVec 128)
      (_hsv_109 : sv_109 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v6 (dup8x16 (BitVec.truncate 16 0x26e#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v6 (dup8x16 (BitVec.truncate 16 0x6c6e#64))) v19) 1)) v9))
      (sv_110 : BitVec 128)
      (_hsv_110 : sv_110 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v26 (dup8x16 (BitVec.truncate 16 0x26e#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v26 (dup8x16 (BitVec.truncate 16 0x6c6e#64))) v19) 1)) v15))
      (sv_111 : BitVec 128)
      (_hsv_111 : sv_111 = (simdSub8h v9 (simdSub8h (simdSshr8h (simdSqdmulh8h v6 (dup8x16 (BitVec.truncate 16 0x26e#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v6 (dup8x16 (BitVec.truncate 16 0x6c6e#64))) v19) 1))))
      (sv_112 : BitVec 128)
      (_hsv_112 : sv_112 = (simdSub8h v15 (simdSub8h (simdSshr8h (simdSqdmulh8h v26 (dup8x16 (BitVec.truncate 16 0x26e#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v26 (dup8x16 (BitVec.truncate 16 0x6c6e#64))) v19) 1))))
      (od17 : BitVec 128),
      Reaches onExit (pl'.atomAddr encFwdBinomLayersAtom.id + 0x724#64)
        (CodeAtomLoaded encFwdBinomLayersAtom pl' ∗
         regsOwn (MachineRegs.mk 0#64 x1 x2 0xfbb2#64 0xf9be#64 0x53be#64 0x997e#64 0xfd57#64 (outPtr + 0x10#64)
          0x29c2#64 0x19b#64 0x229b#64 0x6833#64 0xf9dd#64 0xc0dd#64 0xf301#64 0x4ebf#64
          outPtr x18 x19 x20 0x47fa#64 0x9257#64 0x3f9#64 0x5ef9#64 0x2dc#64 0xd6dc#64
          0x260#64 0x2260#64 x29 0xf9fa#64 sp pstate fpsr'
          (SimdRegs.mk sv_91 sv_92 sv_93 vd3 (simdSqdmulh8h s4 (dup8x16 0x00ca#16)) sv_94 vd6 sv_95 v8 v9
          sv_96 s12 (simdSub8h s5 v7) sv_97 vd14 0x03020302030203020100010001000100#128 vd16
          v17 sv_98 v19 (simdSqdmulh8h v28 (dup8x16 0x00ca#16)) sv_99 sv_100 v23 sv_101 sv_102
          vd26 sv_103 v28 vd29 sv_104 vd31)) ∗
         polySlot8 outPtr .full sv_105 sv_106 sv_107 sv_108 sv_109 sv_110 sv_111 sv_112 ∗
         polySlot8 (outPtr + 0x80#64) .full o8 o9 o10 o11 o12 o13 o14 o15 ∗
         polySlot8 (outPtr + 0x100#64) .full (simdAdd8h v3 v10) od17 o18 o19 o20 o21 o22 o23 ∗
         polySlot8 (outPtr + 0x180#64) .full o24 o25 o26 o27 o28 o29 o30 o31 ∗
         polySlot8 (sp + 0x3250#64) dIn (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) ∗
         polySlot8 ((sp + 0x3250#64) + 0x80#64) dIn (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) (f 14) (f 15) ∗
         polySlot8 ((sp + 0x3250#64) + 0x100#64) dIn (f 16) (f 17) (f 18) (f 19) (f 20) (f 21) (f 22) (f 23) ∗
         polySlot8 ((sp + 0x3250#64) + 0x180#64) dIn (f 24) (f 25) (f 26) (f 27) (f 28) (f 29) (f 30) (f 31) ∗
         polySlot8 (sp + BitVec.ofNat 64 0x750) .full s0 s1 s2 s3 s4 s5 s6 s7 ∗
         polySlot8 (sp + BitVec.ofNat 64 2000) .full s8 s9 (simdSub8h v10 v3) s11 s12 s13 s14 s15 ∗
         ptsTo (sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
         R) post) :
    Reaches onExit (pl'.atomAddr encFwdBinomLayersAtom.id + 0x560#64)
      (CodeAtomLoaded encFwdBinomLayersAtom pl' ∗
       regsOwn (MachineRegs.mk 0#64 x1 x2 0xfbb2#64 0xf9be#64 0x53be#64 0x997e#64 0xfd57#64 (outPtr + 0x10#64)
          x9 0x19b#64 0x229b#64 0x6833#64 0xf9dd#64 0xc0dd#64 0xf301#64 0x4ebf#64 outPtr x18
          x19 x20 0x47fa#64 0x9257#64 0x3f9#64 0x5ef9#64 0x2dc#64 0xd6dc#64 0x260#64 0x2260#64
          x29 0xf9fa#64 sp pstate fpsr
          (SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22
          v23 v24 v25 v26 v27 v28 v29 v30 v31)) ∗
       polySlot8 outPtr .full o0 o1 o2 o3 o4 o5 o6 o7 ∗
         polySlot8 (outPtr + 0x80#64) .full o8 o9 o10 o11 o12 o13 o14 o15 ∗
         polySlot8 (outPtr + 0x100#64) .full o16 o17 o18 o19 o20 o21 o22 o23 ∗
         polySlot8 (outPtr + 0x180#64) .full o24 o25 o26 o27 o28 o29 o30 o31 ∗
         polySlot8 (sp + 0x3250#64) dIn (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) ∗
         polySlot8 ((sp + 0x3250#64) + 0x80#64) dIn (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) (f 14) (f 15) ∗
         polySlot8 ((sp + 0x3250#64) + 0x100#64) dIn (f 16) (f 17) (f 18) (f 19) (f 20) (f 21) (f 22) (f 23) ∗
         polySlot8 ((sp + 0x3250#64) + 0x180#64) dIn (f 24) (f 25) (f 26) (f 27) (f 28) (f 29) (f 30) (f 31) ∗
         polySlot8 (sp + BitVec.ofNat 64 0x750) .full s0 s1 s2 s3 s4 s5 s6 s7 ∗
         polySlot8 (sp + BitVec.ofNat 64 2000) .full s8 s9 s10 s11 s12 s13 s14 s15 ∗
         ptsTo (sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
         R) post := by
  sym_ntt_seg encFwdBinomLayersAtom encFwdBinomLayersAtom_len encFwdBinomLayersAtom_norel encFwdBinomLayersAtom_align to 0x724
  exact hcont _ _ rfl _ rfl _ rfl _ _ rfl _ _ rfl _ rfl _ rfl _ _ _ rfl _ rfl _ rfl _ rfl _ rfl
    _ _ rfl _ _ rfl _ _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom0a
