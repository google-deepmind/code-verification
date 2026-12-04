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
# Kyber-1024 Decaps General Forward NTT Segments `0..5` (`Ntt1024FwdGen0a`)

Relocation-free `<= 108`-instruction sub-atom segment lemmas `0..5` for `neon::kyber_decapsulate`
general forward NTT (`+0x0740..+0x1160`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdGen0a

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac SepProp Reaches regsOwn MachineRegs SimdRegs ptsTo)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdSshr8h
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (kyberDecapsNeonAtom subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem (polySlot8)

@[expose] def decFwdGenLayersAtom : Carbon.ObjLink.CodeAtom :=
  subAtom 3202 (slice_atom_bytes% kyberDecapsNeonAtom 0x0740 0xd84)
theorem decFwdGenLayersAtom_len : decFwdGenLayersAtom.bytes.length = 0xd84 := by decide +kernel
theorem decFwdGenLayersAtom_norel : decFwdGenLayersAtom.relocs = [] := rfl
theorem decFwdGenLayersAtom_align : Nat.max decFwdGenLayersAtom.align 4 % 4 = 0 := rfl

set_option maxHeartbeats 300000 in
theorem dec_gen_seg0_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {dC : Dfrac}
    { x0 x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x25 x26 x27
     x28 x29 x30 sp uPtr : BitVec 64}
    {pstate : Arm64.PState} {fpsr : BitVec 32}
    { v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24
     v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    { o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24
     o25 o26 o27 o28 o29 o30 o31 : BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : ((sp &&& 0b1111#64) == 0#64) = true)
    (hcont : ∀
      (fpsr' : BitVec 32)
      (vd0 : BitVec 128)
      (vd2 : BitVec 128)
      (vd3 : BitVec 128)
      (sv_0 : BitVec 128)
      (_hsv_0 : sv_0 = (simdSub8h (simdSshr8h (simdSqdmulh8h o25 v29) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o25 v26) (dup8x16 0x0d01#16)) 1)))
      (sv_1 : BitVec 128)
      (_hsv_1 : sv_1 = (simdSqdmulh8h (simdMul8h o27 v26) (dup8x16 0x0d01#16)))
      (sv_2 : BitVec 128)
      (_hsv_2 : sv_2 = (simdSub8h (simdSshr8h (simdSqdmulh8h o24 v29) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o24 v26) (dup8x16 0x0d01#16)) 1)))
      (vd17 : BitVec 128)
      (vd19 : BitVec 128)
      (sv_3 : BitVec 128)
      (_hsv_3 : sv_3 = (simdSqdmulh8h (simdMul8h o26 v26) (dup8x16 0x0d01#16)))
      (vd25 : BitVec 128)
      (sv_4 : BitVec 128)
      (_hsv_4 : sv_4 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v0 v29) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v0 v26) (dup8x16 0x0d01#16)) 1)) o0))
      (sv_5 : BitVec 128)
      (_hsv_5 : sv_5 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v1 v29) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v1 v26) (dup8x16 0x0d01#16)) 1)) o1))
      (sv_6 : BitVec 128)
      (_hsv_6 : sv_6 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v5 v29) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v5 v26) (dup8x16 0x0d01#16)) 1)) o2))
      (sv_7 : BitVec 128)
      (_hsv_7 : sv_7 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v4 v29) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v4 v26) (dup8x16 0x0d01#16)) 1)) o3))
      (sv_8 : BitVec 128)
      (_hsv_8 : sv_8 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o20 v29) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o20 v26) (dup8x16 0x0d01#16)) 1)) o4))
      (sv_9 : BitVec 128)
      (_hsv_9 : sv_9 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o21 v29) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o21 v26) (dup8x16 0x0d01#16)) 1)) o5))
      (sv_10 : BitVec 128)
      (_hsv_10 : sv_10 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o22 v29) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o22 v26) (dup8x16 0x0d01#16)) 1)) o6))
      (sv_11 : BitVec 128)
      (_hsv_11 : sv_11 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o23 v29) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o23 v26) (dup8x16 0x0d01#16)) 1)) o7))
      (sv_12 : BitVec 128)
      (_hsv_12 : sv_12 = (simdSub8h o0 (simdSub8h (simdSshr8h (simdSqdmulh8h v0 v29) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v0 v26) (dup8x16 0x0d01#16)) 1))))
      (sv_13 : BitVec 128)
      (_hsv_13 : sv_13 = (simdSub8h o1 (simdSub8h (simdSshr8h (simdSqdmulh8h v1 v29) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v1 v26) (dup8x16 0x0d01#16)) 1))))
      (sv_14 : BitVec 128)
      (_hsv_14 : sv_14 = (simdSub8h o2 (simdSub8h (simdSshr8h (simdSqdmulh8h v5 v29) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v5 v26) (dup8x16 0x0d01#16)) 1))))
      (sv_15 : BitVec 128)
      (_hsv_15 : sv_15 = (simdSub8h o3 (simdSub8h (simdSshr8h (simdSqdmulh8h v4 v29) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v4 v26) (dup8x16 0x0d01#16)) 1))))
      (sv_16 : BitVec 128)
      (_hsv_16 : sv_16 = (simdSub8h o4 (simdSub8h (simdSshr8h (simdSqdmulh8h o20 v29) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o20 v26) (dup8x16 0x0d01#16)) 1))))
      (sv_17 : BitVec 128)
      (_hsv_17 : sv_17 = (simdSub8h o5 (simdSub8h (simdSshr8h (simdSqdmulh8h o21 v29) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o21 v26) (dup8x16 0x0d01#16)) 1))))
      (sv_18 : BitVec 128)
      (_hsv_18 : sv_18 = (simdSub8h o6 (simdSub8h (simdSshr8h (simdSqdmulh8h o22 v29) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o22 v26) (dup8x16 0x0d01#16)) 1))))
      (sv_19 : BitVec 128)
      (_hsv_19 : sv_19 = (simdSub8h o7 (simdSub8h (simdSshr8h (simdSqdmulh8h o23 v29) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o23 v26) (dup8x16 0x0d01#16)) 1)))),
      Reaches onExit (pl'.atomAddr decFwdGenLayersAtom.id + 0x1b0#64)
        (CodeAtomLoaded decFwdGenLayersAtom pl' ∗
         regsOwn (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 0#64 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
          uPtr x23 (uPtr + 0x10#64) x25 x26 x27 x28 x29 x30 sp pstate fpsr'
          (SimdRegs.mk vd0 (simdMul8h o29 v26) vd2 vd3 sv_0 sv_1 sv_2
          (simdSshr8h (simdSqdmulh8h o26 v29) 1) v8 v9 (dup8x16 0x0d01#16) (dup8x16 0xfe99#16)
          (dup8x16 0x3999#16) v13 v14 v15 (simdSqdmulh8h o29 v29) vd17
          (simdSshr8h (simdSqdmulh8h o27 v29) 1) vd19 sv_3 o28 (simdMul8h o28 v26) o8 o9 vd25
          v26 v27 v28 v29 v30 v31)) ∗
         polySlot8 uPtr .full sv_4 sv_5 sv_6 sv_7 sv_8 sv_9 sv_10 sv_11 ∗
         polySlot8 (uPtr + 0x80#64) .full o8 o9 o10 o11 o12 o13 o14 o15 ∗
         polySlot8 (uPtr + 0x100#64) .full sv_12 sv_13 sv_14 sv_15 sv_16 sv_17 sv_18 sv_19 ∗
         polySlot8 (uPtr + 0x180#64) .full o24 o25 o26 o27 o28 o29 o30 o31 ∗
         ptsTo (sp + 0x180#64) dC (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo (sp + 0x190#64) dC (leBytes128 0x03020302030203020100010001000100#128) ∗
         polySlot8 (sp + 0x8b0#64) dC (dup8x16 0x03c2#16) (dup8x16 0xc2b6#16) (dup8x16 0xf129#16) (dup8x16 0x0629#16) (dup8x16 0x6c6e#16) (dup8x16 0x026e#16) (dup8x16 0xae55#16) (dup8x16 0xbeca#16) ∗
         polySlot8 (sp + 0x930#64) dC (dup8x16 0x6e1f#16) (dup8x16 0x011f#16) (dup8x16 0xcf8e#16) (dup8x16 0x058e#16) (dup8x16 0x34d5#16) (dup8x16 0x05d5#16) (dup8x16 0x0313#16) (dup8x16 0xfa13#16) ∗
         ptsTo (sp + 0x9b0#64) dC (leBytes128 (dup8x16 0x3999#16)) ∗
         ptsTo (sp + 0x9c0#64) dC (leBytes128 (dup8x16 0xfe99#16)) ∗
         ptsTo (sp + 0x9d0#64) dC (leBytes128 (dup8x16 0x0d01#16)) ∗
         ptsTo (sp + 0x9e0#64) dC (leBytes128 (dup8x16 0x7b0a#16)) ∗
         ptsTo (sp + 0x9f0#64) dC (leBytes128 (dup8x16 0xfd0a#16)) ∗
         R) post) :
    Reaches onExit (pl'.atomAddr decFwdGenLayersAtom.id + 0x0#64)
      (CodeAtomLoaded decFwdGenLayersAtom pl' ∗
       regsOwn (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 0#64 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
          uPtr x23 (uPtr + 0x10#64) x25 x26 x27 x28 x29 x30 sp pstate fpsr
          (SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22
          v23 v24 v25 v26 v27 v28 v29 v30 v31)) ∗
       polySlot8 uPtr .full o0 o1 o2 o3 o4 o5 o6 o7 ∗
         polySlot8 (uPtr + 0x80#64) .full o8 o9 o10 o11 o12 o13 o14 o15 ∗
         polySlot8 (uPtr + 0x100#64) .full o16 o17 o18 o19 o20 o21 o22 o23 ∗
         polySlot8 (uPtr + 0x180#64) .full o24 o25 o26 o27 o28 o29 o30 o31 ∗
         ptsTo (sp + 0x180#64) dC (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo (sp + 0x190#64) dC (leBytes128 0x03020302030203020100010001000100#128) ∗
         polySlot8 (sp + 0x8b0#64) dC (dup8x16 0x03c2#16) (dup8x16 0xc2b6#16) (dup8x16 0xf129#16) (dup8x16 0x0629#16) (dup8x16 0x6c6e#16) (dup8x16 0x026e#16) (dup8x16 0xae55#16) (dup8x16 0xbeca#16) ∗
         polySlot8 (sp + 0x930#64) dC (dup8x16 0x6e1f#16) (dup8x16 0x011f#16) (dup8x16 0xcf8e#16) (dup8x16 0x058e#16) (dup8x16 0x34d5#16) (dup8x16 0x05d5#16) (dup8x16 0x0313#16) (dup8x16 0xfa13#16) ∗
         ptsTo (sp + 0x9b0#64) dC (leBytes128 (dup8x16 0x3999#16)) ∗
         ptsTo (sp + 0x9c0#64) dC (leBytes128 (dup8x16 0xfe99#16)) ∗
         ptsTo (sp + 0x9d0#64) dC (leBytes128 (dup8x16 0x0d01#16)) ∗
         ptsTo (sp + 0x9e0#64) dC (leBytes128 (dup8x16 0x7b0a#16)) ∗
         ptsTo (sp + 0x9f0#64) dC (leBytes128 (dup8x16 0xfd0a#16)) ∗
         R) post := by
  sym_ntt_seg decFwdGenLayersAtom decFwdGenLayersAtom_len decFwdGenLayersAtom_norel decFwdGenLayersAtom_align to 0x1b0
  exact hcont _ _ _ _ _ rfl _ rfl _ rfl _ _ _ rfl _ _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _
    rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl

set_option maxHeartbeats 300000 in
theorem dec_gen_seg1_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {dC : Dfrac}
    { x0 x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x25 x26 x27
     x28 x29 x30 sp uPtr : BitVec 64}
    {pstate : Arm64.PState} {fpsr : BitVec 32}
    { v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24
     v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    { o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24
     o25 o26 o27 o28 o29 o30 o31 : BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : ((sp &&& 0b1111#64) == 0#64) = true)
    (hcont : ∀
      (fpsr' : BitVec 32)
      (sv_20 : BitVec 128)
      (_hsv_20 : sv_20 = (simdSub8h o11 (simdSub8h v18 (simdSshr8h v5 1))))
      (sv_21 : BitVec 128)
      (_hsv_21 : sv_21 = (simdSub8h o10 (simdSub8h v7 (simdSshr8h v20 1))))
      (sv_22 : BitVec 128)
      (_hsv_22 : sv_22 = (simdSub8h o15 (simdSub8h (simdSshr8h (simdSqdmulh8h o31 v29) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o31 v26) v10) 1))))
      (vd5 : BitVec 128)
      (sv_23 : BitVec 128)
      (_hsv_23 : sv_23 = (simdSub8h o14 (simdSub8h (simdSshr8h (simdSqdmulh8h o30 v29) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o30 v26) v10) 1))))
      (sv_24 : BitVec 128)
      (_hsv_24 : sv_24 = (simdSub8h o13 (simdSub8h (simdSshr8h v16 1) (simdSshr8h (simdSqdmulh8h v1 v10) 1))))
      (vd16 : BitVec 128)
      (vd17 : BitVec 128)
      (sv_25 : BitVec 128)
      (_hsv_25 : sv_25 = (simdSub8h o12 (simdSub8h (simdSshr8h (simdSqdmulh8h v21 v29) 1) (simdSshr8h (simdSqdmulh8h v22 v10) 1))))
      (sv_26 : BitVec 128)
      (_hsv_26 : sv_26 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h (simdAdd8h (simdSub8h (simdSshr8h v16 1) (simdSshr8h (simdSqdmulh8h v1 v10) 1)) o13) v11) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h (simdAdd8h (simdSub8h (simdSshr8h v16 1) (simdSshr8h (simdSqdmulh8h v1 v10) 1)) o13) v12) v10) 1)) o5))
      (sv_27 : BitVec 128)
      (_hsv_27 : sv_27 = (simdSub8h (simdSshr8h (simdSqdmulh8h (simdAdd8h (simdSub8h (simdSshr8h v16 1) (simdSshr8h (simdSqdmulh8h v1 v10) 1)) o13) v11) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h (simdAdd8h (simdSub8h (simdSshr8h v16 1) (simdSshr8h (simdSqdmulh8h v1 v10) 1)) o13) v12) v10) 1)))
      (sv_28 : BitVec 128)
      (_hsv_28 : sv_28 = (simdSub8h (simdSshr8h (simdSqdmulh8h (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v21 v29) 1) (simdSshr8h (simdSqdmulh8h v22 v10) 1)) o12) v11) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v21 v29) 1) (simdSshr8h (simdSqdmulh8h v22 v10) 1)) o12) v12) v10) 1)))
      (sv_29 : BitVec 128)
      (_hsv_29 : sv_29 = (simdSqdmulh8h (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o31 v29) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o31 v26) v10) 1)) o15) v11))
      (vd23 : BitVec 128)
      (sv_30 : BitVec 128)
      (_hsv_30 : sv_30 = (simdSqdmulh8h (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o30 v29) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o30 v26) v10) 1)) o14) v11))
      (sv_31 : BitVec 128)
      (_hsv_31 : sv_31 = (simdSqdmulh8h (simdMul8h (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o31 v29) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o31 v26) v10) 1)) o15) v12) v10))
      (sv_32 : BitVec 128)
      (_hsv_32 : sv_32 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v21 v29) 1) (simdSshr8h (simdSqdmulh8h v22 v10) 1)) o12) v11) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v21 v29) 1) (simdSshr8h (simdSqdmulh8h v22 v10) 1)) o12) v12) v10) 1)) o4))
      (sv_33 : BitVec 128)
      (_hsv_33 : sv_33 = (simdSqdmulh8h (simdMul8h (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o30 v29) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o30 v26) v10) 1)) o14) v12) v10))
      (sv_34 : BitVec 128)
      (_hsv_34 : sv_34 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h (simdAdd8h v6 v23) v11) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h (simdAdd8h v6 v23) v12) v10) 1)) o0))
      (sv_35 : BitVec 128)
      (_hsv_35 : sv_35 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h (simdAdd8h v4 v24) v11) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h (simdAdd8h v4 v24) v12) v10) 1)) o1))
      (sv_36 : BitVec 128)
      (_hsv_36 : sv_36 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h (simdAdd8h (simdSub8h v7 (simdSshr8h v20 1)) o10) v11) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h (simdAdd8h (simdSub8h v7 (simdSshr8h v20 1)) o10) v12) v10) 1)) o2))
      (sv_37 : BitVec 128)
      (_hsv_37 : sv_37 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h (simdAdd8h (simdSub8h v18 (simdSshr8h v5 1)) o11) v11) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h (simdAdd8h (simdSub8h v18 (simdSshr8h v5 1)) o11) v12) v10) 1)) o3))
      (sv_38 : BitVec 128)
      (_hsv_38 : sv_38 = (simdSub8h o0 (simdSub8h (simdSshr8h (simdSqdmulh8h (simdAdd8h v6 v23) v11) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h (simdAdd8h v6 v23) v12) v10) 1))))
      (sv_39 : BitVec 128)
      (_hsv_39 : sv_39 = (simdSub8h o1 (simdSub8h (simdSshr8h (simdSqdmulh8h (simdAdd8h v4 v24) v11) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h (simdAdd8h v4 v24) v12) v10) 1))))
      (sv_40 : BitVec 128)
      (_hsv_40 : sv_40 = (simdSub8h o2 (simdSub8h (simdSshr8h (simdSqdmulh8h (simdAdd8h (simdSub8h v7 (simdSshr8h v20 1)) o10) v11) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h (simdAdd8h (simdSub8h v7 (simdSshr8h v20 1)) o10) v12) v10) 1))))
      (sv_41 : BitVec 128)
      (_hsv_41 : sv_41 = (simdSub8h o3 (simdSub8h (simdSshr8h (simdSqdmulh8h (simdAdd8h (simdSub8h v18 (simdSshr8h v5 1)) o11) v11) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h (simdAdd8h (simdSub8h v18 (simdSshr8h v5 1)) o11) v12) v10) 1)))),
      Reaches onExit (pl'.atomAddr decFwdGenLayersAtom.id + 0x360#64)
        (CodeAtomLoaded decFwdGenLayersAtom pl' ∗
         regsOwn (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 0#64 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
          uPtr x23 (uPtr + 0x10#64) x25 x26 x27 x28 x29 x30 sp pstate fpsr'
          (SimdRegs.mk sv_20 sv_21 (simdSub8h v24 v4) (simdSub8h v23 v6) sv_22 vd5 sv_23 sv_24 v8
          (dup8x16 0x058e#16) v10 (dup8x16 0xcf8e#16) v12 v13 v14 v15 vd16 vd17 sv_25 sv_26
          sv_27 sv_28 sv_29 vd23 sv_30 o5 sv_31 sv_32 o4 sv_33 (dup8x16 0x34d5#16)
          (dup8x16 0x05d5#16))) ∗
         polySlot8 uPtr .full sv_34 sv_35 sv_36 sv_37 o4 o5 o6 o7 ∗
         polySlot8 (uPtr + 0x80#64) .full sv_38 sv_39 sv_40 sv_41 o12 o13 o14 o15 ∗
         polySlot8 (uPtr + 0x100#64) .full o16 o17 o18 o19 o20 o21 o22 o23 ∗
         polySlot8 (uPtr + 0x180#64) .full o24 o25 o26 o27 o28 o29 o30 o31 ∗
         ptsTo (sp + 0x180#64) dC (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo (sp + 0x190#64) dC (leBytes128 0x03020302030203020100010001000100#128) ∗
         polySlot8 (sp + 0x8b0#64) dC (dup8x16 0x03c2#16) (dup8x16 0xc2b6#16) (dup8x16 0xf129#16) (dup8x16 0x0629#16) (dup8x16 0x6c6e#16) (dup8x16 0x026e#16) (dup8x16 0xae55#16) (dup8x16 0xbeca#16) ∗
         polySlot8 (sp + 0x930#64) dC (dup8x16 0x6e1f#16) (dup8x16 0x011f#16) (dup8x16 0xcf8e#16) (dup8x16 0x058e#16) (dup8x16 0x34d5#16) (dup8x16 0x05d5#16) (dup8x16 0x0313#16) (dup8x16 0xfa13#16) ∗
         ptsTo (sp + 0x9b0#64) dC (leBytes128 (dup8x16 0x3999#16)) ∗
         ptsTo (sp + 0x9c0#64) dC (leBytes128 (dup8x16 0xfe99#16)) ∗
         ptsTo (sp + 0x9d0#64) dC (leBytes128 (dup8x16 0x0d01#16)) ∗
         ptsTo (sp + 0x9e0#64) dC (leBytes128 (dup8x16 0x7b0a#16)) ∗
         ptsTo (sp + 0x9f0#64) dC (leBytes128 (dup8x16 0xfd0a#16)) ∗
         R) post) :
    Reaches onExit (pl'.atomAddr decFwdGenLayersAtom.id + 0x1b0#64)
      (CodeAtomLoaded decFwdGenLayersAtom pl' ∗
       regsOwn (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 0#64 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
          uPtr x23 (uPtr + 0x10#64) x25 x26 x27 x28 x29 x30 sp pstate fpsr
          (SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22
          v23 v24 v25 v26 v27 v28 v29 v30 v31)) ∗
       polySlot8 uPtr .full o0 o1 o2 o3 o4 o5 o6 o7 ∗
         polySlot8 (uPtr + 0x80#64) .full o8 o9 o10 o11 o12 o13 o14 o15 ∗
         polySlot8 (uPtr + 0x100#64) .full o16 o17 o18 o19 o20 o21 o22 o23 ∗
         polySlot8 (uPtr + 0x180#64) .full o24 o25 o26 o27 o28 o29 o30 o31 ∗
         ptsTo (sp + 0x180#64) dC (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo (sp + 0x190#64) dC (leBytes128 0x03020302030203020100010001000100#128) ∗
         polySlot8 (sp + 0x8b0#64) dC (dup8x16 0x03c2#16) (dup8x16 0xc2b6#16) (dup8x16 0xf129#16) (dup8x16 0x0629#16) (dup8x16 0x6c6e#16) (dup8x16 0x026e#16) (dup8x16 0xae55#16) (dup8x16 0xbeca#16) ∗
         polySlot8 (sp + 0x930#64) dC (dup8x16 0x6e1f#16) (dup8x16 0x011f#16) (dup8x16 0xcf8e#16) (dup8x16 0x058e#16) (dup8x16 0x34d5#16) (dup8x16 0x05d5#16) (dup8x16 0x0313#16) (dup8x16 0xfa13#16) ∗
         ptsTo (sp + 0x9b0#64) dC (leBytes128 (dup8x16 0x3999#16)) ∗
         ptsTo (sp + 0x9c0#64) dC (leBytes128 (dup8x16 0xfe99#16)) ∗
         ptsTo (sp + 0x9d0#64) dC (leBytes128 (dup8x16 0x0d01#16)) ∗
         ptsTo (sp + 0x9e0#64) dC (leBytes128 (dup8x16 0x7b0a#16)) ∗
         ptsTo (sp + 0x9f0#64) dC (leBytes128 (dup8x16 0xfd0a#16)) ∗
         R) post := by
  sym_ntt_seg decFwdGenLayersAtom decFwdGenLayersAtom_len decFwdGenLayersAtom_norel decFwdGenLayersAtom_align to 0x360
  exact hcont _ _ rfl _ rfl _ rfl _ _ rfl _ rfl _ _ _ rfl _ rfl _ rfl _ rfl _ rfl _ _ rfl _ rfl
    _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl

set_option maxHeartbeats 300000 in
theorem dec_gen_seg2_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {dC : Dfrac}
    { x0 x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x25 x26 x27
     x28 x29 x30 sp uPtr : BitVec 64}
    {pstate : Arm64.PState} {fpsr : BitVec 32}
    { v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24
     v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    { o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24
     o25 o26 o27 o28 o29 o30 o31 : BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : ((sp &&& 0b1111#64) == 0#64) = true)
    (hcont : ∀
      (fpsr' : BitVec 32)
      (sv_42 : BitVec 128)
      (_hsv_42 : sv_42 = (simdSub8h o17 (simdSub8h (simdSshr8h (simdSqdmulh8h v2 (dup8x16 0xfa13#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v2 (dup8x16 0x0313#16)) v10) 1))))
      (sv_43 : BitVec 128)
      (_hsv_43 : sv_43 = (simdSub8h o19 (simdSub8h (simdSshr8h (simdSqdmulh8h v0 (dup8x16 0xfa13#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v0 (dup8x16 0x0313#16)) v10) 1))))
      (sv_44 : BitVec 128)
      (_hsv_44 : sv_44 = (simdSub8h o18 (simdSub8h (simdSshr8h (simdSqdmulh8h v1 (dup8x16 0xfa13#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v1 (dup8x16 0x0313#16)) v10) 1))))
      (sv_45 : BitVec 128)
      (_hsv_45 : sv_45 = (simdSub8h o16 (simdSub8h (simdSshr8h (simdSqdmulh8h v3 (dup8x16 0xfa13#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v3 (dup8x16 0x0313#16)) v10) 1))))
      (sv_46 : BitVec 128)
      (_hsv_46 : sv_46 = (simdSub8h o22 (simdSub8h (simdSshr8h (simdSqdmulh8h v6 (dup8x16 0xfa13#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v6 (dup8x16 0x0313#16)) v10) 1))))
      (sv_47 : BitVec 128)
      (_hsv_47 : sv_47 = (simdSub8h o20 (simdSub8h (simdSshr8h (simdSqdmulh8h v18 (dup8x16 0xfa13#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v18 (dup8x16 0x0313#16)) v10) 1))))
      (sv_48 : BitVec 128)
      (_hsv_48 : sv_48 = (simdSub8h o23 (simdSub8h (simdSshr8h (simdSqdmulh8h v4 (dup8x16 0xfa13#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v4 (dup8x16 0x0313#16)) v10) 1))))
      (vd7 : BitVec 128)
      (vd16 : BitVec 128)
      (sv_49 : BitVec 128)
      (_hsv_49 : sv_49 = (simdSub8h o21 (simdSub8h (simdSshr8h (simdSqdmulh8h v7 (dup8x16 0xfa13#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v7 (dup8x16 0x0313#16)) v10) 1))))
      (vd18 : BitVec 128)
      (vd19 : BitVec 128)
      (vd21 : BitVec 128)
      (sv_50 : BitVec 128)
      (_hsv_50 : sv_50 = (simdSub8h (simdSshr8h (simdSqdmulh8h v27 v31) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v27 v30) v10) 1)))
      (sv_51 : BitVec 128)
      (_hsv_51 : sv_51 = (simdSqdmulh8h (simdMul8h (simdAdd8h (simdSub8h (simdSshr8h v24 1) (simdSshr8h v29 1)) o6) v30) v10))
      (sv_52 : BitVec 128)
      (_hsv_52 : sv_52 = (simdSqdmulh8h (simdAdd8h (simdSub8h (simdSshr8h v24 1) (simdSshr8h v29 1)) o6) v31))
      (sv_53 : BitVec 128)
      (_hsv_53 : sv_53 = (simdSshr8h (simdSqdmulh8h (simdMul8h v19 v30) v10) 1))
      (vd26 : BitVec 128)
      (sv_54 : BitVec 128)
      (_hsv_54 : sv_54 = (simdAdd8h (simdSub8h (simdSshr8h v22 1) (simdSshr8h v26 1)) o7))
      (vd28 : BitVec 128)
      (vd29 : BitVec 128)
      (sv_55 : BitVec 128)
      (_hsv_55 : sv_55 = (simdMul8h (simdAdd8h (simdSub8h (simdSshr8h v22 1) (simdSshr8h v26 1)) o7) v30))
      (od4 : BitVec 128)
      (od5 : BitVec 128)
      (od6 : BitVec 128)
      (od7 : BitVec 128)
      (sv_56 : BitVec 128)
      (_hsv_56 : sv_56 = (simdSub8h o6 (simdSub8h (simdSshr8h v24 1) (simdSshr8h v29 1))))
      (sv_57 : BitVec 128)
      (_hsv_57 : sv_57 = (simdSub8h o7 (simdSub8h (simdSshr8h v22 1) (simdSshr8h v26 1))))
      (sv_58 : BitVec 128)
      (_hsv_58 : sv_58 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v3 (dup8x16 0xfa13#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v3 (dup8x16 0x0313#16)) v10) 1)) o16))
      (sv_59 : BitVec 128)
      (_hsv_59 : sv_59 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v2 (dup8x16 0xfa13#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v2 (dup8x16 0x0313#16)) v10) 1)) o17))
      (sv_60 : BitVec 128)
      (_hsv_60 : sv_60 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v1 (dup8x16 0xfa13#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v1 (dup8x16 0x0313#16)) v10) 1)) o18))
      (sv_61 : BitVec 128)
      (_hsv_61 : sv_61 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v0 (dup8x16 0xfa13#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v0 (dup8x16 0x0313#16)) v10) 1)) o19))
      (sv_62 : BitVec 128)
      (_hsv_62 : sv_62 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v18 (dup8x16 0xfa13#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v18 (dup8x16 0x0313#16)) v10) 1)) o20))
      (sv_63 : BitVec 128)
      (_hsv_63 : sv_63 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v7 (dup8x16 0xfa13#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v7 (dup8x16 0x0313#16)) v10) 1)) o21))
      (sv_64 : BitVec 128)
      (_hsv_64 : sv_64 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v6 (dup8x16 0xfa13#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v6 (dup8x16 0x0313#16)) v10) 1)) o22))
      (sv_65 : BitVec 128)
      (_hsv_65 : sv_65 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v4 (dup8x16 0xfa13#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v4 (dup8x16 0x0313#16)) v10) 1)) o23)),
      Reaches onExit (pl'.atomAddr decFwdGenLayersAtom.id + 0x510#64)
        (CodeAtomLoaded decFwdGenLayersAtom pl' ∗
         regsOwn (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 0#64 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
          uPtr x23 (uPtr + 0x10#64) x25 x26 x27 x28 x29 x30 sp pstate fpsr'
          (SimdRegs.mk sv_42 sv_43 sv_44 sv_45 sv_46 sv_47 sv_48 vd7 v8 v9 v10 v11 v12 v13 v14 v15 vd16
          sv_49 vd18 vd19 (simdSshr8h (simdSqdmulh8h v19 v31) 1) vd21 sv_50 sv_51 sv_52 sv_53
          vd26 sv_54 vd28 vd29 sv_55 v31)) ∗
         polySlot8 uPtr .full o0 o1 o2 o3 od4 od5 od6 od7 ∗
         polySlot8 (uPtr + 0x80#64) .full o8 o9 o10 o11 (simdSub8h v28 v21) (simdSub8h v25 v20) sv_56 sv_57 ∗
         polySlot8 (uPtr + 0x100#64) .full sv_58 sv_59 sv_60 sv_61 sv_62 sv_63 sv_64 sv_65 ∗
         polySlot8 (uPtr + 0x180#64) .full o24 o25 o26 o27 o28 o29 o30 o31 ∗
         ptsTo (sp + 0x180#64) dC (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo (sp + 0x190#64) dC (leBytes128 0x03020302030203020100010001000100#128) ∗
         polySlot8 (sp + 0x8b0#64) dC (dup8x16 0x03c2#16) (dup8x16 0xc2b6#16) (dup8x16 0xf129#16) (dup8x16 0x0629#16) (dup8x16 0x6c6e#16) (dup8x16 0x026e#16) (dup8x16 0xae55#16) (dup8x16 0xbeca#16) ∗
         polySlot8 (sp + 0x930#64) dC (dup8x16 0x6e1f#16) (dup8x16 0x011f#16) (dup8x16 0xcf8e#16) (dup8x16 0x058e#16) (dup8x16 0x34d5#16) (dup8x16 0x05d5#16) (dup8x16 0x0313#16) (dup8x16 0xfa13#16) ∗
         ptsTo (sp + 0x9b0#64) dC (leBytes128 (dup8x16 0x3999#16)) ∗
         ptsTo (sp + 0x9c0#64) dC (leBytes128 (dup8x16 0xfe99#16)) ∗
         ptsTo (sp + 0x9d0#64) dC (leBytes128 (dup8x16 0x0d01#16)) ∗
         ptsTo (sp + 0x9e0#64) dC (leBytes128 (dup8x16 0x7b0a#16)) ∗
         ptsTo (sp + 0x9f0#64) dC (leBytes128 (dup8x16 0xfd0a#16)) ∗
         R) post) :
    Reaches onExit (pl'.atomAddr decFwdGenLayersAtom.id + 0x360#64)
      (CodeAtomLoaded decFwdGenLayersAtom pl' ∗
       regsOwn (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 0#64 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
          uPtr x23 (uPtr + 0x10#64) x25 x26 x27 x28 x29 x30 sp pstate fpsr
          (SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22
          v23 v24 v25 v26 v27 v28 v29 v30 v31)) ∗
       polySlot8 uPtr .full o0 o1 o2 o3 o4 o5 o6 o7 ∗
         polySlot8 (uPtr + 0x80#64) .full o8 o9 o10 o11 o12 o13 o14 o15 ∗
         polySlot8 (uPtr + 0x100#64) .full o16 o17 o18 o19 o20 o21 o22 o23 ∗
         polySlot8 (uPtr + 0x180#64) .full o24 o25 o26 o27 o28 o29 o30 o31 ∗
         ptsTo (sp + 0x180#64) dC (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo (sp + 0x190#64) dC (leBytes128 0x03020302030203020100010001000100#128) ∗
         polySlot8 (sp + 0x8b0#64) dC (dup8x16 0x03c2#16) (dup8x16 0xc2b6#16) (dup8x16 0xf129#16) (dup8x16 0x0629#16) (dup8x16 0x6c6e#16) (dup8x16 0x026e#16) (dup8x16 0xae55#16) (dup8x16 0xbeca#16) ∗
         polySlot8 (sp + 0x930#64) dC (dup8x16 0x6e1f#16) (dup8x16 0x011f#16) (dup8x16 0xcf8e#16) (dup8x16 0x058e#16) (dup8x16 0x34d5#16) (dup8x16 0x05d5#16) (dup8x16 0x0313#16) (dup8x16 0xfa13#16) ∗
         ptsTo (sp + 0x9b0#64) dC (leBytes128 (dup8x16 0x3999#16)) ∗
         ptsTo (sp + 0x9c0#64) dC (leBytes128 (dup8x16 0xfe99#16)) ∗
         ptsTo (sp + 0x9d0#64) dC (leBytes128 (dup8x16 0x0d01#16)) ∗
         ptsTo (sp + 0x9e0#64) dC (leBytes128 (dup8x16 0x7b0a#16)) ∗
         ptsTo (sp + 0x9f0#64) dC (leBytes128 (dup8x16 0xfd0a#16)) ∗
         R) post := by
  sym_ntt_seg decFwdGenLayersAtom decFwdGenLayersAtom_len decFwdGenLayersAtom_norel decFwdGenLayersAtom_align to 0x510
  exact hcont _ _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ _ _ rfl _ _ _ _ rfl _ rfl _ rfl _
    rfl _ _ rfl _ _ _ rfl _ _ _ _ _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl

set_option maxHeartbeats 300000 in
theorem dec_gen_seg3_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {dC : Dfrac}
    { x0 x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x25 x26 x27
     x28 x29 x30 sp uPtr : BitVec 64}
    {pstate : Arm64.PState} {fpsr : BitVec 32}
    { v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24
     v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    { o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24
     o25 o26 o27 o28 o29 o30 o31 : BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : ((sp &&& 0b1111#64) == 0#64) = true)
    (hcont : ∀
      (fpsr' : BitVec 32)
      (sv_66 : BitVec 128)
      (_hsv_66 : sv_66 = (simdSshr8h (simdSqdmulh8h v5 (dup8x16 0x00ca#16)) 1))
      (sv_67 : BitVec 128)
      (_hsv_67 : sv_67 = (simdSub8h (simdSshr8h (simdSqdmulh8h o23 (dup8x16 0x011f#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o23 (dup8x16 0x6e1f#16)) v10) 1)))
      (vd9 : BitVec 128)
      (vd16 : BitVec 128)
      (sv_68 : BitVec 128)
      (_hsv_68 : sv_68 = (simdSqdmulh8h (simdMul8h v5 (dup8x16 0xbeca#16)) v10))
      (vd21 : BitVec 128)
      (sv_69 : BitVec 128)
      (_hsv_69 : sv_69 = (simdSub8h (simdSshr8h (simdSqdmulh8h o22 (dup8x16 0x011f#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o22 (dup8x16 0x6e1f#16)) v10) 1)))
      (vd24 : BitVec 128)
      (sv_70 : BitVec 128)
      (_hsv_70 : sv_70 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v27 v31) 1) (simdSshr8h (simdSqdmulh8h v30 v10) 1)) o3))
      (sv_71 : BitVec 128)
      (_hsv_71 : sv_71 = (simdAdd8h (simdSub8h (simdSshr8h v24 1) (simdSshr8h v23 1)) o2))
      (vd27 : BitVec 128)
      (vd28 : BitVec 128)
      (od2 : BitVec 128)
      (od3 : BitVec 128)
      (sv_72 : BitVec 128)
      (_hsv_72 : sv_72 = (simdSub8h o2 (simdSub8h (simdSshr8h v24 1) (simdSshr8h v23 1))))
      (sv_73 : BitVec 128)
      (_hsv_73 : sv_73 = (simdSub8h o3 (simdSub8h (simdSshr8h (simdSqdmulh8h v27 v31) 1) (simdSshr8h (simdSqdmulh8h v30 v10) 1))))
      (sv_74 : BitVec 128)
      (_hsv_74 : sv_74 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o12 v9) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o12 v11) v10) 1)) o8))
      (sv_75 : BitVec 128)
      (_hsv_75 : sv_75 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o13 v9) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o13 v11) v10) 1)) o9))
      (sv_76 : BitVec 128)
      (_hsv_76 : sv_76 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o14 v9) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o14 v11) v10) 1)) o10))
      (sv_77 : BitVec 128)
      (_hsv_77 : sv_77 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o15 v9) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o15 v11) v10) 1)) o11))
      (sv_78 : BitVec 128)
      (_hsv_78 : sv_78 = (simdSub8h o8 (simdSub8h (simdSshr8h (simdSqdmulh8h o12 v9) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o12 v11) v10) 1))))
      (sv_79 : BitVec 128)
      (_hsv_79 : sv_79 = (simdSub8h o9 (simdSub8h (simdSshr8h (simdSqdmulh8h o13 v9) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o13 v11) v10) 1))))
      (sv_80 : BitVec 128)
      (_hsv_80 : sv_80 = (simdSub8h o10 (simdSub8h (simdSshr8h (simdSqdmulh8h o14 v9) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o14 v11) v10) 1))))
      (sv_81 : BitVec 128)
      (_hsv_81 : sv_81 = (simdSub8h o11 (simdSub8h (simdSshr8h (simdSqdmulh8h o15 v9) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o15 v11) v10) 1))))
      (sv_82 : BitVec 128)
      (_hsv_82 : sv_82 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o20 (dup8x16 0x011f#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o20 (dup8x16 0x6e1f#16)) v10) 1)) o16))
      (sv_83 : BitVec 128)
      (_hsv_83 : sv_83 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o21 (dup8x16 0x011f#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o21 (dup8x16 0x6e1f#16)) v10) 1)) o17))
      (sv_84 : BitVec 128)
      (_hsv_84 : sv_84 = (simdSub8h o16 (simdSub8h (simdSshr8h (simdSqdmulh8h o20 (dup8x16 0x011f#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o20 (dup8x16 0x6e1f#16)) v10) 1))))
      (sv_85 : BitVec 128)
      (_hsv_85 : sv_85 = (simdSub8h o17 (simdSub8h (simdSshr8h (simdSqdmulh8h o21 (dup8x16 0x011f#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o21 (dup8x16 0x6e1f#16)) v10) 1)))),
      Reaches onExit (pl'.atomAddr decFwdGenLayersAtom.id + 0x6c0#64)
        (CodeAtomLoaded decFwdGenLayersAtom pl' ∗
         regsOwn (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 0#64 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
          uPtr x23 (uPtr + 0x10#64) x25 x26 x27 x28 x29 x30 sp pstate fpsr'
          (SimdRegs.mk v0 v1 v2 v3 v4 sv_66 v6 sv_67 v8 vd9 v10 v11 v12 v13 v14 v15 vd16 v17 o19
          (simdMul8h v17 (dup8x16 0xbeca#16)) sv_68 vd21 sv_69 o18 vd24 sv_70 sv_71 vd27 vd28
          (dup8x16 0x00ca#16) (dup8x16 0xbeca#16) (dup8x16 0xae55#16))) ∗
         polySlot8 uPtr .full (simdAdd8h v22 o0) (simdAdd8h (simdSub8h v20 v25) o1) od2 od3 (simdSub8h o0 v22) (simdSub8h o1 (simdSub8h v20 v25)) sv_72 sv_73 ∗
         polySlot8 (uPtr + 0x80#64) .full sv_74 sv_75 sv_76 sv_77 sv_78 sv_79 sv_80 sv_81 ∗
         polySlot8 (uPtr + 0x100#64) .full sv_82 sv_83 o18 o19 sv_84 sv_85 o22 o23 ∗
         polySlot8 (uPtr + 0x180#64) .full o24 o25 o26 o27 o28 o29 o30 o31 ∗
         ptsTo (sp + 0x180#64) dC (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo (sp + 0x190#64) dC (leBytes128 0x03020302030203020100010001000100#128) ∗
         polySlot8 (sp + 0x8b0#64) dC (dup8x16 0x03c2#16) (dup8x16 0xc2b6#16) (dup8x16 0xf129#16) (dup8x16 0x0629#16) (dup8x16 0x6c6e#16) (dup8x16 0x026e#16) (dup8x16 0xae55#16) (dup8x16 0xbeca#16) ∗
         polySlot8 (sp + 0x930#64) dC (dup8x16 0x6e1f#16) (dup8x16 0x011f#16) (dup8x16 0xcf8e#16) (dup8x16 0x058e#16) (dup8x16 0x34d5#16) (dup8x16 0x05d5#16) (dup8x16 0x0313#16) (dup8x16 0xfa13#16) ∗
         ptsTo (sp + 0x9b0#64) dC (leBytes128 (dup8x16 0x3999#16)) ∗
         ptsTo (sp + 0x9c0#64) dC (leBytes128 (dup8x16 0xfe99#16)) ∗
         ptsTo (sp + 0x9d0#64) dC (leBytes128 (dup8x16 0x0d01#16)) ∗
         ptsTo (sp + 0x9e0#64) dC (leBytes128 (dup8x16 0x7b0a#16)) ∗
         ptsTo (sp + 0x9f0#64) dC (leBytes128 (dup8x16 0xfd0a#16)) ∗
         R) post) :
    Reaches onExit (pl'.atomAddr decFwdGenLayersAtom.id + 0x510#64)
      (CodeAtomLoaded decFwdGenLayersAtom pl' ∗
       regsOwn (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 0#64 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
          uPtr x23 (uPtr + 0x10#64) x25 x26 x27 x28 x29 x30 sp pstate fpsr
          (SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22
          v23 v24 v25 v26 v27 v28 v29 v30 v31)) ∗
       polySlot8 uPtr .full o0 o1 o2 o3 o4 o5 o6 o7 ∗
         polySlot8 (uPtr + 0x80#64) .full o8 o9 o10 o11 o12 o13 o14 o15 ∗
         polySlot8 (uPtr + 0x100#64) .full o16 o17 o18 o19 o20 o21 o22 o23 ∗
         polySlot8 (uPtr + 0x180#64) .full o24 o25 o26 o27 o28 o29 o30 o31 ∗
         ptsTo (sp + 0x180#64) dC (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo (sp + 0x190#64) dC (leBytes128 0x03020302030203020100010001000100#128) ∗
         polySlot8 (sp + 0x8b0#64) dC (dup8x16 0x03c2#16) (dup8x16 0xc2b6#16) (dup8x16 0xf129#16) (dup8x16 0x0629#16) (dup8x16 0x6c6e#16) (dup8x16 0x026e#16) (dup8x16 0xae55#16) (dup8x16 0xbeca#16) ∗
         polySlot8 (sp + 0x930#64) dC (dup8x16 0x6e1f#16) (dup8x16 0x011f#16) (dup8x16 0xcf8e#16) (dup8x16 0x058e#16) (dup8x16 0x34d5#16) (dup8x16 0x05d5#16) (dup8x16 0x0313#16) (dup8x16 0xfa13#16) ∗
         ptsTo (sp + 0x9b0#64) dC (leBytes128 (dup8x16 0x3999#16)) ∗
         ptsTo (sp + 0x9c0#64) dC (leBytes128 (dup8x16 0xfe99#16)) ∗
         ptsTo (sp + 0x9d0#64) dC (leBytes128 (dup8x16 0x0d01#16)) ∗
         ptsTo (sp + 0x9e0#64) dC (leBytes128 (dup8x16 0x7b0a#16)) ∗
         ptsTo (sp + 0x9f0#64) dC (leBytes128 (dup8x16 0xfd0a#16)) ∗
         R) post := by
  sym_ntt_seg decFwdGenLayersAtom decFwdGenLayersAtom_len decFwdGenLayersAtom_norel decFwdGenLayersAtom_align to 0x6c0
  exact hcont _ _ rfl _ rfl _ _ _ rfl _ _ rfl _ _ rfl _ rfl _ _ _ _ _ rfl _ rfl _ rfl _ rfl _
    rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl

set_option maxHeartbeats 300000 in
theorem dec_gen_seg4_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {dC : Dfrac}
    { x0 x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x25 x26 x27
     x28 x29 x30 sp uPtr : BitVec 64}
    {pstate : Arm64.PState} {fpsr : BitVec 32}
    { v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24
     v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    { o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24
     o25 o26 o27 o28 o29 o30 o31 : BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : ((sp &&& 0b1111#64) == 0#64) = true)
    (hcont : ∀
      (fpsr' : BitVec 32)
      (sv_86 : BitVec 128)
      (_hsv_86 : sv_86 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v4 v29) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v4 v30) v10) 1)) v2))
      (sv_87 : BitVec 128)
      (_hsv_87 : sv_87 = (simdAdd8h (simdSub8h v5 (simdSshr8h v20 1)) v3))
      (sv_88 : BitVec 128)
      (_hsv_88 : sv_88 = (simdSub8h v3 (simdSub8h v5 (simdSshr8h v20 1))))
      (sv_89 : BitVec 128)
      (_hsv_89 : sv_89 = (simdSub8h (simdSshr8h (simdSqdmulh8h v17 v29) 1) (simdSshr8h (simdSqdmulh8h v19 v10) 1)))
      (sv_90 : BitVec 128)
      (_hsv_90 : sv_90 = (simdSub8h v2 (simdSub8h (simdSshr8h (simdSqdmulh8h v4 v29) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v4 v30) v10) 1))))
      (sv_91 : BitVec 128)
      (_hsv_91 : sv_91 = (simdSub8h (simdSshr8h (simdSqdmulh8h v6 v29) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v6 v30) v10) 1)))
      (vd16 : BitVec 128)
      (sv_92 : BitVec 128)
      (_hsv_92 : sv_92 = (simdMul8h (simdAdd8h v7 v18) (dup8x16 (BitVec.truncate 16 x9))))
      (vd19 : BitVec 128)
      (sv_93 : BitVec 128)
      (_hsv_93 : sv_93 = (simdSshr8h (simdSqdmulh8h o14 (dup8x16 0x00b6#16)) 1))
      (vd21 : BitVec 128)
      (vd22 : BitVec 128)
      (sv_94 : BitVec 128)
      (_hsv_94 : sv_94 = (simdMul8h (simdAdd8h v22 v23) (dup8x16 (BitVec.truncate 16 x9))))
      (vd24 : BitVec 128)
      (sv_95 : BitVec 128)
      (_hsv_95 : sv_95 = (simdSqdmulh8h (simdMul8h o14 (dup8x16 0xc2b6#16)) v10))
      (sv_96 : BitVec 128)
      (_hsv_96 : sv_96 = (simdSqdmulh8h (simdMul8h o15 (dup8x16 0xc2b6#16)) v10))
      (vd27 : BitVec 128)
      (vd30 : BitVec 128)
      (sv_97 : BitVec 128)
      (_hsv_97 : sv_97 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v26 (dup8x16 0xff55#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v26 v31) v10) 1)) o0))
      (sv_98 : BitVec 128)
      (_hsv_98 : sv_98 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v25 (dup8x16 0xff55#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v25 v31) v10) 1)) o1))
      (sv_99 : BitVec 128)
      (_hsv_99 : sv_99 = (simdSub8h o0 (simdSub8h (simdSshr8h (simdSqdmulh8h v26 (dup8x16 0xff55#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v26 v31) v10) 1))))
      (sv_100 : BitVec 128)
      (_hsv_100 : sv_100 = (simdSub8h o1 (simdSub8h (simdSshr8h (simdSqdmulh8h v25 (dup8x16 0xff55#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v25 v31) v10) 1))))
      (sv_101 : BitVec 128)
      (_hsv_101 : sv_101 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o6 (dup8x16 0x026e#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o6 (dup8x16 0x6c6e#16)) v10) 1)) o4))
      (sv_102 : BitVec 128)
      (_hsv_102 : sv_102 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o7 (dup8x16 0x026e#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o7 (dup8x16 0x6c6e#16)) v10) 1)) o5))
      (sv_103 : BitVec 128)
      (_hsv_103 : sv_103 = (simdSub8h o4 (simdSub8h (simdSshr8h (simdSqdmulh8h o6 (dup8x16 0x026e#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o6 (dup8x16 0x6c6e#16)) v10) 1))))
      (sv_104 : BitVec 128)
      (_hsv_104 : sv_104 = (simdSub8h o5 (simdSub8h (simdSshr8h (simdSqdmulh8h o7 (dup8x16 0x026e#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o7 (dup8x16 0x6c6e#16)) v10) 1))))
      (sv_105 : BitVec 128)
      (_hsv_105 : sv_105 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o10 (dup8x16 0x0629#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o10 (dup8x16 0xf129#16)) v10) 1)) o8))
      (sv_106 : BitVec 128)
      (_hsv_106 : sv_106 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o11 (dup8x16 0x0629#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o11 (dup8x16 0xf129#16)) v10) 1)) o9))
      (sv_107 : BitVec 128)
      (_hsv_107 : sv_107 = (simdSub8h o8 (simdSub8h (simdSshr8h (simdSqdmulh8h o10 (dup8x16 0x0629#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o10 (dup8x16 0xf129#16)) v10) 1))))
      (sv_108 : BitVec 128)
      (_hsv_108 : sv_108 = (simdSub8h o9 (simdSub8h (simdSshr8h (simdSqdmulh8h o11 (dup8x16 0x0629#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o11 (dup8x16 0xf129#16)) v10) 1))))
      (od18 : BitVec 128)
      (od19 : BitVec 128),
      Reaches onExit (pl'.atomAddr decFwdGenLayersAtom.id + 0x870#64)
        (CodeAtomLoaded decFwdGenLayersAtom pl' ∗
         regsOwn (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 0#64 0x54e#64 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
          x20 x21 uPtr x23 (uPtr + 0x10#64) x25 x26 x27 x28 x29 x30 sp pstate fpsr'
          (SimdRegs.mk v0 v1 sv_86 sv_87 sv_88 sv_89 sv_90 sv_91 v8 v9 v10 v11 v12 v13 v14 v15 vd16 sv_92
          (simdSqdmulh8h o15 (dup8x16 0x00b6#16)) vd19 sv_93 vd21 vd22 sv_94 vd24 sv_95 sv_96
          vd27 (simdAdd8h v7 v18) (simdAdd8h v22 v23) vd30 v31)) ∗
         polySlot8 uPtr .full sv_97 sv_98 sv_99 sv_100 sv_101 sv_102 sv_103 sv_104 ∗
         polySlot8 (uPtr + 0x80#64) .full sv_105 sv_106 sv_107 sv_108 o12 o13 o14 o15 ∗
         polySlot8 (uPtr + 0x100#64) .full o16 o17 od18 od19 o20 o21 (simdSub8h v23 v22) (simdSub8h v18 v7) ∗
         polySlot8 (uPtr + 0x180#64) .full o24 o25 o26 o27 o28 o29 o30 o31 ∗
         ptsTo (sp + 0x180#64) dC (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo (sp + 0x190#64) dC (leBytes128 0x03020302030203020100010001000100#128) ∗
         polySlot8 (sp + 0x8b0#64) dC (dup8x16 0x03c2#16) (dup8x16 0xc2b6#16) (dup8x16 0xf129#16) (dup8x16 0x0629#16) (dup8x16 0x6c6e#16) (dup8x16 0x026e#16) (dup8x16 0xae55#16) (dup8x16 0xbeca#16) ∗
         polySlot8 (sp + 0x930#64) dC (dup8x16 0x6e1f#16) (dup8x16 0x011f#16) (dup8x16 0xcf8e#16) (dup8x16 0x058e#16) (dup8x16 0x34d5#16) (dup8x16 0x05d5#16) (dup8x16 0x0313#16) (dup8x16 0xfa13#16) ∗
         ptsTo (sp + 0x9b0#64) dC (leBytes128 (dup8x16 0x3999#16)) ∗
         ptsTo (sp + 0x9c0#64) dC (leBytes128 (dup8x16 0xfe99#16)) ∗
         ptsTo (sp + 0x9d0#64) dC (leBytes128 (dup8x16 0x0d01#16)) ∗
         ptsTo (sp + 0x9e0#64) dC (leBytes128 (dup8x16 0x7b0a#16)) ∗
         ptsTo (sp + 0x9f0#64) dC (leBytes128 (dup8x16 0xfd0a#16)) ∗
         R) post) :
    Reaches onExit (pl'.atomAddr decFwdGenLayersAtom.id + 0x6c0#64)
      (CodeAtomLoaded decFwdGenLayersAtom pl' ∗
       regsOwn (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 0#64 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
          uPtr x23 (uPtr + 0x10#64) x25 x26 x27 x28 x29 x30 sp pstate fpsr
          (SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22
          v23 v24 v25 v26 v27 v28 v29 v30 v31)) ∗
       polySlot8 uPtr .full o0 o1 o2 o3 o4 o5 o6 o7 ∗
         polySlot8 (uPtr + 0x80#64) .full o8 o9 o10 o11 o12 o13 o14 o15 ∗
         polySlot8 (uPtr + 0x100#64) .full o16 o17 o18 o19 o20 o21 o22 o23 ∗
         polySlot8 (uPtr + 0x180#64) .full o24 o25 o26 o27 o28 o29 o30 o31 ∗
         ptsTo (sp + 0x180#64) dC (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo (sp + 0x190#64) dC (leBytes128 0x03020302030203020100010001000100#128) ∗
         polySlot8 (sp + 0x8b0#64) dC (dup8x16 0x03c2#16) (dup8x16 0xc2b6#16) (dup8x16 0xf129#16) (dup8x16 0x0629#16) (dup8x16 0x6c6e#16) (dup8x16 0x026e#16) (dup8x16 0xae55#16) (dup8x16 0xbeca#16) ∗
         polySlot8 (sp + 0x930#64) dC (dup8x16 0x6e1f#16) (dup8x16 0x011f#16) (dup8x16 0xcf8e#16) (dup8x16 0x058e#16) (dup8x16 0x34d5#16) (dup8x16 0x05d5#16) (dup8x16 0x0313#16) (dup8x16 0xfa13#16) ∗
         ptsTo (sp + 0x9b0#64) dC (leBytes128 (dup8x16 0x3999#16)) ∗
         ptsTo (sp + 0x9c0#64) dC (leBytes128 (dup8x16 0xfe99#16)) ∗
         ptsTo (sp + 0x9d0#64) dC (leBytes128 (dup8x16 0x0d01#16)) ∗
         ptsTo (sp + 0x9e0#64) dC (leBytes128 (dup8x16 0x7b0a#16)) ∗
         ptsTo (sp + 0x9f0#64) dC (leBytes128 (dup8x16 0xfd0a#16)) ∗
         R) post := by
  sym_ntt_seg decFwdGenLayersAtom decFwdGenLayersAtom_len decFwdGenLayersAtom_norel decFwdGenLayersAtom_align to 0x870
  exact hcont _ _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ _ rfl _ _ rfl _ _ _ rfl _ _ rfl _ rfl _ _
    _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ _

set_option maxHeartbeats 300000 in
theorem dec_gen_seg5_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {dC : Dfrac}
    { x0 x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x25 x26 x27
     x28 x29 x30 sp uPtr : BitVec 64}
    {pstate : Arm64.PState} {fpsr : BitVec 32}
    { v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24
     v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    { o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24
     o25 o26 o27 o28 o29 o30 o31 : BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : ((sp &&& 0b1111#64) == 0#64) = true)
    (hcont : ∀
      (fpsr' : BitVec 32)
      (vd5 : BitVec 128)
      (vd6 : BitVec 128)
      (sv_109 : BitVec 128)
      (_hsv_109 : sv_109 = (simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h v1 v7) (dup8x16 (BitVec.truncate 16 0x79bc#64))) v10) 1))
      (sv_110 : BitVec 128)
      (_hsv_110 : sv_110 = (simdSub8h (simdSshr8h (simdSqdmulh8h v6 (dup8x16 (BitVec.truncate 16 0x5bc#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v6 (dup8x16 (BitVec.truncate 16 0x79bc#64))) v10) 1)))
      (vd17 : BitVec 128)
      (sv_111 : BitVec 128)
      (_hsv_111 : sv_111 = (simdSshr8h (simdSqdmulh8h (simdSub8h v1 v7) (dup8x16 (BitVec.truncate 16 0x5bc#64))) 1))
      (sv_112 : BitVec 128)
      (_hsv_112 : sv_112 = (simdMul8h o3 (dup8x16 (BitVec.truncate 16 0x43d3#64))))
      (vd25 : BitVec 128)
      (vd26 : BitVec 128)
      (vd28 : BitVec 128)
      (vd29 : BitVec 128)
      (sv_113 : BitVec 128)
      (_hsv_113 : sv_113 = (simdAdd8h (simdSub8h v20 (simdSshr8h v25 1)) o12))
      (sv_114 : BitVec 128)
      (_hsv_114 : sv_114 = (simdAdd8h (simdSub8h (simdSshr8h v18 1) (simdSshr8h v26 1)) o13))
      (sv_115 : BitVec 128)
      (_hsv_115 : sv_115 = (simdSub8h o12 (simdSub8h v20 (simdSshr8h v25 1))))
      (sv_116 : BitVec 128)
      (_hsv_116 : sv_116 = (simdSub8h o13 (simdSub8h (simdSshr8h v18 1) (simdSshr8h v26 1))))
      (sv_117 : BitVec 128)
      (_hsv_117 : sv_117 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v29 (dup8x16 0x03c2#16)) 1) (simdSshr8h (simdSqdmulh8h v23 v10) 1)) o16))
      (sv_118 : BitVec 128)
      (_hsv_118 : sv_118 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v28 (dup8x16 0x03c2#16)) 1) (simdSshr8h (simdSqdmulh8h v17 v10) 1)) o17))
      (sv_119 : BitVec 128)
      (_hsv_119 : sv_119 = (simdSub8h o16 (simdSub8h (simdSshr8h (simdSqdmulh8h v29 (dup8x16 0x03c2#16)) 1) (simdSshr8h (simdSqdmulh8h v23 v10) 1))))
      (sv_120 : BitVec 128)
      (_hsv_120 : sv_120 = (simdSub8h o17 (simdSub8h (simdSshr8h (simdSqdmulh8h v28 (dup8x16 0x03c2#16)) 1) (simdSshr8h (simdSqdmulh8h v17 v10) 1))))
      (sv_121 : BitVec 128)
      (_hsv_121 : sv_121 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o22 (dup8x16 (BitVec.truncate 16 0xfb4e#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o22 (dup8x16 (BitVec.truncate 16 x9))) v10) 1)) o20))
      (sv_122 : BitVec 128)
      (_hsv_122 : sv_122 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o23 (dup8x16 (BitVec.truncate 16 0xfb4e#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o23 (dup8x16 (BitVec.truncate 16 x9))) v10) 1)) o21))
      (sv_123 : BitVec 128)
      (_hsv_123 : sv_123 = (simdSub8h o20 (simdSub8h (simdSshr8h (simdSqdmulh8h o22 (dup8x16 (BitVec.truncate 16 0xfb4e#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o22 (dup8x16 (BitVec.truncate 16 x9))) v10) 1))))
      (sv_124 : BitVec 128)
      (_hsv_124 : sv_124 = (simdSub8h o21 (simdSub8h (simdSshr8h (simdSqdmulh8h o23 (dup8x16 (BitVec.truncate 16 0xfb4e#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o23 (dup8x16 (BitVec.truncate 16 x9))) v10) 1))))
      (sv_125 : BitVec 128)
      (_hsv_125 : sv_125 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v2 (dup8x16 (BitVec.truncate 16 0xfa3e#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v2 (dup8x16 (BitVec.truncate 16 0xd43e#64))) v10) 1)) v3))
      (sv_126 : BitVec 128)
      (_hsv_126 : sv_126 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h (simdAdd8h v7 v1) (dup8x16 (BitVec.truncate 16 0xfa3e#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h (simdAdd8h v7 v1) (dup8x16 (BitVec.truncate 16 0xd43e#64))) v10) 1)) (simdAdd8h v5 v0)))
      (sv_127 : BitVec 128)
      (_hsv_127 : sv_127 = (simdSub8h v3 (simdSub8h (simdSshr8h (simdSqdmulh8h v2 (dup8x16 (BitVec.truncate 16 0xfa3e#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v2 (dup8x16 (BitVec.truncate 16 0xd43e#64))) v10) 1))))
      (sv_128 : BitVec 128)
      (_hsv_128 : sv_128 = (simdSub8h (simdAdd8h v5 v0) (simdSub8h (simdSshr8h (simdSqdmulh8h (simdAdd8h v7 v1) (dup8x16 (BitVec.truncate 16 0xfa3e#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h (simdAdd8h v7 v1) (dup8x16 (BitVec.truncate 16 0xd43e#64))) v10) 1)))),
      Reaches onExit (pl'.atomAddr decFwdGenLayersAtom.id + 0xa20#64)
        (CodeAtomLoaded decFwdGenLayersAtom pl' ∗
         regsOwn (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 0#64 0x9908#64 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
          x20 x21 uPtr x23 (uPtr + 0x10#64) x25 x26 x27 x28 x29 x30 sp pstate fpsr'
          (SimdRegs.mk (simdSub8h v0 v5) o0 o2 (dup8x16 (BitVec.truncate 16 0x23d#64)) v4 vd5 vd6 sv_109
          v8 v9 v10 v11 v12 v13 v14 v15 sv_110 vd17 (dup8x16 (BitVec.truncate 16 0xe93d#64))
          sv_111 o1 sv_112 o3 (dup8x16 (BitVec.truncate 16 0xfad3#64))
          (dup8x16 (BitVec.truncate 16 0x9908#64)) vd25 vd26 (dup8x16 0xff33#16) vd28 vd29 v30
          v31)) ∗
         polySlot8 uPtr .full o0 o1 o2 o3 o4 o5 o6 o7 ∗
         polySlot8 (uPtr + 0x80#64) .full o8 o9 o10 o11 sv_113 sv_114 sv_115 sv_116 ∗
         polySlot8 (uPtr + 0x100#64) .full sv_117 sv_118 sv_119 sv_120 sv_121 sv_122 sv_123 sv_124 ∗
         polySlot8 (uPtr + 0x180#64) .full sv_125 sv_126 sv_127 sv_128 o28 o29 o30 o31 ∗
         ptsTo (sp + 0x180#64) dC (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo (sp + 0x190#64) dC (leBytes128 0x03020302030203020100010001000100#128) ∗
         polySlot8 (sp + 0x8b0#64) dC (dup8x16 0x03c2#16) (dup8x16 0xc2b6#16) (dup8x16 0xf129#16) (dup8x16 0x0629#16) (dup8x16 0x6c6e#16) (dup8x16 0x026e#16) (dup8x16 0xae55#16) (dup8x16 0xbeca#16) ∗
         polySlot8 (sp + 0x930#64) dC (dup8x16 0x6e1f#16) (dup8x16 0x011f#16) (dup8x16 0xcf8e#16) (dup8x16 0x058e#16) (dup8x16 0x34d5#16) (dup8x16 0x05d5#16) (dup8x16 0x0313#16) (dup8x16 0xfa13#16) ∗
         ptsTo (sp + 0x9b0#64) dC (leBytes128 (dup8x16 0x3999#16)) ∗
         ptsTo (sp + 0x9c0#64) dC (leBytes128 (dup8x16 0xfe99#16)) ∗
         ptsTo (sp + 0x9d0#64) dC (leBytes128 (dup8x16 0x0d01#16)) ∗
         ptsTo (sp + 0x9e0#64) dC (leBytes128 (dup8x16 0x7b0a#16)) ∗
         ptsTo (sp + 0x9f0#64) dC (leBytes128 (dup8x16 0xfd0a#16)) ∗
         R) post) :
    Reaches onExit (pl'.atomAddr decFwdGenLayersAtom.id + 0x870#64)
      (CodeAtomLoaded decFwdGenLayersAtom pl' ∗
       regsOwn (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 0#64 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
          uPtr x23 (uPtr + 0x10#64) x25 x26 x27 x28 x29 x30 sp pstate fpsr
          (SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22
          v23 v24 v25 v26 v27 v28 v29 v30 v31)) ∗
       polySlot8 uPtr .full o0 o1 o2 o3 o4 o5 o6 o7 ∗
         polySlot8 (uPtr + 0x80#64) .full o8 o9 o10 o11 o12 o13 o14 o15 ∗
         polySlot8 (uPtr + 0x100#64) .full o16 o17 o18 o19 o20 o21 o22 o23 ∗
         polySlot8 (uPtr + 0x180#64) .full o24 o25 o26 o27 o28 o29 o30 o31 ∗
         ptsTo (sp + 0x180#64) dC (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo (sp + 0x190#64) dC (leBytes128 0x03020302030203020100010001000100#128) ∗
         polySlot8 (sp + 0x8b0#64) dC (dup8x16 0x03c2#16) (dup8x16 0xc2b6#16) (dup8x16 0xf129#16) (dup8x16 0x0629#16) (dup8x16 0x6c6e#16) (dup8x16 0x026e#16) (dup8x16 0xae55#16) (dup8x16 0xbeca#16) ∗
         polySlot8 (sp + 0x930#64) dC (dup8x16 0x6e1f#16) (dup8x16 0x011f#16) (dup8x16 0xcf8e#16) (dup8x16 0x058e#16) (dup8x16 0x34d5#16) (dup8x16 0x05d5#16) (dup8x16 0x0313#16) (dup8x16 0xfa13#16) ∗
         ptsTo (sp + 0x9b0#64) dC (leBytes128 (dup8x16 0x3999#16)) ∗
         ptsTo (sp + 0x9c0#64) dC (leBytes128 (dup8x16 0xfe99#16)) ∗
         ptsTo (sp + 0x9d0#64) dC (leBytes128 (dup8x16 0x0d01#16)) ∗
         ptsTo (sp + 0x9e0#64) dC (leBytes128 (dup8x16 0x7b0a#16)) ∗
         ptsTo (sp + 0x9f0#64) dC (leBytes128 (dup8x16 0xfd0a#16)) ∗
         R) post := by
  sym_ntt_seg decFwdGenLayersAtom decFwdGenLayersAtom_len decFwdGenLayersAtom_norel decFwdGenLayersAtom_align to 0xa20
  exact hcont _ _ _ _ rfl _ rfl _ _ rfl _ rfl _ _ _ _ _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdGen0a
