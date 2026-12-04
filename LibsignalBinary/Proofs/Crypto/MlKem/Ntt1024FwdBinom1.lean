/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdCommon -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom1a
import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdExit

/-!
# Kyber-1024 Binomial Forward NTT Unrolled Layers `128..8` (`Ntt1024FwdBinom1`)

Proves `dec_fwd_binom_layers8_ok` (`neon::kyber_decapsulate` `+0x8088..+0x8d10`) transforming
`poly32Bytes f` at `sp + 0x38e0` into `poly32Bytes (vecBinomAfter8 f)` at `outPtr` for
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom1

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (
  Dfrac SepProp Reaches regsOwn MachineRegs SimdRegs ptsTo ptsToUninit
  sepConj_assoc sepConj_comm sepConj_left_comm bv64_aligned16_iff_mod16
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdSshr8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  nttBinomialLayer7VecPair nttLayer8hVecPair
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase (
  poly32Bytes vecBinomLayer7 vecStage8h vecBinomAfter8
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem (
  polySlot8 slots16 reaches_with_slots16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon (
  reaches_enter_named_subAtom reaches_exit_named_subAtom ptsTo_poly32_slots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdCommon (
  trunc16_bv64_ofNat simdAdd8h_mont_left
  montPre_02 montPre_03 montPre_04 montPre_05 montPre_06 montPre_07 montPre_08 montPre_09
  montPre_10 montPre_11 montPre_12 montPre_13 montPre_14 montPre_15 montPre_16 montPre_17
  montPre_18 montPre_19 montPre_20 montPre_21 montPre_22 montPre_23 montPre_24 montPre_25
  montPre_26 montPre_27 montPre_28 montPre_29 montPre_30 montPre_31
  step_seg_add_x17_lsl9 finish_poly32_out_via fin32_mk_ofNat
  slots16_18_eq_polySlot8 reaches_restore_polySlot8_18
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom1a (
  decFwdBinomLayersAtom decFwdBinomLayersAtom_len decFwdBinomLayersAtom_norel decFwdBinomLayersAtom_align
  dec_binom_seg0_ok dec_binom_seg1_ok dec_binom_seg2_ok dec_binom_seg3_ok
)

/-! ## 1. GPR Constants & Preservation -/

@[expose] def DecBinomConsts (rb : MachineRegs) : Prop :=
  rb.x3 = 0xfbb2#64 ∧ rb.x4 = 0xf9be#64 ∧ rb.x5 = 0x53be#64 ∧ rb.x6 = 0x997e#64 ∧
  rb.x7 = 0xfd57#64 ∧ rb.x10 = 0x019b#64 ∧ rb.x11 = 0x229b#64 ∧ rb.x12 = 0x6833#64 ∧
  rb.x13 = 0xf9dd#64 ∧ rb.x14 = 0xc0dd#64 ∧ rb.x15 = 0xf301#64 ∧ rb.x16 = 0x4ebf#64 ∧
  rb.x20 = 0x47fa#64 ∧ rb.x21 = 0x9257#64 ∧ rb.x22 = 0x03f9#64 ∧ rb.x24 = 0x5ef9#64 ∧
  rb.x25 = 0x02dc#64 ∧ rb.x26 = 0xd6dc#64 ∧ rb.x27 = 0x0260#64 ∧ rb.x28 = 0x2260#64 ∧
  rb.x30 = 0xf9fa#64

@[expose] def DecFwdBinomPost (rb : MachineRegs) (x1' x8' x17' : BitVec 64) (rb' : MachineRegs) :
    Prop :=
  rb'.x1 = x1' ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧ rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧
  rb'.x7 = rb.x7 ∧ rb'.x8 = x8' ∧ rb'.x10 = rb.x10 ∧ rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧
  rb'.x13 = rb.x13 ∧ rb'.x14 = rb.x14 ∧ rb'.x15 = rb.x15 ∧ rb'.x16 = rb.x16 ∧ rb'.x17 = x17' ∧
  rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧
  rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧
  rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧ rb'.sp = rb.sp

theorem DecFwdBinomPost.trans {rb rb1 rb2 : MachineRegs} {a1 b1 c1 a2 b2 c2 : BitVec 64}
    (h1 : DecFwdBinomPost rb a1 b1 c1 rb1) (h2 : DecFwdBinomPost rb1 a2 b2 c2 rb2) :
    DecFwdBinomPost rb a2 b2 c2 rb2 := by
  unfold DecFwdBinomPost at h1 h2 ⊢
  rcases h1 with ⟨_, p1, p2, p3, p4, p5, _, p7, p8, p9, p10, p11, p12, p13, _, p15, p16, p17,
    p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28⟩
  rcases h2 with ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17,
    q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28⟩
  exact ⟨q0, q1.trans p1, q2.trans p2, q3.trans p3, q4.trans p4, q5.trans p5, q6,
    q7.trans p7, q8.trans p8, q9.trans p9, q10.trans p10, q11.trans p11, q12.trans p12,
    q13.trans p13, q14, q15.trans p15, q16.trans p16, q17.trans p17, q18.trans p18,
    q19.trans p19, q20.trans p20, q21.trans p21, q22.trans p22, q23.trans p23, q24.trans p24,
    q25.trans p25, q26.trans p26, q27.trans p27, q28.trans p28⟩

/-! ## 2. Segments `4..6` & Composed Unrolled Layers `128..8` Proof -/

set_option maxHeartbeats 300000 in
private theorem dec_binom_seg4_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {dC1 dIn : Dfrac} {f : Fin 32 → BitVec 128}
    { x1 x2 x9 x18 x19 x23 x29 sp outPtr : BitVec 64}
    {pstate : Arm64.PState} {fpsr : BitVec 32}
    { v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24
     v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    { o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24
     o25 o26 o27 o28 o29 o30 o31 : BitVec 128}
    { s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 : BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (_hsp_al : ((sp &&& 0b1111#64) == 0#64) = true)
    (hcont : ∀
      (fpsr' : BitVec 32)
      (vd1 : BitVec 128)
      (sv_104 : BitVec 128)
      (_hsv_104 : sv_104 = (simdSub8h (simdSshr8h (simdSqdmulh8h (simdAdd8h (simdSub8h (simdSshr8h v5 1) (simdSshr8h (simdSqdmulh8h v6 v17) 1)) s15) (dup8x16 (BitVec.truncate 16 0xfa3e#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h (simdAdd8h (simdSub8h (simdSshr8h v5 1) (simdSshr8h (simdSqdmulh8h v6 v17) 1)) s15) (dup8x16 (BitVec.truncate 16 0xd43e#64))) v17) 1)))
      (sv_105 : BitVec 128)
      (_hsv_105 : sv_105 = (simdSqdmulh8h (simdSub8h s15 (simdSub8h (simdSshr8h v5 1) (simdSshr8h (simdSqdmulh8h v6 v17) 1))) (dup8x16 (BitVec.truncate 16 0x5bc#64))))
      (sv_106 : BitVec 128)
      (_hsv_106 : sv_106 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v4 (dup8x16 (BitVec.truncate 16 0x3c2#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v4 v23) v17) 1)) v14))
      (sv_107 : BitVec 128)
      (_hsv_107 : sv_107 = (simdSqdmulh8h (simdSub8h v11 (simdSub8h (simdSshr8h v21 1) (simdSshr8h (simdSqdmulh8h v20 v17) 1))) (dup8x16 (BitVec.truncate 16 0x5bc#64))))
      (sv_108 : BitVec 128)
      (_hsv_108 : sv_108 = (simdMul8h (simdSub8h v11 (simdSub8h (simdSshr8h v21 1) (simdSshr8h (simdSqdmulh8h v20 v17) 1))) (dup8x16 (BitVec.truncate 16 0x79bc#64))))
      (sv_109 : BitVec 128)
      (_hsv_109 : sv_109 = (simdSshr8h (simdSqdmulh8h (simdMul8h (simdAdd8h (simdSub8h (simdSshr8h v21 1) (simdSshr8h (simdSqdmulh8h v20 v17) 1)) v11) (dup8x16 (BitVec.truncate 16 0xd43e#64))) v17) 1))
      (vd8 : BitVec 128)
      (vd9 : BitVec 128)
      (vd10 : BitVec 128)
      (vd16 : BitVec 128)
      (sv_110 : BitVec 128)
      (_hsv_110 : sv_110 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h (simdAdd8h (simdSub8h (simdSshr8h v5 1) (simdSshr8h (simdSqdmulh8h v6 v17) 1)) s15) (dup8x16 (BitVec.truncate 16 0xfa3e#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h (simdAdd8h (simdSub8h (simdSshr8h v5 1) (simdSshr8h (simdSqdmulh8h v6 v17) 1)) s15) (dup8x16 (BitVec.truncate 16 0xd43e#64))) v17) 1)) (simdAdd8h v26 s16)))
      (sv_111 : BitVec 128)
      (_hsv_111 : sv_111 = (simdSshr8h (simdSqdmulh8h (simdAdd8h (simdSub8h (simdSshr8h v21 1) (simdSshr8h (simdSqdmulh8h v20 v17) 1)) v11) (dup8x16 (BitVec.truncate 16 0xfa3e#64))) 1))
      (vd21 : BitVec 128)
      (sv_112 : BitVec 128)
      (_hsv_112 : sv_112 = (simdMul8h (simdSub8h s15 (simdSub8h (simdSshr8h v5 1) (simdSshr8h (simdSqdmulh8h v6 v17) 1))) (dup8x16 (BitVec.truncate 16 0x79bc#64))))
      (vd27 : BitVec 128)
      (vd28 : BitVec 128)
      (vd29 : BitVec 128)
      (vd30 : BitVec 128)
      (vd31 : BitVec 128)
      (sv_113 : BitVec 128)
      (_hsv_113 : sv_113 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v9 v3) 1) (simdSshr8h (simdSqdmulh8h v24 v17) 1)) s8))
      (sv_114 : BitVec 128)
      (_hsv_114 : sv_114 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v18 v3) 1) (simdSshr8h (simdSqdmulh8h v28 v17) 1)) s7))
      (sv_115 : BitVec 128)
      (_hsv_115 : sv_115 = (simdSub8h s8 (simdSub8h (simdSshr8h (simdSqdmulh8h v9 v3) 1) (simdSshr8h (simdSqdmulh8h v24 v17) 1))))
      (sv_116 : BitVec 128)
      (_hsv_116 : sv_116 = (simdSub8h s7 (simdSub8h (simdSshr8h (simdSqdmulh8h v18 v3) 1) (simdSshr8h (simdSqdmulh8h v28 v17) 1))))
      (sv_117 : BitVec 128)
      (_hsv_117 : sv_117 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v8 (dup8x16 (BitVec.truncate 16 0x3c2#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v8 v23) v17) 1)) o16))
      (od17 : BitVec 128)
      (sv_118 : BitVec 128)
      (_hsv_118 : sv_118 = (simdSub8h o16 (simdSub8h (simdSshr8h (simdSqdmulh8h v8 (dup8x16 (BitVec.truncate 16 0x3c2#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v8 v23) v17) 1))))
      (sv_119 : BitVec 128)
      (_hsv_119 : sv_119 = (simdSub8h v14 (simdSub8h (simdSshr8h (simdSqdmulh8h v4 (dup8x16 (BitVec.truncate 16 0x3c2#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v4 v23) v17) 1))))
      (sv_120 : BitVec 128)
      (_hsv_120 : sv_120 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v22 (dup8x16 (BitVec.truncate 16 0xfb4e#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v22 (dup8x16 (BitVec.truncate 16 0x54e#64))) v17) 1)) s11))
      (sv_121 : BitVec 128)
      (_hsv_121 : sv_121 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v19 (dup8x16 (BitVec.truncate 16 0xfb4e#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v19 (dup8x16 (BitVec.truncate 16 0x54e#64))) v17) 1)) s9))
      (sv_122 : BitVec 128)
      (_hsv_122 : sv_122 = (simdSub8h s11 (simdSub8h (simdSshr8h (simdSqdmulh8h v22 (dup8x16 (BitVec.truncate 16 0xfb4e#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v22 (dup8x16 (BitVec.truncate 16 0x54e#64))) v17) 1))))
      (sv_123 : BitVec 128)
      (_hsv_123 : sv_123 = (simdSub8h s9 (simdSub8h (simdSshr8h (simdSqdmulh8h v19 (dup8x16 (BitVec.truncate 16 0xfb4e#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v19 (dup8x16 (BitVec.truncate 16 0x54e#64))) v17) 1)))),
      Reaches onExit (pl'.atomAddr decFwdBinomLayersAtom.id + 0x900#64)
        (CodeAtomLoaded decFwdBinomLayersAtom pl' ∗
         regsOwn (MachineRegs.mk 0#64 x1 x2 0xfbb2#64 0xf9be#64 0x53be#64 0x997e#64 0xfd57#64 (outPtr + 0x10#64)
          0xe93d#64 0x19b#64 0x229b#64 0x6833#64 0xf9dd#64 0xc0dd#64 0xf301#64 0x4ebf#64
          outPtr x18 x19 0x47fa#64 0x9257#64 0x3f9#64 x23 0x5ef9#64 0x2dc#64 0xd6dc#64
          0x260#64 0x2260#64 x29 0xf9fa#64 sp pstate fpsr'
          (SimdRegs.mk (simdSub8h s16 v26) vd1 sv_104 sv_105 sv_106 sv_107 sv_108 sv_109 vd8 vd9 vd10 v11
          v12 v13 v14 v15 vd16 v17 o0 sv_110 sv_111 vd21 o1 sv_112 (simdAdd8h v26 s16) v25 s17
          vd27 vd28 vd29 vd30 vd31)) ∗
         polySlot8 outPtr .full o0 o1 o2 o3 o4 o5 o6 o7 ∗
         polySlot8 (outPtr + 0x80#64) .full (simdAdd8h v0 v29) (simdAdd8h v1 v27) (simdSub8h v29 v0) (simdSub8h v27 v1) sv_113 sv_114 sv_115 sv_116 ∗
         polySlot8 (outPtr + 0x100#64) .full sv_117 od17 sv_118 sv_119 sv_120 sv_121 sv_122 sv_123 ∗
         polySlot8 (outPtr + 0x180#64) .full o24 o25 o26 o27 o28 o29 o30 o31 ∗
         polySlot8 (sp + 0x38e0#64) dIn (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) ∗
         polySlot8 ((sp + 0x38e0#64) + 0x80#64) dIn (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) (f 14) (f 15) ∗
         polySlot8 ((sp + 0x38e0#64) + 0x100#64) dIn (f 16) (f 17) (f 18) (f 19) (f 20) (f 21) (f 22) (f 23) ∗
         polySlot8 ((sp + 0x38e0#64) + 0x180#64) dIn (f 24) (f 25) (f 26) (f 27) (f 28) (f 29) (f 30) (f 31) ∗
         polySlot8 (sp + BitVec.ofNat 64 0x780) .full s0 s1 s2 s3 s4 s5 s6 s7 ∗
         polySlot8 (sp + BitVec.ofNat 64 2048) .full s8 s9 s10 s11 s12 s13 s14 s15 ∗
         ptsTo (sp + BitVec.ofNat 64 2176) .full (leBytes128 s16) ∗
         ptsTo (sp + BitVec.ofNat 64 2192) .full (leBytes128 s17) ∗
         ptsTo (sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
         R) post) :
    Reaches onExit (pl'.atomAddr decFwdBinomLayersAtom.id + 0x73c#64)
      (CodeAtomLoaded decFwdBinomLayersAtom pl' ∗
       regsOwn (MachineRegs.mk 0#64 x1 x2 0xfbb2#64 0xf9be#64 0x53be#64 0x997e#64 0xfd57#64 (outPtr + 0x10#64)
          x9 0x19b#64 0x229b#64 0x6833#64 0xf9dd#64 0xc0dd#64 0xf301#64 0x4ebf#64 outPtr x18
          x19 0x47fa#64 0x9257#64 0x3f9#64 x23 0x5ef9#64 0x2dc#64 0xd6dc#64 0x260#64 0x2260#64
          x29 0xf9fa#64 sp pstate fpsr
          (SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22
          v23 v24 v25 v26 v27 v28 v29 v30 v31)) ∗
       polySlot8 outPtr .full o0 o1 o2 o3 o4 o5 o6 o7 ∗
         polySlot8 (outPtr + 0x80#64) .full o8 o9 o10 o11 o12 o13 o14 o15 ∗
         polySlot8 (outPtr + 0x100#64) .full o16 o17 o18 o19 o20 o21 o22 o23 ∗
         polySlot8 (outPtr + 0x180#64) .full o24 o25 o26 o27 o28 o29 o30 o31 ∗
         polySlot8 (sp + 0x38e0#64) dIn (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) ∗
         polySlot8 ((sp + 0x38e0#64) + 0x80#64) dIn (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) (f 14) (f 15) ∗
         polySlot8 ((sp + 0x38e0#64) + 0x100#64) dIn (f 16) (f 17) (f 18) (f 19) (f 20) (f 21) (f 22) (f 23) ∗
         polySlot8 ((sp + 0x38e0#64) + 0x180#64) dIn (f 24) (f 25) (f 26) (f 27) (f 28) (f 29) (f 30) (f 31) ∗
         polySlot8 (sp + BitVec.ofNat 64 0x780) .full s0 s1 s2 s3 s4 s5 s6 s7 ∗
         polySlot8 (sp + BitVec.ofNat 64 2048) .full s8 s9 s10 s11 s12 s13 s14 s15 ∗
         ptsTo (sp + BitVec.ofNat 64 2176) .full (leBytes128 s16) ∗
         ptsTo (sp + BitVec.ofNat 64 2192) .full (leBytes128 s17) ∗
         ptsTo (sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
         R) post := by
  sym_ntt_seg decFwdBinomLayersAtom decFwdBinomLayersAtom_len decFwdBinomLayersAtom_norel decFwdBinomLayersAtom_align to 0x900
  exact hcont _ _ _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ _ _ _ _ rfl _ rfl _ _ rfl _ _ _ _ _ _
    rfl _ rfl _ rfl _ rfl _ rfl _ _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl

set_option maxHeartbeats 300000 in
private theorem dec_binom_seg5_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {dC1 dIn : Dfrac} {f : Fin 32 → BitVec 128}
    { x1 x2 x9 x18 x19 x23 x29 sp outPtr : BitVec 64}
    {pstate : Arm64.PState} {fpsr : BitVec 32}
    { v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24
     v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    { o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24
     o25 o26 o27 o28 o29 o30 o31 : BitVec 128}
    { s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 : BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (_hsp_al : ((sp &&& 0b1111#64) == 0#64) = true)
    (hcont : ∀
      (fpsr' : BitVec 32)
      (sv_124 : BitVec 128)
      (_hsv_124 : sv_124 = (simdSqdmulh8h (simdMul8h o11 (dup8x16 (BitVec.truncate 16 0xfbb2#64))) v17))
      (sv_125 : BitVec 128)
      (_hsv_125 : sv_125 = (simdMul8h o13 (dup8x16 (BitVec.truncate 16 0x53be#64))))
      (sv_126 : BitVec 128)
      (_hsv_126 : sv_126 = (simdSshr8h (simdSqdmulh8h o11 (dup8x16 (BitVec.truncate 16 0x5b2#64))) 1))
      (sv_127 : BitVec 128)
      (_hsv_127 : sv_127 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o9 (dup8x16 (BitVec.truncate 16 0xfcc3#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o9 (dup8x16 (BitVec.truncate 16 0x15c3#64))) v17) 1)) o8))
      (sv_128 : BitVec 128)
      (_hsv_128 : sv_128 = (simdSqdmulh8h o13 (dup8x16 (BitVec.truncate 16 0xf9be#64))))
      (sv_129 : BitVec 128)
      (_hsv_129 : sv_129 = (simdMul8h v4 (dup8x16 (BitVec.truncate 16 0x9257#64))))
      (vd18 : BitVec 128)
      (sv_130 : BitVec 128)
      (_hsv_130 : sv_130 = (simdMul8h o15 (dup8x16 (BitVec.truncate 16 0x997e#64))))
      (sv_131 : BitVec 128)
      (_hsv_131 : sv_131 = (simdSub8h o8 (simdSub8h (simdSshr8h (simdSqdmulh8h o9 (dup8x16 (BitVec.truncate 16 0xfcc3#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o9 (dup8x16 (BitVec.truncate 16 0x15c3#64))) v17) 1))))
      (vd23 : BitVec 128)
      (vd26 : BitVec 128)
      (sv_132 : BitVec 128)
      (_hsv_132 : sv_132 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v22 (dup8x16 (BitVec.truncate 16 0x23d#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v22 (dup8x16 (BitVec.truncate 16 x9))) v17) 1)) v18))
      (sv_133 : BitVec 128)
      (_hsv_133 : sv_133 = (simdSub8h v18 (simdSub8h (simdSshr8h (simdSqdmulh8h v22 (dup8x16 (BitVec.truncate 16 0x23d#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h v22 (dup8x16 (BitVec.truncate 16 x9))) v17) 1))))
      (sv_134 : BitVec 128)
      (_hsv_134 : sv_134 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o3 (dup8x16 (BitVec.truncate 16 0xfad3#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o3 (dup8x16 (BitVec.truncate 16 0x43d3#64))) v17) 1)) o2))
      (sv_135 : BitVec 128)
      (_hsv_135 : sv_135 = (simdSub8h o2 (simdSub8h (simdSshr8h (simdSqdmulh8h o3 (dup8x16 (BitVec.truncate 16 0xfad3#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o3 (dup8x16 (BitVec.truncate 16 0x43d3#64))) v17) 1))))
      (sv_136 : BitVec 128)
      (_hsv_136 : sv_136 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o5 (dup8x16 (BitVec.truncate 16 0x108#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o5 (dup8x16 (BitVec.truncate 16 0x9908#64))) v17) 1)) o4))
      (sv_137 : BitVec 128)
      (_hsv_137 : sv_137 = (simdSub8h o4 (simdSub8h (simdSshr8h (simdSqdmulh8h o5 (dup8x16 (BitVec.truncate 16 0x108#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o5 (dup8x16 (BitVec.truncate 16 0x9908#64))) v17) 1))))
      (sv_138 : BitVec 128)
      (_hsv_138 : sv_138 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o7 (dup8x16 (BitVec.truncate 16 0x17f#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o7 (dup8x16 (BitVec.truncate 16 0x8e7f#64))) v17) 1)) o6))
      (sv_139 : BitVec 128)
      (_hsv_139 : sv_139 = (simdSub8h o6 (simdSub8h (simdSshr8h (simdSqdmulh8h o7 (dup8x16 (BitVec.truncate 16 0x17f#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o7 (dup8x16 (BitVec.truncate 16 0x8e7f#64))) v17) 1))))
      (sv_140 : BitVec 128)
      (_hsv_140 : sv_140 = (simdAdd8h (simdSub8h v20 v7) (simdAdd8h v25 v26)))
      (sv_141 : BitVec 128)
      (_hsv_141 : sv_141 = (simdSub8h (simdAdd8h v25 v26) (simdSub8h v20 v7)))
      (sv_142 : BitVec 128)
      (_hsv_142 : sv_142 = (simdAdd8h (simdSub8h (simdSshr8h v3 1) (simdSshr8h (simdSqdmulh8h v23 v17) 1)) v0))
      (sv_143 : BitVec 128)
      (_hsv_143 : sv_143 = (simdAdd8h (simdSub8h (simdSshr8h v5 1) (simdSshr8h (simdSqdmulh8h v6 v17) 1)) (simdSub8h v26 v25)))
      (sv_144 : BitVec 128)
      (_hsv_144 : sv_144 = (simdSub8h v0 (simdSub8h (simdSshr8h v3 1) (simdSshr8h (simdSqdmulh8h v23 v17) 1))))
      (sv_145 : BitVec 128)
      (_hsv_145 : sv_145 = (simdSub8h (simdSub8h v26 v25) (simdSub8h (simdSshr8h v5 1) (simdSshr8h (simdSqdmulh8h v6 v17) 1)))),
      Reaches onExit (pl'.atomAddr decFwdBinomLayersAtom.id + 0xac4#64)
        (CodeAtomLoaded decFwdBinomLayersAtom pl' ∗
         regsOwn (MachineRegs.mk 0#64 x1 x2 0xfbb2#64 0xf9be#64 0x53be#64 0x997e#64 0xfd57#64 (outPtr + 0x10#64)
          (outPtr + 0x10#64) 0x19b#64 0x229b#64 0x6833#64 0xf9dd#64 0xc0dd#64 0xf301#64
          0x4ebf#64 outPtr x18 x19 0x47fa#64 0x9257#64 0x3f9#64 x23 0x5ef9#64 0x2dc#64
          0xd6dc#64 0x260#64 0x2260#64 x29 0xf9fa#64 sp pstate fpsr'
          (SimdRegs.mk o10 (dup8x16 0xff7e#16) sv_124 sv_125 v4 sv_126 sv_127 sv_128 v8 v9 v10 v11 v12
          v13 v14 v15 sv_129 v17 vd18 sv_130 o12 sv_131 o15 vd23 o14
          (dup8x16 (BitVec.truncate 16 0x3f9#64)) vd26
          (dup8x16 (BitVec.truncate 16 0xf9dd#64)) (dup8x16 0xff33#16) v29 v30 v31)) ∗
         polySlot8 outPtr .full sv_132 sv_133 sv_134 sv_135 sv_136 sv_137 sv_138 sv_139 ∗
         polySlot8 (outPtr + 0x80#64) .full o8 o9 o10 o11 o12 o13 o14 o15 ∗
         polySlot8 (outPtr + 0x100#64) .full o16 o17 o18 o19 o20 o21 o22 o23 ∗
         polySlot8 (outPtr + 0x180#64) .full v19 sv_140 (simdSub8h v24 v2) sv_141 sv_142 sv_143 sv_144 sv_145 ∗
         polySlot8 (sp + 0x38e0#64) dIn (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) ∗
         polySlot8 ((sp + 0x38e0#64) + 0x80#64) dIn (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) (f 14) (f 15) ∗
         polySlot8 ((sp + 0x38e0#64) + 0x100#64) dIn (f 16) (f 17) (f 18) (f 19) (f 20) (f 21) (f 22) (f 23) ∗
         polySlot8 ((sp + 0x38e0#64) + 0x180#64) dIn (f 24) (f 25) (f 26) (f 27) (f 28) (f 29) (f 30) (f 31) ∗
         polySlot8 (sp + BitVec.ofNat 64 0x780) .full s0 s1 s2 s3 s4 s5 s6 s7 ∗
         polySlot8 (sp + BitVec.ofNat 64 2048) .full s8 s9 s10 s11 s12 s13 s14 s15 ∗
         ptsTo (sp + BitVec.ofNat 64 2176) .full (leBytes128 s16) ∗
         ptsTo (sp + BitVec.ofNat 64 2192) .full (leBytes128 s17) ∗
         ptsTo (sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
         R) post) :
    Reaches onExit (pl'.atomAddr decFwdBinomLayersAtom.id + 0x900#64)
      (CodeAtomLoaded decFwdBinomLayersAtom pl' ∗
       regsOwn (MachineRegs.mk 0#64 x1 x2 0xfbb2#64 0xf9be#64 0x53be#64 0x997e#64 0xfd57#64 (outPtr + 0x10#64)
          x9 0x19b#64 0x229b#64 0x6833#64 0xf9dd#64 0xc0dd#64 0xf301#64 0x4ebf#64 outPtr x18
          x19 0x47fa#64 0x9257#64 0x3f9#64 x23 0x5ef9#64 0x2dc#64 0xd6dc#64 0x260#64 0x2260#64
          x29 0xf9fa#64 sp pstate fpsr
          (SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22
          v23 v24 v25 v26 v27 v28 v29 v30 v31)) ∗
       polySlot8 outPtr .full o0 o1 o2 o3 o4 o5 o6 o7 ∗
         polySlot8 (outPtr + 0x80#64) .full o8 o9 o10 o11 o12 o13 o14 o15 ∗
         polySlot8 (outPtr + 0x100#64) .full o16 o17 o18 o19 o20 o21 o22 o23 ∗
         polySlot8 (outPtr + 0x180#64) .full o24 o25 o26 o27 o28 o29 o30 o31 ∗
         polySlot8 (sp + 0x38e0#64) dIn (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) ∗
         polySlot8 ((sp + 0x38e0#64) + 0x80#64) dIn (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) (f 14) (f 15) ∗
         polySlot8 ((sp + 0x38e0#64) + 0x100#64) dIn (f 16) (f 17) (f 18) (f 19) (f 20) (f 21) (f 22) (f 23) ∗
         polySlot8 ((sp + 0x38e0#64) + 0x180#64) dIn (f 24) (f 25) (f 26) (f 27) (f 28) (f 29) (f 30) (f 31) ∗
         polySlot8 (sp + BitVec.ofNat 64 0x780) .full s0 s1 s2 s3 s4 s5 s6 s7 ∗
         polySlot8 (sp + BitVec.ofNat 64 2048) .full s8 s9 s10 s11 s12 s13 s14 s15 ∗
         ptsTo (sp + BitVec.ofNat 64 2176) .full (leBytes128 s16) ∗
         ptsTo (sp + BitVec.ofNat 64 2192) .full (leBytes128 s17) ∗
         ptsTo (sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
         R) post := by
  sym_ntt_seg decFwdBinomLayersAtom decFwdBinomLayersAtom_len decFwdBinomLayersAtom_norel decFwdBinomLayersAtom_align to 0xac4
  exact hcont _ _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ _ rfl _ rfl _ _ _ rfl _ rfl _ rfl _ rfl _
    rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl

set_option maxHeartbeats 300000 in
private theorem dec_binom_seg6_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {dC1 dIn : Dfrac} {f : Fin 32 → BitVec 128}
    { x1 x2 x9 x18 x19 x23 x29 sp outPtr : BitVec 64}
    {pstate : Arm64.PState} {fpsr : BitVec 32}
    { v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24
     v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    { o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24
     o25 o26 o27 o28 o29 o30 o31 : BitVec 128}
    { s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 : BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (_hsp_al : ((sp &&& 0b1111#64) == 0#64) = true)
    (hcont : ∀
      (fpsr' : BitVec 32)
      (vd0 : BitVec 128)
      (vd1 : BitVec 128)
      (vd2 : BitVec 128)
      (vd3 : BitVec 128)
      (vd4 : BitVec 128)
      (vd5 : BitVec 128)
      (vd7 : BitVec 128)
      (vd16 : BitVec 128)
      (vd18 : BitVec 128)
      (vd19 : BitVec 128)
      (vd20 : BitVec 128)
      (vd21 : BitVec 128)
      (vd22 : BitVec 128)
      (vd23 : BitVec 128)
      (vd24 : BitVec 128)
      (vd25 : BitVec 128)
      (vd26 : BitVec 128)
      (sv_146 : BitVec 128)
      (_hsv_146 : sv_146 = (simdAdd8h (simdSub8h v5 (simdSshr8h v2 1)) v0))
      (sv_147 : BitVec 128)
      (_hsv_147 : sv_147 = (simdSub8h v0 (simdSub8h v5 (simdSshr8h v2 1))))
      (sv_148 : BitVec 128)
      (_hsv_148 : sv_148 = (simdAdd8h (simdSub8h (simdSshr8h v7 1) (simdSshr8h (simdSqdmulh8h v3 v17) 1)) v20))
      (sv_149 : BitVec 128)
      (_hsv_149 : sv_149 = (simdSub8h v20 (simdSub8h (simdSshr8h v7 1) (simdSshr8h (simdSqdmulh8h v3 v17) 1))))
      (sv_150 : BitVec 128)
      (_hsv_150 : sv_150 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v22 v1) 1) (simdSshr8h (simdSqdmulh8h v19 v17) 1)) v24))
      (sv_151 : BitVec 128)
      (_hsv_151 : sv_151 = (simdSub8h v24 (simdSub8h (simdSshr8h (simdSqdmulh8h v22 v1) 1) (simdSshr8h (simdSqdmulh8h v19 v17) 1))))
      (sv_152 : BitVec 128)
      (_hsv_152 : sv_152 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h v4 (dup8x16 (BitVec.truncate 16 0xfd57#64))) 1) (simdSshr8h (simdSqdmulh8h v16 v17) 1)) o16))
      (sv_153 : BitVec 128)
      (_hsv_153 : sv_153 = (simdSub8h o16 (simdSub8h (simdSshr8h (simdSqdmulh8h v4 (dup8x16 (BitVec.truncate 16 0xfd57#64))) 1) (simdSshr8h (simdSqdmulh8h v16 v17) 1))))
      (sv_154 : BitVec 128)
      (_hsv_154 : sv_154 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o19 v25) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o19 (dup8x16 (BitVec.truncate 16 0x5ef9#64))) v17) 1)) o18))
      (sv_155 : BitVec 128)
      (_hsv_155 : sv_155 = (simdSub8h o18 (simdSub8h (simdSshr8h (simdSqdmulh8h o19 v25) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o19 (dup8x16 (BitVec.truncate 16 0x5ef9#64))) v17) 1))))
      (sv_156 : BitVec 128)
      (_hsv_156 : sv_156 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o21 (dup8x16 (BitVec.truncate 16 0x2dc#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o21 (dup8x16 (BitVec.truncate 16 0xd6dc#64))) v17) 1)) o20))
      (sv_157 : BitVec 128)
      (_hsv_157 : sv_157 = (simdSub8h o20 (simdSub8h (simdSshr8h (simdSqdmulh8h o21 (dup8x16 (BitVec.truncate 16 0x2dc#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o21 (dup8x16 (BitVec.truncate 16 0xd6dc#64))) v17) 1))))
      (sv_158 : BitVec 128)
      (_hsv_158 : sv_158 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o23 (dup8x16 (BitVec.truncate 16 0x260#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o23 (dup8x16 (BitVec.truncate 16 0x2260#64))) v17) 1)) o22))
      (sv_159 : BitVec 128)
      (_hsv_159 : sv_159 = (simdSub8h o22 (simdSub8h (simdSshr8h (simdSqdmulh8h o23 (dup8x16 (BitVec.truncate 16 0x260#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o23 (dup8x16 (BitVec.truncate 16 0x2260#64))) v17) 1))))
      (sv_160 : BitVec 128)
      (_hsv_160 : sv_160 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o25 (dup8x16 (BitVec.truncate 16 0xf9fa#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o25 (dup8x16 (BitVec.truncate 16 0x47fa#64))) v17) 1)) o24))
      (sv_161 : BitVec 128)
      (_hsv_161 : sv_161 = (simdSub8h o24 (simdSub8h (simdSshr8h (simdSqdmulh8h o25 (dup8x16 (BitVec.truncate 16 0xf9fa#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o25 (dup8x16 (BitVec.truncate 16 0x47fa#64))) v17) 1))))
      (sv_162 : BitVec 128)
      (_hsv_162 : sv_162 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o27 (dup8x16 (BitVec.truncate 16 0x19b#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o27 (dup8x16 (BitVec.truncate 16 0x229b#64))) v17) 1)) o26))
      (sv_163 : BitVec 128)
      (_hsv_163 : sv_163 = (simdSub8h o26 (simdSub8h (simdSshr8h (simdSqdmulh8h o27 (dup8x16 (BitVec.truncate 16 0x19b#64))) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o27 (dup8x16 (BitVec.truncate 16 0x229b#64))) v17) 1))))
      (sv_164 : BitVec 128)
      (_hsv_164 : sv_164 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o29 v28) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o29 (dup8x16 (BitVec.truncate 16 0x6833#64))) v17) 1)) o28))
      (sv_165 : BitVec 128)
      (_hsv_165 : sv_165 = (simdSub8h o28 (simdSub8h (simdSshr8h (simdSqdmulh8h o29 v28) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o29 (dup8x16 (BitVec.truncate 16 0x6833#64))) v17) 1))))
      (sv_166 : BitVec 128)
      (_hsv_166 : sv_166 = (simdAdd8h (simdSub8h (simdSshr8h (simdSqdmulh8h o31 v27) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o31 (dup8x16 (BitVec.truncate 16 0xc0dd#64))) v17) 1)) o30))
      (sv_167 : BitVec 128)
      (_hsv_167 : sv_167 = (simdSub8h o30 (simdSub8h (simdSshr8h (simdSqdmulh8h o31 v27) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h o31 (dup8x16 (BitVec.truncate 16 0xc0dd#64))) v17) 1)))),
      Reaches onExit (pl'.atomAddr decFwdBinomLayersAtom.id + 0xc88#64)
        (CodeAtomLoaded decFwdBinomLayersAtom pl' ∗
         regsOwn (MachineRegs.mk 0#64 x1 x2 0xfbb2#64 0xf9be#64 0x53be#64 0x997e#64 0xfd57#64 (outPtr + 0x10#64)
          x9 0x19b#64 0x229b#64 0x6833#64 0xf9dd#64 0xc0dd#64 0xf301#64 0x4ebf#64 outPtr x18
          x19 0x47fa#64 0x9257#64 0x3f9#64 x23 0x5ef9#64 0x2dc#64 0xd6dc#64 0x260#64 0x2260#64
          x29 0xf9fa#64 sp pstate fpsr'
          (SimdRegs.mk vd0 vd1 vd2 vd3 vd4 vd5 0x03020302030203020100010001000100#128 vd7 v8 v9 v10 v11
          v12 v13 v14 v15 vd16 v17 vd18 vd19 vd20 vd21 vd22 vd23 vd24 vd25 vd26 v27 v28 v29
          v30 v31)) ∗
         polySlot8 outPtr .full o0 o1 o2 o3 o4 o5 o6 o7 ∗
         polySlot8 (outPtr + 0x80#64) .full v6 v21 sv_146 sv_147 sv_148 sv_149 sv_150 sv_151 ∗
         polySlot8 (outPtr + 0x100#64) .full sv_152 sv_153 sv_154 sv_155 sv_156 sv_157 sv_158 sv_159 ∗
         polySlot8 (outPtr + 0x180#64) .full sv_160 sv_161 sv_162 sv_163 sv_164 sv_165 sv_166 sv_167 ∗
         polySlot8 (sp + 0x38e0#64) dIn (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) ∗
         polySlot8 ((sp + 0x38e0#64) + 0x80#64) dIn (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) (f 14) (f 15) ∗
         polySlot8 ((sp + 0x38e0#64) + 0x100#64) dIn (f 16) (f 17) (f 18) (f 19) (f 20) (f 21) (f 22) (f 23) ∗
         polySlot8 ((sp + 0x38e0#64) + 0x180#64) dIn (f 24) (f 25) (f 26) (f 27) (f 28) (f 29) (f 30) (f 31) ∗
         polySlot8 (sp + BitVec.ofNat 64 0x780) .full s0 s1 s2 s3 s4 s5 s6 s7 ∗
         polySlot8 (sp + BitVec.ofNat 64 2048) .full s8 s9 s10 s11 s12 s13 s14 s15 ∗
         ptsTo (sp + BitVec.ofNat 64 2176) .full (leBytes128 s16) ∗
         ptsTo (sp + BitVec.ofNat 64 2192) .full (leBytes128 s17) ∗
         ptsTo (sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
         R) post) :
    Reaches onExit (pl'.atomAddr decFwdBinomLayersAtom.id + 0xac4#64)
      (CodeAtomLoaded decFwdBinomLayersAtom pl' ∗
       regsOwn (MachineRegs.mk 0#64 x1 x2 0xfbb2#64 0xf9be#64 0x53be#64 0x997e#64 0xfd57#64 (outPtr + 0x10#64)
          x9 0x19b#64 0x229b#64 0x6833#64 0xf9dd#64 0xc0dd#64 0xf301#64 0x4ebf#64 outPtr x18
          x19 0x47fa#64 0x9257#64 0x3f9#64 x23 0x5ef9#64 0x2dc#64 0xd6dc#64 0x260#64 0x2260#64
          x29 0xf9fa#64 sp pstate fpsr
          (SimdRegs.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22
          v23 v24 v25 v26 v27 v28 v29 v30 v31)) ∗
       polySlot8 outPtr .full o0 o1 o2 o3 o4 o5 o6 o7 ∗
         polySlot8 (outPtr + 0x80#64) .full o8 o9 o10 o11 o12 o13 o14 o15 ∗
         polySlot8 (outPtr + 0x100#64) .full o16 o17 o18 o19 o20 o21 o22 o23 ∗
         polySlot8 (outPtr + 0x180#64) .full o24 o25 o26 o27 o28 o29 o30 o31 ∗
         polySlot8 (sp + 0x38e0#64) dIn (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) ∗
         polySlot8 ((sp + 0x38e0#64) + 0x80#64) dIn (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) (f 14) (f 15) ∗
         polySlot8 ((sp + 0x38e0#64) + 0x100#64) dIn (f 16) (f 17) (f 18) (f 19) (f 20) (f 21) (f 22) (f 23) ∗
         polySlot8 ((sp + 0x38e0#64) + 0x180#64) dIn (f 24) (f 25) (f 26) (f 27) (f 28) (f 29) (f 30) (f 31) ∗
         polySlot8 (sp + BitVec.ofNat 64 0x780) .full s0 s1 s2 s3 s4 s5 s6 s7 ∗
         polySlot8 (sp + BitVec.ofNat 64 2048) .full s8 s9 s10 s11 s12 s13 s14 s15 ∗
         ptsTo (sp + BitVec.ofNat 64 2176) .full (leBytes128 s16) ∗
         ptsTo (sp + BitVec.ofNat 64 2192) .full (leBytes128 s17) ∗
         ptsTo (sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
         R) post := by
  sym_ntt_seg decFwdBinomLayersAtom decFwdBinomLayersAtom_len decFwdBinomLayersAtom_norel decFwdBinomLayersAtom_align to 0xc88
  exact hcont _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _
    rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl

set_option maxHeartbeats 300000 in
theorem dec_fwd_binom_layers8_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {outPtr : BitVec 64} {dC1 dIn : Dfrac}
    {f outInit : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0)
    (hcst : DecBinomConsts rb)
    (hx8 : rb.x8 = outPtr + 0x10#64)
    (hout : (rb.sp + 0x6750#64) + (rb.x17 <<< 9) = outPtr)
    (hcont : ∀ rb' : MachineRegs,
      DecFwdBinomPost rb rb.x1 (outPtr + 0x10#64) outPtr rb' →
      rb'.x0 = 0#64 → rb'.x9 = outPtr + 0x10#64 →
      rb'.simd.v6 = 0x03020302030203020100010001000100#128 →
      rb'.simd.v17 = dup8x16 0x0d01#16 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x8d10#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗
         ptsTo (rb'.sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
         ptsTo (rb'.sp + 0x38e0#64) dIn (poly32Bytes f) ∗
         ptsTo outPtr .full (poly32Bytes (vecBinomAfter8 f)) ∗
         ptsToUninit (rb'.sp + 0x780#64) 288 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x8088#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
       ptsTo (rb.sp + 0x38e0#64) dIn (poly32Bytes f) ∗
       ptsTo outPtr .full (poly32Bytes outInit) ∗
       ptsToUninit (rb.sp + 0x780#64) 288 ∗ R) post := by
  rw [show (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
       ptsTo (rb.sp + 0x38e0#64) dIn (poly32Bytes f) ∗
       ptsTo outPtr .full (poly32Bytes outInit) ∗
       ptsToUninit (rb.sp + 0x780#64) 288 ∗ R) =
      (ptsToUninit (rb.sp + BitVec.ofNat 64 0x780) (16 * 18) ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
        ptsTo (rb.sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
        ptsTo (rb.sp + 0x38e0#64) dIn (poly32Bytes f) ∗
        ptsTo outPtr .full (poly32Bytes outInit) ∗ R)) by
      change _ = (ptsToUninit (rb.sp + 0x780#64) 288 ∗ _); sep_perm]
  refine reaches_with_slots16 18 0x780 (by decide) fun vs hvs => ?_
  rcases vs with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7,
    _ | ⟨s8, _ | ⟨s9, _ | ⟨s10, _ | ⟨s11, _ | ⟨s12, _ | ⟨s13, _ | ⟨s14, _ | ⟨s15,
    _ | ⟨s16, _ | ⟨s17, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try simp at hvs
  rw [show (slots16 rb.sp 0x780 [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17] ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
        ptsTo (rb.sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
        ptsTo (rb.sp + 0x38e0#64) dIn (poly32Bytes f) ∗
        ptsTo outPtr .full (poly32Bytes outInit) ∗ R)) =
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
       (ptsTo outPtr .full (poly32Bytes outInit) ∗
        ptsTo (rb.sp + 0x38e0#64) dIn (poly32Bytes f) ∗
        slots16 rb.sp 0x780 [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17] ∗
        ptsTo (rb.sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗ R)) by
      sep_perm]
  refine reaches_enter_named_subAtom decFwdBinomLayersAtom rfl (start := 0x8088) (len := 0xc88)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) fun pl' hlink => ?_
  rw [show (CodeAtomLoaded decFwdBinomLayersAtom pl' ∗ regsOwn rb ∗
       CodeAtomLoaded kyberDecapsNeonAtom pl ∗
       (ptsTo outPtr .full (poly32Bytes outInit) ∗
        ptsTo (rb.sp + 0x38e0#64) dIn (poly32Bytes f) ∗
        slots16 rb.sp 0x780 [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17] ∗
        ptsTo (rb.sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗ R)) =
      (CodeAtomLoaded decFwdBinomLayersAtom pl' ∗ regsOwn rb ∗
       ptsTo outPtr .full (poly32Bytes outInit) ∗
       ptsTo (rb.sp + 0x38e0#64) dIn (poly32Bytes f) ∗
       (slots16 rb.sp 0x780 [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17] ∗
        (ptsTo (rb.sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
         (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ R)))) by sep_perm]
  rw [ptsTo_poly32_slots outPtr, ptsTo_poly32_slots (rb.sp + 0x38e0#64),
      slots16_18_eq_polySlot8 rb.sp 0x780]
  dsimp only [Nat.reduceAdd]
  simp only [sepConj_assoc]
  have hsp_al : ((rb.sp &&& 0b1111#64) == 0#64) = true :=
    (bv64_aligned16_iff_mod16 rb.sp).mpr hsp
  unfold DecBinomConsts at hcst
  rcases hcst with ⟨hx3, hx4, hx5, hx6, hx7, hx10, hx11, hx12, hx13, hx14, hx15, hx16,
    hx20, hx21, hx22, hx24, hx25, hx26, hx27, hx28, hx30⟩
  cases rb; rename_i sp pstate fpsr simd; cases simd
  dsimp only at hsp hsp_al hx8 hout hx3 hx4 hx5 hx6 hx7 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx20 hx21 hx22 hx24 hx25 hx26 hx27 hx28 hx30 ⊢
  subst hx8; subst hx3; subst hx4; subst hx5; subst hx6; subst hx7
  subst hx10; subst hx11; subst hx12; subst hx13; subst hx14; subst hx15; subst hx16
  subst hx20; subst hx21; subst hx22; subst hx24; subst hx25; subst hx26; subst hx27; subst hx28
  subst hx30
  refine dec_binom_seg0_ok hsp_al ?_; intros
  refine dec_binom_seg1_ok hsp_al ?_; intros
  refine dec_binom_seg2_ok hsp_al ?_; intros
  refine step_seg_add_x17_lsl9 decFwdBinomLayersAtom_len decFwdBinomLayersAtom_norel decFwdBinomLayersAtom_align hout ?_
  dsimp only [Nat.reduceAdd]
  refine dec_binom_seg3_ok hsp_al ?_; intros
  refine dec_binom_seg4_ok hsp_al ?_; intros
  refine dec_binom_seg5_ok hsp_al ?_; intros
  refine dec_binom_seg6_ok hsp_al ?_; intros
  refine finish_poly32_out_via (vecBinomAfter8 f) (vecBinomAfter8 f) rfl ?_ ?_
  · have hst : ∀ (vCnt kInit : Nat) (v : Fin 32 → BitVec 128) (n : Nat),
        vecStage8h vCnt kInit v (OfNat.ofNat n) =
          (if (n % 32) % (2 * vCnt) < vCnt then
            if h : n % 32 + vCnt < 32 then
              (nttLayer8hVecPair (v (OfNat.ofNat n))
                (v ⟨n % 32 + vCnt, h⟩) (kInit + (n % 32) / (2 * vCnt))).1
            else v (OfNat.ofNat n)
           else
            (nttLayer8hVecPair (v ⟨n % 32 - vCnt, by
                have := Nat.mod_lt n (by decide : 0 < 32); omega⟩)
              (v (OfNat.ofNat n)) (kInit + (n % 32) / (2 * vCnt))).2) :=
      fun _ _ _ _ => rfl
    have hbl7 : ∀ (v : Fin 32 → BitVec 128) (n : Nat),
        vecBinomLayer7 v (OfNat.ofNat n) =
          (if h : n % 32 < 16 then
            (nttBinomialLayer7VecPair (v (OfNat.ofNat n)) (v ⟨n % 32 + 16, by omega⟩)).1
           else
            (nttBinomialLayer7VecPair (v ⟨n % 32 - 16, by
                have := Nat.mod_lt n (by decide : 0 < 32); omega⟩) (v (OfNat.ofNat n))).2) :=
      fun _ _ => rfl
    simp only [vecBinomAfter8, ↓hst, ↓hbl7, nttLayer8hVecPair, nttBinomialLayer7VecPair,
      ↓fin32_mk_ofNat, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
      Nat.reduceLT, ↓reduceDIte, ↓reduceIte]
    simp_ntt_out [trunc16_bv64_ofNat, Nat.reduceMod,
      montPre_02, montPre_03, montPre_04, montPre_05, montPre_06, montPre_07,
      montPre_08, montPre_09, montPre_10, montPre_11, montPre_12, montPre_13, montPre_14,
      montPre_15, montPre_16, montPre_17, montPre_18, montPre_19, montPre_20, montPre_21,
      montPre_22, montPre_23, montPre_24, montPre_25, montPre_26, montPre_27, montPre_28,
      montPre_29, montPre_30, montPre_31, simdAdd8h_mont_left]
  · have hfold_in : ∀ (tail : SepProp),
        (polySlot8 (sp + 0x38e0#64) dIn (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) ∗
         polySlot8 ((sp + 0x38e0#64) + 0x80#64) dIn
           (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) (f 14) (f 15) ∗
         polySlot8 ((sp + 0x38e0#64) + 0x100#64) dIn
           (f 16) (f 17) (f 18) (f 19) (f 20) (f 21) (f 22) (f 23) ∗
         polySlot8 ((sp + 0x38e0#64) + 0x180#64) dIn
           (f 24) (f 25) (f 26) (f 27) (f 28) (f 29) (f 30) (f 31) ∗ tail) =
        (ptsTo (sp + 0x38e0#64) dIn (poly32Bytes f) ∗ tail) := by
      intro tail; rw [ptsTo_poly32_slots (sp + 0x38e0#64)]; simp only [sepConj_assoc]
    rw [hfold_in]
    have hpull_scr : ∀ (reg q0 q1 p2 p3 : SepProp),
        (CodeAtomLoaded decFwdBinomLayersAtom pl' ∗ reg ∗
         ptsTo outPtr .full (poly32Bytes (vecBinomAfter8 f)) ∗
         ptsTo (sp + 0x38e0#64) dIn (poly32Bytes f) ∗
         (q0 ∗ (q1 ∗ (p2 ∗ (p3 ∗
          (ptsTo (sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
           (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ R))))))) =
        (q0 ∗ (q1 ∗ (p2 ∗ (p3 ∗
         (CodeAtomLoaded decFwdBinomLayersAtom pl' ∗ reg ∗
          ptsTo outPtr .full (poly32Bytes (vecBinomAfter8 f)) ∗
          ptsTo (sp + 0x38e0#64) dIn (poly32Bytes f) ∗
          ptsTo (sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
          CodeAtomLoaded kyberDecapsNeonAtom pl ∗ R))))) := by
      intros; sep_perm
    rw [hpull_scr (regsOwn _)
      (polySlot8 (sp + BitVec.ofNat 64 0x780) .full _ _ _ _ _ _ _ _)
      (polySlot8 (sp + BitVec.ofNat 64 2048) .full _ _ _ _ _ _ _ _)
      (ptsTo (sp + BitVec.ofNat 64 2176) .full (leBytes128 _))
      (ptsTo (sp + BitVec.ofNat 64 2192) .full (leBytes128 _))]
    refine reaches_restore_polySlot8_18 0x780 ?_
    have hpush_scr : ∀ (reg : SepProp),
        (ptsToUninit (sp + 0x780#64) 288 ∗
         (CodeAtomLoaded decFwdBinomLayersAtom pl' ∗ reg ∗
          ptsTo outPtr .full (poly32Bytes (vecBinomAfter8 f)) ∗
          ptsTo (sp + 0x38e0#64) dIn (poly32Bytes f) ∗
          ptsTo (sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
          CodeAtomLoaded kyberDecapsNeonAtom pl ∗ R)) =
        (CodeAtomLoaded decFwdBinomLayersAtom pl' ∗ reg ∗
         (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
          ptsTo (sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
          ptsTo (sp + 0x38e0#64) dIn (poly32Bytes f) ∗
          ptsTo outPtr .full (poly32Bytes (vecBinomAfter8 f)) ∗
          ptsToUninit (sp + 0x780#64) 288 ∗ R)) := by
      intros; sep_perm
    rw [hpush_scr]
    refine reaches_exit_named_subAtom decFwdBinomLayersAtom rfl hlink (endOff := 0x8d10) (by decide)
      (hcont _ ?_ rfl rfl rfl (by dsimp only; decide +kernel)) rfl
    unfold DecFwdBinomPost; dsimp only
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom1
