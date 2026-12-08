/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdE0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR1
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep

/-!
# `rHat[0..3]` PRF Gather, `.rodata` Constant Spills, & `EncBinomConsts` Init (`+0x3ec8 .. +0x4154`) (`KyberEncapsCbdR2`)

Verifies `kyberEncapsNeonAtom` `+0x3ec8 .. +0x4154` (`step_enc_rhat_setup`), split at `+0x3ffc`
(`0x134`) into two low-heartbeat `ntt768_chunk_steps` halves (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR2

open Arm64 (leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Entails MachineRegs Reaches SepProp ptsTo
  ptsToUninit regsOwn sepConj_mono_left sepConj_mono_right)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement ObjDataAtom RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  cst16_off25a0Atom cst16_off25a0AtomId cst16_off25b0Atom cst16_off25b0AtomId
  cst16_off25c0Atom cst16_off25c0AtomId cst16_off25d0Atom cst16_off25d0AtomId
  cst16_off25e0Atom cst16_off25e0AtomId cst16_off25f0Atom cst16_off25f0AtomId
  cst16_off2600Atom cst16_off2600AtomId cst16_off2610Atom cst16_off2610AtomId
  cst16_off2620Atom cst16_off2620AtomId cst16_off2630Atom cst16_off2630AtomId
  cst16_off2640Atom cst16_off2640AtomId cst16_off2650Atom cst16_off2650AtomId
  cst16_off2660Atom cst16_off2660AtomId cst16_off2670Atom cst16_off2670AtomId
  cst16_off2680Atom cst16_off2680AtomId cst16_off2690Atom cst16_off2690AtomId
  cst16_off26a0Atom cst16_off26a0AtomId cst16_off26b0Atom cst16_off26b0AtomId
  cst16_off26c0Atom cst16_off26c0AtomId cst16_off26d0Atom cst16_off26d0AtomId
  cst16_off26e0Atom cst16_off26e0AtomId cst16_off26f0Atom cst16_off26f0AtomId
  cst16_off2700Atom cst16_off2700AtomId cst16_off2710Atom cst16_off2710AtomId
  lanon_20fd3809e27370e8d94213001821c248_0AtomId
  libcrux_ml_kem_cst16_off460Atom libcrux_ml_kem_cst16_off470Atom
  libcrux_ml_kem_cst16_off480Atom libcrux_ml_kem_cst16_off490Atom
  libcrux_ml_kem_cst16_off4a0Atom libcrux_ml_kem_cst16_off4b0Atom
  libcrux_ml_kem_cst16_off4c0Atom libcrux_ml_kem_cst16_off4d0Atom
  libcrux_ml_kem_cst16_off4e0Atom libcrux_ml_kem_cst16_off4f0Atom
  libcrux_ml_kem_cst16_off500Atom libcrux_ml_kem_cst16_off510Atom
  libcrux_ml_kem_cst16_off520Atom libcrux_ml_kem_cst16_off530Atom
  libcrux_ml_kem_cst16_off540Atom libcrux_ml_kem_cst16_off550Atom
  libcrux_ml_kem_cst16_off560Atom libcrux_ml_kem_cst16_off570Atom
  libcrux_ml_kem_cst16_off580Atom libcrux_ml_kem_cst16_off590Atom
  libcrux_ml_kem_cst16_off5a0Atom libcrux_ml_kem_cst16_off5b0Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom zetaAtom uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (
  KyberEncapsRodataCtx cst16_off2700_word128 cst16_off2710_word128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom0 (EncBinomConsts)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (
  oct_128_ptsTo rw_sep_at forget_ptsTo_at
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1 (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
  checkSubCodeAtom codeAtomLoaded_subAtom roDataAtomLoaded_shiftAtomPl_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdE0 (encCbd2CstSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR1 (
  ctx_encNeon ctx_rodata merge_uninit_sp
)

/-! ## 1. Sub-Atom & `.rodata` Projections (`+0x3ec8 .. +0x4154`) -/

@[expose] def encRhatSetupAtom : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := 5115 }
    align := 4
    bytes := kyber_slice_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
      0x3ec8 0x28c
    relocs := [
      { offset := 0x004, kind := .adrpHi21, target := .atom cst16_off25e0AtomId 0, addend := 0 },
      { offset := 0x008, kind := .adrpHi21, target := .atom cst16_off2630AtomId 0, addend := 0 },
      { offset := 0x00c, kind := .adrpHi21, target := .atom cst16_off2650AtomId 0, addend := 0 },
      { offset := 0x010, kind := .adrpHi21, target := .atom cst16_off2660AtomId 0, addend := 0 },
      { offset := 0x014, kind := .adrpHi21, target := .atom cst16_off2670AtomId 0, addend := 0 },
      { offset := 0x020, kind := .adrpHi21, target := .atom cst16_off2680AtomId 0, addend := 0 },
      { offset := 0x024, kind := .adrpHi21, target := .atom cst16_off2690AtomId 0, addend := 0 },
      { offset := 0x02c, kind := .adrpHi21, target := .atom cst16_off26a0AtomId 0, addend := 0 },
      { offset := 0x038, kind := .adrpHi21, target := .atom cst16_off26b0AtomId 0, addend := 0 },
      { offset := 0x050, kind := .adrpHi21, target := .atom cst16_off26c0AtomId 0, addend := 0 },
      { offset := 0x068, kind := .adrpHi21, target := .atom cst16_off26d0AtomId 0, addend := 0 },
      { offset := 0x08c, kind := .adrpHi21, target := .atom cst16_off26e0AtomId 0, addend := 0 },
      { offset := 0x098, kind := .adrpHi21, target := .atom cst16_off25a0AtomId 0, addend := 0 },
      { offset := 0x0a4, kind := .adrpHi21, target := .atom cst16_off26f0AtomId 0, addend := 0 },
      { offset := 0x0b0, kind := .ldst128Lo12, target := .atom cst16_off25a0AtomId 0, addend := 0 },
      { offset := 0x0bc, kind := .adrpHi21, target := .atom cst16_off2700AtomId 0, addend := 0 },
      { offset := 0x0c8, kind := .adrpHi21, target := .atom cst16_off25b0AtomId 0, addend := 0 },
      { offset := 0x0d4, kind := .adrpHi21, target := .atom cst16_off25c0AtomId 0, addend := 0 },
      { offset := 0x0e0, kind := .adrpHi21, target := .atom cst16_off25d0AtomId 0, addend := 0 },
      { offset := 0x0ec, kind := .adrpHi21, target := .atom cst16_off25f0AtomId 0, addend := 0 },
      { offset := 0x0f8, kind := .adrpHi21, target := .atom cst16_off2600AtomId 0, addend := 0 },
      { offset := 0x104, kind := .adrpHi21, target := .atom cst16_off2610AtomId 0, addend := 0 },
      { offset := 0x110, kind := .adrpHi21, target := .atom cst16_off2620AtomId 0, addend := 0 },
      { offset := 0x11c, kind := .adrpHi21, target := .atom cst16_off2640AtomId 0, addend := 0 },
      { offset := 0x124, kind := .ldst128Lo12, target := .atom cst16_off25e0AtomId 0, addend := 0 },
      { offset := 0x13c, kind := .ldst128Lo12, target := .atom cst16_off2630AtomId 0, addend := 0 },
      { offset := 0x154, kind := .ldst128Lo12, target := .atom cst16_off2650AtomId 0, addend := 0 },
      { offset := 0x16c, kind := .ldst128Lo12, target := .atom cst16_off2660AtomId 0, addend := 0 },
      { offset := 0x184, kind := .ldst128Lo12, target := .atom cst16_off2670AtomId 0, addend := 0 },
      { offset := 0x18c, kind := .ldst128Lo12, target := .atom cst16_off2700AtomId 0, addend := 0 },
      { offset := 0x190, kind := .adrpHi21, target := .atom cst16_off2710AtomId 0, addend := 0 },
      { offset := 0x19c, kind := .ldst128Lo12, target := .atom cst16_off2680AtomId 0, addend := 0 },
      { offset := 0x1b4, kind := .ldst128Lo12, target := .atom cst16_off2690AtomId 0, addend := 0 },
      { offset := 0x1cc, kind := .ldst128Lo12, target := .atom cst16_off26a0AtomId 0, addend := 0 },
      { offset := 0x1d0, kind := .adrpHi21, target := .atom lanon_20fd3809e27370e8d94213001821c248_0AtomId 0, addend := 0 },
      { offset := 0x1d4, kind := .addLo12, target := .atom lanon_20fd3809e27370e8d94213001821c248_0AtomId 0, addend := 0 },
      { offset := 0x1dc, kind := .ldst128Lo12, target := .atom cst16_off25b0AtomId 0, addend := 0 },
      { offset := 0x1e4, kind := .ldst128Lo12, target := .atom cst16_off26b0AtomId 0, addend := 0 },
      { offset := 0x1ec, kind := .ldst128Lo12, target := .atom cst16_off25c0AtomId 0, addend := 0 },
      { offset := 0x1f0, kind := .ldst128Lo12, target := .atom cst16_off25d0AtomId 0, addend := 0 },
      { offset := 0x1fc, kind := .ldst128Lo12, target := .atom cst16_off26c0AtomId 0, addend := 0 },
      { offset := 0x204, kind := .ldst128Lo12, target := .atom cst16_off25f0AtomId 0, addend := 0 },
      { offset := 0x208, kind := .ldst128Lo12, target := .atom cst16_off2600AtomId 0, addend := 0 },
      { offset := 0x214, kind := .ldst128Lo12, target := .atom cst16_off26d0AtomId 0, addend := 0 },
      { offset := 0x21c, kind := .ldst128Lo12, target := .atom cst16_off2610AtomId 0, addend := 0 },
      { offset := 0x220, kind := .ldst128Lo12, target := .atom cst16_off2620AtomId 0, addend := 0 },
      { offset := 0x22c, kind := .ldst128Lo12, target := .atom cst16_off26e0AtomId 0, addend := 0 },
      { offset := 0x234, kind := .ldst128Lo12, target := .atom cst16_off2640AtomId 0, addend := 0 },
      { offset := 0x244, kind := .ldst128Lo12, target := .atom cst16_off26f0AtomId 0, addend := 0 },
      { offset := 0x258, kind := .ldst128Lo12, target := .atom cst16_off2710AtomId 0, addend := 0 }
    ] }

private theorem encRhatSetupAtom_ok :
    checkSubCodeAtom kyberEncapsNeonAtom encRhatSetupAtom 0x3ec8 = true := by decide +kernel

@[expose] def encRhatSetupRodataA (plSub : LinkPlacement) : SepProp :=
  RODataAtomLoaded cst16_off25a0Atom plSub ∗ RODataAtomLoaded cst16_off25e0Atom plSub

@[expose] def encRhatSetupRodataB (plSub : LinkPlacement) : SepProp :=
  RODataAtomLoaded cst16_off25b0Atom plSub ∗ RODataAtomLoaded cst16_off25c0Atom plSub ∗
  RODataAtomLoaded cst16_off25d0Atom plSub ∗ RODataAtomLoaded cst16_off25f0Atom plSub ∗
  RODataAtomLoaded cst16_off2600Atom plSub ∗ RODataAtomLoaded cst16_off2610Atom plSub ∗
  RODataAtomLoaded cst16_off2620Atom plSub ∗ RODataAtomLoaded cst16_off2630Atom plSub ∗
  RODataAtomLoaded cst16_off2640Atom plSub ∗ RODataAtomLoaded cst16_off2650Atom plSub ∗
  RODataAtomLoaded cst16_off2660Atom plSub ∗ RODataAtomLoaded cst16_off2670Atom plSub ∗
  RODataAtomLoaded cst16_off2680Atom plSub ∗ RODataAtomLoaded cst16_off2690Atom plSub ∗
  RODataAtomLoaded cst16_off26a0Atom plSub ∗ RODataAtomLoaded cst16_off26b0Atom plSub ∗
  RODataAtomLoaded cst16_off26c0Atom plSub ∗ RODataAtomLoaded cst16_off26d0Atom plSub ∗
  RODataAtomLoaded cst16_off26e0Atom plSub ∗ RODataAtomLoaded cst16_off26f0Atom plSub ∗
  RODataAtomLoaded cst16_off2700Atom plSub ∗ RODataAtomLoaded cst16_off2710Atom plSub

instance instSepPersistentEncRhatSetupRodataA (plSub : LinkPlacement) :
    AtomSep.SepPersistent (encRhatSetupRodataA plSub) := by
  unfold encRhatSetupRodataA; infer_instance

instance instSepPersistentEncRhatSetupRodataB (plSub : LinkPlacement) :
    AtomSep.SepPersistent (encRhatSetupRodataB plSub) := by
  unfold encRhatSetupRodataB; infer_instance

private theorem rodata_rhat_setup_sub (pl : LinkPlacement) :
    KyberEncapsRodataCtx pl ⊢
      encRhatSetupRodataA (shiftAtomPl pl kyberEncapsNeonAtom.id encRhatSetupAtom.id 0x3ec8) ∗
        encRhatSetupRodataB (shiftAtomPl pl kyberEncapsNeonAtom.id encRhatSetupAtom.id 0x3ec8) := by
  unfold encRhatSetupRodataA encRhatSetupRodataB
  rw [roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off25a0Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off25b0Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off25c0Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off25d0Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off25e0Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off25f0Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2600Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2610Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2620Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2630Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2640Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2650Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2660Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2670Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2680Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2690Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off26a0Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off26b0Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off26c0Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off26d0Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off26e0Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off26f0Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2700Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2710Atom)]
  unfold KyberEncapsRodataCtx
  sep_cancel

private theorem encCbd2CstSlots_eq_encAtoms (sp : BitVec 64) :
    encCbd2CstSlots sp =
      (ptsTo (sp + 0x850#64) .full (leBytes128 (word128OfBytesLE cst16_off26f0Atom.bytes 0)) ∗
       ptsTo (sp + 0x860#64) .full (leBytes128 (word128OfBytesLE cst16_off26e0Atom.bytes 0)) ∗
       ptsTo (sp + 0x870#64) .full (leBytes128 (word128OfBytesLE cst16_off26d0Atom.bytes 0)) ∗
       ptsTo (sp + 0x880#64) .full (leBytes128 (word128OfBytesLE cst16_off26c0Atom.bytes 0)) ∗
       ptsTo (sp + 0x890#64) .full (leBytes128 (word128OfBytesLE cst16_off26b0Atom.bytes 0)) ∗
       ptsTo (sp + 0x8a0#64) .full (leBytes128 (word128OfBytesLE cst16_off26a0Atom.bytes 0)) ∗
       ptsTo (sp + 0x8b0#64) .full (leBytes128 (word128OfBytesLE cst16_off2690Atom.bytes 0)) ∗
       ptsTo (sp + 0x8c0#64) .full (leBytes128 (word128OfBytesLE cst16_off2680Atom.bytes 0)) ∗
       ptsTo (sp + 0x8d0#64) .full (leBytes128 (word128OfBytesLE cst16_off2670Atom.bytes 0)) ∗
       ptsTo (sp + 0x8e0#64) .full (leBytes128 (word128OfBytesLE cst16_off2660Atom.bytes 0)) ∗
       ptsTo (sp + 0x8f0#64) .full (leBytes128 (word128OfBytesLE cst16_off2650Atom.bytes 0)) ∗
       ptsTo (sp + 0x900#64) .full (leBytes128 (word128OfBytesLE cst16_off2640Atom.bytes 0)) ∗
       ptsTo (sp + 0x910#64) .full (leBytes128 (word128OfBytesLE cst16_off2630Atom.bytes 0)) ∗
       ptsTo (sp + 0x920#64) .full (leBytes128 (word128OfBytesLE cst16_off2620Atom.bytes 0)) ∗
       ptsTo (sp + 0x930#64) .full (leBytes128 (word128OfBytesLE cst16_off2610Atom.bytes 0)) ∗
       ptsTo (sp + 0x940#64) .full (leBytes128 (word128OfBytesLE cst16_off25e0Atom.bytes 0)) ∗
       ptsTo (sp + 0x950#64) .full (leBytes128 (word128OfBytesLE cst16_off25d0Atom.bytes 0)) ∗
       ptsTo (sp + 0x960#64) .full (leBytes128 (word128OfBytesLE cst16_off25c0Atom.bytes 0)) ∗
       ptsTo (sp + 0x970#64) .full (leBytes128 (word128OfBytesLE cst16_off25b0Atom.bytes 0)) ∗
       ptsTo (sp + 0x980#64) .full (leBytes128 (word128OfBytesLE cst16_off25a0Atom.bytes 0)) ∗
       ptsTo (sp + 0x990#64) .full (leBytes128 (word128OfBytesLE cst16_off2600Atom.bytes 0)) ∗
       ptsTo (sp + 0x9a0#64) .full (leBytes128 (word128OfBytesLE cst16_off25f0Atom.bytes 0))) := by
  dsimp only [encCbd2CstSlots, AutoCbdEngine.cbd2CstSlotsEnc]
  have hw (a b : ObjDataAtom)
      (h : word128OfBytesLE a.bytes 0 = word128OfBytesLE b.bytes 0 := by decide +kernel) := h
  rw [hw libcrux_ml_kem_cst16_off5b0Atom cst16_off26f0Atom,
      hw libcrux_ml_kem_cst16_off5a0Atom cst16_off26e0Atom,
      hw libcrux_ml_kem_cst16_off590Atom cst16_off26d0Atom,
      hw libcrux_ml_kem_cst16_off580Atom cst16_off26c0Atom,
      hw libcrux_ml_kem_cst16_off570Atom cst16_off26b0Atom,
      hw libcrux_ml_kem_cst16_off560Atom cst16_off26a0Atom,
      hw libcrux_ml_kem_cst16_off550Atom cst16_off2690Atom,
      hw libcrux_ml_kem_cst16_off540Atom cst16_off2680Atom,
      hw libcrux_ml_kem_cst16_off530Atom cst16_off2670Atom,
      hw libcrux_ml_kem_cst16_off520Atom cst16_off2660Atom,
      hw libcrux_ml_kem_cst16_off510Atom cst16_off2650Atom,
      hw libcrux_ml_kem_cst16_off500Atom cst16_off2640Atom,
      hw libcrux_ml_kem_cst16_off4f0Atom cst16_off2630Atom,
      hw libcrux_ml_kem_cst16_off4e0Atom cst16_off2620Atom,
      hw libcrux_ml_kem_cst16_off4d0Atom cst16_off2610Atom,
      hw libcrux_ml_kem_cst16_off4a0Atom cst16_off25e0Atom,
      hw libcrux_ml_kem_cst16_off490Atom cst16_off25d0Atom,
      hw libcrux_ml_kem_cst16_off480Atom cst16_off25c0Atom,
      hw libcrux_ml_kem_cst16_off470Atom cst16_off25b0Atom,
      hw libcrux_ml_kem_cst16_off460Atom cst16_off25a0Atom,
      hw libcrux_ml_kem_cst16_off4c0Atom cst16_off2600Atom,
      hw libcrux_ml_kem_cst16_off4b0Atom cst16_off25f0Atom]

private theorem hz_ne_rhat_setup (pl : LinkPlacement) :
    (shiftAtomPl pl kyberEncapsNeonAtom.id encRhatSetupAtom.id 0x3ec8).atomAddr zetaAtom.id =
      pl.atomAddr zetaAtom.id :=
  shiftAtomPl_atomAddr_ne pl kyberEncapsNeonAtom.id encRhatSetupAtom.id zetaAtom.id 0x3ec8

/-! ## 2. Two-Half Stepping (`0x000 -> 0x134` & `0x134 -> 0x28c`) -/

@[expose] def RhatSetupMidRegs (plSub : LinkPlacement) (sp : BitVec 64)
    (prf1 prf2 prf3 : List (BitVec 8)) (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧
  rb.x0 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2630AtomId) ∧
  rb.x1 = sp + 0x7000#64 ∧
  rb.x2 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2640AtomId) ∧
  rb.x3 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2650AtomId) ∧
  rb.x4 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2660AtomId) ∧
  rb.x5 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2670AtomId) ∧
  rb.x6 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2680AtomId) ∧
  rb.x7 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2690AtomId) ∧
  rb.x8 = sp + 0x60d0#64 ∧
  rb.x9 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2700AtomId) ∧
  rb.x10 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off25b0AtomId) ∧
  rb.x11 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off25c0AtomId) ∧
  rb.x12 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off25d0AtomId) ∧
  rb.x14 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off25f0AtomId) ∧
  rb.x15 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2600AtomId) ∧
  rb.x16 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2610AtomId) ∧
  rb.x18 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2620AtomId) ∧
  rb.x19 = sp + 0x3250#64 ∧
  rb.x20 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off26a0AtomId) ∧
  rb.x21 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off26b0AtomId) ∧
  rb.x22 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off26c0AtomId) ∧
  rb.x23 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off26d0AtomId) ∧
  rb.x24 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off26e0AtomId) ∧
  rb.x25 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off26f0AtomId) ∧
  rb.x29 = sp + 0x8120#64 ∧
  rb.simd.v0 = word128OfBytesLE cst16_off25e0Atom.bytes 0 ∧
  rb.simd.v1 = word128OfBytesLE prf1 96 ∧
  rb.simd.v2 = word128OfBytesLE prf3 32 ∧
  rb.simd.v3 = word128OfBytesLE prf2 112 ∧
  rb.simd.v4 = word128OfBytesLE prf2 80 ∧
  rb.simd.v8 = word128OfBytesLE cst16_off25a0Atom.bytes 0

section RhatSetup
attribute [local irreducible]
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  Kyber1024LoadedCtx encCbd2CstSlots

private theorem step_enc_rhat_setup_a {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {prf0 prf1 prf2 prf3 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp) (hx19 : rb.x19 = sp + 0x3250#64)
    (hx23 : rb.x23 = sp + 0x60c0#64) (hx29 : rb.x29 = sp + 0x8120#64)
    (hp0 : prf0.length = 128) (hp1 : prf1.length = 128)
    (hp2 : prf2.length = 128) (hp3 : prf3.length = 128)
    (hcont : ∀ rbMid : MachineRegs,
      RhatSetupMidRegs plSub sp prf1 prf2 prf3 rbMid →
      Reaches onExit (plSub.atomAddr encRhatSetupAtom.id + 0x134#64)
        (CodeAtomLoaded encRhatSetupAtom plSub ∗ encRhatSetupRodataA plSub ∗ regsOwn rbMid ∗
          ptsTo (sp + 0x70e0#64) .full prf0 ∗
          ptsTo (sp + 0x7160#64) .full (leBytes128 (word128OfBytesLE prf1 0)) ∗
          ptsTo (sp + 0x7170#64) .full (leBytes128 (word128OfBytesLE prf1 16)) ∗
          ptsTo (sp + 0x7180#64) .full (leBytes128 (word128OfBytesLE prf1 32)) ∗
          ptsTo (sp + 0x7190#64) .full (leBytes128 (word128OfBytesLE prf1 48)) ∗
          ptsTo (sp + 0x71a0#64) .full (leBytes128 (word128OfBytesLE prf1 64)) ∗
          ptsTo (sp + 0x71b0#64) .full (leBytes128 (word128OfBytesLE prf1 80)) ∗
          ptsToUninit (sp + 0x71c0#64) 16 ∗
          ptsTo (sp + 0x71d0#64) .full (leBytes128 (word128OfBytesLE prf1 112)) ∗
          ptsTo (sp + 0x71e0#64) .full (leBytes128 (word128OfBytesLE prf2 0)) ∗
          ptsTo (sp + 0x71f0#64) .full (leBytes128 (word128OfBytesLE prf2 16)) ∗
          ptsTo (sp + 0x7200#64) .full (leBytes128 (word128OfBytesLE prf2 32)) ∗
          ptsTo (sp + 0x7210#64) .full (leBytes128 (word128OfBytesLE prf2 48)) ∗
          ptsTo (sp + 0x7220#64) .full (leBytes128 (word128OfBytesLE prf2 64)) ∗
          ptsToUninit (sp + 0x7230#64) 16 ∗
          ptsTo (sp + 0x7240#64) .full (leBytes128 (word128OfBytesLE prf2 96)) ∗
          ptsToUninit (sp + 0x7250#64) 16 ∗
          ptsTo (sp + 0x7260#64) .full (leBytes128 (word128OfBytesLE prf3 0)) ∗
          ptsToUninit (sp + 0x7270#64) 16 ∗ ptsToUninit (sp + 0x7280#64) 16 ∗
          ptsToUninit (sp + 0x7290#64) 16 ∗
          ptsTo (sp + 0x72a0#64) .full (leBytes128 (word128OfBytesLE prf3 64)) ∗
          ptsToUninit (sp + 0x72b0#64) 16 ∗ ptsToUninit (sp + 0x72c0#64) 16 ∗
          ptsToUninit (sp + 0x72d0#64) 16 ∗
          ptsTo (sp + 0x3250#64) .full prf3 ∗
          ptsTo (sp + 0x7ae0#64) .full prf2 ∗
          ptsTo (sp + 0x7cf0#64) .full prf0 ∗
          ptsTo (sp + 0x7e50#64) .full prf1 ∗ R) post) :
    Reaches onExit (plSub.atomAddr encRhatSetupAtom.id + 0#64)
      (CodeAtomLoaded encRhatSetupAtom plSub ∗ encRhatSetupRodataA plSub ∗ regsOwn rb ∗
        ptsToUninit (sp + 0x70e0#64) 0x200 ∗
        ptsTo (sp + 0x3250#64) .full prf3 ∗
        ptsTo (sp + 0x7ae0#64) .full prf2 ∗
        ptsTo (sp + 0x7cf0#64) .full prf0 ∗
        ptsTo (sp + 0x7e50#64) .full prf1 ∗ R) post := by
  have _ := hsp_al
  rw [ptsToUninit_eq_uninitSlots sp 0x70e0 16 32 (by decide),
      oct_128_ptsTo sp 0x3250 .full hp3,
      oct_128_ptsTo sp 0x7cf0 .full hp0, oct_128_ptsTo sp 0x7e50 .full hp1,
      oct_128_ptsTo sp 0x7ae0 .full hp2]
  dsimp only [uninitSlots, encRhatSetupRodataA, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  simp only [AtomSep.sepConj_emp, AtomSep.sepConj_assoc]
  rw [show rb = { rb with
        sp := sp, x19 := sp + 0x3250#64, x23 := sp + 0x60c0#64, x29 := sp + 0x8120#64 }
      by cases rb; simp_all]
  ntt768_chunk_steps (chunk := 32, maxChunks := 4) to 0x134
  refine bind_regs_code fun rbMid hrbMid => ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x70e0 .full hp0).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x3250 .full hp3).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x7cf0 .full hp0).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x7e50 .full hp1).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x7ae0 .full hp2).symm ?_
  have hmid : RhatSetupMidRegs plSub sp prf1 prf2 prf3 rbMid := by
    rw [hrbMid]; unfold RhatSetupMidRegs; dsimp only
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    change (sp + 0x60c0#64) + 0x10#64 = _
    rw [BitVec.add_assoc]; rfl
  exact Reaches.mono_pre (by dsimp only [encRhatSetupRodataA]; sep_perm) (hcont rbMid hmid)

private theorem step_enc_rhat_setup_b {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rbMid : MachineRegs) {sp : BitVec 64} {prf1 prf2 prf3 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : sp.toNat % 16 = 0)
    (hmid : RhatSetupMidRegs plSub sp prf1 prf2 prf3 rbMid)
    (hp1 : prf1.length = 128) (hp2 : prf2.length = 128) (hp3 : prf3.length = 128)
    (hcont : ∀ rbOut : MachineRegs,
      EncBinomConsts rbOut →
      rbOut.sp = sp → rbOut.x1 = sp + 0x70e0#64 → rbOut.x8 = sp + 0x60d0#64 →
      rbOut.x17 = 0#64 → rbOut.x19 = sp + 0x3250#64 →
      rbOut.x20 = plSub.atomAddr zetaAtom.id → rbOut.x29 = sp + 0x8120#64 →
      Reaches onExit (plSub.atomAddr encRhatSetupAtom.id + 0x28c#64)
        (CodeAtomLoaded encRhatSetupAtom plSub ∗ encRhatSetupRodataB plSub ∗ regsOwn rbOut ∗
          ptsTo (sp + 0x6a0#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗
          ptsTo (sp + 0x6b0#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
          encCbd2CstSlots sp ∗
          ptsTo (sp + 0x3250#64) .full prf3 ∗
          ptsTo (sp + 0x7160#64) .full prf1 ∗
          ptsTo (sp + 0x71e0#64) .full prf2 ∗
          ptsTo (sp + 0x7260#64) .full prf3 ∗ R) post) :
    Reaches onExit (plSub.atomAddr encRhatSetupAtom.id + 0x134#64)
      (CodeAtomLoaded encRhatSetupAtom plSub ∗ encRhatSetupRodataB plSub ∗ regsOwn rbMid ∗
        ptsToUninit (sp + 0x6a0#64) 16 ∗ ptsToUninit (sp + 0x6b0#64) 16 ∗
        ptsToUninit (sp + 0x850#64) 0x160 ∗
        ptsTo (sp + 0x3250#64) .full prf3 ∗
        ptsTo (sp + 0x7160#64) .full (leBytes128 (word128OfBytesLE prf1 0)) ∗
        ptsTo (sp + 0x7170#64) .full (leBytes128 (word128OfBytesLE prf1 16)) ∗
        ptsTo (sp + 0x7180#64) .full (leBytes128 (word128OfBytesLE prf1 32)) ∗
        ptsTo (sp + 0x7190#64) .full (leBytes128 (word128OfBytesLE prf1 48)) ∗
        ptsTo (sp + 0x71a0#64) .full (leBytes128 (word128OfBytesLE prf1 64)) ∗
        ptsTo (sp + 0x71b0#64) .full (leBytes128 (word128OfBytesLE prf1 80)) ∗
        ptsToUninit (sp + 0x71c0#64) 16 ∗
        ptsTo (sp + 0x71d0#64) .full (leBytes128 (word128OfBytesLE prf1 112)) ∗
        ptsTo (sp + 0x71e0#64) .full (leBytes128 (word128OfBytesLE prf2 0)) ∗
        ptsTo (sp + 0x71f0#64) .full (leBytes128 (word128OfBytesLE prf2 16)) ∗
        ptsTo (sp + 0x7200#64) .full (leBytes128 (word128OfBytesLE prf2 32)) ∗
        ptsTo (sp + 0x7210#64) .full (leBytes128 (word128OfBytesLE prf2 48)) ∗
        ptsTo (sp + 0x7220#64) .full (leBytes128 (word128OfBytesLE prf2 64)) ∗
        ptsToUninit (sp + 0x7230#64) 16 ∗
        ptsTo (sp + 0x7240#64) .full (leBytes128 (word128OfBytesLE prf2 96)) ∗
        ptsToUninit (sp + 0x7250#64) 16 ∗
        ptsTo (sp + 0x7260#64) .full (leBytes128 (word128OfBytesLE prf3 0)) ∗
        ptsToUninit (sp + 0x7270#64) 16 ∗ ptsToUninit (sp + 0x7280#64) 16 ∗
        ptsToUninit (sp + 0x7290#64) 16 ∗
        ptsTo (sp + 0x72a0#64) .full (leBytes128 (word128OfBytesLE prf3 64)) ∗
        ptsToUninit (sp + 0x72b0#64) 16 ∗ ptsToUninit (sp + 0x72c0#64) 16 ∗
        ptsToUninit (sp + 0x72d0#64) 16 ∗ R) post := by
  have _ := hsp_al
  rcases hmid with ⟨hsp, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12,
    hx14, hx15, hx16, hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx29,
    hv0, hv1, hv2, hv3, hv4, hv8⟩
  rw [ptsToUninit_eq_uninitSlots sp 0x850 16 22 (by decide), oct_128_ptsTo sp 0x3250 .full hp3]
  dsimp only [uninitSlots, encRhatSetupRodataB, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  simp only [AtomSep.sepConj_emp, AtomSep.sepConj_assoc]
  cases rbMid with
  | mk rx0 rx1 rx2 rx3 rx4 rx5 rx6 rx7 rx8 rx9 rx10 rx11 rx12 rx13 rx14 rx15
       rx16 rx17 rx18 rx19 rx20 rx21 rx22 rx23 rx24 rx25 rx26 rx27 rx28 rx29 rx30 rsp pstate fpsr simd =>
  cases simd with
  | mk rv0 rv1 rv2 rv3 rv4 rv5 rv6 rv7 rv8 rv9 rv10 rv11 rv12 rv13 rv14 rv15
       rv16 rv17 rv18 rv19 rv20 rv21 rv22 rv23 rv24 rv25 rv26 rv27 rv28 rv29 rv30 rv31 =>
  dsimp only at hsp hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hx14 hx15 hx16 ⊢
  dsimp only at hx18 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx29 hv0 hv1 hv2 hv3 hv4 hv8 ⊢
  subst rsp; subst rx0; subst rx1; subst rx2; subst rx3; subst rx4; subst rx5; subst rx6
  subst rx7; subst rx8; subst rx9; subst rx10; subst rx11; subst rx12; subst rx14; subst rx15
  subst rx16; subst rx18; subst rx19; subst rx20; subst rx21; subst rx22; subst rx23; subst rx24
  subst rx25; subst rx29; subst rv0; subst rv1; subst rv2; subst rv3; subst rv4; subst rv8
  ntt768_chunk_steps (chunk := 32, maxChunks := 4) to 0x28c
  refine bind_regs_code fun rbOut hrbOut => ?_
  rw [cst16_off2710_word128, cst16_off2700_word128]
  refine rw_sep_at (oct_128_ptsTo sp 0x7160 .full hp1).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x71e0 .full hp2).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x7260 .full hp3).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x3250 .full hp3).symm ?_
  refine rw_sep_at (encCbd2CstSlots_eq_encAtoms sp).symm ?_
  have hcst : EncBinomConsts rbOut := by
    rw [hrbOut]; unfold EncBinomConsts; dsimp only
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩
  have hx1_out : rbOut.x1 = sp + 0x70e0#64 := by
    rw [hrbOut]; change (sp + 0x7000#64) + 0xe0#64 = _; rw [BitVec.add_assoc]; rfl
  have hx20_out : rbOut.x20 = plSub.atomAddr zetaAtom.id := by
    rw [hrbOut]; rfl
  exact Reaches.mono_pre (by dsimp only [encRhatSetupRodataB]; sep_perm)
    (hcont rbOut hcst (by rw [hrbOut]) hx1_out (by rw [hrbOut]) (by rw [hrbOut])
      (by rw [hrbOut]) hx20_out (by rw [hrbOut]))

theorem step_enc_rhat_setup {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {prf0 prf1 prf2 prf3 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp) (hx19 : rb.x19 = sp + 0x3250#64)
    (hx23 : rb.x23 = sp + 0x60c0#64) (hx29 : rb.x29 = sp + 0x8120#64)
    (hp0 : prf0.length = 128) (hp1 : prf1.length = 128)
    (hp2 : prf2.length = 128) (hp3 : prf3.length = 128)
    (hcont : ∀ rbOut : MachineRegs,
      EncBinomConsts rbOut →
      rbOut.sp = sp → rbOut.x1 = sp + 0x70e0#64 → rbOut.x8 = sp + 0x60d0#64 →
      rbOut.x17 = 0#64 → rbOut.x19 = sp + 0x3250#64 →
      rbOut.x20 = pl.atomAddr zetaAtom.id → rbOut.x29 = sp + 0x8120#64 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x4154#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗
          ptsTo (sp + 0x6a0#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗
          ptsTo (sp + 0x6b0#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
          encCbd2CstSlots sp ∗
          ptsToUninit (sp + 0x3250#64) 0x200 ∗
          ptsTo (sp + 0x70e0#64) .full prf0 ∗ ptsTo (sp + 0x7160#64) .full prf1 ∗
          ptsTo (sp + 0x71e0#64) .full prf2 ∗ ptsTo (sp + 0x7260#64) .full prf3 ∗
          ptsToUninit (sp + 0x72e0#64) 0xe00 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3ec8#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        ptsToUninit (sp + 0x6a0#64) 16 ∗ ptsToUninit (sp + 0x6b0#64) 16 ∗
        ptsToUninit (sp + 0x850#64) 0x160 ∗
        ptsTo (sp + 0x3250#64) .full prf3 ∗ ptsToUninit (sp + 0x32d0#64) 0x180 ∗
        ptsToUninit (sp + 0x70e0#64) 0x200 ∗ ptsToUninit (sp + 0x72e0#64) 0x800 ∗
        ptsTo (sp + 0x7ae0#64) .full prf2 ∗ ptsToUninit (sp + 0x7b60#64) 0x190 ∗
        ptsTo (sp + 0x7cf0#64) .full prf0 ∗ ptsToUninit (sp + 0x7d70#64) 0xe0 ∗
        ptsTo (sp + 0x7e50#64) .full prf1 ∗ ptsToUninit (sp + 0x7ed0#64) 0x210 ∗ R) post := by
  let plSub := shiftAtomPl pl kyberEncapsNeonAtom.id encRhatSetupAtom.id 0x3ec8
  have hc := AtomSep.extract_pers ((ctx_encNeon pl).trans (codeAtomLoaded_subAtom encRhatSetupAtom_ok))
  have hr := AtomSep.extract_pers ((ctx_rodata pl).trans (rodata_rhat_setup_sub pl))
  have hpers : Kyber1024LoadedCtx pl ⊢
      CodeAtomLoaded encRhatSetupAtom plSub ∗ encRhatSetupRodataA plSub ∗
        encRhatSetupRodataB plSub ∗ Kyber1024LoadedCtx pl := by
    dsimp only [plSub]; refine Entails.trans hc (Entails.trans (sepConj_mono_right _ hr) ?_); sep_perm
  have hpc_in : pl.atomAddr kyberEncapsNeonAtom.id + 0x3ec8#64 =
      plSub.atomAddr encRhatSetupAtom.id + 0#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]
  rw [hpc_in]
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_left _ hpers) (by sep_cancel; exact Entails.refl _))
    (step_enc_rhat_setup_a rb hsp_al hrb_sp hx19 hx23 hx29 hp0 hp1 hp2 hp3 fun rbMid hmid => ?_)
  refine Reaches.mono_pre
    (AtomSep.sepConj_mono_right (CodeAtomLoaded encRhatSetupAtom plSub)
      (AtomSep.sepConj_elim_right (encRhatSetupRodataA plSub) _)) ?_
  refine forget_ptsTo_at (addr := sp + 0x7ae0#64) (bs := prf2) ?_
  refine forget_ptsTo_at (addr := sp + 0x7cf0#64) (bs := prf0) ?_
  refine forget_ptsTo_at (addr := sp + 0x7e50#64) (bs := prf1) ?_
  rw [hp2, hp0, hp1]
  refine merge_uninit_sp sp 0x7e50 128 0x210 0x7ed0 0x290 rfl rfl (by decide) ?_
  refine merge_uninit_sp sp 0x7d70 0xe0 0x290 0x7e50 0x370 rfl rfl (by decide) ?_
  refine merge_uninit_sp sp 0x7cf0 128 0x370 0x7d70 0x3f0 rfl rfl (by decide) ?_
  refine merge_uninit_sp sp 0x7b60 0x190 0x3f0 0x7cf0 0x580 rfl rfl (by decide) ?_
  refine merge_uninit_sp sp 0x7ae0 128 0x580 0x7b60 0x600 rfl rfl (by decide) ?_
  refine merge_uninit_sp sp 0x72e0 0x800 0x600 0x7ae0 0xe00 rfl rfl (by decide) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_rhat_setup_b rbMid hsp_al hmid hp1 hp2 hp3
      fun rbOut hcst hsp' hx1' hx8' hx17' hx19' hx20' hx29' => ?_)
  have hpc_out : plSub.atomAddr encRhatSetupAtom.id + 0x28c#64 =
      pl.atomAddr kyberEncapsNeonAtom.id + 0x4154#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]
    exact AtomSep.atomAddr_add_off_add (pl.atomAddr kyberEncapsNeonAtom.id) 0x3ec8 0x28c
  rw [hpc_out]
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right (CodeAtomLoaded encRhatSetupAtom plSub) _) ?_
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right (encRhatSetupRodataB plSub) _) ?_
  refine forget_ptsTo_at (addr := sp + 0x3250#64) (bs := prf3) ?_
  rw [hp3]
  refine merge_uninit_sp sp 0x3250 128 0x180 0x32d0 0x200 rfl rfl (by decide) ?_
  exact Reaches.mono_pre (by sep_perm)
    (hcont rbOut hcst hsp' hx1' hx8' hx17' hx19' (hx20'.trans (hz_ne_rhat_setup pl)) hx29')

end RhatSetup

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR2
