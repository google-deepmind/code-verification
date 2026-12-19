/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDeserS0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt1a
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0

/-!
# Kyber-1024 Decaps `SHA3-512(m' || hPk)` & `SHAKE-256(z || ct)` Pipeline (`KyberDecapsDecrypt1`)

Proves `step_decaps_hashes` (`kyberDecapsNeonAtom` `+0x3990 .. +0x3c04`): scatters
`decMsgSpillBytes m'` (`128` B at `spF`), invokes `keccak2_72_06` (`SHA3-512(m' || hPk)`) and
`keccak2_136_1f` (`SHAKE-256(z || ct)`), and zeroes `[spF + 0x38e0 .. 0x6100)` for `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt1

open Arm64 (leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac MachineRegs Reaches SepProp StackBelow
  ptsTo ptsTo_append ptsTo_split_three_eq ptsToUninit regsOwn
)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (sha3_512List shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  sha3_512List_length shake256List_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_72_06Atom keccak2_136_1fAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts keccakSlicePairBytes
  keccak2_72_06SingleSpec keccak2_72_06SingleSpec_frameX30
  keccak2_136_1fSingleSpec keccak2_136_1fSingleSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
  uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (
  Kyber1024Placement Kyber1024LoadedCtx
  kyberCtx_keccak2_72_06_single_ok kyberCtx_keccak2_136_1f_single_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (
  bind_regs with_subAtom step_call26_kyber
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (
  uninit_split_at ptsTo_merge_at reaches_demote_ptsTo keccak_desc_merge
  leBytes128_pair_32 leBytes128_slice16_pair_take32 leBytes128_slice16_pair_drop32
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDeserS0 (
  sp_off_va call_memset_zero call_memset_demote call_memcpy_keep
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0a (decMsgSpillBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt1a (
  decSpillB0 decSpillB1 decSpillB2 decSpillB3
  decU8B0 decU8B1 decU8B2 decU8B3 decSpill_fold decU8_fold
  segDecHashB0 segDecHashB1 segDecHashB2 segDecHashB3
  subslice_decHashB0 subslice_decHashB1 subslice_decHashB2 subslice_decHashB3
  step_dec_hashB0 step_dec_hashB1 step_dec_hashB2 step_dec_hashB3
)

/-! ## 1. Segments `C..F` (`+0x3b44 .. +0x3c00`) -/

@[expose] def segDecHashC : CodeAtom := subAtom 5224 (kyber_slice_bytes% kyberDecapsNeonAtom 0x3b44 0x002c)
@[expose] def segDecHashD : CodeAtom := subAtom 5225 (kyber_slice_bytes% kyberDecapsNeonAtom 0x3b74 0x0020)
@[expose] def segDecHashE : CodeAtom := subAtom 5226 (kyber_slice_bytes% kyberDecapsNeonAtom 0x3b98 0x0048)
@[expose] def segDecHashF : CodeAtom := subAtom 5227 (kyber_slice_bytes% kyberDecapsNeonAtom 0x3be4 0x001c)

private theorem segDecHashC_len : segDecHashC.bytes.length = 0x002c := rfl
private theorem segDecHashC_norel : segDecHashC.relocs = [] := rfl
private theorem segDecHashC_al : Nat.max segDecHashC.align 4 % 4 = 0 := rfl
private theorem segDecHashD_len : segDecHashD.bytes.length = 0x0020 := rfl
private theorem segDecHashD_norel : segDecHashD.relocs = [] := rfl
private theorem segDecHashD_al : Nat.max segDecHashD.align 4 % 4 = 0 := rfl
private theorem segDecHashE_len : segDecHashE.bytes.length = 0x0048 := rfl
private theorem segDecHashE_norel : segDecHashE.relocs = [] := rfl
private theorem segDecHashE_al : Nat.max segDecHashE.align 4 % 4 = 0 := rfl
private theorem segDecHashF_len : segDecHashF.bytes.length = 0x001c := rfl
private theorem segDecHashF_norel : segDecHashF.relocs = [] := rfl
private theorem segDecHashF_al : Nat.max segDecHashF.align 4 % 4 = 0 := rfl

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

private theorem fast_call26_word {off : Nat}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off kyberDecapsNeonAtom.bytes) &&& 0xfc000000#32 = 0x94000000#32 := by rfl) :
    Arm64.word32OfBytesLE kyberDecapsNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
  exact h

private theorem subslice_decHashC (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecHashC (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3b44#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x3b44) (len := 0x002c) kyberDecapsNeonAtom_bytes_len fast_slice_eq (hrel := by decide +kernel)
private theorem subslice_decHashD (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecHashD (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3b74#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x3b74) (len := 0x0020) kyberDecapsNeonAtom_bytes_len fast_slice_eq (hrel := by decide +kernel)
private theorem subslice_decHashE (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecHashE (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3b98#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x3b98) (len := 0x0048) kyberDecapsNeonAtom_bytes_len fast_slice_eq (hrel := by decide +kernel)
private theorem subslice_decHashF (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecHashF (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3be4#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x3be4) (len := 0x001c) kyberDecapsNeonAtom_bytes_len fast_slice_eq (hrel := by decide +kernel)

private theorem step_dec_hashC {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {kr : List (BitVec 8)} {rb : MachineRegs} {spF : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hkr : kr.length = 64) (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hx21 : rb.x21 = spF + 0x38e0#64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 →
      rb1.x0 = spF + 0x3900#64 → rb1.x1 = 0#64 → rb1.x2 = 0x620#64 →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x23 = rb.x23 ∧
      rb1.x24 = rb.x24 ∧ rb1.x26 = rb.x26 →
      Reaches onExit (pl.atomAddr segDecHashC.id + 0x002c#64)
        (CodeAtomLoaded segDecHashC pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0xa40#64) .full (kr.take 32) ∗
          ptsTo (spF + 0xa60#64) .full ((kr.drop 32).take 32) ∗
          ptsToUninit (spF + 0x10c0#64) 64 ∗ R) post) :
    Reaches onExit (pl.atomAddr segDecHashC.id + 0#64)
      (CodeAtomLoaded segDecHashC pl ∗ regsOwn rb ∗
        ptsToUninit (spF + 0xa40#64) 64 ∗ ptsTo (spF + 0x10c0#64) .full kr ∗ R) post := by
  subst hsp
  sep_rw [ptsToUninit_eq_uninitSlots rb.sp 0xa40 16 4 (by decide)]
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_kyber_seg segDecHashC segDecHashC_len segDecHashC_norel segDecHashC_al to 0x002c
  apply bind_regs; intro rb1 hrb1
  demote_ptsTo (rb.sp + 0x10c0#64) 64 hkr
  have hma40 :
      (ptsTo (rb.sp + 0xa40#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kr 0 16) 0)) ∗
       ptsTo (rb.sp + 0xa50#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kr 16 16) 0))) =
      ptsTo (rb.sp + 0xa40#64) .full (kr.take 32) := by
    have h := ptsTo_merge_at (base := rb.sp) (off := 0xa40) (dq := .full)
      (bs1 := leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kr 0 16) 0))
      (bs2 := leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kr 16 16) 0)) (by simp)
    simpa only [AtomSep.Pure.leBytes128_length, Nat.reduceAdd, leBytes128_slice16_pair_take32 hkr] using h
  have hma60 :
      (ptsTo (rb.sp + 0xa60#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kr 32 16) 0)) ∗
       ptsTo (rb.sp + 0xa70#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kr 48 16) 0))) =
      ptsTo (rb.sp + 0xa60#64) .full ((kr.drop 32).take 32) := by
    have h := ptsTo_merge_at (base := rb.sp) (off := 0xa60) (dq := .full)
      (bs1 := leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kr 32 16) 0))
      (bs2 := leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kr 48 16) 0)) (by simp)
    simpa only [AtomSep.Pure.leBytes128_length, Nat.reduceAdd, leBytes128_slice16_pair_drop32 hkr] using h
  refine Reaches.mono_pre (by sep_rw [hma40]; sep_rw [hma60]; sep_frame)
    (hcont rb1 (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; simp only [hx21, BitVec.add_assoc]; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩))

private theorem step_dec_hashD {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dqSk : Dfrac} {z : List (BitVec 8)}
    {rb : MachineRegs} {spF zPtr ctPtr : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hz : z.length = 32)
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hx23 : rb.x23 = ctPtr)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 →
      rb1.x0 = spF + 0xaa0#64 → rb1.x1 = ctPtr → rb1.x2 = 0x620#64 →
      rb1.x21 = spF + 0xa80#64 →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x23 = ctPtr ∧
      rb1.x24 = rb.x24 ∧ rb1.x26 = rb.x26 →
      Reaches onExit (pl.atomAddr segDecHashD.id + 0x0020#64)
        (CodeAtomLoaded segDecHashD pl ∗ regsOwn rb1 ∗
          ptsTo zPtr dqSk z ∗
          ptsToUninit (spF + 0x870#64) 8 ∗
          ptsTo (spF + 0xa80#64) .full z ∗ R) post) :
    Reaches onExit (pl.atomAddr segDecHashD.id + 0#64)
      (CodeAtomLoaded segDecHashD pl ∗ regsOwn rb ∗
        ptsTo zPtr dqSk z ∗
        ptsTo (spF + 0x870#64) .full (leBytes64 zPtr) ∗
        ptsToUninit (spF + 0xa80#64) 32 ∗ R) post := by
  subst hsp
  have ha80_split : ptsToUninit (rb.sp + 0xa80#64) 32 = uninitSlots rb.sp 0xa80 16 2 :=
    ptsToUninit_eq_uninitSlots rb.sp 0xa80 16 2 (by decide)
  sep_rw [ha80_split]
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_kyber_seg segDecHashD segDecHashD_len segDecHashD_norel segDecHashD_al to 0x0020
  apply bind_regs; intro rb1 hrb1
  refine reaches_demote_ptsTo (addr := rb.sp + 0x870#64) (bs := leBytes64 zPtr) (n := 8)
    (AtomSep.Pure.leBytes64_length zPtr) (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  have hma80 :
      (ptsTo (rb.sp + 0xa80#64) .full (leBytes128 (word128OfBytesLE z 0)) ∗
       ptsTo (rb.sp + 0xa90#64) .full (leBytes128 (word128OfBytesLE z 16))) =
      ptsTo (rb.sp + 0xa80#64) .full z := by
    have h := ptsTo_merge_at (base := rb.sp) (off := 0xa80) (dq := .full)
      (bs1 := leBytes128 (word128OfBytesLE z 0))
      (bs2 := leBytes128 (word128OfBytesLE z 16)) (by simp)
    have hp := leBytes128_pair_32 hz
    rw [AtomSep.readSlice_zero_full hz] at hp
    simp only [AtomSep.Pure.leBytes128_length, Nat.reduceAdd, hp] at h
    exact h
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; exact hx23) (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, hx23, rfl, rfl⟩))
  sep_rw [hma80]; sep_frame

private theorem step_dec_hashE {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {spF : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hx21 : rb.x21 = spF + 0xa80#64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 →
      rb1.x0 = spF + 0x38e0#64 → rb1.x1 = spF + 0x8700#64 →
      rb1.x2 = 32#64 → rb1.x3 = spF + 0x10c0#64 → rb1.x4 = 32#64 →
      rb1.x22 = spF + 0x38e0#64 →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x23 = rb.x23 ∧
      rb1.x24 = rb.x24 ∧ rb1.x26 = rb.x26 →
      Reaches onExit (pl.atomAddr segDecHashE.id + 0x0048#64)
        (CodeAtomLoaded segDecHashE pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x38e0#64) .full
            (keccakSlicePairBytes (spF + 0xa80#64) 1600 (spF + 0xa80#64) 1600) ∗
          ptsToUninit (spF + 0x8700#64) 32 ∗ R) post) :
    Reaches onExit (pl.atomAddr segDecHashE.id + 0#64)
      (CodeAtomLoaded segDecHashE pl ∗ regsOwn rb ∗
        ptsToUninit (spF + 0x38e0#64) 32 ∗
        ptsToUninit (spF + 0x8700#64) 32 ∗ R) post := by
  subst hsp
  have h38_split : ptsToUninit (rb.sp + 0x38e0#64) 32 = uninitSlots rb.sp 0x38e0 8 4 :=
    ptsToUninit_eq_uninitSlots rb.sp 0x38e0 8 4 (by decide)
  have h87_split : ptsToUninit (rb.sp + 0x8700#64) 32 = uninitSlots rb.sp 0x8700 16 2 :=
    ptsToUninit_eq_uninitSlots rb.sp 0x8700 16 2 (by decide)
  sep_rw [h38_split]; sep_rw [h87_split]
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_kyber_seg segDecHashE segDecHashE_len segDecHashE_norel segDecHashE_al to 0x0048
  apply bind_regs; intro rb1 hrb1
  demote_ptsTo (rb.sp + 0x8700#64) 16 (by simp)
  demote_ptsTo (rb.sp + 0x8710#64) 16 (by simp)
  have hm8700 :
      (ptsToUninit (rb.sp + 0x8700#64) 16 ∗ ptsToUninit (rb.sp + 0x8710#64) 16) =
      ptsToUninit (rb.sp + 0x8700#64) 32 :=
    (uninit_split_at rb.sp 0x8700 16 16).symm
  have hdesc := keccak_desc_merge rb.sp 0x38e0 (rb.sp + 0xa80#64) 1600 (rb.sp + 0xa80#64) 1600
  simp only [Nat.reduceAdd] at hdesc
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩))
  simp +zetaDelta only [hx21] at hdesc ⊢
  sep_rw [hm8700]; sep_rw [hdesc]; sep_frame

private theorem step_dec_hashF {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {spF : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 →
      rb1.x0 = spF + 0x38e0#64 → rb1.x1 = 0#64 → rb1.x2 = 0x2800#64 →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x22 = rb.x22 ∧
      rb1.x23 = rb.x23 ∧ rb1.x24 = rb.x24 ∧ rb1.x26 = rb.x26 →
      Reaches onExit (pl.atomAddr segDecHashF.id + 0x001c#64)
        (CodeAtomLoaded segDecHashF pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x60e0#64) .full (List.replicate 32 0#8) ∗ R) post) :
    Reaches onExit (pl.atomAddr segDecHashF.id + 0#64)
      (CodeAtomLoaded segDecHashF pl ∗ regsOwn rb ∗
        ptsToUninit (spF + 0x60e0#64) 32 ∗ R) post := by
  subst hsp
  have h60e0_split : ptsToUninit (rb.sp + 0x60e0#64) 32 = uninitSlots rb.sp 0x60e0 16 2 :=
    ptsToUninit_eq_uninitSlots rb.sp 0x60e0 16 2 (by decide)
  sep_rw [h60e0_split]
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_kyber_seg segDecHashF segDecHashF_len segDecHashF_norel segDecHashF_al to 0x001c
  apply bind_regs; intro rb1 hrb1
  have hm60e0 :
      (ptsTo (rb.sp + 0x60e0#64) .full (leBytes128 0#128) ∗
       ptsTo (rb.sp + 0x60f0#64) .full (leBytes128 0#128)) =
      ptsTo (rb.sp + 0x60e0#64) .full (List.replicate 32 0#8) := by
    have h := ptsTo_merge_at (base := rb.sp) (off := 0x60e0) (dq := .full)
      (bs1 := leBytes128 0#128) (bs2 := leBytes128 0#128) (by simp)
    simp only [AtomSep.Pure.leBytes128_length, Nat.reduceAdd] at h
    rw [h, show leBytes128 0#128 ++ leBytes128 0#128 = List.replicate 32 0#8 by decide]
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))
  sep_rw [hm60e0]; sep_frame

/-! ## 2. Composed `step_decaps_hashes` (`+0x3990 .. +0x3c04`) -/

section DecapsHashes
attribute [local irreducible] uninitSlots decSpillB0 decSpillB1 decSpillB2 decSpillB3
  decU8B0 decU8B1 decU8B2 decU8B3 decMsgSpillBytes

theorem step_decaps_hashes {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    {dqSk dqCt : Dfrac} {sk : List.Vector (BitVec 8) 3168} {ct : List.Vector (BitVec 8) 1568}
    {m' : List (BitVec 8)}
    {rb : MachineRegs} {spF skPtr ctPtr : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hspF_va : spF.toNat + 34800 ≤ 2 ^ 64)
    (hspF_al : spF.toNat % 16 = 0)
    (hm' : m'.length = 32)
    (hsp : rb.sp = spF) (hx29 : rb.x29 = spF + 0x8830#64)
    (hx20 : rb.x20 = spF + 0x7058#64) (hx23 : rb.x23 = ctPtr)
    (hx24 : rb.x24 = skPtr + 0x180#64) (hx26 : rb.x26 = spF + 0x6f50#64)
    (hcont : ∀ rbOut : MachineRegs,
      let hPk := (sk.toList.drop 3104).take 32
      let z := (sk.toList.drop 3136).take 32
      let kr := sha3_512List (m' ++ hPk)
      let kBar' := kr.take 32
      let r' := (kr.drop 32).take 32
      let kRejPre := shake256List 32 (z ++ ct.toList)
      rbOut.sp = spF → rbOut.x29 = spF + 0x8830#64 →
      rbOut.x19 = spF + 0x10c0#64 → rbOut.x20 = spF + 0x7058#64 →
      rbOut.x22 = spF + 0x38e0#64 → rbOut.x24 = skPtr + 0x180#64 →
      rbOut.x26 = spF + 0x6f50#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3c04#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
          ptsTo skPtr dqSk sk.toList ∗
          ptsTo ctPtr dqCt ct.toList ∗
          ptsTo spF .full (decMsgSpillBytes m') ∗
          ptsToUninit (spF + 0x850#64) 8 ∗
          ptsToUninit (spF + 0x870#64) 8 ∗
          ptsToUninit (spF + 0xa00#64) 64 ∗
          ptsTo (spF + 0xa40#64) .full kBar' ∗
          ptsTo (spF + 0xa60#64) .full r' ∗
          ptsToUninit (spF + 0xa80#64) 0x640 ∗
          ptsToUninit (spF + 0x10c0#64) 64 ∗
          ptsTo (spF + 0x38e0#64) .full (List.replicate 0x2000 0#8) ∗
          ptsToUninit (spF + 0x58e0#64) 0x800 ∗
          ptsTo (spF + 0x60e0#64) .full (List.replicate 32 0#8) ∗
          ptsToUninit (spF + 0x6f50#64) 32 ∗
          ptsToUninit (spF + 0x7770#64) 32 ∗
          ptsTo (spF + 0x8700#64) .full kRejPre ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x3990#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsTo skPtr dqSk sk.toList ∗
        ptsTo ctPtr dqCt ct.toList ∗
        ptsToUninit spF 0x80 ∗
        ptsTo (spF + 0x850#64) .full (leBytes64 (skPtr + 0xc20#64)) ∗
        ptsTo (spF + 0x870#64) .full (leBytes64 (skPtr + 0xc40#64)) ∗
        ptsToUninit (spF + 0xa00#64) 0x6c0 ∗
        ptsToUninit (spF + 0x10c0#64) 64 ∗
        ptsToUninit (spF + 0x38e0#64) 0x2820 ∗
        ptsTo (spF + 0x6f50#64) .full m' ∗
        ptsToUninit (spF + 0x7770#64) 32 ∗
        ptsToUninit (spF + 0x8700#64) 32 ∗ R) post := by
  have hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl := by
    dsimp only [Kyber1024LoadedCtx]; sep_cancel
  have hsk_len : sk.toList.length = 3168 := sk.2
  have hct_len : ct.toList.length = 1568 := ct.2
  refine Reaches.mono_pre
    (P' := ptsTo ctPtr dqCt ct.toList ∗
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsTo skPtr dqSk sk.toList ∗ ptsToUninit spF 0x80 ∗
        ptsTo (spF + 0x850#64) .full (leBytes64 (skPtr + 0xc20#64)) ∗
        ptsTo (spF + 0x870#64) .full (leBytes64 (skPtr + 0xc40#64)) ∗
        ptsToUninit (spF + 0xa00#64) 0x6c0 ∗ ptsToUninit (spF + 0x10c0#64) 64 ∗
        ptsToUninit (spF + 0x38e0#64) 0x2820 ∗ ptsTo (spF + 0x6f50#64) .full m' ∗
        ptsToUninit (spF + 0x7770#64) 32 ∗ ptsToUninit (spF + 0x8700#64) 32 ∗ R))
    (by sep_frame) ?_
  refine AtomSep.Reaches_ptsTo_va_bound (by intro h; rw [h] at hct_len; simp at hct_len) fun hct_va => ?_
  have hct_va64 : ctPtr.toNat + 1568 ≤ 2 ^ 64 :=
    Nat.le_trans (m := Arm64.USER_VA_LIMIT) (by rwa [hct_len] at hct_va) (by decide)
  let skPre := sk.toList.take 3104
  let hPk := (sk.toList.drop 3104).take 32
  have hhPk_len : hPk.length = 32 := by dsimp [hPk]; simp
  let z := (sk.toList.drop 3136).take 32
  have hz_len : z.length = 32 := by dsimp [z]; simp
  have hz_drop : sk.toList.drop 3136 = z :=
    (List.take_of_length_le (by rw [List.length_drop, hsk_len])).symm
  have hsk_split :
      ptsTo skPtr dqSk sk.toList =
        (ptsTo skPtr dqSk skPre ∗
         ptsTo (skPtr + 0xc20#64) dqSk hPk ∗
         ptsTo (skPtr + 0xc40#64) dqSk z) := by
    have h := ptsTo_split_three_eq (base := skPtr) (dq := dqSk) (bs := sk.toList)
      (off := 3104) (len := 32) (by omega) (by omega)
    dsimp only [skPre, hPk]
    rw [hz_drop] at h
    simpa only [AtomSep.sepConj_assoc] using h
  have h00_part :
      ptsToUninit spF 0x80 =
        (uninitSlots spF 0 8 4 ∗ uninitSlots spF 0x20 8 4 ∗
         uninitSlots spF 0x40 8 5 ∗ ptsToUninit (spF + 0x68#64) 24) := by
    have hs0 : ptsToUninit spF 32 = uninitSlots spF 0 8 4 := by
      simpa only [BitVec.add_zero] using ptsToUninit_eq_uninitSlots spF 0 8 4 (by decide)
    conv_lhs =>
      rw [← BitVec.add_zero spF, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
          uninit_split_at spF 0 32 96, uninit_split_at spF 0x20 32 64,
          uninit_split_at spF 0x40 40 24]
    simp only [Nat.reduceAdd, BitVec.add_zero]
    rw [hs0,
        ptsToUninit_eq_uninitSlots spF 0x20 8 4 (by decide),
        ptsToUninit_eq_uninitSlots spF 0x40 8 5 (by decide)]
  have ha00_part :
      ptsToUninit (spF + 0xa00#64) 0x6c0 =
        (uninitSlots spF 0xa00 1 7 ∗ uninitSlots spF 0xa07 1 9 ∗
         uninitSlots spF 0xa10 1 9 ∗ uninitSlots spF 0xa19 1 7 ∗
         uninitSlots spF 0xa20 16 2 ∗ ptsToUninit (spF + 0xa40#64) 64 ∗
         ptsToUninit (spF + 0xa80#64) 32 ∗ ptsToUninit (spF + 0xaa0#64) 0x620) := by
    have hu0 := ptsToUninit_eq_uninitSlots spF 0xa00 1 7 (by decide)
    have hu1 := ptsToUninit_eq_uninitSlots spF 0xa07 1 9 (by decide)
    have hu2 := ptsToUninit_eq_uninitSlots spF 0xa10 1 9 (by decide)
    have hu3 := ptsToUninit_eq_uninitSlots spF 0xa19 1 7 (by decide)
    dsimp only [Nat.reduceMul] at hu0 hu1 hu2 hu3
    rw [uninit_split_at spF 0xa00 7 0x6b9, uninit_split_at spF 0xa07 9 0x6b0,
        uninit_split_at spF 0xa10 9 0x6a7, uninit_split_at spF 0xa19 7 0x6a0,
        uninit_split_at spF 0xa20 32 0x680, uninit_split_at spF 0xa40 64 0x640,
        uninit_split_at spF 0xa80 32 0x620,
        hu0, hu1, hu2, hu3,
        ptsToUninit_eq_uninitSlots spF 0xa20 16 2 (by decide)]
  have h38_part :
      ptsToUninit (spF + 0x38e0#64) 0x2820 =
        (ptsToUninit (spF + 0x38e0#64) 64 ∗ ptsToUninit (spF + 0x3920#64) 0x27c0 ∗
         ptsToUninit (spF + 0x60e0#64) 32) := by
    rw [uninit_split_at spF 0x38e0 64 0x27e0, uninit_split_at spF 0x3920 0x27c0 32]
  have h10c0_slots : ptsToUninit (spF + 0x10c0#64) 64 = uninitSlots spF 0x10c0 16 4 :=
    ptsToUninit_eq_uninitSlots spF 0x10c0 16 4 (by decide)
  have h7770_slots : ptsToUninit (spF + 0x7770#64) 32 = uninitSlots spF 0x7770 8 4 :=
    ptsToUninit_eq_uninitSlots spF 0x7770 8 4 (by decide)
  let tailB : SepProp :=
    StackBelow spF 1136 ∗ ptsTo ctPtr dqCt ct.toList ∗
    ptsTo skPtr dqSk skPre ∗ ptsTo (skPtr + 0xc40#64) dqSk z ∗
    ptsTo (spF + 0x870#64) .full (leBytes64 (skPtr + 0xc40#64)) ∗
    ptsToUninit (spF + 0xa40#64) 64 ∗ ptsToUninit (spF + 0xa80#64) 32 ∗
    ptsToUninit (spF + 0xaa0#64) 0x620 ∗ ptsToUninit (spF + 0x38e0#64) 64 ∗
    ptsToUninit (spF + 0x3920#64) 0x27c0 ∗ ptsToUninit (spF + 0x60e0#64) 32 ∗
    ptsToUninit (spF + 0x8700#64) 32 ∗ R
  -- 1. B0..B3 (+0x3990 .. +0x3b40)
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb ∗ ptsTo (skPtr + 0xc20#64) dqSk hPk ∗
      ptsTo (spF + 0x850#64) .full (leBytes64 (skPtr + 0xc20#64)) ∗
      ptsTo (spF + 0x6f50#64) .full m' ∗ uninitSlots spF 0 8 4 ∗ uninitSlots spF 0xa00 1 7 ∗
      (uninitSlots spF 0x20 8 4 ∗ uninitSlots spF 0x40 8 5 ∗ ptsToUninit (spF + 0x68#64) 24 ∗
        uninitSlots spF 0xa07 1 9 ∗ uninitSlots spF 0xa10 1 9 ∗ uninitSlots spF 0xa19 1 7 ∗
        uninitSlots spF 0xa20 16 2 ∗ uninitSlots spF 0x10c0 16 4 ∗ uninitSlots spF 0x7770 8 4 ∗ tailB)))
    (by dsimp only [tailB]; sep_rw [hsk_split]; sep_rw [h00_part]; sep_rw [ha00_part]
        sep_rw [h38_part]; sep_rw [h10c0_slots]; sep_rw [h7770_slots]; sep_frame) ?_
  refine with_subAtom hcode (subslice_decHashB0 pl) (Reaches.mono_pre
    (P' := CodeAtomLoaded segDecHashB0 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3990#64)) ∗
      regsOwn rb ∗ ptsTo (skPtr + 0xc20#64) dqSk hPk ∗
      ptsTo (spF + 0x850#64) .full (leBytes64 (skPtr + 0xc20#64)) ∗
      ptsTo (spF + 0x6f50#64) .full m' ∗ uninitSlots spF 0 8 4 ∗ uninitSlots spF 0xa00 1 7 ∗
      (Kyber1024LoadedCtx pl ∗ uninitSlots spF 0x20 8 4 ∗ uninitSlots spF 0x40 8 5 ∗
        ptsToUninit (spF + 0x68#64) 24 ∗ uninitSlots spF 0xa07 1 9 ∗ uninitSlots spF 0xa10 1 9 ∗
        uninitSlots spF 0xa19 1 7 ∗ uninitSlots spF 0xa20 16 2 ∗ uninitSlots spF 0x10c0 16 4 ∗
        uninitSlots spF 0x7770 8 4 ∗ tailB))
    (by sep_frame) ?_)
  refine step_dec_hashB0 hm' hhPk_len hsp hspF_al
    fun rb1 hsp1 hx29_1 hx0_1 hx1_1 hx2_1 hx9_1 hx10_1 hx11_1 hx12_1
        ⟨hx19_1, hx20_1, hx21_1, hx23_1, hx24_1, hx26_1⟩ hv0_1 hv1_1 => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3990#64)).atomAddr
      segDecHashB0.id + 0x008c#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x3a1c#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb1 ∗ ptsTo (spF + 0x6f50#64) .full m' ∗
      uninitSlots spF 0x20 8 4 ∗ uninitSlots spF 0xa07 1 9 ∗
      (uninitSlots spF 0x40 8 5 ∗ ptsToUninit (spF + 0x68#64) 24 ∗ uninitSlots spF 0xa10 1 9 ∗
        uninitSlots spF 0xa19 1 7 ∗ uninitSlots spF 0xa20 16 2 ∗ uninitSlots spF 0x10c0 16 4 ∗
        uninitSlots spF 0x7770 8 4 ∗ ptsTo (skPtr + 0xc20#64) dqSk hPk ∗ ptsToUninit (spF + 0x850#64) 8 ∗
        ptsTo spF .full (decSpillB0 m') ∗ ptsTo (spF + 0xa00#64) .full (decU8B0 m') ∗ tailB)))
    (by sep_frame) (with_subAtom hcode (subslice_decHashB1 pl) (Reaches.mono_pre
      (P' := CodeAtomLoaded segDecHashB1 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3a1c#64)) ∗
        regsOwn rb1 ∗ ptsTo (spF + 0x6f50#64) .full m' ∗
        uninitSlots spF 0x20 8 4 ∗ uninitSlots spF 0xa07 1 9 ∗
        (Kyber1024LoadedCtx pl ∗ uninitSlots spF 0x40 8 5 ∗ ptsToUninit (spF + 0x68#64) 24 ∗
          uninitSlots spF 0xa10 1 9 ∗ uninitSlots spF 0xa19 1 7 ∗ uninitSlots spF 0xa20 16 2 ∗
          uninitSlots spF 0x10c0 16 4 ∗ uninitSlots spF 0x7770 8 4 ∗
          ptsTo (skPtr + 0xc20#64) dqSk hPk ∗ ptsToUninit (spF + 0x850#64) 8 ∗
          ptsTo spF .full (decSpillB0 m') ∗ ptsTo (spF + 0xa00#64) .full (decU8B0 m') ∗ tailB))
      (by sep_frame) ?_))
  refine step_dec_hashB1 hm' hsp1 hspF_al hx10_1 hx9_1 hx11_1 hx12_1
    fun rb2 hsp2 hx29_2 hx0_2 hx1_2 hx2_2 hx8_2 hx9_2 hx10_2 hx11_2 hx12_2
        ⟨hx19_2, hx20_2, hx21_2, hx23_2, hx24_2, hx26_2⟩ hv0_2 hv1_2 => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3a1c#64)).atomAddr
      segDecHashB1.id + 0x005c#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x3a78#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb2 ∗ ptsTo (spF + 0x6f50#64) .full m' ∗
      uninitSlots spF 0x40 8 5 ∗ uninitSlots spF 0xa10 1 9 ∗
      (ptsToUninit (spF + 0x68#64) 24 ∗ uninitSlots spF 0xa19 1 7 ∗ uninitSlots spF 0xa20 16 2 ∗
        uninitSlots spF 0x10c0 16 4 ∗ uninitSlots spF 0x7770 8 4 ∗
        ptsTo (skPtr + 0xc20#64) dqSk hPk ∗ ptsToUninit (spF + 0x850#64) 8 ∗
        ptsTo spF .full (decSpillB0 m') ∗ ptsTo (spF + 0x20#64) .full (decSpillB1 m') ∗
        ptsTo (spF + 0xa00#64) .full (decU8B0 m') ∗ ptsTo (spF + 0xa07#64) .full (decU8B1 m') ∗ tailB)))
    (by sep_frame) (with_subAtom hcode (subslice_decHashB2 pl) (Reaches.mono_pre
      (P' := CodeAtomLoaded segDecHashB2 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3a78#64)) ∗
        regsOwn rb2 ∗ ptsTo (spF + 0x6f50#64) .full m' ∗
        uninitSlots spF 0x40 8 5 ∗ uninitSlots spF 0xa10 1 9 ∗
        (Kyber1024LoadedCtx pl ∗ ptsToUninit (spF + 0x68#64) 24 ∗ uninitSlots spF 0xa19 1 7 ∗
          uninitSlots spF 0xa20 16 2 ∗ uninitSlots spF 0x10c0 16 4 ∗ uninitSlots spF 0x7770 8 4 ∗
          ptsTo (skPtr + 0xc20#64) dqSk hPk ∗ ptsToUninit (spF + 0x850#64) 8 ∗
          ptsTo spF .full (decSpillB0 m') ∗ ptsTo (spF + 0x20#64) .full (decSpillB1 m') ∗
          ptsTo (spF + 0xa00#64) .full (decU8B0 m') ∗ ptsTo (spF + 0xa07#64) .full (decU8B1 m') ∗ tailB))
      (by sep_frame) ?_))
  refine step_dec_hashB2 hm' hsp2 hspF_al hx10_2 hx8_2 hx9_2 hx11_2 hx12_2
    fun rb3 hsp3 hx29_3 hx0_3 hx1_3 hx2_3 hx8_3 hx9_3 hx10_3 hx11_3 hx12_3
        ⟨hx19_3, hx20_3, hx21_3, hx23_3, hx24_3, hx26_3⟩ hv0_3 hv1_3 => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3a78#64)).atomAddr
      segDecHashB2.id + 0x005c#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x3ad4#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb3 ∗ ptsTo (spF + 0x6f50#64) .full m' ∗
      ptsToUninit (spF + 0x68#64) 24 ∗ uninitSlots spF 0xa19 1 7 ∗
      uninitSlots spF 0xa20 16 2 ∗ uninitSlots spF 0x7770 8 4 ∗ uninitSlots spF 0x10c0 16 4 ∗
      (ptsTo (skPtr + 0xc20#64) dqSk hPk ∗ ptsToUninit (spF + 0x850#64) 8 ∗
        ptsTo spF .full (decSpillB0 m') ∗ ptsTo (spF + 0x20#64) .full (decSpillB1 m') ∗
        ptsTo (spF + 0x40#64) .full (decSpillB2 m') ∗
        ptsTo (spF + 0xa00#64) .full (decU8B0 m') ∗ ptsTo (spF + 0xa07#64) .full (decU8B1 m') ∗
        ptsTo (spF + 0xa10#64) .full (decU8B2 m') ∗ tailB)))
    (by sep_frame) (with_subAtom hcode (subslice_decHashB3 pl) (Reaches.mono_pre
      (P' := CodeAtomLoaded segDecHashB3 (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3ad4#64)) ∗
        regsOwn rb3 ∗ ptsTo (spF + 0x6f50#64) .full m' ∗
        ptsToUninit (spF + 0x68#64) 24 ∗ uninitSlots spF 0xa19 1 7 ∗
        uninitSlots spF 0xa20 16 2 ∗ uninitSlots spF 0x7770 8 4 ∗ uninitSlots spF 0x10c0 16 4 ∗
        (Kyber1024LoadedCtx pl ∗ ptsTo (skPtr + 0xc20#64) dqSk hPk ∗ ptsToUninit (spF + 0x850#64) 8 ∗
          ptsTo spF .full (decSpillB0 m') ∗ ptsTo (spF + 0x20#64) .full (decSpillB1 m') ∗
          ptsTo (spF + 0x40#64) .full (decSpillB2 m') ∗
          ptsTo (spF + 0xa00#64) .full (decU8B0 m') ∗ ptsTo (spF + 0xa07#64) .full (decU8B1 m') ∗
          ptsTo (spF + 0xa10#64) .full (decU8B2 m') ∗ tailB))
      (by sep_frame) ?_))
  refine step_dec_hashB3 hm' hhPk_len hsp3 hspF_al hx10_3 hx8_3 hx9_3 hx11_3 hx12_3
    (hv0_3.trans (hv0_2.trans hv0_1)) (hv1_3.trans (hv1_2.trans hv1_1))
    fun rb4 hsp4 hx29_4 hx0_4 hx1_4 hx2_4 ⟨hx19_4, hx20_4, hx21_4, hx23_4, hx24_4, hx26_4⟩ => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3ad4#64)).atomAddr
      segDecHashB3.id + 0x006c#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x3b40#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  -- 2. Fold decMsgSpillBytes m' & m' ++ hPk, invoke keccak2_72_06 (+0x3b40)
  have hm_spill := decSpill_fold spF m'
  have hm_u8 := decU8_fold spF hm'
  have hm_mhPk :
      (ptsTo (spF + 0xa00#64) .full m' ∗ ptsTo (spF + 0xa20#64) .full hPk) =
      ptsTo (spF + 0xa00#64) .full (m' ++ hPk) := by
    have h := ptsTo_merge_at (base := spF) (off := 0xa00) (dq := .full)
      (bs1 := m') (bs2 := hPk) (by rw [hm', hhPk_len]; decide)
    rwa [hm'] at h
  have hx0_4' : rb4.x0 = spF + 0x7770#64 := hx0_4.trans (hx0_3.trans (hx0_2.trans hx0_1))
  have hx1_4' : rb4.x1 = spF + 0x10c0#64 := hx1_4.trans (hx1_3.trans (hx1_2.trans hx1_1))
  have hx2_4' : rb4.x2 = spF + 0x38e0#64 := hx2_4.trans (hx2_3.trans (hx2_2.trans hx2_1))
  have ha00_va := sp_off_va hspF_va 0xa00 64 (by decide)
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb4 ∗
      (StackBelow spF 1136 ∗
        ptsTo (spF + 0x7770#64) .full (keccakSlicePairBytes (spF + 0xa00#64) 64 (spF + 0xa00#64) 64) ∗
        ptsTo (spF + 0xa00#64) .full (m' ++ hPk) ∗
        ptsToUninit (spF + 0x10c0#64) 64 ∗ ptsToUninit (spF + 0x38e0#64) 64 ∗ _))
    (by dsimp only [tailB]; sep_rw [hm_spill]; sep_rw [hm_u8]; sep_rw [hm_mhPk]
        sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_call26_kyber (cap := 1136)
    (r := { offset := 0x3b40, kind := .call26, target := .atom keccak2_72_06Atom.id 0, addend := 0 })
    (keccak2_72_06SingleSpec_frameX30 .full .full (spF + 0xa00#64) (m' ++ hPk))
    hcode (by decide +kernel) (hpl.veneer_decaps 0x3b40) (BitVec.add_zero _)
    (kyberCtx_keccak2_72_06_single_ok hk .full .full (spF + 0xa00#64) (m' ++ hPk))
    (hndef := rfl) (hw0 := fast_call26_word) (hsp := by rw [hsp4]; exact hspF_al)
    (hcap := by dsimp [keccak2_72_06SingleSpec]; decide)
    (hpre := by
      dsimp -zeta only [keccak2_72_06SingleSpec]
      have hφ : 64 < 72 ∧ (spF + 0xa00#64).toNat + 64 ≤ 2 ^ 64 := ⟨by decide, ha00_va⟩
      rw [hsp4, hx0_4', hx1_4', hx2_4',
          show (m' ++ hPk).length = 64 by rw [List.length_append, hm', hhPk_len],
          eq_true hφ, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_cancel; exact AtomSep.Entails.rfl)
    (hcont := fun rb5 hcs5 => ?_)
  dsimp -zeta only [keccak2_72_06SingleSpec]
  rw [hsp4, hx0_4', hx1_4', hx2_4']
  let kr := sha3_512List (m' ++ hPk)
  have hkr_len : kr.length = 64 := sha3_512List_length (m' ++ hPk)
  refine reaches_demote_ptsTo (addr := spF + 0x7770#64)
    (bs := keccakSlicePairBytes (spF + 0xa00#64) (m' ++ hPk).length (spF + 0xa00#64) (m' ++ hPk).length)
    (n := 32) rfl (by sep_cancel; exact AtomSep.Entails.rfl) <|
    reaches_demote_ptsTo (addr := spF + 0xa00#64) (bs := m' ++ hPk) (n := 64)
      (by rw [List.length_append, hm', hhPk_len]) (by sep_cancel; exact AtomSep.Entails.rfl) <|
    reaches_demote_ptsTo (addr := spF + 0x38e0#64) (bs := kr) (n := 64)
      hkr_len (by dsimp only [kr]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  -- 3. Segment C (+0x3b44 .. +0x3b70) & BL memset(0x3900, 0, 0x620) (+0x3b70)
  have hsp5 : rb5.sp = spF := hcs5.sp_eq.trans hsp4
  have hx21_5 : rb5.x21 = spF + 0x38e0#64 :=
    hcs5.x21_eq.trans (hx21_4.trans (hx21_3.trans (hx21_2.trans hx21_1)))
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗
      (regsOwn rb5 ∗ ptsToUninit (spF + 0xa40#64) 64 ∗ ptsTo (spF + 0x10c0#64) .full kr ∗ _))
    (by dsimp only [kr]; sep_cancel; exact AtomSep.Entails.rfl)
    (with_subAtom hcode (subslice_decHashC pl) (Reaches.mono_pre
      (P' := CodeAtomLoaded segDecHashC (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3b44#64)) ∗
        regsOwn rb5 ∗ ptsToUninit (spF + 0xa40#64) 64 ∗ ptsTo (spF + 0x10c0#64) .full kr ∗ _)
      (by sep_cancel; exact AtomSep.Entails.rfl) ?_))
  refine step_dec_hashC hkr_len hsp5 hspF_al hx21_5
    fun rb6 hsp6 hx29_6 hx0_6 hx1_6 hx2_6 ⟨hx19_6, hx20_6, hx23_6, hx24_6, hx26_6⟩ => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3b44#64)).atomAddr
      segDecHashC.id + 0x002c#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x3b70#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  have h38_resplit :
      (ptsToUninit (spF + 0x38e0#64) 64 ∗ ptsToUninit (spF + 0x3920#64) 0x27c0) =
      (ptsToUninit (spF + 0x38e0#64) 32 ∗ ptsToUninit (spF + 0x3900#64) 0x620 ∗
       ptsToUninit (spF + 0x3f20#64) 0x21c0) := by
    rw [← uninit_split_at spF 0x38e0 64 0x27c0,
        uninit_split_at spF 0x38e0 32 0x27e0, uninit_split_at spF 0x3900 0x620 0x21c0]
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb6 ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x3900#64) 0x620 ∗ _))
    (by sep_rw [h38_resplit]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine call_memset_demote hpl hcode 0x3b70 0x620 (by decide +kernel) (hpl.veneer_decaps 0x3b70)
    fast_call26_word hsp6 hspF_al hx0_6 hx1_6 (by rw [hx2_6]; rfl)
    (sp_off_va hspF_va 0x3900 0x620 (by decide)) fun rb7 hcs7 => ?_
  -- 4. Segment D (+0x3b74 .. +0x3b94) & BL memcpy(0xaa0, ctPtr, 0x620) (+0x3b94)
  have hsp7 : rb7.sp = spF := hcs7.sp_eq.trans hsp6
  have hx23_7 : rb7.x23 = ctPtr :=
    hcs7.x23_eq.trans (hx23_6.trans (hcs5.x23_eq.trans (hx23_4.trans (hx23_3.trans (hx23_2.trans (hx23_1.trans hx23))))))
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗
      (regsOwn rb7 ∗ ptsTo (skPtr + 0xc40#64) dqSk z ∗
        ptsTo (spF + 0x870#64) .full (leBytes64 (skPtr + 0xc40#64)) ∗
        ptsToUninit (spF + 0xa80#64) 32 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl)
    (with_subAtom hcode (subslice_decHashD pl) (Reaches.mono_pre
      (P' := CodeAtomLoaded segDecHashD (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3b74#64)) ∗
        regsOwn rb7 ∗ ptsTo (skPtr + 0xc40#64) dqSk z ∗
        ptsTo (spF + 0x870#64) .full (leBytes64 (skPtr + 0xc40#64)) ∗
        ptsToUninit (spF + 0xa80#64) 32 ∗ _)
      (by sep_cancel; exact AtomSep.Entails.rfl) ?_))
  refine step_dec_hashD hz_len hsp7 hspF_al hx23_7
    fun rb8 hsp8 hx29_8 hx0_8 hx1_8 hx2_8 hx21_8 ⟨hx19_8, hx20_8, hx23_8, hx24_8, hx26_8⟩ => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3b74#64)).atomAddr
      segDecHashD.id + 0x0020#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x3b94#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb8 ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0xaa0#64) 0x620 ∗
        ptsTo ctPtr dqCt ct.toList ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine call_memcpy_keep hpl hcode 0x3b94 0x620 (by decide +kernel) (hpl.veneer_decaps 0x3b94)
    fast_call26_word hsp8 hspF_al hx0_8 hx1_8 (by rw [hx2_8]; rfl) hct_len
    (sp_off_va hspF_va 0xaa0 0x620 (by decide)) hct_va64 fun rb9 hcs9 => ?_
  -- 5. Segment E (+0x3b98 .. +0x3be0) & BL keccak2_136_1f (+0x3be0)
  have hm_zct :
      (ptsTo (spF + 0xa80#64) .full z ∗ ptsTo (spF + 0xaa0#64) .full ct.toList) =
      ptsTo (spF + 0xa80#64) .full (z ++ ct.toList) := by
    have h := ptsTo_merge_at (base := spF) (off := 0xa80) (dq := .full)
      (bs1 := z) (bs2 := ct.toList) (by rw [hz_len, hct_len]; decide)
    rwa [hz_len] at h
  have hsp9 : rb9.sp = spF := hcs9.sp_eq.trans hsp8
  have hx21_9 : rb9.x21 = spF + 0xa80#64 := hcs9.x21_eq.trans hx21_8
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗
      (regsOwn rb9 ∗ ptsToUninit (spF + 0x38e0#64) 32 ∗ ptsToUninit (spF + 0x8700#64) 32 ∗ _))
    (by sep_rw [hm_zct]; sep_cancel; exact AtomSep.Entails.rfl)
    (with_subAtom hcode (subslice_decHashE pl) (Reaches.mono_pre
      (P' := CodeAtomLoaded segDecHashE (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3b98#64)) ∗
        regsOwn rb9 ∗ ptsToUninit (spF + 0x38e0#64) 32 ∗ ptsToUninit (spF + 0x8700#64) 32 ∗ _)
      (by sep_cancel; exact AtomSep.Entails.rfl) ?_))
  refine step_dec_hashE hsp9 hspF_al hx21_9
    fun rb10 hsp10 hx29_10 hx0_10 hx1_10 hx2_10 hx3_10 hx4_10 hx22_10
        ⟨hx19_10, hx20_10, _, hx24_10, hx26_10⟩ => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3b98#64)).atomAddr
      segDecHashE.id + 0x0048#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x3be0#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  have hs10c0_split := uninit_split_at spF 0x10c0 32 32
  have ha80_va := sp_off_va hspF_va 0xa80 1600 (by decide)
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb10 ∗
      (StackBelow spF 1136 ∗
        ptsTo (spF + 0x38e0#64) .full
          (keccakSlicePairBytes (spF + 0xa80#64) 1600 (spF + 0xa80#64) 1600) ∗
        ptsTo (spF + 0xa80#64) .full (z ++ ct.toList) ∗
        ptsToUninit (spF + 0x8700#64) 32 ∗ ptsToUninit (spF + 0x10c0#64) 32 ∗ _))
    (by sep_rw [hs10c0_split]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine step_call26_kyber (cap := 1136)
    (r := { offset := 0x3be0, kind := .call26, target := .atom keccak2_136_1fAtom.id 0, addend := 0 })
    (keccak2_136_1fSingleSpec_frameX30 32 .full .full (spF + 0xa80#64) (z ++ ct.toList))
    hcode (by decide +kernel) (hpl.veneer_decaps 0x3be0) (BitVec.add_zero _)
    (kyberCtx_keccak2_136_1f_single_ok hk 32 .full .full (spF + 0xa80#64) (z ++ ct.toList))
    (hndef := rfl) (hw0 := fast_call26_word) (hsp := by rw [hsp10]; exact hspF_al)
    (hcap := by dsimp [keccak2_136_1fSingleSpec]; decide)
    (hpre := by
      dsimp -zeta only [keccak2_136_1fSingleSpec]
      have hφ : (32 = 32 ∨ 32 = 128) ∧ 32#64 = 32#64 ∧ 32#64 = 32#64 ∧
          1600 < 2 ^ 32 ∧ (spF + 0xa80#64).toNat + 1600 ≤ 2 ^ 64 :=
        ⟨Or.inl rfl, rfl, rfl, by decide, ha80_va⟩
      rw [hsp10, hx0_10, hx1_10, hx2_10, hx3_10, hx4_10,
          show (z ++ ct.toList).length = 1600 by rw [List.length_append, hz_len, hct_len],
          eq_true hφ, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_cancel; exact AtomSep.Entails.rfl)
    (hcont := fun rb11 hcs11 => ?_)
  dsimp -zeta only [keccak2_136_1fSingleSpec]
  rw [hsp10, hx0_10, hx1_10, hx3_10]
  let kRejPre := shake256List 32 (z ++ ct.toList)
  have hkRej_len : kRejPre.length = 32 := shake256List_length 32 (z ++ ct.toList)
  refine reaches_demote_ptsTo (addr := spF + 0x38e0#64)
    (bs := keccakSlicePairBytes (spF + 0xa80#64) (z ++ ct.toList).length (spF + 0xa80#64) (z ++ ct.toList).length)
    (n := 32) rfl (by sep_cancel; exact AtomSep.Entails.rfl) <|
    reaches_demote_ptsTo (addr := spF + 0xa80#64) (bs := z ++ ct.toList) (n := 0x640)
      (by rw [List.length_append, hz_len, hct_len]) (by sep_cancel; exact AtomSep.Entails.rfl) <|
    reaches_demote_ptsTo (addr := spF + 0x10c0#64) (bs := kRejPre) (n := 32)
      hkRej_len (by dsimp only [kRejPre]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  -- 6. Segment F (+0x3be4 .. +0x3c00) & BL memset(0x38e0, 0, 0x2800) (+0x3c00)
  have hsp11 : rb11.sp = spF := hcs11.sp_eq.trans hsp10
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb11 ∗ ptsToUninit (spF + 0x60e0#64) 32 ∗ _))
    (by sep_cancel; exact AtomSep.Entails.rfl)
    (with_subAtom hcode (subslice_decHashF pl) (Reaches.mono_pre
      (P' := CodeAtomLoaded segDecHashF (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3be4#64)) ∗
        regsOwn rb11 ∗ ptsToUninit (spF + 0x60e0#64) 32 ∗ _)
      (by sep_cancel; exact AtomSep.Entails.rfl) ?_))
  refine step_dec_hashF hsp11 hspF_al
    fun rb12 hsp12 hx29_12 hx0_12 hx1_12 hx2_12 ⟨hx19_12, hx20_12, hx22_12, _, hx24_12, hx26_12⟩ => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x3be4#64)).atomAddr
      segDecHashF.id + 0x001c#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x3c00#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  have hm38_2800 :
      (ptsToUninit (spF + 0x38e0#64) 32 ∗ ptsToUninit (spF + 0x3900#64) 0x620 ∗
       ptsToUninit (spF + 0x3f20#64) 0x21c0) =
      ptsToUninit (spF + 0x38e0#64) 0x2800 := by
    rw [← uninit_split_at spF 0x3900 0x620 0x21c0, ← uninit_split_at spF 0x38e0 32 0x27e0]
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb12 ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x38e0#64) 0x2800 ∗ _))
    (by sep_rw [hm38_2800]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  refine call_memset_zero hpl hcode 0x3c00 0x2800 (by decide +kernel) (hpl.veneer_decaps 0x3c00)
    fast_call26_word hsp12 hspF_al hx0_12 hx1_12 (by rw [hx2_12]; rfl)
    (sp_off_va hspF_va 0x38e0 0x2800 (by decide)) fun rbOut hcsOut => ?_
  have hrep_split :
      ptsTo (spF + 0x38e0#64) .full (List.replicate 0x2800 0#8) =
        (ptsTo (spF + 0x38e0#64) .full (List.replicate 0x2000 0#8) ∗
         ptsTo (spF + 0x58e0#64) .full (List.replicate 0x800 0#8)) := by
    rw [show (0x2800 : Nat) = 0x2000 + 0x800 from rfl, List.replicate_add,
        ptsTo_append (by rw [List.length_replicate, List.length_replicate]; decide),
        List.length_replicate, BitVec.add_assoc]
    rfl
  sep_rw [hrep_split]
  refine reaches_demote_ptsTo (addr := spF + 0x58e0#64) (bs := List.replicate 0x800 0#8) (n := 0x800)
    List.length_replicate (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  have hsp_out : rbOut.sp = spF := hcsOut.sp_eq.trans hsp12
  have hx29_out : rbOut.x29 = spF + 0x8830#64 :=
    hcsOut.x29_eq.trans (hx29_12.trans (hcs11.x29_eq.trans (hx29_10.trans (hcs9.x29_eq.trans
      (hx29_8.trans (hcs7.x29_eq.trans (hx29_6.trans (hcs5.x29_eq.trans (hx29_4.trans
        (hx29_3.trans (hx29_2.trans (hx29_1.trans hx29))))))))))))
  have hx19_out : rbOut.x19 = spF + 0x10c0#64 :=
    hcsOut.x19_eq.trans (hx19_12.trans (hcs11.x19_eq.trans (hx19_10.trans (hcs9.x19_eq.trans
      (hx19_8.trans (hcs7.x19_eq.trans (hx19_6.trans (hcs5.x19_eq.trans (hx19_4.trans
        (hx19_3.trans (hx19_2.trans hx19_1)))))))))))
  have hx20_out : rbOut.x20 = spF + 0x7058#64 :=
    hcsOut.x20_eq.trans (hx20_12.trans (hcs11.x20_eq.trans (hx20_10.trans (hcs9.x20_eq.trans
      (hx20_8.trans (hcs7.x20_eq.trans (hx20_6.trans (hcs5.x20_eq.trans (hx20_4.trans
        (hx20_3.trans (hx20_2.trans (hx20_1.trans hx20))))))))))))
  have hx22_out : rbOut.x22 = spF + 0x38e0#64 :=
    hcsOut.x22_eq.trans (hx22_12.trans (hcs11.x22_eq.trans hx22_10))
  have hx24_out : rbOut.x24 = skPtr + 0x180#64 :=
    hcsOut.x24_eq.trans (hx24_12.trans (hcs11.x24_eq.trans (hx24_10.trans (hcs9.x24_eq.trans
      (hx24_8.trans (hcs7.x24_eq.trans (hx24_6.trans (hcs5.x24_eq.trans (hx24_4.trans
        (hx24_3.trans (hx24_2.trans (hx24_1.trans hx24))))))))))))
  have hx26_out : rbOut.x26 = spF + 0x6f50#64 :=
    hcsOut.x26_eq.trans (hx26_12.trans (hcs11.x26_eq.trans (hx26_10.trans (hcs9.x26_eq.trans
      (hx26_8.trans (hcs7.x26_eq.trans (hx26_6.trans (hcs5.x26_eq.trans (hx26_4.trans
        (hx26_3.trans (hx26_2.trans (hx26_1.trans hx26))))))))))))
  refine Reaches.mono_pre
    (P' := (ptsTo skPtr dqSk skPre ∗ ptsTo (skPtr + 0xc20#64) dqSk hPk ∗ ptsTo (skPtr + 0xc40#64) dqSk z) ∗
      (ptsToUninit (spF + 0x10c0#64) 32 ∗ ptsToUninit (spF + 0x10e0#64) 32) ∗ _)
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  rw [← hsk_split, ← hs10c0_split]
  refine Reaches.mono_pre
    (by dsimp only [hPk, z, kr, kRejPre]; sep_frame)
    (hcont rbOut hsp_out hx29_out hx19_out hx20_out hx22_out hx24_out hx26_out)

end DecapsHashes

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt1
