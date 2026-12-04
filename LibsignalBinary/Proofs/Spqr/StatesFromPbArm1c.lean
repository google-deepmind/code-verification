/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbArm1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm1b
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 1 Part C: `PolyEncoder::from_pb` & Post-Auth Drops (`StatesFromPbArm1c`)

Proves `0x0f70..0x0fd0` (`PolyEncoder::from_pb` copy, call, and tag branch) and post-auth error
cleanup chains (`0x1668..0x16bc` and `0x0fe0..0x1018`) for jump-table Arm `1` (`keysSampled`) in
`LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm1c

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU8
  ptsToU64 ptsToUninit regsOwn StackBelow Reaches emp_sepConj sepConj_assoc sepConj_mono_right
  sepExists_intro sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_intro_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add)
open Carbon.Pure (readSlice writeSlice readSlice_length)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolyEncoder PolynomialEncoder V1State
  States pbToProtoPolyEncoder spqrPolyApi spqrAuthApi
  DECAPSULATION_KEY_SIZE ENCAPSULATION_KEY_SIZE)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord ProtoPolyEncoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (polyEncoderFromPb_isOk)
open LibsignalBinary.Proofs.Spqr.StatesDefs (PolyEncoderFromPbOutOwn polyErrTagByte
  polyEncoderFromPbCallSpec_frameX16 polyEncoderFromPbCallSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbDeps
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok
  add_ofNat_bound ofNat64_ne_nicheMinus1)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (reaches_bupd_in reaches_rw_in
  reaches_merge_uninit_in forget_u64 forget_optNiche_none reclaim_ite_buf
  cbz_zero_of_lt cbz_ne_zero cmn_minus1_beq_iff jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (optEncPhys optEncSlots
  statesFromPbPhysNeed statesFromPbSlotsNeed statesSubStackNeed
  CsStatesFrame StatesCalleeSavedSlots csStatesFrame_step csStatesFrame_after_call)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (ProtoPolyEncHeap unpack_polyEncoderTag64)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (leBytes64_word64_readSlice8
  leBytes128_word128_readSlice16 ws_split_at15)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ClonedVecBuf reclaim_clonedVecBuf
  materialize_bytes_in)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (shiftStatesAt shiftStatesAt_addr
  flatMap_leBytes32_len statesCodeAtomLoaded_subslice)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm1a (merge_pts_off polyEncTag64_ne_two
  bfi_lsr8_reassemble src48_slices_eq OptEncHeap repack_optPolyEnc_some
  IteBuf Arm1AuthEnv Arm1Goal arm1_err_16bc)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm1b (arm1_ok_18f0)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  polyEncoderFromPbCallSpec_frameX16 polyEncoderFromPbCallSpec_frameX30

/-! ## 1. Sub-Atom `0x0f70..0x0fcc` & Post-Auth Error Exits (`0x1668..0x16bc`) -/

private def sub0f70Words : List (BitVec 32) :=
  [0xb10006df#32, 0x54000a00#32, 0xf942f7e8#32, 0x2a1a03e0#32, 0xb378de80#32, 0xb100051f#32, 0x54003700#32,
   0x3dc02780#32, 0xf901cbe8#32, 0x910d83f7#32, 0x3957c3e8#32, 0xf9405389#32, 0x910e43e1#32, 0x3d80efe0#32,
   0x3cc79380#32, 0x390e63e8#32, 0xf9404788#32, 0xf9007be0#32, 0x911dc3e0#32, 0xf90033f5#32, 0xf901e3e9#32,
   0x3c8392e0#32, 0xf901d7e8#32]
private def sub0f70Atom : CodeAtom :=
  { id := { unit := "_spqr_sub0f70", idx := 0 }, align := 4,
    bytes := sub0f70Words.flatMap leBytes32, relocs := [] }
set_option maxRecDepth 65536 in
private theorem codeAtomLoaded_sub0f70 {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded sub0f70Atom (shiftStatesAt pl 0xf70#64) :=
  statesCodeAtomLoaded_subslice (off := 0xf70) (nw := 23) (by omega) rfl rfl
    (flatMap_leBytes32_len sub0f70Words) (by decide) (by omega) (by decide)

private theorem mov_w_eq (w : BitVec 64) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 w)) = BitVec.truncate 32 w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi, show i < 64 by omega]

private theorem merge_uninit_at (sp0 : BitVec 64) (o1 o2 m n sum : Nat)
    (ho : o1 + m = o2 := by decide) (hs : m + n = sum := by decide) (hb : m + n ≤ 2 ^ 64 := by decide) :
    (ptsToUninit (sp0 + BitVec.ofNat 64 o1) m ∗ ptsToUninit (sp0 + BitVec.ofNat 64 o2) n) =
      ptsToUninit (sp0 + BitVec.ofNat 64 o1) sum := by
  subst ho hs
  rw [ptsToUninit_add (addr := sp0 + BitVec.ofNat 64 o1) (m := m) (n := n) hb,
    BitVec.add_assoc, BitVec.ofNat_add]

private abbrev ErrBase {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs) (sretPtr pbPtr ptrDk : BitVec 64)
    (u : V1State.Unchunked.HeaderSent) (capDk subSN pa sa : Nat) : SepProp :=
  let sp0 := rb0.sp - 0x980#64
  StackBelow sp0 subSN ∗ ptsToUninit sretPtr 0x3a0 ∗
    ptsToU64 (sp0 + 0xe8#64) .full ptrDk ∗ StatesCalleeSavedSlots rb0 sp0 ∗
    IteBuf m ptrDk u.dk capDk ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa

section Arm1cBody

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop}
  {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
  {pb : V1State} {v : V1State.Chunked.KeysSampled} {u : V1State.Unchunked.HeaderSent}
  {a : ProtoAuthenticator} {ptrEk ptrDk : BitVec 64} {capEk capDk : Nat}
  {src48 : List (BitVec 8)} {pa0 sa0 : Nat}

private theorem arm1_err_16a4
    (ae : Arm1AuthEnv deps rb0 pbPtr sretPtr pb v u a ptrEk ptrDk capEk capDk src48 pa0 sa0)
    (rb : MachineRegs) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx21 : rb.x21 = BitVec.ofNat 64 capDk)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x16a4#64)
      (ctx ∗ regsOwn rb ∗ ErrBase m rb0 sretPtr pbPtr ptrDk u capDk (statesSubStackNeed deps) pa sa ∗
        ptsToUninit sp0 0xe8 ∗ ptsToUninit (sp0 + 0xf0#64) 0x820 ∗ ptsToUninit (sp0 + 0x918#64) 8)
      (Arm1Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [ErrBase, IteBuf]
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have he8_bnd : (sp0 + 0xe8#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound ae.env.hb.sp0_bound (by decide)
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x21 := BitVec.ofNat 64 capDk } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx21 ⊢; rw [hsp, hx19, hx21]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x16a4; sym_branch hcond
  · simp only [cbz_zero_of_lt ae.vdk.hc63 hcond, ↓reduceIte, emp_sepConj]; sym_steps to 0x16bc
    refine reaches_bupd_in (forget_u64 (sp0 + 0xe8#64) ptrDk) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in sp0 0xe8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in sp0 0xf0 0x820 (by decide) (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm1_err_16bc ae.env _ pa sa herr rfl
        (csStatesFrame_step hcsF _) rfl rfl hpa hsa) (by sep_perm)
  · have hcdk_ne : capDk ≠ 0 := cbz_ne_zero hcond
    have _hpdk_ne := ae.vdk.hne; have _hven := ae.env.hpl.ven_states_from_pb 0x16b4 (by decide)
    refine reaches_bupd_in (reclaim_ite_buf m ptrDk u.dk capDk ae.vdk.hle (by have := ae.vdk.hc63; omega))
      (by sep_frame; exact Entails.rfl) ?_
    simp only [hcdk_ne, ↓reduceIte]; sym_steps to 0x16b4
    sym_call (dealloc_no_refund_ok deps ptrDk capDk pa sa)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    sym_steps to 0x16bc
    refine reaches_bupd_in (forget_u64 (sp0 + 0xe8#64) ptrDk) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in sp0 0xe8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in sp0 0xf0 0x820 (by decide) (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm1_err_16bc ae.env _ pa sa herr (by dsimp only; rfl)
        (csStatesFrame_step hcs1 _) rfl rfl hpa hsa) (by sep_perm)

private theorem arm1_err_169c
    (ae : Arm1AuthEnv deps rb0 pbPtr sretPtr pb v u a ptrEk ptrDk capEk capDk src48 pa0 sa0)
    (rb : MachineRegs) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcek_ne : capEk ≠ 0) (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = ptrEk) (hx1 : rb.x1 = BitVec.ofNat 64 capEk)
    (hx19 : rb.x19 = sretPtr) (hx21 : rb.x21 = BitVec.ofNat 64 capDk)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x169c#64)
      (ctx ∗ regsOwn rb ∗ ErrBase m rb0 sretPtr pbPtr ptrDk u capDk (statesSubStackNeed deps) pa sa ∗
        ptsToUninit sp0 0xe8 ∗ ptsToUninit (sp0 + 0xf0#64) 0x820 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
        IteBuf m ptrEk u.ek capEk)
      (Arm1Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [ErrBase, IteBuf]
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have _hpek_ne := ae.vek.hne; have _hven := ae.env.hpl.ven_states_from_pb 0x16a0 (by decide)
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hrb : rb =
      { rb with
        sp := sp0, x0 := ptrEk, x1 := BitVec.ofNat 64 capEk,
        x19 := sretPtr, x21 := BitVec.ofNat 64 capDk } := by
    cases rb; dsimp only [sp0] at hsp hx0 hx1 hx19 hx21 ⊢; rw [hsp, hx0, hx1, hx19, hx21]
  conv in regsOwn _ => rw [hrb]
  refine reaches_bupd_in (reclaim_ite_buf m ptrEk u.ek capEk ae.vek.hle (by have := ae.vek.hc63; omega))
    (by sep_frame; exact Entails.rfl) ?_
  simp only [hcek_ne, ↓reduceIte]; dsimp only [sp0] at *
  sym_steps to 0x16a0; sym_call (dealloc_no_refund_ok deps ptrEk capEk pa sa)
  have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
  exact jump_join (arm1_err_16a4 ae _ pa sa herr hcs1 rfl rfl rfl hpa hsa)
    (by dsimp only [ErrBase, IteBuf]; sep_perm)

private theorem arm1_err_1690
    (ae : Arm1AuthEnv deps rb0 pbPtr sretPtr pb v u a ptrEk ptrDk capEk capDk src48 pa0 sa0)
    (rb : MachineRegs) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = BitVec.ofNat 64 capEk)
    (hx21 : rb.x21 = BitVec.ofNat 64 capDk)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1690#64)
      (ctx ∗ regsOwn rb ∗ ErrBase m rb0 sretPtr pbPtr ptrDk u capDk (statesSubStackNeed deps) pa sa ∗
        ptsToUninit sp0 0xe0 ∗ ptsToU64 (sp0 + 0xe0#64) .full ptrEk ∗
        ptsToUninit (sp0 + 0xf0#64) 0x820 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
        IteBuf m ptrEk u.ek capEk)
      (Arm1Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [ErrBase]
  let sp0 := rb0.sp - 0x980#64; have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have he0_bnd : (sp0 + 0xe0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound ae.env.hb.sp0_bound (by decide)
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x20 := BitVec.ofNat 64 capEk, x21 := BitVec.ofNat 64 capDk } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx20 hx21 ⊢; rw [hsp, hx19, hx20, hx21]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *; sym_steps to 0x1694
  refine reaches_bupd_in (forget_u64 (sp0 + 0xe0#64) ptrEk) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0xe0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_branch hcond
  · dsimp only [IteBuf]; simp only [cbz_zero_of_lt ae.vek.hc63 hcond, ↓reduceIte]
    exact jump_join (arm1_err_16a4 ae _ pa sa herr (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa)
      (by dsimp only [ErrBase, IteBuf]; sep_perm)
  · sym_steps to 0x169c
    exact jump_join (arm1_err_169c ae _ pa sa herr (cbz_ne_zero hcond)
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl hpa hsa) (by dsimp only [ErrBase]; sep_perm)

private theorem arm1_err_167c
    (ae : Arm1AuthEnv deps rb0 pbPtr sretPtr pb v u a ptrEk ptrDk capEk capDk src48 pa0 sa0)
    (rb : MachineRegs) (dstMk : BitVec 64) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = BitVec.ofNat 64 capEk)
    (hx21 : rb.x21 = BitVec.ofNat 64 capDk)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x167c#64)
      (ctx ∗ regsOwn rb ∗ ErrBase m rb0 sretPtr pbPtr ptrDk u capDk (statesSubStackNeed deps) pa sa ∗
        ptsToUninit sp0 0xd0 ∗ ptsToU64 (sp0 + 0xd0#64) .full dstMk ∗
        ptsToUninit (sp0 + 0xd8#64) 8 ∗ ptsToU64 (sp0 + 0xe0#64) .full ptrEk ∗
        ptsToUninit (sp0 + 0xf0#64) 0x820 ∗
        ptsToU64 (sp0 + 0x918#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
        ClonedVecBuf m dstMk a.macKey ∗ IteBuf m ptrEk u.ek capEk)
      (Arm1Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [ErrBase]; let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have hd0_bnd : (sp0 + 0xd0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound ae.env.hb.sp0_bound (by decide)
  have h918_bnd : (sp0 + 0x918#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound ae.env.hb.sp0_bound (by decide)
  have h920_sub : (sp0 + 0x920#64) - 8#64 = sp0 + 0x918#64 := by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  refine reaches_bupd_in (reclaim_clonedVecBuf m dstMk a.macKey) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre
    (show _ ⊢ ⌜dstMk ≠ 0#64 ∧ dstMk.toNat + a.macKey.length ≤ 2 ^ 64 ∧ a.macKey.length < 2 ^ 63⌝ ∗ _
      by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun ⟨_hdst_ne, _, hmk63⟩ => ?_)
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x20 := BitVec.ofNat 64 capEk,
        x21 := BitVec.ofNat 64 capDk, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx20 hx21 hx29 ⊢; rw [hsp, hx19, hx20, hx21, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *; sym_steps to 0x1680; sym_branch hcond
  · simp only [cbz_zero_of_lt hmk63 hcond, ↓reduceIte, emp_sepConj]
    refine reaches_bupd_in (forget_u64 (sp0 + 0xd0#64) dstMk) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 (sp0 + 0x918#64) 0#64) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in sp0 0xd0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in sp0 0xd8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm1_err_1690 ae _ pa sa herr (csStatesFrame_step hcsF _) rfl rfl rfl rfl hpa hsa)
      (by dsimp only [ErrBase]; sep_perm)
  · simp only [cbz_ne_zero hcond, ↓reduceIte]
    have _hven := ae.env.hpl.ven_states_from_pb 0x168c (by decide)
    sym_steps to 0x168c; sym_call (dealloc_no_refund_ok deps dstMk a.macKey.length pa sa)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    refine reaches_bupd_in (forget_u64 (sp0 + 0xd0#64) dstMk) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 (sp0 + 0x918#64) (BitVec.ofNat 64 a.macKey.length))
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in sp0 0xd0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in sp0 0xd8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm1_err_1690 ae _ pa sa herr hcs1 rfl rfl rfl rfl hpa hsa) (by dsimp only [ErrBase]; sep_perm)

private theorem arm1_err_1668
    (ae : Arm1AuthEnv deps rb0 pbPtr sretPtr pb v u a ptrEk ptrDk capEk capDk src48 pa0 sa0)
    (rb : MachineRegs) (dstRk dstMk : BitVec 64) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = dstRk) (hx19 : rb.x19 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 capDk)
    (hx22 : rb.x22 = BitVec.ofNat 64 a.rootKey.length)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1668#64)
      (ctx ∗ regsOwn rb ∗ ErrBase m rb0 sretPtr pbPtr ptrDk u capDk (statesSubStackNeed deps) pa sa ∗
        ptsToUninit sp0 0xd0 ∗ ptsToU64 (sp0 + 0xd0#64) .full dstMk ∗
        ptsToUninit (sp0 + 0xd8#64) 8 ∗ ptsToU64 (sp0 + 0xe0#64) .full ptrEk ∗
        ptsToUninit (sp0 + 0xf0#64) 8 ∗ ptsToU64 (sp0 + 0xf8#64) .full (BitVec.ofNat 64 capEk) ∗
        ptsToUninit (sp0 + 0x100#64) 0x810 ∗
        ptsToU64 (sp0 + 0x918#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ IteBuf m ptrEk u.ek capEk)
      (Arm1Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [ErrBase]; let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have hf8_bnd : (sp0 + 0xf8#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound ae.env.hb.sp0_bound (by decide)
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  refine reaches_bupd_in (reclaim_clonedVecBuf m dstRk a.rootKey) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre
    (show _ ⊢ ⌜dstRk ≠ 0#64 ∧ dstRk.toNat + a.rootKey.length ≤ 2 ^ 64 ∧ a.rootKey.length < 2 ^ 63⌝ ∗ _
      by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun ⟨_hdst_ne, _, hrk63⟩ => ?_)
  have hrb : rb =
      { rb with
        sp := sp0, x0 := dstRk, x19 := sretPtr, x21 := BitVec.ofNat 64 capDk,
        x22 := BitVec.ofNat 64 a.rootKey.length, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx0 hx19 hx21 hx22 hx29 ⊢; rw [hsp, hx0, hx19, hx21, hx22, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *; sym_steps to 0x166c
  refine reaches_bupd_in (forget_u64 (sp0 + 0xf8#64) (BitVec.ofNat 64 capEk)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_rw_in (Entails.of_eq (merge_uninit_at sp0 0xf0 0xf8 8 8 0x10)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_rw_in (Entails.of_eq (merge_uninit_at sp0 0xf0 0x100 0x10 0x810 0x820)) (by sep_frame; exact Entails.rfl) ?_
  sym_branch hcond
  · simp only [cbz_zero_of_lt hrk63 hcond, ↓reduceIte, emp_sepConj]
    exact jump_join (arm1_err_167c ae _ dstMk pa sa herr (csStatesFrame_step hcsF _)
        rfl rfl rfl rfl rfl hpa hsa) (by dsimp only [ErrBase]; sep_perm)
  · simp only [cbz_ne_zero hcond, ↓reduceIte]
    have _hven := ae.env.hpl.ven_states_from_pb 0x1678 (by decide)
    sym_steps to 0x1678; sym_call (dealloc_no_refund_ok deps dstRk a.rootKey.length pa sa)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    exact jump_join (arm1_err_167c ae _ dstMk pa sa herr hcs1 rfl rfl rfl rfl rfl hpa hsa)
      (by dsimp only [ErrBase]; sep_perm)

/-! ## 2. Post-`PolyEncoder::from_pb` Error Exits (`0x0fe0..0x1018`) & Tag Branch (`0x0fd0`) -/

private theorem arm1_err_1008
    (ae : Arm1AuthEnv deps rb0 pbPtr sretPtr pb v u a ptrEk ptrDk capEk capDk src48 pa0 sa0)
    (rb : MachineRegs) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx26 : rb.x26 = BitVec.ofNat 64 capEk)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1008#64)
      (ctx ∗ regsOwn rb ∗ ErrBase m rb0 sretPtr pbPtr ptrDk u capDk (statesSubStackNeed deps) pa sa ∗
        ptsToUninit sp0 0x60 ∗ ptsToU64 (sp0 + 0x60#64) .full (BitVec.ofNat 64 capDk) ∗
        ptsToUninit (sp0 + 0x68#64) 0x78 ∗ ptsToU64 (sp0 + 0xe0#64) .full ptrEk ∗
        ptsToUninit (sp0 + 0xf0#64) 0x820 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗ IteBuf m ptrEk u.ek capEk)
      (Arm1Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [ErrBase]; let sp0 := rb0.sp - 0x980#64; have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have h60_bnd : (sp0 + 0x60#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound ae.env.hb.sp0_bound (by decide)
  have he0_bnd : (sp0 + 0xe0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound ae.env.hb.sp0_bound (by decide)
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x26 := BitVec.ofNat 64 capEk } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx26 ⊢; rw [hsp, hx19, hx26]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *; sym_steps to 0x1010
  refine reaches_bupd_in (forget_u64 (sp0 + 0x60#64) (BitVec.ofNat 64 capDk)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0xe0#64) ptrEk) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0x60 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0x68 0x78 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0xe0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_branch hcond
  · dsimp only [IteBuf]; simp only [cbz_zero_of_lt ae.vek.hc63 hcond, ↓reduceIte]
    exact jump_join (arm1_err_16a4 ae _ pa sa herr (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa)
      (by dsimp only [ErrBase, IteBuf]; sep_perm)
  · sym_steps to 0x169c
    exact jump_join (arm1_err_169c ae _ pa sa herr (cbz_ne_zero hcond)
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl hpa hsa) (by dsimp only [ErrBase]; sep_perm)

private theorem arm1_err_0ff4
    (ae : Arm1AuthEnv deps rb0 pbPtr sretPtr pb v u a ptrEk ptrDk capEk capDk src48 pa0 sa0)
    (rb : MachineRegs) (dstMk : BitVec 64) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx26 : rb.x26 = BitVec.ofNat 64 capEk)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0ff4#64)
      (ctx ∗ regsOwn rb ∗ ErrBase m rb0 sretPtr pbPtr ptrDk u capDk (statesSubStackNeed deps) pa sa ∗
        ptsToUninit sp0 0x60 ∗ ptsToU64 (sp0 + 0x60#64) .full (BitVec.ofNat 64 capDk) ∗
        ptsToUninit (sp0 + 0x68#64) 0x68 ∗ ptsToU64 (sp0 + 0xd0#64) .full dstMk ∗
        ptsToUninit (sp0 + 0xd8#64) 8 ∗ ptsToU64 (sp0 + 0xe0#64) .full ptrEk ∗
        ptsToUninit (sp0 + 0xf0#64) 0x820 ∗
        ptsToU64 (sp0 + 0x918#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
        ClonedVecBuf m dstMk a.macKey ∗ IteBuf m ptrEk u.ek capEk)
      (Arm1Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [ErrBase]; let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have hd0_bnd : (sp0 + 0xd0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound ae.env.hb.sp0_bound (by decide)
  have h918_bnd : (sp0 + 0x918#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound ae.env.hb.sp0_bound (by decide)
  have h920_sub : (sp0 + 0x920#64) - 8#64 = sp0 + 0x918#64 := by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  refine reaches_bupd_in (reclaim_clonedVecBuf m dstMk a.macKey) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre
    (show _ ⊢ ⌜dstMk ≠ 0#64 ∧ dstMk.toNat + a.macKey.length ≤ 2 ^ 64 ∧ a.macKey.length < 2 ^ 63⌝ ∗ _
      by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun ⟨_hdst_ne, _, hmk63⟩ => ?_)
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x26 := BitVec.ofNat 64 capEk, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx26 hx29 ⊢; rw [hsp, hx19, hx26, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *; sym_steps to 0x0ff8; sym_branch hcond
  · simp only [cbz_zero_of_lt hmk63 hcond, ↓reduceIte, emp_sepConj]
    refine reaches_bupd_in (forget_u64 (sp0 + 0xd0#64) dstMk) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 (sp0 + 0x918#64) 0#64) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq (merge_uninit_at sp0 0x68 0xd0 0x68 8 0x70)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq (merge_uninit_at sp0 0x68 0xd8 0x70 8 0x78)) (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm1_err_1008 ae _ pa sa herr (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa)
      (by dsimp only [ErrBase]; sep_perm)
  · simp only [cbz_ne_zero hcond, ↓reduceIte]
    have _hven := ae.env.hpl.ven_states_from_pb 0x1004 (by decide)
    sym_steps to 0x1004; sym_call (dealloc_no_refund_ok deps dstMk a.macKey.length pa sa)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    refine reaches_bupd_in (forget_u64 (sp0 + 0xd0#64) dstMk) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 (sp0 + 0x918#64) (BitVec.ofNat 64 a.macKey.length)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq (merge_uninit_at sp0 0x68 0xd0 0x68 8 0x70)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq (merge_uninit_at sp0 0x68 0xd8 0x70 8 0x78)) (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm1_err_1008 ae _ pa sa herr hcs1 rfl rfl rfl hpa hsa) (by dsimp only [ErrBase]; sep_perm)

private theorem arm1_err_0fe0
    (ae : Arm1AuthEnv deps rb0 pbPtr sretPtr pb v u a ptrEk ptrDk capEk capDk src48 pa0 sa0)
    (rb : MachineRegs) (dstRk dstMk : BitVec 64) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx22 : rb.x22 = BitVec.ofNat 64 a.rootKey.length)
    (hx26 : rb.x26 = BitVec.ofNat 64 capEk)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0fe0#64)
      (ctx ∗ regsOwn rb ∗ ErrBase m rb0 sretPtr pbPtr ptrDk u capDk (statesSubStackNeed deps) pa sa ∗
        ptsToUninit sp0 0x60 ∗ ptsToU64 (sp0 + 0x60#64) .full (BitVec.ofNat 64 capDk) ∗
        ptsToUninit (sp0 + 0x68#64) 0x68 ∗ ptsToU64 (sp0 + 0xd0#64) .full dstMk ∗
        ptsToUninit (sp0 + 0xd8#64) 8 ∗ ptsToU64 (sp0 + 0xe0#64) .full ptrEk ∗
        ptsToU64 (sp0 + 0xf0#64) .full dstRk ∗ ptsToUninit (sp0 + 0xf8#64) 0x818 ∗
        ptsToU64 (sp0 + 0x918#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ IteBuf m ptrEk u.ek capEk)
      (Arm1Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [ErrBase]; let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have hf0_bnd : (sp0 + 0xf0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound ae.env.hb.sp0_bound (by decide)
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  refine reaches_bupd_in (reclaim_clonedVecBuf m dstRk a.rootKey) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre
    (show _ ⊢ ⌜dstRk ≠ 0#64 ∧ dstRk.toNat + a.rootKey.length ≤ 2 ^ 64 ∧ a.rootKey.length < 2 ^ 63⌝ ∗ _
      by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun ⟨_hdst_ne, _, hrk63⟩ => ?_)
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x22 := BitVec.ofNat 64 a.rootKey.length,
        x26 := BitVec.ofNat 64 capEk, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx22 hx26 hx29 ⊢; rw [hsp, hx19, hx22, hx26, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *; sym_steps to 0x0fe0; sym_branch hcond
  · simp only [cbz_zero_of_lt hrk63 hcond, ↓reduceIte, emp_sepConj]
    refine reaches_bupd_in (forget_u64 (sp0 + 0xf0#64) dstRk) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq (merge_uninit_at sp0 0xf0 0xf8 8 0x818 0x820)) (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm1_err_0ff4 ae _ dstMk pa sa herr (csStatesFrame_step hcsF _)
        rfl rfl rfl rfl hpa hsa) (by dsimp only [ErrBase]; sep_perm)
  · simp only [cbz_ne_zero hcond, ↓reduceIte]
    have _hven := ae.env.hpl.ven_states_from_pb 0x0ff0 (by decide)
    sym_steps to 0x0ff0; sym_call (dealloc_no_refund_ok deps dstRk a.rootKey.length pa sa)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    refine reaches_bupd_in (forget_u64 (sp0 + 0xf0#64) dstRk) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq (merge_uninit_at sp0 0xf0 0xf8 8 0x818 0x820)) (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm1_err_0ff4 ae _ dstMk pa sa herr hcs1 rfl rfl rfl rfl hpa hsa) (by dsimp only [ErrBase]; sep_perm)

private theorem arm1_after_enc_0fd0
    (ae : Arm1AuthEnv deps rb0 pbPtr sretPtr pb v u a ptrEk ptrDk capEk capDk src48 pa0 sa0)
    (rb : MachineRegs) (dstRk dstMk : BitVec 64) (epb : PolynomialEncoder)
    (encRes : Except CryptoVerification.LibsignalSpqrV1.PolynomialError PolyEncoder) (pa3 sa3 : Nat)
    (hsnd : v.sendingHdr = some epb)
    (hencPb : PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok encRes)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx22 : rb.x22 = BitVec.ofNat 64 a.rootKey.length)
    (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x360#64)
    (hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x250#64)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa3 : pa0 - statesFromPbPhysNeed deps pb ≤ pa3)
    (hsa3 : sa0 - statesFromPbSlotsNeed deps pb ≤ sa3) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0fd0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x60 ∗ ptsToU64 (sp0 + 0x60#64) .full (BitVec.ofNat 64 capDk) ∗
        ptsToUninit (sp0 + 0x68#64) 0x10 ∗ ptsToU64 (sp0 + 0x78#64) .full u.epoch ∗
        ptsToUninit (sp0 + 0x80#64) 0x50 ∗ ptsToU64 (sp0 + 0xd0#64) .full dstMk ∗
        ptsToU64 (sp0 + 0xd8#64) .full (BitVec.ofNat 64 u.dk.length) ∗
        ptsToU64 (sp0 + 0xe0#64) .full ptrEk ∗ ptsToU64 (sp0 + 0xe8#64) .full ptrDk ∗
        ptsToU64 (sp0 + 0xf0#64) .full dstRk ∗
        ptsToU64 (sp0 + 0xf8#64) .full (BitVec.ofNat 64 capEk) ∗
        ptsToUninit (sp0 + 0x100#64) 0x670 ∗
        PolyEncoderFromPbOutOwn m.Block (sp0 + 0x770#64) encRes ∗
        ptsToUninit (sp0 + 0x900#64) 0x10 ∗
        ptsToU64 (sp0 + 0x918#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
        StatesCalleeSavedSlots rb0 sp0 ∗ ClonedVecBuf m dstRk a.rootKey ∗
        ClonedVecBuf m dstMk a.macKey ∗ IteBuf m ptrEk u.ek capEk ∗ IteBuf m ptrDk u.dk capDk ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa3 sa3)
      (Arm1Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only; let sp0 := rb0.sp - 0x980#64; have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have hf8_bnd : (sp0 + 0xf8#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound ae.env.hb.sp0_bound (by decide)
  have h770_bnd : (sp0 + 0x770#64).toNat + 0x190 ≤ 2 ^ 64 := add_ofNat_bound ae.env.hb.sp0_bound (by decide)
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x22 := BitVec.ofNat 64 a.rootKey.length,
        x23 := sp0 + 0x360#64, x25 := sp0 + 0x250#64, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx22 hx23 hx25 hx29 ⊢; rw [hsp, hx19, hx22, hx23, hx25, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  rcases encRes with polyErr | enc
  · dsimp only [PolyEncoderFromPbOutOwn]
    refine Reaches.mono_pre (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x190 ≤ 2 ^ 64⌝ ∗ _
        by sep_frame; exact Entails.rfl) (Reaches.pure_left fun _ => ?_)
    sym_steps to 0x0fe0
    refine reaches_bupd_in (forget_u64 (sp0 + 0x78#64) u.epoch) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 (sp0 + 0xd8#64) (BitVec.ofNat 64 u.dk.length)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 (sp0 + 0xf8#64) (BitVec.ofNat 64 capEk)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 (sp0 + 0x770#64) 2#64) (by sep_frame; exact Entails.rfl) ?_
    have hu8 : ptsToU8 ((sp0 + 0x770#64) + 8#64) .full (polyErrTagByte polyErr) ⊢
        |==> ptsToUninit (sp0 + 0x778#64) 1 := by
      rw [show (sp0 + 0x770#64) + 8#64 = sp0 + 0x778#64 by rw [BitVec.add_assoc]; rfl]
      exact ptsTo_uninit_of_full _ _
    refine reaches_bupd_in hu8 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq (merge_uninit_at sp0 0x68 0x78 0x10 8 0x18)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq (merge_uninit_at sp0 0x68 0x80 0x18 0x50 0x68)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq (merge_uninit_at sp0 0x770 0x778 8 1 9)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (sp0 + 0x770#64) 9 (0x190 - 9) (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq (merge_uninit_at sp0 0xf8 0x100 8 0x670 0x678)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq (merge_uninit_at sp0 0xf8 0x770 0x678 0x190 0x808)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq (merge_uninit_at sp0 0xf8 0x900 0x808 0x10 0x818)) (by sep_frame; exact Entails.rfl) ?_
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      simp [States.from_pb, ae.env.hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.from_pb,
        ae.huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.from_pb,
        ae.hdk_len, ae.hek_len, DECAPSULATION_KEY_SIZE, ENCAPSULATION_KEY_SIZE, ae.hauth,
        CryptoVerification.LibsignalSpqrV1.encoderFromPbStateDecode, hsnd, spqrPolyApi,
        hencPb, Except.mapError, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
        Bind.bind, Except.bind, Functor.map, Except.map]
    exact jump_join (arm1_err_0fe0 ae _ dstRk dstMk pa3 sa3 herr
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl hpa3 hsa3)
      (by dsimp only [ErrBase, ptsToU64, sp0]; sep_perm)
  · dsimp only [PolyEncoderFromPbOutOwn]
    refine reaches_rw_in (unpack_polyEncoderTag64 m.Block ((rb0.sp - 0x980#64) + 0x770#64) enc)
      (by sep_frame; exact Entails.rfl) ?_
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun core388 => Reaches.exists_left fun pad4 => Reaches.mono_pre
      (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x190 ≤ 2 ^ 64 ∧ core388.length = 388 ∧ pad4.length = 4⌝ ∗ _
        by sep_frame; exact Entails.rfl) (Reaches.pure_left fun ⟨_, hcore, hpad4⟩ => ?_)
    have hm392 : (ptsTo (((rb0.sp - 0x980#64) + 0x770#64) + 8#64) .full core388 ∗
        ptsTo (((rb0.sp - 0x980#64) + 0x770#64) + 0x18c#64) .full pad4) =
        ptsTo ((rb0.sp - 0x980#64) + 0x778#64) .full (core388 ++ pad4) := by
      rw [ptsTo_append (by simp [hcore, hpad4]), hcore]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine reaches_rw_in (Entails.of_eq hm392) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x0fdc; sym_branch hcond
    · refine reaches_bupd_in (forget_u64 (sp0 + 0xf8#64) (BitVec.ofNat 64 capEk)) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_rw_in (Entails.of_eq (merge_uninit_at sp0 0xf8 0x100 8 0x670 0x678)) (by sep_frame; exact Entails.rfl) ?_
      exact jump_join (arm1_ok_18f0 ae _ dstRk dstMk epb enc core388 pad4 pa3 sa3 hsnd hencPb
          hcore hpad4 (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl hpa3 hsa3)
        (by dsimp only [ptsToU64, sp0]; sep_perm)
    · exact Bool.noConfusion ((polyEncTag64_ne_two enc).symm.trans hcond)

/-! ## 3. `0x0f70..0x0fcc` (`PolyEncoder::from_pb` Copy & Dispatch) -/

/-- Entry at `0x0f70` after inline `Authenticator` clone and input `auth` deallocation. -/
theorem arm1_at_0f70
    (ae : Arm1AuthEnv deps rb0 pbPtr sretPtr pb v u a ptrEk ptrDk capEk capDk src48 pa0 sa0)
    (rb : MachineRegs) (dstRk dstMk wEnc0 : BitVec 64) (pa2 sa2 : Nat)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = dstRk >>> 8)
    (hx21 : rb.x21 = BitVec.ofNat 64 capDk)
    (hx22 : rb.x22 = BitVec.ofNat 64 a.rootKey.length)
    (hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x250#64)
    (hx26 : rb.x26 = dstRk) (hx28 : rb.x28 = pbPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa2 : optEncPhys deps v.sendingHdr ≤ pa2)
    (hsa2 : optEncSlots deps v.sendingHdr ≤ sa2)
    (hpa_fin : pa0 - statesFromPbPhysNeed deps pb ≤ pa2 - optEncPhys deps v.sendingHdr)
    (hsa_fin : sa0 - statesFromPbSlotsNeed deps pb ≤ sa2 - optEncSlots deps v.sendingHdr) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0f70#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x78 ∗ ptsToU64 (sp0 + 0x78#64) .full u.epoch ∗
        ptsToUninit (sp0 + 0x80#64) 0x50 ∗ ptsToU64 (sp0 + 0xd0#64) .full dstMk ∗
        ptsToU64 (sp0 + 0xd8#64) .full (BitVec.ofNat 64 u.dk.length) ∗
        ptsToU64 (sp0 + 0xe0#64) .full ptrEk ∗ ptsToU64 (sp0 + 0xe8#64) .full ptrDk ∗
        ptsToUninit (sp0 + 0xf0#64) 8 ∗ ptsToU64 (sp0 + 0xf8#64) .full (BitVec.ofNat 64 capEk) ∗
        ptsToUninit (sp0 + 0x100#64) 0x4e8 ∗ ptsToU64 (sp0 + 0x5e8#64) .full wEnc0 ∗
        ptsTo (sp0 + 0x5f0#64) .full src48 ∗ ptsToUninit (sp0 + 0x620#64) 0x2f0 ∗
        ptsToU64 (sp0 + 0x918#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
        StatesCalleeSavedSlots rb0 sp0 ∗ ClonedVecBuf m dstRk a.rootKey ∗
        ClonedVecBuf m dstMk a.macKey ∗ IteBuf m ptrEk u.ek capEk ∗ IteBuf m ptrDk u.dk capDk ∗
        ptsToUninit pbPtr 0x78 ∗ ptsTo (pbPtr + 0x78#64) .full src48 ∗
        OptEncHeap m.Block v.sendingHdr wEnc0 src48 ∗ ptsToUninit (pbPtr + 0xa8#64) 56 ∗
        m.Heap pa2 sa2)
      (Arm1Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only; let sp0 := rb0.sp - 0x980#64
  have hsp0_16 := ae.env.hb.sp0_align16; have hsp0_bnd := ae.env.hb.sp0_bound
  have hcode := ae.env.hcode; have h48 := ae.h48
  have hrk63 : a.rootKey.length < 2 ^ 63 := by have := ae.hrk_max; unfold MAX_MALLOC_REQ at this; omega
  have hp78_bnd : (pbPtr + 0x78#64).toNat + 48 ≤ 2 ^ 64 := add_ofNat_bound ae.env.hb.hpb_bnd (by decide)
  have h390_bnd : (sp0 + 0x390#64).toNat + 0x38 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h399_bnd : (sp0 + 0x399#64).toNat + 23 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h5e8_bnd : (sp0 + 0x5e8#64).toNat + 0x38 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h5f0_bnd : (sp0 + 0x5f0#64).toNat + 48 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h770_bnd : (sp0 + 0x770#64).toNat + 0x190 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x20 := dstRk >>> 8,
        x21 := BitVec.ofNat 64 capDk, x22 := BitVec.ofNat 64 a.rootKey.length,
        x25 := sp0 + 0x250#64, x26 := dstRk, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx20 hx21 hx22 hx25 hx26 hx28 hx29 ⊢
    rw [hsp, hx19, hx20, hx21, hx22, hx25, hx26, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  rcases hsnd : v.sendingHdr with _ | epb
  · dsimp only [OptEncHeap]
    refine Reaches.mono_pre (show _ ⊢ ⌜wEnc0 = vecNoneNicheWord⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun hwEnc0 => ?_)
    subst hwEnc0; simp only [optEncPhys, optEncSlots, hsnd, Nat.sub_zero] at hpa_fin hsa_fin
    have hsub : ctx ⊢ CodeAtomLoaded sub0f70Atom (shiftStatesAt pl 0x0f70#64) := hcode.trans codeAtomLoaded_sub0f70
    clear hcode; rw [← shiftStatesAt_addr pl (id := sub0f70Atom.id) 0x0f70#64 0x0000#64 0x0f70#64]
    sym_steps to 0x0004; sym_branch hcond
    · exfalso; exact ofNat64_ne_nicheMinus1 hrk63 ((cmn_minus1_beq_iff _).mp hcond)
    · sym_steps to 0x06f8
      rw [shiftStatesAt_addr pl (id := sub0f70Atom.id) 0x0f70#64 0x06f8#64 0x1668#64]; clear hsub
      refine reaches_bupd_in (forget_u64 (sp0 + 0x78#64) u.epoch) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_in (forget_u64 (sp0 + 0xd8#64) (BitVec.ofNat 64 u.dk.length)) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_in
        (forget_optNiche_none (sp0 + 0x5e8#64) vecNoneNicheWord src48 0x38 (by decide) (by omega))
        (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      have hsrc_u : ptsTo (pbPtr + 0x78#64) .full src48 ⊢ |==> ptsToUninit (pbPtr + 0x78#64) 0x30 := by
        simpa [h48] using ptsTo_uninit_of_full (pbPtr + 0x78#64) src48
      refine reaches_bupd_in hsrc_u (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in sp0 0x78 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in sp0 0x80 0x50 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_rw_in (Entails.of_eq (merge_uninit_at sp0 0x100 0x5e8 0x4e8 0x38 0x520)) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_rw_in (Entails.of_eq (merge_uninit_at sp0 0x100 0x620 0x520 0x2f0 0x810)) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in pbPtr 0x78 0x30 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in pbPtr 0xa8 0x38 (by decide) (by sep_frame; exact Entails.rfl) ?_
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
        simp [States.from_pb, ae.env.hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.from_pb,
          ae.huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.from_pb,
          ae.hdk_len, ae.hek_len, DECAPSULATION_KEY_SIZE, ENCAPSULATION_KEY_SIZE, ae.hauth,
          CryptoVerification.LibsignalSpqrV1.encoderFromPbStateDecode, hsnd,
          Bind.bind, Except.bind, Functor.map, Except.map]
      exact jump_join (arm1_err_1668 ae _ dstRk dstMk pa2 sa2 herr (csStatesFrame_step hcsF _) rfl
          (by
            dsimp only
            simp only [show (BitfieldOp.BFM == BitfieldOp.UBFM) = false from rfl, Bool.false_eq_true, ↓reduceIte]
            rw [mov_w_eq dstRk, bfi_lsr8_reassemble dstRk])
          rfl rfl rfl rfl hpa_fin hsa_fin)
        (by dsimp only [ErrBase, sp0]; simp only [Nat.reduceAdd]; sep_perm)
  · have hpack := repack_optPolyEnc_some m.Block (sp0 + 0x390#64) epb wEnc0 src48 h390_bnd h48
    dsimp only [OptEncHeap]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun cap0 => Reaches.mono_pre
      (show _ ⊢ ⌜cap0 < 2 ^ 63 ∧ wEnc0 = BitVec.ofNat 64 cap0⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨hc0, hwEnc0⟩ => ?_)
    subst hwEnc0; simp only [optEncPhys, optEncSlots, hsnd] at hpa2 hsa2 hpa_fin hsa_fin
    rw [ptsToUninit_add (addr := sp0) (m := 0x60) (n := 0x18) (by decide),
      ptsToUninit_add (addr := sp0 + 0x60#64) (m := 8) (n := 0x10) (by decide),
      ptsToUninit_add (addr := sp0 + 0x100#64) (m := 0x290) (n := 0x258) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rw [ptsToUninit_add (addr := sp0 + 0x390#64) (m := 8) (n := 0x250) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rw [ptsToUninit_add (addr := sp0 + 0x398#64) (m := 1) (n := 0x24f) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rw [ptsToUninit_add (addr := sp0 + 0x399#64) (m := 23) (n := 0x238) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rw [ptsToUninit_add (addr := sp0 + 0x3b0#64) (m := 16) (n := 0x228) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rw [ptsToUninit_add (addr := sp0 + 0x3c0#64) (m := 8) (n := 0x220) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine materialize_bytes_in (sp0 + 0x399#64) 23 (by sep_frame; exact Entails.rfl) fun u399 hu399 => ?_
    set u399a := u399.take 16; set u399b := u399.drop 16
    have hu399a : u399a.length = 16 := by simp [u399a, List.length_take, hu399]
    have hu399b : u399b.length = 7 := by simp [u399b, List.length_drop, hu399]
    have hu399_eq : u399 = u399a ++ u399b := (List.take_append_drop 16 u399).symm
    conv in ptsTo (sp0 + 0x399#64) _ _ => rw [hu399_eq]
    have hsub : ctx ⊢ CodeAtomLoaded sub0f70Atom (shiftStatesAt pl 0x0f70#64) := hcode.trans codeAtomLoaded_sub0f70
    clear hcode; rw [← shiftStatesAt_addr pl (id := sub0f70Atom.id) 0x0f70#64 0x0000#64 0x0f70#64]
    dsimp only [sp0]; sym_steps to 0x0004; sym_branch hcond
    · exfalso; exact ofNat64_ne_nicheMinus1 hrk63 ((cmn_minus1_beq_iff _).mp hcond)
    · sym_steps to 0x0018; sym_branch hcond2
      · exfalso; exact ofNat64_ne_nicheMinus1 hc0 ((cmn_minus1_beq_iff _).mp hcond2)
      · sym_steps to 0x005c
        rw [shiftStatesAt_addr pl (id := sub0f70Atom.id) 0x0f70#64 0x005c#64 0x0fcc#64]; clear hsub
        have hcode := ae.env.hcode
        simp only [show (BitfieldOp.BFM == BitfieldOp.UBFM) = false from rfl,
          Bool.false_eq_true, ↓reduceIte, mov_w_eq, bfi_lsr8_reassemble]
        have h398_merge :
            (ptsToU8 (sp0 + 0x398#64) .full ((BitVec.zeroExtend 64 ((readSlice src48 0 1).getD 0 0#8)).truncate 8) ∗
              ptsTo (sp0 + 0x399#64) .full
                (writeSlice (leBytes128 (word128OfBytesLE (readSlice src48 1 16) 0)) 15
                  (readSlice (leBytes64 (word64OfBytesLE (readSlice src48 16 8) 0)) 0 1) ++
                  writeSlice u399b 0 (readSlice (leBytes64 (word64OfBytesLE (readSlice src48 16 8) 0)) 1 7)) ∗
              ptsTo (sp0 + 0x3b0#64) .full (leBytes128 (word128OfBytesLE (readSlice src48 24 16) 0)) ∗
              ptsToU64 (sp0 + 0x3c0#64) .full (word64OfBytesLE (readSlice src48 40 8) 0)) =
            ptsTo (sp0 + 0x398#64) .full src48 := by
          have hb0 : (BitVec.zeroExtend 64 ((readSlice src48 0 1).getD 0 0#8)).truncate 8 =
              (readSlice src48 0 1).getD 0 0#8 := by bv_omega
          have h1 : (readSlice src48 1 16).length = 16 := readSlice_length (by omega)
          have h16 : (readSlice src48 16 8).length = 8 := readSlice_length (by omega)
          have h24 : (readSlice src48 24 16).length = 16 := readSlice_length (by omega)
          have h40 : (readSlice src48 40 8).length = 8 := readSlice_length (by omega)
          rw [hb0, leBytes128_word128_readSlice16 src48 1 (by omega), leBytes64_word64_readSlice8 src48 16 (by omega),
            leBytes128_word128_readSlice16 src48 24 (by omega), ws_split_at15 _ u399b _ h1 hu399b h16]
          change (ptsTo (sp0 + BitVec.ofNat 64 0x398) .full [(readSlice src48 0 1).getD 0 0#8] ∗
            ptsTo (sp0 + BitVec.ofNat 64 0x399) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x3b0) .full _ ∗
            ptsTo (sp0 + BitVec.ofNat 64 0x3c0) .full (leBytes64 (word64OfBytesLE (readSlice src48 40 8) 0))) = _
          rw [leBytes64_word64_readSlice8 src48 40 (by omega)]; simp only [← sepConj_assoc]
          rw [merge_pts_off (o1 := 0x398) (o2 := 0x399) (n1 := 1) (n2 := 23) _ _ (by simp) (by simp [List.length_take, h1, h16]),
            merge_pts_off (o1 := 0x398) (o2 := 0x3b0) (n1 := 24) (n2 := 16) _ _ (by simp [List.length_take, h1, h16]) h24,
            merge_pts_off (o1 := 0x398) (o2 := 0x3c0) (n1 := 40) (n2 := 8) _ _ (by simp [List.length_take, h1, h16, h24]) h40,
            src48_slices_eq src48 h48]
        refine reaches_rw_in (Entails.of_eq h398_merge) (by sep_frame; exact Entails.rfl) ?_
        have hpack390 : (ptsToU64 (sp0 + 0x390#64) .full (BitVec.ofNat 64 cap0) ∗
            ptsTo (sp0 + 0x398#64) .full src48 ∗
            ProtoPolyEncHeap m.Block (pbToProtoPolyEncoder epb) cap0 (src48.take 44)) ⊢
            ProtoPolyEncoderOwn m.Block (sp0 + 0x390#64) .full (pbToProtoPolyEncoder epb) := by
          refine Entails.trans ?_ hpack; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
          refine sepConj_mono_right _ (sepConj_mono_right _ ?_); dsimp only [OptEncHeap]
          refine Entails.trans ?_ (sepExists_intro _ cap0); exact pure_sepConj_intro_left ⟨hc0, rfl⟩ Entails.rfl
        refine reaches_rw_in hpack390 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in (forget_u64 (sp0 + 0x5e8#64) (BitVec.ofNat 64 cap0)) (by sep_frame; exact Entails.rfl) ?_
        have h5f0_u : ptsTo (sp0 + 0x5f0#64) .full src48 ⊢ |==> ptsToUninit (sp0 + 0x5f0#64) 0x30 := by
          simpa [h48] using ptsTo_uninit_of_full (sp0 + 0x5f0#64) src48
        have hsrc_u : ptsTo (pbPtr + 0x78#64) .full src48 ⊢ |==> ptsToUninit (pbPtr + 0x78#64) 0x30 := by
          simpa [h48] using ptsTo_uninit_of_full (pbPtr + 0x78#64) src48
        refine reaches_bupd_in h5f0_u (by sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in hsrc_u (by sep_frame; exact Entails.rfl) ?_
        refine reaches_rw_in (Entails.of_eq (merge_uninit_at sp0 0x3c8 0x5e8 0x220 8 0x228)) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_rw_in (Entails.of_eq (merge_uninit_at sp0 0x3c8 0x5f0 0x228 0x30 0x258)) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_rw_in (Entails.of_eq (merge_uninit_at sp0 0x3c8 0x620 0x258 0x2f0 0x548)) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in pbPtr 0x78 0x30 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in pbPtr 0xa8 0x38 (by decide) (by sep_frame; exact Entails.rfl) ?_
        rw [ptsToUninit_add (addr := sp0 + 0x3c8#64) (m := 0x3a8) (n := 0x1a0) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        rw [ptsToUninit_add (addr := sp0 + 0x770#64) (m := 0x190) (n := 0x10) (by decide)]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        obtain ⟨encRes, hencPb⟩ := polyEncoderFromPb_isOk (pbToProtoPolyEncoder epb)
        have hsn_enc : deps.encStackNeed ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
        have _hven_enc := ae.env.hpl.ven_states_from_pb 0x0fcc (by decide)
        sym_call (deps.poly_enc_from_pb_ok ((rb0.sp - 0x980#64) + 0x770#64)
          ((rb0.sp - 0x980#64) + 0x390#64) (pbToProtoPolyEncoder epb) encRes pa2 sa2)
        have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine Reaches.exists_left fun pa3 => Reaches.exists_left fun sa3 => Reaches.mono_pre
          (show _ ⊢ ⌜pa2 - deps.encPhysNeed (pbToProtoPolyEncoder epb) ≤ pa3 ∧
              sa2 - deps.encSlotsNeed (pbToProtoPolyEncoder epb) ≤ sa3⌝ ∗ _
            by sep_frame; exact Entails.rfl)
          (Reaches.pure_left fun ⟨hpa3_ge, hsa3_ge⟩ => ?_)
        have hpa3 : pa0 - statesFromPbPhysNeed deps pb ≤ pa3 := by omega
        have hsa3 : sa0 - statesFromPbSlotsNeed deps pb ≤ sa3 := by omega
        refine reaches_rw_in (Entails.of_eq (merge_uninit_at sp0 0x100 0x390 0x290 0x38 0x2c8)) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_rw_in (Entails.of_eq (merge_uninit_at sp0 0x100 0x3c8 0x2c8 0x3a8 0x670)) (by sep_frame; exact Entails.rfl) ?_
        exact jump_join (arm1_after_enc_0fd0 ae _ dstRk dstMk epb encRes pa3 sa3 hsnd hencPb
            (csStatesFrame_step hcs1 _) rfl rfl rfl rfl rfl rfl hpa3 hsa3)
          (by dsimp only [ptsToU64, sp0]; sep_perm)

end Arm1cBody

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm1c
