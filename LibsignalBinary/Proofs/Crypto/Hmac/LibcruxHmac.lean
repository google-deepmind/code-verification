/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlShims
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlAllocZeroed
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.HaclPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.HaclApiBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.HaclApi -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
meta import ProofLib.SymExec.Stepper
meta import GeneratedLean.CryptoAtoms

/-!
# Verification of `libcrux_hmac::hmac` (`Algorithm::Sha256`) (`Crypto.Hmac.LibcruxHmac`)

Proves `AbiCallOk` for `_RNvCshkD2QSGMpml_12libcrux_hmac4hmac` (`rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom`,
653 instructions) on the `Algorithm::Sha256` path (`rb.x0.truncate 8 = 0#8`) at both
`pl.atomAddr` and `pl.symAddr`, establishing equivalence to
`CryptoGames.HMAC.hmacWith sha256CompressState` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Hmac.LibcruxHmac

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Reaches CalleeSavedPreserved
  StackBelow regsOwn emp ptsTo ptsToU64 ptsToUninit Entails
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_split_three bupd_mono bupd_frame_l bupd_sepExists
  sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.HMAC (ShaState sha256IV toBEBytes chunks64 sha256With hmacWith)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpySpec memcpySpec_frameX16 memcpySpec_frameX30 memcpy_sym_ok
)
open VerifiedLibraries.Mallocng (
  MallocngIface freeBlockBudgetSpec freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30
)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustAllocZeroedSym rustNoAllocShimSym
  rustNoAllocShimSpec rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  rdlAllocZeroedSpec rdlAllocZeroedSpec_frameX16 rdlAllocZeroedSpec_frameX30
  callocNonOomSpec
)
open LibsignalBinary.Generated.Crypto (
  rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl11sha256_initAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl21sha256_update_nblocksAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_finishAtom
  libcrux_hmac_cst16_off80Atom
  libcrux_hmac_cst16_off90Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math (sha256CompressState)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclPure (
  shaStateBytes length_shaStateBytes chunks64_of_length_lt chunks64_exact_one
  sha256With_length hmacWith_length haclUpdateLastState
  libcruxHmacKeyBlock libcruxHmacKeyBlock_eq libcruxHmacKeyBlock_length
  libcruxHmacInnerPure libcruxHmacInnerPure_eq_sha256With
  libcruxHmacPure libcruxHmacPure_eq_hmacWith
)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclApiBase (
  haclSha256InitSym haclSha256UpdateNblocksSym haclSha256UpdateLastSym
  haclSha256FinishSym haclHash256Sym HaclSha256LoadedCtx
  with_roData_ptsTo reaches_pure_4th bytes32_chunks2 bytes64_chunks4
  ubfm_beq_self setWidth32_64 ubfm32_lsr_eq
  haclSha256InitSpec_frameX16 haclSha256InitSpec_frameX30 hacl_sha256_init_sym_ok
  haclSha256FinishSpec_frameX16 haclSha256FinishSpec_frameX30 hacl_sha256_finish_sym_ok
  haclSha256FinishUninitSpec_frameX16 haclSha256FinishUninitSpec_frameX30
  hacl_sha256_finish_uninit_sym_ok
  haclSha256UpdateNblocksSpec_frameX16 haclSha256UpdateNblocksSpec_frameX30
  hacl_sha256_update_nblocks_sym_ok length_flatMap_toBEBytes4
)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclApi (
  mov_w_eq haclSha256UpdateLastSpec_frameX16 haclSha256UpdateLastSpec_frameX30
  hacl_sha256_update_last_sym_ok
  haclHash256Spec_frameX16 haclHash256Spec_frameX30 hacl_hash_256_sym_ok
)
open LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers (
  libcruxHmacSym LibcruxHmacPlacement LibcruxHmacCtx
  EncodeTagOpt hmacTagOutLen hmacTagOutLen_le_32
  hmacPhysCost hmacSlotsCost hmacStackNeed
  libcruxHmacSha256Spec libcruxHmacSha256VecSpec
  hmac_cst16_iv_eq ubfm32_lsl_eq
  lsr32_eq_zero_of_lt32 keyNiche_bit0_false keyNiche_lsb0 keyNiche_lsr32
  dataNiche_bit0_false dataNiche_lsb0 dataNiche_lsr32 tagSel_val tagOpt_lsb0
  bytes64_xor_ipad bytes64_xor_opad hmac_nonempty_nblk_arith
  HmacUpperSaved hmacSavedCallee max_malloc_ge_64 hmac_step3_outer_and_epilogue
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
  rust_dealloc_block_in_runtime_ctx rust_alloc_zeroed_in_runtime_ctx
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  rdlAllocZeroedSpec_frameX16 rdlAllocZeroedSpec_frameX30
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30
  memcpySpec_frameX16 memcpySpec_frameX30
  haclSha256InitSpec_frameX16 haclSha256InitSpec_frameX30
  haclSha256FinishSpec_frameX16 haclSha256FinishSpec_frameX30
  haclSha256FinishUninitSpec_frameX16 haclSha256FinishUninitSpec_frameX30
  haclSha256UpdateNblocksSpec_frameX16 haclSha256UpdateNblocksSpec_frameX30
  haclSha256UpdateLastSpec_frameX16 haclSha256UpdateLastSpec_frameX30
  haclHash256Spec_frameX16 haclHash256Spec_frameX30

/-! ## 1. Segment 2b (`+0x03d0 → +0x06f0`): Inner SHA-256 (`data.isEmpty` & Non-Empty) -/

private theorem setWidth32_0 : BitVec.setWidth 32 0#64 = 0#32 := rfl
private theorem setWidth32_z0_add1 : BitVec.setWidth 32 (BitVec.setWidth 64 0#32 + 1#64) = 1#32 := rfl
private theorem setWidth32_1 : BitVec.setWidth 32 1#64 = 1#32 := rfl
private theorem setWidth32_63 : BitVec.setWidth 32 63#64 = 63#32 := rfl
private theorem setWidth32_63mask : BitVec.setWidth 32 270582939711#64 = 63#32 := rfl
private theorem movz_w_512 : BitVec.zeroExtend 64 (BitVec.truncate 32 512#64) = 512#64 := rfl
private theorem movz_w_32 : BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 := rfl

private theorem mov_w_ofNat {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)))) = BitVec.ofNat 64 n := by
  change BitVec.setWidth 64 (BitVec.setWidth 32
    (0#64 ||| BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n)))) = _
  rw [BitVec.zero_or, setWidth32_64]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

private theorem cset_hs_eq_cond1 (w12 w8 : BitVec 32) :
    (((if decide (w12 < 1#32) = true then 0#32 else 1#32) &&&
      if (w8 &&& 63#32 != 0#32) = true then 0#32 else 1#32) != 0#32) =
    (decide (1#32 ≤ w12) && (w8 &&& 0x3f#32 == 0#32)) := by
  have hlt : decide (w12 < 1#32) = !decide (1#32 ≤ w12) := by
    cases h1 : decide (w12 < 1#32) <;> cases h2 : decide (1#32 ≤ w12) <;>
      simp_all [BitVec.lt_def, BitVec.le_def]
  have hne : (w8 &&& 63#32 != 0#32) = !(w8 &&& 0x3f#32 == 0#32) := by
    cases h : (w8 &&& 0x3f#32 == 0#32) <;> simp_all
  rw [hlt, hne]; cases decide (1#32 ≤ w12) <;> cases (w8 &&& 0x3f#32 == 0#32) <;> decide

private theorem cset_hs_eq_cond2 (w12 w8 : BitVec 32) :
    ((if decide (w12 < 1#32) = true then 0#32 else 1#32) &&&
     if (w8 &&& 63#32 != 0#32) = true then 0#32 else 1#32).getLsbD 0 =
    (decide (1#32 ≤ w12) && (w8 &&& 0x3f#32 == 0#32)) := by
  rw [← cset_hs_eq_cond1 w12 w8]
  cases decide (w12 < 1#32) <;> cases (w8 &&& 63#32 != 0#32) <;> decide

set_option maxHeartbeats 400000 in
private theorem hmac_step2b_inner {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (rb0 rbMid : MachineRegs) (sp sretPtr keyPtr dataPtr keyBufPtr ipadPtr opadPtr tagCand : BitVec 64)
    (dqKey dqData : Dfrac) (key data k0Bs : List (BitVec 8)) (tagOpt : Option (BitVec 64))
    (physAvail slotsAvail callocStack mallocStack freeStack : Nat)
    (hpl : LibcruxHmacPlacement pl) (hhmac : ctx ⊢ LibcruxHmacCtx pl)
    (hmemcpy_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ p s, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec heap block p s mallocStack))
    (hdealloc : ∀ ptr req p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr req p s freeStack))
    (hsp_def : sp = rb0.sp - 224#64) (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp224 : 224 ≤ rb0.sp.toNat)
    (hdata_len : rb0.x4.toNat = data.length) (hdata32 : data.length < 2 ^ 32) (hdata_bnd : dataPtr.toNat + data.length ≤ 2 ^ 64)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (htag_cand : (if decide (tagCand < 32#64) then tagCand else 32#64) = BitVec.ofNat 64 (hmacTagOutLen tagOpt))
    (hphys : hmacPhysCost ≤ physAvail) (hslots : hmacSlotsCost ≤ slotsAvail)
    (hk0_eq : libcruxHmacKeyBlock sha256CompressState key = k0Bs) (hk0_len : k0Bs.length = 64)
    (hk_nz : keyBufPtr ≠ 0#64) (hk_bnd : keyBufPtr.toNat + 64 ≤ 2 ^ 64)
    (hi_nz : ipadPtr ≠ 0#64) (hi_bnd : ipadPtr.toNat + 64 ≤ 2 ^ 64)
    (ho_nz : opadPtr ≠ 0#64) (ho_bnd : opadPtr.toNat + 64 ≤ 2 ^ 64)
    (hrb_sp : rbMid.sp = sp) (hrb_up : HmacUpperSaved rb0 rbMid) (hrb_8 : rbMid.x8 = rb0.x4)
    (hrb_19 : rbMid.x19 = sretPtr) (hrb_20 : rbMid.x20 = dataPtr) (hrb_21 : rbMid.x21 = rb0.x4)
    (hrb_22 : rbMid.x22 = keyBufPtr) (hrb_23 : rbMid.x23 = ipadPtr) (hrb_24 : rbMid.x24 = opadPtr)
    (hrb_27 : rbMid.x27 = tagCand) :
    let remStack := Nat.max 480 (Nat.max (Nat.max 48 callocStack) (Nat.max mallocStack freeStack))
    let p3 := physAvail - mallocPhysCost 64 - mallocPhysCost 64 - mallocPhysCost 64
    let s3 := slotsAvail - mallocSlotsCost 64 - mallocSlotsCost 64 - mallocSlotsCost 64
    Reaches onExit
      (pl.atomAddr rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id + 0x3d0#64)
      (ctx ∗ regsOwn rbMid ∗ StackBelow sp remStack ∗
       ptsToUninit sp 32 ∗ ptsTo (sp + 64#64) .full (shaStateBytes sha256IV) ∗
       ptsTo keyBufPtr .full k0Bs ∗ block keyBufPtr 64 ∗
       ptsTo ipadPtr .full (k0Bs.map (· ^^^ 0x36#8)) ∗ block ipadPtr 64 ∗
       ptsTo opadPtr .full (k0Bs.map (· ^^^ 0x5c#8)) ∗ block opadPtr 64 ∗
       ptsToUninit sretPtr 24 ∗ ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗
       heap p3 s3 ∗ hmacSavedCallee sp rb0)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (hmacStackNeed callocStack mallocStack freeStack) ∗
        (libcruxHmacSha256Spec heap block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
          physAvail slotsAvail callocStack mallocStack freeStack).post rb0 rb') := by
  intro remStack p3 s3
  generalize hpost_eq : (fun pc' : BitVec 64 => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
    ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb0.sp (hmacStackNeed callocStack mallocStack freeStack) ∗
    (libcruxHmacSha256Spec heap block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
      physAvail slotsAvail callocStack mallocStack freeStack).post rb0 rb') = postGoal
  have hcode : ctx ⊢ CodeAtomLoaded rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom pl :=
    Entails.trans hhmac (by unfold LibcruxHmacCtx; sep_cancel)
  have hhacl : ctx ⊢ HaclSha256LoadedCtx pl :=
    Entails.trans hhmac (by unfold LibcruxHmacCtx; sep_cancel)
  have hcode_upd : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom pl :=
    Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel)
  have hcode_nb : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl21sha256_update_nblocksAtom pl :=
    Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel)
  have hven_in1 := hpl.ven_inner_nblocks_ipad; have hven_in2 := hpl.ven_inner_nblocks_data
  have hven_il := hpl.ven_inner_last
  have hsp_sub : sp.toNat = rb0.sp.toNat - 224 := by
    rw [hsp_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 224 ≤ rb0.sp.toNat; exact hsp224)]; rfl
  have hbnd_sp : sp.toNat + 224 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hbnd_sp64 : (sp + 64#64).toNat + 32 ≤ 2 ^ 64 := by
    have h64 : (64#64 : BitVec 64).toNat = 64 := rfl
    rw [BitVec.toNat_add, h64, Nat.mod_eq_of_lt (by omega)]; omega
  have hrem_st : 480 ≤ remStack := by dsimp only [remStack, Nat.max_def]; split_ifs <;> omega
  let ipad := k0Bs.map (· ^^^ 0x36#8)
  let opad := k0Bs.map (· ^^^ 0x5c#8)
  have hipad_len : ipad.length = 64 := by dsimp only [ipad]; rw [List.length_map, hk0_len]
  have hrb_eq : rbMid =
      { rbMid with
        sp := sp, x8 := rb0.x4, x19 := sretPtr, x20 := dataPtr, x21 := rb0.x4,
        x22 := keyBufPtr, x23 := ipadPtr, x24 := opadPtr, x27 := tagCand, x28 := rb0.x28 } := by
    have hx28 := hrb_up.x28_eq
    cases rbMid; dsimp only at hrb_sp hrb_8 hrb_19 hrb_20 hrb_21 hrb_22 hrb_23 hrb_24 hrb_27 hx28
    subst hrb_sp hrb_8 hrb_19 hrb_20 hrb_21 hrb_22 hrb_23 hrb_24 hrb_27 hx28; rfl
  rw [hrb_eq]; norm_regs
  sym_branch hbr_data0
  · have hlen0 : data.length = 0 := by
      rw [beq_iff_eq] at hbr_data0; rw [← hdata_len, hbr_data0]; rfl
    have hdata_nil : data = [] := List.eq_nil_of_length_eq_zero hlen0
    sym_steps
    have hcall_ilast0 := hacl_sha256_update_last_sym_ok (onExit := onExit) 64 64 ipadPtr .full
      ipad (sp + 64#64) sha256IV hpl.hacl hhacl hmemcpy_code hsym_memcpy
    have hpure_ilast0 :
        (64#64 : BitVec 64).toNat = 64 ∧ 64 ≤ 64 ∧
          (64#64 : BitVec 64).truncate 32 = BitVec.ofNat 32 64 ∧
          ipadPtr = ipadPtr ∧ (64#64 : BitVec 64).toNat = ipad.length ∧ 64 ≤ ipad.length ∧
          ipadPtr.toNat + ipad.length ≤ 2 ^ 64 ∧
          sp + 64#64 = sp + 64#64 ∧ 8 ≤ (8#64 : BitVec 64).toNat ∧
          (sp + 64#64).toNat + 32 ≤ 2 ^ 64 :=
      ⟨rfl, by omega, rfl, rfl, hipad_len.symm, by omega, by omega, rfl, by decide, hbnd_sp64⟩
    sym_call hcall_ilast0
    rw [List.take_of_length_le (le_of_eq hipad_len)]
    have hinner0 :
        (haclUpdateLastState sha256CompressState 64 ipad sha256IV).toList.flatMap (toBEBytes 4) =
          libcruxHmacInnerPure sha256CompressState ipad data := by
      subst hdata_nil; rfl
    have hup_e := hrb_up.step_cs hcs
    let stIn0 := haclUpdateLastState sha256CompressState 64 ipad sha256IV
    dsimp only [ipad, opad] at stIn0 hinner0 ⊢
    subst hk0_eq hpost_eq
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn _ ∗ StackBelow sp remStack ∗ ptsToUninit sp 32 ∗
        ptsTo (sp + 64#64) .full (shaStateBytes stIn0) ∗
        ptsTo keyBufPtr .full (libcruxHmacKeyBlock sha256CompressState key) ∗ block keyBufPtr 64 ∗
        ptsTo ipadPtr .full ((libcruxHmacKeyBlock sha256CompressState key).map (· ^^^ 0x36#8)) ∗ block ipadPtr 64 ∗
        ptsTo opadPtr .full ((libcruxHmacKeyBlock sha256CompressState key).map (· ^^^ 0x5c#8)) ∗ block opadPtr 64 ∗
        ptsToUninit sretPtr 24 ∗ ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗
        heap p3 s3 ∗ hmacSavedCallee sp rb0)
      (by sep_frame) ?_
    exact hmac_step3_outer_and_epilogue heap block rb0 _ sp sretPtr keyPtr dataPtr keyBufPtr ipadPtr opadPtr
      tagCand dqKey dqData key data tagOpt stIn0 physAvail slotsAvail callocStack mallocStack freeStack
      hpl hhmac hmemcpy_code hsym_memcpy hshim halloc hdealloc
      hsp_def hsp0_al hsp224 hsret_al hsret_bnd htag_cand hphys hslots
      hk_nz hk_bnd hi_nz hi_bnd ho_nz ho_bnd hinner0
      rfl { d8_eq := hup_e.d8_eq, d9_eq := hup_e.d9_eq, d10_eq := hup_e.d10_eq, d11_eq := hup_e.d11_eq,
            d12_eq := hup_e.d12_eq, d13_eq := hup_e.d13_eq, d14_eq := hup_e.d14_eq, d15_eq := hup_e.d15_eq }
      rfl rfl rfl rfl rfl
  · have hpos : 0 < data.length := by
      by_contra h0
      have hz : rb0.x4 = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
      simp [hz] at hbr_data0
    have hw8_eq : BitVec.setWidth 32 rb0.x4 = BitVec.ofNat 32 data.length := by
      apply BitVec.eq_of_toNat_eq; simp [hdata_len]
    obtain ⟨hw25_eq, hw26_eq, hnblk_lt, hrem_lo, hrem_hi⟩ :=
      hmac_nonempty_nblk_arith hpos hdata32
    let nblk := 64 * ((data.length - 1) / 64)
    let remLen := data.length - nblk
    have hzext_nblk : BitVec.setWidth 64 (BitVec.ofNat 32 nblk) = BitVec.ofNat 64 nblk := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), BitVec.toNat_ofNat]; omega
    have hzext_rem : BitVec.setWidth 64 (BitVec.ofNat 32 remLen) = BitVec.ofNat 64 remLen := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), BitVec.toNat_ofNat]; omega
    have hx21_sub : rb0.x4 - BitVec.ofNat 64 nblk = BitVec.ofNat 64 remLen := by
      have hle : BitVec.ofNat 64 nblk ≤ rb0.x4 := by
        rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hdata_len]; omega
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le hle, hdata_len, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    sym_steps
    (conv => arg 3; simp only [ubfm_beq_self, decide_true, Bool.and_self, ↓reduceIte,
      BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, setWidth32_64,
      ubfm32_lsr_eq _ 6 (by decide), ubfm32_lsl_eq, BitVec.setWidth_and,
      apply_ite (BitVec.setWidth 32), setWidth32_0, setWidth32_z0_add1, setWidth32_1, setWidth32_63mask,
      hw8_eq, cset_hs_eq_cond1])
    (conv => arg 3; rw [hw25_eq, hzext_nblk, hx21_sub])
    sym_branch hbr_sub_lo
    · exfalso
      rw [decide_eq_true_eq, BitVec.lt_def, hdata_len, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)] at hbr_sub_lo
      omega
    · sym_steps
      (conv => arg 3; simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
        setWidth32_64, setWidth32_63, BitVec.setWidth_and, apply_ite (BitVec.setWidth 32),
        hw8_eq, cset_hs_eq_cond2])
      (conv => arg 3; rw [hw26_eq, hzext_rem])
      have hcall_inb1 := hacl_sha256_update_nblocks_sym_ok (onExit := onExit) 64 ipadPtr .full
        ipad (sp + 64#64) sha256IV hpl.hacl.sym_sha256_update_nblocks hcode_nb hcode_upd
        hpl.hacl.ven_nblocks_update
      have hipad_len64 : (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64)).toNat = ipad.length := hipad_len.symm
      sym_call hcall_inb1
      have hipad_fold : (chunks64 (ipad.take (64 * (64 / 64)))).foldl sha256CompressState sha256IV =
          sha256CompressState sha256IV ipad := by
        rw [show 64 * (64 / 64) = 64 by rfl, List.take_of_length_le (by omega),
            chunks64_exact_one ipad hipad_len, List.foldl_cons, List.foldl_nil]
      rw [hipad_fold]
      have hup_e1 := hrb_up.step_cs hcs
      have hdata_split : ptsTo dataPtr dqData data =
          (ptsTo dataPtr dqData (data.take nblk) ∗
           ptsTo (dataPtr + BitVec.ofNat 64 nblk) dqData (data.drop nblk)) := by
        have ht : (data.take nblk).length = nblk := List.length_take_of_le (by omega)
        conv_lhs => rw [← List.take_append_drop nblk data]
        rw [ptsTo_append (by rw [ht, List.length_drop]; omega), ht]
      sep_rw [hdata_split]
      sym_steps
      (conv => arg 3; rw [mov_w_ofNat (by omega : nblk < 2 ^ 32)])
      have hcall_inb2 := hacl_sha256_update_nblocks_sym_ok (onExit := onExit) nblk dataPtr dqData
        (data.take nblk) (sp + 64#64) (sha256CompressState sha256IV ipad)
        hpl.hacl.sym_sha256_update_nblocks hcode_nb hcode_upd hpl.hacl.ven_nblocks_update
      have htake_nblk_len : (data.take nblk).length = nblk := List.length_take_of_le (by omega)
      have hnb_tr : (BitVec.ofNat 64 nblk).truncate 32 = BitVec.ofNat 32 nblk := by
        apply BitVec.eq_of_toNat_eq; simp
      have hnb_len : (BitVec.ofNat 64 nblk).toNat = (data.take nblk).length := by
        rw [htake_nblk_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      sym_call hcall_inb2
      have hnblk_div : (data.take nblk).take (64 * (nblk / 64)) = data.take nblk := by
        rw [show 64 * (nblk / 64) = nblk by dsimp only [nblk]; omega, List.take_take, Nat.min_self]
      rw [hnblk_div]
      have hup_e2 := hup_e1.step_cs hcs
      sym_steps
      (conv => arg 3; rw [mov_w_ofNat (by omega : remLen < 2 ^ 32)])
      have hcall_ilast := hacl_sha256_update_last_sym_ok (onExit := onExit)
        (64 + data.length) remLen (dataPtr + BitVec.ofNat 64 nblk) dqData (data.drop nblk)
        (sp + 64#64)
        ((chunks64 (data.take nblk)).foldl sha256CompressState (sha256CompressState sha256IV ipad))
        hpl.hacl hhacl hmemcpy_code hsym_memcpy
      have htot_eq : ((BitVec.ofNat 64 nblk + BitVec.ofNat 64 remLen) + 64#64).toNat = 64 + data.length := by
        rw [← BitVec.ofNat_add, show nblk + remLen = data.length by omega,
            show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ← BitVec.ofNat_add,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have hrem_tr : (BitVec.ofNat 64 remLen).truncate 32 = BitVec.ofNat 32 remLen := by
        apply BitVec.eq_of_toNat_eq; simp
      have hdrop_len : (data.drop nblk).length = remLen := List.length_drop
      have hrem_len : (BitVec.ofNat 64 remLen).toNat = (data.drop nblk).length := by
        rw [hdrop_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hdrop_bnd : (dataPtr + BitVec.ofNat 64 nblk).toNat + (data.drop nblk).length ≤ 2 ^ 64 := by
        have hnb_tn : (BitVec.ofNat 64 nblk).toNat = nblk := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hm := Nat.mod_le (dataPtr.toNat + nblk) (2 ^ 64)
        rw [BitVec.toNat_add, hnb_tn, hdrop_len]; omega
      sym_call hcall_ilast
      have hdrop_take : (data.drop nblk).take remLen = data.drop nblk :=
        List.take_of_length_le (by rw [List.length_drop])
      rw [hdrop_take]; sep_rw [← hdata_split]
      have hinner_ne :
          (haclUpdateLastState sha256CompressState (64 + data.length) (data.drop nblk)
            ((chunks64 (data.take nblk)).foldl sha256CompressState
              (sha256CompressState sha256IV ipad))).toList.flatMap (toBEBytes 4) =
            libcruxHmacInnerPure sha256CompressState ipad data := by
        unfold libcruxHmacInnerPure
        have hne : data.isEmpty = false := List.isEmpty_eq_false_iff.mpr (by intro h; simp [h] at hpos)
        simp only [hne, Bool.false_eq_true, ↓reduceIte]; rfl
      have hup_e3 := hup_e2.step_cs hcs
      let stIn := haclUpdateLastState sha256CompressState (64 + data.length) (data.drop nblk)
        ((chunks64 (data.take nblk)).foldl sha256CompressState (sha256CompressState sha256IV ipad))
      dsimp only [ipad, opad] at stIn hinner_ne ⊢
      subst hk0_eq hpost_eq
      refine Reaches.mono_pre
        (P' := ctx ∗ regsOwn _ ∗ StackBelow sp remStack ∗ ptsToUninit sp 32 ∗
          ptsTo (sp + 64#64) .full (shaStateBytes stIn) ∗
          ptsTo keyBufPtr .full (libcruxHmacKeyBlock sha256CompressState key) ∗ block keyBufPtr 64 ∗
          ptsTo ipadPtr .full ((libcruxHmacKeyBlock sha256CompressState key).map (· ^^^ 0x36#8)) ∗ block ipadPtr 64 ∗
          ptsTo opadPtr .full ((libcruxHmacKeyBlock sha256CompressState key).map (· ^^^ 0x5c#8)) ∗ block opadPtr 64 ∗
          ptsToUninit sretPtr 24 ∗ ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗
          heap p3 s3 ∗ hmacSavedCallee sp rb0)
        (by sep_frame) ?_
      exact hmac_step3_outer_and_epilogue heap block rb0 _ sp sretPtr keyPtr dataPtr keyBufPtr ipadPtr opadPtr
        tagCand dqKey dqData key data tagOpt stIn physAvail slotsAvail callocStack mallocStack freeStack
        hpl hhmac hmemcpy_code hsym_memcpy hshim halloc hdealloc
        hsp_def hsp0_al hsp224 hsret_al hsret_bnd htag_cand hphys hslots
        hk_nz hk_bnd hi_nz hi_bnd ho_nz ho_bnd hinner_ne
        rfl { d8_eq := hup_e3.d8_eq, d9_eq := hup_e3.d9_eq, d10_eq := hup_e3.d10_eq, d11_eq := hup_e3.d11_eq,
              d12_eq := hup_e3.d12_eq, d13_eq := hup_e3.d13_eq, d14_eq := hup_e3.d14_eq, d15_eq := hup_e3.d15_eq }
        rfl rfl rfl rfl rfl

/-! ## 2. Segment 2a (`+0x0340 → +0x03d0`): `ipad`/`opad` Allocation & NEON XOR -/

private theorem ptsTo64_chunks2 (ptr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 64) (_hbnd : ptr.toNat + 64 ≤ 2 ^ 64) :
    ptsTo ptr .full bs =
      (ptsTo ptr .full (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (ptr + 32#64) .full (leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48))) := by
  have h4 : bs = (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ++
      (leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48)) := by
    rw [List.append_assoc]; exact bytes64_chunks4 bs hlen
  conv_lhs => rw [h4]
  rw [ptsTo_append (by simp [Carbon.Pure.leBytes128_length])]
  simp only [List.length_append, Carbon.Pure.leBytes128_length, Nat.reduceAdd]

set_option maxHeartbeats 400000 in
private theorem hmac_step2_pads_and_inner {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (rb0 rb1 : MachineRegs) (sp sretPtr keyPtr dataPtr keyBufPtr tagCand : BitVec 64)
    (dqKey dqData : Dfrac) (key data : List (BitVec 8)) (tagOpt : Option (BitVec 64))
    (physAvail slotsAvail callocStack mallocStack freeStack : Nat)
    (hpl : LibcruxHmacPlacement pl) (hhmac : ctx ⊢ LibcruxHmacCtx pl)
    (hmemcpy_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ p s, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec heap block p s mallocStack))
    (hdealloc : ∀ ptr req p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr req p s freeStack))
    (hsp_def : sp = rb0.sp - 224#64) (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp224 : 224 ≤ rb0.sp.toNat)
    (hdata_len : rb0.x4.toNat = data.length) (hdata32 : data.length < 2 ^ 32) (hdata_bnd : dataPtr.toNat + data.length ≤ 2 ^ 64)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (htag_cand : (if decide (tagCand < 32#64) then tagCand else 32#64) = BitVec.ofNat 64 (hmacTagOutLen tagOpt))
    (hphys : hmacPhysCost ≤ physAvail) (hslots : hmacSlotsCost ≤ slotsAvail)
    (hk_nz : keyBufPtr ≠ 0#64) (hk_bnd : keyBufPtr.toNat + 64 ≤ 2 ^ 64)
    (hrb1_sp : rb1.sp = sp) (hrb1_up : HmacUpperSaved rb0 rb1)
    (hrb1_19 : rb1.x19 = sretPtr) (hrb1_20 : rb1.x20 = dataPtr) (hrb1_21 : rb1.x21 = rb0.x4)
    (hrb1_22 : rb1.x22 = keyBufPtr) (hrb1_25 : rb1.x25 = rb0.x4 <<< 32) (hrb1_27 : rb1.x27 = tagCand) :
    let k₀ := libcruxHmacKeyBlock sha256CompressState key
    let remStack := Nat.max 480 (Nat.max (Nat.max 48 callocStack) (Nat.max mallocStack freeStack))
    let p1 := physAvail - mallocPhysCost 64; let s1 := slotsAvail - mallocSlotsCost 64
    Reaches onExit (pl.atomAddr rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id + 0x340#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow sp remStack ∗ ptsToUninit sp 32 ∗ ptsToUninit (sp + 64#64) 32 ∗
       ptsTo keyBufPtr .full k₀ ∗ block keyBufPtr 64 ∗ ptsToUninit sretPtr 24 ∗
       ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗ heap p1 s1 ∗ hmacSavedCallee sp rb0)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (hmacStackNeed callocStack mallocStack freeStack) ∗
        (libcruxHmacSha256Spec heap block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
          physAvail slotsAvail callocStack mallocStack freeStack).post rb0 rb') := by
  intro k₀ remStack p1 s1; dsimp only [k₀]
  generalize hk0_eq : libcruxHmacKeyBlock sha256CompressState key = k0Bs
  generalize hpost_eq : (fun pc' : BitVec 64 => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
    ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb0.sp (hmacStackNeed callocStack mallocStack freeStack) ∗
    (libcruxHmacSha256Spec heap block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
      physAvail slotsAvail callocStack mallocStack freeStack).post rb0 rb') = postGoal
  have hk0_len : k0Bs.length = 64 := hk0_eq ▸ libcruxHmacKeyBlock_length sha256CompressState key
  have hcode : ctx ⊢ CodeAtomLoaded rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom pl :=
    Entails.trans hhmac (by unfold LibcruxHmacCtx; sep_cancel)
  have hro80 : ctx ⊢ RODataAtomLoaded libcrux_hmac_cst16_off80Atom pl :=
    Entails.trans hhmac (by unfold LibcruxHmacCtx; sep_cancel)
  have hro90 : ctx ⊢ RODataAtomLoaded libcrux_hmac_cst16_off90Atom pl :=
    Entails.trans hhmac (by unfold LibcruxHmacCtx; sep_cancel)
  have hven_si := hpl.ven_shim_ipad; have hven_ai := hpl.ven_alloc_ipad
  have hven_so := hpl.ven_shim_opad; have hven_ao := hpl.ven_alloc_opad
  have hsp_sub : sp.toNat = rb0.sp.toNat - 224 := by
    rw [hsp_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 224 ≤ rb0.sp.toNat; exact hsp224)]; rfl
  have hsp_al : sp.toNat % 16 = 0 := by omega
  have hbnd_sp : sp.toNat + 224 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hrem_st : mallocStack ≤ remStack := by dsimp only [remStack, Nat.max_def]; split_ifs <;> omega
  have hrb1_eq : rb1 = { rb1 with
      sp := sp, x19 := sretPtr, x20 := dataPtr, x21 := rb0.x4,
      x22 := keyBufPtr, x25 := rb0.x4 <<< 32, x27 := tagCand, x28 := rb0.x28 } := by
    have hx28 := hrb1_up.x28_eq; cases rb1
    dsimp only at hrb1_sp hrb1_19 hrb1_20 hrb1_21 hrb1_22 hrb1_25 hrb1_27 hx28
    subst hrb1_sp hrb1_19 hrb1_20 hrb1_21 hrb1_22 hrb1_25 hrb1_27 hx28; rfl
  rw [hrb1_eq]; norm_regs
  sym_call hshim; have hup_a := hrb1_up.step_cs hcs; sym_steps
  have halloc_ipad := halloc p1 s1
  have hpure_ai :
      1 ≤ (64#64 : BitVec 64).toNat ∧ (64#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
        (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (64#64 : BitVec 64).toNat ∧
        mallocPhysCost (64#64 : BitVec 64).toNat ≤ p1 ∧ mallocSlotsCost (64#64 : BitVec 64).toNat ≤ s1 := by
    change 1 ≤ 64 ∧ 64 ≤ MAX_MALLOC_REQ ∧ 1 ≤ 16 ∧ 1 ≤ 64 ∧ mallocPhysCost 64 ≤ p1 ∧ mallocSlotsCost 64 ≤ s1
    refine ⟨by omega, max_malloc_ge_64, by omega, by omega, ?_, ?_⟩
    · dsimp only [p1, hmacPhysCost] at hphys ⊢; omega
    · dsimp only [s1, hmacSlotsCost] at hslots ⊢; omega
  sym_call halloc_ipad
  apply Reaches.assert_pure
    (φ := rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧
      rb_ret.x0.toNat + (64#64 : BitVec 64).toNat ≤ USER_VA_LIMIT ∧
      rb_ret.x0.toNat + (64#64 : BitVec 64).toNat ≤ 2 ^ 64) (by sep_cancel)
  rintro ⟨hi_nz, _, _, hi_bnd⟩
  sym_branch hbr_oom_i
  · exfalso; rw [beq_iff_eq] at hbr_oom_i; exact hi_nz hbr_oom_i
  · rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64)).toNat = 64 from rfl]
    let ipadPtr := rb_ret.x0; have hup_b := hup_a.step_cs hcs
    sep_rw [ptsTo64_chunks2 keyBufPtr k0Bs hk0_len hk_bnd]
    sym_steps
    have hipad_merge :
        (ptsTo ipadPtr .full
          (leBytes128 (word128OfBytesLE k0Bs 0 ^^^ 0x36363636363636363636363636363636#128) ++
           leBytes128 (word128OfBytesLE k0Bs 16 ^^^ 0x36363636363636363636363636363636#128)) ∗
         ptsTo (ipadPtr + 32#64) .full
          (leBytes128 (word128OfBytesLE k0Bs 32 ^^^ 0x36363636363636363636363636363636#128) ++
           leBytes128 (word128OfBytesLE k0Bs 48 ^^^ 0x36363636363636363636363636363636#128))) =
        ptsTo ipadPtr .full (k0Bs.map (· ^^^ 0x36#8)) := by
      conv_rhs =>
        rw [← bytes64_xor_ipad hk0_len, ptsTo_append (by simp [Carbon.Pure.leBytes128_length])]
      simp only [List.length_append, Carbon.Pure.leBytes128_length, Nat.reduceAdd]
    sep_rw [hipad_merge]
    let p2 := p1 - mallocPhysCost 64; let s2 := s1 - mallocSlotsCost 64
    sym_call hshim; have hup_c := hup_b.step_cs hcs; sym_steps
    have halloc_opad := halloc p2 s2
    have hpure_ao :
        1 ≤ (64#64 : BitVec 64).toNat ∧ (64#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
          (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (64#64 : BitVec 64).toNat ∧
          mallocPhysCost (64#64 : BitVec 64).toNat ≤ p2 ∧ mallocSlotsCost (64#64 : BitVec 64).toNat ≤ s2 := by
      change 1 ≤ 64 ∧ 64 ≤ MAX_MALLOC_REQ ∧ 1 ≤ 16 ∧ 1 ≤ 64 ∧ mallocPhysCost 64 ≤ p2 ∧ mallocSlotsCost 64 ≤ s2
      refine ⟨by omega, max_malloc_ge_64, by omega, by omega, ?_, ?_⟩
      · dsimp only [p2, p1, hmacPhysCost] at hphys ⊢; omega
      · dsimp only [s2, s1, hmacSlotsCost] at hslots ⊢; omega
    sym_call halloc_opad
    apply Reaches.assert_pure
      (φ := rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧
        rb_ret.x0.toNat + (64#64 : BitVec 64).toNat ≤ USER_VA_LIMIT ∧
        rb_ret.x0.toNat + (64#64 : BitVec 64).toNat ≤ 2 ^ 64) (by sep_cancel)
    rintro ⟨ho_nz, _, _, ho_bnd⟩
    sym_branch hbr_oom_o
    · exfalso; rw [beq_iff_eq] at hbr_oom_o; exact ho_nz hbr_oom_o
    · rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64)).toNat = 64 from rfl]
      let opadPtr := rb_ret.x0; have hup_d := hup_c.step_cs hcs
      refine with_roData_ptsTo libcrux_hmac_cst16_off80Atom hro80 (hk := fun _hal80 _hbnd80 => ?_)
      refine with_roData_ptsTo libcrux_hmac_cst16_off90Atom hro90 (hk := fun _hal90 _hbnd90 => ?_)
      sym_steps
      (conv => arg 3; simp only [ubfm_beq_self, ↓reduceIte])
      have hx8_d : (rb0.x4 <<< 32) >>> 32 = rb0.x4 := dataNiche_lsr32 hdata_len hdata32
      (conv => arg 3; rw [hx8_d])
      have hopad_merge :
          (ptsTo opadPtr .full
            (leBytes128 (word128OfBytesLE k0Bs 0 ^^^ 0x5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c#128) ++
             leBytes128 (word128OfBytesLE k0Bs 16 ^^^ 0x5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c#128)) ∗
           ptsTo (opadPtr + 32#64) .full
            (leBytes128 (word128OfBytesLE k0Bs 32 ^^^ 0x5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c#128) ++
             leBytes128 (word128OfBytesLE k0Bs 48 ^^^ 0x5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c#128))) =
          ptsTo opadPtr .full (k0Bs.map (· ^^^ 0x5c#8)) := by
        conv_rhs =>
          rw [← bytes64_xor_opad hk0_len, ptsTo_append (by simp [Carbon.Pure.leBytes128_length])]
        simp only [List.length_append, Carbon.Pure.leBytes128_length, Nat.reduceAdd]
      have hiv_eq :
          ptsTo (sp + 64#64) .full
            (leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off80Atom.bytes 0) ++
             leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off90Atom.bytes 0)) =
          ptsTo (sp + 64#64) .full (shaStateBytes sha256IV) := by rw [hmac_cst16_iv_eq]
      sep_rw [← ptsTo64_chunks2 keyBufPtr k0Bs hk0_len hk_bnd, hopad_merge, hiv_eq]
      subst hpost_eq
      refine Reaches.mono_pre
        (P' := ctx ∗ regsOwn _ ∗ StackBelow sp remStack ∗ ptsToUninit sp 32 ∗
          ptsTo (sp + 64#64) .full (shaStateBytes sha256IV) ∗
          ptsTo keyBufPtr .full k0Bs ∗ block keyBufPtr 64 ∗
          ptsTo ipadPtr .full (k0Bs.map (· ^^^ 0x36#8)) ∗ block ipadPtr 64 ∗
          ptsTo opadPtr .full (k0Bs.map (· ^^^ 0x5c#8)) ∗ block opadPtr 64 ∗
          ptsToUninit sretPtr 24 ∗ ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗
          heap (p2 - mallocPhysCost 64) (s2 - mallocSlotsCost 64) ∗ hmacSavedCallee sp rb0)
        (by sep_frame) ?_
      exact hmac_step2b_inner heap block rb0 _ sp sretPtr keyPtr dataPtr keyBufPtr ipadPtr opadPtr
        tagCand dqKey dqData key data k0Bs tagOpt physAvail slotsAvail callocStack mallocStack freeStack
        hpl hhmac hmemcpy_code hsym_memcpy hshim halloc hdealloc
        hsp_def hsp0_al hsp224 hdata_len hdata32 hdata_bnd hsret_al hsret_bnd
        htag_cand hphys hslots hk0_eq hk0_len hk_nz hk_bnd hi_nz hi_bnd ho_nz ho_bnd
        rfl { d8_eq := hup_d.d8_eq, d9_eq := hup_d.d9_eq, d10_eq := hup_d.d10_eq, d11_eq := hup_d.d11_eq,
              d12_eq := hup_d.d12_eq, d13_eq := hup_d.d13_eq, d14_eq := hup_d.d14_eq, d15_eq := hup_d.d15_eq }
        rfl rfl rfl rfl rfl rfl rfl rfl

/-! ## 3. Segment 1 (`+0x0000 → +0x0340`) & Public `AbiCallOk` Theorems -/

private theorem alg_mask32_eq_zero {x : BitVec 64} (h : x.truncate 8 = 0#8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x) &&& 1095216660735#64) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; have hi64 : i < 64 := by omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_zero, hi, hi64, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · have hb := congrArg (·.getLsbD i) h
    simp only [BitVec.getLsbD_setWidth, h8, decide_true, Bool.true_and, BitVec.getLsbD_zero] at hb; rw [hb]; rfl
  · interval_cases i <;> simp

set_option maxHeartbeats 400000 in
/-- General `AbiCallOk` for `libcrux_hmac::hmac` (`Algorithm::Sha256`) at its atom address,
parameterized over allocator shim contracts. -/
theorem libcrux_hmac_sha256_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
    (dataPtr : BitVec 64) (dqData : Dfrac) (data : List (BitVec 8)) (tagOpt : Option (BitVec 64))
    (maxReq physAvail slotsAvail callocStack mallocStack freeStack : Nat) (hmax64 : 64 ≤ maxReq)
    (hpl : LibcruxHmacPlacement pl) (hhmac : ctx ⊢ LibcruxHmacCtx pl)
    (hmemcpy_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_zeroed : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail (Nat.max 48 callocStack)))
    (halloc : ∀ p s, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec heap block p s mallocStack))
    (hdealloc : ∀ ptr req p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr req p s freeStack)) :
    AbiCallOk onExit (pl.atomAddr rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id) ctx
      (libcruxHmacSha256Spec heap block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
        physAvail slotsAvail callocStack mallocStack freeStack) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom pl :=
    Entails.trans hhmac (by unfold LibcruxHmacCtx; sep_cancel)
  have hhacl : ctx ⊢ HaclSha256LoadedCtx pl := Entails.trans hhmac (by unfold LibcruxHmacCtx; sep_cancel)
  have hven_sk := hpl.ven_shim_key; have hven_az := hpl.ven_alloc_zeroed_key
  have hven_mc := hpl.ven_memcpy_key; have hven_h256 := hpl.ven_hash256_key
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [libcruxHmacSha256Spec]
  refine reaches_pure_4th fun ⟨halg0, hx1_k, hx2_klen, hk32, hk_bnd0,
    hx3_d, hx4_dlen, hd32, hd_bnd0, htag, hx8_sret, hsret_al, hsret_bnd, hphys, hslots⟩ => ?_
  subst hx1_k hx3_d hx8_sret
  have hneed224 : 224 ≤ hmacStackNeed callocStack mallocStack freeStack := by dsimp only [hmacStackNeed]; omega
  sym_stack_alloc 224
  let sp := rb0.sp - 224#64
  let remSt := Nat.max 480 (Nat.max (Nat.max 48 callocStack) (Nat.max mallocStack freeStack))
  have hsp224 : 224 ≤ rb0.sp.toNat := by dsimp only [hmacStackNeed] at *; omega
  rw [show hmacStackNeed callocStack mallocStack freeStack - 224 = remSt by
    dsimp only [hmacStackNeed, remSt]; omega]
  have hrem0 : 480 ≤ remSt ∧ Nat.max 48 callocStack ≤ remSt := by
    dsimp only [remSt]; simp only [Nat.max_def]; split_ifs <;> refine ⟨by omega, by omega⟩
  have hsp_sub : sp.toNat = rb0.sp.toNat - 224 := by
    dsimp only [sp]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 224 ≤ rb0.sp.toNat; exact hsp224)]; rfl
  have hsp_al : sp.toNat % 16 = 0 := by omega
  have hbnd_sp : sp.toNat + 224 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hk_lsr0 := lsr32_eq_zero_of_lt32 hx2_klen hk32
  have hd_lsr0 := lsr32_eq_zero_of_lt32 hx4_dlen hd32
  generalize hpost_eq : (fun pc' : BitVec 64 => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
    ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb0.sp (hmacStackNeed callocStack mallocStack freeStack) ∗
    (libcruxHmacSha256Spec heap block rb0.x8 rb0.x1 dqKey key rb0.x3 dqData data tagOpt
      physAvail slotsAvail callocStack mallocStack freeStack).post rb0 rb') = postGoal
  sym_steps
  -- `+0x0054: b.eq #124` (`rb0.x0.truncate 32 &&& 0xff#32 == 0#32` is `true` on `Algorithm::Sha256`)
  sym_branch hbr_alg
  · -- `+0x00d0..+0x00e0`: zero `[sp..sp+32)`, select `x27`, check `key.len < 2^32`
    sym_steps
    (conv => arg 3; simp only [ubfm_beq_self, movz_w_512, movz_w_32, ↓reduceIte])
    (conv => arg 3; rw [hk_lsr0]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte])
    sym_branch hbr_k_try
    · exfalso; rw [keyNiche_lsb0.1] at hbr_k_try; exact Bool.false_ne_true hbr_k_try
    · -- `+0x00e4..+0x00f8`: check `data.len < 2^32`
      sym_steps
      (conv => arg 3; simp only [ubfm_beq_self, decide_true, Bool.and_true, ↓reduceIte])
      (conv => arg 3; rw [hd_lsr0]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte])
      sym_branch hbr_d_try
      · exfalso; rw [dataNiche_lsb0.1] at hbr_d_try; exact Bool.false_ne_true hbr_d_try
      · -- `+0x00fc..+0x0108`: `__rust_no_alloc_shim` + `__rust_alloc_zeroed(64, 1)` -> `keyBufPtr`
        sep_rw [ptsTo_uninit_of_full (rb0.sp - 224#64) (leBytes128 0#128 ++ leBytes128 0#128)]
        simp only [List.length_append, Carbon.Pure.leBytes128_length, Nat.reduceAdd]
        have hsplit96 : ptsToUninit (sp + 32#64) 96 =
            (ptsToUninit (sp + 32#64) 32 ∗ ptsToUninit (sp + 64#64) 32 ∗ ptsToUninit (sp + 96#64) 32) := by
          rw [ptsToUninit_split_three (off := 32) (width := 32) (by decide) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd, Nat.reduceSub]
        dsimp only [sp] at hsplit96; sep_rw [hsplit96]
        sym_call hshim; have hup1 := ({} : HmacUpperSaved rb0 rb0).step_cs hcs; sym_steps
        have hpure_az :
            1 ≤ (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64)).toNat ∧
              (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64)).toNat ≤ maxReq ∧
              (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
              (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤
                (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64)).toNat ∧
              mallocPhysCost (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64)).toNat ≤ physAvail ∧
              mallocSlotsCost (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64)).toNat ≤ slotsAvail := by
          change 1 ≤ 64 ∧ 64 ≤ maxReq ∧ 1 ≤ 16 ∧ 1 ≤ 64 ∧ mallocPhysCost 64 ≤ physAvail ∧ mallocSlotsCost 64 ≤ slotsAvail
          refine ⟨by omega, hmax64, by omega, by omega, ?_, ?_⟩
          · dsimp only [hmacPhysCost] at hphys; omega
          · dsimp only [hmacSlotsCost] at hslots; omega
        sym_call halloc_zeroed
        apply Reaches.assert_pure
          (φ := rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧
            rb_ret.x0.toNat + 64 * 1 ≤ USER_VA_LIMIT ∧ rb_ret.x0.toNat + 64 * 1 ≤ 2 ^ 64) (by sep_cancel)
        rintro ⟨hk_nz, _, _, hk_bnd1⟩
        sym_branch hbr_oom_k
        · exfalso; rw [beq_iff_eq] at hbr_oom_k; exact hk_nz hbr_oom_k
        · rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64)).toNat = 64 from rfl]
          let keyBufPtr := rb_ret.x0; have hup2 := hup1.step_cs hcs
          have hk_bnd : keyBufPtr.toNat + 64 ≤ 2 ^ 64 := by dsimp only [keyBufPtr]; omega
          have hx4_k : (512#64 ||| (rb0.x2 <<< 32)) >>> 32 = rb0.x2 := keyNiche_lsr32 hx2_klen hk32
          let tagCand : BitVec 64 := if (BitVec.truncate 32 rb0.x5).getLsbD 0 = true then rb0.x6 else 32#64
          have htag_cand : (if decide (tagCand < 32#64) then tagCand else 32#64) =
              BitVec.ofNat 64 (hmacTagOutLen tagOpt) := by
            simp only [tagCand, (tagOpt_lsb0 htag).1]; exact tagSel_val htag
          sym_steps
          (conv => arg 3; simp only [ubfm_beq_self, ↓reduceIte])
          (conv => arg 3; rw [hx4_k])
          -- `+0x0118..+0x011c`: `cmp x4, #65; b.hs #528` (`65 ≤ key.length` vs `key.length ≤ 64`)
          sym_branch hbr_k65
          · -- Long key (`65 ≤ key.length`): `+0x032c..+0x033c: bl hash_256`
            have hk_gt64 : 64 < key.length := by
              rw [decide_eq_true_eq, BitVec.le_def, hx2_klen] at hbr_k65
              change 65 ≤ key.length at hbr_k65; omega
            sym_steps
            have hcall_h256 := hacl_hash_256_sym_ok (onExit := onExit) keyBufPtr
              (List.replicate 64 0#8) rb0.x1 dqKey key hpl.hacl hhacl hmemcpy_code hsym_memcpy
            have hrep64_len : (List.replicate 64 (0#8 : BitVec 8)).length = 64 := List.length_replicate
            have hx2_tr : rb0.x2.truncate 32 = BitVec.ofNat 32 key.length := by
              apply BitVec.eq_of_toNat_eq; simp [hx2_klen]
            sym_call hcall_h256
            have hk_long_eq : ∀ bs : List (BitVec 8), bs = List.replicate 32 0#8 →
                ptsTo keyBufPtr .full (sha256With sha256CompressState key ++ bs) =
                  ptsTo keyBufPtr .full (libcruxHmacKeyBlock sha256CompressState key) := by
              rintro _ rfl; rw [libcruxHmacKeyBlock_eq]; simp [hk_gt64, sha256With_length]
            sep_rw [hk_long_eq _ rfl]; have hup3 := hup2.step_cs hcs; subst hpost_eq
            refine Reaches.mono_pre
              (P' := ctx ∗ regsOwn _ ∗ StackBelow sp remSt ∗ ptsToUninit sp 32 ∗ ptsToUninit (sp + 64#64) 32 ∗
                ptsTo keyBufPtr .full (libcruxHmacKeyBlock sha256CompressState key) ∗ block keyBufPtr 64 ∗
                ptsToUninit rb0.x8 24 ∗ ptsTo rb0.x1 dqKey key ∗ ptsTo rb0.x3 dqData data ∗
                heap (physAvail - mallocPhysCost 64) (slotsAvail - mallocSlotsCost 64) ∗ hmacSavedCallee sp rb0)
              (by unfold hmacSavedCallee; dsimp only [sp]; sep_frame) ?_
            exact hmac_step2_pads_and_inner heap block rb0 _ sp rb0.x8 rb0.x1 rb0.x3 keyBufPtr
              tagCand dqKey dqData key data tagOpt physAvail slotsAvail callocStack mallocStack freeStack
              hpl hhmac hmemcpy_code hsym_memcpy hshim halloc hdealloc
              rfl hsp0 hsp224 hx4_dlen hd32 hd_bnd0 hsret_al hsret_bnd htag_cand hphys hslots hk_nz hk_bnd
              rfl { d8_eq := hup3.d8_eq, d9_eq := hup3.d9_eq, d10_eq := hup3.d10_eq, d11_eq := hup3.d11_eq,
                    d12_eq := hup3.d12_eq, d13_eq := hup3.d13_eq, d14_eq := hup3.d14_eq, d15_eq := hup3.d15_eq }
              rfl rfl rfl rfl rfl rfl
          · -- Short key (`key.length ≤ 64`): `+0x0120..+0x0138: memcpy` + jump to `+0x0340`
            have hk_le64 : key.length ≤ 64 := by
              rw [decide_eq_false_iff_not, BitVec.le_def, hx2_klen] at hbr_k65; change ¬(65 ≤ key.length) at hbr_k65; omega
            sym_steps; sym_branch hbr_k_lo
            · exfalso; rw [decide_eq_true_eq, BitVec.lt_def] at hbr_k_lo; omega
            · sym_steps
              have hk_split : ptsTo keyBufPtr .full (List.replicate 64 (0#8 : BitVec 8)) =
                  (ptsTo keyBufPtr .full (List.replicate key.length 0#8) ∗
                   ptsTo (keyBufPtr + BitVec.ofNat 64 key.length) .full (List.replicate (64 - key.length) 0#8)) := by
                conv_lhs => rw [show 64 = key.length + (64 - key.length) by omega, List.replicate_add]
                rw [ptsTo_append (by simp; omega), List.length_replicate]
              sep_rw [hk_split]
              have hmc := AbiCallOk.mono_ctx hmemcpy_code
                (memcpy_sym_ok (onExit := onExit) dqKey (List.replicate key.length 0#8) key hsym_memcpy)
              have hpure_mc : (List.replicate key.length (0#8 : BitVec 8)).length = rb0.x2.toNat ∧
                  key.length = rb0.x2.toNat ∧ keyBufPtr.toNat + rb0.x2.toNat ≤ 2 ^ 64 ∧
                  rb0.x1.toNat + rb0.x2.toNat ≤ 2 ^ 64 := by
                rw [List.length_replicate, hx2_klen]; exact ⟨rfl, rfl, by omega, hk_bnd0⟩
              sym_call hmc; sym_steps
              have hk_short_merge : (ptsTo keyBufPtr .full key ∗
                   ptsTo (keyBufPtr + BitVec.ofNat 64 key.length) .full (List.replicate (64 - key.length) 0#8)) =
                  ptsTo keyBufPtr .full (libcruxHmacKeyBlock sha256CompressState key) := by
                unfold libcruxHmacKeyBlock; have hnot : ¬(64 < key.length) := by omega
                simp only [hnot, ↓reduceIte]; rw [ptsTo_append (by simp; omega)]
              sep_rw [hk_short_merge]; have hup3 := hup2.step_cs hcs; subst hpost_eq
              refine Reaches.mono_pre
                (P' := ctx ∗ regsOwn _ ∗ StackBelow sp remSt ∗ ptsToUninit sp 32 ∗ ptsToUninit (sp + 64#64) 32 ∗
                  ptsTo keyBufPtr .full (libcruxHmacKeyBlock sha256CompressState key) ∗ block keyBufPtr 64 ∗
                  ptsToUninit rb0.x8 24 ∗ ptsTo rb0.x1 dqKey key ∗ ptsTo rb0.x3 dqData data ∗
                  heap (physAvail - mallocPhysCost 64) (slotsAvail - mallocSlotsCost 64) ∗ hmacSavedCallee sp rb0)
                (by unfold hmacSavedCallee; dsimp only [sp]; sep_frame) ?_
              exact hmac_step2_pads_and_inner heap block rb0 _ sp rb0.x8 rb0.x1 rb0.x3 keyBufPtr
                tagCand dqKey dqData key data tagOpt physAvail slotsAvail callocStack mallocStack freeStack
                hpl hhmac hmemcpy_code hsym_memcpy hshim halloc hdealloc
                rfl hsp0 hsp224 hx4_dlen hd32 hd_bnd0 hsret_al hsret_bnd htag_cand hphys hslots hk_nz hk_bnd
                rfl { d8_eq := hup3.d8_eq, d9_eq := hup3.d9_eq, d10_eq := hup3.d10_eq, d11_eq := hup3.d11_eq,
                      d12_eq := hup3.d12_eq, d13_eq := hup3.d13_eq, d14_eq := hup3.d14_eq, d15_eq := hup3.d15_eq }
                rfl rfl rfl rfl rfl rfl
  · -- `w0 & 0xff != 0`: impossible under `rb0.x0.truncate 8 = 0#8`
    exfalso; rw [alg_mask32_eq_zero halg0] at hbr_alg; exact absurd hbr_alg (by decide)

/-- `AbiCallOk` for `libcrux_hmac::hmac` (`Algorithm::Sha256`) at `pl.symAddr libcruxHmacSym`. -/
theorem libcrux_hmac_sha256_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
    (dataPtr : BitVec 64) (dqData : Dfrac) (data : List (BitVec 8)) (tagOpt : Option (BitVec 64))
    (maxReq physAvail slotsAvail callocStack mallocStack freeStack : Nat) (hmax64 : 64 ≤ maxReq)
    (hpl : LibcruxHmacPlacement pl) (hhmac : ctx ⊢ LibcruxHmacCtx pl)
    (hmemcpy_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_zeroed : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail (Nat.max 48 callocStack)))
    (halloc : ∀ p s, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec heap block p s mallocStack))
    (hdealloc : ∀ ptr req p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr req p s freeStack)) :
    AbiCallOk onExit (pl.symAddr libcruxHmacSym) ctx
      (libcruxHmacSha256Spec heap block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
        physAvail slotsAvail callocStack mallocStack freeStack) := by
  rw [hpl.sym_libcrux_hmac]
  exact libcrux_hmac_sha256_atom_ok heap block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
    maxReq physAvail slotsAvail callocStack mallocStack freeStack hmax64 hpl hhmac
    hmemcpy_code hsym_memcpy hshim halloc_zeroed halloc hdealloc

/-- `AbiCallOk` for `libcrux_hmac::hmac` (`Algorithm::Sha256`) instantiated directly over
`MallocngIface onExit pl`, `RuntimeLoadedCtx pl`, and `RuntimePlacement pl`. -/
theorem libcrux_hmac_sha256_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
    (dataPtr : BitVec 64) (dqData : Dfrac) (data : List (BitVec 8)) (tagOpt : Option (BitVec 64))
    (maxReq physAvail slotsAvail callocStack : Nat) (hmax64 : 64 ≤ maxReq)
    (hpl : LibcruxHmacPlacement pl) (hrpl : RuntimePlacement pl)
    (hhmac : ctx ⊢ LibcruxHmacCtx pl) (hrctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hcalloc : AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec m.Heap m.Block maxReq physAvail slotsAvail callocStack)) :
    AbiCallOk onExit (pl.symAddr libcruxHmacSym) ctx
      (libcruxHmacSha256Spec m.Heap m.Block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
        physAvail slotsAvail callocStack m.mallocStackNeed m.freeStackNeed) :=
  libcrux_hmac_sha256_sym_ok m.Heap m.Block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
    maxReq physAvail slotsAvail callocStack m.mallocStackNeed m.freeStackNeed hmax64 hpl hhmac
    (Entails.trans hrctx (by unfold RuntimeLoadedCtx; sep_cancel)) hrpl.sym_memcpy
    (rust_no_alloc_shim_in_runtime_ctx hrpl hrctx)
    (rust_alloc_zeroed_in_runtime_ctx m.Heap m.Block maxReq physAvail slotsAvail callocStack hrpl hrctx hcalloc)
    (fun p s => rust_alloc_in_runtime_ctx m p s hrpl hrctx hm)
    (fun ptr req p s => rust_dealloc_block_in_runtime_ctx m ptr req p s hrpl hrctx hm)

/-- Active-slice `Vec<u8>` corollary (`(hmacWith sha256CompressState key data).take outLen` +
`ptsToUninit` capacity tail) for `libcrux_hmac::hmac` (`Algorithm::Sha256`). -/
theorem libcrux_hmac_sha256_vec_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
    (dataPtr : BitVec 64) (dqData : Dfrac) (data : List (BitVec 8)) (tagOpt : Option (BitVec 64))
    (maxReq physAvail slotsAvail callocStack : Nat) (hmax64 : 64 ≤ maxReq)
    (hpl : LibcruxHmacPlacement pl) (hrpl : RuntimePlacement pl)
    (hhmac : ctx ⊢ LibcruxHmacCtx pl) (hrctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hcalloc : AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec m.Heap m.Block maxReq physAvail slotsAvail callocStack)) :
    AbiCallOk onExit (pl.symAddr libcruxHmacSym) ctx
      (libcruxHmacSha256VecSpec m.Heap m.Block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
        physAvail slotsAvail callocStack m.mallocStackNeed m.freeStackNeed) := by
  have hbase := libcrux_hmac_sha256_in_runtime_ctx m sretPtr keyPtr dqKey key dataPtr dqData data
    tagOpt maxReq physAvail slotsAvail callocStack hmax64 hpl hrpl hhmac hrctx hm hcalloc
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  have hok := hbase rb0 (hmacStackNeed callocStack m.mallocStackNeed m.freeStackNeed) hsp0 (Nat.le_refl _)
  apply Reaches.bupd_post
  refine Reaches.conseq (by dsimp only [libcruxHmacSha256VecSpec]; sep_perm) ?_ hok; intro pc'
  dsimp only [libcruxHmacSha256Spec, libcruxHmacSha256VecSpec]
  let outLen := hmacTagOutLen tagOpt; let tagBs := hmacWith sha256CompressState key data
  have hout_le : outLen ≤ 32 := hmacTagOutLen_le_32 tagOpt
  have htag_len : tagBs.length = 32 := hmacWith_length sha256CompressState key data
  have htake_len : (tagBs.take outLen).length = outLen := List.length_take_of_le (by omega)
  have hdrop_len : (tagBs.drop outLen).length = 32 - outLen := by rw [List.length_drop, htag_len]
  apply pure_sepConj_elim_left; intro hpc
  refine Entails.trans ?_ (bupd_frame_l _ _); apply pure_sepConj_intro_left hpc
  apply sepExists_elim; intro rb'
  refine Entails.trans ?_ (bupd_sepExists _); refine Entails.trans ?_ (sepExists_intro _ rb')
  apply pure_sepConj_elim_left; intro hcs
  refine Entails.trans ?_ (bupd_frame_l _ _); apply pure_sepConj_intro_left hcs
  refine Entails.trans ?_ (bupd_frame_l _ _); apply sepConj_mono_right _
  refine Entails.trans ?_ (bupd_frame_l _ _); apply sepConj_mono_right _
  apply sepExists_elim; intro outPtr
  refine Entails.trans ?_ (bupd_sepExists _); refine Entails.trans ?_ (sepExists_intro _ outPtr)
  apply pure_sepConj_elim_left; intro hout
  refine Entails.trans ?_ (bupd_frame_l _ _); apply pure_sepConj_intro_left hout
  have hsplit : ptsTo outPtr .full tagBs =
      (ptsTo outPtr .full (tagBs.take outLen) ∗
       ptsTo (outPtr + BitVec.ofNat 64 outLen) .full (tagBs.drop outLen)) := by
    conv_lhs => rw [← List.take_append_drop outLen tagBs]
    rw [ptsTo_append (by rw [htake_len, hdrop_len]; omega), htake_len]
  dsimp only [tagBs, outLen] at hsplit hdrop_len; sep_rw [hsplit]
  have hd : ptsTo (outPtr + BitVec.ofNat 64 (hmacTagOutLen tagOpt)) .full
      ((hmacWith sha256CompressState key data).drop (hmacTagOutLen tagOpt)) ⊢
      Carbon.bupd (ptsToUninit (outPtr + BitVec.ofNat 64 (hmacTagOutLen tagOpt))
        (32 - hmacTagOutLen tagOpt)) :=
    Entails.trans (ptsTo_uninit_of_full _ _) (bupd_mono (Entails.of_eq (by rw [hdrop_len])))
  sep_apply hd; sep_frame

end LibsignalBinary.Proofs.Crypto.Hmac.LibcruxHmac
