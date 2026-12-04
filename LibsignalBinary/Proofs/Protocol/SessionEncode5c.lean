/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode5a -- proof-setup: allow-public-import
import VerifiedLibraries.Mallocng

/-!
# `SessionRecord::serialize` Encoded-Length Stage (`Protocol.SessionEncode5c`, `P060`)

Defines `VecVecU8Open` (opened `RustVecVecU8Own` keeping `pBuf` and `prev.length` accessible across
stages) and proves `sr_total_len_stage` (`+0x084..+0x128`) of `P060` `SessionRecord::serialize` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionEncode5c

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails AbiCallOk MachineRegs Reaches
  CalleeSavedPreserved StackBelow CodeAtomLoaded
  regsOwn emp ptsToU64 ptsToUninit
  sepExists sepExists_intro sepExists_elim
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolSessionCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8SliceOwn RustVecVecU8Own ProtoSessionData OptSessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  varintLen varintLen_bounds nestedMsgFieldLen
  bv_ofNat_add decide_add_ofNat_cs_ne_true decide_zero_add_cs_ne_true
  hw_varint_raw lsr64_ubfm6_eq ofNat64_eq_zero_iff ofNat64_ne_zero_iff
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen (
  sessionStructureEncodedLen session_structure_encoded_len_ctx_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  SimdCsEq simdCsEq_upd simdCsEq_step
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (encodeRecordStructure)
open LibsignalBinary.Proofs.Protocol.SessionEncode5a (
  sessionRecordSerializeAtom
  prevBodySum currSessionFieldLen encodeRecordStructure_length
  SessionRecordSerializeBounded sr_prev_len_loop
)

/-! ## 1. Opened `Vec<Vec<u8>>` Ownership (`VecVecU8Open`) -/

/-- Non-slice header/tail portion of `VecVecU8Open`. -/
@[expose] def VecVecU8OpenRest (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (cap : Nat) (prev : List (List (BitVec 8))) : SepProp :=
  ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ prev.length ≤ cap ∧ cap < 2 ^ 63 ∧ 24 * cap < 2 ^ 63 ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 24 * cap ≤ 2 ^ 64⌝ ∗
  ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
  ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
  ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
  (if cap = 0 then emp
   else ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * prev.length)) (24 * (cap - prev.length)) ∗
     block bufPtr (24 * cap))

/-- Opened `RustVecVecU8Own block hdrPtr .full prev` exposing `(cap, bufPtr)` so `x22 = bufPtr` and
`x25 = prev.length` remain linked across `+0x084 .. +0x32c`. -/
@[expose] def VecVecU8Open (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (cap : Nat) (prev : List (List (BitVec 8))) : SepProp :=
  RustVecU8SliceOwn block bufPtr .full prev ∗ VecVecU8OpenRest block hdrPtr bufPtr cap prev

theorem rustVecVecU8Own_to_open (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (prev : List (List (BitVec 8))) :
    RustVecVecU8Own block hdrPtr .full prev ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64, VecVecU8Open block hdrPtr bufPtr cap prev := by
  dsimp only [RustVecVecU8Own, VecVecU8Open, VecVecU8OpenRest]
  refine sepExists_elim fun cap => sepExists_elim fun bufPtr =>
    pure_sepConj_elim_left fun hbnd => ?_
  refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  by_cases hc0 : cap = 0
  · subst hc0
    have hp : prev = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hp
    simp only [↓reduceIte, RustVecU8SliceOwn]
    exact Entails.trans (pure_sepConj_intro_left hbnd Entails.rfl) (by sep_perm)
  · simp only [hc0, ↓reduceIte]
    exact Entails.trans (pure_sepConj_intro_left hbnd Entails.rfl) (by sep_perm)

/-! ## 2. Arithmetic & Bitfield Helpers for `+0x094..+0x118` -/

private theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by
  dsimp [MAX_MALLOC_REQ]; omega

private theorem tbz_63_ofNat_ne_false {n : Nat} (hn : n < 2 ^ 63) :
    (!(BitVec.ofNat 64 n).getLsbD 63) ≠ false := by
  rw [BitVec.getLsbD_ofNat]
  simp [Nat.testBit_lt_two_pow hn]

private theorem ls_ofNat64_lt_false {a b : Nat} (hlt : b < a) (ha : a < 2 ^ 64) :
    decide (BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b) ≠ true := by
  simp only [ne_eq, decide_eq_true_eq, BitVec.le_def,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
  omega

private theorem curr_len_add_eq {ssLen : Nat} (_hlt : nestedMsgFieldLen ssLen < 2 ^ 64) :
    (BitVec.ofNat 64 ssLen + BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 ssLen))) + 1#64 =
      BitVec.ofNat 64 (nestedMsgFieldLen ssLen) := by
  dsimp only [nestedMsgFieldLen] at _hlt ⊢
  have hv := varintLen_bounds (BitVec.ofNat 64 ssLen)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl]
  omega

/-! ## 3. Join Helpers at `+0x194` (`prev = []`) and `+0x0c4` (`prev = v :: vs`) -/

private theorem sr_at_194 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded sessionRecordSerializeAtom pl)
    (spF sretPtr pBuf x23v : BitVec 64) (pCap stRem : Nat)
    (curr : Option ProtoSessionData)
    (htot63 : (encodeRecordStructure [] curr).length < 2 ^ 63)
    (rb0 rb : MachineRegs) (Frame : SepProp) (finalPost : BitVec 64 → SepProp)
    (hsp : rb.sp = spF) (h29 : rb.x29 = spF + 0x2c0#64)
    (h8 : rb.x8 = BitVec.ofNat 64 (currSessionFieldLen curr))
    (h19 : rb.x19 = sretPtr) (h22 : rb.x22 = pBuf) (h23 : rb.x23 = x23v)
    (h24 : rb.x24 = spF) (h25 : rb.x25 = 0#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ rbN : MachineRegs,
      rbN.sp = spF → rbN.x29 = spF + 0x2c0#64 →
      rbN.x19 = sretPtr →
      rbN.x20 = BitVec.ofNat 64 (encodeRecordStructure [] curr).length →
      rbN.x22 = pBuf → rbN.x23 = x23v → rbN.x24 = spF → rbN.x25 = 0#64 →
      SimdCsEq rb0 rbN →
      Reaches onExit (pl.atomAddr sessionRecordSerializeAtom.id + 0x128#64)
        (ctx ∗ regsOwn rbN ∗ StackBelow spF stRem ∗
         VecVecU8Open block spF pBuf pCap [] ∗
         OptSessionStructureOwn block (spF + 0x18#64) .full curr ∗ Frame) finalPost) :
    Reaches onExit (pl.atomAddr sessionRecordSerializeAtom.id + 0x194#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF stRem ∗
       VecVecU8Open block spF pBuf pCap [] ∗
       OptSessionStructureOwn block (spF + 0x18#64) .full curr ∗ Frame) finalPost := by
  have hc_eq : (encodeRecordStructure [] curr).length = currSessionFieldLen curr := by
    rw [encodeRecordStructure_length]; simp [prevBodySum]
  have hrb : rb =
      { rb with
        sp := spF, x29 := spF + 0x2c0#64,
        x8 := BitVec.ofNat 64 (currSessionFieldLen curr),
        x19 := sretPtr, x22 := pBuf, x23 := x23v, x24 := spF, x25 := 0#64 } := by
    cases rb; dsimp only at *; rw [hsp, h29, h8, h19, h22, h23, h24, h25]
  rw [hrb]; sym_steps; sym_branch hhs
  · exact absurd hhs (decide_zero_add_cs_ne_true _)
  · rw [← hc_eq]
    sym_branch htbz
    · sym_bind_regs rbN
      exact Reaches.mono_pre (by sep_frame)
        (hk rbN rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd rfl))
    · exact absurd htbz (tbz_63_ofNat_ne_false htot63)

private theorem sr_at_0c4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded sessionRecordSerializeAtom pl)
    (spF sretPtr pBuf x23v : BitVec 64) (pCap stRem : Nat)
    (v : List (BitVec 8)) (vs : List (List (BitVec 8)))
    (curr : Option ProtoSessionData)
    (htot63 : (encodeRecordStructure (v :: vs) curr).length < 2 ^ 63)
    (hlen64 : (v :: vs).length < 2 ^ 64)
    (rb0 rb : MachineRegs) (Frame : SepProp) (finalPost : BitVec 64 → SepProp)
    (hsp : rb.sp = spF) (h29 : rb.x29 = spF + 0x2c0#64)
    (h8 : rb.x8 = BitVec.ofNat 64 (currSessionFieldLen curr))
    (h19 : rb.x19 = sretPtr) (h22 : rb.x22 = pBuf) (h23 : rb.x23 = x23v)
    (h24 : rb.x24 = spF) (h25 : rb.x25 = BitVec.ofNat 64 (v :: vs).length)
    (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ rbN : MachineRegs,
      rbN.sp = spF → rbN.x29 = spF + 0x2c0#64 →
      rbN.x19 = sretPtr →
      rbN.x20 = BitVec.ofNat 64 (encodeRecordStructure (v :: vs) curr).length →
      rbN.x22 = pBuf → rbN.x23 = x23v → rbN.x24 = spF →
      rbN.x25 = BitVec.ofNat 64 (v :: vs).length →
      SimdCsEq rb0 rbN →
      Reaches onExit (pl.atomAddr sessionRecordSerializeAtom.id + 0x128#64)
        (ctx ∗ regsOwn rbN ∗ StackBelow spF stRem ∗
         VecVecU8Open block spF pBuf pCap (v :: vs) ∗
         OptSessionStructureOwn block (spF + 0x18#64) .full curr ∗ Frame) finalPost) :
    Reaches onExit (pl.atomAddr sessionRecordSerializeAtom.id + 0x0c4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF stRem ∗
       VecVecU8Open block spF pBuf pCap (v :: vs) ∗
       OptSessionStructureOwn block (spF + 0x18#64) .full curr ∗ Frame) finalPost := by
  have htot_eq := encodeRecordStructure_length (v :: vs) curr
  have hrb : rb =
      { rb with
        sp := spF, x29 := spF + 0x2c0#64,
        x8 := BitVec.ofNat 64 (currSessionFieldLen curr),
        x19 := sretPtr, x22 := pBuf, x23 := x23v, x24 := spF,
        x25 := BitVec.ofNat 64 (v :: vs).length } := by
    cases rb; dsimp only at *; rw [hsp, h29, h8, h19, h22, h23, h24, h25]
  rw [hrb]
  dsimp only [VecVecU8Open]
  sym_steps to 0x0d0
  sym_bind_regs rbLoop
  refine Reaches.mono_pre (by sep_frame) <|
    sr_prev_len_loop block .full hcode spF rb0 stRem
      (BitVec.ofNat 64 (currSessionFieldLen curr)) sretPtr pBuf x23v
      (BitVec.ofNat 64 (v :: vs).length)
      vs v pBuf 0 (by omega) hlen64 rbLoop
      (VecVecU8OpenRest block spF pBuf pCap (v :: vs) ∗
       OptSessionStructureOwn block (spF + 0x18#64) .full curr ∗ Frame) finalPost
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd rfl)
      fun rbEnd hspE h29E h8E h19E h22E h23E h24E h25E h12E hsimdE => ?_
  rw [Nat.zero_add] at h12E
  have hrbE : rbEnd =
      { rbEnd with
        sp := spF, x29 := spF + 0x2c0#64,
        x8 := BitVec.ofNat 64 (currSessionFieldLen curr),
        x12 := BitVec.ofNat 64 (prevBodySum (v :: vs)),
        x19 := sretPtr, x22 := pBuf, x23 := x23v, x24 := spF,
        x25 := BitVec.ofNat 64 (v :: vs).length } := by
    cases rbEnd; dsimp only at *; rw [hspE, h29E, h8E, h12E, h19E, h22E, h23E, h24E, h25E]
  rw [hrbE]
  simp only [List.length_cons] at htot_eq hlen64
  sym_steps; sym_branch hhs1
  · exact absurd hhs1 (decide_add_ofNat_cs_ne_true (by omega))
  · rw [bv_ofNat_add (by omega)]
    sym_steps; sym_branch hhs2
    · exact absurd hhs2 (decide_add_ofNat_cs_ne_true (by omega))
    · rw [bv_ofNat_add (by omega), ← htot_eq]
      sym_branch htbz
      · sym_bind_regs rbN
        exact Reaches.mono_pre (by dsimp only [VecVecU8Open]; sep_frame)
          (hk rbN rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimdE rfl))
      · exact absurd htbz (tbz_63_ofNat_ne_false htot63)

/-! ## 4. Stage 2: `RecordStructure::encoded_len` (`+0x084..+0x128`) -/

theorem sr_total_len_stage {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (stRem : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionRecordSerializeAtom pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (spF sretPtr pBuf x23v : BitVec 64) (pCap : Nat)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hbnd : SessionRecordSerializeBounded prev curr)
    (hsp_al : spF.toNat % 16 = 0)
    (hst : 144 ≤ stRem)
    (rb0 rb : MachineRegs) (Frame : SepProp) (finalPost : BitVec 64 → SepProp)
    (hsp : rb.sp = spF) (h29 : rb.x29 = spF + 0x2c0#64)
    (h19 : rb.x19 = sretPtr) (h23 : rb.x23 = x23v) (h24 : rb.x24 = spF)
    (hx23_opt : (x23v + 1#64 == 0#64) = curr.isNone) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ rbN : MachineRegs,
      rbN.sp = spF → rbN.x29 = spF + 0x2c0#64 →
      rbN.x19 = sretPtr →
      rbN.x20 = BitVec.ofNat 64 (encodeRecordStructure prev curr).length →
      rbN.x22 = pBuf → rbN.x23 = x23v → rbN.x24 = spF →
      rbN.x25 = BitVec.ofNat 64 prev.length →
      SimdCsEq rb0 rbN →
      Reaches onExit (pl.atomAddr sessionRecordSerializeAtom.id + 0x128#64)
        (ctx ∗ regsOwn rbN ∗ StackBelow spF stRem ∗
         VecVecU8Open block spF pBuf pCap prev ∗
         OptSessionStructureOwn block (spF + 0x18#64) .full curr ∗ Frame) finalPost) :
    Reaches onExit (pl.atomAddr sessionRecordSerializeAtom.id + 0x084#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF stRem ∗
       VecVecU8Open block spF pBuf pCap prev ∗
       OptSessionStructureOwn block (spF + 0x18#64) .full curr ∗ Frame) finalPost := by
  have hv_el := hpl.no_veneers sessionRecordSerializeAtom.id 0x090
  have hsp_cur : rb.sp.toNat % 16 = 0 := hsp ▸ hsp_al
  have hlt63 := max_malloc_req_lt_pow63
  obtain ⟨h24Max, _, hcurrBnd, htotMax⟩ := hbnd
  have htot63 : (encodeRecordStructure prev curr).length < 2 ^ 63 := by omega
  have hlen64 : prev.length < 2 ^ 64 := by omega
  have hrb : rb =
      { rb with
        sp := spF, x29 := spF + 0x2c0#64,
        x19 := sretPtr, x23 := x23v, x24 := spF } := by
    cases rb; dsimp only at *; rw [hsp, h29, h19, h23, h24]
  rw [hrb]
  cases curr with
  | none =>
    dsimp only [Option.isNone] at hx23_opt
    conv => arg 3; dsimp only [VecVecU8Open, VecVecU8OpenRest]
    sym_steps to 0x190
    cases prev with
    | nil =>
      sym_steps to 0x194; sym_bind_regs rb1
      exact Reaches.mono_pre (by dsimp only [VecVecU8Open, VecVecU8OpenRest]; sep_frame)
        (sr_at_194 block hcode spF sretPtr pBuf x23v pCap stRem none htot63
          rb0 rb1 Frame finalPost rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd rfl) hk)
    | cons v vs =>
      sym_branch hnz
      · sym_bind_regs rb1
        exact Reaches.mono_pre (by dsimp only [VecVecU8Open, VecVecU8OpenRest]; sep_frame)
          (sr_at_0c4 block hcode spF sretPtr pBuf x23v pCap stRem v vs none htot63 hlen64
            rb0 rb1 Frame finalPost rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd rfl) hk)
      · exfalso
        have ht := (ofNat64_ne_zero_iff hlen64).mpr (by simp)
        simp only [List.length_cons] at ht
        rw [ht] at hnz; cases hnz
  | some sd =>
    dsimp only [Option.isNone] at hx23_opt
    have hcf_lt : currSessionFieldLen (some sd) < 2 ^ 64 := by
      have := encodeRecordStructure_length prev (some sd); omega
    have hss_lt : sessionStructureEncodedLen sd < 2 ^ 64 := by
      dsimp only [currSessionFieldLen, nestedMsgFieldLen] at hcf_lt; omega
    dsimp only [OptSessionStructureOwn]
    sym_steps to 0x090
    sym_call (session_structure_encoded_len_ctx_ok block (spF + 24#64) .full sd hpl hsess)
    have hsimd1 := simdCsEq_step hsimd ‹CalleeSavedPreserved _ _›
    refine Reaches.mono_pre
      (P' := ⌜rb_ret.x0 = BitVec.ofNat 64 (sessionStructureEncodedLen sd)⌝ ∗ _)
      (by sep_frame; exact Entails.rfl) (Reaches.pure_left fun hx0_ret => ?_)
    conv => arg 3; dsimp only [VecVecU8Open, VecVecU8OpenRest]
    rw [hx0_ret]
    sym_steps
    rw [lsr64_ubfm6_eq, hw_varint_raw, curr_len_add_eq hcf_lt]
    sym_branch hls
    · exfalso
      have hv_lt : varintLen (BitVec.ofNat 64 (sessionStructureEncodedLen sd)) <
          nestedMsgFieldLen (sessionStructureEncodedLen sd) := by
        dsimp only [nestedMsgFieldLen]; omega
      exact ls_ofNat64_lt_false hv_lt hcf_lt hls
    · sym_steps
      cases prev with
      | nil =>
        sym_steps to 0x194; sym_bind_regs rb1
        exact Reaches.mono_pre
          (by dsimp only [VecVecU8Open, VecVecU8OpenRest, OptSessionStructureOwn]; sep_frame)
          (sr_at_194 block hcode spF sretPtr pBuf x23v pCap stRem (some sd) htot63
            rb0 rb1 Frame finalPost rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd1 rfl) hk)
      | cons v vs =>
        sym_branch hcbz
        · exfalso
          have hz := (ofNat64_eq_zero_iff (by simpa [List.length_cons] using hlen64)).mp hcbz
          simp at hz
        · sym_bind_regs rb1
          exact Reaches.mono_pre
            (by dsimp only [VecVecU8Open, VecVecU8OpenRest, OptSessionStructureOwn]; sep_frame)
            (sr_at_0c4 block hcode spF sretPtr pBuf x23v pCap stRem v vs (some sd) htot63 hlen64
              rb0 rb1 Frame finalPost rfl rfl rfl rfl rfl rfl rfl rfl
              (simdCsEq_upd hsimd1 rfl) hk)

end LibsignalBinary.Proofs.Protocol.SessionEncode5c
