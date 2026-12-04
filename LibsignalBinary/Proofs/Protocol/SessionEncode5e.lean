/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode5c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode5d -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims

/-!
# `SessionRecord::serialize` Output Allocation & Encoding Stage (`Protocol.SessionEncode5e`, `P060`)

Proves `sr_alloc_and_encode_stage` (`+0x128..+0x2b4`) of `P060` `SessionRecord::serialize` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionEncode5e

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs Reaches
  CalleeSavedPreserved StackBelow CodeAtomLoaded
  regsOwn emp ptsTo ptsToU64 ptsToUninit
  ptsToUninit_add ptsToUninit_zero false_elim
  sepExists sepExists_intro
  emp_sepConj sepConj_emp sepConj_assoc pure_sepConj_intro_left pure_sepConj_elim_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCodecsCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own ProtoSessionData OptSessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  VecU8CapOwn ProtocolProstPrimitives
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  nestedMsgFieldLen ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen (
  sessionStructureEncodedLen session_structure_encoded_len_ctx_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  SimdCsEq simdCsEq_upd simdCsEq_step
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  encodeDelimited encodeSessionStructure encodePrevSessions encodeRecordStructure
  encodeVarint_length encodeDelimited_length
)
open LibsignalBinary.Proofs.Protocol.SessionEncode2 (
  encodeSessionStructure_length VecCapFacts
)
open LibsignalBinary.Proofs.Protocol.SessionEncode4 (session_structure_encode_raw_ctx_ok)
open LibsignalBinary.Proofs.Protocol.SessionEncode5a (
  sessionRecordSerializeAtom
  currSessionFieldLen encodeRecordStructure_length
  SessionRecordSerializeBounded outVecPhysCost outVecSlotsCost
  mul24_shift_eq sr_prev_encode_loop
)
open LibsignalBinary.Proofs.Protocol.SessionEncode5c (VecVecU8Open VecVecU8OpenRest)
open LibsignalBinary.Proofs.Protocol.SessionEncode5d (ptsToU64_pair_eq)

/-! ## 1. `VecU8CapOwn` + `m.Block` -> `RustVecU8Own` Bridge -/

private theorem vecU8CapOwn_to_rustVecU8Own (block : BitVec 64 → Nat → SepProp)
    (vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) :
    (VecU8CapOwn vecPtr bufPtr cap bs ∗ block bufPtr cap) ⊢
      RustVecU8Own block vecPtr .full bs := by
  dsimp only [VecU8CapOwn, RustVecU8Own]
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hv24, hle, hpos, hc63, hne, hbnd⟩ => ?_
  have hc_ne : cap ≠ 0 := by omega
  refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [hc_ne, ↓reduceIte]
  exact pure_sepConj_intro_left ⟨hv24, hle, hc63, hne, hbnd⟩ (by sep_perm)

private theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by
  dsimp [MAX_MALLOC_REQ]; omega

private def currOptBs : Option ProtoSessionData → List (BitVec 8)
  | none => []
  | some sd => encodeDelimited 0x0a#8 (encodeSessionStructure sd)

private theorem currOptBs_append_prev (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) :
    currOptBs curr ++ encodePrevSessions prev = encodeRecordStructure prev curr := by
  cases curr <;> simp [currOptBs, encodeRecordStructure]

/-! ## 2. Stage 3: Output Allocation & `curr` + `prev` Encoding (`+0x128..+0x2b4`) -/

set_option maxHeartbeats 400000 in
theorem sr_alloc_and_encode_stage {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (pa1 sa1 stRem : Nat) (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionRecordSerializeAtom pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolProstPrimitives onExit pl ctx m)
    (spF sretPtr pBuf x23v : BitVec 64) (pCap : Nat)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hbnd : SessionRecordSerializeBounded prev curr)
    (hpa1 : outVecPhysCost (encodeRecordStructure prev curr).length ≤ pa1)
    (hsa1 : outVecSlotsCost (encodeRecordStructure prev curr).length ≤ sa1)
    (hsp_bnd : spF.toNat + 704 ≤ 2 ^ 64)
    (hsp_al : spF.toNat % 16 = 0)
    (hst : 256 + m.mallocStackNeed ≤ stRem)
    (rb0 rb : MachineRegs) (Frame : SepProp) (finalPost : BitVec 64 → SepProp)
    (hsp : rb.sp = spF) (h29 : rb.x29 = spF + 0x2c0#64)
    (h19 : rb.x19 = sretPtr)
    (h20 : rb.x20 = BitVec.ofNat 64 (encodeRecordStructure prev curr).length)
    (h22 : rb.x22 = pBuf) (h23 : rb.x23 = x23v) (h24 : rb.x24 = spF)
    (h25 : rb.x25 = BitVec.ofNat 64 prev.length)
    (hx23_opt : (x23v + 1#64 == 0#64) = curr.isNone) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ rbN : MachineRegs,
      rbN.sp = spF → rbN.x29 = spF + 0x2c0#64 →
      rbN.x19 = sretPtr → rbN.x23 = x23v → rbN.x24 = spF →
      SimdCsEq rb0 rbN →
      Reaches onExit (pl.atomAddr sessionRecordSerializeAtom.id + 0x2b4#64)
        (ctx ∗ regsOwn rbN ∗ StackBelow spF stRem ∗
         RustVecU8Own m.Block (spF + 0x170#64) .full (encodeRecordStructure prev curr) ∗
         ptsToUninit (spF + 0x188#64) 312 ∗
         VecVecU8Open m.Block spF pBuf pCap prev ∗
         OptSessionStructureOwn m.Block (spF + 0x18#64) .full curr ∗
         m.Heap (pa1 - outVecPhysCost (encodeRecordStructure prev curr).length)
           (sa1 - outVecSlotsCost (encodeRecordStructure prev curr).length) ∗
         Frame) finalPost) :
    Reaches onExit (pl.atomAddr sessionRecordSerializeAtom.id + 0x128#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF stRem ∗
       ptsToUninit (spF + 0x170#64) 336 ∗
       VecVecU8Open m.Block spF pBuf pCap prev ∗
       OptSessionStructureOwn m.Block (spF + 0x18#64) .full curr ∗
       m.Heap pa1 sa1 ∗ Frame) finalPost := by
  have hv_sh := hpl.no_veneers sessionRecordSerializeAtom.id 0x12c
  have hv_al := hpl.no_veneers sessionRecordSerializeAtom.id 0x13c
  have hv_el := hpl.no_veneers sessionRecordSerializeAtom.id 0x16c
  have hv_vi := hpl.no_veneers sessionRecordSerializeAtom.id 0x174
  have hv_er := hpl.no_veneers sessionRecordSerializeAtom.id 0x180
  have hsp_cur : rb.sp.toNat % 16 = 0 := hsp ▸ hsp_al
  have hlt63 := max_malloc_req_lt_pow63
  obtain ⟨h24Max, _, hcurrBnd, htotMax⟩ := hbnd
  let totalLen := (encodeRecordStructure prev curr).length
  have htot63 : totalLen < 2 ^ 63 := by dsimp only [totalLen]; omega
  have htot64 : totalLen < 2 ^ 64 := by omega
  have hsp368_24 : (spF + 368#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (368#64 : BitVec 64).toNat = 368 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  -- Carve `ptsToUninit (spF + 368) 336` into `16 + 8 + 312`
  rw [ptsToUninit_add (addr := spF + 368#64) (m := 24) (n := 312) (by decide),
      ptsToUninit_add (addr := spF + 368#64) (m := 16) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hrb : rb =
      { rb with
        sp := spF, x29 := spF + 0x2c0#64,
        x19 := sretPtr, x20 := BitVec.ofNat 64 totalLen,
        x22 := pBuf, x23 := x23v, x24 := spF,
        x25 := BitVec.ofNat 64 prev.length } := by
    cases rb; dsimp only at *; rw [hsp, h29, h19, h20, h22, h23, h24, h25]
  rw [hrb]
  sym_branch htot0
  · -- Fast path: `totalLen = 0` (`curr = none ∧ prev = []`)
    have htl_z : totalLen = 0 := (ofNat64_eq_zero_iff htot64).mp htot0
    have hp_cf_z : (SessionEncode5a.prevBodySum prev + prev.length) + currSessionFieldLen curr = 0 := by
      rw [← encodeRecordStructure_length]; exact htl_z
    have hprev_nil : prev = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hcurr_none : curr = none := by
      cases curr with
      | none => rfl
      | some sd =>
        exfalso
        dsimp only [currSessionFieldLen, nestedMsgFieldLen] at hp_cf_z
        omega
    subst hprev_nil hcurr_none
    dsimp only [Option.isNone] at hx23_opt
    simp only [List.length_nil, encodeRecordStructure,
      SessionEncode1.encodePrevSessions,
      outVecPhysCost, outVecSlotsCost] at hk ⊢
    sym_steps to 0x1b8; sym_branch hne
    · exfalso; rw [bne_iff_ne] at hne; exact hne (beq_iff_eq.mp hx23_opt)
    · sym_steps to 0x2b4
      rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl,
          ← ptsToU64_pair_eq (spF + 368#64) 0#64 1#64]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hpackEmpty :
          (ptsToU64 (spF + 368#64) .full 0#64 ∗
           ptsToU64 (spF + 376#64) .full 1#64 ∗
           ptsToU64 (spF + 384#64) .full 0#64) ⊢
          RustVecU8Own m.Block (spF + 368#64) .full [] := by
        dsimp only [RustVecU8Own]
        simp only [List.length_nil, BitVec.add_assoc, BitVec.reduceAdd]
        refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) 0)
        refine Entails.trans ?_ (sepExists_intro _ 1#64)
        simp only [↓reduceIte, sepConj_emp]
        exact pure_sepConj_intro_left ⟨hsp368_24, Nat.zero_le 0, by decide, by decide, by decide⟩
          (by sep_perm)
      sym_bind_regs rbN
      exact Reaches.mono_pre (by sep_rw [hpackEmpty]; sep_frame)
        (hk rbN rfl rfl rfl rfl rfl (simdCsEq_upd hsimd rfl))
  · -- Non-empty path: `1 ≤ totalLen ≤ MAX_MALLOC_REQ`
    have htl_nz : totalLen ≠ 0 := fun hz =>
      Bool.eq_false_iff.mp htot0 ((ofNat64_eq_zero_iff htot64).mpr hz)
    have htl_pos : 1 ≤ totalLen := by omega
    have htl_tn : (BitVec.ofNat 64 totalLen).toNat = totalLen := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64]
    dsimp only [totalLen] at htl_nz
    simp only [outVecPhysCost, outVecSlotsCost, htl_nz, ↓reduceIte] at hpa1 hsa1 hk
    sym_call (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt)
    have hsimd1 := simdCsEq_step hsimd ‹CalleeSavedPreserved _ _›
    sym_steps
    have ha_pos : 1 ≤ (BitVec.ofNat 64 totalLen).toNat := by rw [htl_tn]; exact htl_pos
    have ha_max : (BitVec.ofNat 64 totalLen).toNat ≤ MAX_MALLOC_REQ := by rw [htl_tn]; exact htotMax
    have ha_al_le : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤
        (BitVec.ofNat 64 totalLen).toNat := by rw [htl_tn]; exact htl_pos
    have ha_pa : mallocPhysCost (BitVec.ofNat 64 totalLen).toNat ≤ pa1 := by rw [htl_tn]; exact hpa1
    have ha_sa : mallocSlotsCost (BitVec.ofNat 64 totalLen).toNat ≤ sa1 := by rw [htl_tn]; exact hsa1
    sym_call (rust_alloc_in_runtime_ctx m pa1 sa1 hpl.runtime hrt hm)
    have hsimd2 := simdCsEq_step hsimd1 ‹CalleeSavedPreserved _ _›
    sym_branch hbr_oom
    · simp only [beq_iff_eq] at hbr_oom
      simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
      exact Reaches.mono_pre
        (Entails.trans (by sep_cancel : _ ⊢ ⌜False⌝) (false_elim (⌜False⌝ ∗ emp)))
        (Reaches.pure_left False.elim)
    · rw [htl_tn]
      let outBuf := rb_ret.x0
      apply Reaches.assert_pure
        (φ := outBuf ≠ 0#64 ∧ outBuf.toNat % 16 = 0 ∧
              outBuf.toNat + totalLen ≤ USER_VA_LIMIT ∧ outBuf.toNat + totalLen ≤ 2 ^ 64)
        (by sep_frame)
      rintro ⟨houtNe, _, _, houtBnd⟩
      have hvOut : VecCapFacts (spF + 368#64) outBuf totalLen :=
        ⟨hsp368_24, htl_pos, htot63, houtNe, houtBnd⟩
      sym_steps
      rw [← ptsToU64_pair_eq (spF + 368#64) (BitVec.ofNat 64 totalLen) outBuf]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      -- Join point at `+0x1bc` after encoding `curr` into `curBs := currOptBs curr`
      suffices hk1bc : ∀ rbC : MachineRegs,
          rbC.sp = spF → rbC.x29 = spF + 0x2c0#64 →
          rbC.x19 = sretPtr → rbC.x22 = pBuf → rbC.x23 = x23v →
          rbC.x24 = spF → rbC.x25 = BitVec.ofNat 64 prev.length →
          SimdCsEq rb0 rbC →
          Reaches onExit (pl.atomAddr sessionRecordSerializeAtom.id + 0x1bc#64)
            (ctx ∗ regsOwn rbC ∗ StackBelow spF stRem ∗
             VecU8CapOwn (spF + 368#64) outBuf totalLen (currOptBs curr) ∗
             m.Block outBuf totalLen ∗
             ptsToUninit (spF + 392#64) 312 ∗
             VecVecU8Open m.Block spF pBuf pCap prev ∗
             OptSessionStructureOwn m.Block (spF + 24#64) .full curr ∗
             m.Heap (pa1 - mallocPhysCost totalLen) (sa1 - mallocSlotsCost totalLen) ∗
             Frame) finalPost by
        cases curr with
        | none =>
          dsimp only [Option.isNone] at hx23_opt
          sym_branch _hbeq
          have hpackCap0 :
              (ptsToU64 (spF + 368#64) .full (BitVec.ofNat 64 totalLen) ∗
               ptsToU64 (spF + 376#64) .full outBuf ∗
               ptsToU64 (spF + 384#64) .full 0#64 ∗
               ptsToUninit outBuf totalLen) ⊢
              VecU8CapOwn (spF + 368#64) outBuf totalLen [] := by
            dsimp only [VecU8CapOwn]
            simp only [List.length_nil, BitVec.add_zero, Nat.sub_zero,
              BitVec.add_assoc, BitVec.reduceAdd, Carbon.ptsTo_nil, emp_sepConj]
            exact pure_sepConj_intro_left
              ⟨hsp368_24, Nat.zero_le _, htl_pos, htot63, houtNe, houtBnd⟩ (by sep_perm)
          sym_bind_regs rbC
          exact Reaches.mono_pre (by sep_rw [hpackCap0]; sep_frame)
            (hk1bc rbC rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd2 rfl))
        | some sd =>
          dsimp only [Option.isNone] at hx23_opt
          dsimp only [OptSessionStructureOwn, currOptBs]
          sym_branch _hbeq
          have hcurr_fit : (encodeDelimited 0x0a#8 (encodeSessionStructure sd)).length ≤ totalLen := by
            have hc := currOptBs_append_prev prev (some sd)
            dsimp only [currOptBs] at hc
            dsimp only [totalLen]; rw [← hc, List.length_append]; omega
          have hss_lt : sessionStructureEncodedLen sd < 2 ^ 64 := by
            rw [encodeDelimited_length, encodeSessionStructure_length] at hcurr_fit
            dsimp only [nestedMsgFieldLen] at hcurr_fit; omega
          have htl_split : totalLen = 1 + (totalLen - 1) := by omega
          conv => arg 3; pattern (ptsToUninit rb_ret.x0 totalLen)
                  rw [htl_split,
                      ptsToUninit_add (addr := rb_ret.x0) (m := 1) (n := totalLen - 1) (by omega)]
          sym_steps
          rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 10#64)).truncate 8 = 0x0a#8 from rfl]
          have hpackByte :
              (ptsToU64 (spF + 368#64) .full (BitVec.ofNat 64 totalLen) ∗
               ptsToU64 (spF + 376#64) .full outBuf ∗
               ptsToU64 (spF + 384#64) .full 1#64 ∗
               ptsTo outBuf .full [0x0a#8] ∗
               ptsToUninit (outBuf + 1#64) (totalLen - 1)) ⊢
              VecU8CapOwn (spF + 368#64) outBuf totalLen [0x0a#8] := by
            dsimp only [VecU8CapOwn]
            simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
            exact pure_sepConj_intro_left
              ⟨hsp368_24, htl_pos, htl_pos, htot63, houtNe, houtBnd⟩ (by sep_perm)
          sep_rw [hpackByte]
          sym_call (session_structure_encoded_len_ctx_ok m.Block (spF + 24#64) .full sd hpl hsess)
          have hsimd3 := simdCsEq_step hsimd2 ‹CalleeSavedPreserved _ _›
          sym_open_inv as ⟨hx0_el⟩
          rw [hx0_el, ← encodeSessionStructure_length sd]
          sym_steps
          have hfit_vi :
              ([0x0a#8] : List (BitVec 8)).length +
                (encodeVarint (BitVec.ofNat 64 (encodeSessionStructure sd).length)).length ≤
              totalLen := by
            rw [encodeDelimited_length] at hcurr_fit
            dsimp only [nestedMsgFieldLen] at hcurr_fit
            simp only [List.length_singleton, encodeVarint_length]; omega
          sym_call (hext.encode_varint_cap_ok
            (BitVec.ofNat 64 (encodeSessionStructure sd).length)
            (spF + 368#64) outBuf totalLen [0x0a#8])
          have hsimd4 := simdCsEq_step hsimd3 ‹CalleeSavedPreserved _ _›
          sym_steps
          have hfit_er :
              1 + (encodeVarint (BitVec.ofNat 64 (encodeSessionStructure sd).length)).length +
                (encodeSessionStructure sd).length ≤ totalLen := by
            rw [encodeDelimited_length] at hcurr_fit
            dsimp only [nestedMsgFieldLen] at hcurr_fit
            simp only [encodeVarint_length]; omega
          sym_call (session_structure_encode_raw_ctx_ok m m.Block (spF + 24#64) (spF + 368#64)
            outBuf .full sd totalLen
            ([0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (encodeSessionStructure sd).length))
            hpl hcodecs hsess hrt hext)
          have hsimd5 := simdCsEq_step hsimd4 ‹CalleeSavedPreserved _ _›
          have hdelim_eq :
              ([0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (encodeSessionStructure sd).length)) ++
                encodeSessionStructure sd =
              encodeDelimited 0x0a#8 (encodeSessionStructure sd) := by
            simp [encodeDelimited]
          rw [hdelim_eq]
          sym_steps to 0x1bc
          sym_bind_regs rbC
          exact Reaches.mono_pre (by dsimp only [OptSessionStructureOwn]; sep_frame)
            (hk1bc rbC rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd5 rfl))
      intro rbC hspC h29C h19C h22C h23C h24C h25C hsimdC
      have hrbC : rbC =
          { rbC with
            sp := spF, x29 := spF + 0x2c0#64,
            x19 := sretPtr, x22 := pBuf, x23 := x23v,
            x24 := spF, x25 := BitVec.ofNat 64 prev.length } := by
        cases rbC; dsimp only at *; rw [hspC, h29C, h19C, h22C, h23C, h24C, h25C]
      rw [hrbC]
      cases prev with
      | nil =>
        simp only [List.length_nil]
        sym_steps to 0x2b4
        have hcurr_tot : currOptBs curr = encodeRecordStructure [] curr := by
          simpa [encodePrevSessions] using currOptBs_append_prev [] curr
        rw [hcurr_tot]
        sep_rw [vecU8CapOwn_to_rustVecU8Own m.Block (spF + 368#64) outBuf totalLen
          (encodeRecordStructure [] curr)]
        sym_bind_regs rbN
        exact Reaches.mono_pre (by sep_frame)
          (hk rbN rfl rfl rfl rfl rfl (simdCsEq_upd hsimdC rfl))
      | cons v vs =>
        have h24_lt : 24 * (v :: vs).length < 2 ^ 64 := by
          simp only [List.length_cons] at h24Max ⊢; omega
        sym_branch hcbz
        · exfalso
          have hz := (ofNat64_eq_zero_iff (by simp only [List.length_cons] at h24_lt; omega)).mp hcbz
          simp at hz
        · conv => arg 3; pattern (VecU8CapOwn (spF + 368#64) outBuf totalLen (currOptBs curr))
                  dsimp only [VecU8CapOwn]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          sym_steps to 0x200
          have hx25_mul :
              (BitVec.ofNat 64 (vs.length + 1) + BitVec.ofNat 64 (vs.length + 1) <<< 1) <<< 3 =
              BitVec.ofNat 64 (24 * (v :: vs).length) :=
            mul24_shift_eq h24_lt
          rw [hx25_mul]
          have hrepackCap :
              (⌜(spF + 368#64).toNat + 24 ≤ 2 ^ 64 ∧ (currOptBs curr).length ≤ totalLen ∧
                0 < totalLen ∧ totalLen < 2 ^ 63 ∧ outBuf ≠ 0#64 ∧
                outBuf.toNat + totalLen ≤ 2 ^ 64⌝ ∗
               ptsToU64 (spF + 368#64) .full (BitVec.ofNat 64 totalLen) ∗
               ptsToU64 (spF + 376#64) .full outBuf ∗
               ptsToU64 (spF + 384#64) .full (BitVec.ofNat 64 (currOptBs curr).length) ∗
               ptsTo outBuf .full (currOptBs curr) ∗
               ptsToUninit (outBuf + BitVec.ofNat 64 (currOptBs curr).length)
                 (totalLen - (currOptBs curr).length)) ⊢
              VecU8CapOwn (spF + 368#64) outBuf totalLen (currOptBs curr) := by
            dsimp only [VecU8CapOwn]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
            exact Entails.rfl
          sep_rw [hrepackCap]
          have hfit_prev : (currOptBs curr).length + (encodePrevSessions (v :: vs)).length ≤ totalLen := by
            rw [← List.length_append, currOptBs_append_prev]
          dsimp only [VecVecU8Open]
          sym_bind_regs rbLoop
          refine Reaches.mono_pre (by sep_frame) <|
            sr_prev_encode_loop m hpl hcode hrt hext spF outBuf totalLen stRem rb0
              sretPtr x23v hvOut hsp_al vs v pBuf (currOptBs curr) h24_lt hfit_prev
              rbLoop
              (m.Block outBuf totalLen ∗ ptsToUninit (spF + 392#64) 312 ∗
               VecVecU8OpenRest m.Block spF pBuf pCap (v :: vs) ∗
               OptSessionStructureOwn m.Block (spF + 24#64) .full curr ∗
               m.Heap (pa1 - mallocPhysCost totalLen) (sa1 - mallocSlotsCost totalLen) ∗
               Frame) finalPost
              rfl rfl rfl rfl rfl rfl rfl rfl rfl
              (simdCsEq_upd hsimdC rfl)
              (fun rbEnd hspE h29E h19E h23E h24E hsimdE => ?_) (by omega)
          rw [currOptBs_append_prev (v :: vs) curr]
          sep_rw [vecU8CapOwn_to_rustVecU8Own m.Block (spF + 368#64) outBuf totalLen
            (encodeRecordStructure (v :: vs) curr)]
          exact Reaches.mono_pre (by dsimp only [VecVecU8Open]; sep_frame)
            (hk rbEnd hspE h29E h19E h23E h24E hsimdE)

end LibsignalBinary.Proofs.Protocol.SessionEncode5e
