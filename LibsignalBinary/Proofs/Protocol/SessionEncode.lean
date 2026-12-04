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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode5b -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionEncode5c
import LibsignalBinary.Proofs.Protocol.SessionEncode5d
import LibsignalBinary.Proofs.Protocol.SessionEncode5e

/-!
# Session Protobuf Encoding & `SessionRecord::serialize` (`Protocol.SessionEncode`)

Top-level assembly module for session protobuf encoding in
[LibsignalBinary](../../../README.md):
1. **`P034` `prost::encoding::message::encode::<Chain, Vec<u8>>`** (`prostEncodeChainSpec`,
   `prost_encode_chain_atom_ok` / `_ctx_ok` / `_sym_ok`, re-exported from `SessionEncode3`).
2. **`P030` `<SessionStructure as prost::Message>::encode_raw::<Vec<u8>>`**
   (`sessionStructureEncodeRawU32Spec`, `sessionStructureEncodeRawSpec`,
   `session_structure_encode_raw_u32_atom_ok` / `_ctx_ok` / `_sym_ok`,
   `session_structure_encode_raw_atom_ok` / `_ctx_ok` / `_sym_ok`, re-exported from `SessionEncode4`).
3. **`P060` `SessionRecord::serialize`** (`sessionRecordSerializeAtom`, `sessionRecordSerializeSym`):
   - Exact-cost contract (`sessionRecordSerializeExactSpec`,
     `session_record_serialize_exact_atom_ok` / `_ctx_ok` / `_sym_ok`),
   - Budget-parameterized `(physNeed, slotsNeed, stackNeed)` contract with existential post-heap
     (`sessionRecordSerializeBudgetSpec`, `session_record_serialize_budget_atom_ok` / `_ctx_ok` /
     `_sym_ok`),
   - Concrete `IO_CALL_PHYS` / `IO_CALL_SLOTS` contract (`sessionRecordSerializeSpec`, `rfl`-identical
     to `Cli.StoresSpecs.sessionRecordSerializeSpec`, `session_record_serialize_sym_ok`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionEncode

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk MachineRegs Reaches
  CalleeSavedPreserved StackBelow CodeAtomLoaded
  regsOwn emp ptsTo ptsToUninit
  sepExists sepExists_intro sepExists_sepConj_left
  emp_sepConj sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolCodecsCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own ProtoSessionData SessionRecordRawOwn ResultNeg2AnyErrOwn
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProtocolProstPrimitives)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  vecVecU8ClonePhysCost vecVecU8CloneSlotsCost
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp simdCsEq_refl simdCsEq_upd simdCsEq_v8_15
)
open LibsignalBinary.Proofs.Protocol.SessionClone (
  sessionStructureCloneAtom sessionStructureCloneCostSpec session_structure_clone_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (encodeRecordStructure sessEnc)
open LibsignalBinary.Proofs.Protocol.SessionEncode5a (
  sessionRecordSerializeAtom sessionRecordSerializeSym
  SessionRecordSerializeBounded
  optSessionClonePhysCost optSessionCloneSlotsCost
  outVecPhysCost outVecSlotsCost
  sessionRecordSerializePhysCost sessionRecordSerializeSlotsCost
  sessionRecordSerializeStackNeed
)
open LibsignalBinary.Proofs.Protocol.SessionEncode5b (optSessCost sr_clone_prologue_gen)
open LibsignalBinary.Proofs.Protocol.SessionEncode5c (
  VecVecU8Open rustVecVecU8Own_to_open sr_total_len_stage
)
open LibsignalBinary.Proofs.Protocol.SessionEncode5d (sr_sret_and_drop_stage)
open LibsignalBinary.Proofs.Protocol.SessionEncode5e (sr_alloc_and_encode_stage)

/-! ## 1. Re-Exports for `P034`, `P030`, & `P060` -/

export LibsignalBinary.Proofs.Protocol.SessionEncode2 (prostEncodeChainAtom)
export LibsignalBinary.Proofs.Protocol.SessionEncode3 (
  prostEncodeChainSpec
  prost_encode_chain_atom_ok prost_encode_chain_ctx_ok prost_encode_chain_sym_ok
)
export LibsignalBinary.Proofs.Protocol.SessionEncode4 (
  sessionStructureEncodeRawAtom
  sessionStructureEncodeRawU32Spec sessionStructureEncodeRawSpec
  session_structure_encode_raw_ctx_ok session_structure_encode_raw_sym_ok
)
export LibsignalBinary.Proofs.Protocol.SessionEncode5a (
  sessionRecordSerializeAtom sessionRecordSerializeSym
  SessionRecordSerializeBounded
  sessionRecordSerializePhysCost sessionRecordSerializeSlotsCost
)

/-! ## 2. Exact-Cost `AbiSpec` & Proof for `P060` `SessionRecord::serialize` -/

/-- Exact-cost `AbiSpec` for `SessionRecord::serialize(sretPtr @ x8 : 48 B, recPtr @ x0)`. -/
@[expose] def sessionRecordSerializeExactSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := sessionRecordSerializeStackNeed m
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = recPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      SessionRecordSerializeBounded prev curr ∧
      sessionRecordSerializePhysCost prev curr ≤ physAvail ∧
      sessionRecordSerializeSlotsCost prev curr ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (sessEnc prev curr) ∗
    SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
    m.Heap (physAvail - sessionRecordSerializePhysCost prev curr)
      (slotsAvail - sessionRecordSerializeSlotsCost prev curr)

theorem sessionRecordSerializeExactSpec_frameX16 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (sretPtr recPtr : BitVec 64) (dq : Dfrac) (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (pa sa : Nat) :
    (sessionRecordSerializeExactSpec m sretPtr recPtr dq prev curr pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem sessionRecordSerializeExactSpec_frameX30 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (sretPtr recPtr : BitVec 64) (dq : Dfrac) (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (pa sa : Nat) :
    (sessionRecordSerializeExactSpec m sretPtr recPtr dq prev curr pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Parametric exact-cost `AbiSpec` for `SessionRecord::serialize` parameterized on the
`SessionStructure::clone` cost model `(ssPhys, ssSlots)`. -/
@[expose] def sessionRecordSerializeCostSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ssPhys ssSlots : ProtoSessionData → Nat)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := sessionRecordSerializeStackNeed m
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = recPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      SessionRecordSerializeBounded prev curr ∧
      optSessCost ssPhys curr + vecVecU8ClonePhysCost prev +
        outVecPhysCost (encodeRecordStructure prev curr).length ≤ physAvail ∧
      optSessCost ssSlots curr + vecVecU8CloneSlotsCost prev +
        outVecSlotsCost (encodeRecordStructure prev curr).length ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (sessEnc prev curr) ∗
    SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
    m.Heap (physAvail - (optSessCost ssPhys curr + vecVecU8ClonePhysCost prev +
        outVecPhysCost (encodeRecordStructure prev curr).length))
      (slotsAvail - (optSessCost ssSlots curr + vecVecU8CloneSlotsCost prev +
        outVecSlotsCost (encodeRecordStructure prev curr).length))

set_option maxHeartbeats 350000 in
theorem session_record_serialize_exact_gen_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ssPhys ssSlots : ProtoSessionData → Nat)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolProstPrimitives onExit pl ctx m)
    (hssClone : ∀ (sretPtr srcPtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr sessionStructureCloneAtom.id) ctx
        (sessionStructureCloneCostSpec m.Heap m.Block m.Block ssPhys ssSlots
          sretPtr srcPtr dqRec sd pa sa m.mallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr sessionRecordSerializeAtom.id) ctx
      (sessionRecordSerializeCostSpec m ssPhys ssSlots sretPtr recPtr dqRec prev curr
        physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded sessionRecordSerializeAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [sessionRecordSerializeCostSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x8 = sretPtr ∧ rb0.x0 = recPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      SessionRecordSerializeBounded prev curr ∧
      optSessCost ssPhys curr + vecVecU8ClonePhysCost prev +
        outVecPhysCost (encodeRecordStructure prev curr).length ≤ physAvail ∧
      optSessCost ssSlots curr + vecVecU8CloneSlotsCost prev +
        outVecSlotsCost (encodeRecordStructure prev curr).length ≤ slotsAvail⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (sessionRecordSerializeStackNeed m) ∗
       ptsToUninit sretPtr 48 ∗
       SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
       m.Heap physAvail slotsAvail))
    (by sep_perm)
    (Reaches.pure_left fun ⟨hx8, hx0, hsret48, hbnd, hpa, hsa⟩ => ?_)
  let stSub := 656 + Nat.max m.mallocStackNeed m.freeStackNeed
  have hm_le : m.mallocStackNeed ≤ Nat.max m.mallocStackNeed m.freeStackNeed :=
    Nat.le_max_left _ _
  have hf_le : m.freeStackNeed ≤ Nat.max m.mallocStackNeed m.freeStackNeed :=
    Nat.le_max_right _ _
  rw [show sessionRecordSerializeStackNeed m = 800 + stSub by
    dsimp only [sessionRecordSerializeStackNeed, stSub]; omega]
  sym_stack_alloc 800
  let spF := rb0.sp - 800#64
  have hsp_al : spF.toNat % 16 = 0 := by
    dsimp only [spF]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]
    change (rb0.sp.toNat - 800) % 16 = 0
    omega
  have hsp_bnd : spF.toNat + 704 ≤ 2 ^ 64 := by
    have hlt := rb0.sp.isLt
    dsimp only [spF]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]
    change (rb0.sp.toNat - 800) + 704 ≤ 2 ^ 64
    omega
  have hrb0 : rb0 = { rb0 with x0 := recPtr, x8 := sretPtr } := by
    cases rb0; dsimp only at *; rw [hx0, hx8]
  conv => arg 3; rw [hrb0]
  sym_steps to 0x20
  sym_bind_regs rbA
  let spGpr := rb0.sp - 96#64
  let SavedStack : SepProp :=
    ptsTo spGpr .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
    ptsTo (spGpr + 16#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
    ptsTo (spGpr + 32#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
    ptsTo (spGpr + 48#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
    ptsTo (spGpr + 64#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
    ptsTo (spGpr + 80#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)
  have hx29_spF : rbA.x29 = spF + 0x2c0#64 := by dsimp only [rbA, spF]; bv_omega
  have hsp_spF : rbA.sp = spF := by dsimp only [rbA, spF]; bv_omega
  -- Stage 1 (`+0x020..+0x084`): clone `curr` & `prev`
  refine Reaches.mono_pre
    (by dsimp only [SavedStack, spGpr, spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame) <|
    sr_clone_prologue_gen m ssPhys ssSlots physAvail slotsAvail stSub hpl hcode halloc hrt hm
      spF sretPtr recPtr dqRec prev curr hssClone hbnd (by omega) (by omega) hsp_bnd hsp_al
      (by dsimp only [stSub]; omega)
      rb0 rbA (ptsToUninit sretPtr 48 ∗ SavedStack) _
      hsp_spF hx29_spF rfl rfl (simdCsEq_upd (simdCsEq_refl rb0) rfl)
      fun rb1 x23v hsp1 h291 h191 h231 h241 hx23_opt hsimd1 => ?_
  let pa1 := physAvail - optSessCost ssPhys curr - vecVecU8ClonePhysCost prev
  let sa1 := slotsAvail - optSessCost ssSlots curr - vecVecU8CloneSlotsCost prev
  -- Open `RustVecVecU8Own m.Block spF .full prev`
  sep_rw [rustVecVecU8Own_to_open m.Block spF prev]
  refine Reaches.mono_pre
    (P' := (∃ₛ pCap : Nat, ∃ₛ pBuf : BitVec 64, VecVecU8Open m.Block spF pBuf pCap prev) ∗ _)
    (by sep_frame; exact Entails.rfl) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun pCap => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun pBuf => ?_
  -- Stage 2 (`+0x084..+0x128`): `RecordStructure::encoded_len`
  refine Reaches.mono_pre (by sep_frame) <|
    sr_total_len_stage m.Block stSub hpl hcode hsess spF sretPtr pBuf x23v pCap
      prev curr hbnd hsp_al (by dsimp only [stSub]; omega)
      rb0 rb1
      (ptsToUninit (spF + 0x170#64) 336 ∗
       SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
       m.Heap pa1 sa1 ∗ ptsToUninit sretPtr 48 ∗ SavedStack) _
      hsp1 h291 h191 h231 h241 hx23_opt hsimd1
      fun rb2 hsp2 h292 h192 h202 h222 h232 h242 h252 hsimd2 => ?_
  -- Stage 3 (`+0x128..+0x2b4`): allocate output `Vec<u8>` & encode `curr` + `prev`
  refine Reaches.mono_pre (by sep_frame) <|
    sr_alloc_and_encode_stage m pa1 sa1 stSub hpl hcode hcodecs hsess hrt hm hext
      spF sretPtr pBuf x23v pCap prev curr hbnd
      (by dsimp only [pa1]; omega) (by dsimp only [sa1]; omega)
      hsp_bnd hsp_al (by dsimp only [stSub]; omega)
      rb0 rb2
      (SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
       ptsToUninit sretPtr 48 ∗ SavedStack) _
      hsp2 h292 h192 h202 h222 h232 h242 h252 hx23_opt hsimd2
      fun rb3 hsp3 h293 h193 h233 h243 hsimd3 => ?_
  let pa2 := pa1 - outVecPhysCost (encodeRecordStructure prev curr).length
  let sa2 := sa1 - outVecSlotsCost (encodeRecordStructure prev curr).length
  have hpa2 : pa2 = physAvail - (optSessCost ssPhys curr + vecVecU8ClonePhysCost prev +
      outVecPhysCost (encodeRecordStructure prev curr).length) := by
    dsimp only [pa2, pa1]; omega
  have hsa2 : sa2 = slotsAvail - (optSessCost ssSlots curr + vecVecU8CloneSlotsCost prev +
      outVecSlotsCost (encodeRecordStructure prev curr).length) := by
    dsimp only [sa2, sa1]; omega
  -- Stage 4 (`+0x2b4..+0x32c`): write `Ok(vec)` to `sretPtr` & drop cloned `curr` + `prev`
  refine Reaches.mono_pre (by sep_frame) <|
    sr_sret_and_drop_stage m pa2 sa2 stSub hpl hcode halloc hrt hm
      spF sretPtr pBuf x23v pCap prev curr hsret48 hsp_bnd hsp_al
      (by dsimp only [stSub]; omega)
      rb0 rb3 (SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗ SavedStack) _
      hsp3 h293 h193 h233 h243 hx23_opt hsimd3
      fun rbEnd hspE h29E hsimdE => ?_
  -- Epilogue (`+0x32c..+0x348`)
  obtain ⟨_, _, _, _, _, _, _, _⟩ := simdCsEq_v8_15 hsimdE
  have hrbE : rbEnd = { rbEnd with sp := spF, x29 := spF + 0x2c0#64 } := by
    cases rbEnd; dsimp only at *; rw [hspE, h29E]
  rw [hrbE, hpa2, hsa2]
  dsimp only [SavedStack, spGpr, spF, stSub]
  sym_steps; sym_stack_free; sym_ret

theorem session_record_serialize_exact_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr sessionRecordSerializeAtom.id) ctx
      (sessionRecordSerializeExactSpec m sretPtr recPtr dqRec prev curr physAvail slotsAvail) := by
  have heqP : optSessCost SessionClone0.sessionStructureClonePhysCost curr = optSessionClonePhysCost curr := by
    cases curr <;> rfl
  have heqS : optSessCost SessionClone0.sessionStructureCloneSlotsCost curr = optSessionCloneSlotsCost curr := by
    cases curr <;> rfl
  have h := session_record_serialize_exact_gen_atom_ok m
    SessionClone0.sessionStructureClonePhysCost SessionClone0.sessionStructureCloneSlotsCost
    sretPtr recPtr dqRec prev curr physAvail slotsAvail hpl halloc hcodecs hsess hrt hm hext
    (fun sret src sd pa sa => session_structure_clone_atom_ok m m.Block sret src dqRec sd pa sa hpl hsess hrt hm)
  have hspec : sessionRecordSerializeCostSpec m
      SessionClone0.sessionStructureClonePhysCost SessionClone0.sessionStructureCloneSlotsCost
      sretPtr recPtr dqRec prev curr physAvail slotsAvail =
      sessionRecordSerializeExactSpec m sretPtr recPtr dqRec prev curr physAvail slotsAvail := by
    dsimp only [sessionRecordSerializeCostSpec, sessionRecordSerializeExactSpec,
      sessionRecordSerializePhysCost, sessionRecordSerializeSlotsCost]
    rw [heqP, heqS]
  exact hspec ▸ h

theorem session_record_serialize_exact_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.symAddr sessionRecordSerializeSym) ctx
      (sessionRecordSerializeExactSpec m sretPtr recPtr dqRec prev curr physAvail slotsAvail) := by
  rw [sessionRecordSerializeSym, hpl.sym_34]
  exact session_record_serialize_exact_atom_ok m sretPtr recPtr dqRec prev curr
    physAvail slotsAvail hpl halloc hcodecs hsess hrt hm hext

/-! ## 3. Budget-Parameterized `(physNeed, slotsNeed, stackNeed)` Contract (`[EXTDEPS-CONTRACT-SYNC-2+3]`) -/

/-- Budget-parameterized `AbiSpec` for `SessionRecord::serialize` with existential `(pa, sa)` post
heap (`physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa`). -/
@[expose] def sessionRecordSerializeBudgetSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (enc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8)))
    (physNeed slotsNeed stackNeed : Nat)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = recPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (enc prev curr) ∗
      SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
      m.Heap pa sa

theorem sessionRecordSerializeBudgetSpec_frameX16 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (enc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8)))
    (pn sn stn : Nat) (sretPtr recPtr : BitVec 64) (dq : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (pa sa : Nat) :
    (sessionRecordSerializeBudgetSpec m enc pn sn stn sretPtr recPtr dq prev curr pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem sessionRecordSerializeBudgetSpec_frameX30 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (enc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8)))
    (pn sn stn : Nat) (sretPtr recPtr : BitVec 64) (dq : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (pa sa : Nat) :
    (sessionRecordSerializeBudgetSpec m enc pn sn stn sretPtr recPtr dq prev curr pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem sessionRecordSerializeStackNeed_le_max {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (base : Nat) (hbase : 1456 ≤ base) :
    sessionRecordSerializeStackNeed m ≤
      base + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) := by
  have h1 : m.mallocStackNeed ≤ Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed) :=
    Nat.le_max_left _ _
  have h2 : m.freeStackNeed ≤ Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed) :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have h3 : Nat.max m.mallocStackNeed m.freeStackNeed ≤
      Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
    Nat.le_trans (Nat.max_le.mpr ⟨h1, h2⟩) (Nat.le_max_right _ _)
  dsimp only [sessionRecordSerializeStackNeed]; omega

theorem session_record_serialize_budget_of_cost_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} {ssPhys ssSlots : ProtoSessionData → Nat}
    {physNeed slotsNeed stackNeed : Nat}
    {sretPtr recPtr : BitVec 64} {dqRec : Dfrac}
    {prev : List (List (BitVec 8))} {curr : Option ProtoSessionData}
    {physAvail slotsAvail : Nat} {entry : BitVec 64}
    (hbnd : SessionRecordSerializeBounded prev curr)
    (hphys : optSessCost ssPhys curr + vecVecU8ClonePhysCost prev +
      outVecPhysCost (encodeRecordStructure prev curr).length ≤ physNeed)
    (hslots : optSessCost ssSlots curr + vecVecU8CloneSlotsCost prev +
      outVecSlotsCost (encodeRecordStructure prev curr).length ≤ slotsNeed)
    (hstack : sessionRecordSerializeStackNeed m ≤ stackNeed)
    (hexact : AbiCallOk onExit entry ctx
      (sessionRecordSerializeCostSpec m ssPhys ssSlots sretPtr recPtr dqRec prev curr physAvail slotsAvail)) :
    AbiCallOk onExit entry ctx
      (sessionRecordSerializeBudgetSpec m sessEnc physNeed slotsNeed stackNeed
        sretPtr recPtr dqRec prev curr physAvail slotsAvail) := by
  refine AbiCallOk.conseq hstack (fun rb => ?_) (fun _ _ => ?_) hexact
  · dsimp only [sessionRecordSerializeBudgetSpec, sessionRecordSerializeCostSpec]
    refine pure_sepConj_elim_left fun ⟨hx8, hx0, hs48, hpN, hsN⟩ => ?_
    exact pure_sepConj_intro_left ⟨hx8, hx0, hs48, hbnd, by omega, by omega⟩ Entails.rfl
  · dsimp only [sessionRecordSerializeBudgetSpec, sessionRecordSerializeCostSpec]
    refine Entails.trans ?_ (sepExists_intro (fun pa => ∃ₛ sa, _)
      (physAvail - (optSessCost ssPhys curr + vecVecU8ClonePhysCost prev +
        outVecPhysCost (encodeRecordStructure prev curr).length)))
    refine Entails.trans ?_ (sepExists_intro _
      (slotsAvail - (optSessCost ssSlots curr + vecVecU8CloneSlotsCost prev +
        outVecSlotsCost (encodeRecordStructure prev curr).length)))
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

theorem session_record_serialize_budget_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (physNeed slotsNeed stackNeed : Nat)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat)
    (hbnd : SessionRecordSerializeBounded prev curr)
    (hphys : sessionRecordSerializePhysCost prev curr ≤ physNeed)
    (hslots : sessionRecordSerializeSlotsCost prev curr ≤ slotsNeed)
    (hstack : sessionRecordSerializeStackNeed m ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr sessionRecordSerializeAtom.id) ctx
      (sessionRecordSerializeBudgetSpec m sessEnc physNeed slotsNeed stackNeed
        sretPtr recPtr dqRec prev curr physAvail slotsAvail) := by
  have heqP : optSessCost SessionClone0.sessionStructureClonePhysCost curr = optSessionClonePhysCost curr := by
    cases curr <;> rfl
  have heqS : optSessCost SessionClone0.sessionStructureCloneSlotsCost curr = optSessionCloneSlotsCost curr := by
    cases curr <;> rfl
  exact session_record_serialize_budget_of_cost_ok hbnd
    (by dsimp only [sessionRecordSerializePhysCost] at hphys; rwa [heqP])
    (by dsimp only [sessionRecordSerializeSlotsCost] at hslots; rwa [heqS]) hstack
    (session_record_serialize_exact_gen_atom_ok m
      SessionClone0.sessionStructureClonePhysCost SessionClone0.sessionStructureCloneSlotsCost
      sretPtr recPtr dqRec prev curr physAvail slotsAvail hpl halloc hcodecs hsess hrt hm hext
      (fun sret src sd pa sa => session_structure_clone_atom_ok m m.Block sret src dqRec sd pa sa hpl hsess hrt hm))

theorem session_record_serialize_budget_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (physNeed slotsNeed stackNeed : Nat)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat)
    (hbnd : SessionRecordSerializeBounded prev curr)
    (hphys : sessionRecordSerializePhysCost prev curr ≤ physNeed)
    (hslots : sessionRecordSerializeSlotsCost prev curr ≤ slotsNeed)
    (hstack : sessionRecordSerializeStackNeed m ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.symAddr sessionRecordSerializeSym) ctx
      (sessionRecordSerializeBudgetSpec m sessEnc physNeed slotsNeed stackNeed
        sretPtr recPtr dqRec prev curr physAvail slotsAvail) := by
  rw [sessionRecordSerializeSym, hpl.sym_34]
  exact session_record_serialize_budget_atom_ok m physNeed slotsNeed stackNeed
    sretPtr recPtr dqRec prev curr physAvail slotsAvail
    hbnd hphys hslots hstack hpl halloc hcodecs hsess hrt hm hext

/-! ## 4. Concrete `IO_CALL_PHYS` / `IO_CALL_SLOTS` Instantiation (`rfl`-Identical to `Cli.StoresSpecs`) -/

/-- `IO_CALL_PHYS = 22,000,000` (`rfl`-identical to `Cli.IoDefs.IO_CALL_PHYS`). -/
@[expose] def IO_CALL_PHYS : Nat := 22000000

/-- `IO_CALL_SLOTS = 360` (`rfl`-identical to `Cli.IoDefs.IO_CALL_SLOTS`). -/
@[expose] def IO_CALL_SLOTS : Nat := 360

/-- `SessionRecord::serialize(sretPtr @ x8 : 48 B, recPtr @ x0)` (`rfl`-identical to
`Cli.StoresSpecs.sessionRecordSerializeSpec`). -/
@[expose] def sessionRecordSerializeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (enc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8)))
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 4096 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = recPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      IO_CALL_PHYS ≤ physAvail ∧ IO_CALL_SLOTS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗ SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (enc prev curr) ∗
    SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
    m.Heap (physAvail - IO_CALL_PHYS) (slotsAvail - IO_CALL_SLOTS)

theorem sessionRecordSerializeSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (enc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8)))
    (sretPtr recPtr : BitVec 64) (dq : Dfrac) (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (pa sa : Nat) :
    (sessionRecordSerializeSpec m enc sretPtr recPtr dq prev curr pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem sessionRecordSerializeSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (enc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8)))
    (sretPtr recPtr : BitVec 64) (dq : Dfrac) (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (pa sa : Nat) :
    (sessionRecordSerializeSpec m enc sretPtr recPtr dq prev curr pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem session_record_serialize_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat)
    (hbnd : SessionRecordSerializeBounded prev curr)
    (hphys : sessionRecordSerializePhysCost prev curr ≤ IO_CALL_PHYS)
    (hslots : sessionRecordSerializeSlotsCost prev curr ≤ IO_CALL_SLOTS)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.symAddr sessionRecordSerializeSym) ctx
      (sessionRecordSerializeSpec m sessEnc sretPtr recPtr dqRec prev curr physAvail slotsAvail) := by
  have hst := sessionRecordSerializeStackNeed_le_max m 4096 (by decide)
  refine AbiCallOk.conseq
    (spec := sessionRecordSerializeExactSpec m sretPtr recPtr dqRec prev curr physAvail slotsAvail)
    hst (fun rb => ?_) (fun _ _ => ?_)
    (session_record_serialize_exact_sym_ok m sretPtr recPtr dqRec prev curr
      physAvail slotsAvail hpl halloc hcodecs hsess hrt hm hext)
  · dsimp only [sessionRecordSerializeSpec, sessionRecordSerializeExactSpec]
    refine pure_sepConj_elim_left fun ⟨hx8, hx0, hs48, hpN, hsN⟩ => ?_
    exact pure_sepConj_intro_left ⟨hx8, hx0, hs48, hbnd, by omega, by omega⟩ Entails.rfl
  · dsimp only [sessionRecordSerializeSpec, sessionRecordSerializeExactSpec]
    exact sepConj_mono_right _ (sepConj_mono_right _ (m.Heap_mono (by omega) (by omega)))

end LibsignalBinary.Proofs.Protocol.SessionEncode
