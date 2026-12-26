/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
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
import LibsignalBinary.Proofs.Protocol.SessionEncode5VDec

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
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk
  ptsToUninit sepExists_intro sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCoreCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolSessionSerializeCtx ProtocolSessionSerializeCoreCtx protocolSessionSerializeCtx_to_core
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own ProtoSessionData SessionRecordRawOwn ResultNeg2AnyErrOwn
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProtocolProstPrimitives)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  vecVecU8ClonePhysCost vecVecU8CloneSlotsCost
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
open LibsignalBinary.Proofs.Protocol.SessionEncode5b (optSessCost)
open LibsignalBinary.Proofs.Protocol.SessionEncode5VDec (session_record_serialize_exact_gen_vdec_ok)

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

/-- Parametric exact-cost `AbiSpec` for `SessionRecord::serialize` parameterized on the
`SessionStructure::clone` cost model `(ssPhys, ssSlots)`. -/
@[expose] def sessionRecordSerializeCostSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ssPhys ssSlots : ProtoSessionData → Nat)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat) (chainStack : Nat := 208) : AbiSpec where
  stackNeed := sessionRecordSerializeStackNeed m chainStack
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

theorem session_record_serialize_exact_gen_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {chainStack : Nat}
    (m : MallocngIface onExit pl) (ssPhys ssSlots : ProtoSessionData → Nat)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hser : ctx ⊢ ProtocolSessionSerializeCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolProstPrimitives onExit pl ctx m)
    (hssClone : ∀ (sretPtr srcPtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr sessionStructureCloneAtom.id) ctx
        (sessionStructureCloneCostSpec m.Heap m.Block m.Block ssPhys ssSlots
          sretPtr srcPtr dqRec sd pa sa m.mallocStackNeed chainStack))
    (hcs_ge : 208 ≤ chainStack := by decide) :
    AbiCallOk onExit (pl.atomAddr sessionRecordSerializeAtom.id) ctx
      (sessionRecordSerializeCostSpec m ssPhys ssSlots sretPtr recPtr dqRec prev curr
        physAvail slotsAvail chainStack) :=
  session_record_serialize_exact_gen_vdec_ok m ssPhys ssSlots sretPtr recPtr dqRec prev curr
    physAvail slotsAvail hpl halloc hcodecs hsess hser hrt hm hext hssClone hcs_ge

theorem session_record_serialize_exact_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hser : ctx ⊢ ProtocolSessionSerializeCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr sessionRecordSerializeAtom.id) ctx
      (sessionRecordSerializeExactSpec m sretPtr recPtr dqRec prev curr physAvail slotsAvail) := by
  have heqP : optSessCost SessionClone0.sessionStructureClonePhysCost curr = optSessionClonePhysCost curr := by
    cases curr <;> rfl
  have heqS : optSessCost SessionClone0.sessionStructureCloneSlotsCost curr = optSessionCloneSlotsCost curr := by
    cases curr <;> rfl
  have h := session_record_serialize_exact_gen_atom_ok (chainStack := 208) m
    SessionClone0.sessionStructureClonePhysCost SessionClone0.sessionStructureCloneSlotsCost
    sretPtr recPtr dqRec prev curr physAvail slotsAvail hpl halloc hcodecs hsess
    (Entails.trans hser protocolSessionSerializeCtx_to_core) hrt hm hext
    (fun sret src sd pa sa => session_structure_clone_atom_ok m m.Block sret src dqRec sd pa sa hpl hser hrt hm)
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
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hser : ctx ⊢ ProtocolSessionSerializeCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.symAddr sessionRecordSerializeSym) ctx
      (sessionRecordSerializeExactSpec m sretPtr recPtr dqRec prev curr physAvail slotsAvail) := by
  rw [sessionRecordSerializeSym, hpl.sym_34]
  exact session_record_serialize_exact_atom_ok m sretPtr recPtr dqRec prev curr
    physAvail slotsAvail hpl halloc hcodecs hsess hser hrt hm hext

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

theorem sessionRecordSerializeStackNeed_le_max {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (base : Nat) {chainStack : Nat} (hbase : 1248 + chainStack ≤ base) :
    sessionRecordSerializeStackNeed m chainStack ≤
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
    {physAvail slotsAvail : Nat} {entry : BitVec 64} {chainStack : Nat}
    (hbnd : SessionRecordSerializeBounded prev curr)
    (hphys : optSessCost ssPhys curr + vecVecU8ClonePhysCost prev +
      outVecPhysCost (encodeRecordStructure prev curr).length ≤ physNeed)
    (hslots : optSessCost ssSlots curr + vecVecU8CloneSlotsCost prev +
      outVecSlotsCost (encodeRecordStructure prev curr).length ≤ slotsNeed)
    (hstack : sessionRecordSerializeStackNeed m chainStack ≤ stackNeed)
    (hexact : AbiCallOk onExit entry ctx
      (sessionRecordSerializeCostSpec m ssPhys ssSlots sretPtr recPtr dqRec prev curr physAvail slotsAvail chainStack)) :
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
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hser : ctx ⊢ ProtocolSessionSerializeCtx pl)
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
      sretPtr recPtr dqRec prev curr physAvail slotsAvail hpl halloc hcodecs hsess
      (Entails.trans hser protocolSessionSerializeCtx_to_core) hrt hm hext
      (fun sret src sd pa sa => session_structure_clone_atom_ok m m.Block sret src dqRec sd pa sa hpl hser hrt hm))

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
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hser : ctx ⊢ ProtocolSessionSerializeCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.symAddr sessionRecordSerializeSym) ctx
      (sessionRecordSerializeBudgetSpec m sessEnc physNeed slotsNeed stackNeed
        sretPtr recPtr dqRec prev curr physAvail slotsAvail) := by
  rw [sessionRecordSerializeSym, hpl.sym_34]
  exact session_record_serialize_budget_atom_ok m physNeed slotsNeed stackNeed
    sretPtr recPtr dqRec prev curr physAvail slotsAvail
    hbnd hphys hslots hstack hpl halloc hcodecs hsess hser hrt hm hext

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

#derive_abi_frames sessionRecordSerializeSpec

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
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hser : ctx ⊢ ProtocolSessionSerializeCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.symAddr sessionRecordSerializeSym) ctx
      (sessionRecordSerializeSpec m sessEnc sretPtr recPtr dqRec prev curr physAvail slotsAvail) := by
  have hst := sessionRecordSerializeStackNeed_le_max m 4096 (chainStack := 208) (by decide)
  refine AbiCallOk.conseq
    (spec := sessionRecordSerializeExactSpec m sretPtr recPtr dqRec prev curr physAvail slotsAvail)
    hst (fun rb => ?_) (fun _ _ => ?_)
    (session_record_serialize_exact_sym_ok m sretPtr recPtr dqRec prev curr
      physAvail slotsAvail hpl halloc hcodecs hsess hser hrt hm hext)
  · dsimp only [sessionRecordSerializeSpec, sessionRecordSerializeExactSpec]
    refine pure_sepConj_elim_left fun ⟨hx8, hx0, hs48, hpN, hsN⟩ => ?_
    exact pure_sepConj_intro_left ⟨hx8, hx0, hs48, hbnd, by omega, by omega⟩ Entails.rfl
  · dsimp only [sessionRecordSerializeSpec, sessionRecordSerializeExactSpec]
    exact sepConj_mono_right _ (sepConj_mono_right _ (m.Heap_mono (by omega) (by omega)))

end LibsignalBinary.Proofs.Protocol.SessionEncode
