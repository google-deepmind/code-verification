/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge4a -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import ProofLib.VDec.V2
import ProofLib.IPM
import LibsignalBinary.Proofs.Protocol.SessionMerge1
import LibsignalBinary.Proofs.Protocol.SessionMerge4VDecBase
import LibsignalBinary.Proofs.Protocol.SessionMerge4VDecArms
import LibsignalBinary.Proofs.Protocol.SessionMerge4VDecPkb
import LibsignalBinary.Proofs.Protocol.SessionMerge4VDecPpk
import GeneratedLean.VDec.SessionStructMergeFieldDecomp

/-!
# `SessionMerge` Top-Level Entry & Exports (`P031` `Chain::merge` & `P029` `SessionStructure::merge_field`)

Completes `<SessionStructure as Message>::merge_field::<&mut &[u8]>` (`P029`, `703i`, entry
`B0..B1` and `15`-entry `.rodata` jump table) over `GeneratedLean.VDec.SessionStructMergeFieldDecomp`
using ProofLib V2 (`VDec.V2` + `IPM` + `ABI.V2`), and publicly exports `chainMergeSpec`,
`chain_merge_atom_ok`, `sessionStructureMergeFieldSpec`, and `session_structure_merge_field_ok`
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 ptsToUninit ptsTo_append
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_intro sepExists_mono sepExists_sepConj_left
  sepConj_elim_left sepConj_elim_right)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (CallSpec CallSig RegLoc AbiVal AtomVeneersLoaded atomVeneersLoaded_of_noVeneers
  abiCallOk_of_fnSpecAt_conseq)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalProtoCodec (WireType)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolCodecsCtx
  ProtocolSessionCoreCtx protocolSessionCtx_to_core ProtocolCarvedCtx ProtocolMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (
  ProtocolCodecsCoreNoTryFromCtx protocolCodecsCtx_to_coreNoTryFrom)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoChainData ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP
  skipUnknownAt mergeSessionStructureField
  ssMergeFieldPhys ssMergeFieldSlots)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (ssMaxVecLen ProstDecodeErrLeOwn)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  ProtocolMergeExtDeps chainMergeAtom chainMergeSubStack chainMergeSpec)
open LibsignalBinary.Proofs.Protocol.SessionMerge3 (chain_merge_atom_ok)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  ProtoMergeEnv ofMallocng_ssFieldP_eq ofMallocng_ssFieldS_eq)
open LibsignalBinary.Proofs.Protocol.SessionMerge4a (
  sessionStructureMergeFieldAtom sessionStructureMergeFieldJtAtom
  sessionStructureMergeFieldSpec sessionStructureMergeFieldSpec_frameX16
  sessionStructureMergeFieldSpec_frameX30
  uSessionStructureMergeFieldSpec uSessionStructureMergeFieldSpec_frameX16
  uSessionStructureMergeFieldSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.SessionMerge4VDecBase (
  g1 g5 ssCfg ssCfg_symAddr_12 SSCtx ssTailPost ssPost ss_b23_tail_skip)
open LibsignalBinary.Proofs.Protocol.SessionMerge4VDecArms (
  ss_arm_tag1_b2 ss_arm_tag2_b26 ss_arm_tag3_b24 ss_arm_tag4_b21
  ss_arm_tag5_b6 ss_arm_tag6_b11 ss_arm_tag7_b28
  ss_arm_tag10_b45 ss_arm_tag11_b43 ss_arm_tag13_b4 ss_arm_tag15_b8)
open LibsignalBinary.Proofs.Protocol.SessionMerge4VDecPkb (ss_arm_tag14_b15)
open LibsignalBinary.Proofs.Protocol.SessionMerge4VDecPpk (ss_arm_tag9_b37)
open VDec.Lift (FrameLayout)
open GeneratedLean.VDec.SessionStructMergeFieldDecomp (
  sessionStructMergeFieldMachCFG sessionStructMergeFieldHints sessionStructMergeFieldIR
  sessionStructMergeField_decompiled)
open LibsignalBinary.Generated.Protocol (
  libsignal_protocol_rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message11merge_fieldQRShEBaAtomId)

abbrev sessionStructureMergeFieldJtAtomId :=
  libsignal_protocol_rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message11merge_fieldQRShEBaAtomId

export LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  ProtocolMergeExtDeps chainMergeAtom chainMergeSubStack chainMergeSpec)
export LibsignalBinary.Proofs.Protocol.SessionMerge3 (
  chain_merge_atom_ok chain_merge_plus128_ok chain_merge_unified_ok)
export LibsignalBinary.Proofs.Protocol.SessionMerge4a (
  sessionStructureMergeFieldAtom sessionStructureMergeFieldSpec
  sessionStructureMergeFieldSpec_frameX16 sessionStructureMergeFieldSpec_frameX30)

attribute [local irreducible] chainMergeSubStack ProtoMergeEnv.chainSubStack ProtoMergeEnv.ssSubStack

/-! ## 1. VDec V2 Certificate, Switch & Tag Helpers -/

private theorem p029_noGot : sessionStructMergeFieldMachCFG.gotTargets = [] := by decide +kernel
private theorem p029_entry0 : sessionStructMergeFieldMachCFG.entryOff = 0 := by decide +kernel
private theorem p029_allocas : sessionStructMergeFieldIR.allocas = [152] := rfl
private theorem p029_entry : sessionStructMergeFieldIR.entry = 0 := rfl
private theorem p029_chkShape :
    VDec.V2.checkFnCallSpecShape sessionStructMergeFieldMachCFG sessionStructMergeFieldHints
      sessionStructMergeFieldIR g5 g1 = true := by decide +kernel

private theorem wpBlock_mono_post {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {fn : VDec.IR.IRFn} {ab : VDec.IR.AllocaId → BitVec 64}
    {p1 p2 t1 t2 : List VDec.IR.Val → SepProp}
    (hp : ∀ rv, p1 rv ⊢ p2 rv) (ht : ∀ rv, t1 rv ⊢ t2 rv)
    (bid : VDec.IR.BlockId) (args : List VDec.IR.Val) :
    VDec.V2.wpBlock onExit cfg fn ab p1 bid args t1 ⊢
      VDec.V2.wpBlock onExit cfg fn ab p2 bid args t2 := by
  let L := VDec.V2.arm64V2Arch.logic
  unfold VDec.V2.wpBlock VDec.V2.wpBlockG
  apply L.sepForallT_intro; intro K
  apply L.sepImp_intro; rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun hcl => ?_
  apply L.sepImp_intro
  have hstep : ∀ b a, L.Entails
      (VDec.V2.wpBlockStepG VDec.V2.arm64V2Arch onExit cfg fn ab p1 t1 K b a)
      (VDec.V2.wpBlockStepG VDec.V2.arm64V2Arch onExit cfg fn ab p2 t2 K b a) := fun b a => by
    unfold VDec.V2.wpBlockStepG
    cases fn.blocks[b]? with
    | none => exact L.entails_rfl
    | some blk => exact VDec.V2.wpOpsG_mono fun _ => VDec.V2.wpTermG_mono (A := VDec.V2.arm64V2Arch) (fun _ _ => L.entails_rfl) hp ht
  have hI :
      L.Entails
        (L.pers (L.sepForallT fun b => L.sepForallT fun a =>
          L.sepImp (VDec.V2.wpBlockStepG VDec.V2.arm64V2Arch onExit cfg fn ab p2 t2 K b a) (K b a)))
        (L.pers (L.sepForallT fun b => L.sepForallT fun a =>
          L.sepImp (VDec.V2.wpBlockStepG VDec.V2.arm64V2Arch onExit cfg fn ab p1 t1 K b a) (K b a))) :=
    L.pers_mono (L.sepForallT_intro fun b => L.sepForallT_intro fun a =>
      L.sepImp_intro (L.entails_trans (L.sepConj_mono_right _ (hstep b a))
        (L.entails_trans (L.sepConj_mono_left _
          (L.entails_trans (L.sepForallT_elim _ b) (L.sepForallT_elim _ a)))
          (L.sepImp_mp _ _))))
  have hpwe : L.Entails (L.sepImp (L.pure (∀ b a, VDec.V2.ClosedWPG (L := L) (K b a)))
      (L.sepImp (L.pers (L.sepForallT fun b => L.sepForallT fun a =>
        L.sepImp (VDec.V2.wpBlockStepG VDec.V2.arm64V2Arch onExit cfg fn ab p1 t1 K b a) (K b a))) (K bid args)))
      (L.sepImp (L.pers (L.sepForallT fun b => L.sepForallT fun a =>
        L.sepImp (VDec.V2.wpBlockStepG VDec.V2.arm64V2Arch onExit cfg fn ab p1 t1 K b a) (K b a))) (K bid args)) := by
    rw [← L.sepConj_emp (L.sepImp _ _)]
    exact L.entails_trans (L.sepConj_mono_right _ (L.pure_intro hcl)) (L.sepImp_mp _ _)
  exact L.entails_trans (L.sepConj_mono_right _ hI)
    (L.entails_trans (L.sepConj_mono_left _
      (L.entails_trans (L.sepForallT_elim _ K) hpwe))
      (L.sepImp_mp _ _))

private theorem wpSwitchG_hit {onJump : VDec.IR.BlockId → List VDec.IR.Val → SepProp}
    {env : List VDec.IR.Val} {v : BitVec 64}
    {cases : List (BitVec 64 × VDec.IR.BlockId × List Nat)}
    {tgt : VDec.IR.BlockId} {args : List Nat} {P : SepProp}
    (hmem : cases.find? (fun c => c.1 == v) = some (v, tgt, args))
    (h : P ⊢ onJump tgt (VDec.IR.envGetList env args)) :
    P ⊢ VDec.V2.wpSwitchG (L := VDec.V2.arm64V2Arch.logic) onJump env v cases := by
  induction cases with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases hd with ⟨k, t, a⟩
    refine VDec.V2.wpSwitchG_cons (L := VDec.V2.arm64V2Arch.logic) ?_ ?_
    · intro hvk; subst hvk; simp at hmem; rcases hmem with ⟨rfl, rfl⟩; exact h
    · intro hne
      have hbf : (k == v) = false := beq_false_of_ne (Ne.symm hne)
      simp only [List.find?, hbf] at hmem
      exact ih hmem

private theorem tag_sub1_toNat {tag : Nat} (ht1 : 1 ≤ tag) (ht29 : tag < 2 ^ 29) :
    (BitVec.ofNat 32 tag - 1#32).toNat = tag - 1 := by
  have h32 : tag < 2 ^ 32 := by omega
  rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h32]

private theorem tag_sub1_zext64 {x1 : BitVec 64} {tag : Nat}
    (hx1 : x1.truncate 32 = BitVec.ofNat 32 tag) (ht1 : 1 ≤ tag) (ht29 : tag < 2 ^ 29) :
    BitVec.zeroExtend 64 (x1.truncate 32 - 1#32) = BitVec.ofNat 64 (tag - 1) := by
  rw [hx1]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, tag_sub1_toNat ht1 ht29, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]

private theorem ssMerge_ge16_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx)
    {depth tag : Nat} {sd : ProtoSessionData} {wt : WireType} {bs : List (BitVec 8)}
    (h16 : 16 ≤ tag) :
    mergeSessionStructureField depth sd tag wt bs =
      (skipUnknownAt depth tag wt bs).map (fun r' => (sd, r')) ∧
    E.ssFieldP depth sd tag wt bs = E.errP ∧ E.ssFieldS depth sd tag wt bs = E.errS := by
  match tag, h16 with
  | n + 16, _ => exact ⟨rfl, rfl, rfl⟩

private abbrev ssJtBytes : List (BitVec 8) :=
  [0x00#8, 0x83#8, 0x78#8, 0x60#8, 0x19#8, 0x32#8, 0x8e#8, 0x6e#8,
   0xb7#8, 0xd8#8, 0xcd#8, 0x6e#8, 0x0b#8, 0x4d#8, 0x24#8]

private theorem ro_jt_extract {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hjt : ctx ⊢ RODataAtomLoaded sessionStructureMergeFieldJtAtom pl) :
    ctx ⊢ ptsTo (pl.atomAddr sessionStructureMergeFieldJtAtom.id) .discarded ssJtBytes := by
  have h := AtomSep.roDataAtomLoaded_extract_slice (atom := sessionStructureMergeFieldJtAtom)
    (pl := pl) (off := 0) (len := 15) (by decide)
  have hbytes : sessionStructureMergeFieldJtAtom.bytes.take 15 = ssJtBytes := by decide
  exact Entails.trans hjt (by simpa [hbytes] using h)

private theorem ssJtBytes_focus (p : BitVec 64) (i : Nat) (hi : i < 15) :
    ptsTo p .discarded ssJtBytes ⊢
      ptsTo (p + BitVec.ofNat 64 i) .discarded [ssJtBytes[i]] := by
  have h1 : ssJtBytes = ssJtBytes.take i ++ ([ssJtBytes[i]] ++ ssJtBytes.drop (i + 1)) := by
    conv_lhs => rw [← List.take_append_drop i ssJtBytes]
    rw [List.drop_eq_getElem_cons (by simpa using hi)]; rfl
  have hlen1 : (ssJtBytes.take i).length = i := by simp; omega
  have hp1 := ptsTo_append (addr := p) (dq := .discarded) (bs1 := ssJtBytes.take i)
    (bs2 := [ssJtBytes[i]] ++ ssJtBytes.drop (i + 1)) (by simp; omega)
  have hp2 := ptsTo_append (addr := p + BitVec.ofNat 64 i) (dq := .discarded)
    (bs1 := [ssJtBytes[i]]) (bs2 := ssJtBytes.drop (i + 1)) (by simp; omega)
  rw [hlen1] at hp1
  conv_lhs => rw [h1, hp1, hp2]
  exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)

private theorem cursor_peek_bnd (bp sp dp : BitVec 64) (bs : List (BitVec 8)) :
    ProstBufCursorOwn bp sp dp bs ⊢ ⌜dp.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ProstBufCursorOwn bp sp dp bs := by
  dsimp only [ProstBufCursorOwn]
  exact pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ =>
    pure_sepConj_intro_left h3 (pure_sepConj_intro_left ⟨h1, h2, h3⟩ Entails.rfl)

/-! ## 2. Top-Level `P029` & `P031` Theorems -/

/-- Unified `ProtoMergeEnv`-parameterized `AbiCallOk` for `<SessionStructure as Message>::merge_field` (`P029`). -/
theorem session_structure_merge_field_unified_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (E : ProtoMergeEnv onExit pl ctx)
    (depth tag : Nat) (wt : WireType)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (sd : ProtoSessionData) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr sessionStructureMergeFieldAtom.id) ctx
      (uSessionStructureMergeFieldSpec E depth tag wt selfPtr bufPtrPtr slicePtr dataPtr
        dq sd bs physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hjt : ctx ⊢ RODataAtomLoaded sessionStructureMergeFieldJtAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hcm : ctx ⊢ CodeAtomLoaded chainMergeAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded sessionStructureMergeFieldAtom pl :=
    Entails.trans (AtomSep.affine_elim ctx)
      (atomVeneersLoaded_of_noVeneers (fun off => hpl.no_veneers sessionStructureMergeFieldAtom.id off))
  by_cases hd2 : 2 ≤ depth
  · let callSpec : CallSpec :=
      { sig := { argLocs := g5, retLocs := g1, stackNeed := 512 + E.chainSubStack depth }
        pre := fun args =>
          ⌜CallSpec.a64 args 0 = selfPtr ∧
            (CallSpec.a64 args 1).truncate 32 = BitVec.ofNat 32 tag ∧
            (CallSpec.a64 args 2).truncate 8 = BitVec.ofNat 8 wt.toNat ∧
            CallSpec.a64 args 3 = bufPtrPtr ∧
            (CallSpec.a64 args 4).truncate 32 = BitVec.ofNat 32 depth ∧
            1 ≤ tag ∧ tag < 2 ^ 29 ∧ 2 ≤ depth ∧ depth < 2 ^ 32 ∧
            bs.length ≤ E.lenCap ∧ ssMaxVecLen sd + bs.length ≤ E.lenCap ∧
            E.ssFieldP depth sd tag wt bs ≤ physAvail ∧
            E.ssFieldS depth sd tag wt bs ≤ slotsAvail⌝ ∗
          SessionStructureOwn E.Block selfPtr .full sd ∗
          ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
          ptsTo dataPtr dq bs ∗ E.Heap physAvail slotsAvail
        post := fun _ rets =>
          match mergeSessionStructureField depth sd tag wt bs with
          | some (sd', bs') =>
            ⌜CallSpec.a64 rets 0 = 0#64⌝ ∗ SessionStructureOwn E.Block selfPtr .full sd' ∗
            ProstBufCursorOwn bufPtrPtr slicePtr
              (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
            ptsTo dataPtr dq bs ∗
            E.Heap (physAvail - E.ssFieldP depth sd tag wt bs)
              (slotsAvail - E.ssFieldS depth sd tag wt bs)
          | none =>
            ∃ₛ sdErr : ProtoSessionData, SessionStructureOwn E.Block selfPtr .full sdErr ∗
              ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
              ptsTo dataPtr dq bs ∗ ProstDecodeErrLeOwn E.Block 3 (CallSpec.a64 rets 0) ∗
              E.ErrHeap 2 (physAvail - E.ssFieldP depth sd tag wt bs)
                (slotsAvail - E.ssFieldS depth sd tag wt bs) }
    have hfn : ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.atomAddr sessionStructureMergeFieldAtom.id) callSpec := by
      refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack
        sessionStructureMergeFieldAtom sessionStructMergeFieldMachCFG sessionStructMergeFieldHints
        sessionStructMergeFieldIR callSpec (E.ssSubStack depth) hcode hven
        sessionStructMergeField_decompiled ?_
        (hstack := by dsimp only [callSpec, sessionStructMergeFieldHints]; have h := E.ss_stackNeed_eq depth; omega)
        (hnoGot := p029_noGot) (hentry0 := p029_entry0)
        (hnonnull := FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
        (hchkShape := p029_chkShape)
        (hstrong := by decide +kernel)
      intro allocaBase args hab hmatch
      dsimp only [VDec.V2.ArgsMatchSig, VDec.V2.ArgsMatchLocs, callSpec, g5] at hmatch
      rcases args with _ | ⟨v0, args1⟩; · exact False.elim hmatch
      cases v0 with | i64 a0 => _ | _ => exact False.elim hmatch.1
      rcases args1 with _ | ⟨v1, args2⟩; · exact False.elim hmatch.2
      cases v1 with | i64 a1 => _ | _ => exact False.elim hmatch.2.1
      rcases args2 with _ | ⟨v2, args3⟩; · exact False.elim hmatch.2.2
      cases v2 with | i64 a2 => _ | _ => exact False.elim hmatch.2.2.1
      rcases args3 with _ | ⟨v3, args4⟩; · exact False.elim hmatch.2.2.2
      cases v3 with | i64 a3 => _ | _ => exact False.elim hmatch.2.2.2.1
      rcases args4 with _ | ⟨v4, args5⟩; · exact False.elim hmatch.2.2.2.2
      cases v4 with | i64 a4 => _ | _ => exact False.elim hmatch.2.2.2.2.1
      rcases args5 with _ | ⟨_, _⟩; swap; · exact False.elim hmatch.2.2.2.2.2
      clear hmatch
      rw [p029_allocas] at hab
      rw [p029_allocas, p029_entry]
      dsimp only [VDec.IR.allocasUninit, callSpec, CallSpec.a64, CallSpec.listGetD, AbiVal.as64,
        VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map]
      have hab0 : (allocaBase 0).toNat + 152 ≤ Arm64.USER_VA_LIMIT := (hab 0 152 rfl).2
      let c : SSCtx onExit pl ctx :=
        { E, depth, ab := allocaBase, selfPtr, bufPtrPtr, slicePtr, dataPtr, dq, bs,
          res := mergeSessionStructureField depth sd tag wt bs,
          physOut := physAvail - E.ssFieldP depth sd tag wt bs,
          slotsOut := slotsAvail - E.ssFieldS depth sd tag wt bs,
          hab0, hd2, hpl, halloc, hcm, hrt }
      have htail_ent : ∀ rv, ssTailPost c rv ⊢
          callSpec.post (VDec.V2.abiValsOfVals [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4])
            (VDec.V2.abiValsOfVals rv) := fun _ => Entails.rfl
      have hpost_ent : ∀ rv, ssPost c rv ⊢
          (callSpec.post (VDec.V2.abiValsOfVals [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4])
            (VDec.V2.abiValsOfVals rv) ∗ (ptsToUninit (allocaBase 0) 152 ∗ AtomSep.emp)) := fun rv => by
        dsimp only [ssPost]
        iStart as [ht hu]; iSplitL [ht]; · iApply (htail_ent rv); iExact ht
        iSplitL [hu]; · iExact hu
        iPureIntro
      refine Entails.trans ?_ (wpBlock_mono_post hpost_ent htail_ent 0 _)
      iStart as [#hctx [[%hpre [hsd [hcur [hdata hheap]]]] [habM hemp]]]
      iClear hemp
      obtain ⟨hx0, hx1, hx2, hx3, hx4, ht1, ht29, _, hd32, hbs_cap, hmax, hpa_in, hsa_in⟩ := hpre
      subst a0 a3
      have hbs_cap_p : bs.length ≤ PROTO_LEN_CAP := Nat.le_trans hbs_cap E.lenCap_le
      iDestruct (cursor_peek_bnd bufPtrPtr slicePtr dataPtr bs) with [hcur] as [%hbnd hcur]
      wp_steps; wp_branch hbhi
      · have hge16 : 16 ≤ tag := by
          have hlt : 14#32 < a1.truncate 32 - 1#32 := by clear *- hbhi; simp at hbhi; bv_omega
          rw [hx1, BitVec.lt_def, show (14#32 : BitVec 32).toNat = 14 from rfl, tag_sub1_toNat ht1 ht29] at hlt
          omega
        obtain ⟨hm_eq, hp_eq, hs_eq⟩ := ssMerge_ge16_eq E (depth := depth) (sd := sd) (wt := wt) (bs := bs) hge16
        iApply (ss_b23_tail_skip c tag wt a1 a2 a4 sd physAvail slotsAvail hx1 hx2 hx4 ht29 hd32
          hbs_cap_p hbnd (hp_eq ▸ hpa_in) (hs_eq ▸ hsa_in) hm_eq (by dsimp [c]; rw [hp_eq]) (by dsimp [c]; rw [hs_eq]))
        iFrame!
      · have hle15 : tag ≤ 15 := by
          have hle : a1.truncate 32 - 1#32 ≤ 14#32 := by clear *- hbhi; simp at hbhi; bv_omega
          rw [hx1, BitVec.le_def, show (14#32 : BitVec 32).toNat = 14 from rfl, tag_sub1_toNat ht1 ht29] at hle
          omega
        rw [tag_sub1_zext64 hx1 ht1 ht29]
        iDestruct (ro_jt_extract hjt) with [#hctx] as hjtAll
        iDestruct (ssJtBytes_focus (pl.atomAddr sessionStructureMergeFieldJtAtom.id) (tag - 1) (by omega))
          with [hjtAll] as hjtByte
        wp_step; wp_step
        rw [show sessionStructMergeFieldMachCFG.symSigs[12]? =
            some (.atom sessionStructureMergeFieldJtAtom.id 0, 0, 0) from rfl]
        dsimp only; rw [BitVec.add_zero]
        wp_steps
        iClear hjtByte
        have hstepSw : ∀ {tgt : VDec.IR.BlockId} {swArgs : List Nat}
            {cases : List (BitVec 64 × VDec.IR.BlockId × List Nat)}
            {env : List VDec.IR.Val} {onJump : VDec.IR.BlockId → List VDec.IR.Val → SepProp}
            {onRet onTail : List VDec.IR.Val → SepProp} {P : SepProp}
            (hmem : cases.find? (fun x => x.1 == (VDec.IR.envGet env 0).as64) =
              some ((VDec.IR.envGet env 0).as64, tgt, swArgs))
            (h : VDec.V2.arm64V2Arch.logic.Entails P (onJump tgt (VDec.IR.envGetList env swArgs))),
            VDec.V2.arm64V2Arch.logic.Entails P (VDec.V2.wpTermG VDec.V2.arm64V2Arch onExit c.cfg onJump onRet (.switch 0 cases)
              env sessionStructMergeFieldIR.allocas allocaBase onTail) :=
          fun hmem h => VDec.V2.wpTermG_switch (wpSwitchG_hit hmem h)
        have hc_res : c.res = mergeSessionStructureField depth sd tag wt bs := rfl
        have hc_po : c.physOut ≤ physAvail - E.ssFieldP depth sd tag wt bs := Nat.le_refl _
        have hc_so : c.slotsOut ≤ slotsAvail - E.ssFieldS depth sd tag wt bs := Nat.le_refl _
        match tag with
        | 0 => omega
        | 1 =>
          refine AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic) (hstepSw rfl Entails.rfl) ?_
          dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.getD]
          iApply (ss_arm_tag1_b2 c wt a2 sd physAvail slotsAvail hx2 hbs_cap_p hbnd hc_res hpa_in hsa_in hc_po hc_so); iFrame!
        | 2 =>
          refine AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic) (hstepSw rfl Entails.rfl) ?_
          dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.getD]
          iApply (ss_arm_tag2_b26 c wt a2 sd physAvail slotsAvail hx2 hbs_cap_p hbnd hc_res hpa_in hsa_in hc_po hc_so); iFrame!
        | 3 =>
          refine AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic) (hstepSw rfl Entails.rfl) ?_
          dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.getD]
          iApply (ss_arm_tag3_b24 c wt a2 sd physAvail slotsAvail hx2 hbs_cap_p hbnd hc_res hpa_in hsa_in hc_po hc_so); iFrame!
        | 4 =>
          refine AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic) (hstepSw rfl Entails.rfl) ?_
          dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.getD]
          iApply (ss_arm_tag4_b21 c wt a2 sd physAvail slotsAvail hx2 hbs_cap_p hbnd hc_res hpa_in hsa_in hc_po hc_so); iFrame!
        | 5 =>
          refine AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic) (hstepSw rfl Entails.rfl) ?_
          dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.getD]
          iApply (ss_arm_tag5_b6 c wt a2 sd physAvail slotsAvail hx2 hbs_cap_p hbnd hc_res hpa_in hsa_in hc_po hc_so); iFrame!
        | 6 =>
          refine AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic) (hstepSw rfl Entails.rfl) ?_
          dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.getD]
          iApply (ss_arm_tag6_b11 c wt a2 a4 sd physAvail slotsAvail hmro hx2 hx4 hd32 hbs_cap hmax hc_res hpa_in hsa_in hc_po hc_so); iFrame!
        | 7 =>
          refine AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic) (hstepSw rfl Entails.rfl) ?_
          dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.getD]
          iApply (ss_arm_tag7_b28 c wt a2 a4 sd physAvail slotsAvail hmro hx2 hx4 hd32 hbs_cap hmax hc_res hpa_in hsa_in hc_po hc_so); iFrame!
        | 8 =>
          refine AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic) (hstepSw rfl Entails.rfl) ?_
          dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.getD]
          iApply (ss_b23_tail_skip c 8 wt a1 a2 a4 sd physAvail slotsAvail hx1 hx2 hx4 ht29 hd32 hbs_cap_p hbnd hpa_in hsa_in hc_res hc_po hc_so); iFrame!
        | 9 =>
          refine AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic) (hstepSw rfl Entails.rfl) ?_
          dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.getD]
          iApply (ss_arm_tag9_b37 c sd wt a2 a4 physAvail slotsAvail hmro hx2 hx4 hd32 hbs_cap_p hbnd hc_res hpa_in hsa_in hc_po hc_so); iFrame!
        | 10 =>
          refine AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic) (hstepSw rfl Entails.rfl) ?_
          dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.getD]
          iApply (ss_arm_tag10_b45 c wt a2 sd physAvail slotsAvail hx2 hbs_cap_p hbnd hc_res hpa_in hsa_in hc_po hc_so); iFrame!
        | 11 =>
          refine AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic) (hstepSw rfl Entails.rfl) ?_
          dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.getD]
          iApply (ss_arm_tag11_b43 c wt a2 sd physAvail slotsAvail hx2 hbs_cap_p hbnd hc_res hpa_in hsa_in hc_po hc_so); iFrame!
        | 12 =>
          refine AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic) (hstepSw rfl Entails.rfl) ?_
          dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.getD]
          iApply (ss_b23_tail_skip c 12 wt a1 a2 a4 sd physAvail slotsAvail hx1 hx2 hx4 ht29 hd32 hbs_cap_p hbnd hpa_in hsa_in hc_res hc_po hc_so); iFrame!
        | 13 =>
          refine AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic) (hstepSw rfl Entails.rfl) ?_
          dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.getD]
          iApply (ss_arm_tag13_b4 c wt a2 sd physAvail slotsAvail hx2 hbs_cap_p hbnd hc_res hpa_in hsa_in hc_po hc_so); iFrame!
        | 14 =>
          refine AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic) (hstepSw rfl Entails.rfl) ?_
          dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.getD]
          iApply (ss_arm_tag14_b15 c sd wt a2 a4 physAvail slotsAvail hx2 hx4 hd32 hbs_cap_p hbnd hc_res hpa_in hsa_in hc_po hc_so); iFrame!
        | 15 =>
          refine AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic) (hstepSw rfl Entails.rfl) ?_
          dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.getD]
          iApply (ss_arm_tag15_b8 c wt a2 sd physAvail slotsAvail hx2 hbs_cap_p hbnd hc_res hpa_in hsa_in hc_po hc_so); iFrame!
        | _ + 16 => omega
    refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) ?_ ?_ hfn
    · intro rb; dsimp only [callSpec, uSessionStructureMergeFieldSpec, CallSig.readArgs, g5,
        RegLoc.read, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]; exact Entails.rfl
    · intro _ rb' _hcs; dsimp only [callSpec, uSessionStructureMergeFieldSpec, CallSig.readRets, g1,
        RegLoc.read, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]; exact Entails.rfl
  · apply AbiCallOk.of_exact_stack; intro rb _
    dsimp only [uSessionStructureMergeFieldSpec]
    sym_open_inv as ⟨_, _, _, _, _, _, _, hd2', _⟩
    exact absurd hd2' hd2

/-- Top-level `AbiCallOk` for `<SessionStructure as Message>::merge_field::<&mut &[u8]>` (`P029`, `703i`). -/
theorem session_structure_merge_field_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (depth tag : Nat) (wt : WireType)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (sd : ProtoSessionData) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr sessionStructureMergeFieldAtom.id) ctx
      (sessionStructureMergeFieldSpec m depth tag wt selfPtr bufPtrPtr slicePtr dataPtr
        dq sd bs physAvail slotsAvail) := by
  let E := ProtoMergeEnv.ofMallocng m hext hpl halloc hrt hm
  have hP := ofMallocng_ssFieldP_eq m hext hpl halloc hrt hm depth sd tag wt bs
  have hS := ofMallocng_ssFieldS_eq m hext hpl halloc hrt hm depth sd tag wt bs
  have hStk := E.chainSubStack_eq_of_stacks m depth rfl rfl rfl
  refine AbiCallOk.conseq
    (spec := uSessionStructureMergeFieldSpec E depth tag wt selfPtr bufPtrPtr slicePtr dataPtr
      dq sd bs physAvail slotsAvail)
    (by dsimp only [uSessionStructureMergeFieldSpec, sessionStructureMergeFieldSpec]; omega)
    (fun rb => ?_) (fun _ rb' => ?_)
    (session_structure_merge_field_unified_ok E depth tag wt selfPtr bufPtrPtr slicePtr dataPtr
      dq sd bs physAvail slotsAvail hpl halloc hcodecs hsess hmro hrt)
  · dsimp only [sessionStructureMergeFieldSpec, uSessionStructureMergeFieldSpec, E]
    rw [hP, hS]; exact Entails.rfl
  · dsimp only [uSessionStructureMergeFieldSpec, sessionStructureMergeFieldSpec, E]
    rw [hP, hS]
    cases mergeSessionStructureField depth sd tag wt bs with
    | some p =>
      rcases p with ⟨sd', bs'⟩; dsimp only [ProtoMergeEnv.ofMallocng]
      iStart as [%hr0 [hsd [hcur [hdata hheap]]]]
      iExists (physAvail - ssMergeFieldPhys depth sd tag wt bs),
        (slotsAvail - ssMergeFieldSlots depth sd tag wt bs)
      iSplitL []; · iPureIntro; exact ⟨hr0, Nat.le_refl _, Nat.le_refl _⟩
      iFrame!
    | none =>
      dsimp only [ProtoMergeEnv.ofMallocng]
      iStart as ⟨%sdErr, hsd, hbp, hsl, hdata, herr, ⟨%pa, %sa, %hp, hheap⟩⟩
      iExists sdErr, pa, sa; iSplitL []; · iPureIntro; exact hp
      iFrame!

/-- Convenience `ProtocolCarvedCtx` wrapper for `P029` `session_structure_merge_field_ok`. -/
theorem session_structure_merge_field_carved_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (depth tag : Nat) (wt : WireType)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (sd : ProtoSessionData) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcarved : ctx ⊢ ProtocolCarvedCtx pl)
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr sessionStructureMergeFieldAtom.id) ctx
      (sessionStructureMergeFieldSpec m depth tag wt selfPtr bufPtrPtr slicePtr dataPtr
        dq sd bs physAvail slotsAvail) :=
  session_structure_merge_field_ok m depth tag wt selfPtr bufPtrPtr slicePtr dataPtr
    dq sd bs physAvail slotsAvail hpl
    (Entails.trans hcarved ProtocolCarvedCtx.toAllocDrop)
    (Entails.trans (Entails.trans hcarved ProtocolCarvedCtx.toCodecs) protocolCodecsCtx_to_coreNoTryFrom)
    (Entails.trans (Entails.trans hcarved ProtocolCarvedCtx.toSession) protocolSessionCtx_to_core)
    hmro hrt hm hext

/-- Convenience `ProtocolCarvedCtx` wrapper for `P031` `chain_merge_atom_ok`. -/
theorem chain_merge_carved_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (wt : WireType) (depth : Nat) (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcarved : ctx ⊢ ProtocolCarvedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr chainMergeAtom.id) ctx
      (chainMergeSpec m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail) :=
  chain_merge_atom_ok m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail
    hpl
    (Entails.trans (Entails.trans hcarved ProtocolCarvedCtx.toCodecs)
      (by unfold ProtocolCodecsCtx; sep_cancel))
    (Entails.trans hcarved ProtocolCarvedCtx.toAllocDrop)
    hrt hm hext

end LibsignalBinary.Proofs.Protocol.SessionMerge
