/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Shared Frame & Error Epilogues (`StatesFromPbCommon`)

Shared resource budgets (`statesFromPbPhysNeed`, `statesFromPbSlotsNeed`, `statesFromPbStackNeed`),
`0x980`-byte stack frame invariants (`CsStatesFrame`, `StatesCalleeSavedSlots`), error epilogues
(`exec_epilogue_2870`, `exec_err_286c`, `exec_err_285c`), and nested `Vec<Vec<u8>>` drop-loop
primitives for `States::from_pb` in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbCommon

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_emp emp_sepConj sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro ptsTo_append ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error ProtoAuthenticator PolynomialEncoder PolynomialDecoder V1State States
  spqrPolyApi spqrAuthApi pbToProtoPolyEncoder pbToProtoPolyDecoder
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  spqrErrorTag SpqrErrorBytesMatch SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (StatesResultOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbAtom SpqrStatesFromPbDeps
  inlineAuthPhysCost inlineAuthSlotsCost
  DropVecSlot spqrByteVecOwn_to_dropVecSlot add_ofNat_bound
  leBytes64_length ptsTo_leBytes64_pair
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (
  pure_sepConj_eq_exists reaches_bupd_in reaches_rw_in reaches_merge_uninit_in
  jump_join forget_u64
)

/-! ## 1. `States::from_pb` Resource Budgets (`PhysNeed`, `SlotsNeed`, `StackNeed`) -/

@[expose] def optInlineAuthPhys : Option ProtoAuthenticator → Nat
  | none => 0
  | some a => inlineAuthPhysCost a

@[expose] def optInlineAuthSlots : Option ProtoAuthenticator → Nat
  | none => 0
  | some a => inlineAuthSlotsCost a

@[expose] def optCallAuthPhys {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) : Option ProtoAuthenticator → Nat
  | none => 0
  | some a => deps.authPhysNeed a

@[expose] def optCallAuthSlots {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) : Option ProtoAuthenticator → Nat
  | none => 0
  | some a => deps.authSlotsNeed a

@[expose] def optEncPhys {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) : Option PolynomialEncoder → Nat
  | none => 0
  | some epb => deps.encPhysNeed (pbToProtoPolyEncoder epb)

@[expose] def optEncSlots {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) : Option PolynomialEncoder → Nat
  | none => 0
  | some epb => deps.encSlotsNeed (pbToProtoPolyEncoder epb)

@[expose] def optDecPhys {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) : Option PolynomialDecoder → Nat
  | none => 0
  | some dpb => deps.decPhysNeed (pbToProtoPolyDecoder dpb)

@[expose] def optDecSlots {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) : Option PolynomialDecoder → Nat
  | none => 0
  | some dpb => deps.decSlotsNeed (pbToProtoPolyDecoder dpb)

/-- Total heap physical-byte budget required by `States::from_pb` on `pb`. -/
@[expose] def statesFromPbPhysNeed {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (pb : V1State) : Nat :=
  match pb.innerState with
  | none => 0
  | some (.keysUnsampled v) =>
    match v.uc with | none => 0 | some u => optInlineAuthPhys u.auth
  | some (.keysSampled v) =>
    (match v.uc with | none => 0 | some u => optInlineAuthPhys u.auth) +
      optEncPhys deps v.sendingHdr
  | some (.headerSent v) =>
    (match v.uc with | none => 0 | some u => optInlineAuthPhys u.auth) +
      optEncPhys deps v.sendingEk + optDecPhys deps v.receivingCt1
  | some (.ct1Received v) =>
    (match v.uc with | none => 0 | some u => optCallAuthPhys deps u.auth) +
      optEncPhys deps v.sendingEk
  | some (.ekSentCt1Received v) =>
    (match v.uc with | none => 0 | some u => optCallAuthPhys deps u.auth) +
      optDecPhys deps v.receivingCt2
  | some (.noHeaderReceived v) =>
    (match v.uc with | none => 0 | some u => optInlineAuthPhys u.auth) +
      optDecPhys deps v.receivingHdr
  | some (.headerReceived v) =>
    (match v.uc with | none => 0 | some u => optInlineAuthPhys u.auth) +
      optDecPhys deps v.receivingEk
  | some (.ct1Sampled v) =>
    (match v.uc with | none => 0 | some u => optCallAuthPhys deps u.auth) +
      optEncPhys deps v.sendingCt1 + optDecPhys deps v.receivingEk
  | some (.ekReceivedCt1Sampled v) =>
    (match v.uc with | none => 0 | some u => optInlineAuthPhys u.auth) +
      optEncPhys deps v.sendingCt1
  | some (.ct1Acknowledged v) =>
    (match v.uc with | none => 0 | some u => optCallAuthPhys deps u.auth) +
      optDecPhys deps v.receivingEk
  | some (.ct2Sampled v) =>
    (match v.uc with | none => 0 | some u => optInlineAuthPhys u.auth) +
      optEncPhys deps v.sendingCt2

/-- Total `mmap` slot budget required by `States::from_pb` on `pb`. -/
@[expose] def statesFromPbSlotsNeed {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (pb : V1State) : Nat :=
  match pb.innerState with
  | none => 0
  | some (.keysUnsampled v) =>
    match v.uc with | none => 0 | some u => optInlineAuthSlots u.auth
  | some (.keysSampled v) =>
    (match v.uc with | none => 0 | some u => optInlineAuthSlots u.auth) +
      optEncSlots deps v.sendingHdr
  | some (.headerSent v) =>
    (match v.uc with | none => 0 | some u => optInlineAuthSlots u.auth) +
      optEncSlots deps v.sendingEk + optDecSlots deps v.receivingCt1
  | some (.ct1Received v) =>
    (match v.uc with | none => 0 | some u => optCallAuthSlots deps u.auth) +
      optEncSlots deps v.sendingEk
  | some (.ekSentCt1Received v) =>
    (match v.uc with | none => 0 | some u => optCallAuthSlots deps u.auth) +
      optDecSlots deps v.receivingCt2
  | some (.noHeaderReceived v) =>
    (match v.uc with | none => 0 | some u => optInlineAuthSlots u.auth) +
      optDecSlots deps v.receivingHdr
  | some (.headerReceived v) =>
    (match v.uc with | none => 0 | some u => optInlineAuthSlots u.auth) +
      optDecSlots deps v.receivingEk
  | some (.ct1Sampled v) =>
    (match v.uc with | none => 0 | some u => optCallAuthSlots deps u.auth) +
      optEncSlots deps v.sendingCt1 + optDecSlots deps v.receivingEk
  | some (.ekReceivedCt1Sampled v) =>
    (match v.uc with | none => 0 | some u => optInlineAuthSlots u.auth) +
      optEncSlots deps v.sendingCt1
  | some (.ct1Acknowledged v) =>
    (match v.uc with | none => 0 | some u => optCallAuthSlots deps u.auth) +
      optDecSlots deps v.receivingEk
  | some (.ct2Sampled v) =>
    (match v.uc with | none => 0 | some u => optInlineAuthSlots u.auth) +
      optEncSlots deps v.sendingCt2

/-- Callee stack headroom required below `sp0 = rb0.sp - 0x980#64` inside `States::from_pb`. -/
@[expose] def statesSubStackNeed {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) : Nat :=
  max
    (max
      (max (max deps.allocSN deps.deallocSN) (max deps.encStackNeed deps.decStackNeed))
      (max
        (0xb0 + max (max deps.authStackNeed deps.deallocSN) deps.dropPbCt1EkSN)
        (0x90 + max deps.authStackNeed deps.deallocSN)))
    (max
      (max deps.dropPoly16SN (max deps.dropPolyEncSN deps.dropProtoEncSN))
      (max deps.dropCt1SentSN (max deps.dropEkSentSN deps.dropPbCt1EkSN)))

@[expose] def statesFromPbStackNeed {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) : Nat :=
  0x980 + statesSubStackNeed deps

/-! ## 2. `States::from_pb` Stack Frame (`0x980` B) & Shared Error Epilogues -/

/-- Inside `States::from_pb`, `x19..x30, d8` are saved on the stack and restored at `0x2870..0x288c`,
so only `d9..d15` must be preserved across the body. -/
@[expose] def CsStatesFrame (rb0 rb : MachineRegs) : Prop :=
  rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
  rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧
  rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
  rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧
  rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
  rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧
  rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

theorem csStatesFrame_refl (rb0 : MachineRegs) : CsStatesFrame rb0 rb0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem csStatesFrame_step {rb0 rb : MachineRegs} (h : CsStatesFrame rb0 rb) (rb' : MachineRegs)
    (hd9 : rb'.simd.v9.truncate 64 = rb.simd.v9.truncate 64 := by rfl)
    (hd10 : rb'.simd.v10.truncate 64 = rb.simd.v10.truncate 64 := by rfl)
    (hd11 : rb'.simd.v11.truncate 64 = rb.simd.v11.truncate 64 := by rfl)
    (hd12 : rb'.simd.v12.truncate 64 = rb.simd.v12.truncate 64 := by rfl)
    (hd13 : rb'.simd.v13.truncate 64 = rb.simd.v13.truncate 64 := by rfl)
    (hd14 : rb'.simd.v14.truncate 64 = rb.simd.v14.truncate 64 := by rfl)
    (hd15 : rb'.simd.v15.truncate 64 = rb.simd.v15.truncate 64 := by rfl) :
    CsStatesFrame rb0 rb' :=
  ⟨hd9.trans h.1, hd10.trans h.2.1, hd11.trans h.2.2.1, hd12.trans h.2.2.2.1,
   hd13.trans h.2.2.2.2.1, hd14.trans h.2.2.2.2.2.1, hd15.trans h.2.2.2.2.2.2⟩

theorem csStatesFrame_call {rb0 rb rb_pre rb_ret : MachineRegs}
    (h : CsStatesFrame rb0 rb) (hcs : CalleeSavedPreserved rb_pre rb_ret)
    (hp9 : rb_pre.simd.v9.truncate 64 = rb.simd.v9.truncate 64 := by rfl)
    (hp10 : rb_pre.simd.v10.truncate 64 = rb.simd.v10.truncate 64 := by rfl)
    (hp11 : rb_pre.simd.v11.truncate 64 = rb.simd.v11.truncate 64 := by rfl)
    (hp12 : rb_pre.simd.v12.truncate 64 = rb.simd.v12.truncate 64 := by rfl)
    (hp13 : rb_pre.simd.v13.truncate 64 = rb.simd.v13.truncate 64 := by rfl)
    (hp14 : rb_pre.simd.v14.truncate 64 = rb.simd.v14.truncate 64 := by rfl)
    (hp15 : rb_pre.simd.v15.truncate 64 = rb.simd.v15.truncate 64 := by rfl) :
    CsStatesFrame rb0 rb_ret :=
  csStatesFrame_step (csStatesFrame_step h rb_pre hp9 hp10 hp11 hp12 hp13 hp14 hp15) rb_ret
    hcs.d9_eq hcs.d10_eq hcs.d11_eq hcs.d12_eq hcs.d13_eq hcs.d14_eq hcs.d15_eq

theorem csStatesFrame_after_call {rb0 rb rb_pre rb_ret rb_post : MachineRegs}
    (h : CsStatesFrame rb0 rb) (hcs : CalleeSavedPreserved rb_pre rb_ret)
    (hp9 : rb_pre.simd.v9.truncate 64 = rb.simd.v9.truncate 64 := by rfl)
    (hp10 : rb_pre.simd.v10.truncate 64 = rb.simd.v10.truncate 64 := by rfl)
    (hp11 : rb_pre.simd.v11.truncate 64 = rb.simd.v11.truncate 64 := by rfl)
    (hp12 : rb_pre.simd.v12.truncate 64 = rb.simd.v12.truncate 64 := by rfl)
    (hp13 : rb_pre.simd.v13.truncate 64 = rb.simd.v13.truncate 64 := by rfl)
    (hp14 : rb_pre.simd.v14.truncate 64 = rb.simd.v14.truncate 64 := by rfl)
    (hp15 : rb_pre.simd.v15.truncate 64 = rb.simd.v15.truncate 64 := by rfl)
    (hq9 : rb_post.simd.v9 = rb_ret.simd.v9 := by rfl)
    (hq10 : rb_post.simd.v10 = rb_ret.simd.v10 := by rfl)
    (hq11 : rb_post.simd.v11 = rb_ret.simd.v11 := by rfl)
    (hq12 : rb_post.simd.v12 = rb_ret.simd.v12 := by rfl)
    (hq13 : rb_post.simd.v13 = rb_ret.simd.v13 := by rfl)
    (hq14 : rb_post.simd.v14 = rb_ret.simd.v14 := by rfl)
    (hq15 : rb_post.simd.v15 = rb_ret.simd.v15 := by rfl) :
    CsStatesFrame rb0 rb_post :=
  csStatesFrame_step (csStatesFrame_call h hcs hp9 hp10 hp11 hp12 hp13 hp14 hp15) rb_post
    (congrArg (BitVec.truncate 64) hq9) (congrArg (BitVec.truncate 64) hq10)
    (congrArg (BitVec.truncate 64) hq11) (congrArg (BitVec.truncate 64) hq12)
    (congrArg (BitVec.truncate 64) hq13) (congrArg (BitVec.truncate 64) hq14)
    (congrArg (BitVec.truncate 64) hq15)

/-- Saved callee-saved slots at `sp0 + 0x910..0x980` (`sp0 = rb0.sp - 0x980#64`), excluding the
`8`-byte spill slot `[x29, #-0x8]` at `sp0 + 0x918..0x920`. -/
@[expose] def StatesCalleeSavedSlots (rb0 : MachineRegs) (sp0 : BitVec 64) : SepProp :=
  ptsToU64 (sp0 + 0x910#64) .full (rb0.simd.v8.truncate 64) ∗
  ptsTo (sp0 + 0x920#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (sp0 + 0x930#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo (sp0 + 0x940#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (sp0 + 0x950#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (sp0 + 0x960#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (sp0 + 0x970#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

/-- Exact-stack return postcondition for `States::from_pb`. -/
@[expose] def StatesPostGoal (F : ShaCompress) {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs) (pbPtr sretPtr : BitVec 64) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN : Nat) : BitVec 64 → SepProp :=
  fun pc' =>
    ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
      ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
      StackBelow rb0.sp (0x980 + subSN) ∗
      (∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        StatesResultOwn (F := F) m.Block sretPtr .full
          (States.from_pb spqrPolyApi (spqrAuthApi F) pb) ∗
        ptsToUninit pbPtr 0xe0 ∗
        m.Heap physAfter slotsAfter)

/-- Opaque-payload return epilogue `0x2870..0x2890` (`add sp, #0x910`, `ldp x20..x30`,
`ldr d8, [sp], #0x70`, `ret`), keeping `R_out` abstract so `sym_steps` / `sym_stack_free` never
unfold `StatesResultOwn` or `States.from_pb`. -/
theorem exec_epilogue_2870_raw {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (subSN : Nat) (R_out : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hcs : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2870#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x980#64) subSN ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        R_out)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb0.sp (0x980 + subSN) ∗ R_out) := by
  have hsp70_al : ((rb0.sp - 0x980#64) + 0x910#64).toNat % 16 = 0 := by
    have heq : (rb0.sp - 0x980#64) + 0x910#64 = rb0.sp - 0x70#64 := by bv_omega
    have h70 : (0x70#64 : BitVec 64) ≤ rb0.sp := by
      rw [BitVec.le_def]; change 0x70 ≤ rb0.sp.toNat; omega
    rw [heq, BitVec.toNat_sub_of_le h70]
    change (rb0.sp.toNat - 0x70) % 16 = 0; omega
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64 } := by cases rb; subst hsp; rfl
  conv in regsOwn _ => rw [hrb]
  dsimp only [StatesCalleeSavedSlots]
  rcases hcs with ⟨hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  sym_steps to 0x2890
  sym_stack_free
  rw [Nat.add_comm subSN 0x980]
  sym_ret

/-- Shared return epilogue `0x2870..0x2890` producing `StatesPostGoal`. -/
theorem exec_epilogue_2870 {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hcs : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2870#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x980#64) subSN ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        StatesResultOwn (F := F) m.Block sretPtr .full
          (States.from_pb spqrPolyApi (spqrAuthApi F) pb) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  refine Reaches.mono_post ?_
    (exec_epilogue_2870_raw rb0 rb subSN
      (StatesResultOwn (F := F) m.Block sretPtr .full
        (States.from_pb spqrPolyApi (spqrAuthApi F) pb) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      hcode hsp0 hsp980 hcs hsp)
  intro pc'
  dsimp only [StatesPostGoal]
  refine sepConj_mono_right _ (sepExists_elim fun rb' => ?_)
  refine Entails.trans ?_ (sepExists_intro _ rb')
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  exact pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl

/-- Pointer-independent witness that `3` 64-bit words `[w0, w1, w2]` form a valid `24`-byte
`SpqrErrorOwn` payload for `err` (carrying the discarded `&'static str` slice when
`err = .invalidParams msg`). -/
@[expose] def SpqrErrWitness (w0 w1 w2 : BitVec 64) (err : Error) : SepProp :=
  let bs := leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)
  ⌜SpqrErrorBytesMatch bs err⌝ ∗
  match err with
  | .invalidParams msg =>
    ∃ₛ sPtr : BitVec 64,
      let msgBytes := msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat
      ⌜bs.extract 8 16 = leBytes64 sPtr ∧
        bs.extract 16 24 = leBytes64 (BitVec.ofNat 64 msgBytes.length) ∧
        sPtr.toNat + msgBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo sPtr .discarded msgBytes
  | _ => emp

theorem spqrErrWitness_of_tag_stateDecode (w0 w1 w2 : BitVec 64) (h0 : w0.truncate 8 = 0#8) :
    emp ⊢ SpqrErrWitness w0 w1 w2 .stateDecode := by
  dsimp only [SpqrErrWitness]
  have hhead : (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2))[0]? = some 0#8 := by
    rw [← h0]; rfl
  have hbm : SpqrErrorBytesMatch (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)) .stateDecode :=
    ⟨by simp, hhead, trivial⟩
  exact pure_sepConj_intro_left hbm Entails.rfl

theorem spqrErrWitness_stateDecode (w1 w2 : BitVec 64) :
    emp ⊢ SpqrErrWitness 0#64 w1 w2 .stateDecode :=
  spqrErrWitness_of_tag_stateDecode 0#64 w1 w2 rfl

theorem spqrErrWitness_of_tag_msgDecode (w0 w1 w2 : BitVec 64) (h0 : w0.truncate 8 = 2#8) :
    emp ⊢ SpqrErrWitness w0 w1 w2 .msgDecode := by
  dsimp only [SpqrErrWitness]
  have hhead : (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2))[0]? = some 2#8 := by
    rw [← h0]; rfl
  have hbm : SpqrErrorBytesMatch (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)) .msgDecode :=
    ⟨by simp, hhead, trivial⟩
  exact pure_sepConj_intro_left hbm Entails.rfl

theorem spqrErrWitness_msgDecode (w1 w2 : BitVec 64) :
    emp ⊢ SpqrErrWitness 2#64 w1 w2 .msgDecode :=
  spqrErrWitness_of_tag_msgDecode 2#64 w1 w2 rfl

private theorem leBytes64_word64_exact8 {s : List (BitVec 8)} (h : s.length = 8) :
    leBytes64 (word64OfBytesLE s 0) = s := by
  rw [Carbon.Pure.leBytes64_word64OfBytesLE (by omega)]
  simp [List.take_of_length_le (Nat.le_of_eq h)]

/-- Unpack any `SpqrErrorOwn srcPtr .full err` (`24` B) into `3` `ptsToU64` words plus
`SpqrErrWitness w0 w1 w2 err`. -/
theorem unpack_spqrErr_3u64 (srcPtr : BitVec 64) (err : Error) :
    SpqrErrorOwn srcPtr .full err ⊢
      ∃ₛ w0 w1 w2 : BitVec 64,
        ptsToU64 srcPtr .full w0 ∗
        ptsToU64 (srcPtr + 8#64) .full w1 ∗
        ptsToU64 (srcPtr + 16#64) .full w2 ∗
        SpqrErrWitness w0 w1 w2 err := by
  unfold SpqrErrorOwn
  refine sepExists_elim fun bs => pure_sepConj_elim_left fun ⟨_, hbm⟩ => ?_
  have hbs24 : bs.length = 24 := hbm.1
  have hs0 : (bs.take 8).length = 8 := by simp [List.length_take, hbs24]
  have hs1 : ((bs.drop 8).take 8).length = 8 := by simp [List.length_take, List.length_drop, hbs24]
  have hs2 : (bs.drop 16).length = 8 := by simp [List.length_drop, hbs24]
  let w0 := word64OfBytesLE (bs.take 8) 0
  let w1 := word64OfBytesLE ((bs.drop 8).take 8) 0
  let w2 := word64OfBytesLE (bs.drop 16) 0
  have hw0 : leBytes64 w0 = bs.take 8 := leBytes64_word64_exact8 hs0
  have hw1 : leBytes64 w1 = (bs.drop 8).take 8 := leBytes64_word64_exact8 hs1
  have hw2 : leBytes64 w2 = bs.drop 16 := leBytes64_word64_exact8 hs2
  have hbs_eq : bs = leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2) := by
    rw [hw0, hw1, hw2]
    have h16 : bs.drop 16 = (bs.drop 8).drop 8 := by simp [List.drop_drop]
    rw [h16, List.take_append_drop, List.take_append_drop]
  have hm0 : ptsTo srcPtr .full (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)) =
      (ptsToU64 srcPtr .full w0 ∗
        ptsToU64 (srcPtr + 8#64) .full w1 ∗
        ptsToU64 (srcPtr + 16#64) .full w2) := by
    rw [ptsTo_append (by simp), leBytes64_length, ptsTo_leBytes64_pair,
      show (srcPtr + 8#64) + 8#64 = srcPtr + 16#64 by rw [BitVec.add_assoc]; rfl]
    rfl
  rw [hbs_eq] at hbm ⊢
  rw [hm0]
  refine Entails.trans ?_ (sepExists_intro _ w0)
  refine Entails.trans ?_ (sepExists_intro _ w1)
  refine Entails.trans ?_ (sepExists_intro _ w2)
  dsimp only [SpqrErrWitness]
  simp only [sepConj_assoc]
  exact sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hbm Entails.rfl)))

/-- Unpack `SpqrErrorOwn srcPtr .full err` directly inside a `Reaches` precondition. -/
theorem open_spqrErr_3u64_in {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {ctx : SepProp} {rb : MachineRegs} {P R : SepProp}
    {post : BitVec 64 → SepProp}
    (srcPtr : BitVec 64) (err : Error)
    (hperm : P ⊢ SpqrErrorOwn srcPtr .full err ∗ R)
    (hk : ∀ w0 w1 w2 : BitVec 64,
      Reaches onExit pc
        (ctx ∗ regsOwn rb ∗
          (ptsToU64 srcPtr .full w0 ∗
            ptsToU64 (srcPtr + 8#64) .full w1 ∗
            ptsToU64 (srcPtr + 16#64) .full w2 ∗
            SpqrErrWitness w0 w1 w2 err) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  refine Reaches.mono_pre
    (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb)
      (Entails.trans hperm (sepConj_mono_left R (unpack_spqrErr_3u64 srcPtr err))))) ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun w0 => ?_
  refine Reaches.exists_left fun w1 => ?_
  refine Reaches.exists_left fun w2 => ?_
  exact hk w0 w1 w2

/-- Repack `3` 64-bit words `[w0, w1, w2]` at `errPtr` (`24` B) + `SpqrErrWitness w0 w1 w2 err`
into `SpqrErrorOwn errPtr .full err`. -/
theorem pack_spqrErr_3u64 (errPtr w0 w1 w2 : BitVec 64) (err : Error)
    (hbnd : errPtr.toNat + 0x18 ≤ 2 ^ 64) :
    (ptsToU64 errPtr .full w0 ∗ ptsToU64 (errPtr + 8#64) .full w1 ∗
      ptsToU64 (errPtr + 16#64) .full w2 ∗ SpqrErrWitness w0 w1 w2 err) ⊢
      SpqrErrorOwn errPtr .full err := by
  dsimp only [SpqrErrWitness]
  have hm1 : (ptsToU64 (errPtr + 8#64) .full w1 ∗ ptsToU64 (errPtr + 16#64) .full w2) =
      ptsTo (errPtr + 8#64) .full (leBytes64 w1 ++ leBytes64 w2) := by
    rw [ptsTo_leBytes64_pair, show (errPtr + 8#64) + 8#64 = errPtr + 16#64 by rw [BitVec.add_assoc]; rfl]
  have hm0 : ptsTo errPtr .full (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)) =
      (ptsToU64 errPtr .full w0 ∗ ptsTo (errPtr + 8#64) .full (leBytes64 w1 ++ leBytes64 w2)) := by
    rw [ptsTo_append (by simp), leBytes64_length]; rfl
  refine Entails.trans (show _ ⊢
      (⌜SpqrErrorBytesMatch (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)) err⌝ ∗
        ptsToU64 errPtr .full w0 ∗
        (ptsToU64 (errPtr + 8#64) .full w1 ∗ ptsToU64 (errPtr + 16#64) .full w2) ∗ _) by
        sep_frame; exact Entails.rfl) ?_
  refine pure_sepConj_elim_left fun hbm => ?_
  rw [hm1, ← sepConj_assoc, ← hm0]
  unfold SpqrErrorOwn
  refine Entails.trans ?_ (sepExists_intro _ (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)))
  exact pure_sepConj_intro_left ⟨hbnd, hbm⟩ Entails.rfl

/-- Shared error exit `0x286c..0x2890` (`str x8, [x19]` with `x8 = -1`, then `exec_epilogue_2870`). -/
theorem exec_err_286c {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64) (pb : V1State) (err : Error)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hcs : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx8 : rb.x8 = vecNoneNicheWord)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x286c#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x980#64) subSN ∗
        ptsToUninit sretPtr 8 ∗
        SpqrErrorOwn (sretPtr + 8#64) .full err ∗
        ptsToUninit (sretPtr + 0x20#64) 0x380 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  refine Reaches.mono_pre (show _ ⊢ ptsToUninit (sretPtr + 0x20#64) 0x380 ∗ _ by sep_frame; exact Entails.rfl) ?_
  refine Reaches.materialize_uninit (sretPtr + 0x20#64) 0x380 fun tail htail => ?_
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr, x8 := vecNoneNicheWord } := by
    cases rb; subst hsp hx19 hx8; rfl
  conv in regsOwn _ => rw [hrb]
  refine Reaches.mono_pre (show _ ⊢ ctx ∗ regsOwn _ ∗ ptsToUninit sretPtr 8 ∗ _ by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x2870
  refine reaches_rw_in
    (show (ptsToU64 sretPtr .full vecNoneNicheWord ∗ SpqrErrorOwn (sretPtr + 8#64) .full err ∗
        ptsTo (sretPtr + 0x20#64) .full tail) ⊢
      StatesResultOwn (F := F) m.Block sretPtr .full
        (States.from_pb spqrPolyApi (spqrAuthApi F) pb) by
      rw [herr]; dsimp only [StatesResultOwn]
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left ⟨hsret, htail⟩ Entails.rfl)
    (by sep_frame; exact Entails.rfl) ?_
  refine jump_join
    (exec_epilogue_2870 m rb0 _ pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN pa sa
      hcode hsp0 hsp980 ?_ rfl hpa hsa)
    (by sep_perm)
  exact csStatesFrame_step hcs _

/-- Shared error exit `0x285c..0x2890` (`ldr x8, [sp, #0xf8]`, `str x25, [x19, #0x8]`,
`stp x8, x28, [x19, #0x10]`, `mov x8, #-1`, `str x8, [x19]`, epilogue). -/
theorem exec_err_285c {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (pbPtr sretPtr wf8 : BitVec 64) (pb : V1State) (err : Error)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hcs : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x285c#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x980#64) subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0xf8 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0xf8#64) .full wf8 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x100#64) 0x810 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        SpqrErrWitness rb.x25 wf8 rb.x28 err ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  have hsp_al : (rb0.sp - 0x980#64).toNat % 16 = 0 := by
    have h980_bv : (0x980#64 : BitVec 64) ≤ rb0.sp := by
      rw [BitVec.le_def]; exact hsp980
    rw [BitVec.toNat_sub_of_le h980_bv]
    change (rb0.sp.toNat - 0x980) % 16 = 0; omega
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr } := by
    cases rb; subst hsp hx19; rfl
  conv in regsOwn _ => rw [hrb]
  rw [ptsToUninit_add (addr := sretPtr) (m := 0x20) (n := 0x380) (by decide)]
  sym_steps to 0x286c
  have herr_pack := pack_spqrErr_3u64 (sretPtr + 8#64) rb.x25 wf8 rb.x28 err
    (add_ofNat_bound hsret (by decide))
  simp only [ptsTo_leBytes64_pair, BitVec.add_assoc] at herr_pack ⊢
  refine reaches_rw_in herr_pack (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xf8#64) wf8)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xf8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x100 0x810 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine jump_join
    (exec_err_286c m rb0 _ pbPtr sretPtr pb err physAvail slotsAvail physNeed slotsNeed subSN pa sa
      hcode hsp0 hsp980 hsret herr ?_ rfl rfl rfl hpa hsa)
    (by sep_perm)
  exact csStatesFrame_step hcs _

/-! ## 3. Nested `Vec<Vec<u8>>` (`SpqrByteVecSliceOwn`) Drop-Loop Arithmetic & Unpackers -/

/-- `add x8, xCap, xCap, lsl #1; lsl x1, x8, #3` computes `BitVec.ofNat 64 (cap * 24)` when
`cap * 24 < 2 ^ 63`. -/
theorem mul24_shift_eq {cap : Nat} (hcap24 : cap * 24 < 2 ^ 63) :
    ((BitVec.ofNat 64 cap + (BitVec.ofNat 64 cap <<< 1)) <<< 3) = BitVec.ofNat 64 (cap * 24) := by
  have _ := hcap24
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- Unpack `SpqrNestedByteVecOwn` in a `Reaches` precondition. -/
theorem open_nestedByteVec_in {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {ctx : SepProp} {rb : MachineRegs} {P R : SepProp}
    {post : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (vecs : List (List (BitVec 8)))
    (hperm : P ⊢ SpqrNestedByteVecOwn m.Block hdrPtr .full vecs ∗ R)
    (hk : ∀ (cap : Nat) (bufPtr : BitVec 64),
      hdrPtr.toNat + 24 ≤ 2 ^ 64 → vecs.length ≤ cap → cap * 24 < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat % 8 = 0 → bufPtr.toNat + cap * 24 ≤ 2 ^ 64 →
      Reaches onExit pc
        (ctx ∗ regsOwn rb ∗
          (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
            ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 vecs.length) ∗
            (if cap = 0 then emp
             else SpqrByteVecSliceOwn m.Block bufPtr .full vecs ∗
               ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗
               m.Block bufPtr (cap * 24))) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  refine Reaches.mono_pre
    (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb) hperm)) ?_
  unfold SpqrNestedByteVecOwn
  simp only [↓reduceIte, pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun cap => ?_
  refine Reaches.exists_left fun bufPtr => ?_
  refine Reaches.exists_left fun ⟨h24, hle, hc24, hne, hal, hbnd⟩ => ?_
  exact hk cap bufPtr h24 hle hc24 hne hal hbnd

/-- Unpack one element of `SpqrByteVecSliceOwn` into a `DropVecSlot` + remaining slice. -/
theorem byteVecSlice_cons_to_dropSlot {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (basePtr : BitVec 64)
    (v : List (BitVec 8)) (vs : List (List (BitVec 8))) :
    SpqrByteVecSliceOwn m.Block basePtr .full (v :: vs) ⊢
      |==> (DropVecSlot m basePtr ∗ SpqrByteVecSliceOwn m.Block (basePtr + 24#64) .full vs) := by
  dsimp only [SpqrByteVecSliceOwn]
  exact Entails.trans
    (Carbon.sepConj_mono_left _ (spqrByteVecOwn_to_dropVecSlot m basePtr v))
    (Carbon.bupd_frame_r _ _)

end LibsignalBinary.Proofs.Spqr.StatesFromPbCommon
