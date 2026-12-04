/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateDropBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.SpqrSendDefs
import LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf
import LibsignalBinary.Proofs.Cli.SpqrSendDropPb
import LibsignalBinary.Proofs.Cli.SpqrSendStateDropDec
import LibsignalBinary.Proofs.Cli.SpqrSendStateDropDecB

/-!
# Per-Arm `V1State` Drop Continuations B (`Cli.SpqrSendStateDropArmsB`)

Proves per-arm `Reaches` continuations (`0x1c38`, `0x1c6c`, `0x1d94`, `0x1de0` -> `0x11fc`)
for `send_drop_state_18bc_ok` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendStateDropArmsB

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (
  ProtoAuthenticator PolynomialEncoder PolynomialDecoder V1State
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  spqrSendCoinsAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn ProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  nicheMinus2Word OptProtoAuthenticatorOwn OptPolyEncoderPBOwn OptPolyDecoderPBOwn
  UnchunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn
  UnchunkedNoHeaderReceivedPBOwn OptUnchunkedNoHeaderReceivedPBOwn
  UnchunkedCt1SentEkReceivedPBOwn OptUnchunkedCt1SentEkReceivedPBOwn
  UnchunkedCt2SentPBOwn OptUnchunkedCt2SentPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (
  DeallocOk freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok
  dropGlueFixedSpec_frameX16 dropGlueFixedSpec_frameX30
  cap_ofNat64_eq_zero_iff ofNat64_add_k_ne_zero callee_saved_regs_eq regs_with_sp
  patchCsRegs cs_patched cs_step1 cs_call0 cs_call1 join_cs reaches_join_pc reaches_congr_pc
  reaches_open_byteVec reaches_forget_ptsTo reaches_forget_u64 reaches_forget_vecHdr24)
open LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf (reaches_open_niche reaches_forget_niche_tail)
open LibsignalBinary.Proofs.Cli.SpqrSendDropPb (drop_opt_pb_poly_encoder_fixed_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendStateDropBase (
  ctx_send_code DropRegsInv dropRegsInv_of_step dropRegsInv_of_cs
  InnerDropPost11fc close_at_11fc reach_11f4_dealloc reaches_merge_uninit_at)
open LibsignalBinary.Proofs.Cli.SpqrSendStateDropDec (merge_dec_mid)
open LibsignalBinary.Proofs.Cli.SpqrSendStateDropDecB (finish_opt_poly_dec_1ca4)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueFixedSpec_frameX16 dropGlueFixedSpec_frameX30

attribute [local irreducible]
  RustVecU8Own OptPolyEncoderPBOwn OptPolyDecoderPBOwn

/-! ## 1. Local Join & Field Drop Macros -/

attribute [local irreducible] CliSpqrSendLoadedCtx
set_option maxRecDepth 100000

private theorem opt_cases {α : Type _} (o : Option α) : o = none ∨ ∃ v, o = some v := by
  cases o with | none => exact .inl rfl | some v => exact .inr ⟨v, rfl⟩

private theorem reaches_join_drop {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (joinPc : BitVec 64) (rb0 : MachineRegs) (sp x23 : BitVec 64) {P Q : SepProp}
    {post : BitVec 64 → SepProp}
    (hstep : (∀ rbNext : MachineRegs, DropRegsInv rb0 sp x23 rbNext →
        Reaches onExit joinPc (regsOwn rbNext ∗ Q) post) → Reaches onExit pc P post)
    (hcont : ∀ rbNext : MachineRegs, DropRegsInv rb0 sp x23 rbNext →
      Reaches onExit joinPc (regsOwn rbNext ∗ Q) post) :
    Reaches onExit pc P post := hstep hcont

private theorem join_drop {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb0 rbCur : MachineRegs} {sp x23 : BitVec 64} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ regsOwn rbCur ∗ Q) (hinv : DropRegsInv rb0 sp x23 rbCur)
    (hnext : ∀ rbNext : MachineRegs, DropRegsInv rb0 sp x23 rbNext →
      Reaches onExit pc (regsOwn rbNext ∗ Q) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (hnext rbCur hinv)

set_option hygiene false in
local macro "join_drop_at" nextOff:term " => " stepTac:tacticSeq : tactic =>
  `(tactic|
    refine reaches_join_drop (pl.atomAddr spqrSendCoinsAtom.id + BitVec.ofNat 64 ($nextOff)) rb0 sp x23
      (fun _hnext => by $stepTac) (fun _rbJoin hinvJ => ?_))

set_option hygiene false in
local macro "close_join_nocall" rbFrame:ident "," hnext:ident : tactic =>
  `(tactic| (
    refine reaches_congr_pc (by (try rw [BitVec.add_assoc]); rfl) ?_
    exact join_cs (by sep_frame; try exact Entails.rfl)
      (by first | exact {} | exact cs_step1 ‹CalleeSavedPreserved $rbFrame _›) $hnext))

set_option hygiene false in
local macro "close_join_call" rbFrame:ident "," hcall:ident "," hnext:ident : tactic =>
  `(tactic| (
    refine reaches_congr_pc (by (try rw [BitVec.add_assoc]); rfl) ?_
    exact join_cs (by sep_frame; try exact Entails.rfl)
      (by first | exact cs_call0 (cs_patched $hcall)
                | exact cs_call1 ‹CalleeSavedPreserved $rbFrame _› (cs_patched $hcall)) $hnext))

set_option hygiene false in
local macro "join_at" nextOff:term "," rbFrame:ident " => " stepTac:tacticSeq : tactic =>
  `(tactic| (
    refine reaches_join_pc (pl.atomAddr spqrSendCoinsAtom.id + BitVec.ofNat 64 ($nextOff)) $rbFrame
      (fun _hnext => by $stepTac) (fun _rbJoin _hcsJoin => ?_)
    have _hcsP : CalleeSavedPreserved $rbFrame (patchCsRegs $rbFrame _rbJoin) := cs_patched _hcsJoin
    rw [← callee_saved_regs_eq _hcsJoin]; clear _hcsJoin))

set_option hygiene false in
local macro "forget_u64" p:term "," w:term : tactic =>
  `(tactic| refine reaches_forget_u64 $p $w (by sep_frame; exact Entails.rfl) ?_)
set_option hygiene false in
local macro "forget_pts" p:term "," n:term "," h:term : tactic =>
  `(tactic| refine reaches_forget_ptsTo $p $n (by sep_frame; exact Entails.rfl) $h ?_)
set_option hygiene false in
local macro "merge_at" p1:term "," p2:term "," m:term "," n:term "," tot:term : tactic =>
  `(tactic| refine reaches_merge_uninit_at $p1 $p2 $m $n $tot
    (by (try rw [BitVec.add_assoc]); rfl) (by omega) (by omega)
    (by sep_frame; exact Entails.rfl) ?_)
set_option hygiene false in
local macro "forget_hdr24" p:term : tactic =>
  `(tactic| refine reaches_forget_vecHdr24 $p _ _ _ (by sep_frame; exact Entails.rfl) ?_)
set_option hygiene false in
local macro "forget_niche" p:term "," w:term "," sz:term : tactic =>
  `(tactic| refine reaches_forget_niche_tail $p $w $sz
    (by sep_frame; exact Entails.rfl) (by omega) (by decide) ?_)

set_option hygiene false in
local macro "step_inline_vec" rbFrame:ident "," elemPtr:term "," vecVal:term ","
    cbzOff:num "," callOff:num "," nextOff:num : tactic =>
  `(tactic| join_at $nextOff, $rbFrame =>
    refine reaches_open_byteVec $elemPtr ($vecVal) (by sep_frame; exact Entails.rfl)
      fun cap_iv buf_iv _ hcap_iv _ _ => ?_
    sym_steps to $cbzOff; sym_branch hcbz_v
    · have _hc0 : cap_iv = 0 := (cap_ofNat64_eq_zero_iff hcap_iv).mp hcbz_v
      subst _hc0; simp only [ite_true]; sym_bind_regs _rbV0
      forget_hdr24 $elemPtr; close_join_nocall $rbFrame, _hnext
    · have hc_ne : cap_iv ≠ 0 := fun h0 => by subst h0; simp at hcbz_v
      simp only [hc_ne, ite_false]
      have _hv : pl.veneerAt spqrSendCoinsAtom.id $callOff = none :=
        hpl.no_veneers spqrSendCoinsAtom.id $callOff
      forget_pts buf_iv, ($vecVal).length, rfl
      merge_at buf_iv, (buf_iv + BitVec.ofNat 64 ($vecVal).length),
        ($vecVal).length, (cap_iv - ($vecVal).length), cap_iv
      sym_steps to $callOff
      sym_call (dealloc_no_refund_ok m buf_iv cap_iv physAfter slotsAfter deallocSN hdealloc)
      forget_hdr24 $elemPtr; close_join_call $rbFrame, hcs, _hnext)

set_option hygiene false in
local macro "step_x19_vec" rbFrame:ident "," elemPtr:term "," cap0:ident "," buf0:ident ","
    vecVal:term "," hcap0:ident "," cbzOff:num "," callOff:num "," nextOff:num : tactic =>
  `(tactic| join_at $nextOff, $rbFrame =>
    sym_steps to $cbzOff; sym_branch hcbz_x19
    · have _hc0 : $cap0 = 0 := (cap_ofNat64_eq_zero_iff $hcap0).mp hcbz_x19
      subst _hc0; simp only [ite_true]; sym_bind_regs _rbX0
      forget_hdr24 $elemPtr; close_join_nocall $rbFrame, _hnext
    · have hc_ne : $cap0 ≠ 0 := fun h0 => by subst h0; simp at hcbz_x19
      simp only [hc_ne, ite_false]
      have _hv : pl.veneerAt spqrSendCoinsAtom.id $callOff = none :=
        hpl.no_veneers spqrSendCoinsAtom.id $callOff
      forget_pts $buf0, ($vecVal).length, rfl
      merge_at $buf0, ($buf0 + BitVec.ofNat 64 ($vecVal).length),
        ($vecVal).length, ($cap0 - ($vecVal).length), $cap0
      sym_steps to $callOff
      sym_call (dealloc_no_refund_ok m $buf0 $cap0 physAfter slotsAfter deallocSN hdealloc)
      forget_hdr24 $elemPtr; close_join_call $rbFrame, hcs, _hnext)

set_option maxHeartbeats 400000 in
private theorem step_opt_auth_1dec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P Rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (sp : BitVec 64)
    (calleeStack physAfter slotsAfter deallocSN : Nat)
    (rbF rbCur : MachineRegs) (optAuth : Option ProtoAuthenticator)
    (hpl : CliSpqrSendPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (hsp_al : sp.toNat % 16 = 0) (hstack : deallocSN ≤ calleeStack)
    (hsp_f : rbF.sp = sp) (hcs0 : CalleeSavedPreserved rbF rbCur)
    (hperm : P ⊢ ctx ∗ (regsOwn rbCur ∗ StackBelow sp calleeStack ∗
      OptProtoAuthenticatorOwn m.Block (sp + 0x1330#64) .full optAuth ∗
      m.Heap physAfter slotsAfter ∗ Rest))
    (hcont : ∀ rbNext : MachineRegs, CalleeSavedPreserved rbF rbNext →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1e1c#64)
        (ctx ∗ regsOwn rbNext ∗ StackBelow sp calleeStack ∗
          ptsToUninit (sp + 0x1330#64) 48 ∗
          m.Heap physAfter slotsAfter ∗ Rest) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1dec#64) P post := by
  refine Reaches.mono_pre hperm ?_
  have hsp_cur : rbCur.sp = sp := hcs0.sp_eq.trans hsp_f
  rw [regs_with_sp hsp_cur]
  let rbFrame : MachineRegs := { rbF with sp := sp }
  have hrbF_eq : rbFrame = rbF := (regs_with_sp hsp_f).symm
  have _hcsInit : CalleeSavedPreserved rbFrame { rbCur with sp := sp } := by
    rw [hrbF_eq, ← regs_with_sp hsp_cur]; exact hcs0
  join_at 0x1e1c, rbFrame =>
    rcases opt_cases optAuth with _hAuth | ⟨authVal, _hAuth⟩
    · rw [_hAuth]; dsimp only [OptProtoAuthenticatorOwn]
      refine reaches_open_niche (sp + 0x1330#64) vecNoneNicheWord 40
        (by sep_frame; exact Entails.rfl) fun _ _ => ?_
      sym_steps to 0x1e1c; sym_bind_regs _rbAN
      forget_niche (sp + 0x1330#64), vecNoneNicheWord, 48
      close_join_nocall rbFrame, _hnext
    · rw [_hAuth]; dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
      sym_open_inv as ⟨_hbndAuth⟩
      have ha_mk : (sp + 0x1330#64) + 24#64 = sp + 0x1348#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha_mk]
      refine reaches_open_byteVec (sp + 0x1330#64) authVal.rootKey
        (by sep_frame; exact Entails.rfl) fun cap_rk buf_rk _ hcap_rk _ _ => ?_
      sym_steps to 0x1df4; sym_branch hbeq_a
      · exfalso
        have hne := ofNat64_add_k_ne_zero hcap_rk (k := 1) (by decide) (by decide)
        simp_all
      · join_at 0x1e08, rbFrame =>
          sym_branch hcbz_rk
          · have _hc0 : cap_rk = 0 := (cap_ofNat64_eq_zero_iff hcap_rk).mp hcbz_rk
            subst _hc0; simp only [ite_true]; sym_bind_regs _rbRK0
            forget_hdr24 (sp + 0x1330#64); close_join_nocall rbFrame, _hnext
          · have hc_ne : cap_rk ≠ 0 := fun h0 => by subst h0; simp at hcbz_rk
            simp only [hc_ne, ite_false]
            have _hv1 : pl.veneerAt spqrSendCoinsAtom.id 0x1e04 = none :=
              hpl.no_veneers spqrSendCoinsAtom.id 0x1e04
            forget_pts buf_rk, authVal.rootKey.length, rfl
            merge_at buf_rk, (buf_rk + BitVec.ofNat 64 authVal.rootKey.length),
              authVal.rootKey.length, (cap_rk - authVal.rootKey.length), cap_rk
            sym_steps to 0x1e04
            sym_call (dealloc_no_refund_ok m buf_rk cap_rk physAfter slotsAfter deallocSN hdealloc)
            forget_hdr24 (sp + 0x1330#64); close_join_call rbFrame, hcs, _hnext
        step_inline_vec rbFrame, (sp + 0x1348#64), authVal.macKey, 0x1e0c, 0x1e18, 0x1e1c
        merge_at (sp + 0x1330#64), (sp + 0x1348#64), 24, 24, 48
        close_join_nocall rbFrame, _hnext
  exact Reaches.mono_pre (by sep_perm)
    (hcont (patchCsRegs rbFrame _rbJoin) (hrbF_eq ▸ _hcsP))

/-! ## 2. `-2`-Niche `(Option<Authenticator>, u64)` Continuations (`0x1c38`, `0x1c6c`, `0x1d94`) -/

set_option maxHeartbeats 400000 in
private theorem finish_arm_1c4c_some {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sp x23 buf_rk : BitVec 64) (cap_rk calleeStack physAfter slotsAfter deallocSN : Nat)
    (rb0 rbTop rbCur : MachineRegs) (a : ProtoAuthenticator)
    (hpl : CliSpqrSendPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (hsp_al : sp.toNat % 16 = 0) (hsp_bnd : calleeStack ≤ sp.toNat) (hstack : deallocSN ≤ calleeStack)
    (hinv : DropRegsInv rb0 sp x23 rbTop) (hsp_top : rbTop.sp = sp)
    (hcs0 : CalleeSavedPreserved rbTop rbCur) (hx1 : rbCur.x1 = BitVec.ofNat 64 cap_rk)
    (hlen_rk : a.rootKey.length ≤ cap_rk) (hcap_rk : cap_rk < 2 ^ 63) (hbnz_rk : buf_rk ≠ 0#64)
    (hperm : P ⊢ ctx ∗ regsOwn rbCur ∗ StackBelow sp calleeStack ∗
      ptsToU64 (sp + 0x12e8#64) .full (BitVec.ofNat 64 cap_rk) ∗
      ptsToU64 ((sp + 0x12e8#64) + 8#64) .full buf_rk ∗
      ptsToU64 ((sp + 0x12e8#64) + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
      (if cap_rk = 0 then emp else ptsTo buf_rk .full a.rootKey ∗
        ptsToUninit (buf_rk + BitVec.ofNat 64 a.rootKey.length) (cap_rk - a.rootKey.length) ∗
        m.Block buf_rk cap_rk) ∗
      SpqrByteVecOwn m.Block (sp + 0x1300#64) .full a.macKey ∗
      ptsToUninit (sp + 0x12e0#64) 8 ∗ ptsToUninit (sp + 0x1318#64) 8 ∗
      ptsToUninit (sp + 0x1320#64) 160 ∗ m.Heap physAfter slotsAfter) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1c4c#64) P
      (InnerDropPost11fc pl m.Heap sp x23 calleeStack physAfter slotsAfter rb0) := by
  refine Reaches.mono_pre hperm ?_
  have hsp_cur : rbCur.sp = sp := hcs0.sp_eq.trans hsp_top
  have hrb_cur : rbCur = { rbCur with x1 := BitVec.ofNat 64 cap_rk, sp := sp } := by
    cases rbCur; dsimp at hx1 hsp_cur; subst hx1 hsp_cur; rfl
  rw [hrb_cur]
  let rbF : MachineRegs := { rbTop with sp := sp }
  have hrbF : rbF = rbTop := (regs_with_sp hsp_top).symm
  have _hcsInit : CalleeSavedPreserved rbF { rbCur with x1 := BitVec.ofNat 64 cap_rk, sp := sp } := by
    rw [hrbF, ← hrb_cur]; exact hcs0
  join_at 0x1c5c, rbF =>
    sym_branch hcbz_rk
    · have _hc0 : cap_rk = 0 := (cap_ofNat64_eq_zero_iff hcap_rk).mp hcbz_rk
      subst _hc0; simp only [ite_true]; sym_bind_regs _rbRK0
      forget_hdr24 (sp + 0x12e8#64); close_join_nocall rbF, _hnext
    · have hc_ne : cap_rk ≠ 0 := fun h0 => by subst h0; simp at hcbz_rk
      simp only [hc_ne, ite_false]
      have _hv1c58 : pl.veneerAt spqrSendCoinsAtom.id 0x1c58 = none :=
        hpl.no_veneers spqrSendCoinsAtom.id 0x1c58
      forget_pts buf_rk, a.rootKey.length, rfl
      merge_at buf_rk, (buf_rk + BitVec.ofNat 64 a.rootKey.length),
        a.rootKey.length, (cap_rk - a.rootKey.length), cap_rk
      sym_steps to 0x1c58
      sym_call (dealloc_no_refund_ok m buf_rk cap_rk physAfter slotsAfter deallocSN hdealloc)
      forget_hdr24 (sp + 0x12e8#64); close_join_call rbF, hcs, _hnext
  have hinvJ : DropRegsInv rb0 sp x23 (patchCsRegs rbF _rbJoin) :=
    dropRegsInv_of_cs (hrbF ▸ _hcsP) hsp_top hinv.2.1 hinv.2.2
  refine reaches_open_byteVec (sp + 0x1300#64) a.macKey
    (by sep_frame; exact Entails.rfl) fun cap_mk buf_mk _ hcap_mk hbnz_mk _ => ?_
  sym_steps to 0x1c60; sym_branch hcbz_mk
  · have _hc0 : cap_mk = 0 := (cap_ofNat64_eq_zero_iff hcap_mk).mp hcbz_mk
    subst _hc0; simp only [ite_true]; sym_bind_regs rbEnd
    forget_hdr24 (sp + 0x1300#64)
    merge_at (sp + 0x12e8#64), (sp + 0x1300#64), 24, 24, 48
    merge_at (sp + 0x12e8#64), (sp + 0x1318#64), 48, 8, 0x38
    merge_at (sp + 0x12e0#64), (sp + 0x12e8#64), 8, 0x38, 0x40
    merge_at (sp + 0x12e0#64), (sp + 0x1320#64), 0x40, 160, 0xe0
    exact close_at_11fc ctx rbEnd (dropRegsInv_of_step hinvJ) (by sep_frame)
  · have hc_ne : cap_mk ≠ 0 := fun h0 => by subst h0; simp at hcbz_mk
    simp only [hc_ne, ite_false]
    forget_pts buf_mk, a.macKey.length, rfl
    merge_at buf_mk, (buf_mk + BitVec.ofNat 64 a.macKey.length),
      a.macKey.length, (cap_mk - a.macKey.length), cap_mk
    sym_steps to 0x11f4; sym_bind_regs rbF4
    forget_hdr24 (sp + 0x1300#64)
    merge_at (sp + 0x12e8#64), (sp + 0x1300#64), 24, 24, 48
    merge_at (sp + 0x12e8#64), (sp + 0x1318#64), 48, 8, 0x38
    merge_at (sp + 0x12e0#64), (sp + 0x12e8#64), 8, 0x38, 0x40
    merge_at (sp + 0x12e0#64), (sp + 0x1320#64), 0x40, 160, 0xe0
    exact Reaches.mono_pre (by sep_perm)
      (reach_11f4_dealloc m sp x23 buf_mk cap_mk calleeStack physAfter slotsAfter
        deallocSN rb0 rbF4 hpl hcode hdealloc hsp_al hsp_bnd hstack
        (dropRegsInv_of_step hinvJ) rfl hbnz_mk)

set_option maxHeartbeats 400000 in
theorem finish_arm_1c38 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sp x23 : BitVec 64) (calleeStack physAfter slotsAfter deallocSN : Nat)
    (rb0 rb : MachineRegs) (optUc : Option V1State.Unchunked.KeysUnsampled)
    (hpl : CliSpqrSendPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (hsp_al : sp.toNat % 16 = 0) (hsp_bnd : calleeStack ≤ sp.toNat) (hstack : deallocSN ≤ calleeStack)
    (hinv : DropRegsInv rb0 sp x23 rb) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1c38#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗
        ptsToUninit (sp + 0x12e0#64) 8 ∗
        OptUnchunkedKeysUnsampledPBOwn m.Block (sp + 0x12e8#64) .full optUc ∗
        ptsToUninit (sp + 0x1320#64) 160 ∗ m.Heap physAfter slotsAfter)
      (InnerDropPost11fc pl m.Heap sp x23 calleeStack physAfter slotsAfter rb0) := by
  rw [regs_with_sp hinv.1]
  let rbTop : MachineRegs := { rb with sp := sp }
  cases optUc with
  | none =>
    dsimp only [OptUnchunkedKeysUnsampledPBOwn]
    refine reaches_open_niche (sp + 0x12e8#64) nicheMinus2Word 48
      (by sep_frame; exact Entails.rfl) fun _ _ => ?_
    sym_steps to 0x11fc; sym_bind_regs rb1
    forget_niche (sp + 0x12e8#64), nicheMinus2Word, 0x38
    merge_at (sp + 0x12e0#64), (sp + 0x12e8#64), 8, 0x38, 0x40
    merge_at (sp + 0x12e0#64), (sp + 0x1320#64), 0x40, 160, 0xe0
    exact close_at_11fc ctx rb1 (dropRegsInv_of_step hinv) (by sep_perm)
  | some u =>
    dsimp only [OptUnchunkedKeysUnsampledPBOwn, UnchunkedKeysUnsampledPBOwn]
    sym_open_inv as ⟨_hbnd38⟩
    have ha1318 : (sp + 0x12e8#64) + 0x30#64 = sp + 0x1318#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha1318]; forget_u64 (sp + 0x1318#64), u.epoch
    cases u.auth with
    | none =>
      dsimp only [OptProtoAuthenticatorOwn]
      refine reaches_open_niche (sp + 0x12e8#64) vecNoneNicheWord 40
        (by sep_frame; exact Entails.rfl) fun _ _ => ?_
      sym_steps to 0x11fc; sym_bind_regs rb1
      forget_niche (sp + 0x12e8#64), vecNoneNicheWord, 48
      merge_at (sp + 0x12e8#64), (sp + 0x1318#64), 48, 8, 0x38
      merge_at (sp + 0x12e0#64), (sp + 0x12e8#64), 8, 0x38, 0x40
      merge_at (sp + 0x12e0#64), (sp + 0x1320#64), 0x40, 160, 0xe0
      exact close_at_11fc ctx rb1 (dropRegsInv_of_step hinv) (by sep_perm)
    | some a =>
      dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
      sym_open_inv as ⟨_hbndA⟩
      have ha1300 : (sp + 0x12e8#64) + 24#64 = sp + 0x1300#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha1300]
      refine reaches_open_byteVec (sp + 0x12e8#64) a.rootKey (by sep_frame; exact Entails.rfl)
        fun cap_rk buf_rk hlen_rk hcap_rk hbnz_rk _ => ?_
      sym_steps to 0x1c40; sym_branch hb2
      · exfalso; have := ofNat64_add_k_ne_zero hcap_rk (k := 2) (by decide) (by decide); simp_all
      · sym_steps to 0x1c48; sym_branch hb1
        · exfalso; have := ofNat64_add_k_ne_zero hcap_rk (k := 1) (by decide) (by decide); simp_all
        · sym_bind_regs rbCur
          exact finish_arm_1c4c_some m sp x23 buf_rk cap_rk calleeStack physAfter slotsAfter
            deallocSN rb0 rbTop rbCur a hpl hcode hdealloc hsp_al hsp_bnd hstack
            (dropRegsInv_of_step hinv) rfl (by exact {}) rfl hlen_rk hcap_rk hbnz_rk (by sep_perm)

set_option hygiene false in
local macro "mk_auth_rk_mk_step" thmName:ident "," rkSpOff:num "," mkSpOff:num "," epSpOff:num ","
    entryOff:num "," call1Off:num "," midOff:num "," cbz2Off:num "," call2Off:num "," doneOff:num :
    command =>
  `(command|
    set_option maxHeartbeats 400000 in
    private theorem $thmName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx P Rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
        (m : MallocngIface onExit pl) (sp buf_rk : BitVec 64)
        (cap_rk calleeStack physAfter slotsAfter deallocSN : Nat)
        (rbF rbCur : MachineRegs) (a : ProtoAuthenticator)
        (hpl : CliSpqrSendPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
        (hdealloc : DeallocOk pl ctx m deallocSN)
        (hsp_al : sp.toNat % 16 = 0) (hstack : deallocSN ≤ calleeStack)
        (hsp_f : rbF.sp = sp) (hcs0 : CalleeSavedPreserved rbF rbCur)
        (hx1 : rbCur.x1 = BitVec.ofNat 64 cap_rk)
        (hlen_rk : a.rootKey.length ≤ cap_rk) (hcap_rk : cap_rk < 2 ^ 63) (hbnz_rk : buf_rk ≠ 0#64)
        (hperm : P ⊢ ctx ∗ (regsOwn rbCur ∗ StackBelow sp calleeStack ∗
          ptsToU64 (sp + BitVec.ofNat 64 $rkSpOff) .full (BitVec.ofNat 64 cap_rk) ∗
          ptsToU64 ((sp + BitVec.ofNat 64 $rkSpOff) + 8#64) .full buf_rk ∗
          ptsToU64 ((sp + BitVec.ofNat 64 $rkSpOff) + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
          (if cap_rk = 0 then emp else ptsTo buf_rk .full a.rootKey ∗
            ptsToUninit (buf_rk + BitVec.ofNat 64 a.rootKey.length) (cap_rk - a.rootKey.length) ∗
            m.Block buf_rk cap_rk) ∗
          SpqrByteVecOwn m.Block (sp + BitVec.ofNat 64 $mkSpOff) .full a.macKey ∗
          ptsToUninit (sp + BitVec.ofNat 64 $epSpOff) 8 ∗
          m.Heap physAfter slotsAfter ∗ Rest))
        (hcont : ∀ rbNext : MachineRegs, CalleeSavedPreserved rbF rbNext →
          Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + BitVec.ofNat 64 $doneOff)
            (ctx ∗ regsOwn rbNext ∗ StackBelow sp calleeStack ∗
              ptsToUninit (sp + BitVec.ofNat 64 $rkSpOff) 0x38 ∗
              m.Heap physAfter slotsAfter ∗ Rest) post) :
        Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + BitVec.ofNat 64 $entryOff) P post := by
      refine Reaches.mono_pre hperm ?_
      have hsp_cur : rbCur.sp = sp := hcs0.sp_eq.trans hsp_f
      have hrb_cur : rbCur = { rbCur with x1 := BitVec.ofNat 64 cap_rk, sp := sp } := by
        cases rbCur; dsimp at hx1 hsp_cur; subst hx1 hsp_cur; rfl
      rw [hrb_cur]
      let rbFrame : MachineRegs := { rbF with sp := sp }
      have hrbF_eq : rbFrame = rbF := (regs_with_sp hsp_f).symm
      have _hcsInit : CalleeSavedPreserved rbFrame { rbCur with x1 := BitVec.ofNat 64 cap_rk, sp := sp } := by
        rw [hrbF_eq, ← hrb_cur]; exact hcs0
      join_at $midOff, rbFrame =>
        sym_branch hcbz_rk
        · have _hc0 : cap_rk = 0 := (cap_ofNat64_eq_zero_iff hcap_rk).mp hcbz_rk
          subst _hc0; simp only [ite_true]; sym_bind_regs _rbRK0
          forget_hdr24 (sp + BitVec.ofNat 64 $rkSpOff); close_join_nocall rbFrame, _hnext
        · have hc_ne : cap_rk ≠ 0 := fun h0 => by subst h0; simp at hcbz_rk
          simp only [hc_ne, ite_false]
          have _hv : pl.veneerAt spqrSendCoinsAtom.id $call1Off = none :=
            hpl.no_veneers spqrSendCoinsAtom.id $call1Off
          forget_pts buf_rk, a.rootKey.length, rfl
          merge_at buf_rk, (buf_rk + BitVec.ofNat 64 a.rootKey.length),
            a.rootKey.length, (cap_rk - a.rootKey.length), cap_rk
          sym_steps to $call1Off
          sym_call (dealloc_no_refund_ok m buf_rk cap_rk physAfter slotsAfter deallocSN hdealloc)
          forget_hdr24 (sp + BitVec.ofNat 64 $rkSpOff); close_join_call rbFrame, hcs, _hnext
      step_inline_vec rbFrame, (sp + BitVec.ofNat 64 $mkSpOff), a.macKey,
        $cbz2Off, $call2Off, $doneOff
      merge_at (sp + BitVec.ofNat 64 $rkSpOff), (sp + BitVec.ofNat 64 $mkSpOff), 24, 24, 48
      merge_at (sp + BitVec.ofNat 64 $rkSpOff), (sp + BitVec.ofNat 64 $epSpOff), 48, 8, 0x38
      exact Reaches.mono_pre (by sep_perm)
        (hcont (patchCsRegs rbFrame _rbJoin) (hrbF_eq ▸ _hcsP)))

mk_auth_rk_mk_step step_auth_some_1c80, 0x1310, 0x1328, 0x1340,
  0x1c80, 0x1c8c, 0x1c90, 0x1c94, 0x1ca0, 0x1ca4
mk_auth_rk_mk_step step_auth_some_1db0, 0x1320, 0x1338, 0x1350,
  0x1db0, 0x1dbc, 0x1dc0, 0x1dc4, 0x1dd0, 0x1dd4

set_option maxHeartbeats 400000 in
theorem finish_arm_1c6c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sp x23 : BitVec 64) (calleeStack physAfter slotsAfter deallocSN : Nat)
    (rb0 rb : MachineRegs) (optDec : Option PolynomialDecoder)
    (optUc : Option V1State.Unchunked.NoHeaderReceived)
    (hpl : CliSpqrSendPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (hsp_al : sp.toNat % 16 = 0) (hsp_bnd : calleeStack ≤ sp.toNat) (hstack : deallocSN ≤ calleeStack)
    (hinv : DropRegsInv rb0 sp x23 rb) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1c6c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗
        ptsToUninit (sp + 0x12e0#64) 8 ∗
        OptPolyDecoderPBOwn m.Block (sp + 0x12e8#64) .full optDec ∗
        OptUnchunkedNoHeaderReceivedPBOwn m.Block (sp + 0x1310#64) .full optUc ∗
        ptsToUninit (sp + 0x1348#64) 120 ∗ m.Heap physAfter slotsAfter)
      (InnerDropPost11fc pl m.Heap sp x23 calleeStack physAfter slotsAfter rb0) := by
  rw [regs_with_sp hinv.1]
  let rbTop : MachineRegs := { rb with sp := sp }
  join_drop_at 0x1ca4 =>
    rcases opt_cases optUc with _hUc | ⟨u, _hUc⟩
    · rw [_hUc]; dsimp only [OptUnchunkedNoHeaderReceivedPBOwn]
      refine reaches_open_niche (sp + 0x1310#64) nicheMinus2Word 48
        (by sep_frame; exact Entails.rfl) fun _ _ => ?_
      sym_steps to 0x1ca4; sym_bind_regs _rbN
      forget_niche (sp + 0x1310#64), nicheMinus2Word, 0x38
      exact join_drop (by sep_frame; exact Entails.rfl) (dropRegsInv_of_step hinv) _hnext
    · rw [_hUc]; dsimp only [OptUnchunkedNoHeaderReceivedPBOwn, UnchunkedNoHeaderReceivedPBOwn]
      sym_open_inv as ⟨_hbnd38⟩
      have ha1340 : (sp + 0x1310#64) + 0x30#64 = sp + 0x1340#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha1340]; forget_u64 (sp + 0x1340#64), u.epoch
      rcases opt_cases u.auth with _hAuth | ⟨a, _hAuth⟩
      · rw [_hAuth]; dsimp only [OptProtoAuthenticatorOwn]
        refine reaches_open_niche (sp + 0x1310#64) vecNoneNicheWord 40
          (by sep_frame; exact Entails.rfl) fun _ _ => ?_
        sym_steps to 0x1ca4; sym_bind_regs _rbN
        forget_niche (sp + 0x1310#64), vecNoneNicheWord, 48
        merge_at (sp + 0x1310#64), (sp + 0x1340#64), 48, 8, 0x38
        exact join_drop (by sep_frame) (dropRegsInv_of_step hinv) _hnext
      · rw [_hAuth]; dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
        sym_open_inv as ⟨_hbndA⟩
        have ha1328 : (sp + 0x1310#64) + 24#64 = sp + 0x1328#64 := by rw [BitVec.add_assoc]; rfl
        rw [ha1328]
        refine reaches_open_byteVec (sp + 0x1310#64) a.rootKey (by sep_frame; exact Entails.rfl)
          fun cap_rk buf_rk hlen_rk hcap_rk hbnz_rk _ => ?_
        sym_steps to 0x1c74; sym_branch hb2
        · exfalso; have := ofNat64_add_k_ne_zero hcap_rk (k := 2) (by decide) (by decide); simp_all
        · sym_steps to 0x1c7c; sym_branch hb1
          · exfalso; have := ofNat64_add_k_ne_zero hcap_rk (k := 1) (by decide) (by decide); simp_all
          · refine step_auth_some_1c80 m sp buf_rk cap_rk calleeStack physAfter slotsAfter
              deallocSN rbTop _ a hpl hcode hdealloc hsp_al hstack rfl ?_ rfl hlen_rk hcap_rk hbnz_rk
              (Carbon.sepConj_mono_right ctx (by sep_frame; exact Entails.rfl))
              (fun _rbA _hcsA => ?_)
            · exact {}
            have _hcsP : CalleeSavedPreserved rbTop (patchCsRegs rbTop _rbA) := cs_patched _hcsA
            rw [← callee_saved_regs_eq _hcsA]
            exact join_drop (by sep_frame)
              (dropRegsInv_of_cs _hcsP rfl hinv.2.1 hinv.2.2) _hnext
  merge_at (sp + 0x1310#64), (sp + 0x1348#64), 0x38, 120, 0xb0
  refine Reaches.mono_pre (by sep_perm)
    (finish_opt_poly_dec_1ca4 m sp x23 calleeStack physAfter slotsAfter deallocSN
      rb0 _rbJoin optDec hpl hcode hdealloc hsp_al hsp_bnd hstack hinvJ
      (merge_dec_mid sp 8 0x12e8 0x1310 0xb0))

private theorem finish_arm_1dd4_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sp x23 : BitVec 64) (calleeStack physAfter slotsAfter deallocSN : Nat)
    (rb0 rbJoin : MachineRegs) (optEnc : Option PolynomialEncoder)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (hsp_al : sp.toNat % 16 = 0) (hstack : 64 + deallocSN ≤ calleeStack)
    (hx19J : rbJoin.x19 = sp + 0x1260#64) (hinvJ : DropRegsInv rb0 sp x23 rbJoin) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1dd4#64)
      (ctx ∗ regsOwn rbJoin ∗ StackBelow sp calleeStack ∗
        ptsToUninit (sp + 0x12e0#64) 8 ∗
        OptPolyEncoderPBOwn m.Block (sp + 0x12e8#64) .full optEnc ∗
        ptsToUninit (sp + 0x1320#64) 0x38 ∗
        ptsToUninit (sp + 0x1358#64) 104 ∗ m.Heap physAfter slotsAfter)
      (InnerDropPost11fc pl m.Heap sp x23 calleeStack physAfter slotsAfter rb0) := by
  have _hv1dd8 : pl.veneerAt spqrSendCoinsAtom.id 0x1dd8 = none :=
    hpl.no_veneers spqrSendCoinsAtom.id 0x1dd8
  have hspJ : rbJoin.sp = sp := hinvJ.1
  conv => arg 3; arg 2; arg 1; rw [show rbJoin = { rbJoin with x19 := sp + 0x1260#64, sp := sp } by
    cases rbJoin; dsimp at hx19J hspJ; subst hx19J hspJ; rfl]
  sym_steps to 0x1dd8
  sym_call (drop_opt_pb_poly_encoder_fixed_ok m (sp + 0x12e8#64) optEnc physAfter slotsAfter
    deallocSN hpl hctx hdealloc)
  rw [callee_saved_regs_eq hcs]
  have hinv1 : DropRegsInv rb0 sp x23 rb_ret :=
    dropRegsInv_of_cs hcs rfl hinvJ.2.1 hinvJ.2.2
  rw [regs_with_sp hinv1.1]
  sym_steps to 0x11fc; sym_bind_regs rbEnd
  merge_at (sp + 0x12e0#64), (sp + 0x12e8#64), 8, 0x38, 0x40
  merge_at (sp + 0x12e0#64), (sp + 0x1320#64), 0x40, 0x38, 0x78
  merge_at (sp + 0x12e0#64), (sp + 0x1358#64), 0x78, 104, 0xe0
  exact close_at_11fc ctx rbEnd (dropRegsInv_of_step hinv1) (by sep_perm)

set_option maxHeartbeats 400000 in
private theorem finish_arm_1d94_auth_some {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P Rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (sp : BitVec 64)
    (calleeStack physAfter slotsAfter deallocSN : Nat)
    (rbTop rbInit : MachineRegs) (a : ProtoAuthenticator)
    (hpl : CliSpqrSendPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (hsp_al : sp.toNat % 16 = 0) (hstack : deallocSN ≤ calleeStack)
    (hrbTop : rbTop = { rbInit with x19 := sp + 0x1260#64, sp := sp }) (hspI : rbInit.sp = sp)
    (hperm : P ⊢ ctx ∗ (regsOwn rbInit ∗ StackBelow sp calleeStack ∗
      ProtoAuthenticatorOwn m.Block (sp + 0x1320#64) .full a ∗
      ptsToUninit (sp + 0x1350#64) 8 ∗ m.Heap physAfter slotsAfter ∗ Rest))
    (hcont : ∀ rbNext : MachineRegs, CalleeSavedPreserved rbTop rbNext →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1dd4#64)
        (regsOwn rbNext ∗ ptsToUninit (sp + 0x1320#64) 0x38 ∗
          ctx ∗ StackBelow sp calleeStack ∗ m.Heap physAfter slotsAfter ∗ Rest) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1d94#64) P post := by
  refine Reaches.mono_pre hperm ?_; rw [regs_with_sp hspI]
  dsimp only [ProtoAuthenticatorOwn]; sym_open_inv as ⟨_hbndA⟩
  have ha1338 : (sp + 0x1320#64) + 24#64 = sp + 0x1338#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha1338]
  refine reaches_open_byteVec (sp + 0x1320#64) a.rootKey (by sep_frame; exact Entails.rfl)
    fun cap_rk buf_rk hlen_rk hcap_rk hbnz_rk _ => ?_
  sym_steps to 0x1da4; sym_branch hb2
  · exfalso; have := ofNat64_add_k_ne_zero hcap_rk (k := 2) (by decide) (by decide); simp_all
  · sym_steps to 0x1dac; sym_branch hb1
    · exfalso; have := ofNat64_add_k_ne_zero hcap_rk (k := 1) (by decide) (by decide); simp_all
    · sym_bind_regs rbCur
      refine step_auth_some_1db0 m sp buf_rk cap_rk calleeStack physAfter slotsAfter
        deallocSN rbTop rbCur a hpl hcode hdealloc hsp_al hstack (by subst hrbTop; rfl)
        (by subst hrbTop; dsimp only [rbCur]; constructor <;> rfl) rfl hlen_rk hcap_rk hbnz_rk
        (Carbon.sepConj_mono_right ctx (by sep_frame; exact Entails.rfl))
        (fun _rbA _hcsA => ?_)
      have _hcsP : CalleeSavedPreserved rbTop (patchCsRegs rbTop _rbA) := cs_patched _hcsA
      rw [← callee_saved_regs_eq _hcsA]
      exact join_cs (by sep_perm) _hcsP hcont

set_option maxHeartbeats 400000 in
theorem finish_arm_1d94 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sp x23 : BitVec 64) (calleeStack physAfter slotsAfter deallocSN : Nat)
    (rb0 rb : MachineRegs) (optEnc : Option PolynomialEncoder)
    (optUc : Option V1State.Unchunked.Ct2Sent)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (hsp_al : sp.toNat % 16 = 0) (_hsp_bnd : calleeStack ≤ sp.toNat)
    (hstack : 64 + deallocSN ≤ calleeStack) (hinv : DropRegsInv rb0 sp x23 rb) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1d94#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗
        ptsToUninit (sp + 0x12e0#64) 8 ∗
        OptPolyEncoderPBOwn m.Block (sp + 0x12e8#64) .full optEnc ∗
        OptUnchunkedCt2SentPBOwn m.Block (sp + 0x1320#64) .full optUc ∗
        ptsToUninit (sp + 0x1358#64) 104 ∗ m.Heap physAfter slotsAfter)
      (InnerDropPost11fc pl m.Heap sp x23 calleeStack physAfter slotsAfter rb0) := by
  have hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl := ctx_send_code hctx
  rw [regs_with_sp hinv.1]
  let rbTop : MachineRegs := { rb with x19 := sp + 0x1260#64, sp := sp }
  join_at 0x1dd4, rbTop =>
    rcases opt_cases optUc with _hUc | ⟨u, _hUc⟩
    · rw [_hUc]; dsimp only [OptUnchunkedCt2SentPBOwn]
      refine reaches_open_niche (sp + 0x1320#64) nicheMinus2Word 48
        (by sep_frame; exact Entails.rfl) fun _ _ => ?_
      sym_steps to 0x1dd4; sym_bind_regs _rbN
      forget_niche (sp + 0x1320#64), nicheMinus2Word, 0x38
      exact join_cs (by sep_frame; exact Entails.rfl)
        (by dsimp only [rbTop, _rbN]; constructor <;> rfl) _hnext
    · rw [_hUc]; dsimp only [OptUnchunkedCt2SentPBOwn, UnchunkedCt2SentPBOwn]
      sym_open_inv as ⟨_hbnd38⟩
      have ha1350 : (sp + 0x1320#64) + 0x30#64 = sp + 0x1350#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha1350]; forget_u64 (sp + 0x1350#64), u.epoch
      rcases opt_cases u.auth with _hAuth | ⟨a, _hAuth⟩
      · rw [_hAuth]; dsimp only [OptProtoAuthenticatorOwn]
        refine reaches_open_niche (sp + 0x1320#64) vecNoneNicheWord 40
          (by sep_frame; exact Entails.rfl) fun _ _ => ?_
        sym_steps to 0x1dd4; sym_bind_regs _rbN
        forget_niche (sp + 0x1320#64), vecNoneNicheWord, 48
        merge_at (sp + 0x1320#64), (sp + 0x1350#64), 48, 8, 0x38
        exact join_cs (by sep_frame)
          (by dsimp only [rbTop, _rbN]; constructor <;> rfl) _hnext
      · rw [_hAuth]; dsimp only [OptProtoAuthenticatorOwn]
        rw [← Carbon.sepConj_assoc (ptsToUninit _ 8), Carbon.sepConj_comm (ptsToUninit _ 8) ctx,
          Carbon.sepConj_assoc ctx]
        exact finish_arm_1d94_auth_some m sp calleeStack physAfter slotsAfter deallocSN
          rbTop { rb with sp := sp } a hpl hcode hdealloc hsp_al (by omega) rfl rfl
          (Carbon.sepConj_mono_right ctx (by sep_frame; exact Entails.rfl))
          (fun _rbN _hcsN => join_cs (by sep_perm) _hcsN _hnext)
  exact Reaches.mono_pre (by sep_perm)
    (finish_arm_1dd4_tail m sp x23 calleeStack physAfter slotsAfter deallocSN
      rb0 (patchCsRegs rbTop _rbJoin) optEnc hpl hctx hcode hdealloc hsp_al hstack rfl
      (dropRegsInv_of_cs _hcsP rfl hinv.2.1 hinv.2.2))

/-! ## 3. `0x80`-Byte `Ct1SentEkReceived` Continuation (`0x1de0`, JT `8`) -/

set_option maxHeartbeats 400000 in
private theorem step_ek_ct1_1e30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P Rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (sp : BitVec 64)
    (calleeStack physAfter slotsAfter deallocSN : Nat)
    (rbF rbCur : MachineRegs) (ek ct1 : List (BitVec 8))
    (hpl : CliSpqrSendPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (hsp_al : sp.toNat % 16 = 0) (hstack : deallocSN ≤ calleeStack)
    (hsp_f : rbF.sp = sp) (hcs0 : CalleeSavedPreserved rbF rbCur)
    (hperm : P ⊢ ctx ∗ (regsOwn rbCur ∗ StackBelow sp calleeStack ∗
      SpqrByteVecOwn m.Block (sp + 0x1300#64) .full ek ∗
      SpqrByteVecOwn m.Block (sp + 0x1318#64) .full ct1 ∗
      m.Heap physAfter slotsAfter ∗ Rest))
    (hcont : ∀ rbNext : MachineRegs, CalleeSavedPreserved rbF rbNext →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1e58#64)
        (ctx ∗ regsOwn rbNext ∗ StackBelow sp calleeStack ∗
          ptsToUninit (sp + 0x1300#64) 48 ∗
          m.Heap physAfter slotsAfter ∗ Rest) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1e30#64) P post := by
  refine Reaches.mono_pre hperm ?_
  have hsp_cur : rbCur.sp = sp := hcs0.sp_eq.trans hsp_f
  rw [regs_with_sp hsp_cur]
  let rbFrame : MachineRegs := { rbF with sp := sp }
  have hrbF_eq : rbFrame = rbF := (regs_with_sp hsp_f).symm
  have _hcsInit : CalleeSavedPreserved rbFrame { rbCur with sp := sp } := by
    rw [hrbF_eq, ← regs_with_sp hsp_cur]; exact hcs0
  step_inline_vec rbFrame, (sp + 0x1300#64), ek, 0x1e34, 0x1e40, 0x1e44
  step_inline_vec rbFrame, (sp + 0x1318#64), ct1, 0x1e48, 0x1e54, 0x1e58
  merge_at (sp + 0x1300#64), (sp + 0x1318#64), 24, 24, 48
  exact Reaches.mono_pre (by sep_perm)
    (hcont (patchCsRegs rbFrame _rbJoin) (hrbF_eq ▸ _hcsP))

private theorem finish_arm_1e58_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sp x23 : BitVec 64) (calleeStack physAfter slotsAfter deallocSN : Nat)
    (rb0 rbJoin : MachineRegs) (optEnc : Option PolynomialEncoder)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (hsp_al : sp.toNat % 16 = 0) (hstack : 64 + deallocSN ≤ calleeStack)
    (hinvJ : DropRegsInv rb0 sp x23 rbJoin) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1e58#64)
      (ctx ∗ regsOwn rbJoin ∗ StackBelow sp calleeStack ∗
        ptsToUninit (sp + 0x12e0#64) 8 ∗ ptsToUninit (sp + 0x12e8#64) 0x80 ∗
        OptPolyEncoderPBOwn m.Block (sp + 0x1368#64) .full optEnc ∗
        ptsToUninit (sp + 0x13a0#64) 32 ∗ m.Heap physAfter slotsAfter)
      (InnerDropPost11fc pl m.Heap sp x23 calleeStack physAfter slotsAfter rb0) := by
  have _hv1e64 : pl.veneerAt spqrSendCoinsAtom.id 0x1e64 = none :=
    hpl.no_veneers spqrSendCoinsAtom.id 0x1e64
  rw [regs_with_sp hinvJ.1]
  sym_steps to 0x1e64
  sym_call (drop_opt_pb_poly_encoder_fixed_ok m (sp + 0x1368#64) optEnc physAfter slotsAfter
    deallocSN hpl hctx hdealloc)
  rw [callee_saved_regs_eq hcs]
  have hinv1 : DropRegsInv rb0 sp x23 rb_ret :=
    dropRegsInv_of_cs hcs rfl hinvJ.2.1 hinvJ.2.2
  rw [regs_with_sp hinv1.1]
  sym_steps to 0x11fc; sym_bind_regs rbEnd
  merge_at (sp + 0x12e0#64), (sp + 0x12e8#64), 8, 0x80, 0x88
  merge_at (sp + 0x12e0#64), (sp + 0x1368#64), 0x88, 0x38, 0xc0
  merge_at (sp + 0x12e0#64), (sp + 0x13a0#64), 0xc0, 32, 0xe0
  exact close_at_11fc ctx rbEnd (dropRegsInv_of_step hinv1) (by sep_perm)

set_option maxHeartbeats 400000 in
theorem finish_arm_1de0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sp x23 : BitVec 64) (calleeStack physAfter slotsAfter deallocSN : Nat)
    (rb0 rb : MachineRegs)
    (optUc : Option V1State.Unchunked.Ct1SentEkReceived) (optEnc : Option PolynomialEncoder)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (hsp_al : sp.toNat % 16 = 0) (_hsp_bnd : calleeStack ≤ sp.toNat)
    (hstack : 64 + deallocSN ≤ calleeStack) (hinv : DropRegsInv rb0 sp x23 rb) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1de0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗
        ptsToUninit (sp + 0x12e0#64) 8 ∗
        OptUnchunkedCt1SentEkReceivedPBOwn m.Block (sp + 0x12e8#64) .full optUc ∗
        OptPolyEncoderPBOwn m.Block (sp + 0x1368#64) .full optEnc ∗
        ptsToUninit (sp + 0x13a0#64) 32 ∗ m.Heap physAfter slotsAfter)
      (InnerDropPost11fc pl m.Heap sp x23 calleeStack physAfter slotsAfter rb0) := by
  have hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl := ctx_send_code hctx
  rw [regs_with_sp hinv.1]
  join_drop_at 0x1e58 =>
    rcases opt_cases optUc with _hUc | ⟨u, _hUc⟩
    · rw [_hUc]; dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn]
      refine reaches_open_niche (sp + 0x12e8#64) vecNoneNicheWord 120
        (by sep_frame; exact Entails.rfl) fun _ _ => ?_
      sym_steps to 0x1e58; sym_bind_regs _rbN
      forget_niche (sp + 0x12e8#64), vecNoneNicheWord, 0x80
      exact join_drop (by sep_frame; exact Entails.rfl) (dropRegsInv_of_step hinv) _hnext
    · rw [_hUc]; dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn, UnchunkedCt1SentEkReceivedPBOwn]
      sym_open_inv as ⟨_hbnd80⟩
      have ha1300 : (sp + 0x12e8#64) + 0x18#64 = sp + 0x1300#64 := by rw [BitVec.add_assoc]; rfl
      have ha1318 : (sp + 0x12e8#64) + 0x30#64 = sp + 0x1318#64 := by rw [BitVec.add_assoc]; rfl
      have ha1330 : (sp + 0x12e8#64) + 0x48#64 = sp + 0x1330#64 := by rw [BitVec.add_assoc]; rfl
      have ha1360 : (sp + 0x12e8#64) + 0x78#64 = sp + 0x1360#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha1300, ha1318, ha1330, ha1360]
      forget_u64 (sp + 0x1360#64), u.epoch
      refine reaches_open_byteVec (sp + 0x12e8#64) u.es (by sep_frame; exact Entails.rfl)
        fun cap0 buf0 _ hcap0 _ _ => ?_
      sym_steps to 0x1de8; sym_branch hbeq0
      · exfalso; have := ofNat64_add_k_ne_zero hcap0 (k := 1) (by decide) (by decide); simp_all
      · let rbF : MachineRegs := { rb with x19 := BitVec.ofNat 64 cap0, sp := sp }
        refine step_opt_auth_1dec m sp calleeStack physAfter slotsAfter deallocSN rbF _ u.auth
          hpl hcode hdealloc hsp_al (by omega) rfl ?_
          (Carbon.sepConj_mono_right ctx (by sep_frame; exact Entails.rfl))
          (fun _rbAuth _hcsAuth => ?_)
        · exact {}
        have _hcsP : CalleeSavedPreserved rbF (patchCsRegs rbF _rbAuth) := cs_patched _hcsAuth
        rw [← callee_saved_regs_eq _hcsAuth]; clear _hcsAuth
        step_x19_vec rbF, (sp + 0x12e8#64), cap0, buf0, u.es, hcap0, 0x1e1c, 0x1e2c, 0x1e30
        rw [← Carbon.sepConj_assoc (regsOwn _), Carbon.sepConj_comm _ (ctx ∗ _),
          Carbon.sepConj_assoc ctx]
        refine step_ek_ct1_1e30 m sp calleeStack physAfter slotsAfter deallocSN rbF _ u.ek u.ct1
          hpl hcode hdealloc hsp_al (by omega) rfl _hcsP
          (Carbon.sepConj_mono_right ctx (by sep_frame; exact Entails.rfl))
          (fun _rbEkCt _hcsEkCt => ?_)
        have _hcsP2 : CalleeSavedPreserved rbF (patchCsRegs rbF _rbEkCt) := cs_patched _hcsEkCt
        rw [← callee_saved_regs_eq _hcsEkCt]; clear _hcsEkCt
        merge_at (sp + 0x12e8#64), (sp + 0x1300#64), 24, 48, 72
        merge_at (sp + 0x12e8#64), (sp + 0x1330#64), 72, 48, 120
        merge_at (sp + 0x12e8#64), (sp + 0x1360#64), 120, 8, 0x80
        exact join_drop (by sep_frame)
          (dropRegsInv_of_cs _hcsP2 rfl hinv.2.1 hinv.2.2) _hnext
  exact Reaches.mono_pre (by sep_perm)
    (finish_arm_1e58_tail m sp x23 calleeStack physAfter slotsAfter deallocSN rb0 _rbJoin optEnc
      hpl hctx hcode hdealloc hsp_al hstack hinvJ)

end LibsignalBinary.Proofs.Cli.SpqrSendStateDropArmsB
