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
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateDropBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf
import LibsignalBinary.Proofs.Cli.SpqrSendDropPb
import LibsignalBinary.Proofs.Cli.SpqrSendStateDropDec

/-!
# Per-Arm `V1State` Drop Continuations A (`Cli.SpqrSendStateDropArms`)

Proves per-arm `Reaches` continuations (`0x194c`, `0x1a3c`, `0x1b38`, `0x1ce8` -> `0x11fc`)
for `send_drop_state_18bc_ok` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendStateDropArms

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
  spqrSendCoinsAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn ProtoAuthenticatorOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  OptProtoAuthenticatorOwn OptPolyEncoderPBOwn OptPolyDecoderPBOwn
  UnchunkedEkSentPBOwn OptUnchunkedEkSentPBOwn
  UnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn
  UnchunkedHeaderReceivedPBOwn OptUnchunkedHeaderReceivedPBOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (
  DeallocOk freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok
  dropGlueFixedSpec_frameX16 dropGlueFixedSpec_frameX30
  cap_ofNat64_eq_zero_iff ofNat64_add_k_ne_zero
  callee_saved_regs_eq regs_with_sp
  patchCsRegs cs_patched cs_step1 cs_call0 cs_call1
  join_cs reaches_join_pc reaches_congr_pc
  reaches_open_byteVec reaches_forget_ptsTo
  reaches_forget_u64 reaches_forget_vecHdr24
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf (
  reaches_open_niche reaches_forget_niche_tail
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropPb (
  drop_opt_pb_poly_encoder_fixed_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateDropBase (
  ctx_send_code DropRegsInv dropRegsInv_of_step dropRegsInv_of_cs
  InnerDropPost11fc close_at_11fc reaches_merge_uninit_at
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateDropDec (
  merge_dec_mid finish_opt_poly_dec_1aa0 finish_opt_poly_dec_1b98 finish_opt_poly_dec_1d38
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueFixedSpec_frameX16 dropGlueFixedSpec_frameX30

attribute [local irreducible]
  RustVecU8Own OptPolyEncoderPBOwn OptPolyDecoderPBOwn

/-! ## 1. Local Join, Inline `Vec<u8>`, `x19`-Cached `Vec<u8>`, & `OptProtoAuthenticator` Macros -/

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

set_option hygiene false in
local macro "mk_step_opt_auth" thmName:ident "," authSpOff:num "," mkSpOff:num ","
    entryOff:num "," beqOff:num "," cbz1Off:num "," call1Off:num "," midOff:num ","
    cbz2Off:num "," call2Off:num "," doneOff:num : command =>
  `(command|
    set_option maxHeartbeats 400000 in
    private theorem $thmName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx P Rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
        (m : MallocngIface onExit pl) (sp : BitVec 64)
        (calleeStack physAfter slotsAfter deallocSN : Nat)
        (rbF rbCur : MachineRegs) (optAuth : Option ProtoAuthenticator)
        (hpl : CliSpqrSendPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
        (hdealloc : DeallocOk pl ctx m deallocSN)
        (hsp_al : sp.toNat % 16 = 0) (hstack : deallocSN ≤ calleeStack)
        (hsp_f : rbF.sp = sp) (hcs0 : CalleeSavedPreserved rbF rbCur)
        (hperm : P ⊢ ctx ∗ (regsOwn rbCur ∗ StackBelow sp calleeStack ∗
          OptProtoAuthenticatorOwn m.Block (sp + BitVec.ofNat 64 $authSpOff) .full optAuth ∗
          m.Heap physAfter slotsAfter ∗ Rest))
        (hcont : ∀ rbNext : MachineRegs, CalleeSavedPreserved rbF rbNext →
          Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + BitVec.ofNat 64 $doneOff)
            (ctx ∗ regsOwn rbNext ∗ StackBelow sp calleeStack ∗
              ptsToUninit (sp + BitVec.ofNat 64 $authSpOff) 48 ∗
              m.Heap physAfter slotsAfter ∗ Rest) post) :
        Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + BitVec.ofNat 64 $entryOff) P post := by
      refine Reaches.mono_pre hperm ?_
      have hsp_cur : rbCur.sp = sp := hcs0.sp_eq.trans hsp_f
      rw [regs_with_sp hsp_cur]
      let rbFrame : MachineRegs := { rbF with sp := sp }
      have hrbF_eq : rbFrame = rbF := (regs_with_sp hsp_f).symm
      have _hcsInit : CalleeSavedPreserved rbFrame { rbCur with sp := sp } := by
        rw [hrbF_eq, ← regs_with_sp hsp_cur]; exact hcs0
      join_at $doneOff, rbFrame =>
        rcases opt_cases optAuth with _hAuth | ⟨authVal, _hAuth⟩
        · rw [_hAuth]; dsimp only [OptProtoAuthenticatorOwn]
          refine reaches_open_niche (sp + BitVec.ofNat 64 $authSpOff) vecNoneNicheWord 40
            (by sep_frame; exact Entails.rfl) fun _ _ => ?_
          sym_steps to $doneOff; sym_bind_regs _rbAN
          forget_niche (sp + BitVec.ofNat 64 $authSpOff), vecNoneNicheWord, 48
          close_join_nocall rbFrame, _hnext
        · rw [_hAuth]; dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
          sym_open_inv as ⟨_hbndAuth⟩
          have ha_mk : (sp + BitVec.ofNat 64 $authSpOff) + 24#64 = sp + BitVec.ofNat 64 $mkSpOff := by
            rw [BitVec.add_assoc]; rfl
          rw [ha_mk]
          refine reaches_open_byteVec (sp + BitVec.ofNat 64 $authSpOff) authVal.rootKey
            (by sep_frame; exact Entails.rfl) fun cap_rk buf_rk _ hcap_rk _ _ => ?_
          sym_steps to $beqOff; sym_branch hbeq_a
          · exfalso
            have hne := ofNat64_add_k_ne_zero hcap_rk (k := 1) (by decide) (by decide)
            simp_all
          · join_at $midOff, rbFrame =>
              sym_steps to $cbz1Off; sym_branch hcbz_rk
              · have _hc0 : cap_rk = 0 := (cap_ofNat64_eq_zero_iff hcap_rk).mp hcbz_rk
                subst _hc0; simp only [ite_true]; sym_bind_regs _rbRK0
                forget_hdr24 (sp + BitVec.ofNat 64 $authSpOff); close_join_nocall rbFrame, _hnext
              · have hc_ne : cap_rk ≠ 0 := fun h0 => by subst h0; simp at hcbz_rk
                simp only [hc_ne, ite_false]
                have _hv1 : pl.veneerAt spqrSendCoinsAtom.id $call1Off = none :=
                  hpl.no_veneers spqrSendCoinsAtom.id $call1Off
                forget_pts buf_rk, authVal.rootKey.length, rfl
                merge_at buf_rk, (buf_rk + BitVec.ofNat 64 authVal.rootKey.length),
                  authVal.rootKey.length, (cap_rk - authVal.rootKey.length), cap_rk
                sym_steps to $call1Off
                sym_call (dealloc_no_refund_ok m buf_rk cap_rk physAfter slotsAfter deallocSN hdealloc)
                forget_hdr24 (sp + BitVec.ofNat 64 $authSpOff); close_join_call rbFrame, hcs, _hnext
            step_inline_vec rbFrame, (sp + BitVec.ofNat 64 $mkSpOff), authVal.macKey,
              $cbz2Off, $call2Off, $doneOff
            merge_at (sp + BitVec.ofNat 64 $authSpOff), (sp + BitVec.ofNat 64 $mkSpOff), 24, 24, 48
            close_join_nocall rbFrame, _hnext
      exact Reaches.mono_pre (by sep_perm)
        (hcont (patchCsRegs rbFrame _rbJoin) (hrbF_eq ▸ _hcsP)))

mk_step_opt_auth step_opt_auth_1958, 0x1318, 0x1330,
  0x1958, 0x1960, 0x1964, 0x1970, 0x1974, 0x1978, 0x1984, 0x1988
mk_step_opt_auth step_opt_auth_1a48, 0x1318, 0x1330,
  0x1a48, 0x1a50, 0x1a54, 0x1a60, 0x1a64, 0x1a68, 0x1a74, 0x1a78
mk_step_opt_auth step_opt_auth_1b44, 0x1300, 0x1318,
  0x1b44, 0x1b4c, 0x1b50, 0x1b5c, 0x1b60, 0x1b64, 0x1b70, 0x1b74
mk_step_opt_auth step_opt_auth_1cf4, 0x1300, 0x1318,
  0x1cf4, 0x1cfc, 0x1d00, 0x1d0c, 0x1d10, 0x1d14, 0x1d20, 0x1d24

set_option hygiene false in
local macro "call_opt_auth" thmName:ident "," rbFrame:ident : tactic =>
  `(tactic| (
    refine $thmName m sp calleeStack physAfter slotsAfter deallocSN $rbFrame _ _
      hpl hcode hdealloc hsp_al (by omega) rfl ?_
      (Carbon.sepConj_mono_right ctx (by sep_frame; exact Entails.rfl))
      (fun _rbAuth _hcsAuth => ?_)
    · exact {}
    have _hcsP : CalleeSavedPreserved $rbFrame (patchCsRegs $rbFrame _rbAuth) := cs_patched _hcsAuth
    rw [← callee_saved_regs_eq _hcsAuth]; clear _hcsAuth))

/-! ## 2. `0x68`-Byte `(Vec<u8>, Vec<u8>, Option<Authenticator>, u64)` Continuations (`0x194c`, `0x1a3c`) -/

/-- Shared option layout at `sp + 0x12e8` (`0x68` B) for JT indices `1` (`.keysSampled`) and
`3` (`.ct1Received`). -/
@[expose] def OptUc2VecAuthOwn (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (opt : Option (List (BitVec 8) × List (BitVec 8) × Option ProtoAuthenticator × BitVec 64)) :
    SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x68 ≤ 2 ^ 64 ∧ tail.length = 96⌝ ∗
      ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail
  | some (v0, v1, optAuth, epoch) =>
    ⌜ptr.toNat + 0x68 ≤ 2 ^ 64⌝ ∗
    SpqrByteVecOwn block ptr .full v0 ∗
    SpqrByteVecOwn block (ptr + 0x18#64) .full v1 ∗
    OptProtoAuthenticatorOwn block (ptr + 0x30#64) .full optAuth ∗
    ptsToU64 (ptr + 0x60#64) .full epoch

private theorem finish_arm_19b0_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sp x23 : BitVec 64) (calleeStack physAfter slotsAfter deallocSN : Nat)
    (rb0 rbJoin : MachineRegs) (optEnc : Option PolynomialEncoder)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (hsp_al : sp.toNat % 16 = 0) (_hsp_bnd : calleeStack ≤ sp.toNat)
    (hstack : 64 + deallocSN ≤ calleeStack)
    (hinvJ : DropRegsInv rb0 sp x23 rbJoin) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x19b0#64)
      (ctx ∗ regsOwn rbJoin ∗ StackBelow sp calleeStack ∗
        ptsToUninit (sp + 0x12e0#64) 8 ∗ ptsToUninit (sp + 0x12e8#64) 0x68 ∗
        OptPolyEncoderPBOwn m.Block (sp + 0x1350#64) .full optEnc ∗
        ptsToUninit (sp + 0x1388#64) 56 ∗ m.Heap physAfter slotsAfter)
      (InnerDropPost11fc pl m.Heap sp x23 calleeStack physAfter slotsAfter rb0) := by
  have _hv19bc : pl.veneerAt spqrSendCoinsAtom.id 0x19bc = none :=
    hpl.no_veneers spqrSendCoinsAtom.id 0x19bc
  rw [regs_with_sp hinvJ.1]
  sym_steps to 0x19bc
  sym_call (drop_opt_pb_poly_encoder_fixed_ok m (sp + 0x1350#64) optEnc physAfter slotsAfter
    deallocSN hpl hctx hdealloc)
  rw [callee_saved_regs_eq hcs]
  have hinv1 : DropRegsInv rb0 sp x23 rb_ret :=
    dropRegsInv_of_cs hcs rfl hinvJ.2.1 hinvJ.2.2
  rw [regs_with_sp hinv1.1]
  sym_steps to 0x11fc; sym_bind_regs rbEnd
  merge_at (sp + 0x12e0#64), (sp + 0x12e8#64), 8, 0x68, 0x70
  merge_at (sp + 0x12e0#64), (sp + 0x1350#64), 0x70, 0x38, 0xa8
  merge_at (sp + 0x12e0#64), (sp + 0x1388#64), 0xa8, 56, 0xe0
  exact close_at_11fc ctx rbEnd (dropRegsInv_of_step hinv1) (by sep_perm)

set_option maxHeartbeats 400000 in
theorem finish_arm_194c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sp x23 : BitVec 64) (calleeStack physAfter slotsAfter deallocSN : Nat)
    (rb0 rb : MachineRegs)
    (optUc : Option (List (BitVec 8) × List (BitVec 8) × Option ProtoAuthenticator × BitVec 64))
    (optEnc : Option PolynomialEncoder)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (hsp_al : sp.toNat % 16 = 0) (_hsp_bnd : calleeStack ≤ sp.toNat)
    (hstack : 64 + deallocSN ≤ calleeStack)
    (hinv : DropRegsInv rb0 sp x23 rb) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x194c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗
        ptsToUninit (sp + 0x12e0#64) 8 ∗
        OptUc2VecAuthOwn m.Block (sp + 0x12e8#64) optUc ∗
        OptPolyEncoderPBOwn m.Block (sp + 0x1350#64) .full optEnc ∗
        ptsToUninit (sp + 0x1388#64) 56 ∗
        m.Heap physAfter slotsAfter)
      (InnerDropPost11fc pl m.Heap sp x23 calleeStack physAfter slotsAfter rb0) := by
  have hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl := ctx_send_code hctx
  rw [regs_with_sp hinv.1]
  join_drop_at 0x19b0 =>
    rcases opt_cases optUc with _hUc | ⟨⟨v0, v1, optAuth, epoch⟩, _hUc⟩
    · rw [_hUc]; dsimp only [OptUc2VecAuthOwn]
      refine reaches_open_niche (sp + 0x12e8#64) vecNoneNicheWord 96
        (by sep_frame; exact Entails.rfl) fun _ _ => ?_
      sym_steps to 0x19b0; sym_bind_regs _rbN
      forget_niche (sp + 0x12e8#64), vecNoneNicheWord, 0x68
      exact join_drop (by sep_frame; exact Entails.rfl) (dropRegsInv_of_step hinv) _hnext
    · rw [_hUc]; dsimp only [OptUc2VecAuthOwn]; sym_open_inv as ⟨_hbnd68⟩
      have ha1300 : (sp + 0x12e8#64) + 0x18#64 = sp + 0x1300#64 := by rw [BitVec.add_assoc]; rfl
      have ha1318 : (sp + 0x12e8#64) + 0x30#64 = sp + 0x1318#64 := by rw [BitVec.add_assoc]; rfl
      have ha1348 : (sp + 0x12e8#64) + 0x60#64 = sp + 0x1348#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha1300, ha1318, ha1348]
      forget_u64 (sp + 0x1348#64), epoch
      refine reaches_open_byteVec (sp + 0x12e8#64) v0 (by sep_frame; exact Entails.rfl)
        fun cap0 buf0 _ hcap0 _ _ => ?_
      sym_steps to 0x1954; sym_branch hbeq0
      · exfalso
        have hne := ofNat64_add_k_ne_zero hcap0 (k := 1) (by decide) (by decide)
        simp_all
      · let rbF : MachineRegs := { rb with x19 := BitVec.ofNat 64 cap0, sp := sp }
        call_opt_auth step_opt_auth_1958, rbF
        step_x19_vec rbF, (sp + 0x12e8#64), cap0, buf0, v0, hcap0, 0x1988, 0x1998, 0x199c
        step_inline_vec rbF, (sp + 0x1300#64), v1, 0x19a0, 0x19ac, 0x19b0
        merge_at (sp + 0x12e8#64), (sp + 0x1300#64), 24, 24, 48
        merge_at (sp + 0x12e8#64), (sp + 0x1318#64), 48, 48, 96
        merge_at (sp + 0x12e8#64), (sp + 0x1348#64), 96, 8, 0x68
        exact join_drop (by sep_frame)
          (dropRegsInv_of_cs _hcsP rfl hinv.2.1 hinv.2.2) _hnext
  exact Reaches.mono_pre (by sep_perm)
    (finish_arm_19b0_tail m sp x23 calleeStack physAfter slotsAfter deallocSN rb0 _rbJoin optEnc
      hpl hctx hcode hdealloc hsp_al _hsp_bnd hstack hinvJ)

set_option maxHeartbeats 400000 in
theorem finish_arm_1a3c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sp x23 : BitVec 64) (calleeStack physAfter slotsAfter deallocSN : Nat)
    (rb0 rb : MachineRegs)
    (optUc : Option V1State.Unchunked.EkSentCt1Received)
    (optDec : Option PolynomialDecoder)
    (hpl : CliSpqrSendPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (hsp_al : sp.toNat % 16 = 0) (hsp_bnd : calleeStack ≤ sp.toNat)
    (hstack : deallocSN ≤ calleeStack)
    (hinv : DropRegsInv rb0 sp x23 rb) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1a3c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗
        ptsToUninit (sp + 0x12e0#64) 8 ∗
        OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (sp + 0x12e8#64) .full optUc ∗
        OptPolyDecoderPBOwn m.Block (sp + 0x1350#64) .full optDec ∗
        ptsToUninit (sp + 0x1378#64) 0x48 ∗
        m.Heap physAfter slotsAfter)
      (InnerDropPost11fc pl m.Heap sp x23 calleeStack physAfter slotsAfter rb0) := by
  rw [regs_with_sp hinv.1]
  join_drop_at 0x1aa0 =>
    rcases opt_cases optUc with _hUc | ⟨u, _hUc⟩
    · rw [_hUc]; dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]
      refine reaches_open_niche (sp + 0x12e8#64) vecNoneNicheWord 96
        (by sep_frame; exact Entails.rfl) fun _ _ => ?_
      sym_steps to 0x1aa0; sym_bind_regs _rbN
      forget_niche (sp + 0x12e8#64), vecNoneNicheWord, 0x68
      exact join_drop (by sep_frame; exact Entails.rfl) (dropRegsInv_of_step hinv) _hnext
    · rw [_hUc]; dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn]
      sym_open_inv as ⟨_hbnd68⟩
      have ha1300 : (sp + 0x12e8#64) + 0x18#64 = sp + 0x1300#64 := by rw [BitVec.add_assoc]; rfl
      have ha1318 : (sp + 0x12e8#64) + 0x30#64 = sp + 0x1318#64 := by rw [BitVec.add_assoc]; rfl
      have ha1348 : (sp + 0x12e8#64) + 0x60#64 = sp + 0x1348#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha1300, ha1318, ha1348]
      forget_u64 (sp + 0x1348#64), u.epoch
      refine reaches_open_byteVec (sp + 0x12e8#64) u.dk (by sep_frame; exact Entails.rfl)
        fun cap0 buf0 _ hcap0 _ _ => ?_
      sym_steps to 0x1a44; sym_branch hbeq0
      · exfalso
        have hne := ofNat64_add_k_ne_zero hcap0 (k := 1) (by decide) (by decide)
        simp_all
      · let rbF : MachineRegs := { rb with x19 := BitVec.ofNat 64 cap0, sp := sp }
        call_opt_auth step_opt_auth_1a48, rbF
        step_x19_vec rbF, (sp + 0x12e8#64), cap0, buf0, u.dk, hcap0, 0x1a78, 0x1a88, 0x1a8c
        step_inline_vec rbF, (sp + 0x1300#64), u.ct1, 0x1a90, 0x1a9c, 0x1aa0
        merge_at (sp + 0x12e8#64), (sp + 0x1300#64), 24, 24, 48
        merge_at (sp + 0x12e8#64), (sp + 0x1318#64), 48, 48, 96
        merge_at (sp + 0x12e8#64), (sp + 0x1348#64), 96, 8, 0x68
        exact join_drop (by sep_frame)
          (dropRegsInv_of_cs _hcsP rfl hinv.2.1 hinv.2.2) _hnext
  merge_at (sp + 0x12e0#64), (sp + 0x12e8#64), 8, 0x68, 0x70
  refine Reaches.mono_pre (by sep_perm)
    (finish_opt_poly_dec_1aa0 m sp x23 calleeStack physAfter slotsAfter deallocSN
      rb0 _rbJoin optDec hpl hcode hdealloc hsp_al hsp_bnd hstack hinvJ
      (merge_dec_mid sp 0x70 0x1350 0x1378 0x48))

/-! ## 3. `0x50`-Byte `(Vec<u8>, Option<Authenticator>, u64)` Continuations (`0x1b38`, `0x1ce8`) -/

set_option maxHeartbeats 400000 in
theorem finish_arm_1b38 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sp x23 : BitVec 64) (calleeStack physAfter slotsAfter deallocSN : Nat)
    (rb0 rb : MachineRegs)
    (optUc : Option V1State.Unchunked.EkSent)
    (optEnc : Option PolynomialEncoder)
    (optDec : Option PolynomialDecoder)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (hsp_al : sp.toNat % 16 = 0) (hsp_bnd : calleeStack ≤ sp.toNat)
    (hstack : 64 + deallocSN ≤ calleeStack)
    (hinv : DropRegsInv rb0 sp x23 rb) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1b38#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗
        ptsToUninit (sp + 0x12e0#64) 8 ∗
        OptUnchunkedEkSentPBOwn m.Block (sp + 0x12e8#64) .full optUc ∗
        OptPolyEncoderPBOwn m.Block (sp + 0x1338#64) .full optEnc ∗
        OptPolyDecoderPBOwn m.Block (sp + 0x1370#64) .full optDec ∗
        ptsToUninit (sp + 0x1398#64) 0x28 ∗
        m.Heap physAfter slotsAfter)
      (InnerDropPost11fc pl m.Heap sp x23 calleeStack physAfter slotsAfter rb0) := by
  have hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl := ctx_send_code hctx
  have _hv1b94 : pl.veneerAt spqrSendCoinsAtom.id 0x1b94 = none :=
    hpl.no_veneers spqrSendCoinsAtom.id 0x1b94
  rw [regs_with_sp hinv.1]
  join_drop_at 0x1b88 =>
    rcases opt_cases optUc with _hUc | ⟨u, _hUc⟩
    · rw [_hUc]; dsimp only [OptUnchunkedEkSentPBOwn]
      refine reaches_open_niche (sp + 0x12e8#64) vecNoneNicheWord 72
        (by sep_frame; exact Entails.rfl) fun _ _ => ?_
      sym_steps to 0x1b88; sym_bind_regs _rbN
      forget_niche (sp + 0x12e8#64), vecNoneNicheWord, 0x50
      exact join_drop (by sep_frame; exact Entails.rfl) (dropRegsInv_of_step hinv) _hnext
    · rw [_hUc]; dsimp only [OptUnchunkedEkSentPBOwn, UnchunkedEkSentPBOwn]
      sym_open_inv as ⟨_hbnd50⟩
      have ha1300 : (sp + 0x12e8#64) + 0x18#64 = sp + 0x1300#64 := by rw [BitVec.add_assoc]; rfl
      have ha1330 : (sp + 0x12e8#64) + 0x48#64 = sp + 0x1330#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha1300, ha1330]
      forget_u64 (sp + 0x1330#64), u.epoch
      refine reaches_open_byteVec (sp + 0x12e8#64) u.dk (by sep_frame; exact Entails.rfl)
        fun cap0 buf0 _ hcap0 _ _ => ?_
      sym_steps to 0x1b40; sym_branch hbeq0
      · exfalso
        have hne := ofNat64_add_k_ne_zero hcap0 (k := 1) (by decide) (by decide)
        simp_all
      · let rbF : MachineRegs := { rb with x19 := BitVec.ofNat 64 cap0, sp := sp }
        call_opt_auth step_opt_auth_1b44, rbF
        step_x19_vec rbF, (sp + 0x12e8#64), cap0, buf0, u.dk, hcap0, 0x1b74, 0x1b84, 0x1b88
        merge_at (sp + 0x12e8#64), (sp + 0x1300#64), 24, 48, 72
        merge_at (sp + 0x12e8#64), (sp + 0x1330#64), 72, 8, 0x50
        exact join_drop (by sep_frame)
          (dropRegsInv_of_cs _hcsP rfl hinv.2.1 hinv.2.2) _hnext
  rw [Carbon.sepConj_comm (regsOwn _), ← Carbon.sepConj_assoc,
    Carbon.sepConj_comm _ ctx, Carbon.sepConj_assoc, regs_with_sp hinvJ.1]
  sym_steps to 0x1b94
  sym_call (drop_opt_pb_poly_encoder_fixed_ok m (sp + 0x1338#64) optEnc physAfter slotsAfter
    deallocSN hpl hctx hdealloc)
  rw [callee_saved_regs_eq hcs]
  have hinv1 : DropRegsInv rb0 sp x23 rb_ret :=
    dropRegsInv_of_cs hcs rfl hinvJ.2.1 hinvJ.2.2
  merge_at (sp + 0x12e0#64), (sp + 0x12e8#64), 8, 0x50, 0x58
  merge_at (sp + 0x12e0#64), (sp + 0x1338#64), 0x58, 0x38, 0x90
  refine Reaches.mono_pre (by sep_perm)
    (finish_opt_poly_dec_1b98 m sp x23 calleeStack physAfter slotsAfter deallocSN
      rb0 rb_ret optDec hpl hcode hdealloc hsp_al hsp_bnd (by omega) hinv1
      (merge_dec_mid sp 0x90 0x1370 0x1398 0x28))

set_option maxHeartbeats 400000 in
theorem finish_arm_1ce8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sp x23 : BitVec 64) (calleeStack physAfter slotsAfter deallocSN : Nat)
    (rb0 rb : MachineRegs)
    (optUc : Option V1State.Unchunked.HeaderReceived)
    (optDec : Option PolynomialDecoder)
    (hpl : CliSpqrSendPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (hsp_al : sp.toNat % 16 = 0) (hsp_bnd : calleeStack ≤ sp.toNat)
    (hstack : deallocSN ≤ calleeStack)
    (hinv : DropRegsInv rb0 sp x23 rb) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1ce8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗
        ptsToUninit (sp + 0x12e0#64) 8 ∗
        OptUnchunkedHeaderReceivedPBOwn m.Block (sp + 0x12e8#64) .full optUc ∗
        OptPolyDecoderPBOwn m.Block (sp + 0x1338#64) .full optDec ∗
        ptsToUninit (sp + 0x1360#64) 0x60 ∗
        m.Heap physAfter slotsAfter)
      (InnerDropPost11fc pl m.Heap sp x23 calleeStack physAfter slotsAfter rb0) := by
  rw [regs_with_sp hinv.1]
  join_drop_at 0x1d38 =>
    rcases opt_cases optUc with _hUc | ⟨u, _hUc⟩
    · rw [_hUc]; dsimp only [OptUnchunkedHeaderReceivedPBOwn]
      refine reaches_open_niche (sp + 0x12e8#64) vecNoneNicheWord 72
        (by sep_frame; exact Entails.rfl) fun _ _ => ?_
      sym_steps to 0x1d38; sym_bind_regs _rbN
      forget_niche (sp + 0x12e8#64), vecNoneNicheWord, 0x50
      exact join_drop (by sep_frame; exact Entails.rfl) (dropRegsInv_of_step hinv) _hnext
    · rw [_hUc]; dsimp only [OptUnchunkedHeaderReceivedPBOwn, UnchunkedHeaderReceivedPBOwn]
      sym_open_inv as ⟨_hbnd50⟩
      have ha1300 : (sp + 0x12e8#64) + 0x18#64 = sp + 0x1300#64 := by rw [BitVec.add_assoc]; rfl
      have ha1330 : (sp + 0x12e8#64) + 0x48#64 = sp + 0x1330#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha1300, ha1330]
      forget_u64 (sp + 0x1330#64), u.epoch
      refine reaches_open_byteVec (sp + 0x12e8#64) u.hdr (by sep_frame; exact Entails.rfl)
        fun cap0 buf0 _ hcap0 _ _ => ?_
      sym_steps to 0x1cf0; sym_branch hbeq0
      · exfalso
        have hne := ofNat64_add_k_ne_zero hcap0 (k := 1) (by decide) (by decide)
        simp_all
      · let rbF : MachineRegs := { rb with x19 := BitVec.ofNat 64 cap0, sp := sp }
        call_opt_auth step_opt_auth_1cf4, rbF
        step_x19_vec rbF, (sp + 0x12e8#64), cap0, buf0, u.hdr, hcap0, 0x1d24, 0x1d34, 0x1d38
        merge_at (sp + 0x12e8#64), (sp + 0x1300#64), 24, 48, 72
        merge_at (sp + 0x12e8#64), (sp + 0x1330#64), 72, 8, 0x50
        exact join_drop (by sep_frame)
          (dropRegsInv_of_cs _hcsP rfl hinv.2.1 hinv.2.2) _hnext
  merge_at (sp + 0x12e0#64), (sp + 0x12e8#64), 8, 0x50, 0x58
  refine Reaches.mono_pre (by sep_perm)
    (finish_opt_poly_dec_1d38 m sp x23 calleeStack physAfter slotsAfter deallocSN
      rb0 _rbJoin optDec hpl hcode hdealloc hsp_al hsp_bnd hstack hinvJ
      (merge_dec_mid sp 0x58 0x1338 0x1360 0x60))

end LibsignalBinary.Proofs.Cli.SpqrSendStateDropArms
