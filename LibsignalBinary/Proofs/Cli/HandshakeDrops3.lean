/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.HandshakeDrops2

/-!
# `libsignal_cli_handshake` `drop_glue<SessionStructure>` Contract (`Cli.HandshakeDrops3`)

Proves `0-sorry` `AbiCallOk` contract for `handshakeDropGlueSessionStructureAtom`
(`0x258454`, `69i`) parameterized directly over `CliHrmPlacement` and `CliHrmLoadedCtx` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDrops3

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches ReachesAt
  emp_sepConj sepConj_assoc sepConj_mono_left bupd_frame_r
  ptsTo_append ptsTo_uninit_of_full
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own vecNoneNicheWord
  VecProtoMessageKeyOwn OptProtoChainKeyOwn ProtoChainData ProtoChainOwn
  ProtoChainSliceOwn VecProtoChainOwn OptProtoChainOwn
  ProtoPendingPreKeyData OptPendingPreKeyOwn ProtoPendingKyberData OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  CliStoresDropPlacement dealloc_no_refund_in_runtime_ctx reaches_bind_framed
  reaches_finish_tail_dealloc reaches_forget_vecHdr24 reaches_forget_vec_data
  reaches_forget_niche_tail reaches_forget_u32_pad4 reaches_merge_uninit
  ofNat64_eq_zero_iff ofNat64_sub_one CsAboveX22 CsAboveX19
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDropGlueSessionStructureAtom hrm_ctx_drop_sess
)
open LibsignalBinary.Proofs.Cli.HandshakeDrops2 (
  slt_one_eq_true_iff ofNat64_add_one_ne_zero mul104_bv_eq
  dropGlueChainSpec_frameX16 dropGlueChainSpec_frameX30
  handshake_drop_glue_chain_hrm_ok
)

attribute [local simp]
  LibsignalBinary.Proofs.Cli.StoresDrop1.freeBlockNoRefundSpec_frameX16
  LibsignalBinary.Proofs.Cli.StoresDrop1.freeBlockNoRefundSpec_frameX30
  dropGlueChainSpec_frameX16 dropGlueChainSpec_frameX30

local macro "prove_cs" : tactic => `(tactic|
  (try dsimp only [CsAboveX22, CsAboveX19] at *
   repeat cases ‹CalleeSavedPreserved _ _›
   try dsimp only at *
   refine { x19_eq := ?_, x20_eq := ?_, x21_eq := ?_, x22_eq := ?_, x23_eq := ?_,
            x24_eq := ?_, x25_eq := ?_, x26_eq := ?_, x27_eq := ?_, x28_eq := ?_,
            x29_eq := ?_, sp_eq := ?_, d8_eq := ?_, d9_eq := ?_, d10_eq := ?_,
            d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;>
   first
   | rfl
   | assumption
   | exact Eq.trans ‹_› ‹_›
   | exact Eq.trans ‹_› (Eq.trans ‹_› ‹_›)
   | exact Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› ‹_›))
   | exact Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› ‹_›)))
   | simp only [Carbon.word64OfBytesLE_leBytes64, Carbon.word64OfBytesLE_append_leBytes64_zero,
       Carbon.word64OfBytesLE_append_leBytes64_eight, BitVec.sub_add_cancel]))

local macro "unpack_cs" h:ident : tactic => `(tactic|
  (dsimp only [CsAboveX22, CsAboveX19] at $h:ident;
   rcases $h:ident with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩))

set_option hygiene false in
local macro "drop_vec_cbz_step" atom:ident callOff:num nextOff:num vecPtr:term : tactic => `(tactic| {
  try sym_steps
  sym_branch hcbz
  · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz
    subst hc0; simp only [↓reduceIte]
    refine reaches_forget_vecHdr24 $vecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
  · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz
    simp only [hc_ne, ↓reduceIte]
    refine reaches_forget_vec_data bufPtr cap _ (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
    have hven := hsd_pl.no_veneers (Carbon.ObjLink.CodeAtom.id $atom) $callOff
    sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufPtr cap pa sa hsd_pl hrt hm)
    try sym_steps to $nextOff
    refine reaches_forget_vecHdr24 $vecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs })

set_option hygiene false in
local macro "drop_vec_slt_step" atom:ident callOff:num nextOff:num vecPtr:term : tactic => `(tactic| {
  try sym_steps
  sym_branch hlt
  · have hc0 : cap = 0 := (slt_one_eq_true_iff (by omega)).mp hlt
    subst hc0; simp only [↓reduceIte]
    refine reaches_forget_vecHdr24 $vecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
  · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp [BitVec.slt] at hlt
    simp only [hc_ne, ↓reduceIte]
    refine reaches_forget_vec_data bufPtr cap _ (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
    have hven := hsd_pl.no_veneers (Carbon.ObjLink.CodeAtom.id $atom) $callOff
    sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufPtr cap pa sa hsd_pl hrt hm)
    try sym_steps to $nextOff
    refine reaches_forget_vecHdr24 $vecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs })

set_option hygiene false in
local macro "seq_vec_cbz" "(" atom:ident "," callOff:num "," off2:num "," spE:term "," stCap:term "," vecPtr:term "," bs:term "," inv:term ")" : tactic => `(tactic|
  refine reaches_bind_framed (nextPc := pl.atomAddr (Carbon.ObjLink.CodeAtom.id $atom) + BitVec.ofNat 64 $off2)
    (A := ctx ∗ regsOwn _ ∗ StackBelow $spE $stCap ∗ RustVecU8Own m.Block $vecPtr .full $bs ∗ m.Heap pa sa)
    (Q := ∃ₛ r : MachineRegs, ⌜$inv r⌝ ∗ regsOwn r ∗ StackBelow $spE $stCap ∗ ptsToUninit $vecPtr 24 ∗ m.Heap pa sa)
    (by sep_frame; exact Entails.rfl)
    (by unfold ReachesAt; sym_open_inv [RustVecU8Own]; drop_vec_cbz_step $atom $callOff $off2 $vecPtr)
    ?_)

set_option hygiene false in
local macro "seq_vec_slt" "(" atom:ident "," callOff:num "," off2:num "," spE:term "," stCap:term "," vecPtr:term "," bs:term "," inv:term ")" : tactic => `(tactic|
  refine reaches_bind_framed (nextPc := pl.atomAddr (Carbon.ObjLink.CodeAtom.id $atom) + BitVec.ofNat 64 $off2)
    (A := ctx ∗ regsOwn _ ∗ StackBelow $spE $stCap ∗ RustVecU8Own m.Block $vecPtr .full $bs ∗ m.Heap pa sa)
    (Q := ∃ₛ r : MachineRegs, ⌜$inv r⌝ ∗ regsOwn r ∗ StackBelow $spE $stCap ∗ ptsToUninit $vecPtr 24 ∗ m.Heap pa sa)
    (by sep_frame; exact Entails.rfl)
    (by unfold ReachesAt; sym_open_inv [RustVecU8Own]; drop_vec_slt_step $atom $callOff $off2 $vecPtr)
    ?_)

private theorem uninit_of_ppk_tail_raw (p : BitVec 64) (tag : BitVec 32) {pad4 padEnd : List (BitVec 8)}
    (ts : BitVec 64) (spkId : BitVec 32) (hpad4 : pad4.length = 4) (hpadEnd : padEnd.length = 4) :
    (ptsToU32 (p + 24#64) .full tag ∗ ptsTo (p + 28#64) .full pad4 ∗
      ptsToU64 (p + 32#64) .full ts ∗ ptsToU32 (p + 40#64) .full spkId ∗ ptsTo (p + 44#64) .full padEnd) ⊢
      |==> ptsToUninit (p + 24#64) 24 := by
  have h1 : (ptsToU32 (p + 40#64) .full spkId ∗ ptsTo (p + 44#64) .full padEnd) =
      ptsTo (p + 40#64) .full (leBytes32 spkId ++ padEnd) := by
    have h := ptsTo_append (addr := p + 40#64) (dq := .full) (bs1 := leBytes32 spkId) (bs2 := padEnd)
      (by simp [hpadEnd])
    rw [show (leBytes32 spkId).length = 4 by simp, show (p + 40#64) + 4#64 = p + 44#64 by bv_omega] at h
    exact h.symm
  have h2 : (ptsToU64 (p + 32#64) .full ts ∗ ptsTo (p + 40#64) .full (leBytes32 spkId ++ padEnd)) =
      ptsTo (p + 32#64) .full (leBytes64 ts ++ (leBytes32 spkId ++ padEnd)) := by
    have h := ptsTo_append (addr := p + 32#64) (dq := .full) (bs1 := leBytes64 ts)
      (bs2 := leBytes32 spkId ++ padEnd) (by simp [hpadEnd])
    rw [show (leBytes64 ts).length = 8 by simp, show (p + 32#64) + 8#64 = p + 40#64 by bv_omega] at h
    exact h.symm
  have h0 : (ptsToU32 (p + 24#64) .full tag ∗ ptsTo (p + 28#64) .full pad4) =
      ptsTo (p + 24#64) .full (leBytes32 tag ++ pad4) := by
    have h := ptsTo_append (addr := p + 24#64) (dq := .full) (bs1 := leBytes32 tag) (bs2 := pad4)
      (by simp [hpad4])
    rw [show (leBytes32 tag).length = 4 by simp, show (p + 24#64) + 4#64 = p + 28#64 by bv_omega] at h
    exact h.symm
  have h3 : (ptsTo (p + 24#64) .full (leBytes32 tag ++ pad4) ∗
      ptsTo (p + 32#64) .full (leBytes64 ts ++ (leBytes32 spkId ++ padEnd))) =
      ptsTo (p + 24#64) .full ((leBytes32 tag ++ pad4) ++ (leBytes64 ts ++ (leBytes32 spkId ++ padEnd))) := by
    have h := ptsTo_append (addr := p + 24#64) (dq := .full) (bs1 := leBytes32 tag ++ pad4)
      (bs2 := leBytes64 ts ++ (leBytes32 spkId ++ padEnd)) (by simp [hpad4, hpadEnd])
    rw [show (leBytes32 tag ++ pad4).length = 8 by simp [hpad4],
      show (p + 24#64) + 8#64 = p + 32#64 by bv_omega] at h
    exact h.symm
  rw [← sepConj_assoc (ptsToU32 _ _ _), h1, h2, h0, h3]
  exact (show ((leBytes32 tag ++ pad4) ++ (leBytes64 ts ++ (leBytes32 spkId ++ padEnd))).length = 24 by
    simp [hpad4, hpadEnd]) ▸ ptsTo_uninit_of_full (p + 24#64) _

private theorem uninit_of_ppk_tail_none (p : BitVec 64) {padEnd : List (BitVec 8)}
    (ts : BitVec 64) (spkId : BitVec 32) (hpadEnd : padEnd.length = 4) :
    ((∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗ ptsToU32 (p + 24#64) .full 0#32 ∗ ptsTo (p + 28#64) .full padId) ∗
      ptsToU64 (p + 32#64) .full ts ∗ ptsToU32 (p + 40#64) .full spkId ∗ ptsTo (p + 44#64) .full padEnd) ⊢
      |==> ptsToUninit (p + 24#64) 24 := by
  rw [Carbon.sepExists_sepConj_left]; refine Carbon.sepExists_elim fun padId => ?_
  rw [sepConj_assoc, sepConj_assoc]; refine Carbon.pure_sepConj_elim_left fun hpad4 => ?_
  exact uninit_of_ppk_tail_raw p 0#32 ts spkId hpad4 hpadEnd

private theorem uninit_of_ppk_tail_some (p : BitVec 64) (id : BitVec 32) {padEnd : List (BitVec 8)}
    (ts : BitVec 64) (spkId : BitVec 32) (hpadEnd : padEnd.length = 4) :
    (ptsToU32 (p + 24#64) .full 1#32 ∗ ptsToU32 (p + 28#64) .full id ∗
      ptsToU64 (p + 32#64) .full ts ∗ ptsToU32 (p + 40#64) .full spkId ∗
      ptsTo (p + 44#64) .full padEnd) ⊢ |==> ptsToUninit (p + 24#64) 24 :=
  uninit_of_ppk_tail_raw p 1#32 ts spkId (by simp) hpadEnd

private theorem uninit_of_four_u32 (p : BitVec 64) (v0 v1 v2 v3 : BitVec 32) :
    (ptsToU32 p .full v0 ∗ ptsToU32 (p + 4#64) .full v1 ∗ ptsToU32 (p + 8#64) .full v2 ∗
      ptsToU32 (p + 12#64) .full v3) ⊢ |==> ptsToUninit p 16 := by
  have ha : (ptsToU32 (p + 8#64) .full v2 ∗ ptsToU32 (p + 12#64) .full v3) =
      ptsTo (p + 8#64) .full (leBytes32 v2 ++ leBytes32 v3) := by
    have h := ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := leBytes32 v2) (bs2 := leBytes32 v3)
      (by simp)
    rw [show (leBytes32 v2).length = 4 by simp, show (p + 8#64) + 4#64 = p + 12#64 by bv_omega] at h
    exact h.symm
  have hb : (ptsToU32 (p + 4#64) .full v1 ∗ ptsTo (p + 8#64) .full (leBytes32 v2 ++ leBytes32 v3)) =
      ptsTo (p + 4#64) .full (leBytes32 v1 ++ (leBytes32 v2 ++ leBytes32 v3)) := by
    have h := ptsTo_append (addr := p + 4#64) (dq := .full) (bs1 := leBytes32 v1)
      (bs2 := leBytes32 v2 ++ leBytes32 v3) (by simp)
    rw [show (leBytes32 v1).length = 4 by simp, show (p + 4#64) + 4#64 = p + 8#64 by bv_omega] at h
    exact h.symm
  have hc : (ptsToU32 p .full v0 ∗ ptsTo (p + 4#64) .full (leBytes32 v1 ++ (leBytes32 v2 ++ leBytes32 v3))) =
      ptsTo p .full (leBytes32 v0 ++ (leBytes32 v1 ++ (leBytes32 v2 ++ leBytes32 v3))) := by
    have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 v0)
      (bs2 := leBytes32 v1 ++ (leBytes32 v2 ++ leBytes32 v3)) (by simp)
    rw [show (leBytes32 v0).length = 4 by simp] at h
    exact h.symm
  rw [ha, hb, hc]
  exact (show (leBytes32 v0 ++ (leBytes32 v1 ++ (leBytes32 v2 ++ leBytes32 v3))).length = 16 by simp) ▸
    ptsTo_uninit_of_full p _

private theorem hs_drop_chain_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeDropGlueSessionStructureAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spFrame : BitVec 64) (rb0 : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0)
    (x19v x20v : BitVec 64) :
    ∀ (ch : ProtoChainData) (rest : List ProtoChainData) (elemPtr : BitVec 64) (rb : MachineRegs),
      (ch :: rest).length < 2 ^ 63 →
      elemPtr.toNat + 104 * (ch :: rest).length ≤ 2 ^ 64 →
      rb.sp = spFrame → rb.x19 = x19v → rb.x20 = x20v →
      rb.x21 = elemPtr → rb.x22 = BitVec.ofNat 64 (ch :: rest).length →
      CsAboveX22 rb0 rb →
      ReachesAt onExit (pl.atomAddr handshakeDropGlueSessionStructureAtom.id + 0x70#64)
        (pl.atomAddr handshakeDropGlueSessionStructureAtom.id + 0x84#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame (80 + m.freeStackNeed) ∗
          ProtoChainSliceOwn m.Block elemPtr .full (ch :: rest) ∗ m.Heap pa sa)
        (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = x19v ∧ rb'.x20 = x20v ∧ CsAboveX22 rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spFrame (80 + m.freeStackNeed) ∗
          ptsToUninit elemPtr (104 * (ch :: rest).length) ∗ m.Heap pa sa)
  | ch, rest, elemPtr, rb, hlen, hbnd, hsp, hx19, hx20, hx21, hx22, hcs0 => by
    have hven74 := hpl.no_veneers handshakeDropGlueSessionStructureAtom.id 0x74
    have hch_ok := handshake_drop_glue_chain_hrm_ok m elemPtr ch pa sa hpl hctx hrt hm
    unfold ReachesAt; dsimp only [ProtoChainSliceOwn]
    have hr0 : rb = { rb with sp := spFrame, x19 := x19v, x20 := x20v, x21 := elemPtr, x22 := BitVec.ofNat 64 (ch :: rest).length } := by
      cases rb; subst hsp hx19 hx20 hx21 hx22; rfl
    rw [hr0]
    sym_steps
    sym_call hch_ok
    cases rest with
    | nil =>
      simp only [List.length_singleton, ProtoChainSliceOwn, Nat.mul_one]
      sym_steps to 0x84; sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
    | cons ch2 rest2 =>
      sym_steps to 0x80; sym_branch hbne
      · have hsub := ofNat64_sub_one (n := (ch :: ch2 :: rest2).length) (by simp) hlen
        have hbnd' : (elemPtr + 104#64).toNat + 104 * (ch2 :: rest2).length ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, show (104#64 : BitVec 64).toNat = 104 from rfl,
            Nat.mod_eq_of_lt (by simp only [List.length_cons] at hbnd; omega)]
          simp only [List.length_cons] at hbnd ⊢; omega
        sym_bind_regs rbNext
        have hcs_ret := ‹CalleeSavedPreserved _ rb_ret›
        have hih := hs_drop_chain_loop m pa sa hpl hctx hcode hrt hm spFrame rb0 hsp_al x19v x20v
          ch2 rest2 (elemPtr + 104#64) rbNext (by simp only [List.length_cons] at hlen ⊢; omega)
          hbnd' rfl rfl rfl rfl (by dsimp [rbNext]; simpa [List.length_cons] using hsub) (by prove_cs)
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hih ?_
        sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩
        refine reaches_merge_uninit elemPtr 104 (104 * (ch2 :: rest2).length)
          (by simp only [List.length_cons] at hbnd ⊢; omega) (by sep_frame; exact Entails.rfl) ?_
        rw [show 104 + 104 * (ch2 :: rest2).length = 104 * (ch :: ch2 :: rest2).length by
          simp only [List.length_cons]; omega]
        sym_pack_post [rb']
      · exfalso
        simp only [bne_eq_false_iff_eq, List.length_cons] at hlen hbne
        have ht := congrArg BitVec.toNat hbne
        rw [BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)] at ht
        omega

private theorem hs_drop_sender_chain {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeDropGlueSessionStructureAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spFrame selfPtr : BitVec 64) (rb0 rb : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0)
    (opt : Option ProtoChainData)
    (hsp : rb.sp = spFrame) (hx19 : rb.x19 = selfPtr) (hcs0 : CsAboveX22 rb0 rb) :
    ReachesAt onExit (pl.atomAddr handshakeDropGlueSessionStructureAtom.id + 0x50#64)
      (pl.atomAddr handshakeDropGlueSessionStructureAtom.id + 0x64#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame (80 + m.freeStackNeed) ∗
        OptProtoChainOwn m.Block (selfPtr + 0x90#64) .full opt ∗ m.Heap pa sa)
      (∃ₛ rb4, ⌜rb4.sp = spFrame ∧ rb4.x19 = selfPtr ∧ CsAboveX22 rb0 rb4⌝ ∗
        regsOwn rb4 ∗ StackBelow spFrame (80 + m.freeStackNeed) ∗
        ptsToUninit (selfPtr + 0x90#64) 104 ∗ m.Heap pa sa) := by
  have hven60 := hpl.no_veneers handshakeDropGlueSessionStructureAtom.id 0x60
  unfold ReachesAt
  have hr : rb = { rb with sp := spFrame, x19 := selfPtr } := by cases rb; subst hsp hx19; rfl
  rw [hr]
  cases opt with
  | none =>
    dsimp only [OptProtoChainOwn]; sym_open_inv as ⟨tail, _, htail⟩
    sym_steps to 0x64
    refine reaches_forget_niche_tail (selfPtr + 0x90#64) vecNoneNicheWord 104
      (by sep_frame; exact Entails.rfl) (by omega) ?_
    sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
  | some ch =>
    dsimp only [OptProtoChainOwn]
    have hch_ok := handshake_drop_glue_chain_hrm_ok m (selfPtr + 0x90#64) ch pa sa hpl hctx hrt hm
    dsimp only [ProtoChainOwn]; sym_open_inv as ⟨hbnd_ch⟩
    have hs_chk : ReachesAt onExit (pl.atomAddr handshakeDropGlueSessionStructureAtom.id + 0x50#64)
        (pl.atomAddr handshakeDropGlueSessionStructureAtom.id + 0x60#64)
        (ctx ∗ regsOwn { rb with sp := spFrame, x19 := selfPtr } ∗
          RustVecU8Own m.Block (selfPtr + 0x90#64) .full ch.senderRatchetKey)
        (∃ₛ rbM, ⌜rbM.sp = spFrame ∧ rbM.x0 = selfPtr + 0x90#64 ∧ rbM.x19 = selfPtr ∧ CsAboveX22 rb0 rbM⌝ ∗
          regsOwn rbM ∗ RustVecU8Own m.Block (selfPtr + 0x90#64) .full ch.senderRatchetKey) := by
      unfold ReachesAt
      dsimp only [RustVecU8Own]
      sym_open_inv as ⟨capSc, bufSc, hv_bnd, hbs_cap, hcapSc63, hbuf_nz, hbuf_bnd⟩
      sym_steps to 0x5c; sym_branch hcmn
      · exfalso; rw [ofNat64_add_one_ne_zero hcapSc63] at hcmn; cases hcmn
      · sym_bind_regs rbCur
        sym_pack_post [rbCur, capSc, bufSc]
        prove_cs
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_chk ?_
    sym_open_inv as ⟨rbM, hspM, hx0M, hx19M, hcsM⟩
    have hrM : rbM = { rbM with sp := spFrame, x0 := selfPtr + 0x90#64, x19 := selfPtr } := by
      cases rbM; dsimp only at hspM hx0M hx19M; subst hspM hx0M hx19M; rfl
    rw [hrM]
    have hrepack : (RustVecU8Own m.Block (selfPtr + 0x90#64) .full ch.senderRatchetKey ∗
        RustVecU8Own m.Block ((selfPtr + 0x90#64) + 24#64) .full ch.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn m.Block ((selfPtr + 0x90#64) + 48#64) .full ch.messageKeys ∗
        OptProtoChainKeyOwn m.Block ((selfPtr + 0x90#64) + 72#64) .full ch.chainKey) ⊢
        ProtoChainOwn m.Block (selfPtr + 0x90#64) .full ch := by
      dsimp only [ProtoChainOwn]
      exact Carbon.pure_sepConj_intro_left hbnd_ch (by sep_frame)
    sep_rw [hrepack]
    sym_call hch_ok
    sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs

private theorem hs_drop_receiver_chains {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hsd_pl : CliStoresDropPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeDropGlueSessionStructureAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spFrame selfPtr : BitVec 64) (rb0 rb : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0)
    (rcs : List ProtoChainData)
    (hsp : rb.sp = spFrame) (hx19 : rb.x19 = selfPtr) (hcs0 : CsAboveX22 rb0 rb) :
    ReachesAt onExit (pl.atomAddr handshakeDropGlueSessionStructureAtom.id + 0x64#64)
      (pl.atomAddr handshakeDropGlueSessionStructureAtom.id + 0xa0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame (80 + m.freeStackNeed) ∗
        VecProtoChainOwn m.Block (selfPtr + 0x48#64) .full rcs ∗ m.Heap pa sa)
      (∃ₛ rb5, ⌜rb5.sp = spFrame ∧ rb5.x19 = selfPtr ∧ CsAboveX22 rb0 rb5⌝ ∗
        regsOwn rb5 ∗ StackBelow spFrame (80 + m.freeStackNeed) ∗
        ptsToUninit (selfPtr + 0x48#64) 24 ∗ m.Heap pa sa) := by
  have hven9c := hpl.no_veneers handshakeDropGlueSessionStructureAtom.id 0x9c
  unfold ReachesAt
  sym_open_inv [VecProtoChainOwn]
  have hr : rb = { rb with sp := spFrame, x19 := selfPtr } := by cases rb; subst hsp hx19; rfl
  rw [hr]
  have hpair_rc : ∀ n : Nat, (ptsToU64 ((selfPtr + 0x48#64) + 8#64) .full bufPtr ∗
      ptsToU64 ((selfPtr + 0x48#64) + 16#64) .full (BitVec.ofNat 64 n)) =
      ptsTo (selfPtr + 0x50#64) .full (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 n)) := fun n => by
    have h1 := HandshakeBase.ptsToU64_pair_eq (selfPtr + 0x50#64) bufPtr (BitVec.ofNat 64 n)
    rwa [show (selfPtr + 0x48#64) + 8#64 = selfPtr + 0x50#64 by bv_omega,
      show (selfPtr + 0x48#64) + 16#64 = (selfPtr + 0x50#64) + 8#64 by bv_omega]
  have hs_loop_part : ReachesAt onExit (pl.atomAddr handshakeDropGlueSessionStructureAtom.id + 0x64#64)
      (pl.atomAddr handshakeDropGlueSessionStructureAtom.id + 0x84#64)
      (ctx ∗ regsOwn { rb with sp := spFrame, x19 := selfPtr } ∗ StackBelow spFrame (80 + m.freeStackNeed) ∗
        ptsToU64 ((selfPtr + 0x48#64) + 8#64) .full bufPtr ∗
        ptsToU64 ((selfPtr + 0x48#64) + 16#64) .full (BitVec.ofNat 64 rcs.length) ∗
        (if cap = 0 then emp else ProtoChainSliceOwn m.Block bufPtr .full rcs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * rcs.length)) (104 * (cap - rcs.length)) ∗
          m.Block bufPtr (104 * cap)) ∗ m.Heap pa sa)
      (∃ₛ rbL, ⌜rbL.sp = spFrame ∧ rbL.x19 = selfPtr ∧ rbL.x20 = bufPtr ∧ CsAboveX22 rb0 rbL⌝ ∗
        regsOwn rbL ∗ StackBelow spFrame (80 + m.freeStackNeed) ∗
        ptsToU64 ((selfPtr + 0x48#64) + 8#64) .full bufPtr ∗
        ptsToU64 ((selfPtr + 0x48#64) + 16#64) .full (BitVec.ofNat 64 rcs.length) ∗
        (if cap = 0 then emp else ptsToUninit bufPtr (104 * cap) ∗ m.Block bufPtr (104 * cap)) ∗
        m.Heap pa sa) := by
    unfold ReachesAt
    sep_rw [Entails.of_eq (hpair_rc rcs.length)]
    cases hrcs : rcs with
    | nil =>
      simp only [List.length_nil, ProtoChainSliceOwn, Nat.mul_zero, BitVec.add_zero,
        Nat.sub_zero, emp_sepConj]
      sym_steps to 0x84
      sep_rw [Entails.of_eq (hpair_rc 0).symm]
      sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
    | cons rc rest =>
      have hc_ne : cap ≠ 0 := by
        have hle := ‹rcs.length ≤ cap›; rw [hrcs] at hle; simp at hle; omega
      simp only [hc_ne, ↓reduceIte]
      sym_steps to 0x68; sym_branch hcbz
      · exfalso
        have hlt64 : (rc :: rest).length < 2 ^ 64 := by
          have hle := ‹rcs.length ≤ cap›; have h104 := ‹104 * cap < 2 ^ 63›
          rw [hrcs] at hle; simp only [List.length_cons] at hle ⊢; omega
        have := (ofNat64_eq_zero_iff hlt64).mp hcbz
        simp at this
      · sym_steps to 0x70
        sep_rw [Entails.of_eq (hpair_rc (rc :: rest).length).symm]
        sym_bind_regs rbEntry
        have hlen_rc : (rc :: rest).length < 2 ^ 63 := by
          have hle := ‹rcs.length ≤ cap›; have h104 := ‹104 * cap < 2 ^ 63›
          rw [hrcs] at hle; omega
        have hbnd_rc : bufPtr.toNat + 104 * (rc :: rest).length ≤ 2 ^ 64 := by
          have hle := ‹rcs.length ≤ cap›; rw [hrcs] at hle; omega
        have hloop := hs_drop_chain_loop m pa sa hpl hctx hcode hrt hm spFrame rb0 hsp_al selfPtr
          bufPtr rc rest bufPtr rbEntry hlen_rc hbnd_rc rfl rfl rfl rfl rfl (by prove_cs)
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hloop ?_
        sym_open_inv as ⟨rbL, hspL, hx19L, hx20L, hcsL⟩
        refine reaches_merge_uninit bufPtr (104 * (rc :: rest).length)
          (104 * (cap - (rc :: rest).length)) (by omega) (by sep_frame; exact Entails.rfl) ?_
        have hle_rc : (rc :: rest).length ≤ cap := by
          have hle := ‹rcs.length ≤ cap›; rwa [hrcs] at hle
        rw [show 104 * (rc :: rest).length + 104 * (cap - (rc :: rest).length) = 104 * cap by
          rw [← Nat.mul_add, Nat.add_sub_of_le hle_rc]]
        sym_pack_post [rbL]
  refine reaches_bind_framed (by simp only [↓reduceIte]; sep_frame; exact Entails.rfl) hs_loop_part ?_
  sym_open_inv as ⟨rbL, hspL, hx19L, hx20L, hcsL⟩
  have hrL : rbL = { rbL with sp := spFrame, x19 := selfPtr, x20 := bufPtr } := by
    cases rbL; subst hspL hx19L hx20L; rfl
  rw [hrL]
  sym_steps to 0x88; sym_branch hcap0
  · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0
    subst hc0; simp only [↓reduceIte]
    refine reaches_forget_vecHdr24 (selfPtr + 0x48#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
  · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcap0
    simp only [hc_ne, ↓reduceIte]
    sym_steps to 0x9c
    have hmul : BitVec.ofNat 64 cap * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) =
        BitVec.ofNat 64 (104 * cap) := mul104_bv_eq ‹104 * cap < 2 ^ 63›
    rw [hmul]
    sym_call (dealloc_no_refund_in_runtime_ctx m bufPtr (104 * cap) pa sa hsd_pl hrt hm)
    refine reaches_forget_vecHdr24 (selfPtr + 0x48#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs

private theorem hs_drop_pending_pre_key {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat)
    (hsd_pl : CliStoresDropPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeDropGlueSessionStructureAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spFrame selfPtr : BitVec 64) (rb0 rb : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0)
    (opt : Option ProtoPendingPreKeyData)
    (hsp : rb.sp = spFrame) (hx19 : rb.x19 = selfPtr) (hcs0 : CsAboveX22 rb0 rb) :
    ReachesAt onExit (pl.atomAddr handshakeDropGlueSessionStructureAtom.id + 0xa0#64)
      (pl.atomAddr handshakeDropGlueSessionStructureAtom.id + 0xb8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame (80 + m.freeStackNeed) ∗
        OptPendingPreKeyOwn m.Block (selfPtr + 0xf8#64) .full opt ∗ m.Heap pa sa)
      (∃ₛ rb6, ⌜rb6.sp = spFrame ∧ rb6.x19 = selfPtr ∧ CsAboveX22 rb0 rb6⌝ ∗
        regsOwn rb6 ∗ StackBelow spFrame (80 + m.freeStackNeed) ∗
        ptsToUninit (selfPtr + 0xf8#64) 48 ∗ m.Heap pa sa) := by
  unfold ReachesAt
  have hr : rb = { rb with sp := spFrame, x19 := selfPtr } := by cases rb; subst hsp hx19; rfl
  rw [hr]
  cases opt with
  | none =>
    dsimp only [OptPendingPreKeyOwn]; sym_open_inv as ⟨tail, _, htail⟩
    sym_steps to 0xb8
    refine reaches_forget_niche_tail (selfPtr + 0xf8#64) vecNoneNicheWord 48
      (by sep_frame; exact Entails.rfl) (by omega) ?_
    sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
  | some p =>
    dsimp only [OptPendingPreKeyOwn]; sym_open_inv as ⟨padEnd, _, hpadEnd⟩
    seq_vec_slt (handshakeDropGlueSessionStructureAtom, 0xb4, 0xb8, spFrame, 80 + m.freeStackNeed,
      selfPtr + 0xf8#64, p.baseKey, fun r => r.sp = spFrame ∧ r.x19 = selfPtr ∧ CsAboveX22 rb0 r)
    sym_open_inv as ⟨rb6, hsp6, hx19_6, hcs6⟩
    cases hpki : p.preKeyId with
    | none =>
      simp only
      refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl)
        (Entails.trans (sepConj_mono_left _
          (uninit_of_ppk_tail_none (selfPtr + 0xf8#64) p.timestamp p.signedPreKeyId hpadEnd))
          (bupd_frame_r _ _))) ?_
      refine reaches_merge_uninit (selfPtr + 0xf8#64) 24 24 (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      sym_pack_post [rb6]
    | some id =>
      simp only
      refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl)
        (Entails.trans (sepConj_mono_left _
          (uninit_of_ppk_tail_some (selfPtr + 0xf8#64) id p.timestamp p.signedPreKeyId hpadEnd))
          (bupd_frame_r _ _))) ?_
      refine reaches_merge_uninit (selfPtr + 0xf8#64) 24 24 (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      sym_pack_post [rb6]

private theorem hs_drop_pending_kyber {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat)
    (hsd_pl : CliStoresDropPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeDropGlueSessionStructureAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spFrame selfPtr : BitVec 64) (rb0 rb : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0)
    (opt : Option ProtoPendingKyberData)
    (hsp : rb.sp = spFrame) (hx19 : rb.x19 = selfPtr) (hcs0 : CsAboveX22 rb0 rb) :
    ReachesAt onExit (pl.atomAddr handshakeDropGlueSessionStructureAtom.id + 0xb8#64)
      (pl.atomAddr handshakeDropGlueSessionStructureAtom.id + 0xd0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame (80 + m.freeStackNeed) ∗
        OptPendingKyberOwn m.Block (selfPtr + 0x128#64) .full opt ∗ m.Heap pa sa)
      (∃ₛ rb7, ⌜rb7.sp = spFrame ∧ rb7.x19 = selfPtr ∧ CsAboveX22 rb0 rb7⌝ ∗
        regsOwn rb7 ∗ StackBelow spFrame (80 + m.freeStackNeed) ∗
        ptsToUninit (selfPtr + 0x128#64) 32 ∗ m.Heap pa sa) := by
  unfold ReachesAt
  have hr : rb = { rb with sp := spFrame, x19 := selfPtr } := by cases rb; subst hsp hx19; rfl
  rw [hr]
  cases opt with
  | none =>
    dsimp only [OptPendingKyberOwn]; sym_open_inv as ⟨tail, _, htail⟩
    sym_steps to 0xd0
    refine reaches_forget_niche_tail (selfPtr + 0x128#64) vecNoneNicheWord 32
      (by sep_frame; exact Entails.rfl) (by omega) ?_
    sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
  | some p =>
    dsimp only [OptPendingKyberOwn]; sym_open_inv as ⟨pad, _, hpad⟩
    seq_vec_slt (handshakeDropGlueSessionStructureAtom, 0xcc, 0xd0, spFrame, 80 + m.freeStackNeed,
      selfPtr + 0x128#64, p.ciphertext, fun r => r.sp = spFrame ∧ r.x19 = selfPtr ∧ CsAboveX22 rb0 r)
    sym_open_inv as ⟨rb7, hsp7, hx19_7, hcs7⟩
    rw [show (selfPtr + 0x128#64) + 28#64 = ((selfPtr + 0x128#64) + 24#64) + 4#64 by bv_omega]
    refine reaches_forget_u32_pad4 ((selfPtr + 0x128#64) + 24#64) p.preKeyId hpad
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (selfPtr + 0x128#64) 24 8 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    sym_pack_post [rb7]

private theorem hs_drop_first_half {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hsd_pl : CliStoresDropPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeDropGlueSessionStructureAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spFrame selfPtr : BitVec 64) (rb0 rbInit : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0)
    (sd : ProtoSessionData) (hbnd : selfPtr.toNat + 344 ≤ 2 ^ 64)
    (hsp : rbInit.sp = spFrame) (hx0 : rbInit.x0 = selfPtr) (hcs0 : CsAboveX22 rb0 rbInit) :
    ReachesAt onExit (pl.atomAddr handshakeDropGlueSessionStructureAtom.id + 0x10#64)
      (pl.atomAddr handshakeDropGlueSessionStructureAtom.id + 0xa0#64)
      (ctx ∗ regsOwn rbInit ∗ StackBelow spFrame (80 + m.freeStackNeed) ∗
        RustVecU8Own m.Block selfPtr .full sd.localIdentityPublic ∗
        RustVecU8Own m.Block (selfPtr + 0x18#64) .full sd.remoteIdentityPublic ∗
        RustVecU8Own m.Block (selfPtr + 0x30#64) .full sd.rootKey ∗
        VecProtoChainOwn m.Block (selfPtr + 0x48#64) .full sd.receiverChains ∗
        OptProtoChainOwn m.Block (selfPtr + 0x90#64) .full sd.senderChain ∗ m.Heap pa sa)
      (∃ₛ rb5, ⌜rb5.sp = spFrame ∧ rb5.x19 = selfPtr ∧ CsAboveX22 rb0 rb5⌝ ∗
        regsOwn rb5 ∗ StackBelow spFrame (80 + m.freeStackNeed) ∗
        ptsToUninit selfPtr 96 ∗ ptsToUninit (selfPtr + 0x90#64) 104 ∗ m.Heap pa sa) := by
  unfold ReachesAt
  have hr0 : rbInit = { rbInit with sp := spFrame, x0 := selfPtr } := by
    cases rbInit; subst hsp hx0; rfl
  rw [hr0]
  seq_vec_cbz (handshakeDropGlueSessionStructureAtom, 0x24, 0x28, spFrame, 80 + m.freeStackNeed,
    selfPtr, sd.localIdentityPublic, fun r => r.sp = spFrame ∧ r.x19 = selfPtr ∧ CsAboveX22 rb0 r)
  sym_open_inv as ⟨rb1, hsp1, hx19_1, hcs1⟩
  have hr1 : rb1 = { rb1 with sp := spFrame, x19 := selfPtr } := by cases rb1; subst hsp1 hx19_1; rfl
  rw [hr1]
  seq_vec_cbz (handshakeDropGlueSessionStructureAtom, 0x38, 0x3c, spFrame, 80 + m.freeStackNeed,
    selfPtr + 0x18#64, sd.remoteIdentityPublic, fun r => r.sp = spFrame ∧ r.x19 = selfPtr ∧ CsAboveX22 rb0 r)
  sym_open_inv as ⟨rb2, hsp2, hx19_2, hcs2⟩
  have hr2 : rb2 = { rb2 with sp := spFrame, x19 := selfPtr } := by cases rb2; subst hsp2 hx19_2; rfl
  rw [hr2]
  seq_vec_cbz (handshakeDropGlueSessionStructureAtom, 0x4c, 0x50, spFrame, 80 + m.freeStackNeed,
    selfPtr + 0x30#64, sd.rootKey, fun r => r.sp = spFrame ∧ r.x19 = selfPtr ∧ CsAboveX22 rb0 r)
  sym_open_inv as ⟨rb3, hsp3, hx19_3, hcs3⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (hs_drop_sender_chain m pa sa hpl hctx hcode hrt hm spFrame selfPtr rb0 rb3 hsp_al
      sd.senderChain hsp3 hx19_3 hcs3) ?_
  sym_open_inv as ⟨rb4, hsp4, hx19_4, hcs4⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (hs_drop_receiver_chains m pa sa hpl hctx hsd_pl hcode hrt hm spFrame selfPtr rb0 rb4
      hsp_al sd.receiverChains hsp4 hx19_4 hcs4) ?_
  sym_open_inv as ⟨rb5, hsp5, hx19_5, hcs5⟩
  refine reaches_merge_uninit selfPtr 24 24 (by omega) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit selfPtr 48 24 (by omega) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit selfPtr 72 24 (by omega) (by sep_frame; exact Entails.rfl) ?_
  sym_pack_post [rb5]

theorem handshake_drop_glue_session_structure_hrm_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (sd : ProtoSessionData)
    (pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueSessionStructureAtom.id) ctx
      (dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd pa sa m.freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded handshakeDropGlueSessionStructureAtom pl := hrm_ctx_drop_sess hctx
  have hsd_pl : CliStoresDropPlacement pl := ⟨hpl.runtime, hpl.no_veneers⟩
  have hven100 := hpl.no_veneers handshakeDropGlueSessionStructureAtom.id 0x100
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [dropGlueSessionStructureSpec]
  sym_open_inv [SessionStructureOwn]
  subst ‹rb0.x0 = selfPtr›
  sym_stack_alloc 48
  rw [show 128 + m.freeStackNeed - 48 = 80 + m.freeStackNeed by omega]
  have hsp_al : (rb0.sp - 48#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 48 ≤ rb0.sp.toNat; omega)]
    change (rb0.sp.toNat - 48) % 16 = 0; omega
  sym_steps to 0x10; sym_bind_regs rbInit
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (hs_drop_first_half m pa sa hpl hctx hsd_pl hcode hrt hm (rb0.sp - 48#64) rb0.x0 rb0 rbInit
      hsp_al sd ‹rb0.x0.toNat + 344 ≤ 2 ^ 64› rfl rfl (by prove_cs)) ?_
  sym_open_inv as ⟨rb5, hsp5, hx19_5, hcs5⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (hs_drop_pending_pre_key m pa sa hsd_pl hcode hrt hm (rb0.sp - 48#64) rb0.x0 rb0 rb5 hsp_al
      sd.pendingPreKey hsp5 hx19_5 hcs5) ?_
  sym_open_inv as ⟨rb6, hsp6, hx19_6, hcs6⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (hs_drop_pending_kyber m pa sa hsd_pl hcode hrt hm (rb0.sp - 48#64) rb0.x0 rb0 rb6 hsp_al
      sd.pendingKyberPreKey hsp6 hx19_6 hcs6) ?_
  sym_open_inv as ⟨rb7, hsp7, hx19_7, hcs7⟩
  have hr7 : rb7 = { rb7 with sp := rb0.sp - 48#64, x19 := rb0.x0 } := by cases rb7; subst hsp7 hx19_7; rfl
  rw [hr7]
  seq_vec_cbz (handshakeDropGlueSessionStructureAtom, 0xe0, 0xe4, rb0.sp - 48#64, 80 + m.freeStackNeed,
    rb0.x0 + 0x60#64, sd.aliceBaseKey, fun r => r.sp = rb0.sp - 48#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX22 rb0 r)
  sym_open_inv as ⟨rb8, hsp8, hx19_8, hcs8⟩
  rw [show rb0.x0 + 0x14c#64 = (rb0.x0 + 0x148#64) + 4#64 by bv_omega,
    show rb0.x0 + 0x150#64 = (rb0.x0 + 0x148#64) + 8#64 by bv_omega,
    show rb0.x0 + 0x154#64 = (rb0.x0 + 0x148#64) + 12#64 by bv_omega]
  refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl)
    (Entails.trans (sepConj_mono_left _
      (uninit_of_four_u32 (rb0.x0 + 0x148#64) sd.sessionVersion sd.previousCounter
        sd.remoteRegistrationId sd.localRegistrationId))
      (bupd_frame_r _ _))) ?_
  refine reaches_merge_uninit rb0.x0 96 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.x0 + 0x90#64) 104 48 (by decide)
    (by rw [show (rb0.x0 + 0x90#64) + 104#64 = rb0.x0 + 0xf8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.x0 + 0x90#64) 152 32 (by decide)
    (by rw [show (rb0.x0 + 0x90#64) + 152#64 = rb0.x0 + 0x128#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.x0 + 0x90#64) 184 16 (by decide)
    (by rw [show (rb0.x0 + 0x90#64) + 184#64 = rb0.x0 + 0x148#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  sym_open_inv [RustVecU8Own]
  have hr8 : rb8 = { rb8 with sp := rb0.sp - 48#64, x19 := rb0.x0 } := by cases rb8; subst hsp8 hx19_8; rfl
  rw [hr8]
  sym_steps to 0xe8; sym_branch hcap0
  · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0
    subst hc0; simp only [↓reduceIte]
    sym_steps; sym_stack_free
    refine reaches_forget_vecHdr24 (rb0.x0 + 0x78#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 120 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 144 200 (by decide) (by sep_frame; exact Entails.rfl) ?_
    unpack_cs hcs8; sym_ret
  · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcap0
    simp only [hc_ne, ↓reduceIte]
    refine reaches_forget_vec_data bufPtr cap sd.pqRatchetState (by omega) (by omega)
      (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x100; sym_stack_free
    refine reaches_forget_vecHdr24 (rb0.x0 + 0x78#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 120 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 144 200 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_step; sym_bind_regs rbTail
    exact reaches_finish_tail_dealloc m rb0 rbTail bufPtr cap pa sa
      (128 + m.freeStackNeed) hsd_pl hrt hm hsp0 (by omega) rfl (by prove_cs)
      ⟨‹bufPtr ≠ 0#64›, rfl⟩ (by sep_frame)

end LibsignalBinary.Proofs.Cli.HandshakeDrops3
