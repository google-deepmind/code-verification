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
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Cli.StoresDrop1

/-!
# `libsignal_cli_handshake` `drop_glue<Chain>` Contract (`Cli.HandshakeDrops2`)

Proves `0-sorry` `AbiCallOk` contract for `handshakeDropGlueChainAtom` (`0x258568`, `63i`)
and exports reusable field-drop helpers for `Cli.HandshakeDrops3` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDrops2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches ReachesAt
  emp_sepConj sepConj_assoc sepConj_mono_left bupd_frame_r
  ptsTo_append ptsTo_uninit_of_full
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own vecNoneNicheWord
  ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn VecProtoMessageKeyOwn
  OptProtoChainKeyOwn ProtoChainData ProtoChainOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  CliStoresDropPlacement dealloc_no_refund_in_runtime_ctx reaches_bind_framed
  reaches_finish_tail_dealloc reaches_forget_vecHdr24 reaches_forget_vec_data
  reaches_forget_niche_tail reaches_forget_u32_pad4 reaches_merge_uninit
  ofNat64_eq_zero_iff ofNat64_eq_one_iff ofNat64_sub_one CsAboveX22 CsAboveX19
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDropGlueChainAtom hrm_ctx_drop_chain
)

attribute [local simp]
  LibsignalBinary.Proofs.Cli.StoresDrop1.freeBlockNoRefundSpec_frameX16
  LibsignalBinary.Proofs.Cli.StoresDrop1.freeBlockNoRefundSpec_frameX30

/-! ## 1. Shared Arithmetic & `RustVecU8Own` Field-Drop Helpers -/

theorem slt_one_eq_true_iff {cap : Nat} (h63 : cap < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 cap) 1#64 = true ↔ cap = 0 := by
  have hcap_toNat : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.slt, BitVec.toInt, hcap_toNat, show (1#64 : BitVec 64).toNat = 1 from rfl]
  (repeat split) <;> simp <;> omega

theorem ofNat64_add_one_ne_zero {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n + 1#64 == 0#64) = false := by
  rw [Bool.eq_false_iff]; intro heq; rw [beq_iff_eq] at heq
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
    show (0#64 : BitVec 64).toNat = 0 from rfl,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n + 1 < 2 ^ 64)] at ht
  omega

theorem mul104_bv_eq {cap : Nat} (h : 104 * cap < 2 ^ 63) :
    BitVec.ofNat 64 cap * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) =
      BitVec.ofNat 64 (104 * cap) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 104 * cap < 2 ^ 64)]
  change (cap * 104) % 2 ^ 64 = 104 * cap
  rw [Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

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

/-! ## 2. `drop_glue<Chain>` (`handshakeDropGlueChainAtom`, `63i`) -/

@[expose] def dropGlueChainSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (ch : ProtoChainData) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ ProtoChainOwn block selfPtr .full ch ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 104 ∗ heap physAvail slotsAvail

@[simp] theorem dropGlueChainSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (ch : ProtoChainData) (pa sa fn : Nat) :
    (dropGlueChainSpec heap block selfPtr ch pa sa fn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem dropGlueChainSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (ch : ProtoChainData) (pa sa fn : Nat) :
    (dropGlueChainSpec heap block selfPtr ch pa sa fn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem hs_drop_mk_elem {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat)
    (hsd_pl : CliStoresDropPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded handshakeDropGlueChainAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spFrame : BitVec 64) (rb0 : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0)
    (x19v x20v x21v elemPtr : BitVec 64) (mk : ProtoMessageKeyData) (rb : MachineRegs)
    (hsp : rb.sp = spFrame) (hx19 : rb.x19 = x19v) (hx20 : rb.x20 = x20v)
    (hx21 : rb.x21 = x21v) (hx22 : rb.x22 = elemPtr + 0x30#64) (hcs0 : CsAboveX22 rb0 rb) :
    ReachesAt onExit (pl.atomAddr handshakeDropGlueChainAtom.id + 0x70#64)
      (pl.atomAddr handshakeDropGlueChainAtom.id + 0x64#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame m.freeStackNeed ∗
        ProtoMessageKeyOwn m.Block elemPtr .full mk ∗ m.Heap pa sa)
      (∃ₛ rb' : MachineRegs,
        ⌜rb'.sp = spFrame ∧ rb'.x19 = x19v ∧ rb'.x20 = x20v ∧ rb'.x21 = x21v ∧
          rb'.x22 = elemPtr + 0x30#64 ∧ CsAboveX22 rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow spFrame m.freeStackNeed ∗ ptsToUninit elemPtr 104 ∗ m.Heap pa sa) := by
  unfold ReachesAt
  sym_open_inv [ProtoMessageKeyOwn]
  have hr0 : rb = { rb with sp := spFrame, x19 := x19v, x20 := x20v, x21 := x21v, x22 := elemPtr + 0x30#64 } := by
    cases rb; subst hsp hx19 hx20 hx21 hx22; rfl
  rw [hr0]
  seq_vec_cbz (handshakeDropGlueChainAtom, 0x80, 0x84, spFrame, m.freeStackNeed, elemPtr, mk.cipherKey,
    fun r => r.sp = spFrame ∧ r.x19 = x19v ∧ r.x20 = x20v ∧ r.x21 = x21v ∧ r.x22 = elemPtr + 0x30#64 ∧ CsAboveX22 rb0 r)
  sym_open_inv as ⟨rb1, hsp1, hx19_1, hx20_1, hx21_1, hx22_1, hcs1⟩
  have hr1 : rb1 = { rb1 with sp := spFrame, x19 := x19v, x20 := x20v, x21 := x21v, x22 := elemPtr + 0x30#64 } := by
    cases rb1; subst hsp1 hx19_1 hx20_1 hx21_1 hx22_1; rfl
  rw [hr1]
  seq_vec_cbz (handshakeDropGlueChainAtom, 0x94, 0x98, spFrame, m.freeStackNeed, elemPtr + 24#64, mk.macKey,
    fun r => r.sp = spFrame ∧ r.x19 = x19v ∧ r.x20 = x20v ∧ r.x21 = x21v ∧ r.x22 = elemPtr + 0x30#64 ∧ CsAboveX22 rb0 r)
  sym_open_inv as ⟨rb2, hsp2, hx19_2, hx20_2, hx21_2, hx22_2, hcs2⟩
  have hr2 : rb2 = { rb2 with sp := spFrame, x19 := x19v, x20 := x20v, x21 := x21v, x22 := elemPtr + 0x30#64 } := by
    cases rb2; subst hsp2 hx19_2 hx20_2 hx21_2 hx22_2; rfl
  rw [hr2]
  seq_vec_cbz (handshakeDropGlueChainAtom, 0xa8, 0xac, spFrame, m.freeStackNeed, elemPtr + 48#64, mk.iv,
    fun r => r.sp = spFrame ∧ r.x19 = x19v ∧ r.x20 = x20v ∧ r.x21 = x21v ∧ r.x22 = elemPtr + 0x30#64 ∧ CsAboveX22 rb0 r)
  sym_open_inv as ⟨rb3, hsp3, hx19_3, hx20_3, hx21_3, hx22_3, hcs3⟩
  have hr3 : rb3 = { rb3 with sp := spFrame, x19 := x19v, x20 := x20v, x21 := x21v, x22 := elemPtr + 0x30#64 } := by
    cases rb3; subst hsp3 hx19_3 hx20_3 hx21_3 hx22_3; rfl
  rw [hr3]
  seq_vec_cbz (handshakeDropGlueChainAtom, 0xbc, 0x64, spFrame, m.freeStackNeed, elemPtr + 72#64, mk.seed,
    fun r => r.sp = spFrame ∧ r.x19 = x19v ∧ r.x20 = x20v ∧ r.x21 = x21v ∧ r.x22 = elemPtr + 0x30#64 ∧ CsAboveX22 rb0 r)
  sym_open_inv as ⟨rb4, hsp4, hx19_4, hx20_4, hx21_4, hx22_4, hcs4⟩
  rw [show elemPtr + 100#64 = (elemPtr + 96#64) + 4#64 by bv_omega]
  refine reaches_forget_u32_pad4 (elemPtr + 96#64) mk.index ‹pad.length = 4› (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit elemPtr 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit elemPtr 48 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit elemPtr 72 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit elemPtr 96 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_pack_post [rb4]

private theorem hs_drop_mk_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat)
    (hsd_pl : CliStoresDropPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded handshakeDropGlueChainAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spFrame : BitVec 64) (rb0 : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0)
    (x19v x20v : BitVec 64) :
    ∀ (mk : ProtoMessageKeyData) (rest : List ProtoMessageKeyData) (elemPtr : BitVec 64) (rb : MachineRegs),
      (mk :: rest).length < 2 ^ 63 →
      elemPtr.toNat + 104 * (mk :: rest).length ≤ 2 ^ 64 →
      rb.sp = spFrame → rb.x19 = x19v → rb.x20 = x20v →
      rb.x21 = BitVec.ofNat 64 (mk :: rest).length →
      rb.x22 = elemPtr + 0x30#64 → CsAboveX22 rb0 rb →
      ReachesAt onExit (pl.atomAddr handshakeDropGlueChainAtom.id + 0x70#64)
        (pl.atomAddr handshakeDropGlueChainAtom.id + 0xc4#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame m.freeStackNeed ∗
          ProtoMessageKeySliceOwn m.Block elemPtr .full (mk :: rest) ∗ m.Heap pa sa)
        (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = x19v ∧ rb'.x20 = x20v ∧ CsAboveX22 rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spFrame m.freeStackNeed ∗
          ptsToUninit elemPtr (104 * (mk :: rest).length) ∗ m.Heap pa sa)
  | mk, rest, elemPtr, rb, hlen, hbnd, hsp, hx19, hx20, hx21, hx22, hcs0 => by
    unfold ReachesAt; dsimp only [ProtoMessageKeySliceOwn]
    have hone := hs_drop_mk_elem m pa sa hsd_pl hcode hrt hm spFrame rb0 hsp_al x19v x20v
      (BitVec.ofNat 64 (mk :: rest).length) elemPtr mk rb hsp hx19 hx20 hx21 hx22 hcs0
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hone ?_
    sym_open_inv as ⟨rb1, hsp1, hx19_1, hx20_1, hx21_1, hx22_1, hcs1⟩
    have hr1 : rb1 = { rb1 with sp := spFrame, x19 := x19v, x20 := x20v, x21 := BitVec.ofNat 64 (mk :: rest).length, x22 := elemPtr + 0x30#64 } := by
      cases rb1; subst hsp1 hx19_1 hx20_1 hx21_1 hx22_1; rfl
    rw [hr1]
    cases rest with
    | nil =>
      simp only [List.length_singleton, ProtoMessageKeySliceOwn, Nat.mul_one]
      sym_steps to 0xc4; sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
    | cons mk2 rest2 =>
      sym_steps to 0x6c; sym_branch hbeq
      · exfalso; simp only [List.length_cons] at hlen hbeq
        have := (ofNat64_eq_one_iff (by omega)).mp hbeq; omega
      · have hsub := ofNat64_sub_one (n := (mk :: mk2 :: rest2).length) (by simp) hlen
        have hbnd' : (elemPtr + 104#64).toNat + 104 * (mk2 :: rest2).length ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, show (104#64 : BitVec 64).toNat = 104 from rfl,
            Nat.mod_eq_of_lt (by simp only [List.length_cons] at hbnd; omega)]
          simp only [List.length_cons] at hbnd ⊢; omega
        sym_bind_regs rbNext
        have hih := hs_drop_mk_loop m pa sa hsd_pl hcode hrt hm spFrame rb0 hsp_al x19v x20v
          mk2 rest2 (elemPtr + 104#64) rbNext (by simp only [List.length_cons] at hlen ⊢; omega)
          hbnd' rfl rfl rfl (by simpa [List.length_cons] using hsub) (by dsimp [rbNext]; bv_omega)
          (by prove_cs)
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hih ?_
        sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩
        refine reaches_merge_uninit elemPtr 104 (104 * (mk2 :: rest2).length)
          (by simp only [List.length_cons] at hbnd ⊢; omega) (by sep_frame; exact Entails.rfl) ?_
        rw [show 104 + 104 * (mk2 :: rest2).length = 104 * (mk :: mk2 :: rest2).length by
          simp only [List.length_cons]; omega]
        sym_pack_post [rb']

theorem handshake_drop_glue_chain_of_code {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (ch : ProtoChainData)
    (pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded handshakeDropGlueChainAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueChainAtom.id) ctx
      (dropGlueChainSpec m.Heap m.Block selfPtr ch pa sa m.freeStackNeed) := by
  have hsd_pl : CliStoresDropPlacement pl := ⟨hpl.runtime, hpl.no_veneers⟩
  have hven_tail := hpl.no_veneers handshakeDropGlueChainAtom.id 0xe8
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [dropGlueChainSpec]
  sym_open_inv [ProtoChainOwn]
  subst ‹rb0.x0 = selfPtr›
  sym_stack_alloc 48
  have hsp_al : (rb0.sp - 48#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 48 ≤ rb0.sp.toNat; omega)]
    change (rb0.sp.toNat - 48) % 16 = 0; omega
  sym_steps to 0x10; sym_bind_regs rbInit
  seq_vec_cbz (handshakeDropGlueChainAtom, 0x24, 0x28, rb0.sp - 48#64, m.freeStackNeed, rb0.x0, ch.senderRatchetKey,
    fun r => r.sp = rb0.sp - 48#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX19 rb0 r)
  sym_open_inv as ⟨rb1, hsp1, hx19_1, hcs1⟩
  have hr1 : rb1 = { rb1 with sp := rb0.sp - 48#64, x19 := rb0.x0 } := by cases rb1; subst hsp1 hx19_1; rfl
  rw [hr1]
  seq_vec_cbz (handshakeDropGlueChainAtom, 0x38, 0x3c, rb0.sp - 48#64, m.freeStackNeed, rb0.x0 + 24#64,
    ch.senderRatchetKeyPrivate, fun r => r.sp = rb0.sp - 48#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX19 rb0 r)
  sym_open_inv as ⟨rb2, hsp2, hx19_2, hcs2⟩
  have hs_ck : ReachesAt onExit (pl.atomAddr handshakeDropGlueChainAtom.id + 0x3c#64)
      (pl.atomAddr handshakeDropGlueChainAtom.id + 0x54#64)
      (ctx ∗ regsOwn rb2 ∗ StackBelow (rb0.sp - 48#64) m.freeStackNeed ∗
        OptProtoChainKeyOwn m.Block (rb0.x0 + 72#64) .full ch.chainKey ∗ m.Heap pa sa)
      (∃ₛ rb3, ⌜rb3.sp = rb0.sp - 48#64 ∧ rb3.x19 = rb0.x0 ∧ CsAboveX19 rb0 rb3⌝ ∗
        regsOwn rb3 ∗ StackBelow (rb0.sp - 48#64) m.freeStackNeed ∗
        ptsToUninit (rb0.x0 + 72#64) 32 ∗ m.Heap pa sa) := by
    unfold ReachesAt
    have hr2 : rb2 = { rb2 with sp := rb0.sp - 48#64, x19 := rb0.x0 } := by cases rb2; subst hsp2 hx19_2; rfl
    rw [hr2]
    cases ch.chainKey with
    | none =>
      dsimp only [OptProtoChainKeyOwn]; sym_open_inv as ⟨tail, _, htail⟩
      sym_steps to 0x54
      refine reaches_forget_niche_tail (rb0.x0 + 72#64) vecNoneNicheWord 32
        (by sep_frame; exact Entails.rfl) (by omega) ?_
      sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
    | some ck =>
      dsimp only [OptProtoChainKeyOwn]; sym_open_inv as ⟨pad, _, hpad⟩
      seq_vec_slt (handshakeDropGlueChainAtom, 0x50, 0x54, rb0.sp - 48#64, m.freeStackNeed,
        rb0.x0 + 72#64, ck.key, fun r => r.sp = rb0.sp - 48#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX19 rb0 r)
      sym_open_inv as ⟨rb3, hsp3, hx19_3, hcs3⟩
      rw [show (rb0.x0 + 72#64) + 28#64 = ((rb0.x0 + 72#64) + 24#64) + 4#64 by bv_omega]
      refine reaches_forget_u32_pad4 ((rb0.x0 + 72#64) + 24#64) ck.index hpad
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (rb0.x0 + 72#64) 24 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_pack_post [rb3]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_ck ?_
  sym_open_inv as ⟨rb3, hsp3, hx19_3, hcs3⟩
  sym_open_inv [VecProtoMessageKeyOwn]
  have hpair_mk : ∀ n : Nat, (ptsToU64 ((rb0.x0 + 48#64) + 8#64) .full bufPtr ∗
      ptsToU64 ((rb0.x0 + 48#64) + 16#64) .full (BitVec.ofNat 64 n)) =
      ptsTo (rb0.x0 + 0x38#64) .full
        (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 n)) := fun n => by
    have h1 := HandshakeBase.ptsToU64_pair_eq (rb0.x0 + 0x38#64) bufPtr (BitVec.ofNat 64 n)
    rwa [show (rb0.x0 + 48#64) + 8#64 = rb0.x0 + 0x38#64 by bv_omega,
      show (rb0.x0 + 48#64) + 16#64 = (rb0.x0 + 0x38#64) + 8#64 by bv_omega]
  have hs_mks : ReachesAt onExit (pl.atomAddr handshakeDropGlueChainAtom.id + 0x54#64)
      (pl.atomAddr handshakeDropGlueChainAtom.id + 0xc4#64)
      (ctx ∗ regsOwn rb3 ∗ StackBelow (rb0.sp - 48#64) m.freeStackNeed ∗
        ptsToU64 ((rb0.x0 + 48#64) + 8#64) .full bufPtr ∗
        ptsToU64 ((rb0.x0 + 48#64) + 16#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
        (if cap = 0 then emp else ProtoMessageKeySliceOwn m.Block bufPtr .full ch.messageKeys ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * ch.messageKeys.length))
            (104 * (cap - ch.messageKeys.length)) ∗
          m.Block bufPtr (104 * cap)) ∗ m.Heap pa sa)
      (∃ₛ rb4, ⌜rb4.sp = rb0.sp - 48#64 ∧ rb4.x19 = rb0.x0 ∧ rb4.x20 = bufPtr ∧ CsAboveX22 rb0 rb4⌝ ∗
        regsOwn rb4 ∗ StackBelow (rb0.sp - 48#64) m.freeStackNeed ∗
        ptsToU64 ((rb0.x0 + 48#64) + 8#64) .full bufPtr ∗
        ptsToU64 ((rb0.x0 + 48#64) + 16#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
        (if cap = 0 then emp else ptsToUninit bufPtr (104 * cap) ∗ m.Block bufPtr (104 * cap)) ∗
        m.Heap pa sa) := by
    unfold ReachesAt
    have hr3 : rb3 = { rb3 with sp := rb0.sp - 48#64, x19 := rb0.x0 } := by cases rb3; subst hsp3 hx19_3; rfl
    rw [hr3]
    sep_rw [Entails.of_eq (hpair_mk ch.messageKeys.length)]
    cases hmks : ch.messageKeys with
    | nil =>
      simp only [List.length_nil, ProtoMessageKeySliceOwn, Nat.mul_zero, BitVec.add_zero,
        Nat.sub_zero, emp_sepConj]
      sym_steps to 0xc4
      sep_rw [Entails.of_eq (hpair_mk 0).symm]
      sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
    | cons mk rest =>
      have hc_ne : cap ≠ 0 := by
        have hle := ‹ch.messageKeys.length ≤ cap›; rw [hmks] at hle; simp at hle; omega
      simp only [hc_ne, ↓reduceIte]
      sym_steps to 0x58; sym_branch hcbz
      · exfalso
        have hlt64 : (mk :: rest).length < 2 ^ 64 := by
          have hle := ‹ch.messageKeys.length ≤ cap›; rw [hmks] at hle
          simp only [List.length_cons] at hle ⊢; omega
        have := (ofNat64_eq_zero_iff hlt64).mp hcbz
        simp at this
      · sym_steps to 0x70
        sep_rw [Entails.of_eq (hpair_mk (mk :: rest).length).symm]
        sym_bind_regs rbEntry
        have hlen_mk : (mk :: rest).length < 2 ^ 63 := by
          have hle := ‹ch.messageKeys.length ≤ cap›; rw [hmks] at hle; omega
        have hbnd_mk : bufPtr.toNat + 104 * (mk :: rest).length ≤ 2 ^ 64 := by
          have hle := ‹ch.messageKeys.length ≤ cap›; rw [hmks] at hle; omega
        have hloop := hs_drop_mk_loop m pa sa hsd_pl hcode hrt hm (rb0.sp - 48#64) rb0 hsp_al rb0.x0 bufPtr
          mk rest bufPtr rbEntry hlen_mk hbnd_mk rfl rfl rfl rfl rfl
          (by prove_cs)
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hloop ?_
        sym_open_inv as ⟨rb4, hsp4, hx19_4, hx20_4, hcs4⟩
        refine reaches_merge_uninit bufPtr (104 * (mk :: rest).length)
          (104 * (cap - (mk :: rest).length)) (by omega) (by sep_frame; exact Entails.rfl) ?_
        have hle_mk : (mk :: rest).length ≤ cap := by
          have hle := ‹ch.messageKeys.length ≤ cap›; rwa [hmks] at hle
        rw [show 104 * (mk :: rest).length + 104 * (cap - (mk :: rest).length) = 104 * cap by
          rw [← Nat.mul_add, Nat.add_sub_of_le hle_mk]]
        sym_pack_post [rb4]
  refine reaches_bind_framed (by simp only [↓reduceIte]; sep_frame; exact Entails.rfl) hs_mks ?_
  sym_open_inv as ⟨rb4, hsp4, hx19_4, hx20_4, hcs4⟩
  have hr4 : rb4 = { rb4 with sp := rb0.sp - 48#64, x19 := rb0.x0, x20 := bufPtr } := by
    cases rb4; subst hsp4 hx19_4 hx20_4; rfl
  rw [hr4]
  rw [show rb0.x0 + 48#64 = rb0.x0 + 0x30#64 from rfl]
  sym_steps to 0xc8; sym_branch hcap0
  · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0
    subst hc0; simp only [↓reduceIte]
    sym_steps; sym_stack_free
    refine reaches_forget_vecHdr24 (rb0.x0 + 0x30#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 48 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 72 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
    unpack_cs hcs4; sym_ret
  · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcap0
    simp only [hc_ne, ↓reduceIte]
    sym_steps to 0xe8; sym_stack_free
    refine reaches_forget_vecHdr24 (rb0.x0 + 0x30#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 48 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 72 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_step; sym_bind_regs rbTail
    exact reaches_finish_tail_dealloc m rb0 rbTail bufPtr (104 * cap) pa sa
      (48 + m.freeStackNeed) hsd_pl hrt hm hsp0 (by omega) rfl (by prove_cs)
      ⟨‹bufPtr ≠ 0#64›, rfl⟩ (by sep_frame)

theorem handshake_drop_glue_chain_hrm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (ch : ProtoChainData)
    (pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueChainAtom.id) ctx
      (dropGlueChainSpec m.Heap m.Block selfPtr ch pa sa m.freeStackNeed) :=
  handshake_drop_glue_chain_of_code m selfPtr ch pa sa hpl (hrm_ctx_drop_chain hctx) hrt hm

end LibsignalBinary.Proofs.Cli.HandshakeDrops2
