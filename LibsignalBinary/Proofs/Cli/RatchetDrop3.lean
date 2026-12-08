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
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDrop1 -- proof-setup: allow-public-import

/-!
# Ratchet `drop_glue<Chain>` & `drop_glue<SessionStructure>` (`Cli.RatchetDrop3`)

Proves `0-sorry` `AbiCallOk` contracts `drop_glue_chain_atom_ok` (`dropChainAtom`, `104` B) and
`drop_glue_session_structure_atom_ok` (`dropSessionStructureAtom`, `344` B), plus reusable
`ProtoChainSliceOwn` drop-loop helpers, for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.RatchetDrop3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk MachineRegs CalleeSavedPreserved StackBelow
  SepProp SepPersistent Entails Reaches ReachesAt
  regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full sepConj_assoc emp_sepConj sepConj_mono_left bupd_frame_r
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.RustStd (rustDeallocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own
  ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn VecProtoMessageKeyOwn
  OptProtoChainKeyOwn ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn OptProtoChainOwn
  ProtoPendingPreKeyData OptPendingPreKeyOwn ProtoPendingKyberData OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx CliRatchetDecryptLoadedCtx)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  dropChainAtom dropSessionStructureAtom ctx_drop_chain_code ctx_drop_ss_code
  rd_ctx_drop_chain_code rd_ctx_drop_ss_code
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec dealloc_no_refund_in_rt_ctx reaches_pure_4th reaches_bind_framed
  reaches_finish_tail_dealloc_gen
  reaches_forget_ptsTo reaches_merge_uninit reaches_forget_vecHdr24
  reaches_forget_vec_data reaches_forget_niche_tail reaches_forget_u32_pad4
  ofNat64_eq_zero_iff ofNat64_eq_one_iff ofNat64_sub_one slt_one_eq_true_iff
  ofNat64_add_one_ne_zero CsAboveX22
)

/-- Minimal placement + deallocator assumptions needed by `drop_glue<Chain>` and
`drop_glue<SessionStructure>` (placement-remap friendly: zero `RuntimePlacement` dependency). -/
structure DropDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (freeStackNeed : Nat) : Prop where
  no_veneers : ∀ id off, pl.veneerAt id off = none
  dealloc : ∀ ptr req pa sa,
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec heap block ptr req pa sa freeStackNeed)

local macro "prove_cs" : tactic => `(tactic|
  (try dsimp only [CsAboveX22] at *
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
   | simp))

local macro "unpack_cs" h:ident : tactic => `(tactic|
  (dsimp only [CsAboveX22] at $h:ident;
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
    have hven := hpl.no_veneers (AtomSep.ObjLink.CodeAtom.id $atom) $callOff
    sym_steps; sym_call (hpl.dealloc bufPtr cap pa sa)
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
    have hven := hpl.no_veneers (AtomSep.ObjLink.CodeAtom.id $atom) $callOff
    sym_steps; sym_call (hpl.dealloc bufPtr cap pa sa)
    try sym_steps to $nextOff
    refine reaches_forget_vecHdr24 $vecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs })

set_option hygiene false in
local macro "seq_vec_cbz" "(" atom:ident "," callOff:num "," off2:num "," spE:term "," stCap:term "," vecPtr:term "," bs:term "," inv:term ")" : tactic => `(tactic|
  refine reaches_bind_framed (nextPc := pl.atomAddr (AtomSep.ObjLink.CodeAtom.id $atom) + BitVec.ofNat 64 $off2)
    (A := ctx ∗ regsOwn _ ∗ StackBelow $spE $stCap ∗ RustVecU8Own m.Block $vecPtr .full $bs ∗ m.Heap pa sa)
    (Q := ∃ₛ r : MachineRegs, ⌜$inv r⌝ ∗ regsOwn r ∗ StackBelow $spE $stCap ∗ ptsToUninit $vecPtr 24 ∗ m.Heap pa sa)
    (by sep_frame; exact Entails.rfl)
    (by unfold ReachesAt; sym_open_inv [RustVecU8Own]; drop_vec_cbz_step $atom $callOff $off2 $vecPtr)
    ?_)

set_option hygiene false in
local macro "seq_vec_slt" "(" atom:ident "," callOff:num "," off2:num "," spE:term "," stCap:term "," vecPtr:term "," bs:term "," inv:term ")" : tactic => `(tactic|
  refine reaches_bind_framed (nextPc := pl.atomAddr (AtomSep.ObjLink.CodeAtom.id $atom) + BitVec.ofNat 64 $off2)
    (A := ctx ∗ regsOwn _ ∗ StackBelow $spE $stCap ∗ RustVecU8Own m.Block $vecPtr .full $bs ∗ m.Heap pa sa)
    (Q := ∃ₛ r : MachineRegs, ⌜$inv r⌝ ∗ regsOwn r ∗ StackBelow $spE $stCap ∗ ptsToUninit $vecPtr 24 ∗ m.Heap pa sa)
    (by sep_frame; exact Entails.rfl)
    (by unfold ReachesAt; sym_open_inv [RustVecU8Own]; drop_vec_slt_step $atom $callOff $off2 $vecPtr)
    ?_)

/-! ## 1. `drop_glue<Chain>` (`dropChainAtom`, `104` B) -/

@[expose] def dropGlueChainSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (ch : ProtoChainData) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ ProtoChainOwn block selfPtr .full ch ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 104 ∗ heap physAvail slotsAvail

#derive_abi_frames dropGlueChainSpec

private theorem drop_mk_elem {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat)
    (hpl : DropDeps onExit pl ctx m.Heap m.Block m.freeStackNeed) (hcode : ctx ⊢ CodeAtomLoaded dropChainAtom pl)
    (spFrame : BitVec 64) (rb0 : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0)
    (x19v x20v x21v elemPtr : BitVec 64)
    (mk : ProtoMessageKeyData) (rb : MachineRegs)
    (hsp : rb.sp = spFrame) (hx19 : rb.x19 = x19v) (hx20 : rb.x20 = x20v)
    (hx21 : rb.x21 = x21v) (hx22 : rb.x22 = elemPtr + 0x30#64) (hcs0 : CsAboveX22 rb0 rb) :
    ReachesAt onExit (pl.atomAddr dropChainAtom.id + 0x70#64) (pl.atomAddr dropChainAtom.id + 0x64#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame m.freeStackNeed ∗
        ProtoMessageKeyOwn m.Block elemPtr .full mk ∗ m.Heap pa sa)
      (∃ₛ rb' : MachineRegs,
        ⌜rb'.sp = spFrame ∧ rb'.x19 = x19v ∧ rb'.x20 = x20v ∧ rb'.x21 = x21v ∧
          rb'.x22 = elemPtr + 0x30#64 ∧ CsAboveX22 rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow spFrame m.freeStackNeed ∗
        ptsToUninit elemPtr 104 ∗ m.Heap pa sa) := by
  unfold ReachesAt; sym_open_inv [ProtoMessageKeyOwn]
  have hr0 : rb = { rb with sp := spFrame, x19 := x19v, x20 := x20v, x21 := x21v, x22 := elemPtr + 0x30#64 } := by
    cases rb; subst hsp hx19 hx20 hx21 hx22; rfl
  rw [hr0]
  seq_vec_cbz (dropChainAtom, 0x80, 0x84, spFrame, m.freeStackNeed, elemPtr, mk.cipherKey,
    fun r => r.sp = spFrame ∧ r.x19 = x19v ∧ r.x20 = x20v ∧ r.x21 = x21v ∧ r.x22 = elemPtr + 0x30#64 ∧ CsAboveX22 rb0 r)
  sym_open_inv as ⟨rb1, hsp1, hx19_1, hx20_1, hx21_1, hx22_1, hcs1⟩
  have hr1 : rb1 = { rb1 with sp := spFrame, x19 := x19v, x20 := x20v, x21 := x21v, x22 := elemPtr + 0x30#64 } := by
    cases rb1; subst hsp1 hx19_1 hx20_1 hx21_1 hx22_1; rfl
  rw [hr1]
  seq_vec_cbz (dropChainAtom, 0x94, 0x98, spFrame, m.freeStackNeed, elemPtr + 24#64, mk.macKey,
    fun r => r.sp = spFrame ∧ r.x19 = x19v ∧ r.x20 = x20v ∧ r.x21 = x21v ∧ r.x22 = elemPtr + 0x30#64 ∧ CsAboveX22 rb0 r)
  sym_open_inv as ⟨rb2, hsp2, hx19_2, hx20_2, hx21_2, hx22_2, hcs2⟩
  have hr2 : rb2 = { rb2 with sp := spFrame, x19 := x19v, x20 := x20v, x21 := x21v, x22 := elemPtr + 0x30#64 } := by
    cases rb2; subst hsp2 hx19_2 hx20_2 hx21_2 hx22_2; rfl
  rw [hr2]
  seq_vec_cbz (dropChainAtom, 0xa8, 0xac, spFrame, m.freeStackNeed, elemPtr + 48#64, mk.iv,
    fun r => r.sp = spFrame ∧ r.x19 = x19v ∧ r.x20 = x20v ∧ r.x21 = x21v ∧ r.x22 = elemPtr + 0x30#64 ∧ CsAboveX22 rb0 r)
  sym_open_inv as ⟨rb3, hsp3, hx19_3, hx20_3, hx21_3, hx22_3, hcs3⟩
  have hr3 : rb3 = { rb3 with sp := spFrame, x19 := x19v, x20 := x20v, x21 := x21v, x22 := elemPtr + 0x30#64 } := by
    cases rb3; subst hsp3 hx19_3 hx20_3 hx21_3 hx22_3; rfl
  rw [hr3]
  seq_vec_cbz (dropChainAtom, 0xbc, 0x64, spFrame, m.freeStackNeed, elemPtr + 72#64, mk.seed,
    fun r => r.sp = spFrame ∧ r.x19 = x19v ∧ r.x20 = x20v ∧ r.x21 = x21v ∧ r.x22 = elemPtr + 0x30#64 ∧ CsAboveX22 rb0 r)
  sym_open_inv as ⟨rb4, hsp4, hx19_4, hx20_4, hx21_4, hx22_4, hcs4⟩
  rw [show elemPtr + 100#64 = (elemPtr + 96#64) + 4#64 by bv_omega]
  refine reaches_forget_u32_pad4 (elemPtr + 96#64) mk.index ‹pad.length = 4› (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit elemPtr 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit elemPtr 48 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit elemPtr 72 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit elemPtr 96 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_pack_post [rb4]

private theorem drop_mk_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat)
    (hpl : DropDeps onExit pl ctx m.Heap m.Block m.freeStackNeed) (hcode : ctx ⊢ CodeAtomLoaded dropChainAtom pl)
    (spFrame : BitVec 64) (rb0 : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0) (x19v x20v : BitVec 64) :
    ∀ (mk : ProtoMessageKeyData) (rest : List ProtoMessageKeyData) (elemPtr : BitVec 64) (rb : MachineRegs),
      (mk :: rest).length < 2 ^ 63 → elemPtr.toNat + 104 * (mk :: rest).length ≤ 2 ^ 64 →
      rb.sp = spFrame → rb.x19 = x19v → rb.x20 = x20v →
      rb.x21 = BitVec.ofNat 64 (mk :: rest).length → rb.x22 = elemPtr + 0x30#64 → CsAboveX22 rb0 rb →
      ReachesAt onExit (pl.atomAddr dropChainAtom.id + 0x70#64) (pl.atomAddr dropChainAtom.id + 0xc4#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame m.freeStackNeed ∗
          ProtoMessageKeySliceOwn m.Block elemPtr .full (mk :: rest) ∗ m.Heap pa sa)
        (∃ₛ rb' : MachineRegs,
          ⌜rb'.sp = spFrame ∧ rb'.x19 = x19v ∧ rb'.x20 = x20v ∧ CsAboveX22 rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spFrame m.freeStackNeed ∗
          ptsToUninit elemPtr (104 * (mk :: rest).length) ∗ m.Heap pa sa)
  | mk, rest, elemPtr, rb, hlen, hbnd, hsp, hx19, hx20, hx21, hx22, hcs0 => by
    unfold ReachesAt; dsimp only [ProtoMessageKeySliceOwn]
    have hone := drop_mk_elem m pa sa hpl hcode spFrame rb0 hsp_al x19v x20v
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
        have hih := drop_mk_loop m pa sa hpl hcode spFrame rb0 hsp_al x19v x20v
          mk2 rest2 (elemPtr + 104#64) rbNext
          (by simp only [List.length_cons] at hlen ⊢; omega) hbnd' rfl rfl rfl
          (by simpa [List.length_cons] using hsub) (by dsimp [rbNext]; bv_omega) (by prove_cs)
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hih ?_
        sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩
        refine reaches_merge_uninit elemPtr 104 (104 * (mk2 :: rest2).length)
          (by simp only [List.length_cons] at hbnd ⊢; omega) (by sep_frame; exact Entails.rfl) ?_
        rw [show 104 + 104 * (mk2 :: rest2).length = 104 * (mk :: mk2 :: rest2).length by
          simp only [List.length_cons]; omega]
        sym_pack_post [rb']

set_option maxHeartbeats 400000 in
theorem drop_glue_chain_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (hpl : DropDeps onExit pl ctx m.Heap m.Block m.freeStackNeed) (hcode : ctx ⊢ CodeAtomLoaded dropChainAtom pl) :
    AbiCallOk onExit (pl.atomAddr dropChainAtom.id) ctx
      (dropGlueChainSpec m.Heap m.Block selfPtr ch physAvail slotsAvail m.freeStackNeed) := by
  let pa := physAvail; let sa := slotsAvail
  have hven_tail := hpl.no_veneers dropChainAtom.id 0xe8
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueChainSpec]
  refine reaches_pure_4th fun hx0 => ?_; subst hx0
  sym_open_inv [ProtoChainOwn]
  sym_stack_alloc 48
  simp only [Nat.add_sub_cancel_left]
  sym_steps to 0x10
  seq_vec_cbz (dropChainAtom, 0x24, 0x28, rb0.sp - 48#64, m.freeStackNeed, rb0.x0, ch.senderRatchetKey,
    fun r => r.sp = rb0.sp - 48#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX22 rb0 r)
  sym_open_inv as ⟨rb1, hsp1, hx19_1, hcs1⟩
  have hr1 : rb1 = { rb1 with sp := rb0.sp - 48#64, x19 := rb0.x0 } := by cases rb1; subst hsp1 hx19_1; rfl
  rw [hr1]
  seq_vec_cbz (dropChainAtom, 0x38, 0x3c, rb0.sp - 48#64, m.freeStackNeed, rb0.x0 + 24#64, ch.senderRatchetKeyPrivate,
    fun r => r.sp = rb0.sp - 48#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX22 rb0 r)
  sym_open_inv as ⟨rb2, hsp2, hx19_2, hcs2⟩
  have hs_ck : ReachesAt onExit (pl.atomAddr dropChainAtom.id + 0x3c#64) (pl.atomAddr dropChainAtom.id + 0x54#64)
      (ctx ∗ regsOwn rb2 ∗ StackBelow (rb0.sp - 48#64) m.freeStackNeed ∗
        OptProtoChainKeyOwn m.Block (rb0.x0 + 72#64) .full ch.chainKey ∗ m.Heap pa sa)
      (∃ₛ rb3 : MachineRegs, ⌜rb3.sp = rb0.sp - 48#64 ∧ rb3.x19 = rb0.x0 ∧ CsAboveX22 rb0 rb3⌝ ∗
        regsOwn rb3 ∗ StackBelow (rb0.sp - 48#64) m.freeStackNeed ∗
        ptsToUninit (rb0.x0 + 72#64) 32 ∗ m.Heap pa sa) := by
    unfold ReachesAt
    have hr2 : rb2 = { rb2 with sp := rb0.sp - 48#64, x19 := rb0.x0 } := by cases rb2; subst hsp2 hx19_2; rfl
    rw [hr2]
    cases ch.chainKey with
    | none =>
      dsimp only [OptProtoChainKeyOwn]; sym_open_inv as ⟨tail, _, htail⟩
      sym_steps to 0x54
      refine reaches_forget_niche_tail (rb0.x0 + 72#64) vecNoneNicheWord 32 (by sep_frame; exact Entails.rfl) (by omega) ?_
      sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
    | some ck =>
      dsimp only [OptProtoChainKeyOwn]; sym_open_inv as ⟨pad, _, hpad⟩
      seq_vec_slt (dropChainAtom, 0x50, 0x54, rb0.sp - 48#64, m.freeStackNeed, rb0.x0 + 72#64, ck.key,
        fun r => r.sp = rb0.sp - 48#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX22 rb0 r)
      sym_open_inv as ⟨rb3, hsp3, hx19_3, hcs3⟩
      rw [show (rb0.x0 + 72#64) + 28#64 = ((rb0.x0 + 72#64) + 24#64) + 4#64 by bv_omega]
      refine reaches_forget_u32_pad4 ((rb0.x0 + 72#64) + 24#64) ck.index hpad (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (rb0.x0 + 72#64) 24 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_pack_post [rb3]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_ck ?_
  sym_open_inv as ⟨rb3, hsp3, hx19_3, hcs3⟩
  sym_open_inv [VecProtoMessageKeyOwn]
  have hs_mks : ReachesAt onExit (pl.atomAddr dropChainAtom.id + 0x54#64) (pl.atomAddr dropChainAtom.id + 0xc4#64)
      (ctx ∗ regsOwn rb3 ∗ StackBelow (rb0.sp - 48#64) m.freeStackNeed ∗
        ptsToU64 (rb0.x0 + 48#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 ((rb0.x0 + 48#64) + 8#64) .full bufPtr ∗
        ptsToU64 ((rb0.x0 + 48#64) + 16#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
        (if cap = 0 then emp
         else ProtoMessageKeySliceOwn m.Block bufPtr .full ch.messageKeys ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * ch.messageKeys.length))
             (104 * (cap - ch.messageKeys.length)) ∗
           m.Block bufPtr (104 * cap)) ∗ m.Heap pa sa)
      (∃ₛ rb4 : MachineRegs,
        ⌜rb4.sp = rb0.sp - 48#64 ∧ rb4.x19 = rb0.x0 ∧ rb4.x20 = bufPtr ∧ CsAboveX22 rb0 rb4⌝ ∗
        regsOwn rb4 ∗ StackBelow (rb0.sp - 48#64) m.freeStackNeed ∗
        ptsToU64 (rb0.x0 + 48#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 ((rb0.x0 + 48#64) + 8#64) .full bufPtr ∗
        ptsToU64 ((rb0.x0 + 48#64) + 16#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
        (if cap = 0 then emp else ptsToUninit bufPtr (104 * cap) ∗ m.Block bufPtr (104 * cap)) ∗
        m.Heap pa sa) := by
    unfold ReachesAt
    have hr3 : rb3 = { rb3 with sp := rb0.sp - 48#64, x19 := rb0.x0 } := by cases rb3; subst hsp3 hx19_3; rfl
    rw [hr3]
    cases hmk : ch.messageKeys with
    | nil =>
      simp only [List.length_nil, ProtoMessageKeySliceOwn, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, emp_sepConj]
      sym_steps to 0xc4; sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
    | cons mk rest =>
      have hmk_le : (mk :: rest).length ≤ cap := hmk ▸ ‹ch.messageKeys.length ≤ cap›
      have hc_ne : cap ≠ 0 := by simp only [List.length_cons] at hmk_le; omega
      simp only [hc_ne, ↓reduceIte]
      sym_steps to 0x58; sym_branch hcbz
      · exfalso; simp only [List.length_cons] at hmk_le hcbz
        have := (ofNat64_eq_zero_iff (by omega)).mp hcbz; omega
      · sym_steps to 0x70; sym_bind_regs rbEntry
        have hloop := drop_mk_loop m pa sa hpl hcode (rb0.sp - 48#64) rb0 (by bv_omega) rb0.x0 bufPtr
          mk rest bufPtr rbEntry (by simp only [List.length_cons] at hmk_le ⊢; omega) (by omega) rfl rfl rfl rfl rfl (by prove_cs)
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hloop ?_
        sym_open_inv as ⟨rb4, hsp4, hx19_4, hx20_4, hcs4⟩
        refine reaches_merge_uninit bufPtr (104 * (mk :: rest).length) (104 * (cap - (mk :: rest).length))
          (by omega) (by sep_frame; exact Entails.rfl) ?_
        rw [show 104 * (mk :: rest).length + 104 * (cap - (mk :: rest).length) = 104 * cap by
          rw [← Nat.mul_add, Nat.add_sub_of_le hmk_le]]
        sym_pack_post [rb4]
  refine reaches_bind_framed (by simp only [↓reduceIte]; sep_frame; exact Entails.rfl) hs_mks ?_
  sym_open_inv as ⟨rb4, hsp4, hx19_4, hx20_4, hcs4⟩
  have hr4 : rb4 = { rb4 with sp := rb0.sp - 48#64, x19 := rb0.x0, x20 := bufPtr } := by
    cases rb4; subst hsp4 hx19_4 hx20_4; rfl
  rw [hr4]
  refine reaches_merge_uninit rb0.x0 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0xc8; sym_branch hcap0
  · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0
    subst hc0; simp only [↓reduceIte]; sym_steps; sym_stack_free
    refine reaches_forget_vecHdr24 (rb0.x0 + 48#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 48 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 72 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
    unpack_cs hcs4; sym_ret
  · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcap0
    simp only [hc_ne, ↓reduceIte]; sym_steps to 0xe8; sym_stack_free
    refine reaches_forget_vecHdr24 (rb0.x0 + 48#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 48 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 72 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_step; sym_bind_regs rbTail
    exact reaches_finish_tail_dealloc_gen m.Heap m.Block m.freeStackNeed rb0 rbTail bufPtr (104 * cap) pa sa
      (48 + m.freeStackNeed) (hpl.dealloc bufPtr (104 * cap) pa sa) hsp0 (by omega) rfl (by prove_cs) ⟨‹bufPtr ≠ 0#64›, rfl⟩ (by sep_frame)

theorem drop_glue_chain_rd_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr dropChainAtom.id) ctx
      (dropGlueChainSpec m.Heap m.Block selfPtr ch physAvail slotsAvail m.freeStackNeed) :=
  drop_glue_chain_code_ok m selfPtr ch physAvail slotsAvail
    ⟨hpl.no_veneers, fun ptr req pa sa => dealloc_no_refund_in_rt_ctx m ptr req pa sa hpl.runtime hrt hm⟩
    (rd_ctx_drop_chain_code hctx)

theorem drop_glue_chain_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr dropChainAtom.id) ctx
      (dropGlueChainSpec m.Heap m.Block selfPtr ch physAvail slotsAvail m.freeStackNeed) :=
  drop_glue_chain_code_ok m selfPtr ch physAvail slotsAvail
    ⟨hpl.no_veneers, fun ptr req pa sa => dealloc_no_refund_in_rt_ctx m ptr req pa sa hpl.runtime hrt hm⟩
    (ctx_drop_chain_code hctx)

/-! ## 2. `drop_glue<SessionStructure>` (`dropSessionStructureAtom`, `344` B) -/

@[expose] def dropGlueSessionStructureSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (sd : ProtoSessionData) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr⌝ ∗ SessionStructureOwn block selfPtr .full sd ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 344 ∗ heap physAvail slotsAvail

#derive_abi_frames dropGlueSessionStructureSpec

private theorem uninit_of_ppk_tail_raw (p : BitVec 64) (tag : BitVec 32) {pad4 padEnd : List (BitVec 8)}
    (ts : BitVec 64) (spkId : BitVec 32) (hpad4 : pad4.length = 4) (hpadEnd : padEnd.length = 4) :
    (ptsToU32 (p + 24#64) .full tag ∗ ptsTo (p + 28#64) .full pad4 ∗
      ptsToU64 (p + 32#64) .full ts ∗ ptsToU32 (p + 40#64) .full spkId ∗ ptsTo (p + 44#64) .full padEnd) ⊢
      |==> ptsToUninit (p + 24#64) 24 := by
  have h1 : (ptsToU32 (p + 40#64) .full spkId ∗ ptsTo (p + 44#64) .full padEnd) =
      ptsTo (p + 40#64) .full (leBytes32 spkId ++ padEnd) := by
    have h := ptsTo_append (addr := p + 40#64) (dq := .full) (bs1 := leBytes32 spkId) (bs2 := padEnd) (by simp [hpadEnd])
    rw [show (leBytes32 spkId).length = 4 by simp, show (p + 40#64) + 4#64 = p + 44#64 by bv_omega] at h; exact h.symm
  have h2 : (ptsToU64 (p + 32#64) .full ts ∗ ptsTo (p + 40#64) .full (leBytes32 spkId ++ padEnd)) =
      ptsTo (p + 32#64) .full (leBytes64 ts ++ (leBytes32 spkId ++ padEnd)) := by
    have h := ptsTo_append (addr := p + 32#64) (dq := .full) (bs1 := leBytes64 ts) (bs2 := leBytes32 spkId ++ padEnd) (by simp [hpadEnd])
    rw [show (leBytes64 ts).length = 8 by simp, show (p + 32#64) + 8#64 = p + 40#64 by bv_omega] at h; exact h.symm
  have h0 : (ptsToU32 (p + 24#64) .full tag ∗ ptsTo (p + 28#64) .full pad4) =
      ptsTo (p + 24#64) .full (leBytes32 tag ++ pad4) := by
    have h := ptsTo_append (addr := p + 24#64) (dq := .full) (bs1 := leBytes32 tag) (bs2 := pad4) (by simp [hpad4])
    rw [show (leBytes32 tag).length = 4 by simp, show (p + 24#64) + 4#64 = p + 28#64 by bv_omega] at h; exact h.symm
  have h3 : (ptsTo (p + 24#64) .full (leBytes32 tag ++ pad4) ∗ ptsTo (p + 32#64) .full (leBytes64 ts ++ (leBytes32 spkId ++ padEnd))) =
      ptsTo (p + 24#64) .full ((leBytes32 tag ++ pad4) ++ (leBytes64 ts ++ (leBytes32 spkId ++ padEnd))) := by
    have h := ptsTo_append (addr := p + 24#64) (dq := .full) (bs1 := leBytes32 tag ++ pad4) (bs2 := leBytes64 ts ++ (leBytes32 spkId ++ padEnd)) (by simp [hpad4, hpadEnd])
    rw [show (leBytes32 tag ++ pad4).length = 8 by simp [hpad4], show (p + 24#64) + 8#64 = p + 32#64 by bv_omega] at h; exact h.symm
  rw [← sepConj_assoc (ptsToU32 _ _ _), h1, h2, h0, h3]
  exact (show ((leBytes32 tag ++ pad4) ++ (leBytes64 ts ++ (leBytes32 spkId ++ padEnd))).length = 24 by simp [hpad4, hpadEnd]) ▸
    ptsTo_uninit_of_full (p + 24#64) _

private theorem uninit_of_ppk_tail_none (p : BitVec 64) {padEnd : List (BitVec 8)}
    (ts : BitVec 64) (spkId : BitVec 32) (hpadEnd : padEnd.length = 4) :
    ((∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗ ptsToU32 (p + 24#64) .full 0#32 ∗ ptsTo (p + 28#64) .full padId) ∗
      ptsToU64 (p + 32#64) .full ts ∗ ptsToU32 (p + 40#64) .full spkId ∗ ptsTo (p + 44#64) .full padEnd) ⊢
      |==> ptsToUninit (p + 24#64) 24 := by
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun padId => ?_
  rw [sepConj_assoc, sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun hpad4 => ?_
  exact uninit_of_ppk_tail_raw p 0#32 ts spkId hpad4 hpadEnd

private theorem uninit_of_ppk_tail_some (p : BitVec 64) (id : BitVec 32) {padEnd : List (BitVec 8)}
    (ts : BitVec 64) (spkId : BitVec 32) (hpadEnd : padEnd.length = 4) :
    (ptsToU32 (p + 24#64) .full 1#32 ∗ ptsToU32 (p + 28#64) .full id ∗
      ptsToU64 (p + 32#64) .full ts ∗ ptsToU32 (p + 40#64) .full spkId ∗ ptsTo (p + 44#64) .full padEnd) ⊢
      |==> ptsToUninit (p + 24#64) 24 :=
  uninit_of_ppk_tail_raw p 1#32 ts spkId (by simp) hpadEnd

private theorem uninit_of_four_u32 (p : BitVec 64) (v0 v1 v2 v3 : BitVec 32) :
    (ptsToU32 p .full v0 ∗ ptsToU32 (p + 4#64) .full v1 ∗
      ptsToU32 (p + 8#64) .full v2 ∗ ptsToU32 (p + 12#64) .full v3) ⊢ |==> ptsToUninit p 16 := by
  have ha : (ptsToU32 (p + 8#64) .full v2 ∗ ptsToU32 (p + 12#64) .full v3) =
      ptsTo (p + 8#64) .full (leBytes32 v2 ++ leBytes32 v3) := by
    have h := ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := leBytes32 v2) (bs2 := leBytes32 v3) (by simp)
    rw [show (leBytes32 v2).length = 4 by simp, show (p + 8#64) + 4#64 = p + 12#64 by bv_omega] at h; exact h.symm
  have hb : (ptsToU32 (p + 4#64) .full v1 ∗ ptsTo (p + 8#64) .full (leBytes32 v2 ++ leBytes32 v3)) =
      ptsTo (p + 4#64) .full (leBytes32 v1 ++ (leBytes32 v2 ++ leBytes32 v3)) := by
    have h := ptsTo_append (addr := p + 4#64) (dq := .full) (bs1 := leBytes32 v1) (bs2 := leBytes32 v2 ++ leBytes32 v3) (by simp)
    rw [show (leBytes32 v1).length = 4 by simp, show (p + 4#64) + 4#64 = p + 8#64 by bv_omega] at h; exact h.symm
  have hc : (ptsToU32 p .full v0 ∗ ptsTo (p + 4#64) .full (leBytes32 v1 ++ (leBytes32 v2 ++ leBytes32 v3))) =
      ptsTo p .full (leBytes32 v0 ++ (leBytes32 v1 ++ (leBytes32 v2 ++ leBytes32 v3))) := by
    have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 v0) (bs2 := leBytes32 v1 ++ (leBytes32 v2 ++ leBytes32 v3)) (by simp)
    rw [show (leBytes32 v0).length = 4 by simp] at h; exact h.symm
  rw [ha, hb, hc]
  exact (show (leBytes32 v0 ++ (leBytes32 v1 ++ (leBytes32 v2 ++ leBytes32 v3))).length = 16 by simp) ▸
    ptsTo_uninit_of_full p _

private theorem drop_ss_chain_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat)
    (hpl : DropDeps onExit pl ctx m.Heap m.Block m.freeStackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded dropSessionStructureAtom pl)
    (hcode_ch : ctx ⊢ CodeAtomLoaded dropChainAtom pl)
    (spFrame : BitVec 64) (rb0 : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0)
    (x19v x20v : BitVec 64) :
    ∀ (ch : ProtoChainData) (rest : List ProtoChainData) (elemPtr : BitVec 64) (rb : MachineRegs),
      (ch :: rest).length < 2 ^ 63 → elemPtr.toNat + 104 * (ch :: rest).length ≤ 2 ^ 64 →
      rb.sp = spFrame → rb.x19 = x19v → rb.x20 = x20v →
      rb.x21 = elemPtr → rb.x22 = BitVec.ofNat 64 (ch :: rest).length → CsAboveX22 rb0 rb →
      ReachesAt onExit (pl.atomAddr dropSessionStructureAtom.id + 0x70#64)
        (pl.atomAddr dropSessionStructureAtom.id + 0x84#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame (48 + m.freeStackNeed) ∗
          ProtoChainSliceOwn m.Block elemPtr .full (ch :: rest) ∗ m.Heap pa sa)
        (∃ₛ rb' : MachineRegs,
          ⌜rb'.sp = spFrame ∧ rb'.x19 = x19v ∧ rb'.x20 = x20v ∧ CsAboveX22 rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spFrame (48 + m.freeStackNeed) ∗
          ptsToUninit elemPtr (104 * (ch :: rest).length) ∗ m.Heap pa sa)
  | ch, rest, elemPtr, rb, hlen, hbnd, hsp, hx19, hx20, hx21, hx22, hcs0 => by
    have hven_ch := hpl.no_veneers dropSessionStructureAtom.id 0x74
    unfold ReachesAt; dsimp only [ProtoChainSliceOwn]
    have hr0 : rb = { rb with sp := spFrame, x19 := x19v, x20 := x20v, x21 := elemPtr, x22 := BitVec.ofNat 64 (ch :: rest).length } := by
      cases rb; subst hsp hx19 hx20 hx21 hx22; rfl
    rw [hr0]
    sym_steps
    sym_call (drop_glue_chain_code_ok m elemPtr ch pa sa hpl hcode_ch)
    cases rest with
    | nil =>
      simp only [List.length_singleton, ProtoChainSliceOwn, Nat.mul_one]
      sym_steps to 0x84; sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
    | cons ch2 rest2 =>
      sym_steps to 0x80; sym_branch hne
      · have hsub := ofNat64_sub_one (n := (ch :: ch2 :: rest2).length) (by simp) hlen
        have hbnd' : (elemPtr + 104#64).toNat + 104 * (ch2 :: rest2).length ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, show (104#64 : BitVec 64).toNat = 104 from rfl,
            Nat.mod_eq_of_lt (by simp only [List.length_cons] at hbnd; omega)]
          simp only [List.length_cons] at hbnd ⊢; omega
        sym_bind_regs rbNext
        have hih := drop_ss_chain_loop m pa sa hpl hcode hcode_ch spFrame rb0 hsp_al x19v x20v
          ch2 rest2 (elemPtr + 104#64) rbNext
          (by simp only [List.length_cons] at hlen ⊢; omega) hbnd' rfl rfl rfl
          rfl (by simpa [List.length_cons] using hsub) (by prove_cs)
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hih ?_
        sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩
        refine reaches_merge_uninit elemPtr 104 (104 * (ch2 :: rest2).length)
          (by simp only [List.length_cons] at hbnd ⊢; omega) (by sep_frame; exact Entails.rfl) ?_
        rw [show 104 + 104 * (ch2 :: rest2).length = 104 * (ch :: ch2 :: rest2).length by
          simp only [List.length_cons]; omega]
        sym_pack_post [rb']
      · exfalso
        simp only [List.length_cons, bne_eq_false_iff_eq] at hlen hne
        have h1 := congrArg BitVec.toNat hne
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
        change rest2.length + 1 + 1 = 1 at h1; omega

set_option maxHeartbeats 400000 in
private theorem drop_ss_mid {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat)
    (hpl : DropDeps onExit pl ctx m.Heap m.Block m.freeStackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded dropSessionStructureAtom pl)
    (hcode_ch : ctx ⊢ CodeAtomLoaded dropChainAtom pl)
    (spFrame selfPtr : BitVec 64) (rb0 rb : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0)
    (scOpt : Option ProtoChainData) (rchs : List ProtoChainData)
    (hsp : rb.sp = spFrame) (hx19 : rb.x19 = selfPtr) (hcs0 : CsAboveX22 rb0 rb) :
    ReachesAt onExit (pl.atomAddr dropSessionStructureAtom.id + 0x50#64)
      (pl.atomAddr dropSessionStructureAtom.id + 0xa0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame (48 + m.freeStackNeed) ∗
        OptProtoChainOwn m.Block (selfPtr + 0x90#64) .full scOpt ∗
        VecProtoChainOwn m.Block (selfPtr + 0x48#64) .full rchs ∗ m.Heap pa sa)
      (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = selfPtr ∧ CsAboveX22 rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow spFrame (48 + m.freeStackNeed) ∗
        ptsToUninit (selfPtr + 0x90#64) 104 ∗ ptsToUninit (selfPtr + 0x48#64) 24 ∗ m.Heap pa sa) := by
  have hven_sc := hpl.no_veneers dropSessionStructureAtom.id 0x60
  have hven_rc := hpl.no_veneers dropSessionStructureAtom.id 0x9c
  unfold ReachesAt
  have hs_sc : ReachesAt onExit (pl.atomAddr dropSessionStructureAtom.id + 0x50#64)
      (pl.atomAddr dropSessionStructureAtom.id + 0x64#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame (48 + m.freeStackNeed) ∗
        OptProtoChainOwn m.Block (selfPtr + 0x90#64) .full scOpt ∗ m.Heap pa sa)
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spFrame ∧ rb1.x19 = selfPtr ∧ CsAboveX22 rb0 rb1⌝ ∗
        regsOwn rb1 ∗ StackBelow spFrame (48 + m.freeStackNeed) ∗
        ptsToUninit (selfPtr + 0x90#64) 104 ∗ m.Heap pa sa) := by
    unfold ReachesAt
    have hr : rb = { rb with sp := spFrame, x19 := selfPtr } := by cases rb; subst hsp hx19; rfl
    rw [hr]
    cases scOpt with
    | none =>
      dsimp only [OptProtoChainOwn]; sym_open_inv as ⟨tail, _, htail⟩
      sym_steps to 0x64
      refine reaches_forget_niche_tail (selfPtr + 0x90#64) vecNoneNicheWord 104 (by sep_frame; exact Entails.rfl) (by omega) ?_
      sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
    | some sc =>
      dsimp only [OptProtoChainOwn, ProtoChainOwn]
      conv in RustVecU8Own m.Block (selfPtr + 0x90#64) .full sc.senderRatchetKey =>
        dsimp only [RustVecU8Own]
      sym_open_inv
      simp only [↓reduceIte]
      sym_steps to 0x5c; sym_branch hcmn
      · exfalso; rw [ofNat64_add_one_ne_zero ‹cap < 2 ^ 63›] at hcmn; cases hcmn
      · have hrepack :
            (ptsToU64 (selfPtr + 0x90#64) .full (BitVec.ofNat 64 cap) ∗
              ptsToU64 ((selfPtr + 0x90#64) + 8#64) .full bufPtr ∗
              ptsToU64 ((selfPtr + 0x90#64) + 16#64) .full (BitVec.ofNat 64 sc.senderRatchetKey.length) ∗
              (if cap = 0 then emp
               else ptsTo bufPtr .full sc.senderRatchetKey ∗
                 ptsToUninit (bufPtr + BitVec.ofNat 64 sc.senderRatchetKey.length) (cap - sc.senderRatchetKey.length) ∗
                 m.Block bufPtr cap) ∗
              RustVecU8Own m.Block ((selfPtr + 0x90#64) + 24#64) .full sc.senderRatchetKeyPrivate ∗
              VecProtoMessageKeyOwn m.Block ((selfPtr + 0x90#64) + 48#64) .full sc.messageKeys ∗
              OptProtoChainKeyOwn m.Block ((selfPtr + 0x90#64) + 72#64) .full sc.chainKey) ⊢
            ProtoChainOwn m.Block (selfPtr + 0x90#64) .full sc := by
          dsimp only [ProtoChainOwn, RustVecU8Own]
          sym_pack_post [cap, bufPtr]
          simp only [↓reduceIte]; sep_frame
        sep_rw [hrepack]
        sym_call (drop_glue_chain_code_ok m (selfPtr + 0x90#64) sc pa sa hpl hcode_ch)
        sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_sc ?_
  sym_open_inv as ⟨rb1, hsp1, hx19_1, hcs1⟩
  sym_open_inv [VecProtoChainOwn]
  have hs_rc : ReachesAt onExit (pl.atomAddr dropSessionStructureAtom.id + 0x64#64)
      (pl.atomAddr dropSessionStructureAtom.id + 0x84#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow spFrame (48 + m.freeStackNeed) ∗
        ptsToU64 (selfPtr + 0x48#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 ((selfPtr + 0x48#64) + 8#64) .full bufPtr ∗
        ptsToU64 ((selfPtr + 0x48#64) + 16#64) .full (BitVec.ofNat 64 rchs.length) ∗
        (if cap = 0 then emp
         else ProtoChainSliceOwn m.Block bufPtr .full rchs ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * rchs.length)) (104 * (cap - rchs.length)) ∗
           m.Block bufPtr (104 * cap)) ∗ m.Heap pa sa)
      (∃ₛ rb2 : MachineRegs,
        ⌜rb2.sp = spFrame ∧ rb2.x19 = selfPtr ∧ rb2.x20 = bufPtr ∧ CsAboveX22 rb0 rb2⌝ ∗
        regsOwn rb2 ∗ StackBelow spFrame (48 + m.freeStackNeed) ∗
        ptsToU64 (selfPtr + 0x48#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 ((selfPtr + 0x48#64) + 8#64) .full bufPtr ∗
        ptsToU64 ((selfPtr + 0x48#64) + 16#64) .full (BitVec.ofNat 64 rchs.length) ∗
        (if cap = 0 then emp else ptsToUninit bufPtr (104 * cap) ∗ m.Block bufPtr (104 * cap)) ∗
        m.Heap pa sa) := by
    unfold ReachesAt
    have hr1 : rb1 = { rb1 with sp := spFrame, x19 := selfPtr } := by cases rb1; subst hsp1 hx19_1; rfl
    rw [hr1, show (selfPtr + 0x48#64) + 8#64 = selfPtr + 0x50#64 by bv_omega,
      show (selfPtr + 0x48#64) + 16#64 = selfPtr + 0x58#64 by bv_omega]
    cases rchs with
    | nil =>
      simp only [List.length_nil, ProtoChainSliceOwn, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, emp_sepConj]
      sym_steps to 0x84; sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
    | cons ch rest =>
      have hc_ne : cap ≠ 0 := by simp only [List.length_cons] at ‹(ch :: rest).length ≤ cap›; omega
      simp only [hc_ne, ↓reduceIte]
      sym_steps to 0x68; sym_branch hcbz
      · exfalso; simp only [List.length_cons] at *
        have := (ofNat64_eq_zero_iff (by omega)).mp hcbz; omega
      · sym_steps to 0x70; sym_bind_regs rbEntry
        have hloop := drop_ss_chain_loop m pa sa hpl hcode hcode_ch spFrame rb0 hsp_al selfPtr bufPtr
          ch rest bufPtr rbEntry (by omega) (by omega) rfl rfl rfl rfl rfl (by prove_cs)
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hloop ?_
        sym_open_inv as ⟨rb2, hsp2, hx19_2, hx20_2, hcs2⟩
        refine reaches_merge_uninit bufPtr (104 * (ch :: rest).length) (104 * (cap - (ch :: rest).length))
          (by omega) (by sep_frame; exact Entails.rfl) ?_
        rw [show 104 * (ch :: rest).length + 104 * (cap - (ch :: rest).length) = 104 * cap by
          rw [← Nat.mul_add, Nat.add_sub_of_le ‹(ch :: rest).length ≤ cap›]]
        sym_pack_post [rb2]
  refine reaches_bind_framed (by simp only [↓reduceIte]; sep_frame; exact Entails.rfl) hs_rc ?_
  sym_open_inv as ⟨rb2, hsp2, hx19_2, hx20_2, hcs2⟩
  have hr2 : rb2 = { rb2 with sp := spFrame, x19 := selfPtr, x20 := bufPtr } := by
    cases rb2; subst hsp2 hx19_2 hx20_2; rfl
  rw [hr2]
  sym_steps to 0x88; sym_branch hcap0
  · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0
    subst hc0; simp only [↓reduceIte]
    refine reaches_forget_vecHdr24 (selfPtr + 0x48#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
  · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcap0
    simp only [hc_ne, ↓reduceIte]
    sym_steps; sym_call (hpl.dealloc bufPtr (104 * cap) pa sa)
    refine reaches_forget_vecHdr24 (selfPtr + 0x48#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs

set_option maxHeartbeats 400000 in
theorem drop_glue_session_structure_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (sd : ProtoSessionData) (physAvail slotsAvail : Nat)
    (hpl : DropDeps onExit pl ctx m.Heap m.Block m.freeStackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded dropSessionStructureAtom pl)
    (hcode_ch : ctx ⊢ CodeAtomLoaded dropChainAtom pl) :
    AbiCallOk onExit (pl.atomAddr dropSessionStructureAtom.id) ctx
      (dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd physAvail slotsAvail m.freeStackNeed) := by
  let pa := physAvail; let sa := slotsAvail
  have hven_tail := hpl.no_veneers dropSessionStructureAtom.id 0x100
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueSessionStructureSpec]
  refine reaches_pure_4th fun hx0 => ?_; subst hx0
  sym_open_inv [SessionStructureOwn]
  sym_stack_alloc 48
  rw [show 96 + m.freeStackNeed - 48 = 48 + m.freeStackNeed by omega]
  have hsp_al : (rb0.sp - 48#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 48 ≤ rb0.sp.toNat; omega)]
    change (rb0.sp.toNat - 48) % 16 = 0; omega
  sym_steps to 0x10
  seq_vec_cbz (dropSessionStructureAtom, 0x24, 0x28, rb0.sp - 48#64, 48 + m.freeStackNeed,
    rb0.x0, sd.localIdentityPublic, fun r => r.sp = rb0.sp - 48#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX22 rb0 r)
  sym_open_inv as ⟨rb1, hsp1, hx19_1, hcs1⟩
  have hr1 : rb1 = { rb1 with sp := rb0.sp - 48#64, x19 := rb0.x0 } := by cases rb1; subst hsp1 hx19_1; rfl
  rw [hr1]
  seq_vec_cbz (dropSessionStructureAtom, 0x38, 0x3c, rb0.sp - 48#64, 48 + m.freeStackNeed,
    rb0.x0 + 0x18#64, sd.remoteIdentityPublic, fun r => r.sp = rb0.sp - 48#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX22 rb0 r)
  sym_open_inv as ⟨rb2, hsp2, hx19_2, hcs2⟩
  have hr2 : rb2 = { rb2 with sp := rb0.sp - 48#64, x19 := rb0.x0 } := by cases rb2; subst hsp2 hx19_2; rfl
  rw [hr2]
  seq_vec_cbz (dropSessionStructureAtom, 0x4c, 0x50, rb0.sp - 48#64, 48 + m.freeStackNeed,
    rb0.x0 + 0x30#64, sd.rootKey, fun r => r.sp = rb0.sp - 48#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX22 rb0 r)
  sym_open_inv as ⟨rb3, hsp3, hx19_3, hcs3⟩
  have hmid := drop_ss_mid m pa sa hpl hcode hcode_ch (rb0.sp - 48#64) rb0.x0 rb0 rb3 hsp_al
    sd.senderChain sd.receiverChains hsp3 hx19_3 hcs3
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hmid ?_
  sym_open_inv as ⟨rb4, hsp4, hx19_4, hcs4⟩
  have hs_ppk : ReachesAt onExit (pl.atomAddr dropSessionStructureAtom.id + 0xa0#64)
      (pl.atomAddr dropSessionStructureAtom.id + 0xb8#64)
      (ctx ∗ regsOwn rb4 ∗ StackBelow (rb0.sp - 48#64) (48 + m.freeStackNeed) ∗
        OptPendingPreKeyOwn m.Block (rb0.x0 + 0xf8#64) .full sd.pendingPreKey ∗ m.Heap pa sa)
      (∃ₛ rb5 : MachineRegs, ⌜rb5.sp = rb0.sp - 48#64 ∧ rb5.x19 = rb0.x0 ∧ CsAboveX22 rb0 rb5⌝ ∗
        regsOwn rb5 ∗ StackBelow (rb0.sp - 48#64) (48 + m.freeStackNeed) ∗
        ptsToUninit (rb0.x0 + 0xf8#64) 48 ∗ m.Heap pa sa) := by
    unfold ReachesAt
    have hr4 : rb4 = { rb4 with sp := rb0.sp - 48#64, x19 := rb0.x0 } := by cases rb4; subst hsp4 hx19_4; rfl
    rw [hr4]
    cases sd.pendingPreKey with
    | none =>
      dsimp only [OptPendingPreKeyOwn]; sym_open_inv as ⟨tail, _, htail⟩
      sym_steps to 0xb8
      refine reaches_forget_niche_tail (rb0.x0 + 0xf8#64) vecNoneNicheWord 48 (by sep_frame; exact Entails.rfl) (by omega) ?_
      sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
    | some p =>
      dsimp only [OptPendingPreKeyOwn]; sym_open_inv as ⟨padEnd, _, hpadEnd⟩
      seq_vec_slt (dropSessionStructureAtom, 0xb4, 0xb8, rb0.sp - 48#64, 48 + m.freeStackNeed,
        rb0.x0 + 0xf8#64, p.baseKey, fun r => r.sp = rb0.sp - 48#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX22 rb0 r)
      sym_open_inv as ⟨rb5, hsp5, hx19_5, hcs5⟩
      cases hpki : p.preKeyId with
      | none =>
        simp only
        refine Reaches.bupd_left
          (Entails.trans (by sep_frame; exact Entails.rfl)
            (Entails.trans (sepConj_mono_left _ (uninit_of_ppk_tail_none (rb0.x0 + 0xf8#64) p.timestamp p.signedPreKeyId hpadEnd))
              (bupd_frame_r _ _))) ?_
        refine reaches_merge_uninit (rb0.x0 + 0xf8#64) 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
        sym_pack_post [rb5]
      | some id =>
        simp only
        refine Reaches.bupd_left
          (Entails.trans (by sep_frame; exact Entails.rfl)
            (Entails.trans (sepConj_mono_left _ (uninit_of_ppk_tail_some (rb0.x0 + 0xf8#64) id p.timestamp p.signedPreKeyId hpadEnd))
              (bupd_frame_r _ _))) ?_
        refine reaches_merge_uninit (rb0.x0 + 0xf8#64) 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
        sym_pack_post [rb5]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_ppk ?_
  sym_open_inv as ⟨rb5, hsp5, hx19_5, hcs5⟩
  have hs_pk : ReachesAt onExit (pl.atomAddr dropSessionStructureAtom.id + 0xb8#64)
      (pl.atomAddr dropSessionStructureAtom.id + 0xd0#64)
      (ctx ∗ regsOwn rb5 ∗ StackBelow (rb0.sp - 48#64) (48 + m.freeStackNeed) ∗
        OptPendingKyberOwn m.Block (rb0.x0 + 0x128#64) .full sd.pendingKyberPreKey ∗ m.Heap pa sa)
      (∃ₛ rb6 : MachineRegs, ⌜rb6.sp = rb0.sp - 48#64 ∧ rb6.x19 = rb0.x0 ∧ CsAboveX22 rb0 rb6⌝ ∗
        regsOwn rb6 ∗ StackBelow (rb0.sp - 48#64) (48 + m.freeStackNeed) ∗
        ptsToUninit (rb0.x0 + 0x128#64) 32 ∗ m.Heap pa sa) := by
    unfold ReachesAt
    have hr5 : rb5 = { rb5 with sp := rb0.sp - 48#64, x19 := rb0.x0 } := by cases rb5; subst hsp5 hx19_5; rfl
    rw [hr5]
    cases sd.pendingKyberPreKey with
    | none =>
      dsimp only [OptPendingKyberOwn]; sym_open_inv as ⟨tail, _, htail⟩
      sym_steps to 0xd0
      refine reaches_forget_niche_tail (rb0.x0 + 0x128#64) vecNoneNicheWord 32 (by sep_frame; exact Entails.rfl) (by omega) ?_
      sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
    | some p =>
      dsimp only [OptPendingKyberOwn]; sym_open_inv as ⟨pad, _, hpad⟩
      seq_vec_slt (dropSessionStructureAtom, 0xcc, 0xd0, rb0.sp - 48#64, 48 + m.freeStackNeed,
        rb0.x0 + 0x128#64, p.ciphertext, fun r => r.sp = rb0.sp - 48#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX22 rb0 r)
      sym_open_inv as ⟨rb6, hsp6, hx19_6, hcs6⟩
      rw [show (rb0.x0 + 0x128#64) + 28#64 = ((rb0.x0 + 0x128#64) + 24#64) + 4#64 by bv_omega]
      refine reaches_forget_u32_pad4 ((rb0.x0 + 0x128#64) + 24#64) p.preKeyId hpad (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (rb0.x0 + 0x128#64) 24 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_pack_post [rb6]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_pk ?_
  sym_open_inv as ⟨rb6, hsp6, hx19_6, hcs6⟩
  have hr6 : rb6 = { rb6 with sp := rb0.sp - 48#64, x19 := rb0.x0 } := by cases rb6; subst hsp6 hx19_6; rfl
  rw [hr6]
  seq_vec_cbz (dropSessionStructureAtom, 0xe0, 0xe4, rb0.sp - 48#64, 48 + m.freeStackNeed,
    rb0.x0 + 0x60#64, sd.aliceBaseKey, fun r => r.sp = rb0.sp - 48#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX22 rb0 r)
  sym_open_inv as ⟨rb7, hsp7, hx19_7, hcs7⟩
  rw [show rb0.x0 + 0x14c#64 = (rb0.x0 + 0x148#64) + 4#64 by bv_omega,
    show rb0.x0 + 0x150#64 = (rb0.x0 + 0x148#64) + 8#64 by bv_omega,
    show rb0.x0 + 0x154#64 = (rb0.x0 + 0x148#64) + 12#64 by bv_omega]
  refine Reaches.bupd_left
    (Entails.trans (by sep_frame; exact Entails.rfl)
      (Entails.trans
        (sepConj_mono_left _
          (uninit_of_four_u32 (rb0.x0 + 0x148#64)
            sd.sessionVersion sd.previousCounter sd.remoteRegistrationId sd.localRegistrationId))
        (bupd_frame_r _ _))) ?_
  refine reaches_merge_uninit rb0.x0 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit rb0.x0 48 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit rb0.x0 72 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit rb0.x0 96 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.x0 + 0x90#64) 104 48 (by decide)
    (by rw [show (rb0.x0 + 0x90#64) + 104#64 = rb0.x0 + 0xf8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.x0 + 0x90#64) 152 32 (by decide)
    (by rw [show (rb0.x0 + 0x90#64) + 152#64 = rb0.x0 + 0x128#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.x0 + 0x90#64) 184 16 (by decide)
    (by rw [show (rb0.x0 + 0x90#64) + 184#64 = rb0.x0 + 0x148#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  sym_open_inv [RustVecU8Own]
  have hr7 : rb7 = { rb7 with sp := rb0.sp - 48#64, x19 := rb0.x0 } := by cases rb7; subst hsp7 hx19_7; rfl
  rw [hr7]
  sym_steps to 0xe8; sym_branch hcap0
  · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0
    subst hc0; simp only [↓reduceIte]; sym_steps; sym_stack_free
    refine reaches_forget_vecHdr24 (rb0.x0 + 0x78#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 120 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 144 200 (by decide) (by sep_frame; exact Entails.rfl) ?_
    unpack_cs hcs7; sym_ret
  · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcap0
    simp only [hc_ne, ↓reduceIte]
    refine reaches_forget_vec_data bufPtr cap sd.pqRatchetState (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x100; sym_stack_free
    refine reaches_forget_vecHdr24 (rb0.x0 + 0x78#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 120 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 144 200 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_step; sym_bind_regs rbTail
    exact reaches_finish_tail_dealloc_gen m.Heap m.Block m.freeStackNeed rb0 rbTail bufPtr cap pa sa
      (96 + m.freeStackNeed) (hpl.dealloc bufPtr cap pa sa) hsp0 (by omega) rfl (by prove_cs) ⟨‹bufPtr ≠ 0#64›, rfl⟩ (by sep_frame)

theorem drop_glue_session_structure_rd_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (sd : ProtoSessionData) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr dropSessionStructureAtom.id) ctx
      (dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd physAvail slotsAvail m.freeStackNeed) :=
  drop_glue_session_structure_code_ok m selfPtr sd physAvail slotsAvail
    ⟨hpl.no_veneers, fun ptr req pa sa => dealloc_no_refund_in_rt_ctx m ptr req pa sa hpl.runtime hrt hm⟩
    (rd_ctx_drop_ss_code hctx) (rd_ctx_drop_chain_code hctx)

theorem drop_glue_session_structure_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (sd : ProtoSessionData) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr dropSessionStructureAtom.id) ctx
      (dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd physAvail slotsAvail m.freeStackNeed) :=
  drop_glue_session_structure_code_ok m selfPtr sd physAvail slotsAvail
    ⟨hpl.no_veneers, fun ptr req pa sa => dealloc_no_refund_in_rt_ctx m ptr req pa sa hpl.runtime hrt hm⟩
    (ctx_drop_ss_code hctx) (ctx_drop_chain_code hctx)

end LibsignalBinary.Proofs.Cli.RatchetDrop3
