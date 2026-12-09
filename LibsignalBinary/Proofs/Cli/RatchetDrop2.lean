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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.RatchetDrop1

/-!
# Ratchet `drop_glue<CiphertextMessage>` (`Cli.RatchetDrop2`)

Proves `0-sorry` `AbiCallOk` contract `drop_glue_ciphertext_atom_ok` for `dropCiphertextAtom`
(`0x24eaa0`, `248`-byte `CiphertextMessage`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.RatchetDrop2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk MachineRegs CalleeSavedPreserved StackBelow
  SepProp SepPersistent Entails Reaches ReachesAt
  regsOwn emp ptsTo ptsToU64 ptsToUninit
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord RustBoxSliceOwn OptBoxSliceOwn RustVecU8Own
  PublicKeyAt IdentityKeyAt SignalMessageOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement CliHrmLoadedCtx CliRatchetDecryptLoadedCtx cliHrmLoadedCtx_to_ratchetDecrypt
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  OptKyberPayloadOwn PreKeySignalMessageOwn CiphertextMessageVal CiphertextMessageOwn
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (dropCiphertextAtom rd_ctx_drop_ciphertext_code)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  dealloc_no_refund_in_hrm_ctx reaches_pure_4th reaches_bind_framed reaches_finish_tail_dealloc
  reaches_forget_ptsTo reaches_merge_uninit reaches_forget_vecHdr24 reaches_forget_pair16
  reaches_forget_vec_data reaches_forget_niche_tail reaches_forget_u32_pad4
  reaches_forget_u32_u32_u8_pad7 reaches_forget_opt_pre_key_id
  ofNat64_toNat ofNat64_eq_zero_iff CsAboveX20 CsAboveX19
)

local macro "prove_cs" : tactic => `(tactic|
  (try dsimp only [CsAboveX20, CsAboveX19] at *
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
  (dsimp only [CsAboveX20, CsAboveX19] at $h:ident;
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
    sym_steps; sym_call (dealloc_no_refund_in_hrm_ctx m bufPtr cap pa sa hpl hrt hm)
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
local macro "drop_box_cbz_step" "(" atom:ident "," callOff:num "," nextOff:num "," boxPtr:term "," bs:term "," bptr:ident ")" : tactic => `(tactic| {
  have _hcode_local : ctx ⊢ CodeAtomLoaded $atom pl := hcode
  try sym_steps
  sym_branch hcbz
  · have hl0 : ($bs).length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz
    simp only [hl0, ↓reduceIte]
    refine reaches_forget_pair16 $boxPtr _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
  · have hl_ne : ($bs).length ≠ 0 := fun h0 => by rw [h0] at hcbz; simp at hcbz
    simp only [hl_ne, ↓reduceIte]
    refine reaches_forget_ptsTo $bptr ($bs).length (by sep_frame; exact Entails.rfl) rfl ?_
    have hven := hpl.no_veneers (AtomSep.ObjLink.CodeAtom.id $atom) $callOff
    sym_steps; sym_call (dealloc_no_refund_in_hrm_ctx m $bptr ($bs).length pa sa hpl hrt hm)
    try sym_steps to $nextOff
    refine reaches_forget_pair16 $boxPtr _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs })

set_option hygiene false in
local macro "seq_box_cbz" "(" atom:ident "," callOff:num "," off2:num "," spE:term "," stCap:term "," boxPtr:term "," bs:term "," inv:term ")" : tactic => `(tactic|
  refine reaches_bind_framed (nextPc := pl.atomAddr (AtomSep.ObjLink.CodeAtom.id $atom) + BitVec.ofNat 64 $off2)
    (A := ctx ∗ regsOwn _ ∗ StackBelow $spE $stCap ∗ RustBoxSliceOwn m.Block $boxPtr .full $bs ∗ m.Heap pa sa)
    (Q := ∃ₛ r : MachineRegs, ⌜$inv r⌝ ∗ regsOwn r ∗ StackBelow $spE $stCap ∗ ptsToUninit $boxPtr 16 ∗ m.Heap pa sa)
    (by sep_frame; exact Entails.rfl)
    (by
      unfold ReachesAt
      dsimp only [RustBoxSliceOwn]
      sym_open_inv as ⟨boxBufPtr, _, _, _, _⟩
      drop_box_cbz_step ($atom, $callOff, $off2, $boxPtr, $bs, boxBufPtr))
    ?_)

set_option hygiene false in
local macro "seq_opt_box_cbz" "(" atom:ident "," callOff:num "," off2:num "," spE:term "," stCap:term "," optPtr:term "," optVal:ident "," inv:term ")" : tactic => `(tactic|
  refine reaches_bind_framed (nextPc := pl.atomAddr (AtomSep.ObjLink.CodeAtom.id $atom) + BitVec.ofNat 64 $off2)
    (A := ctx ∗ regsOwn _ ∗ StackBelow $spE $stCap ∗ OptBoxSliceOwn m.Block $optPtr .full $optVal ∗ m.Heap pa sa)
    (Q := ∃ₛ r : MachineRegs, ⌜$inv r⌝ ∗ regsOwn r ∗ StackBelow $spE $stCap ∗ ptsToUninit $optPtr 16 ∗ m.Heap pa sa)
    (by sep_frame; exact Entails.rfl)
    (by
      unfold ReachesAt
      cases $optVal:ident with
      | none =>
        dsimp only [OptBoxSliceOwn]; sym_open_inv
        sym_steps to $off2
        refine reaches_forget_niche_tail $optPtr 0#64 16 (by sep_frame; exact Entails.rfl) (by omega) ?_
        sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
      | some bs_box =>
        dsimp only [OptBoxSliceOwn, RustBoxSliceOwn]
        sym_open_inv as ⟨optBufPtr, _, _, hopt_ne, _⟩
        sym_steps; sym_branch hptr0
        · exfalso; exact hopt_ne (beq_iff_eq.mp hptr0)
        · drop_box_cbz_step ($atom, $callOff, $off2, $optPtr, bs_box, optBufPtr))
    ?_)

@[expose] def dropGlueCiphertextSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (cm : CiphertextMessageVal) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr⌝ ∗ CiphertextMessageOwn block selfPtr .full cm ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 248 ∗ heap physAvail slotsAvail

#derive_abi_frames dropGlueCiphertextSpec

private theorem cap_msb_false {cap : Nat} (h63 : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap).msb = false := by
  rw [BitVec.msb_eq_toNat, ofNat64_toNat (by omega)]
  exact decide_eq_false (by omega)

set_option maxHeartbeats 400000 in
private theorem drop_ciphertext_signal {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 : MachineRegs) (sm : SignalMessage) (addrs : Option (List (BitVec 8)))
    (pa sa : Nat) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    Reaches onExit (pl.atomAddr dropCiphertextAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (32 + m.freeStackNeed) ∗
        (CiphertextMessageOwn m.Block rb0.x0 .full (.signal sm addrs) ∗ m.Heap pa sa))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (32 + m.freeStackNeed) ∗
        (ptsToUninit rb0.x0 248 ∗ m.Heap pa sa)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropCiphertextAtom pl := rd_ctx_drop_ciphertext_code hctx
  have hven150 := hpl.no_veneers dropCiphertextAtom.id 0x150
  dsimp only [CiphertextMessageOwn]
  sym_open_inv [SignalMessageOwn, PublicKeyAt]
  refine reaches_forget_ptsTo (rb0.x0 + 0x80#64) 120 (by sep_frame; exact Entails.rfl) ‹tail120.length = 120› ?_
  refine reaches_forget_ptsTo ((rb0.x0 + 8#64) + 0x38#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  rw [show (rb0.x0 + 8#64) + 0x6c#64 = ((rb0.x0 + 8#64) + 0x68#64) + 4#64 by bv_omega,
    show (rb0.x0 + 8#64) + 0x70#64 = ((rb0.x0 + 8#64) + 0x68#64) + 8#64 by bv_omega,
    show (rb0.x0 + 8#64) + 0x71#64 = ((rb0.x0 + 8#64) + 0x68#64) + 9#64 by bv_omega]
  refine reaches_forget_u32_u32_u8_pad7 ((rb0.x0 + 8#64) + 0x68#64)
    sm.counter sm.previousCounter sm.messageVersion ‹pad.length = 7› (by sep_frame; exact Entails.rfl) ?_
  sym_stack_alloc 32
  simp only [Nat.add_sub_cancel_left]
  sym_steps to 0x20
  simp only [(by decide : speTagBaseWord.msb = true),
    (by decide : speTagBaseWord ^^^ 9223372036854775808#64 = 0#64), ↓reduceIte]
  sym_branch hcbz8
  refine reaches_forget_ptsTo rb0.x0 8 (bs := leBytes64 speTagBaseWord)
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  rw [show (rb0.x0 + 8#64) + 0x18#64 = rb0.x0 + 0x20#64 by bv_omega,
    show (rb0.x0 + 8#64) + 0x58#64 = rb0.x0 + 0x60#64 by bv_omega,
    show (rb0.x0 + 8#64) + 0x28#64 = rb0.x0 + 0x30#64 by bv_omega,
    show (rb0.x0 + 8#64) + 0x38#64 = rb0.x0 + 0x40#64 by bv_omega,
    show (rb0.x0 + 8#64) + 0x68#64 = rb0.x0 + 0x70#64 by bv_omega]
  seq_box_cbz (dropCiphertextAtom, 0x104, 0x108, rb0.sp - 32#64, m.freeStackNeed,
    rb0.x0 + 0x20#64, sm.ciphertext, fun r => r.sp = rb0.sp - 32#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX20 rb0 r)
  sym_open_inv as ⟨rb1, hsp1, hx19_1, hcs1⟩
  have hr1 : rb1 = { rb1 with sp := rb0.sp - 32#64, x19 := rb0.x0 } := by cases rb1; subst hsp1 hx19_1; rfl
  rw [hr1]
  seq_vec_cbz (dropCiphertextAtom, 0x118, 0x11c, rb0.sp - 32#64, m.freeStackNeed,
    rb0.x0 + 8#64, sm.pqRatchet, fun r => r.sp = rb0.sp - 32#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX20 rb0 r)
  sym_open_inv as ⟨rb2, hsp2, hx19_2, hcs2⟩
  have hr2 : rb2 = { rb2 with sp := rb0.sp - 32#64, x19 := rb0.x0 } := by cases rb2; subst hsp2 hx19_2; rfl
  rw [hr2]
  seq_opt_box_cbz (dropCiphertextAtom, 0x130, 0x134, rb0.sp - 32#64, m.freeStackNeed,
    rb0.x0 + 0x60#64, addrs, fun r => r.sp = rb0.sp - 32#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX20 rb0 r)
  sym_open_inv as ⟨rb3, hsp3, hx19_3, hcs3⟩
  sym_open_inv [RustBoxSliceOwn]
  have hr3 : rb3 = { rb3 with sp := rb0.sp - 32#64, x19 := rb0.x0 } := by cases rb3; subst hsp3 hx19_3; rfl
  rw [hr3, show (rb0.x0 + 0x30#64) + 8#64 = rb0.x0 + 0x38#64 by bv_omega]
  refine reaches_merge_uninit rb0.x0 8 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit rb0.x0 32 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.x0 + 0x40#64) 32 16 (by decide)
    (by rw [show (rb0.x0 + 0x40#64) + 32#64 = rb0.x0 + 0x60#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.x0 + 0x40#64) 48 16 (by decide)
    (by rw [show (rb0.x0 + 0x40#64) + 48#64 = rb0.x0 + 0x70#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.x0 + 0x40#64) 64 120 (by decide)
    (by rw [show (rb0.x0 + 0x40#64) + 64#64 = rb0.x0 + 0x80#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x138; sym_branch hlen0
  · have hl0 : sm.serialized.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hlen0
    simp only [hl0, ↓reduceIte]; sym_steps; sym_stack_free
    refine reaches_forget_pair16 (rb0.x0 + 0x30#64) _ _
      (by rw [show (rb0.x0 + 0x30#64) + 8#64 = rb0.x0 + 0x38#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 48 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 64 184 (by decide) (by sep_frame; exact Entails.rfl) ?_
    unpack_cs hcs3; sym_ret
  · have hl_ne : sm.serialized.length ≠ 0 := fun h0 => by rw [h0] at hlen0; simp at hlen0
    simp only [hl_ne, ↓reduceIte]
    refine reaches_forget_ptsTo bufPtr sm.serialized.length (by sep_frame; exact Entails.rfl) rfl ?_
    sym_steps to 0x150; sym_stack_free
    refine reaches_forget_pair16 (rb0.x0 + 0x30#64) _ _
      (by rw [show (rb0.x0 + 0x30#64) + 8#64 = rb0.x0 + 0x38#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 48 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 64 184 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_step; sym_bind_regs rbTail
    exact reaches_finish_tail_dealloc m rb0 rbTail bufPtr sm.serialized.length pa sa
      (32 + m.freeStackNeed) hpl hrt hm hsp0 (by omega) rfl (by prove_cs) ⟨‹bufPtr ≠ 0#64›, rfl⟩ (by sep_frame)

set_option maxHeartbeats 400000 in
private theorem drop_ciphertext_prekey {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 : MachineRegs) (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (pa sa : Nat) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    Reaches onExit (pl.atomAddr dropCiphertextAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (32 + m.freeStackNeed) ∗
        (CiphertextMessageOwn m.Block rb0.x0 .full (.preKey pm innerAddrs) ∗ m.Heap pa sa))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (32 + m.freeStackNeed) ∗
        (ptsToUninit rb0.x0 248 ∗ m.Heap pa sa)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropCiphertextAtom pl := rd_ctx_drop_ciphertext_code hctx
  have hven0f0 := hpl.no_veneers dropCiphertextAtom.id 0xf0
  dsimp only [CiphertextMessageOwn]
  sym_open_inv [PreKeySignalMessageOwn, SignalMessageOwn, IdentityKeyAt, PublicKeyAt, RustVecU8Own]
  refine reaches_forget_ptsTo (rb0.x0 + 0x38#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  rw [show rb0.x0 + 0x6c#64 = (rb0.x0 + 0x68#64) + 4#64 by bv_omega,
    show rb0.x0 + 0x70#64 = (rb0.x0 + 0x68#64) + 8#64 by bv_omega,
    show rb0.x0 + 0x71#64 = (rb0.x0 + 0x68#64) + 9#64 by bv_omega]
  refine reaches_forget_u32_u32_u8_pad7 (rb0.x0 + 0x68#64) pm.message.counter pm.message.previousCounter
    pm.message.messageVersion ‹pad.length = 7› (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_opt_pre_key_id (rb0.x0 + 0x78#64) pm.preKeyId (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (rb0.x0 + 0xa8#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (rb0.x0 + 0xc8#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  rw [show rb0.x0 + 0xec#64 = (rb0.x0 + 0xe8#64) + 4#64 by bv_omega,
    show rb0.x0 + 0xf0#64 = (rb0.x0 + 0xe8#64) + 8#64 by bv_omega,
    show rb0.x0 + 0xf1#64 = (rb0.x0 + 0xe8#64) + 9#64 by bv_omega]
  refine reaches_forget_u32_u32_u8_pad7 (rb0.x0 + 0xe8#64) pm.registrationId pm.signedPreKeyId
    pm.messageVersion ‹pad7.length = 7› (by sep_frame; exact Entails.rfl) ?_
  sym_stack_alloc 32
  simp only [Nat.add_sub_cancel_left]
  sym_steps to 0x20
  simp only [cap_msb_false ‹cap < 2 ^ 63›, Bool.false_eq_true, ↓reduceIte]
  sym_branch hcbz8
  sym_steps to 0x28
  sym_branch hbeq1
  sym_bind_regs rbInit
  have hs_kp : ReachesAt onExit (pl.atomAddr dropCiphertextAtom.id + 0x68#64)
      (pl.atomAddr dropCiphertextAtom.id + 0x80#64)
      (ctx ∗ regsOwn rbInit ∗ StackBelow (rb0.sp - 32#64) m.freeStackNeed ∗
        OptKyberPayloadOwn m.Block (rb0.x0 + 0x90#64) .full pm.kyberPayload ∗ m.Heap pa sa)
      (∃ₛ r : MachineRegs,
        ⌜r.sp = rb0.sp - 32#64 ∧ r.x19 = rb0.x0 ∧ r.x20 = BitVec.ofNat 64 cap ∧ CsAboveX20 rb0 r⌝ ∗
        regsOwn r ∗ StackBelow (rb0.sp - 32#64) m.freeStackNeed ∗
        ptsToUninit (rb0.x0 + 0x90#64) 24 ∗ m.Heap pa sa) := by
    unfold ReachesAt
    cases pm.kyberPayload with
    | none =>
      dsimp only [OptKyberPayloadOwn]; sym_open_inv
      sym_steps to 0x80
      refine reaches_forget_niche_tail (rb0.x0 + 0x90#64) 0#64 24 (by sep_frame; exact Entails.rfl) (by omega) ?_
      sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
    | some kp =>
      dsimp only [OptKyberPayloadOwn]; sym_open_inv [RustBoxSliceOwn]
      rw [show (rb0.x0 + 0x90#64) + 20#64 = ((rb0.x0 + 0x90#64) + 16#64) + 4#64 by bv_omega]
      refine reaches_forget_u32_pad4 ((rb0.x0 + 0x90#64) + 16#64) kp.preKeyId ‹pad4.length = 4›
        (by sep_frame; exact Entails.rfl) ?_
      sym_steps; sym_branch hptr0
      · exfalso; exact ‹bufPtr_1 ≠ 0#64› (beq_iff_eq.mp hptr0)
      · sym_steps; sym_branch hcbz
        · have hl0 : kp.ciphertext.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz
          simp only [hl0, ↓reduceIte]
          refine reaches_forget_pair16 (rb0.x0 + 0x90#64) _ _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (rb0.x0 + 0x90#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
        · have hl_ne : kp.ciphertext.length ≠ 0 := fun h0 => by rw [h0] at hcbz; simp at hcbz
          simp only [hl_ne, ↓reduceIte]
          refine reaches_forget_ptsTo bufPtr_1 kp.ciphertext.length (by sep_frame; exact Entails.rfl) rfl ?_
          have hven := hpl.no_veneers dropCiphertextAtom.id 0x7c
          sym_steps; sym_call (dealloc_no_refund_in_hrm_ctx m bufPtr_1 kp.ciphertext.length pa sa hpl hrt hm)
          refine reaches_forget_pair16 (rb0.x0 + 0x90#64) _ _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (rb0.x0 + 0x90#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_kp ?_
  sym_open_inv as ⟨rb1, hsp1, hx19_1, hx20_1, hcs1⟩
  have hr1 : rb1 = { rb1 with sp := rb0.sp - 32#64, x19 := rb0.x0, x20 := BitVec.ofNat 64 cap } := by
    cases rb1; subst hsp1 hx19_1 hx20_1; rfl
  rw [hr1]
  seq_box_cbz (dropCiphertextAtom, 0x90, 0x94, rb0.sp - 32#64, m.freeStackNeed,
    rb0.x0 + 0x18#64, pm.message.ciphertext,
    fun r => r.sp = rb0.sp - 32#64 ∧ r.x19 = rb0.x0 ∧ r.x20 = BitVec.ofNat 64 cap ∧ CsAboveX20 rb0 r)
  sym_open_inv as ⟨rb2, hsp2, hx19_2, hx20_2, hcs2⟩
  have hs_pqr : ReachesAt onExit (pl.atomAddr dropCiphertextAtom.id + 0x94#64)
      (pl.atomAddr dropCiphertextAtom.id + 0xa8#64)
      (ctx ∗ regsOwn rb2 ∗ StackBelow (rb0.sp - 32#64) m.freeStackNeed ∗
        ptsToU64 rb0.x0 .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (rb0.x0 + 8#64) .full bufPtr ∗
        ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 pm.message.pqRatchet.length) ∗
        (if cap = 0 then emp
         else ptsTo bufPtr .full pm.message.pqRatchet ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 pm.message.pqRatchet.length)
             (cap - pm.message.pqRatchet.length) ∗
           m.Block bufPtr cap) ∗ m.Heap pa sa)
      (∃ₛ r : MachineRegs,
        ⌜r.sp = rb0.sp - 32#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX20 rb0 r⌝ ∗
        regsOwn r ∗ StackBelow (rb0.sp - 32#64) m.freeStackNeed ∗
        ptsToUninit rb0.x0 24 ∗ m.Heap pa sa) := by
    unfold ReachesAt
    have hr2 : rb2 = { rb2 with sp := rb0.sp - 32#64, x19 := rb0.x0, x20 := BitVec.ofNat 64 cap } := by
      cases rb2; subst hsp2 hx19_2 hx20_2; rfl
    rw [hr2]
    drop_vec_cbz_step dropCiphertextAtom 0xa4 0xa8 rb0.x0
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_pqr ?_
  sym_open_inv as ⟨rb3, hsp3, hx19_3, hcs3⟩
  have hr3 : rb3 = { rb3 with sp := rb0.sp - 32#64, x19 := rb0.x0 } := by cases rb3; subst hsp3 hx19_3; rfl
  rw [hr3]
  seq_opt_box_cbz (dropCiphertextAtom, 0xbc, 0xc0, rb0.sp - 32#64, m.freeStackNeed,
    rb0.x0 + 0x58#64, innerAddrs, fun r => r.sp = rb0.sp - 32#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX20 rb0 r)
  sym_open_inv as ⟨rb4, hsp4, hx19_4, hcs4⟩
  have hr4 : rb4 = { rb4 with sp := rb0.sp - 32#64, x19 := rb0.x0 } := by cases rb4; subst hsp4 hx19_4; rfl
  rw [hr4]
  seq_box_cbz (dropCiphertextAtom, 0xd0, 0xd4, rb0.sp - 32#64, m.freeStackNeed,
    rb0.x0 + 0x28#64, pm.message.serialized,
    fun r => r.sp = rb0.sp - 32#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX20 rb0 r)
  sym_open_inv as ⟨rb5, hsp5, hx19_5, hcs5⟩
  sym_open_inv [RustBoxSliceOwn]
  have hr5 : rb5 = { rb5 with sp := rb0.sp - 32#64, x19 := rb0.x0 } := by cases rb5; subst hsp5 hx19_5; rfl
  rw [hr5, show (rb0.x0 + 0x80#64) + 8#64 = rb0.x0 + 0x88#64 by bv_omega]
  refine reaches_merge_uninit rb0.x0 24 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit rb0.x0 40 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit rb0.x0 56 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit rb0.x0 88 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit rb0.x0 104 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit rb0.x0 120 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.x0 + 0x90#64) 24 32 (by decide)
    (by rw [show (rb0.x0 + 0x90#64) + 24#64 = rb0.x0 + 0xa8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.x0 + 0x90#64) 56 32 (by decide)
    (by rw [show (rb0.x0 + 0x90#64) + 56#64 = rb0.x0 + 0xc8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.x0 + 0x90#64) 88 16 (by decide)
    (by rw [show (rb0.x0 + 0x90#64) + 88#64 = rb0.x0 + 0xe8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0xd8; sym_branch hlen0
  · have hl0 : pm.serialized.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hlen0
    simp only [hl0, ↓reduceIte]; sym_steps; sym_stack_free
    refine reaches_forget_pair16 (rb0.x0 + 0x80#64) _ _
      (by rw [show (rb0.x0 + 0x80#64) + 8#64 = rb0.x0 + 0x88#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 128 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 144 104 (by decide) (by sep_frame; exact Entails.rfl) ?_
    unpack_cs hcs5; sym_ret
  · have hl_ne : pm.serialized.length ≠ 0 := fun h0 => by rw [h0] at hlen0; simp at hlen0
    simp only [hl_ne, ↓reduceIte]
    refine reaches_forget_ptsTo bufPtr_1 pm.serialized.length (by sep_frame; exact Entails.rfl) rfl ?_
    sym_steps to 0xf0; sym_stack_free
    refine reaches_forget_pair16 (rb0.x0 + 0x80#64) _ _
      (by rw [show (rb0.x0 + 0x80#64) + 8#64 = rb0.x0 + 0x88#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 128 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 144 104 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_step; sym_bind_regs rbTail
    exact reaches_finish_tail_dealloc m rb0 rbTail bufPtr_1 pm.serialized.length pa sa
      (32 + m.freeStackNeed) hpl hrt hm hsp0 (by omega) rfl (by prove_cs)
      ⟨‹bufPtr_1 ≠ 0#64›, rfl⟩ (by sep_frame)

theorem drop_glue_ciphertext_rd_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (cm : CiphertextMessageVal) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr dropCiphertextAtom.id) ctx
      (dropGlueCiphertextSpec m.Heap m.Block selfPtr cm physAvail slotsAvail m.freeStackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [dropGlueCiphertextSpec]
  refine reaches_pure_4th fun hx0 => ?_
  subst hx0
  cases cm with
  | signal sm addrs =>
    exact drop_ciphertext_signal m rb0 sm addrs physAvail slotsAvail hsp0 hpl hctx hrt hm
  | preKey pm innerAddrs =>
    exact drop_ciphertext_prekey m rb0 pm innerAddrs physAvail slotsAvail hsp0 hpl hctx hrt hm

theorem drop_glue_ciphertext_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (cm : CiphertextMessageVal) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr dropCiphertextAtom.id) ctx
      (dropGlueCiphertextSpec m.Heap m.Block selfPtr cm physAvail slotsAvail m.freeStackNeed) :=
  drop_glue_ciphertext_rd_ok m selfPtr cm physAvail slotsAvail hpl
    (cliHrmLoadedCtx_to_ratchetDecrypt hctx) hrt hm

end LibsignalBinary.Proofs.Cli.RatchetDrop2
