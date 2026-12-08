/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import

/-!
# `libsignal_cli` Record & Message `drop_glue` Contracts (`Cli.StoresDropRec`)

Proves `0-sorry` `AbiCallOk` contracts for `drop_glue<kem::KeyPair>` (`19i`),
`drop_glue<PreKeyRecord>` (`19i`), `drop_glue<KyberPreKeyRecord>` (`24i`),
`drop_glue<SignalMessage>` (`30i`), and `drop_glue<PreKeySignalMessage>` (`41i`) in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresDropRec

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk MachineRegs SepProp SepPersistent Entails
  Reaches ReachesAt regsOwn StackBelow ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustBoxSliceOwn OptBoxSliceOwn RustVecU8Own PublicKeyAt IdentityKeyAt KemKeyPairOwn
  PreKeyRecordOwn SignalMessageOwn
)
open LibsignalBinary.Proofs.Cli.ParseDefs (SignedPreKeyRecordStructureOwn)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  OptPreKeyIdAt OptKyberPayloadOwn PreKeySignalMessageOwn
  CliStoresDropPlacement CliStoresDropLoadedCtx
  cliDropGlueKemKeyPairAtom cliDropGluePreKeyRecordAtom cliDropGlueKyberPreKeyRecordAtom
  cliDropGlueSignalMessageAtom cliDropGluePreKeySignalMessageAtom
  freeBlockNoRefundSpec freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_bind_framed
  reaches_finish_tail_dealloc reaches_finish_tail_dealloc_gen
  reaches_forget_ptsTo reaches_merge_uninit reaches_forget_vecHdr24 reaches_forget_pair16
  reaches_forget_vec_data reaches_forget_niche_tail reaches_forget_u32_pad4
  ofNat64_eq_zero_iff CsAboveX19
)
open VerifiedLibraries.RustStd (rustDeallocSym)

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

local macro "prove_cs" : tactic => `(tactic|
  (try dsimp only [CsAboveX19] at *
   repeat cases ‹AtomSep.CalleeSavedPreserved _ _›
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
  (dsimp only [CsAboveX19] at $h:ident;
   rcases $h:ident with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩))

set_option hygiene false in
local macro "drop_vec_cbz_gen" "(" atom:ident "," callOff:num "," nextOff:num "," vecPtr:term "," deallocFn:term ")" : tactic => `(tactic| {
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
    sym_steps; sym_call (($deallocFn) bufPtr cap)
    try sym_steps to $nextOff
    refine reaches_forget_vecHdr24 $vecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs })

set_option hygiene false in
local macro "seq_vec_cbz_gen" "(" atom:ident "," callOff:num "," off2:num "," spE:term "," stCap:term "," vecPtr:term "," bs:term "," inv:term "," heap:term "," block:term "," deallocFn:term ")" : tactic => `(tactic|
  refine reaches_bind_framed (nextPc := pl.atomAddr (AtomSep.ObjLink.CodeAtom.id $atom) + BitVec.ofNat 64 $off2)
    (A := ctx ∗ regsOwn _ ∗ StackBelow $spE $stCap ∗ RustVecU8Own $block $vecPtr .full $bs ∗ $heap pa sa)
    (Q := ∃ₛ r : MachineRegs, ⌜$inv r⌝ ∗ regsOwn r ∗ StackBelow $spE $stCap ∗ ptsToUninit $vecPtr 24 ∗ $heap pa sa)
    (by sep_frame; exact Entails.rfl)
    (by unfold ReachesAt; sym_open_inv [RustVecU8Own]; drop_vec_cbz_gen ($atom, $callOff, $off2, $vecPtr, $deallocFn))
    ?_)

set_option hygiene false in
local macro "seq_vec_cbz" "(" atom:ident "," callOff:num "," off2:num "," spE:term "," stCap:term "," vecPtr:term "," bs:term "," inv:term ")" : tactic => `(tactic|
  seq_vec_cbz_gen ($atom, $callOff, $off2, $spE, $stCap, $vecPtr, $bs, $inv, m.Heap, m.Block,
    fun p req => dealloc_no_refund_in_runtime_ctx m p req pa sa hpl hrt hm))

set_option hygiene false in
local macro "drop_box_cbz_step" "(" atom:ident "," callOff:num "," nextOff:num "," boxPtr:term "," bs:term ")" : tactic => `(tactic| {
  try sym_steps
  sym_branch hcbz
  · have hl0 : ($bs).length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz
    simp only [hl0, ↓reduceIte]
    refine reaches_forget_pair16 $boxPtr _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
  · have hl_ne : ($bs).length ≠ 0 := fun h0 => by rw [h0] at hcbz; simp at hcbz
    simp only [hl_ne, ↓reduceIte]
    refine reaches_forget_ptsTo bufPtr ($bs).length (by sep_frame; exact Entails.rfl) rfl ?_
    have hven := hpl.no_veneers (AtomSep.ObjLink.CodeAtom.id $atom) $callOff
    sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufPtr ($bs).length pa sa hpl hrt hm)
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
      unfold ReachesAt; sym_open_inv [RustBoxSliceOwn]; drop_box_cbz_step ($atom, $callOff, $off2, $boxPtr, $bs))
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
        dsimp only [OptBoxSliceOwn]; sym_open_inv [RustBoxSliceOwn]
        sym_steps; sym_branch hptr0
        · exfalso; exact ‹bufPtr ≠ 0#64› (beq_iff_eq.mp hptr0)
        · drop_box_cbz_step ($atom, $callOff, $off2, $optPtr, bs_box))
    ?_)

private theorem reaches_forget_u32_u32_u8_pad7 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) (a b : BitVec 32) (c : BitVec 8) {pad : List (BitVec 8)}
    (hpad : pad.length = 7) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU32 p .full a ∗ ptsToU32 (p + 4#64) .full b ∗
      ptsToU8 (p + 8#64) .full c ∗ ptsTo (p + 9#64) .full pad) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 16 ∗ R) post) : Reaches onExit pc P post := by
  have h8 : (ptsToU8 (p + 8#64) .full c ∗ ptsTo (p + 9#64) .full pad) =
      ptsTo (p + 8#64) .full (c :: pad) := by
    have h := ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := [c]) (bs2 := pad) (by simp [hpad])
    rw [show ([c] : List (BitVec 8)).length = 1 by rfl, show (p + 8#64) + 1#64 = p + 9#64 by bv_omega] at h
    exact h.symm
  have h12 : (ptsToU32 (p + 4#64) .full b ∗ ptsTo (p + 8#64) .full (c :: pad)) =
      ptsTo (p + 4#64) .full (leBytes32 b ++ (c :: pad)) := by
    have h := ptsTo_append (addr := p + 4#64) (dq := .full) (bs1 := leBytes32 b) (bs2 := c :: pad) (by simp [hpad])
    rw [show (leBytes32 b).length = 4 by simp, show (p + 4#64) + 4#64 = p + 8#64 by bv_omega] at h
    exact h.symm
  have h16 : (ptsToU32 p .full a ∗ ptsTo (p + 4#64) .full (leBytes32 b ++ (c :: pad))) =
      ptsTo p .full (leBytes32 a ++ (leBytes32 b ++ (c :: pad))) := by
    have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 a)
      (bs2 := leBytes32 b ++ (c :: pad)) (by simp [hpad])
    rw [show (leBytes32 a).length = 4 by simp] at h
    exact h.symm
  exact Reaches.mono_pre (Entails.trans hperm (by rw [h8, h12, h16]; exact Entails.rfl))
    (reaches_forget_ptsTo p 16 Entails.rfl (by simp [hpad]) hk)

private theorem uninit_of_opt_pre_key_id (p : BitVec 64) (opt : Option (BitVec 32)) :
    OptPreKeyIdAt p .full opt ⊢ |==> ptsToUninit p 8 := by
  cases opt with
  | none =>
    dsimp only [OptPreKeyIdAt]
    refine AtomSep.sepExists_elim fun tail4 => AtomSep.pure_sepConj_elim_left fun ⟨_, hlen⟩ => ?_
    have heq : (ptsToU32 p .full 0#32 ∗ ptsTo (p + 4#64) .full tail4) =
        ptsTo p .full (leBytes32 0#32 ++ tail4) := by
      have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := tail4) (by simp [hlen])
      rw [show (leBytes32 0#32).length = 4 by simp] at h; exact h.symm
    rw [heq]
    have hu := AtomSep.ptsTo_uninit_of_full p (leBytes32 0#32 ++ tail4)
    rwa [show (leBytes32 0#32 ++ tail4).length = 8 by simp [hlen]] at hu
  | some id =>
    dsimp only [OptPreKeyIdAt]
    refine AtomSep.pure_sepConj_elim_left fun _ => ?_
    have heq : (ptsToU32 p .full 1#32 ∗ ptsToU32 (p + 4#64) .full id) =
        ptsTo p .full (leBytes32 1#32 ++ leBytes32 id) := by
      have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 1#32) (bs2 := leBytes32 id) (by simp)
      rw [show (leBytes32 1#32).length = 4 by simp] at h; exact h.symm
    rw [heq]
    have hu := AtomSep.ptsTo_uninit_of_full p (leBytes32 1#32 ++ leBytes32 id)
    rwa [show (leBytes32 1#32 ++ leBytes32 id).length = 8 by simp] at hu

private theorem reaches_forget_opt_pre_key_id {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) (opt : Option (BitVec 32)) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptPreKeyIdAt p .full opt ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 8 ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left
    (Entails.trans hperm (Entails.trans (AtomSep.sepConj_mono_left R (uninit_of_opt_pre_key_id p opt))
      (AtomSep.bupd_frame_r _ R))) hk

/-! ## 1. `drop_glue<kem::KeyPair>` (`cliDropGlueKemKeyPairAtom`, `19i`, `32` B) -/

@[expose] def dropGlueKemKeyPairSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (ek dk : List (BitVec 8)) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ KemKeyPairOwn block selfPtr .full ek dk ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 32 ∗ heap physAvail slotsAvail

#derive_abi_frames dropGlueKemKeyPairSpec

theorem cli_drop_glue_kem_key_pair_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (freeSN : Nat)
    (selfPtr : BitVec 64) (ek dk : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliStoresDropPlacement pl) (hctx : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hdealloc : ∀ (ptr : BitVec 64) (req : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec heap block ptr req physAvail slotsAvail freeSN)) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueKemKeyPairAtom.id) ctx
      (dropGlueKemKeyPairSpec heap block selfPtr ek dk physAvail slotsAvail freeSN) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliDropGlueKemKeyPairAtom pl :=
    Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel)
  have hven20 := hpl.no_veneers cliDropGlueKemKeyPairAtom.id 0x20
  have hven3c := hpl.no_veneers cliDropGlueKemKeyPairAtom.id 0x3c
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueKemKeyPairSpec]
  sym_open_inv [KemKeyPairOwn, RustBoxSliceOwn]
  subst ‹rb0.x0 = selfPtr›
  have hek0 : ek.length ≠ 0 := by omega
  have hdk0 : dk.length ≠ 0 := by omega
  simp only [hek0, hdk0, ↓reduceIte]
  refine reaches_forget_ptsTo bufPtr 1568 (by sep_frame; exact Entails.rfl) ‹ek.length = 1568› ?_
  refine reaches_forget_ptsTo bufPtr_1 3168 (by sep_frame; exact Entails.rfl) ‹dk.length = 3168› ?_
  rw [‹ek.length = 1568›, ‹dk.length = 3168›,
    show (rb0.x0 + 16#64) + 8#64 = rb0.x0 + 24#64 by bv_omega]
  sym_stack_alloc 32; sym_steps
  sym_call (hdealloc bufPtr 1568)
  sym_steps to 0x3c; sym_stack_free
  refine reaches_forget_pair16 rb0.x0 _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_pair16 (rb0.x0 + 16#64) _ _
    (by rw [show (rb0.x0 + 16#64) + 8#64 = rb0.x0 + 24#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit rb0.x0 16 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_step; sym_bind_regs rbTail
  exact reaches_finish_tail_dealloc_gen heap block freeSN rb0 rbTail bufPtr_1 3168 physAvail slotsAvail
    (32 + freeSN) (hdealloc bufPtr_1 3168) hsp0 (by omega) rfl (by prove_cs) ⟨‹bufPtr_1 ≠ 0#64›, rfl⟩ (by sep_frame)

theorem cli_drop_glue_kem_key_pair_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (ek dk : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliStoresDropPlacement pl) (hctx : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueKemKeyPairAtom.id) ctx
      (dropGlueKemKeyPairSpec m.Heap m.Block selfPtr ek dk physAvail slotsAvail m.freeStackNeed) :=
  cli_drop_glue_kem_key_pair_gen_ok m.Heap m.Block m.freeStackNeed selfPtr ek dk physAvail slotsAvail hpl hctx
    (fun p req => dealloc_no_refund_in_runtime_ctx m p req physAvail slotsAvail hpl hrt hm)

/-! ## 2. `drop_glue<PreKeyRecord>` (`cliDropGluePreKeyRecordAtom`, `19i`, `56` B) -/

@[expose] def dropGluePreKeyRecordSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (pubBytes privBytes : List (BitVec 8)) (preKeyId : BitVec 32)
    (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr⌝ ∗ PreKeyRecordOwn block selfPtr .full pubBytes privBytes preKeyId ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 56 ∗ heap physAvail slotsAvail

#derive_abi_frames dropGluePreKeyRecordSpec

theorem cli_drop_glue_pre_key_record_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (freeSN : Nat)
    (selfPtr : BitVec 64) (pubBytes privBytes : List (BitVec 8)) (preKeyId : BitVec 32)
    (physAvail slotsAvail : Nat) (hpl : CliStoresDropPlacement pl)
    (hctx : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hdealloc : ∀ (ptr : BitVec 64) (req : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec heap block ptr req physAvail slotsAvail freeSN)) :
    AbiCallOk onExit (pl.atomAddr cliDropGluePreKeyRecordAtom.id) ctx
      (dropGluePreKeyRecordSpec heap block selfPtr pubBytes privBytes preKeyId
        physAvail slotsAvail freeSN) := by
  let pa := physAvail; let sa := slotsAvail
  have hcode : ctx ⊢ CodeAtomLoaded cliDropGluePreKeyRecordAtom pl :=
    Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel)
  have hven3c := hpl.no_veneers cliDropGluePreKeyRecordAtom.id 0x3c
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGluePreKeyRecordSpec]
  sym_open_inv [PreKeyRecordOwn]; subst ‹rb0.x0 = selfPtr›
  sym_stack_alloc 32; sym_steps to 0x0c
  seq_vec_cbz_gen (cliDropGluePreKeyRecordAtom, 0x20, 0x24, rb0.sp - 32#64, freeSN, rb0.x0, pubBytes,
    fun r => r.sp = rb0.sp - 32#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX19 rb0 r, heap, block, hdealloc)
  sym_open_inv as ⟨rb1, hsp1, hx19_1, hcs1⟩
  sym_open_inv [RustVecU8Own]
  have hr1 : rb1 = { rb1 with sp := rb0.sp - 32#64, x19 := rb0.x0 } := by cases rb1; subst hsp1 hx19_1; rfl
  rw [hr1, show (rb0.x0 + 24#64) + 8#64 = rb0.x0 + 32#64 by bv_omega,
    show rb0.x0 + 52#64 = (rb0.x0 + 48#64) + 4#64 by bv_omega]
  refine reaches_forget_u32_pad4 (rb0.x0 + 48#64) preKeyId ‹pad.length = 4› (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x28; sym_branch hcap0
  · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0; subst hc0; simp only [↓reduceIte]
    sym_steps; sym_stack_free
    refine reaches_forget_vecHdr24 (rb0.x0 + 24#64) _ _ _
      (by rw [show (rb0.x0 + 24#64) + 8#64 = rb0.x0 + 32#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 48 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    unpack_cs hcs1; sym_ret
  · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcap0
    simp only [hc_ne, ↓reduceIte]
    refine reaches_forget_vec_data bufPtr cap privBytes (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x3c; sym_stack_free
    refine reaches_forget_vecHdr24 (rb0.x0 + 24#64) _ _ _
      (by rw [show (rb0.x0 + 24#64) + 8#64 = rb0.x0 + 32#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 48 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_step; sym_bind_regs rbTail
    exact reaches_finish_tail_dealloc_gen heap block freeSN rb0 rbTail bufPtr cap physAvail slotsAvail
      (32 + freeSN) (hdealloc bufPtr cap) hsp0 (by omega) rfl (by prove_cs) ⟨‹bufPtr ≠ 0#64›, rfl⟩ (by sep_frame)

theorem cli_drop_glue_pre_key_record_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (pubBytes privBytes : List (BitVec 8)) (preKeyId : BitVec 32)
    (physAvail slotsAvail : Nat) (hpl : CliStoresDropPlacement pl)
    (hctx : ctx ⊢ CliStoresDropLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGluePreKeyRecordAtom.id) ctx
      (dropGluePreKeyRecordSpec m.Heap m.Block selfPtr pubBytes privBytes preKeyId
        physAvail slotsAvail m.freeStackNeed) :=
  cli_drop_glue_pre_key_record_gen_ok m.Heap m.Block m.freeStackNeed selfPtr pubBytes privBytes preKeyId
    physAvail slotsAvail hpl hctx (fun p req => dealloc_no_refund_in_runtime_ctx m p req physAvail slotsAvail hpl hrt hm)

/-! ## 3. `drop_glue<KyberPreKeyRecord>` (`cliDropGlueKyberPreKeyRecordAtom`, `24i`, `88` B) -/

@[expose] def dropGlueKyberPreKeyRecordSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (rec : SignedPreKeyRecordStructure) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr⌝ ∗ SignedPreKeyRecordStructureOwn block selfPtr .full rec ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 88 ∗ heap physAvail slotsAvail

#derive_abi_frames dropGlueKyberPreKeyRecordSpec

theorem cli_drop_glue_kyber_pre_key_record_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (freeSN : Nat)
    (selfPtr : BitVec 64) (rec : SignedPreKeyRecordStructure) (physAvail slotsAvail : Nat)
    (hpl : CliStoresDropPlacement pl) (hctx : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hdealloc : ∀ (ptr : BitVec 64) (req : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec heap block ptr req physAvail slotsAvail freeSN)) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueKyberPreKeyRecordAtom.id) ctx
      (dropGlueKyberPreKeyRecordSpec heap block selfPtr rec physAvail slotsAvail freeSN) := by
  let pa := physAvail; let sa := slotsAvail
  have hcode : ctx ⊢ CodeAtomLoaded cliDropGlueKyberPreKeyRecordAtom pl :=
    Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel)
  have hven50 := hpl.no_veneers cliDropGlueKyberPreKeyRecordAtom.id 0x50
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueKyberPreKeyRecordSpec]
  sym_open_inv [SignedPreKeyRecordStructureOwn]; subst ‹rb0.x0 = selfPtr›
  sym_stack_alloc 32; sym_steps to 0x0c
  seq_vec_cbz_gen (cliDropGlueKyberPreKeyRecordAtom, 0x20, 0x24, rb0.sp - 32#64, freeSN, rb0.x0, rec.publicKey,
    fun r => r.sp = rb0.sp - 32#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX19 rb0 r, heap, block, hdealloc)
  sym_open_inv as ⟨rb1, hsp1, hx19_1, hcs1⟩
  have hr1 : rb1 = { rb1 with sp := rb0.sp - 32#64, x19 := rb0.x0 } := by cases rb1; subst hsp1 hx19_1; rfl
  rw [hr1]
  seq_vec_cbz_gen (cliDropGlueKyberPreKeyRecordAtom, 0x34, 0x38, rb0.sp - 32#64, freeSN, rb0.x0 + 24#64, rec.privateKey,
    fun r => r.sp = rb0.sp - 32#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX19 rb0 r, heap, block, hdealloc)
  sym_open_inv as ⟨rb2, hsp2, hx19_2, hcs2⟩
  sym_open_inv [RustVecU8Own]
  have hr2 : rb2 = { rb2 with sp := rb0.sp - 32#64, x19 := rb0.x0 } := by cases rb2; subst hsp2 hx19_2; rfl
  rw [hr2, show (rb0.x0 + 48#64) + 8#64 = rb0.x0 + 56#64 by bv_omega,
    show rb0.x0 + 84#64 = (rb0.x0 + 80#64) + 4#64 by bv_omega]
  refine reaches_forget_ptsTo (rb0.x0 + 72#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_u32_pad4 (rb0.x0 + 80#64) rec.id ‹pad4.length = 4› (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit rb0.x0 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x3c; sym_branch hcap0
  · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0; subst hc0; simp only [↓reduceIte]
    sym_steps; sym_stack_free
    refine reaches_forget_vecHdr24 (rb0.x0 + 48#64) _ _ _
      (by rw [show (rb0.x0 + 48#64) + 8#64 = rb0.x0 + 56#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 48 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 72 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 80 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    unpack_cs hcs2; sym_ret
  · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcap0
    simp only [hc_ne, ↓reduceIte]
    refine reaches_forget_vec_data bufPtr cap rec.signature (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x50; sym_stack_free
    refine reaches_forget_vecHdr24 (rb0.x0 + 48#64) _ _ _
      (by rw [show (rb0.x0 + 48#64) + 8#64 = rb0.x0 + 56#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 48 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 72 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 80 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_step; sym_bind_regs rbTail
    exact reaches_finish_tail_dealloc_gen heap block freeSN rb0 rbTail bufPtr cap physAvail slotsAvail
      (32 + freeSN) (hdealloc bufPtr cap) hsp0 (by omega) rfl (by prove_cs) ⟨‹bufPtr ≠ 0#64›, rfl⟩ (by sep_frame)

theorem cli_drop_glue_kyber_pre_key_record_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (rec : SignedPreKeyRecordStructure) (physAvail slotsAvail : Nat)
    (hpl : CliStoresDropPlacement pl) (hctx : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueKyberPreKeyRecordAtom.id) ctx
      (dropGlueKyberPreKeyRecordSpec m.Heap m.Block selfPtr rec physAvail slotsAvail m.freeStackNeed) :=
  cli_drop_glue_kyber_pre_key_record_gen_ok m.Heap m.Block m.freeStackNeed selfPtr rec physAvail slotsAvail
    hpl hctx (fun p req => dealloc_no_refund_in_runtime_ctx m p req physAvail slotsAvail hpl hrt hm)

/-! ## 4. `drop_glue<SignalMessage>` (`cliDropGlueSignalMessageAtom`, `30i`, `120` B) -/

@[expose] def dropGlueSignalMessageSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (sm : SignalMessage) (addrs : Option (List (BitVec 8)))
    (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr⌝ ∗ SignalMessageOwn block selfPtr .full sm addrs ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 120 ∗ heap physAvail slotsAvail

#derive_abi_frames dropGlueSignalMessageSpec

theorem cli_drop_glue_signal_message_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (sm : SignalMessage) (addrs : Option (List (BitVec 8)))
    (physAvail slotsAvail : Nat) (hpl : CliStoresDropPlacement pl)
    (hctx : ctx ⊢ CliStoresDropLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueSignalMessageAtom.id) ctx
      (dropGlueSignalMessageSpec m.Heap m.Block selfPtr sm addrs physAvail slotsAvail m.freeStackNeed) := by
  let pa := physAvail; let sa := slotsAvail
  have hcode : ctx ⊢ CodeAtomLoaded cliDropGlueSignalMessageAtom pl :=
    Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel)
  have hven68 := hpl.no_veneers cliDropGlueSignalMessageAtom.id 0x68
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueSignalMessageSpec]
  sym_open_inv [SignalMessageOwn, PublicKeyAt]; subst ‹rb0.x0 = selfPtr›
  refine reaches_forget_ptsTo (rb0.x0 + 0x38#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  rw [show rb0.x0 + 0x6c#64 = (rb0.x0 + 0x68#64) + 4#64 by bv_omega,
    show rb0.x0 + 0x70#64 = (rb0.x0 + 0x68#64) + 8#64 by bv_omega,
    show rb0.x0 + 0x71#64 = (rb0.x0 + 0x68#64) + 9#64 by bv_omega]
  refine reaches_forget_u32_u32_u8_pad7 (rb0.x0 + 0x68#64) sm.counter sm.previousCounter
    sm.messageVersion ‹pad.length = 7› (by sep_frame; exact Entails.rfl) ?_
  sym_stack_alloc 32; sym_steps to 0x0c
  seq_box_cbz (cliDropGlueSignalMessageAtom, 0x20, 0x24, rb0.sp - 32#64, m.freeStackNeed, rb0.x0 + 0x18#64, sm.ciphertext,
    fun r => r.sp = rb0.sp - 32#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX19 rb0 r)
  sym_open_inv as ⟨rb1, hsp1, hx19_1, hcs1⟩
  have hr1 : rb1 = { rb1 with sp := rb0.sp - 32#64, x19 := rb0.x0 } := by cases rb1; subst hsp1 hx19_1; rfl
  rw [hr1]
  seq_vec_cbz (cliDropGlueSignalMessageAtom, 0x34, 0x38, rb0.sp - 32#64, m.freeStackNeed, rb0.x0, sm.pqRatchet,
    fun r => r.sp = rb0.sp - 32#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX19 rb0 r)
  sym_open_inv as ⟨rb2, hsp2, hx19_2, hcs2⟩
  have hr2 : rb2 = { rb2 with sp := rb0.sp - 32#64, x19 := rb0.x0 } := by cases rb2; subst hsp2 hx19_2; rfl
  rw [hr2]
  seq_opt_box_cbz (cliDropGlueSignalMessageAtom, 0x4c, 0x50, rb0.sp - 32#64, m.freeStackNeed, rb0.x0 + 0x58#64, addrs,
    fun r => r.sp = rb0.sp - 32#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX19 rb0 r)
  sym_open_inv as ⟨rb3, hsp3, hx19_3, hcs3⟩
  sym_open_inv [RustBoxSliceOwn]
  have hr3 : rb3 = { rb3 with sp := rb0.sp - 32#64, x19 := rb0.x0 } := by cases rb3; subst hsp3 hx19_3; rfl
  rw [hr3, show (rb0.x0 + 0x28#64) + 8#64 = rb0.x0 + 48#64 by bv_omega]
  refine reaches_merge_uninit rb0.x0 24 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.x0 + 0x38#64) 32 16 (by decide)
    (by rw [show (rb0.x0 + 0x38#64) + 32#64 = rb0.x0 + 0x58#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.x0 + 0x38#64) 48 16 (by decide)
    (by rw [show (rb0.x0 + 0x38#64) + 48#64 = rb0.x0 + 0x68#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x54; sym_branch hlen0
  · have hl0 : sm.serialized.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hlen0
    simp only [hl0, ↓reduceIte]; sym_steps; sym_stack_free
    refine reaches_forget_pair16 (rb0.x0 + 0x28#64) _ _
      (by rw [show (rb0.x0 + 0x28#64) + 8#64 = rb0.x0 + 48#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 40 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 56 64 (by decide) (by sep_frame; exact Entails.rfl) ?_
    unpack_cs hcs3; sym_ret
  · have hl_ne : sm.serialized.length ≠ 0 := fun h0 => by rw [h0] at hlen0; simp at hlen0
    simp only [hl_ne, ↓reduceIte]
    refine reaches_forget_ptsTo bufPtr sm.serialized.length (by sep_frame; exact Entails.rfl) rfl ?_
    sym_steps to 0x68; sym_stack_free
    refine reaches_forget_pair16 (rb0.x0 + 0x28#64) _ _
      (by rw [show (rb0.x0 + 0x28#64) + 8#64 = rb0.x0 + 48#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 40 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 56 64 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_step; sym_bind_regs rbTail
    exact reaches_finish_tail_dealloc m rb0 rbTail bufPtr sm.serialized.length physAvail slotsAvail
      (32 + m.freeStackNeed) hpl hrt hm hsp0 (by omega) rfl (by prove_cs) ⟨‹bufPtr ≠ 0#64›, rfl⟩ (by sep_frame)

/-! ## 5. `drop_glue<PreKeySignalMessage>` (`cliDropGluePreKeySignalMessageAtom`, `41i`, `248` B) -/

@[expose] def dropGluePreKeySignalMessageSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr⌝ ∗ PreKeySignalMessageOwn block selfPtr .full pm innerAddrs ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 248 ∗ heap physAvail slotsAvail

#derive_abi_frames dropGluePreKeySignalMessageSpec

set_option maxHeartbeats 400000 in
theorem cli_drop_glue_pre_key_signal_message_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (physAvail slotsAvail : Nat) (hpl : CliStoresDropPlacement pl)
    (hctx : ctx ⊢ CliStoresDropLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDropGluePreKeySignalMessageAtom.id) ctx
      (dropGluePreKeySignalMessageSpec m.Heap m.Block selfPtr pm innerAddrs physAvail slotsAvail m.freeStackNeed) := by
  let pa := physAvail; let sa := slotsAvail
  have hcode : ctx ⊢ CodeAtomLoaded cliDropGluePreKeySignalMessageAtom pl :=
    Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel)
  have hven94 := hpl.no_veneers cliDropGluePreKeySignalMessageAtom.id 0x94
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGluePreKeySignalMessageSpec]
  sym_open_inv [PreKeySignalMessageOwn, SignalMessageOwn, IdentityKeyAt, PublicKeyAt]
  subst ‹rb0.x0 = selfPtr›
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
  sym_stack_alloc 32; sym_steps to 0x10; sym_bind_regs rbInit
  have hs_kp : ReachesAt onExit (pl.atomAddr cliDropGluePreKeySignalMessageAtom.id + 0x10#64)
      (pl.atomAddr cliDropGluePreKeySignalMessageAtom.id + 0x28#64)
      (ctx ∗ regsOwn rbInit ∗ StackBelow (rb0.sp - 32#64) m.freeStackNeed ∗
        OptKyberPayloadOwn m.Block (rb0.x0 + 0x90#64) .full pm.kyberPayload ∗ m.Heap pa sa)
      (∃ₛ r : MachineRegs, ⌜r.sp = rb0.sp - 32#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX19 rb0 r⌝ ∗
        regsOwn r ∗ StackBelow (rb0.sp - 32#64) m.freeStackNeed ∗
        ptsToUninit (rb0.x0 + 0x90#64) 24 ∗ m.Heap pa sa) := by
    unfold ReachesAt
    cases pm.kyberPayload with
    | none =>
      dsimp only [OptKyberPayloadOwn]; sym_open_inv
      sym_steps to 0x28
      refine reaches_forget_niche_tail (rb0.x0 + 0x90#64) 0#64 24 (by sep_frame; exact Entails.rfl) (by omega) ?_
      sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
    | some kp =>
      dsimp only [OptKyberPayloadOwn]; sym_open_inv [RustBoxSliceOwn]
      rw [show (rb0.x0 + 0x90#64) + 20#64 = ((rb0.x0 + 0x90#64) + 16#64) + 4#64 by bv_omega]
      refine reaches_forget_u32_pad4 ((rb0.x0 + 0x90#64) + 16#64) kp.preKeyId ‹pad4.length = 4›
        (by sep_frame; exact Entails.rfl) ?_
      sym_steps; sym_branch hptr0
      · exfalso; exact ‹bufPtr ≠ 0#64› (beq_iff_eq.mp hptr0)
      · sym_steps; sym_branch hcbz
        · have hl0 : kp.ciphertext.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz
          simp only [hl0, ↓reduceIte]
          refine reaches_forget_pair16 (rb0.x0 + 0x90#64) _ _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (rb0.x0 + 0x90#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
        · have hl_ne : kp.ciphertext.length ≠ 0 := fun h0 => by rw [h0] at hcbz; simp at hcbz
          simp only [hl_ne, ↓reduceIte]
          refine reaches_forget_ptsTo bufPtr kp.ciphertext.length (by sep_frame; exact Entails.rfl) rfl ?_
          have hven := hpl.no_veneers cliDropGluePreKeySignalMessageAtom.id 0x24
          sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufPtr kp.ciphertext.length pa sa hpl hrt hm)
          refine reaches_forget_pair16 (rb0.x0 + 0x90#64) _ _ (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (rb0.x0 + 0x90#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
          sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_kp ?_
  sym_open_inv as ⟨rb1, hsp1, hx19_1, hcs1⟩
  have hr1 : rb1 = { rb1 with sp := rb0.sp - 32#64, x19 := rb0.x0 } := by cases rb1; subst hsp1 hx19_1; rfl
  rw [hr1]
  seq_box_cbz (cliDropGluePreKeySignalMessageAtom, 0x38, 0x3c, rb0.sp - 32#64, m.freeStackNeed,
    rb0.x0 + 0x18#64, pm.message.ciphertext, fun r => r.sp = rb0.sp - 32#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX19 rb0 r)
  sym_open_inv as ⟨rb2, hsp2, hx19_2, hcs2⟩
  have hr2 : rb2 = { rb2 with sp := rb0.sp - 32#64, x19 := rb0.x0 } := by cases rb2; subst hsp2 hx19_2; rfl
  rw [hr2]
  seq_vec_cbz (cliDropGluePreKeySignalMessageAtom, 0x4c, 0x50, rb0.sp - 32#64, m.freeStackNeed,
    rb0.x0, pm.message.pqRatchet, fun r => r.sp = rb0.sp - 32#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX19 rb0 r)
  sym_open_inv as ⟨rb3, hsp3, hx19_3, hcs3⟩
  have hr3 : rb3 = { rb3 with sp := rb0.sp - 32#64, x19 := rb0.x0 } := by cases rb3; subst hsp3 hx19_3; rfl
  rw [hr3]
  seq_opt_box_cbz (cliDropGluePreKeySignalMessageAtom, 0x64, 0x68, rb0.sp - 32#64, m.freeStackNeed,
    rb0.x0 + 0x58#64, innerAddrs, fun r => r.sp = rb0.sp - 32#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX19 rb0 r)
  sym_open_inv as ⟨rb4, hsp4, hx19_4, hcs4⟩
  have hr4 : rb4 = { rb4 with sp := rb0.sp - 32#64, x19 := rb0.x0 } := by cases rb4; subst hsp4 hx19_4; rfl
  rw [hr4]
  seq_box_cbz (cliDropGluePreKeySignalMessageAtom, 0x78, 0x7c, rb0.sp - 32#64, m.freeStackNeed,
    rb0.x0 + 0x28#64, pm.message.serialized, fun r => r.sp = rb0.sp - 32#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX19 rb0 r)
  sym_open_inv as ⟨rb5, hsp5, hx19_5, hcs5⟩
  sym_open_inv [RustBoxSliceOwn]
  have hr5 : rb5 = { rb5 with sp := rb0.sp - 32#64, x19 := rb0.x0 } := by cases rb5; subst hsp5 hx19_5; rfl
  rw [hr5, show (rb0.x0 + 0x80#64) + 8#64 = rb0.x0 + 136#64 by bv_omega]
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
  sym_steps to 0x80; sym_branch hlen0
  · have hl0 : pm.serialized.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hlen0
    simp only [hl0, ↓reduceIte]; sym_steps; sym_stack_free
    refine reaches_forget_pair16 (rb0.x0 + 0x80#64) _ _
      (by rw [show (rb0.x0 + 0x80#64) + 8#64 = rb0.x0 + 136#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 128 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 144 104 (by decide) (by sep_frame; exact Entails.rfl) ?_
    unpack_cs hcs5; sym_ret
  · have hl_ne : pm.serialized.length ≠ 0 := fun h0 => by rw [h0] at hlen0; simp at hlen0
    simp only [hl_ne, ↓reduceIte]
    refine reaches_forget_ptsTo bufPtr pm.serialized.length (by sep_frame; exact Entails.rfl) rfl ?_
    sym_steps to 0x94; sym_stack_free
    refine reaches_forget_pair16 (rb0.x0 + 0x80#64) _ _
      (by rw [show (rb0.x0 + 0x80#64) + 8#64 = rb0.x0 + 136#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 128 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 144 104 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_step; sym_bind_regs rbTail
    exact reaches_finish_tail_dealloc m rb0 rbTail bufPtr pm.serialized.length physAvail slotsAvail
      (32 + m.freeStackNeed) hpl hrt hm hsp0 (by omega) rfl (by prove_cs) ⟨‹bufPtr ≠ 0#64›, rfl⟩ (by sep_frame)

end LibsignalBinary.Proofs.Cli.StoresDropRec
