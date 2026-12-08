/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib
public import ProofLib.ABI.V2
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDropBase
import ProofLib.IPM
import ProofLib.VDec.V2
import LibsignalBinary.Proofs.Protocol.DefsLayout
import GeneratedLean.VDec.CliSpqrDropOptPbCt1SentDecomp
import GeneratedLean.VDec.CliSpqrDropPbChainDecomp
import GeneratedLean.VDec.CliSpqrDropOptPbPolyEncDecomp

/-! # `libsignal_cli_ratchet` Protobuf SPQR Drop Glues (`Cli.SpqrSendDropPb`) — [LibsignalBinary](../../../README.md) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendDropPb

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_uninit_of_full
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSpec CallSig)
open AtomSep.IPM (ptsToU64_to_uninit ptsToU32_to_uninit ptsToUninit_merge ptsToUninit_merge_at)
open VDec.Lift (FrameLayout)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (
  ChainEpochPB ChainPB PolynomialEncoder V1State pbToProtoPolyEncoder
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8SliceOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  dropOptPbCt1SentAtom dropPbChainAtom dropOptPbPolyEncoderAtom
  CliSpqrSendPlacement CliSpqrSendLoadedCtx
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn SpqrByteVecSliceOwn SpqrNestedByteVecOwn ProtoAuthenticatorOwn ProtoPolyEncoderOwn
  EpochDirectionPBOwn OptEpochDirectionPBOwn ChainEpochPBOwn ChainEpochPBSliceOwn
  OptChainParamsPBOwn ChainPBOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  OptProtoAuthenticatorOwn PolynomialEncoderPBOwn OptPolyEncoderPBOwn
  UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (
  DeallocOk freeBlockNoRefundCallSpec dealloc_no_refund_fnSpecAt
  dropGlueFixedSpec dropGlueCallSpec atomVeneers_of_placement
  DropSlotReady DropSliceReady byteVecOwn_to_dropSlotReady byteVecSliceOwn_to_dropSliceReady
  ipm_cut_step dropSlotReady_open dropSliceReady_cons vecHdr24_to_uninit vecHdr24_to_uninit_off
  pair_u32_pad4_to_uninit8 niche_to_uninit cap_ofNat64_eq_zero_iff cap_add1_ne_zero ofNat64_sub_one
)
open GeneratedLean.VDec.CliSpqrDropOptPbCt1SentDecomp (
  cliSpqrDropOptPbCt1SentMachCFG cliSpqrDropOptPbCt1SentHints
  cliSpqrDropOptPbCt1SentIR cliSpqrDropOptPbCt1Sent_decompiled
)
open GeneratedLean.VDec.CliSpqrDropPbChainDecomp (
  cliSpqrDropPbChainMachCFG cliSpqrDropPbChainHints
  cliSpqrDropPbChainIR cliSpqrDropPbChain_decompiled
)
open GeneratedLean.VDec.CliSpqrDropOptPbPolyEncDecomp (
  cliSpqrDropOptPbPolyEncMachCFG cliSpqrDropOptPbPolyEncHints
  cliSpqrDropOptPbPolyEncIR cliSpqrDropOptPbPolyEnc_decompiled
)

/-! ## 1. Shared V2 Reclamation Helpers & Linear Slot-Drop Macros -/

private theorem bv_cap_mul112 {cap : Nat} (h : cap * 112 < 2 ^ 63) :
    (BitVec.ofNat 64 cap <<< 7) - (BitVec.ofNat 64 cap <<< 4) = BitVec.ofNat 64 (cap * 112) := by
  apply BitVec.eq_of_toNat_eq
  have hc64 : cap < 2 ^ 64 := by omega
  have h128 : cap * 128 < 2 ^ 64 := by omega
  have h16 : cap * 16 < 2 ^ 64 := by omega
  simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hc64, show (2 : Nat) ^ 7 = 128 by decide, show (2 : Nat) ^ 4 = 16 by decide,
    Nat.mod_eq_of_lt h128, Nat.mod_eq_of_lt h16, Nat.mod_eq_of_lt (by omega : cap * 112 < 2 ^ 64)]
  omega

private theorem bv_cap_mul24 {cap : Nat} (h : cap * 24 < 2 ^ 63) :
    (BitVec.ofNat 64 cap + (BitVec.ofNat 64 cap <<< 1)) <<< 3 = BitVec.ofNat 64 (cap * 24) := by
  apply BitVec.eq_of_toNat_eq
  have hc64 : cap < 2 ^ 64 := by omega
  have h2 : cap * 2 < 2 ^ 64 := by omega
  have h3 : cap + cap * 2 < 2 ^ 64 := by omega
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hc64, show (2 : Nat) ^ 1 = 2 by decide, show (2 : Nat) ^ 3 = 8 by decide,
    Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt (by omega : cap * 24 < 2 ^ 64)]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem optChainParams_to_uninit12 (p : BitVec 64)
    (opt : Option CryptoVerification.LibsignalSpqrV1.ChainParamsPB) :
    OptChainParamsPBOwn p .full opt ⊢ |==> ptsToUninit p 12 := by
  cases opt with
  | none =>
    iStart as h; dsimp only [OptChainParamsPBOwn]
    iDestruct h as ⟨%tail, [%hp [h0 h1]]⟩
    rcases hp with ⟨_, hl⟩
    iMod (ptsToU32_to_uninit p 0#32) with [h0] as hu0
    have h1' := ptsTo_uninit_of_full (p + 4#64) tail; rw [hl] at h1'
    iMod (h1') with [h1] as hu1
    iDestruct (ptsToUninit_merge (addr := p) (m := 4) (n := 8)) with [hu0 hu1] as hu
    iModIntro; iExact hu
  | some q =>
    iStart as h; dsimp only [OptChainParamsPBOwn]
    iDestruct h as [%_hp [h0 [h1 h2]]]
    iMod (ptsToU32_to_uninit p 1#32) with [h0] as hu0
    iMod (ptsToU32_to_uninit (p + 4#64) q.maxJump) with [h1] as hu1
    iMod (ptsToU32_to_uninit (p + 8#64) q.maxOooKeys) with [h2] as hu2
    iDestruct (ptsToUninit_merge (addr := p) (m := 4) (n := 4)) with [hu0 hu1] as hu8
    iDestruct (ptsToUninit_merge (addr := p) (m := 8) (n := 4)) with [hu8 hu2] as hu12
    iModIntro; iExact hu12

private theorem chainPb_tail32_to_uninit (p : BitVec 64) (ep0 ep1 : BitVec 64)
    (opt : Option CryptoVerification.LibsignalSpqrV1.ChainParamsPB) (dir : BitVec 32) :
    (ptsToU64 p .full ep0 ∗ ptsToU64 (p + 8#64) .full ep1 ∗
      OptChainParamsPBOwn (p + 16#64) .full opt ∗ ptsToU32 (p + 28#64) .full dir) ⊢
      |==> ptsToUninit p 32 := by
  iStart as [h0 [h1 [h2 h3]]]
  iMod (ptsToU64_to_uninit p ep0) with [h0] as hu0
  iMod (ptsToU64_to_uninit (p + 8#64) ep1) with [h1] as hu1
  iMod (optChainParams_to_uninit12 (p + 16#64) opt) with [h2] as hu2
  iMod (ptsToU32_to_uninit (p + 28#64) dir) with [h3] as hu3
  iDestruct (ptsToUninit_merge (addr := p) (m := 8) (n := 8)) with [hu0 hu1] as hu16
  iDestruct (ptsToUninit_merge (addr := p) (m := 16) (n := 12)) with [hu16 hu2] as hu28
  iDestruct (ptsToUninit_merge (addr := p) (m := 28) (n := 4)) with [hu28 hu3] as hu32
  iModIntro; iExact hu32

set_option hygiene false in
local macro "wp_call_dealloc" bufV:term "," reqV:term : tactic =>
  `(tactic| (
    iDestruct (dealloc_no_refund_fnSpecAt m $bufV $reqV physAvail slotsAvail deallocSN hdealloc) with [#hctx] as #hfree
    wp_call (freeBlockNoRefundCallSpec m.Heap m.Block $bufV $reqV physAvail slotsAvail deallocSN)
    dsimp only [freeBlockNoRefundCallSpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD,
      AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hbu hblk hheap]
    · iFrame!
    iIntros hheap; iClear hfree))

set_option hygiene false in
local macro "wp_tail_dealloc" bufV:term "," reqV:term "," hintsId:Lean.Parser.Tactic.simpLemma "," irId:Lean.Parser.Tactic.simpLemma : tactic =>
  `(tactic| (
    iDestruct (dealloc_no_refund_fnSpecAt m $bufV $reqV physAvail slotsAvail deallocSN hdealloc) with [#hctx] as #hfree
    wp_tail_call (freeBlockNoRefundCallSpec m.Heap m.Block $bufV $reqV physAvail slotsAvail deallocSN)
    · dsimp only [freeBlockNoRefundCallSpec, CallSpec.fn3_void, CallSig.c, $hintsId]; omega
    · dsimp only [freeBlockNoRefundCallSpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD,
        AtomSep.ABI.V2.AbiVal.as64, $irId]
      iSplitL [hbu hblk hheap]
      · iFrame!
      · iSplitL []
        · iFrame!
        · iIntros %_rv hheap; iModIntro; iFrame!))

set_option hygiene false in
local macro "wp_finish_open_slot_norm" slotAddr:term "," capV:ident "," bufV:ident "," lenV:ident ","
    hcapV:ident "," callNorm:tactic : tactic =>
  `(tactic| (
    wp_branch hcbz
    · rcases (cap_ofNat64_eq_zero_iff $hcapV).mp hcbz with rfl
      iMod (vecHdr24_to_uninit $slotAddr 0#64 $bufV $lenV) with [hcap hbuf hlen] as hu_s
      iClear htail; (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk_slot; iFrame!
    · have hc_ne : $capV ≠ 0 := by rintro rfl; simp at hcbz
      simp only [hc_ne, ↓reduceIte, Nat.mul_one]
      iDestruct htail as [hbu hblk]
      wp_steps; $callNorm
      wp_call_dealloc $bufV, $capV
      iMod (vecHdr24_to_uninit $slotAddr (BitVec.ofNat 64 $capV) $bufV $lenV) with [hcap hbuf hlen] as hu_s
      wp_steps; wp_jump; (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk_slot; iFrame!))

set_option hygiene false in
local macro "wp_finish_open_slot_plain" slotAddr:term "," capV:ident "," bufV:ident "," lenV:ident ","
    hcapV:ident : tactic =>
  `(tactic| (
    wp_branch hcbz
    · rcases (cap_ofNat64_eq_zero_iff $hcapV).mp hcbz with rfl
      iMod (vecHdr24_to_uninit $slotAddr 0#64 $bufV $lenV) with [hcap hbuf hlen] as hu_s
      iClear htail; (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk_slot; iFrame!
    · have hc_ne : $capV ≠ 0 := by rintro rfl; simp at hcbz
      simp only [hc_ne, ↓reduceIte, Nat.mul_one]
      iDestruct htail as [hbu hblk]
      wp_steps
      wp_call_dealloc $bufV, $capV
      iMod (vecHdr24_to_uninit $slotAddr (BitVec.ofNat 64 $capV) $bufV $lenV) with [hcap hbuf hlen] as hu_s
      wp_steps; wp_jump; (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk_slot; iFrame!))

set_option hygiene false in
local macro "wp_finish_open_slot" basePtr:term "," off:num "," capV:ident "," bufV:ident "," lenV:ident ","
    hcapV:ident : tactic =>
  `(tactic| (
    wp_branch hcbz
    · rcases (cap_ofNat64_eq_zero_iff $hcapV).mp hcbz with rfl
      try simp only [Nat.reduceAdd]
      iMod (vecHdr24_to_uninit_off $basePtr $off 0#64 $bufV $lenV) with [hcap hbuf hlen] as hu_s
      iClear htail; (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk_slot; iFrame!
    · have hc_ne : $capV ≠ 0 := by rintro rfl; simp at hcbz
      simp only [hc_ne, ↓reduceIte, Nat.mul_one]
      iDestruct htail as [hbu hblk]
      wp_steps; try (simp only [Nat.reduceAdd]; wp_steps)
      wp_call_dealloc $bufV, $capV
      try simp only [Nat.reduceAdd]
      iMod (vecHdr24_to_uninit_off $basePtr $off (BitVec.ofNat 64 $capV) $bufV $lenV) with [hcap hbuf hlen] as hu_s
      wp_steps; wp_jump; (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk_slot; iFrame!))

set_option hygiene false in
local macro "wp_drop_slot_to" hslot:ident "," basePtr:term "," off:num "," huOut:ipat "," joinGoal:term : tactic =>
  `(tactic| (
    iApply (ipm_cut_step ((ptsToUninit ($basePtr + BitVec.ofNat 64 $off) 24 ∗ m.Heap physAvail slotsAvail) -∗ $joinGoal) _)
    iSplitL [$hslot hheap]
    · iIntros hk_slot
      iRename $hslot to hslot_cur
      iDestruct (dropSlotReady_open m.Block 1 ($basePtr + BitVec.ofNat 64 $off)) with [hslot_cur] as
        ⟨%cap_s, %buf_s, %len_s, [%hp_s [hcap [hbuf [hlen htail]]]]⟩
      rcases hp_s with ⟨_h24, hcap63, _hr63, hne_s⟩
      dsimp only [ptsToU64]
      wp_steps; try (simp only [Nat.reduceAdd]; wp_steps)
      wp_finish_open_slot $basePtr, $off, cap_s, buf_s, len_s, hcap63
    iIntros [$huOut hheap]))

set_option hygiene false in
local macro "wp_drop_slot_to_pre" hslot:ident "," slotAddr:term "," huOut:ipat "," joinGoal:term ","
    preNorm:tactic : tactic =>
  `(tactic| (
    iApply (ipm_cut_step ((ptsToUninit $slotAddr 24 ∗ m.Heap physAvail slotsAvail) -∗ $joinGoal) _)
    iSplitL [$hslot hheap]
    · iIntros hk_slot
      iRename $hslot to hslot_cur
      iDestruct (dropSlotReady_open m.Block 1 $slotAddr) with [hslot_cur] as
        ⟨%cap_s, %buf_s, %len_s, [%hp_s [hcap [hbuf [hlen htail]]]]⟩
      rcases hp_s with ⟨_h24, hcap63, _hr63, hne_s⟩
      dsimp only [ptsToU64]
      wp_steps; $preNorm
      wp_finish_open_slot_plain $slotAddr, cap_s, buf_s, len_s, hcap63
    iIntros [$huOut hheap]))

/-! ## 2. `drop_in_place<Option<pqrpb::v1_state::unchunked::Ct1Sent>>` (`dropOptPbCt1SentAtom`) -/

/-- Fixed-budget `AbiCallOk` contract for `drop_glue<Option<pqrpb::unchunked::Ct1Sent>>` (`0x80` B). -/
theorem drop_opt_pb_ct1_sent_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (opt : Option V1State.Unchunked.Ct1Sent) (physAvail slotsAvail deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropOptPbCt1SentAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x80
        (OptUnchunkedCt1SentPBOwn m.Block ptr .full opt) physAvail slotsAvail (32 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropOptPbCt1SentAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  refine VDec.V2.liftFn_abiCallOk_decompiled_withMaxCalleeStack
    dropOptPbCt1SentAtom cliSpqrDropOptPbCt1SentMachCFG cliSpqrDropOptPbCt1SentHints
    cliSpqrDropOptPbCt1SentIR
    (dropGlueCallSpec m.Heap ptr 0x80 (OptUnchunkedCt1SentPBOwn m.Block ptr .full opt) physAvail slotsAvail (32 + deallocSN))
    deallocSN hcode (atomVeneers_of_placement dropOptPbCt1SentAtom hpl)
    cliSpqrDropOptPbCt1Sent_decompiled ?_
    (hstack := by dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSig.c, cliSpqrDropOptPbCt1SentHints])
    (hchkShape := by dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSig.c]; decide)
  v2_start as [#hctx hpre]
  dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64]
  iDestruct hpre as [%hx0 [hown hheap]]
  subst a0
  cases opt with
  | none =>
    dsimp only [OptUnchunkedCt1SentPBOwn]
    iDestruct hown as ⟨%tail, [%hp [hw htail]]⟩
    rcases hp with ⟨_, htlen⟩
    dsimp only [ptsToU64]
    wp_steps; wp_branch heq
    · iMod (niche_to_uninit ptr 0x80 120 rfl tail htlen) with [hw htail] as hu128
      wp_steps; wp_ret
    · exfalso; simp only [AtomSep.conditionHolds_EQ_addPState, vecNoneNicheWord] at heq; simp at heq
  | some u =>
    dsimp only [OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn]
    iDestruct hown as [%_hbnd128 [hhdr [hes [hct1 [hauth hep]]]]]
    iMod (byteVecOwn_to_dropSlotReady m ptr u.hdr) with [hhdr] as hs0
    iMod (byteVecOwn_to_dropSlotReady m (ptr + 0x18#64) u.es) with [hes] as hs1
    iMod (byteVecOwn_to_dropSlotReady m (ptr + 0x30#64) u.ct1) with [hct1] as hs2
    iMod (ptsToU64_to_uninit (ptr + 0x78#64) u.epoch) with [hep] as hep8
    iDestruct (dropSlotReady_open m.Block 1 ptr) with [hs0] as
      ⟨%cap0, %buf0, %len0, [%hp0 [hcap0 [hbuf0 [hlen0 htail0]]]]⟩
    rcases hp0 with ⟨_h24_0, hcap0_63, _hr0, hne0⟩
    dsimp only [ptsToU64]
    wp_steps; wp_branch heq0
    · exfalso; simp only [AtomSep.conditionHolds_EQ_addPState, beq_iff_eq] at heq0
      exact cap_add1_ne_zero hcap0_63 heq0
    · -- Linear join at blk 6 after dropping `u.auth` (`OptProtoAuthenticatorOwn` at `ptr + 0x48`, 48 B)
      iApply (ipm_cut_step ((ptsToUninit (ptr + 0x48#64) 48 ∗ m.Heap physAvail slotsAvail) -∗
        VDec.V2.wpBlock onExit
          (VDec.V2.CallCfg.ofFn pl cliSpqrDropOptPbCt1SentMachCFG cliSpqrDropOptPbCt1SentHints deallocSN)
          cliSpqrDropOptPbCt1SentIR allocaBase
          (fun _ => (ptsToUninit ptr 128 ∗ m.Heap physAvail slotsAvail) ∗ emp)
          6 [.i64 (BitVec.ofNat 64 cap0), .i64 ptr]
          (fun _ => ptsToUninit ptr 128 ∗ m.Heap physAvail slotsAvail)) _)
      iSplitL [hauth hheap]
      · iIntros hk_auth
        cases u.auth with
        | none =>
          dsimp only [OptProtoAuthenticatorOwn]
          iDestruct hauth as ⟨%atail, [%hap [haw hatail]]⟩
          rcases hap with ⟨_, hatlen⟩
          dsimp only [ptsToU64]
          wp_steps; wp_branch haeq
          · try simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
            iMod (niche_to_uninit (ptr + 0x48#64) 48 40 rfl atail hatlen) with [haw hatail] as huA
            iApply hk_auth; iFrame!
          · exfalso; simp only [AtomSep.conditionHolds_EQ_addPState, vecNoneNicheWord] at haeq; simp at haeq
        | some auth =>
          dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
          iDestruct hauth as [%_ha48 [hrk hmk]]
          iMod (byteVecOwn_to_dropSlotReady m (ptr + 0x48#64) auth.rootKey) with [hrk] as hsRk
          rw [show (ptr + 0x48#64) + 24#64 = ptr + 0x60#64 by bv_omega]
          iMod (byteVecOwn_to_dropSlotReady m (ptr + 0x60#64) auth.macKey) with [hmk] as hsMk
          iDestruct (dropSlotReady_open m.Block 1 (ptr + 0x48#64)) with [hsRk] as
            ⟨%capA, %bufA, %lenA, [%hpA [hcap [hbuf [hlen htail]]]]⟩
          rcases hpA with ⟨_h24A, hcapA, _hrA, hneA⟩
          dsimp only [ptsToU64]
          wp_steps; wp_branch haeq
          · exfalso; simp only [AtomSep.conditionHolds_EQ_addPState, beq_iff_eq] at haeq
            exact cap_add1_ne_zero hcapA haeq
          · iApply (ipm_cut_step ((ptsToUninit (ptr + 0x48#64) 24 ∗ m.Heap physAvail slotsAvail) -∗
              VDec.V2.wpBlock onExit
                (VDec.V2.CallCfg.ofFn pl cliSpqrDropOptPbCt1SentMachCFG cliSpqrDropOptPbCt1SentHints deallocSN)
                cliSpqrDropOptPbCt1SentIR allocaBase
                (fun _ => (ptsToUninit ptr 128 ∗ m.Heap physAvail slotsAvail) ∗ emp)
                4 [.i64 ptr, .i64 (BitVec.ofNat 64 cap0)]
                (fun _ => ptsToUninit ptr 128 ∗ m.Heap physAvail slotsAvail)) _)
            iSplitL [hcap hbuf hlen htail hheap]
            · iIntros hk_slot
              wp_steps; wp_finish_open_slot ptr, 72, capA, bufA, lenA, hcapA
            iIntros [huRk hheap]
            wp_drop_slot_to hsMk, ptr, 96, huMk,
              (VDec.V2.wpBlock onExit
                (VDec.V2.CallCfg.ofFn pl cliSpqrDropOptPbCt1SentMachCFG cliSpqrDropOptPbCt1SentHints deallocSN)
                cliSpqrDropOptPbCt1SentIR allocaBase
                (fun _ => (ptsToUninit ptr 128 ∗ m.Heap physAvail slotsAvail) ∗ emp)
                6 [.i64 (BitVec.ofNat 64 cap0), .i64 ptr]
                (fun _ => ptsToUninit ptr 128 ∗ m.Heap physAvail slotsAvail))
            iDestruct (ptsToUninit_merge_at (addr1 := ptr + 0x48#64) (addr2 := ptr + 0x60#64) (m := 24) (n := 24)
              (by bv_omega)) with [huRk huMk] as huA
            (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk_auth; iFrame!
      iIntros [huAuth hheap]
      -- Blk 6: drop `hdr` (already open), join at blk 8
      iApply (ipm_cut_step ((ptsToUninit ptr 24 ∗ m.Heap physAvail slotsAvail) -∗
        VDec.V2.wpBlock onExit
          (VDec.V2.CallCfg.ofFn pl cliSpqrDropOptPbCt1SentMachCFG cliSpqrDropOptPbCt1SentHints deallocSN)
          cliSpqrDropOptPbCt1SentIR allocaBase
          (fun _ => (ptsToUninit ptr 128 ∗ m.Heap physAvail slotsAvail) ∗ emp)
          8 [.i64 ptr] (fun _ => ptsToUninit ptr 128 ∗ m.Heap physAvail slotsAvail)) _)
      iSplitL [hcap0 hbuf0 hlen0 htail0 hheap]
      · iIntros hk_slot
        iRename hcap0 to hcap; iRename hbuf0 to hbuf; iRename hlen0 to hlen; iRename htail0 to htail
        wp_steps; wp_finish_open_slot_plain ptr, cap0, buf0, len0, hcap0_63
      iIntros [hu0 hheap]
      -- Blk 8: drop `es`, join at blk 10
      wp_drop_slot_to hs1, ptr, 24, hu1,
        (VDec.V2.wpBlock onExit
          (VDec.V2.CallCfg.ofFn pl cliSpqrDropOptPbCt1SentMachCFG cliSpqrDropOptPbCt1SentHints deallocSN)
          cliSpqrDropOptPbCt1SentIR allocaBase
          (fun _ => (ptsToUninit ptr 128 ∗ m.Heap physAvail slotsAvail) ∗ emp)
          10 [.i64 ptr] (fun _ => ptsToUninit ptr 128 ∗ m.Heap physAvail slotsAvail))
      -- Blk 10: drop `ct1` (tail call or return)
      iDestruct (dropSlotReady_open m.Block 1 (ptr + 0x30#64)) with [hs2] as
        ⟨%cap2, %buf2, %len2, [%hp2 [hcap [hbuf [hlen htail]]]]⟩
      rcases hp2 with ⟨_h24_2, hcap2, _hr2, hne2⟩
      dsimp only [ptsToU64]
      wp_steps; wp_branch hcbz2
      · rcases (cap_ofNat64_eq_zero_iff hcap2).mp hcbz2 with rfl
        try simp only [Nat.reduceAdd]
        iMod (vecHdr24_to_uninit_off ptr 48 0#64 buf2 len2) with [hcap hbuf hlen] as hu2
        iClear htail
        iDestruct (ptsToUninit_merge (addr := ptr) (m := 24) (n := 24)) with [hu0 hu1] as hu48
        iDestruct (ptsToUninit_merge (addr := ptr) (m := 48) (n := 24)) with [hu48 hu2] as hu72
        iDestruct (ptsToUninit_merge (addr := ptr) (m := 72) (n := 48)) with [hu72 huAuth] as hu120
        iDestruct (ptsToUninit_merge (addr := ptr) (m := 120) (n := 8)) with [hu120 hep8] as hu128
        wp_steps; wp_ret
      · have hc2 : cap2 ≠ 0 := by rintro rfl; simp at hcbz2
        simp only [hc2, ↓reduceIte, Nat.mul_one]
        iDestruct htail as [hbu hblk]
        wp_steps
        iMod (vecHdr24_to_uninit_off ptr 48 (BitVec.ofNat 64 cap2) buf2 len2) with [hcap hbuf hlen] as hu2
        iDestruct (ptsToUninit_merge (addr := ptr) (m := 24) (n := 24)) with [hu0 hu1] as hu48
        iDestruct (ptsToUninit_merge (addr := ptr) (m := 48) (n := 24)) with [hu48 hu2] as hu72
        iDestruct (ptsToUninit_merge (addr := ptr) (m := 72) (n := 48)) with [hu72 huAuth] as hu120
        iDestruct (ptsToUninit_merge (addr := ptr) (m := 120) (n := 8)) with [hu120 hep8] as hu128
        wp_tail_dealloc buf2, cap2, cliSpqrDropOptPbCt1SentHints, cliSpqrDropOptPbCt1SentIR

/-! ## 3. `drop_in_place<pqrpb::Chain>` (`dropPbChainAtom`, `56i`) -/

private theorem drop_pb_chain_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (physAvail slotsAvail deallocSN : Nat)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (ab : VDec.IR.AllocaId → BitVec 64) (post tailPost : List VDec.IR.Val → SepProp)
    (e : ChainEpochPB) (elemPtr lenWord selfPtr bufPtr : BitVec 64) :
    (ctx ∗ ChainEpochPBOwn m.Block elemPtr .full e ∗ m.Heap physAvail slotsAvail ∗
      ((ptsToUninit elemPtr 112 ∗ m.Heap physAvail slotsAvail) -∗
        VDec.V2.wpBlock onExit
          (VDec.V2.CallCfg.ofFn pl cliSpqrDropPbChainMachCFG cliSpqrDropPbChainHints deallocSN)
          cliSpqrDropPbChainIR ab post 2
          [.i64 lenWord, .i64 (elemPtr + 0x38#64), .i64 selfPtr, .i64 bufPtr] tailPost)) ⊢
    VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropPbChainMachCFG cliSpqrDropPbChainHints deallocSN)
      cliSpqrDropPbChainIR ab post 3
      [.i64 (elemPtr + 0x38#64), .i64 lenWord, .i64 selfPtr, .i64 bufPtr] tailPost := by
  have h0 : BitVec.ofNat 64 (56 + 18446744073709551560) = 0#64 := by decide
  have h8 : BitVec.ofNat 64 (56 + 18446744073709551568) = 8#64 := by decide
  have h24 : BitVec.ofNat 64 (56 + 18446744073709551584) = 24#64 := by decide
  have h32 : BitVec.ofNat 64 (56 + 18446744073709551592) = 32#64 := by decide
  iStart as [#hctx [hce [hheap hk]]]
  dsimp only [ChainEpochPBOwn]
  iDestruct hce as [%_hbnd [hsend hrecv]]
  -- Drop `e.send` at `elemPtr` (blk 3 -> blk 8)
  iApply (ipm_cut_step ((ptsToUninit elemPtr 56 ∗ m.Heap physAvail slotsAvail) -∗
    VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropPbChainMachCFG cliSpqrDropPbChainHints deallocSN)
      cliSpqrDropPbChainIR ab post 8
      [.i64 (elemPtr + 0x38#64), .i64 lenWord, .i64 selfPtr, .i64 bufPtr] tailPost) _)
  iSplitL [hsend hheap]
  · iIntros hk_dir
    cases e.send with
    | none =>
      dsimp only [OptEpochDirectionPBOwn]
      iDestruct hsend as ⟨%dtail, [%hdp [hdw hdtail]]⟩
      rcases hdp with ⟨_, hdtlen⟩
      dsimp only [ptsToU64]
      wp_steps; simp only [h0, BitVec.add_zero]; wp_steps; wp_branch hdeq
      · iMod (niche_to_uninit elemPtr 56 48 rfl dtail hdtlen) with [hdw hdtail] as hu56
        iApply hk_dir; iFrame!
      · exfalso; simp only [AtomSep.conditionHolds_EQ_addPState, vecNoneNicheWord] at hdeq; simp at hdeq
    | some dd =>
      dsimp only [OptEpochDirectionPBOwn, EpochDirectionPBOwn]
      iDestruct hsend as ⟨%dpad, [%hdp [hnext [hprev [hctr hdpadP]]]]⟩
      rcases hdp with ⟨_, hdpad⟩
      have hd8 := pair_u32_pad4_to_uninit8 (elemPtr + 0x30#64) dd.ctr dpad hdpad
      rw [show (elemPtr + 0x30#64) + 4#64 = elemPtr + 0x34#64 by bv_omega] at hd8
      iMod (hd8) with [hctr hdpadP] as hu8
      iMod (byteVecOwn_to_dropSlotReady m elemPtr dd.next) with [hnext] as hsD0
      iMod (byteVecOwn_to_dropSlotReady m (elemPtr + 0x18#64) dd.prev) with [hprev] as hsD1
      iDestruct (dropSlotReady_open m.Block 1 elemPtr) with [hsD0] as
        ⟨%capD0, %bufD0, %lenD0, [%hpD0 [hcap [hbuf [hlen htail]]]]⟩
      rcases hpD0 with ⟨_h24D0, hcapD0, _hrD0, hneD0⟩
      dsimp only [ptsToU64]
      wp_steps; simp only [h0, BitVec.add_zero]; wp_steps; wp_branch hdeq
      · exfalso; simp only [AtomSep.conditionHolds_EQ_addPState, beq_iff_eq] at hdeq
        exact cap_add1_ne_zero hcapD0 hdeq
      · iApply (ipm_cut_step ((ptsToUninit elemPtr 24 ∗ m.Heap physAvail slotsAvail) -∗
          VDec.V2.wpBlock onExit
            (VDec.V2.CallCfg.ofFn pl cliSpqrDropPbChainMachCFG cliSpqrDropPbChainHints deallocSN)
            cliSpqrDropPbChainIR ab post 6
            [.i64 (elemPtr + 0x38#64), .i64 lenWord, .i64 selfPtr, .i64 bufPtr] tailPost) _)
        iSplitL [hcap hbuf hlen htail hheap]
        · iIntros hk_slot
          wp_steps
          wp_finish_open_slot_norm elemPtr, capD0, bufD0, lenD0, hcapD0, (simp only [h8]; wp_steps)
        iIntros [huD0 hheap]
        iApply (ipm_cut_step ((ptsToUninit (elemPtr + 0x18#64) 24 ∗ m.Heap physAvail slotsAvail) -∗
          VDec.V2.wpBlock onExit
            (VDec.V2.CallCfg.ofFn pl cliSpqrDropPbChainMachCFG cliSpqrDropPbChainHints deallocSN)
            cliSpqrDropPbChainIR ab post 8
            [.i64 (elemPtr + 0x38#64), .i64 lenWord, .i64 selfPtr, .i64 bufPtr] tailPost) _)
        iSplitL [hsD1 hheap]
        · iIntros hk_slot
          iDestruct (dropSlotReady_open m.Block 1 (elemPtr + 0x18#64)) with [hsD1] as
            ⟨%cap_s, %buf_s, %len_s, [%hp_s [hcap [hbuf [hlen htail]]]]⟩
          rcases hp_s with ⟨_h24, hcap63, _hr63, hne_s⟩
          dsimp only [ptsToU64]
          wp_steps; simp only [h24]; wp_steps; wp_branch hcbz
          · rcases (cap_ofNat64_eq_zero_iff hcap63).mp hcbz with rfl
            simp only [Nat.reduceAdd]
            iMod (vecHdr24_to_uninit_off elemPtr 24 0#64 buf_s len_s) with [hcap hbuf hlen] as hu_s
            iClear htail; iApply hk_slot; iFrame!
          · have hc_ne : cap_s ≠ 0 := by rintro rfl; simp at hcbz
            simp only [hc_ne, ↓reduceIte, Nat.mul_one]
            iDestruct htail as [hbu hblk]
            wp_steps; simp only [h32, Nat.reduceAdd]; wp_steps
            wp_call_dealloc buf_s, cap_s
            iMod (vecHdr24_to_uninit_off elemPtr 24 (BitVec.ofNat 64 cap_s) buf_s len_s) with [hcap hbuf hlen] as hu_s
            wp_steps; wp_jump; iApply hk_slot; iFrame!
        iIntros [huD1 hheap]
        iDestruct (ptsToUninit_merge (addr := elemPtr) (m := 24) (n := 24)) with [huD0 huD1] as hu48
        iDestruct (ptsToUninit_merge (addr := elemPtr) (m := 48) (n := 8)) with [hu48 hu8] as hu56
        (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk_dir; iFrame!
  iIntros [huSend hheap]
  -- Drop `e.recv` at `elemPtr + 0x38` (blk 8 -> blk 2)
  iApply (ipm_cut_step ((ptsToUninit (elemPtr + 0x38#64) 56 ∗ m.Heap physAvail slotsAvail) -∗
    VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropPbChainMachCFG cliSpqrDropPbChainHints deallocSN)
      cliSpqrDropPbChainIR ab post 2
      [.i64 lenWord, .i64 (elemPtr + 0x38#64), .i64 selfPtr, .i64 bufPtr] tailPost) _)
  iSplitL [hrecv hheap]
  · iIntros hk_dir
    cases e.recv with
    | none =>
      dsimp only [OptEpochDirectionPBOwn]
      iDestruct hrecv as ⟨%dtail, [%hdp [hdw hdtail]]⟩
      rcases hdp with ⟨_, hdtlen⟩
      dsimp only [ptsToU64]
      wp_steps; wp_branch hdeq
      · try simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
        iMod (niche_to_uninit (elemPtr + 0x38#64) 56 48 rfl dtail hdtlen) with [hdw hdtail] as hu56
        iApply hk_dir; iFrame!
      · exfalso; simp only [AtomSep.conditionHolds_EQ_addPState, vecNoneNicheWord] at hdeq; simp at hdeq
    | some dd =>
      dsimp only [OptEpochDirectionPBOwn, EpochDirectionPBOwn]
      iDestruct hrecv as ⟨%dpad, [%hdp [hnext [hprev [hctr hdpadP]]]]⟩
      rcases hdp with ⟨_, hdpad⟩
      have hd8 := pair_u32_pad4_to_uninit8 ((elemPtr + 0x38#64) + 0x30#64) dd.ctr dpad hdpad
      rw [show ((elemPtr + 0x38#64) + 0x30#64) + 4#64 = (elemPtr + 0x38#64) + 0x34#64 by bv_omega] at hd8
      iMod (hd8) with [hctr hdpadP] as hu8
      iMod (byteVecOwn_to_dropSlotReady m (elemPtr + 0x38#64) dd.next) with [hnext] as hsD0
      iMod (byteVecOwn_to_dropSlotReady m ((elemPtr + 0x38#64) + 0x18#64) dd.prev) with [hprev] as hsD1
      iDestruct (dropSlotReady_open m.Block 1 (elemPtr + 0x38#64)) with [hsD0] as
        ⟨%capD0, %bufD0, %lenD0, [%hpD0 [hcap [hbuf [hlen htail]]]]⟩
      rcases hpD0 with ⟨_h24D0, hcapD0, _hrD0, hneD0⟩
      dsimp only [ptsToU64]
      wp_steps; wp_branch hdeq
      · exfalso; simp only [AtomSep.conditionHolds_EQ_addPState, beq_iff_eq] at hdeq
        exact cap_add1_ne_zero hcapD0 hdeq
      · iApply (ipm_cut_step ((ptsToUninit (elemPtr + 0x38#64) 24 ∗ m.Heap physAvail slotsAvail) -∗
          VDec.V2.wpBlock onExit
            (VDec.V2.CallCfg.ofFn pl cliSpqrDropPbChainMachCFG cliSpqrDropPbChainHints deallocSN)
            cliSpqrDropPbChainIR ab post 11
            [.i64 (elemPtr + 0x38#64), .i64 lenWord, .i64 selfPtr, .i64 bufPtr] tailPost) _)
        iSplitL [hcap hbuf hlen htail hheap]
        · iIntros hk_slot
          wp_steps; wp_finish_open_slot elemPtr, 56, capD0, bufD0, lenD0, hcapD0
        iIntros [huD0 hheap]
        simp only [Nat.reduceAdd]
        wp_drop_slot_to hsD1, elemPtr, 80, huD1,
          (VDec.V2.wpBlock onExit
            (VDec.V2.CallCfg.ofFn pl cliSpqrDropPbChainMachCFG cliSpqrDropPbChainHints deallocSN)
            cliSpqrDropPbChainIR ab post 2
            [.i64 lenWord, .i64 (elemPtr + 0x38#64), .i64 selfPtr, .i64 bufPtr] tailPost)
        iDestruct (ptsToUninit_merge_at (addr1 := elemPtr + 0x38#64) (addr2 := elemPtr + 0x50#64) (m := 24) (n := 24)
          (by bv_omega)) with [huD0 huD1] as hu48
        simp only [Nat.reduceAdd]
        iDestruct (ptsToUninit_merge_at (addr1 := elemPtr + 0x38#64) (addr2 := elemPtr + 0x68#64) (m := 48) (n := 8)
          (by bv_omega)) with [hu48 hu8] as hu56
        (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk_dir; iFrame!
  iIntros [huRecv hheap]
  iDestruct (ptsToUninit_merge (addr := elemPtr) (m := 56) (n := 56)) with [huSend huRecv] as hu112
  iApply hk; iFrame!

private theorem drop_pb_chain_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (physAvail slotsAvail deallocSN : Nat)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (ab : VDec.IR.AllocaId → BitVec 64) (post tailPost : List VDec.IR.Val → SepProp)
    (selfPtr bufPtr : BitVec 64) :
    ∀ (rest : List ChainEpochPB) (e : ChainEpochPB) (elemPtr : BitVec 64),
      (e :: rest).length < 2 ^ 63 → elemPtr.toNat + (e :: rest).length * 112 ≤ 2 ^ 64 →
      (ctx ∗ ChainEpochPBOwn m.Block elemPtr .full e ∗
        ChainEpochPBSliceOwn m.Block (elemPtr + 0x70#64) .full rest ∗ m.Heap physAvail slotsAvail ∗
        ((ptsToUninit elemPtr ((e :: rest).length * 112) ∗ m.Heap physAvail slotsAvail) -∗
          VDec.V2.wpBlock onExit
            (VDec.V2.CallCfg.ofFn pl cliSpqrDropPbChainMachCFG cliSpqrDropPbChainHints deallocSN)
            cliSpqrDropPbChainIR ab post 13 [.i64 selfPtr, .i64 bufPtr] tailPost)) ⊢
      VDec.V2.wpBlock onExit
        (VDec.V2.CallCfg.ofFn pl cliSpqrDropPbChainMachCFG cliSpqrDropPbChainHints deallocSN)
        cliSpqrDropPbChainIR ab post 3
        [.i64 (elemPtr + 0x38#64), .i64 (BitVec.ofNat 64 (e :: rest).length), .i64 selfPtr, .i64 bufPtr] tailPost := by
  intro rest; induction rest with
  | nil =>
    intro e elemPtr _ _
    iStart as [#hctx [hce [hrest [hheap hk]]]]
    iClear hrest
    iApply (drop_pb_chain_iter m physAvail slotsAvail deallocSN hdealloc ab post tailPost e elemPtr 1#64 selfPtr bufPtr)
    iFrame!
    iIntros [hu112 hheap]
    wp_steps; wp_branch heq
    · iApply hk; iFrame!
    · exfalso; simp only [AtomSep.conditionHolds_EQ_subPState] at heq; simp at heq
  | cons e2 rest2 ih =>
    intro e elemPtr hlen hbnd
    iStart as [#hctx [hce [hrest [hheap hk]]]]
    iApply (drop_pb_chain_iter m physAvail slotsAvail deallocSN hdealloc ab post tailPost e elemPtr
      (BitVec.ofNat 64 (e :: e2 :: rest2).length) selfPtr bufPtr)
    iFrame!
    iIntros [hu112 hheap]
    wp_steps; wp_branch heq
    · exfalso
      simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at heq
      have hnat := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at hnat
      rw [Nat.mod_eq_of_lt (by simp at hlen; omega)] at hnat; simp at hnat
    · have hnext_bd : (elemPtr + 0x70#64).toNat + (e2 :: rest2).length * 112 ≤ 2 ^ 64 := by
        simp only [List.length_cons] at hbnd ⊢
        have hadd : (elemPtr + 0x70#64).toNat = elemPtr.toNat + 112 := by
          rw [BitVec.toNat_add]; change (elemPtr.toNat + 112) % 2 ^ 64 = elemPtr.toNat + 112
          exact Nat.mod_eq_of_lt (by omega)
        omega
      have hsub : BitVec.ofNat 64 (e :: e2 :: rest2).length - 1#64 = BitVec.ofNat 64 (e2 :: rest2).length := by
        simpa [List.length_cons] using ofNat64_sub_one (n := (e :: e2 :: rest2).length) (by simp) (by omega)
      rw [hsub, show elemPtr + BitVec.ofNat 64 (56 + 112) = (elemPtr + 0x70#64) + 0x38#64 by bv_omega]
      dsimp only [ChainEpochPBSliceOwn]
      iDestruct hrest as [hce2 hrest2]
      iApply (ih e2 (elemPtr + 0x70#64) (by simp at hlen ⊢; omega) hnext_bd)
      iFrame!
      iIntros [huRest hheap']
      iDestruct (ptsToUninit_merge (addr := elemPtr) (m := 112) (n := (e2 :: rest2).length * 112))
        with [hu112 huRest] as huAll
      have hmul : 112 + (e2 :: rest2).length * 112 = (e :: e2 :: rest2).length * 112 := by simp; omega
      rw [hmul]; (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk; iFrame!

/-- Fixed-budget `AbiCallOk` contract for `drop_glue<pqrpb::Chain>` (`0x50` B). -/
theorem drop_pb_chain_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (pb : ChainPB) (physAvail slotsAvail deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropPbChainAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x50 (ChainPBOwn m.Block ptr .full pb) physAvail slotsAvail (48 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropPbChainAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  refine VDec.V2.liftFn_abiCallOk_decompiled_withMaxCalleeStack
    dropPbChainAtom cliSpqrDropPbChainMachCFG cliSpqrDropPbChainHints cliSpqrDropPbChainIR
    (dropGlueCallSpec m.Heap ptr 0x50 (ChainPBOwn m.Block ptr .full pb) physAvail slotsAvail (48 + deallocSN))
    deallocSN hcode (atomVeneers_of_placement dropPbChainAtom hpl)
    cliSpqrDropPbChain_decompiled ?_
    (hstack := by dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSig.c, cliSpqrDropPbChainHints])
    (hchkShape := by dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSig.c]; decide)
  v2_start as [#hctx hpre]
  dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64]
  iDestruct hpre as [%hx0 [hown hheap]]
  subst a0
  dsimp only [ChainPBOwn]
  iDestruct hown as ⟨%cap, %bufPtr, [%hp [hcap [hbuf [hlen [hlinksBuf [hnr [hep0 [hep1 [hpar hdir]]]]]]]]]⟩
  rcases hp with ⟨_h80, hlen_le, hcap112, hbufNe, _hal, hbufBd⟩
  have htail := chainPb_tail32_to_uninit (ptr + 0x30#64) pb.currentEpoch pb.sendEpoch pb.params pb.direction
  rw [show (ptr + 0x30#64) + 8#64 = ptr + 0x38#64 by bv_omega,
      show (ptr + 0x30#64) + 16#64 = ptr + 0x40#64 by bv_omega,
      show (ptr + 0x30#64) + 28#64 = ptr + 0x4c#64 by bv_omega] at htail
  iMod (htail) with [hep0 hep1 hpar hdir] as huTail32
  iMod (byteVecOwn_to_dropSlotReady m (ptr + 0x18#64) pb.nextRoot) with [hnr] as hsNr
  -- Linear join at blk 13 after dropping all `pb.links` elements
  iApply (ipm_cut_step (((ptsToU64 (ptr + 8#64) .full bufPtr ∗ ptsToU64 (ptr + 0x10#64) .full (BitVec.ofNat 64 pb.links.length) ∗
      (if cap = 0 then emp else ptsToUninit bufPtr (cap * 112) ∗ m.Block bufPtr (cap * 112)) ∗
      m.Heap physAvail slotsAvail) -∗
    VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropPbChainMachCFG cliSpqrDropPbChainHints deallocSN)
      cliSpqrDropPbChainIR allocaBase (fun _ => (ptsToUninit ptr 80 ∗ m.Heap physAvail slotsAvail) ∗ emp)
      13 [.i64 ptr, .i64 bufPtr] (fun _ => ptsToUninit ptr 80 ∗ m.Heap physAvail slotsAvail))) _)
  iSplitL [hbuf hlen hlinksBuf hheap]
  · iIntros hk13
    dsimp only [ptsToU64]
    wp_steps
    rw [show ptr + 0x10#64 = (ptr + 8#64) + 8#64 by bv_omega]
    wp_steps
    rw [show BitVec.ofNat 64 (8 + 8) = 0x10#64 from rfl]
    wp_branch hlen0
    · cases hlinks : pb.links with
      | nil =>
        by_cases hc0 : cap = 0
        · subst hc0; simp only [↓reduceIte]; iApply hk13; iFrame!
        · simp only [hc0, ↓reduceIte, ChainEpochPBSliceOwn, List.length_nil, Nat.zero_mul,
            Nat.sub_zero, BitVec.add_zero]
          iDestruct hlinksBuf as [hemp [hbu hblk]]; iClear hemp
          iApply hk13; iFrame!
      | cons e rest =>
        exfalso; rw [hlinks] at hlen0 hlen_le
        have := (cap_ofNat64_eq_zero_iff (by simp only [List.length_cons] at hlen_le ⊢; omega)).mp hlen0; simp at this
    · cases hlinks : pb.links with
      | nil => exfalso; rw [hlinks] at hlen0; simp at hlen0
      | cons e rest =>
        have hll : (e :: rest).length ≤ cap := by rw [← hlinks]; exact hlen_le
        have hc_ne : cap ≠ 0 := by simp at hll; omega
        simp only [hc_ne, ↓reduceIte]
        iDestruct hlinksBuf as [hsl [hrem hblk]]
        dsimp only [ChainEpochPBSliceOwn]
        iDestruct hsl as [hce hrest]
        wp_steps; wp_jump
        iApply (drop_pb_chain_loop m physAvail slotsAvail deallocSN hdealloc allocaBase _ _
          ptr bufPtr rest e bufPtr (by omega) (by omega))
        iFrame!
        iIntros [huUsed hheap]
        iDestruct (ptsToUninit_merge (addr := bufPtr) (m := (e :: rest).length * 112)
          (n := (cap - (e :: rest).length) * 112)) with [huUsed hrem] as huAll
        have hmul : (e :: rest).length * 112 + (cap - (e :: rest).length) * 112 = cap * 112 := by omega
        rw [hmul]; (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk13; iFrame!
  iIntros [hbuf [hlen [hbufAll hheap]]]
  -- Blk 13 -> blk 15: free links Vec buffer (`cap * 112`) if `cap ≠ 0`
  iApply (ipm_cut_step ((ptsToUninit ptr 24 ∗ m.Heap physAvail slotsAvail) -∗
    VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropPbChainMachCFG cliSpqrDropPbChainHints deallocSN)
      cliSpqrDropPbChainIR allocaBase (fun _ => (ptsToUninit ptr 80 ∗ m.Heap physAvail slotsAvail) ∗ emp)
      15 [.i64 ptr] (fun _ => ptsToUninit ptr 80 ∗ m.Heap physAvail slotsAvail)) _)
  iSplitL [hcap hbuf hlen hbufAll hheap]
  · iIntros hk15
    dsimp only [ptsToU64]
    wp_steps; wp_branch hcbz
    · rcases (cap_ofNat64_eq_zero_iff (by omega)).mp hcbz with rfl
      iMod (vecHdr24_to_uninit ptr 0#64 bufPtr (BitVec.ofNat 64 pb.links.length)) with [hcap hbuf hlen] as hu24
      iClear hbufAll; iApply hk15; iFrame!
    · have hc : cap ≠ 0 := by rintro rfl; simp at hcbz
      simp only [hc, ↓reduceIte]
      iDestruct hbufAll as [hbu hblk]
      wp_steps; rw [bv_cap_mul112 hcap112]
      wp_call_dealloc bufPtr, (cap * 112)
      iMod (vecHdr24_to_uninit ptr (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 pb.links.length)) with [hcap hbuf hlen] as hu24
      wp_steps; wp_jump; iApply hk15; iFrame!
  iIntros [hu0 hheap]
  -- Blk 15: drop `nextRoot` at `ptr + 0x18` (tail call or return)
  iDestruct (dropSlotReady_open m.Block 1 (ptr + 0x18#64)) with [hsNr] as
    ⟨%capN, %bufN, %lenN, [%hpN [hcap [hbuf [hlen htail]]]]⟩
  rcases hpN with ⟨_h24N, hcapN, _hrN, hneN⟩
  dsimp only [ptsToU64]
  wp_steps; wp_branch hcbzN
  · rcases (cap_ofNat64_eq_zero_iff hcapN).mp hcbzN with rfl
    try simp only [Nat.reduceAdd]
    iMod (vecHdr24_to_uninit_off ptr 24 0#64 bufN lenN) with [hcap hbuf hlen] as hu1
    iClear htail
    iDestruct (ptsToUninit_merge (addr := ptr) (m := 24) (n := 24)) with [hu0 hu1] as hu48
    iDestruct (ptsToUninit_merge (addr := ptr) (m := 48) (n := 32)) with [hu48 huTail32] as hu80
    wp_steps; wp_ret
  · have hcN : capN ≠ 0 := by rintro rfl; simp at hcbzN
    simp only [hcN, ↓reduceIte, Nat.mul_one]
    iDestruct htail as [hbu hblk]
    wp_steps
    iMod (vecHdr24_to_uninit_off ptr 24 (BitVec.ofNat 64 capN) bufN lenN) with [hcap hbuf hlen] as hu1
    iDestruct (ptsToUninit_merge (addr := ptr) (m := 24) (n := 24)) with [hu0 hu1] as hu48
    iDestruct (ptsToUninit_merge (addr := ptr) (m := 48) (n := 32)) with [hu48 huTail32] as hu80
    wp_tail_dealloc bufN, capN, cliSpqrDropPbChainHints, cliSpqrDropPbChainIR

/-! ## 4. `drop_in_place<Option<pqrpb::PolynomialEncoder>>` (`dropOptPbPolyEncoderAtom`, `57i`) -/

set_option hygiene false in
local macro "wp_nested_vec_loop" latchBid:num "," l0Args:term "," l1Args:term : tactic =>
  `(tactic| (
    have h0 : BitVec.ofNat 64 (8 + 18446744073709551608) = 0#64 := by decide
    intro n; induction n with
    | zero =>
      intro elemPtr _ _
      iStart as [#hctx [hslice [hheap hk]]]
      iDestruct (dropSliceReady_cons m.Block 1 elemPtr 0) with [hslice] as [hslot hnil]
      iClear hnil
      wp_drop_slot_to_pre hslot, elemPtr, hu0,
        (VDec.V2.wpBlock onExit
          (VDec.V2.CallCfg.ofFn pl cliSpqrDropOptPbPolyEncMachCFG cliSpqrDropOptPbPolyEncHints deallocSN)
          cliSpqrDropOptPbPolyEncIR ab post $latchBid $l0Args tailPost),
        (simp only [h0, BitVec.add_zero]; wp_steps)
      wp_steps; wp_branch heq
      · iApply hk; iFrame!
      · exfalso; simp only [AtomSep.conditionHolds_EQ_subPState] at heq; simp at heq
    | succ k ih =>
      intro elemPtr hlen hbnd
      iStart as [#hctx [hslice [hheap hk]]]
      iDestruct (dropSliceReady_cons m.Block 1 elemPtr (k + 1)) with [hslice] as [hslot hrest]
      wp_drop_slot_to_pre hslot, elemPtr, hu0,
        (VDec.V2.wpBlock onExit
          (VDec.V2.CallCfg.ofFn pl cliSpqrDropOptPbPolyEncMachCFG cliSpqrDropOptPbPolyEncHints deallocSN)
          cliSpqrDropOptPbPolyEncIR ab post $latchBid $l1Args tailPost),
        (simp only [h0, BitVec.add_zero]; wp_steps)
      wp_steps; wp_branch heq
      · exfalso
        simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at heq
        have hnat := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at hnat
        rw [Nat.mod_eq_of_lt (by omega)] at hnat; omega
      · have hnext_bd : (elemPtr + 24#64).toNat + (k + 1) * 24 ≤ 2 ^ 64 := by
          have hadd : (elemPtr + 24#64).toNat = elemPtr.toNat + 24 := by
            rw [BitVec.toNat_add]; change (elemPtr.toNat + 24) % 2 ^ 64 = elemPtr.toNat + 24
            exact Nat.mod_eq_of_lt (by omega)
          omega
        rw [ofNat64_sub_one (n := k + 2) (by omega) (by omega),
            show elemPtr + BitVec.ofNat 64 (8 + 24) = (elemPtr + 24#64) + 8#64 by bv_omega]
        iApply (ih (elemPtr + 24#64) (by omega) hnext_bd)
        iFrame!
        iIntros [huRest hheap']
        iDestruct (ptsToUninit_merge (addr := elemPtr) (m := 24) (n := (k + 1) * 24))
          with [hu0 huRest] as huAll
        have hmul : 24 + (k + 1) * 24 = (k + 2) * 24 := by omega
        rw [hmul]; (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk; iFrame!))

private theorem drop_poly_enc_pts_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (physAvail slotsAvail deallocSN : Nat)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (ab : VDec.IR.AllocaId → BitVec 64) (post tailPost : List VDec.IR.Val → SepProp)
    (cap0 buf0 selfPtr : BitVec 64) :
    ∀ (n : Nat) (elemPtr : BitVec 64),
      n + 1 < 2 ^ 63 → elemPtr.toNat + (n + 1) * 24 ≤ 2 ^ 64 →
      (ctx ∗ DropSliceReady m.Block 1 elemPtr (n + 1) ∗ m.Heap physAvail slotsAvail ∗
        ((ptsToUninit elemPtr ((n + 1) * 24) ∗ m.Heap physAvail slotsAvail) -∗
          VDec.V2.wpBlock onExit
            (VDec.V2.CallCfg.ofFn pl cliSpqrDropOptPbPolyEncMachCFG cliSpqrDropOptPbPolyEncHints deallocSN)
            cliSpqrDropOptPbPolyEncIR ab post 6 [.i64 cap0, .i64 selfPtr, .i64 buf0] tailPost)) ⊢
      VDec.V2.wpBlock onExit
        (VDec.V2.CallCfg.ofFn pl cliSpqrDropOptPbPolyEncMachCFG cliSpqrDropOptPbPolyEncHints deallocSN)
        cliSpqrDropOptPbPolyEncIR ab post 4
        [.i64 (elemPtr + 8#64), .i64 (BitVec.ofNat 64 (n + 1)), .i64 cap0, .i64 selfPtr, .i64 buf0] tailPost := by
  wp_nested_vec_loop 3,
    [.i64 1#64, .i64 (elemPtr + 8#64), .i64 cap0, .i64 selfPtr, .i64 buf0],
    [.i64 (BitVec.ofNat 64 (k + 2)), .i64 (elemPtr + 8#64), .i64 cap0, .i64 selfPtr, .i64 buf0]

private theorem drop_poly_enc_polys_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (physAvail slotsAvail deallocSN : Nat)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (ab : VDec.IR.AllocaId → BitVec 64) (post tailPost : List VDec.IR.Val → SepProp)
    (buf1 selfPtr : BitVec 64) :
    ∀ (n : Nat) (elemPtr : BitVec 64),
      n + 1 < 2 ^ 63 → elemPtr.toNat + (n + 1) * 24 ≤ 2 ^ 64 →
      (ctx ∗ DropSliceReady m.Block 1 elemPtr (n + 1) ∗ m.Heap physAvail slotsAvail ∗
        ((ptsToUninit elemPtr ((n + 1) * 24) ∗ m.Heap physAvail slotsAvail) -∗
          VDec.V2.wpBlock onExit
            (VDec.V2.CallCfg.ofFn pl cliSpqrDropOptPbPolyEncMachCFG cliSpqrDropOptPbPolyEncHints deallocSN)
            cliSpqrDropOptPbPolyEncIR ab post 13 [.i64 selfPtr, .i64 buf1] tailPost)) ⊢
      VDec.V2.wpBlock onExit
        (VDec.V2.CallCfg.ofFn pl cliSpqrDropOptPbPolyEncMachCFG cliSpqrDropOptPbPolyEncHints deallocSN)
        cliSpqrDropOptPbPolyEncIR ab post 11
        [.i64 (elemPtr + 8#64), .i64 (BitVec.ofNat 64 (n + 1)), .i64 selfPtr, .i64 buf1] tailPost := by
  wp_nested_vec_loop 10,
    [.i64 1#64, .i64 (elemPtr + 8#64), .i64 selfPtr, .i64 buf1],
    [.i64 (BitVec.ofNat 64 (k + 2)), .i64 (elemPtr + 8#64), .i64 selfPtr, .i64 buf1]

/-- Fixed-budget `AbiCallOk` contract for `drop_glue<Option<pqrpb::PolynomialEncoder>>` (`0x38` B). -/
theorem drop_opt_pb_poly_encoder_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (opt : Option PolynomialEncoder) (physAvail slotsAvail deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropOptPbPolyEncoderAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x38
        (OptPolyEncoderPBOwn m.Block ptr .full opt) physAvail slotsAvail (64 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropOptPbPolyEncoderAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  refine VDec.V2.liftFn_abiCallOk_decompiled_withMaxCalleeStack
    dropOptPbPolyEncoderAtom cliSpqrDropOptPbPolyEncMachCFG cliSpqrDropOptPbPolyEncHints
    cliSpqrDropOptPbPolyEncIR
    (dropGlueCallSpec m.Heap ptr 0x38 (OptPolyEncoderPBOwn m.Block ptr .full opt) physAvail slotsAvail (64 + deallocSN))
    deallocSN hcode (atomVeneers_of_placement dropOptPbPolyEncoderAtom hpl)
    cliSpqrDropOptPbPolyEnc_decompiled ?_
    (hstack := by dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSig.c, cliSpqrDropOptPbPolyEncHints])
    (hchkShape := by dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSig.c]; decide)
  v2_start as [#hctx hpre]
  dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64]
  iDestruct hpre as [%hx0 [hown hheap]]
  subst a0
  cases opt with
  | none =>
    dsimp only [OptPolyEncoderPBOwn]
    iDestruct hown as ⟨%tail, [%hp [hw htail]]⟩
    rcases hp with ⟨_, htlen⟩
    dsimp only [ptsToU64]
    wp_steps; wp_branch heq
    · iMod (niche_to_uninit ptr 0x38 48 rfl tail htlen) with [hw htail] as hu56
      wp_steps; wp_ret
    · exfalso; simp only [AtomSep.conditionHolds_EQ_addPState, vecNoneNicheWord] at heq; simp at heq
  | some pb =>
    dsimp only [OptPolyEncoderPBOwn, PolynomialEncoderPBOwn, ProtoPolyEncoderOwn]
    iDestruct hown as ⟨%pad, [%hp56 [hpts [hpolys [hidx hpadP]]]]⟩
    rcases hp56 with ⟨_h56, hpad⟩
    dsimp only [SpqrNestedByteVecOwn]
    iDestruct hpts as ⟨%cap0, %buf0, [%hp0 [hcap0 [hbuf0 [hlen0 hptsBuf]]]]⟩
    rcases hp0 with ⟨_, hle0, hc24_0, hne0, _, hbd0⟩
    iDestruct hpolys as ⟨%cap1, %buf1, [%hp1 [hcap1 [hbuf1 [hlen1 hpolysBuf]]]]⟩
    rcases hp1 with ⟨_, hle1, hc24_1, hne1, _, hbd1⟩
    have hidx8 := pair_u32_pad4_to_uninit8 (ptr + 0x30#64) (pbToProtoPolyEncoder pb).idx pad hpad
    rw [show (ptr + 0x30#64) + 4#64 = ptr + 0x34#64 by bv_omega] at hidx8
    iMod (hidx8) with [hidx hpadP] as huIdx8
    dsimp only [ptsToU64]
    wp_steps; wp_branch heq0
    · exfalso; simp only [AtomSep.conditionHolds_EQ_addPState, beq_iff_eq] at heq0
      exact cap_add1_ne_zero (by omega) heq0
    · -- Blk 1 -> blk 6: drop `pts` elements
      iApply (ipm_cut_step (((ptsToU64 (ptr + 8#64) .full buf0 ∗
          ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 (pbToProtoPolyEncoder pb).pts.length) ∗
          (if cap0 = 0 then emp else ptsToUninit buf0 (cap0 * 24) ∗ m.Block buf0 (cap0 * 24)) ∗
          m.Heap physAvail slotsAvail) -∗
        VDec.V2.wpBlock onExit
          (VDec.V2.CallCfg.ofFn pl cliSpqrDropOptPbPolyEncMachCFG cliSpqrDropOptPbPolyEncHints deallocSN)
          cliSpqrDropOptPbPolyEncIR allocaBase (fun _ => (ptsToUninit ptr 56 ∗ m.Heap physAvail slotsAvail) ∗ emp)
          6 [.i64 (BitVec.ofNat 64 cap0), .i64 ptr, .i64 buf0]
          (fun _ => ptsToUninit ptr 56 ∗ m.Heap physAvail slotsAvail))) _)
      iSplitL [hbuf0 hlen0 hptsBuf hheap]
      · iIntros hk6
        wp_steps
        rw [show ptr + 16#64 = (ptr + 8#64) + 8#64 by bv_omega]
        wp_steps
        rw [show BitVec.ofNat 64 (8 + 8) = 16#64 from rfl]
        wp_branch hlen0_z
        · cases hpl0 : (pbToProtoPolyEncoder pb).pts with
          | nil =>
            by_cases hc0 : cap0 = 0
            · subst hc0; simp only [↓reduceIte]; iApply hk6; iFrame!
            · simp only [hc0, ↓reduceIte, SpqrByteVecSliceOwn, RustVecU8SliceOwn, List.length_nil,
                Nat.zero_mul, Nat.sub_zero, BitVec.add_zero]
              iDestruct hptsBuf as [hemp [hbu hblk]]; iClear hemp; iApply hk6; iFrame!
          | cons x0 xs =>
            exfalso; rw [hpl0] at hlen0_z hle0
            have := (cap_ofNat64_eq_zero_iff (by simp only [List.length_cons] at hle0 ⊢; omega)).mp hlen0_z; simp at this
        · cases hpl0 : (pbToProtoPolyEncoder pb).pts with
          | nil => exfalso; rw [hpl0] at hlen0_z; simp at hlen0_z
          | cons x0 xs =>
            have hll0 : (x0 :: xs).length ≤ cap0 := by rw [← hpl0]; exact hle0
            have hc0 : cap0 ≠ 0 := by simp at hll0; omega
            simp only [hc0, ↓reduceIte]
            iDestruct hptsBuf as [hsl [hrem hblk]]
            iMod (byteVecSliceOwn_to_dropSliceReady m buf0 (x0 :: xs)) with [hsl] as hdrop
            wp_steps; wp_jump
            iApply (drop_poly_enc_pts_loop m physAvail slotsAvail deallocSN hdealloc allocaBase _ _
              (BitVec.ofNat 64 cap0) buf0 ptr xs.length buf0 (by simp at hll0; omega) (by simp at hll0; omega))
            dsimp only [List.length_cons]
            iFrame!
            iIntros [huUsed hheap]
            iDestruct (ptsToUninit_merge (addr := buf0) (m := (xs.length + 1) * 24)
              (n := (cap0 - (xs.length + 1)) * 24)) with [huUsed hrem] as huAll
            have hmul : (xs.length + 1) * 24 + (cap0 - (xs.length + 1)) * 24 = cap0 * 24 := by simp at hll0; omega
            rw [hmul]; (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk6; iFrame!
      iIntros [hbuf0 [hlen0 [hptsAll hheap]]]
      -- Blk 6 -> blk 8: free `pts` buffer (`cap0 * 24`) if `cap0 ≠ 0`
      iApply (ipm_cut_step ((ptsToUninit ptr 24 ∗ m.Heap physAvail slotsAvail) -∗
        VDec.V2.wpBlock onExit
          (VDec.V2.CallCfg.ofFn pl cliSpqrDropOptPbPolyEncMachCFG cliSpqrDropOptPbPolyEncHints deallocSN)
          cliSpqrDropOptPbPolyEncIR allocaBase (fun _ => (ptsToUninit ptr 56 ∗ m.Heap physAvail slotsAvail) ∗ emp)
          8 [.i64 ptr] (fun _ => ptsToUninit ptr 56 ∗ m.Heap physAvail slotsAvail)) _)
      iSplitL [hcap0 hbuf0 hlen0 hptsAll hheap]
      · iIntros hk8
        wp_steps; wp_branch hcbz0
        · rcases (cap_ofNat64_eq_zero_iff (by omega)).mp hcbz0 with rfl
          iMod (vecHdr24_to_uninit ptr 0#64 buf0 (BitVec.ofNat 64 (pbToProtoPolyEncoder pb).pts.length))
            with [hcap0 hbuf0 hlen0] as hu0
          iClear hptsAll; iApply hk8; iFrame!
        · have hc0 : cap0 ≠ 0 := by rintro rfl; simp at hcbz0
          simp only [hc0, ↓reduceIte]
          iDestruct hptsAll as [hbu hblk]
          wp_steps; rw [bv_cap_mul24 hc24_0]
          wp_call_dealloc buf0, (cap0 * 24)
          iMod (vecHdr24_to_uninit ptr (BitVec.ofNat 64 cap0) buf0
            (BitVec.ofNat 64 (pbToProtoPolyEncoder pb).pts.length)) with [hcap0 hbuf0 hlen0] as hu0
          wp_steps; wp_jump; iApply hk8; iFrame!
      iIntros [hu0 hheap]
      -- Blk 8 -> blk 13: drop `polys` elements
      iApply (ipm_cut_step (((ptsToU64 (ptr + 0x18#64 + 8#64) .full buf1 ∗
          ptsToU64 (ptr + 0x18#64 + 16#64) .full (BitVec.ofNat 64 (pbToProtoPolyEncoder pb).polys.length) ∗
          (if cap1 = 0 then emp else ptsToUninit buf1 (cap1 * 24) ∗ m.Block buf1 (cap1 * 24)) ∗
          m.Heap physAvail slotsAvail) -∗
        VDec.V2.wpBlock onExit
          (VDec.V2.CallCfg.ofFn pl cliSpqrDropOptPbPolyEncMachCFG cliSpqrDropOptPbPolyEncHints deallocSN)
          cliSpqrDropOptPbPolyEncIR allocaBase (fun _ => (ptsToUninit ptr 56 ∗ m.Heap physAvail slotsAvail) ∗ emp)
          13 [.i64 ptr, .i64 buf1] (fun _ => ptsToUninit ptr 56 ∗ m.Heap physAvail slotsAvail))) _)
      iSplitL [hbuf1 hlen1 hpolysBuf hheap]
      · iIntros hk13
        wp_steps
        rw [show ptr + BitVec.ofNat 64 (24 + 8) = ptr + 32#64 by bv_omega,
            show ptr + BitVec.ofNat 64 (24 + 16) = (ptr + 32#64) + 8#64 by bv_omega]
        wp_steps
        wp_branch hlen1_z
        · cases hpl1 : (pbToProtoPolyEncoder pb).polys with
          | nil =>
            by_cases hc1 : cap1 = 0
            · subst hc1; simp only [↓reduceIte]; iApply hk13; iFrame!
            · simp only [hc1, ↓reduceIte, SpqrByteVecSliceOwn, RustVecU8SliceOwn, List.length_nil,
                Nat.zero_mul, Nat.sub_zero, BitVec.add_zero]
              iDestruct hpolysBuf as [hemp [hbu hblk]]; iClear hemp; iApply hk13; iFrame!
          | cons x0 xs =>
            exfalso; rw [hpl1] at hlen1_z hle1
            have := (cap_ofNat64_eq_zero_iff (by simp only [List.length_cons] at hle1 ⊢; omega)).mp hlen1_z; simp at this
        · cases hpl1 : (pbToProtoPolyEncoder pb).polys with
          | nil => exfalso; rw [hpl1] at hlen1_z; simp at hlen1_z
          | cons x0 xs =>
            have hll1 : (x0 :: xs).length ≤ cap1 := by rw [← hpl1]; exact hle1
            have hc1 : cap1 ≠ 0 := by simp at hll1; omega
            simp only [hc1, ↓reduceIte]
            iDestruct hpolysBuf as [hsl [hrem hblk]]
            iMod (byteVecSliceOwn_to_dropSliceReady m buf1 (x0 :: xs)) with [hsl] as hdrop
            wp_steps; wp_jump
            iApply (drop_poly_enc_polys_loop m physAvail slotsAvail deallocSN hdealloc allocaBase _ _
              buf1 ptr xs.length buf1 (by simp at hll1; omega) (by simp at hll1; omega))
            dsimp only [List.length_cons]
            iFrame!
            iIntros [huUsed hheap]
            iDestruct (ptsToUninit_merge (addr := buf1) (m := (xs.length + 1) * 24)
              (n := (cap1 - (xs.length + 1)) * 24)) with [huUsed hrem] as huAll
            have hmul : (xs.length + 1) * 24 + (cap1 - (xs.length + 1)) * 24 = cap1 * 24 := by simp at hll1; omega
            rw [hmul]; (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk13; iFrame!
      iIntros [hbuf1 [hlen1 [hpolysAll hheap]]]
      -- Blk 13: free `polys` buffer (`cap1 * 24`) via tail call or return
      wp_steps; wp_branch hcbz1
      · rcases (cap_ofNat64_eq_zero_iff (by omega)).mp hcbz1 with rfl
        try simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
        iMod (vecHdr24_to_uninit (ptr + 0x18#64) 0#64 buf1
          (BitVec.ofNat 64 (pbToProtoPolyEncoder pb).polys.length)) with [hcap1 hbuf1 hlen1] as hu1
        iClear hpolysAll
        iDestruct (ptsToUninit_merge (addr := ptr) (m := 24) (n := 24)) with [hu0 hu1] as hu48
        iDestruct (ptsToUninit_merge (addr := ptr) (m := 48) (n := 8)) with [hu48 huIdx8] as hu56
        wp_steps; wp_ret
      · have hc1 : cap1 ≠ 0 := by rintro rfl; simp at hcbz1
        simp only [hc1, ↓reduceIte]
        iDestruct hpolysAll as [hbu hblk]
        wp_steps; rw [bv_cap_mul24 hc24_1]
        try simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
        iMod (vecHdr24_to_uninit (ptr + 0x18#64) (BitVec.ofNat 64 cap1) buf1
          (BitVec.ofNat 64 (pbToProtoPolyEncoder pb).polys.length)) with [hcap1 hbuf1 hlen1] as hu1
        iDestruct (ptsToUninit_merge (addr := ptr) (m := 24) (n := 24)) with [hu0 hu1] as hu48
        iDestruct (ptsToUninit_merge (addr := ptr) (m := 48) (n := 8)) with [hu48 huIdx8] as hu56
        wp_tail_dealloc buf1, (cap1 * 24), cliSpqrDropOptPbPolyEncHints, cliSpqrDropOptPbPolyEncIR

end LibsignalBinary.Proofs.Cli.SpqrSendDropPb
