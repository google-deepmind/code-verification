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
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDropBase
import ProofLib.IPM
import ProofLib.VDec.V2
import LibsignalBinary.Proofs.Cli.SpqrSendDefs
import LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf
import LibsignalBinary.Proofs.Cli.SpqrSendDropPoly
import GeneratedLean.VDec.CliSpqrDropStatesDecomp

/-!
# `libsignal_cli_ratchet` `States` Drop Glue (`Cli.SpqrSendDropStates`)

Proves `drop_states_fixed_ok` (`dropStatesAtom`, `181i`: `drop_in_place<spqr::v1::chunked::states::States>`,
dispatching over `dropStatesJtAtom` across all 11 `States` variants) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendDropStates

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_uninit_of_full
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_realizes_bytes realizeRODataBytes)
open AtomSep.ABI.V2 (CallSpec CallSig FnSpecAt fnSpecAt_of_abiCallOk)
open AtomSep.IPM (ptsToU64_to_uninit ptsToUninit_merge ptsToUninit_merge_at)
open VDec.Lift (FrameLayout)
open CryptoGames.LibsignalSession (ShaCompress)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (
  PolyEncoder PolyDecoder States spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  dropStatesAtom dropStatesJtAtom dropPolyDecoderAtom dropPolyEncoderAtom dropUnchunkedCt1SentAtom
  CliSpqrSendPlacement CliSpqrSendLoadedCtx
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn AuthenticatorOwn PointSliceOwn PolySliceOwn PolyEncoderOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  PolyEncoderTag64Own UnchunkedKeysUnsampledOwn UnchunkedHeaderSentOwn
  UnchunkedEkSentOwn UnchunkedEkSentCt1ReceivedOwn UnchunkedNoHeaderReceivedOwn
  UnchunkedHeaderReceivedOwn UnchunkedCt1SentOwn UnchunkedCt1SentEkReceivedOwn
  UnchunkedCt2SentOwn ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn
  ChunkedEkSentCt1ReceivedOwn ChunkedEkReceivedCt1SampledOwn ChunkedCt2SampledOwn StatesOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (
  DeallocOk freeBlockNoRefundCallSpec dealloc_no_refund_fnSpecAt
  dropGlueFixedSpec dropGlueCallSpec atomVeneers_of_placement
  byteVecOwn_to_dropSlotReady ipm_cut_step dropSlotReady_open
  vecHdr24_to_uninit vecHdr24_to_uninit_off cap_ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf (drop_unchunked_ct1_sent_fixed_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendDropPoly (
  drop_poly_decoder_fixed_ok drop_poly_encoder_fixed_ok drop_poly_encoder_tag64_fixed_ok
)
open GeneratedLean.VDec.CliSpqrDropStatesDecomp (
  cliSpqrDropStatesMachCFG cliSpqrDropStatesHints cliSpqrDropStatesIR cliSpqrDropStates_decompiled
)

/-! ## 1. Callee `FnSpecAt` Bridges, Jump-Table Byte Extraction & Slot Macros -/

private theorem drop_poly_decoder_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (dec : PolyDecoder) (pa sa deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial11PolyDecoderECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId + 0#64)
      (dropGlueCallSpec m.Heap ptr 0x190 (PolyDecoderOwn m.Block ptr .full dec) pa sa (32 + deallocSN)) := by
  rw [BitVec.add_zero]
  exact fnSpecAt_of_abiCallOk (drop_poly_decoder_fixed_ok m ptr dec pa sa deallocSN hpl hctx hdealloc)

private theorem drop_poly_encoder_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (enc : PolyEncoder) (pa sa deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial11PolyEncoderECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId + 0#64)
      (dropGlueCallSpec m.Heap ptr 0x190 (PolyEncoderOwn m.Block ptr .full enc) pa sa (32 + deallocSN)) := by
  rw [BitVec.add_zero]
  exact fnSpecAt_of_abiCallOk (drop_poly_encoder_fixed_ok m ptr enc pa sa deallocSN hpl hctx hdealloc)

private theorem drop_poly_encoder_tag64_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (enc : PolyEncoder) (pa sa deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial11PolyEncoderECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId + 0#64)
      (dropGlueCallSpec m.Heap ptr 0x190 (PolyEncoderTag64Own m.Block ptr .full enc) pa sa (32 + deallocSN)) := by
  rw [BitVec.add_zero]
  exact fnSpecAt_of_abiCallOk (drop_poly_encoder_tag64_fixed_ok m ptr enc pa sa deallocSN hpl hctx hdealloc)

private theorem drop_unchunked_ct1_sent_fnSpecAt {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (u : Ct1Sent (spqrAuthApi F))
    (pa sa deallocSN : Nat) (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ct7Ct1SentECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId + 0#64)
      (dropGlueCallSpec m.Heap ptr 0x80 (UnchunkedCt1SentOwn m.Block ptr .full u) pa sa (32 + deallocSN)) := by
  rw [BitVec.add_zero]
  exact fnSpecAt_of_abiCallOk (drop_unchunked_ct1_sent_fixed_ok m ptr u pa sa deallocSN hpl hctx hdealloc)

private theorem jt_byte_at {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (k : Nat) (b : BitVec 8)
    (hk : k < dropStatesJtAtom.bytes.length) (hb : dropStatesJtAtom.bytes[k] = b) :
    ctx ⊢ ptsTo
      (pl.atomAddr LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states6StatesECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId + BitVec.ofNat 64 k)
      .discarded [b] := by
  have hro : ctx ⊢ RODataAtomLoaded dropStatesJtAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  have hreal : realizeRODataBytes dropStatesJtAtom pl = dropStatesJtAtom.bytes := rfl
  have hbytes : ctx ⊢ ptsTo (pl.atomAddr dropStatesJtAtom.id) .discarded dropStatesJtAtom.bytes := by
    have h1 := roDataAtomLoaded_realizes_bytes dropStatesJtAtom pl (by decide)
    rw [hreal] at h1; exact Entails.trans hro h1
  have hlen10 : dropStatesJtAtom.bytes.length = 10 := rfl
  have hsplit : dropStatesJtAtom.bytes =
      dropStatesJtAtom.bytes.take k ++ ([b] ++ dropStatesJtAtom.bytes.drop (k + 1)) := by
    rw [← hb]; simp
  refine Entails.trans hbytes ?_
  rw [hsplit, AtomSep.ptsTo_append (by simp only [List.length_take, List.length_append, List.length_cons,
        List.length_nil, List.length_drop, hlen10]; omega),
      AtomSep.ptsTo_append (by simp only [List.length_cons, List.length_nil, List.length_drop, hlen10]; omega),
      List.length_take_of_le (Nat.le_of_lt hk)]
  change (ptsTo (pl.atomAddr dropStatesJtAtom.id) .discarded _ ∗
    ptsTo (pl.atomAddr dropStatesJtAtom.id + BitVec.ofNat 64 k) .discarded [b] ∗ _) ⊢
    ptsTo (pl.atomAddr dropStatesJtAtom.id + BitVec.ofNat 64 k) .discarded [b]
  iStart as [_ [hbk _]]; iExact hbk

private theorem polyEncoderTag64_peek (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (enc : PolyEncoder) :
    PolyEncoderTag64Own block p .full enc ⊢
      ∃ₛ tag : BitVec 64, ⌜tag = 0#64 ∨ tag = 1#64⌝ ∗
        ptsToU64 p .full tag ∗ (ptsToU64 p .full tag -∗ PolyEncoderTag64Own block p .full enc) := by
  iStart as h
  dsimp only [PolyEncoderTag64Own]
  iDestruct h as ⟨%pad1, [%hp [hidx [hpad hbody]]]⟩
  cases hs : enc.s with
  | points pts =>
    dsimp only
    iDestruct hbody as [%h16 [htag hpts]]
    iExists 0#64; iFrame!
    iIntros htag'
    iExists pad1; iFrame!
  | polys polys =>
    dsimp only
    iDestruct hbody as [%h16 [htag hpolys]]
    iExists 1#64; iFrame!
    iIntros htag'
    iExists pad1; iFrame!

set_option hygiene false in
local macro "wp_call_dealloc" bufV:term "," reqV:term : tactic =>
  `(tactic| (
    iDestruct (dealloc_no_refund_fnSpecAt m $bufV $reqV physAvail slotsAvail deallocSN hdealloc) with [#hctx] as #hfree
    wp_call (freeBlockNoRefundCallSpec m.Heap m.Block $bufV $reqV physAvail slotsAvail deallocSN)
    · dsimp only [freeBlockNoRefundCallSpec, CallSpec.fn3_void, CallSig.c]; omega
    dsimp only [freeBlockNoRefundCallSpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD,
      AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hbu hblk hheap]
    · iFrame!
    iIntros hheap; iClear hfree))

set_option hygiene false in
local macro "wp_states_slot" hv:ident "," vVal:term "," off:num "," nextBid:num "," huOut:ipat : tactic =>
  `(tactic| (
    iRename $hv to hv_cur
    iMod (byteVecOwn_to_dropSlotReady m (ptr + BitVec.ofNat 64 $off) $vVal) with [hv_cur] as hslot_cur
    iApply (ipm_cut_step ((ptsToUninit (ptr + BitVec.ofNat 64 $off) 24 ∗ m.Heap physAvail slotsAvail) -∗
      VDec.V2.wpBlock onExit
        (VDec.V2.CallCfg.ofFn pl cliSpqrDropStatesMachCFG cliSpqrDropStatesHints (32 + deallocSN))
        cliSpqrDropStatesIR ab (StatesRetPost m ptr physAvail slotsAvail) $nextBid [.i64 ptr]
        (StatesTailPost m ptr physAvail slotsAvail)) _)
    iSplitL [hslot_cur hheap]
    · iIntros hk_slot
      iDestruct (dropSlotReady_open m.Block 1 (ptr + BitVec.ofNat 64 $off)) with [hslot_cur] as
        ⟨%cap_s, %buf_s, %len_s, [%hp_s [hcap [hbuf [hlen htail]]]]⟩
      rcases hp_s with ⟨_h24, hcap63, _hr63, hne_s⟩
      dsimp only [ptsToU64]
      wp_steps; wp_branch hcbz
      · rcases (cap_ofNat64_eq_zero_iff hcap63).mp hcbz with rfl
        (try simp only [Nat.reduceAdd])
        iMod (vecHdr24_to_uninit_off ptr $off 0#64 buf_s len_s) with [hcap hbuf hlen] as hu_s
        iClear htail; (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk_slot; iFrame!
      · have hc_ne : cap_s ≠ 0 := by rintro rfl; simp at hcbz
        simp only [hc_ne, ↓reduceIte, Nat.mul_one]
        iDestruct htail as [hbu hblk]
        wp_steps; (try simp only [Nat.reduceAdd])
        wp_call_dealloc buf_s, cap_s
        (try simp only [Nat.reduceAdd])
        iMod (vecHdr24_to_uninit_off ptr $off (BitVec.ofNat 64 cap_s) buf_s len_s) with [hcap hbuf hlen] as hu_s
        wp_steps; wp_jump; (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk_slot; iFrame!
    iIntros [$huOut hheap]))

set_option hygiene false in
local macro "wp_tail_drop_dec" decPtr:term "," decVal:term "," hdec:ident : tactic =>
  `(tactic| (
    iRename $hdec to hdec_cur
    iDestruct (drop_poly_decoder_fnSpecAt m $decPtr $decVal physAvail slotsAvail deallocSN hpl hctx hdealloc)
      with [#hctx] as #hdecSpec
    wp_tail_call (dropGlueCallSpec m.Heap $decPtr 0x190 (PolyDecoderOwn m.Block $decPtr .full $decVal)
      physAvail slotsAvail (32 + deallocSN))
    · dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSig.c, cliSpqrDropStatesHints]; omega
    dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSpec.a64, CallSpec.listGetD,
      AtomSep.ABI.V2.AbiVal.as64, cliSpqrDropStatesIR]
    iSplitL [hdec_cur hheap]
    · iFrame!
    iSplitL []
    · iFrame!
    iIntros %_rv [huDec hheap]; iModIntro))

set_option hygiene false in
local macro "wp_tail_drop_enc" encVal:term "," henc:ident : tactic =>
  `(tactic| (
    iRename $henc to henc_cur
    iDestruct (drop_poly_encoder_fnSpecAt m (ptr + 8#64) $encVal physAvail slotsAvail deallocSN hpl hctx hdealloc)
      with [#hctx] as #hencSpec
    wp_tail_call (dropGlueCallSpec m.Heap (ptr + 8#64) 0x190 (PolyEncoderOwn m.Block (ptr + 8#64) .full $encVal)
      physAvail slotsAvail (32 + deallocSN))
    · dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSig.c, cliSpqrDropStatesHints]; omega
    dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSpec.a64, CallSpec.listGetD,
      AtomSep.ABI.V2.AbiVal.as64, cliSpqrDropStatesIR]
    iSplitL [henc_cur hheap]
    · iFrame!
    iSplitL []
    · iFrame!
    iIntros %_rv [huEnc hheap]; iModIntro))

set_option hygiene false in
local macro "wp_states_last_enc_slot" hv:ident "," vVal:term "," off:num "," huOut:ipat : tactic =>
  `(tactic| (
    iRename $hv to hv_cur
    iMod (byteVecOwn_to_dropSlotReady m (ptr + BitVec.ofNat 64 $off) $vVal) with [hv_cur] as hslot_cur
    iApply (ipm_cut_step ((ptsToUninit (ptr + BitVec.ofNat 64 $off) 24 ∗ m.Heap physAvail slotsAvail) -∗
      VDec.V2.wpBlock onExit
        (VDec.V2.CallCfg.ofFn pl cliSpqrDropStatesMachCFG cliSpqrDropStatesHints (32 + deallocSN))
        cliSpqrDropStatesIR ab (StatesRetPost m ptr physAvail slotsAvail) 59 [.i64 ptr]
        (StatesTailPost m ptr physAvail slotsAvail)) _)
    iSplitL [hslot_cur hheap]
    · iIntros hk_slot
      iDestruct (dropSlotReady_open m.Block 1 (ptr + BitVec.ofNat 64 $off)) with [hslot_cur] as
        ⟨%cap_s, %buf_s, %len_s, [%hp_s [hcap [hbuf [hlen htail]]]]⟩
      rcases hp_s with ⟨_h24, hcap63, _hr63, hne_s⟩
      dsimp only [ptsToU64]
      wp_steps; wp_branch hcbz
      · rcases (cap_ofNat64_eq_zero_iff hcap63).mp hcbz with rfl
        (try simp only [Nat.reduceAdd])
        iMod (vecHdr24_to_uninit_off ptr $off 0#64 buf_s len_s) with [hcap hbuf hlen] as hu_s
        iClear htail; (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk_slot; iFrame!
      · have hc_ne : cap_s ≠ 0 := by rintro rfl; simp at hcbz
        simp only [hc_ne, ↓reduceIte, Nat.mul_one]
        iDestruct htail as [hbu hblk]
        wp_steps; (try simp only [Nat.reduceAdd])
        wp_jump; wp_steps
        wp_call_dealloc buf_s, cap_s
        (try simp only [Nat.reduceAdd])
        iMod (vecHdr24_to_uninit_off ptr $off (BitVec.ofNat 64 cap_s) buf_s len_s) with [hcap hbuf hlen] as hu_s
        wp_steps; wp_jump; (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk_slot; iFrame!
    iIntros [$huOut hheap]))

/-! ## 2. Per-Arm Continuation Helpers (`B2`, `B24`, `B10`, `B32`, `B37`, `B44`, `B48`) -/

private abbrev StatesRetPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (pa sa : Nat) : List VDec.IR.Val → SepProp :=
  fun _ => (ptsToUninit ptr 0x3a0 ∗ m.Heap pa sa) ∗ emp

private abbrev StatesTailPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (pa sa : Nat) : List VDec.IR.Val → SepProp :=
  fun _ => ptsToUninit ptr 0x3a0 ∗ m.Heap pa sa

private theorem finish_b2_enc4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (physAvail slotsAvail deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (enc : PolyEncoder) (v0 v1 v2 v3 : List (BitVec 8)) (epoch : BitVec 64) :
    (ctx ∗ ptsToUninit ptr 8 ∗ PolyEncoderOwn m.Block (ptr + 8#64) .full enc ∗
      SpqrByteVecOwn m.Block (ptr + 0x198#64) .full v0 ∗
      SpqrByteVecOwn m.Block (ptr + 0x1b0#64) .full v1 ∗
      SpqrByteVecOwn m.Block (ptr + 0x1c8#64) .full v2 ∗
      SpqrByteVecOwn m.Block (ptr + 0x1e0#64) .full v3 ∗
      ptsToU64 (ptr + 0x1f8#64) .full epoch ∗
      ptsToUninit (ptr + 0x200#64) 416 ∗ m.Heap physAvail slotsAvail) ⊢
    VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropStatesMachCFG cliSpqrDropStatesHints (32 + deallocSN))
      cliSpqrDropStatesIR ab (StatesRetPost m ptr physAvail slotsAvail) 2 [.i64 ptr]
      (StatesTailPost m ptr physAvail slotsAvail) := by
  iStart as [#hctx [huTag [henc [hv0 [hv1 [hv2 [hv3 [hep [huTail hheap]]]]]]]]]
  iMod (ptsToU64_to_uninit (ptr + 0x1f8#64) epoch) with [hep] as huEp
  wp_states_slot hv0, v0, 0x198, 4, hu0
  wp_states_slot hv1, v1, 0x1b0, 6, hu1
  wp_states_slot hv2, v2, 0x1c8, 8, hu2
  wp_states_last_enc_slot hv3, v3, 0x1e0, hu3
  wp_steps
  wp_tail_drop_enc enc, henc
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 8) (n := 0x190)) with [huTag huEnc] as ha1
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x198) (n := 24)) with [ha1 hu0] as ha2
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x1b0) (n := 24)) with [ha2 hu1] as ha3
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x1c8) (n := 24)) with [ha3 hu2] as ha4
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x1e0) (n := 24)) with [ha4 hu3] as ha5
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x1f8) (n := 8)) with [ha5 huEp] as ha6
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x200) (n := 416)) with [ha6 huTail] as hall
  simp only [Nat.reduceAdd]; iFrame!

private theorem finish_b24_hdr_sent {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (physAvail slotsAvail deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (enc : PolyEncoder) (dec : PolyDecoder)
    (v0 v1 v2 : List (BitVec 8)) (epoch : BitVec 64) :
    (ctx ∗ ptsToUninit ptr 8 ∗ PolyEncoderOwn m.Block (ptr + 8#64) .full enc ∗
      SpqrByteVecOwn m.Block (ptr + 0x198#64) .full v0 ∗
      SpqrByteVecOwn m.Block (ptr + 0x1b0#64) .full v1 ∗
      SpqrByteVecOwn m.Block (ptr + 0x1c8#64) .full v2 ∗
      ptsToU64 (ptr + 0x1e0#64) .full epoch ∗
      PolyDecoderOwn m.Block (ptr + 0x1e8#64) .full dec ∗
      ptsToUninit (ptr + 0x378#64) 40 ∗ m.Heap physAvail slotsAvail) ⊢
    VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropStatesMachCFG cliSpqrDropStatesHints (32 + deallocSN))
      cliSpqrDropStatesIR ab (StatesRetPost m ptr physAvail slotsAvail) 24 [.i64 ptr]
      (StatesTailPost m ptr physAvail slotsAvail) := by
  iStart as [#hctx [huTag [henc [hv0 [hv1 [hv2 [hep [hdec [huTail hheap]]]]]]]]]
  iMod (ptsToU64_to_uninit (ptr + 0x1e0#64) epoch) with [hep] as huEp
  wp_states_slot hv0, v0, 0x198, 26, hu0
  wp_states_slot hv1, v1, 0x1b0, 28, hu1
  wp_states_slot hv2, v2, 0x1c8, 30, hu2
  wp_steps
  iDestruct (drop_poly_encoder_fnSpecAt m (ptr + 8#64) enc physAvail slotsAvail deallocSN hpl hctx hdealloc)
    with [#hctx] as #hencSpec
  wp_call (dropGlueCallSpec m.Heap (ptr + 8#64) 0x190 (PolyEncoderOwn m.Block (ptr + 8#64) .full enc)
    physAvail slotsAvail (32 + deallocSN))
  dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [henc hheap]
  · iFrame!
  · iIntros [huEnc hheap]; iClear hencSpec
    wp_steps
    wp_tail_drop_dec (ptr + 0x1e8#64), dec, hdec
    iDestruct (ptsToUninit_merge (addr := ptr) (m := 8) (n := 0x190)) with [huTag huEnc] as ha1
    iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x198) (n := 24)) with [ha1 hu0] as ha2
    iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x1b0) (n := 24)) with [ha2 hu1] as ha3
    iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x1c8) (n := 24)) with [ha3 hu2] as ha4
    iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x1e0) (n := 8)) with [ha4 huEp] as ha5
    iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x1e8) (n := 0x190)) with [ha5 huDec] as ha6
    iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x378) (n := 40)) with [ha6 huTail] as hall
    simp only [Nat.reduceAdd]; iFrame!

private theorem finish_b10_ek_sent_ct1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (physAvail slotsAvail deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (dec : PolyDecoder) (v0 v1 v2 v3 : List (BitVec 8)) (epoch : BitVec 64) :
    (ctx ∗ ptsToUninit ptr 8 ∗
      SpqrByteVecOwn m.Block (ptr + 8#64) .full v0 ∗
      SpqrByteVecOwn m.Block (ptr + 0x20#64) .full v1 ∗
      SpqrByteVecOwn m.Block (ptr + 0x38#64) .full v2 ∗
      SpqrByteVecOwn m.Block (ptr + 0x50#64) .full v3 ∗
      ptsToU64 (ptr + 0x68#64) .full epoch ∗
      PolyDecoderOwn m.Block (ptr + 0x70#64) .full dec ∗
      ptsToUninit (ptr + 0x200#64) 416 ∗ m.Heap physAvail slotsAvail) ⊢
    VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropStatesMachCFG cliSpqrDropStatesHints (32 + deallocSN))
      cliSpqrDropStatesIR ab (StatesRetPost m ptr physAvail slotsAvail) 10 [.i64 ptr]
      (StatesTailPost m ptr physAvail slotsAvail) := by
  iStart as [#hctx [huTag [hv0 [hv1 [hv2 [hv3 [hep [hdec [huTail hheap]]]]]]]]]
  iMod (ptsToU64_to_uninit (ptr + 0x68#64) epoch) with [hep] as huEp
  wp_states_slot hv0, v0, 0x8, 12, hu0
  wp_states_slot hv1, v1, 0x20, 14, hu1
  wp_states_slot hv2, v2, 0x38, 16, hu2
  wp_states_slot hv3, v3, 0x50, 18, hu3
  wp_steps
  wp_tail_drop_dec (ptr + 0x70#64), dec, hdec
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 8) (n := 24)) with [huTag hu0] as ha1
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x20) (n := 24)) with [ha1 hu1] as ha2
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x38) (n := 24)) with [ha2 hu2] as ha3
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x50) (n := 24)) with [ha3 hu3] as ha4
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x68) (n := 8)) with [ha4 huEp] as ha5
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x70) (n := 0x190)) with [ha5 huDec] as ha6
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x200) (n := 416)) with [ha6 huTail] as hall
  simp only [Nat.reduceAdd]; iFrame!

private theorem finish_b32_no_hdr_recv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (physAvail slotsAvail deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (dec : PolyDecoder) (v0 v1 : List (BitVec 8)) (epoch : BitVec 64) :
    (ctx ∗ ptsToUninit ptr 8 ∗
      SpqrByteVecOwn m.Block (ptr + 8#64) .full v0 ∗
      SpqrByteVecOwn m.Block (ptr + 0x20#64) .full v1 ∗
      ptsToU64 (ptr + 0x38#64) .full epoch ∗
      PolyDecoderOwn m.Block (ptr + 0x40#64) .full dec ∗
      ptsToUninit (ptr + 0x1d0#64) 464 ∗ m.Heap physAvail slotsAvail) ⊢
    VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropStatesMachCFG cliSpqrDropStatesHints (32 + deallocSN))
      cliSpqrDropStatesIR ab (StatesRetPost m ptr physAvail slotsAvail) 32 [.i64 ptr]
      (StatesTailPost m ptr physAvail slotsAvail) := by
  iStart as [#hctx [huTag [hv0 [hv1 [hep [hdec [huTail hheap]]]]]]]
  iMod (ptsToU64_to_uninit (ptr + 0x38#64) epoch) with [hep] as huEp
  wp_states_slot hv0, v0, 0x8, 34, hu0
  wp_states_slot hv1, v1, 0x20, 36, hu1
  wp_steps
  wp_tail_drop_dec (ptr + 0x40#64), dec, hdec
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 8) (n := 24)) with [huTag hu0] as ha1
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x20) (n := 24)) with [ha1 hu1] as ha2
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x38) (n := 8)) with [ha2 huEp] as ha3
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x40) (n := 0x190)) with [ha3 huDec] as ha4
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x1d0) (n := 464)) with [ha4 huTail] as hall
  simp only [Nat.reduceAdd]; iFrame!

private theorem finish_b37_hdr_recv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (physAvail slotsAvail deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (dec : PolyDecoder) (v0 v1 v2 : List (BitVec 8)) (epoch : BitVec 64) :
    (ctx ∗ ptsToUninit ptr 8 ∗
      SpqrByteVecOwn m.Block (ptr + 8#64) .full v0 ∗
      SpqrByteVecOwn m.Block (ptr + 0x20#64) .full v1 ∗
      SpqrByteVecOwn m.Block (ptr + 0x38#64) .full v2 ∗
      ptsToU64 (ptr + 0x50#64) .full epoch ∗
      PolyDecoderOwn m.Block (ptr + 0x58#64) .full dec ∗
      ptsToUninit (ptr + 0x1e8#64) 440 ∗ m.Heap physAvail slotsAvail) ⊢
    VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropStatesMachCFG cliSpqrDropStatesHints (32 + deallocSN))
      cliSpqrDropStatesIR ab (StatesRetPost m ptr physAvail slotsAvail) 37 [.i64 ptr]
      (StatesTailPost m ptr physAvail slotsAvail) := by
  iStart as [#hctx [huTag [hv0 [hv1 [hv2 [hep [hdec [huTail hheap]]]]]]]]
  iMod (ptsToU64_to_uninit (ptr + 0x50#64) epoch) with [hep] as huEp
  wp_states_slot hv0, v0, 0x8, 39, hu0
  wp_states_slot hv1, v1, 0x20, 41, hu1
  wp_states_slot hv2, v2, 0x38, 43, hu2
  wp_steps
  wp_tail_drop_dec (ptr + 0x58#64), dec, hdec
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 8) (n := 24)) with [huTag hu0] as ha1
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x20) (n := 24)) with [ha1 hu1] as ha2
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x38) (n := 24)) with [ha2 hu2] as ha3
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x50) (n := 8)) with [ha3 huEp] as ha4
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x58) (n := 0x190)) with [ha4 huDec] as ha5
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x1e8) (n := 440)) with [ha5 huTail] as hall
  simp only [Nat.reduceAdd]; iFrame!

private theorem finish_b44_ct2_sampled {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (physAvail slotsAvail deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (enc : PolyEncoder) (v0 v1 : List (BitVec 8)) (epoch : BitVec 64) :
    (ctx ∗ ptsToUninit ptr 8 ∗ PolyEncoderOwn m.Block (ptr + 8#64) .full enc ∗
      SpqrByteVecOwn m.Block (ptr + 0x198#64) .full v0 ∗
      SpqrByteVecOwn m.Block (ptr + 0x1b0#64) .full v1 ∗
      ptsToU64 (ptr + 0x1c8#64) .full epoch ∗
      ptsToUninit (ptr + 0x1d0#64) 464 ∗ m.Heap physAvail slotsAvail) ⊢
    VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropStatesMachCFG cliSpqrDropStatesHints (32 + deallocSN))
      cliSpqrDropStatesIR ab (StatesRetPost m ptr physAvail slotsAvail) 44 [.i64 ptr]
      (StatesTailPost m ptr physAvail slotsAvail) := by
  iStart as [#hctx [huTag [henc [hv0 [hv1 [hep [huTail hheap]]]]]]]
  iMod (ptsToU64_to_uninit (ptr + 0x1c8#64) epoch) with [hep] as huEp
  wp_states_slot hv0, v0, 0x198, 46, hu0
  wp_states_last_enc_slot hv1, v1, 0x1b0, hu1
  wp_steps
  wp_tail_drop_enc enc, henc
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 8) (n := 0x190)) with [huTag huEnc] as ha1
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x198) (n := 24)) with [ha1 hu0] as ha2
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x1b0) (n := 24)) with [ha2 hu1] as ha3
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x1c8) (n := 8)) with [ha3 huEp] as ha4
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x1d0) (n := 464)) with [ha4 huTail] as hall
  simp only [Nat.reduceAdd]; iFrame!

private theorem finish_b48_ek_recv_ct1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (physAvail slotsAvail deallocSN : Nat)
    (ab : VDec.IR.AllocaId → BitVec 64)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (enc : PolyEncoder) (v0 v1 v2 v3 v4 : List (BitVec 8)) (epoch : BitVec 64) :
    (ctx ∗ ptsToUninit ptr 8 ∗ PolyEncoderOwn m.Block (ptr + 8#64) .full enc ∗
      SpqrByteVecOwn m.Block (ptr + 0x198#64) .full v0 ∗
      SpqrByteVecOwn m.Block (ptr + 0x1b0#64) .full v1 ∗
      SpqrByteVecOwn m.Block (ptr + 0x1c8#64) .full v2 ∗
      SpqrByteVecOwn m.Block (ptr + 0x1e0#64) .full v3 ∗
      SpqrByteVecOwn m.Block (ptr + 0x1f8#64) .full v4 ∗
      ptsToU64 (ptr + 0x210#64) .full epoch ∗
      ptsToUninit (ptr + 0x218#64) 392 ∗ m.Heap physAvail slotsAvail) ⊢
    VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropStatesMachCFG cliSpqrDropStatesHints (32 + deallocSN))
      cliSpqrDropStatesIR ab (StatesRetPost m ptr physAvail slotsAvail) 48 [.i64 ptr]
      (StatesTailPost m ptr physAvail slotsAvail) := by
  iStart as [#hctx [huTag [henc [hv0 [hv1 [hv2 [hv3 [hv4 [hep [huTail hheap]]]]]]]]]]
  iMod (ptsToU64_to_uninit (ptr + 0x210#64) epoch) with [hep] as huEp
  wp_states_slot hv0, v0, 0x198, 50, hu0
  wp_states_slot hv1, v1, 0x1b0, 52, hu1
  wp_states_slot hv2, v2, 0x1c8, 54, hu2
  wp_states_slot hv3, v3, 0x1e0, 56, hu3
  wp_states_last_enc_slot hv4, v4, 0x1f8, hu4
  wp_steps
  wp_tail_drop_enc enc, henc
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 8) (n := 0x190)) with [huTag huEnc] as ha1
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x198) (n := 24)) with [ha1 hu0] as ha2
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x1b0) (n := 24)) with [ha2 hu1] as ha3
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x1c8) (n := 24)) with [ha3 hu2] as ha4
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x1e0) (n := 24)) with [ha4 hu3] as ha5
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x1f8) (n := 24)) with [ha5 hu4] as ha6
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x210) (n := 8)) with [ha6 huEp] as ha7
  iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x218) (n := 392)) with [ha7 huTail] as hall
  simp only [Nat.reduceAdd]; iFrame!

/-! ## 3. `drop_in_place<spqr::v1::chunked::states::States>` (`dropStatesAtom`, `181i`) -/

private theorem wpSwitchG_of_find {onJump : VDec.IR.BlockId → List VDec.IR.Val → SepProp}
    {env : List VDec.IR.Val} {v : BitVec 64} {tgt : VDec.IR.BlockId} {args : List Nat}
    (cases : List (BitVec 64 × VDec.IR.BlockId × List Nat))
    (hfind : cases.find? (fun c => c.1 == v) = some (v, tgt, args)) :
    onJump tgt (VDec.IR.envGetList env args) ⊢ VDec.V2.wpSwitchG onJump env v cases := by
  induction cases with
  | nil => simp at hfind
  | cons hd tl ih =>
    rcases hd with ⟨k, t, a⟩
    dsimp only [VDec.V2.wpSwitchG, List.find?] at hfind ⊢
    by_cases hvk : v = k
    · subst hvk
      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨_, rfl, rfl⟩
      iStart as h
      iSplit
      · iIntros %_h; iExact h
      · iIntros %hne; exfalso; exact hne rfl
    · have hne : (k == v) = false := beq_eq_false_iff_ne.mpr (Ne.symm hvk)
      rw [hne] at hfind
      iStart as h
      iSplit
      · iIntros %heq; exfalso; exact hvk heq
      · iIntros %_h; iApply (ih hfind); iExact h

private theorem dispatch_b0_b1_jt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (ab : VDec.IR.AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (deallocSN : Nat) (ptr tag : BitVec 64) (idx : Nat) (b : BitVec 8) (tgtBid : VDec.IR.BlockId)
    (hidx_eq : (if Arm64.ConditionHolds Arm64.CondCode.HI (AtomSep.subPState tag 1#64) = true
        then tag - 2#64 else BitVec.zeroExtend 64 7#32) = BitVec.ofNat 64 idx)
    (hhi_false : Arm64.ConditionHolds Arm64.CondCode.HI (AtomSep.subPState (BitVec.ofNat 64 idx) 9#64) = false)
    (hk : idx < dropStatesJtAtom.bytes.length) (hb : dropStatesJtAtom.bytes[idx] = b)
    (hfind : [(0x31#64, 20, [4]), (0x0#64, 2, [4]), (0x3d#64, 24, [4]), (0x13#64, 10, [4]),
              (0x5a#64, 32, [4]), (0x68#64, 37, [4]), (0x52#64, 31, [4]), (0x84#64, 48, [4]),
              (0x2b#64, 19, [4])].find? (fun c => c.1 == BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b))
             = some (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b), tgtBid, [4])) :
    (ctx ∗ ptsToU64 ptr .full tag ∗
      (ptsToU64 ptr .full tag -∗
        VDec.V2.wpBlock onExit
          (VDec.V2.CallCfg.ofFn pl cliSpqrDropStatesMachCFG cliSpqrDropStatesHints (32 + deallocSN))
          cliSpqrDropStatesIR ab retPost tgtBid [.i64 ptr] tailPost)) ⊢
    VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropStatesMachCFG cliSpqrDropStatesHints (32 + deallocSN))
      cliSpqrDropStatesIR ab retPost 0 [.i64 ptr] tailPost := by
  iStart as [#hctx [htag hk_tgt]]
  dsimp only [ptsToU64]
  wp_steps
  rw [hidx_eq]
  wp_branch hhi
  · exfalso; rw [hhi_false] at hhi; cases hhi
  · iDestruct (jt_byte_at hctx idx b hk hb) with [#hctx] as #hjt
    wp_steps
    rw [show cliSpqrDropStatesMachCFG.symSigs[4]? =
      some (.atom Generated.Cli.libsignal_cli_ratchet_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states6StatesECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, 0, 0)
      from rfl]
    dsimp only
    rw [BitVec.add_zero]
    wp_steps
    refine VDec.V2.wpTermG_switch_step (A := VDec.V2.arm64V2Arch) ?_
    dsimp only [GeneratedLean.VDec.CliSpqrDropStatesDecomp.cliSpqrDropStates_ir_1, VDec.IR.envGet,
      List.getD, List.getElem?_cons_zero, Option.getD, VDec.IR.Val.as64]
    refine AtomSep.IPM.EnvsEntails.conseq_goal (wpSwitchG_of_find _ hfind) ?_
    dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.map, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD]
    iClear hjt
    iApply hk_tgt; iExact htag

set_option hygiene false in
local macro "wp_dispatch_jt" tagVal:term "," idx:num "," byteVal:term "," tgtBid:num : tactic =>
  `(tactic| (
    iApply (dispatch_b0_b1_jt hctx allocaBase _ _ deallocSN ptr $tagVal $idx $byteVal $tgtBid
      (by decide) (by decide) (by decide) (by decide) (by decide))
    iFrame!
    iIntros htag))

/-- Fixed-budget `AbiCallOk` contract for `drop_glue<spqr::v1::chunked::states::States>` (`0x3a0` B). -/
theorem drop_states_fixed_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F)) (physAvail slotsAvail deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropStatesAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x3a0
        (StatesOwn m.Block ptr .full st) physAvail slotsAvail (64 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropStatesAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  refine VDec.V2.liftFn_abiCallOk_decompiled_withMaxCalleeStack
    dropStatesAtom cliSpqrDropStatesMachCFG cliSpqrDropStatesHints cliSpqrDropStatesIR
    (dropGlueCallSpec m.Heap ptr 0x3a0 (StatesOwn m.Block ptr .full st) physAvail slotsAvail (64 + deallocSN))
    (32 + deallocSN) hcode (atomVeneers_of_placement dropStatesAtom hpl)
    cliSpqrDropStates_decompiled ?_
    (hstack := by dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSig.c, cliSpqrDropStatesHints]; omega)
    (hchkShape := by dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSig.c]; decide)
  v2_start as [#hctx hpre]
  dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64]
  iDestruct hpre as [%hx0 [hown hheap]]
  subst a0
  let ab := allocaBase
  cases st with
  | keysUnsampled s =>
    dsimp only [StatesOwn, UnchunkedKeysUnsampledOwn, AuthenticatorOwn]
    iDestruct hown as ⟨%tail, [%hp [htag [[%_huc [[%_h48 [hrk hmk]] hep]] htail]]]⟩
    rcases hp with ⟨_, htlen⟩
    wp_dispatch_jt 2#64, 0, 0x31#8, 20
    rw [show ptr + 8#64 + 24#64 = ptr + 0x20#64 by bv_omega,
        show ptr + 8#64 + 48#64 = ptr + 0x38#64 by bv_omega]
    iMod (ptsToU64_to_uninit ptr 2#64) with [htag] as huTag
    iMod (ptsToU64_to_uninit (ptr + 0x38#64) s.uc.epoch) with [hep] as huEp
    have htf := ptsTo_uninit_of_full (ptr + 0x40#64) tail; rw [htlen] at htf
    iMod (htf) with [htail] as huTail
    wp_states_slot hrk, s.uc.auth.rootKey, 0x8, 22, hu0
    iMod (byteVecOwn_to_dropSlotReady m (ptr + 0x20#64) s.uc.auth.macKey) with [hmk] as hsMk
    iDestruct (dropSlotReady_open m.Block 1 (ptr + 0x20#64)) with [hsMk] as
      ⟨%cap_mk, %buf_mk, %len_mk, [%hp_mk [hcap [hbuf [hlen htail_mk]]]]⟩
    rcases hp_mk with ⟨_h24, hcap63, _hr63, hne_mk⟩
    dsimp only [ptsToU64]
    wp_steps; wp_branch hcbz
    · rcases (cap_ofNat64_eq_zero_iff hcap63).mp hcbz with rfl
      (try simp only [Nat.reduceAdd])
      iMod (vecHdr24_to_uninit_off ptr 0x20 0#64 buf_mk len_mk) with [hcap hbuf hlen] as hu1
      iClear htail_mk
      iDestruct (ptsToUninit_merge (addr := ptr) (m := 8) (n := 24)) with [huTag hu0] as ha1
      iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x20) (n := 24)) with [ha1 hu1] as ha2
      iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x38) (n := 8)) with [ha2 huEp] as ha3
      iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x40) (n := 864)) with [ha3 huTail] as hall
      wp_steps; wp_ret
    · have hc_ne : cap_mk ≠ 0 := by rintro rfl; simp at hcbz
      simp only [hc_ne, ↓reduceIte, Nat.mul_one]
      iDestruct htail_mk as [hbu hblk]
      wp_steps; (try simp only [Nat.reduceAdd])
      iMod (vecHdr24_to_uninit_off ptr 0x20 (BitVec.ofNat 64 cap_mk) buf_mk len_mk) with [hcap hbuf hlen] as hu1
      iDestruct (ptsToUninit_merge (addr := ptr) (m := 8) (n := 24)) with [huTag hu0] as ha1
      iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x20) (n := 24)) with [ha1 hu1] as ha2
      iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x38) (n := 8)) with [ha2 huEp] as ha3
      iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x40) (n := 864)) with [ha3 huTail] as hall
      iDestruct (dealloc_no_refund_fnSpecAt m buf_mk cap_mk physAvail slotsAvail deallocSN hdealloc) with [#hctx] as #hfree
      wp_tail_call (freeBlockNoRefundCallSpec m.Heap m.Block buf_mk cap_mk physAvail slotsAvail deallocSN)
      · dsimp only [freeBlockNoRefundCallSpec, CallSpec.fn3_void, CallSig.c, cliSpqrDropStatesHints]; omega
      · dsimp only [freeBlockNoRefundCallSpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD,
          AtomSep.ABI.V2.AbiVal.as64, cliSpqrDropStatesIR]
        iSplitL [hbu hblk hheap]
        · iFrame!
        · iSplitL []
          · iFrame!
          · iIntros %_rv hheap; iModIntro; iFrame!
  | keysSampled s =>
    dsimp only [StatesOwn, UnchunkedHeaderSentOwn, AuthenticatorOwn]
    iDestruct hown as ⟨%tail, [%hp [htag [henc [[%_huc [[%_ha [hrk hmk]] [hek [hdk hep]]]] htail]]]]⟩
    rcases hp with ⟨_, htlen⟩
    wp_dispatch_jt 3#64, 1, 0x00#8, 2
    iMod (ptsToU64_to_uninit ptr 3#64) with [htag] as huTag
    have htf := ptsTo_uninit_of_full (ptr + 0x200#64) tail; rw [htlen] at htf
    iMod (htf) with [htail] as huTail
    rw [show ptr + 408#64 + 24#64 = ptr + 0x1b0#64 by bv_omega,
        show ptr + 408#64 + 48#64 = ptr + 0x1c8#64 by bv_omega,
        show ptr + 408#64 + 72#64 = ptr + 0x1e0#64 by bv_omega,
        show ptr + 408#64 + 96#64 = ptr + 0x1f8#64 by bv_omega]
    iApply (finish_b2_enc4 m ptr physAvail slotsAvail deallocSN ab hpl hctx hdealloc
      s.sending_hdr s.uc.auth.rootKey s.uc.auth.macKey s.uc.ek s.uc.dk s.uc.epoch)
    iFrame!
  | headerSent s =>
    dsimp only [StatesOwn, ChunkedHeaderSentOwn, UnchunkedEkSentOwn, AuthenticatorOwn]
    iDestruct hown as ⟨%tail, [%hp [htag [[%_hch [henc [[%_huc [[%_ha [hrk hmk]] [hdk hep]]] hdec]]] htail]]]⟩
    rcases hp with ⟨_, htlen⟩
    wp_dispatch_jt 4#64, 2, 0x3d#8, 24
    iMod (ptsToU64_to_uninit ptr 4#64) with [htag] as huTag
    have htf := ptsTo_uninit_of_full (ptr + 0x378#64) tail; rw [htlen] at htf
    iMod (htf) with [htail] as huTail
    rw [show ptr + 8#64 + 400#64 = ptr + 0x198#64 by bv_omega,
        show ptr + 0x198#64 + 24#64 = ptr + 0x1b0#64 by bv_omega,
        show ptr + 0x198#64 + 48#64 = ptr + 0x1c8#64 by bv_omega,
        show ptr + 0x198#64 + 72#64 = ptr + 0x1e0#64 by bv_omega,
        show ptr + 8#64 + 480#64 = ptr + 0x1e8#64 by bv_omega]
    iApply (finish_b24_hdr_sent m ptr physAvail slotsAvail deallocSN ab hpl hctx hdealloc
      s.sending_ek s.receiving_ct1 s.uc.auth.rootKey s.uc.auth.macKey s.uc.dk s.uc.epoch)
    iFrame!
  | ct1Received s =>
    dsimp only [StatesOwn, ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn, AuthenticatorOwn]
    iDestruct hown as ⟨%tail, [%hp [htag [[%_hch [henc [%_huc [[%_ha [hrk hmk]] [hdk [hct1 hep]]]]]] htail]]]⟩
    rcases hp with ⟨_, htlen⟩
    wp_dispatch_jt 5#64, 3, 0x00#8, 2
    iMod (ptsToU64_to_uninit ptr 5#64) with [htag] as huTag
    have htf := ptsTo_uninit_of_full (ptr + 0x200#64) tail; rw [htlen] at htf
    iMod (htf) with [htail] as huTail
    rw [show ptr + 8#64 + 400#64 = ptr + 0x198#64 by bv_omega,
        show ptr + 0x198#64 + 24#64 = ptr + 0x1b0#64 by bv_omega,
        show ptr + 0x198#64 + 48#64 = ptr + 0x1c8#64 by bv_omega,
        show ptr + 0x198#64 + 72#64 = ptr + 0x1e0#64 by bv_omega,
        show ptr + 0x198#64 + 96#64 = ptr + 0x1f8#64 by bv_omega]
    iApply (finish_b2_enc4 m ptr physAvail slotsAvail deallocSN ab hpl hctx hdealloc
      s.sending_ek s.uc.auth.rootKey s.uc.auth.macKey s.uc.dk s.uc.ct1 s.uc.epoch)
    iFrame!
  | ekSentCt1Received s =>
    dsimp only [StatesOwn, ChunkedEkSentCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn, AuthenticatorOwn]
    iDestruct hown as ⟨%tail, [%hp [htag [[%_hch [[%_huc [[%_ha [hrk hmk]] [hdk [hct1 hep]]]] hdec]] htail]]]⟩
    rcases hp with ⟨_, htlen⟩
    wp_dispatch_jt 6#64, 4, 0x13#8, 10
    iMod (ptsToU64_to_uninit ptr 6#64) with [htag] as huTag
    have htf := ptsTo_uninit_of_full (ptr + 0x200#64) tail; rw [htlen] at htf
    iMod (htf) with [htail] as huTail
    rw [show ptr + 8#64 + 24#64 = ptr + 0x20#64 by bv_omega,
        show ptr + 8#64 + 48#64 = ptr + 0x38#64 by bv_omega,
        show ptr + 8#64 + 72#64 = ptr + 0x50#64 by bv_omega,
        show ptr + 8#64 + 96#64 = ptr + 0x68#64 by bv_omega,
        show ptr + 8#64 + 104#64 = ptr + 0x70#64 by bv_omega]
    iApply (finish_b10_ek_sent_ct1 m ptr physAvail slotsAvail deallocSN ab hpl hctx hdealloc
      s.receiving_ct2 s.uc.auth.rootKey s.uc.auth.macKey s.uc.dk s.uc.ct1 s.uc.epoch)
    iFrame!
  | noHeaderReceived s =>
    dsimp only [StatesOwn, UnchunkedNoHeaderReceivedOwn, AuthenticatorOwn]
    iDestruct hown as ⟨%tail, [%hp [htag [[%_huc [[%_ha [hrk hmk]] hep]] [hdec htail]]]]⟩
    rcases hp with ⟨_, htlen⟩
    wp_dispatch_jt 7#64, 5, 0x5a#8, 32
    iMod (ptsToU64_to_uninit ptr 7#64) with [htag] as huTag
    have htf := ptsTo_uninit_of_full (ptr + 0x1d0#64) tail; rw [htlen] at htf
    iMod (htf) with [htail] as huTail
    rw [show ptr + 8#64 + 24#64 = ptr + 0x20#64 by bv_omega,
        show ptr + 8#64 + 48#64 = ptr + 0x38#64 by bv_omega]
    iApply (finish_b32_no_hdr_recv m ptr physAvail slotsAvail deallocSN ab hpl hctx hdealloc
      s.receiving_hdr s.uc.auth.rootKey s.uc.auth.macKey s.uc.epoch)
    iFrame!
  | headerReceived s =>
    dsimp only [StatesOwn, UnchunkedHeaderReceivedOwn, AuthenticatorOwn]
    iDestruct hown as ⟨%tail, [%hp [htag [[%_huc [[%_ha [hrk hmk]] [hhdr hep]]] [hdec htail]]]]⟩
    rcases hp with ⟨_, htlen⟩
    wp_dispatch_jt 8#64, 6, 0x68#8, 37
    iMod (ptsToU64_to_uninit ptr 8#64) with [htag] as huTag
    have htf := ptsTo_uninit_of_full (ptr + 0x1e8#64) tail; rw [htlen] at htf
    iMod (htf) with [htail] as huTail
    rw [show ptr + 8#64 + 24#64 = ptr + 0x20#64 by bv_omega,
        show ptr + 8#64 + 48#64 = ptr + 0x38#64 by bv_omega,
        show ptr + 8#64 + 72#64 = ptr + 0x50#64 by bv_omega]
    iApply (finish_b37_hdr_recv m ptr physAvail slotsAvail deallocSN ab hpl hctx hdealloc
      s.receiving_ek s.uc.auth.rootKey s.uc.auth.macKey s.uc.hdr s.uc.epoch)
    iFrame!
  | ct1Sampled s =>
    dsimp only [StatesOwn]
    iDestruct hown as [%_hbnd [henc [huc hdec]]]
    iApply (ipm_cut_step ((PolyEncoderTag64Own m.Block ptr .full s.sending_ct1) -∗
      VDec.V2.wpBlock onExit
        (VDec.V2.CallCfg.ofFn pl cliSpqrDropStatesMachCFG cliSpqrDropStatesHints (32 + deallocSN))
        cliSpqrDropStatesIR ab (StatesRetPost m ptr physAvail slotsAvail) 31 [.i64 ptr]
        (StatesTailPost m ptr physAvail slotsAvail)) _)
    iSplitL [henc]
    · iIntros hk31
      iDestruct (polyEncoderTag64_peek m.Block ptr s.sending_ct1) with [henc] as ⟨%tag, [%htag [htagP hrepack]]⟩
      rcases htag with rfl | rfl
      · iApply (dispatch_b0_b1_jt hctx allocaBase _ _ deallocSN ptr 0#64 7 0x52#8 31
          (by decide) (by decide) (by decide) (by decide) (by decide))
        iFrame!
        iIntros htagP'
        (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk31; iApply hrepack; iExact htagP'
      · iApply (dispatch_b0_b1_jt hctx allocaBase _ _ deallocSN ptr 1#64 7 0x52#8 31
          (by decide) (by decide) (by decide) (by decide) (by decide))
        iFrame!
        iIntros htagP'
        (try dsimp only [VDec.V2.CallCfg.ofFn]); iApply hk31; iApply hrepack; iExact htagP'
    iIntros henc
    wp_steps
    iDestruct (drop_unchunked_ct1_sent_fnSpecAt m (ptr + 0x190#64) s.uc physAvail slotsAvail deallocSN hpl hctx hdealloc)
      with [#hctx] as #hucSpec
    wp_call (dropGlueCallSpec m.Heap (ptr + 0x190#64) 0x80 (UnchunkedCt1SentOwn m.Block (ptr + 0x190#64) .full s.uc)
      physAvail slotsAvail (32 + deallocSN))
    dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSpec.a64, CallSpec.listGetD,
      AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [huc hheap]
    · iFrame!
    · iIntros [huUc hheap]; iClear hucSpec
      wp_steps
      iDestruct (drop_poly_encoder_tag64_fnSpecAt m ptr s.sending_ct1 physAvail slotsAvail deallocSN hpl hctx hdealloc)
        with [#hctx] as #hencSpec
      wp_call (dropGlueCallSpec m.Heap ptr 0x190 (PolyEncoderTag64Own m.Block ptr .full s.sending_ct1)
        physAvail slotsAvail (32 + deallocSN))
      dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSpec.a64, CallSpec.listGetD,
        AtomSep.ABI.V2.AbiVal.as64]
      iSplitL [henc hheap]
      · iFrame!
      · iIntros [huEnc hheap]; iClear hencSpec
        wp_steps
        wp_tail_drop_dec (ptr + 0x210#64), s.receiving_ek, hdec
        iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x190) (n := 0x80)) with [huEnc huUc] as ha1
        iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x210) (n := 0x190)) with [ha1 huDec] as hall
        simp only [Nat.reduceAdd]; iFrame!
  | ekReceivedCt1Sampled s =>
    dsimp only [StatesOwn, ChunkedEkReceivedCt1SampledOwn, UnchunkedCt1SentEkReceivedOwn, AuthenticatorOwn]
    iDestruct hown as ⟨%tail, [%hp [htag [[%_hch [henc [%_huc [[%_ha [hrk hmk]] [hes [hek [hct1 hep]]]]]]] htail]]]⟩
    rcases hp with ⟨_, htlen⟩
    wp_dispatch_jt 10#64, 8, 0x84#8, 48
    iMod (ptsToU64_to_uninit ptr 10#64) with [htag] as huTag
    have htf := ptsTo_uninit_of_full (ptr + 0x218#64) tail; rw [htlen] at htf
    iMod (htf) with [htail] as huTail
    rw [show ptr + 8#64 + 400#64 = ptr + 0x198#64 by bv_omega,
        show ptr + 0x198#64 + 24#64 = ptr + 0x1b0#64 by bv_omega,
        show ptr + 0x198#64 + 48#64 = ptr + 0x1c8#64 by bv_omega,
        show ptr + 0x198#64 + 72#64 = ptr + 0x1e0#64 by bv_omega,
        show ptr + 0x198#64 + 96#64 = ptr + 0x1f8#64 by bv_omega,
        show ptr + 0x198#64 + 120#64 = ptr + 0x210#64 by bv_omega]
    iApply (finish_b48_ek_recv_ct1 m ptr physAvail slotsAvail deallocSN ab hpl hctx hdealloc
      s.sending_ct1 s.uc.auth.rootKey s.uc.auth.macKey s.uc.es s.uc.ek s.uc.ct1 s.uc.epoch)
    iFrame!
  | ct1Acknowledged s =>
    dsimp only [StatesOwn]
    iDestruct hown as ⟨%tail, [%hp [htag [huc [hdec htail]]]]⟩
    rcases hp with ⟨_, htlen⟩
    wp_dispatch_jt 11#64, 9, 0x2b#8, 19
    iMod (ptsToU64_to_uninit ptr 11#64) with [htag] as huTag
    have htf := ptsTo_uninit_of_full (ptr + 0x218#64) tail; rw [htlen] at htf
    iMod (htf) with [htail] as huTail
    wp_steps
    iDestruct (drop_unchunked_ct1_sent_fnSpecAt m (ptr + 8#64) s.uc physAvail slotsAvail deallocSN hpl hctx hdealloc)
      with [#hctx] as #hucSpec
    wp_call (dropGlueCallSpec m.Heap (ptr + 8#64) 0x80 (UnchunkedCt1SentOwn m.Block (ptr + 8#64) .full s.uc)
      physAvail slotsAvail (32 + deallocSN))
    dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSpec.a64, CallSpec.listGetD,
      AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [huc hheap]
    · iFrame!
    · iIntros [huUc hheap]; iClear hucSpec
      wp_steps
      wp_tail_drop_dec (ptr + 0x88#64), s.receiving_ek, hdec
      iDestruct (ptsToUninit_merge (addr := ptr) (m := 8) (n := 0x80)) with [huTag huUc] as ha1
      iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x88) (n := 0x190)) with [ha1 huDec] as ha2
      iDestruct (ptsToUninit_merge (addr := ptr) (m := 0x218) (n := 392)) with [ha2 huTail] as hall
      simp only [Nat.reduceAdd]; iFrame!
  | ct2Sampled s =>
    dsimp only [StatesOwn, ChunkedCt2SampledOwn, UnchunkedCt2SentOwn, AuthenticatorOwn]
    iDestruct hown as ⟨%tail, [%hp [htag [[%_hch [henc [%_huc [[%_ha [hrk hmk]] hep]]]] htail]]]⟩
    rcases hp with ⟨_, htlen⟩
    dsimp only [ptsToU64]
    have hidx12 : (if Arm64.ConditionHolds Arm64.CondCode.HI (AtomSep.subPState 12#64 1#64) = true
        then 12#64 - 2#64 else BitVec.zeroExtend 64 7#32) = 10#64 := by decide
    wp_steps
    refine AtomSep.IPM.EnvsEntails.conseq_goal (by rw [hidx12]; exact Entails.rfl) ?_
    wp_branch hhi
    · iMod (ptsToU64_to_uninit ptr 12#64) with [htag] as huTag
      have htf := ptsTo_uninit_of_full (ptr + 0x1d0#64) tail; rw [htlen] at htf
      iMod (htf) with [htail] as huTail
      rw [show ptr + BitVec.ofNat 64 (8 + 0x190) = ptr + 0x198#64 by bv_omega,
          show ptr + BitVec.ofNat 64 (8 + 0x190 + 24) = ptr + 0x1b0#64 by bv_omega,
          show ptr + BitVec.ofNat 64 (8 + 0x190 + 0x30) = ptr + 0x1c8#64 by bv_omega]
      iApply (finish_b44_ct2_sampled m ptr physAvail slotsAvail deallocSN ab hpl hctx hdealloc
        s.sending_ct2 s.uc.auth.rootKey s.uc.auth.macKey s.uc.epoch)
      iFrame!
    · exfalso; revert hhi; decide

end LibsignalBinary.Proofs.Cli.SpqrSendDropStates
