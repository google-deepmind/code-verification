/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDropBase
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Cli.SpqrSendDefs
import LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf
import LibsignalBinary.Proofs.Cli.SpqrSendDropPoly
import GeneratedLean.VDec.CliV5SpqrDropStatesDecomp

/-!
# `libsignal_cli_ratchet` `States` Drop Glue (`Cli.SpqrSendDropStates`)

Proves `drop_states_fixed_ok` (`dropStatesAtom`, dispatching over `dropStatesJtAtom` across
all 11 `States` variants) via ProofLib V5 (`MidProg` + `CliV5SpqrDropStatesDecomp`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendDropStates

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails emp ptsTo ptsToU64 ptsToUninit ptsTo_uninit_of_full
)
open AtomSep.ObjLink (
  LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_realizes_bytes
)
open AtomSep.IPM (ptsToU64_to_uninit ptsToUninit_merge)
open ProofLib.V4 (Val BlockId V4CallSpec wpBlockTerm wpBlockTerm_unfold)
open ProofLib.Arm64.V4 (Arm64EnvCtx FrameChunksAbLayout aapcs64CallConv arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec callConvToCallSig?_aapcs64C)
open ProofLib.Core.V5 (MidProg progArch wpProgCall_enter_noAllocas wpProgCall_bupd_elim wpTerm_switch_erased)
open ProofLib.Arm64.V5 (
  Arm64ExtSound arm64ProgLinked_empty arm64ProgLinked_add abiCallOk_of_wpProgCall_gpr
  fnSpecAt_of_abiCallOk_gpr wpProgOps_call_ext_gpr0 wpProgTerm_tailCall_ext_gpr0
  aapcs64GprVals
)
open CryptoGames.LibsignalSession (ShaCompress)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (
  PolyEncoder PolyDecoder States spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  dropStatesAtom dropStatesJtAtom dropPolyDecoderAtom dropPolyEncoderAtom dropUnchunkedCt1SentAtom
  CliSpqrSendPlacement CliSpqrSendLoadedCtx
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn AuthenticatorOwn PolyEncoderOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  PolyEncoderTag64Own UnchunkedKeysUnsampledOwn UnchunkedHeaderSentOwn
  UnchunkedEkSentOwn UnchunkedEkSentCt1ReceivedOwn UnchunkedNoHeaderReceivedOwn
  UnchunkedHeaderReceivedOwn UnchunkedCt1SentOwn UnchunkedCt1SentEkReceivedOwn
  UnchunkedCt2SentOwn ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn
  ChunkedEkSentCt1ReceivedOwn ChunkedEkReceivedCt1SampledOwn ChunkedCt2SampledOwn StatesOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (
  DeallocOk freeBlockNoRefundSpec dealloc_no_refund_ok
  dropGlueFixedSpec atomVeneers_of_placement DropSlotReady
  byteVecOwn_to_dropSlotReady ipm_cut_step dropSlotReady_open
  vecHdr24_to_uninit cap_ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf (drop_unchunked_ct1_sent_fixed_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendDropPoly (
  drop_poly_decoder_fixed_ok drop_poly_encoder_fixed_ok drop_poly_encoder_tag64_fixed_ok
)
open GeneratedLean.VDec.CliV5SpqrDropStatesDecomp (
  cliSpqrDropStates_ccTable cliSpqrDropStates_hints
  cliSpqrDropStates_l2 cliSpqrDropStates_lowerSoundWith
)

/-! ## 1. V5 Program Environment, Soundness, & Jump-Table Helpers -/

private def deallocV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    V4CallSpec SepProp :=
  mkV4GprSpec 1 3 0
    (fun xs =>
      ⌜xs.getD 0 0#64 = ptr ∧ ptr ≠ 0#64⌝ ∗
      ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap physAvail slotsAvail)
    (fun _ _ => m.Heap physAvail slotsAvail)

private def dropGlueV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (sz : Nat) (ownP : SepProp)
    (physAvail slotsAvail : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 1 0
    (fun xs => ⌜xs.getD 0 0#64 = ptr⌝ ∗ ownP ∗ m.Heap physAvail slotsAvail)
    (fun _ _ => ptsToUninit ptr sz ∗ m.Heap physAvail slotsAvail)

private def stExt {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) : Arm64EnvCtx :=
  { symAddr := fun s =>
      match s with
      | 0 => pl.atomAddr dropStatesJtAtom.id
      | 1 => pl.atomAddr dropStatesAtom.id
      | 2 => pl.symAddr rustDeallocSym
      | 3 => pl.atomAddr dropPolyDecoderAtom.id
      | 4 => pl.atomAddr dropUnchunkedCt1SentAtom.id
      | 5 => pl.atomAddr dropPolyEncoderAtom.id
      | _ => pl.atomAddr dropStatesAtom.id
    calls := fun sym cc spec =>
      (sym = 2 ∧ cc = 1 ∧ ∃ (ptr : BitVec 64) (req : Nat),
        spec = deallocV4Spec m ptr req physAvail slotsAvail) ∨
      (sym = 3 ∧ cc = 2 ∧ ∃ (ptr : BitVec 64) (dec : PolyDecoder),
        spec = dropGlueV4Spec m ptr 0x190 (PolyDecoderOwn m.Block ptr .full dec) physAvail slotsAvail) ∨
      (sym = 4 ∧ cc = 2 ∧ ∃ (ptr : BitVec 64) (u : Ct1Sent (spqrAuthApi F)),
        spec = dropGlueV4Spec m ptr 0x80 (UnchunkedCt1SentOwn m.Block ptr .full u) physAvail slotsAvail) ∨
      (sym = 5 ∧ cc = 2 ∧
        ((∃ (ptr : BitVec 64) (enc : PolyEncoder),
          spec = dropGlueV4Spec m ptr 0x190 (PolyEncoderOwn m.Block ptr .full enc) physAvail slotsAvail) ∨
         (∃ (ptr : BitVec 64) (enc : PolyEncoder),
          spec = dropGlueV4Spec m ptr 0x190 (PolyEncoderTag64Own m.Block ptr .full enc) physAvail slotsAvail)))
    callsInd := fun _ _ _ => False
    callConvs := cliSpqrDropStates_ccTable }

private def stMidFn : ProofLib.Core.V5.MidFn :=
  { fn := cliSpqrDropStates_l2
    cc := 0
    abPred := FrameChunksAbLayout 32 cliSpqrDropStates_hints.chunks }

private def stProg : MidProg :=
  MidProg.add MidProg.empty 6 stMidFn

private def stStackOf (deallocSN : Nat) : ProofLib.V4.SymId → Nat
  | 2 => deallocSN
  | 6 => 64 + deallocSN
  | _ => 32 + deallocSN

private theorem dropGlue_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {addr ptr : BitVec 64} {sz physAvail slotsAvail sn : Nat} {ownP : SepProp}
    (h : AbiCallOk onExit addr ctx (dropGlueFixedSpec m.Heap ptr sz ownP physAvail slotsAvail sn)) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit addr
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 1 0 sn .sysv)
        (dropGlueV4Spec m ptr sz ownP physAvail slotsAvail)) :=
  fnSpecAt_of_abiCallOk_gpr (ccId := 2) (nArgs := 1) (nRets := 0) (stackNeed := sn)
    (Nat.le_refl _)
    (fun rb => by
      dsimp only [dropGlueFixedSpec, aapcs64GprVals, List.getD]
      ipm enter as [pure hx0, hown, hh]; ipm frame!)
    (fun _ _ => by dsimp only [dropGlueFixedSpec]; exact Entails.rfl)
    h (by decide) (by decide)

private theorem stExt_sound {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (physAvail slotsAvail deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    Arm64ExtSound onExit ctx (stExt (F := F) m physAvail slotsAvail) (stStackOf deallocSN) .sysv := by
  intro sym ccId cc sig spec hcall hcc hsig
  rcases hcall with ⟨rfl, rfl, ptr, req, rfl⟩ | ⟨rfl, rfl, ptr, dec, rfl⟩ |
    ⟨rfl, rfl, ptr, u, rfl⟩ | ⟨rfl, rfl, ⟨ptr, enc, rfl⟩ | ⟨ptr, enc, rfl⟩⟩
  · simp only [stExt, stStackOf] at hcc hsig ⊢
    have hcc1 : cliSpqrDropStates_ccTable.lookup 1 = some (aapcs64CallConv 3 0 0 0 false) := rfl
    rw [hcc1] at hcc; injection hcc with hcc; subst hcc
    rw [callConvToCallSig?_aapcs64C 3 0 deallocSN .sysv (by decide) (by decide)] at hsig
    injection hsig with hsig; subst hsig
    exact fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 3) (nRets := 0) (stackNeed := deallocSN)
      (Nat.le_refl _)
      (fun rb => by
        dsimp only [freeBlockNoRefundSpec, aapcs64GprVals, List.getD]
        ipm enter as [pure hp, hu, hb, hh]; rcases hp with ⟨hx0, hne⟩; ipm frame!; exact ⟨hx0, hne⟩)
      (fun _ _ => by dsimp only [freeBlockNoRefundSpec]; exact Entails.rfl)
      (dealloc_no_refund_ok m ptr req physAvail slotsAvail deallocSN hdealloc)
      (by decide) (by decide)
  · simp only [stExt, stStackOf] at hcc hsig ⊢
    have hcc2 : cliSpqrDropStates_ccTable.lookup 2 = some (aapcs64CallConv 1 0 0 0 false) := rfl
    rw [hcc2] at hcc; injection hcc with hcc; subst hcc
    rw [callConvToCallSig?_aapcs64C 1 0 (32 + deallocSN) .sysv (by decide) (by decide)] at hsig
    injection hsig with hsig; subst hsig
    exact dropGlue_fnSpecAt m (drop_poly_decoder_fixed_ok m ptr dec physAvail slotsAvail deallocSN hpl hctx hdealloc)
  · simp only [stExt, stStackOf] at hcc hsig ⊢
    have hcc2 : cliSpqrDropStates_ccTable.lookup 2 = some (aapcs64CallConv 1 0 0 0 false) := rfl
    rw [hcc2] at hcc; injection hcc with hcc; subst hcc
    rw [callConvToCallSig?_aapcs64C 1 0 (32 + deallocSN) .sysv (by decide) (by decide)] at hsig
    injection hsig with hsig; subst hsig
    exact dropGlue_fnSpecAt m (drop_unchunked_ct1_sent_fixed_ok m ptr u physAvail slotsAvail deallocSN hpl hctx hdealloc)
  · simp only [stExt, stStackOf] at hcc hsig ⊢
    have hcc2 : cliSpqrDropStates_ccTable.lookup 2 = some (aapcs64CallConv 1 0 0 0 false) := rfl
    rw [hcc2] at hcc; injection hcc with hcc; subst hcc
    rw [callConvToCallSig?_aapcs64C 1 0 (32 + deallocSN) .sysv (by decide) (by decide)] at hsig
    injection hsig with hsig; subst hsig
    exact dropGlue_fnSpecAt m (drop_poly_encoder_fixed_ok m ptr enc physAvail slotsAvail deallocSN hpl hctx hdealloc)
  · simp only [stExt, stStackOf] at hcc hsig ⊢
    have hcc2 : cliSpqrDropStates_ccTable.lookup 2 = some (aapcs64CallConv 1 0 0 0 false) := rfl
    rw [hcc2] at hcc; injection hcc with hcc; subst hcc
    rw [callConvToCallSig?_aapcs64C 1 0 (32 + deallocSN) .sysv (by decide) (by decide)] at hsig
    injection hsig with hsig; subst hsig
    exact dropGlue_fnSpecAt m (drop_poly_encoder_tag64_fixed_ok m ptr enc physAvail slotsAvail deallocSN hpl hctx hdealloc)

private theorem jt_byte_at {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (k : Nat) (b : BitVec 8)
    (hk : k < dropStatesJtAtom.bytes.length) (hb : dropStatesJtAtom.bytes[k] = b) :
    ctx ⊢ ptsTo (pl.atomAddr dropStatesJtAtom.id + BitVec.ofNat 64 k) .discarded [b] := by
  have hro : ctx ⊢ RODataAtomLoaded dropStatesJtAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  have hbytes : ctx ⊢ ptsTo (pl.atomAddr dropStatesJtAtom.id) .discarded dropStatesJtAtom.bytes :=
    Entails.trans hro (roDataAtomLoaded_realizes_bytes dropStatesJtAtom pl (by decide))
  have hlen10 : dropStatesJtAtom.bytes.length = 10 := rfl
  have hsplit : dropStatesJtAtom.bytes =
      dropStatesJtAtom.bytes.take k ++ ([b] ++ dropStatesJtAtom.bytes.drop (k + 1)) := by
    rw [← hb]; simp
  refine Entails.trans hbytes ?_
  rw [hsplit, AtomSep.ptsTo_append (by simp [hlen10]; omega),
      AtomSep.ptsTo_append (by simp [hlen10]; omega),
      List.length_take_of_le (Nat.le_of_lt hk)]
  ipm enter as [_, hbk, _]; ipm goal exact hbk

private theorem polyEncoderTag64_peek (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (enc : PolyEncoder) :
    PolyEncoderTag64Own block p .full enc ⊢
      ∃ₛ tag : BitVec 64, ⌜tag = 0#64 ∨ tag = 1#64⌝ ∗
        ptsToU64 p .full tag ∗ (ptsToU64 p .full tag -∗ PolyEncoderTag64Own block p .full enc) := by
  ipm enter as h
  dsimp only [PolyEncoderTag64Own]
  ipm have exists pad1, [pure hp, hidx, hpad, hbody] from hyp h
  cases hs : enc.s with
  | points pts =>
    dsimp only; ipm have [pure h16, htag, hpts] from hyp hbody
    ipm goal exists 0#64; ipm frame!; ipm intro htag'; ipm goal exists pad1; ipm frame!
  | polys polys =>
    dsimp only; ipm have [pure h16, htag, hpolys] from hyp hbody
    ipm goal exists 1#64; ipm frame!; ipm intro htag'; ipm goal exists pad1; ipm frame!

private theorem uninit_merge (addr p2 : BitVec 64) (n1 n2 : Nat)
    (hp2 : p2 = addr + BitVec.ofNat 64 n1 := by bv_omega) :
    (ptsToUninit addr n1 ∗ ptsToUninit p2 n2) ⊢ ptsToUninit addr (n1 + n2) := by
  subst hp2; exact ptsToUninit_merge (addr := addr) (m := n1) (n := n2)

private theorem bupd_uninit_merge (addr p2 : BitVec 64) (n1 n2 : Nat)
    (hp2 : p2 = addr + BitVec.ofNat 64 n1 := by bv_omega) :
    ((|==> ptsToUninit addr n1) ∗ (|==> ptsToUninit p2 n2)) ⊢
      |==> ptsToUninit addr (n1 + n2) := by
  subst hp2
  ipm enter as [h1, h2]
  ipm update hu1 from hyp h1
  ipm update hu2 from hyp h2
  ipm have hall consuming [hu1, hu2] by ptsToUninit_merge (addr := addr) (m := n1) (n := n2)
  ipm update intro; ipm frame!

private theorem bupd_uninit_merge_l (addr p2 : BitVec 64) (n1 n2 : Nat)
    (hp2 : p2 = addr + BitVec.ofNat 64 n1 := by bv_omega) :
    (ptsToUninit addr n1 ∗ (|==> ptsToUninit p2 n2)) ⊢
      |==> ptsToUninit addr (n1 + n2) := by
  subst hp2
  ipm enter as [hu1, h2]
  ipm update hu2 from hyp h2
  ipm have hall consuming [hu1, hu2] by ptsToUninit_merge (addr := addr) (m := n1) (n := n2)
  ipm update intro; ipm frame!

private theorem bupd_uninit_merge_r (addr p2 : BitVec 64) (n1 n2 : Nat)
    (hp2 : p2 = addr + BitVec.ofNat 64 n1 := by bv_omega) :
    ((|==> ptsToUninit addr n1) ∗ ptsToUninit p2 n2) ⊢
      |==> ptsToUninit addr (n1 + n2) := by
  subst hp2
  ipm enter as [h1, hu2]
  ipm update hu1 from hyp h1
  ipm have hall consuming [hu1, hu2] by ptsToUninit_merge (addr := addr) (m := n1) (n := n2)
  ipm update intro; ipm frame!

private abbrev stPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (physAvail slotsAvail : Nat) :
    List Val → SepProp :=
  fun rets => ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
    |==> (ptsToUninit ptr 0x3a0 ∗ m.Heap physAvail slotsAvail)

set_option hygiene false in
local macro "stWP " bid:term:max : term =>
  `(wpBlockTerm
      (progArch arm64V4Arch .erased stProg (stExt (F := F) m physAvail slotsAvail)
        { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (stExt (F := F) m physAvail slotsAvail) { tlsBase := 0#64 }
      cliSpqrDropStates_l2 ab (stPost m ptr physAvail slotsAvail)
      (stPost m ptr physAvail slotsAvail)
      (fun o _ => onExit o) $bid [.int .w64 ptr])

set_option hygiene false in
local macro "v5_states_slot " hv:ident "," off:num "," nextBid:num ","
    huOut:ipmPat : tactic =>
  `(tactic| (
    ipm goal apply by ipm_cut_step
      (((|==> ptsToUninit (ptr + BitVec.ofNat 64 $off) 24) ∗ m.Heap physAvail slotsAvail) -∗
        stWP $nextBid) _
    ipm goal split left [$hv, hheap]
    · ipm intro hk_slot
      ipm have exists cap, exists buf, exists lenW, [pure hp, hcap, hbuf, hlen, htail]
        consuming $hv by dropSlotReady_open m.Block 1 (ptr + BitVec.ofNat 64 $off)
      rcases hp with ⟨_, hcap63, _, hne⟩
      by_cases hcz : cap = 0
      · subst hcz
        ipm ctx unfold [ite]
        ipm ctx clear [htail]
        v5_ipm_do prog_steps_block
        ipm have hbu consuming [hcap, hbuf, hlen] by
          vecHdr24_to_uninit (ptr + BitVec.ofNat 64 $off) 0#64 buf lenW
        ipm goal apply hyp hk_slot; ipm frame!
      · have hnz : (BitVec.ofNat 64 cap == 0#64) = false :=
          Bool.eq_false_iff.mpr fun h => hcz ((cap_ofNat64_eq_zero_iff hcap63).mp h)
        have htail_eq :
            (if cap = 0 then emp else ptsToUninit buf (cap * 1) ∗ m.Block buf (cap * 1)) =
              (ptsToUninit buf cap ∗ m.Block buf cap) := by simp [hcz]
        ipm have [hubuf, hblk] consuming htail by Entails.of_eq htail_eq
        v5_ipm_do (prog_steps_block; prog_branch_false by exact hnz)
        v5_ipm_do (prog_enter; prog_steps_block)
        have hExtCall : (stExt (F := F) m physAvail slotsAvail).calls 2 1
            (deallocV4Spec m buf cap physAvail slotsAvail) :=
          Or.inl ⟨rfl, rfl, buf, cap, rfl⟩
        ipm have hbu consuming [hcap, hbuf, hlen] by
          vecHdr24_to_uninit (ptr + BitVec.ofNat 64 $off) (BitVec.ofNat 64 cap) buf lenW
        ipm exit
        refine wpProgOps_call_ext_gpr0
          (xs := [buf, BitVec.ofNat 64 cap, 1#64])
          (F := (|==> ptsToUninit (ptr + BitVec.ofNat 64 $off) 24) ∗
                (((|==> ptsToUninit (ptr + BitVec.ofNat 64 $off) 24) ∗ m.Heap physAvail slotsAvail) -∗
                  stWP $nextBid))
          rfl hExtCall rfl rfl ?_ ?_
        · dsimp only [List.getD]; sep_cancel; exact ⟨rfl, hne⟩
        · ipm enter as [hheap, hbu, hk_slot]
          v5_ipm_do prog_term
          ipm goal apply hyp hk_slot; ipm frame!
    ipm intro [$huOut, hheap]))

set_option hygiene false in
local macro "v5_states_slot_b58 " hv:ident "," off:num "," huOut:ipmPat : tactic =>
  `(tactic| (
    ipm goal apply by ipm_cut_step
      (((|==> ptsToUninit (ptr + BitVec.ofNat 64 $off) 24) ∗ m.Heap physAvail slotsAvail) -∗
        stWP 59) _
    ipm goal split left [$hv, hheap]
    · ipm intro hk_slot
      ipm have exists cap, exists buf, exists lenW, [pure hp, hcap, hbuf, hlen, htail]
        consuming $hv by dropSlotReady_open m.Block 1 (ptr + BitVec.ofNat 64 $off)
      rcases hp with ⟨_, hcap63, _, hne⟩
      by_cases hcz : cap = 0
      · subst hcz
        ipm ctx unfold [ite]
        ipm ctx clear [htail]
        v5_ipm_do prog_steps_block
        ipm have hbu consuming [hcap, hbuf, hlen] by
          vecHdr24_to_uninit (ptr + BitVec.ofNat 64 $off) 0#64 buf lenW
        ipm goal apply hyp hk_slot; ipm frame!
      · have hnz : (BitVec.ofNat 64 cap == 0#64) = false :=
          Bool.eq_false_iff.mpr fun h => hcz ((cap_ofNat64_eq_zero_iff hcap63).mp h)
        have htail_eq :
            (if cap = 0 then emp else ptsToUninit buf (cap * 1) ∗ m.Block buf (cap * 1)) =
              (ptsToUninit buf cap ∗ m.Block buf cap) := by simp [hcz]
        ipm have [hubuf, hblk] consuming htail by Entails.of_eq htail_eq
        v5_ipm_do (prog_steps_block; prog_branch_false by exact hnz)
        v5_ipm_do (prog_enter; prog_steps_block; prog_enter; prog_steps_block)
        have hExtCall : (stExt (F := F) m physAvail slotsAvail).calls 2 1
            (deallocV4Spec m buf cap physAvail slotsAvail) :=
          Or.inl ⟨rfl, rfl, buf, cap, rfl⟩
        ipm have hbu consuming [hcap, hbuf, hlen] by
          vecHdr24_to_uninit (ptr + BitVec.ofNat 64 $off) (BitVec.ofNat 64 cap) buf lenW
        ipm exit
        refine wpProgOps_call_ext_gpr0
          (xs := [buf, BitVec.ofNat 64 cap, 1#64])
          (F := (|==> ptsToUninit (ptr + BitVec.ofNat 64 $off) 24) ∗
                (((|==> ptsToUninit (ptr + BitVec.ofNat 64 $off) 24) ∗ m.Heap physAvail slotsAvail) -∗
                  stWP 59))
          rfl hExtCall rfl rfl ?_ ?_
        · dsimp only [List.getD]; sep_cancel; exact ⟨rfl, hne⟩
        · ipm enter as [hheap, hbu, hk_slot]
          v5_ipm_do prog_term
          ipm goal apply hyp hk_slot; ipm frame!
    ipm intro [$huOut, hheap]))

/-! ## 2. Per-Arm Continuation Helpers -/

section Helpers

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
variable (m : MallocngIface onExit pl) (ptr : BitVec 64) (physAvail slotsAvail : Nat)
variable (ab : ProofLib.V4.AllocaId → BitVec 64)

private abbrev slotAt (off : Nat) : SepProp :=
  DropSlotReady m.Block 1 (ptr + BitVec.ofNat 64 off)

private theorem finish_b59_enc (enc : PolyEncoder) :
    ((|==> ptsToUninit ptr 8) ∗ PolyEncoderOwn m.Block (ptr + 8#64) .full enc ∗
      (|==> ptsToUninit (ptr + 0x198#64) 0x208) ∗ m.Heap physAvail slotsAvail) ⊢
    stWP 59 := by
  ipm enter as [huTag, henc, hRest, hheap]
  v5_ipm_do (prog_enter; prog_steps_block)
  have hExtCall : (stExt (F := F) m physAvail slotsAvail).calls 5 2
      (dropGlueV4Spec m (ptr + 8#64) 0x190 (PolyEncoderOwn m.Block (ptr + 8#64) .full enc)
        physAvail slotsAvail) :=
    Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inl ⟨ptr + 8#64, enc, rfl⟩⟩))
  ipm exit
  refine wpProgTerm_tailCall_ext_gpr0
    (xs := [ptr + 8#64])
    (F := (|==> ptsToUninit ptr 8) ∗ (|==> ptsToUninit (ptr + 0x198#64) 0x208))
    rfl hExtCall rfl rfl ?_ ?_
  · dsimp only [List.getD]; sep_cancel; rfl
  · ipm enter as [[huEnc, hheap], huTag, hRest]
    dsimp only [stPost, ProofLib.Arm64.V4.Bridges.matchGprList]
    ipm have hu198 consuming [huTag, huEnc] by bupd_uninit_merge_r ptr (ptr + 8#64) 8 0x190
    ipm update huAll consuming [hu198, hRest] by bupd_uninit_merge ptr (ptr + 0x198#64) 0x198 0x208
    ipm update intro; ipm frame!

private theorem finish_b2_enc4 (enc : PolyEncoder) (epoch : BitVec 64) :
    ((|==> ptsToUninit ptr 8) ∗ PolyEncoderOwn m.Block (ptr + 8#64) .full enc ∗
      slotAt m ptr 0x198 ∗ slotAt m ptr 0x1b0 ∗ slotAt m ptr 0x1c8 ∗ slotAt m ptr 0x1e0 ∗
      ptsToU64 (ptr + 0x1f8#64) .full epoch ∗ ptsToUninit (ptr + 0x200#64) 416 ∗ m.Heap physAvail slotsAvail) ⊢
    stWP 2 := by
  ipm enter as [huTag, henc, hv0, hv1, hv2, hv3, hep, huTail, hheap]
  v5_states_slot hv0, 0x198, 4, hu0
  v5_states_slot hv1, 0x1b0, 6, hu1
  v5_states_slot hv2, 0x1c8, 8, hu2
  v5_states_slot_b58 hv3, 0x1e0, hu3
  ipm have huEp consuming hep by ptsToU64_to_uninit (ptr + 0x1f8#64) epoch
  ipm have h01 consuming [hu0, hu1] by bupd_uninit_merge (ptr + 0x198#64) (ptr + 0x1b0#64) 24 24
  ipm have h02 consuming [h01, hu2] by bupd_uninit_merge (ptr + 0x198#64) (ptr + 0x1c8#64) 48 24
  ipm have h03 consuming [h02, hu3] by bupd_uninit_merge (ptr + 0x198#64) (ptr + 0x1e0#64) 72 24
  ipm have h04 consuming [h03, huEp] by bupd_uninit_merge (ptr + 0x198#64) (ptr + 0x1f8#64) 96 8
  ipm have hRest consuming [h04, huTail] by bupd_uninit_merge_r (ptr + 0x198#64) (ptr + 0x200#64) 104 416
  ipm goal apply by finish_b59_enc (F := F) m ptr physAvail slotsAvail ab enc
  ipm frame!

private theorem finish_b24_hdr_sent (enc : PolyEncoder) (dec : PolyDecoder) (epoch : BitVec 64) :
    ((|==> ptsToUninit ptr 8) ∗ PolyEncoderOwn m.Block (ptr + 8#64) .full enc ∗
      slotAt m ptr 0x198 ∗ slotAt m ptr 0x1b0 ∗ slotAt m ptr 0x1c8 ∗
      ptsToU64 (ptr + 0x1e0#64) .full epoch ∗ PolyDecoderOwn m.Block (ptr + 0x1e8#64) .full dec ∗
      ptsToUninit (ptr + 0x378#64) 40 ∗ m.Heap physAvail slotsAvail) ⊢ stWP 24 := by
  ipm enter as [huTag, henc, hv0, hv1, hv2, hep, hdec, huTail, hheap]
  v5_states_slot hv0, 0x198, 26, hu0
  v5_states_slot hv1, 0x1b0, 28, hu1
  v5_states_slot hv2, 0x1c8, 30, hu2
  v5_ipm_do (prog_enter; prog_steps_block)
  have hExtEnc : (stExt (F := F) m physAvail slotsAvail).calls 5 2
      (dropGlueV4Spec m (ptr + 8#64) 0x190 (PolyEncoderOwn m.Block (ptr + 8#64) .full enc)
        physAvail slotsAvail) :=
    Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inl ⟨ptr + 8#64, enc, rfl⟩⟩))
  ipm have huEp consuming hep by ptsToU64_to_uninit (ptr + 0x1e0#64) epoch
  ipm have h01 consuming [hu0, hu1] by bupd_uninit_merge (ptr + 0x198#64) (ptr + 0x1b0#64) 24 24
  ipm have h02 consuming [h01, hu2] by bupd_uninit_merge (ptr + 0x198#64) (ptr + 0x1c8#64) 48 24
  ipm have hMid consuming [h02, huEp] by bupd_uninit_merge (ptr + 0x198#64) (ptr + 0x1e0#64) 72 8
  ipm exit
  refine wpProgOps_call_ext_gpr0
    (xs := [ptr + 8#64])
    (F := (|==> ptsToUninit ptr 8) ∗ (|==> ptsToUninit (ptr + 0x198#64) 80) ∗
          PolyDecoderOwn m.Block (ptr + 0x1e8#64) .full dec ∗ ptsToUninit (ptr + 0x378#64) 40)
    rfl hExtEnc rfl rfl ?_ ?_
  · dsimp only [List.getD]; sep_cancel; rfl
  · ipm enter as [[huEnc, hheap], huTag, hMid, hdec, huTail]
    v5_ipm_do prog_steps_block
    have hExtDec : (stExt (F := F) m physAvail slotsAvail).calls 3 2
        (dropGlueV4Spec m (ptr + 0x1e8#64) 0x190 (PolyDecoderOwn m.Block (ptr + 0x1e8#64) .full dec)
          physAvail slotsAvail) :=
      Or.inr (Or.inl ⟨rfl, rfl, ptr + 0x1e8#64, dec, rfl⟩)
    ipm exit
    refine wpProgTerm_tailCall_ext_gpr0
      (xs := [ptr + 0x1e8#64])
      (F := (|==> ptsToUninit ptr 8) ∗ ptsToUninit (ptr + 8#64) 0x190 ∗
            (|==> ptsToUninit (ptr + 0x198#64) 80) ∗ ptsToUninit (ptr + 0x378#64) 40)
      rfl hExtDec rfl rfl ?_ ?_
    · ipm enter as [pers _hp, [[[[[huEnc, hheap], huTag], hMid], hdec], huTail]]
      dsimp only [List.getD]; ipm frame!
    · ipm enter as [[huDec, hheap], huTag, huEnc, hMid, huTail]
      dsimp only [stPost, ProofLib.Arm64.V4.Bridges.matchGprList]
      ipm have h0 consuming [huTag, huEnc] by bupd_uninit_merge_r ptr (ptr + 8#64) 8 0x190
      ipm have h1 consuming [h0, hMid] by bupd_uninit_merge ptr (ptr + 0x198#64) 0x198 80
      ipm have h2 consuming [huDec, huTail] by uninit_merge (ptr + 0x1e8#64) (ptr + 0x378#64) 0x190 40
      ipm update huAll consuming [h1, h2] by bupd_uninit_merge_r ptr (ptr + 0x1e8#64) 0x1e8 0x1b8
      ipm update intro; ipm frame!

private theorem finish_b10_ek_sent_ct1 (dec : PolyDecoder) (epoch : BitVec 64) :
    ((|==> ptsToUninit ptr 8) ∗ slotAt m ptr 8 ∗ slotAt m ptr 0x20 ∗ slotAt m ptr 0x38 ∗
      slotAt m ptr 0x50 ∗ ptsToU64 (ptr + 0x68#64) .full epoch ∗
      PolyDecoderOwn m.Block (ptr + 0x70#64) .full dec ∗ ptsToUninit (ptr + 0x200#64) 416 ∗
      m.Heap physAvail slotsAvail) ⊢ stWP 10 := by
  ipm enter as [huTag, hv0, hv1, hv2, hv3, hep, hdec, huTail, hheap]
  v5_states_slot hv0, 0x8, 12, hu0
  v5_states_slot hv1, 0x20, 14, hu1
  v5_states_slot hv2, 0x38, 16, hu2
  v5_states_slot hv3, 0x50, 18, hu3
  v5_ipm_do (prog_enter; prog_steps_block)
  have hExtDec : (stExt (F := F) m physAvail slotsAvail).calls 3 2
      (dropGlueV4Spec m (ptr + 0x70#64) 0x190 (PolyDecoderOwn m.Block (ptr + 0x70#64) .full dec)
        physAvail slotsAvail) :=
    Or.inr (Or.inl ⟨rfl, rfl, ptr + 0x70#64, dec, rfl⟩)
  ipm have huEp consuming hep by ptsToU64_to_uninit (ptr + 0x68#64) epoch
  ipm have h0 consuming [huTag, hu0] by bupd_uninit_merge ptr (ptr + 8#64) 8 24
  ipm have h1 consuming [h0, hu1] by bupd_uninit_merge ptr (ptr + 0x20#64) 32 24
  ipm have h2 consuming [h1, hu2] by bupd_uninit_merge ptr (ptr + 0x38#64) 56 24
  ipm have h3 consuming [h2, hu3] by bupd_uninit_merge ptr (ptr + 0x50#64) 80 24
  ipm have hPre consuming [h3, huEp] by bupd_uninit_merge ptr (ptr + 0x68#64) 104 8
  ipm exit
  refine wpProgTerm_tailCall_ext_gpr0
    (xs := [ptr + 0x70#64])
    (F := (|==> ptsToUninit ptr 0x70) ∗ ptsToUninit (ptr + 0x200#64) 416)
    rfl hExtDec rfl rfl ?_ ?_
  · ipm enter as [pers _hp, [[[hdec, huTail], hheap], hPre]]
    dsimp only [List.getD]; ipm frame!
  · ipm enter as [[huDec, hheap], hPre, huTail]
    dsimp only [stPost, ProofLib.Arm64.V4.Bridges.matchGprList]
    ipm have hRest consuming [huDec, huTail] by uninit_merge (ptr + 0x70#64) (ptr + 0x200#64) 0x190 416
    ipm update huAll consuming [hPre, hRest] by bupd_uninit_merge_r ptr (ptr + 0x70#64) 0x70 0x330
    ipm update intro; ipm frame!

private theorem finish_b32_no_hdr_recv (dec : PolyDecoder) (epoch : BitVec 64) :
    ((|==> ptsToUninit ptr 8) ∗ slotAt m ptr 8 ∗ slotAt m ptr 0x20 ∗
      ptsToU64 (ptr + 0x38#64) .full epoch ∗ PolyDecoderOwn m.Block (ptr + 0x40#64) .full dec ∗
      ptsToUninit (ptr + 0x1d0#64) 464 ∗ m.Heap physAvail slotsAvail) ⊢ stWP 32 := by
  ipm enter as [huTag, hv0, hv1, hep, hdec, huTail, hheap]
  v5_states_slot hv0, 0x8, 34, hu0
  v5_states_slot hv1, 0x20, 36, hu1
  v5_ipm_do (prog_enter; prog_steps_block)
  have hExtDec : (stExt (F := F) m physAvail slotsAvail).calls 3 2
      (dropGlueV4Spec m (ptr + 0x40#64) 0x190 (PolyDecoderOwn m.Block (ptr + 0x40#64) .full dec)
        physAvail slotsAvail) :=
    Or.inr (Or.inl ⟨rfl, rfl, ptr + 0x40#64, dec, rfl⟩)
  ipm have huEp consuming hep by ptsToU64_to_uninit (ptr + 0x38#64) epoch
  ipm have h0 consuming [huTag, hu0] by bupd_uninit_merge ptr (ptr + 8#64) 8 24
  ipm have h1 consuming [h0, hu1] by bupd_uninit_merge ptr (ptr + 0x20#64) 32 24
  ipm have hPre consuming [h1, huEp] by bupd_uninit_merge ptr (ptr + 0x38#64) 56 8
  ipm exit
  refine wpProgTerm_tailCall_ext_gpr0
    (xs := [ptr + 0x40#64])
    (F := (|==> ptsToUninit ptr 0x40) ∗ ptsToUninit (ptr + 0x1d0#64) 464)
    rfl hExtDec rfl rfl ?_ ?_
  · ipm enter as [pers _hp, [[[hdec, huTail], hheap], hPre]]
    dsimp only [List.getD]; ipm frame!
  · ipm enter as [[huDec, hheap], hPre, huTail]
    dsimp only [stPost, ProofLib.Arm64.V4.Bridges.matchGprList]
    ipm have hRest consuming [huDec, huTail] by uninit_merge (ptr + 0x40#64) (ptr + 0x1d0#64) 0x190 464
    ipm update huAll consuming [hPre, hRest] by bupd_uninit_merge_r ptr (ptr + 0x40#64) 0x40 0x360
    ipm update intro; ipm frame!

private theorem finish_b37_hdr_recv (dec : PolyDecoder) (epoch : BitVec 64) :
    ((|==> ptsToUninit ptr 8) ∗ slotAt m ptr 8 ∗ slotAt m ptr 0x20 ∗ slotAt m ptr 0x38 ∗
      ptsToU64 (ptr + 0x50#64) .full epoch ∗ PolyDecoderOwn m.Block (ptr + 0x58#64) .full dec ∗
      ptsToUninit (ptr + 0x1e8#64) 440 ∗ m.Heap physAvail slotsAvail) ⊢ stWP 37 := by
  ipm enter as [huTag, hv0, hv1, hv2, hep, hdec, huTail, hheap]
  v5_states_slot hv0, 0x8, 39, hu0
  v5_states_slot hv1, 0x20, 41, hu1
  v5_states_slot hv2, 0x38, 43, hu2
  v5_ipm_do (prog_enter; prog_steps_block)
  have hExtDec : (stExt (F := F) m physAvail slotsAvail).calls 3 2
      (dropGlueV4Spec m (ptr + 0x58#64) 0x190 (PolyDecoderOwn m.Block (ptr + 0x58#64) .full dec)
        physAvail slotsAvail) :=
    Or.inr (Or.inl ⟨rfl, rfl, ptr + 0x58#64, dec, rfl⟩)
  ipm have huEp consuming hep by ptsToU64_to_uninit (ptr + 0x50#64) epoch
  ipm have h0 consuming [huTag, hu0] by bupd_uninit_merge ptr (ptr + 8#64) 8 24
  ipm have h1 consuming [h0, hu1] by bupd_uninit_merge ptr (ptr + 0x20#64) 32 24
  ipm have h2 consuming [h1, hu2] by bupd_uninit_merge ptr (ptr + 0x38#64) 56 24
  ipm have hPre consuming [h2, huEp] by bupd_uninit_merge ptr (ptr + 0x50#64) 80 8
  ipm exit
  refine wpProgTerm_tailCall_ext_gpr0
    (xs := [ptr + 0x58#64])
    (F := (|==> ptsToUninit ptr 0x58) ∗ ptsToUninit (ptr + 0x1e8#64) 440)
    rfl hExtDec rfl rfl ?_ ?_
  · ipm enter as [pers _hp, [[[hdec, huTail], hheap], hPre]]
    dsimp only [List.getD]; ipm frame!
  · ipm enter as [[huDec, hheap], hPre, huTail]
    dsimp only [stPost, ProofLib.Arm64.V4.Bridges.matchGprList]
    ipm have hRest consuming [huDec, huTail] by uninit_merge (ptr + 0x58#64) (ptr + 0x1e8#64) 0x190 440
    ipm update huAll consuming [hPre, hRest] by bupd_uninit_merge_r ptr (ptr + 0x58#64) 0x58 0x348
    ipm update intro; ipm frame!

private theorem finish_b44_ct2_sampled (enc : PolyEncoder) (epoch : BitVec 64) :
    ((|==> ptsToUninit ptr 8) ∗ PolyEncoderOwn m.Block (ptr + 8#64) .full enc ∗
      slotAt m ptr 0x198 ∗ slotAt m ptr 0x1b0 ∗ ptsToU64 (ptr + 0x1c8#64) .full epoch ∗
      ptsToUninit (ptr + 0x1d0#64) 464 ∗ m.Heap physAvail slotsAvail) ⊢ stWP 44 := by
  ipm enter as [huTag, henc, hv0, hv1, hep, huTail, hheap]
  v5_states_slot hv0, 0x198, 46, hu0
  v5_states_slot_b58 hv1, 0x1b0, hu1
  ipm have huEp consuming hep by ptsToU64_to_uninit (ptr + 0x1c8#64) epoch
  ipm have h01 consuming [hu0, hu1] by bupd_uninit_merge (ptr + 0x198#64) (ptr + 0x1b0#64) 24 24
  ipm have h02 consuming [h01, huEp] by bupd_uninit_merge (ptr + 0x198#64) (ptr + 0x1c8#64) 48 8
  ipm have hRest consuming [h02, huTail] by bupd_uninit_merge_r (ptr + 0x198#64) (ptr + 0x1d0#64) 56 464
  ipm goal apply by finish_b59_enc (F := F) m ptr physAvail slotsAvail ab enc
  ipm frame!

private theorem finish_b48_ek_recv_ct1 (enc : PolyEncoder) (epoch : BitVec 64) :
    ((|==> ptsToUninit ptr 8) ∗ PolyEncoderOwn m.Block (ptr + 8#64) .full enc ∗
      slotAt m ptr 0x198 ∗ slotAt m ptr 0x1b0 ∗ slotAt m ptr 0x1c8 ∗ slotAt m ptr 0x1e0 ∗
      slotAt m ptr 0x1f8 ∗ ptsToU64 (ptr + 0x210#64) .full epoch ∗ ptsToUninit (ptr + 0x218#64) 392 ∗
      m.Heap physAvail slotsAvail) ⊢ stWP 48 := by
  ipm enter as [huTag, henc, hv0, hv1, hv2, hv3, hv4, hep, huTail, hheap]
  v5_states_slot hv0, 0x198, 50, hu0
  v5_states_slot hv1, 0x1b0, 52, hu1
  v5_states_slot hv2, 0x1c8, 54, hu2
  v5_states_slot hv3, 0x1e0, 56, hu3
  v5_states_slot_b58 hv4, 0x1f8, hu4
  ipm have huEp consuming hep by ptsToU64_to_uninit (ptr + 0x210#64) epoch
  ipm have h01 consuming [hu0, hu1] by bupd_uninit_merge (ptr + 0x198#64) (ptr + 0x1b0#64) 24 24
  ipm have h02 consuming [h01, hu2] by bupd_uninit_merge (ptr + 0x198#64) (ptr + 0x1c8#64) 48 24
  ipm have h03 consuming [h02, hu3] by bupd_uninit_merge (ptr + 0x198#64) (ptr + 0x1e0#64) 72 24
  ipm have h04 consuming [h03, hu4] by bupd_uninit_merge (ptr + 0x198#64) (ptr + 0x1f8#64) 96 24
  ipm have h05 consuming [h04, huEp] by bupd_uninit_merge (ptr + 0x198#64) (ptr + 0x210#64) 120 8
  ipm have hRest consuming [h05, huTail] by bupd_uninit_merge_r (ptr + 0x198#64) (ptr + 0x218#64) 128 392
  ipm goal apply by finish_b59_enc (F := F) m ptr physAvail slotsAvail ab enc
  ipm frame!

end Helpers

/-! ## 3. Jump-Table Dispatch & `drop_states_fixed_ok` -/

private theorem dispatch_b0_b1_jt {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (physAvail slotsAvail : Nat)
    (ptr tag : BitVec 64) (idx : Nat) (b : BitVec 8) (tgtBid : BlockId)
    (hidx_eq : (if (1#64).ult tag then tag - 2#64 else 7#64) = BitVec.ofNat 64 idx)
    (hhi_false : (9#64).ult (BitVec.ofNat 64 idx) = false)
    (hk : idx < dropStatesJtAtom.bytes.length) (hb : dropStatesJtAtom.bytes[idx] = b)
    (hsw : ([(20, [47]), (2, [47]), (24, [47]), (2, [47]), (10, [47]), (32, [47]),
            (37, [47]), (31, [47]), (48, [47]), (19, [47])][idx]? : Option (BlockId × List Nat)) =
            some (tgtBid, [47]))
    (hidx_lt : idx < 10)
    (harm_eq : 68#64 + (BitVec.zeroExtend 64 b <<< 2) =
      ([264#64, 68#64, 312#64, 68#64, 144#64, 428#64, 484#64, 396#64, 596#64, 240#64][idx]'(by omega))) :
    (ctx ∗ ptsToU64 ptr .full tag ∗ (ptsToU64 ptr .full tag -∗ stWP tgtBid)) ⊢ stWP 0 := by
  ipm enter as [pers hctxH, htag, hk_tgt]
  v5_ipm_do (prog_enter; prog_steps_block)
  have hcond_f : (9#64).ult (if (1#64).ult tag then tag - 2#64 else 7#64) = false := by
    rw [hidx_eq]; exact hhi_false
  v5_ipm_do (prog_branch_false by exact hcond_f)
  ipm exit
  rw [hidx_eq]
  have hassert :
      (pl.atomAddr dropStatesAtom.id + 68#64 + (BitVec.zeroExtend 64 b <<< 2) ==
        (if BitVec.ofNat 64 idx == 9#64 then pl.atomAddr dropStatesAtom.id + 240#64
        else if BitVec.ofNat 64 idx == 8#64 then pl.atomAddr dropStatesAtom.id + 596#64
        else if BitVec.ofNat 64 idx == 7#64 then pl.atomAddr dropStatesAtom.id + 396#64
        else if BitVec.ofNat 64 idx == 6#64 then pl.atomAddr dropStatesAtom.id + 484#64
        else if BitVec.ofNat 64 idx == 5#64 then pl.atomAddr dropStatesAtom.id + 428#64
        else if BitVec.ofNat 64 idx == 4#64 then pl.atomAddr dropStatesAtom.id + 144#64
        else if BitVec.ofNat 64 idx == 3#64 then pl.atomAddr dropStatesAtom.id + 68#64
        else if BitVec.ofNat 64 idx == 2#64 then pl.atomAddr dropStatesAtom.id + 312#64
        else if BitVec.ofNat 64 idx == 1#64 then pl.atomAddr dropStatesAtom.id + 68#64
        else pl.atomAddr dropStatesAtom.id + 264#64)) = true := by
    have hsel :
        (if BitVec.ofNat 64 idx == 9#64 then pl.atomAddr dropStatesAtom.id + 240#64
        else if BitVec.ofNat 64 idx == 8#64 then pl.atomAddr dropStatesAtom.id + 596#64
        else if BitVec.ofNat 64 idx == 7#64 then pl.atomAddr dropStatesAtom.id + 396#64
        else if BitVec.ofNat 64 idx == 6#64 then pl.atomAddr dropStatesAtom.id + 484#64
        else if BitVec.ofNat 64 idx == 5#64 then pl.atomAddr dropStatesAtom.id + 428#64
        else if BitVec.ofNat 64 idx == 4#64 then pl.atomAddr dropStatesAtom.id + 144#64
        else if BitVec.ofNat 64 idx == 3#64 then pl.atomAddr dropStatesAtom.id + 68#64
        else if BitVec.ofNat 64 idx == 2#64 then pl.atomAddr dropStatesAtom.id + 312#64
        else if BitVec.ofNat 64 idx == 1#64 then pl.atomAddr dropStatesAtom.id + 68#64
        else pl.atomAddr dropStatesAtom.id + 264#64) =
        pl.atomAddr dropStatesAtom.id +
          ([264#64, 68#64, 312#64, 68#64, 144#64, 428#64, 484#64, 396#64, 596#64, 240#64][idx]'(by omega)) := by
      interval_cases idx <;> rfl
    rw [hsel, ← harm_eq, BitVec.add_assoc]; exact beq_self_eq_true _
  ipm enter as [pers hctxH, htag, hk_tgt]
  ipm have hjt consuming hctxH by
    (show ctx ⊢ ptsTo ((ProofLib.Core.V5.progArch arm64V4Arch .erased stProg
        (stExt (F := F) m physAvail slotsAvail) {} (fun o _ => onExit o)).symAddr
        (stExt (F := F) m physAvail slotsAvail) 0 + BitVec.ofNat 64 idx) .discarded [b] from
      jt_byte_at hctx idx b hk hb)
  v5_ipm_do (prog_enter; prog_steps_block)
  ipm exit
  refine ProofLib.Core.V5.wpTerm_switch_erased
    (A := ProofLib.Core.V5.progArch arm64V4Arch .erased stProg
      (stExt (F := F) m physAvail slotsAvail) {} (fun o _ => onExit o))
    (idx := idx) (tgt := tgtBid) (argVars := [47]) (vals := [.int .w64 ptr]) ?_ ?_ ?_ ?_
  · dsimp only [ProofLib.V4.envGet, ProofLib.V4.Val.asNat, List.getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD]
    simp [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
  · dsimp only [HOrElse.hOrElse, OrElse.orElse]; rw [hsw]; rfl
  · rfl
  · ipm enter as [[pers hctxH, pers hjt], htag, hk_tgt]
    ipm goal apply hyp hk_tgt; ipm goal exact htag

set_option hygiene false in
local macro "v5_dispatch_jt " tagVal:term "," idx:num "," byteVal:term "," tgtBid:num : tactic =>
  `(tactic| (
    ipm goal apply by dispatch_b0_b1_jt (F := F) m hctx ab physAvail slotsAvail ptr $tagVal $idx $byteVal $tgtBid
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ipm goal split left []
    · ipm frame!
    ipm goal split left [htag]
    · ipm goal exact htag
    ipm intro htag))

private theorem abiCallOk_bupd_post {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec target : AtomSep.AbiSpec}
    (hneed : spec.stackNeed ≤ target.stackNeed)
    (hpre : ∀ rb, target.pre rb ⊢ spec.pre rb)
    (hpost : ∀ rb rb', spec.post rb rb' ⊢ |==> target.post rb rb')
    (hok : AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx target := by
  refine AbiCallOk.def_iff.mpr fun rb cap hsp hle => ?_
  refine AtomSep.Reaches.bupd_post (AtomSep.Reaches.conseq
    (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (hpre rb))))
    (fun _ => ?_)
    (AbiCallOk.def_iff.mp hok rb cap hsp (Nat.le_trans hneed hle)))
  refine Entails.trans ?_ (AtomSep.bupd_frame_l _ _)
  refine AtomSep.sepConj_mono_right _ (Entails.trans (AtomSep.sepExists_mono fun rb' => ?_) (AtomSep.bupd_sepExists _))
  refine Entails.trans (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
    (AtomSep.sepConj_mono_right _ (hpost rb rb')))) ?_
  let frame : SepProp := ⌜AtomSep.CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ AtomSep.regsOwn rb' ∗ AtomSep.StackBelow rb.sp cap
  exact Entails.trans (by dsimp only [frame]; sep_perm)
    (Entails.trans (AtomSep.bupd_frame_l frame (target.post rb rb'))
      (AtomSep.bupd_mono (by dsimp only [frame]; sep_perm)))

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
  have hExtSound : Arm64ExtSound onExit ctx (stExt (F := F) m physAvail slotsAvail)
      (stStackOf deallocSN) .sysv :=
    stExt_sound m physAvail slotsAvail deallocSN hpl hctx hdealloc
  have hLinked : ProofLib.Arm64.V5.Arm64ProgLinked onExit ctx stProg
      (stExt (F := F) m physAvail slotsAvail) (stStackOf deallocSN) .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) (by rfl) ?_
    intro envCtx hSymAddr _hCallsInd _hCC hCalls
    have hL := cliSpqrDropStates_lowerSoundWith onExit pl ctx envCtx (32 + deallocSN)
      (fun d => stStackOf deallocSN d.sym) hcode (atomVeneers_of_placement dropStatesAtom hpl)
      (by intro d hd; simp only [cliSpqrDropStates_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl <;> simp [stStackOf])
      (fun desc calleeCc sig spec hMem hCcLookup hSig hCall => by
        simp only [cliSpqrDropStates_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl
        · refine ⟨by dsimp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
          have hC := hCalls 2 1 calleeCc sig spec hCcLookup hSig hCall
          simpa [stExt, AtomSep.ObjLink.LinkPlacement.resolveTarget,
            AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero] using hC
        · refine ⟨by dsimp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
          have hC := hCalls 3 2 calleeCc sig spec hCcLookup hSig hCall
          dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
            AtomSep.ObjLink.LinkPlacement.targetBase]
          rw [show BitVec.ofInt 64 0 = 0#64 from rfl]; simp only [BitVec.add_zero]
          exact hC
        · refine ⟨by dsimp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
          have hC := hCalls 4 2 calleeCc sig spec hCcLookup hSig hCall
          dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
            AtomSep.ObjLink.LinkPlacement.targetBase]
          rw [show BitVec.ofInt 64 0 = 0#64 from rfl]; simp only [BitVec.add_zero]
          exact hC
        · refine ⟨by dsimp [AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget], ?_⟩
          have hC := hCalls 5 2 calleeCc sig spec hCcLookup hSig hCall
          dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
            AtomSep.ObjLink.LinkPlacement.targetBase]
          rw [show BitVec.ofInt 64 0 = 0#64 from rfl]; simp only [BitVec.add_zero]
          exact hC)
      (hDataRefs := by
          intro dr hMem
          simp only [cliSpqrDropStates_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl
          rw [hSymAddr]
          dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
            AtomSep.ObjLink.LinkPlacement.targetBase]
          rw [show BitVec.ofInt 64 0 = 0#64 from rfl]; simp only [BitVec.add_zero]; rfl)
      (hSyms := by
          intro sym hMem
          simp only [cliSpqrDropStates_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl
          rw [hSymAddr]
          dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
            AtomSep.ObjLink.LinkPlacement.targetBase]
          rw [show BitVec.ofInt 64 0 = 0#64 from rfl]; simp only [BitVec.add_zero]; rfl)
    have hEq64 : 32 + (32 + deallocSN) = 64 + deallocSN := by omega
    dsimp only [cliSpqrDropStates_hints] at hL
    rw [hEq64] at hL
    simpa [stMidFn, stStackOf, stExt, cliSpqrDropStates_hints] using hL
  refine abiCallOk_bupd_post
    (spec := {
      stackNeed := 64 + deallocSN
      pre := (dropGlueFixedSpec m.Heap ptr 0x3a0 (StatesOwn m.Block ptr .full st) physAvail slotsAvail (64 + deallocSN)).pre
      post := fun _ _ => |==> (ptsToUninit ptr 0x3a0 ∗ m.Heap physAvail slotsAvail) })
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  refine abiCallOk_of_wpProgCall_gpr (P := stProg) (ext := stExt (F := F) m physAvail slotsAvail)
    (tp := 0#64) (sym := 6) (ccId := 0) (nArgs := 1) (nRets := 0)
    (abiSpec := {
      stackNeed := 64 + deallocSN
      pre := (dropGlueFixedSpec m.Heap ptr 0x3a0 (StatesOwn m.Block ptr .full st) physAvail slotsAvail (64 + deallocSN)).pre
      post := fun _ _ => |==> (ptsToUninit ptr 0x3a0 ∗ m.Heap physAvail slotsAvail) })
    hLinked (by rfl) (by dsimp [stStackOf]; exact Nat.le_refl _)
    (fun xs => ⌜xs.getD 0 0#64 = ptr⌝ ∗ StatesOwn m.Block ptr .full st ∗ m.Heap physAvail slotsAvail)
    (fun _ _ => |==> (ptsToUninit ptr 0x3a0 ∗ m.Heap physAvail slotsAvail))
    (fun rb => by
      dsimp only [dropGlueFixedSpec, aapcs64GprVals, List.getD]
      ipm enter as [pure hx0, hown, hh]; ipm frame!)
    (fun _ _ => Entails.rfl)
    (fun xs hlen => ?_)
  rcases xs with _ | ⟨a0, _ | _⟩ <;> simp at hlen
  ipm enter as [pers hctxH, pure hx0, hown, hheap]
  simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hx0; subst a0
  cases st with
  | keysUnsampled s =>
    dsimp only [StatesOwn, UnchunkedKeysUnsampledOwn, AuthenticatorOwn]
    ipm have exists tail, [pure hp, htag, [pure _huc, [pure _h48, hrk, hmk], hep], htail] from hyp hown
    rcases hp with ⟨_, htlen⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ipm update hsrk consuming hrk by byteVecOwn_to_dropSlotReady m (ptr + 0x8#64) s.uc.auth.rootKey
    ipm update hsmk consuming hmk by byteVecOwn_to_dropSlotReady m (ptr + 0x20#64) s.uc.auth.macKey
    have htf := ptsTo_uninit_of_full (ptr + 0x40#64) tail; rw [htlen] at htf
    ipm update huTail consuming htail by htf
    ipm exit
    refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (P := stProg) (sym := 6) (mf := stMidFn) rfl rfl rfl fun ab _ => ?_
    ipm enter as [pers hctxH, [[[[hheap, htag], hep], hsrk], hsmk], huTail]
    dsimp only [stMidFn, ProofLib.V4.wpFnTerm, List.map]
    v5_dispatch_jt 2#64, 0, 0x31#8, 20
    ipm have hTagU consuming htag by ptsToU64_to_uninit ptr 2#64
    v5_states_slot hsrk, 0x8, 22, hu0
    ipm have exists cap_l, exists buf_l, exists len_l, [pure hp_l, hcap, hbuf, hlen, htail_l]
      consuming hsmk by dropSlotReady_open m.Block 1 (ptr + 0x20#64)
    rcases hp_l with ⟨_, hcap_l, _, hne_l⟩
    ipm have huEp consuming hep by ptsToU64_to_uninit (ptr + 0x38#64) s.uc.epoch
    by_cases hcz : cap_l = 0
    · subst hcz
      ipm ctx unfold [ite]; ipm ctx clear [htail_l]
      v5_ipm_do (prog_enter; prog_steps_block; prog_enter; prog_steps_block)
      ipm have hu1 consuming [hcap, hbuf, hlen] by vecHdr24_to_uninit (ptr + 0x20#64) 0#64 buf_l len_l
      dsimp only [stPost, ProofLib.Arm64.V4.Bridges.matchGprList]
      ipm have h0 consuming [hTagU, hu0] by bupd_uninit_merge ptr (ptr + 8#64) 8 24
      ipm have h1 consuming [h0, hu1] by bupd_uninit_merge ptr (ptr + 0x20#64) 32 24
      ipm have h2 consuming [h1, huEp] by bupd_uninit_merge ptr (ptr + 0x38#64) 56 8
      ipm update huAll consuming [h2, huTail] by bupd_uninit_merge_r ptr (ptr + 0x40#64) 0x40 0x360
      ipm update intro; ipm frame!
    · have hnz : (BitVec.ofNat 64 cap_l == 0#64) = false :=
        Bool.eq_false_iff.mpr fun h => hcz ((cap_ofNat64_eq_zero_iff hcap_l).mp h)
      have htail_eq :
          (if cap_l = 0 then emp else ptsToUninit buf_l (cap_l * 1) ∗ m.Block buf_l (cap_l * 1)) =
            (ptsToUninit buf_l cap_l ∗ m.Block buf_l cap_l) := by simp [hcz]
      ipm have [hubuf, hblk] consuming htail_l by Entails.of_eq htail_eq
      v5_ipm_do (prog_enter; prog_steps_block; prog_branch_false by exact hnz)
      v5_ipm_do (prog_enter; prog_steps_block)
      have hExtCall : (stExt (F := F) m physAvail slotsAvail).calls 2 1
          (deallocV4Spec m buf_l cap_l physAvail slotsAvail) :=
        Or.inl ⟨rfl, rfl, buf_l, cap_l, rfl⟩
      ipm have hu1 consuming [hcap, hbuf, hlen] by
        vecHdr24_to_uninit (ptr + 0x20#64) (BitVec.ofNat 64 cap_l) buf_l len_l
      ipm have h0 consuming [hTagU, hu0] by bupd_uninit_merge ptr (ptr + 8#64) 8 24
      ipm have h1 consuming [h0, hu1] by bupd_uninit_merge ptr (ptr + 0x20#64) 32 24
      ipm have h2 consuming [h1, huEp] by bupd_uninit_merge ptr (ptr + 0x38#64) 56 8
      ipm have hAll consuming [h2, huTail] by bupd_uninit_merge_r ptr (ptr + 0x40#64) 0x40 0x360
      ipm exit
      refine wpProgTerm_tailCall_ext_gpr0
        (xs := [buf_l, BitVec.ofNat 64 cap_l, 1#64])
        (F := |==> ptsToUninit ptr 0x3a0)
        rfl hExtCall rfl rfl ?_ ?_
      · dsimp only [List.getD]; sep_cancel; exact ⟨rfl, hne_l⟩
      · ipm enter as [hheap, hAll]
        dsimp only [stPost, ProofLib.Arm64.V4.Bridges.matchGprList]
        ipm update huAll from hyp hAll; ipm update intro; ipm frame!
  | keysSampled s =>
    dsimp only [StatesOwn, UnchunkedHeaderSentOwn, AuthenticatorOwn]
    ipm have exists tail, [pure hp, htag, henc, [pure _huc, [pure _ha, hrk, hmk], hek, hdk, hep], htail] from hyp hown
    rcases hp with ⟨_, htlen⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ipm update hs0 consuming hrk by byteVecOwn_to_dropSlotReady m (ptr + 0x198#64) s.uc.auth.rootKey
    ipm update hs1 consuming hmk by byteVecOwn_to_dropSlotReady m (ptr + 0x1b0#64) s.uc.auth.macKey
    ipm update hs2 consuming hek by byteVecOwn_to_dropSlotReady m (ptr + 0x1c8#64) s.uc.ek
    ipm update hs3 consuming hdk by byteVecOwn_to_dropSlotReady m (ptr + 0x1e0#64) s.uc.dk
    have htf := ptsTo_uninit_of_full (ptr + 0x200#64) tail; rw [htlen] at htf
    ipm update huTail consuming htail by htf
    ipm exit
    refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (P := stProg) (sym := 6) (mf := stMidFn) rfl rfl rfl fun ab _ => ?_
    ipm enter as [pers hctxH, [[[[[[[hheap, htag], henc], hep], hs0], hs1], hs2], hs3], huTail]
    dsimp only [stMidFn, ProofLib.V4.wpFnTerm, List.map]
    v5_dispatch_jt 3#64, 1, 0x00#8, 2
    ipm have huTag consuming htag by ptsToU64_to_uninit ptr 3#64
    ipm goal apply by finish_b2_enc4 (F := F) m ptr physAvail slotsAvail ab s.sending_hdr s.uc.epoch
    ipm frame!
  | headerSent s =>
    dsimp only [StatesOwn, ChunkedHeaderSentOwn, UnchunkedEkSentOwn, AuthenticatorOwn]
    ipm have exists tail, [pure hp, htag, [pure _hch, henc, [pure _huc, [pure _ha, hrk, hmk], hdk, hep], hdec], htail] from hyp hown
    rcases hp with ⟨_, htlen⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ipm update hs0 consuming hrk by byteVecOwn_to_dropSlotReady m (ptr + 0x198#64) s.uc.auth.rootKey
    ipm update hs1 consuming hmk by byteVecOwn_to_dropSlotReady m (ptr + 0x1b0#64) s.uc.auth.macKey
    ipm update hs2 consuming hdk by byteVecOwn_to_dropSlotReady m (ptr + 0x1c8#64) s.uc.dk
    have htf := ptsTo_uninit_of_full (ptr + 0x378#64) tail; rw [htlen] at htf
    ipm update huTail consuming htail by htf
    ipm exit
    refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (P := stProg) (sym := 6) (mf := stMidFn) rfl rfl rfl fun ab _ => ?_
    ipm enter as [pers hctxH, [[[[[[[hheap, htag], henc], hep], hdec], hs0], hs1], hs2], huTail]
    dsimp only [stMidFn, ProofLib.V4.wpFnTerm, List.map]
    v5_dispatch_jt 4#64, 2, 0x3d#8, 24
    ipm have huTag consuming htag by ptsToU64_to_uninit ptr 4#64
    ipm goal apply by finish_b24_hdr_sent (F := F) m ptr physAvail slotsAvail ab
      s.sending_ek s.receiving_ct1 s.uc.epoch
    ipm frame!
  | ct1Received s =>
    dsimp only [StatesOwn, ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn, AuthenticatorOwn]
    ipm have exists tail, [pure hp, htag, [pure _hch, henc, pure _huc, [pure _ha, hrk, hmk], hdk, hct1, hep], htail] from hyp hown
    rcases hp with ⟨_, htlen⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ipm update hs0 consuming hrk by byteVecOwn_to_dropSlotReady m (ptr + 0x198#64) s.uc.auth.rootKey
    ipm update hs1 consuming hmk by byteVecOwn_to_dropSlotReady m (ptr + 0x1b0#64) s.uc.auth.macKey
    ipm update hs2 consuming hdk by byteVecOwn_to_dropSlotReady m (ptr + 0x1c8#64) s.uc.dk
    ipm update hs3 consuming hct1 by byteVecOwn_to_dropSlotReady m (ptr + 0x1e0#64) s.uc.ct1
    have htf := ptsTo_uninit_of_full (ptr + 0x200#64) tail; rw [htlen] at htf
    ipm update huTail consuming htail by htf
    ipm exit
    refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (P := stProg) (sym := 6) (mf := stMidFn) rfl rfl rfl fun ab _ => ?_
    ipm enter as [pers hctxH, [[[[[[[hheap, htag], henc], hep], hs0], hs1], hs2], hs3], huTail]
    dsimp only [stMidFn, ProofLib.V4.wpFnTerm, List.map]
    v5_dispatch_jt 5#64, 3, 0x00#8, 2
    ipm have huTag consuming htag by ptsToU64_to_uninit ptr 5#64
    ipm goal apply by finish_b2_enc4 (F := F) m ptr physAvail slotsAvail ab s.sending_ek s.uc.epoch
    ipm frame!
  | ekSentCt1Received s =>
    dsimp only [StatesOwn, ChunkedEkSentCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn, AuthenticatorOwn]
    ipm have exists tail, [pure hp, htag, [pure _hch, [pure _huc, [pure _ha, hrk, hmk], hdk, hct1, hep], hdec], htail] from hyp hown
    rcases hp with ⟨_, htlen⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ipm update hs0 consuming hrk by byteVecOwn_to_dropSlotReady m (ptr + 8#64) s.uc.auth.rootKey
    ipm update hs1 consuming hmk by byteVecOwn_to_dropSlotReady m (ptr + 0x20#64) s.uc.auth.macKey
    ipm update hs2 consuming hdk by byteVecOwn_to_dropSlotReady m (ptr + 0x38#64) s.uc.dk
    ipm update hs3 consuming hct1 by byteVecOwn_to_dropSlotReady m (ptr + 0x50#64) s.uc.ct1
    have htf := ptsTo_uninit_of_full (ptr + 0x200#64) tail; rw [htlen] at htf
    ipm update huTail consuming htail by htf
    ipm exit
    refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (P := stProg) (sym := 6) (mf := stMidFn) rfl rfl rfl fun ab _ => ?_
    ipm enter as [pers hctxH, [[[[[[[hheap, htag], hep], hdec], hs0], hs1], hs2], hs3], huTail]
    dsimp only [stMidFn, ProofLib.V4.wpFnTerm, List.map]
    v5_dispatch_jt 6#64, 4, 0x13#8, 10
    ipm have huTag consuming htag by ptsToU64_to_uninit ptr 6#64
    ipm goal apply by finish_b10_ek_sent_ct1 (F := F) m ptr physAvail slotsAvail ab s.receiving_ct2 s.uc.epoch
    ipm frame!
  | noHeaderReceived s =>
    dsimp only [StatesOwn, UnchunkedNoHeaderReceivedOwn, AuthenticatorOwn]
    ipm have exists tail, [pure hp, htag, [pure _huc, [pure _ha, hrk, hmk], hep], hdec, htail] from hyp hown
    rcases hp with ⟨_, htlen⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ipm update hs0 consuming hrk by byteVecOwn_to_dropSlotReady m (ptr + 8#64) s.uc.auth.rootKey
    ipm update hs1 consuming hmk by byteVecOwn_to_dropSlotReady m (ptr + 0x20#64) s.uc.auth.macKey
    have htf := ptsTo_uninit_of_full (ptr + 0x1d0#64) tail; rw [htlen] at htf
    ipm update huTail consuming htail by htf
    ipm exit
    refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (P := stProg) (sym := 6) (mf := stMidFn) rfl rfl rfl fun ab _ => ?_
    ipm enter as [pers hctxH, [[[[[hheap, htag], hep], hdec], hs0], hs1], huTail]
    dsimp only [stMidFn, ProofLib.V4.wpFnTerm, List.map]
    v5_dispatch_jt 7#64, 5, 0x5a#8, 32
    ipm have huTag consuming htag by ptsToU64_to_uninit ptr 7#64
    ipm goal apply by finish_b32_no_hdr_recv (F := F) m ptr physAvail slotsAvail ab s.receiving_hdr s.uc.epoch
    ipm frame!
  | headerReceived s =>
    dsimp only [StatesOwn, UnchunkedHeaderReceivedOwn, AuthenticatorOwn]
    ipm have exists tail, [pure hp, htag, [pure _huc, [pure _ha, hrk, hmk], hhdr, hep], hdec, htail] from hyp hown
    rcases hp with ⟨_, htlen⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ipm update hs0 consuming hrk by byteVecOwn_to_dropSlotReady m (ptr + 8#64) s.uc.auth.rootKey
    ipm update hs1 consuming hmk by byteVecOwn_to_dropSlotReady m (ptr + 0x20#64) s.uc.auth.macKey
    ipm update hs2 consuming hhdr by byteVecOwn_to_dropSlotReady m (ptr + 0x38#64) s.uc.hdr
    have htf := ptsTo_uninit_of_full (ptr + 0x1e8#64) tail; rw [htlen] at htf
    ipm update huTail consuming htail by htf
    ipm exit
    refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (P := stProg) (sym := 6) (mf := stMidFn) rfl rfl rfl fun ab _ => ?_
    ipm enter as [pers hctxH, [[[[[[hheap, htag], hep], hdec], hs0], hs1], hs2], huTail]
    dsimp only [stMidFn, ProofLib.V4.wpFnTerm, List.map]
    v5_dispatch_jt 8#64, 6, 0x68#8, 37
    ipm have huTag consuming htag by ptsToU64_to_uninit ptr 8#64
    ipm goal apply by finish_b37_hdr_recv (F := F) m ptr physAvail slotsAvail ab s.receiving_ek s.uc.epoch
    ipm frame!
  | ct1Sampled s =>
    dsimp only [StatesOwn]
    ipm have [pure _hbnd, henc, huc, hdec] from hyp hown
    ipm exit
    refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (P := stProg) (sym := 6) (mf := stMidFn) rfl rfl rfl fun ab _ => ?_
    ipm enter as [pers hctxH, [[hheap, henc], huc], hdec]
    dsimp only [stMidFn, ProofLib.V4.wpFnTerm, List.map]
    ipm goal apply by ipm_cut_step
      ((PolyEncoderTag64Own m.Block ptr .full s.sending_ct1) -∗ stWP 31) _
    ipm goal split left [henc]
    · ipm intro hk31
      ipm have exists tag, [pure htag, htagP, hrepack] consuming henc by
        polyEncoderTag64_peek m.Block ptr s.sending_ct1
      rcases htag with rfl | rfl
      · ipm goal apply by dispatch_b0_b1_jt (F := F) m hctx ab physAvail slotsAvail ptr 0#64 7 0x52#8 31
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ipm goal split left []
        · ipm frame!
        ipm goal split left [htagP]
        · ipm goal exact htagP
        ipm intro htagP'
        ipm goal apply hyp hk31; ipm goal apply hyp hrepack; ipm goal exact htagP'
      · ipm goal apply by dispatch_b0_b1_jt (F := F) m hctx ab physAvail slotsAvail ptr 1#64 7 0x52#8 31
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ipm goal split left []
        · ipm frame!
        ipm goal split left [htagP]
        · ipm goal exact htagP
        ipm intro htagP'
        ipm goal apply hyp hk31; ipm goal apply hyp hrepack; ipm goal exact htagP'
    ipm intro henc
    v5_ipm_do (prog_enter; prog_steps_block)
    have hExtUc : (stExt (F := F) m physAvail slotsAvail).calls 4 2
        (dropGlueV4Spec m (ptr + 0x190#64) 0x80 (UnchunkedCt1SentOwn m.Block (ptr + 0x190#64) .full s.uc)
          physAvail slotsAvail) :=
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ptr + 0x190#64, s.uc, rfl⟩))
    ipm exit
    refine wpProgOps_call_ext_gpr0
      (xs := [ptr + 0x190#64])
      (F := PolyEncoderTag64Own m.Block ptr .full s.sending_ct1 ∗
            PolyDecoderOwn m.Block (ptr + 0x210#64) .full s.receiving_ek)
      rfl hExtUc rfl rfl ?_ ?_
    · ipm enter as [pers _hp, [[[hheap, huc], hdec], henc]]
      dsimp only [List.getD]; ipm frame!
    · ipm enter as [[huUc, hheap], henc, hdec]
      v5_ipm_do prog_steps_block
      have hExtEnc : (stExt (F := F) m physAvail slotsAvail).calls 5 2
          (dropGlueV4Spec m ptr 0x190 (PolyEncoderTag64Own m.Block ptr .full s.sending_ct1)
            physAvail slotsAvail) :=
        Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inr ⟨ptr, s.sending_ct1, rfl⟩⟩))
      ipm exit
      refine wpProgOps_call_ext_gpr0
        (xs := [ptr])
        (F := ptsToUninit (ptr + 0x190#64) 0x80 ∗
              PolyDecoderOwn m.Block (ptr + 0x210#64) .full s.receiving_ek)
        rfl hExtEnc rfl rfl ?_ ?_
      · ipm enter as [pers _hp, [[[huUc, hheap], henc], hdec]]
        dsimp only [List.getD]; ipm frame!
      · ipm enter as [[huEnc, hheap], huUc, hdec]
        v5_ipm_do prog_steps_block
        have hExtDec : (stExt (F := F) m physAvail slotsAvail).calls 3 2
            (dropGlueV4Spec m (ptr + 0x210#64) 0x190
              (PolyDecoderOwn m.Block (ptr + 0x210#64) .full s.receiving_ek) physAvail slotsAvail) :=
          Or.inr (Or.inl ⟨rfl, rfl, ptr + 0x210#64, s.receiving_ek, rfl⟩)
        ipm exit
        refine wpProgTerm_tailCall_ext_gpr0
          (xs := [ptr + 0x210#64])
          (F := ptsToUninit ptr 0x190 ∗ ptsToUninit (ptr + 0x190#64) 0x80)
          rfl hExtDec rfl rfl ?_ ?_
        · ipm enter as [pers _hp, [[[huEnc, hheap], huUc], hdec]]
          dsimp only [List.getD]; ipm frame!
        · ipm enter as [[huDec, hheap], huEnc, huUc]
          dsimp only [stPost, ProofLib.Arm64.V4.Bridges.matchGprList]
          ipm have h0 consuming [huEnc, huUc] by ptsToUninit_merge (addr := ptr) (m := 0x190) (n := 0x80)
          ipm have huAll consuming [h0, huDec] by ptsToUninit_merge (addr := ptr) (m := 0x210) (n := 0x190)
          ipm update intro; ipm frame!
  | ekReceivedCt1Sampled s =>
    dsimp only [StatesOwn, ChunkedEkReceivedCt1SampledOwn, UnchunkedCt1SentEkReceivedOwn,
      AuthenticatorOwn]
    ipm have exists tail, [pure hp, htag, [pure _hch, henc, pure _huc, [pure _ha, hrk, hmk], hes, hek, hct1, hep], htail] from hyp hown
    rcases hp with ⟨_, htlen⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ipm update hs0 consuming hrk by byteVecOwn_to_dropSlotReady m (ptr + 0x198#64) s.uc.auth.rootKey
    ipm update hs1 consuming hmk by byteVecOwn_to_dropSlotReady m (ptr + 0x1b0#64) s.uc.auth.macKey
    ipm update hs2 consuming hes by byteVecOwn_to_dropSlotReady m (ptr + 0x1c8#64) s.uc.es
    ipm update hs3 consuming hek by byteVecOwn_to_dropSlotReady m (ptr + 0x1e0#64) s.uc.ek
    ipm update hs4 consuming hct1 by byteVecOwn_to_dropSlotReady m (ptr + 0x1f8#64) s.uc.ct1
    have htf := ptsTo_uninit_of_full (ptr + 0x218#64) tail; rw [htlen] at htf
    ipm update huTail consuming htail by htf
    ipm exit
    refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (P := stProg) (sym := 6) (mf := stMidFn) rfl rfl rfl fun ab _ => ?_
    ipm enter as [pers hctxH, [[[[[[[[hheap, htag], henc], hep], hs0], hs1], hs2], hs3], hs4], huTail]
    dsimp only [stMidFn, ProofLib.V4.wpFnTerm, List.map]
    v5_dispatch_jt 10#64, 8, 0x84#8, 48
    ipm have huTag consuming htag by ptsToU64_to_uninit ptr 10#64
    ipm goal apply by finish_b48_ek_recv_ct1 (F := F) m ptr physAvail slotsAvail ab s.sending_ct1 s.uc.epoch
    ipm frame!
  | ct1Acknowledged s =>
    dsimp only [StatesOwn]
    ipm have exists tail, [pure hp, htag, huc, hdec, htail] from hyp hown
    rcases hp with ⟨_, htlen⟩
    have htf := ptsTo_uninit_of_full (ptr + 0x218#64) tail; rw [htlen] at htf
    ipm update huTail consuming htail by htf
    ipm exit
    refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (P := stProg) (sym := 6) (mf := stMidFn) rfl rfl rfl fun ab _ => ?_
    ipm enter as [pers hctxH, [[[hheap, htag], huc], hdec], huTail]
    dsimp only [stMidFn, ProofLib.V4.wpFnTerm, List.map]
    v5_dispatch_jt 11#64, 9, 0x2b#8, 19
    ipm have hTagU consuming htag by ptsToU64_to_uninit ptr 11#64
    v5_ipm_do (prog_enter; prog_steps_block)
    have hExtUc : (stExt (F := F) m physAvail slotsAvail).calls 4 2
        (dropGlueV4Spec m (ptr + 8#64) 0x80 (UnchunkedCt1SentOwn m.Block (ptr + 8#64) .full s.uc)
          physAvail slotsAvail) :=
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ptr + 8#64, s.uc, rfl⟩))
    ipm exit
    refine wpProgOps_call_ext_gpr0
      (xs := [ptr + 8#64])
      (F := (|==> ptsToUninit ptr 8) ∗ PolyDecoderOwn m.Block (ptr + 0x88#64) .full s.receiving_ek ∗
            ptsToUninit (ptr + 0x218#64) 392)
      rfl hExtUc rfl rfl ?_ ?_
    · ipm enter as [pers _hp, [[[[hheap, huc], hdec], huTail], hTagU]]
      dsimp only [List.getD]; ipm frame!
    · ipm enter as [[huUc, hheap], hTagU, hdec, huTail]
      v5_ipm_do prog_steps_block
      have hExtDec : (stExt (F := F) m physAvail slotsAvail).calls 3 2
          (dropGlueV4Spec m (ptr + 0x88#64) 0x190
            (PolyDecoderOwn m.Block (ptr + 0x88#64) .full s.receiving_ek) physAvail slotsAvail) :=
        Or.inr (Or.inl ⟨rfl, rfl, ptr + 0x88#64, s.receiving_ek, rfl⟩)
      ipm exit
      refine wpProgTerm_tailCall_ext_gpr0
        (xs := [ptr + 0x88#64])
        (F := (|==> ptsToUninit ptr 8) ∗ ptsToUninit (ptr + 8#64) 0x80 ∗ ptsToUninit (ptr + 0x218#64) 392)
        rfl hExtDec rfl rfl ?_ ?_
      · ipm enter as [pers _hp, [[[[huUc, hheap], hTagU], hdec], huTail]]
        dsimp only [List.getD]; ipm frame!
      · ipm enter as [[huDec, hheap], hTagU, huUc, huTail]
        dsimp only [stPost, ProofLib.Arm64.V4.Bridges.matchGprList]
        ipm update huTag from hyp hTagU
        ipm have h0 consuming [huTag, huUc] by ptsToUninit_merge (addr := ptr) (m := 8) (n := 0x80)
        ipm have h1 consuming [h0, huDec] by ptsToUninit_merge (addr := ptr) (m := 0x88) (n := 0x190)
        ipm have huAll consuming [h1, huTail] by ptsToUninit_merge (addr := ptr) (m := 0x218) (n := 392)
        ipm update intro; ipm frame!
  | ct2Sampled s =>
    dsimp only [StatesOwn, ChunkedCt2SampledOwn, UnchunkedCt2SentOwn, AuthenticatorOwn]
    ipm have exists tail, [pure hp, htag, [pure _hch, henc, pure _huc, [pure _ha, hrk, hmk], hep], htail] from hyp hown
    rcases hp with ⟨_, htlen⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ipm update hs0 consuming hrk by byteVecOwn_to_dropSlotReady m (ptr + 0x198#64) s.uc.auth.rootKey
    ipm update hs1 consuming hmk by byteVecOwn_to_dropSlotReady m (ptr + 0x1b0#64) s.uc.auth.macKey
    have htf := ptsTo_uninit_of_full (ptr + 0x1d0#64) tail; rw [htlen] at htf
    ipm update huTail consuming htail by htf
    ipm exit
    refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (P := stProg) (sym := 6) (mf := stMidFn) rfl rfl rfl fun ab _ => ?_
    ipm enter as [pers hctxH, [[[[[hheap, htag], henc], hep], hs0], hs1], huTail]
    dsimp only [stMidFn, ProofLib.V4.wpFnTerm, List.map]
    v5_ipm_do (prog_enter; prog_steps_block)
    ipm have huTag consuming htag by ptsToU64_to_uninit ptr 12#64
    ipm goal apply by finish_b44_ct2_sampled (F := F) m ptr physAvail slotsAvail ab (s.sending_ct2 : PolyEncoder) s.uc.epoch
    ipm frame!

end LibsignalBinary.Proofs.Cli.SpqrSendDropStates
