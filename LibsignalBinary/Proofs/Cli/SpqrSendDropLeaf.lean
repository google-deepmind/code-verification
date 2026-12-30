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
import LibsignalBinary.Proofs.Cli.SpqrSendDefs
import GeneratedLean.VDec.CliV5SpqrDropSliceChainEpochDecomp
import GeneratedLean.VDec.CliV5SpqrDropUcCt1SentDecomp
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `libsignal_cli_ratchet` `[ChainEpoch]` & `unchunked::Ct1Sent` Drop Glues (`Cli.SpqrSendDropLeaf`)

Verifies `drop_slice_chain_epoch_fixed_ok`, `drop_slice_chain_epoch_empty_ok`, and
`drop_unchunked_ct1_sent_fixed_ok` via ProofLib V5 (`MidProg`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails emp ptsToU64 ptsToUninit
  emp_sepConj ptsToUninit_zero
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.IPM (ptsToU64_to_uninit ptsToUninit_merge)
open ProofLib.V4 (Val CallConvTable V4CallSpec wpBlockTerm)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx FrameChunksAbLayout aapcs64CallConv arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec callConvToCallSig?_aapcs64C)
open ProofLib.Core.V5 (MidProg progArch wpProgCall_enter)
open ProofLib.Arm64.V5 (
  Arm64ExtSound arm64ProgLinked_empty arm64ProgLinked_add abiCallOk_of_wpProgCall_gpr
  fnSpecAt_of_abiCallOk_gpr wpProgOps_call_ext_gpr0 wpProgTerm_tailCall_ext_gpr0
  aapcs64GprVals
)
open CryptoGames.LibsignalSession (ShaCompress)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (ChainEpoch ChainEpochDirection spqrAuthApi)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  dropSliceChainEpochAtom dropUnchunkedCt1SentAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  ChainEpochDirOwn ChainEpochOwn ChainEpochSliceOwn AuthenticatorOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (UnchunkedCt1SentOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (
  DeallocOk freeBlockNoRefundSpec dealloc_no_refund_ok
  dropGlueFixedSpec dropSliceChainEpochFixedSpec dropSliceChainEpochEmptySpec
  atomVeneers_of_placement DropSlotReady DropSliceReady
  byteVecOwn_to_dropSlotReady bvec5_to_slice ipm_cut_step dropSlotReady_open
  dropSliceReady_cons dropSliceReady_cons_at vecHdr24_to_uninit
  pair_u32_pad4_to_uninit8 cap_ofNat64_eq_zero_iff ofNat64_sub_one
)
open GeneratedLean.VDec.CliV5SpqrDropSliceChainEpochDecomp (
  cliSpqrDropSliceChainEpoch_ccTable cliSpqrDropSliceChainEpoch_hints
  cliSpqrDropSliceChainEpoch_l2 cliSpqrDropSliceChainEpoch_lowerSoundWith
)
open GeneratedLean.VDec.CliV5SpqrDropUcCt1SentDecomp (
  cliSpqrDropUcCt1Sent_ccTable cliSpqrDropUcCt1Sent_hints
  cliSpqrDropUcCt1Sent_l2 cliSpqrDropUcCt1Sent_lowerSoundWith
)

/-! ## 0. Shared V5 `__rust_dealloc` External Environment & Deferred-Reclaim Helpers -/

private def deallocV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    V4CallSpec SepProp :=
  mkV4GprSpec 1 3 0
    (fun xs =>
      ⌜xs.getD 0 0#64 = ptr ∧ ptr ≠ 0#64⌝ ∗
      ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap physAvail slotsAvail)
    (fun _ _ => m.Heap physAvail slotsAvail)

private def deallocEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (entryAddr : BitVec 64)
    (ccTable : CallConvTable Arm64Loc) (physAvail slotsAvail : Nat) : Arm64EnvCtx :=
  { symAddr := fun s => if s == 0 then pl.symAddr rustDeallocSym else entryAddr
    calls := fun sym cc spec =>
      sym = 0 ∧ cc = 1 ∧ ∃ (ptr : BitVec 64) (req : Nat),
        spec = deallocV4Spec m ptr req physAvail slotsAvail
    callsInd := fun _ _ _ => False
    callConvs := ccTable }

private theorem deallocEnv_extSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (entryAddr : BitVec 64)
    (ccTable : CallConvTable Arm64Loc) (physAvail slotsAvail deallocSN : Nat)
    (hcc1 : ccTable.lookup 1 = some (aapcs64CallConv 3 0 0 0 false))
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    Arm64ExtSound onExit ctx (deallocEnv m entryAddr ccTable physAvail slotsAvail)
      (fun s => if s == 0 then deallocSN else 32 + deallocSN) .sysv := by
  intro sym ccId cc sig spec hcall hcc hsig
  rcases hcall with ⟨rfl, rfl, ptr, req, rfl⟩
  dsimp only [deallocEnv] at hcc ⊢
  rw [hcc1] at hcc; injection hcc with hcc; subst hcc
  simp only [BEq.rfl, ↓reduceIte] at hsig ⊢
  rw [callConvToCallSig?_aapcs64C 3 0 deallocSN .sysv (by decide) (by decide)] at hsig
  injection hsig with hsig; subst hsig
  exact fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 3) (nRets := 0) (stackNeed := deallocSN)
    (Nat.le_refl _)
    (fun rb => by
      dsimp only [freeBlockNoRefundSpec, aapcs64GprVals, List.getD]
      ipm enter as [pure hp, hu, hb, hh]
      rcases hp with ⟨hx0, hne⟩
      ipm frame!
      exact ⟨hx0, hne⟩)
    (fun _ _ => by dsimp only [freeBlockNoRefundSpec]; exact Entails.rfl)
    (dealloc_no_refund_ok m ptr req physAvail slotsAvail deallocSN hdealloc)
    (by decide) (by decide)

private theorem bupd_uninit_merge (addr : BitVec 64) (n1 n2 : Nat) :
    ((|==> ptsToUninit addr n1) ∗ (|==> ptsToUninit (addr + BitVec.ofNat 64 n1) n2)) ⊢
      |==> ptsToUninit addr (n1 + n2) := by
  ipm enter as [h1, h2]
  ipm update hu1 from hyp h1
  ipm update hu2 from hyp h2
  ipm have hall consuming [hu1, hu2] by ptsToUninit_merge (addr := addr) (m := n1) (n := n2)
  ipm update intro; ipm frame!

private theorem bupd_uninit_merge_r (addr : BitVec 64) (n1 n2 : Nat) :
    ((|==> ptsToUninit addr n1) ∗ ptsToUninit (addr + BitVec.ofNat 64 n1) n2) ⊢
      |==> ptsToUninit addr (n1 + n2) := by
  ipm enter as [h1, hu2]
  ipm update hu1 from hyp h1
  ipm have hall consuming [hu1, hu2] by ptsToUninit_merge (addr := addr) (m := n1) (n := n2)
  ipm update intro; ipm frame!

/-! ## 1. `drop_in_place<[spqr::chain::ChainEpoch]>` (`dropSliceChainEpochAtom`) -/

private def ChainEpochSlots (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) : SepProp :=
  DropSlotReady block 1 p ∗ DropSlotReady block 1 (p + 24#64) ∗ ptsToUninit (p + 48#64) 8 ∗
    DropSlotReady block 1 (p + 56#64) ∗ DropSlotReady block 1 (p + 80#64) ∗
    ptsToUninit (p + 104#64) 8

private def ChainEpochSliceSlots (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) :
    Nat → SepProp
  | 0 => emp
  | n + 1 => ChainEpochSlots block p ∗ ChainEpochSliceSlots block (p + 112#64) n

private theorem chainEpochDir_to_dropSlots {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (p : BitVec 64) (ced : ChainEpochDirection) :
    ChainEpochDirOwn m.Block p .full ced ⊢
      |==> (DropSlotReady m.Block 1 p ∗ DropSlotReady m.Block 1 (p + 0x18#64) ∗
        ptsToUninit (p + 0x30#64) 8) := by
  ipm enter as hdir
  dsimp only [ChainEpochDirOwn]
  ipm have exists pad, [pure hp, h0, h1, hctr, hpadP] from hyp hdir
  rcases hp with ⟨_, hpad⟩
  ipm update hs0 consuming h0 by byteVecOwn_to_dropSlotReady m p ced.next
  ipm update hs1 consuming h1 by byteVecOwn_to_dropSlotReady m (p + 0x18#64) ced.prev.data
  have h2 := pair_u32_pad4_to_uninit8 (p + 0x30#64) ced.ctr pad hpad
  rw [show (p + 0x30#64) + 4#64 = p + 0x34#64 by bv_omega] at h2
  ipm update hu8 consuming [hctr, hpadP] by h2
  ipm update intro; ipm frame!

private theorem chainEpochSlice_to_slots {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    ∀ (p : BitVec 64) (es : List ChainEpoch),
      ChainEpochSliceOwn m.Block p .full es ⊢ |==> ChainEpochSliceSlots m.Block p es.length
  | _, [] => by
    dsimp only [ChainEpochSliceOwn, ChainEpochSliceSlots, List.length_nil]
    ipm enter as _; ipm update intro; ipm frame!
  | p, e :: rest => by
    ipm enter as h
    dsimp only [ChainEpochSliceOwn, ChainEpochOwn, List.length_cons, ChainEpochSliceSlots,
      ChainEpochSlots]
    ipm have [[pure _, hsend, hrecv], hrest] from hyp h
    ipm update [hs0, hs1, hu0] consuming hsend by chainEpochDir_to_dropSlots m p e.send
    ipm update [hs2, hs3, hu1] consuming hrecv by chainEpochDir_to_dropSlots m (p + 0x38#64) e.recv
    rw [show (p + 0x38#64) + 0x18#64 = p + 80#64 by bv_omega,
        show (p + 0x38#64) + 0x30#64 = p + 104#64 by bv_omega]
    ipm update hrest' consuming hrest by chainEpochSlice_to_slots m (p + 0x70#64) rest
    ipm update intro; ipm frame!

private def ceMidFn : ProofLib.Core.V5.MidFn :=
  { fn := cliSpqrDropSliceChainEpoch_l2
    cc := 0
    abPred := FrameChunksAbLayout 32 cliSpqrDropSliceChainEpoch_hints.chunks }

private def ceProg : MidProg :=
  MidProg.add MidProg.empty 1 ceMidFn

private def ceExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) : Arm64EnvCtx :=
  deallocEnv m (pl.atomAddr dropSliceChainEpochAtom.id)
    cliSpqrDropSliceChainEpoch_ccTable physAvail slotsAvail

set_option hygiene false in
local macro "ceWP " bid:term:max args:term:max : term =>
  `(wpBlockTerm
      (progArch arm64V4Arch .erased ceProg (ceExt m physAvail slotsAvail)
        { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (ceExt m physAvail slotsAvail) { tlsBase := 0#64 }
      cliSpqrDropSliceChainEpoch_l2 ab post post
      (fun o _ => onExit o) $bid $args)

set_option hygiene false in
local macro "v5_drop_slot1 " hsl:ident "," slotAddr:term "," hbuOut:ipmPat "," nextGoal:term :
    tactic =>
  `(tactic| (
    ipm goal apply by ipm_cut_step
      (((|==> ptsToUninit $slotAddr 24) ∗ m.Heap physAvail slotsAvail) -∗ $nextGoal) _
    ipm goal split left [$hsl, hheap]
    · ipm intro hk_slot
      ipm have exists cap, exists buf, exists lenW, [pure hp, hcap, hbuf, hlen, htail]
        consuming $hsl by dropSlotReady_open m.Block 1 $slotAddr
      rcases hp with ⟨_, hcap63, _, hne⟩
      by_cases hcz : cap = 0
      · subst hcz
        ipm ctx unfold [ite]
        ipm ctx clear [htail]
        v5_ipm_do prog_steps_block
        ipm have hbu consuming [hcap, hbuf, hlen] by vecHdr24_to_uninit $slotAddr 0#64 buf lenW
        ipm goal apply hyp hk_slot; ipm frame!
      · have hnz : (BitVec.ofNat 64 cap == 0#64) = false :=
          Bool.eq_false_iff.mpr fun h => hcz ((cap_ofNat64_eq_zero_iff hcap63).mp h)
        have htail_eq :
            (if cap = 0 then emp else ptsToUninit buf (cap * 1) ∗ m.Block buf (cap * 1)) =
              (ptsToUninit buf cap ∗ m.Block buf cap) := by
          simp [hcz]
        ipm have [hubuf, hblk] consuming htail by Entails.of_eq htail_eq
        v5_ipm_do (prog_steps_block; prog_branch_false by exact hnz)
        v5_ipm_do (prog_enter; prog_steps_block)
        have hExtCall : ext.calls 0 1 (deallocV4Spec m buf cap physAvail slotsAvail) :=
          ⟨rfl, rfl, buf, cap, rfl⟩
        ipm exit
        refine wpProgOps_call_ext_gpr0
          (xs := [buf, BitVec.ofNat 64 cap, 1#64])
          (F := ptsToU64 $slotAddr .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 ($slotAddr + 8#64) .full buf ∗
            ptsToU64 ($slotAddr + 16#64) .full lenW ∗
            (((|==> ptsToUninit $slotAddr 24) ∗ m.Heap physAvail slotsAvail) -∗ $nextGoal))
          rfl hExtCall rfl rfl ?_ ?_
        · ipm enter; ipm ctx norm; ipm frame!
        · ipm enter as [hheap, hcap, hbuf, hlen, hk_slot]
          dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList]
          ipm have hbu consuming [hcap, hbuf, hlen] by
            vecHdr24_to_uninit $slotAddr (BitVec.ofNat 64 cap) buf lenW
          ipm goal apply hyp hk_slot; ipm frame!
    ipm intro [$hbuOut, hheap]))

private theorem drop_ce_one_elem {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp)
    (elemPtr lenWord : BitVec 64) :
    (ChainEpochSlots m.Block elemPtr ∗ m.Heap physAvail slotsAvail ∗
      (((|==> ptsToUninit elemPtr 112) ∗ m.Heap physAvail slotsAvail) -∗
        ceWP 2 [.int .w64 lenWord, .int .w64 (elemPtr + 0x38#64)])) ⊢
    ceWP 3 [.int .w64 lenWord, .int .w64 (elemPtr + 0x38#64)] := by
  let ext := ceExt m physAvail slotsAvail
  ipm enter as [hce, hheap, hk]
  dsimp only [ChainEpochSlots]
  ipm have [hs0, hs1, hu0, hs2, hs3, hu1] from hyp hce
  v5_drop_slot1 hs0, elemPtr, hb0, (ceWP 5 [.int .w64 lenWord, .int .w64 (elemPtr + 0x38#64)])
  v5_drop_slot1 hs1, (elemPtr + 24#64), hb1,
    (ceWP 7 [.int .w64 lenWord, .int .w64 (elemPtr + 0x38#64)])
  v5_drop_slot1 hs2, (elemPtr + 56#64), hb2,
    (ceWP 9 [.int .w64 lenWord, .int .w64 (elemPtr + 0x38#64)])
  v5_drop_slot1 hs3, (elemPtr + 80#64), hb3,
    (ceWP 2 [.int .w64 lenWord, .int .w64 (elemPtr + 0x38#64)])
  ipm have hm1 consuming [hb0, hb1] by bupd_uninit_merge elemPtr 24 24
  ipm have hm2 consuming [hm1, hu0] by bupd_uninit_merge_r elemPtr 48 8
  ipm have hm3 consuming [hm2, hb2] by bupd_uninit_merge elemPtr 56 24
  ipm have hm4 consuming [hm3, hb3] by bupd_uninit_merge elemPtr 80 24
  ipm have hm5 consuming [hm4, hu1] by bupd_uninit_merge_r elemPtr 104 8
  ipm goal apply hyp hk; ipm frame!

private theorem drop_ce_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp)
    (rest : Nat) (elemPtr : BitVec 64)
    (hlen : rest + 1 < 2 ^ 63) (hbnd : elemPtr.toNat + (rest + 1) * 112 ≤ 2 ^ 64) :
    (ChainEpochSlots m.Block elemPtr ∗
      ChainEpochSliceSlots m.Block (elemPtr + 112#64) rest ∗ m.Heap physAvail slotsAvail ∗
      (((|==> ptsToUninit elemPtr ((rest + 1) * 112)) ∗ m.Heap physAvail slotsAvail) -∗
        post [])) ⊢
    ceWP 3 [.int .w64 (BitVec.ofNat 64 (rest + 1)), .int .w64 (elemPtr + 0x38#64)] := by
  induction rest generalizing elemPtr with
  | zero =>
    ipm enter as [hce, hrest, hheap, hk]
    dsimp only [ChainEpochSliceSlots]; ipm ctx clear [hrest]
    ipm goal apply by drop_ce_one_elem m physAvail slotsAvail ab post elemPtr 1#64
    ipm frame!
    ipm intro [hbu112, hheap]
    v5_ipm_do (prog_steps_block; prog_steps_block; prog_enter)
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList]
    ipm goal apply hyp hk; ipm frame!
  | succ rest2 ih =>
    ipm enter as [hce, hrest, hheap, hk]
    ipm goal apply by drop_ce_one_elem m physAvail slotsAvail ab post elemPtr
      (BitVec.ofNat 64 (rest2 + 2))
    ipm frame!
    ipm intro [hbu112, hheap]
    have hne : (BitVec.ofNat 64 (rest2 + 2) == 1#64) = false :=
      Bool.eq_false_iff.mpr fun h => by
        have hnat := congrArg BitVec.toNat (beq_iff_eq.mp h)
        simp only [BitVec.toNat_ofNat] at hnat
        rw [Nat.mod_eq_of_lt (by omega)] at hnat; omega
    v5_ipm_do (prog_steps_block; prog_branch_false by exact hne)
    have hnext_bd : (elemPtr + 112#64).toNat + (rest2 + 1) * 112 ≤ 2 ^ 64 := by
      have hadd : (elemPtr + 112#64).toNat = elemPtr.toNat + 112 := by
        rw [BitVec.toNat_add]; change (elemPtr.toNat + 112) % 2 ^ 64 = elemPtr.toNat + 112
        exact Nat.mod_eq_of_lt (by omega)
      omega
    have hsub : BitVec.ofNat 64 (rest2 + 2) - 1#64 = BitVec.ofNat 64 (rest2 + 1) := by
      simpa using ofNat64_sub_one (n := rest2 + 2) (by omega) (by omega)
    have haddr : elemPtr + 168#64 = (elemPtr + 112#64) + 0x38#64 := by bv_omega
    have hstep := ih (elemPtr + 112#64) (by omega) hnext_bd
    rw [← hsub, ← haddr] at hstep
    dsimp only [ChainEpochSliceSlots]
    ipm have [hce2, hrest2] from hyp hrest
    ipm goal apply by hstep
    ipm frame!
    ipm intro [hbuRest, hheap']
    ipm have hbuAll consuming [hbu112, hbuRest] by
      bupd_uninit_merge elemPtr 112 ((rest2 + 1) * 112)
    rw [show 112 + (rest2 + 1) * 112 = (rest2 + 2) * 112 by omega]
    ipm goal apply hyp hk; ipm frame!

/-- Fixed-budget `AbiCallOk` contract for `drop_glue<[spqr::chain::ChainEpoch]>`. -/
theorem drop_slice_chain_epoch_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (basePtr : BitVec 64) (es : List ChainEpoch)
    (physAvail slotsAvail deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropSliceChainEpochAtom.id) ctx
      (dropSliceChainEpochFixedSpec m.Heap m.Block basePtr es
        physAvail slotsAvail (32 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropSliceChainEpochAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  let ext := ceExt m physAvail slotsAvail
  let stackOf : ProofLib.V4.SymId → Nat := fun s => if s == 0 then deallocSN else 32 + deallocSN
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    deallocEnv_extSound m (pl.atomAddr dropSliceChainEpochAtom.id)
      cliSpqrDropSliceChainEpoch_ccTable physAvail slotsAvail deallocSN (by rfl) hdealloc
  have hLinked : ProofLib.Arm64.V5.Arm64ProgLinked onExit ctx ceProg ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rfl) fun envCtx _ _ _ hCalls => by
      refine cliSpqrDropSliceChainEpoch_lowerSoundWith onExit pl ctx envCtx deallocSN
        (fun _ => deallocSN) hcode (atomVeneers_of_placement dropSliceChainEpochAtom hpl)
        (fun _ _ => Nat.le_refl _) ?_
      intro desc calleeCc sig spec hmem hcc' hsig' hcall'
      simp only [cliSpqrDropSliceChainEpoch_hints, List.mem_singleton] at hmem; subst hmem
      exact ⟨rfl, by
        simpa [ext, ceExt, deallocEnv, rustDeallocSym,
          AtomSep.ObjLink.LinkPlacement.resolveTarget] using
          hCalls 0 1 calleeCc sig spec hcc' hsig' hcall'⟩
  refine abiCallOk_of_wpProgCall_gpr (sym := 1) (ccId := 0) (nArgs := 2) (nRets := 0)
    (tp := 0#64) hLinked (by rfl)
    (by dsimp only [stackOf, dropSliceChainEpochFixedSpec]; exact Nat.le_refl _)
    (fun xs => ⌜xs = [basePtr, BitVec.ofNat 64 es.length] ∧
        es.length < 2 ^ 63 ∧ basePtr.toNat + es.length * 112 ≤ 2 ^ 64⌝ ∗
      ChainEpochSliceOwn m.Block basePtr .full es ∗ m.Heap physAvail slotsAvail)
    (fun _ _ => ptsToUninit basePtr (es.length * 112) ∗ m.Heap physAvail slotsAvail)
    (fun rb => by
      dsimp only [dropSliceChainEpochFixedSpec, aapcs64GprVals]
      ipm enter as [pure hp, hslice, hheap]
      rcases hp with ⟨hx0, hx1, hlen, hbnd⟩
      ipm frame!)
    (fun _ _ => by dsimp only [dropSliceChainEpochFixedSpec]; exact Entails.rfl)
    ?_ (by decide) (by decide)
  intro xs _
  ipm enter as [pers hctxP, pure hp, hslice, hheap]
  ipm ctx clear [hctxP]
  rcases hp with ⟨rfl, hlen63, hbnd⟩
  ipm update hslots consuming hslice by chainEpochSlice_to_slots m basePtr es
  ipm exit
  refine wpProgCall_enter (A := arm64V4Arch) (lm := .erased) (mf := ceMidFn) rfl rfl fun ab _ => ?_
  dsimp only [ceMidFn, ProofLib.V4.wpFnTerm]
  let post : List Val → SepProp := fun rets =>
    |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic cliSpqrDropSliceChainEpoch_l2.allocas ab ∗
      ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
        ptsToUninit basePtr (es.length * 112) ∗ m.Heap physAvail slotsAvail)
  change _ ⊢ ceWP 0 [.int .w64 basePtr, .int .w64 (BitVec.ofNat 64 es.length)]
  ipm enter as [[_, hheap, hslots], halloca]
  cases es with
  | nil =>
    dsimp only [List.length_nil, Nat.zero_mul, ChainEpochSliceSlots]
    ipm ctx clear [hslots]
    v5_ipm_do (prog_steps_block; prog_enter)
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList,
      List.map, ProofLib.Arm64.V4.Bridges.matchGprList, List.length_nil, post]
    ipm update intro; simp only [Nat.zero_mul, ptsToUninit_zero]; ipm frame!
  | cons e rest =>
    have hnz : (BitVec.ofNat 64 (e :: rest).length == 0#64) = false :=
      Bool.eq_false_iff.mpr fun h => by
        have := (cap_ofNat64_eq_zero_iff hlen63).mp h; simp at this
    v5_ipm_do (prog_steps_block; prog_branch_false by exact hnz)
    v5_ipm_do (prog_enter; repeat prog_pure)
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList,
      List.map, ProofLib.V4.envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    dsimp only [List.length_cons, ChainEpochSliceSlots]
    ipm have [hce, hrest] from hyp hslots
    ipm goal apply by drop_ce_loop m physAvail slotsAvail ab post rest.length basePtr hlen63 hbnd
    ipm frame!
    ipm intro [hbu, hheap]
    dsimp only [post, ProofLib.Arm64.V4.Bridges.matchGprList]
    ipm update hu from hyp hbu
    ipm update intro; ipm frame!

/-- Zero-length fast-path `AbiCallOk` contract for `drop_glue<[spqr::chain::ChainEpoch]>`. -/
theorem drop_slice_chain_epoch_empty_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (basePtr : BitVec 64) (physAvail slotsAvail deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropSliceChainEpochAtom.id) ctx
      (dropSliceChainEpochEmptySpec m.Heap basePtr physAvail slotsAvail (32 + deallocSN)) := by
  refine AbiCallOk.conseq
    (spec := dropSliceChainEpochFixedSpec m.Heap m.Block basePtr []
      physAvail slotsAvail (32 + deallocSN))
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
    (drop_slice_chain_epoch_fixed_ok m basePtr [] physAvail slotsAvail deallocSN hpl hctx hdealloc)
  · dsimp only [dropSliceChainEpochEmptySpec, dropSliceChainEpochFixedSpec, ChainEpochSliceOwn]
    ipm enter as [pure hp, hheap]; rcases hp with ⟨hx0, hx1⟩; ipm frame!
    exact ⟨hx0, hx1, by simpa using Nat.le_of_lt basePtr.isLt⟩
  · dsimp only [dropSliceChainEpochEmptySpec, dropSliceChainEpochFixedSpec]
    simp only [List.length_nil, Nat.zero_mul, ptsToUninit_zero, emp_sepConj]; exact Entails.rfl

/-! ## 2. `drop_in_place<unchunked::send_ct::Ct1Sent>` (`dropUnchunkedCt1SentAtom`) -/

private def ucMidFn : ProofLib.Core.V5.MidFn :=
  { fn := cliSpqrDropUcCt1Sent_l2
    cc := 0
    abPred := FrameChunksAbLayout 32 cliSpqrDropUcCt1Sent_hints.chunks }

private def ucProg : MidProg :=
  MidProg.add MidProg.empty 1 ucMidFn

set_option hygiene false in
local macro "ucWP " bid:term:max : term =>
  `(wpBlockTerm
      (progArch arm64V4Arch .erased ucProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } cliSpqrDropUcCt1Sent_l2 ab post post
      (fun o _ => onExit o) $bid [.int .w64 ptr])

/-- Fixed-budget `AbiCallOk` contract for `drop_glue<unchunked::send_ct::Ct1Sent>` (`0x80` B). -/
theorem drop_unchunked_ct1_sent_fixed_ok {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (u : Ct1Sent (spqrAuthApi F))
    (physAvail slotsAvail deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropUnchunkedCt1SentAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x80
        (UnchunkedCt1SentOwn m.Block ptr .full u) physAvail slotsAvail (32 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropUnchunkedCt1SentAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  let ext := deallocEnv m (pl.atomAddr dropUnchunkedCt1SentAtom.id)
    cliSpqrDropUcCt1Sent_ccTable physAvail slotsAvail
  let stackOf : ProofLib.V4.SymId → Nat := fun s => if s == 0 then deallocSN else 32 + deallocSN
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    deallocEnv_extSound m (pl.atomAddr dropUnchunkedCt1SentAtom.id)
      cliSpqrDropUcCt1Sent_ccTable physAvail slotsAvail deallocSN (by rfl) hdealloc
  have hLinked : ProofLib.Arm64.V5.Arm64ProgLinked onExit ctx ucProg ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rfl) fun envCtx _ _ _ hCalls => by
      refine cliSpqrDropUcCt1Sent_lowerSoundWith onExit pl ctx envCtx deallocSN
        (fun _ => deallocSN) hcode (atomVeneers_of_placement dropUnchunkedCt1SentAtom hpl)
        (fun _ _ => Nat.le_refl _) ?_
      intro desc calleeCc sig spec hmem hcc' hsig' hcall'
      simp only [cliSpqrDropUcCt1Sent_hints, List.mem_singleton] at hmem; subst hmem
      exact ⟨rfl, by
        simpa [ext, deallocEnv, rustDeallocSym, AtomSep.ObjLink.LinkPlacement.resolveTarget] using
          hCalls 0 1 calleeCc sig spec hcc' hsig' hcall'⟩
  refine abiCallOk_of_wpProgCall_gpr (sym := 1) (ccId := 0) (nArgs := 1) (nRets := 0)
    (tp := 0#64) hLinked (by rfl)
    (by dsimp only [stackOf, dropGlueFixedSpec]; exact Nat.le_refl _)
    (fun xs => ⌜xs = [ptr]⌝ ∗ UnchunkedCt1SentOwn m.Block ptr .full u ∗
      m.Heap physAvail slotsAvail)
    (fun _ _ => ptsToUninit ptr 0x80 ∗ m.Heap physAvail slotsAvail)
    (fun rb => by
      dsimp only [dropGlueFixedSpec, aapcs64GprVals]
      ipm enter as [pure hx0, hown, hheap]; ipm frame!)
    (fun _ _ => by dsimp only [dropGlueFixedSpec]; exact Entails.rfl)
    ?_ (by decide) (by decide)
  intro xs _
  ipm enter as [pers hctxP, pure hxs, hown, hheap]
  ipm ctx clear [hctxP]
  subst hxs
  dsimp only [UnchunkedCt1SentOwn, AuthenticatorOwn]
  ipm have [pure _, [pure _, hv0, hv1], hv2, hv3, hv4, hep] from hyp hown
  ipm update hslice consuming [hv0, hv1, hv2, hv3, hv4] by
    bvec5_to_slice m ptr u.auth.rootKey u.auth.macKey u.hdr u.es u.ct1
  ipm update hep8 consuming hep by ptsToU64_to_uninit (ptr + 120#64) u.epoch
  ipm exit
  refine wpProgCall_enter (A := arm64V4Arch) (lm := .erased) (mf := ucMidFn) rfl rfl fun ab _ => ?_
  dsimp only [ucMidFn, ProofLib.V4.wpFnTerm]
  let post : List Val → SepProp := fun rets =>
    |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic cliSpqrDropUcCt1Sent_l2.allocas ab ∗
      ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
        ptsToUninit ptr 0x80 ∗ m.Heap physAvail slotsAvail)
  change _ ⊢ ucWP 0
  ipm enter as [[_, [hheap, hslice], hep8], halloca]
  ipm have [hslot0, hslice] consuming hslice by dropSliceReady_cons_at ptr (ptr + 24#64) 4
  v5_drop_slot1 hslot0, ptr, hu0, (ucWP 2)
  ipm have [hslot1, hslice] consuming hslice by dropSliceReady_cons_at (ptr + 24#64) (ptr + 48#64) 3
  v5_drop_slot1 hslot1, (ptr + 24#64), hu1, (ucWP 4)
  ipm have [hslot2, hslice] consuming hslice by dropSliceReady_cons_at (ptr + 48#64) (ptr + 72#64) 2
  v5_drop_slot1 hslot2, (ptr + 48#64), hu2, (ucWP 6)
  ipm have [hslot3, hslice] consuming hslice by dropSliceReady_cons_at (ptr + 72#64) (ptr + 96#64) 1
  v5_drop_slot1 hslot3, (ptr + 72#64), hu3, (ucWP 8)
  ipm have hu48 consuming [hu0, hu1] by bupd_uninit_merge ptr 24 24
  ipm have hu72 consuming [hu48, hu2] by bupd_uninit_merge ptr 48 24
  ipm have hu96 consuming [hu72, hu3] by bupd_uninit_merge ptr 72 24
  ipm have [hslot4, hnil] consuming hslice by dropSliceReady_cons m.Block 1 (ptr + 96#64) 0
  ipm ctx clear [hnil]
  ipm have exists cap, exists buf, exists lenW, [pure hp, hcap, hbuf, hlen, htail]
    consuming hslot4 by dropSlotReady_open m.Block 1 (ptr + 96#64)
  rcases hp with ⟨_, hcap63, _, hne⟩
  by_cases hcz : cap = 0
  · subst hcz
    ipm ctx clear [htail]
    v5_ipm_do (prog_steps_block; prog_enter)
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList,
      List.map, ProofLib.Arm64.V4.Bridges.matchGprList, post]
    ipm update hu4 consuming [hcap, hbuf, hlen] by vecHdr24_to_uninit (ptr + 96#64) 0#64 buf lenW
    ipm update hu96 from hyp hu96
    ipm have hu120 := combine [hu96, hu4]
    ipm have hu128 := combine [hu120, hep8]
    ipm update intro; ipm frame!
  · have hnz : (BitVec.ofNat 64 cap == 0#64) = false :=
      Bool.eq_false_iff.mpr fun h => hcz ((cap_ofNat64_eq_zero_iff hcap63).mp h)
    have htail_eq :
        (if cap = 0 then emp else ptsToUninit buf (cap * 1) ∗ m.Block buf (cap * 1)) =
          (ptsToUninit buf cap ∗ m.Block buf cap) := by
      simp [hcz]
    ipm have [hubuf, hblk] consuming htail by Entails.of_eq htail_eq
    v5_ipm_do (prog_steps_block; prog_branch_false by exact hnz)
    v5_ipm_do (prog_enter; prog_steps_block)
    have hExtCall : ext.calls 0 1 (deallocV4Spec m buf cap physAvail slotsAvail) :=
      ⟨rfl, rfl, buf, cap, rfl⟩
    ipm exit
    refine wpProgTerm_tailCall_ext_gpr0
      (xs := [buf, BitVec.ofNat 64 cap, 1#64])
      (F := ptsToUninit (ptr + 120#64) 8 ∗
        ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic cliSpqrDropUcCt1Sent_l2.allocas ab ∗
        (|==> ptsToUninit ptr 96) ∗
        ptsToU64 (ptr + 96#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 ((ptr + 96#64) + 8#64) .full buf ∗
        ptsToU64 ((ptr + 96#64) + 16#64) .full lenW)
      rfl hExtCall rfl rfl ?_ ?_
    · ipm enter; ipm ctx norm; ipm frame!
    · ipm enter as [hheap, hep8, halloca, hu96, hcap, hbuf, hlen]
      dsimp only [post, ProofLib.Arm64.V4.Bridges.matchGprList]
      ipm update hu4 consuming [hcap, hbuf, hlen] by
        vecHdr24_to_uninit (ptr + 96#64) (BitVec.ofNat 64 cap) buf lenW
      ipm update hu96 from hyp hu96
      ipm have hu120 := combine [hu96, hu4]
      ipm have hu128 := combine [hu120, hep8]
      ipm update intro; ipm frame!

end LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf
