/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import ProofLib.Arm64.V5.Arm64Bridge
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRun1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.MainRun1b
import LibsignalBinary.Proofs.Cli.MainRunEpilogue
import LibsignalBinary.Proofs.Common.FastSep
import LibsignalBinary.Proofs.Common.IpmBalance

/-! # `libsignal_cli::run` `Recv` Cleanup & Post-Decrypt Paths (ProofLib V5)

Proves the `Call::Recv` cleanup and post-decrypt blocks of `libsignal_cli::run` on
`cliRunFnSplit`:
- Error cleanup: `B132 -> B307 | B133 -> B306`, `B70 -> B132`,
  `B130 -> B132 | B131 -> B132`, `B129 -> B130`, `B128 -> B129`,
  `B115 -> B129`, `B116 -> B128`, `B127 -> B128`.
- Post-decrypt `PollReadyVecResultOwn` dispatch & success cleanup:
  `B107 -> B126 | B108 -> B125 -> B126`, `B105 -> B107 | B106 -> B107`,
  `B104 -> B105`, `B102 -> B103 -> (B127 | B104)`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Cli.MainRunRecv1
open scoped LibsignalBinary.Proofs.Common.FastSep
open scoped LibsignalBinary.Proofs.Common.IpmBalance

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails emp sepConj pure sepExists bupd
  ptsTo ptsToU64 ptsToUninit
  sepConj_mono sepConj_mono_left sepConj_assoc sepConj_comm
  ptsTo_append ptsToUninit_add pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.Pure (leBytes128_word128OfBytesLE leBytes64_word64OfBytesLE)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyAtom)
open ProofLib.V4 (AllocaId Val wpOps)
open ProofLib.Arm64.V5
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own SignalProtocolErrorAnyOwn
  resultOkNeg2Word vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (StoresState StoresOwn
  PollReadyVecResultOwn CliRunResultOwn)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropPlacement CliStoresDropLoadedCtx)
open LibsignalBinary.Proofs.Cli.MainRunDefs (VecU8Tail
  rustVecU8Own_open_slice rustVecU8Own_close_slice)
open LibsignalBinary.Proofs.Cli.MainRun1a (runWpBlock runWpOps)
open LibsignalBinary.Proofs.Cli.MainRun1b (sepExists_l pure_l bupd_elim_l
  bupd_forget_bytes bupd_forget_u64 leBytes128_append64
  bupd_rawHeapBuf_to_uninit rawHeapBuf_eq_emp_of_zero
  elimBupd_runWpBlock_of_head_ok elimUninit_runWpBlock_of_head_load)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RawHeapBuf elimUninit_pack_err_sret)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue (run_call_dealloc run_call_drop_spe
  run_b307_ok run_b306_ok run_b126_ok)
open LibsignalBinary.Proofs.Cli.MainRunReloc (SpeDetached speAnyOwn_detach speAnyOwn_reattach)

/-! ## Private Byte-Split & Uninit-Merge Helpers -/

private theorem ptsTo_split_40_16_16_8 (p : BitVec 64) (bs40 : List (BitVec 8))
    (h40 : bs40.length = 40) :
    ptsTo p .full bs40 =
      ptsTo p .full (bs40.take 16) ∗
      ptsTo (p + 16#64) .full ((bs40.drop 16).take 16) ∗
      ptsTo (p + 32#64) .full (bs40.drop 32) := by
  have h1 : bs40 = bs40.take 16 ++ bs40.drop 16 := (List.take_append_drop 16 bs40).symm
  have h2 : bs40.drop 16 = (bs40.drop 16).take 16 ++ (bs40.drop 16).drop 16 :=
    (List.take_append_drop 16 (bs40.drop 16)).symm
  have hdrop : (bs40.drop 16).drop 16 = bs40.drop 32 := by rw [List.drop_drop]
  have hl1 : (bs40.take 16).length = 16 := by simp [h40]
  have hl2 : ((bs40.drop 16).take 16).length = 16 := by simp [h40]
  have hl3 : (bs40.drop 32).length = 8 := by simp [h40]
  conv_lhs => rw [h1, h2, hdrop]
  rw [ptsTo_append (addr := p) (by rw [List.length_append]; omega), hl1]
  rw [show p + BitVec.ofNat 64 16 = p + 16#64 by bv_omega]
  rw [ptsTo_append (addr := p + 16#64) (by omega), hl2]
  rw [show (p + 16#64) + BitVec.ofNat 64 16 = p + 32#64 by bv_omega]

private theorem ptsTo_split_40_16_8_16 (p : BitVec 64) (bs40 : List (BitVec 8))
    (h40 : bs40.length = 40) :
    ptsTo p .full bs40 =
      ptsTo p .full (bs40.take 16) ∗
      ptsTo (p + 16#64) .full ((bs40.drop 16).take 8) ∗
      ptsTo (p + 24#64) .full (bs40.drop 24) := by
  have h1 : bs40 = bs40.take 16 ++ bs40.drop 16 := (List.take_append_drop 16 bs40).symm
  have h2 : bs40.drop 16 = (bs40.drop 16).take 8 ++ (bs40.drop 16).drop 8 :=
    (List.take_append_drop 8 (bs40.drop 16)).symm
  have hdrop : (bs40.drop 16).drop 8 = bs40.drop 24 := by rw [List.drop_drop]
  have hl1 : (bs40.take 16).length = 16 := by simp [h40]
  have hl2 : ((bs40.drop 16).take 8).length = 8 := by simp [h40]
  have hl3 : (bs40.drop 24).length = 16 := by simp [h40]
  conv_lhs => rw [h1, h2, hdrop]
  rw [ptsTo_append (addr := p) (by rw [List.length_append]; omega), hl1]
  rw [show p + BitVec.ofNat 64 16 = p + 16#64 by bv_omega]
  rw [ptsTo_append (addr := p + 16#64) (by omega), hl2]
  rw [show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 by bv_omega]

private theorem leBytes64_word64_exact {bs : List (BitVec 8)} (h8 : bs.length = 8) :
    leBytes64 (word64OfBytesLE bs 0) = bs := by
  have h := leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  rw [List.drop_zero, List.take_of_length_le (by omega)] at h
  exact h

private theorem ptsTo_u8_to_u64 (p : BitVec 64) (bs : List (BitVec 8)) (h8 : bs.length = 8) :
    ptsTo p .full bs = ptsToU64 p .full (word64OfBytesLE bs 0) := by
  dsimp only [ptsToU64]
  rw [leBytes64_word64_exact h8]

private theorem leBytes128_word128_exact {bs : List (BitVec 8)} (h16 : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  have h := leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)
  rw [List.drop_zero, List.take_of_length_le (by omega)] at h
  exact h

private theorem ptsTo_u8_to_u128 (p : BitVec 64) (bs : List (BitVec 8)) (h16 : bs.length = 16) :
    ptsTo p .full bs = ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) := by
  rw [leBytes128_word128_exact h16]

private theorem uninit_merge_2 {p : BitVec 64} {m n : Nat} (h : m + n ≤ 2 ^ 64) :
    (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) ⊢ ptsToUninit p (m + n) :=
  Entails.of_eq (ptsToUninit_add (addr := p) (m := m) (n := n) h).symm

public section

/-! ## 1. Error Cleanup Chain (`B132`, `B70`, `B130`, `B129`, `B128`, `B115`, `B116`, `B127`) -/

/-- `B132 -> B307 | B133 -> B306`: drops `remote.name` (`RawHeapBuf` at `ab 0 + 544/552`),
then drops `Stores` at `storesPtr`. -/
theorem run_b132_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (m : MallocngIface onExit pl) (storesPtr rPtr : BitVec 64) (rCap pa sa : Nat)
    (st : StoresState) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee) (hr63 : rCap < 2 ^ 63)
    (hRet : (m.Heap pa sa ∗ ptsToUninit storesPtr 320 ∗
        ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 552#64) .full rPtr ∗ F) ⊢ retPost []) :
    (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 132
        [Val.int .w64 storesPtr] := by
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load))
  dsimp only [wpOps]; prog_term
  by_cases hZ : BitVec.ofNat 64 rCap = 0#64
  · have hBeq : (BitVec.ofNat 64 rCap == 0#64) = true := beq_iff_eq.mpr hZ
    simp only [hBeq, ↓reduceIte]
    rw [rawHeapBuf_eq_emp_of_zero m.Block rCap rPtr hZ hr63]
    exact Entails.trans (by sep_perm)
      (run_b307_ok m storesPtr st pa sa
        (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 552#64) .full rPtr ∗ F)
        hpl_d hctx_d hrt hm hStack (Entails.trans (by sep_perm) hRet))
  · have hBeq : (BitVec.ofNat 64 rCap == 0#64) = false := beq_false_of_ne hZ
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
    prog_enter
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    refine Entails.trans (by sep_perm :
      _ ⊢ RawHeapBuf m.Block rCap rPtr ∗
        (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 552#64) .full rPtr ∗
          StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F)) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block rCap rPtr hZ hr63)) ?_
    refine pure_l fun ⟨_, hNe⟩ => ?_
    exact Entails.trans (by sep_perm)
      (run_b306_ok m rPtr storesPtr rCap pa sa st
        (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 552#64) .full rPtr ∗ F)
        hpl_d hctx_d hrt hm hStack hNe (Entails.trans (by sep_perm) hRet))

/-- `B70 -> B132`: writes `None` (`-1#64`) to `sretPtr`, packs `CliRunResultOwn ... none`,
then drops `remote.name` and `Stores` via `B132`. -/
theorem run_b70_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (m : MallocngIface onExit pl) (storesPtr sretPtr rPtr : BitVec 64) (rCap pa sa : Nat)
    (st : StoresState) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hr63 : rCap < 2 ^ 63)
    (hRet : (m.Heap pa sa ∗ ptsToUninit storesPtr 320 ∗
        ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 552#64) .full rPtr ∗
        CliRunResultOwn pl m.Block sretPtr none ∗ F) ⊢ retPost []) :
    (ptsToUninit sretPtr 344 ∗
      ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 70
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr] := by
  dsimp only [runWpBlock]; prog_enter
  rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 336) (by decide)]
  v5_ipm_do (repeat (first | prog_pure | prog_store))
  dsimp only [wpOps]; prog_term
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToUninit (sretPtr + 8#64) 336 ∗
      (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
        StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F))
    (@elimUninit_pack_err_sret pl m.Block sretPtr _ _
      (elimUninit_runWpBlock_of_head_load 132 (by decide) _) hsret ?_)
  exact Entails.trans (by sep_perm)
    (run_b132_ok m storesPtr rPtr rCap pa sa st
      (CliRunResultOwn pl m.Block sretPtr none ∗ F)
      hpl_d hctx_d hrt hm hStack hr63 (Entails.trans (by sep_perm) hRet))

/-- `B130 -> (B132 | B131 -> B132)`: writes `None` (`-1#64`) to `sretPtr`, drops
`local.name` (`RawHeapBuf`), then drops `remote.name` and `Stores` via `B132`. -/
theorem run_b130_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (m : MallocngIface onExit pl) (storesPtr sretPtr lPtr rPtr : BitVec 64)
    (lCap rCap pa sa : Nat) (st : StoresState) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hl63 : lCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63)
    (hRet : (m.Heap pa sa ∗ ptsToUninit storesPtr 320 ∗
        ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 552#64) .full rPtr ∗
        CliRunResultOwn pl m.Block sretPtr none ∗ F) ⊢ retPost []) :
    (ptsToUninit sretPtr 344 ∗ RawHeapBuf m.Block lCap lPtr ∗
      ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 130
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 lPtr] := by
  dsimp only [runWpBlock]; prog_enter
  rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 336) (by decide)]
  v5_ipm_do (repeat (first | prog_pure | prog_store))
  dsimp only [wpOps]; prog_term
  by_cases hZ : BitVec.ofNat 64 lCap = 0#64
  · have hBeq : (BitVec.ofNat 64 lCap == 0#64) = true := beq_iff_eq.mpr hZ
    simp only [hBeq, ↓reduceIte]
    rw [rawHeapBuf_eq_emp_of_zero m.Block lCap lPtr hZ hl63]
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToUninit (sretPtr + 8#64) 336 ∗
        (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
          StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F))
      (@elimUninit_pack_err_sret pl m.Block sretPtr _ _
        (elimUninit_runWpBlock_of_head_load 132 (by decide) _) hsret ?_)
    exact Entails.trans (by sep_perm)
      (run_b132_ok m storesPtr rPtr rCap pa sa st
        (CliRunResultOwn pl m.Block sretPtr none ∗ F)
        hpl_d hctx_d hrt hm hStack hr63 (Entails.trans (by sep_perm) hRet))
  · have hBeq : (BitVec.ofNat 64 lCap == 0#64) = false := beq_false_of_ne hZ
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
    prog_enter; v5_ipm_do (repeat prog_pure)
    refine Entails.trans (by sep_perm :
      _ ⊢ RawHeapBuf m.Block lCap lPtr ∗
        (ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToUninit (sretPtr + 8#64) 336 ∗
          ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
          StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F)) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block lCap lPtr hZ hl63)) ?_
    refine pure_l fun ⟨_, hNe⟩ => ?_
    refine Entails.trans (by sep_perm)
      (run_call_dealloc m lPtr lCap pa sa
        (ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToUninit (sretPtr + 8#64) 336 ∗
          ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
          StoresOwn pl m.Block storesPtr .full st ∗ F)
        hpl_d hrt hm (by omega) hNe rfl ?_)
    dsimp only [runWpOps, wpOps]; prog_term
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToUninit (sretPtr + 8#64) 336 ∗
        (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
          StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F))
      (@elimUninit_pack_err_sret pl m.Block sretPtr _ _
        (elimUninit_runWpBlock_of_head_load 132 (by decide) _) hsret ?_)
    exact Entails.trans (by sep_perm)
      (run_b132_ok m storesPtr rPtr rCap pa sa st
        (CliRunResultOwn pl m.Block sretPtr none ∗ F)
        hpl_d hctx_d hrt hm hStack hr63 (Entails.trans (by sep_perm) hRet))

/-- `B129 -> B130`: drops `SignalProtocolErrorAnyOwn` at `spePtr`, then cleans up via `B130`. -/
theorem run_b129_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (m : MallocngIface onExit pl) (spePtr storesPtr sretPtr lPtr rPtr : BitVec 64)
    (lCap rCap pa sa : Nat) (st : StoresState) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hl63 : lCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63)
    (hRet : (m.Heap pa sa ∗ ptsToUninit spePtr 48 ∗ ptsToUninit storesPtr 320 ∗
        ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 552#64) .full rPtr ∗
        CliRunResultOwn pl m.Block sretPtr none ∗ F) ⊢ retPost []) :
    (SignalProtocolErrorAnyOwn m.Block spePtr .full ∗
      ptsToUninit sretPtr 344 ∗ RawHeapBuf m.Block lCap lPtr ∗
      ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 129
        [Val.int .w64 spePtr, Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 lPtr] := by
  dsimp only [runWpBlock]; prog_enter
  refine Entails.trans (by sep_perm)
    (run_call_drop_spe m spePtr pa sa
      (ptsToUninit sretPtr 344 ∗ RawHeapBuf m.Block lCap lPtr ∗
        ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
        StoresOwn pl m.Block storesPtr .full st ∗ F)
      hpl_d hctx_d hrt hm (by omega) rfl fun _ => ?_)
  dsimp only [runWpOps, wpOps]; prog_term
  exact Entails.trans (by sep_perm)
    (run_b130_ok m storesPtr sretPtr lPtr rPtr lCap rCap pa sa st
      (ptsToUninit spePtr 48 ∗ F)
      hpl_d hctx_d hrt hm hStack hsret hl63 hr63 (Entails.trans (by sep_perm) hRet))

/-- `B128 -> B129`: stores `w0` at `ab 0 + 1232#64`, reattaches `SignalProtocolErrorAnyOwn`
at `ab 0 + 1232#64`, and cleans up via `B129`. -/
theorem run_b128_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (m : MallocngIface onExit pl) (w0 storesPtr sretPtr lPtr rPtr : BitVec 64)
    (bs40 : List (BitVec 8)) (lCap rCap pa sa : Nat) (st : StoresState) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hl63 : lCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63)
    (hRet : (m.Heap pa sa ∗ ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit storesPtr 320 ∗
        ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 552#64) .full rPtr ∗
        CliRunResultOwn pl m.Block sretPtr none ∗ F) ⊢ retPost []) :
    (ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsTo (ab 0 + 1240#64) .full bs40 ∗
      SpeDetached m.Block w0 bs40 ∗
      ptsToUninit sretPtr 344 ∗ RawHeapBuf m.Block lCap lPtr ∗
      ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 128
        [Val.int .w64 w0, Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 lPtr] := by
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_store))
  dsimp only [wpOps]; prog_term
  have hRe := speAnyOwn_reattach m.Block (ab 0 + 1232#64) w0 bs40 (by bv_omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hRe
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsTo (ab 0 + 1240#64) .full bs40 ∗
        SpeDetached m.Block w0 bs40) ∗
      (ptsToUninit sretPtr 344 ∗ RawHeapBuf m.Block lCap lPtr ∗
        ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
        StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F)) ?_
  refine Entails.trans (sepConj_mono_left _ hRe) ?_
  exact Entails.trans (by sep_perm)
    (run_b129_ok m (ab 0 + 1232#64) storesPtr sretPtr lPtr rPtr lCap rCap pa sa st F
      hpl_d hctx_d hrt hm hStack hsret hl63 hr63 hRet)

/-- `B115 -> B129`: drops `SignalProtocolErrorAnyOwn` at `ab 0 + 9136#64` (from `B66`). -/
theorem run_b115_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (m : MallocngIface onExit pl) (storesPtr sretPtr lPtr rPtr : BitVec 64)
    (lCap rCap pa sa : Nat) (st : StoresState) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hl63 : lCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63)
    (hRet : (m.Heap pa sa ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗ ptsToUninit storesPtr 320 ∗
        ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 552#64) .full rPtr ∗
        CliRunResultOwn pl m.Block sretPtr none ∗ F) ⊢ retPost []) :
    (SignalProtocolErrorAnyOwn m.Block (ab 0 + 9136#64) .full ∗
      ptsToUninit sretPtr 344 ∗ RawHeapBuf m.Block lCap lPtr ∗
      ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 115
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 lPtr] := by
  dsimp only [runWpBlock]; prog_enter; v5_ipm_do (repeat prog_pure)
  dsimp only [wpOps]; prog_term
  exact run_b129_ok m (ab 0 + 9136#64) storesPtr sretPtr lPtr rPtr lCap rCap pa sa st F
    hpl_d hctx_d hrt hm hStack hsret hl63 hr63 hRet

/-- `B116 -> B128 -> B129 -> B130`: copies 40-byte `SignalProtocolError` payload from
`ab 0 + 672#64` to `ab 0 + 1240#64`, forgets `ab 0 + 672#64`, and cleans up via `B128`. -/
theorem run_b116_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (m : MallocngIface onExit pl) (w0 storesPtr sretPtr lPtr rPtr : BitVec 64)
    (bs40 : List (BitVec 8)) (lCap rCap pa sa : Nat) (st : StoresState) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hl63 : lCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63) (hbs40 : bs40.length = 40)
    (hRet : (m.Heap pa sa ∗ ptsToUninit (ab 0 + 672#64) 40 ∗
        ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit storesPtr 320 ∗
        ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 552#64) .full rPtr ∗
        CliRunResultOwn pl m.Block sretPtr none ∗ F) ⊢ retPost []) :
    (ptsTo (ab 0 + 672#64) .full bs40 ∗ SpeDetached m.Block w0 bs40 ∗
      ptsToUninit (ab 0 + 1232#64) 48 ∗
      ptsToUninit sretPtr 344 ∗ RawHeapBuf m.Block lCap lPtr ∗
      ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 116
        [Val.int .w64 w0, Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 (ab 0 + 1232#64), Val.int .w64 lPtr] := by
  dsimp only [runWpBlock]; prog_enter
  have hS := ptsTo_split_40_16_16_8 (ab 0 + 672#64) bs40 hbs40
  have hD := ptsTo_split_40_16_16_8 (ab 0 + 1240#64) bs40 hbs40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hS hD
  rw [hS]
  rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 8) (n := 40) (by decide),
      ptsToUninit_add (addr := (ab 0 + 1232#64) + 8#64) (m := 16) (n := 24) (by decide),
      ptsToUninit_add (addr := ((ab 0 + 1232#64) + 8#64) + 16#64) (m := 16) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h0 := ptsTo_u8_to_u128 (ab 0 + 672#64) (bs40.take 16) (by simp [hbs40])
  have h1 := ptsTo_u8_to_u128 (ab 0 + 688#64) ((bs40.drop 16).take 16) (by simp [hbs40])
  have h2 := ptsTo_u8_to_u64 (ab 0 + 704#64) (bs40.drop 32) (by simp [hbs40])
  rw [h0, h1, h2]
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE]
  rw [leBytes128_word128_exact (by simp [hbs40]),
      leBytes128_word128_exact (by simp [hbs40]),
      leBytes64_word64_exact (by simp [hbs40]), ← h2]
  have hFgt672 : (ptsTo (ab 0 + 672#64) .full (bs40.take 16) ∗
      ptsTo (ab 0 + 688#64) .full ((bs40.drop 16).take 16) ∗
      ptsTo (ab 0 + 704#64) .full (bs40.drop 32)) ⊢ |==> ptsToUninit (ab 0 + 672#64) 40 := by
    rw [← hS]; exact bupd_forget_bytes (ab 0 + 672#64) bs40 hbs40
  have hReDst : (ptsTo (ab 0 + 1240#64) .full (bs40.take 16) ∗
      ptsTo (ab 0 + 1256#64) .full ((bs40.drop 16).take 16) ∗
      ptsTo (ab 0 + 1272#64) .full (bs40.drop 32)) = ptsTo (ab 0 + 1240#64) .full bs40 := hD.symm
  have := elimBupd_runWpBlock_of_head_ok (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost) 128 (by decide)
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (ab 0 + 672#64) .full (bs40.take 16) ∗
        ptsTo (ab 0 + 688#64) .full ((bs40.drop 16).take 16) ∗
        ptsTo (ab 0 + 704#64) .full (bs40.drop 32)) ∗
      ((ptsTo (ab 0 + 1240#64) .full (bs40.take 16) ∗
        ptsTo (ab 0 + 1256#64) .full ((bs40.drop 16).take 16) ∗
        ptsTo (ab 0 + 1272#64) .full (bs40.drop 32)) ∗
      ptsToUninit (ab 0 + 1232#64) 8 ∗ SpeDetached m.Block w0 bs40 ∗
      ptsToUninit sretPtr 344 ∗ RawHeapBuf m.Block lCap lPtr ∗
      ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F)) ?_
  refine Entails.trans (sepConj_mono_left _ hFgt672) (bupd_elim_l ?_)
  rw [hReDst]
  exact Entails.trans (by sep_perm)
    (run_b128_ok m w0 storesPtr sretPtr lPtr rPtr bs40 lCap rCap pa sa st
      (ptsToUninit (ab 0 + 672#64) 40 ∗ F)
      hpl_d hctx_d hrt hm hAb hStack hsret hl63 hr63 (Entails.trans (by sep_perm) hRet))

/-- `B127 -> B128 -> B129 -> B130`: copies 40-byte `SignalProtocolError` payload from
`ab 0 + 808#64` to `ab 0 + 1240#64`, forgets `ab 0 + 808#64`, and cleans up via `B128`. -/
theorem run_b127_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (m : MallocngIface onExit pl) (w0 storesPtr sretPtr lPtr rPtr : BitVec 64)
    (bs40 : List (BitVec 8)) (lCap rCap pa sa : Nat) (st : StoresState) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hl63 : lCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63) (hbs40 : bs40.length = 40)
    (hRet : (m.Heap pa sa ∗ ptsToUninit (ab 0 + 808#64) 40 ∗
        ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit storesPtr 320 ∗
        ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 552#64) .full rPtr ∗
        CliRunResultOwn pl m.Block sretPtr none ∗ F) ⊢ retPost []) :
    (ptsTo (ab 0 + 808#64) .full bs40 ∗ SpeDetached m.Block w0 bs40 ∗
      ptsToUninit (ab 0 + 1232#64) 48 ∗
      ptsToUninit sretPtr 344 ∗ RawHeapBuf m.Block lCap lPtr ∗
      ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 127
        [Val.int .w64 w0, Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 (ab 0 + 1232#64), Val.int .w64 lPtr] := by
  dsimp only [runWpBlock]; prog_enter
  have hS := ptsTo_split_40_16_8_16 (ab 0 + 808#64) bs40 hbs40
  have hD := ptsTo_split_40_16_8_16 (ab 0 + 1240#64) bs40 hbs40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hS hD
  rw [hS]
  rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 8) (n := 40) (by decide),
      ptsToUninit_add (addr := (ab 0 + 1232#64) + 8#64) (m := 16) (n := 24) (by decide),
      ptsToUninit_add (addr := ((ab 0 + 1232#64) + 8#64) + 16#64) (m := 8) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h0 := ptsTo_u8_to_u128 (ab 0 + 808#64) (bs40.take 16) (by simp [hbs40])
  have h1 := ptsTo_u8_to_u64 (ab 0 + 824#64) ((bs40.drop 16).take 8) (by simp [hbs40])
  have h2 := ptsTo_u8_to_u128 (ab 0 + 832#64) (bs40.drop 24) (by simp [hbs40])
  rw [h0, h1, h2]
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE]
  rw [leBytes128_word128_exact (by simp [hbs40]),
      leBytes128_word128_exact (by simp [hbs40]),
      leBytes64_word64_exact (by simp [hbs40]), ← h1]
  have hFgt808 : (ptsTo (ab 0 + 808#64) .full (bs40.take 16) ∗
      ptsTo (ab 0 + 824#64) .full ((bs40.drop 16).take 8) ∗
      ptsTo (ab 0 + 832#64) .full (bs40.drop 24)) ⊢ |==> ptsToUninit (ab 0 + 808#64) 40 := by
    rw [← hS]; exact bupd_forget_bytes (ab 0 + 808#64) bs40 hbs40
  have hReDst : (ptsTo (ab 0 + 1240#64) .full (bs40.take 16) ∗
      ptsTo (ab 0 + 1256#64) .full ((bs40.drop 16).take 8) ∗
      ptsTo (ab 0 + 1264#64) .full (bs40.drop 24)) = ptsTo (ab 0 + 1240#64) .full bs40 := hD.symm
  have := elimBupd_runWpBlock_of_head_ok (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost) 128 (by decide)
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (ab 0 + 808#64) .full (bs40.take 16) ∗
        ptsTo (ab 0 + 824#64) .full ((bs40.drop 16).take 8) ∗
        ptsTo (ab 0 + 832#64) .full (bs40.drop 24)) ∗
      ((ptsTo (ab 0 + 1240#64) .full (bs40.take 16) ∗
        ptsTo (ab 0 + 1256#64) .full ((bs40.drop 16).take 8) ∗
        ptsTo (ab 0 + 1264#64) .full (bs40.drop 24)) ∗
      ptsToUninit (ab 0 + 1232#64) 8 ∗ SpeDetached m.Block w0 bs40 ∗
      ptsToUninit sretPtr 344 ∗ RawHeapBuf m.Block lCap lPtr ∗
      ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F)) ?_
  refine Entails.trans (sepConj_mono_left _ hFgt808) (bupd_elim_l ?_)
  rw [hReDst]
  exact Entails.trans (by sep_perm)
    (run_b128_ok m w0 storesPtr sretPtr lPtr rPtr bs40 lCap rCap pa sa st
      (ptsToUninit (ab 0 + 808#64) 40 ∗ F)
      hpl_d hctx_d hrt hm hAb hStack hsret hl63 hr63 (Entails.trans (by sep_perm) hRet))

/-! ## 2. Post-Decrypt Success & Unified `PollReadyVecResultOwn` Path (`B107`, `B102`) -/

/-- `B107 -> (B126 | B108 -> B125 -> B126)`: drops `remote.name` (`RawHeapBuf` at
`ab 0 + 544/552`), then assembles `Ok((st', out))` via `B126`. -/
theorem run_b107_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (sretPtr storesPtr rPtr : BitVec 64)
    (rCap pa sa : Nat) (st' : StoresState) (out : List (BitVec 8)) (F : SepProp)
    (hpl_hrm : CliHrmPlacement pl) (hpl_d : CliStoresDropPlacement pl)
    (hctx_mc : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hStack : m.freeStackNeed ≤ maxCallee) (hr63 : rCap < 2 ^ 63)
    (hRet : (ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
        ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 552#64) .full rPtr ∗
        CliRunResultOwn pl m.Block sretPtr (some (st', out)) ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa ∗ F) ⊢ retPost []) :
    (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      StoresOwn pl m.Block storesPtr .full st' ∗
      RustVecU8Own m.Block (ab 0 + 520#64) .full out ∗
      ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit sretPtr 344 ∗
      m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 107
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr] := by
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load))
  dsimp only [wpOps]; prog_term
  by_cases hZ : BitVec.ofNat 64 rCap = 0#64
  · have hBeq : (BitVec.ofNat 64 rCap == 0#64) = true := beq_iff_eq.mpr hZ
    simp only [hBeq, ↓reduceIte]
    rw [rawHeapBuf_eq_emp_of_zero m.Block rCap rPtr hZ hr63]
    exact Entails.trans (by sep_perm)
      (run_b126_ok m sretPtr storesPtr st' out
        (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 552#64) .full rPtr ∗ m.Heap pa sa ∗ F)
        hpl_hrm hctx_mc hAb hsret hstores (Entails.trans (by sep_perm) hRet))
  · have hBeq : (BitVec.ofNat 64 rCap == 0#64) = false := beq_false_of_ne hZ
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
    prog_enter
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    prog_enter; v5_ipm_do (repeat prog_pure)
    refine Entails.trans (by sep_perm :
      _ ⊢ RawHeapBuf m.Block rCap rPtr ∗
        (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 552#64) .full rPtr ∗
          StoresOwn pl m.Block storesPtr .full st' ∗
          RustVecU8Own m.Block (ab 0 + 520#64) .full out ∗
          ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit sretPtr 344 ∗
          m.Heap pa sa ∗ F)) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block rCap rPtr hZ hr63)) ?_
    refine pure_l fun ⟨_, hNe⟩ => ?_
    refine Entails.trans (by sep_perm)
      (run_call_dealloc m rPtr rCap pa sa
        (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 552#64) .full rPtr ∗
          StoresOwn pl m.Block storesPtr .full st' ∗
          RustVecU8Own m.Block (ab 0 + 520#64) .full out ∗
          ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit sretPtr 344 ∗ F)
        hpl_d hrt hm hStack hNe rfl ?_)
    dsimp only [runWpOps, wpOps]; prog_term
    exact Entails.trans (by sep_perm)
      (run_b126_ok m sretPtr storesPtr st' out
        (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 552#64) .full rPtr ∗ m.Heap pa sa ∗ F)
        hpl_hrm hctx_mc hAb hsret hstores (Entails.trans (by sep_perm) hRet))

/-- `B102 -> B103 -> (B127 | B104 -> B105 -> (B107 | B106 -> B107))`:
consumes `PollReadyVecResultOwn` at `ab 0 + 800#64`, assembling either `Ok((st', pt))`
(via `B104..B107 -> B126`) or `None` (via `B127..B132 -> B306/B307`), leaving all
working slots uninitialized. -/
theorem run_b102_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (storesPtr sretPtr lPtr rPtr : BitVec 64)
    (lCap rCap pa sa : Nat) (st' : StoresState) (optPt : Option (List (BitVec 8))) (F : SepProp)
    (hpl_hrm : CliHrmPlacement pl) (hpl_d : CliStoresDropPlacement pl)
    (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hctx_mc : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (hl63 : lCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63)
    (hRet : (ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 800#64) 48 ∗
        ptsToUninit (ab 0 + 896#64) 16 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
        ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 552#64) .full rPtr ∗
        CliRunResultOwn pl m.Block sretPtr (optPt.map fun pt => (st', pt)) ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa ∗ F) ⊢ retPost []) :
    (PollReadyVecResultOwn m.Block (ab 0 + 800#64) optPt ∗
      ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 896#64) 16 ∗
      ptsToUninit (ab 0 + 1232#64) 344 ∗
      ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      RawHeapBuf m.Block lCap lPtr ∗
      StoresOwn pl m.Block storesPtr .full st' ∗ ptsToUninit sretPtr 344 ∗
      m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 102
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 (ab 0 + 1232#64),
         Val.int .w64 lPtr] := by
  dsimp only [runWpBlock]
  cases optPt with
  | none =>
    dsimp only [PollReadyVecResultOwn, Option.map] at hRet ⊢
    refine Entails.trans (sepConj_mono_left _ (speAnyOwn_detach m.Block (ab 0 + 800#64))) ?_
    refine sepExists_l fun w0 => sepExists_l fun bs40 =>
      pure_l fun ⟨_, hbs40, hNe2, hNe3⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    have hAdd3 : (w0 + 3#64 == 0#64) = false := by
      apply beq_false_of_ne; intro h; apply hNe3; bv_omega
    simp only [hAdd3, Bool.false_eq_true, ↓reduceIte]
    prog_enter; v5_ipm_do (repeat prog_pure)
    dsimp only [wpOps]; prog_term
    have hAdd2 : (!(w0 + 2#64 == 0#64)) = true := by
      have h : (w0 + 2#64 == 0#64) = false := by
        apply beq_false_of_ne; intro h; apply hNe2
        dsimp only [resultOkNeg2Word]; bv_omega
      simp [h]
    simp only [hAdd2, ↓reduceIte]
    have := elimBupd_runWpBlock_of_head_ok (onExit := onExit) (pl := pl) (ctx := ctx)
      (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost) 127 (by decide)
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsToU64 (ab 0 + 800#64) .full w0 ∗
        (ptsTo (ab 0 + 808#64) .full bs40 ∗ SpeDetached m.Block w0 bs40 ∗
          ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 896#64) 16 ∗
          ptsToUninit (ab 0 + 1232#64) 344 ∗
          ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
          RawHeapBuf m.Block lCap lPtr ∗
          StoresOwn pl m.Block storesPtr .full st' ∗ ptsToUninit sretPtr 344 ∗
          m.Heap pa sa ∗ F)) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_forget_u64 (ab 0 + 800#64) w0)) (bupd_elim_l ?_)
    rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 48) (n := 296) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans (by sep_perm)
      (run_b127_ok m w0 storesPtr sretPtr lPtr rPtr bs40 lCap rCap pa sa st'
        (ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 800#64) 8 ∗
          ptsToUninit (ab 0 + 896#64) 16 ∗ ptsToUninit (ab 0 + 1280#64) 296 ∗ F)
        hpl_d hctx_d hrt hm hAb hStack hsret hl63 hr63 hbs40 ?_)
    have hM800 : (ptsToUninit (ab 0 + 800#64) 8 ∗ ptsToUninit (ab 0 + 808#64) 40) ⊢
        ptsToUninit (ab 0 + 800#64) 48 := by
      have h := uninit_merge_2 (p := ab 0 + 800#64) (m := 8) (n := 40) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
    have hM1232 : (ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 1280#64) 296) ⊢
        ptsToUninit (ab 0 + 1232#64) 344 := by
      have h := uninit_merge_2 (p := ab 0 + 1232#64) (m := 48) (n := 296) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 800#64) 8 ∗ ptsToUninit (ab 0 + 808#64) 40) ∗
        (ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 1280#64) 296) ∗
        (ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 896#64) 16 ∗
          ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 552#64) .full rPtr ∗
          CliRunResultOwn pl m.Block sretPtr none ∗
          ptsToUninit storesPtr 320 ∗ m.Heap pa sa ∗ F)) ?_
    refine Entails.trans (sepConj_mono hM800 (sepConj_mono_left _ hM1232)) ?_
    exact Entails.trans (by sep_perm) hRet
  | some pt =>
    dsimp only [PollReadyVecResultOwn, Option.map] at hRet ⊢
    refine sepExists_l fun tail16 => pure_l fun ⟨_, htail16⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans (by sep_perm :
      _ ⊢ RustVecU8Own m.Block (ab 0 + 808#64) .full pt ∗
        (ptsToU64 (ab 0 + 800#64) .full resultOkNeg2Word ∗
          ptsTo (ab 0 + 832#64) .full tail16 ∗
          ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 896#64) 16 ∗
          ptsToUninit (ab 0 + 1232#64) 344 ∗
          ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
          RawHeapBuf m.Block lCap lPtr ∗
          StoresOwn pl m.Block storesPtr .full st' ∗ ptsToUninit sretPtr 344 ∗
          m.Heap pa sa ∗ F)) ?_
    refine Entails.trans (sepConj_mono_left _ (rustVecU8Own_open_slice m.Block (ab 0 + 808#64) .full pt)) ?_
    refine sepExists_l fun ptCap => sepExists_l fun ptPtr =>
      pure_l fun ⟨_, hpt_le, hpt_c63, hpt_ne, hpt_bnd, _⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    -- Combine `(ptPtr, pt.length)` at `ab 0 + 816#64` as 16 bytes for `load.w128` in `B104`.
    have hPair816 : (ptsToU64 (ab 0 + 816#64) .full ptPtr ∗
        ptsToU64 (ab 0 + 824#64) .full (BitVec.ofNat 64 pt.length)) =
        ptsTo (ab 0 + 816#64) .full (leBytes128 (BitVec.ofNat 64 pt.length ++ ptPtr)) := by
      rw [leBytes128_append64]
      dsimp only [ptsToU64]
      rw [ptsTo_append (addr := ab 0 + 816#64) (by simp [leBytes64])]
      rw [show (leBytes64 ptPtr).length = 8 from rfl]
      rw [show (ab 0 + 816#64) + BitVec.ofNat 64 8 = ab 0 + 824#64 by bv_omega]
    prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    have hNeg2Add3 : (resultOkNeg2Word + 3#64 == 0#64) = false := by decide
    simp only [hNeg2Add3, Bool.false_eq_true, ↓reduceIte]
    prog_enter; v5_ipm_do (repeat prog_pure)
    dsimp only [wpOps]; prog_term
    have hNeg2Add2 : (!(resultOkNeg2Word + 2#64 == 0#64)) = false := by decide
    simp only [hNeg2Add2, Bool.false_eq_true, ↓reduceIte]
    -- B104: loads `ptCap` from `808`, `w128 (ptLen ++ ptPtr)` from `816`, stores to `896`.
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 816#64) .full ptPtr ∗
          ptsToU64 (ab 0 + 824#64) .full (BitVec.ofNat 64 pt.length)) ∗
        (ptsToU64 (ab 0 + 800#64) .full resultOkNeg2Word ∗
          ptsToU64 (ab 0 + 808#64) .full (BitVec.ofNat 64 ptCap) ∗
          ptsTo (ab 0 + 832#64) .full tail16 ∗
          ptsTo ptPtr .full pt ∗ VecU8Tail m.Block ptCap ptPtr .full pt ∗
          ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 896#64) 16 ∗
          ptsToUninit (ab 0 + 1232#64) 344 ∗
          ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
          RawHeapBuf m.Block lCap lPtr ∗
          StoresOwn pl m.Block storesPtr .full st' ∗ ptsToUninit sretPtr 344 ∗
          m.Heap pa sa ∗ F)) ?_
    rw [hPair816]
    prog_enter; prog_steps_block
    have hCapNotNeg1 : (BitVec.ofNat 64 ptCap + 1#64 == 0#64) = false := by
      apply beq_false_of_ne; intro h; bv_omega
    simp only [hCapNotNeg1, Bool.false_eq_true, ↓reduceIte]
    -- B105: loads `w128` from `896`, stores `ptCap` to `520`, `w128` to `273 + 255 = 528`.
    rw [ptsToUninit_add (addr := ab 0 + 520#64) (m := 8) (n := 16) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_enter
    -- Normalize `ab 0 + 273#64 + 255#64 = ab 0 + 528#64` during B105 step.
    v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.decodeLE]
    have hPair528 : ptsTo (ab 0 + 528#64) .full (leBytes128 (BitVec.ofNat 64 pt.length ++ ptPtr)) =
        ptsToU64 (ab 0 + 528#64) .full ptPtr ∗
        ptsToU64 (ab 0 + 536#64) .full (BitVec.ofNat 64 pt.length) := by
      rw [leBytes128_append64]; dsimp only [ptsToU64]
      rw [ptsTo_append (addr := ab 0 + 528#64) (by simp [leBytes64])]
      rw [show (leBytes64 ptPtr).length = 8 from rfl]
      rw [show (ab 0 + 528#64) + BitVec.ofNat 64 8 = ab 0 + 536#64 by bv_omega]
    -- Close `RustVecU8Own` at `ab 0 + 520#64` and forget `ab 0 + 800..848` & `ab 0 + 896..912`.
    have hClose520 : (ptsToU64 (ab 0 + 520#64) .full (BitVec.ofNat 64 ptCap) ∗
        ptsToU64 (ab 0 + 528#64) .full ptPtr ∗
        ptsToU64 (ab 0 + 536#64) .full (BitVec.ofNat 64 pt.length) ∗
        ptsTo ptPtr .full pt ∗ VecU8Tail m.Block ptCap ptPtr .full pt) ⊢
        RustVecU8Own m.Block (ab 0 + 520#64) .full pt := by
      have hC := rustVecU8Own_close_slice m.Block (hdrPtr := ab 0 + 520#64) (dq := .full)
        (by bv_omega) hpt_le hpt_c63 hpt_ne hpt_bnd
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hC; exact hC
    have hFgt800 : (ptsToU64 (ab 0 + 800#64) .full resultOkNeg2Word ∗
        ptsToU64 (ab 0 + 808#64) .full (BitVec.ofNat 64 ptCap) ∗
        ptsTo (ab 0 + 816#64) .full (leBytes128 (BitVec.ofNat 64 pt.length ++ ptPtr)) ∗
        ptsTo (ab 0 + 832#64) .full tail16) ⊢ |==> ptsToUninit (ab 0 + 800#64) 48 := by
      have h1 := bupd_forget_u64 (ab 0 + 800#64) resultOkNeg2Word
      have h2 := bupd_forget_u64 (ab 0 + 808#64) (BitVec.ofNat 64 ptCap)
      have h3 := bupd_forget_bytes (n := 16) (ab 0 + 816#64)
        (leBytes128 (BitVec.ofNat 64 pt.length ++ ptPtr)) (by simp [leBytes128])
      have h4 := bupd_forget_bytes (ab 0 + 832#64) tail16 htail16
      refine Entails.trans (sepConj_mono h1 (sepConj_mono h2 (sepConj_mono h3 h4))) ?_
      refine bupd_elim_l ?_
      refine Entails.trans (by sep_perm :
        _ ⊢ |==> ptsToUninit (ab 0 + 808#64) 8 ∗
          (ptsToUninit (ab 0 + 800#64) 8 ∗ |==> ptsToUninit (ab 0 + 816#64) 16 ∗
            |==> ptsToUninit (ab 0 + 832#64) 16)) (bupd_elim_l ?_)
      refine Entails.trans (by sep_perm :
        _ ⊢ |==> ptsToUninit (ab 0 + 816#64) 16 ∗
          (ptsToUninit (ab 0 + 800#64) 8 ∗ ptsToUninit (ab 0 + 808#64) 8 ∗
            |==> ptsToUninit (ab 0 + 832#64) 16)) (bupd_elim_l ?_)
      refine Entails.trans (by sep_perm :
        _ ⊢ |==> ptsToUninit (ab 0 + 832#64) 16 ∗
          (ptsToUninit (ab 0 + 800#64) 8 ∗ ptsToUninit (ab 0 + 808#64) 8 ∗
            ptsToUninit (ab 0 + 816#64) 16)) (bupd_elim_l ?_)
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      have hM1 : (ptsToUninit (ab 0 + 800#64) 8 ∗ ptsToUninit (ab 0 + 808#64) 8) ⊢
          ptsToUninit (ab 0 + 800#64) 16 := by
        have h := uninit_merge_2 (p := ab 0 + 800#64) (m := 8) (n := 8) (by decide)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
      have hM2 : (ptsToUninit (ab 0 + 800#64) 16 ∗ ptsToUninit (ab 0 + 816#64) 16) ⊢
          ptsToUninit (ab 0 + 800#64) 32 := by
        have h := uninit_merge_2 (p := ab 0 + 800#64) (m := 16) (n := 16) (by decide)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
      have hM3 : (ptsToUninit (ab 0 + 800#64) 32 ∗ ptsToUninit (ab 0 + 832#64) 16) ⊢
          ptsToUninit (ab 0 + 800#64) 48 := by
        have h := uninit_merge_2 (p := ab 0 + 800#64) (m := 32) (n := 16) (by decide)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 800#64) 8 ∗ ptsToUninit (ab 0 + 808#64) 8) ∗
          ptsToUninit (ab 0 + 816#64) 16 ∗ ptsToUninit (ab 0 + 832#64) 16) ?_
      refine Entails.trans (sepConj_mono_left _ hM1) ?_
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 800#64) 16 ∗ ptsToUninit (ab 0 + 816#64) 16) ∗
          ptsToUninit (ab 0 + 832#64) 16) ?_
      exact Entails.trans (sepConj_mono_left _ hM2) hM3
    have hFgt896 : ptsTo (ab 0 + 896#64) .full (leBytes128 (BitVec.ofNat 64 pt.length ++ ptPtr)) ⊢
        |==> ptsToUninit (ab 0 + 896#64) 16 :=
      bupd_forget_bytes (n := 16) (ab 0 + 896#64)
        (leBytes128 (BitVec.ofNat 64 pt.length ++ ptPtr)) (by simp [leBytes128])
    dsimp only [wpOps]; prog_term
    rw [hPair528]
    by_cases hZ : BitVec.ofNat 64 lCap = 0#64
    · have hBeq : (BitVec.ofNat 64 lCap == 0#64) = true := beq_iff_eq.mpr hZ
      simp only [hBeq, ↓reduceIte]
      rw [rawHeapBuf_eq_emp_of_zero m.Block lCap lPtr hZ hl63]
      have := elimBupd_runWpBlock_of_head_ok (onExit := onExit) (pl := pl) (ctx := ctx)
        (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost) 107 (by decide)
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 (ab 0 + 520#64) .full (BitVec.ofNat 64 ptCap) ∗
            ptsToU64 (ab 0 + 528#64) .full ptPtr ∗
            ptsToU64 (ab 0 + 536#64) .full (BitVec.ofNat 64 pt.length) ∗
            ptsTo ptPtr .full pt ∗ VecU8Tail m.Block ptCap ptPtr .full pt) ∗
          (ptsToU64 (ab 0 + 800#64) .full resultOkNeg2Word ∗
            ptsToU64 (ab 0 + 808#64) .full (BitVec.ofNat 64 ptCap) ∗
            ptsTo (ab 0 + 816#64) .full (leBytes128 (BitVec.ofNat 64 pt.length ++ ptPtr)) ∗
            ptsTo (ab 0 + 832#64) .full tail16) ∗
          ptsTo (ab 0 + 896#64) .full (leBytes128 (BitVec.ofNat 64 pt.length ++ ptPtr)) ∗
          (ptsToUninit (ab 0 + 1232#64) 344 ∗
            ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
            ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
            StoresOwn pl m.Block storesPtr .full st' ∗ ptsToUninit sretPtr 344 ∗
            m.Heap pa sa ∗ F)) ?_
      refine Entails.trans (sepConj_mono hClose520 (sepConj_mono hFgt800 (sepConj_mono_left _ hFgt896))) ?_
      refine Entails.trans (by sep_perm :
        _ ⊢ |==> ptsToUninit (ab 0 + 800#64) 48 ∗
          (|==> ptsToUninit (ab 0 + 896#64) 16 ∗
            RustVecU8Own m.Block (ab 0 + 520#64) .full pt ∗
            ptsToUninit (ab 0 + 1232#64) 344 ∗
            ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
            ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
            StoresOwn pl m.Block storesPtr .full st' ∗ ptsToUninit sretPtr 344 ∗
            m.Heap pa sa ∗ F)) (bupd_elim_l ?_)
      refine Entails.trans (by sep_perm :
        _ ⊢ |==> ptsToUninit (ab 0 + 896#64) 16 ∗
          (ptsToUninit (ab 0 + 800#64) 48 ∗
            RustVecU8Own m.Block (ab 0 + 520#64) .full pt ∗
            ptsToUninit (ab 0 + 1232#64) 344 ∗
            ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
            ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
            StoresOwn pl m.Block storesPtr .full st' ∗ ptsToUninit sretPtr 344 ∗
            m.Heap pa sa ∗ F)) (bupd_elim_l ?_)
      exact Entails.trans (by sep_perm)
        (run_b107_ok m sretPtr storesPtr rPtr rCap pa sa st' pt
          (ptsToUninit (ab 0 + 800#64) 48 ∗ ptsToUninit (ab 0 + 896#64) 16 ∗ F)
          hpl_hrm hpl_d hctx_mc hrt hm hAb hsret hstores (by omega) hr63
          (Entails.trans (by sep_perm) hRet))
    · have hBeq : (BitVec.ofNat 64 lCap == 0#64) = false := beq_false_of_ne hZ
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      prog_enter; v5_ipm_do (repeat prog_pure)
      refine Entails.trans (by sep_perm :
        _ ⊢ RawHeapBuf m.Block lCap lPtr ∗
          (ptsToU64 (ab 0 + 520#64) .full (BitVec.ofNat 64 ptCap) ∗
            ptsToU64 (ab 0 + 528#64) .full ptPtr ∗
            ptsToU64 (ab 0 + 536#64) .full (BitVec.ofNat 64 pt.length) ∗
            ptsTo ptPtr .full pt ∗ VecU8Tail m.Block ptCap ptPtr .full pt) ∗
          (ptsToU64 (ab 0 + 800#64) .full resultOkNeg2Word ∗
            ptsToU64 (ab 0 + 808#64) .full (BitVec.ofNat 64 ptCap) ∗
            ptsTo (ab 0 + 816#64) .full (leBytes128 (BitVec.ofNat 64 pt.length ++ ptPtr)) ∗
            ptsTo (ab 0 + 832#64) .full tail16) ∗
          ptsTo (ab 0 + 896#64) .full (leBytes128 (BitVec.ofNat 64 pt.length ++ ptPtr)) ∗
          (ptsToUninit (ab 0 + 1232#64) 344 ∗
            ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
            ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
            StoresOwn pl m.Block storesPtr .full st' ∗ ptsToUninit sretPtr 344 ∗
            m.Heap pa sa ∗ F)) ?_
      refine Entails.trans (sepConj_mono (bupd_rawHeapBuf_to_uninit m.Block lCap lPtr hZ hl63)
        (sepConj_mono hClose520 (sepConj_mono hFgt800 (sepConj_mono_left _ hFgt896)))) ?_
      refine pure_l fun ⟨_, hNe⟩ => ?_
      refine Entails.trans (by sep_perm :
        _ ⊢ |==> ptsToUninit (ab 0 + 800#64) 48 ∗
          (|==> ptsToUninit (ab 0 + 896#64) 16 ∗
            ptsToUninit lPtr lCap ∗ m.Block lPtr lCap ∗
            RustVecU8Own m.Block (ab 0 + 520#64) .full pt ∗
            ptsToUninit (ab 0 + 1232#64) 344 ∗
            ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
            ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
            StoresOwn pl m.Block storesPtr .full st' ∗ ptsToUninit sretPtr 344 ∗
            m.Heap pa sa ∗ F)) (bupd_elim_l ?_)
      refine Entails.trans (by sep_perm :
        _ ⊢ |==> ptsToUninit (ab 0 + 896#64) 16 ∗
          (ptsToUninit (ab 0 + 800#64) 48 ∗
            ptsToUninit lPtr lCap ∗ m.Block lPtr lCap ∗
            RustVecU8Own m.Block (ab 0 + 520#64) .full pt ∗
            ptsToUninit (ab 0 + 1232#64) 344 ∗
            ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
            ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
            StoresOwn pl m.Block storesPtr .full st' ∗ ptsToUninit sretPtr 344 ∗
            m.Heap pa sa ∗ F)) (bupd_elim_l ?_)
      refine Entails.trans (by sep_perm)
        (run_call_dealloc m lPtr lCap pa sa
          (RustVecU8Own m.Block (ab 0 + 520#64) .full pt ∗
            ptsToUninit (ab 0 + 800#64) 48 ∗ ptsToUninit (ab 0 + 896#64) 16 ∗
            ptsToUninit (ab 0 + 1232#64) 344 ∗
            ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
            ptsToU64 (ab 0 + 552#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
            StoresOwn pl m.Block storesPtr .full st' ∗ ptsToUninit sretPtr 344 ∗ F)
          hpl_d hrt hm (by omega) hNe rfl ?_)
      dsimp only [runWpOps, wpOps]; prog_term
      exact Entails.trans (by sep_perm)
        (run_b107_ok m sretPtr storesPtr rPtr rCap pa sa st' pt
          (ptsToUninit (ab 0 + 800#64) 48 ∗ ptsToUninit (ab 0 + 896#64) 16 ∗ F)
          hpl_hrm hpl_d hctx_mc hrt hm hAb hsret hstores (by omega) hr63
          (Entails.trans (by sep_perm) hRet))

end

end LibsignalBinary.Proofs.Cli.MainRunRecv1
