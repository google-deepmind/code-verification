/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.LinkBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRun1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunInit4 -- proof-setup: allow-public-import
import ProofLib.Core.V5
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.MainRunReloc
import LibsignalBinary.Proofs.Cli.MainRunReloc2
import LibsignalBinary.Proofs.Cli.MainRun1b
import LibsignalBinary.Proofs.Cli.MainRunEpilogue
import LibsignalBinary.Proofs.Cli.MainRunInit1
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `libsignal_cli::run` — `Call::Init` Stage C (`B253 → B126 / B302`)

Proves Stage C of `Call::Init` in ProofLib V5 (`wpBlockTerm` on `cliRunFnSplit`):
1. `B253 → B258`: copies `OpkStageBHold` into `ab 0 + 488..519` (uniformly materializing uninit
   tail bytes when `optId = none`) and frees `kPtr`, `sPtr`, `rPtr`.
2. `B259 → B260`: marshals `localAddr` (`ab 0 + 800..832`) and `PreKeyBundleOwn`
   (`ab 0 + 1232..1424`), half-borrows both, and calls `libsignal_cli_handshake::initiate`
   (`sym = 72`, `cc = 14`) via `run_wp_abi_sret_atSp`.
3. `B261 → B262..B273, B125 → B126` (`ok` epilogue): returns `some (st', [])` via
   `MainRunEpilogue.run_b126_ok`.
4. `B261 → B274..B283 → B302` (`err` epilogue): relocates & drops the returned
   `SignalProtocolError`, frees bundle/address buffers, and returns `none` via
   `MainRunEpilogue.run_b302_ok`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunInit5

open Arm64
open Arm64.Process (ProcessOutcome)
open ProofLib.V4 (AllocaId Val W Op Term wpOps)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit ptsTo_append ptsToUninit_add fsTreeOwn bupd_mono sepConj_mono sepConj_mono_left
  sepConj_mono_right pure_sepConj_intro_left sepExists_intro sepConj_assoc)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (PublicKey IdentityKey)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.LinkBase (CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_storesDrop)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own RustBoxSliceOwn PublicKeyAt IdentityKeyAt
  SignalProtocolErrorAnyOwn resultOkNeg2Word vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ParseDefs (ofLe32)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (sessionStoreVtAtom identityStoreVtAtom)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropPlacement CliStoresDropLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn CliRunResultOwn StoresState StoresOwn
  DirOwn OptPreKeyIdAt OptPublicKeyAt PreKeyBundleData PreKeyBundleOwn PollReadyUnitResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (handshakeInitiateSym)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps handshakeInitiateSpec)
open LibsignalBinary.Proofs.Cli.MainRunDefs (VecU8Tail rustVecU8Own_open_slice rustVecU8Own_close_slice)
open LibsignalBinary.Proofs.Cli.MainRunReloc (SpeDetached speAnyOwn_detach speAnyOwn_reattach)
open LibsignalBinary.Proofs.Cli.MainRunReloc2 (ptsTo_half_split ptsTo_half_merge_agree
  ptsToU64_half_merge_agree VecHalfWitness rustVecU8_borrow_half BoxSliceHalfWitness
  rustBoxSlice_borrow_half)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RawHeapBuf rawHeapBuf_zero rawHeapBuf_ne_zero
  bupd_vecTail_to_raw elimUninit_pack_err_sret)
open LibsignalBinary.Proofs.Cli.MainRun1a (runSymAddr runWpBlock runWpOps RunAbOk
  runRegsOfSretAtSp run_wp_abi_sret_atSp run_ab0_add_ne_zero run_wpOps_elimUninit_call)
open LibsignalBinary.Proofs.Cli.MainRun1b (sepExists_l pure_l bupd_elim_l bupd_merge
  bupd_forget_u64 bupd_forget_u32 bupd_forget_u8 bupd_forget_bytes
  elimBupd_runWpBlock_of_head_ok elimBupd_runWpOps_of_pureThenBupd
  elimUninit_runWpBlock_of_head_load bupd_rawHeapBuf_to_uninit
  dqHalf ptsTo_rejoin_half ptsToU64_rejoin_half
  cliAddressOwn_borrow_half bupd_cliAddressOwn_rejoin_half bupd_cliAddressOwn_to_drop_hdr)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue (run_call_dealloc run_call_drop_spe
  run_b302_ok run_b126_ok)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (hrm_to_memcpy bupd_forget_u64_2 bupd_forget_u64_3)
open LibsignalBinary.Proofs.Cli.MainRunInit4 (OpkStageBHold InitFrame4Gap)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_51Atom cst8Atom
)
open scoped LibsignalBinary.Proofs.Common.FastSep

/-! ## 1. Symbol Addresses, Overlap/Byte Helpers, & `PreKeyBundle` Half-Borrow -/

private theorem runSymAddr_22 (pl : LinkPlacement) :
    runSymAddr pl 22 = pl.atomAddr sessionStoreVtAtom.id := by
  rw [MainRun1a.runSymAddr_sym pl
    (d := { sym := 22, target := .atom sessionStoreVtAtom.id 0, addend := 0 }) (by decide)]
  simp [LinkPlacement.resolveTarget]

private theorem runSymAddr_23 (pl : LinkPlacement) :
    runSymAddr pl 23 = pl.atomAddr identityStoreVtAtom.id := by
  rw [MainRun1a.runSymAddr_sym pl
    (d := { sym := 23, target := .atom identityStoreVtAtom.id 0, addend := 0 }) (by decide)]
  simp [LinkPlacement.resolveTarget]

private theorem runSymAddr_72 (pl : LinkPlacement) :
    runSymAddr pl 72 = pl.symAddr handshakeInitiateSym := by
  simpa [LinkPlacement.resolveTarget] using MainRun1a.runSymAddr_callee pl
    (d := { sym := 72, target := .sym handshakeInitiateSym false,
            addend := 0, ccId := 14, stackNeed := 0, flavor := .sysv }) (by decide)

private theorem leBytes32_ofLe32 (b0 b1 b2 b3 : BitVec 8) :
    leBytes32 (ofLe32 b0 b1 b2 b3) = [b0, b1, b2, b3] :=
  AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b0, b1, b2, b3]) (off := 0) (by simp)

private theorem leBytes128_word128_exact {bs : List (BitVec 8)} (h16 : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)]
  simp [h16]

private theorem leBytes64_word64_exact {bs : List (BitVec 8)} (h8 : bs.length = 8) :
    leBytes64 (word64OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)]
  simp [h8]

private theorem leBytes32_word32_exact {bs : List (BitVec 8)} (h4 : bs.length = 4) :
    leBytes32 (word32OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (xs := bs) (off := 0) (by omega)]
  simp [h4]

private theorem leBytes16_word16_exact {bs : List (BitVec 8)} (h2 : bs.length = 2) :
    leBytes16 (word16OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes16_word16OfBytesLE (xs := bs) (off := 0) (by omega)]
  simp [h2]

private theorem ptsTo_split_40_16_16_8 (p : BitVec 64) (bs40 : List (BitVec 8)) (h40 : bs40.length = 40) :
    ptsTo p .full bs40 =
      ptsTo p .full (leBytes128 (word128OfBytesLE (bs40.take 16) 0)) ∗
      ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE ((bs40.drop 16).take 16) 0)) ∗
      ptsToU64 (p + 32#64) .full (word64OfBytesLE (bs40.drop 32) 0) := by
  have h1 : (bs40.take 16).length = 16 := by simp [h40]
  have h2 : ((bs40.drop 16).take 16).length = 16 := by simp [h40]
  have h3 : (bs40.drop 32).length = 8 := by simp [h40]
  rw [leBytes128_word128_exact h1, leBytes128_word128_exact h2]
  dsimp only [ptsToU64]; rw [leBytes64_word64_exact h3]
  have hCat : bs40 = bs40.take 16 ++ (bs40.drop 16).take 16 ++ bs40.drop 32 := by
    have ha := List.take_append_drop 16 bs40
    have hb := List.take_append_drop 16 (bs40.drop 16)
    simp only [List.drop_drop] at hb
    rw [List.append_assoc, hb, ha]
  conv_lhs => rw [hCat, List.append_assoc]
  rw [ptsTo_append (addr := p) (dq := .full) (by simp [h1, h2, h3]),
      ptsTo_append (addr := p + BitVec.ofNat 64 (bs40.take 16).length) (dq := .full) (by simp [h2, h3])]
  simp only [h1, h2, BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsTo_overlap7_splitA (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) :
    ptsTo p .full [b0, b1, b2, b3, b4, b5, b6] =
      ptsToU32 p .full (ofLe32 b0 b1 b2 b3) ∗ ptsTo (p + 4#64) .full [b4, b5, b6] := by
  dsimp only [ptsToU32]; rw [leBytes32_ofLe32]
  simpa [BitVec.add_assoc, BitVec.reduceAdd] using
    ptsTo_append (addr := p) (dq := .full) (bs1 := [b0, b1, b2, b3]) (bs2 := [b4, b5, b6]) (by simp)

private theorem ptsTo_overlap7_splitB (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) :
    (ptsToU32 p .full (ofLe32 b0 b1 b2 b3) ∗ ptsTo (p + 4#64) .full [b4, b5, b6]) =
      (ptsTo p .full [b0, b1, b2] ∗ ptsToU32 (p + 3#64) .full (ofLe32 b3 b4 b5 b6)) := by
  rw [← ptsTo_overlap7_splitA]
  dsimp only [ptsToU32]; rw [leBytes32_ofLe32]
  simpa [BitVec.add_assoc, BitVec.reduceAdd] using
    ptsTo_append (addr := p) (dq := .full) (bs1 := [b0, b1, b2]) (bs2 := [b3, b4, b5, b6]) (by simp)

private theorem bupd_rechunk_overlap7_lo (p : BitVec 64) (b0 b1 b2 b3 : BitVec 8) :
    (ptsToU32 p .full (ofLe32 b0 b1 b2 b3) ∗ ptsToUninit (p + 4#64) 3) ⊢
      |==> (ptsTo p .full [b0, b1, b2] ∗ ptsToUninit (p + 3#64) 4) := by
  have hS : ptsToU32 p .full (ofLe32 b0 b1 b2 b3) =
      ptsTo p .full [b0, b1, b2] ∗ ptsTo (p + 3#64) .full [b3] := by
    dsimp only [ptsToU32]; rw [leBytes32_ofLe32]
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using
      ptsTo_append (addr := p) (dq := .full) (bs1 := [b0, b1, b2]) (bs2 := [b3]) (by simp)
  rw [hS]
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo p .full [b0, b1, b2] ∗ (ptsTo (p + 3#64) .full [b3] ∗ ptsToUninit (p + 4#64) 3)) ?_
  refine Entails.trans (sepConj_mono_right _
    (Entails.trans (sepConj_mono_left _ (bupd_forget_bytes (p + 3#64) [b3] rfl))
      (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)))) (AtomSep.bupd_frame_l _ _)
  have hEq : ptsToUninit (p + 3#64) 4 = ptsToUninit (p + 3#64) 1 ∗ ptsToUninit (p + 4#64) 3 := by
    rw [ptsToUninit_add (addr := p + 3#64) (m := 1) (n := 3) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Entails.of_eq hEq.symm

private theorem bupd_rechunk_overlap7_hi (p : BitVec 64) (b3 b4 b5 b6 : BitVec 8) :
    (ptsToUninit p 3 ∗ ptsToU32 (p + 3#64) .full (ofLe32 b3 b4 b5 b6)) ⊢
      |==> (ptsToUninit p 4 ∗ ptsTo (p + 4#64) .full [b4, b5, b6]) := by
  have hS : ptsToU32 (p + 3#64) .full (ofLe32 b3 b4 b5 b6) =
      ptsTo (p + 3#64) .full [b3] ∗ ptsTo (p + 4#64) .full [b4, b5, b6] := by
    dsimp only [ptsToU32]; rw [leBytes32_ofLe32]
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using
      ptsTo_append (addr := p + 3#64) (dq := .full) (bs1 := [b3]) (bs2 := [b4, b5, b6]) (by simp)
  rw [hS]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit p 3 ∗ ptsTo (p + 3#64) .full [b3]) ∗ ptsTo (p + 4#64) .full [b4, b5, b6]) ?_
  refine Entails.trans (sepConj_mono_left _
    (Entails.trans (sepConj_mono_right _ (bupd_forget_bytes (p + 3#64) [b3] rfl))
      (Entails.trans (AtomSep.bupd_frame_l _ _) (bupd_mono ?_)))) (AtomSep.bupd_frame_r _ _)
  exact Entails.of_eq (ptsToUninit_add (addr := p) (m := 3) (n := 1) (by decide)).symm

/-- Materializes `OpkStageBHold spF optId optPk` uniformly for both `none` and `some` using
`ElimUninit`, so `B253`, `B259`, and `B260` execute in a single branch-free trace! -/
private def OpkBytesRel (optId : Option (BitVec 32)) (optPk : Option PublicKey)
    (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) (w224 w228 opkIdW w9 : BitVec 32)
    (h13 : BitVec 16) (q15 q23 : BitVec 64) (b31 : BitVec 8) : Prop :=
  match optId, optPk with
  | none, none => True
  | some id, some pk =>
    opkIdW = id ∧
    pk.bytes.toList = [b0, b1, b2, b3, b4, b5, b6] ++ [w228.truncate 8] ++ [w224.truncate 8] ++
      leBytes32 w9 ++ leBytes16 h13 ++ leBytes64 q15 ++ leBytes64 q23 ++ [b31]
  | _, _ => False

private theorem elimUninit_step {Q : SepProp} [AtomSep.IPM.ElimUninit Q]
    (p : BitVec 64) (n : Nat) (R : SepProp)
    (hk : ∀ bs : List (BitVec 8), bs.length = n → (ptsTo p .full bs ∗ R) ⊢ Q) :
    (ptsToUninit p n ∗ R) ⊢ Q :=
  AtomSep.IPM.ElimUninit.elim_uninit p n R hk

private theorem elimUninit_open_opkStageBHold {R Q : SepProp} [AtomSep.IPM.ElimUninit Q]
    (spF : BitVec 64) (optId : Option (BitVec 32)) (optPk : Option PublicKey)
    (hk :
      ∀ (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) (w224 w228 opkIdW w9 : BitVec 32)
        (h13 : BitVec 16) (q15 q23 : BitVec 64) (b31 : BitVec 8),
        OpkBytesRel optId optPk b0 b1 b2 b3 b4 b5 b6 w224 w228 opkIdW w9 h13 q15 q23 b31 →
        (ptsToU32 (spF + 224#64) .full w224 ∗ ptsToU32 (spF + 228#64) .full w228 ∗
          ptsToU64 (spF + 232#64) .full q15 ∗ ptsToU32 (spF + 284#64) .full opkIdW ∗
          ptsToU32 (spF + 768#64) .full w9 ∗ ptsToU16 (spF + 772#64) .full h13 ∗
          ptsToU64 (spF + 800#64) .full q23 ∗ ptsToU8 (spF + 808#64) .full b31 ∗
          ptsTo (spF + 896#64) .full [b0, b1, b2, b3, b4, b5, b6] ∗ R) ⊢ Q) :
    (OpkStageBHold spF optId optPk ∗ R) ⊢ Q := by
  rcases optId with _ | opkId <;> rcases optPk with _ | opkPk <;> dsimp only [OpkStageBHold]
  · have h224s : ptsToUninit (spF + 224#64) 16 =
        ptsToUninit (spF + 224#64) 4 ∗ ptsToUninit (spF + 228#64) 4 ∗ ptsToUninit (spF + 232#64) 8 := by
      rw [ptsToUninit_add (addr := spF + 224#64) (m := 4) (n := 12) (by decide),
          ptsToUninit_add (addr := (spF + 224#64) + 4#64) (m := 4) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have h768s : ptsToUninit (spF + 768#64) 6 =
        ptsToUninit (spF + 768#64) 4 ∗ ptsToUninit (spF + 772#64) 2 := by
      rw [ptsToUninit_add (addr := spF + 768#64) (m := 4) (n := 2) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have h800s : ptsToUninit (spF + 800#64) 9 =
        ptsToUninit (spF + 800#64) 8 ∗ ptsToUninit (spF + 808#64) 1 := by
      rw [ptsToUninit_add (addr := spF + 800#64) (m := 8) (n := 1) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [h224s, h768s, h800s]
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (spF + 224#64) 4 ∗ _) ?_
    refine elimUninit_step (spF + 224#64) 4 _ fun a224 ha224 => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (spF + 228#64) 4 ∗ _) ?_
    refine elimUninit_step (spF + 228#64) 4 _ fun a228 ha228 => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (spF + 232#64) 8 ∗ _) ?_
    refine elimUninit_step (spF + 232#64) 8 _ fun a232 ha232 => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (spF + 284#64) 4 ∗ _) ?_
    refine elimUninit_step (spF + 284#64) 4 _ fun a284 ha284 => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (spF + 768#64) 4 ∗ _) ?_
    refine elimUninit_step (spF + 768#64) 4 _ fun a768 ha768 => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (spF + 772#64) 2 ∗ _) ?_
    refine elimUninit_step (spF + 772#64) 2 _ fun a772 ha772 => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (spF + 800#64) 8 ∗ _) ?_
    refine elimUninit_step (spF + 800#64) 8 _ fun a800 ha800 => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (spF + 808#64) 1 ∗ _) ?_
    refine elimUninit_step (spF + 808#64) 1 _ fun a808 ha808 => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (spF + 896#64) 7 ∗ _) ?_
    refine elimUninit_step (spF + 896#64) 7 _ fun a896 ha896 => ?_
    rcases a808 with _ | ⟨b31, _ | _⟩ <;> simp at ha808
    rcases a896 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at ha896
    refine Entails.trans ?_
      (hk b0 b1 b2 b3 b4 b5 b6 (word32OfBytesLE a224 0) (word32OfBytesLE a228 0)
        (word32OfBytesLE a284 0) (word32OfBytesLE a768 0) (word16OfBytesLE a772 0)
        (word64OfBytesLE a232 0) (word64OfBytesLE a800 0) b31 trivial)
    dsimp only [ptsToU64, ptsToU32, ptsToU16, ptsToU8]
    rw [leBytes32_word32_exact ha224, leBytes32_word32_exact ha228, leBytes64_word64_exact ha232,
        leBytes32_word32_exact ha284, leBytes32_word32_exact ha768, leBytes16_word16_exact ha772,
        leBytes64_word64_exact ha800]
    sep_perm
  · exact AtomSep.pure_sepConj_elim_left fun h => False.elim h
  · exact AtomSep.pure_sepConj_elim_left fun h => False.elim h
  · refine sepExists_l fun b0 => sepExists_l fun b1 => sepExists_l fun b2 => sepExists_l fun b3 =>
      sepExists_l fun b4 => sepExists_l fun b5 => sepExists_l fun b6 => sepExists_l fun b7 =>
      sepExists_l fun b8 => sepExists_l fun w9 => sepExists_l fun h13 => sepExists_l fun q15 =>
      sepExists_l fun q23 => sepExists_l fun b31 => pure_l fun hEq => ?_
    have hTr8 : ∀ b : BitVec 8, (b.zeroExtend 32).truncate 8 = b := fun b => by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    refine Entails.trans (by sep_perm)
      (hk b0 b1 b2 b3 b4 b5 b6 (b8.zeroExtend 32) (b7.zeroExtend 32) opkId w9 h13 q15 q23 b31
        ⟨rfl, by simpa [hTr8] using hEq⟩)

/-- Retained caller half-witness for `PreKeyBundleOwn` across `handshake::initiate`. -/
private def BundleHalfWitness (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (spkSigBuf kpkSigBuf kpkBoxPtr : BitVec 64) (spkSig kpkSig kpkRaw : List (BitVec 8))
    (spkPk : PublicKey) (spkId kpkId regId : BitVec 32) (rDev : BitVec 8)
    (ik : IdentityKey) (optId : Option (BitVec 32)) (optPk : Option PublicKey)
    (padSpk4 padKpk4 padEnd2 : List (BitVec 8)) : SepProp :=
  VecHalfWitness block ptr 64 spkSigBuf spkSig ∗
  PublicKeyAt (ptr + 0x18#64) dqHalf spkPk ∗
  ptsToU32 (ptr + 0x38#64) dqHalf spkId ∗
  ptsTo (ptr + 0x3c#64) dqHalf padSpk4 ∗
  VecHalfWitness block (ptr + 0x40#64) 64 kpkSigBuf kpkSig ∗
  BoxSliceHalfWitness block (ptr + 0x58#64) kpkBoxPtr kpkRaw ∗
  ptsToU32 (ptr + 0x68#64) dqHalf kpkId ∗
  ptsTo (ptr + 0x6c#64) dqHalf padKpk4 ∗
  OptPreKeyIdAt (ptr + 0x70#64) dqHalf optId ∗
  IdentityKeyAt (ptr + 0x78#64) dqHalf ik ∗
  ptsToU32 (ptr + 0x98#64) dqHalf regId ∗
  OptPublicKeyAt (ptr + 0x9c#64) dqHalf optPk ∗
  ptsToU8 (ptr + 0xbd#64) dqHalf rDev ∗
  ptsTo (ptr + 0xbe#64) dqHalf padEnd2

private theorem vecU8Tail_exact64 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (bs : List (BitVec 8)) (h64 : bs.length = 64) :
    block p 64 ⊢ VecU8Tail block 64 p .full bs := by
  unfold VecU8Tail
  simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte, h64, Nat.sub_self, AtomSep.ptsToUninit_zero,
    AtomSep.emp_sepConj]
  exact Entails.rfl

private theorem bupd_vec_unborrow_raw (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8)) :
    (RustVecU8Own block hdrPtr dqHalf bs ∗ VecHalfWitness block hdrPtr cap bufPtr bs) ⊢
      |==> (ptsToUninit hdrPtr 24 ∗ RawHeapBuf block cap bufPtr) := by
  refine Entails.trans (sepConj_mono_left _ (rustVecU8Own_open_slice block hdrPtr dqHalf bs)) ?_
  refine sepExists_l fun cap' => sepExists_l fun bufPtr' => pure_l fun _ => ?_
  unfold VecHalfWitness
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) ?_
  refine pure_l fun hWit => ?_
  rcases hWit with ⟨_, hle, _, hne, _⟩
  have htail_emp : VecU8Tail block cap' bufPtr' dqHalf bs = emp := by
    unfold VecU8Tail; split_ifs with hc hdq
    · rfl
    · exact absurd hdq MainRun1b.dqHalf_ne_full
    · rfl
  rw [htail_emp]
  have hm0 := ptsToU64_rejoin_half hdrPtr (BitVec.ofNat 64 cap') (BitVec.ofNat 64 cap)
  have hm1 := ptsToU64_rejoin_half (hdrPtr + 8#64) bufPtr' bufPtr
  have hm2 := ptsToU64_rejoin_half (hdrPtr + 16#64) (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 bs.length)
  dsimp only [dqHalf] at hm0 hm1 hm2 ⊢
  refine Entails.trans (by simp only [AtomSep.sepConj_emp]; sep_perm :
    _ ⊢ (ptsToU64 hdrPtr (Dfrac.own AtomSep.Qp.half) (BitVec.ofNat 64 cap') ∗
          ptsToU64 hdrPtr (Dfrac.own AtomSep.Qp.half) (BitVec.ofNat 64 cap)) ∗
        (ptsToU64 (hdrPtr + 8#64) (Dfrac.own AtomSep.Qp.half) bufPtr' ∗
          ptsToU64 (hdrPtr + 8#64) (Dfrac.own AtomSep.Qp.half) bufPtr) ∗
        (ptsToU64 (hdrPtr + 16#64) (Dfrac.own AtomSep.Qp.half) (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (hdrPtr + 16#64) (Dfrac.own AtomSep.Qp.half) (BitVec.ofNat 64 bs.length)) ∗
        (ptsTo bufPtr' (Dfrac.own AtomSep.Qp.half) bs ∗
          ptsTo bufPtr (Dfrac.own AtomSep.Qp.half) bs ∗
          VecU8Tail block cap bufPtr .full bs)) ?_
  refine Entails.trans (sepConj_mono hm0 (sepConj_mono hm1 (sepConj_mono hm2 Entails.rfl))) ?_
  refine pure_l fun _ => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜bufPtr' = bufPtr⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ⌜BitVec.ofNat 64 bs.length = BitVec.ofNat 64 bs.length⌝ ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr' (Dfrac.own AtomSep.Qp.half) bs ∗
        ptsTo bufPtr (Dfrac.own AtomSep.Qp.half) bs ∗
        VecU8Tail block cap bufPtr .full bs) ?_
  refine AtomSep.pure_sepConj_elim_left fun hptr => ?_
  subst hptr
  have hm_bs := ptsTo_rejoin_half bufPtr' bs bs rfl
  dsimp only [dqHalf] at hm_bs
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo bufPtr' (Dfrac.own AtomSep.Qp.half) bs ∗ ptsTo bufPtr' (Dfrac.own AtomSep.Qp.half) bs) ∗
        (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (hdrPtr + 8#64) .full bufPtr' ∗
          ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length)) ∗
        VecU8Tail block cap bufPtr' .full bs ∗
        ⌜BitVec.ofNat 64 bs.length = BitVec.ofNat 64 bs.length⌝) ?_
  refine Entails.trans (sepConj_mono_left _ hm_bs) (pure_l fun _ => ?_)
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜BitVec.ofNat 64 bs.length = BitVec.ofNat 64 bs.length⌝ ∗
        (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (hdrPtr + 8#64) .full bufPtr' ∗
          ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length)) ∗
        (ptsTo bufPtr' .full bs ∗ VecU8Tail block cap bufPtr' .full bs)) ?_
  refine AtomSep.pure_sepConj_elim_left fun _ => ?_
  exact Entails.trans (sepConj_mono (bupd_forget_u64_3 hdrPtr _ _ _ rfl rfl)
    (bupd_vecTail_to_raw block cap bufPtr' bs hle hne)) (bupd_merge _ _)

private theorem bupd_boxSlice_unborrow_raw (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (bs : List (BitVec 8)) :
    (RustBoxSliceOwn block hdrPtr dqHalf bs ∗ BoxSliceHalfWitness block hdrPtr bufPtr bs) ⊢
      |==> (ptsToUninit hdrPtr 16 ∗ RawHeapBuf block bs.length bufPtr) := by
  unfold RustBoxSliceOwn BoxSliceHalfWitness
  refine sepExists_l fun bufPtr' => pure_l fun _ => ?_
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) ?_
  refine pure_l fun hWit => ?_
  rcases hWit with ⟨_, _, hne, _⟩
  have hm0 := ptsToU64_rejoin_half hdrPtr bufPtr' bufPtr
  have hm1 := ptsToU64_rejoin_half (hdrPtr + 8#64) (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 bs.length)
  dsimp only [dqHalf] at hm0 hm1 ⊢
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 hdrPtr (Dfrac.own AtomSep.Qp.half) bufPtr' ∗
          ptsToU64 hdrPtr (Dfrac.own AtomSep.Qp.half) bufPtr) ∗
        (ptsToU64 (hdrPtr + 8#64) (Dfrac.own AtomSep.Qp.half) (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (hdrPtr + 8#64) (Dfrac.own AtomSep.Qp.half) (BitVec.ofNat 64 bs.length)) ∗ _) ?_
  refine Entails.trans (sepConj_mono hm0 (sepConj_mono hm1 Entails.rfl)) ?_
  refine pure_l fun hptr => ?_
  subst hptr
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜BitVec.ofNat 64 bs.length = BitVec.ofNat 64 bs.length⌝ ∗
        ptsToU64 hdrPtr .full bufPtr' ∗
        ptsToU64 (hdrPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        (if bs.length = 0 then emp
         else ptsTo bufPtr' (Dfrac.own AtomSep.Qp.half) bs ∗
           if Dfrac.own AtomSep.Qp.half = .full then block bufPtr' bs.length else emp) ∗
        (if bs.length = 0 then emp
         else ptsTo bufPtr' (Dfrac.own AtomSep.Qp.half) bs ∗ block bufPtr' bs.length)) ?_
  refine AtomSep.pure_sepConj_elim_left fun _ => ?_
  by_cases hl0 : bs.length = 0
  · simp only [hl0, ↓reduceIte, AtomSep.sepConj_emp]
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsToU64 hdrPtr .full bufPtr' ∗ ptsToU64 (hdrPtr + 8#64) .full 0#64) ?_
    refine Entails.trans (bupd_forget_u64_2 hdrPtr _ _ rfl) (bupd_mono ?_)
    rw [rawHeapBuf_zero, AtomSep.sepConj_emp]; exact Entails.rfl
  · have hNeFull : Dfrac.own AtomSep.Qp.half ≠ Dfrac.full := MainRun1b.dqHalf_ne_full
    simp only [hl0, hNeFull, ↓reduceIte, AtomSep.sepConj_emp]
    have hm_bs := ptsTo_rejoin_half bufPtr' bs bs rfl
    dsimp only [dqHalf] at hm_bs
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo bufPtr' (Dfrac.own AtomSep.Qp.half) bs ∗ ptsTo bufPtr' (Dfrac.own AtomSep.Qp.half) bs) ∗
          (ptsToU64 hdrPtr .full bufPtr' ∗ ptsToU64 (hdrPtr + 8#64) .full (BitVec.ofNat 64 bs.length)) ∗
          block bufPtr' bs.length) ?_
    refine Entails.trans (sepConj_mono_left _ hm_bs) (pure_l fun _ => ?_)
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 hdrPtr .full bufPtr' ∗ ptsToU64 (hdrPtr + 8#64) .full (BitVec.ofNat 64 bs.length)) ∗
          (ptsTo bufPtr' .full bs ∗ block bufPtr' bs.length)) ?_
    refine Entails.trans (sepConj_mono (bupd_forget_u64_2 hdrPtr _ _ rfl)
      (Entails.trans (sepConj_mono_left _ (bupd_forget_bytes bufPtr' bs rfl))
        (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)))) (bupd_merge _ _)
    rw [rawHeapBuf_ne_zero block bufPtr' hl0]
    exact pure_sepConj_intro_left hne Entails.rfl

private theorem bupd_optPreKeyId_merge_forget (p : BitVec 64) (opt : Option (BitVec 32)) :
    (OptPreKeyIdAt p dqHalf opt ∗ OptPreKeyIdAt p dqHalf opt) ⊢ |==> ptsToUninit p 8 := by
  cases opt with
  | none =>
    unfold OptPreKeyIdAt
    refine sepExists_l fun t1 => pure_l fun ⟨_, ht1⟩ => ?_
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) ?_
    refine sepExists_l fun t2 => pure_l fun ⟨_, ht2⟩ => ?_
    have h1 := ptsTo_rejoin_half p (leBytes32 0#32) (leBytes32 0#32) rfl
    have h2 := ptsTo_rejoin_half (p + 4#64) t1 t2 (by omega)
    dsimp only [ptsToU32, dqHalf] at h1 h2 ⊢
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo p (Dfrac.own AtomSep.Qp.half) (leBytes32 0#32) ∗
            ptsTo p (Dfrac.own AtomSep.Qp.half) (leBytes32 0#32)) ∗
          (ptsTo (p + 4#64) (Dfrac.own AtomSep.Qp.half) t1 ∗
            ptsTo (p + 4#64) (Dfrac.own AtomSep.Qp.half) t2)) ?_
    refine Entails.trans (sepConj_mono h1 h2) (pure_l fun _ => ?_)
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (pure_l fun _ => ?_)
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) ?_
    refine Entails.trans (sepConj_mono (bupd_forget_bytes p (leBytes32 0#32) (n := 4) (by decide))
      (bupd_forget_bytes (p + 4#64) t2 ht2)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
    exact Entails.of_eq (ptsToUninit_add (addr := p) (m := 4) (n := 4) (by decide)).symm
  | some id =>
    unfold OptPreKeyIdAt
    refine pure_l fun _ => ?_
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (pure_l fun _ => ?_)
    have h1 := ptsTo_rejoin_half p (leBytes32 1#32) (leBytes32 1#32) rfl
    have h2 := ptsTo_rejoin_half (p + 4#64) (leBytes32 id) (leBytes32 id) rfl
    dsimp only [ptsToU32, dqHalf] at h1 h2 ⊢
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo p (Dfrac.own AtomSep.Qp.half) (leBytes32 1#32) ∗
            ptsTo p (Dfrac.own AtomSep.Qp.half) (leBytes32 1#32)) ∗
          (ptsTo (p + 4#64) (Dfrac.own AtomSep.Qp.half) (leBytes32 id) ∗
            ptsTo (p + 4#64) (Dfrac.own AtomSep.Qp.half) (leBytes32 id))) ?_
    refine Entails.trans (sepConj_mono h1 h2) (pure_l fun _ => ?_)
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (pure_l fun _ => ?_)
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) ?_
    refine Entails.trans (sepConj_mono (bupd_forget_bytes p (leBytes32 1#32) (n := 4) (by decide))
      (bupd_forget_bytes (p + 4#64) (leBytes32 id) (n := 4) (by simp))) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
    exact Entails.of_eq (ptsToUninit_add (addr := p) (m := 4) (n := 4) (by decide)).symm

private theorem bupd_optPublicKey_merge_forget (p : BitVec 64) (opt : Option PublicKey) :
    (OptPublicKeyAt p dqHalf opt ∗ OptPublicKeyAt p dqHalf opt) ⊢ |==> ptsToUninit p 33 := by
  cases opt with
  | none =>
    unfold OptPublicKeyAt
    refine sepExists_l fun t1 => pure_l fun ⟨_, ht1⟩ => ?_
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) ?_
    refine sepExists_l fun t2 => pure_l fun ⟨_, ht2⟩ => ?_
    have h1 := ptsTo_rejoin_half p [0#8] [0#8] rfl
    have h2 := ptsTo_rejoin_half (p + 1#64) t1 t2 (by omega)
    dsimp only [ptsToU8, dqHalf] at h1 h2 ⊢
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo p (Dfrac.own AtomSep.Qp.half) [0#8] ∗
            ptsTo p (Dfrac.own AtomSep.Qp.half) [0#8]) ∗
          (ptsTo (p + 1#64) (Dfrac.own AtomSep.Qp.half) t1 ∗
            ptsTo (p + 1#64) (Dfrac.own AtomSep.Qp.half) t2)) ?_
    refine Entails.trans (sepConj_mono h1 h2) (pure_l fun _ => ?_)
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (pure_l fun _ => ?_)
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) ?_
    refine Entails.trans (sepConj_mono (bupd_forget_bytes p [0#8] rfl)
      (bupd_forget_bytes (p + 1#64) t2 ht2)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
    exact Entails.of_eq (ptsToUninit_add (addr := p) (m := 1) (n := 32) (by decide)).symm
  | some pk =>
    unfold OptPublicKeyAt PublicKeyAt
    refine pure_l fun _ => ?_
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (pure_l fun _ => ?_)
    refine Entails.trans (by sep_perm :
      _ ⊢ ⌜(p + 1#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ⌜(p + 1#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
          ptsToU8 p dqHalf 1#8 ∗ ptsToU8 p dqHalf 1#8 ∗
          ptsTo (p + 1#64) dqHalf pk.bytes.toList ∗ ptsTo (p + 1#64) dqHalf pk.bytes.toList) ?_
    refine AtomSep.pure_sepConj_elim_left fun _ => AtomSep.pure_sepConj_elim_left fun _ => ?_
    have h1 := ptsTo_rejoin_half p [1#8] [1#8] rfl
    have h2 := ptsTo_rejoin_half (p + 1#64) pk.bytes.toList pk.bytes.toList rfl
    dsimp only [ptsToU8, dqHalf] at h1 h2 ⊢
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo p (Dfrac.own AtomSep.Qp.half) [1#8] ∗
            ptsTo p (Dfrac.own AtomSep.Qp.half) [1#8]) ∗
          (ptsTo (p + 1#64) (Dfrac.own AtomSep.Qp.half) pk.bytes.toList ∗
            ptsTo (p + 1#64) (Dfrac.own AtomSep.Qp.half) pk.bytes.toList)) ?_
    refine Entails.trans (sepConj_mono h1 h2) (pure_l fun _ => ?_)
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (pure_l fun _ => ?_)
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) ?_
    refine Entails.trans (sepConj_mono (bupd_forget_bytes p [1#8] (n := 1) rfl)
      (bupd_forget_bytes (p + 1#64) pk.bytes.toList (n := 32) (by simp))) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
    exact Entails.of_eq (ptsToUninit_add (addr := p) (m := 1) (n := 32) (by decide)).symm

private theorem bupd_publicKey_merge_forget (p : BitVec 64) (pk : PublicKey) :
    (PublicKeyAt p dqHalf pk ∗ PublicKeyAt p dqHalf pk) ⊢ |==> ptsToUninit p 32 := by
  unfold PublicKeyAt
  refine pure_l fun _ => ?_
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (pure_l fun _ => ?_)
  refine Entails.trans (ptsTo_rejoin_half p pk.bytes.toList pk.bytes.toList rfl)
    (AtomSep.pure_sepConj_elim_left fun _ => bupd_forget_bytes p pk.bytes.toList (n := 32) (by simp))

private theorem bupd_ptsTo_half_merge_forget (p : BitVec 64) (bs1 bs2 : List (BitVec 8)) {n : Nat}
    (h1 : bs1.length = n) (h2 : bs2.length = n) :
    (ptsTo p dqHalf bs1 ∗ ptsTo p dqHalf bs2) ⊢ |==> ptsToUninit p n := by
  refine Entails.trans (ptsTo_rejoin_half p bs1 bs2 (by omega))
    (AtomSep.pure_sepConj_elim_left fun _ => bupd_forget_bytes p bs2 h2)

/-- Splits the marshaled `PreKeyBundle` at `ptr` (`ab 0 + 1232#64`) into a `dqHalf`-borrowed
`PreKeyBundleOwn` for `handshake::initiate` and a `BundleHalfWitness` retaining exact heap pointers. -/
private theorem preKeyBundle_borrow_half (block : BitVec 64 → Nat → SepProp)
    (ptr spkSigBuf kpkSigBuf kpkBoxPtr : BitVec 64)
    (spkSig kpkSig kpkRaw : List (BitVec 8))
    (spkPk : PublicKey) (spkId kpkId regId : BitVec 32) (rDev : BitVec 8)
    (ik : IdentityKey) (optId : Option (BitVec 32)) (optPk : Option PublicKey)
    (padSpk4 padKpk4 padEnd2 : List (BitVec 8))
    (hPtr192 : ptr.toNat + 192 ≤ 2 ^ 64)
    (hSpk64 : spkSig.length = 64) (hSpkNe : spkSigBuf ≠ 0#64) (hSpkBnd : spkSigBuf.toNat + 64 ≤ 2 ^ 64)
    (hKpk64 : kpkSig.length = 64) (hKpkNe : kpkSigBuf ≠ 0#64) (hKpkBnd : kpkSigBuf.toNat + 64 ≤ 2 ^ 64)
    (hRaw63 : kpkRaw.length < 2 ^ 63) (hBoxNe : kpkBoxPtr ≠ 0#64) (hBoxBnd : kpkBoxPtr.toNat + kpkRaw.length ≤ 2 ^ 64)
    (hP1 : padSpk4.length = 4) (hP2 : padKpk4.length = 4) (hP3 : padEnd2.length = 2) :
    (ptsToU64 ptr .full 64#64 ∗ ptsToU64 (ptr + 8#64) .full spkSigBuf ∗
      ptsToU64 (ptr + 16#64) .full 64#64 ∗ ptsTo spkSigBuf .full spkSig ∗ block spkSigBuf 64 ∗
      PublicKeyAt (ptr + 0x18#64) .full spkPk ∗
      ptsToU32 (ptr + 0x38#64) .full spkId ∗ ptsTo (ptr + 0x3c#64) .full padSpk4 ∗
      ptsToU64 (ptr + 0x40#64) .full 64#64 ∗ ptsToU64 (ptr + 0x48#64) .full kpkSigBuf ∗
      ptsToU64 (ptr + 0x50#64) .full 64#64 ∗ ptsTo kpkSigBuf .full kpkSig ∗ block kpkSigBuf 64 ∗
      ptsToU64 (ptr + 0x58#64) .full kpkBoxPtr ∗
      ptsToU64 (ptr + 0x60#64) .full (BitVec.ofNat 64 kpkRaw.length) ∗
      (if kpkRaw.length = 0 then emp else ptsTo kpkBoxPtr .full kpkRaw ∗ block kpkBoxPtr kpkRaw.length) ∗
      ptsToU32 (ptr + 0x68#64) .full kpkId ∗ ptsTo (ptr + 0x6c#64) .full padKpk4 ∗
      OptPreKeyIdAt (ptr + 0x70#64) .full optId ∗
      IdentityKeyAt (ptr + 0x78#64) .full ik ∗
      ptsToU32 (ptr + 0x98#64) .full regId ∗
      OptPublicKeyAt (ptr + 0x9c#64) .full optPk ∗
      ptsToU8 (ptr + 0xbd#64) .full rDev ∗ ptsTo (ptr + 0xbe#64) .full padEnd2) ⊢
      PreKeyBundleOwn block ptr dqHalf
        { registrationId := regId, deviceId := rDev, preKeyId := optId, preKeyPublic := optPk,
          signedPreKeyId := spkId, signedPreKeyPublic := spkPk, signedPreKeySig := spkSig,
          kyberPreKeyId := kpkId, kyberPreKeyPublicRaw := kpkRaw, kyberPreKeySig := kpkSig,
          identityKey := ik } ∗
      BundleHalfWitness block ptr spkSigBuf kpkSigBuf kpkBoxPtr spkSig kpkSig kpkRaw
        spkPk spkId kpkId regId rDev ik optId optPk padSpk4 padKpk4 padEnd2 := by
  have hBnd40 : (ptr + 0x40#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0x40#64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hBnd58 : (ptr + 0x58#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0x58#64 : BitVec 64).toNat = 88 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hV1 := rustVecU8_borrow_half block (hdrPtr := ptr) (bufPtr := spkSigBuf) (cap := 64) (bs := spkSig)
    (by omega) (by omega) (by decide) hSpkNe hSpkBnd
  rw [hSpk64] at hV1
  have hV2 := rustVecU8_borrow_half block (hdrPtr := ptr + 0x40#64) (bufPtr := kpkSigBuf) (cap := 64) (bs := kpkSig)
    hBnd40 (by omega) (by decide) hKpkNe hKpkBnd
  rw [hKpk64] at hV2; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hV2
  have hBox := rustBoxSlice_borrow_half block (hdrPtr := ptr + 0x58#64) (bufPtr := kpkBoxPtr) (bs := kpkRaw)
    hBnd58 hRaw63 hBoxNe hBoxBnd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hBox
  have hPkSplit : ∀ (p : BitVec 64) (pk : PublicKey),
      PublicKeyAt p .full pk ⊢ PublicKeyAt p dqHalf pk ∗ PublicKeyAt p dqHalf pk := fun p pk => by
    unfold PublicKeyAt
    refine AtomSep.pure_sepConj_elim_left fun hp => ?_
    rw [ptsTo_half_split p pk.bytes.toList]
    exact sepConj_mono (pure_sepConj_intro_left hp Entails.rfl) (pure_sepConj_intro_left hp Entails.rfl)
  have hOptIdSplit : OptPreKeyIdAt (ptr + 0x70#64) .full optId ⊢
      OptPreKeyIdAt (ptr + 0x70#64) dqHalf optId ∗ OptPreKeyIdAt (ptr + 0x70#64) dqHalf optId := by
    cases optId with
    | none =>
      unfold OptPreKeyIdAt; dsimp only [ptsToU32]
      refine AtomSep.sepExists_elim fun t4 => AtomSep.pure_sepConj_elim_left fun hp => ?_
      rw [ptsTo_half_split (ptr + 0x70#64) (leBytes32 0#32), ptsTo_half_split (ptr + 0x70#64 + 4#64) t4]
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo (ptr + 0x70#64) dqHalf (leBytes32 0#32) ∗ ptsTo (ptr + 0x70#64 + 4#64) dqHalf t4) ∗
            (ptsTo (ptr + 0x70#64) dqHalf (leBytes32 0#32) ∗ ptsTo (ptr + 0x70#64 + 4#64) dqHalf t4)) ?_
      exact sepConj_mono
        (Entails.trans (pure_sepConj_intro_left hp Entails.rfl)
          (sepExists_intro (fun tail4 => ⌜(ptr + 0x70#64).toNat + 8 ≤ 2 ^ 64 ∧ tail4.length = 4⌝ ∗
            ptsTo (ptr + 0x70#64) dqHalf (leBytes32 0#32) ∗ ptsTo (ptr + 0x70#64 + 4#64) dqHalf tail4) t4))
        (Entails.trans (pure_sepConj_intro_left hp Entails.rfl)
          (sepExists_intro (fun tail4 => ⌜(ptr + 0x70#64).toNat + 8 ≤ 2 ^ 64 ∧ tail4.length = 4⌝ ∗
            ptsTo (ptr + 0x70#64) dqHalf (leBytes32 0#32) ∗ ptsTo (ptr + 0x70#64 + 4#64) dqHalf tail4) t4))
    | some id =>
      unfold OptPreKeyIdAt; dsimp only [ptsToU32]
      refine AtomSep.pure_sepConj_elim_left fun hp => ?_
      rw [ptsTo_half_split (ptr + 0x70#64) (leBytes32 1#32), ptsTo_half_split (ptr + 0x70#64 + 4#64) (leBytes32 id)]
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo (ptr + 0x70#64) dqHalf (leBytes32 1#32) ∗ ptsTo (ptr + 0x70#64 + 4#64) dqHalf (leBytes32 id)) ∗
            (ptsTo (ptr + 0x70#64) dqHalf (leBytes32 1#32) ∗ ptsTo (ptr + 0x70#64 + 4#64) dqHalf (leBytes32 id))) ?_
      exact sepConj_mono (pure_sepConj_intro_left hp Entails.rfl) (pure_sepConj_intro_left hp Entails.rfl)
  have hOptPkSplit : OptPublicKeyAt (ptr + 0x9c#64) .full optPk ⊢
      OptPublicKeyAt (ptr + 0x9c#64) dqHalf optPk ∗ OptPublicKeyAt (ptr + 0x9c#64) dqHalf optPk := by
    cases optPk with
    | none =>
      unfold OptPublicKeyAt; dsimp only [ptsToU8]
      refine AtomSep.sepExists_elim fun t32 => AtomSep.pure_sepConj_elim_left fun hp => ?_
      rw [ptsTo_half_split (ptr + 0x9c#64) [0#8], ptsTo_half_split (ptr + 0x9c#64 + 1#64) t32]
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo (ptr + 0x9c#64) dqHalf [0#8] ∗ ptsTo (ptr + 0x9c#64 + 1#64) dqHalf t32) ∗
            (ptsTo (ptr + 0x9c#64) dqHalf [0#8] ∗ ptsTo (ptr + 0x9c#64 + 1#64) dqHalf t32)) ?_
      exact sepConj_mono
        (Entails.trans (pure_sepConj_intro_left hp Entails.rfl)
          (sepExists_intro (fun tail32 => ⌜(ptr + 0x9c#64).toNat + 33 ≤ 2 ^ 64 ∧ tail32.length = 32⌝ ∗
            ptsTo (ptr + 0x9c#64) dqHalf [0#8] ∗ ptsTo (ptr + 0x9c#64 + 1#64) dqHalf tail32) t32))
        (Entails.trans (pure_sepConj_intro_left hp Entails.rfl)
          (sepExists_intro (fun tail32 => ⌜(ptr + 0x9c#64).toNat + 33 ≤ 2 ^ 64 ∧ tail32.length = 32⌝ ∗
            ptsTo (ptr + 0x9c#64) dqHalf [0#8] ∗ ptsTo (ptr + 0x9c#64 + 1#64) dqHalf tail32) t32))
    | some pk =>
      unfold OptPublicKeyAt; dsimp only [ptsToU8]
      refine AtomSep.pure_sepConj_elim_left fun hp => ?_
      rw [ptsTo_half_split (ptr + 0x9c#64) [1#8]]
      refine Entails.trans (sepConj_mono_right _ (hPkSplit (ptr + 0x9c#64 + 1#64) pk)) ?_
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo (ptr + 0x9c#64) dqHalf [1#8] ∗ PublicKeyAt (ptr + 0x9c#64 + 1#64) dqHalf pk) ∗
            (ptsTo (ptr + 0x9c#64) dqHalf [1#8] ∗ PublicKeyAt (ptr + 0x9c#64 + 1#64) dqHalf pk)) ?_
      exact sepConj_mono (pure_sepConj_intro_left hp Entails.rfl) (pure_sepConj_intro_left hp Entails.rfl)
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 ptr .full 64#64 ∗ ptsToU64 (ptr + 8#64) .full spkSigBuf ∗
          ptsToU64 (ptr + 16#64) .full 64#64 ∗ ptsTo spkSigBuf .full spkSig ∗ block spkSigBuf 64) ∗
        (ptsToU64 (ptr + 0x40#64) .full 64#64 ∗ ptsToU64 (ptr + 0x48#64) .full kpkSigBuf ∗
          ptsToU64 (ptr + 0x50#64) .full 64#64 ∗ ptsTo kpkSigBuf .full kpkSig ∗ block kpkSigBuf 64) ∗
        (ptsToU64 (ptr + 0x58#64) .full kpkBoxPtr ∗
          ptsToU64 (ptr + 0x60#64) .full (BitVec.ofNat 64 kpkRaw.length) ∗
          (if kpkRaw.length = 0 then emp else ptsTo kpkBoxPtr .full kpkRaw ∗ block kpkBoxPtr kpkRaw.length)) ∗
        PublicKeyAt (ptr + 0x18#64) .full spkPk ∗
        IdentityKeyAt (ptr + 0x78#64) .full ik ∗
        OptPreKeyIdAt (ptr + 0x70#64) .full optId ∗
        OptPublicKeyAt (ptr + 0x9c#64) .full optPk ∗
        ptsToU32 (ptr + 0x38#64) .full spkId ∗ ptsTo (ptr + 0x3c#64) .full padSpk4 ∗
        ptsToU32 (ptr + 0x68#64) .full kpkId ∗ ptsTo (ptr + 0x6c#64) .full padKpk4 ∗
        ptsToU32 (ptr + 0x98#64) .full regId ∗ ptsToU8 (ptr + 0xbd#64) .full rDev ∗
        ptsTo (ptr + 0xbe#64) .full padEnd2) ?_
  have hB1 : (ptsToU64 ptr .full 64#64 ∗ ptsToU64 (ptr + 8#64) .full spkSigBuf ∗
      ptsToU64 (ptr + 16#64) .full 64#64 ∗ ptsTo spkSigBuf .full spkSig ∗ block spkSigBuf 64) ⊢
      RustVecU8Own block ptr dqHalf spkSig ∗ VecHalfWitness block ptr 64 spkSigBuf spkSig :=
    Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (vecU8Tail_exact64 block spkSigBuf spkSig hSpk64))))) hV1
  have hB2 : (ptsToU64 (ptr + 0x40#64) .full 64#64 ∗ ptsToU64 (ptr + 0x48#64) .full kpkSigBuf ∗
      ptsToU64 (ptr + 0x50#64) .full 64#64 ∗ ptsTo kpkSigBuf .full kpkSig ∗ block kpkSigBuf 64) ⊢
      RustVecU8Own block (ptr + 0x40#64) dqHalf kpkSig ∗
      VecHalfWitness block (ptr + 0x40#64) 64 kpkSigBuf kpkSig :=
    Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (vecU8Tail_exact64 block kpkSigBuf kpkSig hKpk64))))) hV2
  refine Entails.trans (sepConj_mono hB1 (sepConj_mono hB2 (sepConj_mono hBox
    (sepConj_mono (hPkSplit (ptr + 0x18#64) spkPk)
      (sepConj_mono (hPkSplit (ptr + 0x78#64) ik.publicKey)
        (sepConj_mono hOptIdSplit (sepConj_mono hOptPkSplit Entails.rfl))))))) ?_
  dsimp only [ptsToU32, ptsToU8]
  rw [ptsTo_half_split (ptr + 0x38#64) (leBytes32 spkId),
      ptsTo_half_split (ptr + 0x3c#64) padSpk4,
      ptsTo_half_split (ptr + 0x68#64) (leBytes32 kpkId),
      ptsTo_half_split (ptr + 0x6c#64) padKpk4,
      ptsTo_half_split (ptr + 0x98#64) (leBytes32 regId),
      ptsTo_half_split (ptr + 0xbd#64) [rDev],
      ptsTo_half_split (ptr + 0xbe#64) padEnd2]
  unfold PreKeyBundleOwn BundleHalfWitness
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ padSpk4))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ padKpk4))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ padEnd2))
  refine Entails.trans (by dsimp only [ptsToU32, ptsToU8, IdentityKeyAt]; sep_perm :
    _ ⊢ (RustVecU8Own block ptr dqHalf spkSig ∗
          PublicKeyAt (ptr + 0x18#64) dqHalf spkPk ∗
          ptsToU32 (ptr + 0x38#64) dqHalf spkId ∗ ptsTo (ptr + 0x3c#64) dqHalf padSpk4 ∗
          RustVecU8Own block (ptr + 0x40#64) dqHalf kpkSig ∗
          RustBoxSliceOwn block (ptr + 0x58#64) dqHalf kpkRaw ∗
          ptsToU32 (ptr + 0x68#64) dqHalf kpkId ∗ ptsTo (ptr + 0x6c#64) dqHalf padKpk4 ∗
          OptPreKeyIdAt (ptr + 0x70#64) dqHalf optId ∗
          IdentityKeyAt (ptr + 0x78#64) dqHalf ik ∗
          ptsToU32 (ptr + 0x98#64) dqHalf regId ∗
          OptPublicKeyAt (ptr + 0x9c#64) dqHalf optPk ∗
          ptsToU8 (ptr + 0xbd#64) dqHalf rDev ∗ ptsTo (ptr + 0xbe#64) dqHalf padEnd2) ∗
        (VecHalfWitness block ptr 64 spkSigBuf spkSig ∗
          PublicKeyAt (ptr + 0x18#64) dqHalf spkPk ∗
          ptsToU32 (ptr + 0x38#64) dqHalf spkId ∗ ptsTo (ptr + 0x3c#64) dqHalf padSpk4 ∗
          VecHalfWitness block (ptr + 0x40#64) 64 kpkSigBuf kpkSig ∗
          BoxSliceHalfWitness block (ptr + 0x58#64) kpkBoxPtr kpkRaw ∗
          ptsToU32 (ptr + 0x68#64) dqHalf kpkId ∗ ptsTo (ptr + 0x6c#64) dqHalf padKpk4 ∗
          OptPreKeyIdAt (ptr + 0x70#64) dqHalf optId ∗
          IdentityKeyAt (ptr + 0x78#64) dqHalf ik ∗
          ptsToU32 (ptr + 0x98#64) dqHalf regId ∗
          OptPublicKeyAt (ptr + 0x9c#64) dqHalf optPk ∗
          ptsToU8 (ptr + 0xbd#64) dqHalf rDev ∗ ptsTo (ptr + 0xbe#64) dqHalf padEnd2)) ?_
  exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hPtr192, hP1, hP2, hP3⟩ Entails.rfl)

/-- Rejoins `PreKeyBundleOwn dqHalf ∗ BundleHalfWitness` back to `ptsToUninit ptr 192` plus
the three `RawHeapBuf`s (`spkSigBuf`, `kpkSigBuf`, `kpkBoxPtr`). -/
private theorem bupd_preKeyBundle_rejoin_half (block : BitVec 64 → Nat → SepProp)
    (ptr spkSigBuf kpkSigBuf kpkBoxPtr : BitVec 64)
    (spkSig kpkSig kpkRaw : List (BitVec 8))
    (spkPk : PublicKey) (spkId kpkId regId : BitVec 32) (rDev : BitVec 8)
    (ik : IdentityKey) (optId : Option (BitVec 32)) (optPk : Option PublicKey)
    (padSpk4 padKpk4 padEnd2 : List (BitVec 8))
    (hP1 : padSpk4.length = 4) (hP2 : padKpk4.length = 4) (hP3 : padEnd2.length = 2) :
    (PreKeyBundleOwn block ptr dqHalf
        { registrationId := regId, deviceId := rDev, preKeyId := optId, preKeyPublic := optPk,
          signedPreKeyId := spkId, signedPreKeyPublic := spkPk, signedPreKeySig := spkSig,
          kyberPreKeyId := kpkId, kyberPreKeyPublicRaw := kpkRaw, kyberPreKeySig := kpkSig,
          identityKey := ik } ∗
      BundleHalfWitness block ptr spkSigBuf kpkSigBuf kpkBoxPtr spkSig kpkSig kpkRaw
        spkPk spkId kpkId regId rDev ik optId optPk padSpk4 padKpk4 padEnd2) ⊢
      |==> (ptsToUninit ptr 192 ∗ RawHeapBuf block 64 spkSigBuf ∗
            RawHeapBuf block 64 kpkSigBuf ∗ RawHeapBuf block kpkRaw.length kpkBoxPtr) := by
  unfold PreKeyBundleOwn BundleHalfWitness
  refine sepExists_l fun p1' => sepExists_l fun p2' => sepExists_l fun p3' =>
    pure_l fun ⟨_, hp1', hp2', hp3'⟩ => ?_
  dsimp only [ptsToU32, ptsToU8, IdentityKeyAt]
  refine Entails.trans (by sep_perm :
    _ ⊢ (RustVecU8Own block ptr dqHalf spkSig ∗ VecHalfWitness block ptr 64 spkSigBuf spkSig) ∗
        (PublicKeyAt (ptr + 0x18#64) dqHalf spkPk ∗ PublicKeyAt (ptr + 0x18#64) dqHalf spkPk) ∗
        (ptsTo (ptr + 0x38#64) dqHalf (leBytes32 spkId) ∗ ptsTo (ptr + 0x38#64) dqHalf (leBytes32 spkId)) ∗
        (ptsTo (ptr + 0x3c#64) dqHalf p1' ∗ ptsTo (ptr + 0x3c#64) dqHalf padSpk4) ∗
        (RustVecU8Own block (ptr + 0x40#64) dqHalf kpkSig ∗ VecHalfWitness block (ptr + 0x40#64) 64 kpkSigBuf kpkSig) ∗
        (RustBoxSliceOwn block (ptr + 0x58#64) dqHalf kpkRaw ∗ BoxSliceHalfWitness block (ptr + 0x58#64) kpkBoxPtr kpkRaw) ∗
        (ptsTo (ptr + 0x68#64) dqHalf (leBytes32 kpkId) ∗ ptsTo (ptr + 0x68#64) dqHalf (leBytes32 kpkId)) ∗
        (ptsTo (ptr + 0x6c#64) dqHalf p2' ∗ ptsTo (ptr + 0x6c#64) dqHalf padKpk4) ∗
        (OptPreKeyIdAt (ptr + 0x70#64) dqHalf optId ∗ OptPreKeyIdAt (ptr + 0x70#64) dqHalf optId) ∗
        (PublicKeyAt (ptr + 0x78#64) dqHalf ik.publicKey ∗ PublicKeyAt (ptr + 0x78#64) dqHalf ik.publicKey) ∗
        (ptsTo (ptr + 0x98#64) dqHalf (leBytes32 regId) ∗ ptsTo (ptr + 0x98#64) dqHalf (leBytes32 regId)) ∗
        (OptPublicKeyAt (ptr + 0x9c#64) dqHalf optPk ∗ OptPublicKeyAt (ptr + 0x9c#64) dqHalf optPk) ∗
        (ptsTo (ptr + 0xbd#64) dqHalf [rDev] ∗ ptsTo (ptr + 0xbd#64) dqHalf [rDev]) ∗
        (ptsTo (ptr + 0xbe#64) dqHalf p3' ∗ ptsTo (ptr + 0xbe#64) dqHalf padEnd2)) ?_
  refine Entails.trans (sepConj_mono (bupd_vec_unborrow_raw block ptr 64 spkSigBuf spkSig)
    (sepConj_mono (bupd_publicKey_merge_forget (ptr + 0x18#64) spkPk)
      (sepConj_mono (bupd_ptsTo_half_merge_forget (n := 4) (ptr + 0x38#64) _ _ (by simp) (by simp))
        (sepConj_mono (bupd_ptsTo_half_merge_forget (ptr + 0x3c#64) p1' padSpk4 hp1' hP1)
          (sepConj_mono (bupd_vec_unborrow_raw block (ptr + 0x40#64) 64 kpkSigBuf kpkSig)
            (sepConj_mono (bupd_boxSlice_unborrow_raw block (ptr + 0x58#64) kpkBoxPtr kpkRaw)
              (sepConj_mono (bupd_ptsTo_half_merge_forget (n := 4) (ptr + 0x68#64) _ _ (by simp) (by simp))
                (sepConj_mono (bupd_ptsTo_half_merge_forget (ptr + 0x6c#64) p2' padKpk4 hp2' hP2)
                  (sepConj_mono (bupd_optPreKeyId_merge_forget (ptr + 0x70#64) optId)
                    (sepConj_mono (bupd_publicKey_merge_forget (ptr + 0x78#64) ik.publicKey)
                      (sepConj_mono (bupd_ptsTo_half_merge_forget (n := 4) (ptr + 0x98#64) _ _ (by simp) (by simp))
                        (sepConj_mono (bupd_optPublicKey_merge_forget (ptr + 0x9c#64) optPk)
                          (sepConj_mono (bupd_ptsTo_half_merge_forget (ptr + 0xbd#64) [rDev] [rDev] rfl rfl)
                            (bupd_ptsTo_half_merge_forget (ptr + 0xbe#64) p3' padEnd2 hp3' hP3)))))))))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))))))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))))))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (bupd_merge _ _)))))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (bupd_merge _ _)))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
  have h192 : ptsToUninit ptr 192 =
      ptsToUninit ptr 24 ∗ ptsToUninit (ptr + 0x18#64) 32 ∗
      ptsToUninit (ptr + 0x38#64) 4 ∗ ptsToUninit (ptr + 0x3c#64) 4 ∗
      ptsToUninit (ptr + 0x40#64) 24 ∗ ptsToUninit (ptr + 0x58#64) 16 ∗
      ptsToUninit (ptr + 0x68#64) 4 ∗ ptsToUninit (ptr + 0x6c#64) 4 ∗
      ptsToUninit (ptr + 0x70#64) 8 ∗ ptsToUninit (ptr + 0x78#64) 32 ∗
      ptsToUninit (ptr + 0x98#64) 4 ∗ ptsToUninit (ptr + 0x9c#64) 33 ∗
      ptsToUninit (ptr + 0xbd#64) 1 ∗ ptsToUninit (ptr + 0xbe#64) 2 := by
    rw [ptsToUninit_add (addr := ptr) (m := 24) (n := 168) (by decide),
        ptsToUninit_add (addr := ptr + 24#64) (m := 32) (n := 136) (by decide),
        ptsToUninit_add (addr := (ptr + 24#64) + 32#64) (m := 4) (n := 132) (by decide),
        ptsToUninit_add (addr := ((ptr + 24#64) + 32#64) + 4#64) (m := 4) (n := 128) (by decide),
        ptsToUninit_add (addr := (((ptr + 24#64) + 32#64) + 4#64) + 4#64) (m := 24) (n := 104) (by decide),
        ptsToUninit_add (addr := ((((ptr + 24#64) + 32#64) + 4#64) + 4#64) + 24#64) (m := 16) (n := 88) (by decide),
        ptsToUninit_add (addr := (((((ptr + 24#64) + 32#64) + 4#64) + 4#64) + 24#64) + 16#64) (m := 4) (n := 84) (by decide),
        ptsToUninit_add (addr := ((((((ptr + 24#64) + 32#64) + 4#64) + 4#64) + 24#64) + 16#64) + 4#64) (m := 4) (n := 80) (by decide),
        ptsToUninit_add (addr := (((((((ptr + 24#64) + 32#64) + 4#64) + 4#64) + 24#64) + 16#64) + 4#64) + 4#64) (m := 8) (n := 72) (by decide),
        ptsToUninit_add (addr := ((((((((ptr + 24#64) + 32#64) + 4#64) + 4#64) + 24#64) + 16#64) + 4#64) + 4#64) + 8#64) (m := 32) (n := 40) (by decide),
        ptsToUninit_add (addr := (((((((((ptr + 24#64) + 32#64) + 4#64) + 4#64) + 24#64) + 16#64) + 4#64) + 4#64) + 8#64) + 32#64) (m := 4) (n := 36) (by decide),
        ptsToUninit_add (addr := ((((((((((ptr + 24#64) + 32#64) + 4#64) + 4#64) + 24#64) + 16#64) + 4#64) + 4#64) + 8#64) + 32#64) + 4#64) (m := 33) (n := 3) (by decide),
        ptsToUninit_add (addr := (((((((((((ptr + 24#64) + 32#64) + 4#64) + 4#64) + 24#64) + 16#64) + 4#64) + 4#64) + 8#64) + 32#64) + 4#64) + 33#64) (m := 1) (n := 2) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h192]; sep_perm

/-- Rejoins the coarse `ptsToUninit` intervals after Stage C epilogue into `ptsToUninit spF 10736`. -/
private theorem merge_stageC_frame_full (spF : BitVec 64) :
    (ptsToUninit spF 272 ∗ ptsToUninit (spF + 272#64) 8 ∗ ptsToUninit (spF + 280#64) 8 ∗
      ptsToUninit (spF + 288#64) 8 ∗ ptsToUninit (spF + 296#64) 16 ∗
      ptsToUninit (spF + 312#64) 8 ∗ ptsToUninit (spF + 320#64) 8 ∗
      ptsToUninit (spF + 328#64) 16 ∗ ptsToUninit (spF + 344#64) 8 ∗
      ptsToUninit (spF + 352#64) 24 ∗ ptsToUninit (spF + 376#64) 8 ∗
      ptsToUninit (spF + 384#64) 56 ∗ ptsToUninit (spF + 440#64) 24 ∗
      ptsToUninit (spF + 464#64) 56 ∗ ptsToUninit (spF + 520#64) 24 ∗
      ptsToUninit (spF + 544#64) 128 ∗ ptsToUninit (spF + 672#64) 32 ∗
      ptsToUninit (spF + 704#64) 528 ∗ ptsToUninit (spF + 1232#64) 344 ∗
      ptsToUninit (spF + 1576#64) 4392 ∗ ptsToUninit (spF + 5968#64) 48 ∗
      ptsToUninit (spF + 6016#64) 3120 ∗ ptsToUninit (spF + 9136#64) 48 ∗
      ptsToUninit (spF + 9184#64) 1552) ⊢ ptsToUninit spF 10736 := by
  have h : ptsToUninit spF 10736 =
      ptsToUninit spF 272 ∗ ptsToUninit (spF + 272#64) 8 ∗ ptsToUninit (spF + 280#64) 8 ∗
      ptsToUninit (spF + 288#64) 8 ∗ ptsToUninit (spF + 296#64) 16 ∗
      ptsToUninit (spF + 312#64) 8 ∗ ptsToUninit (spF + 320#64) 8 ∗
      ptsToUninit (spF + 328#64) 16 ∗ ptsToUninit (spF + 344#64) 8 ∗
      ptsToUninit (spF + 352#64) 24 ∗ ptsToUninit (spF + 376#64) 8 ∗
      ptsToUninit (spF + 384#64) 56 ∗ ptsToUninit (spF + 440#64) 24 ∗
      ptsToUninit (spF + 464#64) 56 ∗ ptsToUninit (spF + 520#64) 24 ∗
      ptsToUninit (spF + 544#64) 128 ∗ ptsToUninit (spF + 672#64) 32 ∗
      ptsToUninit (spF + 704#64) 528 ∗ ptsToUninit (spF + 1232#64) 344 ∗
      ptsToUninit (spF + 1576#64) 4392 ∗ ptsToUninit (spF + 5968#64) 48 ∗
      ptsToUninit (spF + 6016#64) 3120 ∗ ptsToUninit (spF + 9136#64) 48 ∗
      ptsToUninit (spF + 9184#64) 1552 := by
    rw [ptsToUninit_add (addr := spF) (m := 272) (n := 10464) (by decide),
        ptsToUninit_add (addr := spF + 272#64) (m := 8) (n := 10456) (by decide),
        ptsToUninit_add (addr := (spF + 272#64) + 8#64) (m := 8) (n := 10448) (by decide),
        ptsToUninit_add (addr := ((spF + 272#64) + 8#64) + 8#64) (m := 8) (n := 10440) (by decide),
        ptsToUninit_add (addr := (((spF + 272#64) + 8#64) + 8#64) + 8#64) (m := 16) (n := 10424) (by decide),
        ptsToUninit_add (addr := ((((spF + 272#64) + 8#64) + 8#64) + 8#64) + 16#64) (m := 8) (n := 10416) (by decide),
        ptsToUninit_add (addr := (((((spF + 272#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) (m := 8) (n := 10408) (by decide),
        ptsToUninit_add (addr := ((((((spF + 272#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) + 8#64) (m := 16) (n := 10392) (by decide),
        ptsToUninit_add (addr := (((((((spF + 272#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) + 8#64) + 16#64) (m := 8) (n := 10384) (by decide),
        ptsToUninit_add (addr := ((((((((spF + 272#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) + 8#64) + 16#64) + 8#64) (m := 24) (n := 10360) (by decide),
        ptsToUninit_add (addr := (((((((((spF + 272#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) + 8#64) + 16#64) + 8#64) + 24#64) (m := 8) (n := 10352) (by decide),
        ptsToUninit_add (addr := ((((((((((spF + 272#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) + 8#64) + 16#64) + 8#64) + 24#64) + 8#64) (m := 56) (n := 10296) (by decide),
        ptsToUninit_add (addr := (((((((((((spF + 272#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) + 8#64) + 16#64) + 8#64) + 24#64) + 8#64) + 56#64) (m := 24) (n := 10272) (by decide),
        ptsToUninit_add (addr := ((((((((((((spF + 272#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) + 8#64) + 16#64) + 8#64) + 24#64) + 8#64) + 56#64) + 24#64) (m := 56) (n := 10216) (by decide),
        ptsToUninit_add (addr := (((((((((((((spF + 272#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) + 8#64) + 16#64) + 8#64) + 24#64) + 8#64) + 56#64) + 24#64) + 56#64) (m := 24) (n := 10192) (by decide),
        ptsToUninit_add (addr := ((((((((((((((spF + 272#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) + 8#64) + 16#64) + 8#64) + 24#64) + 8#64) + 56#64) + 24#64) + 56#64) + 24#64) (m := 128) (n := 10064) (by decide),
        ptsToUninit_add (addr := (((((((((((((((spF + 272#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) + 8#64) + 16#64) + 8#64) + 24#64) + 8#64) + 56#64) + 24#64) + 56#64) + 24#64) + 128#64) (m := 32) (n := 10032) (by decide),
        ptsToUninit_add (addr := ((((((((((((((((spF + 272#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) + 8#64) + 16#64) + 8#64) + 24#64) + 8#64) + 56#64) + 24#64) + 56#64) + 24#64) + 128#64) + 32#64) (m := 528) (n := 9504) (by decide),
        ptsToUninit_add (addr := (((((((((((((((((spF + 272#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) + 8#64) + 16#64) + 8#64) + 24#64) + 8#64) + 56#64) + 24#64) + 56#64) + 24#64) + 128#64) + 32#64) + 528#64) (m := 344) (n := 9160) (by decide),
        ptsToUninit_add (addr := ((((((((((((((((((spF + 272#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) + 8#64) + 16#64) + 8#64) + 24#64) + 8#64) + 56#64) + 24#64) + 56#64) + 24#64) + 128#64) + 32#64) + 528#64) + 344#64) (m := 4392) (n := 4768) (by decide),
        ptsToUninit_add (addr := (((((((((((((((((((spF + 272#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) + 8#64) + 16#64) + 8#64) + 24#64) + 8#64) + 56#64) + 24#64) + 56#64) + 24#64) + 128#64) + 32#64) + 528#64) + 344#64) + 4392#64) (m := 48) (n := 4720) (by decide),
        ptsToUninit_add (addr := ((((((((((((((((((((spF + 272#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) + 8#64) + 16#64) + 8#64) + 24#64) + 8#64) + 56#64) + 24#64) + 56#64) + 24#64) + 128#64) + 32#64) + 528#64) + 344#64) + 4392#64) + 48#64) (m := 3120) (n := 1600) (by decide),
        ptsToUninit_add (addr := (((((((((((((((((((((spF + 272#64) + 8#64) + 8#64) + 8#64) + 16#64) + 8#64) + 8#64) + 16#64) + 8#64) + 24#64) + 8#64) + 56#64) + 24#64) + 56#64) + 24#64) + 128#64) + 32#64) + 528#64) + 344#64) + 4392#64) + 48#64) + 3120#64) (m := 48) (n := 1552) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Entails.of_eq h.symm

/-! ## 2. Stage C Pre-Call Deallocs (`B253 → B259`) -/

/-- `B253 → B254 (free kPtr) → B255 → B256 (free sPtr) → B257 → B258 (free rPtr) → B259`. -/
private theorem run_b253_to_b259_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (m : MallocngIface onExit pl)
    (storesPtr sretPtr spkSigBuf kpkBoxPtr kpkSigBuf kPtr sPtr rPtr lPtr bPtr : BitVec 64)
    (kCap sCap rCap lCap bCap kpkRawLen pa sa : Nat) (qTail : BitVec 128)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (regId spkId kpkId : BitVec 32)
    (optId : Option (BitVec 32)) (optPk : Option PublicKey)
    (spkPk : PublicKey) (ik : IdentityKey) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hStack : m.freeStackNeed ≤ maxCallee)
    (hk63 : kCap < 2 ^ 63) (hs63 : sCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63)
    (hB259 :
      ∀ (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) (w224 w228 opkIdW w9 : BitVec 32)
        (h13 : BitVec 16) (q15 q23 : BitVec 64) (b31 : BitVec 8),
        OpkBytesRel optId optPk b0 b1 b2 b3 b4 b5 b6 w224 w228 opkIdW w9 h13 q15 q23 b31 →
        (ptsToU32 (ab 0 + 224#64) .full w224 ∗ ptsToU32 (ab 0 + 228#64) .full w228 ∗
          ptsToU64 (ab 0 + 232#64) .full q15 ∗
          ptsToU64 (ab 0 + 240#64) .full (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 8)) ∗
          ptsToU64 (ab 0 + 248#64) .full (word64OfBytesLE spkPk.bytes.toList 24) ∗
          ptsToU64 (ab 0 + 256#64) .full (word64OfBytesLE spkPk.bytes.toList 16) ∗
          ptsToU64 (ab 0 + 264#64) .full (word64OfBytesLE spkPk.bytes.toList 0) ∗
          ptsToU64 (ab 0 + 272#64) .full spkSigBuf ∗
          ptsToUninit (ab 0 + 280#64) 4 ∗ ptsToU32 (ab 0 + 284#64) .full opkIdW ∗
          ptsToU64 (ab 0 + 288#64) .full 64#64 ∗ ptsToUninit (ab 0 + 296#64) 16 ∗
          ptsToU64 (ab 0 + 312#64) .full kpkSigBuf ∗
          ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 kpkRawLen) ∗
          ptsToU64 (ab 0 + 328#64) .full 64#64 ∗ ptsToUninit (ab 0 + 336#64) 8 ∗
          ptsToU64 (ab 0 + 344#64) .full 64#64 ∗
          ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
          ptsToUninit (ab 0 + 360#64) 16 ∗ ptsToU64 (ab 0 + 376#64) .full kpkBoxPtr ∗
          ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
          ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
          ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
          ptsToUninit (ab 0 + 408#64) 16 ∗
          ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4 ∗
          ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
          ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 24 ∗
          ptsToU64 (ab 0 + 488#64) .full q23 ∗ ptsToU8 (ab 0 + 496#64) .full b31 ∗
          ptsToUninit (ab 0 + 497#64) 7 ∗
          ptsToU32 (ab 0 + 504#64) .full w9 ∗ ptsToU16 (ab 0 + 508#64) .full h13 ∗
          ptsToUninit (ab 0 + 510#64) 2 ∗
          ptsTo (ab 0 + 512#64) .full [b0, b1, b2, b3, b4, b5, b6] ∗
          ptsToUninit (ab 0 + 519#64) 89 ∗
          ptsToU128 (ab 0 + 608#64) .full qTail ∗
          ptsToUninit (ab 0 + 624#64) 48 ∗
          CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
          ptsToUninit (ab 0 + 704#64) 96 ∗ ptsToUninit (ab 0 + 800#64) 32 ∗
          ptsToUninit (ab 0 + 832#64) 400 ∗
          ptsToUninit (ab 0) 224 ∗
          ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 1280#64) 4688 ∗
          ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 6016#64) 3120 ∗
          ptsToUninit (ab 0 + 9136#64) 48 ∗ ptsToUninit (ab 0 + 9184#64) 1552 ∗
          m.Heap pa sa ∗ F) ⊢
          runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 259
            [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
             Val.int .w64 (if optId.isSome then 1#64 else 0#64),
             Val.int .w64 (if optId.isSome then 1#64 else 0#64),
             Val.int .w64 (BitVec.zeroExtend 64 kpkId),
             Val.int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 12) <<< 32),
             Val.int .w64 64#64, Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16)]) :
    (OpkStageBHold (ab 0) optId optPk ∗
      ptsToU64 (ab 0 + 240#64) .full (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 8)) ∗
      ptsToU64 (ab 0 + 248#64) .full (word64OfBytesLE spkPk.bytes.toList 24) ∗
      ptsToU64 (ab 0 + 256#64) .full (word64OfBytesLE spkPk.bytes.toList 16) ∗
      ptsToU64 (ab 0 + 264#64) .full (word64OfBytesLE spkPk.bytes.toList 0) ∗
      ptsToU64 (ab 0 + 272#64) .full spkSigBuf ∗
      ptsToUninit (ab 0 + 280#64) 4 ∗
      ptsToU64 (ab 0 + 288#64) .full 64#64 ∗ ptsToU64 (ab 0 + 296#64) .full kPtr ∗
      ptsToUninit (ab 0 + 304#64) 8 ∗
      ptsToU64 (ab 0 + 312#64) .full kpkSigBuf ∗
      ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 kpkRawLen) ∗
      ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
      ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
      ptsToU64 (ab 0 + 344#64) .full 64#64 ∗
      ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
      ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
      ptsToU64 (ab 0 + 376#64) .full kpkBoxPtr ∗
      ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
      ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
      ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
      ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
      ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
      ptsToU128 (ab 0 + 608#64) .full qTail ∗
      CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
      ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
      ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame4Gap (ab 0) ∗
      RawHeapBuf m.Block kCap kPtr ∗ RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 253
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
         Val.int .w64 (if optId.isSome then 1#64 else 0#64),
         Val.int .w64 (if optId.isSome then 1#64 else 0#64),
         Val.int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 12)),
         Val.int .w64 (BitVec.zeroExtend 64 kpkId),
         Val.int .w64 (ab 0 + 896#64), Val.int .w64 64#64,
         Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16)] := by
  refine @elimUninit_open_opkStageBHold _ _ (elimUninit_runWpBlock_of_head_load 253 (by decide) _)
    (ab 0) optId optPk fun b0 b1 b2 b3 b4 b5 b6 w224 w228 opkIdW w9 h13 q15 q23 b31 hOpk => ?_
  unfold InitFrame4Gap
  have hCarve480 : ptsToUninit (ab 0 + 480#64) 128 ⊢
      ptsToUninit (ab 0 + 480#64) 8 ∗ ptsToUninit (ab 0 + 488#64) 8 ∗
      ptsToUninit (ab 0 + 496#64) 1 ∗ ptsToUninit (ab 0 + 497#64) 7 ∗
      ptsToUninit (ab 0 + 504#64) 4 ∗ ptsToUninit (ab 0 + 508#64) 2 ∗
      ptsToUninit (ab 0 + 510#64) 2 ∗ ptsToUninit (ab 0 + 512#64) 4 ∗
      ptsToUninit (ab 0 + 516#64) 3 ∗ ptsToUninit (ab 0 + 519#64) 89 :=
    Entails.of_eq (by
      rw [ptsToUninit_add (addr := ab 0 + 480#64) (m := 8) (n := 120) (by decide),
          ptsToUninit_add (addr := (ab 0 + 480#64) + 8#64) (m := 8) (n := 112) (by decide),
          ptsToUninit_add (addr := ((ab 0 + 480#64) + 8#64) + 8#64) (m := 1) (n := 111) (by decide),
          ptsToUninit_add (addr := (((ab 0 + 480#64) + 8#64) + 8#64) + 1#64) (m := 7) (n := 104) (by decide),
          ptsToUninit_add (addr := ((((ab 0 + 480#64) + 8#64) + 8#64) + 1#64) + 7#64) (m := 4) (n := 100) (by decide),
          ptsToUninit_add (addr := (((((ab 0 + 480#64) + 8#64) + 8#64) + 1#64) + 7#64) + 4#64) (m := 2) (n := 98) (by decide),
          ptsToUninit_add (addr := ((((((ab 0 + 480#64) + 8#64) + 8#64) + 1#64) + 7#64) + 4#64) + 2#64) (m := 2) (n := 96) (by decide),
          ptsToUninit_add (addr := (((((((ab 0 + 480#64) + 8#64) + 8#64) + 1#64) + 7#64) + 4#64) + 2#64) + 2#64) (m := 4) (n := 92) (by decide),
          ptsToUninit_add (addr := ((((((((ab 0 + 480#64) + 8#64) + 8#64) + 1#64) + 7#64) + 4#64) + 2#64) + 2#64) + 4#64) (m := 3) (n := 89) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 480#64) 128 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hCarve480) ?_
  have hSplA := ptsTo_overlap7_splitA (ab 0 + 896#64) b0 b1 b2 b3 b4 b5 b6
  have hSplB := ptsTo_overlap7_splitB (ab 0 + 896#64) b0 b1 b2 b3 b4 b5 b6
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hSplA hSplB
  rw [hSplA]
  have hAsInt32 : ∀ v : BitVec 32, Val.asInt W.w32 (Val.int W.w32 v) = v := fun _ => rfl
  have hAsInt16 : ∀ v : BitVec 16, Val.asInt W.w16 (Val.int W.w16 v) = v := fun _ => rfl
  have hAsInt8 : ∀ v : BitVec 8, Val.asInt W.w8 (Val.int W.w8 v) = v := fun _ => rfl
  prog_enter; v5_ipm_do (prog_steps 3)
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU32 (ab 0 + 896#64) .full (ofLe32 b0 b1 b2 b3) ∗ ptsTo (ab 0 + 900#64) .full [b4, b5, b6]) ∗ _) ?_
  rw [hSplB]
  v5_ipm_do (prog_steps 11)
  refine Entails.trans (by dsimp only [Val.encodeLE]; simp only [hAsInt32]; sep_perm :
    _ ⊢ (ptsToU32 (ab 0 + 512#64) .full (ofLe32 b0 b1 b2 b3) ∗ ptsToUninit (ab 0 + 516#64) 3) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (by
    have h := bupd_rechunk_overlap7_lo (ab 0 + 512#64) b0 b1 b2 b3
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h)) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpOps_of_pureThenBupd _ _ (by decide)) ?_
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store)); dsimp only [wpOps]; prog_term
  -- After `B253`: conditionally free `kPtr` (`B254`), `sPtr` (`B256`), `rPtr` (`B258`), reaching `B259`.
  have hAtB257 :
      (ptsToU32 (ab 0 + 224#64) .full w224 ∗ ptsToU32 (ab 0 + 228#64) .full w228 ∗
        ptsToU64 (ab 0 + 232#64) .full q15 ∗
        ptsToU64 (ab 0 + 240#64) .full (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 8)) ∗
        ptsToU64 (ab 0 + 248#64) .full (word64OfBytesLE spkPk.bytes.toList 24) ∗
        ptsToU64 (ab 0 + 256#64) .full (word64OfBytesLE spkPk.bytes.toList 16) ∗
        ptsToU64 (ab 0 + 264#64) .full (word64OfBytesLE spkPk.bytes.toList 0) ∗
        ptsToU64 (ab 0 + 272#64) .full spkSigBuf ∗
        ptsToUninit (ab 0 + 280#64) 4 ∗ ptsToU32 (ab 0 + 284#64) .full opkIdW ∗
        ptsToU64 (ab 0 + 288#64) .full 64#64 ∗ ptsToU64 (ab 0 + 296#64) .full kPtr ∗
        ptsToUninit (ab 0 + 304#64) 8 ∗ ptsToU64 (ab 0 + 312#64) .full kpkSigBuf ∗
        ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 kpkRawLen) ∗
        ptsToU64 (ab 0 + 328#64) .full 64#64 ∗ ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
        ptsToU64 (ab 0 + 344#64) .full 64#64 ∗
        ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
        ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
        ptsToU64 (ab 0 + 376#64) .full kpkBoxPtr ∗
        ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
        ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
        ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
        ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
        ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
        ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4 ∗
        ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
        ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
        ptsToUninit (ab 0 + 480#64) 8 ∗ ptsToU64 (ab 0 + 488#64) .full q23 ∗
        ptsToU8 (ab 0 + 496#64) .full b31 ∗ ptsToUninit (ab 0 + 497#64) 7 ∗
        ptsToU32 (ab 0 + 504#64) .full w9 ∗ ptsToU16 (ab 0 + 508#64) .full h13 ∗
        ptsToUninit (ab 0 + 510#64) 2 ∗
        ptsTo (ab 0 + 512#64) .full [b0, b1, b2] ∗ ptsToU32 (ab 0 + 515#64) .full (ofLe32 b3 b4 b5 b6) ∗
        ptsToUninit (ab 0 + 519#64) 89 ∗
        ptsToU128 (ab 0 + 608#64) .full qTail ∗ ptsToUninit (ab 0 + 624#64) 48 ∗
        CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
        ptsToUninit (ab 0 + 704#64) 64 ∗ ptsToU32 (ab 0 + 768#64) .full w9 ∗
        ptsToU16 (ab 0 + 772#64) .full h13 ∗ ptsToUninit (ab 0 + 774#64) 26 ∗
        ptsToU64 (ab 0 + 800#64) .full q23 ∗ ptsToU8 (ab 0 + 808#64) .full b31 ∗
        ptsToUninit (ab 0 + 809#64) 87 ∗
        (ptsTo (ab 0 + 896#64) .full [b0, b1, b2] ∗ ptsToU32 (ab 0 + 899#64) .full (ofLe32 b3 b4 b5 b6)) ∗
        ptsToUninit (ab 0 + 903#64) 329 ∗
        ptsToUninit (ab 0) 224 ∗
        ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 1280#64) 4688 ∗
        ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 6016#64) 3120 ∗
        ptsToUninit (ab 0 + 9136#64) 48 ∗ ptsToUninit (ab 0 + 9184#64) 1552 ∗
        RawHeapBuf m.Block rCap rPtr ∗ m.Heap pa sa ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 257
          [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
           Val.int .w64 (if optId.isSome then 1#64 else 0#64),
           Val.int .w64 (if optId.isSome then 1#64 else 0#64),
           Val.int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 12)),
           Val.int .w64 (BitVec.zeroExtend 64 kpkId),
           Val.int .w64 64#64, Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16)] := by
    have hFinish259 :
        (ptsToU32 (ab 0 + 224#64) .full w224 ∗ ptsToU32 (ab 0 + 228#64) .full w228 ∗
          ptsToU64 (ab 0 + 232#64) .full q15 ∗
          ptsToU64 (ab 0 + 240#64) .full (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 8)) ∗
          ptsToU64 (ab 0 + 248#64) .full (word64OfBytesLE spkPk.bytes.toList 24) ∗
          ptsToU64 (ab 0 + 256#64) .full (word64OfBytesLE spkPk.bytes.toList 16) ∗
          ptsToU64 (ab 0 + 264#64) .full (word64OfBytesLE spkPk.bytes.toList 0) ∗
          ptsToU64 (ab 0 + 272#64) .full spkSigBuf ∗
          ptsToUninit (ab 0 + 280#64) 4 ∗ ptsToU32 (ab 0 + 284#64) .full opkIdW ∗
          ptsToU64 (ab 0 + 288#64) .full 64#64 ∗ ptsToU64 (ab 0 + 296#64) .full kPtr ∗
          ptsToUninit (ab 0 + 304#64) 8 ∗ ptsToU64 (ab 0 + 312#64) .full kpkSigBuf ∗
          ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 kpkRawLen) ∗
          ptsToU64 (ab 0 + 328#64) .full 64#64 ∗ ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
          ptsToU64 (ab 0 + 344#64) .full 64#64 ∗
          ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
          ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
          ptsToU64 (ab 0 + 376#64) .full kpkBoxPtr ∗
          ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
          ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
          ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
          ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
          ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4 ∗
          ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
          ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
          ptsToUninit (ab 0 + 480#64) 8 ∗ ptsToU64 (ab 0 + 488#64) .full q23 ∗
          ptsToU8 (ab 0 + 496#64) .full b31 ∗ ptsToUninit (ab 0 + 497#64) 7 ∗
          ptsToU32 (ab 0 + 504#64) .full w9 ∗ ptsToU16 (ab 0 + 508#64) .full h13 ∗
          ptsToUninit (ab 0 + 510#64) 2 ∗
          ptsTo (ab 0 + 512#64) .full [b0, b1, b2] ∗ ptsToU32 (ab 0 + 515#64) .full (ofLe32 b3 b4 b5 b6) ∗
          ptsToUninit (ab 0 + 519#64) 89 ∗
          ptsToU128 (ab 0 + 608#64) .full qTail ∗ ptsToUninit (ab 0 + 624#64) 48 ∗
          CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
          ptsToUninit (ab 0 + 704#64) 64 ∗ ptsToU32 (ab 0 + 768#64) .full w9 ∗
          ptsToU16 (ab 0 + 772#64) .full h13 ∗ ptsToUninit (ab 0 + 774#64) 26 ∗
          ptsToU64 (ab 0 + 800#64) .full q23 ∗ ptsToU8 (ab 0 + 808#64) .full b31 ∗
          ptsToUninit (ab 0 + 809#64) 87 ∗
          (ptsTo (ab 0 + 896#64) .full [b0, b1, b2] ∗ ptsToU32 (ab 0 + 899#64) .full (ofLe32 b3 b4 b5 b6)) ∗
          ptsToUninit (ab 0 + 903#64) 329 ∗
          ptsToUninit (ab 0) 224 ∗
          ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 1280#64) 4688 ∗
          ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 6016#64) 3120 ∗
          ptsToUninit (ab 0 + 9136#64) 48 ∗ ptsToUninit (ab 0 + 9184#64) 1552 ∗
          m.Heap pa sa ∗ F) ⊢
          runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 259
            [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
             Val.int .w64 (if optId.isSome then 1#64 else 0#64),
             Val.int .w64 (if optId.isSome then 1#64 else 0#64),
             Val.int .w64 (BitVec.zeroExtend 64 kpkId),
             Val.int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 12) <<< 32),
             Val.int .w64 64#64, Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16)] := by
      have hJoin512 : ptsTo (ab 0 + 512#64) .full [b0, b1, b2] ∗
          ptsToU32 (ab 0 + 515#64) .full (ofLe32 b3 b4 b5 b6) =
          ptsTo (ab 0 + 512#64) .full [b0, b1, b2, b3, b4, b5, b6] := by
        have hA := ptsTo_overlap7_splitA (ab 0 + 512#64) b0 b1 b2 b3 b4 b5 b6
        have hB := ptsTo_overlap7_splitB (ab 0 + 512#64) b0 b1 b2 b3 b4 b5 b6
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hA hB
        exact hB.symm.trans hA.symm
      have hJoin896 : ptsTo (ab 0 + 896#64) .full [b0, b1, b2] ∗
          ptsToU32 (ab 0 + 899#64) .full (ofLe32 b3 b4 b5 b6) =
          ptsTo (ab 0 + 896#64) .full [b0, b1, b2, b3, b4, b5, b6] :=
        hSplB.symm.trans hSplA.symm
      have hForgDead : (ptsToU64 (ab 0 + 296#64) .full kPtr ∗
          ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
          (ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap)) ∗
          (ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr) ∗
          ptsToU32 (ab 0 + 768#64) .full w9 ∗ ptsToU16 (ab 0 + 772#64) .full h13 ∗
          ptsToU64 (ab 0 + 800#64) .full q23 ∗ ptsToU8 (ab 0 + 808#64) .full b31 ∗
          ptsTo (ab 0 + 896#64) .full [b0, b1, b2, b3, b4, b5, b6]) ⊢
          |==> (ptsToUninit (ab 0 + 296#64) 8 ∗ ptsToUninit (ab 0 + 336#64) 8 ∗
                ptsToUninit (ab 0 + 360#64) 16 ∗ ptsToUninit (ab 0 + 408#64) 16 ∗
                ptsToUninit (ab 0 + 768#64) 4 ∗ ptsToUninit (ab 0 + 772#64) 2 ∗
                ptsToUninit (ab 0 + 800#64) 8 ∗ ptsToUninit (ab 0 + 808#64) 1 ∗
                ptsToUninit (ab 0 + 896#64) 7) := by
        refine Entails.trans (sepConj_mono (bupd_forget_u64 (ab 0 + 296#64) _)
          (sepConj_mono (bupd_forget_u64 (ab 0 + 336#64) _)
            (sepConj_mono (bupd_forget_u64_2 (ab 0 + 360#64) _ _)
              (sepConj_mono (bupd_forget_u64_2 (ab 0 + 408#64) _ _)
                (sepConj_mono (bupd_forget_u32 (ab 0 + 768#64) _)
                  (sepConj_mono (bupd_forget_bytes (ab 0 + 772#64) (leBytes16 h13) rfl)
                    (sepConj_mono (bupd_forget_u64 (ab 0 + 800#64) _)
                      (sepConj_mono (bupd_forget_u8 (ab 0 + 808#64) _)
                        (bupd_forget_bytes (ab 0 + 896#64) _ rfl))))))))) ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))))))) ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))))) ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))))) ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (bupd_merge _ _))))) ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))) ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))) ?_
        refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _)
      rw [hJoin896]
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 (ab 0 + 296#64) .full kPtr ∗
            ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
            (ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap)) ∗
            (ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr) ∗
            ptsToU32 (ab 0 + 768#64) .full w9 ∗ ptsToU16 (ab 0 + 772#64) .full h13 ∗
            ptsToU64 (ab 0 + 800#64) .full q23 ∗ ptsToU8 (ab 0 + 808#64) .full b31 ∗
            ptsTo (ab 0 + 896#64) .full [b0, b1, b2, b3, b4, b5, b6]) ∗
          (ptsTo (ab 0 + 512#64) .full [b0, b1, b2] ∗
            ptsToU32 (ab 0 + 515#64) .full (ofLe32 b3 b4 b5 b6)) ∗ _) ?_
      rw [hJoin512]
      refine Entails.trans (sepConj_mono_left _ hForgDead) ?_
      refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 259 (by decide) _) ?_
      have hJ296 : ptsToUninit (ab 0 + 296#64) 8 ∗ ptsToUninit (ab 0 + 304#64) 8 =
          ptsToUninit (ab 0 + 296#64) 16 := by
        rw [ptsToUninit_add (addr := ab 0 + 296#64) (m := 8) (n := 8) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hJ464 : ptsToUninit (ab 0 + 464#64) 16 ∗ ptsToUninit (ab 0 + 480#64) 8 =
          ptsToUninit (ab 0 + 464#64) 24 := by
        rw [ptsToUninit_add (addr := ab 0 + 464#64) (m := 16) (n := 8) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hJ704 : ptsToUninit (ab 0 + 704#64) 64 ∗ ptsToUninit (ab 0 + 768#64) 4 ∗
          ptsToUninit (ab 0 + 772#64) 2 ∗ ptsToUninit (ab 0 + 774#64) 26 =
          ptsToUninit (ab 0 + 704#64) 96 := by
        rw [ptsToUninit_add (addr := ab 0 + 704#64) (m := 64) (n := 32) (by decide),
            ptsToUninit_add (addr := (ab 0 + 704#64) + 64#64) (m := 4) (n := 28) (by decide),
            ptsToUninit_add (addr := ((ab 0 + 704#64) + 64#64) + 4#64) (m := 2) (n := 26) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hJ800 : ptsToUninit (ab 0 + 800#64) 8 ∗ ptsToUninit (ab 0 + 808#64) 1 ∗
          ptsToUninit (ab 0 + 809#64) 87 ∗ ptsToUninit (ab 0 + 896#64) 7 ∗
          ptsToUninit (ab 0 + 903#64) 329 =
          ptsToUninit (ab 0 + 800#64) 32 ∗ ptsToUninit (ab 0 + 832#64) 400 := by
        have h432 : ptsToUninit (ab 0 + 800#64) 432 =
            ptsToUninit (ab 0 + 800#64) 32 ∗ ptsToUninit (ab 0 + 832#64) 400 := by
          rw [ptsToUninit_add (addr := ab 0 + 800#64) (m := 32) (n := 400) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [← h432]
        rw [ptsToUninit_add (addr := ab 0 + 800#64) (m := 8) (n := 424) (by decide),
            ptsToUninit_add (addr := (ab 0 + 800#64) + 8#64) (m := 1) (n := 423) (by decide),
            ptsToUninit_add (addr := ((ab 0 + 800#64) + 8#64) + 1#64) (m := 87) (n := 336) (by decide),
            ptsToUninit_add (addr := (((ab 0 + 800#64) + 8#64) + 1#64) + 87#64) (m := 7) (n := 329) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 296#64) 8 ∗ ptsToUninit (ab 0 + 304#64) 8) ∗
            (ptsToUninit (ab 0 + 464#64) 16 ∗ ptsToUninit (ab 0 + 480#64) 8) ∗
            (ptsToUninit (ab 0 + 704#64) 64 ∗ ptsToUninit (ab 0 + 768#64) 4 ∗
              ptsToUninit (ab 0 + 772#64) 2 ∗ ptsToUninit (ab 0 + 774#64) 26) ∗
            (ptsToUninit (ab 0 + 800#64) 8 ∗ ptsToUninit (ab 0 + 808#64) 1 ∗
              ptsToUninit (ab 0 + 809#64) 87 ∗ ptsToUninit (ab 0 + 896#64) 7 ∗
              ptsToUninit (ab 0 + 903#64) 329) ∗ _) ?_
      rw [hJ296, hJ464, hJ704, hJ800]
      exact Entails.trans (by sep_perm) (hB259 b0 b1 b2 b3 b4 b5 b6 w224 w228 opkIdW w9 h13 q15 q23 b31 hOpk)
    dsimp only [runWpBlock]; prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
    by_cases hrZ : BitVec.ofNat 64 rCap = 0#64
    · have hrBeq : (BitVec.ofNat 64 rCap == 0#64) = true := beq_iff_eq.mpr hrZ
      simp only [hrBeq, ↓reduceIte]
      rw [MainRun1b.rawHeapBuf_eq_emp_of_zero m.Block rCap rPtr hrZ hr63]
      exact Entails.trans (by simp only [AtomSep.emp_sepConj]; sep_perm) hFinish259
    · have hrNe : (BitVec.ofNat 64 rCap == 0#64) = false := by
        cases hEq : (BitVec.ofNat 64 rCap == 0#64) with
        | false => rfl
        | true => exact absurd (beq_iff_eq.mp hEq) hrZ
      simp only [hrNe, Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block rCap rPtr ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block rCap rPtr hrZ hr63)) ?_
      refine pure_l fun ⟨_, hrPtrNe⟩ => ?_
      prog_enter; v5_ipm_do (prog_steps 7)
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit rPtr rCap ∗ m.Block rPtr rCap ∗ m.Heap pa sa ∗ _) ?_
      refine run_call_dealloc (maxCallee := maxCallee) m rPtr rCap pa sa _ hpl_d hrt hm hStack hrPtrNe rfl ?_
      dsimp only [runWpOps, wpOps]; prog_term
      exact Entails.trans (by sep_perm) hFinish259
  have hAtB255 :
      (ptsToU32 (ab 0 + 224#64) .full w224 ∗ ptsToU32 (ab 0 + 228#64) .full w228 ∗
        ptsToU64 (ab 0 + 232#64) .full q15 ∗
        ptsToU64 (ab 0 + 240#64) .full (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 8)) ∗
        ptsToU64 (ab 0 + 248#64) .full (word64OfBytesLE spkPk.bytes.toList 24) ∗
        ptsToU64 (ab 0 + 256#64) .full (word64OfBytesLE spkPk.bytes.toList 16) ∗
        ptsToU64 (ab 0 + 264#64) .full (word64OfBytesLE spkPk.bytes.toList 0) ∗
        ptsToU64 (ab 0 + 272#64) .full spkSigBuf ∗
        ptsToUninit (ab 0 + 280#64) 4 ∗ ptsToU32 (ab 0 + 284#64) .full opkIdW ∗
        ptsToU64 (ab 0 + 288#64) .full 64#64 ∗ ptsToU64 (ab 0 + 296#64) .full kPtr ∗
        ptsToUninit (ab 0 + 304#64) 8 ∗ ptsToU64 (ab 0 + 312#64) .full kpkSigBuf ∗
        ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 kpkRawLen) ∗
        ptsToU64 (ab 0 + 328#64) .full 64#64 ∗ ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
        ptsToU64 (ab 0 + 344#64) .full 64#64 ∗
        ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
        ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
        ptsToU64 (ab 0 + 376#64) .full kpkBoxPtr ∗
        ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
        ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
        ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
        ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
        ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
        ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4 ∗
        ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
        ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
        ptsToUninit (ab 0 + 480#64) 8 ∗ ptsToU64 (ab 0 + 488#64) .full q23 ∗
        ptsToU8 (ab 0 + 496#64) .full b31 ∗ ptsToUninit (ab 0 + 497#64) 7 ∗
        ptsToU32 (ab 0 + 504#64) .full w9 ∗ ptsToU16 (ab 0 + 508#64) .full h13 ∗
        ptsToUninit (ab 0 + 510#64) 2 ∗
        ptsTo (ab 0 + 512#64) .full [b0, b1, b2] ∗ ptsToU32 (ab 0 + 515#64) .full (ofLe32 b3 b4 b5 b6) ∗
        ptsToUninit (ab 0 + 519#64) 89 ∗
        ptsToU128 (ab 0 + 608#64) .full qTail ∗ ptsToUninit (ab 0 + 624#64) 48 ∗
        CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
        ptsToUninit (ab 0 + 704#64) 64 ∗ ptsToU32 (ab 0 + 768#64) .full w9 ∗
        ptsToU16 (ab 0 + 772#64) .full h13 ∗ ptsToUninit (ab 0 + 774#64) 26 ∗
        ptsToU64 (ab 0 + 800#64) .full q23 ∗ ptsToU8 (ab 0 + 808#64) .full b31 ∗
        ptsToUninit (ab 0 + 809#64) 87 ∗
        (ptsTo (ab 0 + 896#64) .full [b0, b1, b2] ∗ ptsToU32 (ab 0 + 899#64) .full (ofLe32 b3 b4 b5 b6)) ∗
        ptsToUninit (ab 0 + 903#64) 329 ∗
        ptsToUninit (ab 0) 224 ∗
        ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 1280#64) 4688 ∗
        ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 6016#64) 3120 ∗
        ptsToUninit (ab 0 + 9136#64) 48 ∗ ptsToUninit (ab 0 + 9184#64) 1552 ∗
        RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗ m.Heap pa sa ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 255
          [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
           Val.int .w64 (if optId.isSome then 1#64 else 0#64),
           Val.int .w64 (if optId.isSome then 1#64 else 0#64),
           Val.int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 12)),
           Val.int .w64 (BitVec.zeroExtend 64 kpkId),
           Val.int .w64 64#64, Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16)] := by
    dsimp only [runWpBlock]; prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
    by_cases hsZ : BitVec.ofNat 64 sCap = 0#64
    · have hsBeq : (BitVec.ofNat 64 sCap == 0#64) = true := beq_iff_eq.mpr hsZ
      simp only [hsBeq, ↓reduceIte]
      rw [MainRun1b.rawHeapBuf_eq_emp_of_zero m.Block sCap sPtr hsZ hs63]
      exact Entails.trans (by simp only [AtomSep.emp_sepConj]; sep_perm) hAtB257
    · have hsNe : (BitVec.ofNat 64 sCap == 0#64) = false := by
        cases hEq : (BitVec.ofNat 64 sCap == 0#64) with
        | false => rfl
        | true => exact absurd (beq_iff_eq.mp hEq) hsZ
      simp only [hsNe, Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block sCap sPtr ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block sCap sPtr hsZ hs63)) ?_
      refine pure_l fun ⟨_, hsPtrNe⟩ => ?_
      prog_enter; v5_ipm_do (prog_steps 7)
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit sPtr sCap ∗ m.Block sPtr sCap ∗ m.Heap pa sa ∗ _) ?_
      refine run_call_dealloc (maxCallee := maxCallee) m sPtr sCap pa sa _ hpl_d hrt hm hStack hsPtrNe rfl ?_
      dsimp only [runWpOps, wpOps]; prog_term
      exact Entails.trans (by sep_perm) hAtB257
  by_cases hkZ : BitVec.ofNat 64 kCap = 0#64
  · have hkBeq : (BitVec.ofNat 64 kCap == 0#64) = true := beq_iff_eq.mpr hkZ
    simp only [hkBeq, ↓reduceIte]
    rw [MainRun1b.rawHeapBuf_eq_emp_of_zero m.Block kCap kPtr hkZ hk63]
    exact Entails.trans (by dsimp only [Val.encodeLE, Val.as64, ptsToU64, ptsToU32, ptsToU16, ptsToU8]; simp only [hAsInt32, hAsInt16, hAsInt8, AtomSep.emp_sepConj]; sep_perm) hAtB255
  · have hkNe : (BitVec.ofNat 64 kCap == 0#64) = false := by
      cases hEq : (BitVec.ofNat 64 kCap == 0#64) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp hEq) hkZ
    simp only [hkNe, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block kCap kPtr ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block kCap kPtr hkZ hk63)) ?_
    refine pure_l fun ⟨_, hkPtrNe⟩ => ?_
    prog_enter; v5_ipm_do (prog_steps 6)
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit kPtr kCap ∗ m.Block kPtr kCap ∗ m.Heap pa sa ∗ _) ?_
    refine run_call_dealloc (maxCallee := maxCallee) m kPtr kCap pa sa _ hpl_d hrt hm hStack hkPtrNe rfl ?_
    dsimp only [runWpOps, wpOps]; prog_term
    exact Entails.trans (by dsimp only [Val.encodeLE, Val.as64]; simp only [hAsInt32, hAsInt16, hAsInt8]; sep_perm) hAtB255

/-! ## 3. Stage C Epilogues (`B262` Ok Epilogue, `B274` Err Epilogue) -/

/-- `B262..B273, B125 → MainRunEpilogue.run_b126_ok`: returns `some (st', [])` after freeing
`spkSigBuf`, `kpkBoxPtr`, `kpkSigBuf`, `lPtr`, `bPtr`, and `rName`. -/
private theorem run_b262_ok_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (storesPtr sretPtr spkSigBuf kpkBoxPtr kpkSigBuf lPtr bPtr : BitVec 64)
    (kpkRawLen lCap bCap pa sa : Nat) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (st' : StoresState) (F : SepProp)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (hKpkRaw63 : kpkRawLen < 2 ^ 63) (hl63 : lCap < 2 ^ 63) (hb63 : bCap < 2 ^ 63)
    (hRet :
      (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr (some (st', [])) ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa ∗ F) ⊢ retPost []) :
    (ptsToUninit (ab 0) 272 ∗
      ptsToU64 (ab 0 + 272#64) .full spkSigBuf ∗ ptsToUninit (ab 0 + 280#64) 8 ∗
      ptsToU64 (ab 0 + 288#64) .full 64#64 ∗ ptsToUninit (ab 0 + 296#64) 16 ∗
      ptsToU64 (ab 0 + 312#64) .full kpkSigBuf ∗
      ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 kpkRawLen) ∗
      ptsToUninit (ab 0 + 328#64) 16 ∗ ptsToU64 (ab 0 + 344#64) .full 64#64 ∗
      ptsToUninit (ab 0 + 352#64) 24 ∗ ptsToU64 (ab 0 + 376#64) .full kpkBoxPtr ∗
      ptsToUninit (ab 0 + 384#64) 56 ∗ ptsToU64 (ab 0 + 440#64) .full lPtr ∗
      ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 56 ∗
      ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 544#64) 128 ∗
      CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
      ptsToUninit (ab 0 + 704#64) 528 ∗
      ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit (ab 0 + 1576#64) 4392 ∗
      ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 6016#64) 3120 ∗
      ptsToUninit (ab 0 + 9136#64) 48 ∗ ptsToUninit (ab 0 + 9184#64) 1552 ∗
      RawHeapBuf m.Block 64 spkSigBuf ∗ RawHeapBuf m.Block 64 kpkSigBuf ∗
      RawHeapBuf m.Block kpkRawLen kpkBoxPtr ∗
      RawHeapBuf m.Block lCap lPtr ∗ RawHeapBuf m.Block bCap bPtr ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st' ∗
      m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 262
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap)] := by
  have hpl_d : CliStoresDropPlacement pl := hpl.storesDrop
  have hctx_mc : ctx ⊢ AtomSep.ObjLink.CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom pl :=
    hrm_to_memcpy hctx
  have h520s : ptsToUninit (ab 0 + 520#64) 24 ⊢
      ptsToUninit (ab 0 + 520#64) 8 ∗ ptsToUninit (ab 0 + 528#64) 8 ∗ ptsToUninit (ab 0 + 536#64) 8 :=
    Entails.of_eq (by
      rw [ptsToUninit_add (addr := ab 0 + 520#64) (m := 8) (n := 16) (by decide),
          ptsToUninit_add (addr := (ab 0 + 520#64) + 8#64) (m := 8) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 520#64) 24 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ h520s) ?_
  -- `B262`: writes `0, 1, 0` at `520, 528, 536`, branches (`64 ≠ 0`) to `B263`.
  dsimp only [runWpBlock]; prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  dsimp only [wpOps]; prog_term
  -- `B263`: frees `spkSigBuf` (`64` B).
  refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block 64 spkSigBuf ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block 64 spkSigBuf (by decide) (by decide))) ?_
  refine pure_l fun ⟨_, hSpkNe⟩ => ?_
  prog_enter; v5_ipm_do (prog_steps 6)
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit spkSigBuf 64 ∗ m.Block spkSigBuf 64 ∗ m.Heap pa sa ∗ _) ?_
  refine run_call_dealloc (maxCallee := maxCallee) m spkSigBuf 64 pa sa _ hpl_d hrt hm (by omega) hSpkNe rfl ?_
  dsimp only [runWpOps, wpOps]; prog_term
  -- `B266`: after `B264/B265` (`kpkBoxPtr`).
  have hAtB266 :
      (ptsToUninit (ab 0) 272 ∗
        ptsToU64 (ab 0 + 272#64) .full spkSigBuf ∗ ptsToUninit (ab 0 + 280#64) 8 ∗
        ptsToU64 (ab 0 + 288#64) .full 64#64 ∗ ptsToUninit (ab 0 + 296#64) 16 ∗
        ptsToU64 (ab 0 + 312#64) .full kpkSigBuf ∗
        ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 kpkRawLen) ∗
        ptsToUninit (ab 0 + 328#64) 16 ∗ ptsToU64 (ab 0 + 344#64) .full 64#64 ∗
        ptsToUninit (ab 0 + 352#64) 24 ∗ ptsToU64 (ab 0 + 376#64) .full kpkBoxPtr ∗
        ptsToUninit (ab 0 + 384#64) 56 ∗ ptsToU64 (ab 0 + 440#64) .full lPtr ∗
        ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
        ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 56 ∗
        ptsToU64 (ab 0 + 520#64) .full 0#64 ∗ ptsToU64 (ab 0 + 528#64) .full 1#64 ∗
        ptsToU64 (ab 0 + 536#64) .full 0#64 ∗ ptsToUninit (ab 0 + 544#64) 128 ∗
        CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
        ptsToUninit (ab 0 + 704#64) 528 ∗
        ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit (ab 0 + 1576#64) 4392 ∗
        ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 6016#64) 3120 ∗
        ptsToUninit (ab 0 + 9136#64) 48 ∗ ptsToUninit (ab 0 + 9184#64) 1552 ∗
        RawHeapBuf m.Block 64 kpkSigBuf ∗
        RawHeapBuf m.Block lCap lPtr ∗ RawHeapBuf m.Block bCap bPtr ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st' ∗
        m.Heap pa sa ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 266
          [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap)] := by
    dsimp only [runWpBlock]; prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
    -- `B267`: frees `kpkSigBuf` (`64` B).
    refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block 64 kpkSigBuf ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block 64 kpkSigBuf (by decide) (by decide))) ?_
    refine pure_l fun ⟨_, hKsigNe⟩ => ?_
    prog_enter; v5_ipm_do (prog_steps 6)
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit kpkSigBuf 64 ∗ m.Block kpkSigBuf 64 ∗ m.Heap pa sa ∗ _) ?_
    refine run_call_dealloc (maxCallee := maxCallee) m kpkSigBuf 64 pa sa _ hpl_d hrt hm (by omega) hKsigNe rfl ?_
    dsimp only [runWpOps, wpOps]; prog_term
    -- `B270`: after `B268/B269` (`lPtr`).
    have hAtB270 :
        (ptsToUninit (ab 0) 272 ∗
          ptsToU64 (ab 0 + 272#64) .full spkSigBuf ∗ ptsToUninit (ab 0 + 280#64) 8 ∗
          ptsToU64 (ab 0 + 288#64) .full 64#64 ∗ ptsToUninit (ab 0 + 296#64) 16 ∗
          ptsToU64 (ab 0 + 312#64) .full kpkSigBuf ∗
          ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 kpkRawLen) ∗
          ptsToUninit (ab 0 + 328#64) 16 ∗ ptsToU64 (ab 0 + 344#64) .full 64#64 ∗
          ptsToUninit (ab 0 + 352#64) 24 ∗ ptsToU64 (ab 0 + 376#64) .full kpkBoxPtr ∗
          ptsToUninit (ab 0 + 384#64) 56 ∗ ptsToU64 (ab 0 + 440#64) .full lPtr ∗
          ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
          ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 56 ∗
          ptsToU64 (ab 0 + 520#64) .full 0#64 ∗ ptsToU64 (ab 0 + 528#64) .full 1#64 ∗
          ptsToU64 (ab 0 + 536#64) .full 0#64 ∗ ptsToUninit (ab 0 + 544#64) 128 ∗
          CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
          ptsToUninit (ab 0 + 704#64) 528 ∗
          ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit (ab 0 + 1576#64) 4392 ∗
          ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 6016#64) 3120 ∗
          ptsToUninit (ab 0 + 9136#64) 48 ∗ ptsToUninit (ab 0 + 9184#64) 1552 ∗
          RawHeapBuf m.Block bCap bPtr ∗
          ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st' ∗
          m.Heap pa sa ∗ F) ⊢
          runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 270
            [Val.int .w64 storesPtr, Val.int .w64 sretPtr] := by
      have hAtB272 :
          (ptsToUninit (ab 0) 272 ∗
            ptsToU64 (ab 0 + 272#64) .full spkSigBuf ∗ ptsToUninit (ab 0 + 280#64) 8 ∗
            ptsToU64 (ab 0 + 288#64) .full 64#64 ∗ ptsToUninit (ab 0 + 296#64) 16 ∗
            ptsToU64 (ab 0 + 312#64) .full kpkSigBuf ∗
            ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 kpkRawLen) ∗
            ptsToUninit (ab 0 + 328#64) 16 ∗ ptsToU64 (ab 0 + 344#64) .full 64#64 ∗
            ptsToUninit (ab 0 + 352#64) 24 ∗ ptsToU64 (ab 0 + 376#64) .full kpkBoxPtr ∗
            ptsToUninit (ab 0 + 384#64) 56 ∗ ptsToU64 (ab 0 + 440#64) .full lPtr ∗
            ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
            ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 56 ∗
            ptsToU64 (ab 0 + 520#64) .full 0#64 ∗ ptsToU64 (ab 0 + 528#64) .full 1#64 ∗
            ptsToU64 (ab 0 + 536#64) .full 0#64 ∗ ptsToUninit (ab 0 + 544#64) 128 ∗
            CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
            ptsToUninit (ab 0 + 704#64) 528 ∗
            ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit (ab 0 + 1576#64) 4392 ∗
            ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 6016#64) 3120 ∗
            ptsToUninit (ab 0 + 9136#64) 48 ∗ ptsToUninit (ab 0 + 9184#64) 1552 ∗
            ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st' ∗
            m.Heap pa sa ∗ F) ⊢
            runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 272
              [Val.int .w64 storesPtr, Val.int .w64 sretPtr] := by
        refine Entails.trans (by sep_perm : _ ⊢ CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (bupd_cliAddressOwn_to_drop_hdr m.Block (ab 0 + 672#64) rName rDev)) ?_
        refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 272 (by decide) _) ?_
        refine sepExists_l fun rCap => sepExists_l fun rPtr => pure_l fun hr63 => ?_
        have hFinish126 :
            (ptsToUninit (ab 0) 272 ∗
              ptsToU64 (ab 0 + 272#64) .full spkSigBuf ∗ ptsToUninit (ab 0 + 280#64) 8 ∗
              ptsToU64 (ab 0 + 288#64) .full 64#64 ∗ ptsToUninit (ab 0 + 296#64) 16 ∗
              ptsToU64 (ab 0 + 312#64) .full kpkSigBuf ∗
              ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 kpkRawLen) ∗
              ptsToUninit (ab 0 + 328#64) 16 ∗ ptsToU64 (ab 0 + 344#64) .full 64#64 ∗
              ptsToUninit (ab 0 + 352#64) 24 ∗ ptsToU64 (ab 0 + 376#64) .full kpkBoxPtr ∗
              ptsToUninit (ab 0 + 384#64) 56 ∗ ptsToU64 (ab 0 + 440#64) .full lPtr ∗
              ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
              ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 56 ∗
              ptsToU64 (ab 0 + 520#64) .full 0#64 ∗ ptsToU64 (ab 0 + 528#64) .full 1#64 ∗
              ptsToU64 (ab 0 + 536#64) .full 0#64 ∗ ptsToUninit (ab 0 + 544#64) 128 ∗
              ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 rCap) ∗
              ptsToU64 (ab 0 + 680#64) .full rPtr ∗ ptsToUninit (ab 0 + 688#64) 16 ∗
              ptsToUninit (ab 0 + 704#64) 528 ∗
              ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit (ab 0 + 1576#64) 4392 ∗
              ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 6016#64) 3120 ∗
              ptsToUninit (ab 0 + 9136#64) 48 ∗ ptsToUninit (ab 0 + 9184#64) 1552 ∗
              ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st' ∗
              m.Heap pa sa ∗ F) ⊢
              runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 126
                [Val.int .w64 storesPtr, Val.int .w64 sretPtr] := by
          have hEmptyVec : (ptsToU64 (ab 0 + 520#64) .full 0#64 ∗ ptsToU64 (ab 0 + 528#64) .full 1#64 ∗
              ptsToU64 (ab 0 + 536#64) .full 0#64) ⊢
              RustVecU8Own m.Block (ab 0 + 520#64) .full [] := by
            have h520Bnd : (ab 0 + 520#64).toNat + 24 ≤ 2 ^ 64 := by
              rw [BitVec.toNat_add, show (520#64 : BitVec 64).toNat = 520 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
            have h := rustVecU8Own_close_slice m.Block (hdrPtr := ab 0 + 520#64) (bufPtr := 1#64)
              (cap := 0) (dq := .full) (bs := []) h520Bnd (by decide) (by decide) (by decide) (by decide)
            simp only [BitVec.add_assoc, BitVec.reduceAdd, List.length_nil, AtomSep.ptsTo_nil,
              VecU8Tail, ↓reduceIte, AtomSep.sepConj_emp] at h
            exact h
          have hForg126 :
              (ptsToU64 (ab 0 + 272#64) .full spkSigBuf ∗ ptsToU64 (ab 0 + 288#64) .full 64#64 ∗
                ptsToU64 (ab 0 + 312#64) .full kpkSigBuf ∗
                ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 kpkRawLen) ∗
                ptsToU64 (ab 0 + 344#64) .full 64#64 ∗ ptsToU64 (ab 0 + 376#64) .full kpkBoxPtr ∗
                (ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
                  ptsToU64 (ab 0 + 456#64) .full bPtr) ∗
                (ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 680#64) .full rPtr)) ⊢
              |==> (ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 288#64) 8 ∗
                    ptsToUninit (ab 0 + 312#64) 8 ∗ ptsToUninit (ab 0 + 320#64) 8 ∗
                    ptsToUninit (ab 0 + 344#64) 8 ∗ ptsToUninit (ab 0 + 376#64) 8 ∗
                    ptsToUninit (ab 0 + 440#64) 24 ∗ ptsToUninit (ab 0 + 672#64) 16) := by
            refine Entails.trans (sepConj_mono (bupd_forget_u64 (ab 0 + 272#64) _)
              (sepConj_mono (bupd_forget_u64 (ab 0 + 288#64) _)
                (sepConj_mono (bupd_forget_u64 (ab 0 + 312#64) _)
                  (sepConj_mono (bupd_forget_u64 (ab 0 + 320#64) _)
                    (sepConj_mono (bupd_forget_u64 (ab 0 + 344#64) _)
                      (sepConj_mono (bupd_forget_u64 (ab 0 + 376#64) _)
                        (sepConj_mono (bupd_forget_u64_3 (ab 0 + 440#64) _ _ _)
                          (bupd_forget_u64_2 (ab 0 + 672#64) _ _)))))))) ?_
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))))) ?_
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))))) ?_
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (bupd_merge _ _))))) ?_
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))) ?_
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))) ?_
            refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _)
          refine Entails.trans (by sep_perm :
            _ ⊢ (ptsToU64 (ab 0 + 272#64) .full spkSigBuf ∗ ptsToU64 (ab 0 + 288#64) .full 64#64 ∗
                ptsToU64 (ab 0 + 312#64) .full kpkSigBuf ∗
                ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 kpkRawLen) ∗
                ptsToU64 (ab 0 + 344#64) .full 64#64 ∗ ptsToU64 (ab 0 + 376#64) .full kpkBoxPtr ∗
                (ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
                  ptsToU64 (ab 0 + 456#64) .full bPtr) ∗
                (ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 680#64) .full rPtr)) ∗
              (ptsToU64 (ab 0 + 520#64) .full 0#64 ∗ ptsToU64 (ab 0 + 528#64) .full 1#64 ∗
                ptsToU64 (ab 0 + 536#64) .full 0#64) ∗ _) ?_
          refine Entails.trans (sepConj_mono hForg126 (sepConj_mono_left _ hEmptyVec)) ?_
          refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 126 (by decide) _) ?_
          have hJ672 : ptsToUninit (ab 0 + 672#64) 16 ∗ ptsToUninit (ab 0 + 688#64) 16 =
              ptsToUninit (ab 0 + 672#64) 32 := by
            rw [ptsToUninit_add (addr := ab 0 + 672#64) (m := 16) (n := 16) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
          refine Entails.trans (by sep_perm)
            (run_b126_ok m sretPtr storesPtr st' [] _ hpl.hrm hctx_mc hAbBnd hsret hstores ?_)
          refine Entails.trans (by sep_perm :
            _ ⊢ (ptsToUninit (ab 0 + 672#64) 16 ∗ ptsToUninit (ab 0 + 688#64) 16) ∗ _) ?_
          rw [hJ672]
          refine Entails.trans (by sep_perm :
            _ ⊢ (ptsToUninit (ab 0) 272 ∗ ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 280#64) 8 ∗
                ptsToUninit (ab 0 + 288#64) 8 ∗ ptsToUninit (ab 0 + 296#64) 16 ∗
                ptsToUninit (ab 0 + 312#64) 8 ∗ ptsToUninit (ab 0 + 320#64) 8 ∗
                ptsToUninit (ab 0 + 328#64) 16 ∗ ptsToUninit (ab 0 + 344#64) 8 ∗
                ptsToUninit (ab 0 + 352#64) 24 ∗ ptsToUninit (ab 0 + 376#64) 8 ∗
                ptsToUninit (ab 0 + 384#64) 56 ∗ ptsToUninit (ab 0 + 440#64) 24 ∗
                ptsToUninit (ab 0 + 464#64) 56 ∗ ptsToUninit (ab 0 + 520#64) 24 ∗
                ptsToUninit (ab 0 + 544#64) 128 ∗ ptsToUninit (ab 0 + 672#64) 32 ∗
                ptsToUninit (ab 0 + 704#64) 528 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
                ptsToUninit (ab 0 + 1576#64) 4392 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
                ptsToUninit (ab 0 + 6016#64) 3120 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗
                ptsToUninit (ab 0 + 9184#64) 1552) ∗ _) ?_
          exact Entails.trans (sepConj_mono_left _ (merge_stageC_frame_full (ab 0)))
            (Entails.trans (by sep_perm) hRet)
        dsimp only [runWpBlock]; prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
        by_cases hrZ : BitVec.ofNat 64 rCap = 0#64
        · have hrBeq : (BitVec.ofNat 64 rCap == 0#64) = true := beq_iff_eq.mpr hrZ
          simp only [hrBeq, ↓reduceIte]
          rw [MainRun1b.rawHeapBuf_eq_emp_of_zero m.Block rCap rPtr hrZ hr63]
          exact Entails.trans (by simp only [AtomSep.emp_sepConj]; sep_perm) hFinish126
        · have hrNe : (BitVec.ofNat 64 rCap == 0#64) = false := by
            cases hEq : (BitVec.ofNat 64 rCap == 0#64) with
            | false => rfl
            | true => exact absurd (beq_iff_eq.mp hEq) hrZ
          simp only [hrNe, Bool.false_eq_true, ↓reduceIte]
          refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block rCap rPtr ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block rCap rPtr hrZ hr63)) ?_
          refine pure_l fun ⟨_, hrPtrNe⟩ => ?_
          prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
          prog_enter; v5_ipm_do (prog_steps 2)
          refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit rPtr rCap ∗ m.Block rPtr rCap ∗ m.Heap pa sa ∗ _) ?_
          refine run_call_dealloc (maxCallee := maxCallee) m rPtr rCap pa sa _ hpl_d hrt hm (by omega) hrPtrNe rfl ?_
          dsimp only [runWpOps, wpOps]; prog_term
          exact Entails.trans (by sep_perm) hFinish126
      dsimp only [runWpBlock]; prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
      by_cases hbZ : BitVec.ofNat 64 bCap = 0#64
      · have hbBeq : (BitVec.ofNat 64 bCap == 0#64) = true := beq_iff_eq.mpr hbZ
        simp only [hbBeq, ↓reduceIte]
        rw [MainRun1b.rawHeapBuf_eq_emp_of_zero m.Block bCap bPtr hbZ hb63]
        exact Entails.trans (by simp only [AtomSep.emp_sepConj]; sep_perm) hAtB272
      · have hbNe : (BitVec.ofNat 64 bCap == 0#64) = false := by
          cases hEq : (BitVec.ofNat 64 bCap == 0#64) with
          | false => rfl
          | true => exact absurd (beq_iff_eq.mp hEq) hbZ
        simp only [hbNe, Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block bCap bPtr ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block bCap bPtr hbZ hb63)) ?_
        refine pure_l fun ⟨_, hbPtrNe⟩ => ?_
        prog_enter; v5_ipm_do (prog_steps 7)
        refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit bPtr bCap ∗ m.Block bPtr bCap ∗ m.Heap pa sa ∗ _) ?_
        refine run_call_dealloc (maxCallee := maxCallee) m bPtr bCap pa sa _ hpl_d hrt hm (by omega) hbPtrNe rfl ?_
        dsimp only [runWpOps, wpOps]; prog_term
        exact Entails.trans (by sep_perm) hAtB272
    prog_enter; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
    by_cases hlZ : BitVec.ofNat 64 lCap = 0#64
    · have hlBeq : (BitVec.ofNat 64 lCap == 0#64) = true := beq_iff_eq.mpr hlZ
      simp only [hlBeq, ↓reduceIte]
      rw [MainRun1b.rawHeapBuf_eq_emp_of_zero m.Block lCap lPtr hlZ hl63]
      exact Entails.trans (by sep_perm) hAtB270
    · have hlNe : (BitVec.ofNat 64 lCap == 0#64) = false := by
        cases hEq : (BitVec.ofNat 64 lCap == 0#64) with
        | false => rfl
        | true => exact absurd (beq_iff_eq.mp hEq) hlZ
      simp only [hlNe, Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block lCap lPtr ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block lCap lPtr hlZ hl63)) ?_
      refine pure_l fun ⟨_, hlPtrNe⟩ => ?_
      prog_enter; v5_ipm_do (prog_steps 6)
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit lPtr lCap ∗ m.Block lPtr lCap ∗ m.Heap pa sa ∗ _) ?_
      refine run_call_dealloc (maxCallee := maxCallee) m lPtr lCap pa sa _ hpl_d hrt hm (by omega) hlPtrNe
        (by simp [ProofLib.V4.envGetList]) ?_
      dsimp only [runWpOps, wpOps]; prog_term
      exact Entails.trans (by sep_perm) hAtB270
  prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
  by_cases hRawZ : BitVec.ofNat 64 kpkRawLen = 0#64
  · have hRawBeq : (BitVec.ofNat 64 kpkRawLen == 0#64) = true := beq_iff_eq.mpr hRawZ
    simp only [hRawBeq, ↓reduceIte]
    rw [MainRun1b.rawHeapBuf_eq_emp_of_zero m.Block kpkRawLen kpkBoxPtr hRawZ hKpkRaw63]
    exact Entails.trans (by dsimp only [Val.encodeLE, Val.as64, ptsToU64]; simp only [AtomSep.emp_sepConj]; sep_perm) hAtB266
  · have hRawNe : (BitVec.ofNat 64 kpkRawLen == 0#64) = false := by
      cases hEq : (BitVec.ofNat 64 kpkRawLen == 0#64) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp hEq) hRawZ
    simp only [hRawNe, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block kpkRawLen kpkBoxPtr ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block kpkRawLen kpkBoxPtr hRawZ hKpkRaw63)) ?_
    refine pure_l fun ⟨_, hBoxNe⟩ => ?_
    prog_enter; v5_ipm_do (prog_steps 6)
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit kpkBoxPtr kpkRawLen ∗ m.Block kpkBoxPtr kpkRawLen ∗ m.Heap pa sa ∗ _) ?_
    refine run_call_dealloc (maxCallee := maxCallee) m kpkBoxPtr kpkRawLen pa sa _ hpl_d hrt hm (by omega) hBoxNe rfl ?_
    dsimp only [runWpOps, wpOps]; prog_term
    exact Entails.trans (by dsimp only [Val.encodeLE, Val.as64]; sep_perm) hAtB266

/-- `B274 (reloc + drop_spe) → B275..B283 → MainRunEpilogue.run_b302_ok`: returns `none` on
`handshake::initiate` error. -/
private theorem run_b274_err_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (storesPtr sretPtr spkSigBuf kpkBoxPtr kpkSigBuf lPtr bPtr : BitVec 64)
    (kpkRawLen lCap bCap pa sa : Nat) (w0 : BitVec 64) (bs40 : List (BitVec 8))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (st' : StoresState) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee) (hbs40 : bs40.length = 40)
    (hKpkRaw63 : kpkRawLen < 2 ^ 63) (hl63 : lCap < 2 ^ 63) (hb63 : bCap < 2 ^ 63)
    (hRet :
      (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa ∗ F) ⊢ retPost []) :
    (ptsToUninit (ab 0) 272 ∗
      ptsToU64 (ab 0 + 272#64) .full spkSigBuf ∗ ptsToUninit (ab 0 + 280#64) 8 ∗
      ptsToU64 (ab 0 + 288#64) .full 64#64 ∗ ptsToUninit (ab 0 + 296#64) 16 ∗
      ptsToU64 (ab 0 + 312#64) .full kpkSigBuf ∗
      ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 kpkRawLen) ∗
      ptsToUninit (ab 0 + 328#64) 16 ∗ ptsToU64 (ab 0 + 344#64) .full 64#64 ∗
      ptsToUninit (ab 0 + 352#64) 24 ∗ ptsToU64 (ab 0 + 376#64) .full kpkBoxPtr ∗
      ptsToUninit (ab 0 + 384#64) 56 ∗ ptsToU64 (ab 0 + 440#64) .full lPtr ∗
      ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 56 ∗
      ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 544#64) 128 ∗
      CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
      ptsToUninit (ab 0 + 704#64) 528 ∗
      ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit (ab 0 + 1576#64) 4392 ∗
      ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 6016#64) 3120 ∗
      ptsToU64 (ab 0 + 9136#64) .full w0 ∗ ptsTo (ab 0 + 9144#64) .full bs40 ∗
      SpeDetached m.Block w0 bs40 ∗ ptsToUninit (ab 0 + 9184#64) 1552 ∗
      RawHeapBuf m.Block 64 spkSigBuf ∗ RawHeapBuf m.Block 64 kpkSigBuf ∗
      RawHeapBuf m.Block kpkRawLen kpkBoxPtr ∗
      RawHeapBuf m.Block lCap lPtr ∗ RawHeapBuf m.Block bCap bPtr ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st' ∗
      m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 274
        [Val.int .w64 w0, Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 (BitVec.ofNat 64 lCap)] := by
  have h5968s : ptsToUninit (ab 0 + 5968#64) 48 ⊢
      ptsToUninit (ab 0 + 5968#64) 8 ∗ ptsToUninit (ab 0 + 5976#64) 16 ∗
      ptsToUninit (ab 0 + 5992#64) 16 ∗ ptsToUninit (ab 0 + 6008#64) 8 :=
    Entails.of_eq (by
      rw [ptsToUninit_add (addr := ab 0 + 5968#64) (m := 8) (n := 40) (by decide),
          ptsToUninit_add (addr := (ab 0 + 5968#64) + 8#64) (m := 16) (n := 24) (by decide),
          ptsToUninit_add (addr := ((ab 0 + 5968#64) + 8#64) + 16#64) (m := 16) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])
  have h5968Bnd : (ab 0 + 5968#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (5968#64 : BitVec 64).toNat = 5968 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hBsSplit := ptsTo_split_40_16_16_8 (ab 0 + 9144#64) bs40 hbs40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hBsSplit
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 5968#64) 48 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ h5968s) ?_
  rw [hBsSplit]
  -- `B274`: copy `9136..9184` → `5968..6016`, reattach `SignalProtocolErrorAnyOwn`, call `drop_spe`.
  dsimp only [runWpBlock]; prog_enter; v5_ipm_do (prog_steps 27)
  have hRe5976 := (ptsTo_split_40_16_16_8 (ab 0 + 5976#64) bs40 hbs40).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hRe5976
  have hReattach := speAnyOwn_reattach m.Block (ab 0 + 5968#64) w0 bs40 h5968Bnd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hReattach
  refine Entails.trans (by
      dsimp only [Val.encodeLE, Val.as64, ptsToU64]; sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 5968#64) .full w0 ∗
        (ptsTo (ab 0 + 5976#64) .full (leBytes128 (word128OfBytesLE (bs40.take 16) 0)) ∗
          ptsTo (ab 0 + 5992#64) .full (leBytes128 (word128OfBytesLE ((bs40.drop 16).take 16) 0)) ∗
          ptsToU64 (ab 0 + 6008#64) .full (word64OfBytesLE (bs40.drop 32) 0)) ∗
        SpeDetached m.Block w0 bs40) ∗ _) ?_
  rw [hRe5976]
  refine Entails.trans (sepConj_mono_left _ hReattach) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ SignalProtocolErrorAnyOwn m.Block (ab 0 + 5968#64) .full ∗ m.Heap pa sa ∗ _) ?_
  refine run_call_drop_spe (maxCallee := maxCallee) m (ab 0 + 5968#64) pa sa _
    hpl_d hctx_d hrt hm (by omega) (by simp [ProofLib.V4.envGetList])
    fun _ => ?_
  dsimp only [runWpOps, wpOps]; prog_term
  -- Rejoin & forget `9136..9184`.
  have hForg9136 : (ptsToU64 (ab 0 + 9136#64) .full w0 ∗ ptsTo (ab 0 + 9144#64) .full bs40) ⊢
      |==> ptsToUninit (ab 0 + 9136#64) 48 := by
    refine Entails.trans (sepConj_mono (bupd_forget_u64 (ab 0 + 9136#64) _)
      (bupd_forget_bytes (ab 0 + 9144#64) bs40 hbs40)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
    have hEq : ptsToUninit (ab 0 + 9136#64) 48 = ptsToUninit (ab 0 + 9136#64) 8 ∗ ptsToUninit (ab 0 + 9144#64) 40 := by
      rw [ptsToUninit_add (addr := ab 0 + 9136#64) (m := 8) (n := 40) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.of_eq hEq.symm
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 9136#64) .full w0 ∗
        (ptsTo (ab 0 + 9144#64) .full (leBytes128 (word128OfBytesLE (bs40.take 16) 0)) ∗
          ptsTo (ab 0 + 9160#64) .full (leBytes128 (word128OfBytesLE ((bs40.drop 16).take 16) 0)) ∗
          ptsToU64 (ab 0 + 9176#64) .full (word64OfBytesLE (bs40.drop 32) 0))) ∗ _) ?_
  rw [← hBsSplit]
  refine Entails.trans (sepConj_mono_left _ hForg9136) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 275 (by decide) _) ?_
  -- `B275`: store `-1#64` at `sretPtr`, pack `CliRunResultOwn ... none`, branch to `B276`.
  have hsretSplit : ptsToUninit sretPtr 344 ⊢ ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 336 :=
    Entails.of_eq (ptsToUninit_add (addr := sretPtr) (m := 8) (n := 336) (by decide))
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit sretPtr 344 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hsretSplit) ?_
  prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store)); dsimp only [wpOps]; prog_term
  -- Pack `CliRunResultOwn ... none` at `B276` (which starts with `allocaAddr 272; load .w64`)!
  refine Entails.trans (by dsimp only [ptsToU64]; rw [show vecNoneNicheWord = 18446744073709551615#64 from rfl]; sep_perm :
    _ ⊢ ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToUninit (sretPtr + 8#64) 336 ∗ _) ?_
  refine @elimUninit_pack_err_sret pl m.Block sretPtr _ _
    (elimUninit_runWpBlock_of_head_load 276 (by decide) _) hsret ?_
  -- `B276`: free `spkSigBuf` (`64` B).
  refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block 64 spkSigBuf ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block 64 spkSigBuf (by decide) (by decide))) ?_
  refine pure_l fun ⟨_, hSpkNe⟩ => ?_
  prog_enter; v5_ipm_do (prog_steps 6)
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit spkSigBuf 64 ∗ m.Block spkSigBuf 64 ∗ m.Heap pa sa ∗ _) ?_
  refine run_call_dealloc (maxCallee := maxCallee) m spkSigBuf 64 pa sa _ hpl_d hrt hm (by omega) hSpkNe rfl ?_
  dsimp only [runWpOps, wpOps]; prog_term
  -- `B279`: after `B277/B278` (`kpkBoxPtr`).
  have hAtB279 :
      (ptsToUninit (ab 0) 272 ∗
        ptsToU64 (ab 0 + 272#64) .full spkSigBuf ∗ ptsToUninit (ab 0 + 280#64) 8 ∗
        ptsToU64 (ab 0 + 288#64) .full 64#64 ∗ ptsToUninit (ab 0 + 296#64) 16 ∗
        ptsToU64 (ab 0 + 312#64) .full kpkSigBuf ∗
        ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 kpkRawLen) ∗
        ptsToUninit (ab 0 + 328#64) 16 ∗ ptsToU64 (ab 0 + 344#64) .full 64#64 ∗
        ptsToUninit (ab 0 + 352#64) 24 ∗ ptsToU64 (ab 0 + 376#64) .full kpkBoxPtr ∗
        ptsToUninit (ab 0 + 384#64) 56 ∗ ptsToU64 (ab 0 + 440#64) .full lPtr ∗
        ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
        ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 56 ∗
        ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 544#64) 128 ∗
        CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
        ptsToUninit (ab 0 + 704#64) 528 ∗
        ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit (ab 0 + 1576#64) 4392 ∗
        ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 6016#64) 3120 ∗
        ptsToUninit (ab 0 + 9136#64) 48 ∗ ptsToUninit (ab 0 + 9184#64) 1552 ∗
        RawHeapBuf m.Block 64 kpkSigBuf ∗
        RawHeapBuf m.Block lCap lPtr ∗ RawHeapBuf m.Block bCap bPtr ∗
        CliRunResultOwn pl m.Block sretPtr none ∗ StoresOwn pl m.Block storesPtr .full st' ∗
        m.Heap pa sa ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 279
          [Val.int .w64 storesPtr, Val.int .w64 (BitVec.ofNat 64 lCap)] := by
    dsimp only [runWpBlock]; prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
    -- `B280`: free `kpkSigBuf` (`64` B).
    refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block 64 kpkSigBuf ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block 64 kpkSigBuf (by decide) (by decide))) ?_
    refine pure_l fun ⟨_, hKsigNe⟩ => ?_
    prog_enter; v5_ipm_do (prog_steps 6)
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit kpkSigBuf 64 ∗ m.Block kpkSigBuf 64 ∗ m.Heap pa sa ∗ _) ?_
    refine run_call_dealloc (maxCallee := maxCallee) m kpkSigBuf 64 pa sa _ hpl_d hrt hm (by omega) hKsigNe rfl ?_
    dsimp only [runWpOps, wpOps]; prog_term
    -- `B283 → MainRunEpilogue.run_b302_ok`.
    have hAtB283 :
        (ptsToUninit (ab 0) 272 ∗
          ptsToU64 (ab 0 + 272#64) .full spkSigBuf ∗ ptsToUninit (ab 0 + 280#64) 8 ∗
          ptsToU64 (ab 0 + 288#64) .full 64#64 ∗ ptsToUninit (ab 0 + 296#64) 16 ∗
          ptsToU64 (ab 0 + 312#64) .full kpkSigBuf ∗
          ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 kpkRawLen) ∗
          ptsToUninit (ab 0 + 328#64) 16 ∗ ptsToU64 (ab 0 + 344#64) .full 64#64 ∗
          ptsToUninit (ab 0 + 352#64) 24 ∗ ptsToU64 (ab 0 + 376#64) .full kpkBoxPtr ∗
          ptsToUninit (ab 0 + 384#64) 56 ∗ ptsToU64 (ab 0 + 440#64) .full lPtr ∗
          ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
          ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 56 ∗
          ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 544#64) 128 ∗
          CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
          ptsToUninit (ab 0 + 704#64) 528 ∗
          ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit (ab 0 + 1576#64) 4392 ∗
          ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 6016#64) 3120 ∗
          ptsToUninit (ab 0 + 9136#64) 48 ∗ ptsToUninit (ab 0 + 9184#64) 1552 ∗
          RawHeapBuf m.Block bCap bPtr ∗
          CliRunResultOwn pl m.Block sretPtr none ∗ StoresOwn pl m.Block storesPtr .full st' ∗
          m.Heap pa sa ∗ F) ⊢
          runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 283
            [Val.int .w64 storesPtr] := by
      dsimp only [runWpBlock]; prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
      have hForg302 :
          (ptsToU64 (ab 0 + 272#64) .full spkSigBuf ∗ ptsToU64 (ab 0 + 288#64) .full 64#64 ∗
            ptsToU64 (ab 0 + 312#64) .full kpkSigBuf ∗
            ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 kpkRawLen) ∗
            ptsToU64 (ab 0 + 344#64) .full 64#64 ∗ ptsToU64 (ab 0 + 376#64) .full kpkBoxPtr ∗
            (ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
              ptsToU64 (ab 0 + 456#64) .full bPtr)) ⊢
          |==> (ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 288#64) 8 ∗
                ptsToUninit (ab 0 + 312#64) 8 ∗ ptsToUninit (ab 0 + 320#64) 8 ∗
                ptsToUninit (ab 0 + 344#64) 8 ∗ ptsToUninit (ab 0 + 376#64) 8 ∗
                ptsToUninit (ab 0 + 440#64) 24) := by
        refine Entails.trans (sepConj_mono (bupd_forget_u64 (ab 0 + 272#64) _)
          (sepConj_mono (bupd_forget_u64 (ab 0 + 288#64) _)
            (sepConj_mono (bupd_forget_u64 (ab 0 + 312#64) _)
              (sepConj_mono (bupd_forget_u64 (ab 0 + 320#64) _)
                (sepConj_mono (bupd_forget_u64 (ab 0 + 344#64) _)
                  (sepConj_mono (bupd_forget_u64 (ab 0 + 376#64) _)
                    (bupd_forget_u64_3 (ab 0 + 440#64) _ _ _))))))) ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))))) ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (bupd_merge _ _))))) ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))) ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))) ?_
        refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _)
      refine Entails.trans (by sep_perm :
        _ ⊢ ((ptsToU64 (ab 0 + 272#64) .full spkSigBuf ∗ ptsToU64 (ab 0 + 288#64) .full 64#64 ∗
              ptsToU64 (ab 0 + 312#64) .full kpkSigBuf ∗
              ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 kpkRawLen) ∗
              ptsToU64 (ab 0 + 344#64) .full 64#64 ∗ ptsToU64 (ab 0 + 376#64) .full kpkBoxPtr ∗
              (ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
                ptsToU64 (ab 0 + 456#64) .full bPtr)) ∗
            CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _
        (Entails.trans (sepConj_mono hForg302 (bupd_cliAddressOwn_to_drop_hdr m.Block (ab 0 + 672#64) rName rDev))
          (bupd_merge _ _))) ?_
      refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 302 (by decide) _) ?_
      refine Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm :
        _ ⊢ (∃ₛ (rCap : Nat) (rPtr : BitVec 64), ⌜rCap < 2 ^ 63⌝ ∗
            ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 rCap) ∗
            ptsToU64 (ab 0 + 680#64) .full rPtr ∗
            RawHeapBuf m.Block rCap rPtr ∗ ptsToUninit (ab 0 + 688#64) 16) ∗ _) ?_
      refine sepExists_l fun rCap => sepExists_l fun rPtr => pure_l fun hr63 => ?_
      refine Entails.trans (by sep_perm)
        (run_b302_ok m storesPtr bPtr rPtr bCap rCap pa sa st' _ hpl_d hctx_d hrt hm hStack hb63 hr63 ?_)
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 rCap) ∗
            ptsToU64 (ab 0 + 680#64) .full rPtr) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (bupd_forget_u64_2 (ab 0 + 672#64) _ _)) ?_
      refine @bupd_elim_l _ _ _ hRetBupd ?_
      have hJ672 : ptsToUninit (ab 0 + 672#64) 16 ∗ ptsToUninit (ab 0 + 688#64) 16 =
          ptsToUninit (ab 0 + 672#64) 32 := by
        rw [ptsToUninit_add (addr := ab 0 + 672#64) (m := 16) (n := 16) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 672#64) 16 ∗ ptsToUninit (ab 0 + 688#64) 16) ∗ _) ?_
      rw [hJ672]
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0) 272 ∗ ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 280#64) 8 ∗
            ptsToUninit (ab 0 + 288#64) 8 ∗ ptsToUninit (ab 0 + 296#64) 16 ∗
            ptsToUninit (ab 0 + 312#64) 8 ∗ ptsToUninit (ab 0 + 320#64) 8 ∗
            ptsToUninit (ab 0 + 328#64) 16 ∗ ptsToUninit (ab 0 + 344#64) 8 ∗
            ptsToUninit (ab 0 + 352#64) 24 ∗ ptsToUninit (ab 0 + 376#64) 8 ∗
            ptsToUninit (ab 0 + 384#64) 56 ∗ ptsToUninit (ab 0 + 440#64) 24 ∗
            ptsToUninit (ab 0 + 464#64) 56 ∗ ptsToUninit (ab 0 + 520#64) 24 ∗
            ptsToUninit (ab 0 + 544#64) 128 ∗ ptsToUninit (ab 0 + 672#64) 32 ∗
            ptsToUninit (ab 0 + 704#64) 528 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
            ptsToUninit (ab 0 + 1576#64) 4392 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
            ptsToUninit (ab 0 + 6016#64) 3120 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗
            ptsToUninit (ab 0 + 9184#64) 1552) ∗ _) ?_
      exact Entails.trans (sepConj_mono_left _ (merge_stageC_frame_full (ab 0)))
        (Entails.trans (by sep_perm) hRet)
    prog_enter; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
    by_cases hlZ : BitVec.ofNat 64 lCap = 0#64
    · have hlBeq : (BitVec.ofNat 64 lCap == 0#64) = true := beq_iff_eq.mpr hlZ
      simp only [hlBeq, ↓reduceIte]
      rw [MainRun1b.rawHeapBuf_eq_emp_of_zero m.Block lCap lPtr hlZ hl63]
      exact Entails.trans (by sep_perm) hAtB283
    · have hlNe : (BitVec.ofNat 64 lCap == 0#64) = false := by
        cases hEq : (BitVec.ofNat 64 lCap == 0#64) with
        | false => rfl
        | true => exact absurd (beq_iff_eq.mp hEq) hlZ
      simp only [hlNe, Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block lCap lPtr ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block lCap lPtr hlZ hl63)) ?_
      refine pure_l fun ⟨_, hlPtrNe⟩ => ?_
      prog_enter; v5_ipm_do (prog_steps 6)
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit lPtr lCap ∗ m.Block lPtr lCap ∗ m.Heap pa sa ∗ _) ?_
      refine run_call_dealloc (maxCallee := maxCallee) m lPtr lCap pa sa _ hpl_d hrt hm (by omega) hlPtrNe
        (by simp [ProofLib.V4.envGetList]) ?_
      dsimp only [runWpOps, wpOps]; prog_term
      exact Entails.trans (by sep_perm) hAtB283
  prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
  by_cases hRawZ : BitVec.ofNat 64 kpkRawLen = 0#64
  · have hRawBeq : (BitVec.ofNat 64 kpkRawLen == 0#64) = true := beq_iff_eq.mpr hRawZ
    simp only [hRawBeq, ↓reduceIte]
    rw [MainRun1b.rawHeapBuf_eq_emp_of_zero m.Block kpkRawLen kpkBoxPtr hRawZ hKpkRaw63]
    exact Entails.trans (by simp only [AtomSep.emp_sepConj]; sep_perm) hAtB279
  · have hRawNe : (BitVec.ofNat 64 kpkRawLen == 0#64) = false := by
      cases hEq : (BitVec.ofNat 64 kpkRawLen == 0#64) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp hEq) hRawZ
    simp only [hRawNe, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block kpkRawLen kpkBoxPtr ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block kpkRawLen kpkBoxPtr hRawZ hKpkRaw63)) ?_
    refine pure_l fun ⟨_, hBoxNe⟩ => ?_
    prog_enter; v5_ipm_do (prog_steps 6)
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit kpkBoxPtr kpkRawLen ∗ m.Block kpkBoxPtr kpkRawLen ∗ m.Heap pa sa ∗ _) ?_
    refine run_call_dealloc (maxCallee := maxCallee) m kpkBoxPtr kpkRawLen pa sa _ hpl_d hrt hm (by omega) hBoxNe rfl ?_
    dsimp only [runWpOps, wpOps]; prog_term
    exact Entails.trans (by sep_perm) hAtB279

/-! ## 4. Stage C Marshal, `handshake::initiate`, & Top Composition (`B253 → B126 / B302`) -/

private theorem pk_of_4words (p : BitVec 64) (pk : PublicKey)
    (hBnd : p.toNat + 32 ≤ 2 ^ 64) :
    (ptsToU64 p .full (word64OfBytesLE pk.bytes.toList 0) ∗
      ptsToU64 (p + 8#64) .full (word64OfBytesLE pk.bytes.toList 8) ∗
      ptsToU64 (p + 16#64) .full (word64OfBytesLE pk.bytes.toList 16) ∗
      ptsToU64 (p + 24#64) .full (word64OfBytesLE pk.bytes.toList 24)) ⊢
      PublicKeyAt p .full pk := by
  unfold PublicKeyAt
  refine pure_sepConj_intro_left hBnd ?_
  have h32 : pk.bytes.toList.length = 32 := by simp
  set bs := pk.bytes.toList
  have hCat : bs =
      leBytes64 (word64OfBytesLE bs 0) ++ leBytes64 (word64OfBytesLE bs 8) ++
      leBytes64 (word64OfBytesLE bs 16) ++ leBytes64 (word64OfBytesLE bs 24) := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 8) (by omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 16) (by omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 24) (by omega)]
    have hD24 : (bs.drop 24).take 8 = bs.drop 24 := List.take_of_length_le (by simp [h32])
    rw [hD24]
    have h3 : (bs.drop 16).take 8 ++ bs.drop 24 = bs.drop 16 := by
      simpa [List.drop_drop] using List.take_append_drop 8 (bs.drop 16)
    have h2 : (bs.drop 8).take 8 ++ bs.drop 16 = bs.drop 8 := by
      simpa [List.drop_drop] using List.take_append_drop 8 (bs.drop 8)
    have h1 : bs.take 8 ++ bs.drop 8 = bs := List.take_append_drop 8 bs
    simp only [List.append_assoc, List.drop_zero]; rw [h3, h2, h1]
  have hEq : ptsTo p .full bs =
      ptsToU64 p .full (word64OfBytesLE bs 0) ∗ ptsToU64 (p + 8#64) .full (word64OfBytesLE bs 8) ∗
      ptsToU64 (p + 16#64) .full (word64OfBytesLE bs 16) ∗ ptsToU64 (p + 24#64) .full (word64OfBytesLE bs 24) := by
    conv_lhs => rw [hCat]
    simp only [List.append_assoc]
    rw [ptsTo_append (addr := p) (dq := .full) (by simp),
        ptsTo_append (addr := p + BitVec.ofNat 64 (leBytes64 (word64OfBytesLE bs 0)).length) (dq := .full) (by simp),
        ptsTo_append (addr := (p + BitVec.ofNat 64 (leBytes64 (word64OfBytesLE bs 0)).length) + BitVec.ofNat 64 (leBytes64 (word64OfBytesLE bs 8)).length) (dq := .full) (by simp)]
    simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd]; rfl
  exact Entails.of_eq hEq.symm

private theorem word64_or_hi32_lo32 (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    (BitVec.zeroExtend 64 (word32OfBytesLE bs 12) <<< 32) |||
      BitVec.zeroExtend 64 (word32OfBytesLE bs 8) = word64OfBytesLE bs 8 := by
  have h8 : leBytes64 (word64OfBytesLE bs 8) =
      leBytes32 (word32OfBytesLE bs 8) ++ leBytes32 (word32OfBytesLE bs 12) := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 8) (by omega),
        AtomSep.Pure.leBytes32_word32OfBytesLE (xs := bs) (off := 8) (by omega),
        AtomSep.Pure.leBytes32_word32OfBytesLE (xs := bs) (off := 12) (by omega)]
    have hT : (bs.drop 8).take 8 = (bs.drop 8).take 4 ++ ((bs.drop 8).drop 4).take 4 := by
      have h1 := List.take_append_drop 4 ((bs.drop 8).take 8)
      simp only [List.take_take, List.drop_take] at h1
      simpa using h1.symm
    simpa [List.drop_drop] using hT
  have hW : word64OfBytesLE (leBytes32 (word32OfBytesLE bs 8) ++ leBytes32 (word32OfBytesLE bs 12)) 0 =
      (BitVec.zeroExtend 64 (word32OfBytesLE bs 12) <<< 32) |||
        BitVec.zeroExtend 64 (word32OfBytesLE bs 8) := by
    set lo := word32OfBytesLE bs 8
    set hi := word32OfBytesLE bs 12
    have hLo (k : Nat) (hk : k + 8 ≤ 32) :
        BitVec.extractLsb' k 8 ((BitVec.zeroExtend 64 hi <<< 32) ||| BitVec.zeroExtend 64 lo) =
        BitVec.extractLsb' k 8 lo := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth, hj, show k + j < 32 by omega, show k + j < 64 by omega,
        decide_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_or]
    have hHi (k : Nat) (hk : k + 8 ≤ 32) :
        BitVec.extractLsb' (32 + k) 8 ((BitVec.zeroExtend 64 hi <<< 32) ||| BitVec.zeroExtend 64 lo) =
        BitVec.extractLsb' k 8 hi := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth, hj, show 32 + k + j < 64 by omega,
        show 32 + k + j - 32 = k + j by omega, show k + j < 64 by omega,
        show ¬(32 + k + j < 32) by omega, BitVec.getLsbD_of_ge lo (32 + k + j) (by omega),
        decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.or_false]
    have hL : leBytes64 ((BitVec.zeroExtend 64 hi <<< 32) ||| BitVec.zeroExtend 64 lo) =
        leBytes32 lo ++ leBytes32 hi := by
      unfold leBytes64 leBytes32
      simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
      exact ⟨hLo 0 (by decide), hLo 8 (by decide), hLo 16 (by decide), hLo 24 (by decide),
             hHi 0 (by decide), hHi 8 (by decide), hHi 16 (by decide), hHi 24 (by decide)⟩
    rw [← hL, AtomSep.Pure.word64OfBytesLE_leBytes64]
  rw [← hW, ← h8, AtomSep.Pure.word64OfBytesLE_leBytes64]

set_option maxHeartbeats 400000 in
/-- `B259 → B260 (handshake::initiate) → B261 → (B262..B126 | B274..B302)`. -/
private theorem run_b259_to_end_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (hops : CliHrmModelOps)
    (hinit :
      ∀ sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
        dqR dqL dqB dqFs dqTape dqSp tree rName rDev lName lDev
        chIdOwn chIdPeers chSess bundle tape pa sa,
        AtomSep.AbiCallOk onExit (pl.symAddr handshakeInitiateSym) ctx
          (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr
            bundlePtr nextPtr dqR dqL dqB dqFs dqTape dqSp tree rName rDev lName lDev
            chIdOwn chIdPeers chSess bundle tape pa sa))
    (storesPtr sretPtr spkSigBuf kpkBoxPtr kpkSigBuf lPtr bPtr nextPtr : BitVec 64)
    (lCap bCap pa8 sa8 physFloor slotsFloor : Nat) (qTail : BitVec 128)
    (dqFs dqTape : Dfrac) (tree : FsTree)
    (rName bundleDir lName spkSig kpkRaw kpkSig tape padMe7 : List (BitVec 8))
    (rDev lDev : BitVec 8) (regId spkId kpkId : BitVec 32)
    (optId : Option (BitVec 32)) (optPk : Option PublicKey)
    (spkPk : PublicKey) (ik : IdentityKey) (st : StoresState) (F : SepProp)
    (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) (w224 w228 opkIdW w9 : BitVec 32)
    (h13 : BitVec 16) (q15 q23 : BitVec 64) (b31 : BitVec 8)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : RunAbOk maxCallee ab) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0)
    (hstores_bnd : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee ∧ hops.hrmStack ≤ maxCallee)
    (hSpk64 : spkSig.length = 64) (hSpkNe : spkSigBuf ≠ 0#64) (hSpkBnd : spkSigBuf.toNat + 64 ≤ 2 ^ 64)
    (hKpk64 : kpkSig.length = 64) (hKpkNe : kpkSigBuf ≠ 0#64) (hKpkBnd : kpkSigBuf.toNat + 64 ≤ 2 ^ 64)
    (hRaw63 : kpkRaw.length < 2 ^ 63) (hBoxNe : kpkBoxPtr ≠ 0#64) (hBoxBnd : kpkBoxPtr.toNat + kpkRaw.length ≤ 2 ^ 64)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64) (hlBnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hbLe : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hbNe : bPtr ≠ 0#64)
    (hpadMe7 : padMe7.length = 7)
    (hqTail : qTail = word128OfBytesLE (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) 0)
    (hOpk : OpkBytesRel optId optPk b0 b1 b2 b3 b4 b5 b6 w224 w228 opkIdW w9 h13 q15 q23 b31)
    (hInitDom :
      let bundle : PreKeyBundleData :=
        { registrationId := regId, deviceId := rDev, preKeyId := optId, preKeyPublic := optPk,
          signedPreKeyId := spkId, signedPreKeyPublic := spkPk, signedPreKeySig := spkSig,
          kyberPreKeyId := kpkId, kyberPreKeyPublicRaw := kpkRaw, kyberPreKeySig := kpkSig,
          identityKey := ik }
      hops.initDom tree rName rDev lName lDev st.identityOwn st.identityPeers st.sessions bundle tape)
    (hPaIn : hops.initPhys ≤ pa8) (hSaIn : hops.initSlots ≤ sa8)
    (hPaFl : physFloor ≤ pa8 - hops.initPhys) (hSaFl : slotsFloor ≤ sa8 - hops.initSlots)
    (hPost :
      let bundle : PreKeyBundleData :=
        { registrationId := regId, deviceId := rDev, preKeyId := optId, preKeyPublic := optPk,
          signedPreKeyId := spkId, signedPreKeyPublic := spkPk, signedPreKeySig := spkSig,
          kyberPreKeyId := kpkId, kyberPreKeyPublicRaw := kpkRaw, kyberPreKeySig := kpkSig,
          identityKey := ik }
      match hops.initEval tree.entries rName rDev lName lDev st.identityOwn st.identityPeers st.sessions bundle tape with
      | .panic => True
      | .err =>
        ∀ (pa' sa' : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
          physFloor ≤ pa' → slotsFloor ≤ sa' →
          (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
            ptsToUninit storesPtr 320 ∗ CoinsState pl dqTape np' tp' ∗
            openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa' ∗ F) ⊢ retPost []
      | .ok (chIdOwn', chIdPeers', chSess') =>
        let st' : StoresState := { st with identityOwn := chIdOwn', identityPeers := chIdPeers', sessions := chSess' }
        ∀ (pa' sa' : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
          physFloor ≤ pa' → slotsFloor ≤ sa' →
          (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr (some (st', [])) ∗
            ptsToUninit storesPtr 320 ∗ CoinsState pl dqTape np' tp' ∗
            openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa' ∗ F) ⊢ retPost []) :
    let bundle : PreKeyBundleData :=
      { registrationId := regId, deviceId := rDev, preKeyId := optId, preKeyPublic := optPk,
        signedPreKeyId := spkId, signedPreKeyPublic := spkPk, signedPreKeySig := spkSig,
        kyberPreKeyId := kpkId, kyberPreKeyPublicRaw := kpkRaw, kyberPreKeySig := kpkSig,
        identityKey := ik }
    (ptsToU32 (ab 0 + 224#64) .full w224 ∗ ptsToU32 (ab 0 + 228#64) .full w228 ∗
      ptsToU64 (ab 0 + 232#64) .full q15 ∗
      ptsToU64 (ab 0 + 240#64) .full (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 8)) ∗
      ptsToU64 (ab 0 + 248#64) .full (word64OfBytesLE spkPk.bytes.toList 24) ∗
      ptsToU64 (ab 0 + 256#64) .full (word64OfBytesLE spkPk.bytes.toList 16) ∗
      ptsToU64 (ab 0 + 264#64) .full (word64OfBytesLE spkPk.bytes.toList 0) ∗
      ptsToU64 (ab 0 + 272#64) .full spkSigBuf ∗
      ptsToUninit (ab 0 + 280#64) 4 ∗ ptsToU32 (ab 0 + 284#64) .full opkIdW ∗
      ptsToU64 (ab 0 + 288#64) .full 64#64 ∗ ptsToUninit (ab 0 + 296#64) 16 ∗
      ptsToU64 (ab 0 + 312#64) .full kpkSigBuf ∗
      ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 kpkRaw.length) ∗
      ptsToU64 (ab 0 + 328#64) .full 64#64 ∗ ptsToUninit (ab 0 + 336#64) 8 ∗
      ptsToU64 (ab 0 + 344#64) .full 64#64 ∗
      ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
      ptsToUninit (ab 0 + 360#64) 16 ∗ ptsToU64 (ab 0 + 376#64) .full kpkBoxPtr ∗
      ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
      ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
      ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
      ptsToUninit (ab 0 + 408#64) 16 ∗
      ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
      ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 24 ∗
      ptsToU64 (ab 0 + 488#64) .full q23 ∗ ptsToU8 (ab 0 + 496#64) .full b31 ∗
      ptsToUninit (ab 0 + 497#64) 7 ∗
      ptsToU32 (ab 0 + 504#64) .full w9 ∗ ptsToU16 (ab 0 + 508#64) .full h13 ∗
      ptsToUninit (ab 0 + 510#64) 2 ∗
      ptsTo (ab 0 + 512#64) .full [b0, b1, b2, b3, b4, b5, b6] ∗
      ptsToUninit (ab 0 + 519#64) 89 ∗
      ptsToU128 (ab 0 + 608#64) .full qTail ∗
      ptsToUninit (ab 0 + 624#64) 48 ∗
      CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
      ptsToUninit (ab 0 + 704#64) 96 ∗ ptsToUninit (ab 0 + 800#64) 32 ∗
      ptsToUninit (ab 0 + 832#64) 400 ∗
      ptsToUninit (ab 0) 224 ∗
      ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 1280#64) 4688 ∗
      ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 6016#64) 3120 ∗
      ptsToUninit (ab 0 + 9136#64) 48 ∗ ptsToUninit (ab 0 + 9184#64) 1552 ∗
      ptsTo spkSigBuf .full spkSig ∗ m.Block spkSigBuf 64 ∗
      ptsTo kpkSigBuf .full kpkSig ∗ m.Block kpkSigBuf 64 ∗
      (if kpkRaw.length = 0 then emp else ptsTo kpkBoxPtr .full kpkRaw ∗ m.Block kpkBoxPtr kpkRaw.length) ∗
      ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
      CoinsState pl dqTape nextPtr tape ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
      (if (hops.initEval tree.entries rName rDev lName lDev st.identityOwn st.identityPeers st.sessions bundle tape).isPanic
        then abortEnv else emp) ∗
      m.Heap pa8 sa8 ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 259
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
         Val.int .w64 (if optId.isSome then 1#64 else 0#64),
         Val.int .w64 (if optId.isSome then 1#64 else 0#64),
         Val.int .w64 (BitVec.zeroExtend 64 kpkId),
         Val.int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 12) <<< 32),
         Val.int .w64 64#64, Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16)] := by
  intro bundle
  have hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
  have hpl_d : CliStoresDropPlacement pl := hpl.storesDrop
  have hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl := cliAllLoadedCtx_to_storesDrop hctx
  -- Carve `ab 0 + 0..4`, `ab 0 + 800..832` (`8 + 8 + 16`), and `ab 0 + 1232..1424` (192 B bundle slots).
  have hCarve0 : ptsToUninit (ab 0) 224 ⊢ ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 4#64) 220 :=
    Entails.of_eq (ptsToUninit_add (addr := ab 0) (m := 4) (n := 220) (by decide))
  have hCarve800 : ptsToUninit (ab 0 + 800#64) 32 ⊢
      ptsToUninit (ab 0 + 800#64) 8 ∗ ptsToUninit (ab 0 + 808#64) 8 ∗ ptsToUninit (ab 0 + 816#64) 16 :=
    Entails.of_eq (by
      rw [ptsToUninit_add (addr := ab 0 + 800#64) (m := 8) (n := 24) (by decide),
          ptsToUninit_add (addr := (ab 0 + 800#64) + 8#64) (m := 8) (n := 16) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])
  have hCarve1232 : (ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 1280#64) 4688) ⊢
      ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8 ∗
      ptsToUninit (ab 0 + 1248#64) 8 ∗ ptsToUninit (ab 0 + 1256#64) 8 ∗
      ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1272#64) 8 ∗
      ptsToUninit (ab 0 + 1280#64) 8 ∗ ptsToUninit (ab 0 + 1288#64) 4 ∗
      ptsToUninit (ab 0 + 1292#64) 4 ∗ ptsToUninit (ab 0 + 1296#64) 8 ∗
      ptsToUninit (ab 0 + 1304#64) 8 ∗ ptsToUninit (ab 0 + 1312#64) 8 ∗
      ptsToUninit (ab 0 + 1320#64) 8 ∗ ptsToUninit (ab 0 + 1328#64) 8 ∗
      ptsToUninit (ab 0 + 1336#64) 4 ∗ ptsToUninit (ab 0 + 1340#64) 4 ∗
      ptsToUninit (ab 0 + 1344#64) 4 ∗ ptsToUninit (ab 0 + 1348#64) 4 ∗
      ptsToUninit (ab 0 + 1352#64) 8 ∗ ptsToUninit (ab 0 + 1360#64) 8 ∗
      ptsToUninit (ab 0 + 1368#64) 8 ∗ ptsToUninit (ab 0 + 1376#64) 8 ∗
      ptsToUninit (ab 0 + 1384#64) 4 ∗ ptsToUninit (ab 0 + 1388#64) 1 ∗
      ptsToUninit (ab 0 + 1389#64) 3 ∗ ptsToUninit (ab 0 + 1392#64) 4 ∗
      ptsToUninit (ab 0 + 1396#64) 1 ∗ ptsToUninit (ab 0 + 1397#64) 1 ∗
      ptsToUninit (ab 0 + 1398#64) 4 ∗ ptsToUninit (ab 0 + 1402#64) 2 ∗
      ptsToUninit (ab 0 + 1404#64) 8 ∗ ptsToUninit (ab 0 + 1412#64) 8 ∗
      ptsToUninit (ab 0 + 1420#64) 1 ∗ ptsToUninit (ab 0 + 1421#64) 1 ∗
      ptsToUninit (ab 0 + 1422#64) 2 ∗
      ptsToUninit (ab 0 + 1424#64) 152 ∗ ptsToUninit (ab 0 + 1576#64) 4392 := by
    have h48 : ptsToUninit (ab 0 + 1232#64) 48 =
        ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8 ∗
        ptsToUninit (ab 0 + 1248#64) 8 ∗ ptsToUninit (ab 0 + 1256#64) 8 ∗
        ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1272#64) 8 := by
      rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 8) (n := 40) (by decide),
          ptsToUninit_add (addr := (ab 0 + 1232#64) + 8#64) (m := 8) (n := 32) (by decide),
          ptsToUninit_add (addr := ((ab 0 + 1232#64) + 8#64) + 8#64) (m := 8) (n := 24) (by decide),
          ptsToUninit_add (addr := (((ab 0 + 1232#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 16) (by decide),
          ptsToUninit_add (addr := ((((ab 0 + 1232#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have h4688 : ptsToUninit (ab 0 + 1280#64) 4688 =
        ptsToUninit (ab 0 + 1280#64) 8 ∗ ptsToUninit (ab 0 + 1288#64) 4 ∗
        ptsToUninit (ab 0 + 1292#64) 4 ∗ ptsToUninit (ab 0 + 1296#64) 8 ∗
        ptsToUninit (ab 0 + 1304#64) 8 ∗ ptsToUninit (ab 0 + 1312#64) 8 ∗
        ptsToUninit (ab 0 + 1320#64) 8 ∗ ptsToUninit (ab 0 + 1328#64) 8 ∗
        ptsToUninit (ab 0 + 1336#64) 4 ∗ ptsToUninit (ab 0 + 1340#64) 4 ∗
        ptsToUninit (ab 0 + 1344#64) 4 ∗ ptsToUninit (ab 0 + 1348#64) 4 ∗
        ptsToUninit (ab 0 + 1352#64) 8 ∗ ptsToUninit (ab 0 + 1360#64) 8 ∗
        ptsToUninit (ab 0 + 1368#64) 8 ∗ ptsToUninit (ab 0 + 1376#64) 8 ∗
        ptsToUninit (ab 0 + 1384#64) 4 ∗ ptsToUninit (ab 0 + 1388#64) 1 ∗
        ptsToUninit (ab 0 + 1389#64) 3 ∗ ptsToUninit (ab 0 + 1392#64) 4 ∗
        ptsToUninit (ab 0 + 1396#64) 1 ∗ ptsToUninit (ab 0 + 1397#64) 1 ∗
        ptsToUninit (ab 0 + 1398#64) 4 ∗ ptsToUninit (ab 0 + 1402#64) 2 ∗
        ptsToUninit (ab 0 + 1404#64) 8 ∗ ptsToUninit (ab 0 + 1412#64) 8 ∗
        ptsToUninit (ab 0 + 1420#64) 1 ∗ ptsToUninit (ab 0 + 1421#64) 1 ∗
        ptsToUninit (ab 0 + 1422#64) 2 ∗
        ptsToUninit (ab 0 + 1424#64) 152 ∗ ptsToUninit (ab 0 + 1576#64) 4392 := by
      rw [ptsToUninit_add (addr := ab 0 + 1280#64) (m := 8) (n := 4680) (by decide),
          ptsToUninit_add (addr := (ab 0 + 1280#64) + 8#64) (m := 4) (n := 4676) (by decide),
          ptsToUninit_add (addr := ((ab 0 + 1280#64) + 8#64) + 4#64) (m := 4) (n := 4672) (by decide),
          ptsToUninit_add (addr := (((ab 0 + 1280#64) + 8#64) + 4#64) + 4#64) (m := 8) (n := 4664) (by decide),
          ptsToUninit_add (addr := ((((ab 0 + 1280#64) + 8#64) + 4#64) + 4#64) + 8#64) (m := 8) (n := 4656) (by decide),
          ptsToUninit_add (addr := (((((ab 0 + 1280#64) + 8#64) + 4#64) + 4#64) + 8#64) + 8#64) (m := 8) (n := 4648) (by decide),
          ptsToUninit_add (addr := ((((((ab 0 + 1280#64) + 8#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 4640) (by decide),
          ptsToUninit_add (addr := (((((((ab 0 + 1280#64) + 8#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 4632) (by decide),
          ptsToUninit_add (addr := ((((((((ab 0 + 1280#64) + 8#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 4) (n := 4628) (by decide),
          ptsToUninit_add (addr := (((((((((ab 0 + 1280#64) + 8#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) (m := 4) (n := 4624) (by decide),
          ptsToUninit_add (addr := ((((((((((ab 0 + 1280#64) + 8#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 4#64) (m := 4) (n := 4620) (by decide),
          ptsToUninit_add (addr := (((((((((((ab 0 + 1280#64) + 8#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 4616) (by decide),
          ptsToUninit_add (addr := ((((((((((((ab 0 + 1280#64) + 8#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 8) (n := 4608) (by decide),
          ptsToUninit_add (addr := (((((((((((((ab 0 + 1280#64) + 8#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 4#64) + 4#64) + 4#64) + 8#64) (m := 8) (n := 4600) (by decide),
          ptsToUninit_add (addr := ((((((((((((((ab 0 + 1280#64) + 8#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 4#64) + 4#64) + 4#64) + 8#64) + 8#64) (m := 8) (n := 4592) (by decide),
          ptsToUninit_add (addr := (((((((((((((((ab 0 + 1280#64) + 8#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 4#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 4584) (by decide),
          ptsToUninit_add (addr := ((((((((((((((((ab 0 + 1280#64) + 8#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 4#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 4) (n := 4580) (by decide),
          ptsToUninit_add (addr := (((((((((((((((((ab 0 + 1280#64) + 8#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 4#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) (m := 1) (n := 4579) (by decide),
          ptsToUninit_add (addr := ((((((((((((((((((ab 0 + 1280#64) + 8#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 4#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 1#64) (m := 3) (n := 4576) (by decide),
          ptsToUninit_add (addr := (((((((((((((((((((ab 0 + 1280#64) + 8#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 4#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 1#64) + 3#64) (m := 4) (n := 4572) (by decide),
          ptsToUninit_add (addr := ((((((((((((((((((((ab 0 + 1280#64) + 8#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 4#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 1#64) + 3#64) + 4#64) (m := 1) (n := 4571) (by decide),
          ptsToUninit_add (addr := (((((((((((((((((((((ab 0 + 1280#64) + 8#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 4#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 1#64) + 3#64) + 4#64) + 1#64) (m := 1) (n := 4570) (by decide),
          ptsToUninit_add (addr := ((((((((((((((((((((((ab 0 + 1280#64) + 8#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 4#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 1#64) + 3#64) + 4#64) + 1#64) + 1#64) (m := 4) (n := 4566) (by decide),
          ptsToUninit_add (addr := (((((((((((((((((((((((ab 0 + 1280#64) + 8#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 4#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 1#64) + 3#64) + 4#64) + 1#64) + 1#64) + 4#64) (m := 2) (n := 4564) (by decide),
          ptsToUninit_add (addr := ((((((((((((((((((((((((ab 0 + 1280#64) + 8#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 4#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 1#64) + 3#64) + 4#64) + 1#64) + 1#64) + 4#64) + 2#64) (m := 8) (n := 4556) (by decide),
          ptsToUninit_add (addr := (((((((((((((((((((((((((ab 0 + 1280#64) + 8#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 4#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 1#64) + 3#64) + 4#64) + 1#64) + 1#64) + 4#64) + 2#64) + 8#64) (m := 8) (n := 4548) (by decide),
          ptsToUninit_add (addr := ((((((((((((((((((((((((((ab 0 + 1280#64) + 8#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 4#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 1#64) + 3#64) + 4#64) + 1#64) + 1#64) + 4#64) + 2#64) + 8#64) + 8#64) (m := 1) (n := 4547) (by decide),
          ptsToUninit_add (addr := (((((((((((((((((((((((((((ab 0 + 1280#64) + 8#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 4#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 1#64) + 3#64) + 4#64) + 1#64) + 1#64) + 4#64) + 2#64) + 8#64) + 8#64) + 1#64) (m := 1) (n := 4546) (by decide),
          ptsToUninit_add (addr := ((((((((((((((((((((((((((((ab 0 + 1280#64) + 8#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 4#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 1#64) + 3#64) + 4#64) + 1#64) + 1#64) + 4#64) + 2#64) + 8#64) + 8#64) + 1#64) + 1#64) (m := 2) (n := 4544) (by decide),
          ptsToUninit_add (addr := (((((((((((((((((((((((((((((ab 0 + 1280#64) + 8#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 4#64) + 4#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 4#64) + 1#64) + 3#64) + 4#64) + 1#64) + 1#64) + 4#64) + 2#64) + 8#64) + 8#64) + 1#64) + 1#64) + 2#64) (m := 152) (n := 4392) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [h48, h4688]; sep_perm
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit (ab 0) 224 ∗ ptsToUninit (ab 0 + 800#64) 32 ∗
        (ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 1280#64) 4688) ∗ _) ?_
  refine Entails.trans (sepConj_mono hCarve0 (sepConj_mono hCarve800 (sepConj_mono hCarve1232 Entails.rfl))) ?_
  have hSpl512A := ptsTo_overlap7_splitA (ab 0 + 512#64) b0 b1 b2 b3 b4 b5 b6
  have hSpl512B := ptsTo_overlap7_splitB (ab 0 + 512#64) b0 b1 b2 b3 b4 b5 b6
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hSpl512A hSpl512B
  rw [hSpl512A]
  have hAsInt32 : ∀ v : BitVec 32, Val.asInt W.w32 (Val.int W.w32 v) = v := fun _ => rfl
  have hAsInt16 : ∀ v : BitVec 16, Val.asInt W.w16 (Val.int W.w16 v) = v := fun _ => rfl
  have hAsInt8 : ∀ v : BitVec 8, Val.asInt W.w8 (Val.int W.w8 v) = v := fun _ => rfl
  -- Execute `B259` in 3 fast chunks: 66 ops (loads `512`), re-chunk `512→515`, 57 ops (stores `1392`),
  -- re-chunk `1389..1396`, finish remaining 23 ops → `B260`.
  dsimp only [runWpBlock]; prog_enter; v5_ipm_do (prog_steps 66)
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU32 (ab 0 + 512#64) .full (ofLe32 b0 b1 b2 b3) ∗ ptsTo (ab 0 + 516#64) .full [b4, b5, b6]) ∗ _) ?_
  rw [hSpl512B]
  v5_ipm_do (prog_steps 57)
  refine Entails.trans (by dsimp only [Val.encodeLE]; simp only [hAsInt32]; sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1389#64) 3 ∗ ptsToU32 (ab 0 + 1392#64) .full (ofLe32 b3 b4 b5 b6)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (by
    have h := bupd_rechunk_overlap7_hi (ab 0 + 1389#64) b3 b4 b5 b6
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h)) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpOps_of_pureThenBupd _ _ (by decide)) ?_
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store)); dsimp only [wpOps]; prog_term
  -- Execute `B260` pre-call (36 ops up to `Op.call 72 14`).
  prog_enter; v5_ipm_do (prog_steps 36)
  -- Materialize the 3 padding gaps of `PreKeyBundleOwn` (`1292` [4B], `1340` [4B], `1422` [2B]) via `ElimUninit`!
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 1292#64) 4 ∗ _) ?_
  refine @elimUninit_step _ (run_wpOps_elimUninit_call (by decide)) (ab 0 + 1292#64) 4 _ fun padSpk4 hP1 => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 1340#64) 4 ∗ _) ?_
  refine @elimUninit_step _ (run_wpOps_elimUninit_call (by decide)) (ab 0 + 1340#64) 4 _ fun padKpk4 hP2 => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 1422#64) 2 ∗ _) ?_
  refine @elimUninit_step _ (run_wpOps_elimUninit_call (by decide)) (ab 0 + 1422#64) 2 _ fun padEnd2 hP3 => ?_
  -- Pack `PublicKeyAt (ab 0 + 1256) spkPk`, `IdentityKeyAt (ab 0 + 1352) ik`,
  -- `OptPreKeyIdAt (ab 0 + 1344) optId`, `OptPublicKeyAt (ab 0 + 1388) optPk`.
  have h1232Bnd192 : (ab 0 + 1232#64).toNat + 192 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (1232#64 : BitVec 64).toNat = 1232 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have h1256Bnd32 : (ab 0 + 1256#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (1256#64 : BitVec 64).toNat = 1256 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have h1344Bnd8 : (ab 0 + 1344#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (1344#64 : BitVec 64).toNat = 1344 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have h1352Bnd32 : (ab 0 + 1352#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (1352#64 : BitVec 64).toNat = 1352 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have h1388Bnd33 : (ab 0 + 1388#64).toNat + 33 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (1388#64 : BitVec 64).toNat = 1388 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have h1389Bnd32 : (ab 0 + 1389#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (1389#64 : BitVec 64).toNat = 1389 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have h800Bnd32 : (ab 0 + 800#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (800#64 : BitVec 64).toNat = 800 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hSpkOr := word64_or_hi32_lo32 spkPk.bytes.toList (by simp)
  have hPackSpkPk :
      (ptsToU64 (ab 0 + 1256#64) .full (word64OfBytesLE spkPk.bytes.toList 0) ∗
        ptsToU64 (ab 0 + 1264#64) .full ((BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 12) <<< 32) |||
          BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 8)) ∗
        ptsToU64 (ab 0 + 1272#64) .full (word64OfBytesLE spkPk.bytes.toList 16) ∗
        ptsToU64 (ab 0 + 1280#64) .full (word64OfBytesLE spkPk.bytes.toList 24)) ⊢
      PublicKeyAt (ab 0 + 1256#64) .full spkPk := by
    rw [hSpkOr]
    have h := pk_of_4words (ab 0 + 1256#64) spkPk h1256Bnd32
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
  have hPackIk :
      (ptsToU64 (ab 0 + 1352#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
        ptsToU64 (ab 0 + 1360#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
        ptsToU64 (ab 0 + 1368#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 16) ∗
        ptsToU64 (ab 0 + 1376#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24)) ⊢
      IdentityKeyAt (ab 0 + 1352#64) .full ik := by
    have h := pk_of_4words (ab 0 + 1352#64) ik.publicKey h1352Bnd32
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
  have hPackOptId :
      (ptsToU32 (ab 0 + 1344#64) .full (BitVec.truncate 32 (if optId.isSome then 1#64 else 0#64)) ∗
        ptsToU32 (ab 0 + 1348#64) .full opkIdW) ⊢
      OptPreKeyIdAt (ab 0 + 1344#64) .full optId := by
    rcases optId with _ | id <;> rcases optPk with _ | pk
    · unfold OptPreKeyIdAt
      refine Entails.trans ?_ (sepExists_intro _ (leBytes32 opkIdW))
      refine pure_sepConj_intro_left ⟨h1344Bnd8, by simp⟩ ?_
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.rfl
    · cases hOpk
    · cases hOpk
    · unfold OptPreKeyIdAt
      rw [hOpk.1]
      refine pure_sepConj_intro_left h1344Bnd8 ?_
      simp only [Option.isSome_some, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.rfl
  have hJoinOpk32 :
      (ptsToU32 (ab 0 + 1389#64) .full (ofLe32 b0 b1 b2 b3) ∗
        ptsTo (ab 0 + 1393#64) .full [b4, b5, b6] ∗
        ptsToU8 (ab 0 + 1396#64) .full (w228.truncate 8) ∗
        ptsToU8 (ab 0 + 1397#64) .full (w224.truncate 8) ∗
        ptsToU32 (ab 0 + 1398#64) .full w9 ∗
        ptsToU16 (ab 0 + 1402#64) .full h13 ∗
        ptsToU64 (ab 0 + 1404#64) .full q15 ∗
        ptsToU64 (ab 0 + 1412#64) .full q23 ∗
        ptsToU8 (ab 0 + 1420#64) .full b31) =
      ptsTo (ab 0 + 1389#64) .full
        ([b0, b1, b2, b3, b4, b5, b6] ++ [w228.truncate 8] ++ [w224.truncate 8] ++
          leBytes32 w9 ++ leBytes16 h13 ++ leBytes64 q15 ++ leBytes64 q23 ++ [b31]) := by
    dsimp only [ptsToU64, ptsToU32, ptsToU16, ptsToU8]
    rw [leBytes32_ofLe32]
    have h7 : ptsTo (ab 0 + 1389#64) .full [b0, b1, b2, b3] ∗ ptsTo (ab 0 + 1393#64) .full [b4, b5, b6] =
        ptsTo (ab 0 + 1389#64) .full [b0, b1, b2, b3, b4, b5, b6] := by
      simpa [BitVec.add_assoc, BitVec.reduceAdd] using
        (ptsTo_append (addr := ab 0 + 1389#64) (dq := .full) (bs1 := [b0, b1, b2, b3]) (bs2 := [b4, b5, b6]) (by simp)).symm
    have hA : ptsTo (ab 0 + 1389#64) .full
        ([b0, b1, b2, b3, b4, b5, b6] ++ [w228.truncate 8] ++ [w224.truncate 8] ++
          leBytes32 w9 ++ leBytes16 h13 ++ leBytes64 q15 ++ leBytes64 q23 ++ [b31]) =
        ptsTo (ab 0 + 1389#64) .full [b0, b1, b2, b3, b4, b5, b6] ∗
        ptsTo (ab 0 + 1396#64) .full [w228.truncate 8] ∗
        ptsTo (ab 0 + 1397#64) .full [w224.truncate 8] ∗
        ptsTo (ab 0 + 1398#64) .full (leBytes32 w9) ∗
        ptsTo (ab 0 + 1402#64) .full (leBytes16 h13) ∗
        ptsTo (ab 0 + 1404#64) .full (leBytes64 q15) ∗
        ptsTo (ab 0 + 1412#64) .full (leBytes64 q23) ∗
        ptsTo (ab 0 + 1420#64) .full [b31] := by
      simp only [List.append_assoc]
      rw [ptsTo_append (addr := ab 0 + 1389#64) (dq := .full) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
      rw [ptsTo_append (addr := ab 0 + 1396#64) (dq := .full) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
      rw [ptsTo_append (addr := ab 0 + 1397#64) (dq := .full) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
      rw [ptsTo_append (addr := ab 0 + 1398#64) (dq := .full) (by simp)]
      simp only [AtomSep.Pure.leBytes32_length, BitVec.add_assoc, BitVec.reduceAdd]
      rw [ptsTo_append (addr := ab 0 + 1402#64) (dq := .full) (by simp)]
      simp only [AtomSep.Pure.leBytes16_length, BitVec.add_assoc, BitVec.reduceAdd]
      rw [ptsTo_append (addr := ab 0 + 1404#64) (dq := .full) (by simp)]
      simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd]
      rw [ptsTo_append (addr := ab 0 + 1412#64) (dq := .full) (by simp)]
      simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd]
    rw [hA, ← h7, AtomSep.sepConj_assoc]
  have hPackOptPk :
      (ptsToU8 (ab 0 + 1388#64) .full (BitVec.truncate 8 (if optId.isSome then 1#64 else 0#64)) ∗
        ptsTo (ab 0 + 1389#64) .full
          ([b0, b1, b2, b3, b4, b5, b6] ++ [w228.truncate 8] ++ [w224.truncate 8] ++
            leBytes32 w9 ++ leBytes16 h13 ++ leBytes64 q15 ++ leBytes64 q23 ++ [b31])) ⊢
      OptPublicKeyAt (ab 0 + 1388#64) .full optPk := by
    rcases optId with _ | id <;> rcases optPk with _ | pk
    · unfold OptPublicKeyAt; dsimp only
      refine Entails.trans ?_
        (sepExists_intro _ ([b0, b1, b2, b3, b4, b5, b6] ++ [w228.truncate 8] ++ [w224.truncate 8] ++
          leBytes32 w9 ++ leBytes16 h13 ++ leBytes64 q15 ++ leBytes64 q23 ++ [b31]))
      refine pure_sepConj_intro_left ⟨h1388Bnd33, by simp⟩ ?_
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.rfl
    · cases hOpk
    · cases hOpk
    · unfold OptPublicKeyAt PublicKeyAt
      rw [← hOpk.2]
      refine pure_sepConj_intro_left h1388Bnd33 ?_
      simp only [Option.isSome_some, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
      exact sepConj_mono_right _ (pure_sepConj_intro_left h1389Bnd32 Entails.rfl)
  -- Borrow `localAddr` (`ab 0 + 800..832`) and `PreKeyBundleOwn` (`ab 0 + 1232..1424`) at `dqHalf`,
  -- and unfold `StoresOwn`!
  have hTr8_z32 : ∀ b : BitVec 8, BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) = b := fun b => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hTr8_32 : ∀ w : BitVec 32, BitVec.truncate 8 (BitVec.zeroExtend 64 w) = w.truncate 8 := fun w => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hTr32_64 : ∀ w : BitVec 32, BitVec.truncate 32 (BitVec.zeroExtend 64 w) = w := fun w => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hTr16_64 : ∀ w : BitVec 16, BitVec.truncate 16 (BitVec.zeroExtend 64 w) = w := fun w => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hTr8_64 : ∀ w : BitVec 8, BitVec.truncate 8 (BitVec.zeroExtend 64 w) = w := fun w => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hEnc128 : ∀ (x : BitVec 128),
      Val.encodeLE ProofLib.V4.MemW.w128 (Val.v128 x) = leBytes128 x := fun _ => rfl
  have hDec128 : ∀ (x : BitVec 128),
      Val.decodeLE ProofLib.V4.MemW.w128 (leBytes128 x) = Val.v128 x := fun x => by
    dsimp only [Val.decodeLE, Val.v128]; rw [AtomSep.Pure.word128OfBytesLE_leBytes128]
  have hQTailLe : leBytes128 qTail = leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7 := by
    rw [hqTail]; exact leBytes128_word128_exact (by simp [hpadMe7])
  have hLocalBorrow := cliAddressOwn_borrow_half m.Block (dst := ab 0 + 800#64) (bufPtr := lPtr)
    (cap := lCap) (name := lName) (pad7 := padMe7) (dev := lDev) h800Bnd32 hlLe hl63 hlNe hlBnd hpadMe7
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hLocalBorrow
  have hBundleBorrow := preKeyBundle_borrow_half m.Block (ab 0 + 1232#64) spkSigBuf kpkSigBuf kpkBoxPtr
    spkSig kpkSig kpkRaw spkPk spkId kpkId regId rDev ik optId optPk padSpk4 padKpk4 padEnd2
    h1232Bnd192 hSpk64 hSpkNe hSpkBnd hKpk64 hKpkNe hKpkBnd hRaw63 hBoxNe hBoxBnd hP1 hP2 hP3
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hBundleBorrow
  refine Entails.trans (by
      dsimp only [Val.encodeLE, Val.as64]
      simp only [hAsInt32, hAsInt16, hAsInt8, hTr8_z32, hTr8_32, 
        hQTailLe]
      sep_perm :
    _ ⊢ ((ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 lCap) ∗
          ptsToU64 (ab 0 + 808#64) .full lPtr ∗
          ptsTo (ab 0 + 816#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName) ∗
        (ptsToU64 (ab 0 + 1256#64) .full (word64OfBytesLE spkPk.bytes.toList 0) ∗
          ptsToU64 (ab 0 + 1264#64) .full ((BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 12) <<< 32) |||
            BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 8)) ∗
          ptsToU64 (ab 0 + 1272#64) .full (word64OfBytesLE spkPk.bytes.toList 16) ∗
          ptsToU64 (ab 0 + 1280#64) .full (word64OfBytesLE spkPk.bytes.toList 24)) ∗
        (ptsToU64 (ab 0 + 1352#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
          ptsToU64 (ab 0 + 1360#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU64 (ab 0 + 1368#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 16) ∗
          ptsToU64 (ab 0 + 1376#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24)) ∗
        (ptsToU32 (ab 0 + 1344#64) .full (BitVec.truncate 32 (if optId.isSome then 1#64 else 0#64)) ∗
          ptsToU32 (ab 0 + 1348#64) .full opkIdW) ∗
        (ptsToU8 (ab 0 + 1388#64) .full (BitVec.truncate 8 (if optId.isSome then 1#64 else 0#64)) ∗
          (ptsToU32 (ab 0 + 1389#64) .full (ofLe32 b0 b1 b2 b3) ∗
            ptsTo (ab 0 + 1393#64) .full [b4, b5, b6] ∗
            ptsToU8 (ab 0 + 1396#64) .full (w228.truncate 8) ∗
            ptsToU8 (ab 0 + 1397#64) .full (w224.truncate 8) ∗
            ptsToU32 (ab 0 + 1398#64) .full w9 ∗
            ptsToU16 (ab 0 + 1402#64) .full h13 ∗
            ptsToU64 (ab 0 + 1404#64) .full q15 ∗
            ptsToU64 (ab 0 + 1412#64) .full q23 ∗
            ptsToU8 (ab 0 + 1420#64) .full b31)) ∗
        StoresOwn pl m.Block storesPtr .full st) ∗ _) ?_
  rw [hJoinOpk32]
  refine Entails.trans (sepConj_mono_left _
    (sepConj_mono hLocalBorrow (sepConj_mono hPackSpkPk (sepConj_mono hPackIk
      (sepConj_mono hPackOptId (sepConj_mono hPackOptPk Entails.rfl)))))) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full 64#64 ∗ ptsToU64 (ab 0 + 1240#64) .full spkSigBuf ∗
          ptsToU64 (ab 0 + 1248#64) .full 64#64 ∗ ptsTo spkSigBuf .full spkSig ∗ m.Block spkSigBuf 64 ∗
          PublicKeyAt (ab 0 + 1256#64) .full spkPk ∗
          ptsToU32 (ab 0 + 1288#64) .full spkId ∗ ptsTo (ab 0 + 1292#64) .full padSpk4 ∗
          ptsToU64 (ab 0 + 1296#64) .full 64#64 ∗ ptsToU64 (ab 0 + 1304#64) .full kpkSigBuf ∗
          ptsToU64 (ab 0 + 1312#64) .full 64#64 ∗ ptsTo kpkSigBuf .full kpkSig ∗ m.Block kpkSigBuf 64 ∗
          ptsToU64 (ab 0 + 1320#64) .full kpkBoxPtr ∗
          ptsToU64 (ab 0 + 1328#64) .full (BitVec.ofNat 64 kpkRaw.length) ∗
          (if kpkRaw.length = 0 then emp else ptsTo kpkBoxPtr .full kpkRaw ∗ m.Block kpkBoxPtr kpkRaw.length) ∗
          ptsToU32 (ab 0 + 1336#64) .full kpkId ∗ ptsTo (ab 0 + 1340#64) .full padKpk4 ∗
          OptPreKeyIdAt (ab 0 + 1344#64) .full optId ∗
          IdentityKeyAt (ab 0 + 1352#64) .full ik ∗
          ptsToU32 (ab 0 + 1384#64) .full regId ∗
          OptPublicKeyAt (ab 0 + 1388#64) .full optPk ∗
          ptsToU8 (ab 0 + 1421#64) .full rDev ∗ ptsTo (ab 0 + 1422#64) .full padEnd2) ∗
        StoresOwn pl m.Block storesPtr .full st ∗ _) ?_
  unfold StoresOwn
  refine Entails.trans (sepConj_mono hBundleBorrow
    (sepConj_mono_left _ (AtomSep.pure_sepConj_elim_left fun _ => Entails.rfl))) ?_
  -- Call `libsignal_cli_handshake::initiate` (`sym = 72, cc = 14`) via `run_wp_abi_sret_atSp`!
  have hSym22 := runSymAddr_22 pl
  have hSym23 := runSymAddr_23 pl
  have hOk72 := hinit (ab 0 + 9136#64) (ab 0 + 672#64) (ab 0 + 800#64)
    (storesPtr + 240#64) storesPtr (ab 0 + 1232#64) nextPtr
    .full dqHalf dqHalf dqFs dqTape .full tree rName rDev lName lDev
    st.identityOwn st.identityPeers st.sessions bundle tape pa8 sa8
  refine Entails.trans ?_
    (run_wp_abi_sret_atSp (onExit := onExit) (pl := pl) (ctx := ctx)
      (maxCallee := maxCallee) (ab := ab) (sretPtr := ab 0 + 9136#64)
      (xs := [ab 0 + 672#64, ab 0 + 800#64, storesPtr + 240#64, pl.atomAddr sessionStoreVtAtom.id,
        storesPtr, pl.atomAddr identityStoreVtAtom.id, ab 0 + 1232#64, 0#64])
      72 14 8 (by dsimp only [handshakeInitiateSpec]; exact hStack.2) hOk72 (runSymAddr_72 pl) (by decide)
      (by
        dsimp [ProofLib.V4.envGetList, ProofLib.V4.envGet, MainRun1a.runArch,
          ProofLib.Core.V5.midArch, ProofLib.Arm64.V4.arm64V4Arch, MainRun1a.runExtEnv]
        rw [hSym22, hSym23]
        simp [])
      (by simp [])
      (fun rb => by
        dsimp only [handshakeInitiateSpec, runRegsOfSretAtSp, ProofLib.Arm64.V5.aapcs64GprVals,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; rfl)
      (fun _ _ => rfl))
  dsimp only [handshakeInitiateSpec, runRegsOfSretAtSp,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  have hInitPure :
      ab 0 + 9136#64 = ab 0 + 9136#64 ∧ ab 0 + 672#64 = ab 0 + 672#64 ∧
      ab 0 + 800#64 = ab 0 + 800#64 ∧ storesPtr + 240#64 = storesPtr + 240#64 ∧
      pl.atomAddr sessionStoreVtAtom.id = pl.atomAddr sessionStoreVtAtom.id ∧
      storesPtr = storesPtr ∧ pl.atomAddr identityStoreVtAtom.id = pl.atomAddr identityStoreVtAtom.id ∧
      ab 0 + 1232#64 = ab 0 + 1232#64 ∧ (0#64 : BitVec 64) = 0#64 ∧
      ab 0 + 9136#64 ≠ 0#64 ∧ (ab 0 + 9136#64).toNat % 8 = 0 ∧ (ab 0 + 9136#64).toNat + 48 ≤ 2 ^ 64 ∧
      ab 0 + 672#64 ≠ 0#64 ∧ (ab 0 + 672#64).toNat % 8 = 0 ∧
      ab 0 + 800#64 ≠ 0#64 ∧ (ab 0 + 800#64).toNat % 8 = 0 ∧
      storesPtr + 240#64 ≠ 0#64 ∧ (storesPtr + 240#64).toNat % 8 = 0 ∧
      storesPtr ≠ 0#64 ∧ storesPtr.toNat % 8 = 0 ∧ storesPtr.toNat + 80 ≤ 2 ^ 64 ∧
      ab 0 + 1232#64 ≠ 0#64 ∧ (ab 0 + 1232#64).toNat % 8 = 0 ∧
      hops.initDom tree rName rDev lName lDev st.identityOwn st.identityPeers st.sessions bundle tape ∧
      hops.initPhys ≤ pa8 ∧ hops.initSlots ≤ sa8 := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      run_ab0_add_ne_zero hAb (by omega) 9136 (by decide), by have := hAb.2.2.1; bv_omega, by bv_omega,
      run_ab0_add_ne_zero hAb (by omega) 672 (by decide), by have := hAb.2.2.1; bv_omega,
      run_ab0_add_ne_zero hAb (by omega) 800 (by decide), by have := hAb.2.2.1; bv_omega,
      by bv_omega, by bv_omega, hstores_nz, hstores_al, by omega,
      run_ab0_add_ne_zero hAb (by omega) 1232 (by decide), by have := hAb.2.2.1; bv_omega,
      hInitDom, hPaIn, hSaIn⟩
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 9136#64) 48 ∗ ptsToU32 (ab 0) .full 0#32 ∗
        CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
        CliAddressOwn m.Block (ab 0 + 800#64) dqHalf lName lDev ∗
        DirOwn m.Block storesPtr 1#64 0 .full st.identityOwn ∗
        DirOwn m.Block (storesPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full st.identityPeers ∗
        DirOwn m.Block (storesPtr + 240#64) (pl.atomAddr cst8Atom.id) 8 .full st.sessions ∗
        PreKeyBundleOwn m.Block (ab 0 + 1232#64) dqHalf bundle ∗
        CoinsState pl dqTape nextPtr tape ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa8 sa8 ∗
        (if (hops.initEval tree.entries rName rDev lName lDev st.identityOwn st.identityPeers st.sessions bundle tape).isPanic
          then abortEnv else emp)) ∗ _) ?_
  refine sepConj_mono (pure_sepConj_intro_left hInitPure Entails.rfl) (AtomSep.sepImp_intro ?_)
  dsimp only [runWpOps]
  -- Shared post-call cleanup: forget `ab 0 + 0..4`, dead Stage-B/C scratch slots, rejoin `localAddr` & `PreKeyBundleOwn`.
  have hCleanup :
      (ptsToU32 (ab 0) .full 0#32 ∗ ptsToUninit (ab 0 + 4#64) 220 ∗
        ptsToU32 (ab 0 + 224#64) .full w224 ∗ ptsToU32 (ab 0 + 228#64) .full w228 ∗
        ptsToU64 (ab 0 + 232#64) .full q15 ∗
        ptsToU64 (ab 0 + 240#64) .full (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 8)) ∗
        ptsToU64 (ab 0 + 248#64) .full (word64OfBytesLE spkPk.bytes.toList 24) ∗
        ptsToU64 (ab 0 + 256#64) .full (word64OfBytesLE spkPk.bytes.toList 16) ∗
        ptsToU64 (ab 0 + 264#64) .full (word64OfBytesLE spkPk.bytes.toList 0) ∗
        ptsToUninit (ab 0 + 280#64) 4 ∗ ptsToU32 (ab 0 + 284#64) .full opkIdW ∗
        ptsToU64 (ab 0 + 328#64) .full 64#64 ∗ ptsToUninit (ab 0 + 336#64) 8 ∗
        ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
        ptsToUninit (ab 0 + 360#64) 16 ∗
        ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
        ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
        ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
        ptsToUninit (ab 0 + 408#64) 16 ∗
        ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
        ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4 ∗
        ptsToUninit (ab 0 + 464#64) 24 ∗ ptsToU64 (ab 0 + 488#64) .full q23 ∗
        ptsToU8 (ab 0 + 496#64) .full b31 ∗ ptsToUninit (ab 0 + 497#64) 7 ∗
        ptsToU32 (ab 0 + 504#64) .full w9 ∗ ptsToU16 (ab 0 + 508#64) .full h13 ∗
        ptsToUninit (ab 0 + 510#64) 2 ∗
        ptsTo (ab 0 + 512#64) .full [b0, b1, b2] ∗ ptsToU32 (ab 0 + 515#64) .full (ofLe32 b3 b4 b5 b6) ∗
        ptsToUninit (ab 0 + 519#64) 89 ∗ ptsToU128 (ab 0 + 608#64) .full qTail ∗
        ptsToUninit (ab 0 + 624#64) 48 ∗ ptsToUninit (ab 0 + 704#64) 96 ∗
        (CliAddressOwn m.Block (ab 0 + 800#64) dqHalf lName lDev ∗
          (ptsToU64 (ab 0 + 800#64) dqHalf (BitVec.ofNat 64 lCap) ∗
            ptsToU64 (ab 0 + 808#64) dqHalf lPtr ∗
            ptsTo (ab 0 + 816#64) dqHalf (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
            (if lCap = 0 then emp else ptsTo lPtr dqHalf lName) ∗
            VecU8Tail m.Block lCap lPtr .full lName)) ∗
        ptsToUninit (ab 0 + 832#64) 400 ∗
        (PreKeyBundleOwn m.Block (ab 0 + 1232#64) dqHalf bundle ∗
          BundleHalfWitness m.Block (ab 0 + 1232#64) spkSigBuf kpkSigBuf kpkBoxPtr spkSig kpkSig kpkRaw
            spkPk spkId kpkId regId rDev ik optId optPk padSpk4 padKpk4 padEnd2) ∗
        ptsToUninit (ab 0 + 1424#64) 152 ∗
        (ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir)) ⊢
      |==> (ptsToUninit (ab 0) 272 ∗ ptsToUninit (ab 0 + 280#64) 8 ∗
            ptsToUninit (ab 0 + 328#64) 16 ∗ ptsToUninit (ab 0 + 352#64) 24 ∗
            ptsToUninit (ab 0 + 384#64) 56 ∗ ptsToUninit (ab 0 + 464#64) 56 ∗
            ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 544#64) 128 ∗
            ptsToUninit (ab 0 + 704#64) 528 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
            RawHeapBuf m.Block 64 spkSigBuf ∗ RawHeapBuf m.Block 64 kpkSigBuf ∗
            RawHeapBuf m.Block kpkRaw.length kpkBoxPtr ∗
            RawHeapBuf m.Block lCap lPtr ∗ RawHeapBuf m.Block bCap bPtr) := by
    have hRejoinL' := bupd_cliAddressOwn_rejoin_half m.Block (dst := ab 0 + 800#64)
      (bufPtr := lPtr) (cap := lCap) (name := lName) (pad7 := padMe7) (dev := lDev) hlLe hl63 hlNe hpadMe7
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hRejoinL'
    have hRejoinB := bupd_preKeyBundle_rejoin_half m.Block (ab 0 + 1232#64) spkSigBuf kpkSigBuf kpkBoxPtr
      spkSig kpkSig kpkRaw spkPk spkId kpkId regId rDev ik optId optPk padSpk4 padKpk4 padEnd2 hP1 hP2 hP3
    have hJoin512 : ptsTo (ab 0 + 512#64) .full [b0, b1, b2] ∗
        ptsToU32 (ab 0 + 515#64) .full (ofLe32 b3 b4 b5 b6) =
        ptsTo (ab 0 + 512#64) .full [b0, b1, b2, b3, b4, b5, b6] :=
      hSpl512B.symm.trans hSpl512A.symm
    have hF0 : (ptsToU32 (ab 0) .full 0#32 ∗ ptsToUninit (ab 0 + 4#64) 220 ∗
        ptsToU32 (ab 0 + 224#64) .full w224 ∗ ptsToU32 (ab 0 + 228#64) .full w228 ∗
        ptsToU64 (ab 0 + 232#64) .full q15 ∗
        (ptsToU64 (ab 0 + 240#64) .full (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 8)) ∗
          ptsToU64 (ab 0 + 248#64) .full (word64OfBytesLE spkPk.bytes.toList 24)) ∗
        (ptsToU64 (ab 0 + 256#64) .full (word64OfBytesLE spkPk.bytes.toList 16) ∗
          ptsToU64 (ab 0 + 264#64) .full (word64OfBytesLE spkPk.bytes.toList 0))) ⊢
        |==> ptsToUninit (ab 0) 272 := by
      refine Entails.trans (sepConj_mono (bupd_forget_u32 (ab 0) _)
        (sepConj_mono (AtomSep.bupd_intro _)
          (sepConj_mono (bupd_forget_u32 (ab 0 + 224#64) _)
            (sepConj_mono (bupd_forget_u32 (ab 0 + 228#64) _)
              (sepConj_mono (bupd_forget_u64 (ab 0 + 232#64) _)
                (sepConj_mono (bupd_forget_u64_2 (ab 0 + 240#64) _ _)
                  (bupd_forget_u64_2 (ab 0 + 256#64) _ _))))))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (bupd_merge _ _))))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
      have h272 : ptsToUninit (ab 0) 272 =
          ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 4#64) 220 ∗
          ptsToUninit (ab 0 + 224#64) 4 ∗ ptsToUninit (ab 0 + 228#64) 4 ∗
          ptsToUninit (ab 0 + 232#64) 8 ∗ ptsToUninit (ab 0 + 240#64) 16 ∗ ptsToUninit (ab 0 + 256#64) 16 := by
        rw [ptsToUninit_add (addr := ab 0) (m := 4) (n := 268) (by decide),
            ptsToUninit_add (addr := ab 0 + 4#64) (m := 220) (n := 48) (by decide),
            ptsToUninit_add (addr := (ab 0 + 4#64) + 220#64) (m := 4) (n := 44) (by decide),
            ptsToUninit_add (addr := ((ab 0 + 4#64) + 220#64) + 4#64) (m := 4) (n := 40) (by decide),
            ptsToUninit_add (addr := (((ab 0 + 4#64) + 220#64) + 4#64) + 4#64) (m := 8) (n := 32) (by decide),
            ptsToUninit_add (addr := ((((ab 0 + 4#64) + 220#64) + 4#64) + 4#64) + 8#64) (m := 16) (n := 16) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.of_eq h272.symm
    have hF384 :
        (ptsToUninit (ab 0 + 280#64) 4 ∗ ptsToU32 (ab 0 + 284#64) .full opkIdW ∗
          ptsToU64 (ab 0 + 328#64) .full 64#64 ∗ ptsToUninit (ab 0 + 336#64) 8 ∗
          ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗ ptsToUninit (ab 0 + 360#64) 16 ∗
          (ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
            ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
            ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24)) ∗
          ptsToUninit (ab 0 + 408#64) 16 ∗
          ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4) ⊢
        |==> (ptsToUninit (ab 0 + 280#64) 8 ∗ ptsToUninit (ab 0 + 328#64) 16 ∗
              ptsToUninit (ab 0 + 352#64) 24 ∗ ptsToUninit (ab 0 + 384#64) 56) := by
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU32 (ab 0 + 284#64) .full opkIdW ∗ ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
            ptsToU32 (ab 0 + 356#64) .full regId ∗
            (ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
              ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
              ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24)) ∗
            ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
            ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _
        (Entails.trans (sepConj_mono (bupd_forget_u32 (ab 0 + 284#64) _)
          (sepConj_mono (bupd_forget_u64 (ab 0 + 328#64) _)
            (sepConj_mono (bupd_forget_u32 (ab 0 + 356#64) _)
              (sepConj_mono (bupd_forget_u64_3 (ab 0 + 384#64) _ _ _)
                (sepConj_mono (bupd_forget_u64 (ab 0 + 424#64) _) (bupd_forget_u32 (ab 0 + 432#64) _))))))
          (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))))
            (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))
              (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))
                (Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _)))))))
        (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
      have h1 : ptsToUninit (ab 0 + 280#64) 8 = ptsToUninit (ab 0 + 280#64) 4 ∗ ptsToUninit (ab 0 + 284#64) 4 := by
        rw [ptsToUninit_add (addr := ab 0 + 280#64) (m := 4) (n := 4) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have h2 : ptsToUninit (ab 0 + 328#64) 16 = ptsToUninit (ab 0 + 328#64) 8 ∗ ptsToUninit (ab 0 + 336#64) 8 := by
        rw [ptsToUninit_add (addr := ab 0 + 328#64) (m := 8) (n := 8) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have h3 : ptsToUninit (ab 0 + 352#64) 24 =
          ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToUninit (ab 0 + 356#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 16 := by
        rw [ptsToUninit_add (addr := ab 0 + 352#64) (m := 4) (n := 20) (by decide),
            ptsToUninit_add (addr := (ab 0 + 352#64) + 4#64) (m := 4) (n := 16) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have h4 : ptsToUninit (ab 0 + 384#64) 56 =
          ptsToUninit (ab 0 + 384#64) 24 ∗ ptsToUninit (ab 0 + 408#64) 16 ∗
          ptsToUninit (ab 0 + 424#64) 8 ∗ ptsToUninit (ab 0 + 432#64) 4 ∗ ptsToUninit (ab 0 + 436#64) 4 := by
        rw [ptsToUninit_add (addr := ab 0 + 384#64) (m := 24) (n := 32) (by decide),
            ptsToUninit_add (addr := (ab 0 + 384#64) + 24#64) (m := 16) (n := 16) (by decide),
            ptsToUninit_add (addr := ((ab 0 + 384#64) + 24#64) + 16#64) (m := 8) (n := 8) (by decide),
            ptsToUninit_add (addr := (((ab 0 + 384#64) + 24#64) + 16#64) + 8#64) (m := 4) (n := 4) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [h1, h2, h3, h4]; sep_perm
    have hF464 :
        (ptsToUninit (ab 0 + 464#64) 24 ∗ ptsToU64 (ab 0 + 488#64) .full q23 ∗
          ptsToU8 (ab 0 + 496#64) .full b31 ∗ ptsToUninit (ab 0 + 497#64) 7 ∗
          ptsToU32 (ab 0 + 504#64) .full w9 ∗ ptsToU16 (ab 0 + 508#64) .full h13 ∗
          ptsToUninit (ab 0 + 510#64) 2 ∗ ptsTo (ab 0 + 512#64) .full [b0, b1, b2, b3, b4, b5, b6] ∗
          ptsToUninit (ab 0 + 519#64) 89 ∗ ptsToU128 (ab 0 + 608#64) .full qTail ∗
          ptsToUninit (ab 0 + 624#64) 48) ⊢
        |==> (ptsToUninit (ab 0 + 464#64) 56 ∗ ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 544#64) 128) := by
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 (ab 0 + 488#64) .full q23 ∗ ptsToU8 (ab 0 + 496#64) .full b31 ∗
            ptsToU32 (ab 0 + 504#64) .full w9 ∗ ptsToU16 (ab 0 + 508#64) .full h13 ∗
            ptsTo (ab 0 + 512#64) .full [b0, b1, b2, b3, b4, b5, b6] ∗
            ptsToU128 (ab 0 + 608#64) .full qTail) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _
        (Entails.trans (sepConj_mono (bupd_forget_u64 (ab 0 + 488#64) _)
          (sepConj_mono (bupd_forget_u8 (ab 0 + 496#64) _)
            (sepConj_mono (bupd_forget_u32 (ab 0 + 504#64) _)
              (sepConj_mono (bupd_forget_bytes (ab 0 + 508#64) (leBytes16 h13) rfl)
                (sepConj_mono (bupd_forget_bytes (ab 0 + 512#64) _ rfl)
                  (bupd_forget_bytes (ab 0 + 608#64) (leBytes128 qTail) (n := 16) (by simp)))))))
          (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))))
            (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))
              (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))
                (Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _)))))))
        (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
      have h208a : ptsToUninit (ab 0 + 464#64) 208 =
          ptsToUninit (ab 0 + 464#64) 56 ∗ ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 544#64) 128 := by
        rw [ptsToUninit_add (addr := ab 0 + 464#64) (m := 56) (n := 152) (by decide),
            ptsToUninit_add (addr := (ab 0 + 464#64) + 56#64) (m := 24) (n := 128) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have h208b : ptsToUninit (ab 0 + 464#64) 208 =
          ptsToUninit (ab 0 + 464#64) 24 ∗ ptsToUninit (ab 0 + 488#64) 8 ∗
          ptsToUninit (ab 0 + 496#64) 1 ∗ ptsToUninit (ab 0 + 497#64) 7 ∗
          ptsToUninit (ab 0 + 504#64) 4 ∗ ptsToUninit (ab 0 + 508#64) 2 ∗
          ptsToUninit (ab 0 + 510#64) 2 ∗ ptsToUninit (ab 0 + 512#64) 7 ∗
          ptsToUninit (ab 0 + 519#64) 89 ∗ ptsToUninit (ab 0 + 608#64) 16 ∗ ptsToUninit (ab 0 + 624#64) 48 := by
        rw [ptsToUninit_add (addr := ab 0 + 464#64) (m := 24) (n := 184) (by decide),
            ptsToUninit_add (addr := (ab 0 + 464#64) + 24#64) (m := 8) (n := 176) (by decide),
            ptsToUninit_add (addr := ((ab 0 + 464#64) + 24#64) + 8#64) (m := 1) (n := 175) (by decide),
            ptsToUninit_add (addr := (((ab 0 + 464#64) + 24#64) + 8#64) + 1#64) (m := 7) (n := 168) (by decide),
            ptsToUninit_add (addr := ((((ab 0 + 464#64) + 24#64) + 8#64) + 1#64) + 7#64) (m := 4) (n := 164) (by decide),
            ptsToUninit_add (addr := (((((ab 0 + 464#64) + 24#64) + 8#64) + 1#64) + 7#64) + 4#64) (m := 2) (n := 162) (by decide),
            ptsToUninit_add (addr := ((((((ab 0 + 464#64) + 24#64) + 8#64) + 1#64) + 7#64) + 4#64) + 2#64) (m := 2) (n := 160) (by decide),
            ptsToUninit_add (addr := (((((((ab 0 + 464#64) + 24#64) + 8#64) + 1#64) + 7#64) + 4#64) + 2#64) + 2#64) (m := 7) (n := 153) (by decide),
            ptsToUninit_add (addr := ((((((((ab 0 + 464#64) + 24#64) + 8#64) + 1#64) + 7#64) + 4#64) + 2#64) + 2#64) + 7#64) (m := 89) (n := 64) (by decide),
            ptsToUninit_add (addr := (((((((((ab 0 + 464#64) + 24#64) + 8#64) + 1#64) + 7#64) + 4#64) + 2#64) + 2#64) + 7#64) + 89#64) (m := 16) (n := 48) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [← h208a, h208b]; sep_perm
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo (ab 0 + 512#64) .full [b0, b1, b2] ∗ ptsToU32 (ab 0 + 515#64) .full (ofLe32 b3 b4 b5 b6)) ∗ _) ?_
    rw [hJoin512]
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToU32 (ab 0) .full 0#32 ∗ ptsToUninit (ab 0 + 4#64) 220 ∗
            ptsToU32 (ab 0 + 224#64) .full w224 ∗ ptsToU32 (ab 0 + 228#64) .full w228 ∗
            ptsToU64 (ab 0 + 232#64) .full q15 ∗
            (ptsToU64 (ab 0 + 240#64) .full (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 8)) ∗
              ptsToU64 (ab 0 + 248#64) .full (word64OfBytesLE spkPk.bytes.toList 24)) ∗
            (ptsToU64 (ab 0 + 256#64) .full (word64OfBytesLE spkPk.bytes.toList 16) ∗
              ptsToU64 (ab 0 + 264#64) .full (word64OfBytesLE spkPk.bytes.toList 0))) ∗
          (ptsToUninit (ab 0 + 280#64) 4 ∗ ptsToU32 (ab 0 + 284#64) .full opkIdW ∗
            ptsToU64 (ab 0 + 328#64) .full 64#64 ∗ ptsToUninit (ab 0 + 336#64) 8 ∗
            ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗ ptsToUninit (ab 0 + 360#64) 16 ∗
            (ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
              ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
              ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24)) ∗
            ptsToUninit (ab 0 + 408#64) 16 ∗
            ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
            ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4) ∗
          (ptsToUninit (ab 0 + 464#64) 24 ∗ ptsToU64 (ab 0 + 488#64) .full q23 ∗
            ptsToU8 (ab 0 + 496#64) .full b31 ∗ ptsToUninit (ab 0 + 497#64) 7 ∗
            ptsToU32 (ab 0 + 504#64) .full w9 ∗ ptsToU16 (ab 0 + 508#64) .full h13 ∗
            ptsToUninit (ab 0 + 510#64) 2 ∗ ptsTo (ab 0 + 512#64) .full [b0, b1, b2, b3, b4, b5, b6] ∗
            ptsToUninit (ab 0 + 519#64) 89 ∗ ptsToU128 (ab 0 + 608#64) .full qTail ∗
            ptsToUninit (ab 0 + 624#64) 48) ∗
          (CliAddressOwn m.Block (ab 0 + 800#64) dqHalf lName lDev ∗
            (ptsToU64 (ab 0 + 800#64) dqHalf (BitVec.ofNat 64 lCap) ∗
              ptsToU64 (ab 0 + 808#64) dqHalf lPtr ∗
              ptsTo (ab 0 + 816#64) dqHalf (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
              (if lCap = 0 then emp else ptsTo lPtr dqHalf lName) ∗
              VecU8Tail m.Block lCap lPtr .full lName)) ∗
          (PreKeyBundleOwn m.Block (ab 0 + 1232#64) dqHalf bundle ∗
            BundleHalfWitness m.Block (ab 0 + 1232#64) spkSigBuf kpkSigBuf kpkBoxPtr spkSig kpkSig kpkRaw
              spkPk spkId kpkId regId rDev ik optId optPk padSpk4 padKpk4 padEnd2) ∗
          (ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (Entails.trans (sepConj_mono hF0 (sepConj_mono hF384 (sepConj_mono hF464
        (sepConj_mono hRejoinL' (sepConj_mono hRejoinB (bupd_vecTail_to_raw m.Block bCap bPtr bundleDir hbLe hbNe))))))
        (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))))
          (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))
            (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))
              (Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _)))))))
      (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
    have h704 : ptsToUninit (ab 0 + 704#64) 528 =
        ptsToUninit (ab 0 + 704#64) 96 ∗ ptsToUninit (ab 0 + 800#64) 32 ∗ ptsToUninit (ab 0 + 832#64) 400 := by
      rw [ptsToUninit_add (addr := ab 0 + 704#64) (m := 96) (n := 432) (by decide),
          ptsToUninit_add (addr := (ab 0 + 704#64) + 96#64) (m := 32) (n := 400) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have h1232 : ptsToUninit (ab 0 + 1232#64) 344 =
        ptsToUninit (ab 0 + 1232#64) 192 ∗ ptsToUninit (ab 0 + 1424#64) 152 := by
      rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 192) (n := 152) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [h704, h1232]; sep_perm
  -- Case split on `hops.initEval ...`!
  cases hEval : hops.initEval tree.entries rName rDev lName lDev st.identityOwn st.identityPeers st.sessions bundle tape with
  | panic =>
    dsimp only
    exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (AtomSep.pure_sepConj_elim_left False.elim)
  | err =>
    dsimp only
    have hEval' := hEval; dsimp only [bundle] at hEval'; dsimp only at hPost; rw [hEval'] at hPost; dsimp only at hPost
    refine Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ (pa sa : Nat) (chIdOwn' chIdPeers' chSess' : _) (np' : BitVec 64) (tp' : List (BitVec 8)),
          ⌜pa8 - hops.initPhys ≤ pa ∧ sa8 - hops.initSlots ≤ sa⌝ ∗
          PollReadyUnitResultOwn m.Block (ab 0 + 9136#64) false ∗
          ptsToU32 (ab 0) .full 0#32 ∗
          CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
          CliAddressOwn m.Block (ab 0 + 800#64) dqHalf lName lDev ∗
          DirOwn m.Block storesPtr 1#64 0 .full chIdOwn' ∗
          DirOwn m.Block (storesPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers' ∗
          DirOwn m.Block (storesPtr + 240#64) (pl.atomAddr cst8Atom.id) 8 .full chSess' ∗
          PreKeyBundleOwn m.Block (ab 0 + 1232#64) dqHalf bundle ∗
          CoinsState pl dqTape np' tp' ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa) ∗ _) ?_
    refine sepExists_l fun pa9 => sepExists_l fun sa9 =>
      sepExists_l fun chIdOwn' => sepExists_l fun chIdPeers' => sepExists_l fun chSess' =>
      sepExists_l fun np' => sepExists_l fun tp' => pure_l fun ⟨hpa9, hsa9⟩ => ?_
    simp only [PollReadyUnitResultOwn, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_perm :
      _ ⊢ SignalProtocolErrorAnyOwn m.Block (ab 0 + 9136#64) .full ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (speAnyOwn_detach m.Block (ab 0 + 9136#64))) ?_
    refine sepExists_l fun w0 => sepExists_l fun bs40 => pure_l fun ⟨_, hbs40, hw0Ne2, hw0Ne3⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    -- Repack `StoresOwn` for `st'`.
    let st' : StoresState := { st with identityOwn := chIdOwn', identityPeers := chIdPeers', sessions := chSess' }
    have hRepackStores :
        (DirOwn m.Block storesPtr 1#64 0 .full chIdOwn' ∗
          DirOwn m.Block (storesPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers' ∗
          DirOwn m.Block (storesPtr + 80#64) (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full st.signed ∗
          DirOwn m.Block (storesPtr + 120#64) (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full st.kyberOneTime ∗
          DirOwn m.Block (storesPtr + 160#64) (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full st.kyberLastResort ∗
          DirOwn m.Block (storesPtr + 200#64) (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full st.oneTime ∗
          DirOwn m.Block (storesPtr + 240#64) (pl.atomAddr cst8Atom.id) 8 .full chSess' ∗
          DirOwn m.Block (storesPtr + 280#64) (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full st.pubDir) ⊢
        StoresOwn pl m.Block storesPtr .full st' := by
      unfold StoresOwn; exact pure_sepConj_intro_left hstores_bnd (by sep_perm)
    -- Step `B260` post-call (`w0 + 3 == 0` false) → `B261` (`!(w0 + 2 == 0)` true) → `B274`.
    v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
    have hw0Add3 : (w0 + 3#64 == 0#64) = false := by
      cases hEq : (w0 + 3#64 == 0#64) with
      | false => rfl
      | true =>
        exfalso; apply hw0Ne3
        have hZ : w0 + 3#64 = 0#64 := beq_iff_eq.mp hEq
        calc w0 = (w0 + 3#64) - 3#64 := by bv_omega
          _ = 0#64 - 3#64 := by rw [hZ]
          _ = -3#64 := by decide
    have hw0Add2 : (w0 + 2#64 == 0#64) = false := by
      cases hEq : (w0 + 2#64 == 0#64) with
      | false => rfl
      | true =>
        exfalso; apply hw0Ne2
        have hZ : w0 + 2#64 = 0#64 := beq_iff_eq.mp hEq
        calc w0 = (w0 + 2#64) - 2#64 := by bv_omega
          _ = 0#64 - 2#64 := by rw [hZ]
          _ = resultOkNeg2Word := by decide
    simp only [hw0Add3, Bool.false_eq_true, ↓reduceIte]
    prog_enter; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
    simp only [hw0Add2, Bool.not_false, ↓reduceIte]
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hCleanup (sepConj_mono_left _ hRepackStores)) ?_)
    refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 274 (by decide) _) ?_
    exact Entails.trans (by sep_perm)
      (run_b274_err_epilogue m storesPtr sretPtr spkSigBuf kpkBoxPtr kpkSigBuf lPtr bPtr
        kpkRaw.length lCap bCap pa9 sa9 w0 bs40 rName rDev st'
        (CoinsState pl dqTape np' tp' ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ F)
        hpl_d hctx_d hrt hm hAbBnd hsret hStack.1 hbs40 hRaw63 hl63 hb63
        (Entails.trans (by sep_perm) (hPost pa9 sa9 np' tp' (by omega) (by omega))))
  | ok res =>
    rcases res with ⟨chIdOwn', chIdPeers', chSess'⟩
    dsimp only
    have hEval' := hEval; dsimp only [bundle] at hEval'; dsimp only at hPost; rw [hEval'] at hPost; dsimp only at hPost
    refine Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
          ⌜pa8 - hops.initPhys ≤ pa ∧ sa8 - hops.initSlots ≤ sa⌝ ∗
          PollReadyUnitResultOwn m.Block (ab 0 + 9136#64) true ∗
          ptsToU32 (ab 0) .full 0#32 ∗
          CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
          CliAddressOwn m.Block (ab 0 + 800#64) dqHalf lName lDev ∗
          DirOwn m.Block storesPtr 1#64 0 .full chIdOwn' ∗
          DirOwn m.Block (storesPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers' ∗
          DirOwn m.Block (storesPtr + 240#64) (pl.atomAddr cst8Atom.id) 8 .full chSess' ∗
          PreKeyBundleOwn m.Block (ab 0 + 1232#64) dqHalf bundle ∗
          CoinsState pl dqTape np' tp' ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa) ∗ _) ?_
    refine sepExists_l fun pa9 => sepExists_l fun sa9 =>
      sepExists_l fun np' => sepExists_l fun tp' => pure_l fun ⟨hpa9, hsa9⟩ => ?_
    simp only [PollReadyUnitResultOwn, ↓reduceIte]
    refine Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ tail40 : List (BitVec 8),
          ⌜(ab 0 + 9136#64).toNat + 48 ≤ 2 ^ 64 ∧ tail40.length = 40⌝ ∗
          ptsToU64 (ab 0 + 9136#64) .full resultOkNeg2Word ∗
          ptsTo (ab 0 + 9136#64 + 8#64) .full tail40) ∗ _) ?_
    refine sepExists_l fun tail40 => pure_l fun ⟨_, htail40⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    let st' : StoresState := { st with identityOwn := chIdOwn', identityPeers := chIdPeers', sessions := chSess' }
    have hRepackStores :
        (DirOwn m.Block storesPtr 1#64 0 .full chIdOwn' ∗
          DirOwn m.Block (storesPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers' ∗
          DirOwn m.Block (storesPtr + 80#64) (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full st.signed ∗
          DirOwn m.Block (storesPtr + 120#64) (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full st.kyberOneTime ∗
          DirOwn m.Block (storesPtr + 160#64) (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full st.kyberLastResort ∗
          DirOwn m.Block (storesPtr + 200#64) (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full st.oneTime ∗
          DirOwn m.Block (storesPtr + 240#64) (pl.atomAddr cst8Atom.id) 8 .full chSess' ∗
          DirOwn m.Block (storesPtr + 280#64) (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full st.pubDir) ⊢
        StoresOwn pl m.Block storesPtr .full st' := by
      unfold StoresOwn; exact pure_sepConj_intro_left hstores_bnd (by sep_perm)
    have hForg9136 : (ptsToU64 (ab 0 + 9136#64) .full resultOkNeg2Word ∗ ptsTo (ab 0 + 9144#64) .full tail40) ⊢
        |==> ptsToUninit (ab 0 + 9136#64) 48 := by
      refine Entails.trans (sepConj_mono (bupd_forget_u64 (ab 0 + 9136#64) _)
        (bupd_forget_bytes (ab 0 + 9144#64) tail40 htail40)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
      have hEq : ptsToUninit (ab 0 + 9136#64) 48 = ptsToUninit (ab 0 + 9136#64) 8 ∗ ptsToUninit (ab 0 + 9144#64) 40 := by
        rw [ptsToUninit_add (addr := ab 0 + 9136#64) (m := 8) (n := 40) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.of_eq hEq.symm
    -- Step `B260` post-call (`-2 + 3 == 0` false) → `B261` (`!(-2 + 2 == 0)` false) → `B262`.
    v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
    simp only [show (resultOkNeg2Word + 3#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
    prog_enter; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
    simp only [show (!(resultOkNeg2Word + 2#64 == 0#64)) = false by decide, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (Entails.trans (sepConj_mono hCleanup hForg9136) (bupd_merge _ _))
        (sepConj_mono_left _ hRepackStores)) ?_)
    refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 262 (by decide) _) ?_
    exact Entails.trans (by sep_perm)
      (run_b262_ok_epilogue m storesPtr sretPtr spkSigBuf kpkBoxPtr kpkSigBuf lPtr bPtr
        kpkRaw.length lCap bCap pa9 sa9 rName rDev st'
        (CoinsState pl dqTape np' tp' ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ F)
        hpl hctx hrt hm hAbBnd hsret hstores_bnd hStack.1 hRaw63 hl63 hb63
        (Entails.trans (by sep_perm) (hPost pa9 sa9 np' tp' (by omega) (by omega))))

/-- Full Stage C (`B253 → B126 / B302`): frees `kPtr`/`sPtr`/`rPtr`, marshals `localAddr` and
`PreKeyBundleOwn`, calls `libsignal_cli_handshake::initiate`, and completes either the `ok` or
`err` epilogue. -/
theorem run_b253_to_end_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (hops : CliHrmModelOps)
    (hinit :
      ∀ sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
        dqR dqL dqB dqFs dqTape dqSp tree rName rDev lName lDev
        chIdOwn chIdPeers chSess bundle tape pa sa,
        AtomSep.AbiCallOk onExit (pl.symAddr handshakeInitiateSym) ctx
          (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr
            bundlePtr nextPtr dqR dqL dqB dqFs dqTape dqSp tree rName rDev lName lDev
            chIdOwn chIdPeers chSess bundle tape pa sa))
    (storesPtr sretPtr spkSigBuf kpkBoxPtr kpkSigBuf kPtr sPtr rPtr lPtr bPtr nextPtr : BitVec 64)
    (kCap sCap rCap lCap bCap pa8 sa8 physFloor slotsFloor : Nat) (qTail : BitVec 128)
    (dqFs dqTape : Dfrac) (tree : FsTree)
    (rName bundleDir lName spkSig kpkRaw kpkSig tape padMe7 : List (BitVec 8))
    (rDev lDev : BitVec 8) (regId spkId kpkId : BitVec 32)
    (optId : Option (BitVec 32)) (optPk : Option PublicKey)
    (spkPk : PublicKey) (ik : IdentityKey) (st : StoresState) (F : SepProp)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : RunAbOk maxCallee ab) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0)
    (hstores_bnd : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee ∧ hops.hrmStack ≤ maxCallee)
    (hSpk64 : spkSig.length = 64) (hSpkNe : spkSigBuf ≠ 0#64) (hSpkBnd : spkSigBuf.toNat + 64 ≤ 2 ^ 64)
    (hKpk64 : kpkSig.length = 64) (hKpkNe : kpkSigBuf ≠ 0#64) (hKpkBnd : kpkSigBuf.toNat + 64 ≤ 2 ^ 64)
    (hRaw63 : kpkRaw.length < 2 ^ 63) (hBoxNe : kpkBoxPtr ≠ 0#64) (hBoxBnd : kpkBoxPtr.toNat + kpkRaw.length ≤ 2 ^ 64)
    (hk63 : kCap < 2 ^ 63) (hs63 : sCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64) (hlBnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hbLe : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hbNe : bPtr ≠ 0#64)
    (hpadMe7 : padMe7.length = 7)
    (hqTail : qTail = word128OfBytesLE (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) 0)
    (hInitDom :
      let bundle : PreKeyBundleData :=
        { registrationId := regId, deviceId := rDev, preKeyId := optId, preKeyPublic := optPk,
          signedPreKeyId := spkId, signedPreKeyPublic := spkPk, signedPreKeySig := spkSig,
          kyberPreKeyId := kpkId, kyberPreKeyPublicRaw := kpkRaw, kyberPreKeySig := kpkSig,
          identityKey := ik }
      hops.initDom tree rName rDev lName lDev st.identityOwn st.identityPeers st.sessions bundle tape)
    (hPaIn : hops.initPhys ≤ pa8) (hSaIn : hops.initSlots ≤ sa8)
    (hPaFl : physFloor ≤ pa8 - hops.initPhys) (hSaFl : slotsFloor ≤ sa8 - hops.initSlots)
    (hPost :
      let bundle : PreKeyBundleData :=
        { registrationId := regId, deviceId := rDev, preKeyId := optId, preKeyPublic := optPk,
          signedPreKeyId := spkId, signedPreKeyPublic := spkPk, signedPreKeySig := spkSig,
          kyberPreKeyId := kpkId, kyberPreKeyPublicRaw := kpkRaw, kyberPreKeySig := kpkSig,
          identityKey := ik }
      match hops.initEval tree.entries rName rDev lName lDev st.identityOwn st.identityPeers st.sessions bundle tape with
      | .panic => True
      | .err =>
        ∀ (pa' sa' : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
          physFloor ≤ pa' → slotsFloor ≤ sa' →
          (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
            ptsToUninit storesPtr 320 ∗ CoinsState pl dqTape np' tp' ∗
            openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa' ∗ F) ⊢ retPost []
      | .ok (chIdOwn', chIdPeers', chSess') =>
        let st' : StoresState := { st with identityOwn := chIdOwn', identityPeers := chIdPeers', sessions := chSess' }
        ∀ (pa' sa' : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
          physFloor ≤ pa' → slotsFloor ≤ sa' →
          (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr (some (st', [])) ∗
            ptsToUninit storesPtr 320 ∗ CoinsState pl dqTape np' tp' ∗
            openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa' ∗ F) ⊢ retPost []) :
    let bundle : PreKeyBundleData :=
      { registrationId := regId, deviceId := rDev, preKeyId := optId, preKeyPublic := optPk,
        signedPreKeyId := spkId, signedPreKeyPublic := spkPk, signedPreKeySig := spkSig,
        kyberPreKeyId := kpkId, kyberPreKeyPublicRaw := kpkRaw, kyberPreKeySig := kpkSig,
        identityKey := ik }
    (OpkStageBHold (ab 0) optId optPk ∗
      ptsToU64 (ab 0 + 240#64) .full (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 8)) ∗
      ptsToU64 (ab 0 + 248#64) .full (word64OfBytesLE spkPk.bytes.toList 24) ∗
      ptsToU64 (ab 0 + 256#64) .full (word64OfBytesLE spkPk.bytes.toList 16) ∗
      ptsToU64 (ab 0 + 264#64) .full (word64OfBytesLE spkPk.bytes.toList 0) ∗
      ptsToU64 (ab 0 + 272#64) .full spkSigBuf ∗
      ptsToUninit (ab 0 + 280#64) 4 ∗
      ptsToU64 (ab 0 + 288#64) .full 64#64 ∗ ptsToU64 (ab 0 + 296#64) .full kPtr ∗
      ptsToUninit (ab 0 + 304#64) 8 ∗
      ptsToU64 (ab 0 + 312#64) .full kpkSigBuf ∗
      ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 kpkRaw.length) ∗
      ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
      ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
      ptsToU64 (ab 0 + 344#64) .full 64#64 ∗
      ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
      ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
      ptsToU64 (ab 0 + 376#64) .full kpkBoxPtr ∗
      ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
      ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
      ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
      ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
      ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
      ptsToU128 (ab 0 + 608#64) .full qTail ∗
      CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
      ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
      ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame4Gap (ab 0) ∗
      ptsTo spkSigBuf .full spkSig ∗ m.Block spkSigBuf 64 ∗
      ptsTo kpkSigBuf .full kpkSig ∗ m.Block kpkSigBuf 64 ∗
      (if kpkRaw.length = 0 then emp else ptsTo kpkBoxPtr .full kpkRaw ∗ m.Block kpkBoxPtr kpkRaw.length) ∗
      RawHeapBuf m.Block kCap kPtr ∗ RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
      CoinsState pl dqTape nextPtr tape ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
      (if (hops.initEval tree.entries rName rDev lName lDev st.identityOwn st.identityPeers st.sessions bundle tape).isPanic
        then abortEnv else emp) ∗
      m.Heap pa8 sa8 ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 253
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
         Val.int .w64 (if optId.isSome then 1#64 else 0#64),
         Val.int .w64 (if optId.isSome then 1#64 else 0#64),
         Val.int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 12)),
         Val.int .w64 (BitVec.zeroExtend 64 kpkId),
         Val.int .w64 (ab 0 + 896#64), Val.int .w64 64#64,
         Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16)] := by
  intro bundle
  refine Entails.trans (by sep_perm)
    (run_b253_to_b259_ok m storesPtr sretPtr spkSigBuf kpkBoxPtr kpkSigBuf kPtr sPtr rPtr lPtr bPtr
      kCap sCap rCap lCap bCap kpkRaw.length pa8 sa8 qTail rName rDev regId spkId kpkId optId optPk spkPk ik
      (ptsTo spkSigBuf .full spkSig ∗ m.Block spkSigBuf 64 ∗
        ptsTo kpkSigBuf .full kpkSig ∗ m.Block kpkSigBuf 64 ∗
        (if kpkRaw.length = 0 then emp else ptsTo kpkBoxPtr .full kpkRaw ∗ m.Block kpkBoxPtr kpkRaw.length) ∗
        ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
        CoinsState pl dqTape nextPtr tape ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
        (if (hops.initEval tree.entries rName rDev lName lDev st.identityOwn st.identityPeers st.sessions bundle tape).isPanic
          then abortEnv else emp) ∗ F)
      hpl.storesDrop hrt hm (by omega) hk63 hs63 hr63 ?_)
  intro b0 b1 b2 b3 b4 b5 b6 w224 w228 opkIdW w9 h13 q15 q23 b31 hOpk
  exact Entails.trans (by sep_perm)
    (run_b259_to_end_ok m hops hinit storesPtr sretPtr spkSigBuf kpkBoxPtr kpkSigBuf lPtr bPtr nextPtr
      lCap bCap pa8 sa8 physFloor slotsFloor qTail dqFs dqTape tree rName bundleDir lName spkSig kpkRaw kpkSig
      tape padMe7 rDev lDev regId spkId kpkId optId optPk spkPk ik st F
      b0 b1 b2 b3 b4 b5 b6 w224 w228 opkIdW w9 h13 q15 q23 b31
      hpl hctx hrt hm hAb hsret hstores_nz hstores_al hstores_bnd hStack
      hSpk64 hSpkNe hSpkBnd hKpk64 hKpkNe hKpkBnd hRaw63 hBoxNe hBoxBnd
      hlLe hl63 hlNe hlBnd hbLe hb63 hbNe hpadMe7 hqTail hOpk hInitDom hPaIn hSaIn hPaFl hSaFl hPost)

end LibsignalBinary.Proofs.Cli.MainRunInit5
