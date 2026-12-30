/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Concurrent.Lib.Ghost
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import ProofLib.Arm64.Concurrent.Lib.FutexBarrier
public import ProofLib.Arm64.Concurrent.Lib.ElfBridge
public import CaseStudies.MiniThreadRT.Proofs.Pure.Models
public import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
public import CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueueMemSteps
import ProofLib.Arm64.Concurrent.Lib.Ipm

/-!
# Linked Addresses, Code Words, Pure Chunk Math, & Ring Buffer for `prodcons_queue`

Parametric over any `Extra` and independent of `Runtime.Impl`.
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueue

open AsmCore AsmCore.Process Arm64 Arm64.Process
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open Iris Iris.BI
open CaseStudies.MiniThreadRT.Proofs.Pure
open CaseStudies.MiniThreadRT.Proofs.Runtime

/-! ## 1. Linked Addresses, Namespaces, & Instruction Words -/

public abbrev readStdinPc     : BitVec 64 := 0x10101d8#64
public abbrev startPc         : BitVec 64 := 0x1010214#64
public abbrev mutexInitPc     : BitVec 64 := 0x1010224#64
public abbrev mutexLockPc     : BitVec 64 := 0x101022c#64
public abbrev mutexUnlockPc   : BitVec 64 := 0x101023c#64
public abbrev wgInitPc        : BitVec 64 := 0x1010244#64
public abbrev wgAddPc         : BitVec 64 := 0x101024c#64
public abbrev wgDonePc        : BitVec 64 := 0x1010254#64
public abbrev wgWaitPc        : BitVec 64 := 0x1010278#64
public abbrev condInitPc      : BitVec 64 := 0x10102a4#64
public abbrev condWaitPc      : BitVec 64 := 0x10102ac#64
public abbrev condSignalPc    : BitVec 64 := 0x10102f0#64
public abbrev condBroadcastPc : BitVec 64 := 0x101030c#64
public abbrev spawnPc         : BitVec 64 := 0x1010328#64

public abbrev summarizeBytesPc : BitVec 64 := 0x1010370#64
public abbrev producerWorkerPc : BitVec 64 := 0x10103a8#64
public abbrev consumerWorkerPc : BitVec 64 := 0x10104d8#64
public abbrev cMainPc          : BitVec 64 := 0x101064c#64

public abbrev gQMuAddr       : BitVec 64 := 0x1020840#64
public abbrev gQCountAddr    : BitVec 64 := 0x1020844#64
public abbrev gNotFullAddr   : BitVec 64 := 0x1020848#64
public abbrev gQTailAddr     : BitVec 64 := 0x102084c#64
public abbrev gDataAddr      : BitVec 64 := 0x1020850#64
public abbrev gQAddr         : BitVec 64 := 0x1030850#64
public abbrev gNotEmptyAddr  : BitVec 64 := 0x10308d0#64
public abbrev gProdDoneAddr  : BitVec 64 := 0x10308d4#64
public abbrev gWgAddr        : BitVec 64 := 0x10308d8#64
public abbrev gQHeadAddr     : BitVec 64 := 0x10308dc#64
public abbrev gResMuAddr     : BitVec 64 := 0x10308e0#64
public abbrev gTotChunksAddr : BitVec 64 := 0x10308e8#64
public abbrev gTotBytesAddr  : BitVec 64 := 0x10308f0#64
public abbrev gTotSumAddr    : BitVec 64 := 0x10308f8#64
public abbrev gTotXorAddr    : BitVec 64 := 0x1030900#64
public abbrev gArgsAddr      : BitVec 64 := 0x1030908#64
public abbrev gStacksAddr    : BitVec 64 := 0x1030970#64

@[expose] public def prodconsQueueAddrs : MtRuntimeAddrs where
  startAddr := startPc
  cMainAddr := cMainPc
  readStdinLimitAddr := readStdinPc
  spawnAddr := spawnPc
  mutexInitAddr := some mutexInitPc
  mutexLockAddr := some mutexLockPc
  mutexUnlockAddr := some mutexUnlockPc
  wgInitAddr := some wgInitPc
  wgAddAddr := some wgAddPc
  wgDoneAddr := some wgDonePc
  wgWaitAddr := some wgWaitPc
  condInitAddr := some condInitPc
  condWaitAddr := some condWaitPc
  condSignalAddr := some condSignalPc
  condBroadcastAddr := some condBroadcastPc

public abbrev nQMu      : AtomSep.MtIris.Namespace := nsChild nsRoot 0
public abbrev nNotFull  : AtomSep.MtIris.Namespace := nsChild nsRoot 1
public abbrev nNotEmpty : AtomSep.MtIris.Namespace := nsChild nsRoot 2
public abbrev nResMu    : AtomSep.MtIris.Namespace := nsChild nsRoot 3
public abbrev nWg       : AtomSep.MtIris.Namespace := nsChild nsRoot 4
public abbrev nFin      : AtomSep.MtIris.Namespace := nsChild nsRoot 5

/-- Linked AArch64 instructions of `summarize_bytes` (`0x1010370`, 14 insns). -/
@[expose] public def summarizeBytesWords : List (BitVec 32) :=
  [ 0xb4000121#32, 0xaa1f03e9#32, 0xaa1f03e8#32, 0x3840140a#32,
    0xf1000421#32, 0x8b0a0129#32, 0xca0a0108#32, 0x54ffff81#32,
    0x14000003#32, 0xaa1f03e8#32, 0xaa1f03e9#32, 0xf9000049#32,
    0xf9000068#32, 0xd65f03c0#32 ]

/-- Linked AArch64 instructions of `producer_worker` (`0x10103a8`, 76 insns). -/
@[expose] public def producerWorkerWords : List (BitVec 32) :=
  [ 0xa9ba7bfd#32, 0xa9035ff8#32, 0xf9400817#32, 0xa90457f6#32,
    0xf9400016#32, 0xa9016ffc#32, 0xeb1702df#32, 0xa90267fa#32,
    0xa9054ff4#32, 0x540005a2#32, 0xf9400418#32, 0xd503201f#32,
    0x10082353#32, 0xd503201f#32, 0x10082354#32, 0x9000009a#32,
    0xd503201f#32, 0x1010233b#32, 0x9000009c#32, 0xd503201f#32,
    0x101026d5#32, 0xd378dedd#32, 0xaa1303e0#32, 0x910403a8#32,
    0xeb18011f#32, 0x9a983119#32, 0x97ffff87#32, 0xb9484748#32,
    0x7100211f#32, 0x540000a1#32, 0xaa1403e0#32, 0xaa1303e1#32,
    0x97ffffa1#32, 0x17fffffa#32, 0xb9484f89#32, 0xd503201f#32,
    0x100820cb#32, 0x8b1d016b#32, 0xcb1d032d#32, 0x11000508#32,
    0x1100052c#32, 0x8b09136a#32, 0xaa1303e0#32, 0x7100219f#32,
    0xb9084748#32, 0x1a8907e9#32, 0xa900354b#32, 0xb9084f89#32,
    0x97ffff75#32, 0xaa1503e0#32, 0x97ffffa0#32, 0x91000ad6#32,
    0xeb1702df#32, 0x54fffc03#32, 0xd503201f#32, 0x10081df3#32,
    0xaa1303e0#32, 0x97ffff68#32, 0x90000108#32, 0xaa1303e0#32,
    0xb948d509#32, 0x11000529#32, 0xb908d509#32, 0x97ffff66#32,
    0xd503201f#32, 0x10102120#32, 0x97ffff97#32, 0xa9454ff4#32,
    0xd503201f#32, 0x101020e0#32, 0xa94457f6#32, 0xa9435ff8#32,
    0xa94267fa#32, 0xa9416ffc#32, 0xa8c67bfd#32, 0x17ffff60#32 ]

/-- Linked AArch64 instructions of `consumer_worker` (`0x10104d8`, 93 insns). -/
@[expose] public def consumerWorkerWords : List (BitVec 32) :=
  [ 0xd101c3ff#32, 0xa9017bfd#32, 0x9000011d#32, 0xa9026ffc#32,
    0x9000011b#32, 0x9000011c#32, 0xa90367fa#32, 0x90000099#32,
    0x9000011a#32, 0xa90557f6#32, 0xd503201f#32, 0x10101ef6#32,
    0xa9064ff4#32, 0xd503201f#32, 0x10081993#32, 0xd503201f#32,
    0x10101dd4#32, 0x90000115#32, 0xa9045ff8#32, 0xaa1303e0#32,
    0x97ffff41#32, 0xb9484728#32, 0x7100011f#32, 0x1a9f17e9#32,
    0x350001c8#32, 0xb948d74a#32, 0x7100055f#32, 0x54000168#32,
    0xaa1403e0#32, 0xaa1303e1#32, 0x97ffff57#32, 0xb9484728#32,
    0x7100011f#32, 0x1a9f17e9#32, 0x35000088#32, 0xb948d74a#32,
    0x7100095f#32, 0x54fffee3#32, 0x35000549#32, 0x9000010c#32,
    0xd503201f#32, 0x101016ab#32, 0xb948dd89#32, 0x51000508#32,
    0xaa1303e0#32, 0xb9084728#32, 0x8b09116b#32, 0x1100052a#32,
    0x7100215f#32, 0xa9406177#32, 0x1a8907e9#32, 0xb908dd89#32,
    0x97ffff25#32, 0xd503201f#32, 0x100814c0#32, 0x97ffff4f#32,
    0x910023e2#32, 0x910003e3#32, 0xaa1703e0#32, 0xaa1803e1#32,
    0xa9007fff#32, 0x97ffff69#32, 0xaa1603e0#32, 0x97ffff16#32,
    0xf94477a8#32, 0xf9447b69#32, 0xaa1603e0#32, 0xa9402bec#32,
    0xf9447eab#32, 0xf944838d#32, 0x91000508#32, 0x8b180129#32,
    0xf90477a8#32, 0x8b0a0168#32, 0xf9047b69#32, 0xca0c01a9#32,
    0xf9047ea8#32, 0xf9048389#32, 0x97ffff0b#32, 0x17ffffc4#32,
    0xd503201f#32, 0x10081120#32, 0x97ffff07#32, 0xa9464ff4#32,
    0xd503201f#32, 0x10101560#32, 0xa94557f6#32, 0xa9445ff8#32,
    0xa94367fa#32, 0xa9426ffc#32, 0xa9417bfd#32, 0x9101c3ff#32,
    0x17ffff03#32 ]

/-- Linked AArch64 instructions of `c_main` (`0x101064c`, 122 insns). -/
@[expose] public def cMainWords : List (BitVec 32) :=
  [ 0xd101c3ff#32, 0xd503201f#32, 0x10080fe0#32, 0x52a00021#32,
    0xa9017bfd#32, 0xa9026ffc#32, 0xa90367fa#32, 0xa9045ff8#32,
    0xa90557f6#32, 0xa9064ff4#32, 0x97fffed9#32, 0xaa0003f3#32,
    0x9103fc08#32, 0xd503201f#32, 0x10080de0#32, 0xd348fd14#32,
    0x97fffee6#32, 0xd503201f#32, 0x10080da0#32, 0x97ffff03#32,
    0xd503201f#32, 0x10101180#32, 0x97ffff00#32, 0x90000108#32,
    0x90000089#32, 0xd503201f#32, 0x10101160#32, 0xb908dd1f#32,
    0x90000088#32, 0xb908451f#32, 0x90000108#32, 0xb9084d3f#32,
    0xb908d51f#32, 0x97fffed5#32, 0xd503201f#32, 0x10101015#32,
    0x9000011d#32, 0x9000011c#32, 0x9000011b#32, 0x9000011a#32,
    0xaa1503e0#32, 0xf90477bf#32, 0xf9047b9f#32, 0xf9047f7f#32,
    0xf904835f#32, 0x97fffed1#32, 0xd503201f#32, 0x10101016#32,
    0xaa1503e0#32, 0x52800021#32, 0xa9004edf#32, 0x52800039#32,
    0xf9000ad4#32, 0x97fffecb#32, 0xd503201f#32, 0x10ffe417#32,
    0xd0000118#32, 0x9125c318#32, 0xaa1703e0#32, 0xaa1603e1#32,
    0xaa1803e2#32, 0x97fffefa#32, 0xaa1503e0#32, 0x52800021#32,
    0xa981ced9#32, 0xf9000ad4#32, 0x97fffebe#32, 0x91400b02#32,
    0xaa1703e0#32, 0xaa1603e1#32, 0x97fffef1#32, 0xaa1503e0#32,
    0x52800021#32, 0x97fffeb7#32, 0xd503201f#32, 0x10ffeb16#32,
    0x91401302#32, 0xaa1603e0#32, 0xaa1f03e1#32, 0x97fffee8#32,
    0xaa1503e0#32, 0x52800021#32, 0x97fffeae#32, 0x91401b02#32,
    0xaa1603e0#32, 0xaa1f03e1#32, 0x97fffee1#32, 0xaa1503e0#32,
    0x97fffeb3#32, 0x910023e2#32, 0x910003e3#32, 0xd503201f#32,
    0x100804a0#32, 0xaa1303e1#32, 0xa9007fff#32, 0x97fffeea#32,
    0xf94477a8#32, 0x9103fe69#32, 0xeb49211f#32, 0x54000281#32,
    0xf9447b88#32, 0xeb13011f#32, 0x54000221#32, 0xf9447f68#32,
    0xf94007e9#32, 0xeb09011f#32, 0x540001a1#32, 0xf9448348#32,
    0xf94003e9#32, 0xeb09011f#32, 0x54000121#32, 0xa9464ff4#32,
    0xa94557f6#32, 0xa9445ff8#32, 0xa94367fa#32, 0xa9426ffc#32,
    0xa9417bfd#32, 0x9101c3ff#32, 0xd65f03c0#32, 0xd503201f#32,
    0x10f7c960#32, 0x97fffe55#32 ]

/-! ## 2. Modality Cut Helpers -/

public theorem bupd_cut {Extra : Nat → Iris.GFunctor} {A B Q : MtIPropFor Extra}
    (h : A ⊢ |==> B) :
    iprop(A ∗ (B -∗ |==> Q)) ⊢ |==> Q := by
  refine (sep_mono h .rfl).trans ?_
  mt_start as ⟨hmod, hk⟩
  mt_mod hmod as hb
  mt_specialize hk with hb; mt_exact hk

public theorem fupd_cut {Extra : Nat → Iris.GFunctor} {E : CoPset} {A B Q : MtIPropFor Extra}
    (h : A ⊢ |={E, E}=> B) :
    iprop(A ∗ (B -∗ |={E, E}=> Q)) ⊢ |={E, E}=> Q := by
  refine (sep_mono h .rfl).trans ?_
  mt_start as ⟨hmod, hk⟩
  mt_mod hmod as hb
  mt_specialize hk with hb; mt_exact hk

public theorem fupd_bupd_cut {Extra : Nat → Iris.GFunctor} {E1 E2 : CoPset} {A B Q : MtIPropFor Extra}
    (h : A ⊢ |==> B) :
    iprop(A ∗ (B -∗ |={E1, E2}=> Q)) ⊢ |={E1, E2}=> Q :=
  (sep_mono (h.trans (bupd_fupd (E := E1))) .rfl).trans
    (fupd_sep_frame_r.trans ((AtomSep.MtIris.fupd_mono (BI.sep_symm.trans (BI.wand_elim .rfl))).trans
      Iris.fupd_trans))

public theorem fupd_alloc_cut {Extra : Nat → Iris.GFunctor} {E : CoPset} {B Q : MtIPropFor Extra}
    (h : (iprop(emp) : MtIPropFor Extra) ⊢ |={E, E}=> B) :
    iprop(B -∗ |={E, E}=> Q) ⊢ |={E, E}=> Q := by
  refine BI.emp_sep.mpr.trans (fupd_cut h)

/-! ## 3. Pure Chunk Arithmetic & Conservation Lemmas -/

@[expose] public def chunkOff (idx : Nat) : Nat := idx * 256
@[expose] public def chunkLen (len idx : Nat) : Nat := min (idx * 256 + 256) len - idx * 256
@[expose] public def chunkSlice (bs : List (BitVec 8)) (idx : Nat) : List (BitVec 8) :=
  (bs.drop (chunkOff idx)).take (chunkLen bs.length idx)

@[expose] public def prodCount (pid : Fin 2) (nchunks : Nat) : Nat :=
  if pid.val = 0 then (nchunks + 1) / 2 else nchunks / 2

public theorem prodCount_sum (nchunks : Nat) :
    prodCount ⟨0, by omega⟩ nchunks + prodCount ⟨1, by omega⟩ nchunks = nchunks := by
  simp [prodCount]; omega

public theorem chunkSlice_eq_take256 (bs : List (BitVec 8)) (idx : Nat) :
    chunkSlice bs idx = (bs.drop (idx * 256)).take 256 := by
  unfold chunkSlice chunkOff chunkLen
  by_cases h : idx * 256 + 256 ≤ bs.length
  · have hmin : min (idx * 256 + 256) bs.length - idx * 256 = 256 := by omega
    rw [hmin]
  · have hmin : min (idx * 256 + 256) bs.length - idx * 256 = bs.length - idx * 256 := by omega
    rw [hmin, List.take_of_length_le (by simp [List.length_drop]),
        List.take_of_length_le (by rw [List.length_drop]; omega)]

public theorem chunkSlice_length (bs : List (BitVec 8)) (idx : Nat) :
    (chunkSlice bs idx).length = chunkLen bs.length idx := by
  unfold chunkSlice chunkOff chunkLen
  simp only [List.length_take, List.length_drop]
  omega

public theorem chunkOff_add_len_le (len idx : Nat) (h : idx < (len + 255) / 256) :
    chunkOff idx + chunkLen len idx ≤ len := by
  unfold chunkOff chunkLen; omega

@[expose] public def listBytesLen (bs : List (BitVec 8)) : List Nat → Nat
  | [] => 0
  | i :: is => chunkLen bs.length i + listBytesLen bs is

@[expose] public def listBytesSum (bs : List (BitVec 8)) : List Nat → BitVec 64
  | [] => 0#64
  | i :: is => sumBytes (chunkSlice bs i) + listBytesSum bs is

@[expose] public def listBytesXor (bs : List (BitVec 8)) : List Nat → BitVec 64
  | [] => 0#64
  | i :: is => xorBytes (chunkSlice bs i) ^^^ listBytesXor bs is

public theorem listBytesLen_append (bs : List (BitVec 8)) (a b : List Nat) :
    listBytesLen bs (a ++ b) = listBytesLen bs a + listBytesLen bs b := by
  induction a with
  | nil => simp [listBytesLen]
  | cons x xs ih => simp [listBytesLen, ih, Nat.add_assoc]

public theorem listBytesSum_append (bs : List (BitVec 8)) (a b : List Nat) :
    listBytesSum bs (a ++ b) = listBytesSum bs a + listBytesSum bs b := by
  induction a with
  | nil => simp [listBytesSum]
  | cons x xs ih => simp [listBytesSum, ih, BitVec.add_assoc]

public theorem listBytesXor_append (bs : List (BitVec 8)) (a b : List Nat) :
    listBytesXor bs (a ++ b) = listBytesXor bs a ^^^ listBytesXor bs b := by
  induction a with
  | nil => simp [listBytesXor]
  | cons x xs ih => simp [listBytesXor, ih, BitVec.xor_assoc]

public theorem listBytesLen_perm (bs : List (BitVec 8)) {l1 l2 : List Nat} (hp : l1.Perm l2) :
    listBytesLen bs l1 = listBytesLen bs l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [listBytesLen, ih]
  | swap x y l => simp [listBytesLen]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

public theorem listBytesSum_perm (bs : List (BitVec 8)) {l1 l2 : List Nat} (hp : l1.Perm l2) :
    listBytesSum bs l1 = listBytesSum bs l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [listBytesSum, ih]
  | swap x y l => simp only [listBytesSum]; bv_omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

public theorem listBytesXor_perm (bs : List (BitVec 8)) {l1 l2 : List Nat} (hp : l1.Perm l2) :
    listBytesXor bs l1 = listBytesXor bs l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [listBytesXor, ih]
  | swap x y l =>
    simp only [listBytesXor]
    rw [← BitVec.xor_assoc, BitVec.xor_comm (xorBytes (chunkSlice bs y)), BitVec.xor_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem chunkBytes_eq_map_range (bs : List (BitVec 8)) :
    chunkBytes bs 256 = (List.range ((bs.length + 255) / 256)).map (chunkSlice bs) := by
  apply List.ext_getElem
  · rw [chunkBytes_length bs 256 (by omega), List.length_map, List.length_range]
    omega
  · intro i h1 h2
    have hlen : (chunkBytes bs 256).length = (bs.length + 255) / 256 := by
      rw [chunkBytes_length bs 256 (by omega)]; omega
    have hget := chunkBytes_getElem? bs 256 (by omega) i (by omega)
    rw [List.getElem?_eq_getElem h1] at hget
    injection hget with hget'
    rw [hget', List.getElem_map, List.getElem_range, chunkSlice_eq_take256]

private theorem listBytesLen_map_flatten (bs : List (BitVec 8)) (idxs : List Nat) :
    (idxs.map (chunkSlice bs)).flatten.length = listBytesLen bs idxs := by
  induction idxs with
  | nil => simp [listBytesLen]
  | cons i is ih => simp [listBytesLen, chunkSlice_length, ih]

private theorem listBytesSum_map_flatten (bs : List (BitVec 8)) (idxs : List Nat) :
    sumBytes (idxs.map (chunkSlice bs)).flatten = listBytesSum bs idxs := by
  induction idxs with
  | nil => simp [listBytesSum, sumBytes]
  | cons i is ih => simp [listBytesSum, sumBytes_append, ih]

private theorem listBytesXor_map_flatten (bs : List (BitVec 8)) (idxs : List Nat) :
    xorBytes (idxs.map (chunkSlice bs)).flatten = listBytesXor bs idxs := by
  induction idxs with
  | nil => simp [listBytesXor, xorBytes]
  | cons i is ih => simp [listBytesXor, xorBytes_append, ih]

public theorem listBytesLen_range (bs : List (BitVec 8)) :
    listBytesLen bs (List.range ((bs.length + 255) / 256)) = bs.length := by
  rw [← listBytesLen_map_flatten, ← chunkBytes_eq_map_range, chunkBytes_flatten bs 256 (by omega)]

public theorem listBytesSum_range (bs : List (BitVec 8)) :
    listBytesSum bs (List.range ((bs.length + 255) / 256)) = sumBytes bs := by
  rw [← listBytesSum_map_flatten, ← chunkBytes_eq_map_range, chunkBytes_flatten bs 256 (by omega)]

public theorem listBytesXor_range (bs : List (BitVec 8)) :
    listBytesXor bs (List.range ((bs.length + 255) / 256)) = xorBytes bs := by
  rw [← listBytesXor_map_flatten, ← chunkBytes_eq_map_range, chunkBytes_flatten bs 256 (by omega)]

private theorem nodup_sublist_perm_length {α : Type} [DecidableEq α] :
    ∀ (u l : List α), u.Nodup → (∀ x ∈ u, x ∈ l) →
      ∃ r : List α, l.Perm (u ++ r) := by
  intro u
  induction u with
  | nil => intro l _ _; exact ⟨l, List.Perm.refl l⟩
  | cons a u ih =>
    intro l hnd hsub
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l := hsub a (by simp)
    have hl' : l.Perm (a :: l.erase a) := List.perm_cons_erase ha
    have hsub' : ∀ x ∈ u, x ∈ l.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
    obtain ⟨r, hr⟩ := ih (l.erase a) hnd.2 hsub'
    exact ⟨r, hl'.trans (List.Perm.cons a hr)⟩

public theorem nodup_lt_length_le {n : Nat} {D : List Nat}
    (hnd : D.Nodup) (hlt : ∀ x ∈ D, x < n) : D.length ≤ n := by
  obtain ⟨r, hr⟩ := nodup_sublist_perm_length D (List.range n) hnd
    (fun x hx => List.mem_range.mpr (hlt x hx))
  have hlen := hr.length_eq
  rw [List.length_range, List.length_append] at hlen
  omega

public theorem nodup_lt_length_lt_of_not_mem {n idx : Nat} {D : List Nat}
    (hnd : D.Nodup) (hlt : ∀ x ∈ D, x < n) (hidx : idx < n) (hnot : idx ∉ D) :
    D.length < n := by
  have h1 : (idx :: D).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
  have h2 : ∀ x ∈ idx :: D, x < n := fun x hx => by
    simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact hidx; exact hlt x hx
  have hle := nodup_lt_length_le h1 h2
  simp only [List.length_cons] at hle; omega

public theorem nodup_lt_perm_range {n : Nat} {D : List Nat}
    (hnd : D.Nodup) (hlt : ∀ x ∈ D, x < n) (hlen : D.length = n) :
    D.Perm (List.range n) := by
  obtain ⟨r, hr⟩ := nodup_sublist_perm_length D (List.range n) hnd
    (fun x hx => List.mem_range.mpr (hlt x hx))
  have hlen' := hr.length_eq
  rw [List.length_range, List.length_append, hlen] at hlen'
  have hr_nil : r = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hr_nil
  simpa using hr.symm

/-- Indices produced by producer `pid ∈ {0, 1}` starting from `idx` (`idx, idx + 2, ... < nchunks`). -/
@[expose] public def prodIndicesFrom (nchunks idx : Nat) : List Nat :=
  if h : idx < nchunks then idx :: prodIndicesFrom nchunks (idx + 2) else []
termination_by nchunks - idx

public theorem prodIndicesFrom_eq_nil {nchunks idx : Nat} (h : ¬ idx < nchunks) :
    prodIndicesFrom nchunks idx = [] := by
  rw [prodIndicesFrom]; simp [h]

public theorem prodIndicesFrom_eq_cons {nchunks idx : Nat} (h : idx < nchunks) :
    prodIndicesFrom nchunks idx = idx :: prodIndicesFrom nchunks (idx + 2) := by
  rw [prodIndicesFrom]; simp [h]

public theorem prodIndicesFrom_length (nchunks idx : Nat) :
    (prodIndicesFrom nchunks idx).length = if idx < nchunks then (nchunks - idx + 1) / 2 else 0 := by
  by_cases h : idx < nchunks
  · rw [prodIndicesFrom_eq_cons h, List.length_cons, prodIndicesFrom_length nchunks (idx + 2)]
    split <;> omega
  · rw [prodIndicesFrom_eq_nil h]; simp [h]
termination_by nchunks - idx

public theorem prodIndicesFrom_start_length (pid : Fin 2) (nchunks : Nat) :
    (prodIndicesFrom nchunks pid.val).length = prodCount pid nchunks := by
  rw [prodIndicesFrom_length]
  rcases pid with ⟨p, hp⟩
  have h01 : p = 0 ∨ p = 1 := by omega
  rcases h01 with rfl | rfl
  · simp only [prodCount, ↓reduceIte]; split <;> omega
  · simp only [prodCount, Nat.one_ne_zero, ↓reduceIte]; split <;> omega

/-! ## 4. Ring-Buffer Points-To (`ptsToRing`) -/

@[expose] public def ringUpdate (arr : Fin 8 → BitVec 64 × BitVec 64) (i : Fin 8)
    (v : BitVec 64 × BitVec 64) : Fin 8 → BitVec 64 × BitVec 64 :=
  fun j => if j = i then v else arr j

public theorem ringUpdate_self (arr : Fin 8 → BitVec 64 × BitVec 64) (i : Fin 8)
    (v : BitVec 64 × BitVec 64) : ringUpdate arr i v i = v := by
  simp [ringUpdate]

public theorem ringUpdate_ne (arr : Fin 8 → BitVec 64 × BitVec 64) {i j : Fin 8}
    (v : BitVec 64 × BitVec 64) (hne : j ≠ i) : ringUpdate arr i v j = arr j := by
  simp [ringUpdate, hne]

@[expose] public def ptsToSlot {Extra : Nat → Iris.GFunctor} (slot : Nat) (p l : BitVec 64) :
    MtIPropFor Extra :=
  iprop(ptsTo64 (gQAddr + BitVec.ofNat 64 (16 * slot)) (.own 1) p ∗
        ptsTo64 (gQAddr + BitVec.ofNat 64 (16 * slot + 8)) (.own 1) l)

public instance instTimelessPtsToSlot {Extra : Nat → Iris.GFunctor} (slot : Nat) (p l : BitVec 64) :
    Timeless (ptsToSlot (Extra := Extra) slot p l) := by
  unfold ptsToSlot; infer_instance

public def ptsToRing {Extra : Nat → Iris.GFunctor} (arr : Fin 8 → BitVec 64 × BitVec 64) :
    MtIPropFor Extra :=
  iprop(ptsToSlot 0 (arr 0).1 (arr 0).2 ∗ ptsToSlot 1 (arr 1).1 (arr 1).2 ∗
        ptsToSlot 2 (arr 2).1 (arr 2).2 ∗ ptsToSlot 3 (arr 3).1 (arr 3).2 ∗
        ptsToSlot 4 (arr 4).1 (arr 4).2 ∗ ptsToSlot 5 (arr 5).1 (arr 5).2 ∗
        ptsToSlot 6 (arr 6).1 (arr 6).2 ∗ ptsToSlot 7 (arr 7).1 (arr 7).2)

public instance instTimelessPtsToRing {Extra : Nat → Iris.GFunctor}
    (arr : Fin 8 → BitVec 64 × BitVec 64) : Timeless (ptsToRing (Extra := Extra) arr) := by
  unfold ptsToRing; infer_instance

private theorem ptsToBytes_split_slot {Extra : Nat → Iris.GFunctor}
    (slot : Nat) (rem : Nat) (bs : List (BitVec 8)) (hlen : bs.length = 16 + rem) (hrem : rem ≤ 128) :
    ptsToBytes (Extra := Extra) (gQAddr + BitVec.ofNat 64 (16 * slot)) (.own 1) bs ⊢
      iprop(∃ p l : BitVec 64, ptsToSlot slot p l ∗
        ptsToBytes (gQAddr + BitVec.ofNat 64 (16 * (slot + 1))) (.own 1) (bs.drop 16)) := by
  rw [ptsToBytes_split_at _ (.own 1) bs 16 (by omega) (by omega)]
  have hadd16 : gQAddr + BitVec.ofNat 64 (16 * slot) + 16#64 =
      gQAddr + BitVec.ofNat 64 (16 * (slot + 1)) := by
    have : 16 * (slot + 1) = 16 * slot + 16 := by omega
    rw [this, BitVec.ofNat_add]; bv_omega
  rw [hadd16]
  refine (sep_mono (ptsToBytes_split_16 (by rw [List.length_take, hlen]; omega)) .rfl).trans ?_
  mt_start as ⟨h16, hrest⟩
  mt_cases h16 as ⟨%p, h16⟩
  mt_cases h16 as ⟨%l, ⟨hp, hl⟩⟩
  have ha8 : gQAddr + BitVec.ofNat 64 (16 * slot) + 8#64 =
      gQAddr + BitVec.ofNat 64 (16 * slot + 8) := by
    rw [BitVec.ofNat_add]; bv_omega
  mt_exists p, l
  unfold ptsToSlot; rw [← ha8]; mt_frame

public theorem ptsToRing_of_ptsToBytes128 {Extra : Nat → Iris.GFunctor}
    {bs : List (BitVec 8)} (hlen : bs.length = 128) :
    ptsToBytes (Extra := Extra) gQAddr (.own 1) bs ⊢
      iprop(∃ arr : Fin 8 → BitVec 64 × BitVec 64, ptsToRing arr) := by
  have h0 : gQAddr = gQAddr + BitVec.ofNat 64 (16 * 0) := by decide
  rw [h0]
  mt_start as hb
  mt_apply (entails_cut (ptsToBytes_split_slot 0 112 bs (by omega) (by omega)))
  mt_splitl [hb]; · mt_exact hb
  mt_intro h1; mt_cases h1 as ⟨%p0, h1⟩; mt_cases h1 as ⟨%l0, ⟨hs0, hb1⟩⟩
  mt_apply (entails_cut (ptsToBytes_split_slot 1 96 (bs.drop 16) (by simp [hlen]) (by omega)))
  mt_splitl [hb1]; · mt_exact hb1
  mt_intro h2; mt_cases h2 as ⟨%p1, h2⟩; mt_cases h2 as ⟨%l1, ⟨hs1, hb2⟩⟩
  mt_apply (entails_cut (ptsToBytes_split_slot 2 80 ((bs.drop 16).drop 16) (by simp [hlen]) (by omega)))
  mt_splitl [hb2]; · mt_exact hb2
  mt_intro h3; mt_cases h3 as ⟨%p2, h3⟩; mt_cases h3 as ⟨%l2, ⟨hs2, hb3⟩⟩
  mt_apply (entails_cut (ptsToBytes_split_slot 3 64 (((bs.drop 16).drop 16).drop 16) (by simp [hlen]) (by omega)))
  mt_splitl [hb3]; · mt_exact hb3
  mt_intro h4; mt_cases h4 as ⟨%p3, h4⟩; mt_cases h4 as ⟨%l3, ⟨hs3, hb4⟩⟩
  mt_apply (entails_cut (ptsToBytes_split_slot 4 48 ((((bs.drop 16).drop 16).drop 16).drop 16) (by simp [hlen]) (by omega)))
  mt_splitl [hb4]; · mt_exact hb4
  mt_intro h5; mt_cases h5 as ⟨%p4, h5⟩; mt_cases h5 as ⟨%l4, ⟨hs4, hb5⟩⟩
  mt_apply (entails_cut (ptsToBytes_split_slot 5 32 (((((bs.drop 16).drop 16).drop 16).drop 16).drop 16) (by simp [hlen]) (by omega)))
  mt_splitl [hb5]; · mt_exact hb5
  mt_intro h6; mt_cases h6 as ⟨%p5, h6⟩; mt_cases h6 as ⟨%l5, ⟨hs5, hb6⟩⟩
  mt_apply (entails_cut (ptsToBytes_split_slot 6 16 ((((((bs.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) (by simp [hlen]) (by omega)))
  mt_splitl [hb6]; · mt_exact hb6
  mt_intro h7; mt_cases h7 as ⟨%p6, h7⟩; mt_cases h7 as ⟨%l6, ⟨hs6, hb7⟩⟩
  mt_apply (entails_cut (ptsToBytes_split_slot 7 0 (((((((bs.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) (by simp [hlen]) (by omega)))
  mt_splitl [hb7]; · mt_exact hb7
  mt_intro h8; mt_cases h8 as ⟨%p7, h8⟩; mt_cases h8 as ⟨%l7, ⟨hs7, _⟩⟩
  let arr : Fin 8 → BitVec 64 × BitVec 64 :=
    fun i => match i.val with
      | 0 => (p0, l0) | 1 => (p1, l1) | 2 => (p2, l2) | 3 => (p3, l3)
      | 4 => (p4, l4) | 5 => (p5, l5) | 6 => (p6, l6) | _ => (p7, l7)
  mt_exists arr
  unfold ptsToRing; dsimp only [arr]; mt_frame

public theorem ptsToRing_focus {Extra : Nat → Iris.GFunctor}
    (arr : Fin 8 → BitVec 64 × BitVec 64) (i : Fin 8) :
    ptsToRing (Extra := Extra) arr ⊢
      iprop(ptsToSlot i.val (arr i).1 (arr i).2 ∗
        (∀ p' : BitVec 64, ∀ l' : BitVec 64,
          ptsToSlot i.val p' l' -∗ ptsToRing (ringUpdate arr i (p', l')))) := by
  unfold ptsToRing
  mt_start as ⟨s0, ⟨s1, ⟨s2, ⟨s3, ⟨s4, ⟨s5, ⟨s6, s7⟩⟩⟩⟩⟩⟩⟩
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 =>
    mt_splitl [s0]; · mt_exact s0
    mt_intro %p' %l' hnew; dsimp only [ringUpdate]; mt_frame
  | 1 =>
    mt_splitl [s1]; · mt_exact s1
    mt_intro %p' %l' hnew; dsimp only [ringUpdate]; mt_frame
  | 2 =>
    mt_splitl [s2]; · mt_exact s2
    mt_intro %p' %l' hnew; dsimp only [ringUpdate]; mt_frame
  | 3 =>
    mt_splitl [s3]; · mt_exact s3
    mt_intro %p' %l' hnew; dsimp only [ringUpdate]; mt_frame
  | 4 =>
    mt_splitl [s4]; · mt_exact s4
    mt_intro %p' %l' hnew; dsimp only [ringUpdate]; mt_frame
  | 5 =>
    mt_splitl [s5]; · mt_exact s5
    mt_intro %p' %l' hnew; dsimp only [ringUpdate]; mt_frame
  | 6 =>
    mt_splitl [s6]; · mt_exact s6
    mt_intro %p' %l' hnew; dsimp only [ringUpdate]; mt_frame
  | 7 =>
    mt_splitl [s7]; · mt_exact s7
    mt_intro %p' %l' hnew; dsimp only [ringUpdate]; mt_frame

end CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueue
