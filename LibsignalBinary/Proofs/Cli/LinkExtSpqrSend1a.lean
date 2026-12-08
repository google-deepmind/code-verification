/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Crypto.MlKem.KeyPairSlice -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedSend -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import GeneratedLean.SpqrAtoms
import LibsignalBinary.Proofs.SpqrV1Sync.ErasureDefs
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Spqr.PolyEval
import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure
import LibsignalBinary.Proofs.Spqr.PolyNextChunk
import LibsignalBinary.Proofs.Spqr.Top
import LibsignalBinary.Proofs.Spqr.PoolAlloc
import LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1b

/-!
# `.gib2` `PolyEncoder::next_chunk` & Standard `send_*_chunk` Contracts (`Cli.LinkExtSpqrSend1a`)

Part of [LibsignalBinary](../../../README.md).

Discharges:
1. `KeyPairCompressedBytes::{pk1, pk2}` (`CliMlkemPkSlicePlacement`, `CliMlkemPkSliceCtx`),
2. `EncWF len enc` (`len ≤ 1152`) totality & `.gib2` cost bounds for `PolyEncoder::next_chunk`,
3. `cli_spqr_poly_next_chunk_ok` and `cli_spqr_poly_next_chunk_tag64_ok`,
4. All 5 standard (`PolyEncoderOwn`) chunked `send_*_chunk` contracts.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent GName Entails emp ptsToU8
  sepConj_assoc sepConj_elim_left sepConj_mono_right sepExists_intro
  pure_sepConj_elim_left pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng.Pure (MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost)
open CryptoVerification.LibsignalSpqrV1 (PolyEncoder PolyDecoder Chunk)
open CryptoVerification.SpqrV1Sync.Erasure (needed msgPoints)
open CryptoVerification.SpqrV1Sync.SendTotal (EncWF)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess)
open LibsignalBinary.Generated.Crypto (
  rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk1Atom
  rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk2Atom
)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.MlKem.KeyPairSlice (mlkemPk1Sym mlkemPk2Sym mlkemPk1Spec
  mlkemPk2Spec mlkem_pk1_sym_ok mlkem_pk2_sym_ok)
open LibsignalBinary.Proofs.Spqr.Defs (spqrPolyEncoderNextChunkSym spqrHeaderSentSendEkChunkSym
  spqrCt1RecvSendEkChunkSym spqrEkRecvCt1SampledSendCt1ChunkSym spqrCt2SampledSendCt2ChunkSym
  spqrKeysSampledSendHdrChunkSym)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.PolyEval (polyComputeAtPhysNeed polyComputeAtSlotsCost)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (PolyEncoderNextChunkMaxOk
  polyEncoderNextChunkMaxOk_of_le_65536 polyNextChunkVal nextChunk_eq_ok
  pointInterpPhysNeed pointInterpSlotsNeed nextChunkPhysCost nextChunkSlotsCost
  nextChunkStackNeed)
open LibsignalBinary.Proofs.Spqr.PolyNextChunk (PolyEncoderNextChunkBound
  polyEncoderNextChunkBound_of_pts polyEncoderNextChunkTag64Spec)
open LibsignalBinary.Proofs.Spqr.Top (spqr_full_satisfies)
open LibsignalBinary.Proofs.Spqr.PoolAlloc (abiCallOk_drop_ctx_inv)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2OnExit cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (Relocatable)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (polyEncoderNextChunkPtrSpec
  sendChunkSingleSpec sendChunkBraidSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (NextChunkExtraPre NextChunkExtraPost)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (polyEncoderNextChunkTag64PtrSpec)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded CliNonProtocolNoMlKemLoaded
  cliStartupPlacement_of_full nonProtocol_to_noMlKem noMlKem_to_spqrFull
  cli_memcpy_uninit_of_nonProtocolNoMlKem)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes (cli_spqrCpuInitDeps_of_nonProtocolNoMlKem)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (cliSpqrPolyExtDeps_of_nonProtocolNoMlKem)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1b (polyEncoderOwn_eq polyEncoderTag64Own_eq
  polyDecoderOwn_eq relocatable_spqr_eq_send)

/-! ## 1. `KeyPairCompressedBytes::{pk1, pk2}` Placement & Context Seam -/

/-- Symbol-binding placement for `KeyPairCompressedBytes::{pk1, pk2}` (`Step 1B` `LinkBase` seam). -/
structure CliMlkemPkSlicePlacement (pl : LinkPlacement) : Prop where
  sym_pk1 :
    pl.symAddr mlkemPk1Sym =
      pl.atomAddr rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk1Atom.id := by decide
  sym_pk2 :
    pl.symAddr mlkemPk2Sym =
      pl.atomAddr rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk2Atom.id := by decide

/-- Persistent code-atom context for `KeyPairCompressedBytes::{pk1, pk2}`. -/
@[expose] def CliMlkemPkSliceCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk1Atom pl ∗
  CodeAtomLoaded rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk2Atom pl

instance instSepPersistentCliMlkemPkSliceCtx (pl : LinkPlacement) :
    SepPersistent (CliMlkemPkSliceCtx pl) := by
  unfold CliMlkemPkSliceCtx; infer_instance

theorem cli_mlkem_pk1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (hpl : CliMlkemPkSlicePlacement pl) (hctx : ctx ⊢ CliMlkemPkSliceCtx pl) :
    AbiCallOk onExit (pl.symAddr mlkemPk1Sym) ctx mlkemPk1Spec :=
  mlkem_pk1_sym_ok hpl.sym_pk1 (Entails.trans hctx (by unfold CliMlkemPkSliceCtx; sep_cancel))

theorem cli_mlkem_pk2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (hpl : CliMlkemPkSlicePlacement pl) (hctx : ctx ⊢ CliMlkemPkSliceCtx pl) :
    AbiCallOk onExit (pl.symAddr mlkemPk2Sym) ctx mlkemPk2Spec :=
  mlkem_pk2_sym_ok hpl.sym_pk2 (Entails.trans hctx (by unfold CliMlkemPkSliceCtx; sep_cancel))

/-! ## 2. Pure `EncWF` (`len ≤ 1152`) Bounds for `<PolyEncoder as Encoder>::next_chunk` -/

private theorem mallocPhys_tiny {req : Nat} (h : req ≤ 19797) :
    mallocPhysCost req = 131072 + 48 * req := by
  unfold mallocPhysCost MMAP_THRESHOLD; split
  · rw [show Nat.min = min from rfl]; omega
  · omega

private theorem mallocSlots_small {req : Nat} (h : req < 131052) :
    mallocSlotsCost req = 32 := by
  unfold mallocSlotsCost MMAP_THRESHOLD; split <;> omega

private theorem polyComputeAt_bounds_le_36 {n : Nat} (hn : n ≤ 36) :
    polyComputeAtPhysNeed n ≤ 262624 ∧ polyComputeAtSlotsCost n ≤ 68 := by
  rcases n with _ | _ | k
  · simp only [polyComputeAtPhysNeed, polyComputeAtSlotsCost,
      mallocPhys_tiny (by decide : 8 ≤ 19797), mallocSlots_small (by decide : 8 < 131052)]; omega
  · simp only [polyComputeAtPhysNeed, polyComputeAtSlotsCost, reallocPhysCost, reallocSlotsCost,
      mallocPhys_tiny (by decide : 2 ≤ 19797), mallocPhys_tiny (by decide : 8 ≤ 19797),
      mallocSlots_small (by decide : 2 < 131052), mallocSlots_small (by decide : 8 < 131052)]; omega
  · change mallocPhysCost (2 * (k + 2)) ≤ 262624 ∧ mallocSlotsCost (2 * (k + 2)) ≤ 68
    rw [mallocPhys_tiny (by omega), mallocSlots_small (by omega)]; omega

private theorem pointStep_bounds_le_36 {n : Nat} (hn : n ≤ 36) :
    pointInterpPhysNeed n + polyComputeAtPhysNeed 0 + polyComputeAtPhysNeed n ≤ 15509600 ∧
      pointInterpSlotsNeed n + polyComputeAtSlotsCost 0 + polyComputeAtSlotsCost n ≤ 3648 := by
  have hp0 : polyComputeAtPhysNeed 0 = 131456 := by simp [polyComputeAtPhysNeed, mallocPhys_tiny (by decide : 8 ≤ 19797)]
  have hs0 : polyComputeAtSlotsCost 0 = 32 := by simp [polyComputeAtSlotsCost, mallocSlots_small (by decide : 8 < 131052)]
  have hpi : pointInterpPhysNeed n =
      2 * (131072 + 48 * (4 * n)) + (131072 + 48 * (24 * n)) + (131072 + 48 * (2 * n)) +
        n * ((131072 + 48 * (2 * (n + 1))) + 2 * (131072 + 48 * (2 * n))) := by
    unfold pointInterpPhysNeed
    rw [mallocPhys_tiny (by omega), mallocPhys_tiny (by omega), mallocPhys_tiny (by omega), mallocPhys_tiny (by omega)]
  have hsi : pointInterpSlotsNeed n = 128 + 96 * n := by
    unfold pointInterpSlotsNeed
    rw [mallocSlots_small (by omega), mallocSlots_small (by omega), mallocSlots_small (by omega), mallocSlots_small (by omega)]; omega
  have hc := (polyComputeAt_bounds_le_36 hn).1
  have hmul_le : n * ((131072 + 48 * (2 * (n + 1))) + 2 * (131072 + 48 * (2 * n))) ≤
      36 * ((131072 + 48 * (2 * 37)) + 2 * (131072 + 48 * (2 * 36))) := Nat.mul_le_mul hn (by omega)
  refine ⟨by rw [hpi, hp0]; omega, ?_⟩
  rcases n with _ | _ | k
  · rw [hsi, hs0]; omega
  · rw [hsi, hs0]; have := (polyComputeAt_bounds_le_36 hn).2; omega
  · have hsk : polyComputeAtSlotsCost (k + 2) = 32 := mallocSlots_small (by omega)
    rw [hsi, hs0, hsk]; omega

private theorem list_map_sum_le {α : Type} {xs : List α} {f : α → Nat} {c : Nat}
    (hall : ∀ x ∈ xs, f x ≤ c) : (xs.map f).sum ≤ xs.length * c := by
  simpa using List.sum_le_length_nsmul (xs.map f) c (fun y hy => by
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact hall x hx)

private theorem encWf_nextChunk_props {enc : PolyEncoder} (pa : Nat)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) :
    PolyEncoderNextChunkMaxOk enc ∧ PolyEncoderNextChunkBound enc pa ∧
      nextChunkPhysCost enc ≤ cliSpqrSendBudgets.nextChunkPhys ∧
      nextChunkSlotsCost enc ≤ cliSpqrSendBudgets.nextChunkSlots := by
  have hneeded {len : Nat} (hlen : len ≤ 1152) (j : Nat) : needed len j ≤ 36 := by
    unfold needed; split <;> omega
  have h36 : match enc.s with
      | .points pts => pts.length = 16 ∧ ∀ pt ∈ pts, pt.value.length ≤ 36
      | .polys polys => polys.length = 16 ∧ ∀ p ∈ polys, p.coefficients.length ≤ 36 := by
    rcases hwf with ⟨len, hlen, msg, hinv, rfl⟩
    rcases hinv with hs | ⟨polys, hs, hplen, hpj⟩
    · rw [hs]; refine ⟨by simp [msgPoints], fun pt hpt => ?_⟩
      rcases List.mem_map.mp (by unfold msgPoints at hpt; exact hpt) with ⟨j, _, rfl⟩
      simp only [List.length_map, List.length_range]; exact hneeded hlen j
    · rw [hs]; refine ⟨hplen, fun p hp => ?_⟩
      rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩; rw [(hpj j hj).1]; exact hneeded hlen j
  have hmax : PolyEncoderNextChunkMaxOk enc := polyEncoderNextChunkMaxOk_of_le_65536 <| by
    cases hs : enc.s <;> rw [hs] at h36
    · exact ⟨h36.1, fun pt hpt => Nat.le_trans (h36.2 pt hpt) (by decide)⟩
    · exact ⟨h36.1, fun p hp => Nat.le_trans (h36.2 p hp) (by decide)⟩
  have hbnd : PolyEncoderNextChunkBound enc pa := polyEncoderNextChunkBound_of_pts pa <| by
    cases hs : enc.s <;> rw [hs] at h36
    · exact fun pt hpt => Nat.le_trans (h36.2 pt hpt) (by decide)
    · trivial
  have hm32 : mallocPhysCost 32 = 132608 := mallocPhys_tiny (by decide)
  have hm2 : mallocPhysCost 2 = 131168 := mallocPhys_tiny (by decide)
  have hs32 : mallocSlotsCost 32 = 32 := mallocSlots_small (by decide)
  have hs2 : mallocSlotsCost 2 = 32 := mallocSlots_small (by decide)
  refine ⟨hmax, hbnd, ?_, ?_⟩
  · unfold nextChunkPhysCost; dsimp only [cliSpqrSendBudgets]
    cases hs : enc.s with
    | polys polys =>
      rw [hs] at h36; dsimp only at h36 ⊢
      have hsum := list_map_sum_le (xs := polys) (f := fun p => polyComputeAtPhysNeed p.coefficients.length)
        (c := 262624) (fun p hp => (polyComputeAt_bounds_le_36 (h36.2 p hp)).1)
      rw [h36.1] at hsum; rw [hm32]; omega
    | points pts =>
      rw [hs] at h36; dsimp only at h36 ⊢
      have hsum := list_map_sum_le (xs := pts)
        (f := fun pt => pointInterpPhysNeed pt.value.length + polyComputeAtPhysNeed 0 + polyComputeAtPhysNeed pt.value.length)
        (c := 15509600) (fun pt hpt => (pointStep_bounds_le_36 (h36.2 pt hpt)).1)
      rw [h36.1] at hsum; rw [hm32, hm2]; omega
  · unfold nextChunkSlotsCost; dsimp only [cliSpqrSendBudgets]
    cases hs : enc.s with
    | polys polys =>
      rw [hs] at h36; dsimp only at h36 ⊢
      have hsum := list_map_sum_le (xs := polys) (f := fun p => polyComputeAtSlotsCost p.coefficients.length)
        (c := 68) (fun p hp => (polyComputeAt_bounds_le_36 (h36.2 p hp)).2)
      rw [h36.1] at hsum; rw [hs32]; omega
    | points pts =>
      rw [hs] at h36; dsimp only at h36 ⊢
      have hsum := list_map_sum_le (xs := pts)
        (f := fun pt => pointInterpSlotsNeed pt.value.length + polyComputeAtSlotsCost 0 + polyComputeAtSlotsCost pt.value.length)
        (c := 3648) (fun pt hpt => (pointStep_bounds_le_36 (h36.2 pt hpt)).2)
      rw [h36.1] at hsum; rw [hs32, hs2]; omega

/-! ## 3. `.gib2` `PolyEncoder::next_chunk` (`PolyEncoderOwn` & `Tag64`) & Standard `send_*_chunk` -/

section WithCliEnvNoMlKem
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
  (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
  (i : Inputs) (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8)
  {ctx : SepProp} [SepPersistent ctx]
  (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
  (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
  (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Ctx)

private theorem nextChunk_post_bridge (heap : Nat → Nat → SepProp) (enc : PolyEncoder) (pa sa : Nat)
    (hcP : nextChunkPhysCost enc ≤ cliSpqrSendBudgets.nextChunkPhys)
    (hcS : nextChunkSlotsCost enc ≤ cliSpqrSendBudgets.nextChunkSlots) :
    (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag ∗
      SpqrOnceStorageInv pl ∗ emp ∗ heap (pa - nextChunkPhysCost enc) (sa - nextChunkSlotsCost enc)) ⊢
      NextChunkExtraPost pl heap cliSpqrSendBudgets pa sa := by
  dsimp only [NextChunkExtraPost]
  refine Entails.trans ?_ (sepExists_intro _ (pa - nextChunkPhysCost enc))
  refine Entails.trans ?_ (sepExists_intro _ (sa - nextChunkSlotsCost enc))
  refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
  exact Entails.trans (by sep_perm :
    (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag ∗
      SpqrOnceStorageInv pl ∗ emp ∗ heap (pa - nextChunkPhysCost enc) (sa - nextChunkSlotsCost enc)) ⊢
    (SpqrOnceStorageInv pl ∗ heap (pa - nextChunkPhysCost enc) (sa - nextChunkSlotsCost enc)) ∗
      (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag ∗ emp))
    (sepConj_elim_left _ _)

include hrt hstat hlse hm in
theorem cli_spqr_poly_next_chunk_tight_of_nonProtocolNoMlKem
    (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) (hnc : PolyEncoder.nextChunk enc = .ok (enc', chunk)) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
      (LibsignalBinary.Proofs.Spqr.ChunkedSend.polyEncoderNextChunkPtrSpec
        m.Block encPtr chunkPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap cliSpqrSendBudgets pa sa)
        (NextChunkExtraPost pl m.Heap cliSpqrSendBudgets pa sa) 13472) := by
  intro m
  obtain ⟨hmax, hbnd, hcP, hcS⟩ := encWf_nextChunk_props pa hwf
  have heq : (enc', chunk) = polyNextChunkVal enc := by rw [nextChunk_eq_ok hmax] at hnc; exact (Except.ok.inj hnc).symm
  have henc' : enc' = (polyNextChunkVal enc).1 := congrArg Prod.fst heq
  have hchk : chunk = (polyNextChunkVal enc).2 := congrArg Prod.snd heq
  subst henc' hchk
  have hms : m.mallocStackNeed = 4880 := rfl; have hfs : m.freeStackNeed = 1680 := rfl; have hrs : m.reallocStackNeed = 4960 := rfl
  have hcall := (spqr_full_satisfies hfull.spqrFull).poly_next_chunk_chunked_ok m
    encPtr chunkPtr enc pa sa m.mallocStackNeed m.freeStackNeed m.reallocStackNeed
    (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag 32 emp
    (noMlKem_to_spqrFull hstat) (cliSpqrPolyExtDeps_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm)
    (cli_spqrCpuInitDeps_of_nonProtocolNoMlKem hfull i sp0 γ .discarded lseFlag hstat hm)
  refine abiCallOk_drop_ctx_inv hlse hcall
    (by dsimp only [LibsignalBinary.Proofs.Spqr.ChunkedSend.polyEncoderNextChunkPtrSpec, nextChunkStackNeed]; rw [hms, hfs, hrs])
    (fun _ => by
      dsimp only [LibsignalBinary.Proofs.Spqr.ChunkedSend.polyEncoderNextChunkPtrSpec, NextChunkExtraPre]
      rw [sepConj_assoc, sepConj_assoc, sepConj_assoc]
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hpa, hsa⟩
      exact pure_sepConj_intro_left ⟨hmax, hbnd, Nat.le_trans hcP hpa, Nat.le_trans hcS hsa⟩ (by sep_perm))
    (fun _ _ => sepConj_mono_right _ (sepConj_mono_right _ (nextChunk_post_bridge lseFlag m.Heap enc pa sa hcP hcS)))

include hrt hstat hlse hm in
/-- `onExit`-polymorphic `.gib2` contract matching `CliSpqrSendExtDeps.poly_next_chunk_ok`. -/
theorem cli_spqr_poly_next_chunk_of_nonProtocolNoMlKem
    (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) (hnc : PolyEncoder.nextChunk enc = .ok (enc', chunk)) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
      (polyEncoderNextChunkPtrSpec m.Block encPtr chunkPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap cliSpqrSendBudgets pa sa)
        (NextChunkExtraPost pl m.Heap cliSpqrSendBudgets pa sa)
        cliSpqrSendBudgets.nextChunkStack) :=
  AbiCallOk.conseq
    (spec := LibsignalBinary.Proofs.Spqr.ChunkedSend.polyEncoderNextChunkPtrSpec _ encPtr chunkPtr enc enc' chunk _ _ 13472)
    (by dsimp only [LibsignalBinary.Proofs.Spqr.ChunkedSend.polyEncoderNextChunkPtrSpec,
          polyEncoderNextChunkPtrSpec, cliSpqrSendBudgets]; decide)
    (fun _ => by
      dsimp only [LibsignalBinary.Proofs.Spqr.ChunkedSend.polyEncoderNextChunkPtrSpec, polyEncoderNextChunkPtrSpec]
      rw [polyEncoderOwn_eq]
      exact pure_sepConj_elim_left fun ⟨h1, h2, _, _, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [LibsignalBinary.Proofs.Spqr.ChunkedSend.polyEncoderNextChunkPtrSpec, polyEncoderNextChunkPtrSpec]
      rw [polyEncoderOwn_eq]; exact Entails.rfl)
    (cli_spqr_poly_next_chunk_tight_of_nonProtocolNoMlKem hfull hrt i sp0 γ lseFlag hstat hlse hm
      encPtr chunkPtr enc enc' chunk pa sa hwf hnc)

include hrt hstat hlse hm in
theorem cli_spqr_poly_next_chunk_tag64_tight_of_nonProtocolNoMlKem
    (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) (hnc : PolyEncoder.nextChunk enc = .ok (enc', chunk)) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
      (polyEncoderNextChunkTag64PtrSpec m.Block encPtr chunkPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap cliSpqrSendBudgets pa sa)
        (NextChunkExtraPost pl m.Heap cliSpqrSendBudgets pa sa) 13472) := by
  intro m
  obtain ⟨hmax, hbnd, hcP, hcS⟩ := encWf_nextChunk_props pa hwf
  have heq : (enc', chunk) = polyNextChunkVal enc := by rw [nextChunk_eq_ok hmax] at hnc; exact (Except.ok.inj hnc).symm
  have henc' : enc' = (polyNextChunkVal enc).1 := congrArg Prod.fst heq
  have hchk : chunk = (polyNextChunkVal enc).2 := congrArg Prod.snd heq
  subst henc' hchk
  have hms : m.mallocStackNeed = 4880 := rfl; have hfs : m.freeStackNeed = 1680 := rfl; have hrs : m.reallocStackNeed = 4960 := rfl
  have hcall := (spqr_full_satisfies hfull.spqrFull).poly_next_chunk_tag64_ok m
    encPtr chunkPtr enc pa sa m.mallocStackNeed m.freeStackNeed m.reallocStackNeed
    (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag 32 emp
    (noMlKem_to_spqrFull hstat) (cliSpqrPolyExtDeps_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm)
    (cli_spqrCpuInitDeps_of_nonProtocolNoMlKem hfull i sp0 γ .discarded lseFlag hstat hm)
  refine abiCallOk_drop_ctx_inv hlse hcall
    (by dsimp only [polyEncoderNextChunkTag64Spec, polyEncoderNextChunkTag64PtrSpec, nextChunkStackNeed]; rw [hms, hfs, hrs])
    (fun _ => by
      dsimp only [polyEncoderNextChunkTag64Spec, polyEncoderNextChunkTag64PtrSpec, NextChunkExtraPre]
      rw [polyEncoderTag64Own_eq, sepConj_assoc, sepConj_assoc, sepConj_assoc]
      apply pure_sepConj_elim_left; rintro ⟨h1, h2, _, _, _⟩
      refine pure_sepConj_intro_left ⟨h1, h2⟩ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hpa, hsa⟩
      exact pure_sepConj_intro_left ⟨hmax, hbnd, Nat.le_trans hcP hpa, Nat.le_trans hcS hsa⟩ (by sep_perm))
    (fun _ _ => by
      dsimp only [polyEncoderNextChunkTag64Spec, polyEncoderNextChunkTag64PtrSpec]
      rw [polyEncoderTag64Own_eq]
      exact sepConj_mono_right _ (sepConj_mono_right _ (nextChunk_post_bridge lseFlag m.Heap enc pa sa hcP hcS)))

include hrt hstat hlse hm in
/-- `onExit`-polymorphic `.gib2` `Tag64` contract matching `CliSpqrSendArmsExtraDeps.poly_next_chunk_tag64_ok`. -/
theorem cli_spqr_poly_next_chunk_tag64_of_nonProtocolNoMlKem
    (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) (hnc : PolyEncoder.nextChunk enc = .ok (enc', chunk)) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
      (polyEncoderNextChunkTag64PtrSpec m.Block encPtr chunkPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap cliSpqrSendBudgets pa sa)
        (NextChunkExtraPost pl m.Heap cliSpqrSendBudgets pa sa)
        cliSpqrSendBudgets.nextChunkStack) :=
  AbiCallOk.conseq
    (spec := polyEncoderNextChunkTag64PtrSpec _ encPtr chunkPtr enc enc' chunk _ _ 13472)
    (by dsimp only [polyEncoderNextChunkTag64PtrSpec, cliSpqrSendBudgets]; decide)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (cli_spqr_poly_next_chunk_tag64_tight_of_nonProtocolNoMlKem hfull hrt i sp0 γ lseFlag
      hstat hlse hm encPtr chunkPtr enc enc' chunk pa sa hwf hnc)

include hrt hstat hlse hm in
/-- `onExit`-polymorphic `HeaderSent::send_ek_chunk` (`0x50` B `UcOwn`). -/
theorem cli_spqr_header_sent_send_ek_chunk_reloc_of_nonProtocolNoMlKem
    (UcOwn : BitVec 64 → SepProp) (selfPtr sretPtr : BitVec 64)
    (enc enc' : PolyEncoder) (dec : PolyDecoder) (chunk : Chunk) (pa sa : Nat)
    (hUc : Relocatable 0x50 UcOwn)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) (hnc : PolyEncoder.nextChunk enc = .ok (enc', chunk)) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrHeaderSentSendEkChunkSym) ctx
      (sendChunkBraidSpec m.Block 0x50 64 UcOwn selfPtr sretPtr enc enc' dec chunk
        (NextChunkExtraPre pl m.Heap cliSpqrSendBudgets pa sa)
        (NextChunkExtraPost pl m.Heap cliSpqrSendBudgets pa sa)
        cliSpqrSendBudgets.nextChunkStack) :=
  AbiCallOk.conseq
    (spec := LibsignalBinary.Proofs.Spqr.ChunkedSend.sendChunkBraidSpec _ 0x50 0x530 UcOwn selfPtr sretPtr enc enc' dec chunk _ _ 13472)
    (by dsimp only [LibsignalBinary.Proofs.Spqr.ChunkedSend.sendChunkBraidSpec, sendChunkBraidSpec, cliSpqrSendBudgets]; decide)
    (fun _ => by
      dsimp only [LibsignalBinary.Proofs.Spqr.ChunkedSend.sendChunkBraidSpec, sendChunkBraidSpec]
      rw [polyEncoderOwn_eq, polyDecoderOwn_eq]; exact Entails.rfl)
    (fun _ _ => by
      dsimp only [LibsignalBinary.Proofs.Spqr.ChunkedSend.sendChunkBraidSpec, sendChunkBraidSpec]
      rw [polyEncoderOwn_eq, polyDecoderOwn_eq]; exact Entails.rfl)
    ((spqr_full_satisfies hfull.spqrFull).header_sent_send_ek_chunk_ok _ UcOwn selfPtr sretPtr enc enc' dec chunk _ _ 13472
      (noMlKem_to_spqrFull hstat) (relocatable_spqr_eq_send 0x50 UcOwn ▸ hUc)
      (cli_memcpy_uninit_of_nonProtocolNoMlKem hfull hstat .full)
      (fun eP cP _ _ _ _ _ =>
        cli_spqr_poly_next_chunk_tight_of_nonProtocolNoMlKem hfull hrt i sp0 γ lseFlag hstat hlse hm
          eP cP enc enc' chunk pa sa hwf hnc))

include hrt hstat hlse hm in
private theorem lift_single_chunk {sym : String} {tSz fSz : Nat}
    (hbase : LibsignalBinary.Proofs.Spqr.BundleSpec.ChunkedSendSingleContract pl sym tSz fSz)
    (hfSz : fSz + 13472 ≤ 64 + cliSpqrSendBudgets.nextChunkStack)
    (TailOwn : BitVec 64 → SepProp) (selfPtr sretPtr : BitVec 64)
    (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat)
    (hTail : Relocatable tSz TailOwn)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) (hnc : PolyEncoder.nextChunk enc = .ok (enc', chunk)) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr sym) ctx
      (sendChunkSingleSpec m.Block tSz 64 TailOwn selfPtr sretPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap cliSpqrSendBudgets pa sa)
        (NextChunkExtraPost pl m.Heap cliSpqrSendBudgets pa sa)
        cliSpqrSendBudgets.nextChunkStack) :=
  AbiCallOk.conseq
    (spec := LibsignalBinary.Proofs.Spqr.ChunkedSend.sendChunkSingleSpec _ tSz fSz TailOwn selfPtr sretPtr enc enc' chunk _ _ 13472)
    hfSz
    (fun _ => by
      dsimp only [LibsignalBinary.Proofs.Spqr.ChunkedSend.sendChunkSingleSpec, sendChunkSingleSpec]
      rw [polyEncoderOwn_eq]; exact Entails.rfl)
    (fun _ _ => by
      dsimp only [LibsignalBinary.Proofs.Spqr.ChunkedSend.sendChunkSingleSpec, sendChunkSingleSpec]
      rw [polyEncoderOwn_eq]; exact Entails.rfl)
    (hbase _ TailOwn selfPtr sretPtr enc enc' chunk _ _ 13472
      (noMlKem_to_spqrFull hstat) (relocatable_spqr_eq_send tSz TailOwn ▸ hTail)
      (cli_memcpy_uninit_of_nonProtocolNoMlKem hfull hstat .full)
      (fun eP cP _ _ _ _ _ =>
        cli_spqr_poly_next_chunk_tight_of_nonProtocolNoMlKem hfull hrt i sp0 γ lseFlag hstat hlse hm
          eP cP enc enc' chunk pa sa hwf hnc))

include hrt hstat hlse hm in
/-- `onExit`-polymorphic `Ct1Received::send_ek_chunk` (`0x68` B `TailOwn`). -/
theorem cli_spqr_ct1_recv_send_ek_chunk_reloc_of_nonProtocolNoMlKem
    (TailOwn : BitVec 64 → SepProp) (selfPtr sretPtr : BitVec 64)
    (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat) (hTail : Relocatable 0x68 TailOwn)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) (hnc : PolyEncoder.nextChunk enc = .ok (enc', chunk)) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrCt1RecvSendEkChunkSym) ctx
      (sendChunkSingleSpec m.Block 0x68 64 TailOwn selfPtr sretPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap cliSpqrSendBudgets pa sa)
        (NextChunkExtraPost pl m.Heap cliSpqrSendBudgets pa sa) cliSpqrSendBudgets.nextChunkStack) :=
  lift_single_chunk hfull hrt i sp0 γ lseFlag hstat hlse hm
    (spqr_full_satisfies hfull.spqrFull).ct1_recv_send_ek_chunk_ok
    (by dsimp [cliSpqrSendBudgets]; decide) TailOwn selfPtr sretPtr enc enc' chunk pa sa hTail hwf hnc

include hrt hstat hlse hm in
/-- `onExit`-polymorphic `EkReceivedCt1Sampled::send_ct1_chunk` (`0x80` B `TailOwn`). -/
theorem cli_spqr_ek_recv_ct1_sampled_send_ct1_chunk_reloc_of_nonProtocolNoMlKem
    (TailOwn : BitVec 64 → SepProp) (selfPtr sretPtr : BitVec 64)
    (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat) (hTail : Relocatable 0x80 TailOwn)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) (hnc : PolyEncoder.nextChunk enc = .ok (enc', chunk)) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrEkRecvCt1SampledSendCt1ChunkSym) ctx
      (sendChunkSingleSpec m.Block 0x80 64 TailOwn selfPtr sretPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap cliSpqrSendBudgets pa sa)
        (NextChunkExtraPost pl m.Heap cliSpqrSendBudgets pa sa) cliSpqrSendBudgets.nextChunkStack) :=
  lift_single_chunk hfull hrt i sp0 γ lseFlag hstat hlse hm
    (spqr_full_satisfies hfull.spqrFull).ek_recv_ct1_sampled_send_ct1_chunk_ok
    (by dsimp [cliSpqrSendBudgets]; decide) TailOwn selfPtr sretPtr enc enc' chunk pa sa hTail hwf hnc

include hrt hstat hlse hm in
/-- `onExit`-polymorphic `Ct2Sampled::send_ct2_chunk` (`0x38` B `TailOwn`). -/
theorem cli_spqr_ct2_sampled_send_ct2_chunk_reloc_of_nonProtocolNoMlKem
    (TailOwn : BitVec 64 → SepProp) (selfPtr sretPtr : BitVec 64)
    (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat) (hTail : Relocatable 0x38 TailOwn)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) (hnc : PolyEncoder.nextChunk enc = .ok (enc', chunk)) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrCt2SampledSendCt2ChunkSym) ctx
      (sendChunkSingleSpec m.Block 0x38 64 TailOwn selfPtr sretPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap cliSpqrSendBudgets pa sa)
        (NextChunkExtraPost pl m.Heap cliSpqrSendBudgets pa sa) cliSpqrSendBudgets.nextChunkStack) :=
  lift_single_chunk hfull hrt i sp0 γ lseFlag hstat hlse hm
    (spqr_full_satisfies hfull.spqrFull).ct2_sampled_send_ct2_chunk_ok
    (by dsimp [cliSpqrSendBudgets]; decide) TailOwn selfPtr sretPtr enc enc' chunk pa sa hTail hwf hnc

include hrt hstat hlse hm in
/-- `onExit`-polymorphic `KeysSampled::send_hdr_chunk` (`0x68` B `TailOwn`). -/
theorem cli_spqr_keys_sampled_send_hdr_chunk_68_of_nonProtocolNoMlKem
    (TailOwn : BitVec 64 → SepProp) (selfPtr sretPtr : BitVec 64)
    (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat) (hTail : Relocatable 0x68 TailOwn)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) (hnc : PolyEncoder.nextChunk enc = .ok (enc', chunk)) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrKeysSampledSendHdrChunkSym) ctx
      (sendChunkSingleSpec m.Block 0x68 64 TailOwn selfPtr sretPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap cliSpqrSendBudgets pa sa)
        (NextChunkExtraPost pl m.Heap cliSpqrSendBudgets pa sa) cliSpqrSendBudgets.nextChunkStack) :=
  lift_single_chunk hfull hrt i sp0 γ lseFlag hstat hlse hm
    (spqr_full_satisfies hfull.spqrFull).keys_sampled_send_hdr_chunk_ok
    (by dsimp [cliSpqrSendBudgets]; decide) TailOwn selfPtr sretPtr enc enc' chunk pa sa hTail hwf hnc

end WithCliEnvNoMlKem

section WithCliEnv
variable {pl : LinkPlacement}
  {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
  (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
  (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8)
  {ctx : SepProp} [SepPersistent ctx]
  (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
  (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
  (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)

include hrt hstat hlse hm in
theorem cli_spqr_poly_next_chunk_tight_ok
    (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) (hnc : PolyEncoder.nextChunk enc = .ok (enc', chunk)) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
      (LibsignalBinary.Proofs.Spqr.ChunkedSend.polyEncoderNextChunkPtrSpec
        m.Block encPtr chunkPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap cliSpqrSendBudgets pa sa)
        (NextChunkExtraPost pl m.Heap cliSpqrSendBudgets pa sa) 13472) :=
  cli_spqr_poly_next_chunk_tight_of_nonProtocolNoMlKem hfull hrt i sp0 γ lseFlag
    (nonProtocol_to_noMlKem hstat) hlse hm encPtr chunkPtr enc enc' chunk pa sa hwf hnc

include hrt hstat hlse hm in
/-- `.gib2` contract matching `CliSpqrSendExtDeps.poly_next_chunk_ok`. -/
theorem cli_spqr_poly_next_chunk_ok
    (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) (hnc : PolyEncoder.nextChunk enc = .ok (enc', chunk)) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
      (polyEncoderNextChunkPtrSpec m.Block encPtr chunkPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap cliSpqrSendBudgets pa sa)
        (NextChunkExtraPost pl m.Heap cliSpqrSendBudgets pa sa)
        cliSpqrSendBudgets.nextChunkStack) :=
  cli_spqr_poly_next_chunk_of_nonProtocolNoMlKem hfull hrt i sp0 γ lseFlag
    (nonProtocol_to_noMlKem hstat) hlse hm encPtr chunkPtr enc enc' chunk pa sa hwf hnc

include hrt hstat hlse hm in
theorem cli_spqr_poly_next_chunk_tag64_tight_ok
    (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) (hnc : PolyEncoder.nextChunk enc = .ok (enc', chunk)) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
      (polyEncoderNextChunkTag64PtrSpec m.Block encPtr chunkPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap cliSpqrSendBudgets pa sa)
        (NextChunkExtraPost pl m.Heap cliSpqrSendBudgets pa sa) 13472) :=
  cli_spqr_poly_next_chunk_tag64_tight_of_nonProtocolNoMlKem hfull hrt i sp0 γ lseFlag
    (nonProtocol_to_noMlKem hstat) hlse hm encPtr chunkPtr enc enc' chunk pa sa hwf hnc

include hrt hstat hlse hm in
/-- `.gib2` `Tag64` contract matching `CliSpqrSendArmsExtraDeps.poly_next_chunk_tag64_ok`. -/
theorem cli_spqr_poly_next_chunk_tag64_ok
    (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) (hnc : PolyEncoder.nextChunk enc = .ok (enc', chunk)) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
      (polyEncoderNextChunkTag64PtrSpec m.Block encPtr chunkPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap cliSpqrSendBudgets pa sa)
        (NextChunkExtraPost pl m.Heap cliSpqrSendBudgets pa sa)
        cliSpqrSendBudgets.nextChunkStack) :=
  cli_spqr_poly_next_chunk_tag64_of_nonProtocolNoMlKem hfull hrt i sp0 γ lseFlag
    (nonProtocol_to_noMlKem hstat) hlse hm encPtr chunkPtr enc enc' chunk pa sa hwf hnc

include hrt hstat hlse hm in
/-- `HeaderSent::send_ek_chunk` (`0x50` B `UcOwn`, Seam S1 `Relocatable 0x50`). -/
theorem cli_spqr_header_sent_send_ek_chunk_reloc_ok
    (UcOwn : BitVec 64 → SepProp) (selfPtr sretPtr : BitVec 64)
    (enc enc' : PolyEncoder) (dec : PolyDecoder) (chunk : Chunk) (pa sa : Nat)
    (hUc : Relocatable 0x50 UcOwn)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) (hnc : PolyEncoder.nextChunk enc = .ok (enc', chunk)) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrHeaderSentSendEkChunkSym) ctx
      (sendChunkBraidSpec m.Block 0x50 64 UcOwn selfPtr sretPtr enc enc' dec chunk
        (NextChunkExtraPre pl m.Heap cliSpqrSendBudgets pa sa)
        (NextChunkExtraPost pl m.Heap cliSpqrSendBudgets pa sa)
        cliSpqrSendBudgets.nextChunkStack) :=
  cli_spqr_header_sent_send_ek_chunk_reloc_of_nonProtocolNoMlKem hfull hrt i sp0 γ lseFlag
    (nonProtocol_to_noMlKem hstat) hlse hm UcOwn selfPtr sretPtr enc enc' dec chunk pa sa hUc hwf hnc

include hrt hstat hlse hm in
/-- `Ct1Received::send_ek_chunk` (`0x68` B `TailOwn`, Seam S1 `Relocatable 0x68`). -/
theorem cli_spqr_ct1_recv_send_ek_chunk_reloc_ok
    (TailOwn : BitVec 64 → SepProp) (selfPtr sretPtr : BitVec 64)
    (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat) (hTail : Relocatable 0x68 TailOwn)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) (hnc : PolyEncoder.nextChunk enc = .ok (enc', chunk)) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrCt1RecvSendEkChunkSym) ctx
      (sendChunkSingleSpec m.Block 0x68 64 TailOwn selfPtr sretPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap cliSpqrSendBudgets pa sa)
        (NextChunkExtraPost pl m.Heap cliSpqrSendBudgets pa sa) cliSpqrSendBudgets.nextChunkStack) :=
  cli_spqr_ct1_recv_send_ek_chunk_reloc_of_nonProtocolNoMlKem hfull hrt i sp0 γ lseFlag
    (nonProtocol_to_noMlKem hstat) hlse hm TailOwn selfPtr sretPtr enc enc' chunk pa sa hTail hwf hnc

include hrt hstat hlse hm in
/-- `EkReceivedCt1Sampled::send_ct1_chunk` (`0x80` B `TailOwn`, Seam S1 `Relocatable 0x80`). -/
theorem cli_spqr_ek_recv_ct1_sampled_send_ct1_chunk_reloc_ok
    (TailOwn : BitVec 64 → SepProp) (selfPtr sretPtr : BitVec 64)
    (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat) (hTail : Relocatable 0x80 TailOwn)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) (hnc : PolyEncoder.nextChunk enc = .ok (enc', chunk)) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrEkRecvCt1SampledSendCt1ChunkSym) ctx
      (sendChunkSingleSpec m.Block 0x80 64 TailOwn selfPtr sretPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap cliSpqrSendBudgets pa sa)
        (NextChunkExtraPost pl m.Heap cliSpqrSendBudgets pa sa) cliSpqrSendBudgets.nextChunkStack) :=
  cli_spqr_ek_recv_ct1_sampled_send_ct1_chunk_reloc_of_nonProtocolNoMlKem hfull hrt i sp0 γ lseFlag
    (nonProtocol_to_noMlKem hstat) hlse hm TailOwn selfPtr sretPtr enc enc' chunk pa sa hTail hwf hnc

include hrt hstat hlse hm in
/-- `Ct2Sampled::send_ct2_chunk` (`0x38` B `TailOwn`, Seam S1 `Relocatable 0x38`). -/
theorem cli_spqr_ct2_sampled_send_ct2_chunk_reloc_ok
    (TailOwn : BitVec 64 → SepProp) (selfPtr sretPtr : BitVec 64)
    (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat) (hTail : Relocatable 0x38 TailOwn)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) (hnc : PolyEncoder.nextChunk enc = .ok (enc', chunk)) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrCt2SampledSendCt2ChunkSym) ctx
      (sendChunkSingleSpec m.Block 0x38 64 TailOwn selfPtr sretPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap cliSpqrSendBudgets pa sa)
        (NextChunkExtraPost pl m.Heap cliSpqrSendBudgets pa sa) cliSpqrSendBudgets.nextChunkStack) :=
  cli_spqr_ct2_sampled_send_ct2_chunk_reloc_of_nonProtocolNoMlKem hfull hrt i sp0 γ lseFlag
    (nonProtocol_to_noMlKem hstat) hlse hm TailOwn selfPtr sretPtr enc enc' chunk pa sa hTail hwf hnc

include hrt hstat hlse hm in
/-- `KeysSampled::send_hdr_chunk` (`0x68` B `TailOwn`) matching `CliSpqrSendArmsExtraDeps`. -/
theorem cli_spqr_keys_sampled_send_hdr_chunk_68_ok
    (TailOwn : BitVec 64 → SepProp) (selfPtr sretPtr : BitVec 64)
    (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat) (hTail : Relocatable 0x68 TailOwn)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) (hnc : PolyEncoder.nextChunk enc = .ok (enc', chunk)) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrKeysSampledSendHdrChunkSym) ctx
      (sendChunkSingleSpec m.Block 0x68 64 TailOwn selfPtr sretPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap cliSpqrSendBudgets pa sa)
        (NextChunkExtraPost pl m.Heap cliSpqrSendBudgets pa sa) cliSpqrSendBudgets.nextChunkStack) :=
  cli_spqr_keys_sampled_send_hdr_chunk_68_of_nonProtocolNoMlKem hfull hrt i sp0 γ lseFlag
    (nonProtocol_to_noMlKem hstat) hlse hm TailOwn selfPtr sretPtr enc enc' chunk pa sa hTail hwf hnc

end WithCliEnv

end LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1a
