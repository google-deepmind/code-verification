/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `message_decrypt_prekey` Stage B Store Tail Part 1 (`Cli.HandshakeDecryptPrekey3b1`)

ProofLib V5 helpers for Stage B's store tail: `MdpFutDropSite`, the shared boxed-future drop
epilogue (`mdp_fut_drop_v5`: `b33..b37`, `b39..b43`, `b47..b51`, `b57..b61`), and error plaintext
cleanup (`mdp_store_err_free_pt_b79`: `b79 → (b80) → b565`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1

open Arm64 (leBytes32 leBytes128 word32OfBytesLE word128OfBytesLE)
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right
)
open AtomSep.ObjLink (CodeAtom ObjDataAtom LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open ProofLib.V4 (AllocaId Val wpOps)
open ProofLib.Arm64.V5 (aapcs64GprVals)
open GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp (cliHsMsgDecryptPrekey_hints)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word RustVecU8Own ProtoSessionData SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  saveIdentityFutVtAtom storeSessionFutVtAtom removePreKeyFutVtAtom
  markKyberPreKeyUsedFutVtAtom saveIdentityPollAtom storeSessionPollAtom removePreKeyPollAtom
  markKyberPreKeyUsedPollAtom cliDropGlueGetIdentityClosureAtom
  DynFutureVtableLoaded noopRetSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed16SelfTraitSpec boxed24AddrTraitSpec boxed32Ptr3TraitSpec
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word128)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (ptsToU128_pair_eq)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (BoxedFutRawOwn)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpArgs MdpEnv mdpMcs mdpSymAddr mdpWpBlock mdpWpOps mdpRegsOfGprs
  mdp_envs_rhs mdp_wp_abi_0 mdp_wp_ind_0 mdp_wpBlock_elimBupd_of_pures_load
  split_ptsTo_word32 split_tail40_for_exit forget_ptsTo_len
  u_split_ab u_reclaim8 mdp_reclaim_ptsTo_post mdp_blk565_drop_record_and_exit
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (uninit_merge)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)

/-! ## 1. Bitwise & Byte-Split Helpers -/

theorem neg3_add3_ne_zero {w : BitVec 64} (hne : w ≠ (-3#64 : BitVec 64)) : w + 3#64 ≠ 0#64 := by
  intro h; apply hne; bv_omega

theorem neg2_add2_ne_zero {w : BitVec 64} (hne : w ≠ resultOkNeg2Word) : w + 2#64 ≠ 0#64 := by
  intro h; apply hne; dsimp only [resultOkNeg2Word]; bv_omega

theorem split_vec24_4_16_4 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 24) :
    ptsTo p .full bs = (ptsToU32 p .full (word32OfBytesLE bs 0) ∗
      ptsToU128 (p + 4#64) .full (word128OfBytesLE (bs.drop 4) 0) ∗
      ptsToU32 (p + 20#64) .full (word32OfBytesLE (bs.drop 20) 0)) := by
  rw [split_ptsTo_word32 p (n := 20) h, split_ptsTo_word128 (p + 4#64) (n := 4) (by simp [h]),
      split_ptsTo_word32 ((p + 4#64) + 16#64) (n := 0) (by simp [h])]
  have hnil : List.drop 4 (List.drop 16 (List.drop 4 bs)) = [] := by simp [h]
  rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem split_tail36_q2_u32 (p : BitVec 64) {tail40 : List (BitVec 8)} (ht40 : tail40.length = 40) :
    ptsTo p .full (tail40.drop 4) =
      (ptsToU128 p .full (word128OfBytesLE (tail40.drop 4) 0) ∗
       ptsToU128 (p + 16#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
       ptsToU32 (p + 32#64) .full (word32OfBytesLE (tail40.drop 36) 0)) := by
  have hd36 : (tail40.drop 4).length = 36 := by simp [ht40]
  rw [split_ptsTo_word128 p (n := 20) hd36,
      split_ptsTo_word128 (p + 16#64) (n := 4) (by simp [ht40]),
      split_ptsTo_word32 ((p + 16#64) + 16#64) (n := 0) (by simp [ht40])]
  have hnil : List.drop 4 (List.drop 16 (List.drop 16 (List.drop 4 tail40))) = [] := by simp [ht40]
  rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

/-! ## 2. Shared Boxed-Future Drop Epilogue (`MdpFutDropSite`, `mdp_fut_drop_v5`) -/

/-- Identifies the 4 structurally identical `dyn Future` drop blocks in Stage B. -/
inductive MdpFutDropSite where
  | removeOpk
  | saveId
  | markKpk
  | storeSess

@[expose] def MdpFutDropSite.entryBlock : MdpFutDropSite → Nat
  | .removeOpk => 33
  | .saveId => 39
  | .markKpk => 47
  | .storeSess => 57

@[expose] def MdpFutDropSite.exitBlock : MdpFutDropSite → Nat
  | .removeOpk => 37
  | .saveId => 43
  | .markKpk => 51
  | .storeSess => 61

@[expose] def MdpFutDropSite.dstOff : MdpFutDropSite → BitVec 64
  | .removeOpk => 0x320#64
  | .saveId => 0x2c0#64
  | .markKpk => 0x2f0#64
  | .storeSess => 0x350#64

@[expose] def MdpFutDropSite.futSz : MdpFutDropSite → Nat
  | .removeOpk => 16
  | .saveId => 32
  | .markKpk => 32
  | .storeSess => 32

@[expose] def MdpFutDropSite.vtAtom : MdpFutDropSite → ObjDataAtom
  | .removeOpk => removePreKeyFutVtAtom
  | .saveId => saveIdentityFutVtAtom
  | .markKpk => markKyberPreKeyUsedFutVtAtom
  | .storeSess => storeSessionFutVtAtom

@[expose] def MdpFutDropSite.pollAtom : MdpFutDropSite → CodeAtom
  | .removeOpk => removePreKeyPollAtom
  | .saveId => saveIdentityPollAtom
  | .markKpk => markKyberPreKeyUsedPollAtom
  | .storeSess => storeSessionPollAtom

@[expose] def MdpFutDropSite.entryArgs (ab : AllocaId → BitVec 64) (a : MdpArgs) (w23 : BitVec 64) :
    MdpFutDropSite → List Val
  | .storeSess =>
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr,
       .int .w64 (ab 0 + 0x380#64), .int .w64 (ab 0 + 0x220#64), .int .w64 w23]
  | _ =>
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr,
       .int .w64 (ab 0 + 0x380#64), .int .w64 (ab 0 + 0x220#64),
       .int .w64 a.cxPtr, .int .w64 w23]

@[expose] def MdpFutDropSite.exitArgs (ab : AllocaId → BitVec 64) (a : MdpArgs)
    (w22 w23 : BitVec 64) : MdpFutDropSite → List Val
  | .storeSess =>
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr,
       .int .w64 (ab 0 + 0x380#64), .int .w64 (ab 0 + 0x220#64),
       .int .w64 w22, .int .w64 w23]
  | _ =>
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr,
       .int .w64 (ab 0 + 0x380#64), .int .w64 (ab 0 + 0x220#64),
       .int .w64 a.cxPtr, .int .w64 w22, .int .w64 w23]

theorem MdpFutDropSite.vtLoaded {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre : SepProp}
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) :
    (site : MdpFutDropSite) → ctx ⊢ DynFutureVtableLoaded pl site.vtAtom site.pollAtom site.futSz
  | .removeOpk => hs.vt_remove_opk
  | .saveId => hs.vt_save_identity
  | .markKpk => hs.vt_mark_kpk
  | .storeSess => hs.vt_store_session

private def HeldCtx (P : SepProp) : SepProp := P

local instance instMdpElimBupdBlk565 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 565 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.const .w64 0#64, []), (.bin .or .w64, [0, 5]), (.const .w64 248#64, []), (.bin .add .w64, [1, 0])]
    .w64 0 _ (by rfl) (by rfl)

set_option maxHeartbeats 600000 in
/-- Steps any of the 4 Stage-B `dyn Future` drop blocks (`b33`, `b39`, `b47`, `b57`), copying
the `40`-byte `sret` payload from `ab 0 + 0x3f8` into `w22` and `ab 0 + site.dstOff`, invoking
`fut_drop_noop_ok` if non-null, freeing `BoxedFutRawOwn m.Block futPtr site.futSz`, and reclaiming
the `futPtr + 0x2c8` (16B) and `ab 0 + 0x3f0` (48B) scratch slots. -/
theorem mdp_fut_drop_v5 (site : MdpFutDropSite) {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp) (a : MdpArgs)
    {pa sa : Nat} {futPtr w23 : BitVec 64} {tail40 : List (BitVec 8)}
    (ht40 : tail40.length = 40) :
    (ctx ∗
     ptsToU64 (a.futPtr + 0x2c8#64) .full futPtr ∗
     ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr site.vtAtom.id) ∗
     BoxedFutRawOwn m.Block futPtr site.futSz ∗
     ptsToUninit (ab 0 + site.dstOff) 36 ∗
     ptsToU64 (ab 0 + 0x3f0#64) .full w23 ∗
     ptsTo (ab 0 + 0x3f8#64) .full tail40 ∗
     m.Heap pa sa ∗
     ((ctx ∗
       ptsToUninit (a.futPtr + 0x2c8#64) 16 ∗
       ptsTo (ab 0 + site.dstOff) .full (tail40.drop 4) ∗
       ptsToUninit (ab 0 + 0x3f0#64) 48 ∗
       m.Heap pa sa) -∗
      mdpWpBlock pl ctx m pops sops ab retPost tailPost site.exitBlock
        (site.exitArgs ab a ((word32OfBytesLE tail40 0).zeroExtend 64) w23))) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost site.entryBlock
      (site.entryArgs ab a w23) := by
  have hheld_vt0 : HeldCtx ctx ⊢
      HeldCtx ctx ∗ ptsToU64 (pl.atomAddr site.vtAtom.id) .discarded (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id) := by
    dsimp only [HeldCtx]
    exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
      (sepConj_mono_right _ (Entails.trans (site.vtLoaded E.hs)
        (by dsimp only [DynFutureVtableLoaded]; sep_cancel)))
  have hheld_vt8 : HeldCtx ctx ⊢
      HeldCtx ctx ∗ ptsToU64 (pl.atomAddr site.vtAtom.id + 8#64) .discarded (BitVec.ofNat 64 site.futSz) := by
    dsimp only [HeldCtx]
    exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
      (sepConj_mono_right _ (Entails.trans (site.vtLoaded E.hs)
        (by dsimp only [DynFutureVtableLoaded]; sep_cancel)))
  have hheld_vt10 : HeldCtx ctx ⊢
      HeldCtx ctx ∗ ptsToU64 (pl.atomAddr site.vtAtom.id + 16#64) .discarded 8#64 := by
    dsimp only [HeldCtx]
    exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
      (sepConj_mono_right _ (Entails.trans (site.vtLoaded E.hs)
        (by dsimp only [DynFutureVtableLoaded]; sep_cancel)))
  have hsplit40 : ptsTo (ab 0 + 0x3f8#64) .full tail40 =
      (ptsToU32 (ab 0 + 0x3f8#64) .full (word32OfBytesLE tail40 0) ∗
       ptsToU128 (ab 0 + 0x3fc#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
       ptsToU128 (ab 0 + 0x40c#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
       ptsToU32 (ab 0 + 0x41c#64) .full (word32OfBytesLE (tail40.drop 36) 0)) := by
    have h := split_tail40_for_exit (ab 0 + 0x3f8#64) ht40
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
    exact h
  have hdst_split : ptsToUninit (ab 0 + site.dstOff) 36 =
      (ptsToUninit (ab 0 + site.dstOff) 16 ∗
       ptsToUninit (ab 0 + site.dstOff + 16#64) 16 ∗
       ptsToUninit (ab 0 + site.dstOff + 32#64) 4) := by
    rw [← uninit_merge (ab 0 + site.dstOff) 32 4 36,
        ← uninit_merge (ab 0 + site.dstOff) 16 16 32]
    simp only [BitVec.add_assoc, sepConj_assoc]
  have hdst_pack :
      (ptsToU128 (ab 0 + site.dstOff) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
       ptsToU128 (ab 0 + site.dstOff + 16#64) .full (word128OfBytesLE (tail40.drop 20) 0) ∗
       ptsToU32 (ab 0 + site.dstOff + 32#64) .full (word32OfBytesLE (tail40.drop 36) 0)) =
      ptsTo (ab 0 + site.dstOff) .full (tail40.drop 4) :=
    (split_tail36_q2_u32 (ab 0 + site.dstOff) ht40).symm
  ipm enter as [hctx, h2c8, h2d0, hfut, hdst_u, h3f0, h3f8, hheap, hk]
  ipm have [pure hfp_p, hfut_u, hfut_blk] consuming [hfut] by
    (by dsimp only [BoxedFutRawOwn]; exact Entails.rfl : BoxedFutRawOwn m.Block futPtr site.futSz ⊢ _)
  rcases hfp_p with ⟨hfp_ne, hfp_al, hfp_bnd⟩
  ipm have hheld consuming [hctx] by (Entails.rfl : ctx ⊢ HeldCtx ctx)
  ipm have [hheld, hvt0] consuming [hheld] by hheld_vt0
  ipm have [h3f8_w, h3fc_q, h40c_q, h41c_w] consuming [h3f8] by Entails.of_eq hsplit40
  ipm have [hdst0, hdst1, hdst2] consuming [hdst_u] by Entails.of_eq hdst_split
  let fsz := site.futSz
  cases site <;>
  ( dsimp only [fsz, MdpFutDropSite.entryBlock, MdpFutDropSite.exitBlock, MdpFutDropSite.dstOff,
      MdpFutDropSite.futSz, MdpFutDropSite.vtAtom, MdpFutDropSite.pollAtom,
      MdpFutDropSite.entryArgs, MdpFutDropSite.exitArgs] at *
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at *
    v5_ipm_do (prog_enter; prog_steps)
    by_cases hdrop0 : (pl.atomAddr cliDropGlueGetIdentityClosureAtom.id == 0#64) = true
    · rw [hdrop0]; simp only [↓reduceIte]
      -- dropFn == 0: skip indirect call; prog_steps steps b35 directly into b36 up to vt+16 load
      ipm have [hheld, hvt8] consuming [hheld] by hheld_vt8
      v5_ipm_do (prog_enter; prog_steps)
      ipm have [hheld, hvt10] consuming [hheld] by hheld_vt10
      v5_ipm_do prog_steps
      -- Reclaim 0x2c8..0x2d8 (16B) and 0x3f0..0x420 (48B) right at Op.call 1 (ElimBupd!)
      ipm have h3f8_raw consuming [h3f8_w, h3fc_q, h40c_q, h41c_w] by Entails.of_eq hsplit40.symm
      ipm update hu2c8 consuming [h2c8] by u_reclaim8 _ _
      ipm update hu2d0 consuming [h2d0] by u_reclaim8 _ _
      ipm update hu3f0 consuming [h3f0] by u_reclaim8 _ _
      ipm goal apply by mdp_reclaim_ptsTo_post (p := ab 0 + 0x3f8#64) ht40
      ipm goal split left [h3f8_raw]; · ipm goal exact h3f8_raw
      ipm intro hu3f8
      ipm have hu2c8_16 consuming [hu2c8, hu2d0] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c8 8 8 0x2d0 16)
      ipm have hu3f0_48 consuming [hu3f0, hu3f8] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 8 40 0x3f8 48)
      mdp_exec 1, 5, 3, 0, (E.deallocOk futPtr fsz pa sa), freeBlockNoRefundSpec, [hfut_u, hfut_blk, hheap] by
        ipm goal split left []
        · ipm goal pure; exact ⟨rfl, hfp_ne⟩
        · ipm frame
      ipm intro hheap2
      v5_ipm_do (dsimp only [wpOps]; prog_term)
      ipm have hctx consuming [hheld] by (Entails.rfl : HeldCtx ctx ⊢ ctx)
      ipm have hdst_raw consuming [H11, H1, H] by Entails.of_eq hdst_pack
      ipm goal apply hyp hk
      ipm frame
      ipm goal exact hctx
    · rw [Bool.eq_false_iff.mpr hdrop0]; simp only [Bool.false_eq_true, ↓reduceIte]
      -- dropFn != 0: call fut_drop_noop_ok via mdp_ind
      v5_ipm_do (prog_enter; prog_steps)
      mdp_ind 6, 1, 0, E.hs.fut_drop_noop_ok, noopRetSpec, [] by ipm frame
      ipm intro _hnoop
      mdp_step_ops
      ipm have [hheld, hvt8] consuming [hheld] by hheld_vt8
      v5_ipm_do (prog_enter; prog_steps)
      ipm have [hheld, hvt10] consuming [hheld] by hheld_vt10
      v5_ipm_do prog_steps
      ipm have h3f8_raw consuming [h3f8_w, h3fc_q, h40c_q, h41c_w] by Entails.of_eq hsplit40.symm
      ipm update hu2c8 consuming [h2c8] by u_reclaim8 _ _
      ipm update hu2d0 consuming [h2d0] by u_reclaim8 _ _
      ipm update hu3f0 consuming [h3f0] by u_reclaim8 _ _
      ipm goal apply by mdp_reclaim_ptsTo_post (p := ab 0 + 0x3f8#64) ht40
      ipm goal split left [h3f8_raw]; · ipm goal exact h3f8_raw
      ipm intro hu3f8
      ipm have hu2c8_16 consuming [hu2c8, hu2d0] by Entails.of_eq (uninit_merge_off a.futPtr 0x2c8 8 8 0x2d0 16)
      ipm have hu3f0_48 consuming [hu3f0, hu3f8] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 8 40 0x3f8 48)
      mdp_exec 1, 5, 3, 0, (E.deallocOk futPtr fsz pa sa), freeBlockNoRefundSpec, [hfut_u, hfut_blk, hheap] by
        ipm goal split left []
        · ipm goal pure; exact ⟨rfl, hfp_ne⟩
        · ipm frame
      ipm intro hheap2
      v5_ipm_do (dsimp only [wpOps]; prog_term)
      ipm have hctx consuming [hheld] by (Entails.rfl : HeldCtx ctx ⊢ ctx)
      ipm have hdst_raw consuming [H11, H1, H] by Entails.of_eq hdst_pack
      ipm goal apply hyp hk
      ipm frame
      ipm goal exact hctx)

/-! ## 3. Error Plaintext Drop (`b79 → (b80) → b565`) -/

set_option maxHeartbeats 400000 in
/-- Steps `b79 → (b80) → b565` (`+0x0544 → +0x3558`), copying the `36`-byte error tail from
`errScratchPtr` into `ab 0 + 0x380..0x3a4`, freeing `RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt`,
and invoking `mdp_blk565_drop_record_and_exit`. -/
theorem mdp_store_err_free_pt_b79 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp) (a : MdpArgs)
    {pa sa : Nat} {errScratchPtr w22 w0 : BitVec 64}
    {pt tail40 : List (BitVec 8)} {prev : List (List (BitVec 8))} {curr : Option ProtoSessionData}
    (ht40 : tail40.length = 40)
    (hw22 : w22.truncate 32 = word32OfBytesLE tail40 0) :
    (SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev curr ∗
     RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ∗
     ptsToUninit a.pollSretPtr 48 ∗
     ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
     ptsTo errScratchPtr .full (tail40.drop 4) ∗
     ptsToUninit (ab 0 + 0x380#64) 36 ∗
     m.Heap pa sa ∗
     ((ptsToUninit (a.futPtr + 0xe0#64) 368 ∗
       ptsToUninit (a.futPtr + 0x280#64) 24 ∗
       ptsToU64 a.pollSretPtr .full w0 ∗
       ptsTo (a.pollSretPtr + 8#64) .full tail40 ∗
       ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
       ptsToUninit errScratchPtr 36 ∗
       ptsTo (ab 0 + 0x380#64) .full (tail40.drop 4) ∗
       m.Heap pa sa) -∗ retPost [])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 79
      [.int .w64 errScratchPtr, .int .w64 a.futPtr, .int .w64 a.pollSretPtr,
       .int .w64 (ab 0 + 0x380#64), .int .w64 (ab 0 + 0x220#64),
       .int .w64 w22, .int .w64 w0] := by
  have hdst_split : ptsToUninit (ab 0 + 0x380#64) 36 =
      (ptsToUninit (ab 0 + 0x380#64) 16 ∗
       ptsToUninit (ab 0 + 0x390#64) 16 ∗
       ptsToUninit (ab 0 + 0x3a0#64) 4) := by
    rw [← uninit_merge (ab 0 + 0x380#64) 32 4 36,
        ← uninit_merge (ab 0 + 0x380#64) 16 16 32]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  have herr_len : (tail40.drop 4).length = 36 := by simp [ht40]
  ipm enter as [hrec, hpt, hsret, hst, herr, hdst_u, hheap, hret]
  ipm have ⟨pure ptCap, pure ptBuf, pure hpt_p, hpt_cap, hpt_buf, hpt_len, hpt_body⟩ consuming [hpt] by
    (by dsimp only [RustVecU8Own]; exact Entails.rfl :
      RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ⊢ _)
  rcases hpt_p with ⟨_, hpt_le, hpt_c63, hpt_nz, hpt_bnd⟩
  rw [show (a.futPtr + 0x280#64) + 8#64 = a.futPtr + 0x288#64 by bv_solve,
      show (a.futPtr + 0x280#64) + 16#64 = a.futPtr + 0x290#64 by bv_solve] at *
  ipm have [herr0, herr1, herr2] consuming [herr] by Entails.of_eq (split_tail36_q2_u32 errScratchPtr ht40)
  ipm have [hdst0, hdst1, hdst2] consuming [hdst_u] by Entails.of_eq hdst_split
  v5_ipm_do (prog_enter; prog_steps)
  ipm have herr_raw consuming [herr0, herr1, herr2] by Entails.of_eq (split_tail36_q2_u32 errScratchPtr ht40).symm
  ipm have hdst_raw consuming [H1, H, H11] by
    Entails.of_eq (by
      simpa only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
        (split_tail36_q2_u32 (ab 0 + 0x380#64) ht40).symm)
  have hpt_u24_eq :
      (ptsToUninit (a.futPtr + 0x280#64) 8 ∗ ptsToUninit (a.futPtr + 0x288#64) 8 ∗
       ptsToUninit (a.futPtr + 0x290#64) 8) = ptsToUninit (a.futPtr + 0x280#64) 24 := by
    rw [← sepConj_assoc, uninit_merge_off a.futPtr 0x280 8 8 0x288 16,
        uninit_merge_off a.futPtr 0x280 16 8 0x290 24]
  by_cases hcap0 : ptCap = 0
  · -- ptCap == 0: jump straight to b565
    subst hcap0
    simp only [beq_self_eq_true, ↓reduceIte]
    ipm update hpt_c_u consuming [hpt_cap] by u_reclaim8 _ _
    ipm update hpt_b_u consuming [hpt_buf] by u_reclaim8 _ _
    ipm update hpt_l_u consuming [hpt_len] by u_reclaim8 _ _
    ipm goal apply by mdp_reclaim_ptsTo_post (p := errScratchPtr) herr_len
    ipm goal split left [herr_raw]; · ipm goal exact herr_raw
    ipm intro herr_u
    ipm have hpt_u24 consuming [hpt_c_u, hpt_b_u, hpt_l_u] by Entails.of_eq hpt_u24_eq
    ipm goal apply by mdp_blk565_drop_record_and_exit E ab retPost tailPost
      a.futPtr a.pollSretPtr w0 w22 prev curr pa sa ht40 hw22
    ipm goal split left [hrec]; · ipm goal exact hrec
    ipm goal split left [hsret]; · ipm goal exact hsret
    ipm goal split left [hst]; · ipm goal exact hst
    ipm goal split left [hdst_raw]; · ipm goal exact hdst_raw
    ipm goal split left [hheap]; · ipm goal exact hheap
    ipm intro hpost
    ipm have [hrec_u, hs0, hs8, hst1, hdst_p, hheap_p] from hyp hpost
    ipm goal apply hyp hret
    ipm frame
  · -- ptCap != 0: b80 frees ptBuf then jumps to b565
    have hbv_ne : (BitVec.ofNat 64 ptCap == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h0; apply hcap0
      have ht := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ptCap < 2 ^ 64),
          show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
      exact ht
    rw [hbv_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
    ipm have [hpt_pts, hpt_rem, hpt_blk] consuming [hpt_body] by
      Entails.of_eq (by simp only [hcap0, ↓reduceIte] :
        (if ptCap = 0 then emp else
          ptsTo ptBuf .full pt ∗ ptsToUninit (ptBuf + BitVec.ofNat 64 pt.length) (ptCap - pt.length) ∗
          m.Block ptBuf ptCap) =
        (ptsTo ptBuf .full pt ∗ ptsToUninit (ptBuf + BitVec.ofNat 64 pt.length) (ptCap - pt.length) ∗
          m.Block ptBuf ptCap))
    v5_ipm_do (prog_enter; prog_steps)
    ipm goal apply by mdp_reclaim_ptsTo_post (p := ptBuf) (n := pt.length) rfl
    ipm goal split left [hpt_pts]; · ipm goal exact hpt_pts
    ipm intro hpt_pts_u
    ipm have hpt_all_u consuming [hpt_pts_u, hpt_rem] by
      Entails.of_eq (uninit_merge ptBuf pt.length (ptCap - pt.length) ptCap (by omega) (by omega))
    mdp_exec 1, 5, 3, 0, (E.deallocOk ptBuf ptCap pa sa), freeBlockNoRefundSpec, [hpt_all_u, hpt_blk, hheap] by
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, hpt_nz⟩
      · ipm frame
    ipm intro hheap2
    v5_ipm_do (dsimp only [wpOps]; prog_term)
    ipm update hpt_c_u consuming [hpt_cap] by u_reclaim8 _ _
    ipm update hpt_b_u consuming [hpt_buf] by u_reclaim8 _ _
    ipm update hpt_l_u consuming [hpt_len] by u_reclaim8 _ _
    ipm goal apply by mdp_reclaim_ptsTo_post (p := errScratchPtr) herr_len
    ipm goal split left [herr_raw]; · ipm goal exact herr_raw
    ipm intro herr_u
    ipm have hpt_u24 consuming [hpt_c_u, hpt_b_u, hpt_l_u] by Entails.of_eq hpt_u24_eq
    ipm goal apply by mdp_blk565_drop_record_and_exit E ab retPost tailPost
      a.futPtr a.pollSretPtr w0 w22 prev curr pa sa ht40 hw22
    ipm goal split left [hrec]; · ipm goal exact hrec
    ipm goal split left [hsret]; · ipm goal exact hsret
    ipm goal split left [hst]; · ipm goal exact hst
    ipm goal split left [hdst_raw]; · ipm goal exact hdst_raw
    ipm goal split left [hheap2]; · ipm goal exact hheap2
    ipm intro hpost
    ipm have [hrec_u, hs0, hs8, hst1, hdst_p, hheap_p] from hyp hpost
    ipm goal apply hyp hret
    ipm frame

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1
