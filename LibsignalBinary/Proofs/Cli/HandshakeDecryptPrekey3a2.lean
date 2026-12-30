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
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Cli.StoresDropSpe
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `message_decrypt_prekey` Stage B Part 2a2: `SpeSliceOwn` Drop Loops & `b505/b527` Tail (`Cli.HandshakeDecryptPrekey3a2`)

ProofLib V5 `SpeSliceOwn` drop loops (`b546..b549 -> b560` and `b557..b559 -> b560`), the
all-sessions-failed error exit (`b527 -> b528/b531 -> b540 -> b544 -> b545 -> b546 -> b560`), and
the `b505 -> b527` bridge in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2

open Arm64 (leBytes64 leBytes128 word128OfBytesLE)
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails Reaches AbiCallOk regsOwn StackBelow
  emp ptsTo ptsToU8 ptsToU64 ptsToU128 ptsToUninit ptsTo_append emp_sepConj
  sepConj_elim_left sepConj_mono_right pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec)
open ProofLib.V4 (AllocaId Val wpOps)
open ProofLib.Arm64.V5 (aapcs64GprVals)
open GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp (cliHsMsgDecryptPrekey_hints)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  lanon_f338034f43cf1bed19add95adef97012_20Atom
  lanon_f338034f43cf1bed19add95adef97012_20AtomId
  libsignal_cli_handshake_cst16_off40Atom
  libsignal_cli_handshake_cst16_off40AtomId)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn
  RustVecVecU8Own ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (dropGlueSpeAnySpec handshake_drop_glue_spe_val_raw_ok)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeDropGlueSpeAtom hrm_ctx_drop_spe hrm_ctx_spe_jt)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (pure_eq_emp ofNat64_toNat)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (ofNat64_sub_one ofNat64_add_one_ne_zero)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (leBytes128_word128_exact)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (sessionStructure_peek_cap)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (hrm_ctx_lanon_20 hrm_ctx_hs_cst16_40)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpEnv MdpArgs MdpArgsValid
  mdpMcs mdpSymAddr mdpEnvCtx mdpWpBlock mdpWpOps mdpCheckCalleeGpr mdpRegsOfGprs mdpAllocSpec
  mdp_wp_abi_0 mdp_wp_abi_1 mdp_envs_rhs mdp_wpBlock_elimBupd_of_pures_load
  ofNat64_ne_zero sepImp_mp_swap u_split_ab u_reclaim8)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (uninit_merge)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b (ctx_to_spatial mdpSymAddr_19)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c (mdp_materialize_post mdp_wpBlock_elimUninit_of_pures_load)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 (SpeSliceOwn pack_dec_failed_spe_wand
  lanon20_bytes_q0_b16 mdp_rawvec_dealloc_and_err_b560)

/-! ## 1. Pure Helpers & Symbol Address Lemmas -/

theorem mdpSymAddr_93 (pl : LinkPlacement) :
    mdpSymAddr pl 93 = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_20AtomId := by
  dsimp only [mdpSymAddr, cliHsMsgDecryptPrekey_hints, List.find?]
  simp only [Nat.reduceBEq]
  exact LinkPlacement.resolveTarget_atom_zero _ _

theorem mdpSymAddr_94 (pl : LinkPlacement) :
    mdpSymAddr pl 94 = pl.atomAddr libsignal_cli_handshake_cst16_off40AtomId := by
  dsimp only [mdpSymAddr, cliHsMsgDecryptPrekey_hints, List.find?]
  simp only [Nat.reduceBEq]
  exact LinkPlacement.resolveTarget_atom_zero _ _

theorem lanon20_split_disc (pl : LinkPlacement) :
    ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_20AtomId) .discarded
      lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes =
      (ptsToU128 (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_20AtomId) .discarded
        (word128OfBytesLE lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes 0) ∗
      ptsTo ((pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_20AtomId) + 16#64) .discarded
        (lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes.drop 16)) := by
  have heq : lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes =
      leBytes128 (word128OfBytesLE lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes 0) ++
      lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes.drop 16 := by decide
  dsimp only [ptsToU128]
  conv_lhs => rw [heq]
  rw [ptsTo_append (by decide)]; rfl

theorem cst16_40_u128 (pl : LinkPlacement) :
    ptsTo (pl.atomAddr libsignal_cli_handshake_cst16_off40AtomId) .discarded
      libsignal_cli_handshake_cst16_off40Atom.bytes =
      ptsToU128 (pl.atomAddr libsignal_cli_handshake_cst16_off40AtomId) .discarded
        (word128OfBytesLE libsignal_cli_handshake_cst16_off40Atom.bytes 0) := by
  dsimp only [ptsToU128]; rw [leBytes128_word128_exact (by decide)]

theorem uninit_merge_off (base : BitVec 64) (off m n off2 mn : Nat)
    (hoff : off + m = off2 := by decide) (hmn : m + n = mn := by decide)
    (hbnd : mn ≤ 2 ^ 64 := by decide) :
    (ptsToUninit (base + BitVec.ofNat 64 off) m ∗ ptsToUninit (base + BitVec.ofNat 64 off2) n) =
      ptsToUninit (base + BitVec.ofNat 64 off) mn := by
  subst hoff
  rw [show base + BitVec.ofNat 64 (off + m) = (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 m by
    rw [BitVec.ofNat_add, BitVec.add_assoc]]
  exact uninit_merge (base + BitVec.ofNat 64 off) m n mn hmn hbnd

local instance instMdpElimBupdBlk527 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 527 args) :=
  mdp_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 88, [])] .w64 0 _ (by rfl) (by rfl)

local instance instMdpElimBupdBlk546 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 546 args) :=
  mdp_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 1000, [])] .w64 0 _ (by rfl) (by rfl)

local instance instMdpElimUninitBlk546 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimUninit (mdpWpBlock pl ctx m pops sops ab retPost tailPost 546 args) :=
  mdp_wpBlock_elimUninit_of_pures_load [(.allocaAddr 0 1000, [])] .w64 0 _ (by rfl) (by rfl)

local instance instMdpElimBupdBlk560 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 560 args) :=
  mdp_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 984, [])] .w64 0 _ (by rfl) (by rfl)

private theorem mdp_drop_glue_spe_any_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (selfPtr : BitVec 64) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueSpeAtom.id) ctx
      (dropGlueSpeAnySpec m.Heap m.Block selfPtr pa sa m.freeStackNeed) := by
  intro rb rem hsp hrem
  dsimp only [dropGlueSpeAnySpec, SignalProtocolErrorAnyOwn]
  refine Reaches.mono_pre
    (by sep_perm :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗
        ⌜rb.x0 = selfPtr⌝ ∗ (∃ₛ rv, SignalProtocolErrorValOwn m.Block selfPtr .full rv) ∗ m.Heap pa sa) ⊢
      (∃ₛ rv, SignalProtocolErrorValOwn m.Block selfPtr .full rv) ∗
        (⌜rb.x0 = selfPtr⌝ ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ m.Heap pa sa)) ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine Reaches.exists_left fun rv => ?_
  have hcall := handshake_drop_glue_spe_val_raw_ok m selfPtr rv pa sa E.hpl.no_veneers
    (hrm_ctx_drop_spe E.hctx) (hrm_ctx_spe_jt E.hctx)
    (fun ptr req => E.deallocOk ptr req pa sa) rb rem hsp hrem
  dsimp only [StoresDropSpe.dropGlueSpeValSpec] at hcall
  exact Reaches.mono_pre (by sep_perm) hcall

/-! ## 2. `SpeSliceOwn` Drop Loops (`b546..b549 → b560` & `b557..b559 → b560`) -/

/-- Drops `k + 1` elements of `SpeSliceOwn` in the `b548` loop (`+0x33d8..+0x33ec → b560`). -/
theorem mdp_drop_spe_loop_b548 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) (errBuf w0 v28 : BitVec 64) (pa sa : Nat) :
    ∀ (k : Nat) (curPtr : BitVec 64),
      k + 1 < 2 ^ 63 → curPtr.toNat + 48 * (k + 1) ≤ 2 ^ 64 →
      (SpeSliceOwn m.Block curPtr (k + 1) ∗ m.Heap pa sa ∗
        ((ptsToUninit curPtr (48 * (k + 1)) ∗ m.Heap pa sa) -∗
          mdpWpBlock pl ctx m pops sops ab retPost tailPost 560
            [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
             .int .w64 (ab 0 + 0x220#64), .int .w64 v28, .int .w64 errBuf, .int .w64 w0])) ⊢
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 548
        [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
         .int .w64 (ab 0 + 0x220#64), .int .w64 v28, .int .w64 (BitVec.ofNat 64 (k + 1)),
         .int .w64 curPtr, .int .w64 errBuf, .int .w64 w0] := by
  intro k
  induction k with
  | zero =>
    intro curPtr _ _
    ipm enter as [hsl, hheap, hk]
    ipm have [hspe, hemp] consuming [hsl] by
      (by dsimp only [SpeSliceOwn]; exact Entails.rfl :
        SpeSliceOwn m.Block curPtr 1 ⊢ SignalProtocolErrorAnyOwn m.Block curPtr .full ∗ emp)
    v5_ipm_do (prog_enter; prog_steps)
    mdp_exec 18, 9, 1, 1, mdp_drop_glue_spe_any_ok E curPtr pa sa,
      dropGlueSpeAnySpec, [hspe, hheap] by
      ipm goal split left []; · ipm goal pure; rfl
      ipm frame
    ipm intro pure _r0; ipm intro hdrop_post
    ipm have [hu48, hheap'] from hyp hdrop_post
    mdp_step_ops
    v5_ipm_do (prog_enter; dsimp only [wpOps]; prog_term)
    ipm goal apply hyp hk
    ipm frame
  | succ k ih =>
    intro curPtr hk63 hbnd
    ipm enter as [hsl, hheap, hk]
    ipm have [hspe, hrest] consuming [hsl] by
      (by dsimp only [SpeSliceOwn]; exact Entails.rfl :
        SpeSliceOwn m.Block curPtr (k + 1 + 1) ⊢
        SignalProtocolErrorAnyOwn m.Block curPtr .full ∗ SpeSliceOwn m.Block (curPtr + 48#64) (k + 1))
    v5_ipm_do (prog_enter; prog_steps)
    mdp_exec 18, 9, 1, 1, mdp_drop_glue_spe_any_ok E curPtr pa sa,
      dropGlueSpeAnySpec, [hspe, hheap] by
      ipm goal split left []; · ipm goal pure; rfl
      ipm frame
    ipm intro pure _r0; ipm intro hdrop_post
    ipm have [hu48, hheap'] from hyp hdrop_post
    mdp_step_ops
    have hsub : BitVec.ofNat 64 (k + 1 + 1) - 1#64 = BitVec.ofNat 64 (k + 1) :=
      ofNat64_sub_one (by omega) (by omega)
    have hnz : BitVec.ofNat 64 (k + 1) ≠ 0#64 := ofNat64_ne_zero (by omega) (by omega)
    rw [hsub, beq_eq_false_iff_ne.mpr hnz]
    simp only [Bool.not_false, ↓reduceIte]
    ipm goal apply by ih (curPtr + 48#64) (by omega) (by bv_omega)
    ipm goal split left [hrest]; · ipm goal exact hrest
    ipm goal split left [hheap']; · ipm goal exact hheap'
    ipm intro hdone
    ipm have [hurest, hheap''] from hyp hdone
    ipm have huall consuming [hu48, hurest] by
      Entails.of_eq (uninit_merge curPtr 48 (48 * (k + 1)) (48 * (k + 1 + 1)) (by omega) (by omega))
    ipm goal apply hyp hk
    ipm frame

/-- Drops `SpeSliceOwn` at `b546..b549` (`+0x33c8..+0x33ec → b560`), reclaiming `ab 0 + 0x3e0..0x3f0`. -/
theorem mdp_drop_spe_vec_b546 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) {pa sa errCap errLen : Nat} {errBuf w0 v28 : BitVec 64}
    (hlen_le : errLen ≤ errCap) (hcap48 : 48 * errCap < 2 ^ 63)
    (hbuf_bnd : errCap ≠ 0 → errBuf.toNat + 48 * errCap ≤ 2 ^ 64) :
    (ptsToU64 (ab 0 + 0x3e0#64) .full errBuf ∗
     ptsToU64 (ab 0 + 0x3e8#64) .full (BitVec.ofNat 64 errLen) ∗
     (if errCap = 0 then emp
      else SpeSliceOwn m.Block errBuf errLen ∗
        ptsToUninit (errBuf + BitVec.ofNat 64 (48 * errLen)) (48 * (errCap - errLen)) ∗
        m.Block errBuf (48 * errCap)) ∗
     m.Heap pa sa ∗
     ((ptsToUninit (ab 0 + 0x3e0#64) 16 ∗
       (if errCap = 0 then emp else ptsToUninit errBuf (48 * errCap) ∗ m.Block errBuf (48 * errCap)) ∗
       m.Heap pa sa) -∗
       mdpWpBlock pl ctx m pops sops ab retPost tailPost 560
         [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
          .int .w64 (ab 0 + 0x220#64), .int .w64 v28, .int .w64 errBuf, .int .w64 w0])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 546
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 (ab 0 + 0x220#64), .int .w64 v28, .int .w64 w0] := by
  ipm enter as [h3e0, h3e8, hbuf, hheap, hk]
  v5_ipm_do prog_steps_block
  cases errLen with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte]
    ipm update hu3e0 consuming [h3e0] by u_reclaim8 _ _
    ipm update hu3e8 consuming [h3e8] by u_reclaim8 _ _
    ipm have hu16 consuming [hu3e0, hu3e8] by
      Entails.of_eq (uninit_merge_off (ab 0) 0x3e0 8 8 0x3e8 16)
    ipm have hbuf' consuming [hbuf] by
      Entails.of_eq (by
        by_cases hc : errCap = 0
        · simp [hc]
        · simp [hc, SpeSliceOwn, emp_sepConj, BitVec.add_zero] :
        (if errCap = 0 then emp
         else SpeSliceOwn m.Block errBuf 0 ∗
           ptsToUninit (errBuf + BitVec.ofNat 64 (48 * 0)) (48 * (errCap - 0)) ∗
           m.Block errBuf (48 * errCap)) =
        (if errCap = 0 then emp else ptsToUninit errBuf (48 * errCap) ∗ m.Block errBuf (48 * errCap)))
    ipm goal apply hyp hk
    ipm frame
  | succ k =>
    have hnz : BitVec.ofNat 64 (k + 1) ≠ 0#64 := ofNat64_ne_zero (by omega) (by omega)
    have hc_ne : errCap ≠ 0 := by omega
    rw [beq_eq_false_iff_ne.mpr hnz]
    simp only [Bool.false_eq_true, hc_ne, ↓reduceIte]
    ipm have [hsl, htailu, hblk] from hyp hbuf
    v5_ipm_do prog_steps_block
    ipm goal apply by mdp_drop_spe_loop_b548 E ab retPost tailPost a errBuf w0 v28 pa sa k errBuf
      (by omega) (by have := hbuf_bnd hc_ne; omega)
    ipm goal split left [hsl]; · ipm goal exact hsl
    ipm goal split left [hheap]; · ipm goal exact hheap
    ipm intro hdone
    ipm have [huhead, hheap'] from hyp hdone
    ipm update hu3e0 consuming [h3e0] by u_reclaim8 _ _
    ipm update hu3e8 consuming [h3e8] by u_reclaim8 _ _
    ipm have hu16 consuming [hu3e0, hu3e8] by
      Entails.of_eq (uninit_merge_off (ab 0) 0x3e0 8 8 0x3e8 16)
    ipm have huall consuming [huhead, htailu] by
      Entails.of_eq (uninit_merge errBuf (48 * (k + 1)) (48 * (errCap - (k + 1))) (48 * errCap)
        (by omega) (by have := hbuf_bnd hc_ne; omega))
    ipm goal apply hyp hk
    ipm frame

/-- Drops `k + 1` elements of `SpeSliceOwn` in the `b559` loop (`+0x34bc..+0x34d0 → b560`). -/
theorem mdp_drop_spe_loop_b559 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) (errBuf w0 v28 : BitVec 64) (pa sa : Nat) :
    ∀ (k : Nat) (curPtr : BitVec 64),
      k + 1 < 2 ^ 63 → curPtr.toNat + 48 * (k + 1) ≤ 2 ^ 64 →
      (SpeSliceOwn m.Block curPtr (k + 1) ∗ m.Heap pa sa ∗
        ((ptsToUninit curPtr (48 * (k + 1)) ∗ m.Heap pa sa) -∗
          mdpWpBlock pl ctx m pops sops ab retPost tailPost 560
            [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
             .int .w64 (ab 0 + 0x220#64), .int .w64 v28, .int .w64 errBuf, .int .w64 w0])) ⊢
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 559
        [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
         .int .w64 (ab 0 + 0x220#64), .int .w64 v28, .int .w64 (BitVec.ofNat 64 (k + 1)),
         .int .w64 curPtr, .int .w64 errBuf, .int .w64 w0] := by
  intro k
  induction k with
  | zero =>
    intro curPtr _ _
    ipm enter as [hsl, hheap, hk]
    ipm have [hspe, hemp] consuming [hsl] by
      (by dsimp only [SpeSliceOwn]; exact Entails.rfl :
        SpeSliceOwn m.Block curPtr 1 ⊢ SignalProtocolErrorAnyOwn m.Block curPtr .full ∗ emp)
    v5_ipm_do (prog_enter; prog_steps)
    mdp_exec 18, 9, 1, 1, mdp_drop_glue_spe_any_ok E curPtr pa sa,
      dropGlueSpeAnySpec, [hspe, hheap] by
      ipm goal split left []; · ipm goal pure; rfl
      ipm frame
    ipm intro pure _r0; ipm intro hdrop_post
    ipm have [hu48, hheap'] from hyp hdrop_post
    mdp_step_ops
    dsimp only [mdpWpBlock] at *
    ipm goal apply hyp hk
    ipm frame
  | succ k ih =>
    intro curPtr hk63 hbnd
    ipm enter as [hsl, hheap, hk]
    ipm have [hspe, hrest] consuming [hsl] by
      (by dsimp only [SpeSliceOwn]; exact Entails.rfl :
        SpeSliceOwn m.Block curPtr (k + 1 + 1) ⊢
        SignalProtocolErrorAnyOwn m.Block curPtr .full ∗ SpeSliceOwn m.Block (curPtr + 48#64) (k + 1))
    v5_ipm_do (prog_enter; prog_steps)
    mdp_exec 18, 9, 1, 1, mdp_drop_glue_spe_any_ok E curPtr pa sa,
      dropGlueSpeAnySpec, [hspe, hheap] by
      ipm goal split left []; · ipm goal pure; rfl
      ipm frame
    ipm intro pure _r0; ipm intro hdrop_post
    ipm have [hu48, hheap'] from hyp hdrop_post
    mdp_step_ops
    have hsub : BitVec.ofNat 64 (k + 1 + 1) - 1#64 = BitVec.ofNat 64 (k + 1) :=
      ofNat64_sub_one (by omega) (by omega)
    have hnz : BitVec.ofNat 64 (k + 1) ≠ 0#64 := ofNat64_ne_zero (by omega) (by omega)
    rw [hsub, beq_eq_false_iff_ne.mpr hnz]
    simp only [Bool.not_false, ↓reduceIte]
    ipm goal apply by ih (curPtr + 48#64) (by omega) (by bv_omega)
    ipm goal split left [hrest]; · ipm goal exact hrest
    ipm goal split left [hheap']; · ipm goal exact hheap'
    ipm intro hdone
    ipm have [hurest, hheap''] from hyp hdone
    ipm have huall consuming [hu48, hurest] by
      Entails.of_eq (uninit_merge curPtr 48 (48 * (k + 1)) (48 * (k + 1 + 1)) (by omega) (by omega))
    ipm goal apply hyp hk
    ipm frame

/-- Drops `SpeSliceOwn` at `b557..b559` (`+0x34ac..+0x34d0 → b560`), reclaiming `ab 0 + 0x3e0..0x3f0`. -/
theorem mdp_drop_spe_vec_b557 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) {pa sa errCap errLen : Nat} {errBuf w0 v28 : BitVec 64}
    (hlen_le : errLen ≤ errCap) (hcap48 : 48 * errCap < 2 ^ 63)
    (hbuf_bnd : errCap ≠ 0 → errBuf.toNat + 48 * errCap ≤ 2 ^ 64) :
    (ptsToU64 (ab 0 + 0x3e0#64) .full errBuf ∗
     ptsToU64 (ab 0 + 0x3e8#64) .full (BitVec.ofNat 64 errLen) ∗
     (if errCap = 0 then emp
      else SpeSliceOwn m.Block errBuf errLen ∗
        ptsToUninit (errBuf + BitVec.ofNat 64 (48 * errLen)) (48 * (errCap - errLen)) ∗
        m.Block errBuf (48 * errCap)) ∗
     m.Heap pa sa ∗
     ((ptsToUninit (ab 0 + 0x3e0#64) 16 ∗
       (if errCap = 0 then emp else ptsToUninit errBuf (48 * errCap) ∗ m.Block errBuf (48 * errCap)) ∗
       m.Heap pa sa) -∗
       mdpWpBlock pl ctx m pops sops ab retPost tailPost 560
         [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
          .int .w64 (ab 0 + 0x220#64), .int .w64 v28, .int .w64 errBuf, .int .w64 w0])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 557
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 (ab 0 + 0x220#64), .int .w64 v28, .int .w64 w0] := by
  ipm enter as [h3e0, h3e8, hbuf, hheap, hk]
  v5_ipm_do prog_steps_block
  cases errLen with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte]
    ipm update hu3e0 consuming [h3e0] by u_reclaim8 _ _
    ipm update hu3e8 consuming [h3e8] by u_reclaim8 _ _
    ipm have hu16 consuming [hu3e0, hu3e8] by
      Entails.of_eq (uninit_merge_off (ab 0) 0x3e0 8 8 0x3e8 16)
    ipm have hbuf' consuming [hbuf] by
      Entails.of_eq (by
        by_cases hc : errCap = 0
        · simp [hc]
        · simp [hc, SpeSliceOwn, emp_sepConj, BitVec.add_zero] :
        (if errCap = 0 then emp
         else SpeSliceOwn m.Block errBuf 0 ∗
           ptsToUninit (errBuf + BitVec.ofNat 64 (48 * 0)) (48 * (errCap - 0)) ∗
           m.Block errBuf (48 * errCap)) =
        (if errCap = 0 then emp else ptsToUninit errBuf (48 * errCap) ∗ m.Block errBuf (48 * errCap)))
    ipm goal apply hyp hk
    ipm frame
  | succ k =>
    have hnz : BitVec.ofNat 64 (k + 1) ≠ 0#64 := ofNat64_ne_zero (by omega) (by omega)
    have hc_ne : errCap ≠ 0 := by omega
    rw [beq_eq_false_iff_ne.mpr hnz]
    simp only [Bool.false_eq_true, hc_ne, ↓reduceIte]
    ipm have [hsl, htailu, hblk] from hyp hbuf
    v5_ipm_do prog_steps_block
    ipm goal apply by mdp_drop_spe_loop_b559 E ab retPost tailPost a errBuf w0 v28 pa sa k errBuf
      (by omega) (by have := hbuf_bnd hc_ne; omega)
    ipm goal split left [hsl]; · ipm goal exact hsl
    ipm goal split left [hheap]; · ipm goal exact hheap
    ipm intro hdone
    ipm have [huhead, hheap'] from hyp hdone
    ipm update hu3e0 consuming [h3e0] by u_reclaim8 _ _
    ipm update hu3e8 consuming [h3e8] by u_reclaim8 _ _
    ipm have hu16 consuming [hu3e0, hu3e8] by
      Entails.of_eq (uninit_merge_off (ab 0) 0x3e0 8 8 0x3e8 16)
    ipm have huall consuming [huhead, htailu] by
      Entails.of_eq (uninit_merge errBuf (48 * (k + 1)) (48 * (errCap - (k + 1))) (48 * errCap)
        (by omega) (by have := hbuf_bnd hc_ne; omega))
    ipm goal apply hyp hk
    ipm frame

/-! ## 3. All-Sessions-Failed Exit (`b527 → b528/b531 → b540 → b544 → b545 → b546 → b560`) & `b505 → b527` -/

set_option maxHeartbeats 600000 in
/-- All-sessions-failed error exit (`b527 → b528/b531 → b540 → b544 → b545 → b546 → b560 → b562 → b564 → b565`),
valid for any `curr : Option ProtoSessionData` (both `some sd` and `none`). -/
private def HeldCtx (P : SepProp) : SepProp := P

theorem mdp_all_sessions_failed_b527 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) {pa sa errCap errLen : Nat} {errBuf v28 v29 v23 : BitVec 64}
    {prev : List (List (BitVec 8))} {curr : Option ProtoSessionData}
    (ha : MdpArgsValid a)
    (hpa17 : mallocPhysCost 17 ≤ pa) (hsa17 : mallocSlotsCost 17 ≤ sa)
    (hlen_le : errLen ≤ errCap) (hcap48 : 48 * errCap < 2 ^ 63)
    (hbuf_nz : errCap ≠ 0 → errBuf ≠ 0#64)
    (hbuf_bnd : errCap ≠ 0 → errBuf.toNat + 48 * errCap ≤ 2 ^ 64) :
    (ctx ∗
     SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev curr ∗
     ptsToUninit a.pollSretPtr 48 ∗
     ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
     ptsToU64 (ab 0 + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
     ptsToUninit (ab 0 + 0x260#64) 20 ∗
     ptsToUninit (ab 0 + 0x280#64) 48 ∗
     ptsToUninit (ab 0 + 0x380#64) 36 ∗
     ptsToU8 (ab 0 + 0x3bc#64) .full 3#8 ∗
     ptsToU64 (ab 0 + 0x3d8#64) .full (BitVec.ofNat 64 errCap) ∗
     ptsToU64 (ab 0 + 0x3e0#64) .full errBuf ∗
     ptsToU64 (ab 0 + 0x3e8#64) .full (BitVec.ofNat 64 errLen) ∗
     (if errCap = 0 then emp
      else SpeSliceOwn m.Block errBuf errLen ∗
        ptsToUninit (errBuf + BitVec.ofNat 64 (48 * errLen)) (48 * (errCap - errLen)) ∗
        m.Block errBuf (48 * errCap)) ∗
     m.Heap pa sa ∗
     (∀ₛ (tail40 : List (BitVec 8)),
       (⌜tail40.length = 40⌝ ∗
        ptsToUninit (a.futPtr + 0xe0#64) 368 ∗
        PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
        ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
        ptsToU64 (ab 0 + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
        ptsToUninit (ab 0 + 0x260#64) 20 ∗
        ptsToUninit (ab 0 + 0x280#64) 48 ∗
        ptsTo (ab 0 + 0x380#64) .full (tail40.drop 4) ∗
        ptsToU8 (ab 0 + 0x3bc#64) .full 3#8 ∗
        ptsToUninit (ab 0 + 0x3d8#64) 24 ∗
        m.Heap (pa - mallocPhysCost 17) (sa - mallocSlotsCost 17)) -∗ retPost [])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 527
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 (ab 0 + 0x220#64), .int .w64 v28, .int .w64 v29, .int .w64 v23] := by
  have hsret48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1
  have hlog_eq : MaxLogOffCtx pl = ptsToU64 ((ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased
      ProofLib.Core.V5.MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
      (fun o _ => onExit o)).symAddr (mdpEnvCtx pl ctx m pops sops) 19) .discarded 0#64 := by
    dsimp only [MaxLogOffCtx]; rw [← mdpSymAddr_19 pl]; rfl
  have hheld_of_ctx : ctx ⊢ HeldCtx ctx := Entails.rfl
  have hheld_log : HeldCtx ctx ⊢ HeldCtx ctx ∗ MaxLogOffCtx pl := by
    dsimp only [HeldCtx]
    exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right _ E.hproto.maxLogOff)
  have hheld_out : HeldCtx ctx ⊢ ctx := Entails.rfl
  have hl20_q : ctx ⊢ ptsToU128 ((ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased
      ProofLib.Core.V5.MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
      (fun o _ => onExit o)).symAddr (mdpEnvCtx pl ctx m pops sops) 93) .discarded
      (word128OfBytesLE lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes 0) := by
    change ctx ⊢ ptsToU128 (mdpSymAddr pl 93) .discarded _
    rw [mdpSymAddr_93]
    refine Entails.trans (hrm_ctx_lanon_20 E.hctx) ?_
    change ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_20AtomId) .discarded _ ⊢ _
    rw [lanon20_split_disc]
    exact sepConj_elim_left _ _
  have hc40 : ctx ⊢ ptsToU128 ((ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased
      ProofLib.Core.V5.MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
      (fun o _ => onExit o)).symAddr (mdpEnvCtx pl ctx m pops sops) 94) .discarded
      (word128OfBytesLE libsignal_cli_handshake_cst16_off40Atom.bytes 0) := by
    change ctx ⊢ ptsToU128 (mdpSymAddr pl 94) .discarded _
    rw [mdpSymAddr_94, ← cst16_40_u128]; exact hrm_ctx_hs_cst16_40 E.hctx
  ipm enter as [hctx, hrec, hsret, hst, h58, hu260, hu280, hu380, h3bc, h3d8, h3e0, h3e8, hbuf, hheap, hret]
  ipm have hheld consuming [hctx] by hheld_of_ctx
  -- Step b527 -> b528/b531 -> b540 -> b544 depending on curr
  have h544 :
      (ctx ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev curr ∗
       ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
       ptsToU64 (ab 0 + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
       ptsToUninit (ab 0 + 0x260#64) 20 ∗
       ptsToUninit (ab 0 + 0x280#64) 48 ∗
       ptsToUninit (ab 0 + 0x380#64) 36 ∗
       ptsToU8 (ab 0 + 0x3bc#64) .full 3#8 ∗
       ptsToU64 (ab 0 + 0x3d8#64) .full (BitVec.ofNat 64 errCap) ∗
       ptsToU64 (ab 0 + 0x3e0#64) .full errBuf ∗
       ptsToU64 (ab 0 + 0x3e8#64) .full (BitVec.ofNat 64 errLen) ∗
       (if errCap = 0 then emp
        else SpeSliceOwn m.Block errBuf errLen ∗
          ptsToUninit (errBuf + BitVec.ofNat 64 (48 * errLen)) (48 * (errCap - errLen)) ∗
          m.Block errBuf (48 * errCap)) ∗
       m.Heap pa sa ∗
       (∀ₛ (tail40 : List (BitVec 8)),
         (⌜tail40.length = 40⌝ ∗
          ptsToUninit (a.futPtr + 0xe0#64) 368 ∗
          PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
          ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
          ptsToU64 (ab 0 + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
          ptsToUninit (ab 0 + 0x260#64) 20 ∗
          ptsToUninit (ab 0 + 0x280#64) 48 ∗
          ptsTo (ab 0 + 0x380#64) .full (tail40.drop 4) ∗
          ptsToU8 (ab 0 + 0x3bc#64) .full 3#8 ∗
          ptsToUninit (ab 0 + 0x3d8#64) 24 ∗
          m.Heap (pa - mallocPhysCost 17) (sa - mallocSlotsCost 17)) -∗ retPost [])) ⊢
      mdpWpBlock pl ctx m pops sops ab retPost tailPost 544
        [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
         .int .w64 (ab 0 + 0x220#64), .int .w64 v28] := by
    ipm enter as [hctx, hrec, hsret, hst, h58, hu260, hu280, hu380, h3bc, h3d8, h3e0, h3e8, hbuf, hheap, hret]
    v5_ipm_do prog_enter
    mdp_exec 14, 15, 0, 0, E.noAllocShimOk, rustNoAllocShimSpec, [] by
      ipm frame
    ipm intro _hshim
    v5_ipm_do prog_steps
    mdp_exec 15, 14, 2, 1, E.allocOk 17 1 pa sa, mdpAllocSpec, [hheap] by
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, rfl, by decide, by decide, by decide, by decide, hpa17, hsa17⟩
      · ipm frame
    ipm intro pure buf17; ipm intro halloc
    ipm have ⟨pure hb17_p, hb17_u, hb17_blk, hheap'⟩ from hyp halloc
    rcases hb17_p with ⟨hb17_nz, _, hb17_bnd⟩
    v5_ipm_do prog_steps
    rw [beq_eq_false_iff_ne.mpr hb17_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Split buf17 (17B -> 16B + 1B) and ab 0 + 0x280 (48B -> 16B + 8B + 8B + 1B + 15B)
    ipm have [hb17_16, hb17_1] consuming [hb17_u] by
      Entails.of_eq (uninit_merge buf17 16 1 17).symm
    ipm have [hu280_16, hu290_32] consuming [hu280] by u_split_ab (ab 0) 0x280 16 32 0x290
    ipm have [hu290_8, hu298_24] consuming [hu290_32] by u_split_ab (ab 0) 0x290 8 24 0x298
    ipm have [hu298_8, hu2a0_16] consuming [hu298_24] by u_split_ab (ab 0) 0x298 8 16 0x2a0
    ipm have [hu2a0_1, hu2a1_15] consuming [hu2a0_16] by u_split_ab (ab 0) 0x2a0 1 15 0x2a1
    ipm have [hctx, hl20_p, hrec] consuming [hctx, hrec] by ctx_to_spatial hl20_q
    ipm have hl20_s consuming [hl20_p] by Entails.rfl
    ipm have [hctx, hc40_p, hrec] consuming [hctx, hrec] by ctx_to_spatial hc40
    ipm have hc40_s consuming [hc40_p] by Entails.rfl
    v5_ipm_do prog_steps_block
    -- Now at b546 (ElimUninit + ElimBupd)! Materialize ab 0 + 0x2a1 (15B)
    ipm goal apply by mdp_materialize_post (ab 0 + 0x2a1#64) 15
    ipm goal split left [hu2a1_15]; · ipm goal exact hu2a1_15
    ipm intro pure tail15; ipm intro pure ht15; ipm intro h2a1
    -- Split ab 0 + 0x280 (16B cst16_off40 = tag 0x8000000000000018 ++ 17#64)
    have hl8_18 : (leBytes64 0x8000000000000018#64).length = 8 := rfl
    have hl8_17 : (leBytes64 17#64).length = 8 := rfl
    have hl8_buf : (leBytes64 buf17).length = 8 := rfl
    have hc40_split : ptsToU128 (ab 0 + 0x280#64) .full
          (word128OfBytesLE libsignal_cli_handshake_cst16_off40Atom.bytes 0) =
        (ptsToU64 (ab 0 + 0x280#64) .full 0x8000000000000018#64 ∗ ptsToU64 (ab 0 + 0x288#64) .full 17#64) := by
      have hb : libsignal_cli_handshake_cst16_off40Atom.bytes =
          leBytes64 0x8000000000000018#64 ++ leBytes64 17#64 := by decide
      dsimp only [ptsToU128, ptsToU64]
      rw [leBytes128_word128_exact (by decide), hb,
          ptsTo_append (addr := ab 0 + 0x280#64) (by simp [hl8_18, hl8_17]),
          hl8_18, show (ab 0 + 0x280#64) + BitVec.ofNat 64 8 = ab 0 + 0x288#64 by bv_omega]
    let tail40 := leBytes64 17#64 ++ leBytes64 buf17 ++ leBytes64 17#64 ++ ([3#8] ++ tail15)
    have ht40 : tail40.length = 40 := by simp [tail40, hl8_17, hl8_buf, ht15]
    have hpack40 : (ptsToU64 (ab 0 + 0x288#64) .full 17#64 ∗
        ptsToU64 (ab 0 + 0x290#64) .full buf17 ∗
        ptsToU64 (ab 0 + 0x298#64) .full 17#64 ∗
        ptsToU8 (ab 0 + 0x2a0#64) .full 3#8 ∗
        ptsTo (ab 0 + 0x2a1#64) .full tail15) =
        ptsTo (ab 0 + 0x288#64) .full tail40 := by
      dsimp only [tail40, ptsToU64, ptsToU8]; simp only [List.append_assoc]
      rw [ptsTo_append (addr := ab 0 + 0x288#64) (by simp [hl8_17, hl8_buf, ht15]),
          hl8_17, show (ab 0 + 0x288#64) + BitVec.ofNat 64 8 = ab 0 + 0x290#64 by bv_omega,
          ptsTo_append (addr := ab 0 + 0x290#64) (by simp [hl8_17, hl8_buf, ht15]),
          hl8_buf, show (ab 0 + 0x290#64) + BitVec.ofNat 64 8 = ab 0 + 0x298#64 by bv_omega,
          ptsTo_append (addr := ab 0 + 0x298#64) (by simp [hl8_17, ht15]),
          hl8_17, show (ab 0 + 0x298#64) + BitVec.ofNat 64 8 = ab 0 + 0x2a0#64 by bv_omega,
          ptsTo_append (addr := ab 0 + 0x2a0#64) (by simp [ht15]),
          show ([3#8] : List (BitVec 8)).length = 1 from rfl,
          show (ab 0 + 0x2a0#64) + BitVec.ofNat 64 1 = ab 0 + 0x2a1#64 by bv_omega]
    -- Reassemble buf17 bytes + tag/tail40 + pack_dec_failed_spe_wand + reclaim ab 0 + 0x280 (8B)
    dsimp only [Val.encodeLE, Val.asInt, Val.as128] at *
    ipm have hbuf17_bytes consuming [H111, H11111] by
      Entails.of_eq (lanon20_bytes_q0_b16 buf17 hb17_bnd)
    ipm have hwand consuming [hbuf17_bytes, hb17_blk] by
      pack_dec_failed_spe_wand m.Block a.pollSretPtr buf17 tail15 hsret48 hb17_nz hb17_bnd ht15
    ipm have [h280_tag, h288_17] consuming [H11] by
      Entails.of_eq hc40_split
    ipm update hu280_8 consuming [h280_tag] by u_reclaim8 _ _
    ipm have htail40 consuming [h288_17, H1, H1111, H, h2a1] by
      Entails.of_eq hpack40
    -- Step b546 -> b560 -> b562 -> b564 -> b565
    ipm goal apply by mdp_drop_spe_vec_b546 E ab retPost tailPost a (pa := pa - mallocPhysCost 17)
      (sa := sa - mallocSlotsCost 17) (errCap := errCap) (errLen := errLen) (errBuf := errBuf)
      (w0 := 0x8000000000000018#64) (v28 := v28) hlen_le hcap48 hbuf_bnd
    ipm goal split left [h3e0]; · ipm goal exact h3e0
    ipm goal split left [h3e8]; · ipm goal exact h3e8
    ipm goal split left [hbuf]; · ipm goal exact hbuf
    ipm goal split left [hheap']; · ipm goal exact hheap'
    ipm intro h560_in
    ipm have [hu3e0_16, hbuf_u, hheap''] from hyp h560_in
    ipm goal apply by mdp_rawvec_dealloc_and_err_b560 E ab retPost tailPost a
      (pa := pa - mallocPhysCost 17) (sa := sa - mallocSlotsCost 17) (errCap := errCap)
      (errBuf := errBuf) (w0 := 0x8000000000000018#64) (v28 := v28) (tail40 := tail40)
      (prev := prev) (curr := curr) hcap48 hbuf_nz (by decide) ht40
    ipm goal split left [hrec]; · ipm goal exact hrec
    ipm goal split left [hsret]; · ipm goal exact hsret
    ipm goal split left [hst]; · ipm goal exact hst
    ipm goal split left [hu260]; · ipm goal exact hu260
    ipm goal split left [htail40]; · ipm goal exact htail40
    ipm goal split left [hu380]; · ipm goal exact hu380
    ipm goal split left [h3d8]; · ipm goal exact h3d8
    ipm goal split left [hbuf_u]; · ipm goal exact hbuf_u
    ipm goal split left [hheap'']; · ipm goal exact hheap''
    ipm goal split left [hwand]; · ipm goal exact hwand
    ipm intro hfin
    ipm have [hurec, hpoll, hst1, hu260', hu288_40, h380', hu3d8_8, hheap'''] from hyp hfin
    ipm have hu280_48 consuming [hu280_8, hu288_40] by
      Entails.of_eq (uninit_merge_off (ab 0) 0x280 8 40 0x288 48)
    ipm have hu3d8_24 consuming [hu3d8_8, hu3e0_16] by
      Entails.of_eq (uninit_merge_off (ab 0) 0x3d8 8 16 0x3e0 24)
    ipm have hret1 consuming [hret] by AtomSep.sepForall_elim _ tail40
    ipm goal apply hyp hret1
    ipm goal split left []; · ipm goal pure; exact ht40
    ipm frame
  -- Now step b527 -> b528/b531 -> b540 -> b544
  cases curr with
  | none =>
    ipm have hunp consuming [hrec] by
      (show SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev none ⊢
          ∃ₛ t336 : List (BitVec 8),
            ⌜(a.futPtr + 0xe0#64).toNat + 368 ≤ 2 ^ 64 ∧ (a.futPtr + 0xf8#64).toNat + 344 ≤ 2 ^ 64 ∧ t336.length = 336⌝ ∗
            RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full prev ∗
            ptsToU64 (a.futPtr + 0xf8#64) .full vecNoneNicheWord ∗
            ptsTo ((a.futPtr + 0xf8#64) + 8#64) .full t336 by
        dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
        rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]
        refine pure_sepConj_elim_left fun h1 => ?_
        refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ (∃ₛ t336, _) ∗ _) ?_
        rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun t336 => ?_
        refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
            ⌜(a.futPtr + 0xf8#64).toNat + 344 ≤ 2 ^ 64 ∧ t336.length = 336⌝ ∗ _)
          (pure_sepConj_elim_left fun ⟨h2, h3⟩ => ?_)
        refine Entails.trans ?_ (sepExists_intro _ t336)
        rw [pure_eq_emp ⟨h1, h2, h3⟩, emp_sepConj]; sep_perm)
    ipm have ⟨pure t336, pure hnp, hprev, hcap, ht336⟩ from hyp hunp
    rcases hnp with ⟨h1, h2, h3⟩
    ipm have [hheld, hlog_r1] consuming [hheld] by hheld_log
    ipm have hlog_s1 consuming [hlog_r1] by Entails.of_eq hlog_eq
    v5_ipm_do prog_steps_block
    simp only [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide, ↓reduceIte]
    v5_ipm_do prog_steps_block
    ipm have [hheld, hlog_r2] consuming [hheld] by hheld_log
    ipm have hlog_s2 consuming [hlog_r2] by Entails.of_eq hlog_eq
    v5_ipm_do prog_steps_block
    ipm have hctx consuming [hheld] by hheld_out
    ipm have hrec_back consuming [hprev, hcap, ht336] by
      (show (RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full prev ∗
          ptsToU64 (a.futPtr + 0xf8#64) .full vecNoneNicheWord ∗
          ptsTo ((a.futPtr + 0xf8#64) + 8#64) .full t336) ⊢
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev none by
        dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
        rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega,
            pure_eq_emp h1, emp_sepConj]
        refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ t336))
        exact pure_sepConj_intro_left ⟨h2, h3⟩ Entails.rfl)
    ipm goal apply by h544
    ipm frame
  | some sd =>
    ipm have hunp consuming [hrec] by
      (show SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ⊢
          ∃ₛ (ssCap : Nat) (ssRest : SepProp),
            ⌜(a.futPtr + 0xe0#64).toNat + 368 ≤ 2 ^ 64 ∧ ssCap < 2 ^ 63⌝ ∗
            RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full prev ∗
            ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest ∗
            ((ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest) -∗
              SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd) by
        dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
        rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]
        refine pure_sepConj_elim_left fun h1 => ?_
        refine Entails.trans (sepConj_mono_right _ (sessionStructure_peek_cap (block := m.Block) (a.futPtr + 0xf8#64) sd)) ?_
        rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun ssCap => ?_
        rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun ssRest => ?_
        refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜ssCap < 2 ^ 63⌝ ∗ _)
          (pure_sepConj_elim_left fun hss63 => ?_)
        refine Entails.trans ?_ (sepExists_intro _ ssCap)
        refine Entails.trans ?_ (sepExists_intro _ ssRest)
        rw [pure_eq_emp ⟨h1, hss63⟩, emp_sepConj]; sep_perm)
    ipm have ⟨pure ssCap, pure ssRest, pure hsp, hprev, hcap, hssRest, hssW⟩ from hyp hunp
    rcases hsp with ⟨h1, hss63⟩
    ipm have [hheld, hlog_r1] consuming [hheld] by hheld_log
    ipm have hlog_s1 consuming [hlog_r1] by Entails.of_eq hlog_eq
    v5_ipm_do prog_steps_block
    rw [ofNat64_add_one_ne_zero hss63]; simp only [Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do prog_steps_block
    ipm have [hheld, hlog_r2] consuming [hheld] by hheld_log
    ipm have hlog_s2 consuming [hlog_r2] by Entails.of_eq hlog_eq
    v5_ipm_do prog_steps_block
    ipm have hctx consuming [hheld] by hheld_out
    ipm have hssPair consuming [hcap, hssRest] by Entails.rfl
    ipm have hss_back consuming [hssPair, hssW] by sepImp_mp_swap _ _
    ipm have hrec_back consuming [hprev, hss_back] by
      (show (RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full prev ∗
          SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full sd) ⊢
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) by
        dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
        rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]
        exact pure_sepConj_intro_left h1 Entails.rfl)
    ipm goal apply by h544
    ipm frame

/-- Bridges `b505` (`+0x2cd4`, `[ab 0 + 0x3f0#64] = vecNoneNicheWord`) to `mdp_all_sessions_failed_b527`. -/
theorem mdp_ver_mismatch_b505 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) {pa sa errCap errLen : Nat} {errBuf v29 v22 : BitVec 64}
    {prev : List (List (BitVec 8))} {curr : Option ProtoSessionData}
    (ha : MdpArgsValid a)
    (hpa17 : mallocPhysCost 17 ≤ pa) (hsa17 : mallocSlotsCost 17 ≤ sa)
    (hlen_le : errLen ≤ errCap) (hcap48 : 48 * errCap < 2 ^ 63)
    (hbuf_nz : errCap ≠ 0 → errBuf ≠ 0#64)
    (hbuf_bnd : errCap ≠ 0 → errBuf.toNat + 48 * errCap ≤ 2 ^ 64) :
    (ctx ∗
     SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev curr ∗
     ptsToUninit a.pollSretPtr 48 ∗
     ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
     ptsToU64 (ab 0 + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
     ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
     ptsToUninit (ab 0 + 0x260#64) 20 ∗
     ptsToUninit (ab 0 + 0x280#64) 48 ∗
     ptsToUninit (ab 0 + 0x380#64) 36 ∗
     ptsToU8 (ab 0 + 0x3bc#64) .full 3#8 ∗
     ptsToU64 (ab 0 + 0x3d8#64) .full (BitVec.ofNat 64 errCap) ∗
     ptsToU64 (ab 0 + 0x3e0#64) .full errBuf ∗
     ptsToU64 (ab 0 + 0x3e8#64) .full (BitVec.ofNat 64 errLen) ∗
     ptsToU64 (ab 0 + 0x3f0#64) .full vecNoneNicheWord ∗
     (if errCap = 0 then emp
      else SpeSliceOwn m.Block errBuf errLen ∗
        ptsToUninit (errBuf + BitVec.ofNat 64 (48 * errLen)) (48 * (errCap - errLen)) ∗
        m.Block errBuf (48 * errCap)) ∗
     m.Heap pa sa ∗
     (∀ₛ (tail40 : List (BitVec 8)),
       (⌜tail40.length = 40⌝ ∗
        ptsToUninit (a.futPtr + 0xe0#64) 368 ∗
        PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
        ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
        ptsToU64 (ab 0 + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
        ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
        ptsToUninit (ab 0 + 0x260#64) 20 ∗
        ptsToUninit (ab 0 + 0x280#64) 48 ∗
        ptsTo (ab 0 + 0x380#64) .full (tail40.drop 4) ∗
        ptsToU8 (ab 0 + 0x3bc#64) .full 3#8 ∗
        ptsToUninit (ab 0 + 0x3d8#64) 32 ∗
        m.Heap (pa - mallocPhysCost 17) (sa - mallocSlotsCost 17)) -∗ retPost [])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 505
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 v29, .int .w64 v22] := by
  ipm enter as [hctx, hrec, hsret, hst, h58, hc0, hu260, hu280, hu380, h3bc, h3d8, h3e0, h3e8, h3f0, hbuf, hheap, hret]
  v5_ipm_do prog_steps_block
  simp only [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide, ↓reduceIte]
  ipm update hu3f0 consuming [h3f0] by u_reclaim8 _ _
  ipm goal apply by mdp_all_sessions_failed_b527 E ab retPost tailPost a
    (pa := pa) (sa := sa) (errCap := errCap) (errLen := errLen) (errBuf := errBuf)
    (v28 := a.cxPtr) (v29 := v29) (v23 := ab 0 + 0xaa0#64) (prev := prev) (curr := curr)
    ha hpa17 hsa17 hlen_le hcap48 hbuf_nz hbuf_bnd
  ipm goal split left [hctx]; · ipm goal exact hctx
  ipm goal split left [hrec]; · ipm goal exact hrec
  ipm goal split left [hsret]; · ipm goal exact hsret
  ipm goal split left [hst]; · ipm goal exact hst
  ipm goal split left [h58]; · ipm goal exact h58
  ipm goal split left [hu260]; · ipm goal exact hu260
  ipm goal split left [hu280]; · ipm goal exact hu280
  ipm goal split left [hu380]; · ipm goal exact hu380
  ipm goal split left [h3bc]; · ipm goal exact h3bc
  ipm goal split left [h3d8]; · ipm goal exact h3d8
  ipm goal split left [h3e0]; · ipm goal exact h3e0
  ipm goal split left [h3e8]; · ipm goal exact h3e8
  ipm goal split left [hbuf]; · ipm goal exact hbuf
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm intro pure tail40; ipm intro hfin
  ipm have [pure ht40, hurec, hpoll, hst1, h58', hu260', hu280', h380', h3bc', hu3d8_24, hheap'] from hyp hfin
  ipm have hu3d8_32 consuming [hu3d8_24, hu3f0] by
    Entails.of_eq (uninit_merge_off (ab 0) 0x3d8 24 8 0x3f0 32)
  ipm have hret1 consuming [hret] by AtomSep.sepForall_elim _ tail40
  ipm goal apply hyp hret1
  ipm goal split left []; · ipm goal pure; exact ht40
  ipm frame

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
