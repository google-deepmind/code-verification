/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSend1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendChainPure -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.SpqrSendDefs
import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendDropBase
import LibsignalBinary.Proofs.Cli.SpqrSendChainLayout
import LibsignalBinary.Proofs.Cli.SpqrSendChainCleanup
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.SpqrSendChain1
import LibsignalBinary.Proofs.Cli.SpqrSendChain2
import LibsignalBinary.Proofs.Cli.SpqrSendChain3
import LibsignalBinary.Proofs.Cli.SpqrSendPanic
import LibsignalBinary.Proofs.Cli.SpqrSend1c

/-!
# `spqr::send::<Coins>` Chain-Step Panic Closure (`Cli.SpqrSend1c2`)

Completes `send_chain_0c00_panic` (`0x0df4` / `0x0d60` / `0x0d84` -> `⌜False⌝`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSend1c2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs ptsTo ptsToU32 ptsToU64 ptsToUninit
  regsOwn StackBelow Reaches ptsTo_append ptsToUninit_add sepConj_assoc
  sepExists_intro sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_intro_left)
open Carbon.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.RustStd (divergeSpec_frameX16 divergeSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem Version EpochSecret Chain
  VersionNegotiationPB PqRatchetState V1Send SpqrApiPanic spqrPolyApi spqrAuthApi spqrDeps
  spqrHkdfWith pqRatchetStateToPb chainFromVersionNegotiation sendAfterStates)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsAtom CliSpqrSendPlacement
  CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn EpochSecretOwn OptChainParamsPBOwn
  ChainOwn OptChainPBOwn VersionNegotiationPBOwn OptVersionNegotiationPBOwn ChainResultOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (chainFromVnCallSpec_frameX16
  chainFromVnCallSpec_frameX30 chainAddEpochCallSpec_frameX16 chainAddEpochCallSpec_frameX30)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets CliSpqrSendExtDeps)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (reaches_forget_ptsTo reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.SpqrSendChainPure (Chain0Reached chainFromVn_links_len
  ofNat64_ne_niche slt_zero_i32_iff)
open LibsignalBinary.Proofs.Cli.SpqrSendChainLayout (ctx_spqr_send_code leBytes128_word128_exact
  OptEsMovedRest optEsMoved_to_epochSecretOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendChainCleanup (reaches_pull reaches_to_ctx_regs
  reaches_entails_at)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl shiftAtomPl_atomAddr_self
  shiftAtomPl_no_veneers liftSymOk reaches_with_subAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendChain1 (chainSub0c80Atom chainSub0c80Atom_ok
  regsOwn_set_sp_x25_x26 reaches_to_subCtx reaches_sub_pull reaches_sub_entails reaches_exit_sub
  add_one_eq_zero_iff_niche split_80_chain_src reshuffle_56_at leBytes128_readSlice_drop_eq
  leBytes128_readSlice_exact leBytes64_readSlice_exact)
open LibsignalBinary.Proofs.Cli.SpqrSendChain2 (reaches_peek_optVn_word0
  chainOwn_unpack_word0_and_80)
open LibsignalBinary.Proofs.Cli.SpqrSendChain3 (regsOwn_set_sp regsOwn_set_sp_pstate)
open LibsignalBinary.Proofs.Cli.SpqrSend1a (
  chainSendKeyPanicSpec_frameX16 chainSendKeyPanicSpec_frameX30
  CliSpqrSendPanicExtDeps reaches_false_drop reaches_false_elim WeakChainAt0c00)
open LibsignalBinary.Proofs.Cli.SpqrSend1c (weak_reloc_0c00_to_0c80 weak_0d1c_to_0d60
  weak_0c84_to_0d60)

attribute [local simp]
  chainFromVnCallSpec_frameX16 chainFromVnCallSpec_frameX30
  chainAddEpochCallSpec_frameX16 chainAddEpochCallSpec_frameX30
  chainSendKeyPanicSpec_frameX16 chainSendKeyPanicSpec_frameX30
attribute [local irreducible] CliSpqrSendLoadedCtx spqrHkdfWith sendAfterStates pqRatchetStateToPb
set_option maxRecDepth 100000

set_option maxHeartbeats 350000 in
private theorem weak_0df4_vn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets}
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (hpl : CliSpqrSendPlacement pl)
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    {calleeStack pa sa : Nat} {abortPre : SepProp}
    {rb0 rb1 : MachineRegs} {stPb : PqRatchetState} {vn : VersionNegotiationPB}
    {ch0 : Chain} {esBs16 : List (BitVec 8)} {epoch : BitVec 64} {optKey : Option EpochSecret}
    (hsp_eq : rb1.sp = rb0.sp - 0x1f80#64) (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsn_vn : B.chainFromVnStack ≤ calleeStack)
    (hpa_vn : B.chainFromVnPhys ≤ pa) (hsa_vn : B.chainFromVnSlots ≤ sa)
    (hx22 : rb1.x22 = epoch) (hx25 : rb1.x25 = (rb0.sp - 0x1f80#64) + 0x550#64) (hx26 : rb1.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx28 : rb1.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64) (hx29 : rb1.x29 = rb0.sp - 0x60#64)
    (hvn : stPb.versionNegotiation = some vn)
    (hslt : Version.v0.toI32.slt vn.minVersion = true)
    (hcv : chainFromVersionNegotiation (spqrHkdfWith F) vn = .ok ch0)
    (hk : ∀ (rbOut : MachineRegs) (pa1 sa1 : Nat) (R_frame : SepProp),
      let sp := rb0.sp - 0x1f80#64
      pa - B.chainFromVnPhys ≤ pa1 → sa - B.chainFromVnSlots ≤ sa1 →
      rbOut.sp = sp → rbOut.x21 = rb1.x21 → rbOut.x22 = epoch → rbOut.x26 = sp + 0x1260#64 →
      rbOut.x27 = rb1.x27 → rbOut.x28 = sp + 0x1060#64 → rbOut.x29 = rb0.sp - 0x60#64 →
      rbOut.pstate = Carbon.addPState rbOut.x21 1#64 → (rbOut.x21 = vecNoneNicheWord ∨ rbOut.x20 = 0#64) →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0d60#64)
        (ctx ∗ regsOwn rbOut ∗ StackBelow sp calleeStack ∗
         ptsToUninit (sp + 0xb0#64) (0x590 - 0xb0) ∗ ChainOwn m.Block (sp + 0x590#64) .full ch0 ∗
         ptsToUninit (sp + 0x5e8#64) (0x1bc0 - 0x5e8) ∗ ptsTo (sp + 0x1bc0#64) .full esBs16 ∗
         OptEsMovedRest m.Block rbOut.x21 rbOut.x27 esBs16 optKey ∗
         ptsToUninit (sp + 0x1bd0#64) (0x1f20 - 0x1bd0) ∗ m.Heap pa1 sa1 ∗ abortPre ∗ R_frame) (fun _ => ⌜False⌝)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0df4#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x30 ∗
       OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
       OptChainPBOwn m.Block (sp + 0x60#64) .full stPb.chain ∗ ptsToUninit (sp + 0xb0#64) (0x1bc0 - 0xb0) ∗
       ptsTo (sp + 0x1bc0#64) .full esBs16 ∗ OptEsMovedRest m.Block rb1.x21 rb1.x27 esBs16 optKey ∗
       ptsToUninit (sp + 0x1bd0#64) (0x1f20 - 0x1bd0) ∗ m.Heap pa sa ∗ abortPre) (fun _ => ⌜False⌝) := by
  intro sp; have hcode := ctx_spqr_send_code hctx
  have hven198 := shiftAtomPl_no_veneers (parentId := spqrSendCoinsAtom.id)
    (subId := chainSub0c80Atom.id) (startOff := 0x0c80) hpl.no_veneers chainSub0c80Atom.id 0x198
  let plSub := shiftAtomPl pl spqrSendCoinsAtom.id chainSub0c80Atom.id 0x0c80
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  rw [regsOwn_set_sp rb1 sp hsp_eq]
  refine reaches_peek_optVn_word0 m.Block (sp + 0x30#64) stPb.versionNegotiation
    (by sep_frame; exact Entails.rfl) fun wVn restVn hwVn_iff hrepackVn => ?_
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  refine reaches_with_subAtom chainSub0c80Atom 0x0c80 0x174 hcode chainSub0c80Atom_ok rfl fun _ => ?_
  sym_steps to 0x17c; sym_branch hbvn
  · exfalso
    have hnone := hwVn_iff.mp ((add_one_eq_zero_iff_niche wVn).mp (by simpa using hbvn))
    rw [hvn] at hnone; nomatch hnone
  · refine reaches_sub_entails (CodeAtomLoaded chainSub0c80Atom plSub) ctx
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) hrepackVn ?_
    rw [hvn]; dsimp only [OptVersionNegotiationPBOwn]; unfold VersionNegotiationPBOwn
    refine reaches_sub_pull (CodeAtomLoaded chainSub0c80Atom plSub) ctx (∃ₛ vnPad, _)
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun vnPad => ?_
    rw [sepConj_assoc]; refine Reaches.pure_left fun hvn_bd => ?_
    rw [show (sp + 0x30#64) + 0x28#64 = sp + 0x58#64 by bv_omega]
    refine reaches_to_subCtx (CodeAtomLoaded chainSub0c80Atom plSub) ctx
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x188
    have hrepack_some : (SpqrByteVecOwn m.Block (sp + 0x30#64) .full vn.authKey ∗ OptChainParamsPBOwn ((sp + 0x30#64) + 0x18#64) .full vn.chainParams ∗
        ptsToU32 ((sp + 0x30#64) + 0x24#64) .full vn.direction ∗ ptsToU32 (sp + 0x58#64) .full vn.minVersion ∗ ptsTo ((sp + 0x30#64) + 0x2c#64) .full vnPad) ⊢
        VersionNegotiationPBOwn m.Block (sp + 0x30#64) .full vn := by
      unfold VersionNegotiationPBOwn; rw [show (sp + 0x30#64) + 0x28#64 = sp + 0x58#64 by bv_omega]
      refine Entails.trans ?_ (sepExists_intro _ vnPad); exact pure_sepConj_intro_left hvn_bd Entails.rfl
    sym_branch hble
    · exfalso
      have hslt_f : Version.v0.toI32.slt vn.minVersion = false := by
        rw [slt_zero_i32_iff]; have hsle : vn.minVersion.sle 0#32 = true := by simpa using hble
        simp [hsle]
      exact Bool.false_ne_true (hslt_f.symm.trans hslt)
    · refine reaches_sub_entails (CodeAtomLoaded chainSub0c80Atom plSub) ctx
        (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) hrepack_some ?_
      have h30_al : (sp + 0x30#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
      have h30_bnd : (sp + 0x30#64).toNat + 0x28 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
      have h1260_al : (sp + 0x1260#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
      have h1260_bnd : (sp + 0x1260#64).toNat + 0x58 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
      have hsplit_b0 : ptsToUninit (sp + 0xb0#64) (0x1bc0 - 0xb0) =
          (ptsToUninit (sp + 0xb0#64) (0x590 - 0xb0) ∗ ptsToUninit (sp + 0x590#64) 16 ∗ ptsToUninit (sp + 0x5a0#64) 8 ∗
           ptsToUninit (sp + 0x5a8#64) (0x1260 - 0x5a8) ∗ ptsToUninit (sp + 0x1260#64) 0x58 ∗ ptsToUninit (sp + 0x12b8#64) (0x1bc0 - 0x12b8)) := by
        rw [show (0x1bc0 - 0xb0 : Nat) = (0x590 - 0xb0) + (16 + (8 + ((0x1260 - 0x5a8) + (0x58 + (0x1bc0 - 0x12b8))))) from rfl]
        (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
      rw [hsplit_b0]
      refine reaches_to_subCtx (CodeAtomLoaded chainSub0c80Atom plSub) ctx
        (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x198
      sym_call (liftSymOk chainSub0c80Atom 0x0c80 (deps.chain_from_vn_ok (sp + 0x30#64) (sp + 0x1260#64) .full vn pa sa))
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun pa1 => ?_; refine Reaches.exists_left fun sa1 => ?_
      refine reaches_sub_pull (CodeAtomLoaded chainSub0c80Atom plSub) ctx ⌜pa - B.chainFromVnPhys ≤ pa1 ∧ sa - B.chainFromVnSlots ≤ sa1⌝
        (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
      refine Reaches.pure_left fun ⟨hpa1, hsa1⟩ => ?_
      sym_bind_regs rVn
      rw [hcv]; dsimp only [ChainResultOwn]
      rw [regsOwn_set_sp_x25_x26 rVn sp (sp + 0x550#64) (sp + 0x1260#64) (by dsimp [rVn]) (by dsimp [rVn]; exact hx25) (by dsimp [rVn]; exact hx26)]
      refine reaches_sub_entails (CodeAtomLoaded chainSub0c80Atom plSub) ctx
        (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
        (chainOwn_unpack_word0_and_80 m.Block (sp + 0x1260#64) ch0 h1260_bnd) ?_
      refine reaches_sub_pull (CodeAtomLoaded chainSub0c80Atom plSub) ctx (∃ₛ w0 bs80 H, _)
        (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun w0 => ?_
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bs80 => ?_
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun Hch => ?_
      rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hw0_ne, hbs80, hpackCh⟩ => ?_
      rw [show (sp + 0x1260#64) + 8#64 = sp + 0x1268#64 by bv_omega, split_80_chain_src (sp + 0x1268#64) hbs80]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hsplit_e38 : ptsToUninit (sp + 0x5a8#64) (0x1260 - 0x5a8) =
          (ptsToUninit (sp + 0x5a8#64) (0xcf0 - 0x5a8) ∗ ptsToUninit (sp + 0xcf0#64) 16 ∗ ptsToUninit (sp + 0xd00#64) 8 ∗
           ptsToUninit (sp + 0xd08#64) 16 ∗ ptsToUninit (sp + 0xd18#64) 16 ∗ ptsToUninit (sp + 0xd28#64) 16 ∗ ptsToUninit (sp + 0xd38#64) 8 ∗
           ptsToUninit (sp + 0xd40#64) (0xe20 - 0xd40) ∗ ptsToUninit (sp + 0xe20#64) 16 ∗ ptsToUninit (sp + 0xe30#64) (0x1260 - 0xe30)) := by
        rw [show (0x1260 - 0x5a8 : Nat) = (0xcf0 - 0x5a8) + (16 + (8 + (16 + (16 + (16 + (8 + ((0xe20 - 0xd40) + (16 + (0x1260 - 0xe30))))))))) from rfl]
        (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
      refine reaches_sub_entails (CodeAtomLoaded chainSub0c80Atom plSub) ctx
        (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) (Entails.of_eq hsplit_e38) ?_
      refine reaches_to_subCtx (CodeAtomLoaded chainSub0c80Atom plSub) ctx
        (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x1b4; sym_branch hbeq
      · exfalso; exact hw0_ne ((add_one_eq_zero_iff_niche w0).mp (by simpa using hbeq))
      · sym_steps to 0x1e4
        have h56_eq :
            (ptsTo (sp + 0xd08#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice ((bs80.drop 24).take 16) 0 16) 0)) ∗
             ptsTo (sp + 0xd18#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice ((bs80.drop 40).take 16) 0 16) 0)) ∗
             ptsTo (sp + 0xd28#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice ((bs80.drop 56).take 16) 0 16) 0)) ∗
             ptsTo (sp + 0xd38#64) .full (leBytes64 (word64OfBytesLE (Carbon.Pure.readSlice (bs80.drop 72) 0 8) 0))) =
            (ptsTo (sp + 0xd08#64) .full ((bs80.drop 24).take 8) ∗ ptsTo (sp + 0xd10#64) .full ((bs80.drop 32).take 16) ∗
             ptsTo (sp + 0xd20#64) .full ((bs80.drop 48).take 16) ∗ ptsTo (sp + 0xd30#64) .full (bs80.drop 64)) := by
          rw [leBytes128_readSlice_exact (by simp [hbs80]), leBytes128_readSlice_exact (by simp [hbs80]),
              leBytes128_readSlice_exact (by simp [hbs80]), leBytes64_readSlice_exact (by simp [hbs80])]
          simpa only [BitVec.add_assoc, BitVec.reduceAdd] using reshuffle_56_at (sp + 0xd08#64) hbs80
        refine reaches_sub_entails (CodeAtomLoaded chainSub0c80Atom plSub) ctx
          (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) (Entails.of_eq h56_eq) ?_
        refine reaches_to_subCtx (CodeAtomLoaded chainSub0c80Atom plSub) ctx
          (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
        sym_steps to 0x1fc
        have hd00_merge :
            (ptsTo (sp + 0xd00#64) .full (leBytes64 (word64OfBytesLE (Carbon.Pure.readSlice ((bs80.drop 16).take 8) 0 8) 0)) ∗
             ptsTo (sp + 0xd08#64) .full ((bs80.drop 24).take 8)) = ptsTo (sp + 0xd00#64) .full ((bs80.drop 16).take 16) := by
          rw [leBytes64_readSlice_exact (by simp [hbs80])]
          have hc : (bs80.drop 16).take 16 = (bs80.drop 16).take 8 ++ (bs80.drop 24).take 8 := by
            (conv_lhs => rw [← List.take_append_drop 8 ((bs80.drop 16).take 16)])
            rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop]
          rw [hc]
          have ha := (ptsTo_append (addr := sp + 0xd00#64) (dq := .full) (bs1 := (bs80.drop 16).take 8) (bs2 := (bs80.drop 24).take 8) (by simp [hbs80])).symm
          rwa [show ((bs80.drop 16).take 8).length = 8 by simp [hbs80], show (sp + 0xd00#64) + 8#64 = sp + 0xd08#64 by bv_omega] at ha
        refine reaches_sub_entails (CodeAtomLoaded chainSub0c80Atom plSub) ctx
          (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) (Entails.of_eq hd00_merge) ?_
        refine reaches_to_subCtx (CodeAtomLoaded chainSub0c80Atom plSub) ctx
          (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
        sym_steps to 0x9c
        refine reaches_exit_sub chainSub0c80Atom 0x0c80 ctx 0x0d1c#64
          (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
          (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
        sym_bind_regs rJ
        refine reaches_forget_ptsTo (sp + 0x590#64) 16 (by sep_frame; exact Entails.rfl) (by simp)
          (reaches_forget_ptsTo (sp + 0x5a0#64) 8 (by sep_frame; exact Entails.rfl) (by simp)
          (reaches_forget_ptsTo (sp + 0xcf0#64) 16 (by sep_frame; exact Entails.rfl) (by simp)
          (reaches_forget_ptsTo (sp + 0xd00#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
          (reaches_forget_ptsTo (sp + 0xd10#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
          (reaches_forget_ptsTo (sp + 0xd20#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
          (reaches_forget_ptsTo (sp + 0xd30#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80]) ?_))))))
        refine reaches_forget_u64 (sp + 0x1260#64) w0 (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo (sp + 0x1268#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
          (reaches_forget_ptsTo (sp + 0x1278#64) 8 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
          (reaches_forget_ptsTo (sp + 0x1280#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
          (reaches_forget_ptsTo (sp + 0x1290#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
          (reaches_forget_ptsTo (sp + 0x12a0#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
          (reaches_forget_ptsTo (sp + 0x12b0#64) 8 (by sep_frame; exact Entails.rfl) (by simp [hbs80]) ?_))))))
        have hm_lo : ptsToUninit (sp + 0xb0#64) (0xe20 - 0xb0) =
            (ptsToUninit (sp + 0xb0#64) (0x590 - 0xb0) ∗ ptsToUninit (sp + 0x590#64) 16 ∗ ptsToUninit (sp + 0x5a0#64) 8 ∗
             ptsToUninit (sp + 0x5a8#64) (0xcf0 - 0x5a8) ∗ ptsToUninit (sp + 0xcf0#64) 16 ∗ ptsToUninit (sp + 0xd00#64) 16 ∗
             ptsToUninit (sp + 0xd10#64) 16 ∗ ptsToUninit (sp + 0xd20#64) 16 ∗ ptsToUninit (sp + 0xd30#64) 16 ∗
             ptsToUninit (sp + 0xd40#64) (0xe20 - 0xd40)) := by
          rw [show (0xe20 - 0xb0 : Nat) = (0x590 - 0xb0) + (16 + (8 + ((0xcf0 - 0x5a8) + (16 + (16 + (16 + (16 + (16 + (0xe20 - 0xd40))))))))) from rfl]
          (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
        have hm_hi : ptsToUninit (sp + 0xe30#64) (0x1bc0 - 0xe30) =
            (ptsToUninit (sp + 0xe30#64) (0x1260 - 0xe30) ∗ ptsToUninit (sp + 0x1260#64) 8 ∗ ptsToUninit (sp + 0x1268#64) 16 ∗
             ptsToUninit (sp + 0x1278#64) 8 ∗ ptsToUninit (sp + 0x1280#64) 16 ∗ ptsToUninit (sp + 0x1290#64) 16 ∗
             ptsToUninit (sp + 0x12a0#64) 16 ∗ ptsToUninit (sp + 0x12b0#64) 8 ∗ ptsToUninit (sp + 0x12b8#64) (0x1bc0 - 0x12b8)) := by
          rw [show (0x1bc0 - 0xe30 : Nat) = (0x1260 - 0xe30) + (8 + (16 + (8 + (16 + (16 + (16 + (8 + (0x1bc0 - 0x12b8)))))))) from rfl]
          (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
        have he20_eq : leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice (bs80.drop 64) 0 16) 0) =
            leBytes128 (word128OfBytesLE bs80 64) := by
          rw [leBytes128_readSlice_exact (by simp [hbs80]), Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.take_of_length_le (by simp [hbs80])]
        have hq0J : leBytes128 rJ.simd.v0 = leBytes128 (word128OfBytesLE bs80 0) := by dsimp [rJ]; simpa using leBytes128_readSlice_drop_eq 0 (by omega)
        have hq1J : leBytes128 rJ.simd.v1 = leBytes128 (word128OfBytesLE bs80 16) := by dsimp [rJ]; exact leBytes128_readSlice_drop_eq 16 (by omega)
        have hq3J : leBytes128 rJ.simd.v3 = leBytes128 (word128OfBytesLE bs80 32) := by dsimp [rJ]; exact leBytes128_readSlice_drop_eq 32 (by omega)
        have hq2J : leBytes128 rJ.simd.v2 = leBytes128 (word128OfBytesLE bs80 48) := by dsimp [rJ]; exact leBytes128_readSlice_drop_eq 48 (by omega)
        rw [he20_eq]
        have hx21J : rb1.x21 = rJ.x21 := rfl
        have hx27J : rb1.x27 = rJ.x27 := rfl
        refine Reaches.mono_pre ?_
          (weak_0d1c_to_0d60 (rJ := rJ) (pa0 := pa1) (sa0 := sa1) hctx rfl hsp0_al hsp0_bnd
            hx22 rfl rfl hx28 hx29
            rfl hbs80 hq0J hq1J hq3J hq2J hpackCh fun rbOut =>
              hk rbOut pa1 sa1 (VersionNegotiationPBOwn m.Block (sp + 0x30#64) .full vn ∗ ptsToUninit sp 0x30 ∗ OptChainPBOwn m.Block (sp + 0x60#64) .full stPb.chain) hpa1 hsa1)
        dsimp only [rJ, rVn, sp] at hm_lo hm_hi ⊢; rw [hm_lo, hm_hi, hx21J, hx27J]; sep_perm

set_option maxHeartbeats 300000 in
private theorem weak_0d84_c4_panic {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {B : CliSpqrSendBudgets}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    {callocStack hookStack calleeStack pa1 sa1 : Nat} {abortPre R_frame : SepProp}
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre)
    {rb0 r1 : MachineRegs} {ch1 : Chain} {epoch : BitVec 64}
    (hsp_eq : r1.sp = rb0.sp - 0x1f80#64) (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hsn_sk : B.chainSendKeyStack ≤ calleeStack)
    (hpa_sk : B.chainSendKeyPhys ≤ pa1) (hsa_sk : B.chainSendKeySlots ≤ sa1)
    (hx22 : r1.x22 = epoch) (hx26 : r1.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hep : epoch ≠ 0#64) (hsk : Chain.sendKey (spqrHkdfWith F) ch1 (epoch - 1#64) = .error (.panic .ctrOverflow)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0d84#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow sp calleeStack ∗ ChainOwn m.Block (sp + 0x590#64) .full ch1 ∗
       ptsToUninit (sp + 0x5e8#64) (0x1f20 - 0x5e8) ∗ m.Heap pa1 sa1 ∗ abortPre ∗ R_frame) (fun _ => ⌜False⌝) := by
  intro sp; have hcode := ctx_spqr_send_code hctx
  have hven118 := shiftAtomPl_no_veneers (parentId := spqrSendCoinsAtom.id)
    (subId := chainSub0c80Atom.id) (startOff := 0x0c80) hpl.no_veneers chainSub0c80Atom.id 0x118
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have h590_al : (sp + 0x590#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
  have h590_bnd : (sp + 0x590#64).toNat + 0x58 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have h1260_al : (sp + 0x1260#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
  have h1260_28 : (sp + 0x1260#64).toNat + 0x28 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hsplit : ptsToUninit (sp + 0x5e8#64) (0x1f20 - 0x5e8) =
      (ptsToUninit (sp + 0x5e8#64) (0x1260 - 0x5e8) ∗ ptsToUninit (sp + 0x1260#64) 0x28 ∗
       ptsToUninit (sp + 0x1288#64) (0x1f20 - 0x1288)) := by
    rw [show (0x1f20 - 0x5e8 : Nat) = (0x1260 - 0x5e8) + (0x28 + (0x1f20 - 0x1288)) from rfl]
    (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hr1 : regsOwn r1 = regsOwn { r1 with sp := sp, x22 := epoch, x26 := sp + 0x1260#64 } := by
    congr 1; cases r1; dsimp only at hsp_eq hx22 hx26 ⊢; subst hsp_eq hx22 hx26; rfl
  rw [hr1, hsplit]
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  refine reaches_with_subAtom chainSub0c80Atom 0x0c80 0x104 hcode chainSub0c80Atom_ok rfl fun _ => ?_
  sym_branch hcbz
  · exfalso; exact hep (eq_of_beq (by simpa using hcbz))
  · sym_steps to 0x118
    sym_call (liftSymOk chainSub0c80Atom 0x0c80 (pdeps.chain_send_key_panic (sp + 0x590#64) (sp + 0x1260#64) ch1 (epoch - 1#64) pa1 sa1))
    exact reaches_false_elim

set_option maxHeartbeats 350000 in
private theorem weak_0d60_panic {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets}
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (hpl : CliSpqrSendPlacement pl)
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    {callocStack hookStack calleeStack pa0 sa0 : Nat} {abortPre R_frame : SepProp}
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre)
    {rb0 rb : MachineRegs} {esBs16 : List (BitVec 8)} {epoch : BitVec 64}
    {optKey : Option EpochSecret} {ch0 ch1 : Chain}
    (hsp_eq : rb.sp = rb0.sp - 0x1f80#64) (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsn_ae : B.chainAddEpochStack ≤ calleeStack)
    (hsn_sk : B.chainSendKeyStack ≤ calleeStack)
    (hx22 : rb.x22 = epoch) (hx26 : rb.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hpst : rb.pstate = Carbon.addPState rb.x21 1#64)
    (hx21_20 : rb.x21 = vecNoneNicheWord ∨ rb.x20 = 0#64) (hes16 : esBs16.length = 16)
    (hmax : 112 * (ch0.links.length + 1) ≤ MAX_MALLOC_REQ)
    (hpa_req : B.chainAddEpochPhys ch0.links.length + B.chainSendKeyPhys ≤ pa0)
    (hsa_req : B.chainAddEpochSlots ch0.links.length + B.chainSendKeySlots ≤ sa0)
    (hadd_ok : Option.casesOn optKey (ch1 = ch0) (fun es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1))
    (hep : epoch ≠ 0#64) (hsk : Chain.sendKey (spqrHkdfWith F) ch1 (epoch - 1#64) = .error (.panic .ctrOverflow)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0d60#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗
       ptsToUninit (sp + 0xb0#64) (0x590 - 0xb0) ∗ ChainOwn m.Block (sp + 0x590#64) .full ch0 ∗
       ptsToUninit (sp + 0x5e8#64) (0x1bc0 - 0x5e8) ∗ ptsTo (sp + 0x1bc0#64) .full esBs16 ∗
       OptEsMovedRest m.Block rb.x21 rb.x27 esBs16 optKey ∗
       ptsToUninit (sp + 0x1bd0#64) (0x1f20 - 0x1bd0) ∗ m.Heap pa0 sa0 ∗ abortPre ∗ R_frame) (fun _ => ⌜False⌝) := by
  intro sp; have hcode := ctx_spqr_send_code hctx
  have hven100 := shiftAtomPl_no_veneers (parentId := spqrSendCoinsAtom.id)
    (subId := chainSub0c80Atom.id) (startOff := 0x0c80) hpl.no_veneers chainSub0c80Atom.id 0x100
  let plSub := shiftAtomPl pl spqrSendCoinsAtom.id chainSub0c80Atom.id 0x0c80
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  rw [regsOwn_set_sp_pstate rb sp (Carbon.addPState rb.x21 1#64) hsp_eq hpst]
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  refine reaches_with_subAtom chainSub0c80Atom 0x0c80 0xe0 hcode chainSub0c80Atom_ok rfl fun _ => ?_
  sym_branch hbeq
  · refine reaches_exit_sub chainSub0c80Atom 0x0c80 ctx 0x0d84#64
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
      (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
    have hx21_eq : rb.x21 = vecNoneNicheWord := (add_one_eq_zero_iff_niche rb.x21).mp (by simpa using hbeq)
    sym_bind_regs rBr
    cases hkey : optKey with
    | some es =>
      refine reaches_pull (OptEsMovedRest m.Block rb.x21 rb.x27 esBs16 (some es)) (by sep_frame; exact Entails.rfl) ?_
      dsimp only [OptEsMovedRest]; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun cap => ?_
      rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hx21_cap, _, hlt, _⟩ => ?_
      exfalso; exact ofNat64_ne_niche hlt (hx21_cap.symm.trans hx21_eq)
    | none =>
      rw [hkey] at hadd_ok; dsimp only at hadd_ok; subst hadd_ok
      refine reaches_forget_ptsTo (sp + 0x1bc0#64) 16 (by sep_frame; exact Entails.rfl) hes16 ?_
      have hm5e8 : (ptsToUninit (sp + 0x5e8#64) (0x1bc0 - 0x5e8) ∗ ptsToUninit (sp + 0x1bc0#64) 16 ∗ ptsToUninit (sp + 0x1bd0#64) (0x1f20 - 0x1bd0)) = ptsToUninit (sp + 0x5e8#64) (0x1f20 - 0x5e8) := by
        symm; rw [show (0x1f20 - 0x5e8 : Nat) = (0x1bc0 - 0x5e8) + (16 + (0x1f20 - 0x1bd0)) from rfl]
        (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
      exact Reaches.mono_pre (by dsimp only [sp] at hm5e8; rw [← hm5e8]; sep_cancel; exact Entails.rfl)
        (weak_0d84_c4_panic hpl hctx pdeps (pa1 := pa0) (sa1 := sa0) (r1 := rBr) rfl hsp0_al hsp0_bnd hsn_sk (by omega) (by omega) hx22 hx26 hep hsk)
  · have hx21_ne : rb.x21 ≠ vecNoneNicheWord := fun h => Bool.eq_false_iff.mp hbeq ((add_one_eq_zero_iff_niche rb.x21).mpr h)
    cases hkey : optKey with
    | none =>
      refine reaches_sub_pull (CodeAtomLoaded chainSub0c80Atom plSub) ctx (OptEsMovedRest m.Block rb.x21 rb.x27 esBs16 none)
        (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
      dsimp only [OptEsMovedRest]; exact Reaches.pure_left fun h => False.elim (hx21_ne h)
    | some es =>
      rw [hkey] at hadd_ok; dsimp only at hadd_ok
      have hx20 : rb.x20 = 0#64 := hx21_20.resolve_left hx21_ne
      have h590_al : (sp + 0x590#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
      have h590_bnd : (sp + 0x590#64).toNat + 0x58 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
      have h1260_al : (sp + 0x1260#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
      have h1260_bnd : (sp + 0x1260#64).toNat + 0x20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
      have h5e8_split : ptsToUninit (sp + 0x5e8#64) (0x1bc0 - 0x5e8) =
          (ptsToUninit (sp + 0x5e8#64) (0x1260 - 0x5e8) ∗ ptsToUninit (sp + 0x1260#64) 8 ∗ ptsToUninit (sp + 0x1268#64) 8 ∗
           ptsToUninit (sp + 0x1270#64) 16 ∗ ptsToUninit (sp + 0x1280#64) (0x1bc0 - 0x1280)) := by
        rw [show (0x1bc0 - 0x5e8 : Nat) = (0x1260 - 0x5e8) + (8 + (8 + (16 + (0x1bc0 - 0x1280)))) from rfl]
        (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
      rw [h5e8_split]
      refine reaches_to_subCtx (CodeAtomLoaded chainSub0c80Atom plSub) ctx
        (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x100
      have hpackEs : (ptsTo (sp + 0x1260#64) .full (leBytes64 rb.x21) ∗ ptsTo (sp + 0x1268#64) .full (leBytes64 rb.x27) ∗
          ptsTo (sp + 0x1270#64) .full esBs16 ∗ OptEsMovedRest m.Block rb.x21 rb.x27 esBs16 (some es)) ⊢
          EpochSecretOwn m.Block (sp + 0x1260#64) .full es := by
        have h := optEsMoved_to_epochSecretOwn m.Block (sp + 0x1260#64) rb.x21 rb.x27 esBs16 es h1260_bnd
        dsimp only [ptsToU64] at h; simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
      refine reaches_exit_sub chainSub0c80Atom 0x0c80 ctx 0x0d80#64
        (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
        (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
      simp only [leBytes128_word128_exact hes16]
      refine reaches_entails_at _ _ (by sep_frame; exact Entails.rfl) hpackEs ?_
      refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
      refine reaches_with_subAtom chainSub0c80Atom 0x0c80 0x100 hcode chainSub0c80Atom_ok rfl fun _ => ?_
      have hae_phys : B.chainAddEpochPhys ch0.links.length ≤ pa0 := by omega
      have hae_slots : B.chainAddEpochSlots ch0.links.length ≤ sa0 := by omega
      sym_call (liftSymOk chainSub0c80Atom 0x0c80 (deps.chain_add_epoch_ok (sp + 0x590#64) (sp + 0x1260#64) ch0 ch1 es pa0 sa0))
      refine reaches_exit_sub chainSub0c80Atom 0x0c80 ctx 0x0d84#64
        (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
        (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun pa1 => ?_; refine Reaches.exists_left fun sa1 => ?_
      refine reaches_pull ⌜pa0 - B.chainAddEpochPhys ch0.links.length ≤ pa1 ∧ sa0 - B.chainAddEpochSlots ch0.links.length ≤ sa1⌝
        (by sep_frame; exact Entails.rfl) (Reaches.pure_left fun ⟨hpa1, hsa1⟩ => ?_)
      sym_bind_regs rAe
      refine reaches_forget_ptsTo (sp + 0x1bc0#64) 16 (by sep_frame; exact Entails.rfl) hes16 ?_
      have hm5e8 : (ptsToUninit (sp + 0x5e8#64) (0x1260 - 0x5e8) ∗ ptsToUninit (sp + 0x1260#64) 0x20 ∗
          ptsToUninit (sp + 0x1280#64) (0x1bc0 - 0x1280) ∗ ptsToUninit (sp + 0x1bc0#64) 16 ∗ ptsToUninit (sp + 0x1bd0#64) (0x1f20 - 0x1bd0)) =
          ptsToUninit (sp + 0x5e8#64) (0x1f20 - 0x5e8) := by
        symm; rw [show (0x1f20 - 0x5e8 : Nat) = (0x1260 - 0x5e8) + (0x20 + ((0x1bc0 - 0x1280) + (16 + (0x1f20 - 0x1bd0)))) from rfl]
        (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
      exact Reaches.mono_pre (by dsimp only [sp] at hm5e8; rw [← hm5e8]; sep_cancel; exact Entails.rfl)
        (weak_0d84_c4_panic hpl hctx pdeps (pa1 := pa1) (sa1 := sa1) (r1 := rAe) rfl hsp0_al hsp0_bnd hsn_sk (by omega) (by omega) hx22 hx26 hep hsk)

set_option maxHeartbeats 300000 in
/-- Executes the reachable `Chain.sendKey` panic path (`0x0c00..0x0d98`) from `WeakChainAt0c00` into `⌜False⌝`. -/
theorem send_chain_0c00_panic {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets}
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (hpl : CliSpqrSendPlacement pl)
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    {callocStack hookStack addEpochMaxPhys addEpochMaxSlots calleeStack : Nat} {abortPre : SepProp}
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre)
    {rb0 rb : MachineRegs} {stPb : PqRatchetState} {sOut : V1Send spqrPolyApi (spqrAuthApi F)}
    {ch0 ch1 : Chain}
    (hsn_fp : 256 + m.freeStackNeed ≤ calleeStack)
    (hsn_vn : B.chainFromVnStack ≤ calleeStack) (hsn_ae : B.chainAddEpochStack ≤ calleeStack)
    (hsn_sk : B.chainSendKeyStack ≤ calleeStack)
    (hadd_p : ∀ n, n ≤ 300000 → B.chainAddEpochPhys n ≤ addEpochMaxPhys)
    (hadd_s : ∀ n, n ≤ 300000 → B.chainAddEpochSlots n ≤ addEpochMaxSlots)
    (hch_max : ∀ cPb ch, stPb.chain = some cPb → Chain.fromPb cPb = .ok ch →
      ch.links.length ≤ 300000 ∧ 112 * (ch.links.length + 1) ≤ MAX_MALLOC_REQ)
    (hc0 : Chain0Reached F stPb ch0)
    (hadd_ok : Option.casesOn sOut.key (ch1 = ch0) (fun es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1))
    (hep_ne : sOut.msg.epoch ≠ 0#64)
    (hsk_err : Chain.sendKey (spqrHkdfWith F) ch1 (sOut.msg.epoch - 1#64) = .error (.panic .ctrOverflow)) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64)
      (ctx ∗ WeakChainAt0c00 m (B.chainFromVnPhys + addEpochMaxPhys + B.chainSendKeyPhys)
        (B.chainFromVnSlots + addEpochMaxSlots + B.chainSendKeySlots)
        calleeStack rb0 rb stPb sOut.msg.epoch sOut.key (ptsToUninit (rb0.sp - 0x1f80#64) 0x30 ∗ abortPre)) (fun _ => ⌜False⌝) := by
  have hcode := ctx_spqr_send_code hctx
  refine weak_reloc_0c00_to_0c80 hpl hctx hrt_ctx
    fun rb1 esBs16 pa sa hsp_eq hsp0_al hsp0_bnd _hx21 hx22 hx25 hx26 _hx27 hx28 hx29 hpst hx23_iff hes16 hpa hsa => ?_
  have hsp_al : (rb0.sp - 0x1f80#64).toNat % 16 = 0 := by bv_omega
  rw [regsOwn_set_sp_pstate rb1 (rb0.sp - 0x1f80#64) (Carbon.addPState rb1.x23 1#64) hsp_eq hpst]
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  refine reaches_with_subAtom chainSub0c80Atom 0x0c80 0 hcode chainSub0c80Atom_ok rfl fun _ => ?_
  sym_branch hbeq
  · refine reaches_exit_sub chainSub0c80Atom 0x0c80 ctx 0x0df4#64
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
      (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
    have hnone := hx23_iff.mp ((add_one_eq_zero_iff_niche rb1.x23).mp (by simpa using hbeq))
    rcases hc0 with ⟨cPb, hsome, _⟩ | ⟨_, vn, hvn, hslt, hcv⟩
    · rw [hnone] at hsome; nomatch hsome
    · sym_bind_regs rBr
      have hx21R : rb1.x21 = rBr.x21 := rfl
      have hx27R : rb1.x27 = rBr.x27 := rfl
      exact Reaches.mono_pre (by rw [hx21R, hx27R]; sep_cancel)
        (weak_0df4_vn deps hpl hctx (pa := pa) (sa := sa) (rb1 := rBr) (esBs16 := esBs16) (optKey := sOut.key) (abortPre := abortPre)
          rfl hsp0_al hsp0_bnd hsn_vn (by omega) (by omega) hx22 hx25 hx26 hx28 hx29
          hvn hslt hcv fun rbOut pa1 sa1 R_f hpa1 hsa1
            hspO hx21O hx22O hx26O hx27O hx28O hx29O hpstO hx21_20O => by
          have hl1 := chainFromVn_links_len hcv
          have ha1 := hadd_p ch0.links.length (by omega)
          have hs1 := hadd_s ch0.links.length (by omega)
          have hmax1 : 112 * (ch0.links.length + 1) ≤ MAX_MALLOC_REQ := by rw [hl1]; unfold MAX_MALLOC_REQ; decide
          rw [← hx21R] at hx21O; rw [← hx27R] at hx27O
          exact weak_0d60_panic deps hpl hctx pdeps (pa0 := pa1) (sa0 := sa1) hspO hsp0_al hsp0_bnd hsn_ae hsn_sk
            hx22O hx26O hpstO hx21_20O hes16 hmax1 (by omega) (by omega) hadd_ok hep_ne hsk_err)
  · refine reaches_exit_sub chainSub0c80Atom 0x0c80 ctx 0x0c84#64
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
      (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
    have hx23_ne : rb1.x23 ≠ vecNoneNicheWord := fun h => Bool.eq_false_iff.mp hbeq ((add_one_eq_zero_iff_niche rb1.x23).mpr h)
    rcases hc0 with ⟨cPb, hsome, hfp⟩ | ⟨hnone, _⟩
    · sym_bind_regs rBr
      obtain ⟨hl0, hmax0⟩ := hch_max cPb ch0 hsome hfp
      have ha0 := hadd_p ch0.links.length hl0; have hs0 := hadd_s ch0.links.length hl0
      have hx21R : rb1.x21 = rBr.x21 := rfl
      have hx27R : rb1.x27 = rBr.x27 := rfl
      exact reaches_false_drop (by rw [hx21R, hx27R]; sep_cancel; exact Entails.rfl)
        (weak_0c84_to_0d60 deps hpl hctx (pa := pa) (sa := sa) (rb1 := rBr) (esBs16 := esBs16) (optKey := sOut.key)
          rfl hsp0_al hsp0_bnd hsn_fp hx22 hx25 hx26 hx28 hx29 hsome hfp
          fun rbOut hspO hx21O hx22O hx26O hx27O hx28O hx29O hpstO hx21_20O =>
            weak_0d60_panic deps hpl hctx pdeps hspO hsp0_al hsp0_bnd hsn_ae hsn_sk
              hx22O hx26O hpstO hx21_20O hes16 hmax0 (by omega) (by omega) hadd_ok hep_ne hsk_err)
    · exfalso; exact hx23_ne (hx23_iff.mpr hnone)

end LibsignalBinary.Proofs.Cli.SpqrSend1c2
