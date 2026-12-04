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
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSend1a -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendReloc
import LibsignalBinary.Proofs.Cli.SpqrSendDropBase
import LibsignalBinary.Proofs.Cli.SpqrSendChainPure
public import LibsignalBinary.Proofs.Cli.SpqrSendChainLayout -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendChainCleanup
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.SpqrSendChain1
import LibsignalBinary.Proofs.Cli.SpqrSendChain2
import LibsignalBinary.Proofs.Cli.SpqrSendChain3
import LibsignalBinary.Proofs.Cli.SpqrSendPanic

/-!
# `spqr::send::<Coins>` Chain-Step Panics (`0x0c00..0x0fa4`, `Cli.SpqrSend1c`)

Proves `send_chain_0c00_panic` from `WeakChainAt0c00` across all 4 `sendAfterStates` panic branches
(`vn.minVersion ≤s 0` with `sOut.key = some _`, `Chain::add_epoch` panic, `epoch == 0` underflow
panic, and `Chain::send_key` panic) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSend1c

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  regsOwn StackBelow Reaches ptsTo_append ptsToUninit_add sepConj_assoc sepConj_comm
  sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_intro
  sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_intro_left pure_sepConj_elim_left)
open Carbon.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (divergeSpec_frameX16 divergeSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem Version EpochSecret Chain ChainPB ChainPanic
  VersionNegotiationPB PqRatchetState V1Send SpqrApiPanic spqrPolyApi spqrAuthApi spqrDeps
  spqrHkdfWith pqRatchetStateToPb chainFromVersionNegotiation sendAfterStates)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsAtom CliSpqrSendPlacement
  CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn EpochSecretOwn OptChainParamsPBOwn
  ChainOwn ChainPBOwn OptChainPBOwn VersionNegotiationPBOwn OptVersionNegotiationPBOwn
  ChainResultOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (chainFromPbSpec_frameX16
  chainFromPbSpec_frameX30 chainFromVnCallSpec_frameX16 chainFromVnCallSpec_frameX30
  chainAddEpochCallSpec_frameX16 chainAddEpochCallSpec_frameX30)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets CliSpqrSendExtDeps)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (relocatable_optChainPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (reaches_forget_ptsTo reaches_merge_uninit
  reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.SpqrSendChainPure (Chain0Reached Chain1Reached
  chainFromVn_links_len ofNat64_ne_niche slt_zero_i32_iff)
open LibsignalBinary.Proofs.Cli.SpqrSendChainLayout (ctx_spqr_send_code memcpy_uninit_ctx_ok
  leBytes128_word128_exact OptEsMovedRest reaches_unpack_optEsSlot optEsMoved_to_epochSecretOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendChainCleanup (reaches_pull reaches_to_ctx_regs
  reaches_entails_at)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom shiftAtomPl
  shiftAtomPl_atomAddr_self shiftAtomPl_no_veneers liftSymOk reaches_with_subAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendChain1 (chainSub0c80Atom chainSub0c80Atom_ok
  regsOwn_set_sp_x25_x26 reaches_to_subCtx reaches_sub_pull reaches_sub_entails reaches_exit_sub
  add_one_eq_zero_iff_niche merge_5x16_eq split_80_into_5x16 split_80_chain_src reshuffle_56_at
  leBytes128_readSlice_drop_eq leBytes128_readSlice_exact leBytes64_readSlice_exact)
open LibsignalBinary.Proofs.Cli.SpqrSendChain2 (reaches_peek_optVn_word0
  chainOwn_unpack_word0_and_80)
open LibsignalBinary.Proofs.Cli.SpqrSendChain3 (regsOwn_set_sp regsOwn_set_sp_pstate)
open LibsignalBinary.Proofs.Cli.SpqrSend1a (
  chainSendKeyPanicSpec_frameX16 chainSendKeyPanicSpec_frameX30
  CliSpqrSendPanicExtDeps reaches_false_drop reaches_false_elim WeakChainAt0c00)

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  divergeSpec_frameX16 divergeSpec_frameX30 chainFromPbSpec_frameX16 chainFromPbSpec_frameX30
  chainFromVnCallSpec_frameX16 chainFromVnCallSpec_frameX30
  chainAddEpochCallSpec_frameX16 chainAddEpochCallSpec_frameX30
  chainSendKeyPanicSpec_frameX16 chainSendKeyPanicSpec_frameX30
attribute [local irreducible] CliSpqrSendLoadedCtx spqrHkdfWith sendAfterStates pqRatchetStateToPb
set_option maxRecDepth 100000

private def chainSub0c00Atom : CodeAtom :=
  { id := { unit := "__spqr_send_chain_sub", idx := 0x0c00 }, align := 4,
    bytes := [
      0xe8#8, 0xd3#8, 0x42#8, 0xf9#8, 0xe0#8, 0x67#8, 0xc1#8, 0x3d#8, 0xe9#8, 0x43#8, 0x06#8, 0x91#8, 0x20#8, 0x81#8, 0x00#8, 0x91#8, 0x02#8, 0x70#8, 0x80#8, 0x52#8,
      0xe8#8, 0xa3#8, 0x02#8, 0xf9#8, 0xe8#8, 0x43#8, 0x16#8, 0x91#8, 0x01#8, 0x61#8, 0x00#8, 0x91#8, 0xe0#8, 0x4f#8, 0x81#8, 0x3d#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0xe0#8, 0x63#8, 0xc1#8, 0x3d#8, 0xe8#8, 0xa3#8, 0x42#8, 0xf9#8, 0xe9#8, 0x07#8, 0x40#8, 0x91#8, 0x29#8, 0xc1#8, 0x35#8, 0x91#8, 0xf7#8, 0x33#8, 0x40#8, 0xf9#8,
      0xe1#8, 0x57#8, 0xc1#8, 0x3d#8, 0xe0#8, 0xf3#8, 0x86#8, 0x3d#8, 0xe0#8, 0x5b#8, 0xc1#8, 0x3d#8, 0xea#8, 0x67#8, 0x02#8, 0x91#8, 0xe8#8, 0xd7#8, 0x00#8, 0xf9#8,
      0x28#8, 0xe3#8, 0x41#8, 0xf8#8, 0xff#8, 0x06#8, 0x00#8, 0xb1#8, 0x20#8, 0xa1#8, 0x81#8, 0x3c#8, 0xe0#8, 0x4f#8, 0xc1#8, 0x3d#8, 0xe8#8, 0xcf#8, 0x0e#8, 0xf9#8,
      0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x21#8, 0xa1#8, 0x80#8, 0x3c#8, 0x40#8, 0xf1#8, 0x8f#8, 0x3c#8, 0xf6#8, 0xbb#8, 0x0e#8, 0xf9#8, 0x38#8, 0x21#8, 0x00#8, 0x39#8,
      0x28#8, 0x25#8, 0x00#8, 0x39#8, 0xf4#8, 0xcb#8, 0x00#8, 0xf9#8, 0xa0#8, 0x0b#8, 0x00#8, 0x54#8],
    relocs := [{ offset := 0x24, kind := .call26, target := .sym "memcpy" false, addend := 0 }] }

private theorem chainSub0c00Atom_ok : checkSubCodeAtom spqrSendCoinsAtom chainSub0c00Atom 0x0c00 = true := by decide

private theorem reaches_peek_optChain_word0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (opt : Option ChainPB)
    {post : BitVec 64 → SepProp} (hperm : P ⊢ OptChainPBOwn block p .full opt ∗ R)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), (w = vecNoneNicheWord ↔ opt = none) →
      (ptsToU64 p .full w ∗ rest ⊢ OptChainPBOwn block p .full opt) →
      Reaches onExit pc ((ptsToU64 p .full w ∗ rest) ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; cases opt with
  | none =>
    dsimp only [OptChainPBOwn]; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun tail => ?_
    rw [sepConj_assoc]; refine Reaches.pure_left fun hbd => ?_
    refine Reaches.mono_pre (by sep_perm) (hk vecNoneNicheWord (ptsTo (p + 8#64) .full tail) ⟨fun _ => rfl, fun _ => rfl⟩ ?_)
    refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left hbd Entails.rfl
  | some pb =>
    dsimp only [OptChainPBOwn]; unfold ChainPBOwn
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun cap => ?_; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bufPtr => ?_
    rw [sepConj_assoc]; refine Reaches.pure_left fun hbd => ?_
    have hne : BitVec.ofNat 64 cap ≠ vecNoneNicheWord := ofNat64_ne_niche (by omega)
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) (hk (BitVec.ofNat 64 cap) _ ⟨fun h => False.elim (hne h), fun h => by cases h⟩ ?_)
    dsimp only [OptChainPBOwn]; unfold ChainPBOwn
    refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    exact pure_sepConj_intro_left hbd (by sep_perm)

private theorem reaches_mat {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (addr : BitVec 64) (n : Nat) {post : BitVec 64 → SepProp}
    (hpull : P ⊢ ptsToUninit addr n ∗ R)
    (hk : ∀ bs : List (BitVec 8), bs.length = n → Reaches onExit pc (ptsTo addr .full bs ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hpull (Reaches.materialize_uninit addr n hk)

theorem cset_eq_x21_or_x20 (x21 : BitVec 64) :
    x21 = vecNoneNicheWord ∨
      BitVec.zeroExtend 64 (BitVec.truncate 32
        (if (x21 + 1#64 != 0#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
         else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) = 0#64 := by
  by_cases h : x21 = vecNoneNicheWord
  · exact Or.inl h
  · right; have hne : (x21 + 1#64 != 0#64) = true := by
      rw [bne_iff_ne]; intro heq; exact h ((add_one_eq_zero_iff_niche x21).mp (beq_iff_eq.mpr heq))
    simp [hne]

set_option maxHeartbeats 350000 in
theorem weak_reloc_0c00_to_0c80 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    {chainPhys chainSlots calleeStack : Nat} {rb0 rb : MachineRegs} {stPb : PqRatchetState}
    {epoch : BitVec 64} {optKey : Option EpochSecret} {abortPre : SepProp}
    (hk : ∀ (rb1 : MachineRegs) (esBs16 : List (BitVec 8)) (pa sa : Nat),
      let sp := rb0.sp - 0x1f80#64
      rb1.sp = sp → rb0.sp.toNat % 16 = 0 → 0x1f80 + calleeStack ≤ rb0.sp.toNat →
      rb1.x21 = rb.x21 → rb1.x22 = epoch → rb1.x25 = sp + 0x550#64 → rb1.x26 = sp + 0x1260#64 →
      rb1.x27 = rb.x27 → rb1.x28 = sp + 0x1060#64 → rb1.x29 = rb0.sp - 0x60#64 →
      rb1.pstate = Carbon.addPState rb1.x23 1#64 → (rb1.x23 = vecNoneNicheWord ↔ stPb.chain = none) →
      esBs16.length = 16 → chainPhys ≤ pa → chainSlots ≤ sa →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c80#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow sp calleeStack ∗
         OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
         OptChainPBOwn m.Block (sp + 0x60#64) .full stPb.chain ∗
         ptsToUninit (sp + 0xb0#64) (0x1bc0 - 0xb0) ∗
         ptsTo (sp + 0x1bc0#64) .full esBs16 ∗ OptEsMovedRest m.Block rb1.x21 rb1.x27 esBs16 optKey ∗
         ptsToUninit (sp + 0x1bd0#64) (0x1f20 - 0x1bd0) ∗ m.Heap pa sa ∗ abortPre) (fun _ => ⌜False⌝)) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64)
      (ctx ∗ WeakChainAt0c00 m chainPhys chainSlots calleeStack rb0 rb stPb epoch optKey abortPre)
      (fun _ => ⌜False⌝) := by
  have hcode := ctx_spqr_send_code hctx
  have hven0c24 := shiftAtomPl_no_veneers (parentId := spqrSendCoinsAtom.id)
    (subId := chainSub0c00Atom.id) (startOff := 0x0c00) hpl.no_veneers chainSub0c00Atom.id 0x24
  dsimp only [WeakChainAt0c00]
  rw [sepExists_sepConj_right]; refine Reaches.exists_left fun pa => ?_
  rw [sepExists_sepConj_right]; refine Reaches.exists_left fun sa => ?_
  rw [← sepConj_assoc, sepConj_comm ctx, sepConj_assoc]
  refine Reaches.pure_left fun ⟨hsp_eq, hsp0_al, hsp0_bnd, hx22, hx25, hx26, hx28, hx29, hpa, hsa⟩ => ?_
  set sp := rb0.sp - 0x1f80#64
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hsplit_b0 : ptsToUninit (sp + 0xb0#64) (0x580 - 0xb0) =
      (ptsToUninit (sp + 0xb0#64) 0xe0 ∗ ptsToUninit (sp + 0x190#64) 8 ∗ ptsToUninit (sp + 0x198#64) 16 ∗
       ptsToUninit (sp + 0x1a8#64) 8 ∗ ptsToUninit (sp + 0x1b0#64) 0x380 ∗ ptsToUninit (sp + 0x530#64) 16 ∗
       ptsToUninit (sp + 0x540#64) 8 ∗ ptsToUninit (sp + 0x548#64) 8 ∗ ptsToUninit (sp + 0x550#64) 38 ∗
       ptsToUninit (sp + 0x576#64) 10) := by
    rw [show (0x580 - 0xb0 : Nat) = 0xe0 + (8 + (16 + (8 + (0x380 + (16 + (8 + (8 + (38 + 10)))))))) from rfl]
    (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hsplit_590 : ptsToUninit (sp + 0x590#64) (0x1f20 - 0x590) =
      (ptsToUninit (sp + 0x590#64) 16 ∗ ptsToUninit (sp + 0x5a0#64) 8 ∗ ptsToUninit (sp + 0x5a8#64) 0x380 ∗
       ptsToUninit (sp + 0x928#64) (0x1bc0 - 0x928) ∗ ptsToUninit (sp + 0x1bc0#64) 16 ∗
       ptsToUninit (sp + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ ptsToUninit (sp + 0x1d70#64) 8 ∗
       ptsToUninit (sp + 0x1d78#64) 1 ∗ ptsToUninit (sp + 0x1d79#64) 1 ∗ ptsToUninit (sp + 0x1d7a#64) 16 ∗
       ptsToUninit (sp + 0x1d8a#64) 16 ∗ ptsToUninit (sp + 0x1d9a#64) 6 ∗ ptsToUninit (sp + 0x1da0#64) (0x1f20 - 0x1da0)) := by
    rw [show (0x1f20 - 0x590 : Nat) = 16 + (8 + (0x380 + ((0x1bc0 - 0x928) + (16 + ((0x1d70 - 0x1bd0) + (8 + (1 + (1 + (16 + (16 + (6 + (0x1f20 - 0x1da0)))))))))))) from rfl]
    (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  rw [hsplit_b0, hsplit_590]
  refine reaches_mat (sp + 0x550#64) 38 (by sep_frame; exact Entails.rfl) fun msgBs hmsg38 => ?_
  refine reaches_mat (sp + 0x590#64) 16 (by sep_frame; exact Entails.rfl) fun st0Bs hst0 => ?_
  refine reaches_mat (sp + 0x5a0#64) 8 (by sep_frame; exact Entails.rfl) fun st1Bs hst1 => ?_
  refine reaches_mat (sp + 0x5a8#64) 0x380 (by sep_frame; exact Entails.rfl) fun st2Bs hst2 => ?_
  refine reaches_unpack_optEsSlot m.Block sp rb.x21 rb.x27 optKey (by sep_frame; exact Entails.rfl) fun esBs16 hes16 => ?_
  refine reaches_peek_optChain_word0 m.Block (sp + 0x60#64) stPb.chain (by sep_frame; exact Entails.rfl) fun w60 restCh hw60_iff hrepackCh => ?_
  have hrb0 : regsOwn rb = regsOwn { rb with sp := sp, x25 := sp + 0x550#64 } := by
    congr 1; cases rb; dsimp only at hsp_eq hx25 ⊢; subst hsp_eq hx25; rfl
  rw [hrb0]
  have h550_bnd : (sp + 0x550#64).toNat + 38 ≤ 2 ^ 64 := by bv_omega
  have h1b0_bnd : (sp + 0x1b0#64).toNat + st2Bs.length ≤ 2 ^ 64 := by rw [hst2]; bv_omega
  have h5a8_bnd : (sp + 0x5a8#64).toNat + st2Bs.length ≤ 2 ^ 64 := by rw [hst2]; bv_omega
  let plSub := shiftAtomPl pl spqrSendCoinsAtom.id chainSub0c00Atom.id 0x0c00
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  refine reaches_with_subAtom chainSub0c00Atom 0x0c00 0 hcode chainSub0c00Atom_ok rfl fun _ => ?_
  sym_steps to 0x24
  sym_call (liftSymOk chainSub0c00Atom 0x0c00 (memcpy_uninit_ctx_ok hpl hrt_ctx .full st2Bs))
  sym_bind_regs rMc
  have hrMc_eq : regsOwn rMc = regsOwn { rMc with sp := sp, x25 := sp + 0x550#64 } := by congr 1
  rw [hrMc_eq]
  refine reaches_to_subCtx (CodeAtomLoaded chainSub0c00Atom plSub) ctx
    (by generalize CodeAtomLoaded chainSub0c00Atom plSub = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x60
  have hsplit16 : ptsTo (sp + 0x1d8a#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice msgBs 16 16) 0)) =
      (ptsTo (sp + 0x1d8a#64) .full ((msgBs.drop 16).take 14) ∗ ptsTo (sp + 0x1d98#64) .full ((msgBs.drop 30).take 2)) := by
    rw [leBytes128_word128_exact (by simp [Carbon.Pure.readSlice, hmsg38])]; dsimp only [Carbon.Pure.readSlice]
    have hs14 : (msgBs.drop 16).take 16 = (msgBs.drop 16).take 14 ++ (msgBs.drop 30).take 2 := by
      rw [← List.take_append_drop 14 ((msgBs.drop 16).take 16), List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop]
    rw [hs14]
    have ha := ptsTo_append (addr := sp + 0x1d8a#64) (dq := .full) (bs1 := (msgBs.drop 16).take 14) (bs2 := (msgBs.drop 30).take 2) (by simp [hmsg38])
    rwa [show ((msgBs.drop 16).take 14).length = 14 by simp [hmsg38], show (sp + 0x1d8a#64) + 14#64 = sp + 0x1d98#64 by bv_omega] at ha
  rw [hsplit16]
  refine reaches_forget_ptsTo (sp + 0x1d98#64) 2 (by sep_frame; exact Entails.rfl) (by simp [hmsg38]) ?_
  refine reaches_merge_uninit (sp + 0x1d98#64) 2 6 (by decide) (by rw [show (sp + 0x1d98#64) + 2#64 = sp + 0x1d9a#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_to_subCtx (CodeAtomLoaded chainSub0c00Atom plSub) ctx
    (by generalize CodeAtomLoaded chainSub0c00Atom plSub = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x80
  refine reaches_exit_sub chainSub0c00Atom 0x0c00 ctx 0x0c80#64
    (by dsimp only [plSub]; generalize CodeAtomLoaded chainSub0c00Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
    (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
  sym_bind_regs rb1
  rw [leBytes128_word128_exact hes16]
  refine reaches_forget_ptsTo (sp + 0x190#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (sp + 0x198#64) 16 (by sep_frame; exact Entails.rfl) (Carbon.Pure.leBytes128_length _) ?_
  refine reaches_forget_ptsTo (sp + 0x1a8#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (sp + 0x1b0#64) 0x380 (by sep_frame; exact Entails.rfl) hst2 ?_
  refine reaches_forget_ptsTo (sp + 0x530#64) 16 (by sep_frame; exact Entails.rfl) (Carbon.Pure.leBytes128_length _) ?_
  refine reaches_forget_ptsTo (sp + 0x540#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (sp + 0x550#64) 38 (by sep_frame; exact Entails.rfl) hmsg38 ?_
  refine reaches_forget_ptsTo (sp + 0x580#64) 16 (by sep_frame; exact Entails.rfl) hes16 ?_
  refine reaches_forget_ptsTo (sp + 0x590#64) 16 (by sep_frame; exact Entails.rfl) hst0 ?_
  refine reaches_forget_ptsTo (sp + 0x5a0#64) 8 (by sep_frame; exact Entails.rfl) hst1 ?_
  refine reaches_forget_ptsTo (sp + 0x5a8#64) 0x380 (by sep_frame; exact Entails.rfl) hst2 ?_
  refine reaches_forget_ptsTo (sp + 0x1d70#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (sp + 0x1d78#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (sp + 0x1d79#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (sp + 0x1d7a#64) 16 (by sep_frame; exact Entails.rfl) (Carbon.Pure.leBytes128_length _) ?_
  refine reaches_forget_ptsTo (sp + 0x1d8a#64) 14 (by sep_frame; exact Entails.rfl) (by simp [hmsg38]) ?_
  refine reaches_forget_ptsTo (sp + 0x1d98#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
  have hm_b0 : (ptsToUninit (sp + 0xb0#64) 0xe0 ∗ ptsToUninit (sp + 0x190#64) 8 ∗ ptsToUninit (sp + 0x198#64) 16 ∗ ptsToUninit (sp + 0x1a8#64) 8 ∗ ptsToUninit (sp + 0x1b0#64) 0x380 ∗ ptsToUninit (sp + 0x530#64) 16 ∗ ptsToUninit (sp + 0x540#64) 8 ∗ ptsToUninit (sp + 0x548#64) 8 ∗ ptsToUninit (sp + 0x550#64) 38 ∗ ptsToUninit (sp + 0x576#64) 10 ∗ ptsToUninit (sp + 0x580#64) 16 ∗ ptsToUninit (sp + 0x590#64) 16 ∗ ptsToUninit (sp + 0x5a0#64) 8 ∗ ptsToUninit (sp + 0x5a8#64) 0x380 ∗ ptsToUninit (sp + 0x928#64) (0x1bc0 - 0x928)) = ptsToUninit (sp + 0xb0#64) (0x1bc0 - 0xb0) := by
    symm; rw [show (0x1bc0 - 0xb0 : Nat) = 0xe0 + (8 + (16 + (8 + (0x380 + (16 + (8 + (8 + (38 + (10 + (16 + (16 + (8 + (0x380 + (0x1bc0 - 0x928)))))))))))))) from rfl]
    (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hm_1bd0 : (ptsToUninit (sp + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ ptsToUninit (sp + 0x1d70#64) 8 ∗ ptsToUninit (sp + 0x1d78#64) 1 ∗ ptsToUninit (sp + 0x1d79#64) 1 ∗ ptsToUninit (sp + 0x1d7a#64) 16 ∗ ptsToUninit (sp + 0x1d8a#64) 14 ∗ ptsToUninit (sp + 0x1d98#64) 8 ∗ ptsToUninit (sp + 0x1da0#64) (0x1f20 - 0x1da0)) = ptsToUninit (sp + 0x1bd0#64) (0x1f20 - 0x1bd0) := by
    symm; rw [show (0x1f20 - 0x1bd0 : Nat) = (0x1d70 - 0x1bd0) + (8 + (1 + (1 + (16 + (14 + (8 + (0x1f20 - 0x1da0))))))) from rfl]
    (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hx21_1 : rb1.x21 = rb.x21 := rfl
  have hx27_1 : rb1.x27 = rb.x27 := rfl
  rw [← hx21_1, ← hx27_1]
  refine Reaches.mono_pre ?_ (hk rb1 esBs16 pa sa (by dsimp [rb1]) hsp0_al hsp0_bnd hx21_1
    (by dsimp [rb1, rMc]; exact hx22) (by dsimp [rb1]) (by dsimp [rb1, rMc]; exact hx26) hx27_1
    (by dsimp [rb1, rMc]; exact hx28) (by dsimp [rb1, rMc]; exact hx29) (by dsimp [rb1])
    hw60_iff hes16 hpa hsa)
  sep_rw [hrepackCh, Entails.of_eq hm_b0, Entails.of_eq hm_1bd0]; sep_perm

set_option maxHeartbeats 300000 in
theorem weak_0d1c_to_0d60 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    {calleeStack pa0 sa0 : Nat} {rb0 rJ : MachineRegs} {esBs16 bs80 : List (BitVec 8)}
    {epoch w0 : BitVec 64} {optKey : Option EpochSecret} {ch0 : Chain} {Hch abortPre R_frame : SepProp}
    (hsp_eq : rJ.sp = rb0.sp - 0x1f80#64) (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hx22 : rJ.x22 = epoch) (hx25 : rJ.x25 = (rb0.sp - 0x1f80#64) + 0x550#64) (hx26 : rJ.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx28 : rJ.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64) (hx29 : rJ.x29 = rb0.sp - 0x60#64)
    (hx8 : rJ.x8 = w0) (hbs80 : bs80.length = 80)
    (hq0 : leBytes128 rJ.simd.v0 = leBytes128 (word128OfBytesLE bs80 0))
    (hq1 : leBytes128 rJ.simd.v1 = leBytes128 (word128OfBytesLE bs80 16))
    (hq3 : leBytes128 rJ.simd.v3 = leBytes128 (word128OfBytesLE bs80 32))
    (hq2 : leBytes128 rJ.simd.v2 = leBytes128 (word128OfBytesLE bs80 48))
    (hpackCh : ∀ dst : BitVec 64, dst.toNat + 0x58 ≤ 2 ^ 64 →
      (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bs80 ∗ Hch) ⊢ ChainOwn m.Block dst .full ch0)
    (hk : ∀ rbOut : MachineRegs,
      let sp := rb0.sp - 0x1f80#64
      rbOut.sp = sp → rbOut.x21 = rJ.x21 → rbOut.x22 = epoch → rbOut.x26 = sp + 0x1260#64 →
      rbOut.x27 = rJ.x27 → rbOut.x28 = sp + 0x1060#64 → rbOut.x29 = rb0.sp - 0x60#64 →
      rbOut.pstate = Carbon.addPState rbOut.x21 1#64 →
      (rbOut.x21 = vecNoneNicheWord ∨ rbOut.x20 = 0#64) →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0d60#64)
        (ctx ∗ regsOwn rbOut ∗ StackBelow sp calleeStack ∗
         ptsToUninit (sp + 0xb0#64) (0x590 - 0xb0) ∗ ChainOwn m.Block (sp + 0x590#64) .full ch0 ∗
         ptsToUninit (sp + 0x5e8#64) (0x1bc0 - 0x5e8) ∗ ptsTo (sp + 0x1bc0#64) .full esBs16 ∗
         OptEsMovedRest m.Block rbOut.x21 rbOut.x27 esBs16 optKey ∗
         ptsToUninit (sp + 0x1bd0#64) (0x1f20 - 0x1bd0) ∗ m.Heap pa0 sa0 ∗ abortPre ∗ R_frame) (fun _ => ⌜False⌝)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0d1c#64)
      (ctx ∗ regsOwn rJ ∗ StackBelow sp calleeStack ∗
       ptsToUninit (sp + 0xb0#64) (0xe20 - 0xb0) ∗ ptsTo (sp + 0xe20#64) .full (leBytes128 (word128OfBytesLE bs80 64)) ∗
       ptsToUninit (sp + 0xe30#64) (0x1bc0 - 0xe30) ∗ Hch ∗ ptsTo (sp + 0x1bc0#64) .full esBs16 ∗
       OptEsMovedRest m.Block rJ.x21 rJ.x27 esBs16 optKey ∗
       ptsToUninit (sp + 0x1bd0#64) (0x1f20 - 0x1bd0) ∗ m.Heap pa0 sa0 ∗ abortPre ∗ R_frame) (fun _ => ⌜False⌝) := by
  intro sp; have hcode := ctx_spqr_send_code hctx
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hrJ : regsOwn rJ = regsOwn { rJ with sp := sp, x8 := w0, x25 := sp + 0x550#64 } := by
    congr 1; cases rJ; dsimp only at hsp_eq hx8 hx25 ⊢; subst hsp_eq hx8 hx25; rfl
  have hsplit : ptsToUninit (sp + 0xb0#64) (0xe20 - 0xb0) =
      (ptsToUninit (sp + 0xb0#64) (0x590 - 0xb0) ∗ ptsToUninit (sp + 0x590#64) 8 ∗ ptsToUninit (sp + 0x598#64) 16 ∗
       ptsToUninit (sp + 0x5a8#64) 16 ∗ ptsToUninit (sp + 0x5b8#64) 16 ∗ ptsToUninit (sp + 0x5c8#64) 16 ∗
       ptsToUninit (sp + 0x5d8#64) 16 ∗ ptsToUninit (sp + 0x5e8#64) (0xde0 - 0x5e8) ∗ ptsToUninit (sp + 0xde0#64) 16 ∗
       ptsToUninit (sp + 0xdf0#64) 16 ∗ ptsToUninit (sp + 0xe00#64) 16 ∗ ptsToUninit (sp + 0xe10#64) 16) := by
    rw [show (0xe20 - 0xb0 : Nat) = (0x590 - 0xb0) + (8 + (16 + (16 + (16 + (16 + (16 + ((0xde0 - 0x5e8) + (16 + (16 + (16 + 16)))))))))) from rfl]
    (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  rw [hrJ, hsplit]
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  refine reaches_with_subAtom chainSub0c80Atom 0x0c80 0x9c hcode chainSub0c80Atom_ok rfl fun _ => ?_
  sym_steps to 0xe0
  refine reaches_exit_sub chainSub0c80Atom 0x0c80 ctx 0x0d60#64
    (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
    (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
  sym_bind_regs rbOut
  refine reaches_forget_ptsTo (sp + 0xde0#64) 16 (by sep_frame; exact Entails.rfl) (by simp)
    (reaches_forget_ptsTo (sp + 0xdf0#64) 16 (by sep_frame; exact Entails.rfl) (by simp)
    (reaches_forget_ptsTo (sp + 0xe00#64) 16 (by sep_frame; exact Entails.rfl) (by simp)
    (reaches_forget_ptsTo (sp + 0xe10#64) 16 (by sep_frame; exact Entails.rfl) (by simp)
    (reaches_forget_ptsTo (sp + 0xe20#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_))))
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  have hm_ch :
      (ptsTo (sp + 0x590#64) .full (leBytes64 w0) ∗ ptsTo (sp + 0x598#64) .full (leBytes128 (word128OfBytesLE bs80 0)) ∗
       ptsTo (sp + 0x5a8#64) .full (leBytes128 (word128OfBytesLE bs80 16)) ∗ ptsTo (sp + 0x5b8#64) .full (leBytes128 (word128OfBytesLE bs80 32)) ∗
       ptsTo (sp + 0x5c8#64) .full (leBytes128 (word128OfBytesLE bs80 48)) ∗ ptsTo (sp + 0x5d8#64) .full (leBytes128 (word128OfBytesLE bs80 64)) ∗ Hch) ⊢
      ChainOwn m.Block (sp + 0x590#64) .full ch0 := by
    have m5 := merge_5x16_eq (sp + 0x598#64) hbs80; simp only [BitVec.add_assoc] at m5
    have hdst := hpackCh (sp + 0x590#64) (by dsimp [sp]; bv_omega)
    rw [show (sp + 0x590#64) + 8#64 = sp + 0x598#64 by bv_omega] at hdst
    change (ptsToU64 (sp + 0x590#64) .full w0 ∗ _) ⊢ _; exact Entails.trans (by sep_rw [Entails.of_eq m5]; sep_perm) hdst
  have h5e8 : (ptsToUninit (sp + 0x5e8#64) (0xde0 - 0x5e8) ∗ ptsToUninit (sp + 0xde0#64) 16 ∗ ptsToUninit (sp + 0xdf0#64) 16 ∗
      ptsToUninit (sp + 0xe00#64) 16 ∗ ptsToUninit (sp + 0xe10#64) 16 ∗ ptsToUninit (sp + 0xe20#64) 16 ∗
      ptsToUninit (sp + 0xe30#64) (0x1bc0 - 0xe30)) = ptsToUninit (sp + 0x5e8#64) (0x1bc0 - 0x5e8) := by
    symm; rw [show (0x1bc0 - 0x5e8 : Nat) = (0xde0 - 0x5e8) + (16 + (16 + (16 + (16 + (16 + (0x1bc0 - 0xe30)))))) from rfl]
    (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre ?_ (hk rbOut rfl rfl (by dsimp [rbOut]; exact hx22) (by dsimp [rbOut]; exact hx26)
    rfl (by dsimp [rbOut]; exact hx28) (by dsimp [rbOut]; exact hx29) rfl (cset_eq_x21_or_x20 rJ.x21))
  dsimp only [rbOut] at *; simp only [hq0, hq1, hq2, hq3]
  dsimp only [sp] at hm_ch h5e8 ⊢; sep_rw [hm_ch, Entails.of_eq h5e8]; sep_perm

set_option maxHeartbeats 350000 in
theorem weak_0c84_to_0d60 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets}
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B) (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    {calleeStack pa sa : Nat} {rb0 rb1 : MachineRegs} {stPb : PqRatchetState} {cPb : ChainPB} {ch0 : Chain}
    {esBs16 : List (BitVec 8)} {epoch : BitVec 64} {optKey : Option EpochSecret} {abortPre : SepProp}
    (hsp_eq : rb1.sp = rb0.sp - 0x1f80#64) (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hfp_sn : 256 + m.freeStackNeed ≤ calleeStack)
    (hx22 : rb1.x22 = epoch) (hx25 : rb1.x25 = (rb0.sp - 0x1f80#64) + 0x550#64) (hx26 : rb1.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx28 : rb1.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64) (hx29 : rb1.x29 = rb0.sp - 0x60#64)
    (hch_some : stPb.chain = some cPb) (hfp : Chain.fromPb cPb = .ok ch0)
    (hk : ∀ rbOut : MachineRegs,
      let sp := rb0.sp - 0x1f80#64
      rbOut.sp = sp → rbOut.x21 = rb1.x21 → rbOut.x22 = epoch → rbOut.x26 = sp + 0x1260#64 →
      rbOut.x27 = rb1.x27 → rbOut.x28 = sp + 0x1060#64 → rbOut.x29 = rb0.sp - 0x60#64 →
      rbOut.pstate = Carbon.addPState rbOut.x21 1#64 → (rbOut.x21 = vecNoneNicheWord ∨ rbOut.x20 = 0#64) →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0d60#64)
        (ctx ∗ regsOwn rbOut ∗ StackBelow sp calleeStack ∗
         ptsToUninit (sp + 0xb0#64) (0x590 - 0xb0) ∗ ChainOwn m.Block (sp + 0x590#64) .full ch0 ∗
         ptsToUninit (sp + 0x5e8#64) (0x1bc0 - 0x5e8) ∗ ptsTo (sp + 0x1bc0#64) .full esBs16 ∗
         OptEsMovedRest m.Block rbOut.x21 rbOut.x27 esBs16 optKey ∗
         ptsToUninit (sp + 0x1bd0#64) (0x1f20 - 0x1bd0) ∗ m.Heap pa sa ∗ abortPre ∗
         (OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗ ptsToUninit (sp + 0x60#64) 80))
        (fun _ => ⌜False⌝)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c84#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow sp calleeStack ∗
       OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
       OptChainPBOwn m.Block (sp + 0x60#64) .full stPb.chain ∗
       ptsToUninit (sp + 0xb0#64) (0x1bc0 - 0xb0) ∗
       ptsTo (sp + 0x1bc0#64) .full esBs16 ∗ OptEsMovedRest m.Block rb1.x21 rb1.x27 esBs16 optKey ∗
       ptsToUninit (sp + 0x1bd0#64) (0x1f20 - 0x1bd0) ∗ m.Heap pa sa ∗ abortPre) (fun _ => ⌜False⌝) := by
  intro sp; have hcode := ctx_spqr_send_code hctx
  have hven34 := shiftAtomPl_no_veneers (parentId := spqrSendCoinsAtom.id)
    (subId := chainSub0c80Atom.id) (startOff := 0x0c80) hpl.no_veneers chainSub0c80Atom.id 0x34
  let plSub := shiftAtomPl pl spqrSendCoinsAtom.id chainSub0c80Atom.id 0x0c80
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have h1260_bnd : (sp + 0x1260#64).toNat + 0x58 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  rw [hch_some]
  refine reaches_entails_at (OptChainPBOwn m.Block (sp + 0x60#64) .full (some cPb)) _
    (by sep_frame; exact Entails.rfl) (relocatable_optChainPBOwn m.Block (some cPb) (sp + 0x60#64) (by dsimp [sp]; bv_omega)) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bsCpb => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun Hcpb => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hbsCpb80, hpackCpb⟩ => ?_
  have hsplit_b0 : ptsToUninit (sp + 0xb0#64) (0x1bc0 - 0xb0) =
      (ptsToUninit (sp + 0xb0#64) (0x590 - 0xb0) ∗ ptsToUninit (sp + 0x590#64) 16 ∗ ptsToUninit (sp + 0x5a0#64) 16 ∗
       ptsToUninit (sp + 0x5b0#64) 16 ∗ ptsToUninit (sp + 0x5c0#64) 16 ∗ ptsToUninit (sp + 0x5d0#64) 16 ∗
       ptsToUninit (sp + 0x5e0#64) (0x1060 - 0x5e0) ∗ ptsToUninit (sp + 0x1060#64) 16 ∗ ptsToUninit (sp + 0x1070#64) 8 ∗
       ptsToUninit (sp + 0x1078#64) (0x1260 - 0x1078) ∗ ptsToUninit (sp + 0x1260#64) 0x58 ∗ ptsToUninit (sp + 0x12b8#64) (0x1bc0 - 0x12b8)) := by
    rw [show (0x1bc0 - 0xb0 : Nat) = (0x590 - 0xb0) + (16 + (16 + (16 + (16 + (16 + ((0x1060 - 0x5e0) + (16 + (8 + ((0x1260 - 0x1078) + (0x58 + (0x1bc0 - 0x12b8))))))))))) from rfl]
    (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  rw [split_80_into_5x16 (sp + 0x60#64) hbsCpb80, hsplit_b0, regsOwn_set_sp rb1 sp hsp_eq]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  refine reaches_with_subAtom chainSub0c80Atom 0x0c80 0x04 hcode chainSub0c80Atom_ok rfl fun _ => ?_
  sym_steps to 0x34
  have hm590 :
      (ptsTo (sp + 0x590#64) .full (leBytes128 (word128OfBytesLE bsCpb 0)) ∗
       ptsTo (sp + 0x5a0#64) .full (leBytes128 (word128OfBytesLE bsCpb 16)) ∗
       ptsTo (sp + 0x5b0#64) .full (leBytes128 (word128OfBytesLE bsCpb 32)) ∗
       ptsTo (sp + 0x5c0#64) .full (leBytes128 (word128OfBytesLE bsCpb 48)) ∗
       ptsTo (sp + 0x5d0#64) .full (leBytes128 (word128OfBytesLE bsCpb 64)) ∗ Hcpb) ⊢
      ChainPBOwn m.Block (sp + 0x590#64) .full cPb := by
    have m5 := merge_5x16_eq (sp + 0x590#64) hbsCpb80; simp only [BitVec.add_assoc] at m5
    exact Entails.trans (by sep_rw [Entails.of_eq m5]; sep_perm) (hpackCpb (sp + 0x590#64) (by dsimp [sp]; bv_omega))
  refine reaches_entails_at _ _ (by sep_frame; exact Entails.rfl) hm590 ?_
  refine reaches_forget_ptsTo (sp + 0x60#64) 16 (by sep_frame; exact Entails.rfl) (by simp)
    (reaches_forget_ptsTo (sp + 0x70#64) 16 (by sep_frame; exact Entails.rfl) (by simp)
    (reaches_forget_ptsTo (sp + 0x80#64) 16 (by sep_frame; exact Entails.rfl) (by simp)
    (reaches_forget_ptsTo (sp + 0x90#64) 16 (by sep_frame; exact Entails.rfl) (by simp)
    (reaches_forget_ptsTo (sp + 0xa0#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_))))
  have hm60 : (ptsToUninit (sp + 0x60#64) 16 ∗ ptsToUninit (sp + 0x70#64) 16 ∗ ptsToUninit (sp + 0x80#64) 16 ∗
      ptsToUninit (sp + 0x90#64) 16 ∗ ptsToUninit (sp + 0xa0#64) 16) = ptsToUninit (sp + 0x60#64) 80 := by
    symm; rw [show (80 : Nat) = 16 + (16 + (16 + (16 + 16))) from rfl]
    (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  refine reaches_entails_at _ _ (by sep_frame; exact Entails.rfl) (Entails.of_eq hm60) ?_
  refine reaches_to_subCtx (CodeAtomLoaded chainSub0c80Atom plSub) ctx
    (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
  sym_call (liftSymOk chainSub0c80Atom 0x0c80 (deps.chain_from_pb_ok (sp + 0x590#64) (sp + 0x1260#64) cPb pa sa))
  sym_bind_regs rFp
  rw [regsOwn_set_sp_x25_x26 rFp sp (sp + 0x550#64) (sp + 0x1260#64) (by dsimp [rFp]) (by dsimp [rFp]; exact hx25) (by dsimp [rFp]; exact hx26)]
  rw [hfp]; dsimp only [ChainResultOwn]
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
  have hsplit_cd4 : (ptsToUninit (sp + 0xb0#64) (0x590 - 0xb0) ∗ ptsToUninit (sp + 0x590#64) 80 ∗ ptsToUninit (sp + 0x5e0#64) (0x1060 - 0x5e0)) =
      (ptsToUninit (sp + 0xb0#64) (0xd40 - 0xb0) ∗ ptsToUninit (sp + 0xd40#64) 16 ∗ ptsToUninit (sp + 0xd50#64) 8 ∗
       ptsToUninit (sp + 0xd58#64) 16 ∗ ptsToUninit (sp + 0xd68#64) 16 ∗ ptsToUninit (sp + 0xd78#64) 16 ∗ ptsToUninit (sp + 0xd88#64) 8 ∗
       ptsToUninit (sp + 0xd90#64) (0xe20 - 0xd90) ∗ ptsToUninit (sp + 0xe20#64) 16 ∗ ptsToUninit (sp + 0xe30#64) (0x1060 - 0xe30)) := by
    trans ptsToUninit (sp + 0xb0#64) (0x1060 - 0xb0)
    · symm; rw [show (0x1060 - 0xb0 : Nat) = (0x590 - 0xb0) + (80 + (0x1060 - 0x5e0)) from rfl]
      (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
    · rw [show (0x1060 - 0xb0 : Nat) = (0xd40 - 0xb0) + (16 + (8 + (16 + (16 + (16 + (8 + ((0xe20 - 0xd90) + (16 + (0x1060 - 0xe30))))))))) from rfl]
      (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  refine reaches_sub_entails (CodeAtomLoaded chainSub0c80Atom plSub) ctx
    (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
    (Entails.of_eq hsplit_cd4) ?_
  refine reaches_to_subCtx (CodeAtomLoaded chainSub0c80Atom plSub) ctx
    (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x50; sym_branch hbeq
  · exfalso; exact hw0_ne ((add_one_eq_zero_iff_niche w0).mp (by simpa using hbeq))
  · sym_steps to 0x80
    have h56_eq :
        (ptsTo (sp + 0xd58#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice ((bs80.drop 24).take 16) 0 16) 0)) ∗
         ptsTo (sp + 0xd68#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice ((bs80.drop 40).take 16) 0 16) 0)) ∗
         ptsTo (sp + 0xd78#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice ((bs80.drop 56).take 16) 0 16) 0)) ∗
         ptsTo (sp + 0xd88#64) .full (leBytes64 (word64OfBytesLE (Carbon.Pure.readSlice (bs80.drop 72) 0 8) 0))) =
        (ptsTo (sp + 0xd58#64) .full ((bs80.drop 24).take 8) ∗ ptsTo (sp + 0xd60#64) .full ((bs80.drop 32).take 16) ∗
         ptsTo (sp + 0xd70#64) .full ((bs80.drop 48).take 16) ∗ ptsTo (sp + 0xd80#64) .full (bs80.drop 64)) := by
      rw [leBytes128_readSlice_exact (by simp [hbs80]), leBytes128_readSlice_exact (by simp [hbs80]),
          leBytes128_readSlice_exact (by simp [hbs80]), leBytes64_readSlice_exact (by simp [hbs80])]
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using reshuffle_56_at (sp + 0xd58#64) hbs80
    refine reaches_sub_entails (CodeAtomLoaded chainSub0c80Atom plSub) ctx
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) (Entails.of_eq h56_eq) ?_
    refine reaches_to_subCtx (CodeAtomLoaded chainSub0c80Atom plSub) ctx
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x98
    have hd50_merge :
        (ptsTo (sp + 0xd50#64) .full (leBytes64 (word64OfBytesLE (Carbon.Pure.readSlice ((bs80.drop 16).take 8) 0 8) 0)) ∗
         ptsTo (sp + 0xd58#64) .full ((bs80.drop 24).take 8)) = ptsTo (sp + 0xd50#64) .full ((bs80.drop 16).take 16) := by
      rw [leBytes64_readSlice_exact (by simp [hbs80])]
      have hc : (bs80.drop 16).take 16 = (bs80.drop 16).take 8 ++ (bs80.drop 24).take 8 := by
        (conv_lhs => rw [← List.take_append_drop 8 ((bs80.drop 16).take 16)])
        rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop]
      rw [hc]
      have ha := (ptsTo_append (addr := sp + 0xd50#64) (dq := .full) (bs1 := (bs80.drop 16).take 8) (bs2 := (bs80.drop 24).take 8) (by simp [hbs80])).symm
      rwa [show ((bs80.drop 16).take 8).length = 8 by simp [hbs80], show (sp + 0xd50#64) + 8#64 = sp + 0xd58#64 by bv_omega] at ha
    refine reaches_sub_entails (CodeAtomLoaded chainSub0c80Atom plSub) ctx
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) (Entails.of_eq hd50_merge) ?_
    refine reaches_to_subCtx (CodeAtomLoaded chainSub0c80Atom plSub) ctx
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x9c
    refine reaches_exit_sub chainSub0c80Atom 0x0c80 ctx 0x0d1c#64
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
      (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
    sym_bind_regs rJ
    refine reaches_forget_ptsTo (sp + 0xd40#64) 16 (by sep_frame; exact Entails.rfl) (by simp)
      (reaches_forget_ptsTo (sp + 0xd50#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
      (reaches_forget_ptsTo (sp + 0xd60#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
      (reaches_forget_ptsTo (sp + 0xd70#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
      (reaches_forget_ptsTo (sp + 0xd80#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
      (reaches_forget_ptsTo (sp + 0x1060#64) 16 (by sep_frame; exact Entails.rfl) (by simp)
      (reaches_forget_ptsTo (sp + 0x1070#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_))))))
    refine reaches_forget_u64 (sp + 0x1260#64) w0 (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo (sp + 0x1268#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
      (reaches_forget_ptsTo (sp + 0x1278#64) 8 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
      (reaches_forget_ptsTo (sp + 0x1280#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
      (reaches_forget_ptsTo (sp + 0x1290#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
      (reaches_forget_ptsTo (sp + 0x12a0#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
      (reaches_forget_ptsTo (sp + 0x12b0#64) 8 (by sep_frame; exact Entails.rfl) (by simp [hbs80]) ?_))))))
    have hm_lo : ptsToUninit (sp + 0xb0#64) (0xe20 - 0xb0) =
        (ptsToUninit (sp + 0xb0#64) (0xd40 - 0xb0) ∗ ptsToUninit (sp + 0xd40#64) 16 ∗ ptsToUninit (sp + 0xd50#64) 16 ∗
         ptsToUninit (sp + 0xd60#64) 16 ∗ ptsToUninit (sp + 0xd70#64) 16 ∗ ptsToUninit (sp + 0xd80#64) 16 ∗
         ptsToUninit (sp + 0xd90#64) (0xe20 - 0xd90)) := by
      rw [show (0xe20 - 0xb0 : Nat) = (0xd40 - 0xb0) + (16 + (16 + (16 + (16 + (16 + (0xe20 - 0xd90)))))) from rfl]
      (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
    have hm_hi : ptsToUninit (sp + 0xe30#64) (0x1bc0 - 0xe30) =
        (ptsToUninit (sp + 0xe30#64) (0x1060 - 0xe30) ∗ ptsToUninit (sp + 0x1060#64) 16 ∗ ptsToUninit (sp + 0x1070#64) 8 ∗
         ptsToUninit (sp + 0x1078#64) (0x1260 - 0x1078) ∗ ptsToUninit (sp + 0x1260#64) 8 ∗ ptsToUninit (sp + 0x1268#64) 16 ∗
         ptsToUninit (sp + 0x1278#64) 8 ∗ ptsToUninit (sp + 0x1280#64) 16 ∗ ptsToUninit (sp + 0x1290#64) 16 ∗
         ptsToUninit (sp + 0x12a0#64) 16 ∗ ptsToUninit (sp + 0x12b0#64) 8 ∗ ptsToUninit (sp + 0x12b8#64) (0x1bc0 - 0x12b8)) := by
      rw [show (0x1bc0 - 0xe30 : Nat) = (0x1060 - 0xe30) + (16 + (8 + ((0x1260 - 0x1078) + (8 + (16 + (8 + (16 + (16 + (16 + (8 + (0x1bc0 - 0x12b8))))))))))) from rfl]
      (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
    have he20_eq : leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice (bs80.drop 64) 0 16) 0) =
        leBytes128 (word128OfBytesLE bs80 64) := by
      rw [leBytes128_readSlice_exact (by simp [hbs80]), Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.take_of_length_le (by simp [hbs80])]
    have hq0J : leBytes128 rJ.simd.v0 = leBytes128 (word128OfBytesLE bs80 0) := by dsimp [rJ]; simpa using leBytes128_readSlice_drop_eq 0 (by omega)
    have hq1J : leBytes128 rJ.simd.v1 = leBytes128 (word128OfBytesLE bs80 16) := by dsimp [rJ]; exact leBytes128_readSlice_drop_eq 16 (by omega)
    have hq3J : leBytes128 rJ.simd.v3 = leBytes128 (word128OfBytesLE bs80 32) := by dsimp [rJ]; exact leBytes128_readSlice_drop_eq 32 (by omega)
    have hq2J : leBytes128 rJ.simd.v2 = leBytes128 (word128OfBytesLE bs80 48) := by dsimp [rJ]; exact leBytes128_readSlice_drop_eq 48 (by omega)
    rw [he20_eq]
    have hx21J : rJ.x21 = rb1.x21 := rfl
    have hx27J : rJ.x27 = rb1.x27 := rfl
    refine Reaches.mono_pre ?_
      (weak_0d1c_to_0d60 (rJ := rJ) (pa0 := pa) (sa0 := sa) hctx rfl hsp0_al hsp0_bnd
        (by dsimp [rJ, rFp]; exact hx22) rfl rfl (by dsimp [rJ, rFp]; exact hx28) (by dsimp [rJ, rFp]; exact hx29)
        rfl hbs80 hq0J hq1J hq3J hq2J hpackCh hk)
    dsimp only [rJ, rFp, sp] at hm_lo hm_hi ⊢; rw [hm_lo, hm_hi, hx21J, hx27J]; sep_perm


end LibsignalBinary.Proofs.Cli.SpqrSend1c
