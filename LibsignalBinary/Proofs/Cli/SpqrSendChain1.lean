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
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendChainPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendChainLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates
import LibsignalBinary.Proofs.Cli.SpqrSendDropBase
import LibsignalBinary.Proofs.Cli.SpqrSendChainCleanup

/-!
# SPQR `spqr::send::<Coins>` Chain Stage 1a: Entry Relocation & `SendChainAt0d60` (`0x0c00..0x0c80`)

Defines the `0x0d60` join cut-point (`SendChainAt0d60`) and proves `step_reloc_0c00_to_0c80_ok`
(`0x0c00..0x0c80`) of `spqrSendCoinsAtom` in [LibsignalBinary](../../../README.md),
relocating `StatesOwn` (`928` B)
to `sp + 0x190`, `esBs16` (`16` B) to `sp + 0x1bc0`, and `MessageOwn` (`48` B) to `sp + 0x1d70`, and
peeking `x23 = [sp + 0x60]`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendChain1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_append emp_sepConj sepConj_emp sepConj_assoc sepConj_comm
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open Carbon.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem EpochSecret Chain ChainPB PqRatchetState
  V1Send spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith
  pqRatchetStateToPb sendAfterStates send
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  spqrSendCoinsAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  ChainOwn ChainPBOwn OptChainPBOwn OptVersionNegotiationPBOwn MessageOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (StatesOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (
  coinsTapePad spqrSendTapeAfter optAllocPhysCost optAllocSlotsCost
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  CliSpqrSendBudgets spqrSendNextPtrAfter
)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (
  statesTagWord StatesBodyOwn relocatable_statesBodyOwn statesOwn_iff_tag_and_body
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (
  reaches_forget_ptsTo reaches_merge_uninit reaches_forget_u64
)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (
  SimdCalleeSaved SavedCalleeRegsOwn ChainSlotAt0x60 SendChainAt0c00
)
open LibsignalBinary.Proofs.Cli.SpqrSendChainPure (
  Chain0Reached sendAfterStates_no_panic_of_fst sendAfterChain0Cost ofNat64_ne_niche
)
open LibsignalBinary.Proofs.Cli.SpqrSendChainLayout (
  ctx_spqr_send_code memcpy_uninit_ctx_ok
  leBytes64_word64_exact leBytes128_word128_exact
  OptEsMovedRest reaches_unpack_optEsSlot reaches_unpack_msgSlot
)
open LibsignalBinary.Proofs.Cli.SpqrSendChainCleanup (
  reaches_pull reaches_to_ctx_regs reaches_entails_at simdCalleeSaved_step
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  checkSubCodeAtom shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_no_veneers
  liftSymOk reaches_with_subAtom exit_subAtom
)

attribute [local irreducible]
  CliSpqrSendLoadedCtx coinsTapePad spqrSendTapeAfter spqrSendNextPtrAfter
  send sendAfterStates pqRatchetStateToPb
set_option maxRecDepth 100000

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

theorem reaches_split_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToUninit addr (m + n) ∗ R)
    (hk : Reaches onExit pc ((ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (by rw [Carbon.ptsToUninit_add h]; exact Entails.rfl)) hk

/-! ## 1. Cut-Point at `0x0d60` (`SendChainAt0d60`) & Pure Slice Helpers -/

/-- Cut-point at `0x0d60` (`b.eq 0x0d84` on `pstate = addPState rb.x21 1#64`): both `Chain::from_pb`
(`stPb.chain = some cPb`) and `chain_from_version_negotiation` (`stPb.chain = none`, `0 <s minVersion`)
converge here with `ChainOwn ... ch0` at `sp + 0x590..0x5e8` and `Chain0Reached F stPb ch0`. -/
@[expose] def SendChainAt0d60 (pl : LinkPlacement) (F : ShaCompress) (K : MlKem)
    (B : CliSpqrSendBudgets) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape esBs16 : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed calleeStack : Nat)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState)
    (sOut : V1Send spqrPolyApi (spqrAuthApi F)) (ch0 : Chain) : SepProp :=
  let sp := rb0.sp - 0x1f80#64
  let padded := coinsTapePad tape
  let tailPhys := B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed
  let tailSlots := B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed
  let remPhys := sendAfterChain0Cost F B.chainAddEpochPhys B.chainSendKeyPhys optAllocPhysCost
    tailPhys sOut ch0
  let remSlots := sendAfterChain0Cost F B.chainAddEpochSlots B.chainSendKeySlots optAllocSlotsCost
    tailSlots sOut ch0
  ∃ₛ pa0 sa0 : Nat,
    ⌜rb.sp = sp ∧ rb0.sp.toNat % 16 = 0 ∧ 0x1f80 + calleeStack ≤ rb0.sp.toNat ∧
      SimdCalleeSaved rb0 rb ∧
      rb.x19 = sretPtr ∧ rb.x22 = sOut.msg.epoch ∧
      rb.x26 = sp + 0x1260#64 ∧ rb.x28 = sp + 0x1060#64 ∧ rb.x29 = rb0.sp - 0x60#64 ∧
      rb.pstate = Carbon.addPState rb.x21 1#64 ∧
      (rb.x21 = vecNoneNicheWord ∨ rb.x20 = 0#64) ∧
      esBs16.length = 16 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x48 ≤ 2 ^ 64 ∧
      Chain0Reached F stPb ch0 ∧
      112 * (ch0.links.length + 1) ≤ MAX_MALLOC_REQ ∧
      (send (spqrDeps F K) (spqrHkdfWith F) stateBs padded).1 =
        sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
          sOut.msg sOut.key sOut.state ∧
      (∀ p, sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
        sOut.msg sOut.key sOut.state ≠ .error (.panic p)) ∧
      remPhys ≤ pa0 ∧ remSlots ≤ sa0 ∧
      physAvail - physNeed ≤ pa0 - remPhys ∧
      slotsAvail - slotsNeed ≤ sa0 - remSlots⌝ ∗
    regsOwn rb ∗
    StackBelow sp calleeStack ∗
    ptsToUninit sp 0x30 ∗
    OptVersionNegotiationPBOwn block (sp + 0x30#64) .full stPb.versionNegotiation ∗
    ChainSlotAt0x60 block sp rb.x23 ∗
    ptsToUninit (sp + 0xb0#64) 0xe0 ∗
    StatesOwn block (sp + 0x190#64) .full sOut.state ∗
    ptsToUninit (sp + 0x530#64) 0x60 ∗
    ChainOwn block (sp + 0x590#64) .full ch0 ∗
    ptsToUninit (sp + 0x5e8#64) (0x1bc0 - 0x5e8) ∗
    ptsTo (sp + 0x1bc0#64) .full esBs16 ∗
    OptEsMovedRest block rb.x21 rb.x27 esBs16 sOut.key ∗
    ptsToUninit (sp + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗
    MessageOwn (sp + 0x1d70#64) .full sOut.msg ∗
    ptsToUninit (sp + 0x1da0#64) (0x1f20 - 0x1da0) ∗
    SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
    ptsToUninit sretPtr 0x48 ∗
    RustVecU8Own block stateHdrPtr dqState stateBs ∗
    CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
      (spqrSendTapeAfter F K stateBs tape) ∗
    heap pa0 sa0

/-! ## 1. Cut-Point at `0x0d60` (`SendChainAt0d60`) -/

private theorem reaches_peek_optChain_word0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (opt : Option ChainPB)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptChainPBOwn block p .full opt ∗ R)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      (w = vecNoneNicheWord ↔ opt = none) →
      (ptsToU64 p .full w ∗ rest ⊢ OptChainPBOwn block p .full opt) →
      Reaches onExit pc ((ptsToU64 p .full w ∗ rest) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  cases opt with
  | none =>
    dsimp only [OptChainPBOwn]
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun tail => ?_
    rw [sepConj_assoc]; refine Reaches.pure_left fun hbd => ?_
    refine Reaches.mono_pre (by sep_perm) (hk vecNoneNicheWord (ptsTo (p + 8#64) .full tail)
      ⟨fun _ => rfl, fun _ => rfl⟩ ?_)
    refine Entails.trans ?_ (sepExists_intro _ tail)
    exact pure_sepConj_intro_left hbd Entails.rfl
  | some pb =>
    dsimp only [OptChainPBOwn]; unfold ChainPBOwn
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun cap => ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bufPtr => ?_
    rw [sepConj_assoc]; refine Reaches.pure_left fun hbd => ?_
    have hne : BitVec.ofNat 64 cap ≠ vecNoneNicheWord := ofNat64_ne_niche (by omega)
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) (hk (BitVec.ofNat 64 cap) _
      ⟨fun h => False.elim (hne h), fun h => by cases h⟩ ?_)
    dsimp only [OptChainPBOwn]; unfold ChainPBOwn
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    exact pure_sepConj_intro_left hbd (by sep_perm)

/-! ## 2. Stage 1a: Entry Relocation (`0x0c00..0x0c80`) -/

private theorem split_uninit_b0 (sp : BitVec 64) :
    ptsToUninit (sp + 0xb0#64) (0x550 - 0xb0) =
      (ptsToUninit (sp + 0xb0#64) 0xe0 ∗ ptsToUninit (sp + 0x190#64) 8 ∗
       ptsToUninit (sp + 0x198#64) 16 ∗ ptsToUninit (sp + 0x1a8#64) 8 ∗
       ptsToUninit (sp + 0x1b0#64) 0x380 ∗ ptsToUninit (sp + 0x530#64) 16 ∗
       ptsToUninit (sp + 0x540#64) 8 ∗ ptsToUninit (sp + 0x548#64) 8) := by
  rw [show (0x550 - 0xb0 : Nat) = 0xe0 + (8 + (16 + (8 + (0x380 + (16 + (8 + 8)))))) from rfl,
      Carbon.ptsToUninit_add (by decide), Carbon.ptsToUninit_add (by decide),
      Carbon.ptsToUninit_add (by decide), Carbon.ptsToUninit_add (by decide),
      Carbon.ptsToUninit_add (by decide), Carbon.ptsToUninit_add (by decide),
      Carbon.ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem split_uninit_928 (sp : BitVec 64) :
    ptsToUninit (sp + 0x928#64) (0x1f20 - 0x928) =
      (ptsToUninit (sp + 0x928#64) (0x1bc0 - 0x928) ∗ ptsToUninit (sp + 0x1bc0#64) 16 ∗
       ptsToUninit (sp + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ ptsToUninit (sp + 0x1d70#64) 8 ∗
       ptsToUninit (sp + 0x1d78#64) 1 ∗ ptsToUninit (sp + 0x1d79#64) 1 ∗
       ptsToUninit (sp + 0x1d7a#64) 16 ∗ ptsToUninit (sp + 0x1d8a#64) 16 ∗
       ptsToUninit (sp + 0x1d9a#64) 6 ∗ ptsToUninit (sp + 0x1da0#64) (0x1f20 - 0x1da0)) := by
  rw [show (0x1f20 - 0x928 : Nat) = (0x1bc0 - 0x928) + (16 + ((0x1d70 - 0x1bd0) +
        (8 + (1 + (1 + (16 + (16 + (6 + (0x1f20 - 0x1da0))))))))) from rfl,
      Carbon.ptsToUninit_add (by decide), Carbon.ptsToUninit_add (by decide),
      Carbon.ptsToUninit_add (by decide), Carbon.ptsToUninit_add (by decide),
      Carbon.ptsToUninit_add (by decide), Carbon.ptsToUninit_add (by decide),
      Carbon.ptsToUninit_add (by decide), Carbon.ptsToUninit_add (by decide),
      Carbon.ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem merge_uninit_530 (sp : BitVec 64) :
    (ptsToUninit (sp + 0x530#64) 16 ∗ ptsToUninit (sp + 0x540#64) 8 ∗
     ptsToUninit (sp + 0x548#64) 8 ∗ ptsToUninit (sp + 0x550#64) 38 ∗
     ptsToUninit (sp + 0x576#64) 10 ∗ ptsToUninit (sp + 0x580#64) 16 ∗
     ptsToUninit (sp + 0x590#64) 16 ∗ ptsToUninit (sp + 0x5a0#64) 8 ∗
     ptsToUninit (sp + 0x5a8#64) 0x380 ∗ ptsToUninit (sp + 0x928#64) (0x1bc0 - 0x928)) =
    ptsToUninit (sp + 0x530#64) (0x1bc0 - 0x530) := by
  symm
  rw [show (0x1bc0 - 0x530 : Nat) = 16 + (8 + (8 + (38 + (10 + (16 + (16 + (8 +
        (0x380 + (0x1bc0 - 0x928))))))))) from rfl,
      Carbon.ptsToUninit_add (by decide), Carbon.ptsToUninit_add (by decide),
      Carbon.ptsToUninit_add (by decide), Carbon.ptsToUninit_add (by decide),
      Carbon.ptsToUninit_add (by decide), Carbon.ptsToUninit_add (by decide),
      Carbon.ptsToUninit_add (by decide), Carbon.ptsToUninit_add (by decide),
      Carbon.ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc]; rfl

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

private theorem chainSub0c00Atom_ok :
    checkSubCodeAtom spqrSendCoinsAtom chainSub0c00Atom 0x0c00 = true := by decide

theorem reaches_to_subCtx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (ca ctx : SepProp) {rb : MachineRegs} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ca ∗ (ctx ∗ (regsOwn rb ∗ R)))
    (hk : Reaches onExit pc ((ca ∗ ctx) ∗ (regsOwn rb ∗ R)) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (by rw [← sepConj_assoc]; exact Entails.rfl)) hk

theorem reaches_exit_sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {P rest : SepProp} {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff : Nat) (ctx : SepProp) {pcSub : BitVec 64} (targetOff : BitVec 64)
    (hperm : P ⊢ CodeAtomLoaded subAtom (shiftAtomPl pl spqrSendCoinsAtom.id subAtom.id startOff) ∗ (ctx ∗ rest))
    (hpc : pcSub = pl.atomAddr spqrSendCoinsAtom.id + targetOff)
    (hk : Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + targetOff) (ctx ∗ rest) post) :
    Reaches onExit pcSub P post := by
  rw [hpc]; exact Reaches.mono_pre (Entails.trans hperm (Carbon.sepConj_elim_right _ _)) hk

set_option maxHeartbeats 400000 in
/-- Executes `0x0c00..0x0c80` from `SendChainAt0c00`: relocates `StatesOwn` (`928` B) to `sp + 0x190`,
copies `esBs16` (`16` B) to `sp + 0x1bc0`, packs `MessageOwn` (`48` B) at `sp + 0x1d70`, loads
`x23 = [sp + 0x60]`, and lands at `0x0c80: b.eq 0x0df4`. -/
theorem step_reloc_0c00_to_0c80_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    {sretPtr stateHdrPtr nextPtr : BitVec 64} {dqState dqTape : Dfrac}
    {stateBs tape : List (BitVec 8)}
    {physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack : Nat}
    {rb0 rb : MachineRegs} {stPb : PqRatchetState}
    {sOut : V1Send spqrPolyApi (spqrAuthApi F)} {post : BitVec 64 → SepProp}
    (hk : ∀ (rb1 : MachineRegs) (esBs16 : List (BitVec 8)) (physMid slotsMid : Nat),
      let sp := rb0.sp - 0x1f80#64
      let padded := coinsTapePad tape
      rb1.sp = sp →
      rb0.sp.toNat % 16 = 0 →
      0x1f80 + calleeStack ≤ rb0.sp.toNat →
      SimdCalleeSaved rb0 rb1 →
      rb1.x19 = sretPtr →
      rb1.x21 = rb.x21 →
      rb1.x22 = sOut.msg.epoch →
      rb1.x25 = sp + 0x550#64 →
      rb1.x26 = sp + 0x1260#64 →
      rb1.x27 = rb.x27 →
      rb1.x28 = sp + 0x1060#64 →
      rb1.x29 = rb0.sp - 0x60#64 →
      rb1.pstate = Carbon.addPState rb1.x23 1#64 →
      (rb1.x23 = vecNoneNicheWord ↔ stPb.chain = none) →
      esBs16.length = 16 →
      sretPtr.toNat % 8 = 0 → sretPtr.toNat + 0x48 ≤ 2 ^ 64 →
      (send (spqrDeps F K) (spqrHkdfWith F) stateBs padded).1 =
        sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
          sOut.msg sOut.key sOut.state →
      (∀ p, sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
        sOut.msg sOut.key sOut.state ≠ .error (.panic p)) →
      chainAndEncodePhys ≤ physMid → chainAndEncodeSlots ≤ slotsMid →
      physAvail - physNeed ≤ physMid - chainAndEncodePhys →
      slotsAvail - slotsNeed ≤ slotsMid - chainAndEncodeSlots →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c80#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow sp calleeStack ∗
          ptsToUninit sp 0x30 ∗
          OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
          OptChainPBOwn m.Block (sp + 0x60#64) .full stPb.chain ∗
          ptsToUninit (sp + 0xb0#64) 0xe0 ∗
          StatesOwn m.Block (sp + 0x190#64) .full sOut.state ∗
          ptsToUninit (sp + 0x530#64) (0x1bc0 - 0x530) ∗
          ptsTo (sp + 0x1bc0#64) .full esBs16 ∗
          OptEsMovedRest m.Block rb1.x21 rb1.x27 esBs16 sOut.key ∗
          ptsToUninit (sp + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗
          MessageOwn (sp + 0x1d70#64) .full sOut.msg ∗
          ptsToUninit (sp + 0x1da0#64) (0x1f20 - 0x1da0) ∗
          SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
          ptsToUninit sretPtr 0x48 ∗
          RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
          CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
            (spqrSendTapeAfter F K stateBs tape) ∗
          m.Heap physMid slotsMid) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64)
      (ctx ∗ SendChainAt0c00 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots
        calleeStack rb0 rb stPb sOut) post := by
  have hcode := ctx_spqr_send_code hctx
  have hven0c24 := shiftAtomPl_no_veneers
    (parentId := spqrSendCoinsAtom.id) (subId := chainSub0c00Atom.id) (startOff := 0x0c00)
    hpl.no_veneers chainSub0c00Atom.id 0x24
  dsimp only [SendChainAt0c00]
  rw [Carbon.sepExists_sepConj_right]; refine Reaches.exists_left fun physMid => ?_
  rw [Carbon.sepExists_sepConj_right]; refine Reaches.exists_left fun slotsMid => ?_
  rw [← sepConj_assoc, sepConj_comm ctx, sepConj_assoc]
  refine Reaches.pure_left fun ⟨hsp_eq, hsp0_al, hsp0_bnd, hsimd, hx19, hx25, hx26, hx28, hx29,
    hsret_al, hsret_bnd, hx20, heq_send, hnp_pure, hcp_le, hcs_le, hpa_rem, hsa_rem⟩ => ?_
  have hnp := sendAfterStates_no_panic_of_fst heq_send hnp_pure
  set sp := rb0.sp - 0x1f80#64
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  -- 1. Unpack `StatesBodyOwn` (`920` B at `sp + 0x590`), `OptEsSlotAt0c00`, `MsgSlotAt0c00`, & peek `[sp + 0x60]`
  refine reaches_entails_at (StatesBodyOwn m.Block (sp + 0x590#64) .full sOut.state) _
    (by sep_frame; exact Entails.rfl)
    (relocatable_statesBodyOwn m.Block sOut.state (sp + 0x590#64) (by bv_omega)) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bsSt => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun Hst => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hbsSt920, hpackStBody⟩ => ?_
  have hbsSt_split : ptsTo (sp + 0x590#64) .full bsSt =
      (ptsTo (sp + 0x590#64) .full (bsSt.take 16) ∗
       ptsTo (sp + 0x5a0#64) .full ((bsSt.drop 16).take 8) ∗
       ptsTo (sp + 0x5a8#64) .full (bsSt.drop 24)) := by
    have hs24 : bsSt = bsSt.take 24 ++ bsSt.drop 24 := (List.take_append_drop 24 _).symm
    have hs16 : bsSt.take 24 = bsSt.take 16 ++ (bsSt.drop 16).take 8 := by
      rw [← List.take_append_drop 16 (bsSt.take 24), List.take_take, Nat.min_eq_left (by omega),
        List.drop_take]
    conv_lhs => rw [hs24, hs16]
    have a1 := ptsTo_append (addr := sp + 0x590#64) (dq := .full)
      (bs1 := bsSt.take 16 ++ (bsSt.drop 16).take 8) (bs2 := bsSt.drop 24) (by simp [hbsSt920])
    rw [show (bsSt.take 16 ++ (bsSt.drop 16).take 8).length = 24 by simp [hbsSt920],
        show (sp + 0x590#64) + 24#64 = sp + 0x5a8#64 by bv_omega] at a1
    have a2 := ptsTo_append (addr := sp + 0x590#64) (dq := .full)
      (bs1 := bsSt.take 16) (bs2 := (bsSt.drop 16).take 8) (by simp [hbsSt920])
    rw [show (bsSt.take 16).length = 16 by simp [hbsSt920],
        show (sp + 0x590#64) + 16#64 = sp + 0x5a0#64 by bv_omega] at a2
    rw [a1, a2]; apply Entails.antisymm <;> sep_perm
  rw [hbsSt_split]
  refine reaches_unpack_optEsSlot m.Block sp rb.x21 rb.x27 sOut.key
    (by sep_frame; exact Entails.rfl) fun esBs16 hes16 => ?_
  refine reaches_unpack_msgSlot sp rb.x22 rb.x24 sOut.msg
    (by sep_frame; exact Entails.rfl) fun msgBs hx22 hmsg38 hpackMsg => ?_
  refine reaches_peek_optChain_word0 m.Block (sp + 0x60#64) stPb.chain
    (by sep_frame; exact Entails.rfl) fun w60 restCh hw60_iff hrepackCh => ?_
  -- 2. Split uninit workspace ranges `[0xb0..0x550)` and `[0x928..0x1f20)`
  rw [split_uninit_b0 sp, split_uninit_928 sp]
  -- 3. Step `0x0c00..0x0c24`, call `memcpy(sp + 0x1b0, sp + 0x5a8, 0x380)`, step `0x0c28..0x0c80`
  have hrb0 : regsOwn rb = regsOwn { rb with sp := sp, x20 := statesTagWord sOut.state, x25 := sp + 0x550#64 } := by
    congr 1; cases rb; dsimp only at hsp_eq hx20 hx25 ⊢; subst hsp_eq hx20 hx25; rfl
  rw [hrb0]
  have h550_bnd : (sp + 0x550#64).toNat + 38 ≤ 2 ^ 64 := by bv_omega
  have hbs24_len : (bsSt.drop 24).length = 0x380 := by simp [hbsSt920]
  have h1b0_bnd : (sp + 0x1b0#64).toNat + (bsSt.drop 24).length ≤ 2 ^ 64 := by rw [hbs24_len]; bv_omega
  have h5a8_bnd : (sp + 0x5a8#64).toNat + (bsSt.drop 24).length ≤ 2 ^ 64 := by rw [hbs24_len]; bv_omega
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  refine reaches_with_subAtom chainSub0c00Atom 0x0c00 0 hcode chainSub0c00Atom_ok rfl fun _ => ?_
  let plSub := shiftAtomPl pl spqrSendCoinsAtom.id chainSub0c00Atom.id 0x0c00
  sym_steps to 0x24
  sym_call (liftSymOk chainSub0c00Atom 0x0c00 (memcpy_uninit_ctx_ok hpl hrt_ctx .full (bsSt.drop 24)))
  have hcs_mc : Carbon.CalleeSavedPreserved _ _ := ‹_›
  sym_bind_regs rMc
  have hrMc_eq : regsOwn rMc = regsOwn { rMc with
      sp := sp, x20 := statesTagWord sOut.state, x25 := sp + 0x550#64 } := by congr 1
  rw [hrMc_eq]
  refine reaches_to_subCtx (CodeAtomLoaded chainSub0c00Atom plSub) ctx
    (by generalize CodeAtomLoaded chainSub0c00Atom plSub = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x60
  have hsplit16 : ptsTo (sp + 0x1d8a#64) .full
      (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice msgBs 16 16) 0)) =
      (ptsTo (sp + 0x1d8a#64) .full ((msgBs.drop 16).take 14) ∗
       ptsTo (sp + 0x1d98#64) .full ((msgBs.drop 30).take 2)) := by
    rw [leBytes128_word128_exact (by simp [Carbon.Pure.readSlice, hmsg38])]
    dsimp only [Carbon.Pure.readSlice]
    have hs14 : (msgBs.drop 16).take 16 = (msgBs.drop 16).take 14 ++ (msgBs.drop 30).take 2 := by
      rw [← List.take_append_drop 14 ((msgBs.drop 16).take 16), List.take_take,
          Nat.min_eq_left (by omega), List.drop_take, List.drop_drop]
    rw [hs14]
    have ha := ptsTo_append (addr := sp + 0x1d8a#64) (dq := .full)
      (bs1 := (msgBs.drop 16).take 14) (bs2 := (msgBs.drop 30).take 2) (by simp [hmsg38])
    rwa [show ((msgBs.drop 16).take 14).length = 14 by simp [hmsg38],
         show (sp + 0x1d8a#64) + 14#64 = sp + 0x1d98#64 by bv_omega] at ha
  rw [hsplit16]
  refine reaches_forget_ptsTo (sp + 0x1d98#64) 2 (by sep_frame; exact Entails.rfl) (by simp [hmsg38]) ?_
  refine reaches_merge_uninit (sp + 0x1d98#64) 2 6 (by decide)
    (by rw [show (sp + 0x1d98#64) + 2#64 = sp + 0x1d9a#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_to_subCtx (CodeAtomLoaded chainSub0c00Atom plSub) ctx
    (by generalize CodeAtomLoaded chainSub0c00Atom plSub = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x80
  refine reaches_exit_sub chainSub0c00Atom 0x0c00 ctx 0x0c80#64
    (by dsimp only [plSub]; generalize CodeAtomLoaded chainSub0c00Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
    (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
  sym_bind_regs rb1
  -- 4. Pack `StatesOwn` (`sp + 0x190`), `MessageOwn` (`sp + 0x1d70`), `OptChainPBOwn` (`sp + 0x60`), & reclaim `[0x530..0x1bc0)`
  have hq0_es : leBytes128 (word128OfBytesLE esBs16 0) = esBs16 := leBytes128_word128_exact hes16
  have hq0_st : leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice (bsSt.take 16) 0 16) 0) =
      bsSt.take 16 := by
    rw [leBytes128_word128_exact (by simp [Carbon.Pure.readSlice, hbsSt920])]
    simp [Carbon.Pure.readSlice]
  have hx8_st : leBytes64 (word64OfBytesLE (Carbon.Pure.readSlice ((bsSt.drop 16).take 8) 0 8) 0) =
      (bsSt.drop 16).take 8 := by
    rw [leBytes64_word64_exact (by simp [Carbon.Pure.readSlice, hbsSt920])]
    simp [Carbon.Pure.readSlice]
  have hmergeStDst :
      (ptsTo (sp + 0x190#64) .full (leBytes64 (statesTagWord sOut.state)) ∗
       ptsTo (sp + 0x198#64) .full (bsSt.take 16) ∗
       ptsTo (sp + 0x1a8#64) .full ((bsSt.drop 16).take 8) ∗
       ptsTo (sp + 0x1b0#64) .full (bsSt.drop 24) ∗ Hst) ⊢
      StatesOwn m.Block (sp + 0x190#64) .full sOut.state := by
    have a2 := ptsTo_append (addr := sp + 0x198#64) (dq := .full)
      (bs1 := bsSt.take 16) (bs2 := (bsSt.drop 16).take 8) (by simp [hbsSt920])
    rw [show (bsSt.take 16).length = 16 by simp [hbsSt920],
        show (sp + 0x198#64) + 16#64 = sp + 0x1a8#64 by bv_omega] at a2
    have a1 := ptsTo_append (addr := sp + 0x198#64) (dq := .full)
      (bs1 := bsSt.take 16 ++ (bsSt.drop 16).take 8) (bs2 := bsSt.drop 24) (by simp [hbsSt920])
    rw [show (bsSt.take 16 ++ (bsSt.drop 16).take 8).length = 24 by simp [hbsSt920],
        show (sp + 0x198#64) + 24#64 = sp + 0x1b0#64 by bv_omega] at a1
    have hcat : (bsSt.take 16 ++ (bsSt.drop 16).take 8) ++ bsSt.drop 24 = bsSt := by
      have hs16 : bsSt.take 24 = bsSt.take 16 ++ (bsSt.drop 16).take 8 := by
        rw [← List.take_append_drop 16 (bsSt.take 24), List.take_take, Nat.min_eq_left (by omega),
          List.drop_take]
      rw [← hs16, List.take_append_drop]
    rw [hcat] at a1
    refine Entails.trans (by sep_rw [Entails.of_eq a2.symm, Entails.of_eq a1.symm]; exact Entails.rfl) ?_
    refine Entails.trans (by sep_rw [hpackStBody (sp + 0x198#64) (by bv_omega)]; exact Entails.rfl) ?_
    rw [sepConj_comm]
    have hiff := (statesOwn_iff_tag_and_body m.Block (sp + 0x190#64) .full sOut.state (by bv_omega)).2
    simpa [ptsToU64, BitVec.add_assoc] using hiff
  have hx22_mc : rMc.x22 = rb.x22 := rfl
  have hmsg16 : leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice msgBs 0 16) 0) = msgBs.take 16 := by
    rw [leBytes128_word128_exact (by simp [Carbon.Pure.readSlice, hmsg38])]
    simp [Carbon.Pure.readSlice]
  have h1d98 : leBytes64 (word64OfBytesLE (Carbon.Pure.readSlice msgBs 30 8) 0) =
      (msgBs.drop 30).take 8 := by
    rw [leBytes64_word64_exact (by simp [Carbon.Pure.readSlice, hmsg38])]
    simp [Carbon.Pure.readSlice]
  have hpackMsgDst :
      (ptsTo (sp + 0x1d70#64) .full (leBytes64 rb.x22) ∗
       ptsTo (sp + 0x1d78#64) .full [rb.x24.truncate 8] ∗
       ptsTo (sp + 0x1d79#64) .full [1#8] ∗
       ptsTo (sp + 0x1d7a#64) .full (msgBs.take 16) ∗
       ptsTo (sp + 0x1d8a#64) .full ((msgBs.drop 16).take 14) ∗
       ptsTo (sp + 0x1d98#64) .full ((msgBs.drop 30).take 8)) ⊢
      MessageOwn (sp + 0x1d70#64) .full sOut.msg := by
    have sm2 := ptsTo_append (addr := sp + 0x1d8a#64) (dq := .full)
      (bs1 := (msgBs.drop 16).take 14) (bs2 := (msgBs.drop 30).take 8) (by simp [hmsg38])
    have hcat22 : (msgBs.drop 16).take 14 ++ (msgBs.drop 30).take 8 = msgBs.drop 16 := by
      rw [show msgBs.drop 30 = (msgBs.drop 16).drop 14 by rw [List.drop_drop],
          List.take_of_length_le (l := (msgBs.drop 16).drop 14) (by simp [hmsg38]),
          List.take_append_drop]
    rw [hcat22, show ((msgBs.drop 16).take 14).length = 14 by simp [hmsg38],
        show (sp + 0x1d8a#64) + 14#64 = sp + 0x1d98#64 by bv_omega] at sm2
    have sm1 := ptsTo_append (addr := sp + 0x1d7a#64) (dq := .full)
      (bs1 := msgBs.take 16) (bs2 := msgBs.drop 16) (by simp [hmsg38])
    rw [List.take_append_drop, show (msgBs.take 16).length = 16 by simp [hmsg38],
        show (sp + 0x1d7a#64) + 16#64 = sp + 0x1d8a#64 by bv_omega] at sm1
    change (ptsToU64 (sp + 0x1d70#64) .full rb.x22 ∗
            ptsToU8 (sp + 0x1d78#64) .full (rb.x24.truncate 8) ∗
            ptsToU8 (sp + 0x1d79#64) .full 1#8 ∗ _) ⊢ _
    rw [show sp + 0x1d78#64 = (sp + 0x1d70#64) + 8#64 by bv_omega,
        show sp + 0x1d79#64 = (sp + 0x1d70#64) + 9#64 by bv_omega,
        show sp + 0x1d7a#64 = (sp + 0x1d70#64) + 0x0a#64 by bv_omega]
    exact Entails.trans (by sep_rw [Entails.of_eq sm2.symm, Entails.of_eq sm1.symm]; sep_perm)
      (hpackMsg (sp + 0x1d70#64) (by bv_omega))
  -- Reclaim source slots `[0x530..0x928)` -> merge with `[0x928..0x1bc0)`
  refine reaches_forget_ptsTo (sp + 0x530#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_u64 (sp + 0x540#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x550#64) 38 (by sep_frame; exact Entails.rfl) hmsg38 ?_
  refine reaches_forget_ptsTo (sp + 0x580#64) 16 (by sep_frame; exact Entails.rfl) hes16 ?_
  refine reaches_forget_ptsTo (sp + 0x590#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbsSt920]) ?_
  refine reaches_forget_ptsTo (sp + 0x5a0#64) 8 (by sep_frame; exact Entails.rfl) (by simp [hbsSt920]) ?_
  refine reaches_forget_ptsTo (sp + 0x5a8#64) 0x380 (by sep_frame; exact Entails.rfl) (by simp [hbsSt920]) ?_
  have h530 := Entails.of_eq (merge_uninit_530 sp)
  have hx19_1 : rb1.x19 = sretPtr := by dsimp [rb1, rMc]; exact hx19
  have hx21_1 : rb1.x21 = rb.x21 := rfl
  have hx22_1 : rb1.x22 = sOut.msg.epoch := by dsimp [rb1]; exact hx22_mc.trans hx22
  have hx23_1 : rb1.x23 = w60 := by dsimp [rb1]
  have hx25_1 : rb1.x25 = sp + 0x550#64 := by dsimp [rb1]
  have hx26_1 : rb1.x26 = sp + 0x1260#64 := by dsimp [rb1, rMc]; exact hx26
  have hx27_1 : rb1.x27 = rb.x27 := rfl
  have hx28_1 : rb1.x28 = sp + 0x1060#64 := by dsimp [rb1, rMc]; exact hx28
  have hx29_1 : rb1.x29 = rb0.sp - 0x60#64 := by dsimp [rb1, rMc]; exact hx29
  have hsimd_1 : SimdCalleeSaved rb0 rb1 := by
    have s := simdCalleeSaved_step hsimd hcs_mc
    dsimp [rb1, rMc] at s ⊢; exact s
  rw [← hx21_1, ← hx27_1]
  refine Reaches.mono_pre ?_
    (hk rb1 esBs16 physMid slotsMid (by dsimp [rb1]) hsp0_al hsp0_bnd hsimd_1
      hx19_1 hx21_1 hx22_1 hx25_1 hx26_1 hx27_1 hx28_1 hx29_1
      (by dsimp [rb1]) (by rw [hx23_1]; exact hw60_iff) hes16 hsret_al hsret_bnd
      heq_send hnp hcp_le hcs_le hpa_rem hsa_rem)
  -- Normalize the written slices in the precondition and apply `hmergeStDst`, `hpackMsgDst`, `hrepackCh`
  have hw8_one : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := rfl
  simp only [hq0_es, hq0_st, hx8_st, hmsg16, h1d98, hw8_one]
  sep_rw [hrepackCh, hmergeStDst, hpackMsgDst, h530]
  sep_perm

/-! ## 3. Shared Sub-Atom Window (`0x0c80..0x0f18`) & Slice Helpers -/

@[expose] def chainSub0c80Atom : CodeAtom :=
  { id := { unit := "__spqr_send_chain_sub", idx := 0x0c80 }, align := 4,
    bytes := [
      0xa0#8, 0x0b#8, 0x00#8, 0x54#8, 0xe8#8, 0xc3#8, 0x00#8, 0x91#8, 0xe0#8, 0x43#8, 0x16#8, 0x91#8, 0x00#8, 0x85#8, 0x42#8, 0xad#8, 0x02#8, 0x01#8, 0xc7#8, 0x3c#8, 0xe2#8, 0x77#8, 0x81#8, 0x3d#8, 0xe0#8, 0x6f#8, 0x81#8, 0x3d#8,
      0xe1#8, 0x73#8, 0x81#8, 0x3d#8, 0x01#8, 0x81#8, 0x41#8, 0xad#8, 0xe8#8, 0x07#8, 0x40#8, 0x91#8, 0x08#8, 0x81#8, 0x09#8, 0x91#8, 0xe0#8, 0x6b#8, 0x81#8, 0x3d#8, 0xe1#8, 0x67#8, 0x81#8, 0x3d#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0xe8#8, 0x33#8, 0x49#8, 0xf9#8, 0x40#8, 0x83#8, 0xc0#8, 0x3c#8, 0xe9#8, 0x3f#8, 0x49#8, 0xf9#8, 0x1f#8, 0x05#8, 0x00#8, 0xb1#8, 0xe0#8, 0x1b#8, 0x84#8, 0x3d#8, 0xe9#8, 0x3b#8, 0x08#8, 0xf9#8, 0xe0#8, 0x11#8, 0x00#8, 0x54#8,
      0xe0#8, 0xab#8, 0xc4#8, 0x3d#8, 0xe1#8, 0xa7#8, 0xc4#8, 0x3d#8, 0xea#8, 0xc3#8, 0x33#8, 0x91#8, 0xe2#8, 0xa3#8, 0xc4#8, 0x3d#8, 0xe9#8, 0x5b#8, 0x49#8, 0xf9#8, 0x40#8, 0x81#8, 0x88#8, 0x3c#8, 0xe0#8, 0x1b#8, 0xc4#8, 0x3d#8,
      0x41#8, 0x81#8, 0x87#8, 0x3c#8, 0x42#8, 0x81#8, 0x86#8, 0x3c#8, 0xea#8, 0x3b#8, 0x48#8, 0xf9#8, 0xe9#8, 0xc7#8, 0x06#8, 0xf9#8, 0xe2#8, 0x5f#8, 0xc3#8, 0x3d#8, 0xe3#8, 0x5b#8, 0xc3#8, 0x3d#8, 0xe1#8, 0x63#8, 0xc3#8, 0x3d#8,
      0xea#8, 0xab#8, 0x06#8, 0xf9#8, 0xe0#8, 0x53#8, 0x83#8, 0x3d#8, 0xe1#8, 0x8b#8, 0x83#8, 0x3d#8, 0xe1#8, 0x57#8, 0xc3#8, 0x3d#8, 0xe2#8, 0x87#8, 0x83#8, 0x3d#8, 0xe1#8, 0x7f#8, 0x83#8, 0x3d#8, 0xe2#8, 0x87#8, 0xc3#8, 0x3d#8,
      0xbf#8, 0x06#8, 0x00#8, 0xb1#8, 0xe0#8, 0x7b#8, 0x83#8, 0x3d#8, 0xe0#8, 0x7f#8, 0xc3#8, 0x3d#8, 0xf4#8, 0x17#8, 0x9f#8, 0x1a#8, 0xe3#8, 0x83#8, 0x83#8, 0x3d#8, 0xe3#8, 0x7b#8, 0xc3#8, 0x3d#8, 0xe1#8, 0x83#8, 0xc3#8, 0x3d#8,
      0x20#8, 0x83#8, 0x85#8, 0x3c#8, 0xe0#8, 0x8b#8, 0xc3#8, 0x3d#8, 0xe8#8, 0xcb#8, 0x02#8, 0xf9#8, 0x21#8, 0x83#8, 0x86#8, 0x3c#8, 0x22#8, 0x83#8, 0x87#8, 0x3c#8, 0x20#8, 0x83#8, 0x88#8, 0x3c#8, 0x23#8, 0x83#8, 0x84#8, 0x3c#8,
      0x20#8, 0x01#8, 0x00#8, 0x54#8, 0xe0#8, 0xf3#8, 0xc6#8, 0x3d#8, 0xe1#8, 0x07#8, 0x40#8, 0x91#8, 0xe0#8, 0x43#8, 0x16#8, 0x91#8, 0x21#8, 0x80#8, 0x09#8, 0x91#8, 0xf5#8, 0x33#8, 0x09#8, 0xf9#8, 0xfb#8, 0x37#8, 0x09#8, 0xf9#8,
      0xe0#8, 0x9f#8, 0x84#8, 0x3d#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x96#8, 0x3b#8, 0x01#8, 0xb4#8, 0xe8#8, 0x07#8, 0x40#8, 0x91#8, 0xc1#8, 0x06#8, 0x00#8, 0xd1#8, 0xe0#8, 0x43#8, 0x16#8, 0x91#8, 0x08#8, 0x81#8, 0x09#8, 0x91#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x63#8, 0x52#8, 0xb9#8, 0xf8#8, 0x6b#8, 0x52#8, 0xb9#8, 0x08#8, 0x07#8, 0x00#8, 0x36#8, 0xe9#8, 0x3b#8, 0x49#8, 0xf9#8, 0xea#8, 0x3f#8, 0x49#8, 0xf9#8, 0xe8#8, 0x6f#8, 0x52#8, 0xb9#8,
      0xf5#8, 0xcb#8, 0x42#8, 0xf9#8, 0x69#8, 0x2a#8, 0x01#8, 0xa9#8, 0xe9#8, 0xd7#8, 0x42#8, 0xf9#8, 0x78#8, 0x22#8, 0x01#8, 0x29#8, 0x08#8, 0x00#8, 0x80#8, 0x92#8, 0x68#8, 0x02#8, 0x00#8, 0xf9#8, 0x49#8, 0x0d#8, 0x00#8, 0xb4#8,
      0xe8#8, 0xd3#8, 0x42#8, 0xf9#8, 0x1f#8, 0x01#8, 0x15#8, 0xeb#8, 0xea#8, 0x33#8, 0x95#8, 0x9a#8, 0x08#8, 0x01#8, 0x0a#8, 0xcb#8, 0xaa#8, 0x02#8, 0x08#8, 0xcb#8, 0x33#8, 0x01#8, 0x0a#8, 0xeb#8, 0x09#8, 0x1d#8, 0x00#8, 0x54#8,
      0xe9#8, 0x03#8, 0x15#8, 0xaa#8, 0xe8#8, 0x00#8, 0x00#8, 0x14#8, 0xe8#8, 0x1b#8, 0x40#8, 0xf9#8, 0x1f#8, 0x05#8, 0x00#8, 0xb1#8, 0x00#8, 0x0a#8, 0x00#8, 0x54#8, 0xe8#8, 0x5b#8, 0x40#8, 0xb9#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8,
      0xcd#8, 0x0b#8, 0x00#8, 0x54#8, 0xe8#8, 0x07#8, 0x40#8, 0x91#8, 0xe0#8, 0xc3#8, 0x00#8, 0x91#8, 0x08#8, 0x81#8, 0x09#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x33#8, 0x49#8, 0xf9#8, 0x40#8, 0x83#8, 0xc0#8, 0x3c#8,
      0xe9#8, 0x3f#8, 0x49#8, 0xf9#8, 0x1f#8, 0x05#8, 0x00#8, 0xb1#8, 0xe0#8, 0x67#8, 0x81#8, 0x3d#8, 0xe9#8, 0xd3#8, 0x02#8, 0xf9#8, 0x60#8, 0x20#8, 0x00#8, 0x54#8, 0xe0#8, 0xab#8, 0xc4#8, 0x3d#8, 0xe1#8, 0xa7#8, 0xc4#8, 0x3d#8,
      0xea#8, 0xc3#8, 0x33#8, 0x91#8, 0xe2#8, 0xa3#8, 0xc4#8, 0x3d#8, 0xe9#8, 0x5b#8, 0x49#8, 0xf9#8, 0x40#8, 0x81#8, 0x83#8, 0x3c#8, 0xe0#8, 0x67#8, 0xc1#8, 0x3d#8, 0x41#8, 0x81#8, 0x82#8, 0x3c#8, 0x42#8, 0x81#8, 0x81#8, 0x3c#8,
      0xea#8, 0xd3#8, 0x42#8, 0xf9#8, 0xe9#8, 0x9f#8, 0x06#8, 0xf9#8, 0xe2#8, 0x4b#8, 0xc3#8, 0x3d#8, 0xe3#8, 0x47#8, 0xc3#8, 0x3d#8, 0xe1#8, 0x4f#8, 0xc3#8, 0x3d#8, 0xea#8, 0x83#8, 0x06#8, 0xf9#8, 0xe0#8, 0x3f#8, 0x83#8, 0x3d#8,
      0xe1#8, 0x8b#8, 0x83#8, 0x3d#8, 0xe1#8, 0x43#8, 0xc3#8, 0x3d#8, 0xa7#8, 0xff#8, 0xff#8, 0x17#8, 0xe8#8, 0xf3#8, 0x42#8, 0xf9#8, 0xe0#8, 0x6f#8, 0xc1#8, 0x3d#8, 0xe0#8, 0x07#8, 0x40#8, 0x91#8, 0xe1#8, 0x73#8, 0xc1#8, 0x3d#8,
      0xf6#8, 0x43#8, 0x49#8, 0xf9#8, 0x00#8, 0x80#8, 0x09#8, 0x91#8, 0xe8#8, 0x5b#8, 0x09#8, 0xf9#8, 0xe8#8, 0x3b#8, 0x49#8, 0xf9#8, 0xe2#8, 0x77#8, 0xc1#8, 0x3d#8, 0xe0#8, 0xa3#8, 0x84#8, 0x3d#8, 0xe0#8, 0x67#8, 0xc1#8, 0x3d#8,
      0xe8#8, 0x17#8, 0x00#8, 0xf9#8, 0xe8#8, 0x3f#8, 0x49#8, 0xf9#8, 0xe1#8, 0xa7#8, 0x84#8, 0x3d#8, 0xe1#8, 0x6b#8, 0xc1#8, 0x3d#8, 0xe8#8, 0x07#8, 0x00#8, 0xf9#8, 0xe8#8, 0x07#8, 0x40#8, 0x91#8, 0x08#8, 0x81#8, 0x01#8, 0x91#8,
      0xe2#8, 0xab#8, 0x84#8, 0x3d#8, 0xe0#8, 0x9b#8, 0x84#8, 0x3d#8, 0xe1#8, 0x9f#8, 0x84#8, 0x3d#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x80#8, 0x83#8, 0xc2#8, 0x3c#8, 0x81#8, 0x83#8, 0xc3#8, 0x3c#8, 0xe8#8, 0x57#8, 0x48#8, 0xf9#8,
      0xf9#8, 0x33#8, 0x48#8, 0xf9#8, 0xe0#8, 0x6f#8, 0x83#8, 0x3d#8, 0x80#8, 0x83#8, 0xc1#8, 0x3c#8, 0xe1#8, 0x73#8, 0x83#8, 0x3d#8, 0x81#8, 0x83#8, 0xc0#8, 0x3c#8, 0xe8#8, 0xeb#8, 0x06#8, 0xf9#8, 0xe0#8, 0x6b#8, 0x83#8, 0x3d#8,
      0xe1#8, 0x67#8, 0x83#8, 0x3d#8, 0x27#8, 0x00#8, 0x00#8, 0x14#8, 0xe0#8, 0x1b#8, 0xc4#8, 0x3d#8, 0xe8#8, 0x3b#8, 0x48#8, 0xf9#8, 0x60#8, 0x82#8, 0x80#8, 0x3c#8],
    relocs := [
      { offset := 0x34, kind := .call26, target := .sym "_RNvMs6_NtCs9vWyNfiRYgx_4spqr5chainNtB5_5Chain7from_pb" false, addend := 0 },
      { offset := 0x100, kind := .call26, target := .sym "_RNvMs6_NtCs9vWyNfiRYgx_4spqr5chainNtB5_5Chain9add_epoch" false, addend := 0 },
      { offset := 0x118, kind := .call26, target := .sym "_RNvMs6_NtCs9vWyNfiRYgx_4spqr5chainNtB5_5Chain8send_key" false, addend := 0 },
      { offset := 0x198, kind := .call26, target := .sym "_RNvCs9vWyNfiRYgx_4spqr30chain_from_version_negotiation" false, addend := 0 },
      { offset := 0x258, kind := .call26, target := .sym "_RNvMs6_NtCs9vWyNfiRYgx_4spqr5chainNtB5_5Chain7into_pb" false, addend := 0 }] }

theorem chainSub0c80Atom_ok : checkSubCodeAtom spqrSendCoinsAtom chainSub0c80Atom 0x0c80 = true := by decide

theorem regsOwn_set_sp_x25_x26 (r : MachineRegs) (sp v25 v26 : BitVec 64)
    (hsp : r.sp = sp) (h25 : r.x25 = v25) (h26 : r.x26 = v26) :
    regsOwn r = regsOwn { r with sp := sp, x25 := v25, x26 := v26 } := by
  congr 1; cases r; dsimp only at hsp h25 h26 ⊢; subst hsp h25 h26; rfl

theorem reaches_sub_pull {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (ca ctx A : SepProp)
    (hperm : P ⊢ ca ∗ (ctx ∗ (A ∗ R))) (hk : Reaches onExit pc (A ∗ (ca ∗ (ctx ∗ R))) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (by sep_perm)) hk

theorem reaches_sub_entails {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B R : SepProp} {post : BitVec 64 → SepProp} (ca ctx : SepProp)
    (hperm : P ⊢ ca ∗ (ctx ∗ (A ∗ R))) (hab : A ⊢ B)
    (hk : Reaches onExit pc (ca ∗ (ctx ∗ (B ∗ R))) post) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hab)))) hk

theorem reaches_sub_forget_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (ca ctx : SepProp) (addr : BitVec 64) (n : Nat)
    {bs : List (BitVec 8)} (hperm : P ⊢ ca ∗ (ctx ∗ (ptsTo addr .full bs ∗ R))) (hlen : bs.length = n)
    (hk : Reaches onExit pc (ptsToUninit addr n ∗ (ca ∗ (ctx ∗ R))) post) : Reaches onExit pc P post :=
  reaches_forget_ptsTo addr n (Entails.trans hperm (by sep_perm)) hlen hk

theorem reaches_sub_forget_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (ca ctx : SepProp) (addr w : BitVec 64)
    (hperm : P ⊢ ca ∗ (ctx ∗ (ptsToU64 addr .full w ∗ R)))
    (hk : Reaches onExit pc (ptsToUninit addr 8 ∗ (ca ∗ (ctx ∗ R))) post) : Reaches onExit pc P post :=
  reaches_forget_u64 addr w (Entails.trans hperm (by sep_perm)) hk

theorem add_one_eq_zero_iff_niche (w : BitVec 64) : (w + 1#64 == 0#64) = true ↔ w = vecNoneNicheWord :=
  ⟨fun h => by have hs := congrArg (· - 1#64) (eq_of_beq h); rwa [BitVec.add_sub_cancel] at hs,
   fun h => by subst h; decide⟩

theorem merge_5x16_eq (dst : BitVec 64) {bs80 : List (BitVec 8)} (h80 : bs80.length = 80) :
    (ptsTo dst .full (leBytes128 (word128OfBytesLE bs80 0)) ∗
      ptsTo (dst + 0x10#64) .full (leBytes128 (word128OfBytesLE bs80 16)) ∗
      ptsTo (dst + 0x20#64) .full (leBytes128 (word128OfBytesLE bs80 32)) ∗
      ptsTo (dst + 0x30#64) .full (leBytes128 (word128OfBytesLE bs80 48)) ∗
      ptsTo (dst + 0x40#64) .full (leBytes128 (word128OfBytesLE bs80 64))) =
    ptsTo dst .full bs80 := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
      Carbon.Pure.leBytes128_word128OfBytesLE (by omega), Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
      Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (l := bs80.drop 64) (by simp [h80])]
  have hcat : bs80 = bs80.take 16 ++ ((bs80.drop 16).take 16 ++
      ((bs80.drop 32).take 16 ++ ((bs80.drop 48).take 16 ++ bs80.drop 64))) := by
    have s0 := (List.take_append_drop 16 bs80).symm
    have s1 : bs80.drop 16 = (bs80.drop 16).take 16 ++ bs80.drop 32 := by
      (conv_lhs => rw [← List.take_append_drop 16 (bs80.drop 16)]); rw [List.drop_drop]
    have s2 : bs80.drop 32 = (bs80.drop 32).take 16 ++ bs80.drop 48 := by
      (conv_lhs => rw [← List.take_append_drop 16 (bs80.drop 32)]); rw [List.drop_drop]
    have s3 : bs80.drop 48 = (bs80.drop 48).take 16 ++ bs80.drop 64 := by
      (conv_lhs => rw [← List.take_append_drop 16 (bs80.drop 48)]); rw [List.drop_drop]
    rw [s3] at s2; rw [s2] at s1; rw [s1] at s0; exact s0
  (conv_rhs => rw [hcat]); repeat rw [ptsTo_append (by simp [h80])]
  simp only [List.length_take, List.length_drop, h80, Nat.min_eq_left (by decide : 16 ≤ 80),
    Nat.min_eq_left (by decide : 16 ≤ 80 - 16), Nat.min_eq_left (by decide : 16 ≤ 80 - 32),
    Nat.min_eq_left (by decide : 16 ≤ 80 - 48), BitVec.add_assoc]; rfl

theorem split_80_into_5x16 (dst : BitVec 64) {bs80 : List (BitVec 8)} (h80 : bs80.length = 80) :
    ptsTo dst .full bs80 = (ptsTo dst .full (leBytes128 (word128OfBytesLE bs80 0)) ∗
      ptsTo (dst + 0x10#64) .full (leBytes128 (word128OfBytesLE bs80 16)) ∗ ptsTo (dst + 0x20#64) .full (leBytes128 (word128OfBytesLE bs80 32)) ∗
      ptsTo (dst + 0x30#64) .full (leBytes128 (word128OfBytesLE bs80 48)) ∗ ptsTo (dst + 0x40#64) .full (leBytes128 (word128OfBytesLE bs80 64))) :=
  (merge_5x16_eq dst h80).symm

theorem split_24_into_16_8 (p : BitVec 64) {bs : List (BitVec 8)} (h24 : bs.length = 24) :
    ptsTo p .full bs = (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 0x10#64) .full (bs.drop 16)) := by
  have ha := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 16) (bs2 := bs.drop 16) (by simp [h24])
  rwa [List.take_append_drop, show (bs.take 16).length = 16 by simp [h24]] at ha

theorem split_80_chain_src (p : BitVec 64) {bs : List (BitVec 8)} (h80 : bs.length = 80) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 0x10#64) .full ((bs.drop 16).take 8) ∗
       ptsTo (p + 0x18#64) .full ((bs.drop 24).take 16) ∗ ptsTo (p + 0x28#64) .full ((bs.drop 40).take 16) ∗
       ptsTo (p + 0x38#64) .full ((bs.drop 56).take 16) ∗ ptsTo (p + 0x48#64) .full (bs.drop 72)) := by
  have hcat : bs = bs.take 16 ++ ((bs.drop 16).take 8 ++ ((bs.drop 24).take 16 ++
      ((bs.drop 40).take 16 ++ ((bs.drop 56).take 16 ++ bs.drop 72)))) := by
    have c1 := (List.take_append_drop 16 bs).symm
    have c2 : bs.drop 16 = (bs.drop 16).take 8 ++ bs.drop 24 := by
      (conv_lhs => rw [← List.take_append_drop 8 (bs.drop 16)]); rw [List.drop_drop]
    have c3 : bs.drop 24 = (bs.drop 24).take 16 ++ bs.drop 40 := by
      (conv_lhs => rw [← List.take_append_drop 16 (bs.drop 24)]); rw [List.drop_drop]
    have c4 : bs.drop 40 = (bs.drop 40).take 16 ++ bs.drop 56 := by
      (conv_lhs => rw [← List.take_append_drop 16 (bs.drop 40)]); rw [List.drop_drop]
    have c5 : bs.drop 56 = (bs.drop 56).take 16 ++ bs.drop 72 := by
      (conv_lhs => rw [← List.take_append_drop 16 (bs.drop 56)]); rw [List.drop_drop]
    rw [c5] at c4; rw [c4] at c3; rw [c3] at c2; rw [c2] at c1; exact c1
  (conv_lhs => rw [hcat]); repeat rw [ptsTo_append (by simp [h80])]
  simp only [List.length_take, List.length_drop, h80, Nat.min_eq_left (by decide : 16 ≤ 80),
    Nat.min_eq_left (by decide : 8 ≤ 80 - 16), Nat.min_eq_left (by decide : 16 ≤ 80 - 24),
    Nat.min_eq_left (by decide : 16 ≤ 80 - 40), Nat.min_eq_left (by decide : 16 ≤ 80 - 56), BitVec.add_assoc]; rfl

theorem reshuffle_56_at (p : BitVec 64) {bs : List (BitVec 8)} (h80 : bs.length = 80) :
    (ptsTo p .full ((bs.drop 24).take 16) ∗ ptsTo (p + 0x10#64) .full ((bs.drop 40).take 16) ∗
     ptsTo (p + 0x20#64) .full ((bs.drop 56).take 16) ∗ ptsTo (p + 0x30#64) .full (bs.drop 72)) =
    (ptsTo p .full ((bs.drop 24).take 8) ∗ ptsTo (p + 8#64) .full ((bs.drop 32).take 16) ∗
     ptsTo (p + 0x18#64) .full ((bs.drop 48).take 16) ∗ ptsTo (p + 0x28#64) .full (bs.drop 64)) := by
  have hL : (bs.drop 24).take 16 ++ ((bs.drop 40).take 16 ++ ((bs.drop 56).take 16 ++ bs.drop 72)) = bs.drop 24 := by
    have c3 : bs.drop 24 = (bs.drop 24).take 16 ++ bs.drop 40 := by
      (conv_lhs => rw [← List.take_append_drop 16 (bs.drop 24)]); rw [List.drop_drop]
    have c4 : bs.drop 40 = (bs.drop 40).take 16 ++ bs.drop 56 := by
      (conv_lhs => rw [← List.take_append_drop 16 (bs.drop 40)]); rw [List.drop_drop]
    have c5 : bs.drop 56 = (bs.drop 56).take 16 ++ bs.drop 72 := by
      (conv_lhs => rw [← List.take_append_drop 16 (bs.drop 56)]); rw [List.drop_drop]
    rw [c5] at c4; rw [c4] at c3; exact c3.symm
  have hR : (bs.drop 24).take 8 ++ ((bs.drop 32).take 16 ++ ((bs.drop 48).take 16 ++ bs.drop 64)) = bs.drop 24 := by
    have d1 : bs.drop 24 = (bs.drop 24).take 8 ++ bs.drop 32 := by
      (conv_lhs => rw [← List.take_append_drop 8 (bs.drop 24)]); rw [List.drop_drop]
    have d2 : bs.drop 32 = (bs.drop 32).take 16 ++ bs.drop 48 := by
      (conv_lhs => rw [← List.take_append_drop 16 (bs.drop 32)]); rw [List.drop_drop]
    have d3 : bs.drop 48 = (bs.drop 48).take 16 ++ bs.drop 64 := by
      (conv_lhs => rw [← List.take_append_drop 16 (bs.drop 48)]); rw [List.drop_drop]
    rw [d3] at d2; rw [d2] at d1; exact d1.symm
  trans ptsTo p .full (bs.drop 24)
  · symm; (conv_lhs => rw [← hL]); repeat rw [ptsTo_append (by simp [h80])]
    simp only [List.length_take, List.length_drop, h80, Nat.min_eq_left (by decide : 16 ≤ 80 - 24),
      Nat.min_eq_left (by decide : 16 ≤ 80 - 40), Nat.min_eq_left (by decide : 16 ≤ 80 - 56), BitVec.add_assoc]; rfl
  · (conv_lhs => rw [← hR]); repeat rw [ptsTo_append (by simp [h80])]
    simp only [List.length_take, List.length_drop, h80, Nat.min_eq_left (by decide : 8 ≤ 80 - 24),
      Nat.min_eq_left (by decide : 16 ≤ 80 - 32), Nat.min_eq_left (by decide : 16 ≤ 80 - 48), BitVec.add_assoc]; rfl

theorem leBytes128_drop_eq {bs : List (BitVec 8)} (n : Nat) (h : n + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE ((bs.drop n).take 16) 0) = leBytes128 (word128OfBytesLE bs n) := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by simp; omega), Carbon.Pure.leBytes128_word128OfBytesLE h]; simp

theorem leBytes128_readSlice_drop_eq {bs : List (BitVec 8)} (n : Nat) (h : n + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice ((bs.drop n).take 16) 0 16) 0) =
      leBytes128 (word128OfBytesLE bs n) := by
  rw [Carbon.Pure.readSlice_zero_exact (by simp; omega)]; exact leBytes128_drop_eq n h

theorem leBytes128_readSlice_exact {xs : List (BitVec 8)} (h : xs.length = 16) :
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice xs 0 16) 0) = xs := by
  rw [Carbon.Pure.readSlice_zero_exact h]; exact leBytes128_word128_exact h

theorem leBytes64_readSlice_exact {xs : List (BitVec 8)} (h : xs.length = 8) :
    leBytes64 (word64OfBytesLE (Carbon.Pure.readSlice xs 0 8) 0) = xs := by
  rw [Carbon.Pure.readSlice_zero_exact h]; exact leBytes64_word64_exact h

theorem ptsToU64_zero_eq_u32_pair (p : BitVec 64) :
    ptsToU64 p .full 0#64 = (ptsToU32 p .full 0#32 ∗ ptsToU32 (p + 4#64) .full 0#32) := by
  have ha := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := leBytes32 0#32) (by decide)
  change ptsTo p .full (leBytes64 0#64) = (ptsTo p .full (leBytes32 0#32) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32))
  rw [show leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 by decide]; simpa using ha

theorem split_88_slices (p : BitVec 64) {bs : List (BitVec 8)} (h88 : bs.length = 88) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 0x10#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (p + 0x20#64) .full ((bs.drop 32).take 16) ∗ ptsTo (p + 0x30#64) .full ((bs.drop 48).take 16) ∗
       ptsTo (p + 0x40#64) .full ((bs.drop 64).take 16) ∗ ptsTo (p + 0x50#64) .full (bs.drop 80)) := by
  have hcat : bs = bs.take 16 ++ ((bs.drop 16).take 16 ++ ((bs.drop 32).take 16 ++
      ((bs.drop 48).take 16 ++ ((bs.drop 64).take 16 ++ bs.drop 80)))) := by
    have c1 := (List.take_append_drop 16 bs).symm
    have c2 : bs.drop 16 = (bs.drop 16).take 16 ++ bs.drop 32 := by (conv_lhs => rw [← List.take_append_drop 16 (bs.drop 16)]); rw [List.drop_drop]
    have c3 : bs.drop 32 = (bs.drop 32).take 16 ++ bs.drop 48 := by (conv_lhs => rw [← List.take_append_drop 16 (bs.drop 32)]); rw [List.drop_drop]
    have c4 : bs.drop 48 = (bs.drop 48).take 16 ++ bs.drop 64 := by (conv_lhs => rw [← List.take_append_drop 16 (bs.drop 48)]); rw [List.drop_drop]
    have c5 : bs.drop 64 = (bs.drop 64).take 16 ++ bs.drop 80 := by (conv_lhs => rw [← List.take_append_drop 16 (bs.drop 64)]); rw [List.drop_drop]
    rw [c5] at c4; rw [c4] at c3; rw [c3] at c2; rw [c2] at c1; exact c1
  (conv_lhs => rw [hcat]); repeat rw [ptsTo_append (by simp [h88])]
  simp only [List.length_take, List.length_drop, h88, Nat.min_eq_left (by decide : 16 ≤ 88),
    Nat.min_eq_left (by decide : 16 ≤ 88 - 16), Nat.min_eq_left (by decide : 16 ≤ 88 - 32),
    Nat.min_eq_left (by decide : 16 ≤ 88 - 48), Nat.min_eq_left (by decide : 16 ≤ 88 - 64), BitVec.add_assoc]; rfl

theorem split_72_slices (p : BitVec 64) {bs : List (BitVec 8)} (h72 : bs.length = 72) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 0x10#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (p + 0x20#64) .full ((bs.drop 32).take 16) ∗ ptsTo (p + 0x30#64) .full ((bs.drop 48).take 16) ∗
       ptsTo (p + 0x40#64) .full (bs.drop 64)) := by
  have hcat : bs = bs.take 16 ++ ((bs.drop 16).take 16 ++ ((bs.drop 32).take 16 ++ ((bs.drop 48).take 16 ++ bs.drop 64))) := by
    have c1 := (List.take_append_drop 16 bs).symm
    have c2 : bs.drop 16 = (bs.drop 16).take 16 ++ bs.drop 32 := by (conv_lhs => rw [← List.take_append_drop 16 (bs.drop 16)]); rw [List.drop_drop]
    have c3 : bs.drop 32 = (bs.drop 32).take 16 ++ bs.drop 48 := by (conv_lhs => rw [← List.take_append_drop 16 (bs.drop 32)]); rw [List.drop_drop]
    have c4 : bs.drop 48 = (bs.drop 48).take 16 ++ bs.drop 64 := by (conv_lhs => rw [← List.take_append_drop 16 (bs.drop 48)]); rw [List.drop_drop]
    rw [c4] at c3; rw [c3] at c2; rw [c2] at c1; exact c1
  (conv_lhs => rw [hcat]); repeat rw [ptsTo_append (by simp [h72])]
  simp only [List.length_take, List.length_drop, h72, Nat.min_eq_left (by decide : 16 ≤ 72),
    Nat.min_eq_left (by decide : 16 ≤ 72 - 16), Nat.min_eq_left (by decide : 16 ≤ 72 - 32),
    Nat.min_eq_left (by decide : 16 ≤ 72 - 48), BitVec.add_assoc]; rfl

end LibsignalBinary.Proofs.Cli.SpqrSendChain1
